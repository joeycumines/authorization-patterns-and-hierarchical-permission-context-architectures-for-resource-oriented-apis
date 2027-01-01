"""Cross-check the LLBC, Aeneas declaration map and actual library inputs."""

import json
import re
import sys
from collections import Counter
from pathlib import Path


def require(condition, message):
    if not condition:
        raise SystemExit(message)


TABLES = ("type_decls", "fun_decls", "global_decls", "trait_decls", "trait_impls")


def unwrap(crate):
    """Replace each declaration Charon left out with None."""
    for table in TABLES:
        for index, entry in enumerate(crate[table]):
            if "Err" in entry:
                reason = entry["Err"]["reason"]
                require(reason in ("NotUsed", "Removed", "Excluded"),
                        f"{table}: {index} not translated: {reason}")
            crate[table][index] = entry.get("Ok")


def local(crate, table):
    result = {}
    for index, item in enumerate(crate[table]):
        if item is None or not item["item_meta"]["is_local"]:
            continue
        meta = item["item_meta"]
        require(index == item["def_id"], f"{table}: mismatched ID {index}")
        require(not meta["has_errors"], f"{table}: translation error in {index}")
        result[index] = item
    return result


def path(name, *, impls=False):
    parts = []
    while name:
        link = name["Untagged"]
        elem = link["elem"]
        if "Ident" in elem:
            part = elem["Ident"][0]
        else:
            part = "_" + "_".join(str(x) for x in elem.get("Builtin", ["builtin"]))
        parts.append("_" if impls and "Impl" in elem else part)
        name = link["parent"]
    return "::".join(reversed(parts))


def builtin(item):
    return item["item_meta"]["name"]["Untagged"]["elem"].get("Builtin", [None])[0]


def check_sources(crate):
    paths = {str(p): p.read_bytes() for p in Path("src").rglob("*.rs")}
    seen = set()
    for file in crate["files"]:
        if file["crate_name"] != "authz":
            continue
        name = file["name"]["Local"]
        require(name in paths and name not in seen, f"Unexpected or duplicate source: {name}")
        require(file["contents"].encode() == paths[name], f"Source mismatch: {name}")
        seen.add(name)
    require(seen == paths.keys(), f"Not in LLBC: {paths.keys() - seen}")
    print(f"{len(seen)} Rust files matched byte for byte")


def constant_size(expression):
    size = expression["chosen"]["Untagged"]["Constant"]
    ty, value = size["Untagged"]["kind"]["Integer"]["Unsigned"]
    require(ty == "Usize", f"Not a chosen usize layout: {size}")
    return int(value)


def calls(node):
    """Direct calls after the Charon passes. Do not confuse a `Call` in
    a constant expression with a statement calling a Rust function."""
    if isinstance(node, list):
        for child in node:
            yield from calls(child)
    elif isinstance(node, dict):
        if isinstance(node.get("Call"), dict):
            yield node["Call"]["call"]["func"]["Regular"]
        for child in node.values():
            yield from calls(child)


# A newly reachable external operation needs a review even when a backend
# definition with a matching name happens to be in scope.
EXTERNALS = {
    "alloc::slice::_": {"to_vec"},
    "alloc::string::_": {"as_bytes", "as_str", "clone", "deref", "eq", "ne", "from",
                         "from_utf8", "is_empty", "len", "new", "push_str"},
    "alloc::vec::_": {"deref", "clone", "new", "is_empty", "len", "push", "pop",
                      "extend_from_slice", "index", "index_mut"},
    "core::array::_": {"as_slice"},
    "core::clone::impls::_": {"clone"},
    "core::cmp::impls::_": {"eq", "ne"},
    "core::cmp::PartialEq": {"ne"},
    "core::fmt::_": {"write_str", "debug_c_like_enum_write_str"},
    "core::iter::traits::collect::_": {"into_iter"},
    "core::option::_": {"as_ref", "clone", "is_some", "is_none"},
    "core::result::_": {"branch", "from_residual"},
    "core::slice::_": {"len", "is_empty", "iter", "split_at", "contains"},
    "core::slice::index::_": {"index", "index_mut"},
    "core::slice::iter::_": {"into_iter", "next"},
    "core::str::_": {"as_bytes", "is_empty", "len", "split_at"},
    "core::str::traits::_": {"eq"},
    "core::str::converts": {"from_utf8"},
}


def element(ty, layouts, crate=None):
    """Concrete type arguments at allocation and mutation sites. Scalars
    and anonymous tuples have no local LLBC type declaration; layouts.rs
    checks those separately against the ordinary Cargo library build."""
    node = ty["Untagged"]
    if "Scalar" in node:
        scalar = node["Scalar"]
        if scalar == "Bool":
            return "bool", 1, 1
        [kind] = scalar["Integer"].values()
        width = {
            "U8": 1,
            "I8": 1,
            "U16": 2,
            "I16": 2,
            "U32": 4,
            "I32": 4,
            "U64": 8,
            "I64": 8,
            "Usize": 8,
            "Isize": 8,
        }[kind]
        return kind.lower(), width, width
    adt = node["Adt"]
    args = adt["generics"]["types"]
    if adt["builtin"] == "Tuple":
        elems = [element(arg, layouts, crate) for arg in args]
        parts = tuple(e[0] for e in elems)
        known = {
            ("alloc::string::String", "bool"): (32, 8),
            ("alloc::string::String", "i32"): (32, 8),
            ("authz::policy::Evaluation", "authz::policy::Fault"): (216, 8),
            ("usize", "authz::server::Status"): (128, 8),
        }
        if parts in known:
            size, align = known[parts]
        else:
            align = max((e[2] for e in elems), default=1)
            # Conservative upper bound (field-order aligned sum); exact Rust
            # repr(Rust) may pack smaller, never larger.
            offset = 0
            for _, s, a in elems:
                offset = ((offset + a - 1) // a) * a + s
            size = ((offset + align - 1) // align) * align if elems else 0
        return "(" + ", ".join(parts) + ")", size, align
    if args and crate is not None:
        tdecl = crate["type_decls"][adt["id"]]
        tname = path(tdecl["item_meta"]["name"])
        if tname == "alloc::vec::Vec":
            inner = element(args[0], layouts, crate)[0]
            return f"alloc::vec::Vec<{inner}>", 24, 8
        if tname == "core::option::Option":
            inner, s, a = element(args[0], layouts, crate)
            return f"core::option::Option<{inner}>", s + a, a
    require(not args, f"Unreviewed generic element {ty}")
    return layouts[adt["id"]]


def operations(out, crate, functions, mapping, layouts):
    names = {d["def_id"]: d["lean_name"] for d in mapping["functions"] if "loop" not in d}
    external = Counter()
    storage = Counter()
    for fid, caller in names.items():
        for call in calls(functions[fid]["body"]):
            target = call["kind"]["Fun"]
            if target in functions:
                require(target in names, f"Erased callee {target} from {caller}")
                continue
            item = crate["fun_decls"][target]
            label = path(item["item_meta"]["name"], impls=True)
            module, method = label.rsplit("::", 1)
            require(method in EXTERNALS.get(module, ()), f"Review {label} from {caller}")
            external[caller, target, label] += 1
            if module not in {"alloc::vec::_", "alloc::slice::_"} or method not in {
                "new", "push", "pop", "clone", "to_vec", "extend_from_slice", "index_mut"
            }:
                continue
            ty, *extra = call["generics"]["types"]
            if method == "index_mut":
                index, allocator, result = extra
                require(element(index, layouts, crate)[0] == "usize" and result == ty,
                        f"Only scalar mutable indexing is modeled: {caller}")
                extra = [allocator]
            if extra:
                [allocator] = extra
                decl = crate["type_decls"][allocator["Untagged"]["Adt"]["id"]]
                require(path(decl["item_meta"]["name"]) == "alloc::alloc::Global",
                        f"Custom allocator in {caller}")
            name, size, align = element(ty, layouts, crate)
            # Storage.lean bounds the growth of collections of such elements. A
            # larger type is fine where nothing collects it.
            require(0 < size <= 1024, f"Review element growth for {name} in {caller}")
            storage[caller, method, name, size, align] += 1
    for file, header, counts in [
        ("external", "caller\tid\toperation", external),
        ("storage", "caller\toperation\ttype\tsize\talignment", storage),
    ]:
        require(counts, f"Empty {file} table")
        with (out / f"{file}.tsv").open("w") as table:
            print(header, "sites", sep="\t", file=table)
            for key, count in sorted(counts.items()):
                print(*key, count, sep="\t", file=table)
    print(f"{sum(external.values())} direct external calls; {sum(storage.values())} collection sites")


def check(out):
    data = json.loads((out / "authz.llbc").read_bytes())
    crate = data["translated"]
    mapping = json.loads((out / "translation.json").read_bytes())
    lean = (out / "Authz.lean").read_text()
    require(mapping["crate"] == crate["crate_name"] == "authz", "Wrong crate")
    require(mapping["charon_version"] == data["charon_version"], "LLBC version mismatch")
    require(not data["has_errors"], "Incomplete translation")
    check_sources(crate)
    unwrap(crate)

    # Every normal local function must have an actual exported definition.
    # Separately account for rustc-generated initializers and drop glue below.
    declarations = set(re.findall(r"^(?:@\[[^\n]*\]\s*)*(?:def|impl_def|structure|inductive|abbrev) ([^\s:{]+)", lean, re.M))

    def emitted(table):
        seen = set()
        for entry in mapping[table]:
            name = entry["lean_name"]
            require(entry["is_local"] and entry["lean_file"] == "Authz.lean", name)
            require(name.startswith("authz.") and name[6:] in declarations, f"Not defined: {name}")
            require(not entry.get("is_opaque") and not entry.get("is_rec"), f"Not bounded: {name}")
            if "loop" not in entry:
                require(entry["def_id"] not in seen, f"Duplicate {table} ID: {name}")
                seen.add(entry["def_id"])
        return seen

    functions = local(crate, "fun_decls")
    promoted = set()
    named_initializers = set()
    glue = set()
    destruct = set()
    for fid, function in functions.items():
        require("Structured" in function["body"], f"No LLBC body for function {fid}")
        if builtin(function) == "DropGlue":
            impl = function["src"]["TraitImpl"]
            trait = crate["trait_decls"][impl["trait_ref"]["id"]]
            require(path(trait["item_meta"]["name"]) == "core::marker::Destruct", "Unexpected drop")
            destruct.add(impl["impl_ref"]["id"])
            glue.add(fid)
        else:
            require(not function["signature"]["is_unsafe"], f"Unsafe function {fid}")
            if builtin(function) == "PromotedConst":
                promoted.add(fid)
            elif "GlobalInitializer" in function["src"]:
                named_initializers.add(fid)
    require(emitted("functions") == functions.keys() - glue - promoted - named_initializers,
            "Function map mismatch")
    impls = local(crate, "trait_impls")
    require(all(impls[i]["src"] == "Builtin" for i in destruct), "User-defined destructor")
    require(emitted("trait_impls") == impls.keys() - destruct, "Trait impl map mismatch")
    require(emitted("trait_decls") == local(crate, "trait_decls").keys(), "Trait map mismatch")
    require(all(e["impl_trait_rust_name"] != "core::ops::drop::Drop" for e in mapping["trait_impls"]),
            "Drop effects require separate verification")

    initializers = set()
    named_globals = set()
    globals_ = local(crate, "global_decls")
    for gid, item in globals_.items():
        require(item["global_kind"] in {"AnonConst", "NamedConst"}, f"Review global {gid}")
        kind = item["value"]["Untagged"]["kind"]
        require(len(kind) == 1 and set(kind) <= {"Str", "Array", "Repeat", "Call"},
                f"Review constant {gid}")
        if "Call" in kind:
            fn, args = kind["Call"]
            fid = fn["kind"]["Fun"]
            require(not args and functions[fid]["src"]["GlobalInitializer"]["id"] == gid,
                    f"Unexpected promotion {gid}")
            if item["global_kind"] == "NamedConst":
                require(builtin(functions[fid]) is None, f"Named const builtin {gid}")
                named_globals.add(gid)
                named_initializers.discard(fid)  # validated below against mapping globals
            else:
                require(builtin(functions[fid]) == "PromotedConst", f"Promotion builtin {gid}")
                initializers.add(fid)
        else:
            require(item["global_kind"] == "AnonConst", f"Review named global {gid}")
    require(promoted == initializers, "Initializer map mismatch")
    mapped_globals = emitted("globals")
    require(mapped_globals == named_globals, "Global map mismatch")
    require(named_initializers == set(), "Unmapped named initializer")

    layouts = {}
    # Numeric instantiations used in Storage.lean. Changing the physical
    # representation requires revisiting the corresponding growth proofs.
    expected = {
        "authz::wire::Field": (32, 8), "authz::name::Name": (48, 8),
        "authz::server::Status": (120, 8),
        "authz::policy::Evaluation": (208, 8),
        "authz::server::ItemFailure": (104, 8),
        "authz::policy::document::Role": (48, 8),
        "authz::policy::document::Assignment": (168, 8),
        "authz::policy::Grant": (136, 8), "authz::policy::Rule": (112, 8),
        "authz::policy::ScopedCeiling": (72, 8),
    }
    types = local(crate, "type_decls")
    for tid, decl in types.items():
        if "Alias" in decl["kind"]:
            continue
        name = path(decl["item_meta"]["name"])
        [layout] = decl["layout"]
        require(layout["key"] == crate["target_information"][0]["key"], f"Wrong layout for {name}")
        size = constant_size(layout["value"]["size"])
        align = constant_size(layout["value"]["align"])
        require(align > 0 and align & (align - 1) == 0 and size % align == 0, name)
        if name in expected:
            require((size, align) == expected.pop(name), f"Layout changed: {name}")
        layouts[tid] = name, size, align
    require(not expected, f"Missing layout: {list(expected)}")
    require(emitted("types") == layouts.keys(), "Type map mismatch")
    with (out / "layouts.tsv").open("w") as table:
        print("type\tsize\talignment", file=table)
        for layout in sorted(layouts.values()):
            print(*layout, sep="\t", file=table)
    # String is external, but its allocator-backed representation occurs
    # as a collection element. Require both LLBC and layouts.rs to agree.
    for tid, decl in enumerate(crate["type_decls"]):
        if decl is None or path(decl["item_meta"]["name"]) != "alloc::string::String":
            continue
        [layout] = decl["layout"]
        size = constant_size(layout["value"]["size"])
        align = constant_size(layout["value"]["align"])
        require((size, align) == (24, 8), "String layout changed")
        layouts[tid] = "alloc::string::String", size, align
    operations(out, crate, functions, mapping, layouts)
    print(f"{len(functions) - len(glue) - len(promoted)} functions, {len(layouts)} concrete types, "
          f"{len(impls) - len(destruct)} trait implementations")
    print(f"Model review: {len(glue)} drop bodies; {len(globals_)} promoted constants "
          f"({len(promoted)} initializer bodies); erased aliases: {len(types.keys() - layouts.keys())}")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
