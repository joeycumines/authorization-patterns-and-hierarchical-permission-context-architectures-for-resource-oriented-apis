//! Render the public module tree, including local re-exports, in declaration order.
mod types;
use rustdoc_types::{ItemEnum as Node, *};
use std::{
    collections::HashMap,
    env, fs,
    io::{self, Write},
};
use types::Names;

type Render = Result<String, String>;

struct Export<'a> {
    name: &'a str,
    item: &'a Item,
    docs: Option<&'a str>,
}

struct Section<'a> {
    path: String,
    module: &'a Item,
    exports: Vec<Export<'a>>,
}

fn comments(docs: Option<&str>, prefix: &str) -> String {
    let mut result = String::new();
    let mut rust_example = None;
    for line in docs.unwrap_or_default().trim().lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            rust_example = if rust_example.is_some() {
                None
            } else {
                Some(matches!(
                    trimmed[3..].split(',').next(),
                    Some("" | "rust" | "no_run" | "ignore" | "compile_fail")
                ))
            };
        } else if rust_example == Some(true) && (trimmed == "#" || trimmed.starts_with("# ")) {
            continue;
        }
        result.push_str(prefix);
        if !line.is_empty() {
            result.push(' ');
            result.push_str(line);
        }
        result.push('\n');
    }
    result
}

fn attributes(item: &Item) -> String {
    let mut s = String::new();
    for attr in &item.attrs {
        match attr {
            Attribute::NonExhaustive => s.push_str("#[non_exhaustive]\n"),
            Attribute::MustUse { reason: None } => s.push_str("#[must_use]\n"),
            Attribute::MustUse {
                reason: Some(reason),
            } => s.push_str(&format!("#[must_use = {reason:?}]\n")),
            _ => {}
        }
    }
    if let Some(d) = &item.deprecation {
        match &d.note {
            Some(note) => s.push_str(&format!("#[deprecated(note = {note:?})]\n")),
            None => s.push_str("#[deprecated]\n"),
        }
    }
    s
}

fn block(head: &str, body: &str) -> String {
    if body.is_empty() {
        return format!("{head} {{}}");
    }
    let mut out = format!("{head} {{\n");
    for line in body.lines() {
        if !line.is_empty() {
            out.push_str("    ");
        }
        out.push_str(line);
        out.push('\n');
    }
    out.push('}');
    out
}

fn item(doc: &Crate, id: Id) -> Result<&Item, String> {
    doc.index
        .get(&id)
        .ok_or_else(|| format!("missing rustdoc item {}", id.0))
}

fn name(item: &Item) -> &str {
    item.name.as_deref().unwrap_or("_")
}

fn visit<'a>(
    doc: &'a Crate,
    module: &'a Item,
    path: String,
    sections: &mut Vec<Section<'a>>,
    paths: &mut HashMap<Id, String>,
) -> Result<(), String> {
    let Node::Module(m) = &module.inner else {
        return Err("expected a module".into());
    };
    let mut section = Section {
        path,
        module,
        exports: Vec::new(),
    };
    let mut children = Vec::new();
    for id in &m.items {
        let mut child = item(doc, *id)?;
        if child.visibility != Visibility::Public {
            continue;
        }
        let mut ident = name(child);
        let mut docs = child.docs.as_deref();
        if let Node::Use(u) = &child.inner {
            ident = &u.name;
            if let Some(target) =
                u.id.and_then(|id| doc.index.get(&id))
                    .filter(|t| !u.is_glob && t.crate_id == 0)
            {
                child = target;
                docs = docs.or(child.docs.as_deref());
            }
        }
        let full = format!("{}::{ident}", section.path);
        if let Some(first) = paths.get(&child.id) {
            if first != &full {
                section.exports.push(Export {
                    name: ident,
                    item: item(doc, *id)?,
                    docs: None,
                });
            }
            continue;
        }
        paths.insert(child.id, full.clone());
        if matches!(child.inner, Node::Module(_)) {
            children.push((child, full));
        } else {
            section.exports.push(Export {
                name: ident,
                item: child,
                docs,
            });
        }
    }
    sections.push(section);
    for (child, full) in children {
        visit(doc, child, full, sections, paths)?;
    }
    Ok(())
}

struct Printer<'a> {
    doc: &'a Crate,
    names: Names<'a>,
}

impl Printer<'_> {
    fn fields(&self, head: &str, fields: &[Id], hidden: bool, vis: &str) -> Render {
        if fields.is_empty() && hidden {
            return Ok(format!("{head} {{ /* private */ }}"));
        }
        let mut lines = Vec::new();
        for id in fields {
            let field = item(self.doc, *id)?;
            let Node::StructField(t) = &field.inner else {
                return Err("expected field".into());
            };
            lines.push(format!(
                "{}{}{vis}{}: {},",
                comments(field.docs.as_deref(), "///"),
                attributes(field),
                name(field),
                self.names.ty(t)
            ));
        }
        if hidden {
            lines.push("// private fields omitted".into());
        }
        Ok(block(head, &lines.join("\n")))
    }

    fn tuple(&self, fields: &[Option<Id>], vis: &str) -> Render {
        let mut args = Vec::new();
        for id in fields {
            if let Some(id) = id {
                let field = item(self.doc, *id)?;
                let Node::StructField(t) = &field.inner else {
                    return Err("expected tuple field".into());
                };
                args.push(format!(
                    "{}{vis}{}",
                    comments(field.docs.as_deref(), "///"),
                    self.names.ty(t)
                ));
            } else {
                args.push("_".into());
            }
        }
        if args.iter().any(|arg| arg.contains('\n')) {
            Ok(format!(
                "(\n    {},\n)",
                args.join(",\n").replace('\n', "\n    ")
            ))
        } else {
            Ok(format!("({})", args.join(", ")))
        }
    }

    fn variant(&self, id: Id) -> Render {
        let v = item(self.doc, id)?;
        let Node::Variant(data) = &v.inner else {
            return Err("expected variant".into());
        };
        let mut s = comments(v.docs.as_deref(), "///") + &attributes(v);
        s += &match &data.kind {
            VariantKind::Plain => name(v).into(),
            VariantKind::Tuple(fields) => format!("{}{}", name(v), self.tuple(fields, "")?),
            VariantKind::Struct {
                fields,
                has_stripped_fields,
            } => self.fields(name(v), fields, *has_stripped_fields, "")?,
        };
        if let Some(d) = &data.discriminant {
            s += &format!(" = {}", d.expr);
        }
        Ok(s + ",")
    }

    fn member(&self, i: &Item, ident: &str, vis: &str) -> Render {
        let n = &self.names;
        Ok(match &i.inner {
            Node::Function(f) => n.function(vis, ident, f),
            Node::Constant { type_, const_ } => {
                constant(vis, ident, n.ty(type_), Some(&const_.expr))
            }
            Node::AssocConst { type_, value, .. } => {
                constant(vis, ident, n.ty(type_), value.as_deref())
            }
            Node::TypeAlias(t) => {
                let (params, cond) = n.generics(&t.generics);
                format!("{vis}type {ident}{params}{cond} = {};", n.ty(&t.type_))
            }
            Node::AssocType {
                generics,
                bounds,
                type_,
                ..
            } => {
                let (params, cond) = n.generics(generics);
                let value = type_
                    .as_ref()
                    .map(|ty| format!(" = {}", n.ty(ty)))
                    .unwrap_or_default();
                format!(
                    "{vis}type {ident}{params}{}{value}{cond};",
                    n.bounds(bounds)
                )
            }
            Node::Macro(text) => text.clone(),
            Node::Use(u) => {
                let target = u.id.and_then(|id| n.paths.get(&id)).unwrap_or(&u.source);
                if u.is_glob {
                    format!("pub use {target}::*;")
                } else if target.rsplit("::").next() == Some(ident) {
                    format!("pub use {target};")
                } else {
                    format!("pub use {target} as {ident};")
                }
            }
            _ => return Err(format!("unsupported {:?} {ident}", i.inner.item_kind())),
        })
    }

    fn members(&self, ids: &[Id], inherent: bool, trait_impl: bool) -> Render {
        let mut lines = Vec::new();
        for id in ids {
            let i = item(self.doc, *id)?;
            if inherent && i.visibility != Visibility::Public {
                continue;
            }
            if trait_impl && i.docs.is_none() && matches!(i.inner, Node::Function(_)) {
                continue;
            }
            let declaration = self.member(i, name(i), if inherent { "pub " } else { "" })?;
            lines.push(comments(i.docs.as_deref(), "///") + &attributes(i) + &declaration);
        }
        Ok(lines.join("\n\n"))
    }

    fn implementations(&self, ids: &[Id], owner: Id, local_trait: bool) -> Render {
        let mut simple = Vec::new();
        let mut details = Vec::new();
        let n = &self.names;
        for id in ids {
            let i = item(self.doc, *id)?;
            let Node::Impl(data) = &i.inner else {
                return Err("expected impl".into());
            };
            if i.crate_id != 0 || data.is_synthetic || data.blanket_impl.is_some() {
                continue;
            }
            let (params, cond) = n.generics(&data.generics);
            let target = n.ty(&data.for_);
            let mut head = format!(
                "{}impl{params} ",
                if data.is_unsafe { "unsafe " } else { "" }
            );
            let body = self.members(&data.items, data.trait_.is_none(), data.trait_.is_some())?;
            if let Some(tr) = &data.trait_ {
                // Local traits list their implementors, including foreign types.
                if !local_trait && n.paths.contains_key(&tr.id) {
                    continue;
                }
                let trait_name = n.path(tr);
                if trait_name == "StructuralPartialEq" {
                    continue;
                }
                // rustdoc indexes conversions under the source as well as the destination.
                if !local_trait
                    && matches!(&data.for_, Type::ResolvedPath(p) if p.id == owner)
                    && tr.args.is_none()
                    && params.is_empty()
                    && cond.is_empty()
                    && body.is_empty()
                    && i.docs.is_none()
                    && !data.is_negative
                    && !data.is_unsafe
                {
                    simple.push(trait_name);
                    continue;
                }
                if data.is_negative {
                    head.push('!');
                }
                head += &format!("{trait_name} for ");
            } else if body.is_empty() {
                continue;
            }
            head += &target;
            head += &cond;
            let decl = if body.is_empty() {
                head + ";"
            } else {
                block(&head, &body)
            };
            details.push(comments(i.docs.as_deref(), "///") + &decl);
        }
        let mut out = String::new();
        if !simple.is_empty() {
            simple.sort();
            out += &format!("\n// Implements {}", simple.join(", "));
        }
        if !details.is_empty() {
            if local_trait {
                details.sort();
            }
            out += "\n\n";
            out += &details.join(if local_trait { "\n" } else { "\n\n" });
        }
        Ok(out)
    }

    fn declaration(&self, e: &Export) -> Render {
        let ident = e.name;
        let i = e.item;
        let n = &self.names;
        let mut out = comments(e.docs, "///") + &attributes(i);
        let (body, impls) = match &i.inner {
            Node::Struct(st) => {
                let (params, cond) = n.generics(&st.generics);
                let head = format!("pub struct {ident}{params}");
                let body = match &st.kind {
                    StructKind::Plain {
                        fields,
                        has_stripped_fields,
                    } => self.fields(&(head + &cond), fields, *has_stripped_fields, "pub ")?,
                    StructKind::Tuple(fields) => {
                        format!("{head}{}{cond};", self.tuple(fields, "pub ")?)
                    }
                    StructKind::Unit => format!("{head}{cond};"),
                };
                (body, &st.impls)
            }
            Node::Enum(en) => {
                let (params, cond) = n.generics(&en.generics);
                let variants = en
                    .variants
                    .iter()
                    .map(|id| self.variant(*id))
                    .collect::<Result<Vec<_>, _>>()?;
                (
                    block(
                        &format!("pub enum {ident}{params}{cond}"),
                        &variants.join("\n"),
                    ),
                    &en.impls,
                )
            }
            Node::Trait(tr) => {
                let (params, cond) = n.generics(&tr.generics);
                let head = format!(
                    "pub {}{}trait {ident}{params}{}{cond}",
                    if tr.is_unsafe { "unsafe " } else { "" },
                    if tr.is_auto { "auto " } else { "" },
                    n.bounds(&tr.bounds)
                );
                (
                    block(&head, &self.members(&tr.items, false, false)?),
                    &tr.implementations,
                )
            }
            _ => return Ok(out + &self.member(i, ident, "pub ")?),
        };
        out += &body;
        out += &self.implementations(impls, i.id, matches!(i.inner, Node::Trait(_)))?;
        Ok(out)
    }
}

fn constant(vis: &str, ident: &str, ty: String, value: Option<&str>) -> String {
    let value = value
        .filter(|v| *v != "_")
        .map(|v| format!(" = {v}"))
        .unwrap_or_default();
    format!("{vis}const {ident}: {ty}{value};")
}

fn render(doc: &Crate, selection: &str) -> Render {
    if doc.includes_private {
        return Err("public outlines require RUST_DOC_PRIVATE=false".into());
    }
    let root = item(doc, doc.root)?;
    let krate = name(root);
    let path = if selection.is_empty() {
        krate.into()
    } else if selection.split("::").next() == Some(krate) {
        selection.to_owned()
    } else {
        format!("{krate}::{selection}")
    };
    let mut sections = Vec::new();
    let mut paths = HashMap::from([(doc.root, krate.to_owned())]);
    visit(doc, root, krate.into(), &mut sections, &mut paths)?;
    if !sections.iter().any(|s| s.path == path) {
        return Err(format!(
            "unknown public module {path}. Choose {}",
            sections
                .iter()
                .map(|s| s.path.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    let mut parts = Vec::new();
    for s in sections {
        if s.path != path && !s.path.starts_with(&format!("{path}::")) {
            continue;
        }
        let mut heading = format!("// {}", s.path);
        if s.module.id == doc.root
            && let Some(v) = &doc.crate_version
        {
            heading += &format!(" {v}");
        }
        let printer = Printer {
            doc,
            names: Names {
                paths: &paths,
                module: &s.path,
            },
        };
        let mut lines = vec![heading];
        if s.module.docs.is_some() {
            lines.push(comments(s.module.docs.as_deref(), "//!").trim_end().into());
        }
        for e in &s.exports {
            lines.push(printer.declaration(e)?);
        }
        parts.push(lines.join("\n\n"));
    }
    Ok(parts.join("\n\n\n"))
}

fn run() -> Render {
    let mut args = env::args().skip(1).peekable();
    let module = if args.peek().is_some_and(|s| s == "--module") {
        args.next();
        args.next().ok_or("missing module path")?
    } else {
        String::new()
    };
    let mut outputs = Vec::new();
    for path in args {
        let bytes = fs::read(&path).map_err(|e| format!("{path}: {e}"))?;
        let doc: Crate = serde_json::from_slice(&bytes).map_err(|e| {
            format!(
                "{path}: expected rustdoc JSON format {}: {e}",
                FORMAT_VERSION
            )
        })?;
        if doc.format_version != FORMAT_VERSION {
            return Err(format!(
                "expected rustdoc JSON format {}, found {}",
                FORMAT_VERSION, doc.format_version
            ));
        }
        outputs.push(render(&doc, &module)?);
    }
    if outputs.is_empty() {
        return Err("no rustdoc JSON supplied".into());
    }
    Ok(outputs.join("\n\n\n"))
}

fn main() -> io::Result<()> {
    let text = run().unwrap_or_else(|message| {
        eprintln!("rust-api: {message}");
        std::process::exit(1);
    });
    match writeln!(io::stdout().lock(), "{text}") {
        Err(e) if e.kind() == io::ErrorKind::BrokenPipe => Ok(()),
        other => other,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_examples_hide_setup_but_keep_headings_and_attributes() {
        let text = "# Usage\n```rust\n# let id = 1;\n#[must_use]\nfn get() {}\n```";
        assert_eq!(
            comments(Some(text), "///"),
            "/// # Usage\n/// ```rust\n/// #[must_use]\n/// fn get() {}\n/// ```\n"
        );
    }

    #[test]
    fn local_types_use_visible_paths_and_external_ones_keep_their_spelling() {
        let paths = HashMap::from([(Id(10), "library::api::Resource".to_owned())]);
        let mut names = Names {
            paths: &paths,
            module: "library::api",
        };
        let mut path = Path {
            id: Id(10),
            path: "private::Resource".into(),
            args: None,
        };
        assert_eq!(names.path(&path), "Resource");
        names.module = "library::client";
        assert_eq!(names.path(&path), "library::api::Resource");
        path.id = Id(11);
        path.path = "other::Resource".into();
        assert_eq!(names.path(&path), "other::Resource");
    }
}
