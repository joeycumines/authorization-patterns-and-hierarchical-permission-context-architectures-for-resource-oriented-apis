//! Signature formatting. Resolve local paths through public exports, since
//! rustdoc's definition paths may refer to private implementation modules.
use rustdoc_types::*;
use std::collections::HashMap;

pub struct Names<'a> {
    pub paths: &'a HashMap<Id, String>,
    pub module: &'a str,
}

fn angles(args: Vec<String>) -> String {
    if args.is_empty() {
        String::new()
    } else {
        format!("<{}>", args.join(", "))
    }
}

fn suffix(prefix: &str, value: String) -> String {
    if value.is_empty() {
        value
    } else {
        format!("{prefix}{value}")
    }
}

impl Names<'_> {
    pub fn path(&self, path: &Path) -> String {
        let name = match self.paths.get(&path.id) {
            Some(full) => match full.rsplit_once("::") {
                Some((module, ident)) if module == self.module => ident,
                _ => full,
            },
            None => match path.path.as_str() {
                "alloc::vec::Vec" => "Vec",
                "alloc::string::String" => "String",
                "core::result::Result" => "Result",
                other => other,
            },
        };
        format!("{name}{}", self.args(path.args.as_deref()))
    }

    fn term(&self, term: &Term) -> String {
        match term {
            Term::Type(ty) => self.ty(ty),
            Term::Constant(c) => c.expr.clone(),
        }
    }

    fn args(&self, args: Option<&GenericArgs>) -> String {
        match args {
            None => String::new(),
            Some(GenericArgs::ReturnTypeNotation) => "(..)".into(),
            Some(GenericArgs::Parenthesized { inputs, output }) => {
                format!("({}){}", self.types(inputs), self.output(output))
            }
            Some(GenericArgs::AngleBracketed { args, constraints }) => {
                let mut parts: Vec<_> = args
                    .iter()
                    .map(|arg| match arg {
                        GenericArg::Lifetime(s) => s.clone(),
                        GenericArg::Type(t) => self.ty(t),
                        GenericArg::Const(c) => c.expr.clone(),
                        GenericArg::Infer => "_".into(),
                    })
                    .collect();
                for binding in constraints {
                    let value = match &binding.binding {
                        AssocItemConstraintKind::Equality(t) => format!(" = {}", self.term(t)),
                        AssocItemConstraintKind::Constraint(b) => self.bounds(b),
                    };
                    parts.push(format!(
                        "{}{}{value}",
                        binding.name,
                        self.args(binding.args.as_deref())
                    ));
                }
                angles(parts)
            }
        }
    }

    fn binder(&self, params: &[GenericParamDef]) -> String {
        if params.is_empty() {
            String::new()
        } else {
            format!("for{} ", self.params(params))
        }
    }

    fn bound_list(&self, bounds: &[GenericBound]) -> String {
        bounds
            .iter()
            .map(|b| match b {
                GenericBound::Outlives(l) => l.clone(),
                GenericBound::TraitBound {
                    trait_,
                    generic_params,
                    modifier,
                } => {
                    let modifier = match modifier {
                        TraitBoundModifier::None => "",
                        TraitBoundModifier::Maybe => "?",
                        TraitBoundModifier::MaybeConst => "~const ",
                    };
                    format!(
                        "{}{modifier}{}",
                        self.binder(generic_params),
                        self.path(trait_)
                    )
                }
                GenericBound::Use(args) => format!(
                    "use<{}>",
                    args.iter()
                        .map(|a| match a {
                            PreciseCapturingArg::Lifetime(s) | PreciseCapturingArg::Param(s) =>
                                s.as_str(),
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            })
            .collect::<Vec<_>>()
            .join(" + ")
    }

    pub fn bounds(&self, bounds: &[GenericBound]) -> String {
        suffix(": ", self.bound_list(bounds))
    }

    fn params(&self, params: &[GenericParamDef]) -> String {
        angles(
            params
                .iter()
                .filter_map(|param| {
                    let n = &param.name;
                    Some(match &param.kind {
                        GenericParamDefKind::Lifetime { outlives } => {
                            format!("{n}{}", suffix(": ", outlives.join(" + ")))
                        }
                        GenericParamDefKind::Type {
                            is_synthetic: true, ..
                        } => return None,
                        GenericParamDefKind::Type {
                            bounds, default, ..
                        } => {
                            let default = default.as_ref().map(|t| self.ty(t)).unwrap_or_default();
                            format!("{n}{}{}", self.bounds(bounds), suffix(" = ", default))
                        }
                        GenericParamDefKind::Const { type_, default } => format!(
                            "const {n}: {}{}",
                            self.ty(type_),
                            suffix(" = ", default.clone().unwrap_or_default())
                        ),
                    })
                })
                .collect(),
        )
    }

    pub fn generics(&self, g: &Generics) -> (String, String) {
        let predicates = g
            .where_predicates
            .iter()
            .map(|p| match p {
                WherePredicate::BoundPredicate {
                    type_,
                    bounds,
                    generic_params,
                } => format!(
                    "{}{}{}",
                    self.binder(generic_params),
                    self.ty(type_),
                    self.bounds(bounds)
                ),
                WherePredicate::LifetimePredicate { lifetime, outlives } => {
                    format!("{lifetime}: {}", outlives.join(" + "))
                }
                WherePredicate::EqPredicate { lhs, rhs } => {
                    format!("{} = {}", self.ty(lhs), self.term(rhs))
                }
            })
            .collect::<Vec<_>>();
        (
            self.params(&g.params),
            suffix(" where ", predicates.join(", ")),
        )
    }

    fn types(&self, types: &[Type]) -> String {
        types
            .iter()
            .map(|t| self.ty(t))
            .collect::<Vec<_>>()
            .join(", ")
    }

    pub fn ty(&self, t: &Type) -> String {
        match t {
            Type::ResolvedPath(p) => self.path(p),
            Type::Generic(s) | Type::Primitive(s) => s.clone(),
            Type::Infer => "_".into(),
            Type::BorrowedRef {
                lifetime,
                is_mutable,
                type_,
            } => {
                let life = lifetime
                    .as_ref()
                    .map(|l| format!("{l} "))
                    .unwrap_or_default();
                let modifier = if *is_mutable { "mut " } else { "" };
                format!("&{life}{modifier}{}", self.ty(type_))
            }
            Type::RawPointer { is_mutable, type_ } => format!(
                "*{} {}",
                if *is_mutable { "mut" } else { "const" },
                self.ty(type_)
            ),
            Type::Tuple(ts) => format!(
                "({}{})",
                self.types(ts),
                if ts.len() == 1 { "," } else { "" }
            ),
            Type::Slice(t) => format!("[{}]", self.ty(t)),
            Type::Array { type_, len } => format!("[{}; {len}]", self.ty(type_)),
            Type::ImplTrait(bs) => format!("impl {}", self.bound_list(bs)),
            Type::QualifiedPath {
                self_type,
                trait_,
                name,
                args,
            } => {
                let mut base = self.ty(self_type);
                if let Some(tr) = trait_.as_ref().filter(|tr| !tr.path.is_empty()) {
                    base = format!("<{base} as {}>", self.path(tr));
                }
                format!("{base}::{name}{}", self.args(args.as_deref()))
            }
            Type::FunctionPointer(fp) => format!(
                "{}{}fn({}){}",
                self.binder(&fp.generic_params),
                header(&fp.header),
                self.types(
                    &fp.sig
                        .inputs
                        .iter()
                        .map(|(_, t)| t.clone())
                        .collect::<Vec<_>>()
                ),
                self.output(&fp.sig.output)
            ),
            Type::DynTrait(d) => {
                let mut parts = d
                    .traits
                    .iter()
                    .map(|t| format!("{}{}", self.binder(&t.generic_params), self.path(&t.trait_)))
                    .collect::<Vec<_>>();
                parts.extend(d.lifetime.iter().cloned());
                format!("dyn {}", parts.join(" + "))
            }
            Type::Pat {
                type_,
                __pat_unstable_do_not_use: pat,
            } => format!("{} is {pat}", self.ty(type_)),
        }
    }

    fn output(&self, t: &Option<Type>) -> String {
        t.as_ref()
            .map(|t| format!(" -> {}", self.ty(t)))
            .unwrap_or_default()
    }

    pub fn function(&self, vis: &str, name: &str, f: &Function) -> String {
        let (params, conditions) = self.generics(&f.generics);
        let start = format!("{vis}{}fn {name}{params}(", header(&f.header));
        let mut args = f
            .sig
            .inputs
            .iter()
            .map(|(label, t)| {
                let ty = self.ty(t);
                if label == "self"
                    && (ty == "Self" || ty.starts_with('&'))
                    && let Some(prefix) = ty.strip_suffix("Self")
                {
                    return format!("{prefix}self");
                }
                format!("{label}: {ty}")
            })
            .collect::<Vec<_>>();
        if f.sig.is_c_variadic {
            args.push("...".into());
        }
        let end = format!("){}{conditions};", self.output(&f.sig.output));
        let line = format!("{start}{}{end}", args.join(", "));
        if line.len() <= 96 || args.is_empty() {
            line
        } else {
            format!("{start}\n    {},\n{end}", args.join(",\n    "))
        }
    }
}

fn header(h: &FunctionHeader) -> String {
    let mut out = String::new();
    if h.is_const {
        out.push_str("const ");
    }
    if h.is_async {
        out.push_str("async ");
    }
    if h.is_unsafe {
        out.push_str("unsafe ");
    }
    let (abi, unwind) = match &h.abi {
        Abi::Rust => return out,
        Abi::C { unwind } => ("C", *unwind),
        Abi::Cdecl { unwind } => ("cdecl", *unwind),
        Abi::Stdcall { unwind } => ("stdcall", *unwind),
        Abi::Fastcall { unwind } => ("fastcall", *unwind),
        Abi::Aapcs { unwind } => ("aapcs", *unwind),
        Abi::Win64 { unwind } => ("win64", *unwind),
        Abi::SysV64 { unwind } => ("sysv64", *unwind),
        Abi::System { unwind } => ("system", *unwind),
        Abi::Other(s) => (s.as_str(), false),
    };
    let suffix = if unwind { "-unwind" } else { "" };
    format!("{out}extern \"{abi}{suffix}\" ")
}
