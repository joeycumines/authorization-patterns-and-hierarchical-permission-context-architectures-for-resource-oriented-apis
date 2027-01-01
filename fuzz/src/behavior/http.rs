//! Requests in the form that `google.api.http` gives them.

use super::message::MASK;
use super::schema::{Kind, Rpc, Schema};
use serde_json::{Map, Value, json};

/// Returns nothing for a request that has no such form.
pub fn request(schema: &Schema, rpc: &Rpc, tree: &Value) -> Option<Value> {
    let mut rest = tree.as_object()?.clone();
    let (before, variable) = rpc.path.split_once('{')?;
    let (variable, after) = variable.split_once('}')?;
    let (field, template) = variable.split_once('=')?;
    let name = take(&mut rest, field)?;
    let name = name.as_str()?;
    let fits = name.split('/').count() == template.split('/').count()
        && name
            .split('/')
            .zip(template.split('/'))
            .all(|(part, wanted)| {
                // Clients and proxies take "." and ".." for steps in a path.
                !["", ".", ".."].contains(&part) && (wanted == "*" || wanted == part)
            });
    if !fits {
        return None;
    }
    // Not every ProtoJSON reader takes a path other than of fields.
    if !rpc.body.is_empty() && rest.iter().any(|(_, value)| has_odd_mask(value)) {
        return None;
    }
    let mut path = format!("{before}{}{after}", escaped(name, true));
    let mut body = String::new();
    match rpc.body.as_str() {
        "" => {}
        "*" => {
            body = schema
                .json(&rpc.input, &Value::Object(std::mem::take(&mut rest)))
                .to_string()
        }
        field => {
            let value = rest.remove(field)?;
            let fields = &schema.messages[&rpc.input].fields;
            let Kind::Message(name) = &fields.iter().find(|one| one.name == field)?.kind else {
                return None;
            };
            body = schema.json(name, &value).to_string();
        }
    }
    let mut parameters = Vec::new();
    for field in &schema.messages[&rpc.input].fields {
        let Some(value) = rest.get(&field.name) else {
            continue;
        };
        let values = match (&field.kind, value) {
            (Kind::Message(name), value) if name == MASK => {
                // An empty path would read as if there were none.
                let paths = value["paths"].as_array()?;
                if paths.iter().any(|path| path == "") {
                    return None;
                }
                vec![schema.json(name, value)]
            }
            (Kind::Message(_), _) => return None,
            (_, Value::Array(values)) => values.clone(),
            (_, value) => vec![value.clone()],
        };
        for value in values {
            let value = value
                .as_str()
                .map_or_else(|| value.to_string(), String::from);
            parameters.push(format!("{}={}", field.name, escaped(&value, false)));
        }
    }
    if !parameters.is_empty() {
        path = format!("{path}?{}", parameters.join("&"));
    }
    Some(json!({ "verb": rpc.verb, "path": path, "body": body }))
}

/// Whether there is a mask in a message below this one that names anything but
/// fields.
fn has_odd_mask(tree: &Value) -> bool {
    let is_plain = |path: &str| {
        !path.split('.').any(str::is_empty)
            && path
                .chars()
                .all(|c| c.is_ascii_lowercase() || c == '_' || c == '.')
    };
    match tree {
        Value::Array(values) => values.iter().any(has_odd_mask),
        Value::Object(fields) => fields.iter().any(|(name, value)| {
            let mut paths = value["paths"].as_array().into_iter().flatten();
            name == "update_mask" && paths.any(|path| !path.as_str().is_some_and(is_plain))
                || has_odd_mask(value)
        }),
        _ => false,
    }
}

/// Takes the field at a path such as `book.name` out of a message.
fn take(tree: &mut Map<String, Value>, path: &str) -> Option<Value> {
    match path.split_once('.') {
        None => tree.remove(path),
        Some((field, rest)) => take(tree.get_mut(field)?.as_object_mut()?, rest),
    }
}

fn escaped(text: &str, keeps_slash: bool) -> String {
    let mut out = String::new();
    for byte in text.bytes() {
        if byte.is_ascii_alphanumeric() || b"-._~".contains(&byte) || keeps_slash && byte == b'/' {
            out.push(byte.into());
        } else {
            out.push_str(&format!("%{byte:02X}"));
        }
    }
    out
}

/// The code of `google.rpc.Code` with this name, and its HTTP status.
pub fn code(name: &str) -> Option<(i64, i64)> {
    const CODES: [(&str, i64, i64); 13] = [
        ("INVALID_ARGUMENT", 3, 400),
        ("DEADLINE_EXCEEDED", 4, 504),
        ("NOT_FOUND", 5, 404),
        ("ALREADY_EXISTS", 6, 409),
        ("PERMISSION_DENIED", 7, 403),
        ("RESOURCE_EXHAUSTED", 8, 429),
        ("FAILED_PRECONDITION", 9, 400),
        ("ABORTED", 10, 409),
        ("OUT_OF_RANGE", 11, 400),
        ("UNIMPLEMENTED", 12, 501),
        ("INTERNAL", 13, 500),
        ("UNAVAILABLE", 14, 503),
        ("UNAUTHENTICATED", 16, 401),
    ];
    CODES
        .iter()
        .find(|(known, ..)| *known == name)
        .map(|(_, code, status)| (*code, *status))
}
