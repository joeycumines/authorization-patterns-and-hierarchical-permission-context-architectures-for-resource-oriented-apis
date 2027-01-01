//! Makes a case smaller for as long as something goes wrong in it.

use serde_json::Value;

/// Leaves out one part after another, those near the root first, and keeps what
/// is `still` wrong.
pub fn shrink(case: Value, still: &mut dyn FnMut(&Value) -> bool) -> Value {
    let mut case = case;
    loop {
        let mut paths = Vec::new();
        parts(&case, String::new(), &mut paths);
        // What is close to the root holds the most.
        paths.sort_by_key(|path| (path.matches('/').count(), path.len()));
        let before = case.clone();
        for path in paths {
            // An earlier step can have taken it along.
            if let Some(smaller) = without(&case, &path)
                && still(&smaller)
            {
                case = smaller;
            }
        }
        if case == before {
            return case;
        }
    }
}

/// The JSON pointers of all that can be left out, from the end of each list.
fn parts(value: &Value, path: String, out: &mut Vec<String>) {
    match value {
        Value::Array(values) => {
            for (index, value) in values.iter().enumerate().rev() {
                let path = format!("{path}/{index}");
                parts(value, path.clone(), out);
                out.push(path);
            }
        }
        Value::Object(fields) => {
            for (field, value) in fields {
                let path = format!("{path}/{}", field.replace('~', "~0").replace('/', "~1"));
                parts(value, path.clone(), out);
                out.push(path);
            }
        }
        _ => {}
    }
}

fn without(case: &Value, path: &str) -> Option<Value> {
    case.pointer(path)?;
    let mut case = case.clone();
    let (parent, last) = path.rsplit_once('/')?;
    if ["caller", "subject", "lifetime", "message", "method", "path"].contains(&last) {
        return None; // No peer could make a credential or a request without these.
    }
    match case.pointer_mut(parent)? {
        Value::Array(values) => drop(values.remove(last.parse().ok()?)),
        Value::Object(fields) => drop(fields.remove(&last.replace("~1", "/").replace("~0", "~"))),
        _ => return None,
    }
    Some(case)
}
