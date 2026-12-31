//! What Buf and a check plugin say to each other: [PluginRPC], which runs the
//! plugin once for each call, and `buf.plugin.check.v1.CheckService`.
//!
//! [PluginRPC]: https://github.com/pluginrpc/pluginrpc

use crate::check::{self, Finding, Options, RULES};
use crate::image::{File, Image, Location};
use prost::Message;
use std::io::{self, Read, Write};

const SERVICE: &str = "/buf.plugin.check.v1.CheckService";

const INVALID_ARGUMENT: i32 = 3;
const UNIMPLEMENTED: i32 = 12;

/// Every rule is in this category, so that `use` can name them together.
const CATEGORY: &str = "AUTHZ";

#[derive(Clone, PartialEq, Message)]
struct Spec {
    #[prost(message, repeated, tag = "1")]
    procedures: Vec<Procedure>,
}

#[derive(Clone, PartialEq, Message)]
struct Procedure {
    #[prost(string, tag = "1")]
    path: String,
}

#[derive(Clone, PartialEq, Message)]
struct Request {
    #[prost(message, optional, tag = "1")]
    value: Option<prost_types::Any>,
}

#[derive(Clone, PartialEq, Message)]
struct Response {
    #[prost(message, optional, tag = "1")]
    value: Option<prost_types::Any>,
    #[prost(message, optional, tag = "2")]
    error: Option<Failure>,
}

#[derive(Clone, PartialEq, Message)]
struct Failure {
    #[prost(int32, tag = "1")]
    code: i32,
    #[prost(string, tag = "2")]
    message: String,
}

#[derive(Clone, PartialEq, Message)]
struct CheckRequest {
    #[prost(message, repeated, tag = "1")]
    files: Vec<FileDescriptor>,
    #[prost(message, repeated, tag = "2")]
    against_files: Vec<FileDescriptor>,
    #[prost(message, repeated, tag = "3")]
    options: Vec<CheckOption>,
    #[prost(string, repeated, tag = "4")]
    rule_ids: Vec<String>,
}

#[derive(Clone, PartialEq, Message)]
struct FileDescriptor {
    /// Kept as bytes, because a decoded one would lose the options that it
    /// does not know.
    #[prost(bytes = "vec", tag = "1")]
    descriptor: Vec<u8>,
    #[prost(bool, tag = "2")]
    is_import: bool,
}

#[derive(Clone, PartialEq, Message)]
struct CheckOption {
    #[prost(string, tag = "1")]
    key: String,
    #[prost(message, optional, tag = "2")]
    value: Option<CheckValue>,
}

/// `buf.plugin.option.v1.Value`. Only texts are read.
#[derive(Clone, PartialEq, Message)]
struct CheckValue {
    #[prost(string, optional, tag = "4")]
    text: Option<String>,
}

#[derive(Clone, PartialEq, Message)]
struct CheckResponse {
    #[prost(message, repeated, tag = "1")]
    annotations: Vec<Annotation>,
}

#[derive(Clone, PartialEq, Message)]
struct Annotation {
    #[prost(string, tag = "1")]
    rule_id: String,
    #[prost(string, tag = "2")]
    message: String,
    #[prost(message, optional, tag = "3")]
    location: Option<FileLocation>,
    #[prost(message, optional, tag = "4")]
    against_location: Option<FileLocation>,
}

#[derive(Clone, PartialEq, Message)]
struct FileLocation {
    #[prost(string, tag = "1")]
    file_name: String,
    #[prost(int32, repeated, tag = "2")]
    source_path: Vec<i32>,
}

#[derive(Clone, PartialEq, Message)]
struct ListRulesResponse {
    #[prost(message, repeated, tag = "2")]
    rules: Vec<RuleInfo>,
}

#[derive(Clone, PartialEq, Message)]
struct RuleInfo {
    #[prost(string, tag = "1")]
    id: String,
    #[prost(string, repeated, tag = "2")]
    category_ids: Vec<String>,
    #[prost(bool, tag = "3")]
    default: bool,
    #[prost(string, tag = "4")]
    purpose: String,
    /// `RuleType`: 1 is lint, 2 is breaking.
    #[prost(int32, tag = "5")]
    kind: i32,
}

#[derive(Clone, PartialEq, Message)]
struct ListCategoriesResponse {
    #[prost(message, repeated, tag = "2")]
    categories: Vec<CategoryInfo>,
}

#[derive(Clone, PartialEq, Message)]
struct CategoryInfo {
    #[prost(string, tag = "1")]
    id: String,
    #[prost(string, tag = "2")]
    purpose: String,
}

fn failure(code: i32, message: impl Into<String>) -> Failure {
    Failure {
        code,
        message: message.into(),
    }
}

/// Whether these arguments are a call of Buf's.
pub fn is_call(args: &[String]) -> bool {
    let known = |arg: &String| arg == "--protocol" || arg == "--spec" || arg.starts_with('/');
    args.first().is_some_and(known)
}

/// Answer one call.
pub fn serve(args: &[String], mut input: impl Read, mut output: impl Write) -> io::Result<()> {
    if args.iter().any(|arg| arg == "--protocol") {
        return output.write_all(b"1\n");
    }
    if args.iter().any(|arg| arg == "--spec") {
        let procedures = ["Check", "ListRules", "ListCategories"]
            .map(|method| Procedure {
                path: format!("{SERVICE}/{method}"),
            })
            .into();
        return output.write_all(&Spec { procedures }.encode_to_vec());
    }
    if let Some(place) = args.iter().position(|arg| arg == "--format")
        && args.get(place + 1).is_none_or(|format| format != "binary")
    {
        return Err(io::Error::other("only the binary format is supported"));
    }
    let mut request = Vec::new();
    input.read_to_end(&mut request)?;
    let response = match call(&args[0], &request) {
        Ok(value) => Response {
            value: Some(value),
            error: None,
        },
        Err(error) => Response {
            value: None,
            error: Some(error),
        },
    };
    output.write_all(&response.encode_to_vec())
}

fn call(path: &str, request: &[u8]) -> Result<prost_types::Any, Failure> {
    let malformed = |error: prost::DecodeError| failure(INVALID_ARGUMENT, error.to_string());
    let request = Request::decode(request).map_err(malformed)?;
    let request = request.value.unwrap_or_default().value;
    let (name, value) = match path.strip_prefix(SERVICE) {
        Some("/Check") => {
            let request = CheckRequest::decode(&request[..]).map_err(malformed)?;
            ("CheckResponse", check(request)?.encode_to_vec())
        }
        Some("/ListRules") => ("ListRulesResponse", list_rules().encode_to_vec()),
        Some("/ListCategories") => {
            let categories = vec![CategoryInfo {
                id: CATEGORY.to_owned(),
                purpose: "Checks the authorization declarations of RPCs.".to_owned(),
            }];
            let response = ListCategoriesResponse { categories };
            ("ListCategoriesResponse", response.encode_to_vec())
        }
        _ => return Err(failure(UNIMPLEMENTED, format!("unknown procedure {path}"))),
    };
    Ok(prost_types::Any {
        type_url: format!("type.googleapis.com/buf.plugin.check.v1.{name}"),
        value,
    })
}

fn list_rules() -> ListRulesResponse {
    let rules = RULES.iter().map(|rule| RuleInfo {
        id: rule.id.to_owned(),
        category_ids: vec![CATEGORY.to_owned()],
        default: true,
        purpose: rule.purpose.to_owned(),
        kind: if rule.breaking { 2 } else { 1 },
    });
    ListRulesResponse {
        rules: rules.collect(),
    }
}

fn read_options(options: Vec<CheckOption>) -> Result<Options, Failure> {
    let mut read = Options::default();
    for option in options {
        let text = option.value.and_then(|value| value.text);
        match (option.key.as_str(), text) {
            ("option_package", Some(package)) => read.package = package,
            ("option_package", None) => {
                return Err(failure(
                    INVALID_ARGUMENT,
                    "option_package must be the name of a package, such as authz.v1",
                ));
            }
            (key, _) => {
                let message = format!("unknown option {key}; there is only option_package");
                return Err(failure(INVALID_ARGUMENT, message));
            }
        }
    }
    Ok(read)
}

fn read_files(files: Vec<FileDescriptor>, options: &Options) -> Result<Image, Failure> {
    let files = files.into_iter().map(|file| File {
        descriptor: file.descriptor,
        is_import: file.is_import,
    });
    Image::read(files.collect(), &options.package)
        .map_err(|error| failure(INVALID_ARGUMENT, error.to_string()))
}

fn check(request: CheckRequest) -> Result<CheckResponse, Failure> {
    let options = read_options(request.options)?;
    let now = read_files(request.files, &options)?;
    let before = read_files(request.against_files, &options)?;
    let mut annotations = Vec::new();
    for rule in RULES {
        if !request.rule_ids.is_empty() && !request.rule_ids.iter().any(|id| id == rule.id) {
            continue;
        }
        for found in check::run(rule, &now, &before) {
            annotations.push(annotate(rule.id, found));
        }
    }
    Ok(CheckResponse { annotations })
}

fn annotate(rule_id: &str, found: Finding) -> Annotation {
    let locate = |location: Location| FileLocation {
        file_name: location.file,
        source_path: location.path,
    };
    Annotation {
        rule_id: rule_id.to_owned(),
        message: found.message,
        location: found.now.map(locate),
        against_location: found.before.map(locate),
    }
}
