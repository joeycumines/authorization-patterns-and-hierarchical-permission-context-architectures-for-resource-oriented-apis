//! Request bodies on the wire: well formed ones in several spellings, ones
//! with a few changes, and HTTP requests for the same messages.

use super::api::{Api, Request, call, wire};
use super::policy::open_server;
use super::{option, schema};
use crate::trace::Session;
use crate::trace::choices::Choices;
use crate::trace::val::{Val, con, text};
use authz::request::Encoding;

fn with_server(
    choices: &mut Choices<'_>,
    session: &mut Session,
    turn: impl Fn(&mut Choices<'_>, &mut Session, &Api, &Val),
) {
    let mut made = None;
    let api = schema::any(choices, 2, &mut made);
    let pin = open_server(session, api).expect("a policy for everything is accepted");
    for _ in 0..12 {
        turn(choices, session, api, &pin);
        if choices.is_empty() {
            return;
        }
    }
}

fn authorize(session: &mut Session, pin: &Val, call: Val) -> Val {
    let step = session.call("server::Pin::authorize", [pin.clone(), call]);
    session.saw(format!("read/{}", step.outcome()));
    step
}

/// A reply with each set of populated or selected fields in one order. They
/// are listed as the body had them, which means nothing.
fn in_order(value: &Val) -> Val {
    let sorted = |value: &Val| match value {
        Val::List(items) => {
            let mut items = items.clone();
            items.sort_by_key(Val::to_string);
            Val::List(items)
        }
        other => other.clone(),
    };
    match value {
        Val::Con(name, parts) => {
            let mut parts: Vec<Val> = parts.iter().map(in_order).collect();
            if name == "WriteSelection" {
                if let Val::Con(_, populated) = &mut parts[2] {
                    populated
                        .iter_mut()
                        .for_each(|paths| *paths = sorted(paths));
                }
                parts[6] = sorted(&parts[6]);
            }
            Val::Con(name.clone(), parts)
        }
        Val::List(items) => Val::List(items.iter().map(in_order).collect()),
        other => other.clone(),
    }
}

/// A message with one mistake, or one surprise that is allowed.
fn damaged(choices: &mut Choices<'_>, body: &[u8], depth: usize) -> Vec<u8> {
    let mut fields: Vec<Vec<u8>> = Vec::new();
    for (number, value) in wire::fields(body) {
        let mut field = Vec::new();
        match value {
            wire::Value::Number(value) => wire::put_number(number, value, &mut field),
            wire::Value::Raw(kind, value) => {
                wire::put_tag(number, kind, &mut field);
                field.extend(value);
            }
            wire::Value::Bytes(value) => {
                let nested = depth < 3 && choices.rarely(3);
                let value = if nested {
                    damaged(choices, value, depth + 1)
                } else {
                    value.to_vec()
                };
                wire::put_bytes(number, &value, &mut field);
            }
        }
        fields.push(field);
    }
    let at = choices.below(fields.len() + 1);
    let mut extra = Vec::new();
    let number = choices.pick(&[1, 2, 3, 4, 15, 16, 99, 536_870_911]);
    let tag = (number as u8 & 15) << 3;
    match choices.below(12) {
        0 if at < fields.len() => extra = fields[at].clone(),
        1 if at < fields.len() => drop(fields.remove(at)),
        2 => {
            let value = choices.pick(&[0, 1, 2, u64::MAX, 1 << 31, 1 << 63]);
            wire::put_number(number, value, &mut extra);
        }
        3 => wire::put_bytes(number, choices.bytes(6), &mut extra),
        // A 32-bit and a 64-bit value, and one that is cut short.
        4 => extra = vec![tag | 5, 1, 2, 3, 4],
        5 => extra = vec![tag | 1, 1, 2, 3, 4, 5, 6, 7, 8],
        6 => extra = vec![tag | 1, 1, 2, 3],
        // Groups: closed, open, and closed by another number.
        7 => {
            extra = vec![tag | 3];
            wire::put_number(7, 1, &mut extra);
            let end = if choices.rarely(4) { tag ^ 8 } else { tag };
            if !choices.rarely(4) {
                extra.push(end | 4);
            }
        }
        // Tags and lengths that are longer than they have to be.
        8 => extra = vec![0x8a, 0x80, 0x00, 1, b'x'],
        9 => extra = vec![0x0a, 0x81, 0x80, 0x00, b'x'],
        10 => extra = vec![0xff; 1 + choices.below(11)],
        _ => {
            let odd: &[&[u8]] = &[
                &[0x00, 0x01],
                &[0x06],
                &[0x07, 0x01],
                &[0x0a, 0x05, b'x'],
                &[0x04],
            ];
            extra = choices.pick(odd).to_vec();
        }
    }
    fields.insert(at.min(fields.len()), extra);
    fields.concat()
}

fn damaged_json(choices: &mut Choices<'_>, json: &str) -> Vec<u8> {
    const PIECES: &[&str] = &[
        "null",
        "true",
        "1",
        "-1",
        "1.0",
        "1e0",
        "10e-1",
        "1.5",
        "01",
        "\"1\"",
        "\"\"",
        "{}",
        "[]",
        "[null]",
        ",",
        ":",
        "\"x\":1",
        "\"name\":\"x\"",
        ",\"name\":null",
        "\\u0041",
        "\\ud83d\\ude00",
        "\\ud800",
        "\\/",
        "\"@type\":\"\"",
        "\u{e9}",
        "\u{0}",
        "2147483648",
        "\"9223372036854775808\"",
        "NaN",
        "\"NaN\"",
        " ",
    ];
    let mut out = json.as_bytes().to_vec();
    for _ in 0..1 + choices.below(2) {
        // Structure is where most mistakes are.
        let edges: Vec<usize> = (0..out.len())
            .filter(|&at| b"{}[]:,\"".contains(&out[at]))
            .collect();
        let at = if edges.is_empty() {
            0
        } else {
            choices.pick(&edges) + choices.below(2)
        };
        let end = if choices.rarely(2) {
            edges.iter().copied().find(|&edge| edge > at).unwrap_or(at)
        } else {
            at
        };
        match choices.below(8) {
            0 if at < out.len() => out[at] = choices.byte(),
            1 => out.truncate(at),
            2 => {
                let copy = out[at..end].to_vec();
                out.splice(at..at, copy);
            }
            3 => drop(out.drain(at..end)),
            _ => drop(out.splice(at..end, choices.pick(PIECES).bytes())),
        }
    }
    out
}

/// Read one message in both encodings, which must say the same.
pub fn compared(session: &mut Session, pin: &Val, request: &Request) {
    let [binary, json] = [Encoding::Protobuf, Encoding::ProtoJson]
        .map(|encoding| in_order(&authorize(session, pin, request.call(encoding))));
    binary.assert_same(
        &json,
        format_args!("the encodings of {} differ", request.json),
    );
}

/// Read a message as it is, in another spelling and with mistakes.
pub fn body(
    choices: &mut Choices<'_>,
    session: &mut Session,
    pin: &Val,
    request: &Request,
    encoding: Encoding,
    is_partial: bool,
) {
    if matches!(encoding, Encoding::ProtoJson) && !request.has_both_forms {
        return;
    }
    let whole = request.call(encoding);
    let (constructor, content) = match encoding {
        Encoding::Protobuf => ("protobuf", request.protobuf.clone()),
        Encoding::ProtoJson => ("proto_json", request.json.clone().into_bytes()),
    };
    let args = [text(&request.rpc), Val::Bytes(content)];
    let made = session.call(&format!("request::Call::{constructor}"), args);
    assert_eq!(made, whole, "a constructor makes another call");
    session.call("request::Call::Clone::clone", [made.clone()]);
    let owned = session.call("request::Call::to_encoded", [made]);
    let copy = session.call("request::EncodedCall::Clone::clone", [owned.clone()]);
    assert_eq!(copy, owned, "a copy is another call");
    let plain = authorize(session, pin, whole);
    let respelled = request.respelled(choices, encoding);
    let same = authorize(session, pin, respelled.clone());
    in_order(&plain).assert_same(
        &in_order(&same),
        format_args!("{respelled} is read differently"),
    );
    if let Some([_, _, Val::Bytes(body)]) = respelled.args("Call")
        && body.windows(2).any(|pair| pair == b"\\u")
    {
        session.saw(format!("escaped/{}", same.outcome()));
    }
    // An item whose mask contradicts the one of its batch is not written.
    if request.has_two_masks() && !is_partial {
        assert_ne!(plain.outcome(), "Ready", "{} has two masks", request.json);
        session.saw(format!("two masks/{}", plain.outcome()));
    }
    for _ in 0..3 {
        let body = match encoding {
            Encoding::Protobuf => damaged(choices, &request.protobuf, 0),
            Encoding::ProtoJson => damaged_json(choices, &request.json),
        };
        authorize(session, pin, call(&request.rpc, encoding, body));
    }
}

fn any_body(
    choices: &mut Choices<'_>,
    session: &mut Session,
    api: &Api,
    pin: &Val,
    encoding: Encoding,
) {
    let request = api.request(choices);
    let is_partial = api.may_be_partial(&request.rpc);
    body(choices, session, pin, &request, encoding, is_partial);
}

pub fn binary(choices: &mut Choices<'_>, session: &mut Session) {
    with_server(choices, session, |choices, session, api, pin| {
        any_body(choices, session, api, pin, Encoding::Protobuf);
    });
}

pub fn json(choices: &mut Choices<'_>, session: &mut Session) {
    with_server(choices, session, |choices, session, api, pin| {
        any_body(choices, session, api, pin, Encoding::ProtoJson);
    });
}

/// Change a few characters of a target or a template.
fn altered(choices: &mut Choices<'_>, source: &str) -> String {
    const PIECES: &[&str] = &[
        "/", "?", "&", "=", "%2F", "%", "%zz", "%25", "..", ".", "*", "**", "{", "}", "{name}",
        ":", ":act", "+", "%C3%A9", "%FF", "name=x", "x", "\u{e9}", "#", "//",
    ];
    let mut chars: Vec<String> = source.chars().map(String::from).collect();
    for _ in 0..1 + choices.below(2) {
        let at = choices.below(chars.len() + 1);
        if choices.rarely(3) && at < chars.len() {
            chars.remove(at);
        } else {
            chars.insert(at, choices.pick(PIECES).into());
        }
    }
    chars.concat()
}

const HEADERS: &[(&str, &str)] = &[
    ("Min-Snapshot-Token", "v1:a:1:0"),
    ("descriptor_etag", "\"e1\""),
    ("Descriptor-Etag", "a,b"),
    ("X-Other", "a,b"),
    ("Bad Name", "x"),
    ("", "x"),
    ("min-snapshot-token", "a\nb"),
    ("Authorization", "\u{e9}"),
];

/// Send a message over HTTP, by its own route and by altered ones.
pub fn route(choices: &mut Choices<'_>, session: &mut Session, pin: &Val, request: &Request) {
    let http = request.http(choices);
    let template = if choices.rarely(2) {
        altered(choices, &http.template)
    } else {
        http.template.clone()
    };
    let rpc = if choices.rarely(24) {
        "missing"
    } else {
        &request.rpc
    };
    let mapping = if choices.rarely(16) {
        Some(choices.pick(&["missing", "name", "*", ""]))
    } else {
        http.body.as_deref()
    };
    // This route can carry this request.
    let fits = http.exact
        && template == http.template
        && rpc == request.rpc
        && mapping == http.body.as_deref();
    let Some([server, ..]) = pin.args("server::Server::pin") else {
        panic!("a pin is a call")
    };
    let catalog = con(
        "store::Store::catalog",
        [con("server::Server::store", [server.clone()])],
    );
    let args = [
        catalog,
        text(rpc),
        con(http.verb, []),
        text(&template),
        option(mapping),
    ];
    let made = session.call("request::gateway::Gateway::new", args.clone());
    session.saw(format!("route/{}", made.outcome()));
    if made.args("Ok").is_none() {
        assert!(!fits, "{template} is refused: {made}");
        return;
    }
    let gateway = con("request::gateway::Gateway::new", args);
    for turn in 0..3 {
        let intact = turn == 0;
        let verb = if intact {
            http.verb
        } else {
            choices.usually(&[http.verb, "Get", "Post"])
        };
        let target = if intact || choices.rarely(3) {
            http.target.clone()
        } else {
            altered(choices, &http.target)
        };
        let content = if intact || choices.rarely(2) {
            http.content.clone()
        } else {
            damaged_json(choices, &String::from_utf8_lossy(&http.content))
        };
        let headers = if intact {
            Vec::new()
        } else {
            choices.list(2, |choices| choices.pick(HEADERS))
        };
        let headers = headers
            .iter()
            .map(|(name, value)| con("pair", [text(name), text(value)]));
        let args = [
            gateway.clone(),
            con(verb, []),
            text(&target),
            Val::Bytes(content),
            Val::List(headers.collect()),
        ];
        let normal = session.call("request::gateway::Gateway::normalize", args);
        session.saw(format!("normalize/{}", normal.outcome()));
        let direct =
            (intact && fits).then(|| authorize(session, pin, request.call(Encoding::ProtoJson)));
        let Some([normal]) = normal.args("Ok") else {
            // A message that no reader accepts is refused here as well.
            if let Some(direct) = direct {
                assert!(
                    direct.args("Err").is_some(),
                    "{target} is refused: {normal}"
                );
            }
            continue;
        };
        let Some([call, _]) = normal.args("GatewayRequest") else {
            panic!("a target becomes a request")
        };
        session.call("request::EncodedCall::as_call", [call.clone()]);
        let borrowed = con("request::EncodedCall::as_call", [call.clone()]);
        let read = authorize(session, pin, borrowed);
        if let Some(direct) = direct {
            in_order(&read).assert_same(
                &in_order(&direct),
                format_args!("{target} and {} are read differently", request.json),
            );
        }
    }
}

pub fn gateway(choices: &mut Choices<'_>, session: &mut Session) {
    with_server(choices, session, |choices, session, api, pin| {
        let request = api.request(choices);
        route(choices, session, pin, &request);
    });
}
