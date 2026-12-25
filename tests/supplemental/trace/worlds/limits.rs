//! Inputs of a chosen size, for each limit in the README. The same sizes run
//! on the crate alone, and then on its peers.

use super::api::{fixtures, wire};
use super::policy::open_server;
use super::schema::{TEXT, define, field, message};
use super::{deadline, option};
use crate::trace::Session;
use crate::trace::codec::val;
use crate::trace::val::{Val, con, text};
use authz::Name;
use authz::client::Retention;
use authz::context::Profile;
use authz::request::Encoding;

/// One limit on the size of an input.
pub struct Limit {
    pub name: &'static str,
    /// The size of the largest input that is read.
    pub most: usize,
    /// What an input of one more comes to.
    refusal: &'static str,
    /// Give a call an input of some size.
    run: fn(&mut Session, usize) -> Val,
}

impl Limit {
    /// The largest inputs that are read, and the smallest that is not.
    pub fn sizes(&self) -> [usize; 3] {
        [self.most - 1, self.most, self.most + 1]
    }

    /// The trace for an input of some size. A limit in the wrong place panics.
    pub fn explore(&self, size: usize) -> Session {
        let mut session = Session::default();
        let value = (self.run)(&mut session, size);
        let refusal = value.args("Err").map(|_| value.outcome());
        let expected = (size > self.most).then_some(self.refusal);
        assert_eq!(refusal, expected, "{} of size {size}", self.name);
        session
    }
}

const MESSAGE: usize = 4_194_304;
const DENIED: &str = "PermissionDenied";
/// A mask that is too long is an invalid one, which only a caller who may
/// write every field learns.
const INVALID: &str = "InvalidArgument";

pub const LIMITS: &[Limit] = &[
    limit("name.bytes", 65_536, "TooLong", |session, size| {
        let path = cat([bytes("a/"), repeat(size - 2, "b")]);
        session.call("name::Name::parse", [path])
    }),
    limit("name.segments", 256, "TooManySegments", |session, size| {
        let path = cat([bytes("a"), repeat(size - 1, "/a")]);
        session.call("name::Name::parse", [path])
    }),
    limit("pattern.bytes", 65_536, "TooLong", |session, size| {
        // A variable counts as one byte, which is the least it can match.
        let pattern = cat([repeat(size - 2, "a"), bytes("/{b}")]);
        session.call("domain::Pattern::parse", [pattern])
    }),
    limit("pattern.segments", 256, "TooLong", |session, size| {
        let segment = |index: usize| match index % 2 {
            0 => "a".to_owned(),
            _ => format!("{{v{index}}}"),
        };
        let segments: Vec<String> = (0..size).map(segment).collect();
        session.call("domain::Pattern::parse", [text(&segments.join("/"))])
    }),
    limit(
        "descriptors.bytes",
        16_777_216,
        "TooLarge",
        |session, size| {
            // A set can carry fields that its reader does not know.
            let (name, suite) = crate::trace::val::fixture(SUITE).expect("a listed fixture");
            let more = filled(size - suite.len(), Vec::new(), 15);
            interpret(session, cat([Val::File(name), more]))
        },
    ),
    limit("descriptors.nesting", 64, "TooDeep", |session, size| {
        let mut nested = message().text(1, "M");
        for _ in 1..size {
            nested = message().text(1, "M").message(3, &nested);
        }
        with_messages(session, &[nested])
    }),
    limit(
        "descriptors.fields",
        4096,
        "TooManyFields",
        |session, size| {
            let fields = (1..=size as u32)
                .map(|number| field(&format!("f{number}"), number, TEXT, false, ""));
            with_messages(session, &[define("Wide", fields.collect())])
        },
    ),
    limit(
        "descriptors.resources",
        2048,
        "TooManyResources",
        |session, size| {
            // The service has one of its own.
            let resources = (1..size).map(|index| resource(index, 1));
            with_messages(session, &resources.collect::<Vec<_>>())
        },
    ),
    limit(
        "descriptors.patterns",
        64,
        "TooManyPatterns",
        |session, size| with_messages(session, &[resource(1, size)]),
    ),
    limit("request.bytes", MESSAGE, DENIED, |session, size| {
        let body = filled(size, name_field(), NOTE);
        authorize(session, "GetWidget", Encoding::Protobuf, body)
    }),
    limit("request.json_bytes", MESSAGE, DENIED, |session, size| {
        let start = format!("{{\"name\":\"{WIDGET}\",\"note\":\"");
        let letters = repeat(size - start.len() - 2, "a");
        let body = cat([bytes(&start), letters, bytes("\"}")]);
        authorize(session, "GetWidget", Encoding::ProtoJson, body)
    }),
    limit("request.batch", 1000, DENIED, |session, size| {
        // A batch cannot ask for one resource twice.
        let items: Vec<_> = widgets(size).map(|name| message().text(1, &name)).collect();
        let body = Val::Bytes(message().each(1, &items).0);
        authorize(session, "BatchGetWidgets", Encoding::Protobuf, body)
    }),
    limit("request.json_batch", 1000, DENIED, |session, size| {
        let items: Vec<String> = widgets(size)
            .map(|name| format!("{{\"name\":\"{name}\"}}"))
            .collect();
        let body = text(&format!("{{\"requests\":[{}]}}", items.join(",")));
        authorize(session, "BatchGetWidgets", Encoding::ProtoJson, body)
    }),
    limit("request.entries", 10_000, DENIED, |session, size| {
        let one = Vec::from([(COUNTS << 3) as u8, 1]);
        let entries = con("repeat", [number(size), Val::Bytes(one)]);
        let body = cat([Val::Bytes(name_field()), entries]);
        authorize(session, "GetWidget", Encoding::Protobuf, body)
    }),
    limit("request.packed_entries", 10_000, DENIED, |session, size| {
        let mut start = name_field();
        wire::put_varint(u64::from(COUNTS << 3 | 2), &mut start);
        wire::put_varint(size as u64, &mut start);
        let body = cat([Val::Bytes(start), repeat(size, "\u{1}")]);
        authorize(session, "GetWidget", Encoding::Protobuf, body)
    }),
    limit("request.map_entries", 10_000, DENIED, |session, size| {
        let entry = message().text(1, "k").number(2, 1);
        let entry = Val::Bytes(put(FLAGS, &entry.0));
        let body = cat([
            Val::Bytes(name_field()),
            con("repeat", [number(size), entry]),
        ]);
        authorize(session, "GetWidget", Encoding::Protobuf, body)
    }),
    limit("request.json_entries", 10_000, DENIED, |session, size| {
        let start = format!("{{\"name\":\"{WIDGET}\",\"counts\":");
        let body = json_list(&start, size, "1", "}");
        authorize(session, "GetWidget", Encoding::ProtoJson, body)
    }),
    limit("request.json_nesting", 64, DENIED, |session, size| {
        // The message itself is one of the nested values.
        let start = format!("{{\"name\":\"{WIDGET}\",\"value\":");
        let (open, close) = (repeat(size - 1, "["), repeat(size - 1, "]"));
        let body = cat([bytes(&start), open, close, bytes("}")]);
        authorize(session, "GetWidget", Encoding::ProtoJson, body)
    }),
    limit("request.json_members", 4096, DENIED, |session, size| {
        let members: Vec<String> = (0..size).map(|index| format!("\"m{index}\":0")).collect();
        let body = format!(
            "{{\"name\":\"{WIDGET}\",\"value\":{{{}}}}}",
            members.join(",")
        );
        authorize(session, "GetWidget", Encoding::ProtoJson, text(&body))
    }),
    limit("request.mask_paths", 1024, INVALID, |session, size| {
        let path = message().text(1, "summary");
        let (mask, one) = (&path.0.repeat(size), put(1, &name_field()));
        let body = [one, put(2, mask)].concat();
        update(session, Encoding::Protobuf, Val::Bytes(body))
    }),
    limit("request.json_mask_paths", 1024, INVALID, |session, size| {
        let start = format!("{{\"widget\":{{\"name\":\"{WIDGET}\"}},\"updateMask\":\"summary");
        let body = cat([bytes(&start), repeat(size - 1, ",summary"), bytes("\"}")]);
        update(session, Encoding::ProtoJson, body)
    }),
    limit("query.anchors", 1024, "InvalidQuery", |session, size| {
        let query = message().text(1, API).each(2, &anchors(size));
        session.call("context::Query::decode_protobuf", [Val::Bytes(query.0)])
    }),
    limit(
        "query.json_anchors",
        1024,
        "InvalidQuery",
        |session, size| {
            let anchors: Vec<String> = widgets(size)
                .map(|name| format!("{{\"resource\":\"{name}\"}}"))
                .collect();
            let query = format!(
                "{{\"service\":\"{API}\",\"anchors\":[{}]}}",
                anchors.join(",")
            );
            session.call("context::Query::decode_protojson", [text(&query)])
        },
    ),
    limit(
        "query.served_anchors",
        1024,
        "InvalidQuery",
        |session, size| {
            let pin = open_server(session, &fixtures()[SUITE_API])
                .expect("a policy for everything is accepted");
            let query = con(
                "Query",
                [
                    text(API),
                    names(size),
                    val(Profile::GrantShaped),
                    option(None),
                ],
            );
            let source = con("freshness::Source::current", [text("t1")]);
            let snapshot = con("Snapshot", [source, val(deadline(200)), val(deadline(300))]);
            session.call(
                "server::Pin::query_permission_contexts",
                [pin, query, snapshot],
            )
        },
    ),
    limit(
        "query.sent_anchors",
        1024,
        "TooManyAnchors",
        |session, size| {
            let args = [Val::File(SUITE), text(SERVICE)];
            let catalog = session.call("descriptor::Catalog::interpret", args);
            let catalog = Val::Slot(catalog.slot().expect("a fixture is accepted"));
            let args = [catalog, text("alice/s1"), val(Retention::Multi)];
            let client = session.call("client::Client::new", args);
            let client = Val::Update(client.slot().expect("a client"));
            session.call(
                "client::Client::dispatch",
                [client, names(size), val(Profile::GrantShaped)],
            )
        },
    ),
    limit("query.bytes", MESSAGE, "TooLarge", |session, size| {
        let query = message().text(1, API).each(2, &anchors(1));
        let query = filled(size, query.0, 4);
        session.call("context::Query::decode_protobuf", [query])
    }),
    limit("query.json_bytes", MESSAGE, "TooLarge", |session, size| {
        let start = format!("{{\"service\":\"{API}\",\"anchors\":[{{\"serviceRoot\":{{}}}}]");
        let query = spaced(size, &start);
        session.call("context::Query::decode_protojson", [query])
    }),
    limit("reply.bytes", MESSAGE, "TooLarge", |session, size| {
        let stamp = message().text(1, API).text(2, "e1").text(3, "s1");
        let time = message().number(1, 100);
        let reply = stamp.message(5, &time).number(6, 1);
        session.call(
            "context::Response::decode_protobuf",
            [filled(size, reply.0, 4)],
        )
    }),
    limit("reply.json_bytes", MESSAGE, "TooLarge", |session, size| {
        let start = format!(
            "{{\"service\":\"{API}\",\"descriptorEtag\":\"e1\",\"subjectContextId\":\"s1\",\
            \"snapshotToken\":\"t1\",\"expireTime\":\"2030-01-01T00:00:00Z\",\"profile\":\"GRANT_SHAPED\""
        );
        let reply = spaced(size, &start);
        session.call("context::Response::decode_protojson", [reply])
    }),
];

const fn limit(
    name: &'static str,
    most: usize,
    refusal: &'static str,
    run: fn(&mut Session, usize) -> Val,
) -> Limit {
    Limit {
        name,
        most,
        refusal,
        run,
    }
}

const SUITE: &str = "suite.pb";
/// The position of that file in `fixtures`.
const SUITE_API: usize = 1;
const SERVICE: &str = "suite.v1.WidgetService";
const API: &str = "widgets.example";
const WIDGET: &str = "companies/A/teams/B/widgets/w1";
/// Fields of `GetWidgetRequest`.
const COUNTS: u32 = 4;
const NOTE: u32 = 10;
const FLAGS: u32 = 16;

fn number(value: usize) -> Val {
    Val::Num(value as i128)
}

fn bytes(value: &str) -> Val {
    text(value)
}

fn cat(parts: impl Into<Vec<Val>>) -> Val {
    con("cat", parts)
}

/// Some bytes many times, without writing them out in the trace.
fn repeat(count: usize, value: &str) -> Val {
    con("repeat", [number(count), text(value)])
}

fn put(number: u32, value: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    wire::put_bytes(number, value, &mut out);
    out
}

fn name_field() -> Vec<u8> {
    put(1, WIDGET.as_bytes())
}

/// A message whose last field has the length that makes `size` bytes.
fn filled(size: usize, mut start: Vec<u8>, last: u32) -> Val {
    // One byte for the tag, and four for a length of megabytes.
    let length = size - start.len() - 5;
    let begun = start.len();
    wire::put_varint(u64::from(last << 3 | 2), &mut start);
    wire::put_varint(length as u64, &mut start);
    assert_eq!(start.len(), begun + 5, "another length is not four bytes");
    cat([Val::Bytes(start), repeat(length, "a")])
}

/// A JSON object of `size` bytes, most of them spaces.
fn spaced(size: usize, start: &str) -> Val {
    cat([
        bytes(start),
        repeat(size - start.len() - 1, " "),
        bytes("}"),
    ])
}

fn json_list(start: &str, count: usize, item: &str, end: &str) -> Val {
    let more = repeat(count - 1, &format!(",{item}"));
    cat([
        text(&format!("{start}[{item}")),
        more,
        text(&format!("]{end}")),
    ])
}

fn widgets(count: usize) -> impl Iterator<Item = String> {
    (0..count).map(|index| format!("companies/A/teams/B/widgets/w{index}"))
}

fn name(path: &str) -> Name {
    Name::parse(path).expect("a short name is valid")
}

fn names(count: usize) -> Val {
    Val::List(widgets(count).map(|path| val(name(&path))).collect())
}

fn anchors(count: usize) -> Vec<super::schema::Message> {
    widgets(count)
        .map(|name| message().text(2, &name))
        .collect()
}

fn authorize(session: &mut Session, rpc: &str, encoding: Encoding, body: Val) -> Val {
    let api = &fixtures()[SUITE_API];
    let pin = open_server(session, api).expect("a policy for everything is accepted");
    let rpc = text(&format!("{SERVICE}/{rpc}"));
    session.call(
        "server::Pin::authorize",
        [pin, con("Call", [rpc, val(encoding), body])],
    )
}

/// Authorize an update up to the answer, which waits for the row.
fn update(session: &mut Session, encoding: Encoding, body: Val) -> Val {
    let step = authorize(session, "UpdateWidget", encoding, body);
    let pending = Val::Slot(step.slot().expect("an update reads its row"));
    let name = val(name(WIDGET));
    let facts = con("policy::Facts::unknown", []);
    let row = con("Observation", [name, text("r1"), con("Member", [facts])]);
    session.call(
        "server::flow::Pending::resume",
        [pending, con("Row", [row])],
    )
}

fn interpret(session: &mut Session, descriptors: Val) -> Val {
    session.call(
        "descriptor::Catalog::interpret",
        [descriptors, text(SERVICE)],
    )
}

/// The service beside a file of its package that declares more messages.
fn with_messages(session: &mut Session, messages: &[super::schema::Message]) -> Val {
    let file = message()
        .text(1, "more.proto")
        .text(2, "suite.v1")
        .text(3, "google/api/resource.proto")
        .each(4, messages)
        .text(12, "proto3");
    let file = message().message(1, &file);
    interpret(session, cat([Val::File(SUITE), Val::Bytes(file.0)]))
}

/// A resource that no other declaration resembles, with some name patterns.
fn resource(index: usize, patterns: usize) -> super::schema::Message {
    let mut options = message().text(1, &format!("{API}/Extra{index}"));
    for pattern in 0..patterns {
        options = options.text(
            2,
            &format!("level{pattern}/{{level}}/extras{index}/{{extra}}"),
        );
    }
    let options = options
        .text(5, &format!("extras{index}"))
        .text(6, &format!("extra{index}"));
    let fields = vec![field("name", 1, TEXT, false, "")];
    define(&format!("Extra{index}"), fields).message(7, &message().message(1053, &options))
}
