//! A deployment and what its clients do, one after the other.

use super::http;
use super::library::SERVICE;
use super::message::Vocabulary;
use super::policy;
use super::random::Random;
use super::schema::{Field, Schema};
use authz::client::{Client, Features, Retention};
use authz::context::{Profile, Projection};
use authz::descriptor::{AuthzExtensions, Catalog};
use authz::policy::{ErrorPolicy, PolicyError};
use authz::server::{Caller, CallerIdentity, Handlers, ResolvedGrants, Server};
use authz::store::Store;
use serde_json::{Map, Value, json};

pub const SHELVES: [&str; 3] = [
    "branches/north/shelves/fiction",
    "branches/north/shelves/rare",
    "branches/south/shelves/fiction",
];

/// The methods that are called. An import is a stream of requests, and the
/// rest have policies of their own.
pub const METHODS: [&str; 11] = [
    "GetBook",
    "ListBooks",
    "CreateBook",
    "UpdateBook",
    "DeleteBook",
    "BatchGetBooks",
    "BatchUpdateBooks",
    "SearchBooks",
    "MoveBook",
    "WatchBook",
    "LendBooks",
];

fn interpret(descriptors: &[u8], options: AuthzExtensions) -> Catalog {
    let service = SERVICE.trim_end_matches('/');
    Catalog::interpret_with(descriptors, service, options).expect("valid declarations")
}

/// The example library as its descriptors have it.
pub struct Api {
    pub schema: Schema,
    pub catalog: Catalog,
    pub descriptors: Vec<u8>,
    pub options: AuthzExtensions,
}

impl Api {
    pub fn read(descriptors: Vec<u8>) -> Self {
        let options = AuthzExtensions::find(&descriptors, "library.options.v1")
            .expect("readable descriptors");
        let options = options.expect("the options");
        let catalog = interpret(&descriptors, options);
        Self {
            schema: Schema::read(&descriptors),
            catalog,
            options,
            descriptors,
        }
    }

    /// The crate's client. Its tag is that of the descriptors, if they came
    /// with one.
    pub fn client(&self, features: Features, retention: Retention) -> Client {
        let service = SERVICE.trim_end_matches('/');
        let client = Client::from_descriptors(
            &self.descriptors,
            service,
            self.options,
            features,
            "1",
            retention,
        );
        client.expect("valid declarations")
    }

    /// The manifest with another tag of the descriptors in it.
    pub fn manifest(&self, etag: &str) -> String {
        let manifest = self.catalog.manifest().expect("a manifest of this size");
        let mut manifest: Value = serde_json::from_slice(&manifest).expect("JSON");
        manifest["descriptorEtag"] = json!(etag);
        manifest.to_string()
    }

    pub fn refresh(&self, client: &mut Client, features: Features, etag: &str) {
        let service = SERVICE.trim_end_matches('/');
        let refreshed =
            client.refresh_descriptors(&self.descriptors, service, self.options, features, etag);
        refreshed.expect("the same declarations");
    }

    /// The crate with the handlers of the library.
    pub fn deploy(&self, rules: &Value) -> Result<Server, PolicyError> {
        self.deploy_with(rules, Profile::ScopedClaims, None)
    }

    pub fn deploy_with(
        &self,
        rules: &Value,
        maximum: Profile,
        budget: Option<usize>,
    ) -> Result<Server, PolicyError> {
        let projection = Projection::Indexed {
            maximum,
            descendant_budget: budget,
        };
        let store = Store::new(
            interpret(&self.descriptors, self.options),
            policy::read(rules)?,
            projection,
        )?;
        let list = |names: &[&str]| names.iter().map(|name| (*name).to_string()).collect();
        let handlers = Handlers {
            policies: list(&[
                "operation_creator",
                "book_importer",
                "author_or_editor",
                "branch_controller",
            ]),
            item_filters: vec![format!("{SERVICE}SearchBooks")],
            partial_batches: vec![format!("{SERVICE}LendBooks")],
            predicates: list(&["book_owner", "reference_only"]),
            ..Handlers::none()
        };
        Server::register(store, handlers, ErrorPolicy::FailClosed)
    }
}

/// A caller in the JSON form that peers read. Its credential ends after
/// `lifetime` seconds.
pub fn caller(value: &Value) -> Result<Caller, PolicyError> {
    let identity = CallerIdentity {
        subject: value["subject"].as_str().unwrap_or_default(),
        subject_context_id: &rights(value).to_string(),
    };
    let caller = Caller::new(identity)?
        .with_ceiling(policy::ceiling(&value["ceiling"])?)
        .with_scoped_ceilings(policy::scoped_ceilings(&value["scopedCeilings"])?);
    let Some(grants) = value.get("grants") else {
        return Ok(caller);
    };
    let grants = policy::grants(grants)?;
    Ok(caller.with_grants(if value["supplement"] == true {
        ResolvedGrants::Supplement(grants)
    } else {
        ResolvedGrants::Replace(grants)
    }))
}

/// All of a caller that its permissions depend on, in one order. Callers with
/// the same `subject_context_id` have to have the same (§3.8).
pub fn rights(caller: &Value) -> Value {
    fn sort(value: &mut Value) {
        match value {
            Value::Array(values) => {
                values.iter_mut().for_each(sort);
                values.sort_by_key(Value::to_string);
            }
            Value::Object(fields) => fields.values_mut().for_each(sort),
            _ => {}
        }
    }
    let mut rights = caller.clone();
    if let Some(fields) = rights.as_object_mut() {
        fields.remove("lifetime");
    }
    sort(&mut rights);
    rights
}

struct Words<'a> {
    books: &'a [String],
    /// Where most names of one request are.
    shelf: String,
}

impl Vocabulary for Words<'_> {
    fn chance(&self, message: &str, field: &Field) -> usize {
        match (
            message.rsplit('.').next().unwrap_or_default(),
            field.name.as_str(),
        ) {
            ("BatchGetBooksRequest" | "BatchUpdateBooksRequest" | "LendBooksRequest", "parent") => {
                50
            }
            (_, "parent" | "names" | "requests" | "destination_parent" | "book") => 97,
            ("Book", "name") => 90,
            (_, "name" | "paths") => 97,
            ("LendBooksRequest", "return_partial_success") => 60,
            // An item of a batch has none of its own.
            ("UpdateBookRequest", "validate_only") if self.shelf.is_empty() => 0,
            _ => 30,
        }
    }

    fn word(&mut self, _message: &str, field: &Field, random: &mut Random) -> Option<Value> {
        let from =
            |random: &mut Random, words: &[&str]| Some(json!(words[random.below(words.len())]));
        match field.name.as_str() {
            "name" | "names" => Some(json!(self.book(random))),
            "parent" | "destination_parent" => Some(json!(self.place(random))),
            "book_id" => from(
                random,
                &["emma", "folio", "it", "", "a/b", "..", "-", "a b", "100%"],
            ),
            "owner" => from(
                random,
                &["", "users/ada", "users/cleo", "users/dan", "nobody"],
            ),
            "page_token" => from(random, &["", "", "x"]),
            "page_size" => Some(json!([0, 1, 2, -1][random.below(4)])),
            "query" => from(random, &["", "e", "FOLIO"]),
            "title" => from(random, &["", "Emma", "Folio", "Dracula"]),
            "paths" => {
                let paths = [
                    "title",
                    "owner",
                    "lending",
                    "*",
                    "labels",
                    "labels.k",
                    "name",
                    "create_time",
                    "author",
                    "",
                    "cover",
                    "title.x",
                    "owner.x",
                    "labels.",
                    ".title",
                ];
                // The first ones are what a client would write.
                let limit = if random.percent(80) { 9 } else { paths.len() };
                from(random, &paths[..limit])
            }
            _ => None,
        }
    }
}

impl Words<'_> {
    fn place(&self, random: &mut Random) -> String {
        let others = [
            "branches/north/shelves/-",
            "branches/south/shelves/-",
            "branches/north/shelves/lost",
            "branches/-/shelves/-",
            "branches/-/shelves/fiction",
            "",
            "branches/north",
            "branches/north/shelves/fiction/",
            "shelves/fiction",
            "branches/north/shelves/fiction/books/emma",
        ];
        match random.below(100) {
            0..55 if !self.shelf.is_empty() => self.shelf.clone(),
            0..75 => SHELVES[random.below(SHELVES.len())].into(),
            75..92 => others[random.below(3)].into(),
            _ => others[random.below(others.len())].into(),
        }
    }

    fn book(&self, random: &mut Random) -> String {
        let known = random.pick(self.books).cloned().unwrap_or_default();
        match random.below(100) {
            0..40 if !self.shelf.is_empty() => {
                format!(
                    "{}/books/{}",
                    self.shelf,
                    known.rsplit('/').next().unwrap_or_default()
                )
            }
            0..75 => known,
            75..90 => format!("{}/books/none", SHELVES[random.below(SHELVES.len())]),
            90..94 => "branches/north/shelves/lost/books/emma".into(),
            _ => {
                let others = [
                    "",
                    "branches/north/shelves/fiction",
                    "branches/north/shelves/-/books/emma",
                    "authors/1",
                    "branches/north/shelves/fiction/books/-",
                    "branches/north/shelves/fiction/books/a%2Fb",
                    "branches//shelves/fiction/books/emma",
                    "branches/north/shelves/fiction/books/..",
                    "/books",
                ];
                others[random.below(others.len())].into()
            }
        }
    }
}

pub fn random_contents(random: &mut Random) -> Value {
    let mut books = Vec::new();
    for shelf in SHELVES {
        for id in ["emma", "folio", "dracula"] {
            if random.percent(60) {
                let mut book = Map::new();
                book.insert("name".into(), json!(format!("{shelf}/books/{id}")));
                for (field, values) in [
                    ("title", ["Emma", "Folio", "Dracula"]),
                    ("owner", ["users/ada", "users/cleo", "users/dan"]),
                    ("lending", ["LOAN", "REFERENCE_ONLY", "REFERENCE_ONLY"]),
                ] {
                    if random.percent(60) {
                        book.insert(field.into(), json!(values[random.below(3)]));
                    }
                }
                books.push(book.into());
            }
        }
    }
    json!({ "shelves": SHELVES, "books": Value::Array(books) })
}

pub fn random_caller(random: &mut Random) -> Value {
    let subject = policy::SUBJECTS[random.below(policy::SUBJECTS.len())];
    let mut caller = json!({ "subject": subject, "lifetime": 60 + random.below(3600) });
    if random.percent(60) {
        caller["grants"] = policy::random_own_grants(random);
        if random.percent(40) {
            caller["supplement"] = json!(true);
        }
    }
    if random.percent(20) {
        caller["ceiling"] = policy::random_ceiling(random);
        if random.percent(40) {
            caller["scopedCeilings"] = policy::random_scoped_ceilings(random);
        }
    }
    caller
}

/// Damages a message, or writes it as no library would.
pub fn disturb(random: &mut Random, message: &mut Vec<u8>) {
    match random.below(4) {
        0 => message.truncate(random.below(message.len() + 1)),
        1 => message.extend([0xf8, 0x3f, 0x01]), // An unknown field.
        2 => message.extend(message.clone()),
        _ if message.is_empty() => {}
        _ => {
            let at = random.below(message.len());
            message[at] = random.word() as u8;
        }
    }
}

/// A request to any method, as a tree.
pub fn random_request(api: &Api, random: &mut Random, rpc: &str, books: &[String]) -> Value {
    let batch = rpc.contains("Batch") || rpc.ends_with("LendBooks");
    let shelf = if batch && random.percent(70) {
        SHELVES[random.below(SHELVES.len())]
    } else {
        ""
    };
    let mut tree = api.schema.random(
        &api.schema.rpcs[rpc].input,
        random,
        &mut Words {
            books,
            shelf: shelf.into(),
        },
    );
    if let Some(items) = tree.get_mut("requests").and_then(Value::as_array_mut) {
        for item in items.iter_mut().filter_map(Value::as_object_mut) {
            item.remove("validate_only");
        }
    }
    tree
}

pub fn random_call(api: &Api, random: &mut Random, books: &[String]) -> Value {
    let rpc = format!("{SERVICE}{}", METHODS[random.below(METHODS.len())]);
    let method = &api.schema.rpcs[&rpc];
    let tree = random_request(api, random, &rpc, books);
    let mut message = api.schema.binary(&method.input, &tree);
    let mut call = json!({ "caller": random_caller(random), "rpc": rpc });
    if random.percent(40)
        && let Some(http) = http::request(&api.schema, method, &tree)
    {
        call["http"] = http;
    } else if random.percent(8) {
        disturb(random, &mut message);
    }
    call["message"] = json!(base64(&message));
    json!({ "call": call })
}

/// What a caller asks about itself. A floor is the number of the revision that
/// the caller has seen.
pub fn random_query(random: &mut Random, revisions: usize) -> Value {
    let malformed = [
        "branches",
        "branches/north/shelves",
        "maps/one",
        "branches//x",
        "branches/-",
    ];
    let count = if random.percent(3) {
        0
    } else {
        1 + random.below(3)
    };
    let mut anchors: Vec<_> = (0..count)
        .map(|_| {
            let limit = [1, 3, 6, policy::SCOPES.len()][random.below(4)];
            let known = policy::SCOPES[random.below(limit)];
            if random.percent(3) {
                malformed[random.below(malformed.len())]
            } else {
                known
            }
        })
        .collect();
    if !random.percent(3) {
        anchors.sort();
        anchors.dedup();
    }
    let maximum = [
        "PROFILE_SCOPED_CLAIMS",
        "PROFILE_SCOPED_CLAIMS",
        "PROFILE_GRANT_SHAPED",
    ][random.below(3)];
    let mut query = json!({ "caller": random_caller(random), "anchors": anchors, "maximum": maximum, "http": random.percent(40) });
    if random.percent(30) {
        query["floor"] = if random.percent(5) {
            json!("yesterday")
        } else {
            json!(1 + random.below(revisions))
        };
    }
    json!({ "query": query })
}

/// Which steps a case has.
#[derive(Clone, Copy)]
pub struct Mix {
    /// Whether some calls use the HTTP port.
    pub http: bool,
}

impl Mix {
    pub fn apply(self, steps: &mut [Value]) {
        for step in steps.iter_mut().filter(|_| !self.http) {
            for kind in ["query", "call"] {
                if let Some(fields) = step.get_mut(kind).and_then(Value::as_object_mut) {
                    fields.remove("http");
                }
            }
        }
    }
}

/// A deployment and some steps, each a call, a query or a policy. A policy that
/// comes with the number of an earlier one is that one: another replica, which
/// lags behind, has taken over (§3.8).
pub fn random(api: &Api, random: &mut Random, mix: Mix) -> Value {
    let contents = random_contents(random);
    let books = contents["books"].as_array().into_iter().flatten();
    let books: Vec<_> = books
        .map(|book| book["name"].as_str().expect("a name").to_string())
        .collect();
    let is_valid = |rules: &Value| api.deploy(rules).is_ok();
    let rules = policy::random(random, &is_valid);
    let mut policies = vec![rules];
    let mut steps = vec![deployed(&policies, 1)];
    while steps.len() < 13 {
        match random.below(100) {
            0..2 => steps.push(deployed(&policies, 1 + random.below(policies.len()))),
            2..6 => {
                policies.push(policy::random(random, &is_valid));
                steps.push(deployed(&policies, policies.len()));
            }
            6..8 => {
                // A caller has an answer, and gets the next one from a replica
                // that lags.
                policies.push(policy::random(random, &is_valid));
                let (newest, mut query) = (policies.len(), random_query(random, policies.len()));
                steps.extend([deployed(&policies, newest), query.clone()]);
                query["query"]["floor"] = json!(newest);
                steps.extend([deployed(&policies, 1 + random.below(newest)), query]);
            }
            8..23 => steps.push(random_query(random, policies.len())),
            _ => steps.push(random_call(api, random, &books)),
        }
    }
    mix.apply(&mut steps);
    json!({ "contents": contents, "steps": Value::Array(steps) })
}

/// The step that puts one of these policies into force. They count from one.
fn deployed(policies: &[Value], number: usize) -> Value {
    json!({ "deploy": { "policy": policies[number - 1], "revision": number } })
}

const LETTERS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

pub fn base64(bytes: &[u8]) -> String {
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let mut group = 0;
        for i in 0..3 {
            group = group << 8 | u32::from(chunk.get(i).copied().unwrap_or(0));
        }
        for i in 0..4 {
            let letter = LETTERS[(group >> (18 - 6 * i) & 63) as usize];
            out.push(if i <= chunk.len() { letter.into() } else { '=' });
        }
    }
    out
}

pub fn unbase64(text: &str) -> Vec<u8> {
    let (mut out, mut group, mut bits) = (Vec::new(), 0u32, 0);
    for byte in text.bytes().take_while(|byte| *byte != b'=') {
        let value = LETTERS
            .iter()
            .position(|letter| *letter == byte)
            .expect("base64");
        group = group << 6 | value as u32;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push((group >> bits) as u8);
        }
    }
    out
}
