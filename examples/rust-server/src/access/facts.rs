use authz_tonic::{Cause, document};
use serde::{Deserialize, Serialize};
use std::time::{SystemTime, UNIX_EPOCH};

/// What authentication has verified about a caller. Nothing in it is a
/// permission.
///
/// The JSON form of facts identifies what a client was told to whom. It has all
/// that callers are made from but their end, which may move with each call.
#[derive(Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum Facts {
    Signed(Signed),
    Delegated(Delegated),
    Machine(Machine),
    Former(Former),
    Local(Local),
}

/// What the identity provider says of somebody.
#[derive(Clone, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct Person {
    pub subject: String,
    #[serde(deserialize_with = "document::objects")]
    pub memberships: Vec<Membership>,
    pub teams: Vec<String>,
    /// Whether the person has shown one at this sign-in.
    pub second_factor: bool,
}

/// The role of a person in a branch, in the provider's own words.
///
/// One with something in it that the library has never heard of, such as that it
/// is suspended, is an error, because it could limit the person.
#[derive(Clone, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct Membership {
    /// An ID such as north.
    pub branch: String,
    pub role: String,
    /// What the branch has paid for. It limits everybody there.
    pub plan: String,
}

/// A person who has signed in.
#[derive(Clone, Serialize, Deserialize)]
pub struct Signed {
    #[serde(skip, default = "never")]
    pub expiry: SystemTime,
    #[serde(default)]
    pub session: String,
    #[serde(flatten)]
    pub person: Person,
}

/// An agent that a person has let act for them.
#[derive(Clone, Serialize, Deserialize)]
pub struct Delegated {
    #[serde(skip, default = "never")]
    pub expiry: SystemTime,
    #[serde(default)]
    pub agent: String,
    /// Identifies the token that the person has agreed to.
    #[serde(default)]
    pub consent: String,
    /// What the person has agreed to.
    #[serde(default)]
    pub scopes: Vec<String>,
    #[serde(flatten)]
    pub person: Person,
}

/// A device of a branch, known by its key.
#[derive(Clone, Serialize, Deserialize)]
pub struct Machine {
    #[serde(skip, default = "never")]
    pub expiry: SystemTime,
    #[serde(default)]
    pub branch: String,
    /// The digest of the key.
    #[serde(default)]
    pub key: String,
}

/// Somebody who has signed in at the catalogue that this server replaces. It
/// knows nothing of memberships, plans and second factors.
#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Former {
    #[serde(skip, default = "never")]
    pub expiry: SystemTime,
    #[serde(default)]
    pub name: String,
    #[serde(default)]
    pub session: String,
    #[serde(default)]
    pub branch: String,
    #[serde(default)]
    pub is_staff: bool,
}

/// Whoever can reach a server that only listens to its own computer.
#[derive(Clone, Serialize, Deserialize)]
pub struct Local {
    #[serde(skip, default = "never")]
    pub expiry: SystemTime,
}

/// What nobody has given an end has ended.
fn never() -> SystemTime {
    UNIX_EPOCH
}

impl Facts {
    /// Reads facts from JSON, where "kind" says which they are. They hold until
    /// the expiry. A field that they do not have, or have twice, is an error.
    pub fn read(json: &str, expiry: SystemTime) -> Result<Self, Cause> {
        let mut facts: Self = serde_json::from_str(json)?;
        *facts.expiry_mut() = expiry;
        let known = serde_json::to_value(&facts)?;
        let given: serde_json::Map<String, serde_json::Value> = serde_json::from_str(json)?;
        if let Some(field) = given.keys().find(|field| known.get(field).is_none()) {
            return Err(format!("there is no {field:?} in these facts").into());
        }
        Ok(facts)
    }

    fn expiry_mut(&mut self) -> &mut SystemTime {
        match self {
            Self::Signed(facts) => &mut facts.expiry,
            Self::Delegated(facts) => &mut facts.expiry,
            Self::Machine(facts) => &mut facts.expiry,
            Self::Former(facts) => &mut facts.expiry,
            Self::Local(facts) => &mut facts.expiry,
        }
    }

    /// When the credentials end.
    pub fn expiry(&self) -> SystemTime {
        match self {
            Self::Signed(facts) => facts.expiry,
            Self::Delegated(facts) => facts.expiry,
            Self::Machine(facts) => facts.expiry,
            Self::Former(facts) => facts.expiry,
            Self::Local(facts) => facts.expiry,
        }
    }
}
