use super::mapping::role;
use super::tables::plans_limit;
use authz::Name;
use authz::policy::Grant;
use authz_tonic::{Cause, document};
use serde::{Deserialize, Deserializer};

/// What the library itself decides about its callers. It is stored as a
/// document, and each change of it is a new revision.
#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct Bindings {
    #[serde(deserialize_with = "document::objects")]
    pub teams: Vec<TeamBinding>,
}

/// Gives a role to everybody in a team of the identity provider.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TeamBinding {
    pub team: String,
    /// One of the policy.
    pub role: String,
    /// A branch, a shelf or a book, or "" for the whole library.
    #[serde(deserialize_with = "scope")]
    pub scope: Name,
}

fn scope<'de, D: Deserializer<'de>>(from: D) -> Result<Name, D::Error> {
    let text = String::deserialize(from)?;
    if text.is_empty() {
        return Ok(Name::root());
    }
    let name = text.parse::<Name>();
    name.map_err(|error| serde::de::Error::custom(format!("{text:?}: {error}")))
}

impl Bindings {
    /// Reads the document.
    pub fn read(document: &str) -> Result<Self, Cause> {
        document::object(document).map_err(|error| format!("bindings: {error}").into())
    }

    /// Finds a binding that could not be applied, as `fits` says of its grant. Such
    /// a document is not published, and the one before stays in force.
    pub fn check(&self, fits: impl Fn(Vec<Grant>) -> Result<(), Cause>) -> Result<(), Cause> {
        for binding in &self.teams {
            let TeamBinding { team, role, scope } = binding;
            let result = if team.is_empty() {
                Err("it names no team".into())
            } else if scope.is_root() && plans_limit(role) {
                // A plan is a ceiling on one branch. Under a role for all branches it
                // could not be enforced, and would fail every call (§3.3).
                Err(format!("a plan can limit {role}, so it is bound at a branch or below").into())
            } else {
                fits(vec![binding.grant()])
            };
            result.map_err(|error: Cause| {
                let scope = scope.as_str();
                format!("the binding of {team:?} to {role:?} at {scope:?}: {error}")
            })?;
        }
        Ok(())
    }
}

impl TeamBinding {
    pub(super) fn grant(&self) -> Grant {
        role(self.scope.clone(), &self.role)
    }
}
