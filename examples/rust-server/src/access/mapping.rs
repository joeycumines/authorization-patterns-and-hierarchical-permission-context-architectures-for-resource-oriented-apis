use super::tables::{NEED_SECOND_FACTOR, all_but, membership, only, plan, scope};
use super::{Bindings, Delegated, Facts, Person};
use authz::descriptor::AccessClass;
use authz::policy::{Grant, ScopedCeiling, Selection};
use authz::server::ResolvedGrants;
use authz::{Name, policy::Ceiling};
use authz_tonic::{Caller, Cause};

/// What of the facts has no effect, for the operator.
type Ignored = Vec<String>;

impl Bindings {
    /// Says what the facts about a caller come to. The calls themselves and the
    /// permission contexts that clients ask for both use it, with the same
    /// bindings, so a client cannot be told anything else than what is enforced.
    ///
    /// Whatever would only permit something and makes no sense here permits
    /// nothing, and is returned for the operator. Whatever limits the caller has
    /// to be understood, or there is an error and the call fails: nobody can then
    /// say what the caller must not do.
    pub fn caller(&self, facts: &Facts) -> Result<(Caller, Ignored), Cause> {
        let (id, mut caller, mut ignored) = match facts {
            Facts::Signed(facts) => {
                let (mut caller, ignored) = self.person(&facts.person)?;
                if !facts.person.second_factor {
                    caller.ceiling = all_but(&NEED_SECOND_FACTOR);
                }
                (facts.session.as_str(), caller, ignored)
            }
            Facts::Delegated(facts) => {
                let (mut caller, mut ignored) = self.person(&facts.person)?;
                if facts.agent.is_empty() {
                    return Err("somebody acts for a person and is not named".into());
                }
                caller.agent = Some(facts.agent.clone());
                // It is a limit even if nothing is left.
                caller.ceiling = agreed_to(facts, &mut ignored);
                (facts.consent.as_str(), caller, ignored)
            }
            Facts::Machine(facts) => {
                let branch = branch_named(&facts.branch)?;
                let subject = format!("machines/{}", facts.branch);
                let mut caller = Caller::new(&subject, facts.expiry);
                // It has what it needs for its own work, and nothing of whoever uses
                // it.
                caller.grants = ResolvedGrants::Replace(vec![role(branch, "reader")]);
                (facts.key.as_str(), caller, Vec::new())
            }
            Facts::Former(facts) => {
                // The names of the two systems say nothing about each other.
                let mut caller = Caller::new(&format!("former/{}", facts.name), facts.expiry);
                caller.ceiling = all_but(&NEED_SECOND_FACTOR);
                // The plan of the branch is not known, so the role has nothing that a
                // plan could leave out.
                let held = if facts.is_staff { "editor" } else { "reader" };
                let mut ignored = Vec::new();
                match branch_named(&facts.branch) {
                    Ok(branch) => caller.grants = ResolvedGrants::Replace(vec![role(branch, held)]),
                    Err(error) => ignored.push(error.to_string()),
                }
                (facts.session.as_str(), caller, ignored)
            }
            Facts::Local(facts) => {
                let mut caller = Caller::new("local/operator", facts.expiry);
                caller.grants = ResolvedGrants::Replace(vec![role(Name::root(), "librarian")]);
                ("local", caller, Vec::new())
            }
        };
        if id.is_empty() {
            // What one is told could not be told from what the other is.
            return Err(
                "facts that cannot be told from another sign-in of the same subject".into(),
            );
        }
        caller.expiry = facts.expiry();
        ignored.sort_unstable();
        Ok((caller, ignored))
    }

    /// What somebody holds, whoever acts for them.
    fn person(&self, person: &Person) -> Result<(Caller, Ignored), Cause> {
        if person.subject.is_empty() || person.subject.contains('/') {
            return Err(format!("{:?} is not the name of a person", person.subject).into());
        }
        let mut caller = Caller::new(&person.subject, std::time::UNIX_EPOCH);
        let (mut grants, mut branches, mut ignored) = (Vec::new(), Vec::new(), Vec::new());
        for held in &person.memberships {
            let without = plan(&held.plan).ok_or_else(|| {
                format!(
                    "the plan {:?} of the branch {:?} is not known",
                    held.plan, held.branch
                )
            })?;
            let branch = match branch_named(&held.branch) {
                Ok(branch) => branch,
                Err(error) => {
                    ignored.push(error.to_string());
                    continue;
                }
            };
            if !without.is_empty() {
                caller.scoped_ceilings.push(ScopedCeiling {
                    scope: branch.clone(),
                    ceiling: all_but(without),
                });
            }
            match membership(&held.role, &branch) {
                Some(given) => grants.extend(given),
                None => ignored.push(format!(
                    "the role {:?} in the branch {:?}",
                    held.role, held.branch
                )),
            }
            branches.push(branch);
        }
        for binding in &self.teams {
            // What a branch has paid for is known through a membership in it.
            let scope = &binding.scope;
            let counts = scope.is_root() || branches.iter().any(|branch| branch.covers(scope));
            if counts && person.teams.contains(&binding.team) {
                grants.push(binding.grant());
            }
        }
        caller.grants = ResolvedGrants::Replace(grants);
        Ok((caller, ignored))
    }
}

/// What a person has let an agent do, as far as they could do it themselves at
/// that sign-in.
fn agreed_to(facts: &Delegated, ignored: &mut Ignored) -> Ceiling {
    let mut agreed: Vec<AccessClass> = Vec::new();
    for name in &facts.scopes {
        match scope(name) {
            Some(classes) => agreed.extend(classes),
            None => ignored.push(format!("the scope {name:?} of a consent")),
        }
    }
    if !facts.person.second_factor {
        agreed.retain(|class| !NEED_SECOND_FACTOR.contains(class));
    }
    only(&agreed)
}

pub(super) fn role(scope: Name, role: &str) -> Grant {
    Grant::permit(scope, Selection::Roles(vec![role.to_owned()]))
}

fn branch_named(id: &str) -> Result<Name, String> {
    let name = format!("branches/{id}").parse::<Name>().ok();
    name.filter(|name| name.as_str().split('/').count() == 2)
        .ok_or_else(|| format!("{id:?} is not a branch"))
}
