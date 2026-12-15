//! Advisory-only evaluation (§4.4). Receipt order chooses the winning
//! snapshot before either expiry or the current profile is considered.

use crate::Text;
use crate::context::{Frame, Profile};
use crate::descriptor::{Catalog, Disposition, Method, MethodEffect};
use crate::policy::Ceiling;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unavailable {
    Unimplemented,
    Ceiling,
    Effect,
}

impl Method {
    /// No policy snapshot or request is consulted at this stage.
    pub fn availability(&self, ceiling: &Ceiling) -> Result<(), Unavailable> {
        match self.disposition {
            Disposition::Unimplemented => return Err(Unavailable::Unimplemented),
            Disposition::Requirements => {
                for requirement in self.requirements.iter() {
                    if requirement.condition.is_none() && !ceiling.permits(&requirement.permission)
                    {
                        return Err(Unavailable::Ceiling);
                    }
                }
            }
            Disposition::HandlerPolicy(_) | Disposition::Undeclared => {}
        }
        if ceiling.read_only()
            && (self.effect != MethodEffect::ReadOnly
                || matches!(self.disposition, Disposition::Undeclared))
        {
            return Err(Unavailable::Effect);
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Allow,
    DenyPolicy,
    DenyCeiling,
    Conditional,
    Unloaded,
    Defer,
}

pub enum Offer {
    Atomic(Verdict),
    Partial {
        operation: Verdict,
        items: Vec<Verdict>,
    },
}

/// A dispatch ticket is consumed on delivery. It belongs to one service
/// and sign-in even before the first reply establishes a subject.
pub struct Ticket {
    pub(crate) service: Text,
    pub(crate) session: Text,
    pub(crate) generation: Vec<u8>,
    pub(crate) maximum: Profile,
    pub(crate) floor: Option<Text>,
}

pub enum Retention {
    Single,
    Multi,
}

pub struct Client {
    pub(crate) catalog: Catalog,
    pub(crate) session: Text,
    pub(crate) retention: Retention,
    pub(crate) generation: Vec<u8>,
    pub(crate) pending: bool,
    pub(crate) subject: Option<Text>,
    pub(crate) floor: Option<Text>,
    pub(crate) loaded_etag: Option<Text>,
    pub(crate) history: Vec<Frame>,
}

impl Client {
    pub fn new(catalog: Catalog, session: Text, retention: Retention) -> Self {
        Self {
            catalog,
            session,
            retention,
            generation: Vec::new(),
            pending: false,
            subject: None,
            floor: None,
            loaded_etag: None,
            history: Vec::new(),
        }
    }
}
