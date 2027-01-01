module
public import AuthzProof.PolicyGeometry
public import AuthzProof.Roles
public import AuthzProof.Service
public import AuthzProof.Ceiling
public import AuthzProof.Pattern
public import AuthzProof.Containers

/-! Which rules apply to a caller, and which of them the caller may not learn of (§3.2, §3.3, §3.6).

Nameability is the least set closed under the independent visibility evidence below. -/

@[expose] public section
open Aeneas.Bounded authz
open scoped Classical
namespace AuthzProof.Grants
open Scan (First)
open Hierarchy Selection Expansion Assignments

/-! ## What a subject can name (§3.6) -/

/-- The parent of a name: without its last collection and ID, or without a closing singleton. -/
def Parent (n m : name.Name) : Prop :=
  Canonical m ∧ m.segments.val = n.segments.val.take (n.segments.val.length - if n.segments.val.length % 2 = 0 then 2 else 1)


def Domains (b : descriptor.Binding) (ps : Slice domain.Pattern) : Prop :=
  match b.target with
  | .ParentOf _ => SchemaRules.Parents b.patterns ps
  | _ => ps = b.patterns

def Targets (b : descriptor.Binding) (n : name.Name) : Prop :=
  ∃ ps, Domains b ps ∧ ∃ p ∈ ps.val, Binds p n

/-- What a read of `n` asks about: the root, `n` itself, or its parent. -/
def ReadTarget (t : descriptor.Target) (n target : name.Name) : Prop :=
  match t with
  | .Root => target = ⟨Str.ofBytes [],alloc.vec.Vec.new _⟩
  | .Resource _ => target = n
  | .Parent _ | .ParentOf _ => Parent n target

/-- §4.3. A hypothetical visibility read can supply its own address,
    not a second independent field, even one of the very same type. -/
def FromAddress (t : descriptor.Target) (r : descriptor.Requirement) : Prop :=
  r.binding.target = .Root ∨ SchemaRules.TargetPath r.binding.target = SchemaRules.TargetPath t

def AddressOnly (m : descriptor.Method) : Prop :=
  m.disposition = .Requirements ∧ m.item_filter = none ∧ m.batch = none ∧
  (∃ r ∈ m.requirements.val, r.condition = none) ∧
  ∃ a, m.address = some a ∧
    ∀ r ∈ m.requirements.val, r.condition = none → FromAddress a.binding.target r

/-- The grant leaves its holder a key at or below its scope, once every stored ceiling has narrowed it. The
    ceiling of a credential does not count: it applies to one request and not to stored policy. -/
def GrantsAny (p : policy.document.Policy) (c : descriptor.Catalog) (g : policy.Grant) : Prop :=
  ∃ k ∈ c.keys.val, Eligible p g k ∧ Kept p.ceilings.val g .Unrestricted k ∧ ¬ Conflict p.ceilings.val g .Unrestricted k

section
variable (p : policy.document.Policy) (c : descriptor.Catalog) (subject : Str) (known : name.Name → Prop)

/-- A stored rule of the subject that decides `key` at `target`. -/
def Applies (key : descriptor.Key) (target : name.Name) (a : policy.document.Assignment) : Prop :=
  Member p subject a.recipient ∧ Covers a.grant.scope target ∧ Selected p a.grant key.permission

/-- A permit that may serve as evidence: disclosable, unconditional, free of errors and within every stored
    ceiling. One held through a group counts only from a strict ancestor the subject can already name. -/
def Attests (candidate : name.Name) (key : descriptor.Key) (a : policy.document.Assignment) : Prop :=
  a.grant.private = false ∧ a.grant.predicate = none ∧ a.grant.may_error = false ∧
    Kept p.ceilings.val a.grant .Unrestricted key ∧ ¬ Conflict p.ceilings.val a.grant .Unrestricted key ∧
    ∀ g, a.recipient = .Group g → Covers a.grant.scope candidate ∧ a.grant.scope ≠ candidate ∧ known a.grant.scope

/-- The subject holds `key` at `target`: some permit attests it and no forbid applies. -/
def Holds (candidate : name.Name) (key : descriptor.Key) (target : name.Name) : Prop :=
  (∃ a ∈ p.bindings.val, Applies p subject key target a ∧ Attests p known candidate key a) ∧
    ∀ a ∈ p.bindings.val, Applies p subject key target a → a.grant.effect = .Permit

/-- The subject can invoke this read for `candidate` without setting a condition. -/
def Invokes (candidate : name.Name) (m : descriptor.Method) : Prop :=
  AddressOnly m ∧
    ∀ r ∈ m.requirements.val, r.condition = none →
      ∃ key, First (fun k => k.permission.key = r.permission.key) c.keys.val key ∧
        ∃ target, ReadTarget r.binding.target candidate target ∧ Targets r.binding target ∧
          Holds p subject known candidate key target

/-- A Get of the resource, or a List of its collection, is open to the subject. -/
def Observes (candidate : name.Name) : Prop :=
  ∃ r ∈ c.resources.val, (∃ q ∈ r.patterns.val, Binds q candidate) ∧
    ∃ m ∈ c.methods.val, ∃ a, m.address = some a ∧ a.resource_type = r.resource_type ∧
      (a.operation = .Get ∨ a.operation = .List) ∧ Invokes p c subject known candidate m

/-- One reason the subject can name `n`, given the names they know already. -/
def Reveals (n : name.Name) : Prop :=
  (∃ a ∈ p.bindings.val, a.recipient = .Subject subject ∧ a.grant.effect = .Permit ∧ a.grant.private = false ∧
    a.grant.scope = n ∧ GrantsAny p c a.grant) ∨
  (∃ e ∈ p.visible_parents.val, e.subject = subject ∧ e.scope = n) ∨
  (IsResource c n ∧ Observes p c subject known n) ∨
  (¬ IsResource c n ∧ IsCollection c n ∧
    ∃ m, Parent n m ∧ known m)
end

/-- What the subject can name, derived from the root down. -/
inductive Nameable (p : policy.document.Policy) (c : descriptor.Catalog) (subject : Str) : name.Name → Prop
  | root {n} : Canonical n → n.segments.val = [] → Nameable p c subject n
  | step {n} (known : name.Name → Prop) : Canonical n → (∀ m, known m → Nameable p c subject m) →
      Reveals p c subject known n → Nameable p c subject n

/-! ## Rules -/

/-- The subject may not learn that this rule exists: it is private, or it stands at a scope the subject cannot
    name. A permit held directly is no secret from its holder. -/
def Hidden (p : policy.document.Policy) (c : descriptor.Catalog) (subject : Str) (g : policy.Grant) (direct : Prop) :
    Prop :=
  g.private = true ∨ (¬ (direct ∧ g.effect = .Permit) ∧ ¬ Nameable p c subject g.scope)

end AuthzProof.Grants
