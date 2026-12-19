module
public import AuthzProof.Assignments
public import AuthzProof.Roles
public import AuthzProof.Service
public import AuthzProof.Ceiling
public import AuthzProof.Pattern

/-! Which rules apply to a caller, and which of them the caller may not learn of (§3.2, §3.3, §3.6).

Nothing here runs. `Rules` says what each rule is, `Faulty` when the deployment must fail closed
instead, and no rule set satisfies `Rules` beside another. -/

@[expose] public section
open Aeneas.Bounded authz
open scoped Classical
namespace AuthzProof.Grants
open Scan (First)
open Hierarchy Selection Expansion Assignments

/-! ## What a subject can name (§3.6) -/

/-- The parent of a name: without its last collection and ID, or without a closing singleton. -/
def Parent (n m : name.Name) : Prop :=
  m.segments.val = n.segments.val.take (n.segments.val.length - if n.segments.val.length % 2 = 0 then 2 else 1)

/-- The same of a range. -/
def ParentRange (q p : domain.Pattern) : Prop :=
  p.atoms.val = q.atoms.val.take (q.atoms.val.length - if q.atoms.val.length % 2 = 0 then 2 else 1)

/-- A binding names a resource through one of its patterns, or through the parent of one. -/
def Targets (b : descriptor.Binding) (n : name.Name) : Prop :=
  ∃ q ∈ b.patterns.val, ∃ p, (match b.target with | .ParentOf _ => ParentRange q p | _ => p = q) ∧ Binds p n

/-- What a read of `n` asks about: the root, `n` itself, or its parent. -/
def ReadTarget (t : descriptor.Target) (n target : name.Name) : Prop :=
  match t with
  | .Root => target.segments.val = []
  | .Resource _ => target = n
  | .Parent _ | .ParentOf _ => Parent n target

/-- `n` lies strictly below a level pattern. -/
def Beneath (level : domain.Pattern) (n : name.Name) : Prop :=
  level.atoms.val.length < n.segments.val.length ∧
    ∀ i (hp : i < level.atoms.val.length) (hn : i < n.segments.val.length) v,
      level.atoms.val[i] = .Literal v → v = n.segments.val[i]

/-- A rule at `n` sits below a privacy boundary of the key. -/
def Crosses (p : store.Policy) (key : name.Text) (n : name.Name) : Prop :=
  ∃ b ∈ p.boundaries.val, b.key = key ∧ Beneath b.level n

/-- The key declares that private rules may sit at `n`. -/
def MayBePrivate (p : store.Policy) (key : name.Text) (n : name.Name) : Prop :=
  ∃ b ∈ p.boundaries.val, b.key = key ∧ Reaches b.level n

section
variable (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text) (known : name.Name → Prop)

/-- A stored rule of the subject that decides `key` at `target`. -/
def Applies (key : descriptor.Key) (target : name.Name) (a : store.Assignment) : Prop :=
  Member p subject a.recipient ∧ Covers a.grant.scope target ∧ Selected p a.grant key.permission

/-- A permit that may serve as evidence: disclosable, unconditional, free of errors and within every stored
    ceiling. One held through a group counts only from a strict ancestor the subject can already name. -/
def Attests (candidate : name.Name) (key : descriptor.Key) (a : store.Assignment) : Prop :=
  a.grant.private = false ∧ a.grant.predicate = none ∧ a.grant.may_error = false ∧
    ¬ Crosses p key.permission.key a.grant.scope ∧
    Kept p a.grant .Unrestricted key ∧ ¬ Conflict p a.grant .Unrestricted key ∧
    ∀ g, a.recipient = .Group g → Covers a.grant.scope candidate ∧ a.grant.scope ≠ candidate ∧ known a.grant.scope

/-- The subject holds `key` at `target`: some permit attests it and no forbid applies. -/
def Holds (candidate : name.Name) (key : descriptor.Key) (target : name.Name) : Prop :=
  (∃ a ∈ p.bindings.val, Applies p subject key target a ∧ Attests p known candidate key a) ∧
    ∀ a ∈ p.bindings.val, Applies p subject key target a → a.grant.effect = .Permit

/-- The subject can invoke this read for `candidate` without setting a condition. -/
def Invokes (candidate : name.Name) (m : descriptor.Method) : Prop :=
  m.disposition = .Requirements ∧ m.item_filter = none ∧ m.batch = none ∧ (∃ r ∈ m.requirements.val, r.condition = none) ∧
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
    a.grant.scope = n) ∨
  (∃ e ∈ p.visible_parents.val, e.subject = subject ∧ e.scope = n) ∨
  (IsResource c n ∧ Observes p c subject known n) ∨
  (¬ IsResource c n ∧ n.segments.val.length % 2 = 1 ∧ (∃ r ∈ c.resources.val, ∃ q ∈ r.patterns.val, Reaches q n) ∧
    ∃ m, Parent n m ∧ known m)
end

/-- What the subject can name, derived from the root down. -/
inductive Nameable (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text) : name.Name → Prop
  | root {n} : n.segments.val = [] → Nameable p c subject n
  | step {n} (known : name.Name → Prop) : (∀ m, known m → Nameable p c subject m) →
      Reveals p c subject known n → Nameable p c subject n

/-! ## Rules -/

/-- The subject may not learn that this rule applies to the key: it is private, sits below the key's
    boundary, or stands at a scope the subject cannot name. A permit held directly names its own scope. -/
def Hidden (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text) (g : policy.Grant) (direct : Prop)
    (key : name.Text) : Prop :=
  g.private = true ∨ Crosses p key g.scope ∨ (¬ (direct ∧ g.effect = .Permit) ∧ ¬ Nameable p c subject g.scope)

/-- The rule a grant becomes at position `i`. -/
def Issued (p : store.Policy) (c : descriptor.Catalog) (caller : server.Caller) (i : Nat) (g : policy.Grant)
    (direct : Prop) (r : policy.Rule) : Prop :=
  r.scope = g.scope ∧ r.effect = g.effect ∧ r.predicate = g.predicate ∧ r.may_error = g.may_error ∧
  (r.final_rule = true ↔ g.final_rule = true ∧ g.predicate = none ∧ g.may_error = false) ∧ r.source.val = i ∧
  Ordered (Included p g caller.credential) c.keys.val r.keys.val ∧
  r.hidden.val = r.keys.val.filter fun k => decide (Hidden p c caller.principal g direct k)

/-- What the caller holds: their stored bindings, then the grants they arrive with. -/
noncomputable def held (p : store.Policy) (caller : server.Caller) : List (policy.Grant × Prop) :=
  (p.bindings.val.filter fun a => decide (Member p caller.principal a.recipient)).map
      (fun a => (a.grant, ∃ s, a.recipient = .Subject s)) ++
    caller.grants.val.map fun g => (g, True)

/-- One rule for each grant, in order. -/
def Compiled (p : store.Policy) (c : descriptor.Catalog) (caller : server.Caller) (grants : List (policy.Grant × Prop))
    (rules : List policy.Rule) : Prop :=
  rules.length = grants.length ∧
    ∀ i g d, grants[i]? = some (g, d) → ∃ r, rules[i]? = some r ∧ Issued p c caller i g d r

def Rules (p : store.Policy) (c : descriptor.Catalog) (caller : server.Caller) : List policy.Rule → Prop :=
  Compiled p c caller (held p caller)

/-! ## Faults -/

/-- The roles a grant names exist, or its selectors are well formed. A retired operation is not a fault. -/
def Selectable (p : store.Policy) (c : descriptor.Catalog) : policy.Selection → Prop
  | .Roles names => names.val ≠ [] ∧ ∀ n ∈ names.val, Roles.Defined p n
  | .Selectors ss => ss.val ≠ [] ∧ ∀ s ∈ ss.val, Authoring.ValidResource c s.resource ∧
      ∀ op, s.action = .Operation op → Authoring.LowerCamel op

/-- A private rule must be one the key allows, hold always, never fail, and not hide a permit's own scope
    from its holder. A rule below a boundary is private whether or not it says so. -/
def Improper (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text) (additive : Prop) (g : policy.Grant) :
    Prop :=
  ∃ k ∈ c.keys.val, Selected p g k.permission ∧ (g.private = true ∨ Crosses p k.permission.key g.scope) ∧
    (additive ∨ g.predicate ≠ none ∨ g.may_error = true ∨ ¬ MayBePrivate p k.permission.key g.scope ∨
      (g.private = true ∧ g.effect = .Permit ∧ ¬ Nameable p c subject g.scope))

/-- A grant the caller arrives with that no deployment may act on. -/
def Unfit (p : store.Policy) (c : descriptor.Catalog) (caller : server.Caller) (additive : Prop) (g : policy.Grant) :
    Prop :=
  (g.scope.segments.val ≠ [] ∧ ¬ IsResource c g.scope) ∨ ¬ Ceiling.Valid Service.Dns g.ceiling ∨
  ¬ Selectable p c g.selection ∨ (∃ t, g.predicate = some t ∧ t.val = []) ∨
  (additive ∧ (g.private = true ∨ g.effect = .Forbid ∨ g.predicate ≠ none ∨ g.may_error = true)) ∨
  Improper p c caller.principal additive g ∨ ∃ k ∈ c.keys.val, UnsafeSite p g caller.credential k

/-- The caller's authority cannot be computed, so nothing may be allowed. -/
def Faulty (p : store.Policy) (c : descriptor.Catalog) (caller : server.Caller) (mode : context.Projection) : Prop :=
  caller.principal.val = [] ∨ caller.subject_context.val = [] ∨ ¬ Ceiling.Valid Service.Dns caller.credential ∨
  (∃ a ∈ p.bindings.val, Bad p c caller a) ∨ ∃ g ∈ caller.grants.val, Unfit p c caller (mode = .Direct) g

/-! ## One rule set -/

theorem Issued.unique {p c caller i g d r r'} (h : Issued p c caller i g d r) (h' : Issued p c caller i g d r') :
    r = r' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
  have keys := Slice.val_inj (a7.unique b7)
  have hidden := Slice.val_inj (a8.trans (keys ▸ b8.symm))
  have final : r.final_rule = r'.final_rule := Bool.eq_iff_iff.mpr (a5.trans b5.symm)
  have source := UScalar.val_inj (a6.trans b6.symm)
  cases r; cases r'; simp_all

theorem Rules.unique {p c caller a b} (h : Rules p c caller a) (h' : Rules p c caller b) : a = b := by
  apply List.ext_getElem?
  intro i
  rcases e : (held p caller)[i]? with _ | ⟨g, d⟩
  · have := List.getElem?_eq_none_iff.mp e
    rw [List.getElem?_eq_none (h.1 ▸ this), List.getElem?_eq_none (h'.1 ▸ this)]
  · obtain ⟨r, e1, x⟩ := h.2 i g d e
    obtain ⟨r', e2, y⟩ := h'.2 i g d e
    rw [e1, e2, x.unique y]

end AuthzProof.Grants
