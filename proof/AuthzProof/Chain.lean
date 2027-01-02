module
public import AuthzProof.Lifetime
public import AuthzProof.ReleasedRun
public import AuthzProof.ValidatedCall
public import AuthzProof.HiddenCall
public import AuthzProof.Evolution
public import AuthzProof.CanonicalExact
public import AuthzProof.CanonicalReads
public import AuthzProof.FreshnessComplete

/-! **The whole library as one statement**, from the bytes a program holds to the last answer it is given.

    `Chain` says what has to hold of the generated entry points, for every input. This module defines it. It does not prove it, and no
    theorem may take a part of it as a hypothesis. Its inputs are bytes, numbers and choices. Names, patterns, text and grants are made
    from them by the crate's own constructors, and what these refuse never reaches the library. Besides what the host itself has to
    answer for, which `Duties` lists, only one thing is assumed: what a program holds lies in the address space of its process. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false
set_option linter.dupNamespace false

namespace AuthzProof.Chain
open Enforcement (Mappings Reply Checks)
open FromDescriptors (Installation Interpreted)
open Lifetime (Act Seen Posts Vouched Hears)
open ServerHistory (Input)

/-! ## Values a program can make -/

abbrev Bytes := Slice Std.U8

/-- How a value of `α` is made from what a program holds, and how much memory it takes: `cell` bytes for the value and `size` for what it owns. -/
class Made (α : Type) where
  Raw : Type
  cell : Nat
  size : Raw → Nat
  make : Raw → Result (Option α)

section Making
variable {α β γ : Type}

/-- Made without a check. -/
@[reducible] def Made.any (α : Type) (cell : Nat) : Made α := ⟨α, cell, fun _ => 0, fun x => .ok (some x)⟩

@[reducible] def Made.checked {ε : Type} (cell : Nat) (f : Bytes → Result (core.result.Result α ε)) : Made α where
  Raw := Bytes
  cell := cell
  size b := b.val.length
  make b := do
    match ← f b with
    | .Ok x => return some x
    | .Err _ => return none

@[reducible] def Made.both (cell : Nat) (f : α → β → γ) [a : Made α] [b : Made β] : Made γ where
  Raw := a.Raw × b.Raw
  cell := cell
  size r := a.size r.1 + b.size r.2
  make r := do
    match ← a.make r.1, ← b.make r.2 with
    | some x, some y => return some (f x y)
    | _, _ => return none

@[reducible] def Made.either (cell : Nat) (f : α → γ) (g : β → γ) [a : Made α] [b : Made β] : Made γ where
  Raw := a.Raw ⊕ b.Raw
  cell := cell
  size | .inl x => a.size x | .inr x => b.size x
  make
    | .inl x => do return (← a.make x).map f
    | .inr x => do return (← b.make x).map g

/-- One after another, as `Vec::push` does it. -/
def pushed [m : Made α] : List m.Raw → Vec α → Result (Option (Vec α))
  | [], v => .ok (some v)
  | r :: rs, v => do
    match ← m.make r with
    | some x => pushed rs (← v.push x)
    | none => return none

instance [m : Made α] : Made (Vec α) where
  Raw := Slice m.Raw
  cell := 24
  size rs := (rs.val.map fun r => m.cell + m.size r).sum
  make rs := pushed rs.val (Vec.new _)

instance [m : Made α] : Made (Option α) where
  Raw := Option m.Raw
  cell := m.cell
  size | none => 0 | some r => m.size r
  make
    | none => .ok (some none)
    | some r => do return (← m.make r).map some

end Making

instance : Made Unit := .any _ 0
instance : Made Bool := .any _ 1
instance : Made Std.Usize := .any _ 8
instance : Made descriptor.AccessClass := .any _ 1
instance : Made context.Profile := .any _ 1
instance : Made alias.Visibility := .any _ 1
instance : Made freshness.Revision := .any _ 40
instance : Made freshness.Standing := .any _ 48
instance text : Made Str := .checked 24 core.str.converts.from_utf8
instance named : Made name.Name := .checked 48 name.Name.from_bytes
instance : Made domain.Pattern where
  Raw := Bytes
  cell := 24
  size b := b.val.length
  make b := do
    match ← text.make b with
    | none => return none
    | some s =>
      match ← domain.Pattern.parse s with
      | .Ok p => return some p
      | .Err _ => return none
instance : Made freshness.Timestamp where
  Raw := Std.I64 × Std.U32
  cell := 16
  size _ := 0
  make r := freshness.Timestamp.new r.1 r.2

/-! ### Policies -/

instance : Made policy.ResourceType := .either 24 (fun (_ : Unit) => .Any) .Exact
instance : Made policy.Action := .either 24 .Class .Operation
instance : Made policy.Selector := .both 48 .mk
instance : Made policy.Selection := .either 24 .Roles .Selectors
instance : Made policy.Limit := .both 32 .mk
instance : Made policy.Ceiling := .either 24 (fun (_ : Unit) => .Unrestricted) .Restricted
instance : Made policy.ScopedCeiling := .both 72 .mk

structure RawGrant where
  scope : Made.Raw name.Name
  selection : Made.Raw policy.Selection
  forbids : Bool
  ceiling : Made.Raw policy.Ceiling
  predicate : Made.Raw (Option Str)
  fallible : Bool
  hidden : Bool

/-- A grant has private fields, so its builder makes it. -/
def RawGrant.make (r : RawGrant) : Result (Option policy.Grant) := do
  let some scope ← Made.make r.scope | return none
  let some selection ← Made.make (α := policy.Selection) r.selection | return none
  let some ceiling ← Made.make (α := policy.Ceiling) r.ceiling | return none
  let some predicate ← Made.make (α := Option Str) r.predicate | return none
  let g ← if r.forbids then policy.Grant.forbid scope selection else policy.Grant.permit scope selection
  let g ← g.with_ceiling ceiling
  let g ← match predicate with
    | none => pure (core.result.Result.Ok g)
    | some p => g.when p
  let .Ok g := g | return none
  let g ← if r.fallible then g.fallible else pure g
  let g ← if r.hidden then policy.Grant.impl.private g else pure g
  return some g

instance : Made policy.Grant where
  Raw := RawGrant
  cell := 136
  size r := Made.size (α := name.Name) r.scope + Made.size (α := policy.Selection) r.selection + Made.size (α := policy.Ceiling) r.ceiling +
    Made.size (α := Option Str) r.predicate
  make := RawGrant.make

instance : Made policy.document.Recipient := .either 32 .Subject .Group
instance : Made policy.document.Role := .both 48 .mk
instance : Made policy.document.Assignment := .both 168 .mk
instance : Made policy.document.Membership := .both 48 .mk
instance : Made policy.document.Boundary := .both 48 .mk
instance : Made policy.document.VisibleParent := .both 72 .mk

/-- Seven lists, in the order of the fields. -/
instance : Made policy.document.Policy where
  Raw := Made.Raw (Vec policy.document.Role) × Made.Raw (Vec policy.document.Assignment) × Made.Raw (Vec policy.document.Membership) ×
    Made.Raw (Vec policy.document.Boundary) × Made.Raw (Vec policy.document.VisibleParent) × Made.Raw (Vec policy.ScopedCeiling) × Made.Raw (Vec Str)
  cell := 168
  size r := Made.size (α := Vec policy.document.Role) r.1 + Made.size (α := Vec policy.document.Assignment) r.2.1 +
    Made.size (α := Vec policy.document.Membership) r.2.2.1 + Made.size (α := Vec policy.document.Boundary) r.2.2.2.1 +
    Made.size (α := Vec policy.document.VisibleParent) r.2.2.2.2.1 + Made.size (α := Vec policy.ScopedCeiling) r.2.2.2.2.2.1 +
    Made.size (α := Vec Str) r.2.2.2.2.2.2
  make r := do
    let some roles ← Made.make (α := Vec policy.document.Role) r.1 | return none
    let some bindings ← Made.make (α := Vec policy.document.Assignment) r.2.1 | return none
    let some memberships ← Made.make (α := Vec policy.document.Membership) r.2.2.1 | return none
    let some boundaries ← Made.make (α := Vec policy.document.Boundary) r.2.2.2.1 | return none
    let some parents ← Made.make (α := Vec policy.document.VisibleParent) r.2.2.2.2.1 | return none
    let some ceilings ← Made.make (α := Vec policy.ScopedCeiling) r.2.2.2.2.2.1 | return none
    let some written ← Made.make (α := Vec Str) r.2.2.2.2.2.2 | return none
    return some ⟨roles, bindings, memberships, boundaries, parents, ceilings, written⟩

/-! ### The service and its callers -/

instance : Made server.Handlers where
  Raw := Made.Raw (Vec Str) × Made.Raw (Vec Str) × Made.Raw (Vec Str) × Made.Raw (Vec Str) × Made.Raw (Vec Str) × Made.Raw (Vec Str)
  cell := 144
  size r := Made.size (α := Vec Str) r.1 + Made.size (α := Vec Str) r.2.1 + Made.size (α := Vec Str) r.2.2.1 + Made.size (α := Vec Str) r.2.2.2.1 +
    Made.size (α := Vec Str) r.2.2.2.2.1 + Made.size (α := Vec Str) r.2.2.2.2.2
  make r := do
    let some a ← Made.make (α := Vec Str) r.1 | return none
    let some b ← Made.make (α := Vec Str) r.2.1 | return none
    let some c ← Made.make (α := Vec Str) r.2.2.1 | return none
    let some d ← Made.make (α := Vec Str) r.2.2.2.1 | return none
    let some e ← Made.make (α := Vec Str) r.2.2.2.2.1 | return none
    let some f ← Made.make (α := Vec Str) r.2.2.2.2.2 | return none
    return some ⟨a, b, c, d, e, f⟩

structure Site where
  bytes : Bytes
  service : Bytes
  extensions : descriptor.extensions.AuthzExtensions
  policy : Made.Raw policy.document.Policy
  mode : context.Projection
  handlers : Made.Raw server.Handlers
  errors : authz.policy.ErrorPolicy

def Site.make (r : Site) : Result (Option Installation) := do
  let some service ← Made.make (α := Str) r.service | return none
  let some policy ← Made.make (α := policy.document.Policy) r.policy | return none
  let some handlers ← Made.make (α := server.Handlers) r.handlers | return none
  return some ⟨r.bytes, service, r.extensions, policy, r.mode, handlers, r.errors⟩

def Site.size (r : Site) : Nat := r.bytes.val.length + r.service.val.length + Made.size (α := policy.document.Policy) r.policy + Made.size (α := server.Handlers) r.handlers

instance : Made server.ResolvedGrants := .either 32 .Replace .Supplement

/-- A caller has private fields too. The constructor refuses an empty context. -/
instance : Made server.Caller where
  Raw := (Bytes × Bytes) × Made.Raw policy.Ceiling × Made.Raw (Vec policy.ScopedCeiling) × Made.Raw server.ResolvedGrants
  cell := 128
  size r := r.1.1.val.length + r.1.2.val.length + Made.size (α := policy.Ceiling) r.2.1 + Made.size (α := Vec policy.ScopedCeiling) r.2.2.1 +
    Made.size (α := server.ResolvedGrants) r.2.2.2
  make r := do
    let some principal ← Made.make (α := Str) r.1.1 | return none
    let some subject ← Made.make (α := Str) r.1.2 | return none
    let some credential ← Made.make (α := policy.Ceiling) r.2.1 | return none
    let some sites ← Made.make (α := Vec policy.ScopedCeiling) r.2.2.1 | return none
    let some grants ← Made.make (α := server.ResolvedGrants) r.2.2.2 | return none
    return some ⟨principal, subject, credential, sites, grants⟩

instance : Made alias.Alias where
  Raw := Bytes × Option (Bytes × alias.Visibility)
  cell := 104
  size r := r.1.val.length + (r.2.map fun t => t.1.val.length).getD 0
  make r := do
    let some supplied ← Made.make (α := name.Name) r.1 | return none
    match r.2 with
    | none => return some (.Missing supplied)
    | some (target, visibility) =>
      let some target ← Made.make (α := name.Name) target | return none
      return some (.Resolved supplied target visibility)

/-! ### What the host answers -/

/-- Facts name predicates and grants in any way, right or wrong. -/
instance : Made server.Presence := .any _ 56
instance : Made server.Status := .any _ 128
instance : Made server.named.PolicyOutcome := .any _ 160
instance : Made server.Observation where
  Raw := Bytes × Bytes × server.Presence
  cell := 128
  size r := r.1.val.length + r.2.1.val.length
  make r := do
    let some name ← Made.make (α := name.Name) r.1 | return none
    let some revision ← Made.make (α := Str) r.2.1 | return none
    return some ⟨name, revision, r.2.2⟩

/-- What a host says to a call that waits: an answer, or what the names of the items of a batch lead to. -/
inductive Move where
  | answer (evidence : Evidence)
  | names (revision : Str) (aliases : Mappings)

/-- Every name that an answer carries was made by the crate. -/
def RawRows := Made.Raw (Vec server.Observation)
inductive RawMove where
  | row (row : Made.Raw server.Observation)
  | policy (name revision : Str) (outcome : server.named.PolicyOutcome)
  | matched (revision : Str) (rows : RawRows)
  | parents (revision : Str) (rows : RawRows)
  | items (revision : Str) (rows : RawRows)
  | destination (row : Made.Raw server.Observation)
  | batch (revision : Str) (failures : Vec (Std.Usize × server.Status))
  | names (revision : Str) (aliases : Made.Raw (Vec alias.Alias))

def RawMove.size : RawMove → Nat
  | .row r => 128 + Made.size (α := server.Observation) r
  | .policy n r _ => 160 + n.bytes.val.length + r.bytes.val.length
  | .matched r rows => 48 + r.bytes.val.length + Made.size (α := Vec server.Observation) rows
  | .parents r rows => 48 + r.bytes.val.length + Made.size (α := Vec server.Observation) rows
  | .items r rows => 48 + r.bytes.val.length + Made.size (α := Vec server.Observation) rows
  | .destination r => 128 + Made.size (α := server.Observation) r
  | .batch r fs => 48 + r.bytes.val.length + fs.val.length * 136
  | .names r links => 48 + r.bytes.val.length + Made.size (α := Vec alias.Alias) links

def RawMove.make : RawMove → Result (Option Move)
  | .row r => do return (← Made.make (α := server.Observation) r).map fun o => .answer (.Row o)
  | .policy n r o => .ok (some (.answer (.Policy n r o)))
  | .matched r rows => do return (← Made.make (α := Vec server.Observation) rows).map fun v => .answer (.Matches r v)
  | .parents r rows => do return (← Made.make (α := Vec server.Observation) rows).map fun v => .answer (.Parents r v)
  | .items r rows => do return (← Made.make (α := Vec server.Observation) rows).map fun v => .answer (.Items r v)
  | .destination r => do return (← Made.make (α := server.Observation) r).map fun o => .answer (.Destination o)
  | .batch r fs => .ok (some (.answer (.Batch r fs)))
  | .names r links => do return (← Made.make (α := Vec alias.Alias) links).map (.names r)

/-! ## A call, played to its end -/

/-- Call sequencing only. A reply that waits for nothing takes no more moves. -/
def play (pin : server.Pin) : Reply → List Move → Result Reply
  | .Ok (.Pending p), .answer e :: ms => do play pin (← Pending.resume p e) ms
  | .Ok (.Pending p), .names r links :: ms => do play pin (← server.point.Pin.resolve_batch pin p r links) ms
  | r, _ => .ok r

/-- The evidence and the aliases of these moves. -/
def Answers (ms : List Move) : List Evidence := ms.filterMap fun | .answer e => some e | .names .. => none
def Names (ms : List Move) : List alias.Alias := (ms.map fun | .answer _ => [] | .names _ links => links.val).flatten

def opens (pin : server.Pin) (call : request.Call) (aliases : Mappings) : Bool → Result Reply
  | true => server.point.Pin.authorize_in_phases pin call aliases
  | false => server.point.Pin.authorize_with_aliases pin call aliases

/-- One call: what the host knew of its names when it began, and what it answered since. -/
structure Talk where
  phased : Bool
  aliases : Mappings
  moves : List Move

def Talk.known (t : Talk) : List alias.Alias := t.aliases.val ++ Names t.moves

def Talk.run (t : Talk) (pin : server.Pin) (call : request.Call) : Result Reply := do
  play pin (← opens pin call t.aliases t.phased) t.moves

/-! ## What no answer may show (§4.3) -/

/-- Every resource name appearing in a list of aliases was constructed by `Name::from_bytes`. -/
def WellFormedAliases (xs : List alias.Alias) : Prop :=
  ∀ a ∈ xs, match a with
    | .Missing s => AuthzProof.Canonical s
    | .Resolved s t _ => AuthzProof.Canonical s ∧ AuthzProof.Canonical t

/-- What the store of the host holds at one revision, and what else it decides. -/
structure World where
  rows : name.Name → server.Presence
  outcome : Str → server.named.PolicyOutcome
  failures : List (Std.Usize × server.Status)

def World.Present (w : World) (n : name.Name) : Prop := ∃ facts, w.rows n = .Member facts

/-- The rows in the range of a question, each once and as they are. -/
structure World.Lists (w : World) (revision : Str) (range : name.Name → Prop) (rows : List server.Observation) : Prop where
  true_ : ∀ row ∈ rows, range row.name ∧ row.row = w.rows row.name ∧ row.revision = revision ∧ w.Present row.name
  canonical : ∀ row ∈ rows, AuthzProof.Canonical row.name
  whole : ∀ n, range n → w.Present n → ∃ row ∈ rows, row.name.path = n.path
  once : (rows.map (·.name.path)).Nodup

/-- The host answers what it is asked, from its store. A late failure of a request is its own to report. -/
def World.Says (w : World) (p : Pending) (e : Evidence) : Prop :=
  ∃ t, p.tasks.val[p.cursor.val]? = some t ∧
    match t.work, e with
    | .Read d, .Row row => AuthzProof.Canonical row.name ∧ row.name.path = d.target.path ∧ row.revision = p.revision ∧ row.row = w.rows d.target
    | .Resolve _ range, .Matches r rows | .FilterParents _ range, .Parents r rows => r = p.revision ∧ w.Lists r (Hierarchy.Binds range) rows.val
    | .FilterItems _ ranges, .Items r rows => r = p.revision ∧ w.Lists r (fun n => ∃ q ∈ ranges.val, Hierarchy.Binds q n) rows.val
    | .Destination parent id ranges _, .Destination row => AuthzProof.Canonical row.name ∧ Enforcement.DestinationFits p parent id ranges row ∧ row.row = w.rows row.name
    | .PartialBatch, .Batch r fs => r = p.revision ∧ fs.val = w.failures
    | .HandlerPolicy id, .Policy n r o | .DeploymentPolicy id, .Policy n r o => n = id ∧ r = p.revision ∧ o = w.outcome id
    | _, _ => False

/-- The whole talk is with one store: every question is answered from it, and every name is looked up once. -/
inductive World.Tells (w : World) (pin : server.Pin) : Reply → List Move → Reply → Prop
  | over {r} : (∀ p, r ≠ .Ok (.Pending p)) → Tells w pin r [] r
  | answer {p e r ms last} : w.Says p e → Pending.resume p e = .ok r → Tells w pin r ms last → Tells w pin (.Ok (.Pending p)) (.answer e :: ms) last
  | names {p revision links r ms last} : (∃ t, p.tasks.val[p.cursor.val]? = some t ∧ t.work = .BatchAliases) →
      revision = p.revision → server.point.Pin.resolve_batch pin p revision links = .ok r → Tells w pin r ms last →
      Tells w pin (.Ok (.Pending p)) (.names revision links :: ms) last

/-- How one request ends. A batch with partial results ends request by request. The status is compared without the notices, which only the
    operator sees. -/
inductive End where
  | refused (status : server.Status)
  | released (effects : List server.Effect)

def bare (s : server.Status) : server.Status := {s with alerts := Vec.new _}

def EndsAs : Reply → Option Std.Usize → End → Prop
  | .Err ⟨.AllFailed _ fs, _, _⟩, some i, e => ∃ f ∈ fs.val, f.index = i ∧ e = .refused ⟨.Single f.refusal, f.domain, Vec.new _⟩
  | .Err s, _, e => e = .refused (bare s)
  | .Ok (.Ready r), none, e => e = .released r.effects.val
  | .Ok (.Ready r), some i, e => (∃ s, (i, s) ∈ r.failed.val ∧ e = .refused (bare s)) ∨
      (∀ s, (i, s) ∉ r.failed.val) ∧ ∃ x, Ready.effect_of r i = .ok (some x) ∧ e = .released [x]
  | .Ok (.Pending _), _, _ => False

/-- Check `c` names a resource of the service that has to exist. What the request creates need not, nor what it creates if that is missing. -/
def Needed (s : server.Server) (m : descriptor.Method) (upserts : Prop) (c : request.Check) (n : name.Name) : Prop :=
  c.address = .Concrete n ∧ Enforcement.Represented s.store.catalog n ∧ ¬ Enforcement.CreatesTarget c ∧
    ¬ (upserts ∧ Enforcement.Addressed m c ∧ Enforcement.ResourceTarget c.target)

/-- Every requirement on one request holds, and every resource it names is there. An atomic batch is one request. Then the answer is no longer about
    permission, and the call goes on. -/
def Cleared (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (w : World) (E : List Evidence) (item : Option Std.Usize) : Prop :=
  let holds (upserts : Prop) (c : request.Check) := Released.Granted s a m E c ∧ ∀ n, Needed s m upserts c n → w.Present n
  (∀ c ∈ plan.operation.val, holds (Enforcement.Idempotent m plan ∧ ¬ Enforcement.Kind m plan.operation .Delete) c) ∧
    ∀ i : Std.Usize, item = none ∨ item = some i → ∀ it, plan.items.val[i.val]? = some it → ∀ c ∈ it.checks.val, holds (Enforcement.ItemUpserts plan i) c

/-- This request passes. Or another one of its batch does, and the batch as a whole is invalid, which is said instead of what each request failed with. -/
def Passes (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (w : World) (E : List Evidence) (item : Option Std.Usize) (last : Reply) : Prop :=
  Cleared s a m plan w E item ∨ item ≠ none ∧ (∃ domain alerts, last = .Err ⟨.Single .InvalidArgument, domain, alerts⟩) ∧
    ∃ j : Std.Usize, j.val < plan.items.val.length ∧ Cleared s a m plan w E (some j)

/-- The request of a batch with partial results that ends by itself, or nothing for a call that ends as one. -/
def Unit_ (m : descriptor.Method) (plan : request.Plan) (item : Option Std.Usize) : Prop :=
  (item ≠ none ↔ Enforcement.IsPartial m plan) ∧ ∀ i, item = some i → i.val < plan.items.val.length

/-- **No answer shows that a name led somewhere.** Talk about one call twice, with one store. The second time some names lead to what the caller may not
    see, and the first time the host does not know these names. Each request passes the second time, or ends as it did the first time. -/
def Unshown (pin : server.Pin) (call : request.Call) : Prop :=
  ∀ m, Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val (some m) → m.disposition = .Requirements →
  ∀ (unknown hidden : Talk) (w : World), unknown.phased = hidden.phased →
    AliasViews.Swapped unknown.aliases.val hidden.aliases.val →
    AliasViews.Swapped (Names unknown.moves) (Names hidden.moves) →
    AliasViews.AsWritten hidden.known →
    WellFormedAliases unknown.known → WellFormedAliases hidden.known →
    ∀ first first' last last', opens pin call unknown.aliases unknown.phased = .ok first → opens pin call hidden.aliases hidden.phased = .ok first' →
      w.Tells pin first unknown.moves last → w.Tells pin first' hidden.moves last' →
      ∀ plan (known : Mappings), known.val = hidden.known → Binder.FullBody Binder.JsonBody pin.server.store.catalog m call known (some plan) →
      ∀ item, Unit_ m plan item → Passes pin.server pin.authority m plan w (Answers hidden.moves) item last' ∨
        ∀ e, EndsAs last' item e → EndsAs last item e

/-- What is known of row `n` gives the caller nothing: no key passes on it (neither unconditionally nor on its facts). Nor may the caller learn
    that it is missing, by its own name or from a question that could find it. -/
structure Unseeable (pin : server.Pin) (n : name.Name) (row : server.Presence) : Prop where
  no_est : ∀ key, ¬ Decision.Established pin.authority.rules.val key n
  useless : ∀ key facts, row = .Member facts → ¬ Decision.Allows pin.authority.rules.val key n facts pin.server.errors pin.authority.subject pin.authority.revision
  named : ¬ Enforcement.ReportsMissing pin.server pin.authority.rules.val n
  ranged : ∀ key q, Hierarchy.Binds q n → ¬ Enforcement.DisclosesZero pin.server.store.catalog pin.authority.rules.val (Enforcement.Boundaries pin.server) pin.server.errors key (Enforcement.singleton q)

/-- Identifiers that a call asks for in many places are unique across them, as AIP-159 requires: no other row is in a range of `plan` that holds `n`. -/
def Sole (w : World) (plan : request.Plan) (n : name.Name) : Prop :=
  ∀ c, (c ∈ plan.operation.val ∨ ∃ it ∈ plan.items.val, c ∈ it.checks.val) → Enforcement.ResourceTarget c.target → ∀ q, c.address = .Wildcard q →
    Hierarchy.Binds q n → ∀ n', Hierarchy.Binds q n' → w.Present n' → n'.path = n.path

/-- **No answer shows that a row is there**, if it gives the caller nothing and the caller may not learn that it is missing. Two stores differ in such
    rows alone. Each request passes with the one that has them, or ends the same with both. -/
def Unlisted (pin : server.Pin) (call : request.Call) : Prop :=
  ∀ m, Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val (some m) → m.disposition = .Requirements →
  ∀ (t t' : Talk) (w w' : World), t.phased = t'.phased →
    t.aliases = t'.aliases → Names t.moves = Names t'.moves →
    WellFormedAliases t.known →
    w.outcome = w'.outcome → w.failures = w'.failures →
    ∀ first first' last last', opens pin call t.aliases t.phased = .ok first → opens pin call t'.aliases t'.phased = .ok first' →
      w.Tells pin first t.moves last → w'.Tells pin first' t'.moves last' →
      ∀ plan (known : Mappings), known.val = t.known → Binder.FullBody Binder.JsonBody pin.server.store.catalog m call known (some plan) →
      (∀ n, w.rows n = w'.rows n ∨ w'.rows n = .Absent ∧ Unseeable pin n (w.rows n) ∧ Sole w plan n) →
      ∀ item, Unit_ m plan item → Passes pin.server pin.authority m plan w (Answers t.moves) item last ∨ ∀ e, EndsAs last item e → EndsAs last' item e

/-! ## Served reads, named calls, catalogs and client deliveries -/

/-- A list of pattern atoms matches a path. -/
def MatchesAtoms (atoms : List domain.Atom) (segs : Hierarchy.Path) : Prop :=
  atoms.length = segs.length ∧
    ∀ (i : Nat) (hi : i < atoms.length) (hj : i < segs.length),
      Hierarchy.Describes (atoms[i]'hi) (segs[i]'hj)

/-- The patterns against which a binding matches its target (`Binding::target_patterns`). -/
def BindingDomain (b : descriptor.Binding) (segs : Hierarchy.Path) : Prop :=
  match b.target with
  | .ParentOf _ => ∃ p ∈ b.patterns.val, MatchesAtoms (Hierarchy.above p.atoms.val) segs
  | _ => Hierarchy.Domain b.patterns.val segs

/-- Every unconditional requirement of `m` binds `target` (or its direct parent). -/
def BindsTarget (m : descriptor.Method) (target : name.Name) : Prop :=
  ∀ r ∈ m.requirements.val, r.condition = none →
    match r.binding.target with
    | .Root => True
    | .Resource _ => BindingDomain r.binding (target.segments.val.map NameFields.octets)
    | .Parent _ | .ParentOf _ => ∃ parent, Enforcement.DirectParent target parent ∧
        BindingDomain r.binding (parent.segments.val.map NameFields.octets)

/-- The unconditional read checks of each address-only Get or List method serving `target`'s resource type. -/
def ServedReads (cat : descriptor.Catalog) (target : name.Name) (read : List (Str × descriptor.Target)) : Prop :=
  ∃ r ∈ cat.resources.val, Hierarchy.Domain r.patterns.val (target.segments.val.map NameFields.octets) ∧
    ∃ m ∈ cat.methods.val, Enforcement.Observer r.resource_type m ∧
      BindsTarget m target ∧ read = (Enforcement.ReadTests m).val

/-- Static visibility of one requirement of a served read at `target`, without row facts. -/
def ReadReqStatic (s : server.Server) (a : server.Authority) (target : name.Name) (req : Str × descriptor.Target) :
    server.flow.ReadVisibility → Prop
  | .Allowed =>
    match req.2 with
    | .Root => Decision.Established a.rules.val req.1 Enforcement.ResumeRoot
    | .Parent _ | .ParentOf _ => ∃ parent, Enforcement.DirectParent target parent ∧ Decision.Established a.rules.val req.1 parent
    | .Resource _ => Decision.Established a.rules.val req.1 target
  | .Pending =>
    ∃ f, req.2 = .Resource f ∧ ¬ Decision.Established a.rules.val req.1 target ∧ ¬ Decision.Refused a.rules.val req.1 target s.errors ∧
      Demands.Supported a.rules.val req.1 target s.handlers.predicates.val
  | .Refused =>
    match req.2 with
    | .Root => ¬ Decision.Established a.rules.val req.1 Enforcement.ResumeRoot
    | .Parent _ | .ParentOf _ => ∀ parent, Enforcement.DirectParent target parent → ¬ Decision.Established a.rules.val req.1 parent
    | .Resource _ => Decision.Refused a.rules.val req.1 target s.errors ∨
        (¬ Decision.Established a.rules.val req.1 target ∧ ¬ Demands.Supported a.rules.val req.1 target s.handlers.predicates.val)

/-- Dynamic evaluation of one requirement of a served read at `target`, given row facts. -/
def ReadReqDynamic (s : server.Server) (a : server.Authority) (target : name.Name) (facts : policy.Facts) (req : Str × descriptor.Target) : Prop :=
  match req.2 with
  | .Root => Decision.Established a.rules.val req.1 Enforcement.ResumeRoot
  | .Parent _ | .ParentOf _ => ∃ parent, Enforcement.DirectParent target parent ∧ Decision.Established a.rules.val req.1 parent
  | .Resource _ => Decision.Established a.rules.val req.1 target ∨
      (¬ Decision.Refused a.rules.val req.1 target s.errors ∧ Demands.Supported a.rules.val req.1 target s.handlers.predicates.val ∧
        Decision.Allows a.rules.val req.1 target facts s.errors a.subject a.revision)

/-- Keyless empty-resource refusal carrying the pin's operator alerts. -/
def PinRefusal (pin : server.Pin) (st : server.Status) : Prop :=
  ∃ base, Denial.Formatted (Grants.Domain pin.server) pb%"" pb%"" base ∧ st = {base with alerts := pin.authority.alerts}

/-- Server fault carrying the pin's operator alerts. -/
def PinFault (pin : server.Pin) (st : server.Status) : Prop :=
  st = ⟨.Single .ServerFault, Grants.Domain pin.server, pin.authority.alerts⟩

/-- Full specification of `Pin::check_served_read` and `ReadCheck::finish`. -/
def ServedReadSpec (pin : server.Pin) (target : name.Name) (sr : server.point.ServedRead) : Prop :=
  let staticAllows := ∃ read, ServedReads pin.server.store.catalog target read ∧ read ≠ [] ∧
    ∀ req ∈ read, ReadReqStatic pin.server pin.authority target req .Allowed
  let staticRefused := ∀ read, ServedReads pin.server.store.catalog target read → read = [] ∨
    ∃ req ∈ read, ReadReqStatic pin.server pin.authority target req .Refused
  (sr = .Readable ↔ staticAllows) ∧ (sr = .Hidden ↔ staticRefused) ∧
    ∀ rc, sr = .NeedsFacts rc →
      ∀ obsRaw : Made.Raw server.Observation, Made.size (α := server.Observation) obsRaw ≤ Storage.userEnd →
        ∃ mo, Made.make (α := server.Observation) obsRaw = .ok mo ∧ ∀ obs, mo = some obs →
          ∃ fr, server.point.ReadCheck.finish rc obs = .ok fr ∧
            ((obs.revision ≠ pin.authority.revision ∨ obs.name ≠ target) → ∃ st, fr = .Err st ∧ PinFault pin st) ∧
            (obs.revision = pin.authority.revision ∧ obs.name = target →
              (fr = .Ok .Readable ∨ fr = .Ok .Hidden) ∧
              (fr = .Ok .Readable ↔ ∃ facts, obs.row = .Member facts ∧ ∃ read, ServedReads pin.server.store.catalog target read ∧ read ≠ [] ∧
                ∀ req ∈ read, ReadReqDynamic pin.server pin.authority target facts req))

/-- Full specification of `Pin::named_call` and `NamedCall::texts`. -/
def NamedCallSpec (pin : server.Pin) (call : request.Call) : Prop :=
  ∃ res, server.named.Pin.named_call pin call = .ok res ∧
    (∀ m, Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val (some m) →
      match m.disposition with
      | .HandlerPolicy _ | .Undeclared =>
        (¬ (∃ msg, Binder.ReadsBody Binder.JsonBody pin.server.store.catalog.schema m call msg) → ∃ st, res = .Err st ∧ PinRefusal pin st) ∧
        (∀ msg, Binder.ReadsBody Binder.JsonBody pin.server.store.catalog.schema m call msg →
          ∃ nc, res = .Ok nc ∧ ∀ pathRaw : Bytes, pathRaw.val.length ≤ Storage.userEnd →
            ∃ mp, Made.make (α := Str) pathRaw = .ok mp ∧ ∀ path, mp = some path →
              ∃ tr, server.named.NamedCall.texts nc path = .ok tr ∧
                ∃ opt, descriptor.register.Catalog.text_always_set nc.catalog nc.method path = .ok opt ∧
                  match opt with
                  | none => ∃ st, tr = .Err st ∧ PinFault pin st
                  | some always_set => ∃ found, request.texts nc.message path always_set = .ok found ∧
                      match found with
                      | none => ∃ st, tr = .Err st ∧ PinRefusal pin st
                      | some xs => ∃ spellings, tr = .Ok spellings ∧ spellings.val.map (·.text) = xs.val)
      | .Requirements | .Unimplemented => ∃ st, res = .Err st ∧ PinFault pin st) ∧
    (Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val none → ∃ st, res = .Err st ∧ PinRefusal pin st)

/-- UTF-8 JSON manifest encoding `cat` with `schemaVersion: 1`, `descriptorEtag`, `service`, and all catalog sections. -/
def ValidManifest (cat : descriptor.Catalog) (tag : Str) (raw : List Std.U8) : Prop :=
  ∃ bytes : Slice Std.U8, bytes.val = raw ∧ (∃ text, core.str.converts.from_utf8 bytes = .ok (.Ok text)) ∧
    (pb%"{\"schemaVersion\":1,\"descriptorEtag\":").bytes.val <+: raw ∧
    (raw.length ≤ 4194304 →
      ∃ doc : json.Document, json.parse bytes true = .ok (.Ok doc) ∧
        ∃ pairs, doc.nodes.val[doc.root.val]? = some (json.Value.Object pairs) ∧
          (∃ i, (pb%"schemaVersion", i) ∈ pairs.val ∧ doc.nodes.val[i.val]? = some (json.Value.Number (pb%"1").bytes)) ∧
          (∃ i, (pb%"descriptorEtag", i) ∈ pairs.val ∧ doc.nodes.val[i.val]? = some (json.Value.String tag)) ∧
          (∃ i, (pb%"service", i) ∈ pairs.val ∧ doc.nodes.val[i.val]? = some (json.Value.String cat.selected)) ∧
          (∃ i, (pb%"enabledExtensions", i) ∈ pairs.val) ∧
          (∃ i, (pb%"resources", i) ∈ pairs.val) ∧
          (∃ i, (pb%"keys", i) ∈ pairs.val) ∧
          (∃ i, (pb%"methods", i) ∈ pairs.val) ∧
          (∃ i, (pb%"messages", i) ∈ pairs.val) ∧
          (∃ i, (pb%"enums", i) ∈ pairs.val))

/-- `Catalog::diagnose` agrees with `Catalog::interpret_with` and always emits at least one diagnostic on refusal. -/
def Diagnosed (i : Installation) : Prop :=
  ∃ diag, descriptor.register.diagnose.Catalog.diagnose i.bytes i.service i.extensions = .ok diag ∧
    (∀ cat, diag = .Ok cat ↔ Interpreted i (.Ok cat)) ∧
    (∀ ds, diag = .Err ds → ds.val ≠ [])

/-- ETag, manifest export, capability diff and role expansion on an interpreted catalog. -/
def CatalogSurface (cat : descriptor.Catalog) : Prop :=
  (∃ out tag, Canonical.Canonical cat out ∧ server.etag.descriptor_etag cat = .ok tag ∧
    Sha256.nats tag.bytes.val = Sha256.quoted (Sha256.nats out) ∧
    ∃ m, server.manifest.Catalog.manifest cat = .ok m ∧
      ∃ raw : List Std.U8, ValidManifest cat tag raw ∧
        if raw.length ≤ 67108864 then m.map (·.val) = some raw else m = none) ∧
  ∀ (prev : Option descriptor.Catalog), (∀ c, prev = some c → ∃ old : Installation, Interpreted old (.Ok c)) →
    ∀ rolesRaw : Made.Raw (Vec policy.document.Role), Made.size (α := Vec policy.document.Role) rolesRaw ≤ Storage.userEnd →
      ∃ mr, Made.make (α := Vec policy.document.Role) rolesRaw = .ok mr ∧ ∀ roles, mr = some roles →
        (∃ d, policy.evolution.Catalog.capability_diff cat prev roles.deref = .ok d ∧ Evolution.Released cat prev roles.val d) ∧
        ∀ r ∈ roles.val, Gives Eq (policy.evolution.Catalog.expand_role cat r) (Evolution.Expanded cat r)

/-- Exact specification of `Client::finish` across all five `Delivery` variants, including non-reply outcomes. -/
def ClientFinished (c : client.Client) (t : client.Ticket) (d : client.Delivery) (now : freshness.Timestamp)
    (out : client.Receipt × client.Client) : Prop :=
  match d with
  | .TransportError | .Cancelled =>
    Gives.Pick (ClientLaws.CurrentTicket c t) (· = (.Unchanged, ClientLaws.DeliveryBase c)) (· = (.Ignored, c)) out
  | .Malformed => ClientLaws.ReceivesMalformed c t out
  | .Typed r => Client.Delivers c t r now out
  | .RawBytes enc bytes =>
    ∃ dec : core.result.Result context.Response context.ContextError,
      (match enc with
      | .Protobuf => context.codec.Response.decode_protobuf bytes.deref
      | .ProtoJson => context.codec.Response.decode_protojson bytes.deref) = .ok dec ∧
      match dec with
      | .Ok r => Client.Delivers c t r now out
      | .Err .UnknownProfile =>
        Gives.Pick (ClientLaws.CurrentTicket c t) (· = ClientLaws.Refusal (ClientLaws.DeliveryBase c) .WrongProfile) (· = (client.Receipt.Ignored, c)) out
      | .Err _ => ClientLaws.ReceivesMalformed c t out

/-! ## One call, whatever it says and whatever the host answers -/

/-- What is released was permitted, at every point of the talk. -/
def Permitted (pin : server.Pin) (call : request.Call) (t : Talk) (last : Reply) : Prop :=
  ∀ ready, last = .Ok (.Ready ready) → ∀ m, Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val (some m) →
    ∃ (used rest : List Move) (known : Mappings), t.moves = used ++ rest ∧ known.val = t.aliases.val ++ Names used ∧
      Released.Proven pin.server pin.authority call known (Answers used) ready m

/-- What is found wrong with a request, or missing, is said only to a caller whose permissions were examined
    (both for whole-call refusals and for individual failed items of a partial batch). -/
def Examined (pin : server.Pin) (call : request.Call) (t : Talk) (last : Reply) : Prop :=
  (∀ status, last = .Err status → Handler.reason status.failure = .InvalidArgument ∨ Handler.reason status.failure = .NotFound ∨ Handler.reason status.failure = .AlreadyExists →
    ∀ m, Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val (some m) →
      ∃ (used rest : List Move) (known : Mappings), t.moves = used ++ rest ∧ known.val = t.aliases.val ++ Names used ∧
        Released.Examined pin.server pin.authority call known (Answers used) m) ∧
  (∀ ready idx status, last = .Ok (.Ready ready) → (idx, status) ∈ ready.failed.val →
    Handler.reason status.failure = .InvalidArgument ∨ Handler.reason status.failure = .NotFound ∨ Handler.reason status.failure = .AlreadyExists →
    ∀ m, Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val (some m) →
      ∃ (used rest : List Move) (known : Mappings), ∃ msg plan it, t.moves = used ++ rest ∧ known.val = t.aliases.val ++ Names used ∧
        m.disposition = .Requirements ∧
        Binder.ReadsBody Binder.JsonBody pin.server.store.catalog.schema m call msg ∧
        Authorization.Bound pin.server.store.catalog m call known (some plan) ∧
        plan.items.val[idx.val]? = some it ∧
        (∀ c ∈ plan.operation.val, Released.Checked pin.server pin.authority m (Answers used) c) ∧
        ((status = Handler.absent (Grants.Domain pin.server) ∧ Enforcement.Hides plan.operation.val) ∨
          (∀ c ∈ it.checks.val, Released.Checked pin.server pin.authority m (Answers used) c ∨
            c.address = .Unbound ∧ Enforcement.Told pin.server pin.authority m plan it) ∧
          ∀ r ∈ m.requirements.val, (r.binding.per_item = true → ¬ Binder.IsEmptyBatch msg m) →
            PlanRequires.Requires msg m (.Verified known) r (Released.Checked pin.server pin.authority m (Answers used))
              (fun j c => j = idx → Released.Checked pin.server pin.authority m (Answers used) c ∨
                c.address = .Unbound ∧ Enforcement.Told pin.server pin.authority m plan it)))

/-- Every public function that a pin offers answers, whatever it is asked. -/
structure Usable (pin : server.Pin) : Prop where
  settled : ∀ (call : request.Call) (raw : List RawMove) (phased : Bool) (names : Made.Raw (Vec alias.Alias)),
    call.rpc.bytes.val.length + call.body.val.length + Made.size (α := Vec alias.Alias) names + (raw.map RawMove.size).sum ≤ Storage.userEnd →
    ∃ aliases, Made.make (α := Vec alias.Alias) names = .ok aliases ∧ ∃ moves, raw.mapM RawMove.make = .ok moves ∧
      ∀ links ms, aliases = some links → moves.mapM id = some ms →
        ∃ last, (Talk.mk phased links ms).run pin call = .ok last ∧ Permitted pin call ⟨phased, links, ms⟩ last ∧ Examined pin call ⟨phased, links, ms⟩ last
  quiet : ∀ call, Unshown pin call ∧ Unlisted pin call
  named : ∀ call : request.Call, call.rpc.bytes.val.length + call.body.val.length ≤ Storage.userEnd → NamedCallSpec pin call
  points : ∀ key (b : Bytes), b.val.length ≤ Storage.userEnd → ∃ n, Made.make (α := name.Name) b = .ok n ∧ ∀ target, n = some target →
    Gives Eq (server.point.Pin.check pin key (some target)) (PointCheck.Answer pin key (some target)) ∧
    (∃ sr, server.point.Pin.check_served_read pin target = .ok sr ∧ ServedReadSpec pin target sr) ∧
    ∃ b, server.point.Pin.may_report_missing pin target = .ok b ∧ (b = true ↔ Enforcement.ReportsMissing pin.server pin.authority.rules.val target)

/-! ## The deployment -/

/-- What only the host can answer for. The rest of what a run needs follows from its bytes. -/
structure Duties (s : server.Server) (acts : List Act) (seen : List (Seen × server.Server)) : Prop where
  /-- Shared proofs came from servers of one history, and no two sessions have one digest. -/
  shared : ∀ caller revision q snapshot aliases reuse, Act.reuse caller revision q snapshot aliases reuse ∈ acts →
    ∀ t, (t = s ∨ ∃ out ∈ seen, t = out.2) → ∃ f : ProjectionCache.Fleet, f.servers t ∧ f.callers caller ∧ f.Coherent ∧ ∀ p ∈ reuse.proofs.val, ProjectionCache.Lent f p
  /-- One snapshot token names one publication and one caller. -/
  vouched : Vouched (Posts seen)

/-- What a program asks a service, as bytes. -/
inductive RawAct where
  | replace (policy : Made.Raw policy.document.Policy)
  | immediate (caller : Made.Raw server.Caller) (call : request.Call)
  | rpc (caller : Made.Raw server.Caller) (revision : Bytes) (call : request.Call) (aliases : Made.Raw (Vec alias.Alias))
  | point (caller : Made.Raw server.Caller) (revision : Bytes) (key : Str) (target : Made.Raw (Option name.Name))
  | web (caller : Made.Raw server.Caller) (revision : Bytes) (rest : Transcoding.Rest) (aliases : Made.Raw (Vec alias.Alias))
  | ask (caller : Made.Raw server.Caller) (service : Bytes) (anchors : Made.Raw (Vec name.Name)) (maximum : context.Profile) (floor : Made.Raw (Option Str))
      (source : freshness.Source) (proof session : Made.Raw freshness.Timestamp) (through : Option (Bytes × Made.Raw (Vec alias.Alias) × Option server.cache.Reuse))

def RawAct.size : RawAct → Nat
  | .replace p => Made.size (α := policy.document.Policy) p
  | .immediate c call => Made.size (α := server.Caller) c + call.rpc.bytes.val.length + call.body.val.length
  | .rpc c r call links => Made.size (α := server.Caller) c + r.val.length + call.rpc.bytes.val.length + call.body.val.length + Made.size (α := Vec alias.Alias) links
  | .point c r k t => Made.size (α := server.Caller) c + r.val.length + k.bytes.val.length + Made.size (α := Option name.Name) t
  | .web c r rest links => Made.size (α := server.Caller) c + r.val.length + rest.rpc.bytes.val.length + rest.template.bytes.val.length + rest.target.bytes.val.length + rest.body.val.length +
      (rest.headers.val.map fun h => 40 + h.1.bytes.val.length + h.2.bytes.val.length).sum + Made.size (α := Vec alias.Alias) links
  | .ask c s ns _ f _ _ _ t => Made.size (α := server.Caller) c + s.val.length + Made.size (α := Vec name.Name) ns + Made.size (α := Option Str) f +
      (t.map fun t => t.1.val.length + Made.size (α := Vec alias.Alias) t.2.1).getD 0

/-- What these bytes make: a policy to publish, or another act. -/
def RawAct.make : RawAct → Result (Option (policy.document.Policy ⊕ Act))
  | .replace p => do return (← Made.make (α := policy.document.Policy) p).map .inl
  | .immediate c call => do return (← Made.make (α := server.Caller) c).map fun c => .inr (.serve (.immediate c call))
  | .rpc c r call links => do
    let some c ← Made.make (α := server.Caller) c | return none
    let some r ← Made.make (α := Str) r | return none
    return (← Made.make (α := Vec alias.Alias) links).map fun links => .inr (.serve (.rpc c r call links))
  | .point c r k t => do
    let some c ← Made.make (α := server.Caller) c | return none
    let some r ← Made.make (α := Str) r | return none
    return (← Made.make (α := Option name.Name) t).map fun t => .inr (.serve (.point c r k t))
  | .web c r rest links => do
    let some c ← Made.make (α := server.Caller) c | return none
    let some r ← Made.make (α := Str) r | return none
    return (← Made.make (α := Vec alias.Alias) links).map fun links => .inr (.web c r rest links)
  | .ask c s ns maximum f source proof session through => do
    let some c ← Made.make (α := server.Caller) c | return none
    let some s ← Made.make (α := Str) s | return none
    let some ns ← Made.make (α := Vec name.Name) ns | return none
    let some f ← Made.make (α := Option Str) f | return none
    let some proof ← Made.make (α := freshness.Timestamp) proof | return none
    let some session ← Made.make (α := freshness.Timestamp) session | return none
    let q : context.Query := ⟨s, ns, maximum, f⟩
    let snapshot : context.Snapshot := ⟨source, proof, session⟩
    match through with
    | none => return some (.inr (.ask c q snapshot))
    | some (r, links, reuse) =>
      let some r ← Made.make (α := Str) r | return none
      let some links ← Made.make (α := Vec alias.Alias) links | return none
      return some (.inr (match reuse with
        | none => .relay c r q snapshot links
        | some reuse => .reuse c r q snapshot links reuse))

/-- The act of a run that a program asks for. A policy to publish is one whose names and text are what their types promise, and every made one is. -/
def Said : policy.document.Policy ⊕ Act → Act → Prop
  | .inl p, x => ∃ draft : Publication.Proposal, draft.val = p ∧ x = .serve (.replace draft)
  | .inr a, x => x = a

instance : Made alias.AliasHint where
  Raw := Bytes × Option (Option Bytes)
  cell := 104
  size r := r.1.val.length + ((r.2.join).map fun t => t.val.length).getD 0
  make r := do
    let some supplied ← Made.make (α := name.Name) r.1 | return none
    match r.2 with
    | none => return some (.Unknown supplied)
    | some none => return some (.InPlace supplied)
    | some (some target) =>
      let some target ← Made.make (α := name.Name) target | return none
      return some (.Resolved supplied target)

open AdviceOffer AdviceAgreed in
/-- **What a client is told.** A client starts from the service's descriptors, and hears any answers of the run, any bytes that do not decode, and nothing else. It can
    then be asked about any call, or handed any `Delivery` (reply bytes, malformed, transport error, or cancellation). Each verdict is what the service answers, and what
    the service allows is offered once the client has heard it. The host vouches that its hints do not contradict the aliases that the service is given. -/
def Honest (i : Installation) (last : server.Server) (seen : List (Seen × server.Server)) : Prop :=
  ∀ cat session retention events, Hears i (Posts seen) cat events →
    ∃ inputs initial, List.Forall₂ ClientDecoded.Decodes events inputs ∧ client.Client.new cat session retention = .ok initial ∧
      ∀ c0, initial = .Ok c0 → ∃ outputs c, History.Trace (History.Executes ClientHistory.call) c0 inputs outputs c ∧
        (∀ ticket delivery now,
          (match delivery with
            | .RawBytes _ bytes => bytes.val.length ≤ Storage.userEnd ∧ ∀ r, Client.AppendRoom c ticket r now
            | .Typed r => Client.Received r.contexts.val ∧ Client.AppendRoom c ticket r now
            | .Malformed | .TransportError | .Cancelled => True) →
          ∃ out, client.Client.finish c ticket delivery now = .ok out ∧ ClientFinished c ticket delivery now out ∧ Client.WellState out.2 ∧
            ((delivery = .TransportError ∨ delivery = .Cancelled) →
              out.2.history = c.history ∧ out.2.floor = c.floor ∧ out.2.subject = c.subject ∧ out.2.loaded_etag = c.loaded_etag)) ∧
        ∀ now maximum (call : request.Call) (ceiling : Made.Raw policy.Ceiling) (hints : Made.Raw (Vec alias.AliasHint)) (aliases : Made.Raw (Vec alias.Alias)),
          call.rpc.bytes.val.length + call.body.val.length + Made.size (α := policy.Ceiling) ceiling + Made.size (α := Vec alias.AliasHint) hints +
            Made.size (α := Vec alias.Alias) aliases ≤ Storage.userEnd →
          ∃ c' h' a', Made.make (α := policy.Ceiling) ceiling = .ok c' ∧ Made.make (α := Vec alias.AliasHint) hints = .ok h' ∧ Made.make (α := Vec alias.Alias) aliases = .ok a' ∧
            ∀ ceiling hints aliases, c' = some ceiling → h' = some hints → a' = some aliases →
              ∃ offer, client.Advice.offer_with_aliases ⟨c.catalog, c.history, now, maximum⟩ call ceiling hints = .ok offer ∧
                OfferedUnder (.Advisory hints) ⟨c.catalog, c.history, now, maximum⟩ call ceiling offer ∧
                Lifetime.Forthcoming (Posts seen) c now maximum ceiling call hints offer ∧
                (Enforcement.ValidMappings c.catalog aliases → Consistent c.catalog call hints aliases →
                  ∀ o, offer = .Ok o → Lifetime.Told i (Posts seen) last c ceiling call hints aliases o)

/-- **The chain.** Take any bytes as descriptors and service name, and any policy, handlers and limits a program can make. `diagnose` agrees with registration, and every
    accepted catalog has its ETag, manifest, capability diff and role expansion. The service starts or refuses, in the one way that the rules give. Then any list of edits,
    calls, HTTP requests, checks and context queries has one outcome, the one the rules give. Every call, resumed with any answers of the host in any number of steps, ends;
    what it releases was permitted, what it finds wrong is said after that, and nothing it says shows what the caller may not see. -/
def Chain : Prop :=
  (∀ (tokRaw : Bytes) (rev : freshness.Revision), tokRaw.val.length ≤ Storage.userEnd →
    ∃ mt, Made.make (α := Str) tokRaw = .ok mt ∧ ∀ tok, mt = some tok →
      Gives Eq (freshness.Source.current tok) (FreshnessLaws.CurrentSource tok none) ∧
      Gives Eq (freshness.Source.current_at tok rev) (FreshnessLaws.CurrentSource tok (some rev))) ∧
  ∀ site : Site, site.size ≤ Storage.userEnd → ∃ made, site.make = .ok made ∧ ∀ i, made = some i →
    Diagnosed i ∧
    (∀ cat, Interpreted i (.Ok cat) → CatalogSurface cat) ∧
    ∃ start, Authorization.boot i = .ok start ∧ (∀ r, Authorization.Boots i r ↔ r = start) ∧
      ∀ s, start = .running s →
        server.Server.manifest s = server.manifest.Catalog.manifest s.store.catalog ∧
        ∀ raw : List RawAct, (∀ x ∈ raw, x.size ≤ Storage.userEnd) →
          ∃ acts, raw.mapM RawAct.make = .ok acts ∧ ∀ asked, acts.mapM id = some asked → ∃ xs, List.Forall₂ Said asked xs ∧
            ∃ seen last, History.Trace (History.Executes Lifetime.act) s xs seen last ∧ (Duties s xs seen →
              History.Trace Lifetime.Rule s xs seen last ∧
              (∀ out ∈ seen, (∀ pin reply, out.1 = .served (.rpc pin reply) → Usable pin)) ∧
              Honest i last seen)

end AuthzProof.Chain
