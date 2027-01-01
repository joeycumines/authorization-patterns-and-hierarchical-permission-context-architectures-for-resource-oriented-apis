module
public import AuthzProof.PointCheck
public import AuthzProof.Resolver

/-! §§3.2–3.8, 4.2–4.3. From raw descriptors through a serving policy
    and a pinned decision. These are sequences of translated public calls.
    All the rejection stages remain distinct. No theorem starts by
    assuming that interpretation, policy validation or pinning succeeded. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FromDescriptors
open Gives SchemaRules Grants Publication

structure Installation where
  bytes : Slice Std.U8
  service : Str
  extensions : descriptor.extensions.AuthzExtensions
  policy : policy.document.Policy
  mode : context.Projection
  handlers : server.Handlers
  errors : authz.policy.ErrorPolicy

def Interpreted (i : Installation) :=
  CatalogMeaning MethodReaders i.bytes i.service i.extensions false false

/-- Each successful owned allocation is live in the target's user map.
    The two predicates on policy and caller data express Rust representation
    facts (UTF-8, canonical names); they do not validate grants. -/
structure Inputs (i : Installation) (caller : server.Caller) : Prop where
  policy : PolicyInput i.policy
  callerData : CallerData caller
  held : Storage.Addressable 72 i.policy.ceilings.val.length
  own : Storage.Addressable 72 caller.sites.val.length
  supplied : Storage.Addressable 136 (Storage.supplied caller).val.length
  live : ∀ c, Interpreted i (.Ok c) → Resident c
  simultaneous : ∀ c, Interpreted i (.Ok c) →
    CoResident (match caller.grants with | .Replace _ => Detached i.policy | .Supplement _ => i.policy)
      c caller.principal caller.credential caller.sites.val (Storage.supplied caller).val (StorePrivacy.direct i.mode)

inductive Outcome (α : Type) where
  | invalidDescriptor (error : descriptor.RegistrationError)
  | invalidPolicy (error : policy.expand.PolicyError)
  | refused (failure : server.Status)
  | served (pin : server.Pin) (answer : α)

/-- One public invocation, retaining the pin used to produce the reply. -/
def run (i : Installation) (caller : server.Caller) (revision : Str)
    (usePin : server.Pin → Result α) : Result (Outcome α) := do
  match ← descriptor.register.Catalog.interpret_with i.bytes i.service i.extensions with
  | .Err e => return .invalidDescriptor e
  | .Ok c =>
    match ← store.Store.new c i.policy i.mode with
    | .Err e => return .invalidPolicy e
    | .Ok db =>
      match ← server.Server.register db i.handlers i.errors with
      | .Err e => return .invalidPolicy e
      | .Ok s =>
        match ← server.Server.pin s caller revision with
        | .Err e => return .refused e
        | .Ok pin => return .served pin (← usePin pin)

def Stage (test : core.result.Result α ε → Prop) (fail : ε → β) (next : α → β → Prop) (out : β) :=
  (∃ e, test (.Err e) ∧ out = fail e) ∨ (∃ x, test (.Ok x) ∧ next x out)

def Served (i : Installation) (caller : server.Caller) (revision : Str)
    (answer : server.Pin → α → Prop) : Outcome α → Prop :=
  Stage (Interpreted i) .invalidDescriptor fun c =>
  Stage (Starts c i.policy i.mode) .invalidPolicy fun db =>
  Stage (Deployment.Registration db i.handlers i.errors) .invalidPolicy fun s =>
  Stage (Pinned s caller revision) .refused fun pin out =>
    ∃ a, answer pin a ∧ out = .served pin a

theorem stage {x : Result (core.result.Result α ε)} {test} {fail : ε → β}
    {g : core.result.Result α ε → Result β} {next : α → β → Prop}
    (law : Gives Eq x test) (off : ∀ e, g (.Err e) = .ok (fail e))
    (on : ∀ a, test (.Ok a) → Gives Eq (g (.Ok a)) (next a)) :
    Gives Eq (x >>= g) (Stage test fail next) := by
  obtain ⟨r,_,run,rfl,only⟩ := law
  rw [run,bind_ok]
  cases r with
  | Err e =>
    rw [off]
    exact (ret rfl).same (by intro; simp [Stage,only])
  | Ok a => exact (on a ((only _).mpr rfl)).same (by intro; simp [Stage,only])

theorem invocation {i caller} (inputs : Inputs i caller) {c db s}
    (desc : Interpreted i (.Ok c)) (created : Starts c i.policy i.mode (.Ok db))
    (installed : Deployment.Registration db i.handlers i.errors (.Ok s)) :
    Interpreted i (.Ok s.store.catalog) ∧ Invocation s caller := by
  obtain ⟨_,_,same⟩ := Then.ok created
  cases same
  obtain ⟨_,_,⟨_,same⟩ | ⟨_,bad⟩⟩ := installed
  case inr => cases bad
  cases same
  refine ⟨desc,inputs.callerData,inputs.held,inputs.own,inputs.supplied,?_⟩
  have live := inputs.simultaneous c desc
  unfold SelectedPolicy
  cases e : caller.grants <;> rw [e] at live <;> exact live

/-- This composition rule quantifies over operations, not over an
    assumed interpretation of the descriptor or a prevalidated store. -/
theorem through_pin {i caller} (inputs : Inputs i caller) (revision : Str)
    (usePin : server.Pin → Result α) (answer : server.Pin → α → Prop)
    (law : ∀ s, Interpreted i (.Ok s.store.catalog) → Serving s → Invocation s caller →
      ∀ pin, Pinned s caller revision (.Ok pin) →
      Gives Eq (usePin pin) (answer pin)) :
    Gives Eq (run i caller revision usePin) (Served i caller revision answer) := by
  unfold run Served Interpreted
  have catalog : Gives Eq (descriptor.register.Catalog.interpret_with i.bytes i.service i.extensions)
      (Interpreted i) := catalog_gives i.bytes i.service i.extensions false false
  refine stage catalog (fun _ => rfl) (fun c desc => ?_)
  have facts := (catalog_facts desc).2.2.2
  refine stage (new_store facts inputs.policy i.mode) (fun _ => rfl) (fun db created => ?_)
  have valid := started facts (inputs.live c desc) inputs.policy created
  refine stage (Deployment.register_exact db i.handlers i.errors valid.catalog valid.live)
    (fun _ => rfl) (fun s installed => ?_)
  have ready := serving valid installed
  obtain ⟨source,inv⟩ := invocation inputs desc created installed
  refine stage (Grants.pin ready inv revision)
    (fun _ => rfl) (fun pin h => ?_)
  exact bind_fact (law s source ready inv pin h) (fun _ _ => ret rfl)

theorem point_exact {i caller} (inputs : Inputs i caller) (revision key : Str)
    (target : Option name.Name) (canonical : ∀ n, target = some n → Canonical n) :
    Gives Eq (run i caller revision (fun pin => server.point.Pin.check pin key target))
      (Served i caller revision (fun pin => PointCheck.Answer pin key target)) := by
  refine through_pin inputs revision _ _ (fun s _ ready _ pin h => ?_)
  have same := (pinned_fields h).2.1
  exact PointCheck.check _ _ _ (by rw [same]; exact ready.store.live) canonical

#print axioms point_exact
end AuthzProof.FromDescriptors
