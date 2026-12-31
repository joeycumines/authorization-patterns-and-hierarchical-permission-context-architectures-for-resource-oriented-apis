module
public import AuthzProof.SessionStep

/-! §§3.2–3.6. The authority contains all stored rules selected by
    membership followed by the supplied rules, in order. The first fault
    stops evaluation, but does not discard operator notices. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Gives

def Session (p : Policy) (c : descriptor.Catalog) (who : Str) (cred : policy.Ceiling) (direct : Bool) :=
  Goes (SessionStep p c who cred direct) (fun st o => o = core.result.Result.Ok st)

def Effective (p : Policy) (c : descriptor.Catalog) (who : Str) (cred : policy.Ceiling)
    (grants : List policy.Grant) (direct : Bool) :=
  let start : Alerts := alloc.vec.Vec.new _
  Checkpoint start (Ceiling.Meaning cred) fun _ =>
  fun out => ∃ stored, Assigned p c who cred (start,alloc.vec.Vec.new _) p.bindings.val stored ∧
    match stored with
    | .Ok state => Session p c who cred direct state grants out
    | .Err fault => out = .Err fault

/-- Rules are given out only if every stored grant expands, and nothing has been reported by then. -/
theorem Effective.ok {p c who cred grants direct final} (h : Effective p c who cred grants direct (.Ok final)) :
    Ceiling.Meaning cred (.Ok ()) ∧ ∃ stored, Stored p c who cred (.Ok stored) ∧
      Session p c who cred direct (alloc.vec.Vec.new _,stored) grants (.Ok final) := by
  unfold Effective at h
  obtain ⟨_,valid,⟨notes,stored⟩ | _,assigned,h⟩ := checkpoint_ok h
  · obtain ⟨same,stored⟩ := assigned_ok assigned
    cases same
    exact ⟨valid,_,stored,h⟩
  · cases h

def ToOutput : Outcome → Output
  | .Ok (alerts,rules) => (.Ok rules,alerts)
  | .Err (fault,alerts) => (.Err fault,alerts)

theorem observed {answer out} (h : Observed answer out) : answer = ToOutput out := by
  cases h <;> rfl

def EffectiveOutput (p : Policy) (c : descriptor.Catalog) (who : Str) (cred : policy.Ceiling)
    (grants : List policy.Grant) (direct : Bool) (out : Output) :=
  ∃ answer, Effective p c who cred grants direct answer ∧ out = ToOutput answer

/-- Addressability of existing Rust allocations on entry to each grant.
    The rule vectors own their strings, so their live key slots are
    disjoint. This premise concerns the already materialized prefix,
    never the answer, the next push, or the number of alerts. -/
def CoResident (p : Policy) (c : descriptor.Catalog) (who : Str) (cred : policy.Ceiling)
    (grants : List policy.Grant) (direct : Bool) :=
  ∀ stored, Stored p c who cred (.Ok stored) →
  ∀ before g after, grants = before ++ g::after →
  ∀ prior, Session p c who cred direct (alloc.vec.Vec.new _,stored) before (.Ok prior) →
    Storage.Addressable 24 (KeyCells prior.2)

structure Workload (p : Policy) (c : descriptor.Catalog) (who : Str) (cred : policy.Ceiling)
    (grants : Slice policy.Grant) (direct : Bool) : Prop where
  stored : p.bindings.val.length ≤ 262144
  supplied : Storage.Addressable 136 grants.val.length
  catalog : Storage.Addressable 1 c.keys.val.length
  simultaneous : CoResident p c who cred grants.val direct

theorem session_snoc {p c who cred direct start xs v g w}
    (history : Session p c who cred direct start xs (.Ok v))
    (step : SessionStep p c who cred direct v g (.Ok w)) :
    Session p c who cred direct start (xs ++ [g]) (.Ok w) := by
  induction xs generalizing start with
  | nil =>
    cases history with
    | nil eq => cases eq;exact .on step (.nil rfl)
  | cons x xs ih =>
    cases history with
    | on head tail => exact .on head (ih tail)

private theorem session_gives {p} (valid : ScopeNames p) {c} (fit : Authoring.ServiceBound c)
    {who cred grants direct} (physical : Workload p c who cred grants direct)
    (types : ∀ g ∈ grants.val, Supplied g) {stored} (found : Stored p c who cred (.Ok stored)) :
    Gives Observed (policy.expand.effective_grants_loop ⟨grants.val⟩ c p who cred direct
      (alloc.vec.Vec.new _) stored)
      (Session p c who cred direct (alloc.vec.Vec.new _,stored) grants.val) := by
  let origin : Acc := (alloc.vec.Vec.new _,stored)
  let inv := fun (xs : List policy.Grant) (v : Acc) =>
    (∃ pre, grants.val = pre ++ xs ∧ Session p c who cred direct origin pre (.Ok v)) ∧
    v.1.val.length ≤ KeyCells v.2 ∧ v.2.val.length + xs.length < UScalarTy.Usize.size
  refine each (body := sessionBody c p who cred direct) (V := Observed)
    (step := SessionStep p c who cred direct) (stop := fun st o => o = core.result.Result.Ok st)
    inv (fun _ _ => ret (.done .success)) (fun g xs v h => ⟨?_,?_⟩) grants.val origin ?_
  · obtain ⟨⟨pre,eq,seen⟩,alerts,room⟩ := h
    have slots := (physical.simultaneous stored found pre g xs eq v seen).count
    have keys := physical.catalog.count
    have cap : Storage.userEnd + Storage.userEnd < UScalarTy.Usize.size := by decide
    rw [List.length_cons] at room
    exact session_step valid fit who cred direct v g xs (types _ (by rw [eq];simp)) (by omega) (by omega)
  · intro w step
    obtain ⟨⟨pre,eq,seen⟩,alerts,room⟩ := h
    obtain ⟨len,cost⟩ := grows step
    rw [List.length_cons] at room
    exact ⟨⟨pre ++ [g],by simp [eq],session_snoc seen step⟩,by omega,by omega⟩
  · have size := Nat.le_trans (stored_bound found) physical.stored
    have supplied := physical.supplied.count
    have cap : 262144 + Storage.userEnd < UScalarTy.Usize.size := by decide
    exact ⟨⟨[],rfl,.nil rfl⟩,Nat.zero_le _,by dsimp [origin];omega⟩

theorem effective_gives {p} (valid : ScopeNames p) {c} (fit : Authoring.ServiceBound c)
    {who cred grants direct} (physical : Workload p c who cred grants direct)
    (strings : Ceiling.Strings cred) (types : ∀ g ∈ grants.val, Supplied g) :
    Gives Eq (policy.expand.effective_grants c p who cred grants direct (alloc.vec.Vec.new _))
      (EffectiveOutput p c who cred grants.val direct) := by
  have audited : Gives Observed
      (policy.expand.effective_grants c p who cred grants direct (alloc.vec.Vec.new _))
      (Effective p c who cred grants.val direct) := by
    unfold policy.expand.effective_grants Effective
    refine checking (Ceiling.validate cred strings) (fun _ _ => ?_) (fun _ => ⟨_,rfl,.failure⟩)
    have keys := physical.catalog.count
    have cap : Storage.userEnd < UScalarTy.Usize.size := by decide
    obtain ⟨_,answer,run,view,only⟩ := assigned_gives valid c who cred (alloc.vec.Vec.new _) (by simp;omega)
    rw [run,bind_ok]
    conv => arg 3;ext;simp only [only,exists_eq_left]
    cases view with
    | success =>
      obtain ⟨same,found⟩ := assigned_ok ((only _).mpr rfl)
      cases same
      exact known rfl (session_gives valid fit physical types found)
    | failure => exact ret .failure
  obtain ⟨reply,answer,run,view,only⟩ := audited
  refine ⟨reply,_,run,rfl,fun o => ?_⟩
  rw [EffectiveOutput,observed view]
  simp only [only,exists_eq_left]

theorem effective_iff {p} (valid : ScopeNames p) {c} (fit : Authoring.ServiceBound c)
    {who cred grants direct} (physical : Workload p c who cred grants direct)
    (strings : Ceiling.Strings cred) (types : ∀ g ∈ grants.val, Supplied g) (out : Output) :
    policy.expand.effective_grants c p who cred grants direct (alloc.vec.Vec.new _) = .ok out ↔
      EffectiveOutput p c who cred grants.val direct out :=
  (effective_gives valid fit physical strings types).iff out

#print axioms effective_gives
end AuthzProof.Grants
