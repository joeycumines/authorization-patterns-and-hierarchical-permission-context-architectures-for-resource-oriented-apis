module
public import AuthzProof.SessionStep

/-! §§3.2–3.6. The authority contains all stored rules selected by
    membership followed by the supplied rules, in order. The first fault
    stops evaluation, but does not discard operator notices. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Gives

theorem copy_ceiling (cred : policy.Ceiling) : policy.Ceiling.Insts.CoreCloneClone.clone cred = .ok cred := by
  cases cred with
  | Unrestricted => rfl
  | Restricted limits =>
    have copy : alloc.vec.CloneVec.clone policy.Limit.Insts.CoreCloneClone limits = .ok limits := by
      apply alloc.vec.CloneVec.clone_eq_self_iff.mpr
      rintro ⟨ty,cls⟩ _
      cases ty <;> cases cls <;> rfl
    rw [policy.Ceiling.Insts.CoreCloneClone.clone,copy];rfl

theorem copy_site (site : policy.ScopedCeiling) : policy.ScopedCeiling.Insts.CoreCloneClone.clone site = .ok site := by
  simp only [policy.ScopedCeiling.Insts.CoreCloneClone.clone,bind_ok,copy_ceiling,nameClone]

/-- The ceilings a session brings follow those the policy stores. -/
theorem gathered (own : List policy.ScopedCeiling) (held : Slice policy.ScopedCeiling)
    (room : held.val.length + own.length < UScalarTy.Usize.size) :
    ∃ all : Slice policy.ScopedCeiling, policy.expand.effective_grants_loop0 ⟨own⟩ held = .ok all ∧ all.val = held.val ++ own := by
  let body := fun t : core.slice.iter.Iter policy.ScopedCeiling × Slice policy.ScopedCeiling =>
    policy.expand.effective_grants_loop0.body t.1 t.2
  change ∃ all : Slice policy.ScopedCeiling, loop body (⟨own⟩,held) = .ok all ∧ _
  induction own generalizing held with
  | nil => exact ⟨held,rfl,by simp⟩
  | cons site own ih =>
    rw [List.length_cons] at room
    let next : Slice policy.ScopedCeiling := ⟨held.val ++ [site],by simp;omega⟩
    have push : alloc.vec.Vec.push held site = .ok next := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    have go : body (⟨site::own⟩,held) = .ok (.cont (⟨own⟩,next)) := by
      simp [body,policy.expand.effective_grants_loop0.body,copy_site,push]
    obtain ⟨all,run,eq⟩ := ih next (by simp [next];omega)
    exact ⟨all,(SchemaRules.iterate_step go).trans run,by simp [eq,next]⟩

def Session (p : Policy) (sites : List policy.ScopedCeiling) (c : descriptor.Catalog) (who : Str) (cred : policy.Ceiling)
    (direct : Bool) :=
  Goes (SessionStep p sites c who cred direct) (fun st o => o = core.result.Result.Ok st)

/-- The session's own ceilings are checked as stored ones are, and then limit every permit alongside them. -/
def Effective (p : Policy) (c : descriptor.Catalog) (who : Str) (cred : policy.Ceiling) (own : List policy.ScopedCeiling)
    (grants : List policy.Grant) (direct : Bool) :=
  let start : Alerts := alloc.vec.Vec.new _
  let sites := p.ceilings.val ++ own
  Checkpoint start (Ceiling.Meaning cred) fun _ =>
  Checkpoint start (Inspect (Site c) own) fun _ =>
  fun out => ∃ stored, Assigned p sites c who cred (start,alloc.vec.Vec.new _) p.bindings.val stored ∧
    match stored with
    | .Ok state => Session p sites c who cred direct state grants out
    | .Err fault => out = .Err fault

/-- Rules are given out only if every stored grant expands, and nothing has been reported by then. -/
theorem Effective.ok {p c who cred own grants direct final} (h : Effective p c who cred own grants direct (.Ok final)) :
    (Ceiling.Meaning cred (.Ok ()) ∧ Inspect (Site c) own (.Ok ())) ∧
      ∃ stored, Stored p (p.ceilings.val ++ own) c who cred (.Ok stored) ∧
        Session p (p.ceilings.val ++ own) c who cred direct (alloc.vec.Vec.new _,stored) grants (.Ok final) := by
  unfold Effective at h
  obtain ⟨_,valid,h⟩ := checkpoint_ok h
  obtain ⟨_,seated,⟨notes,stored⟩ | _,assigned,h⟩ := checkpoint_ok h
  · obtain ⟨same,stored⟩ := assigned_ok assigned
    cases same
    exact ⟨⟨valid,seated⟩,_,stored,h⟩
  · cases h

def ToOutput : Outcome → Output
  | .Ok (alerts,rules) => (.Ok rules,alerts)
  | .Err (fault,alerts) => (.Err fault,alerts)

theorem observed {answer out} (h : Observed answer out) : answer = ToOutput out := by
  cases h <;> rfl

def EffectiveOutput (p : Policy) (c : descriptor.Catalog) (who : Str) (cred : policy.Ceiling) (own : List policy.ScopedCeiling)
    (grants : List policy.Grant) (direct : Bool) (out : Output) :=
  ∃ answer, Effective p c who cred own grants direct answer ∧ out = ToOutput answer

/-- Addressability of existing Rust allocations on entry to each grant.
    The rule vectors own their strings, so their live key slots are
    disjoint. This premise concerns the already materialized prefix,
    never the answer, the next push, or the number of alerts. -/
def CoResident (p : Policy) (c : descriptor.Catalog) (who : Str) (cred : policy.Ceiling) (own : List policy.ScopedCeiling)
    (grants : List policy.Grant) (direct : Bool) :=
  ∀ stored, Stored p (p.ceilings.val ++ own) c who cred (.Ok stored) →
  ∀ before g after, grants = before ++ g::after →
  ∀ prior, Session p (p.ceilings.val ++ own) c who cred direct (alloc.vec.Vec.new _,stored) before (.Ok prior) →
    Storage.Addressable 24 (KeyCells prior.2)

structure Workload (p : Policy) (c : descriptor.Catalog) (who : Str) (cred : policy.Ceiling) (own : Slice policy.ScopedCeiling)
    (grants : Slice policy.Grant) (direct : Bool) : Prop where
  stored : p.bindings.val.length ≤ 262144
  held : Storage.Addressable 72 p.ceilings.val.length
  brought : Storage.Addressable 72 own.val.length
  supplied : Storage.Addressable 136 grants.val.length
  catalog : Storage.Addressable 1 c.keys.val.length
  simultaneous : CoResident p c who cred own.val grants.val direct

theorem session_snoc {p sites c who cred direct start xs v g w}
    (history : Session p sites c who cred direct start xs (.Ok v))
    (step : SessionStep p sites c who cred direct v g (.Ok w)) :
    Session p sites c who cred direct start (xs ++ [g]) (.Ok w) := by
  induction xs generalizing start with
  | nil =>
    cases history with
    | nil eq => cases eq;exact .on step (.nil rfl)
  | cons x xs ih =>
    cases history with
    | on head tail => exact .on head (ih tail)

private theorem session_gives {p} (valid : ScopeNames p) {c} (fit : Authoring.ServiceBound c)
    {who cred own grants direct} (physical : Workload p c who cred own grants direct)
    (types : ∀ g ∈ grants.val, Supplied g) {all : Slice policy.ScopedCeiling} (whole : all.val = p.ceilings.val ++ own.val)
    {stored} (found : Stored p (p.ceilings.val ++ own.val) c who cred (.Ok stored)) :
    Gives Observed (policy.expand.effective_grants_loop1 ⟨grants.val⟩ c p.roles p.bindings p.memberships p.boundaries
      p.visible_parents p.ceilings p.as_written_types who cred direct (alloc.vec.Vec.new _) all stored)
      (Session p (p.ceilings.val ++ own.val) c who cred direct (alloc.vec.Vec.new _,stored) grants.val) := by
  let origin : Acc := (alloc.vec.Vec.new _,stored)
  let inv := fun (xs : List policy.Grant) (v : Acc) =>
    (∃ pre, grants.val = pre ++ xs ∧ Session p (p.ceilings.val ++ own.val) c who cred direct origin pre (.Ok v)) ∧
    v.1.val.length ≤ KeyCells v.2 ∧ v.2.val.length + xs.length < UScalarTy.Usize.size
  refine each (body := sessionBody c p all who cred direct) (V := Observed)
    (step := SessionStep p (p.ceilings.val ++ own.val) c who cred direct) (stop := fun st o => o = core.result.Result.Ok st)
    inv (fun _ _ => ret (.done .success)) (fun g xs v h => ⟨?_,?_⟩) grants.val origin ?_
  · obtain ⟨⟨pre,eq,seen⟩,alerts,room⟩ := h
    have slots := (physical.simultaneous stored found pre g xs eq v seen).count
    have keys := physical.catalog.count
    have cap : Storage.userEnd + Storage.userEnd < UScalarTy.Usize.size := by decide
    rw [List.length_cons] at room
    rw [← whole]
    exact session_step valid fit all who cred direct v g xs (types _ (by rw [eq];simp)) (by omega) (by omega)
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
    {who cred own grants direct} (physical : Workload p c who cred own grants direct) (strings : Ceiling.Strings cred)
    (sound : ∀ s ∈ own.val, Ceiling.Strings s.ceiling) (types : ∀ g ∈ grants.val, Supplied g) :
    Gives Eq (policy.expand.effective_grants c p who cred own grants direct (alloc.vec.Vec.new _))
      (EffectiveOutput p c who cred own.val grants.val direct) := by
  have audited : Gives Observed
      (policy.expand.effective_grants c p who cred own grants direct (alloc.vec.Vec.new _))
      (Effective p c who cred own.val grants.val direct) := by
    unfold policy.expand.effective_grants Effective
    refine checking (Ceiling.validate cred strings) (fun _ _ => ?_) (fun _ => ⟨_,rfl,.failure⟩)
    refine checking (sites c own sound) (fun _ _ => ?_) (fun _ => ⟨_,rfl,.failure⟩)
    have copy : alloc.vec.CloneVec.clone policy.ScopedCeiling.Insts.CoreCloneClone p.ceilings = .ok p.ceilings :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr fun site _ => copy_site site
    refine known rfl (known copy (known rfl ?_))
    have keys := physical.catalog.count
    have cap : Storage.userEnd + Storage.userEnd < UScalarTy.Usize.size := by decide
    have a := physical.held.count
    have b := physical.brought.count
    obtain ⟨all,made,whole⟩ := gathered own.val p.ceilings (by omega)
    refine known made ?_
    obtain ⟨_,answer,run,view,only⟩ := assigned_gives valid all c who cred (alloc.vec.Vec.new _) (by simp;omega)
    rw [whole] at only
    simp only [alloc.vec.Vec.deref_eq]
    rw [run,bind_ok]
    conv => arg 3;ext;simp only [only,exists_eq_left]
    cases view with
    | success =>
      obtain ⟨same,found⟩ := assigned_ok ((only _).mpr rfl)
      cases same
      exact known rfl (session_gives valid fit physical types whole found)
    | failure => exact ret .failure
  obtain ⟨reply,answer,run,view,only⟩ := audited
  refine ⟨reply,_,run,rfl,fun o => ?_⟩
  rw [EffectiveOutput,observed view]
  simp only [only,exists_eq_left]

theorem effective_iff {p} (valid : ScopeNames p) {c} (fit : Authoring.ServiceBound c)
    {who cred own grants direct} (physical : Workload p c who cred own grants direct) (strings : Ceiling.Strings cred)
    (sound : ∀ s ∈ own.val, Ceiling.Strings s.ceiling) (types : ∀ g ∈ grants.val, Supplied g) (out : Output) :
    policy.expand.effective_grants c p who cred own grants direct (alloc.vec.Vec.new _) = .ok out ↔
      EffectiveOutput p c who cred own.val grants.val direct out :=
  (effective_gives valid fit physical strings sound types).iff out

#print axioms effective_gives
end AuthzProof.Grants
