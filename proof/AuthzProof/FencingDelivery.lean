module
public import AuthzProof.Fencing
public import AuthzProof.Time

/-! Freshness at delivery. The snapshot's token and the earlier of its two
deadlines govern every reply, whether or not it reuses a proof. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FreshnessComplete
open Gives Freshness
set_option linter.unusedSimpArgs false

def Minimum (a b : freshness.Timestamp) : freshness.Timestamp → Prop :=
  Pick (EarlierInstant a b) (· = a) (· = b)

theorem timestamp_minimum (a b : freshness.Timestamp) :
    Gives Eq (freshness.Timestamp.earlier a b) (Minimum a b) := by
  obtain ⟨t, run, law⟩ := earlier_total a b
  rcases law with ⟨yes,rfl⟩ | ⟨no,rfl⟩
  · exact ⟨_, _, run, rfl, by intro; simp [Minimum, pick_true yes]⟩
  · exact ⟨_, _, run, rfl, by intro; simp [Minimum, pick_false no]⟩

theorem snapshot_expires (s : context.Snapshot) :
    Gives Eq (context.Snapshot.expires s) (Minimum s.proof_expiry s.session_expiry) :=
  timestamp_minimum _ _

def WireToken (s : context.Snapshot) (q : context.Query) :
    core.result.Result Str context.ContextError → Prop
  | .Ok token => Fenced s.source q.floor (.Ok token)
  | .Err error => (error = .InvalidSnapshot ∧ Fenced s.source q.floor (.Err .InvalidFloor)) ∨
      (error = .Unavailable ∧ Fenced s.source q.floor (.Err .Unavailable))

theorem snapshot_token (s : context.Snapshot) (q : context.Query)
    (valid : ∀ text, q.floor = some text → Utf8Valid text.bytes.val) :
    Gives Eq (context.Snapshot.token s q) (WireToken s q) := by
  obtain ⟨reply, _, run, rfl, law⟩ := source_fence s.source q.floor valid
  unfold context.Snapshot.token
  cases h : q.floor <;> rw [h] at run <;>
    simp only [alloc.string.String.as_str, bind_ok, run] <;> cases reply with
    | Ok token =>
      refine (ret rfl).same ?_
      intro out; cases out <;> simp [WireToken, law, eq_comm]
    | Err error =>
      cases error <;> refine (ret rfl).same ?_ <;> intro out <;> cases out <;> simp [WireToken, law]

theorem copy_string_vec (xs : Slice Str) :
    alloc.vec.CloneVec.clone alloc.string.CloneString xs = .ok xs :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun s _ => textClone s)

theorem copy_names (xs : Slice name.Name) :
    alloc.vec.CloneVec.clone name.Name.Insts.CoreCloneClone xs = .ok xs :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun n _ => nameClone n)

theorem copy_scopes (xs : Slice context.Scope) :
    alloc.vec.CloneVec.clone context.Scope.Insts.CoreCloneClone xs = .ok xs := by
  refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun s _ => ?_
  cases s <;> simp [context.Scope.Insts.CoreCloneClone.clone, nameClone]

theorem copy_groups (xs : Slice context.Group) :
    alloc.vec.CloneVec.clone context.Group.Insts.CoreCloneClone xs = .ok xs := by
  refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun g _ => ?_
  have scope : context.Scope.Insts.CoreCloneClone.clone g.scope = .ok g.scope := by
    cases g.scope <;> simp [context.Scope.Insts.CoreCloneClone.clone, nameClone]
  have kind : context.Kind.Insts.CoreCloneClone.clone g.kind = .ok g.kind := by
    cases g.kind <;> rfl
  simp [context.Group.Insts.CoreCloneClone.clone, scope, kind, copy_scopes, core.clone.impls.CloneI32.clone, lift]

theorem copy_contexts (xs : Slice context.Context) :
    alloc.vec.CloneVec.clone context.Context.Insts.CoreCloneClone xs = .ok xs := by
  refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun c _ => ?_
  simp [context.Context.Insts.CoreCloneClone.clone, nameClone, copy_names, copy_groups,
    core.clone.impls.CloneBool.clone, lift]

theorem copy_keys (xs : Slice context.KeySet) :
    alloc.vec.CloneVec.clone context.KeySet.Insts.CoreCloneClone xs = .ok xs := by
  refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun k _ => ?_
  simp [context.KeySet.Insts.CoreCloneClone.clone, core.clone.impls.CloneI32.clone, lift, copy_string_vec]

theorem copy_alerts (xs : Slice policy.Alert) :
    alloc.vec.CloneVec.clone policy.Alert.Insts.CoreCloneClone xs = .ok xs := by
  refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => ?_
  simp [policy.Alert.Insts.CoreCloneClone.clone, textClone, nameClone, policy.AlertKind.Insts.CoreCloneClone.clone]

#print axioms snapshot_token
#print axioms snapshot_expires
end AuthzProof.FreshnessComplete
