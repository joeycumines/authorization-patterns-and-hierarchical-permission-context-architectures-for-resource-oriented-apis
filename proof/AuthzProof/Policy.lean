module
public import AuthzProof.Prefix
public import AuthzProof.PointFinish

/-! §4.3. Only a finished gate exposes effects. For pending work, failing
closed preserves both the diagnostic for the current demand and every
operator alert. Wire equality deliberately does not compare alerts. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof

theorem textFrom (s : Str) : alloc.string.String.from_str s = .ok s := rfl

namespace Handler

def Waiting (p : Pending) : Prop := p.cursor.val < p.tasks.val.length

theorem demand (p : Pending) (h : Waiting p) :
    let task := p.tasks.val[p.cursor.val]'h
    Pending.obligation p = .ok task.work ∧
    Pending.deny p = .ok {task.denial with alerts := p.alerts} ∧
    Step.require_ready (.Pending p) = .ok (.Err {task.denial with alerts := p.alerts}) := by
  simp only [Step.require_ready,Pending.deny,Pending.obligation,
    alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,Slice.index_usize_of_lt _ _ h,
    bind_ok,statusClone,and_self]

theorem pending_views (p : Pending) :
    Pending.impl.revision p = .ok p.revision ∧ Pending.subject_context p = .ok p.subject ∧
    Pending.impl.plan p = .ok p.plan ∧ Step.alerts (.Pending p) = .ok p.alerts :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem effects (r : Ready) :
    Step.require_ready (.Ready r) = .ok (.Ok r) ∧ Step.alerts (.Ready r) = .ok r.alerts ∧
    Ready.impl.effects r = .ok r.effects ∧ Ready.failed_requests r = .ok r.failed ∧
    Ready.impl.plan r = .ok r.plan ∧ Ready.impl.selected r = .ok r.selected :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem list_parent (r : Ready) :
    ∃ p, Ready.list_parent r = .ok p ∧
      ∀ n, p = some n ↔ r.effects.val = [.List n] := by
  unfold Ready.list_parent
  cases e : r.effects.val with
  | nil =>
    have z : r.effects.len ≠ ⟨1,by decide⟩ := fun eq => by
      have := congrArg UScalar.val eq; simp [e] at this
    exact ⟨none,by rw [ite_eq_right z],by simp⟩
  | cons x xs =>
    cases xs with
    | nil =>
      have one : r.effects.len = ⟨1,by decide⟩ := UScalar.val_inj (by simp [e])
      simp only [ite_eq_left one,alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,
        Slice.index_usize_of_lt r.effects ⟨0,by decide⟩ (by simp [e]),bind_ok]
      cases x <;> simp [e]
    | cons y ys =>
      have many : r.effects.len ≠ ⟨1,by decide⟩ := fun eq => by
        have := congrArg UScalar.val eq; simp [e] at this
      exact ⟨none,by rw [ite_eq_right many],by simp⟩

#print axioms list_parent
#print axioms demand
end Handler
end AuthzProof
