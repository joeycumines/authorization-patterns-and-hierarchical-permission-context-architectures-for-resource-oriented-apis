module
public import AuthzProof.ResumeState

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement

abbrev StatusSlots := Vec (Option server.Status)
abbrev BatchFailures := Vec (Std.Usize × server.Status)
abbrev BatchUpdate := core.result.Result Unit server.Status × StatusSlots

def LateRefusal (s : server.Status) : Prop :=
  s.alerts.val = [] ∧
  match s.failure with
  | .AllFailed _ | .Single (.Denied ..) | .Single .AlreadyExists => False
  | .Single _ => True

def Recordable (slots : StatusSlots) (i : Std.Usize) (s : server.Status) : Prop :=
  slots.val[i.val]? = some none ∧ LateRefusal s

/-- First invalid evidence ends the walk and retains exactly the valid
prefix in the private state. Indices refer to the original request. -/
inductive RecordsFailures (domain : Str) :
    StatusSlots → List (Std.Usize × server.Status) → BatchUpdate → Prop
  | nil : RecordsFailures domain slots [] (.Ok (),slots)
  | accepted : Recordable slots i s →
      RecordsFailures domain (slots.set i (some s)) rest out →
      RecordsFailures domain slots ((i,s)::rest) out
  | refused : ¬ Recordable slots i s →
      RecordsFailures domain slots ((i,s)::rest) (.Err (Handler.unavailable domain),slots)

theorem RecordsFailures.length {domain slots fs out} (h : RecordsFailures domain slots fs out) :
    out.2.val.length = slots.val.length := by
  induction h with
  | nil | refused => rfl
  | accepted _ _ ih => simpa using ih

theorem RecordsFailures.unique {domain slots fs out other} (a : RecordsFailures domain slots fs out)
    (b : RecordsFailures domain slots fs other) : out = other := by
  induction a generalizing other with
  | nil => cases b; rfl
  | accepted yes _ ih =>
    cases b with
    | accepted _ tail => exact ih tail
    | refused no => exact (no yes).elim
  | refused no =>
    cases b with
    | accepted yes _ => exact (no yes).elim
    | refused _ => rfl

private theorem late_step (domain : Str) (slots : StatusSlots) (i : Std.Usize) (s : server.Status)
    (rest : List (Std.Usize × server.Status)) :
    let turn := record_failures_loop.body domain ⟨(i,s)::rest⟩ slots
    (Recordable slots i s ∧ turn = .ok (.cont (⟨rest⟩, slots.set i (some s)))) ∨
    (¬ Recordable slots i s ∧ turn = .ok (.done (.Err (Handler.unavailable domain),slots))) := by
  by_cases lt : i.val < slots.val.length
  · have inRange : ¬ Vec.len slots ≤ i := by
      change ¬ (Vec.len slots).val ≤ i.val
      simpa using Nat.not_le.mpr lt
    have read := Slice.index_usize_of_lt slots i lt
    have update := Slice.index_mut_usize_of_lt slots i lt
    simp only [record_failures_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
      bind_ok, inRange, ite_false, Vec.index_usize_eq, Vec.deref_eq, read, Recordable,
      List.getElem?_eq_getElem lt]
    cases cell : slots.val[i.val] with
    | some previous => simp [core.option.Option.is_some, Handler.fault]
    | none =>
      by_cases silent : s.alerts.val = []
      · have alerts : Vec.is_empty s.alerts = .ok true := by rw [empty, silent]; rfl
        cases f : s.failure with
        | AllFailed es =>
          simp [core.option.Option.is_some, Handler.fault, alerts, LateRefusal, f, silent]
        | Single refusal =>
          have same : {s with failure := .Single refusal} = s := by cases s; cases f; rfl
          have code := (Handler.status_views s).1
          rw [Handler.publicFields, f, Handler.reason] at code
          cases refusal <;>
            simp [core.option.Option.is_some, Handler.fault, alerts, LateRefusal, f, silent, same,
              code, Handler.ordinary, Handler.statusClone, Vec.index_mut_usize_eq,
              Slice.index_mut_usize_of_lt slots i lt]
      · simp [core.option.Option.is_some, Handler.fault, empty, silent, LateRefusal]
  · have outside : Vec.len slots ≤ i := by
      change (Vec.len slots).val ≤ i.val
      simpa only [Vec.len_val] using Nat.le_of_not_gt lt
    simp [record_failures_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
      outside, Handler.fault, Recordable, List.getElem?_eq_none (Nat.le_of_not_gt lt)]

theorem records_failures (domain : Str) (slots : StatusSlots) (failures : BatchFailures) :
    Gives Eq (record_failures slots failures domain) (RecordsFailures domain slots failures.val) := by
  let body (x : core.slice.iter.Iter (Std.Usize × server.Status) × StatusSlots) :=
    record_failures_loop.body domain x.1 x.2
  have scan (fs : List (Std.Usize × server.Status)) (slots : StatusSlots) :
      ∃ out, iterate body (fs.length + 1) (⟨fs⟩,slots) = .ok out ∧ RecordsFailures domain slots fs out := by
    induction fs generalizing slots with
    | nil => exact ⟨_, rfl, .nil⟩
    | cons pair fs ih =>
      obtain ⟨i,s⟩ := pair
      rcases late_step domain slots i s fs with ⟨yes, h⟩ | ⟨no, h⟩
      · obtain ⟨out, call, spec⟩ := ih (slots.set i (some s))
        exact ⟨out, (SchemaRules.iterate_step h).trans call, .accepted yes spec⟩
      · exact ⟨_, SchemaRules.iterate_done h, .refused no⟩
  exact Gives.of_total (scan failures.val slots) (fun _ _ x y => x.unique y)

end AuthzProof.Enforcement
