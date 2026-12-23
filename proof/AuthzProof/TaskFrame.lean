module
public import AuthzProof.Schedule
public import AuthzProof.ResumeState

/-! Before effects have been assigned, a check may request evidence,
    but cannot allocate a destination or a bare membership test. In
    particular an empty batch or a malformed target can still wait for
    an outer check without leaving a dangling effect index. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement

def NeedsSlot (t : server.flow.Task) : Prop :=
  (∃ parent id ps, t.work = .Destination parent id ps none) ∨
    ((∃ d, t.work = .Read d) ∧ t.needs.val = [])

def ChecksOnly (ts : Tasks) := ∀ t ∈ ts.val, ¬ NeedsSlot t

theorem AddTask.checks_only {p t out} (add : AddTask p t out) (old : ChecksOnly p.tasks)
    (safe : ¬ NeedsSlot t) : ChecksOnly out.2.tasks := by
  obtain ⟨v,eq,rfl⟩ := add
  intro x h
  change x ∈ v.val at h
  rw [eq] at h
  rcases List.mem_append.mp h with prev | last
  · exact old x prev
  cases List.mem_singleton.mp last;exact safe

theorem ReadAt.checks_only {s a m cs item i c p diagnostic n out}
    (h : ReadAt s a m cs item i c p diagnostic n out) (old : ChecksOnly p.tasks) :
    ChecksOnly out.2.tasks := by
  obtain ⟨placed,place,_,_,t,_,_,_,d,_,_,_,needs,append,rfl⟩ := h
  intro x mem
  change x ∈ (placed.2.tasks.set placed.1 {t with work := .Read d,needs}).val at mem
  rw [Slice.set_val] at mem
  have new : ¬ NeedsSlot {t with work := .Read d,needs} := by simp [NeedsSlot,append]
  rcases place.2 with ⟨_,eq⟩ | ⟨index,ts,eq,state⟩
  · rw [eq] at mem
    exact (List.mem_or_eq_of_mem_set mem).elim (old x) (fun same => same.symm ▸ new)
  simp only [state,index,eq,List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self,
    List.set_cons_zero,List.mem_append,List.mem_singleton] at mem
  exact mem.elim (old x) (fun same => same.symm ▸ new)

theorem ScheduleOne.checks_only {s a m cs item i c p out} (h : ScheduleOne s a m cs item i c p out)
    (old : ChecksOnly p.tasks) : ChecksOnly out.2.tasks := by
  rcases h with ⟨_,_,_,work⟩ | ⟨_,rfl⟩
  · unfold ObligationFor at work
    cases addr : c.address <;> rw [addr] at work <;> dsimp only at work
    case Concrete => exact work.checks_only old
    case Wildcard =>
      rcases work with ⟨_,_,_,_,_,add⟩ | ⟨_,⟨_,add⟩ | ⟨_,rfl⟩⟩
      · exact add.checks_only old (by simp [NeedsSlot,TaskFor])
      · exact add.checks_only old (by simp [NeedsSlot,TaskFor])
      exact old
    all_goals subst out;exact old
  exact old

theorem Scheduled.checks_only {s a m cs item p out} (done : Scheduled s a m cs item p out)
    (old : ChecksOnly p.tasks) : ChecksOnly out.2.tasks := by
  suffices aux : ∀ {n xs p out}, Walk (ScheduleOne s a m cs item) n xs p out →
      ChecksOnly p.tasks → ChecksOnly out.2.tasks from aux done old
  intro n xs p out h
  induction h with
  | nil => exact id
  | more _ head _ ih => exact fun safe => ih (head.checks_only safe)
  | stop _ head => exact head.checks_only

structure Framed (p : Pending) : Prop where
  aligned : Aligned p
  slots : p.effects.val.length = 0 → ChecksOnly p.tasks
  alerts : p.alerts.val.length + 1 < UScalarTy.Usize.size
  parents : KnownParents p.parents

theorem Framed.resume {p : Pending} (frame : Framed p) (live : p.cursor.val < p.tasks.val.length) :
    Resumable p := by
  refine ⟨frame.aligned,live,?_,?_,fun _ _ _ _ _ => frame.alerts⟩
  · intro task mem parent id ps h
    exact Nat.pos_of_ne_zero fun e => frame.slots e task mem (.inl ⟨_,_,_,h⟩)
  intro task mem d h empty _ _
  exact Nat.pos_of_ne_zero fun e => frame.slots e task mem (.inr ⟨⟨_,h⟩,empty⟩)

#print axioms Scheduled.checks_only
#print axioms Framed.resume
end AuthzProof.Enforcement
