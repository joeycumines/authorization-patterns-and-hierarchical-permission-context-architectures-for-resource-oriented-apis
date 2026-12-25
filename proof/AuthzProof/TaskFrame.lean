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

theorem AddTask.checks_only {p t q} (add : AddTask p t q) (old : ChecksOnly p.tasks)
    (safe : ¬ NeedsSlot t) : ChecksOnly q.tasks := by
  obtain ⟨v,eq,rfl⟩ := add
  intro x h
  change x ∈ v.val at h
  rw [eq] at h
  rcases List.mem_append.mp h with prev | last
  · exact old x prev
  cases List.mem_singleton.mp last;exact safe

theorem Reported.checks_only {p q} (h : Reported p q) (old : ChecksOnly p.tasks) : ChecksOnly q.tasks := by
  rw [h.same];exact old

theorem Judged.checks_only {p q} (h : Judged p q) (old : ChecksOnly p.tasks) : ChecksOnly q.tasks :=
  h.reported.checks_only old

theorem ReadRow.checks_only {a n need p q} (h : ReadRow a n need p q) (old : ChecksOnly p.tasks) :
    ChecksOnly q.tasks := by
  obtain ⟨placed,place,t,_,_,_,d,_,needs,append,rfl⟩ := h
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

private theorem either_checks_only {p q : Pending} {c : Prop} [Decidable c] (h : Judged p q) (old : ChecksOnly p.tasks) :
    ChecksOnly (if c then q else p).tasks := by
  split
  · exact h.checks_only old
  · exact old

theorem ReadsConcrete.checks_only {s a c item i n addressed place role p q}
    (h : ReadsConcrete s a c item i n addressed place role p q) (old : ChecksOnly p.tasks) : ChecksOnly q.tasks := by
  obtain ⟨_,_,_,_,_,_,row⟩ := h
  exact row.checks_only (either_checks_only (explained_judged ..) (either_checks_only (explained_judged ..) old))

theorem ExplainsAbsence.checks_only {s a c item i addressed place p q} (h : ExplainsAbsence s a c item i addressed place p q)
    (old : ChecksOnly p.tasks) : ChecksOnly q.tasks := by
  obtain ⟨d,_,h⟩ := h
  dsimp only at h
  cases away : Absent c <;> rw [away] at h <;> dsimp only at h
  case Concrete =>
    rcases h with ⟨_,row⟩ | ⟨_,rfl⟩
    · exact row.checks_only old
    exact old
  case Missing =>
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact either_checks_only (explained_judged ..) old
    · split
      · exact ((explained_judged ..).trans (refused_judged ..)).checks_only old
      · exact ((explained_judged ..).trans (decided_judged ..)).checks_only old
  all_goals exact h ▸ old

theorem ObligationFor.checks_only {s a m c item i cs place p out} (h : ObligationFor s a m c item i cs place p out)
    (old : ChecksOnly p.tasks) : ChecksOnly out.2.tasks := by
  obtain ⟨_,_,_,_,h⟩ := h
  cases addr : c.address <;> rw [addr] at h <;> dsimp only at h
  case Concrete =>
    rcases h with ⟨_,rfl⟩ | ⟨_,_,row,rfl⟩
    · exact old
    · exact row.checks_only old
  case Wildcard =>
    rcases h with ⟨_,_,_,_,_,_,_,_,add,rfl⟩ | ⟨_,⟨_,_,add,rfl⟩ | ⟨_,rfl⟩⟩
    · unfold AddRange at add
      exact add.checks_only (either_checks_only (explained_judged ..) old) (by simp [NeedsSlot,TaskFor])
    · exact add.checks_only old (by simp [NeedsSlot,TaskFor])
    exact old
  all_goals subst h;exact old

theorem Pursues.checks_only {s a m c item i cs view p out} (h : Pursues s a m c item i cs view p out)
    (old : ChecksOnly p.tasks) : ChecksOnly out.2.tasks := by
  rcases h with ⟨_,rfl⟩ | ⟨_,h⟩
  · exact old
  cases view with
  | Pending => obtain ⟨_,h,rfl⟩ := h;exact h.checks_only old
  | _ => subst h;exact old

theorem ScheduleOne.checks_only {s a m c item i cs place p out} (h : ScheduleOne s a m c item i cs place p out)
    (old : ChecksOnly p.tasks) : ChecksOnly out.2.tasks := by
  obtain ⟨_,_,q,first,view,_,h⟩ := h
  have held := first.checks_only old
  rcases h with ⟨_,h⟩ | ⟨_,_,h,_,last,rfl⟩
  · cases view with
    | Pending => exact h.checks_only held
    | _ => subst h;exact held
  have next := h.checks_only held
  rcases last with ⟨_,rfl⟩ | ⟨_,h⟩
  · exact next
  · exact h.reported.checks_only next

theorem Scheduled.checks_only {s a m target hidden cs item p out} (done : Scheduled s a m target hidden cs item p out)
    (old : ChecksOnly p.tasks) : ChecksOnly out.2.tasks := by
  obtain ⟨place,_,q,marks,done⟩ := done
  have old : ChecksOnly q.tasks := by
    rcases marks with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact (decided_judged ..).checks_only old
    · exact old
  suffices aux : ∀ {n xs p out}, Walk (fun i c => ScheduleOne s a m c item i cs place) n xs p out →
      ChecksOnly p.tasks → ChecksOnly out.2.tasks from aux done old
  intro n xs p out h
  induction h with
  | nil => exact id
  | more _ head _ ih => exact fun safe => ih (head.checks_only safe)
  | stop _ head => exact head.checks_only

structure Framed (p : Pending) : Prop where
  aligned : Aligned p
  slots : p.effects.val.length = 0 → ChecksOnly p.tasks
  alerts : p.alerts.val.length + p.tasks.val.length < UScalarTy.Usize.size
  parents : KnownParents p.parents

theorem Framed.resume {p : Pending} (frame : Framed p) (live : p.cursor.val < p.tasks.val.length) :
    Resumable p := by
  refine ⟨frame.aligned,live,?_,by have := frame.alerts;omega⟩
  intro task mem parent id ps h
  exact Nat.pos_of_ne_zero fun e => frame.slots e task mem (.inl ⟨_,_,_,h⟩)

#print axioms Scheduled.checks_only
#print axioms Framed.resume
end AuthzProof.Enforcement
