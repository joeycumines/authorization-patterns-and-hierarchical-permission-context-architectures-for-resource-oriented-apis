module
public import AuthzProof.Evidence

/-! §§3.5–3.6. A cell is classified from rules that apply throughout it.
    The projection reserves DENY for a final forbid or absence of a possible
    permit, and reserves ALLOW for a sure permit with no possible forbid. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
namespace AuthzProof.ContextLaws

def AllowsScoped (mode : context.Projection) (requested : context.Profile) : Prop :=
  requested = .ScopedClaims ∧ ∃ budget, mode = .Indexed .ScopedClaims budget

theorem negotiate_exact (max requested : context.Profile) :
    ∃ p, context.Profile.negotiate max requested = .ok p ∧
      (p = .ScopedClaims ↔ max = .ScopedClaims ∧ requested = .ScopedClaims) ∧
      (p = .GrantShaped ↔ ¬ (max = .ScopedClaims ∧ requested = .ScopedClaims)) := by
  cases max <;> cases requested <;> exact ⟨_,rfl,by simp,by simp⟩

theorem profile_exact (mode : context.Projection) (requested : context.Profile) :
    ∃ p, context.Projection.profile mode requested = .ok p ∧
      (p = .ScopedClaims ↔ AllowsScoped mode requested) ∧
      (p = .GrantShaped ↔ ¬ AllowsScoped mode requested) := by
  cases mode with
  | Declarations | Direct => exact ⟨_,rfl,by simp [AllowsScoped],by simp [AllowsScoped]⟩
  | Indexed max budget =>
    obtain ⟨p,run,scopedLaw,grant⟩ := negotiate_exact max requested
    exact ⟨p,run,by simpa [AllowsScoped, and_comm] using scopedLaw,
      by simpa [AllowsScoped, and_comm] using grant⟩

def Sure (rule : policy.Rule) : Prop :=
  rule.predicate = none ∧ rule.may_error = false

def CandidatePermit (rule : policy.Rule) : Prop := rule.effect = .Permit
def SurePermit (rule : policy.Rule) : Prop := CandidatePermit rule ∧ Sure rule
def CandidateForbid (rule : policy.Rule) : Prop := rule.effect = .Forbid
def FinalForbid (rule : policy.Rule) : Prop := CandidateForbid rule ∧ Sure rule ∧ rule.final_rule = true

def Has (rules : List policy.Rule) (key : Str) (scope : name.Name) (P : policy.Rule → Prop) : Prop :=
  ∃ r ∈ rules, Matches r key scope ∧ P r

def CellVerdict (rules : List policy.Rule) (key : Str) (scope : name.Name) : context.Kind → Prop
  | .Allow => Has rules key scope SurePermit ∧ ¬ Has rules key scope CandidateForbid
  | .Deny => Has rules key scope FinalForbid ∨ ¬ Has rules key scope CandidatePermit
  | .Conditional => Has rules key scope CandidatePermit ∧ ¬ Has rules key scope FinalForbid ∧
      (¬ Has rules key scope SurePermit ∨ Has rules key scope CandidateForbid)

def Flags := Bool × Bool × Bool × Bool

private def Recorded (key : Str) (scope : name.Name) (rules : List policy.Rule) (flags : Flags) : Prop :=
  (flags.1 = true ↔ Has rules key scope CandidatePermit) ∧
  (flags.2.1 = true ↔ Has rules key scope SurePermit) ∧
  (flags.2.2.1 = true ↔ Has rules key scope CandidateForbid) ∧
  (flags.2.2.2 = true ↔ Has rules key scope FinalForbid)

private theorem has_last (rules : List policy.Rule) (key : Str) (scope : name.Name)
    (r : policy.Rule) (P : policy.Rule → Prop) :
    Has (rules ++ [r]) key scope P ↔ Has rules key scope P ∨ Matches r key scope ∧ P r := by
  simp [Has]

private abbrev CellStep (key : Str) (scope : name.Name) (state : Iter policy.Rule × Flags) :=
  context.cell_kind_loop.body key scope state.1 state.2.1 state.2.2.1 state.2.2.2.1 state.2.2.2.2

private theorem one_rule (key : Str) (scope : name.Name) (before after : List policy.Rule)
    (r : policy.Rule) (flags : Flags) (recorded : Recorded key scope before flags) :
    ∃ out, CellStep key scope (⟨r :: after⟩, flags) = .ok (.cont (⟨after⟩, out)) ∧
      Recorded key scope (before ++ [r]) out := by
  have selects := Evidence.selects textEquality r key
  obtain ⟨covered,run,cover⟩ := prefixTest r.scope scope
  have skip (no : ¬ Matches r key scope)
      (step : CellStep key scope (⟨r :: after⟩, flags) = .ok (.cont (⟨after⟩, flags))) :
      ∃ out, CellStep key scope (⟨r :: after⟩, flags) = .ok (.cont (⟨after⟩, out)) ∧
        Recorded key scope (before ++ [r]) out :=
    ⟨flags,step,by simpa only [Recorded,has_last,no,false_and,or_false] using recorded⟩
  by_cases named : key ∈ r.keys.val
  · cases covered
    · apply skip (fun h => Bool.false_ne_true (cover.mpr h.1))
      rcases flags with ⟨_,_,_,_⟩
      simp [CellStep,context.cell_kind_loop.body,IteratorSliceIter.next_cons,
        alloc.string.String.deref,alloc.string.String.as_str,selects,named,run]
    · have applies : Matches r key scope := ⟨cover.mp rfl,named⟩
      rcases flags with ⟨permit,sure,forbid,finalForbid⟩
      rcases recorded with ⟨p,s,f,ff⟩
      simp only [CellStep,context.cell_kind_loop.body,IteratorSliceIter.next_cons,bind_ok,
        alloc.string.String.deref,alloc.string.String.as_str,selects,named,decide_true,
        ite_true,run]
      cases effect : r.effect <;> cases pred : r.predicate <;>
        cases err : r.may_error <;> cases final : r.final_rule <;>
        simp [context.add_evidence,effect,pred,err,final,core.option.Option.is_none,
          Recorded,has_last,applies,Sure,CandidatePermit,SurePermit,CandidateForbid,FinalForbid,p,s,f,ff]
  · apply skip (fun h => named h.2)
    rcases flags with ⟨_,_,_,_⟩
    simp [CellStep,context.cell_kind_loop.body,IteratorSliceIter.next_cons,
      alloc.string.String.deref,alloc.string.String.as_str,selects,named]

private theorem gather (key : Str) (scope : name.Name) (after before : List policy.Rule)
    (flags : Flags) (ok : Recorded key scope before flags) :
    ∃ ticks out, ticks ≤ after.length + 1 ∧
      Runs (CellStep key scope) (⟨after⟩,flags) ticks (.ok out) ∧ Recorded key scope (before ++ after) out := by
  induction after generalizing before flags with
  | nil => exact ⟨1,flags,Nat.le_refl _,.done (by rcases flags with ⟨_,_,_,_⟩;rfl),by simpa using ok⟩
  | cons r rest ih =>
    obtain ⟨middle,step,law⟩ := one_rule key scope before rest r flags ok
    obtain ⟨ticks,out,limit,run,recorded⟩ := ih (before ++ [r]) middle law
    exact ⟨ticks+1,out,by simp;omega,.cont step run,by simpa using recorded⟩

private theorem finish (key : Str) (scope : name.Name) (rules : List policy.Rule)
    (flags : Flags) (recorded : Recorded key scope rules flags) :
    ∃ k, context.classify flags.1 flags.2.1 flags.2.2.1 flags.2.2.2 = .ok k ∧
      CellVerdict rules key scope k := by
  have sureIsPermit : Has rules key scope SurePermit → Has rules key scope CandidatePermit :=
    fun ⟨r,mem,applies,yes⟩ => ⟨r,mem,applies,yes.1⟩
  have finalIsForbid : Has rules key scope FinalForbid → Has rules key scope CandidateForbid :=
    fun ⟨r,mem,applies,yes⟩ => ⟨r,mem,applies,yes.1⟩
  rcases flags with ⟨permit,sure,forbid,finalForbid⟩
  rcases recorded with ⟨p,s,f,ff⟩
  cases permit <;> cases sure <;> cases forbid <;> cases finalForbid <;>
    simp only [context.classify,ite_true,ite_false,Bool.false_eq_true,Result.ok.injEq] <;>
    simp only [CellVerdict,← p,← s,← f,← ff] at sureIsPermit finalIsForbid ⊢ <;> simp_all

theorem cell_kind_exact (rules : Slice policy.Rule) (key : Str) (scope : name.Name) :
    ∃ k, context.cell_kind rules key scope = .ok k ∧ CellVerdict rules.val key scope k := by
  obtain ⟨_,out,limit,run,ok⟩ := gather key scope rules.val [] (false,false,false,false)
    (by simp [Recorded,Has])
  rcases out with ⟨p,s,f,ff⟩
  have scan : context.cell_kind_loop ⟨rules.val⟩ key scope false false false false = .ok (p,s,f,ff) :=
    run.iterate_eq limit
  obtain ⟨k,call,law⟩ := finish key scope rules.val (p,s,f,ff) ok
  exact ⟨k,by simp [context.cell_kind,into_iter_eq_ok,scan,call],law⟩

theorem CellVerdict.unique {rules key scope a b}
    (ha : CellVerdict rules key scope a) (hb : CellVerdict rules key scope b) : a = b := by
  have permit : Has rules key scope SurePermit → Has rules key scope CandidatePermit :=
    fun ⟨r,m,h,w⟩ => ⟨r,m,h,w.1⟩
  have forbid : Has rules key scope FinalForbid → Has rules key scope CandidateForbid :=
    fun ⟨r,m,h,w⟩ => ⟨r,m,h,w.1⟩
  cases a <;> cases b <;> simp only [CellVerdict] at ha hb <;> first | rfl | grind

theorem cell_kind_iff (rules : Slice policy.Rule) (key : Str) (scope : name.Name) (k : context.Kind) :
    context.cell_kind rules key scope = .ok k ↔ CellVerdict rules.val key scope k := by
  obtain ⟨out,run,law⟩ := cell_kind_exact rules key scope
  rw [run,Result.ok.injEq]
  exact ⟨fun e => e ▸ law,law.unique⟩

#print axioms cell_kind_iff
end AuthzProof.ContextLaws
