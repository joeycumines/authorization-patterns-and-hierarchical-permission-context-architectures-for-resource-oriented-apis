module
public import AuthzProof.CatalogRegisterMethods
public import AuthzProof.FieldGuards

/-! # Key, guard, service-option and method/requirement registration laws

Independent relational specifications and exactness proofs for the generated
descriptor registration phases that collect keys, validate field guards,
interpret service options and construct methods and requirements.  All
statements concern the unedited translated definitions in `Generated.lean`.
Capacity premises are explicit wherever the bounded model can fail an
allocation. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.CatalogRegisterMethodsKeys

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

abbrev KeyResult := Result ((core.result.Result Unit descriptor.RegistrationError) ×
  alloc.vec.Vec descriptor.Key)

private abbrev zeroU : Std.Usize := ⟨0, by decide⟩
private abbrev oneU : Std.Usize := ⟨1, by decide⟩

private theorem usize_ne_iff (a b : Std.Usize) :
    (a != b) = true ↔ a.val ≠ b.val := by
  simp only [bne_iff_ne]
  exact ⟨fun h hv => h (UScalar.val_inj hv), fun h he => h (congrArg UScalar.val he)⟩

private theorem textEqExact (a b : name.Text) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok (decide (a = b)) :=
  AuthzProof.textEquality a b

private theorem textNeExact (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (decide (a ≠ b)) := by
  rw [AuthzProof.Primitives.trait_ne_exact]
  simp only [textEqExact]
  by_cases h : a = b <;> simp [h]

private theorem bool_bne_true_of_ne {a b : Bool} (h : a ≠ b) : (a != b) = true := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

private theorem bool_bne_false_of_eq {a b : Bool} (h : a = b) : (a != b) = false := by
  subst b; cases a <;> rfl

private theorem textEq_true_of_eq {a b : name.Text} (h : a = b) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok true := by
  rw [textEqExact, decide_eq_true h]

private theorem textEq_false_of_ne {a b : name.Text} (h : a ≠ b) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok false := by
  rw [textEqExact, decide_eq_false h]

private theorem textNe_true_of_ne {a b : name.Text} (h : a ≠ b) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b = .ok true := by
  rw [textNeExact, decide_eq_true h]

private theorem textNe_false_of_eq {a b : name.Text} (h : a = b) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b = .ok false := by
  rw [textNeExact, decide_eq_false (by simp [h])]

private theorem accessClassEq_true_of_eq {a b : descriptor.AccessClass} (h : a = b) :
    descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq a b = .ok true := by
  subst b; cases a <;> rfl

private theorem accessClassEq_false_of_ne {a b : descriptor.AccessClass} (h : a ≠ b) :
    descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq a b = .ok false := by
  cases a <;> cases b <;> first | exact (h rfl).elim | rfl

private theorem accessClassNe_true_of_ne {a b : descriptor.AccessClass} (h : a ≠ b) :
    core.cmp.PartialEq.ne.trait_default
      descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass a b = .ok true := by
  rw [AuthzProof.Primitives.trait_ne_exact]
  simp only [accessClassEq_false_of_ne h]
  rfl

private theorem accessClassNe_false_of_eq {a b : descriptor.AccessClass} (h : a = b) :
    core.cmp.PartialEq.ne.trait_default
      descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass a b = .ok false := by
  rw [AuthzProof.Primitives.trait_ne_exact]
  simp only [accessClassEq_true_of_eq h]
  rfl

private theorem accessClassClone (a : descriptor.AccessClass) :
    descriptor.AccessClass.Insts.CoreCloneClone.clone a = .ok a := by
  cases a <;> rfl

private theorem atomClone (a : domain.Atom) :
    domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a with
  | Literal t => simp [domain.Atom.Insts.CoreCloneClone.clone, AuthzProof.textClone]
  | Id t => simp [domain.Atom.Insts.CoreCloneClone.clone, AuthzProof.textClone]

private theorem patternClone (p : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  have h : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atomClone a)
  simp [domain.Pattern.Insts.CoreCloneClone.clone, h]

private theorem permissionClone (p : descriptor.Permission) :
    descriptor.Permission.Insts.CoreCloneClone.clone p = .ok p := by
  unfold descriptor.Permission.Insts.CoreCloneClone.clone
  simp only [AuthzProof.textClone, accessClassClone, bind_ok]
  rfl

private theorem textSliceToVec (s : Slice domain.Pattern) :
    alloc.slice.Slice.to_vec domain.Pattern.Insts.CoreCloneClone s = .ok s :=
  alloc.slice.Slice.to_vec_eq_self_iff.mpr (fun p _ => patternClone p)

private theorem overlaps_true_iff (p q : domain.Pattern) :
    domain.Pattern.overlaps p q = .ok true ↔ AuthzProof.Hierarchy.Overlaps p q := by
  obtain ⟨b, h, hs⟩ := AuthzProof.Hierarchy.pattern_overlaps p q
  rw [h, Result.ok.injEq]
  exact hs

private theorem overlaps_false_iff (p q : domain.Pattern) :
    domain.Pattern.overlaps p q = .ok false ↔ ¬ AuthzProof.Hierarchy.Overlaps p q := by
  obtain ⟨b, h, hs⟩ := AuthzProof.Hierarchy.pattern_overlaps p q
  rw [h, Result.ok.injEq]
  constructor
  · intro hf hv
    have : b = true := hs.mpr hv
    rw [this] at hf
    cases hf
  · intro hn
    cases b with
    | true => exact (hn (hs.mp rfl)).elim
    | false => rfl

private theorem iter_loop_nil_done {α β : Type}
    (body : Iter α → Result (ControlFlow (Iter α) β)) (y : β)
    (h : body ⟨[]⟩ = .ok (.done y)) :
    loop body ⟨[]⟩ = .ok y := by
  unfold loop
  change iterate body (([] : List α).length + 1) ⟨[]⟩ = .ok y
  simp [iterate, h]

private theorem iter_loop_nil_fail {α β : Type}
    (body : Iter α → Result (ControlFlow (Iter α) β)) (e : Error)
    (h : body ⟨[]⟩ = .fail e) :
    loop body ⟨[]⟩ = .fail e := by
  unfold loop
  change iterate body (([] : List α).length + 1) ⟨[]⟩ = .fail e
  simp [iterate, h]

private theorem iter_loop_cons_done {α β : Type}
    (body : Iter α → Result (ControlFlow (Iter α) β)) (x : α) (xs : List α) (y : β)
    (h : body ⟨x :: xs⟩ = .ok (.done y)) :
    loop body ⟨x :: xs⟩ = .ok y := by
  unfold loop
  change iterate body ((x :: xs).length + 1) ⟨x :: xs⟩ = .ok y
  simp [iterate, h]

private theorem iter_loop_cons_fail {α β : Type}
    (body : Iter α → Result (ControlFlow (Iter α) β)) (x : α) (xs : List α) (e : Error)
    (h : body ⟨x :: xs⟩ = .fail e) :
    loop body ⟨x :: xs⟩ = .fail e := by
  unfold loop
  change iterate body ((x :: xs).length + 1) ⟨x :: xs⟩ = .fail e
  simp [iterate, h]

private theorem iter_loop_cons_cont {α β : Type}
    (body : Iter α → Result (ControlFlow (Iter α) β)) (x : α) (xs : List α)
    (h : body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) :
    loop body ⟨x :: xs⟩ = loop body ⟨xs⟩ := by
  unfold loop
  change iterate body ((x :: xs).length + 1) ⟨x :: xs⟩ =
    iterate body (xs.length + 1) ⟨xs⟩
  simp [iterate, h]

private theorem iterSnd_loop_nil_done {α β σ : Type}
    (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β))
    (state : σ) (y : β)
    (h : body (⟨[]⟩, state) = .ok (.done y)) :
    loop body (⟨[]⟩, state) = .ok y := by
  unfold loop
  change iterate body (([] : List α).length + 1) (⟨[]⟩, state) = .ok y
  simp [iterate, h]

private theorem iterSnd_loop_nil_fail {α β σ : Type}
    (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β))
    (state : σ) (e : Error)
    (h : body (⟨[]⟩, state) = .fail e) :
    loop body (⟨[]⟩, state) = .fail e := by
  unfold loop
  change iterate body (([] : List α).length + 1) (⟨[]⟩, state) = .fail e
  simp [iterate, h]

private theorem iterSnd_loop_cons_done {α β σ : Type}
    (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β))
    (x : α) (xs : List α) (state : σ) (y : β)
    (h : body (⟨x :: xs⟩, state) = .ok (.done y)) :
    loop body (⟨x :: xs⟩, state) = .ok y := by
  unfold loop
  change iterate body ((x :: xs).length + 1) (⟨x :: xs⟩, state) = .ok y
  simp [iterate, h]

private theorem iterSnd_loop_cons_fail {α β σ : Type}
    (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β))
    (x : α) (xs : List α) (state : σ) (e : Error)
    (h : body (⟨x :: xs⟩, state) = .fail e) :
    loop body (⟨x :: xs⟩, state) = .fail e := by
  unfold loop
  change iterate body ((x :: xs).length + 1) (⟨x :: xs⟩, state) = .fail e
  simp [iterate, h]

private theorem iterSnd_loop_cons_cont {α β σ : Type}
    (body : Iter α × σ → Result (ControlFlow (Iter α × σ) β))
    (x : α) (xs : List α) (state state' : σ)
    (h : body (⟨x :: xs⟩, state) = .ok (.cont (⟨xs⟩, state'))) :
    loop body (⟨x :: xs⟩, state) = loop body (⟨xs⟩, state') := by
  unfold loop
  change iterate body ((x :: xs).length + 1) (⟨x :: xs⟩, state) =
    iterate body (xs.length + 1) (⟨xs⟩, state')
  simp [iterate, h]

-- ---------------------------------------------------------------------------
-- Pattern merging: `merge_one_pattern` and `merge_patterns`.

/-- Relational semantics of one `merge_one_pattern` scan over the remaining
    iterator list `xs` with untouched vector `existing`. -/
def MergeOneSpec (existing : alloc.vec.Vec domain.Pattern) (pattern : domain.Pattern)
    (xs : List domain.Pattern)
    (r : Result ((core.result.Result Unit descriptor.RegistrationError) ×
      alloc.vec.Vec domain.Pattern)) : Prop :=
  match xs with
  | [] =>
      (∃ out, r = .ok (.Ok (), out) ∧ out.val = existing.val ++ [pattern]) ∨
      (r = .fail .maximumSizeExceeded ∧
        existing.val.length + 1 = UScalarTy.Usize.size)
  | prior :: rest =>
      (AuthzProof.Hierarchy.Overlaps prior pattern ∧
        ((prior.atoms.val.length ≠ pattern.atoms.val.length ∧
            r = .ok (.Err descriptor.RegistrationError.ConflictingPatterns, existing)) ∨
         (prior.atoms.val.length = pattern.atoms.val.length ∧
            r = .ok (.Ok (), existing)))) ∨
      (¬ AuthzProof.Hierarchy.Overlaps prior pattern ∧
        MergeOneSpec existing pattern rest r)

private theorem merge_one_pattern_loop_spec (existing : alloc.vec.Vec domain.Pattern)
    (pattern : domain.Pattern) (xs : List domain.Pattern) :
    MergeOneSpec existing pattern xs
      (descriptor.register.merge_one_pattern_loop ⟨xs⟩ existing pattern) := by
  induction xs with
  | nil =>
    unfold descriptor.register.merge_one_pattern_loop
    by_cases fit : existing.val.length + 1 < UScalarTy.Usize.size
    · have hpush := alloc.vec.Vec.push_of_lt existing pattern fit
      let out : alloc.vec.Vec domain.Pattern := ⟨existing.val ++ [pattern], by simpa using fit⟩
      have hbody : descriptor.register.merge_one_pattern_loop.body existing pattern ⟨[]⟩ =
          .ok (.done (.Ok (), out)) := by
        simp [descriptor.register.merge_one_pattern_loop.body, IteratorSliceIter.next_nil,
          patternClone pattern, hpush, out]
      rw [iter_loop_nil_done
        (fun it => descriptor.register.merge_one_pattern_loop.body existing pattern it)
        (.Ok (), out) hbody]
      exact Or.inl ⟨out, rfl, rfl⟩
    · have hfull : existing.val.length + 1 = UScalarTy.Usize.size := by
        have hb := existing.bound
        omega
      have hpush : alloc.vec.Vec.push existing pattern = .fail .maximumSizeExceeded :=
        (alloc.vec.Vec.push_eq_fail_iff).mpr ⟨by omega, rfl⟩
      have hbody : descriptor.register.merge_one_pattern_loop.body existing pattern ⟨[]⟩ =
          .fail .maximumSizeExceeded := by
        simp [descriptor.register.merge_one_pattern_loop.body, IteratorSliceIter.next_nil,
          patternClone pattern, hpush]
      rw [iter_loop_nil_fail
        (fun it => descriptor.register.merge_one_pattern_loop.body existing pattern it)
        .maximumSizeExceeded hbody]
      exact Or.inr ⟨rfl, hfull⟩
  | cons prior rest ih =>
    obtain ⟨ob, hob, hobs⟩ := AuthzProof.Hierarchy.pattern_overlaps prior pattern
    cases ob with
    | true =>
      have hovP : AuthzProof.Hierarchy.Overlaps prior pattern := hobs.mp rfl
      have hlen : prior.atoms.val.length = pattern.atoms.val.length := hovP.1
      have hlenU : alloc.vec.Vec.len prior.atoms = alloc.vec.Vec.len pattern.atoms :=
        UScalar.val_inj hlen
      have hbody : descriptor.register.merge_one_pattern_loop.body existing pattern
          ⟨prior :: rest⟩ = .ok (.done (.Ok (), existing)) := by
        simp [descriptor.register.merge_one_pattern_loop.body, IteratorSliceIter.next_cons,
          hob, hlenU]
      have hloop : descriptor.register.merge_one_pattern_loop ⟨prior :: rest⟩ existing pattern =
          .ok (.Ok (), existing) := by
        unfold descriptor.register.merge_one_pattern_loop
        exact iter_loop_cons_done
          (fun it => descriptor.register.merge_one_pattern_loop.body existing pattern it)
          prior rest (.Ok (), existing) hbody
      rw [hloop]
      exact Or.inl ⟨hovP, Or.inr ⟨hlen, rfl⟩⟩
    | false =>
      have hovN : ¬ AuthzProof.Hierarchy.Overlaps prior pattern := by
        intro h
        have hfalse := hobs.mpr h
        exact Bool.noConfusion hfalse
      have hbody : descriptor.register.merge_one_pattern_loop.body existing pattern
          ⟨prior :: rest⟩ = .ok (.cont ⟨rest⟩) := by
        simp [descriptor.register.merge_one_pattern_loop.body, IteratorSliceIter.next_cons,
          hob]
      have hloop : descriptor.register.merge_one_pattern_loop ⟨prior :: rest⟩ existing pattern =
          descriptor.register.merge_one_pattern_loop ⟨rest⟩ existing pattern := by
        unfold descriptor.register.merge_one_pattern_loop
        exact iter_loop_cons_cont
          (fun it => descriptor.register.merge_one_pattern_loop.body existing pattern it)
          prior rest hbody
      rw [hloop]
      exact Or.inr ⟨hovN, ih⟩

private theorem mergeOneSpec_unique {existing pattern xs r₁ r₂}
    (h₁ : MergeOneSpec existing pattern xs r₁) (h₂ : MergeOneSpec existing pattern xs r₂) :
    r₁ = r₂ := by
  induction xs generalizing r₁ r₂ with
  | nil =>
    rcases h₁ with ⟨o1, h1, v1⟩ | ⟨h1, f1⟩
    · rcases h₂ with ⟨o2, h2, v2⟩ | ⟨h2, f2⟩
      · rw [h1, h2]
        have hv : o1.val = o2.val := by rw [v1, v2]
        rw [Slice.val_inj hv]
      · have fit : existing.val.length + 1 < UScalarTy.Usize.size := by
          have hb := o1.bound
          rw [v1] at hb
          simpa using hb
        exfalso; omega
    · rcases h₂ with ⟨o2, h2, v2⟩ | ⟨h2, f2⟩
      · have fit : existing.val.length + 1 < UScalarTy.Usize.size := by
          have hb := o2.bound
          rw [v2] at hb
          simpa using hb
        exfalso; omega
      · rw [h1, h2]
  | cons prior rest ih =>
    rcases h₁ with ⟨hov1, ⟨ineq1, h1⟩ | ⟨eq1, h1⟩⟩ | ⟨nhov1, h1⟩
    · rcases h₂ with ⟨_, ⟨ineq2, h2⟩ | ⟨eq2, h2⟩⟩ | ⟨nhov2, _⟩
      · exact (ineq1 hov1.1).elim
      · exact (ineq1 hov1.1).elim
      · exact (nhov2 hov1).elim
    · rcases h₂ with ⟨_, ⟨ineq2, h2⟩ | ⟨eq2, h2⟩⟩ | ⟨nhov2, _⟩
      · exact (ineq2 hov1.1).elim
      · rw [h1, h2]
      · exact (nhov2 hov1).elim
    · rcases h₂ with ⟨hov2, _⟩ | ⟨nhov2, h2⟩
      · exact (nhov1 hov2).elim
      · exact ih h1 h2

private theorem merge_one_pattern_exact (existing : alloc.vec.Vec domain.Pattern)
    (pattern : domain.Pattern) (r : Result ((core.result.Result Unit descriptor.RegistrationError) ×
      alloc.vec.Vec domain.Pattern)) :
    descriptor.register.merge_one_pattern existing pattern = r ↔
      MergeOneSpec existing pattern existing.val r := by
  have heq : descriptor.register.merge_one_pattern existing pattern =
      descriptor.register.merge_one_pattern_loop ⟨existing.val⟩ existing pattern := by
    unfold descriptor.register.merge_one_pattern
    simp only [alloc.vec.Vec.deref_eq]
    rfl
  rw [heq]
  have h := merge_one_pattern_loop_spec existing pattern existing.val
  constructor
  · intro hr; rw [← hr]; exact h
  · intro hr; exact mergeOneSpec_unique h hr

/-- Relational result of `merge_patterns`: process proposed patterns in order,
    skipping an overlapping equal-depth prior and pushing a fresh pattern. -/
inductive MergePatternsRel :
    alloc.vec.Vec domain.Pattern → List domain.Pattern →
      Result ((core.result.Result Unit descriptor.RegistrationError) ×
        alloc.vec.Vec domain.Pattern) → Prop
  | nil (existing) : MergePatternsRel existing [] (.ok (.Ok (), existing))
  | pushOk {existing p rest out r} :
      MergeOneSpec existing p existing.val (.ok (.Ok (), out)) →
      MergePatternsRel out rest r →
      MergePatternsRel existing (p :: rest) r
  | err {existing p rest out} :
      MergeOneSpec existing p existing.val
        (.ok (.Err descriptor.RegistrationError.ConflictingPatterns, out)) →
      MergePatternsRel existing (p :: rest)
        (.ok (.Err descriptor.RegistrationError.ConflictingPatterns, out))
  | fail {existing p rest} :
      MergeOneSpec existing p existing.val (.fail .maximumSizeExceeded) →
      MergePatternsRel existing (p :: rest) (.fail .maximumSizeExceeded)

private theorem mergeOneSpec_fail_eq {existing p xs e}
    (h : MergeOneSpec existing p xs (.fail e)) : e = .maximumSizeExceeded := by
  induction xs with
  | nil =>
    unfold MergeOneSpec at h
    rcases h with ⟨w, hEq, _⟩ | ⟨hf, _⟩
    · cases hEq
    · cases hf; rfl
  | cons q rest ih =>
    unfold MergeOneSpec at h
    rcases h with ⟨_, ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ | ⟨_, h⟩
    · cases hEq
    · cases hEq
    · exact ih h

private theorem mergeOneSpec_err_eq {existing p xs e out}
    (h : MergeOneSpec existing p xs (.ok (.Err e, out))) :
    e = descriptor.RegistrationError.ConflictingPatterns := by
  induction xs with
  | nil =>
    unfold MergeOneSpec at h
    rcases h with ⟨w, hEq, _⟩ | ⟨hf, _⟩
    · cases hEq
    · cases hf
  | cons q rest ih =>
    unfold MergeOneSpec at h
    rcases h with ⟨_, ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ | ⟨_, h⟩
    · cases hEq; rfl
    · cases hEq
    · exact ih h

private theorem mergeOneSpec_exhausted_elim {existing p xs}
    (h : MergeOneSpec existing p xs .exhausted) : False := by
  induction xs with
  | nil =>
    unfold MergeOneSpec at h
    rcases h with ⟨w, hEq, _⟩ | ⟨hf, _⟩
    · cases hEq
    · cases hf
  | cons q rest ih =>
    unfold MergeOneSpec at h
    rcases h with ⟨_, ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ | ⟨_, h⟩
    · cases hEq
    · cases hEq
    · exact ih h

private theorem result_ok_pair_snd {α β : Type} {a : α} {x y : β}
    (h : (Result.ok (a, x) : Result (α × β)) = .ok (a, y)) : x = y := by
  have hp : (a, x) = (a, y) := by injection h
  exact congrArg Prod.snd hp

private theorem result_ok_ne_fail {α : Type} (x : α) (e : Error) :
    (Result.ok x : Result α) ≠ .fail e := by
  intro h; cases h

private theorem mergePatternsRel_unique {existing proposed r₁ r₂}
    (h₁ : MergePatternsRel existing proposed r₁) (h₂ : MergePatternsRel existing proposed r₂) :
    r₁ = r₂ := by
  induction proposed generalizing existing r₁ r₂ with
  | nil =>
    cases h₁; cases h₂; rfl
  | cons p rest ih =>
    cases h₁ with
    | pushOk hs hr =>
      cases h₂ with
      | pushOk hs2 hr2 =>
        have hu := mergeOneSpec_unique hs hs2
        have hout : _ = _ := result_ok_pair_snd (a := core.result.Result.Ok ()) hu
        cases hout
        exact ih hr hr2
      | err he =>
        have hu := mergeOneSpec_unique hs he
        injection hu with hp
        injection hp with hbad _
        cases hbad
      | fail hf =>
        have hu := mergeOneSpec_unique hs hf
        exact (result_ok_ne_fail _ .maximumSizeExceeded hu).elim
    | err he =>
      cases h₂ with
      | pushOk hs _ =>
        have hu := mergeOneSpec_unique he hs
        injection hu with hp
        injection hp with hbad _
        cases hbad
      | err he2 =>
        have hu := mergeOneSpec_unique he he2
        have hout : _ = _ := result_ok_pair_snd
          (a := core.result.Result.Err descriptor.RegistrationError.ConflictingPatterns) hu
        cases hout
        rfl
      | fail hf =>
        have hu := mergeOneSpec_unique he hf
        exact (result_ok_ne_fail _ .maximumSizeExceeded hu).elim
    | fail hf =>
      cases h₂ with
      | pushOk hs _ =>
        have hu := mergeOneSpec_unique hf hs
        exact (result_ok_ne_fail _ .maximumSizeExceeded hu.symm).elim
      | err he =>
        have hu := mergeOneSpec_unique hf he
        exact (result_ok_ne_fail _ .maximumSizeExceeded hu.symm).elim
      | fail hf2 =>
        have hu := mergeOneSpec_unique hf hf2
        exact hu

private theorem merge_patterns_loop_spec (existing : alloc.vec.Vec domain.Pattern)
    (xs : List domain.Pattern) :
    MergePatternsRel existing xs
      (descriptor.register.merge_patterns_loop ⟨xs⟩ existing) := by
  induction xs generalizing existing with
  | nil =>
    have hbody : descriptor.register.merge_patterns_loop.body ⟨[]⟩ existing =
        .ok (.done (.Ok (), existing)) := by
      unfold descriptor.register.merge_patterns_loop.body
      simp [IteratorSliceIter.next_nil]
    have hloop : descriptor.register.merge_patterns_loop ⟨[]⟩ existing =
        .ok (.Ok (), existing) := by
      unfold descriptor.register.merge_patterns_loop
      exact iterSnd_loop_nil_done
        (fun (iter1, existing1) =>
          descriptor.register.merge_patterns_loop.body iter1 existing1)
        existing (.Ok (), existing) hbody
    rw [hloop]
    exact .nil existing
  | cons p rest ih =>
    cases hres : descriptor.register.merge_one_pattern existing p with
    | exhausted =>
      have hspec : MergeOneSpec existing p existing.val .exhausted :=
        (merge_one_pattern_exact existing p .exhausted).mp hres
      exact False.elim (mergeOneSpec_exhausted_elim hspec)
    | fail e =>
      have hspec : MergeOneSpec existing p existing.val (.fail e) :=
        (merge_one_pattern_exact existing p (.fail e)).mp hres
      have he := mergeOneSpec_fail_eq hspec
      subst he
      have hstep : descriptor.register.merge_patterns_loop.body ⟨p :: rest⟩ existing =
          .fail .maximumSizeExceeded := by
        simp [descriptor.register.merge_patterns_loop.body, IteratorSliceIter.next_cons, hres]
      have hloop : descriptor.register.merge_patterns_loop ⟨p :: rest⟩ existing =
          .fail .maximumSizeExceeded := by
        unfold descriptor.register.merge_patterns_loop
        exact iterSnd_loop_cons_fail
          (fun (iter1, existing1) =>
            descriptor.register.merge_patterns_loop.body iter1 existing1)
          p rest existing .maximumSizeExceeded hstep
      rw [hloop]
      exact .fail hspec
    | ok payload =>
      cases payload with
      | mk ans out =>
        cases ans with
        | Ok u =>
          cases u
          have hspec : MergeOneSpec existing p existing.val (.ok (.Ok (), out)) :=
            (merge_one_pattern_exact existing p (.ok (.Ok (), out))).mp hres
          have hstep : descriptor.register.merge_patterns_loop.body ⟨p :: rest⟩ existing =
              .ok (.cont (⟨rest⟩, out)) := by
            simp [descriptor.register.merge_patterns_loop.body, IteratorSliceIter.next_cons,
              hres, core.result.Result.Insts.CoreOpsTry.branch]
          have hloop : descriptor.register.merge_patterns_loop ⟨p :: rest⟩ existing =
              descriptor.register.merge_patterns_loop ⟨rest⟩ out := by
            unfold descriptor.register.merge_patterns_loop
            exact iterSnd_loop_cons_cont
              (fun (iter1, existing1) =>
                descriptor.register.merge_patterns_loop.body iter1 existing1)
              p rest existing out hstep
          rw [hloop]
          exact .pushOk hspec (ih out)
        | Err e =>
          have hspec : MergeOneSpec existing p existing.val
              (.ok (.Err e, out)) :=
            (merge_one_pattern_exact existing p (.ok (.Err e, out))).mp hres
          have he := mergeOneSpec_err_eq hspec
          subst he
          have hstep : descriptor.register.merge_patterns_loop.body ⟨p :: rest⟩ existing =
              .ok (.done (.Err descriptor.RegistrationError.ConflictingPatterns, out)) := by
            simp [descriptor.register.merge_patterns_loop.body, IteratorSliceIter.next_cons,
              hres, core.result.Result.Insts.CoreOpsTry.branch]
            rfl
          have hloop : descriptor.register.merge_patterns_loop ⟨p :: rest⟩ existing =
              .ok (.Err descriptor.RegistrationError.ConflictingPatterns, out) := by
            unfold descriptor.register.merge_patterns_loop
            exact iterSnd_loop_cons_done
              (fun (iter1, existing1) =>
                descriptor.register.merge_patterns_loop.body iter1 existing1)
              p rest existing
              (.Err descriptor.RegistrationError.ConflictingPatterns, out) hstep
          rw [hloop]
          exact .err hspec

theorem merge_patterns_exact (existing : alloc.vec.Vec domain.Pattern)
    (proposed : Slice domain.Pattern)
    (r : Result ((core.result.Result Unit descriptor.RegistrationError) ×
      alloc.vec.Vec domain.Pattern)) :
    descriptor.register.merge_patterns existing proposed = r ↔
      MergePatternsRel existing proposed.val r := by
  have h := merge_patterns_loop_spec existing proposed.val
  have heq : descriptor.register.merge_patterns existing proposed =
      descriptor.register.merge_patterns_loop ⟨proposed.val⟩ existing := by
    unfold descriptor.register.merge_patterns
    rfl
  constructor
  · intro hr
    rw [← hr, heq]
    exact h
  · intro hr
    exact heq.trans (mergePatternsRel_unique h hr)

-- ---------------------------------------------------------------------------
-- Key accumulation: `add_key_value`.

/-- The fields compared by `add_key_value` and `field_guards::same_permission`
    (the operation text is deliberately not part of this comparison). -/
def KeyFieldsAgree (found permission : descriptor.Permission) : Prop :=
  found.resource_type = permission.resource_type ∧
  found.class = permission.class ∧
  found.explicit_only = permission.explicit_only

/-- Exact relational outcomes of inserting a permission/pattern list into a
    key list: update the first matching key, refuse field disagreement, or
    append a new key. -/
inductive AddKeyValueRel (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern) :
    Result ((core.result.Result Unit descriptor.RegistrationError) ×
      alloc.vec.Vec descriptor.Key) → Prop
  | pushOk (out : alloc.vec.Vec descriptor.Key) :
      (∀ j (hj : j < keys.val.length),
        (keys.val[j]'hj).permission.key ≠ permission.key) →
      out.val = keys.val ++ [{ permission := permission, patterns := patterns }] →
      AddKeyValueRel keys permission patterns (.ok (.Ok (), out))
  | pushFail :
      (∀ j (hj : j < keys.val.length),
        (keys.val[j]'hj).permission.key ≠ permission.key) →
      keys.val.length + 1 = UScalarTy.Usize.size →
      AddKeyValueRel keys permission patterns (.fail .maximumSizeExceeded)
  | conflict (i : Nat) (hi : i < keys.val.length) :
      (∀ j (_hj : j < i) (hlen : j < keys.val.length),
        (keys.val[j]'hlen).permission.key ≠ permission.key) →
      (keys.val[i]'hi).permission.key = permission.key →
      ¬ KeyFieldsAgree ((keys.val[i]'hi).permission) permission →
      AddKeyValueRel keys permission patterns
        (.ok (.Err descriptor.RegistrationError.ConflictingPermission, keys))
  | mergeOk (i : Nat) (hi : i < keys.val.length)
      (merged : alloc.vec.Vec domain.Pattern) (out : alloc.vec.Vec descriptor.Key) :
      (∀ j (_hj : j < i) (hlen : j < keys.val.length),
        (keys.val[j]'hlen).permission.key ≠ permission.key) →
      (keys.val[i]'hi).permission.key = permission.key →
      KeyFieldsAgree ((keys.val[i]'hi).permission) permission →
      MergePatternsRel ((keys.val[i]'hi).patterns) patterns.val (.ok (.Ok (), merged)) →
      out.val = keys.val.set i { (keys.val[i]'hi) with patterns := merged } →
      AddKeyValueRel keys permission patterns (.ok (.Ok (), out))
  | mergeErr (i : Nat) (hi : i < keys.val.length)
      (merged : alloc.vec.Vec domain.Pattern) (out : alloc.vec.Vec descriptor.Key) :
      (∀ j (_hj : j < i) (hlen : j < keys.val.length),
        (keys.val[j]'hlen).permission.key ≠ permission.key) →
      (keys.val[i]'hi).permission.key = permission.key →
      KeyFieldsAgree ((keys.val[i]'hi).permission) permission →
      MergePatternsRel ((keys.val[i]'hi).patterns) patterns.val
        (.ok (.Err descriptor.RegistrationError.ConflictingPatterns, merged)) →
      out.val = keys.val.set i { (keys.val[i]'hi) with patterns := merged } →
      AddKeyValueRel keys permission patterns
        (.ok (.Err descriptor.RegistrationError.ConflictingPatterns, out))
  | mergeFail (i : Nat) (hi : i < keys.val.length) :
      (∀ j (_hj : j < i) (hlen : j < keys.val.length),
        (keys.val[j]'hlen).permission.key ≠ permission.key) →
      (keys.val[i]'hi).permission.key = permission.key →
      KeyFieldsAgree ((keys.val[i]'hi).permission) permission →
      MergePatternsRel ((keys.val[i]'hi).patterns) patterns.val
        (.fail .maximumSizeExceeded) →
      AddKeyValueRel keys permission patterns (.fail .maximumSizeExceeded)

private theorem first_key_index_eq {keys : alloc.vec.Vec descriptor.Key}
    {permission : descriptor.Permission} {i j : Nat}
    (hi : i < keys.val.length) (hj : j < keys.val.length)
    (prei : ∀ k (_hk : k < i) (hlen : k < keys.val.length),
      (keys.val[k]'hlen).permission.key ≠ permission.key)
    (prej : ∀ k (_hk : k < j) (hlen : k < keys.val.length),
      (keys.val[k]'hlen).permission.key ≠ permission.key)
    (ki : (keys.val[i]'hi).permission.key = permission.key)
    (kj : (keys.val[j]'hj).permission.key = permission.key) : i = j := by
  by_cases hne : i = j
  · exact hne
  · exfalso
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact prej i h hi ki
    · exact prei j h hj kj

private theorem mergeResult_ok_mismatch_elim {e : descriptor.RegistrationError}
    {xs : List domain.Pattern}
    {existing merged1 merged2 : alloc.vec.Vec domain.Pattern}
    (h1 : MergePatternsRel existing xs (.ok (.Ok (), merged1)))
    (h2 : MergePatternsRel existing xs (.ok (.Err e, merged2))) : False := by
  have hu := mergePatternsRel_unique h1 h2
  injection hu with hp
  injection hp with hbad _
  cases hbad


private theorem mergePatternsRel_outerFail {existing xs e}
    (h : MergePatternsRel existing xs (.fail e)) : e = .maximumSizeExceeded := by
  induction xs generalizing existing with
  | nil => cases h
  | cons p rest ih =>
    cases h with
    | pushOk _ hr => exact ih hr
    | fail _ => rfl

private theorem mergePatternsRel_err_eq {existing xs e out}
    (h : MergePatternsRel existing xs (.ok (.Err e, out))) :
    e = descriptor.RegistrationError.ConflictingPatterns := by
  induction xs generalizing existing with
  | nil => cases h
  | cons p rest ih =>
    cases h with
    | pushOk _ hr => exact ih hr
    | err _ => rfl

private theorem mergePatternsRel_exhausted_elim {existing xs}
    (h : MergePatternsRel existing xs .exhausted) : False := by
  induction xs generalizing existing with
  | nil => cases h
  | cons p rest ih =>
    cases h with
    | pushOk _ hr => exact ih hr

private theorem addKeyValueRel_unique {keys : alloc.vec.Vec descriptor.Key}
    {permission : descriptor.Permission} {patterns : alloc.vec.Vec domain.Pattern}
    {r₁ r₂ : Result ((core.result.Result Unit descriptor.RegistrationError) ×
      alloc.vec.Vec descriptor.Key)}
    (h₁ : AddKeyValueRel keys permission patterns r₁)
    (h₂ : AddKeyValueRel keys permission patterns r₂) : r₁ = r₂ := by
  cases h₁ with
  | pushOk out1 no1 eq1 =>
    cases h₂ with
    | pushOk out2 no2 eq2 =>
      have hvals : out1.val = out2.val := by rw [eq1, eq2]
      have ho : out1 = out2 := Slice.val_inj hvals
      subst ho
      rfl
    | pushFail no2 full2 =>
      have hb := out1.bound
      rw [eq1] at hb
      simp at hb
      exfalso; omega
    | conflict i hi prei keyi badi =>
      exact (no1 i hi keyi).elim
    | mergeOk i hi merged out prei keyi agreei mreli outi =>
      exact (no1 i hi keyi).elim
    | mergeErr i hi merged out prei keyi agreei mreli outi =>
      exact (no1 i hi keyi).elim
    | mergeFail i hi prei keyi agreei mreli =>
      exact (no1 i hi keyi).elim
  | pushFail no1 full1 =>
    cases h₂ with
    | pushOk out2 no2 eq2 =>
      have hb := out2.bound
      rw [eq2] at hb
      simp at hb
      exfalso; omega
    | pushFail no2 full2 => rfl
    | conflict i hi prei keyi badi =>
      exact (no1 i hi keyi).elim
    | mergeOk i hi merged out prei keyi agreei mrel outi =>
      exact (no1 i hi keyi).elim
    | mergeErr i hi merged out prei keyi agreei mrel outi =>
      exact (no1 i hi keyi).elim
    | mergeFail i hi prei keyi agreei mrel =>
      exact (no1 i hi keyi).elim
  | conflict i1 hi1 pre1 key1 bad1 =>
    cases h₂ with
    | pushOk out no2 eq2 =>
      exact (no2 i1 hi1 key1).elim
    | pushFail no2 full2 =>
      exact (no2 i1 hi1 key1).elim
    | conflict i2 hi2 pre2 key2 bad2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      rfl
    | mergeOk i2 hi2 merged out pre2 key2 agree2 mrel2 out2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      exact (bad1 agree2).elim
    | mergeErr i2 hi2 merged out pre2 key2 agree2 mrel2 out2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      exact (bad1 agree2).elim
    | mergeFail i2 hi2 pre2 key2 agree2 mrel2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      exact (bad1 agree2).elim
  | mergeOk i1 hi1 merged1 out1 pre1 key1 agree1 mrel1 outeq1 =>
    cases h₂ with
    | pushOk out no2 eq2 =>
      exact (no2 i1 hi1 key1).elim
    | pushFail no2 full2 =>
      exact (no2 i1 hi1 key1).elim
    | conflict i2 hi2 pre2 key2 bad2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      exact (bad2 agree1).elim
    | mergeOk i2 hi2 merged2 out2 pre2 key2 agree2 mrel2 outeq2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      have hm := mergePatternsRel_unique mrel1 mrel2
      have hmerged : merged1 = merged2 := result_ok_pair_snd (a := core.result.Result.Ok ()) hm
      cases hmerged
      have hvals : out1.val = out2.val := by rw [outeq1, outeq2]
      have hout : out1 = out2 := Slice.val_inj hvals
      subst hout
      rfl
    | mergeErr i2 hi2 merged2 out2 pre2 key2 agree2 mrel2 outeq2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      exact False.elim (mergeResult_ok_mismatch_elim mrel1 mrel2)
    | mergeFail i2 hi2 pre2 key2 agree2 mrel2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      have hu := mergePatternsRel_unique mrel1 mrel2
      exact (result_ok_ne_fail _ .maximumSizeExceeded hu).elim
  | mergeErr i1 hi1 merged1 out1 pre1 key1 agree1 mrel1 outeq1 =>
    cases h₂ with
    | pushOk out no2 eq2 =>
      exact (no2 i1 hi1 key1).elim
    | pushFail no2 full2 =>
      exact (no2 i1 hi1 key1).elim
    | conflict i2 hi2 pre2 key2 bad2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      exact (bad2 agree1).elim
    | mergeOk i2 hi2 merged2 out2 pre2 key2 agree2 mrel2 outeq2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      exact False.elim (mergeResult_ok_mismatch_elim mrel2 mrel1)
    | mergeErr i2 hi2 merged2 out2 pre2 key2 agree2 mrel2 outeq2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      have hm := mergePatternsRel_unique mrel1 mrel2
      have hmerged : merged1 = merged2 := result_ok_pair_snd
        (a := core.result.Result.Err descriptor.RegistrationError.ConflictingPatterns) hm
      cases hmerged
      have hvals : out1.val = out2.val := by rw [outeq1, outeq2]
      have hout : out1 = out2 := Slice.val_inj hvals
      subst hout
      rfl
    | mergeFail i2 hi2 pre2 key2 agree2 mrel2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      have hu := mergePatternsRel_unique mrel1 mrel2
      exact (result_ok_ne_fail _ .maximumSizeExceeded hu).elim
  | mergeFail i1 hi1 pre1 key1 agree1 mrel1 =>
    cases h₂ with
    | pushOk out no2 eq2 =>
      exact (no2 i1 hi1 key1).elim
    | pushFail no2 full2 =>
      exact (no2 i1 hi1 key1).elim
    | conflict i2 hi2 pre2 key2 bad2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      exact (bad2 agree1).elim
    | mergeOk i2 hi2 merged2 out2 pre2 key2 agree2 mrel2 outeq2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      have hu := mergePatternsRel_unique mrel1 mrel2
      exact (result_ok_ne_fail _ .maximumSizeExceeded hu.symm).elim
    | mergeErr i2 hi2 merged2 out2 pre2 key2 agree2 mrel2 outeq2 =>
      have hij := first_key_index_eq hi1 hi2 pre1 pre2 key1 key2
      subst hij
      have hu := mergePatternsRel_unique mrel1 mrel2
      exact (result_ok_ne_fail _ .maximumSizeExceeded hu.symm).elim
    | mergeFail i2 hi2 pre2 key2 agree2 mrel2 => rfl

-- ---------------------------------------------------------------------------
-- `add_key_value` loop body equations.

private theorem add_kv_index (keys : alloc.vec.Vec descriptor.Key)
    (i : Std.Usize) (hlt : i.val < keys.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.Key) keys i =
      .ok (keys.val[i.val]'hlt) := by
  rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
  exact Slice.index_usize_of_lt keys i hlt

private theorem add_kv_index_mut (keys : alloc.vec.Vec descriptor.Key)
    (i : Std.Usize) (hlt : i.val < keys.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice descriptor.Key) keys i =
      .ok (keys.val[i.val]'hlt, keys.set i) := by
  rw [alloc.vec.Vec.index_mut_usize_eq, alloc.vec.Vec.deref_eq]
  exact Slice.index_mut_usize_of_lt keys i hlt

private theorem add_kv_next_val {keys : alloc.vec.Vec descriptor.Key}
    (i : Std.Usize) (hlt : i.val < keys.val.length) :
    i.val + 1 < UScalarTy.Usize.size := by
  have := keys.bound; omega

private theorem add_kv_body_cont (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern)
    (i : Std.Usize) (hlt : i.val < keys.val.length)
    (hne : (keys.val[i.val]'hlt).permission.key ≠ permission.key) :
    descriptor.register.add_key_value_loop.body keys permission patterns i =
      .ok (.cont ⟨i.val + 1, add_kv_next_val i hlt⟩) := by
  have hltU : i < alloc.vec.Vec.len keys := by change i.val < keys.val.length; exact hlt
  have hidx := add_kv_index keys i hlt
  have heq := textEq_false_of_ne hne
  have hbound : i.val + (⟨1, by decide⟩ : Std.Usize).val < UScalarTy.Usize.size := by
    change i.val + 1 < UScalarTy.Usize.size; exact add_kv_next_val i hlt
  have hinc : i + (⟨1, by decide⟩ : Std.Usize) =
      Result.ok (⟨i.val + 1, hbound⟩ : Std.Usize) := by
    simpa using UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hbound
  unfold descriptor.register.add_key_value_loop.body
  simp only [hltU, ite_true, hidx, bind_ok, heq, Bool.false_eq_true, ite_false, hinc]

private theorem add_kv_body_conflict_res (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern)
    (i : Std.Usize) (hlt : i.val < keys.val.length)
    (hkey : (keys.val[i.val]'hlt).permission.key = permission.key)
    (hrt : (keys.val[i.val]'hlt).permission.resource_type ≠ permission.resource_type) :
    descriptor.register.add_key_value_loop.body keys permission patterns i =
      .ok (.done (.Err descriptor.RegistrationError.ConflictingPermission, keys)) := by
  have hltU : i < alloc.vec.Vec.len keys := by change i.val < keys.val.length; exact hlt
  have hidx := add_kv_index keys i hlt
  have hkeq := textEq_true_of_eq hkey
  have hne := textNe_true_of_ne hrt
  unfold descriptor.register.add_key_value_loop.body
  simp only [hltU, ite_true, hidx, bind_ok, hkeq, hne]

private theorem add_kv_body_conflict_class (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern)
    (i : Std.Usize) (hlt : i.val < keys.val.length)
    (hkey : (keys.val[i.val]'hlt).permission.key = permission.key)
    (hrt : (keys.val[i.val]'hlt).permission.resource_type = permission.resource_type)
    (hcl : (keys.val[i.val]'hlt).permission.class ≠ permission.class) :
    descriptor.register.add_key_value_loop.body keys permission patterns i =
      .ok (.done (.Err descriptor.RegistrationError.ConflictingPermission, keys)) := by
  have hltU : i < alloc.vec.Vec.len keys := by change i.val < keys.val.length; exact hlt
  have hidx := add_kv_index keys i hlt
  have hkeq := textEq_true_of_eq hkey
  have hrtne := textNe_false_of_eq hrt
  have hclne := accessClassNe_true_of_ne hcl
  unfold descriptor.register.add_key_value_loop.body
  simp only [hltU, ite_true, hidx, bind_ok, hkeq, hrtne, Bool.false_eq_true, ite_false,
    hclne]

private theorem add_kv_body_conflict_explicit (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern)
    (i : Std.Usize) (hlt : i.val < keys.val.length)
    (hkey : (keys.val[i.val]'hlt).permission.key = permission.key)
    (hrt : (keys.val[i.val]'hlt).permission.resource_type = permission.resource_type)
    (hcl : (keys.val[i.val]'hlt).permission.class = permission.class)
    (hex : (keys.val[i.val]'hlt).permission.explicit_only ≠ permission.explicit_only) :
    descriptor.register.add_key_value_loop.body keys permission patterns i =
      .ok (.done (.Err descriptor.RegistrationError.ConflictingPermission, keys)) := by
  have hltU : i < alloc.vec.Vec.len keys := by change i.val < keys.val.length; exact hlt
  have hidx := add_kv_index keys i hlt
  have hkeq := textEq_true_of_eq hkey
  have hrtne := textNe_false_of_eq hrt
  have hclne := accessClassNe_false_of_eq hcl
  have hbne : ((keys.val[i.val]'hlt).permission.explicit_only != permission.explicit_only) = true :=
    bool_bne_true_of_ne hex
  unfold descriptor.register.add_key_value_loop.body
  simp only [hltU, ite_true, hidx, bind_ok, hkeq, hrtne, hclne, Bool.false_eq_true, ite_false,
    hbne]

private theorem add_kv_body_merge_ok (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern)
    (i : Std.Usize) (hlt : i.val < keys.val.length)
    (hkey : (keys.val[i.val]'hlt).permission.key = permission.key)
    (hrt : (keys.val[i.val]'hlt).permission.resource_type = permission.resource_type)
    (hcl : (keys.val[i.val]'hlt).permission.class = permission.class)
    (hex : (keys.val[i.val]'hlt).permission.explicit_only = permission.explicit_only)
    (merged : alloc.vec.Vec domain.Pattern)
    (hmerge : descriptor.register.merge_patterns
      (keys.val[i.val]'hlt).patterns patterns = .ok (.Ok (), merged)) :
    descriptor.register.add_key_value_loop.body keys permission patterns i =
      .ok (.done (.Ok (),
        keys.set i { (keys.val[i.val]'hlt) with patterns := merged })) := by
  have hltU : i < alloc.vec.Vec.len keys := by change i.val < keys.val.length; exact hlt
  have hidx := add_kv_index keys i hlt
  have hidxmut := add_kv_index_mut keys i hlt
  have hkeq := textEq_true_of_eq hkey
  have hrtne := textNe_false_of_eq hrt
  have hclne := accessClassNe_false_of_eq hcl
  have hbne : ((keys.val[i.val]'hlt).permission.explicit_only != permission.explicit_only) = false :=
    bool_bne_false_of_eq hex
  unfold descriptor.register.add_key_value_loop.body
  simp only [hltU, ite_true, hidx, bind_ok, hkeq, hrtne, hclne, Bool.false_eq_true, ite_false,
    hbne, hidxmut, hmerge, core.result.Result.Insts.CoreOpsTry.branch]

private theorem add_kv_body_merge_err (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern)
    (i : Std.Usize) (hlt : i.val < keys.val.length)
    (hkey : (keys.val[i.val]'hlt).permission.key = permission.key)
    (hrt : (keys.val[i.val]'hlt).permission.resource_type = permission.resource_type)
    (hcl : (keys.val[i.val]'hlt).permission.class = permission.class)
    (hex : (keys.val[i.val]'hlt).permission.explicit_only = permission.explicit_only)
    (merged : alloc.vec.Vec domain.Pattern)
    (hmerge : descriptor.register.merge_patterns
      (keys.val[i.val]'hlt).patterns patterns =
        .ok (.Err descriptor.RegistrationError.ConflictingPatterns, merged)) :
    descriptor.register.add_key_value_loop.body keys permission patterns i =
      .ok (.done (.Err descriptor.RegistrationError.ConflictingPatterns,
        keys.set i { (keys.val[i.val]'hlt) with patterns := merged })) := by
  have hltU : i < alloc.vec.Vec.len keys := by change i.val < keys.val.length; exact hlt
  have hidx := add_kv_index keys i hlt
  have hidxmut := add_kv_index_mut keys i hlt
  have hkeq := textEq_true_of_eq hkey
  have hrtne := textNe_false_of_eq hrt
  have hclne := accessClassNe_false_of_eq hcl
  have hbne : ((keys.val[i.val]'hlt).permission.explicit_only != permission.explicit_only) = false :=
    bool_bne_false_of_eq hex
  unfold descriptor.register.add_key_value_loop.body
  simp only [hltU, ite_true, hidx, bind_ok, hkeq, hrtne, hclne, Bool.false_eq_true, ite_false,
    hbne, hidxmut, hmerge, core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private theorem add_kv_body_merge_fail (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern)
    (i : Std.Usize) (hlt : i.val < keys.val.length)
    (hkey : (keys.val[i.val]'hlt).permission.key = permission.key)
    (hrt : (keys.val[i.val]'hlt).permission.resource_type = permission.resource_type)
    (hcl : (keys.val[i.val]'hlt).permission.class = permission.class)
    (hex : (keys.val[i.val]'hlt).permission.explicit_only = permission.explicit_only)
    (hmerge : descriptor.register.merge_patterns
      (keys.val[i.val]'hlt).patterns patterns = .fail .maximumSizeExceeded) :
    descriptor.register.add_key_value_loop.body keys permission patterns i =
      .fail .maximumSizeExceeded := by
  have hltU : i < alloc.vec.Vec.len keys := by change i.val < keys.val.length; exact hlt
  have hidx := add_kv_index keys i hlt
  have hidxmut := add_kv_index_mut keys i hlt
  have hkeq := textEq_true_of_eq hkey
  have hrtne := textNe_false_of_eq hrt
  have hclne := accessClassNe_false_of_eq hcl
  have hbne : ((keys.val[i.val]'hlt).permission.explicit_only != permission.explicit_only) = false :=
    bool_bne_false_of_eq hex
  unfold descriptor.register.add_key_value_loop.body
  simp only [hltU, ite_true, hidx, bind_ok, hkeq, hrtne, hclne, Bool.false_eq_true, ite_false,
    hbne, hidxmut, hmerge]
  rfl

private theorem add_kv_body_push_ok (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern)
    (i : Std.Usize) (hlen : i.val = keys.val.length)
    (out : alloc.vec.Vec descriptor.Key)
    (hpush : alloc.vec.Vec.push keys
      { permission := permission, patterns := patterns } = .ok out) :
    descriptor.register.add_key_value_loop.body keys permission patterns i =
      .ok (.done (.Ok (), out)) := by
  have hnot : ¬ i < alloc.vec.Vec.len keys := by
    change ¬ i.val < keys.val.length; omega
  have hcl := permissionClone permission
  have htv := textSliceToVec patterns
  unfold descriptor.register.add_key_value_loop.body
  simp [hnot, bind_ok, hcl, htv, hpush]

private theorem add_kv_body_push_fail (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern)
    (i : Std.Usize) (hlen : i.val = keys.val.length)
    (hpush : alloc.vec.Vec.push keys
      { permission := permission, patterns := patterns } = .fail .maximumSizeExceeded) :
    descriptor.register.add_key_value_loop.body keys permission patterns i =
      .fail .maximumSizeExceeded := by
  have hnot : ¬ i < alloc.vec.Vec.len keys := by
    change ¬ i.val < keys.val.length; omega
  have hcl := permissionClone permission
  have htv := textSliceToVec patterns
  unfold descriptor.register.add_key_value_loop.body
  simp only [hnot, ite_false, bind_ok, hcl, htv, hpush]
  rfl


-- ---------------------------------------------------------------------------
-- `add_key_value` loop and exactness.

private theorem add_key_value_loop_run (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern) :
    ∀ (n : Nat) (i : Std.Usize), keys.val.length - i.val = n →
      i.val ≤ keys.val.length →
      (∀ j (_hj : j < i.val) (hlen : j < keys.val.length),
        (keys.val[j]'hlen).permission.key ≠ permission.key) →
      ∃ (steps : Nat) (r : KeyResult),
        steps ≤ keys.val.length - i.val + 1 ∧
        Runs (fun idx => descriptor.register.add_key_value_loop.body keys permission patterns idx)
          i steps r ∧ AddKeyValueRel keys permission patterns r := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hrem hi pre
    by_cases hlt : i.val < keys.val.length
    · have hstepCont : ∀ (hne : (keys.val[i.val]'hlt).permission.key ≠ permission.key),
          descriptor.register.add_key_value_loop.body keys permission patterns i =
            .ok (.cont ⟨i.val + 1, add_kv_next_val i hlt⟩) :=
        fun hne => add_kv_body_cont keys permission patterns i hlt hne
      by_cases hkey : (keys.val[i.val]'hlt).permission.key = permission.key
      · by_cases hrt : (keys.val[i.val]'hlt).permission.resource_type =
            permission.resource_type
        · by_cases hcl : (keys.val[i.val]'hlt).permission.class = permission.class
          · by_cases hex : (keys.val[i.val]'hlt).permission.explicit_only =
                permission.explicit_only
            · -- matching, compatible permission: merge patterns
              have hrelMerge : MergePatternsRel (keys.val[i.val]'hlt).patterns patterns.val
                  (descriptor.register.merge_patterns (keys.val[i.val]'hlt).patterns patterns) :=
                (merge_patterns_exact (keys.val[i.val]'hlt).patterns patterns _).mp rfl
              cases hm : descriptor.register.merge_patterns
                  (keys.val[i.val]'hlt).patterns patterns with
              | exhausted =>
                rw [hm] at hrelMerge
                exact False.elim (mergePatternsRel_exhausted_elim hrelMerge)
              | fail e =>
                rw [hm] at hrelMerge
                have he := mergePatternsRel_outerFail hrelMerge
                subst he
                have hstep := add_kv_body_merge_fail keys permission patterns i hlt hkey hrt hcl hex hm
                refine ⟨1, .fail .maximumSizeExceeded, by omega, Runs.fail hstep, ?_⟩
                exact .mergeFail i.val hlt pre hkey ⟨hrt, hcl, hex⟩ hrelMerge
              | ok payload =>
                cases payload with
                | mk ans merged =>
                  cases ans with
                  | Ok u =>
                    cases u
                    rw [hm] at hrelMerge
                    have hstep := add_kv_body_merge_ok keys permission patterns i hlt
                      hkey hrt hcl hex merged hm
                    refine ⟨1, .ok (.Ok (), keys.set i
                        { (keys.val[i.val]'hlt) with patterns := merged }),
                      by omega, Runs.done hstep, ?_⟩
                    exact .mergeOk i.val hlt merged _ pre hkey ⟨hrt, hcl, hex⟩
                      hrelMerge rfl
                  | Err e =>
                    rw [hm] at hrelMerge
                    have he := mergePatternsRel_err_eq hrelMerge
                    subst he
                    have hstep := add_kv_body_merge_err keys permission patterns i hlt
                      hkey hrt hcl hex merged hm
                    refine ⟨1, .ok (.Err descriptor.RegistrationError.ConflictingPatterns,
                        keys.set i { (keys.val[i.val]'hlt) with patterns := merged }),
                      by omega, Runs.done hstep, ?_⟩
                    exact .mergeErr i.val hlt merged _ pre hkey ⟨hrt, hcl, hex⟩
                      hrelMerge rfl
            · -- explicit_only disagreement
              have hstep := add_kv_body_conflict_explicit keys permission patterns i hlt
                hkey hrt hcl hex
              refine ⟨1, .ok (.Err descriptor.RegistrationError.ConflictingPermission, keys),
                by omega, Runs.done hstep, ?_⟩
              exact .conflict i.val hlt pre hkey (fun h => hex h.2.2)
          · -- class disagreement
            have hstep := add_kv_body_conflict_class keys permission patterns i hlt
              hkey hrt hcl
            refine ⟨1, .ok (.Err descriptor.RegistrationError.ConflictingPermission, keys),
              by omega, Runs.done hstep, ?_⟩
            exact .conflict i.val hlt pre hkey (fun h => hcl h.2.1)
        · -- resource type disagreement
          have hstep := add_kv_body_conflict_res keys permission patterns i hlt hkey hrt
          refine ⟨1, .ok (.Err descriptor.RegistrationError.ConflictingPermission, keys),
            by omega, Runs.done hstep, ?_⟩
          exact .conflict i.val hlt pre hkey (fun h => hrt h.1)
      · -- key text differs: continue
        let next : Std.Usize := ⟨i.val + 1, add_kv_next_val i hlt⟩
        have hnextVal : next.val = i.val + 1 := rfl
        have hnextLe : next.val ≤ keys.val.length := by omega
        have hremNext : keys.val.length - next.val = n - 1 := by omega
        have prefixNext : ∀ j (_hj : j < next.val) (hlen : j < keys.val.length),
            (keys.val[j]'hlen).permission.key ≠ permission.key := by
          intro j hj hlen heq
          by_cases hji : j = i.val
          · subst hji
            exact hkey heq
          · exact pre j (by omega) hlen heq
        obtain ⟨steps, r, bound, run, rel⟩ :=
          ih (n - 1) (by omega) next hremNext hnextLe prefixNext
        have hstep : descriptor.register.add_key_value_loop.body keys permission patterns i =
            .ok (.cont next) := hstepCont hkey
        refine ⟨steps + 1, r, ?_, Runs.cont hstep run, rel⟩
        omega
    · -- exhausted key list: append or fail
      have hlen : i.val = keys.val.length := by omega
      have noMatch : ∀ j (hj : j < keys.val.length),
          (keys.val[j]'hj).permission.key ≠ permission.key := by
        intro j hj heq
        exact pre j (by omega) hj heq
      cases hpush : alloc.vec.Vec.push keys
          { permission := permission, patterns := patterns } with
      | ok out =>
        have hstep := add_kv_body_push_ok keys permission patterns i hlen out hpush
        have hv := alloc.vec.Vec.push_eq_ok_iff.mp hpush
        refine ⟨1, .ok (.Ok (), out), by omega, Runs.done hstep, ?_⟩
        exact .pushOk out noMatch hv
      | fail e =>
        have hf := alloc.vec.Vec.push_eq_fail_iff.mp hpush
        cases hf.2
        have hfull : keys.val.length + 1 = UScalarTy.Usize.size := by
          have hb := keys.bound
          omega
        have hpush' : alloc.vec.Vec.push keys
            { permission := permission, patterns := patterns } =
              .fail .maximumSizeExceeded := hpush
        have hstep := add_kv_body_push_fail keys permission patterns i hlen hpush'
        refine ⟨1, .fail .maximumSizeExceeded, by omega, Runs.fail hstep, ?_⟩
        exact .pushFail noMatch hfull
      | exhausted =>
        exact False.elim (alloc.vec.Vec.push_ne_exhausted keys _ hpush)

theorem add_key_value_exact (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern) :
    ∃ r, descriptor.register.add_key_value keys permission patterns = r ∧
      AddKeyValueRel keys permission patterns r := by
  obtain ⟨steps, r, bound, run, rel⟩ :=
    add_key_value_loop_run keys permission patterns keys.val.length zeroU
      (by simp) (Nat.zero_le _) (by
        intro j hj hlen
        change j < 0 at hj
        omega)
  have hsteps : steps ≤ LoopBound.steps zeroU := by
    change steps ≤ UScalarTy.Usize.size - 0
    have hb := keys.bound
    omega
  have hiter := run.iterate_eq hsteps
  have heq : descriptor.register.add_key_value keys permission patterns =
      descriptor.register.add_key_value_loop keys permission patterns zeroU := by
    unfold descriptor.register.add_key_value
    rfl
  refine ⟨r, ?_, ?_⟩
  · rw [heq]
    unfold descriptor.register.add_key_value_loop
    exact hiter
  · exact rel

theorem add_key_value_exact_iff (keys : alloc.vec.Vec descriptor.Key)
    (permission : descriptor.Permission) (patterns : alloc.vec.Vec domain.Pattern)
    (r : KeyResult) :
    descriptor.register.add_key_value keys permission patterns = r ↔
      AddKeyValueRel keys permission patterns r := by
  obtain ⟨r0, hr0, hrel0⟩ := add_key_value_exact keys permission patterns
  constructor
  · intro hr
    have : r = r0 := hr.symm.trans hr0
    subst this
    exact hrel0
  · intro hr
    exact hr0.trans (addKeyValueRel_unique hrel0 hr)


-- ---------------------------------------------------------------------------
-- Parent patterns: `Pattern.parent` and `parent_patterns`.

def ParentOf (p q : domain.Pattern) : Prop :=
  q.atoms.val = p.atoms.val.dropLast.dropLast

private theorem parentOf_unique {p q1 q2 : domain.Pattern}
    (h1 : ParentOf p q1) (h2 : ParentOf p q2) : q1 = q2 := by
  have hv : q1.atoms.val = q2.atoms.val := h1.trans h2.symm
  have ha : q1.atoms = q2.atoms := Slice.val_inj hv
  cases q1; cases q2; simp only at ha; subst ha; rfl

private theorem parentOf_take {p q : domain.Pattern} (h : ParentOf p q) :
    q.atoms.val = p.atoms.val.take (p.atoms.val.length - 2) := by
  rw [h, List.dropLast_eq_take, List.dropLast_eq_take, List.take_take, List.length_take]
  have : min (min (p.atoms.val.length - 1) p.atoms.val.length - 1)
      (p.atoms.val.length - 1) = p.atoms.val.length - 2 := by omega
  rw [this]

private theorem pattern_parent_exact (p : domain.Pattern) :
    ∃ q, descriptor.geometry.Pattern.parent p = .ok q ∧ ParentOf p q := by
  have hbound : p.atoms.val.dropLast.dropLast.length < UScalarTy.Usize.size := by
    have h := p.atoms.bound
    rw [List.length_dropLast, List.length_dropLast]
    omega
  let q : domain.Pattern := ⟨⟨p.atoms.val.dropLast.dropLast, hbound⟩⟩
  refine ⟨q, ?_, rfl⟩
  unfold descriptor.geometry.Pattern.parent
  have hclone : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atomClone a)
  simp only [hclone, bind_ok]
  unfold alloc.vec.Vec.pop
  simp only [bind_ok]
  repeat (split <;> try simp [q])

private theorem parent_dup_loop_spec (parent : domain.Pattern) (xs : List domain.Pattern) :
    ∃ b, descriptor.register.parent_patterns_loop0_loop0 ⟨xs⟩ parent = .ok b ∧
      (b = true ↔ ∃ q ∈ xs, AuthzProof.Hierarchy.Overlaps q parent) := by
  induction xs with
  | nil =>
    have hbody : descriptor.register.parent_patterns_loop0_loop0.body parent ⟨[]⟩ =
        .ok (.done false) := by
      unfold descriptor.register.parent_patterns_loop0_loop0.body
      simp [IteratorSliceIter.next_nil]
    have hloop : descriptor.register.parent_patterns_loop0_loop0 ⟨[]⟩ parent = .ok false := by
      unfold descriptor.register.parent_patterns_loop0_loop0
      exact iter_loop_nil_done
        (fun it => descriptor.register.parent_patterns_loop0_loop0.body parent it)
        false hbody
    exact ⟨false, hloop, by simp⟩
  | cons q qs ih =>
    obtain ⟨ob, hob, hobs⟩ := AuthzProof.Hierarchy.pattern_overlaps q parent
    cases ob with
    | true =>
      have hov := hobs.mp rfl
      have hbody : descriptor.register.parent_patterns_loop0_loop0.body parent ⟨q :: qs⟩ =
          .ok (.done true) := by
        simp [descriptor.register.parent_patterns_loop0_loop0.body,
          IteratorSliceIter.next_cons, hob]
      have hloop : descriptor.register.parent_patterns_loop0_loop0 ⟨q :: qs⟩ parent =
          .ok true := by
        unfold descriptor.register.parent_patterns_loop0_loop0
        exact iter_loop_cons_done
          (fun it => descriptor.register.parent_patterns_loop0_loop0.body parent it)
          q qs true hbody
      refine ⟨true, hloop, ?_⟩
      simp only [true_iff]
      exact ⟨q, List.mem_cons_self, hov⟩
    | false =>
      have hovN : ¬ AuthzProof.Hierarchy.Overlaps q parent := by
        intro h
        have hfalse := hobs.mpr h
        exact Bool.noConfusion hfalse
      have hbody : descriptor.register.parent_patterns_loop0_loop0.body parent ⟨q :: qs⟩ =
          .ok (.cont ⟨qs⟩) := by
        simp [descriptor.register.parent_patterns_loop0_loop0.body,
          IteratorSliceIter.next_cons, hob]
      have hloop : descriptor.register.parent_patterns_loop0_loop0 ⟨q :: qs⟩ parent =
          descriptor.register.parent_patterns_loop0_loop0 ⟨qs⟩ parent := by
        unfold descriptor.register.parent_patterns_loop0_loop0
        exact iter_loop_cons_cont
          (fun it => descriptor.register.parent_patterns_loop0_loop0.body parent it)
          q qs hbody
      obtain ⟨b, hb, hspec⟩ := ih
      refine ⟨b, by rw [hloop]; exact hb, ?_⟩
      rw [hspec]
      constructor
      · intro h; obtain ⟨x, hx, hov⟩ := h
        exact ⟨x, List.mem_cons_of_mem q hx, hov⟩
      · intro h
        obtain ⟨x, hx, hov⟩ := h
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact (hovN hov).elim
        · exact ⟨x, hmem, hov⟩

inductive ParentFold : List domain.Pattern → List domain.Pattern → List domain.Pattern → Prop
  | nil (out) : ParentFold [] out out
  | skip {p rest out final} (parent : domain.Pattern) :
      ParentOf p parent →
      (∃ q ∈ out, AuthzProof.Hierarchy.Overlaps q parent) →
      ParentFold rest out final →
      ParentFold (p :: rest) out final
  | push {p rest out final} (parent : domain.Pattern) :
      ParentOf p parent →
      (∀ q ∈ out, ¬ AuthzProof.Hierarchy.Overlaps q parent) →
      out.length + 1 < UScalarTy.Usize.size →
      ParentFold rest (out ++ [parent]) final →
      ParentFold (p :: rest) out final

inductive ParentFail : List domain.Pattern → List domain.Pattern → Prop
  | skip {p rest out} (parent : domain.Pattern) :
      ParentOf p parent →
      (∃ q ∈ out, AuthzProof.Hierarchy.Overlaps q parent) →
      ParentFail rest out →
      ParentFail (p :: rest) out
  | pushThenFail {p rest out} (parent : domain.Pattern) :
      ParentOf p parent →
      (∀ q ∈ out, ¬ AuthzProof.Hierarchy.Overlaps q parent) →
      out.length + 1 < UScalarTy.Usize.size →
      ParentFail rest (out ++ [parent]) →
      ParentFail (p :: rest) out
  | pushFull {p rest out} (parent : domain.Pattern) :
      ParentOf p parent →
      (∀ q ∈ out, ¬ AuthzProof.Hierarchy.Overlaps q parent) →
      out.length + 1 = UScalarTy.Usize.size →
      ParentFail (p :: rest) out

private theorem parentFold_unique {input out f1 f2}
    (h1 : ParentFold input out f1) (h2 : ParentFold input out f2) : f1 = f2 := by
  induction input generalizing out with
  | nil =>
    cases h1; cases h2; rfl
  | cons p rest ih =>
    cases h1 with
    | skip parent1 hp1 hdup1 hrest1 =>
      cases h2 with
      | skip parent2 hp2 hdup2 hrest2 => exact ih hrest1 hrest2
      | push parent2 hp2 hno2 _ _ =>
        have peq : parent1 = parent2 := parentOf_unique hp1 hp2
        cases peq
        obtain ⟨q, hq, hov⟩ := hdup1
        exact (hno2 q hq hov).elim
    | push parent1 hp1 hno1 hfit1 hrest1 =>
      cases h2 with
      | skip parent2 hp2 hdup2 _ =>
        have peq : parent1 = parent2 := parentOf_unique hp1 hp2
        cases peq
        obtain ⟨q, hq, hov⟩ := hdup2
        exact (hno1 q hq hov).elim
      | push parent2 hp2 hno2 hfit2 hrest2 =>
        have hpq : parent1 = parent2 := parentOf_unique hp1 hp2
        cases hpq
        exact ih hrest1 hrest2

private theorem parentFold_fail_disjoint {input out final}
    (hf : ParentFold input out final) (hfail : ParentFail input out) : False := by
  induction input generalizing out with
  | nil => cases hf; cases hfail
  | cons p rest ih =>
    cases hf with
    | skip parent1 hp1 hdup1 hrest1 =>
      cases hfail with
      | skip parent2 hp2 hdup2 hrest2 =>
        have peq : parent1 = parent2 := parentOf_unique hp1 hp2
        cases peq
        exact ih hrest1 hrest2
      | pushThenFail parent2 hp2 hno2 hfit2 hrest2 =>
        have peq : parent1 = parent2 := parentOf_unique hp1 hp2
        cases peq
        obtain ⟨q, hq, hov⟩ := hdup1
        exact (hno2 q hq hov).elim
      | pushFull parent2 hp2 hno2 hfull2 =>
        have peq : parent1 = parent2 := parentOf_unique hp1 hp2
        cases peq
        obtain ⟨q, hq, hov⟩ := hdup1
        exact (hno2 q hq hov).elim
    | push parent1 hp1 hno1 hfit1 hrest1 =>
      cases hfail with
      | skip parent2 hp2 hdup2 hrest2 =>
        have peq : parent1 = parent2 := parentOf_unique hp1 hp2
        cases peq
        obtain ⟨q, hq, hov⟩ := hdup2
        exact (hno1 q hq hov).elim
      | pushThenFail parent2 hp2 hno2 hfit2 hrest2 =>
        have peq : parent1 = parent2 := parentOf_unique hp1 hp2
        cases peq
        exact ih hrest1 hrest2
      | pushFull parent2 hp2 hno2 hfull2 =>
        have peq : parent1 = parent2 := parentOf_unique hp1 hp2
        cases peq
        omega

inductive ParentPatternsMeaning (patterns : alloc.vec.Vec domain.Pattern) :
    Result (alloc.vec.Vec domain.Pattern) → Prop
  | ok (out : alloc.vec.Vec domain.Pattern) :
      ParentFold patterns.val [] out.val →
      ParentPatternsMeaning patterns (.ok out)
  | fail :
      ParentFail patterns.val [] →
      ParentPatternsMeaning patterns (.fail .maximumSizeExceeded)

private theorem parentPatternsMeaning_unique {patterns r1 r2}
    (h1 : ParentPatternsMeaning patterns r1) (h2 : ParentPatternsMeaning patterns r2) :
    r1 = r2 := by
  cases h1 with
  | ok o1 hf1 =>
    cases h2 with
    | ok o2 hf2 =>
      have hf := parentFold_unique hf1 hf2
      rw [Slice.val_inj hf]
    | fail hff =>
      exact False.elim (parentFold_fail_disjoint hf1 hff)
  | fail hf1 =>
    cases h2 with
    | ok o2 hf2 =>
      exact False.elim (parentFold_fail_disjoint hf2 hf1)
    | fail hf2 => rfl

private theorem parent_patterns_loop_run (xs : List domain.Pattern)
    (out : alloc.vec.Vec domain.Pattern) :
    ∃ (steps : Nat) (r : Result (alloc.vec.Vec domain.Pattern)),
      steps ≤ xs.length + 1 ∧
      Runs (fun (iter1, out1) => descriptor.register.parent_patterns_loop0.body iter1 out1)
        (⟨xs⟩, out) steps r ∧
      (match r with
       | .ok final => ParentFold xs out.val final.val
       | .fail e => e = .maximumSizeExceeded ∧ ParentFail xs out.val
       | .exhausted => False) := by
  induction xs generalizing out with
  | nil =>
    have hbody : descriptor.register.parent_patterns_loop0.body ⟨[]⟩ out =
        .ok (.done out) := by
      unfold descriptor.register.parent_patterns_loop0.body
      simp [IteratorSliceIter.next_nil]
    refine ⟨1, .ok out, by simp, Runs.done hbody, ?_⟩
    simp [ParentFold.nil]
  | cons p rest ih =>
    obtain ⟨parent, hparent, hpParent⟩ := pattern_parent_exact p
    obtain ⟨b, hb, hbspec⟩ := parent_dup_loop_spec parent out.val
    cases b with
    | true =>
      have hdup : ∃ q ∈ out.val, AuthzProof.Hierarchy.Overlaps q parent := hbspec.mp rfl
      have hbody : descriptor.register.parent_patterns_loop0.body ⟨p :: rest⟩ out =
          .ok (.cont (⟨rest⟩, out)) := by
        simp [descriptor.register.parent_patterns_loop0.body, IteratorSliceIter.next_cons,
          hparent, hb, core.slice.Slice.iter, alloc.vec.Vec.deref]
      obtain ⟨steps, r, bound, run, rel⟩ := ih out
      refine ⟨steps + 1, r, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · exact Runs.cont hbody run
      · cases r with
        | ok final => exact ParentFold.skip parent hpParent hdup rel
        | fail e => exact ⟨rel.1, ParentFail.skip parent hpParent hdup rel.2⟩
        | exhausted => exact rel
    | false =>
      have hno : ∀ q ∈ out.val, ¬ AuthzProof.Hierarchy.Overlaps q parent := by
        intro q hq hov
        have hfalse : false = true := hbspec.mpr ⟨q, hq, hov⟩
        cases hfalse
      -- Actually derive contradiction from b=false and hbspec
      cases hpush : alloc.vec.Vec.push out parent with
      | ok out1 =>
        have hv := alloc.vec.Vec.push_eq_ok_iff.mp hpush
        have hfit : out.val.length + 1 < UScalarTy.Usize.size := by
          have hb := out1.bound
          rw [hv] at hb
          simpa using hb
        have hbody : descriptor.register.parent_patterns_loop0.body ⟨p :: rest⟩ out =
            .ok (.cont (⟨rest⟩, out1)) := by
          simp [descriptor.register.parent_patterns_loop0.body, IteratorSliceIter.next_cons,
            hparent, hb, hpush, core.slice.Slice.iter, alloc.vec.Vec.deref]
        obtain ⟨steps, r, bound, run, rel⟩ := ih out1
        refine ⟨steps + 1, r, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · exact Runs.cont hbody run
        · cases r with
          | ok final =>
            have hrel : ParentFold rest out1.val final.val := rel
            rw [hv] at hrel
            exact ParentFold.push parent hpParent hno hfit hrel
          | fail e =>
            have hrel := rel
            rw [hv] at hrel
            exact ⟨hrel.1, ParentFail.pushThenFail parent hpParent hno hfit hrel.2⟩
          | exhausted => exact rel
      | fail e =>
        have hf := alloc.vec.Vec.push_eq_fail_iff.mp hpush
        cases hf.2
        have hpush' : alloc.vec.Vec.push out parent = .fail .maximumSizeExceeded := hpush
        have hbody : descriptor.register.parent_patterns_loop0.body ⟨p :: rest⟩ out =
            .fail .maximumSizeExceeded := by
          simp [descriptor.register.parent_patterns_loop0.body, IteratorSliceIter.next_cons,
            hparent, hb, hpush', core.slice.Slice.iter, alloc.vec.Vec.deref]
        refine ⟨1, .fail .maximumSizeExceeded, by omega, Runs.fail hbody, ?_⟩
        refine ⟨rfl, ParentFail.pushFull parent hpParent hno ?_⟩
        have hb2 := out.bound
        omega
      | exhausted =>
        exact False.elim (alloc.vec.Vec.push_ne_exhausted out parent hpush)

private theorem parent_patterns_meaning (patterns : alloc.vec.Vec domain.Pattern) :
    ∃ r, descriptor.register.parent_patterns patterns = r ∧
      ParentPatternsMeaning patterns r := by
  obtain ⟨steps, r, bound, run, rel⟩ :=
    parent_patterns_loop_run patterns.val (alloc.vec.Vec.new domain.Pattern)
  have hsteps : steps ≤ LoopBound.steps
      ((⟨patterns.val⟩ : Iter domain.Pattern), alloc.vec.Vec.new domain.Pattern) := by
    change steps ≤ patterns.val.length + 1
    exact bound
  have hiter := run.iterate_eq hsteps
  have hloop : descriptor.register.parent_patterns_loop0 ⟨patterns.val⟩
      (alloc.vec.Vec.new domain.Pattern) = r := hiter
  have hwhole : descriptor.register.parent_patterns patterns = r := by
    unfold descriptor.register.parent_patterns
    simp only [alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok, bind_ok]
    exact hloop
  refine ⟨r, hwhole, ?_⟩
  cases r with
  | ok final =>
    refine .ok final ?_
    have hrel := rel
    simpa [alloc.vec.Vec.new] using hrel
  | fail e =>
    have hrel := rel
    rcases hrel with ⟨he, hf⟩
    cases he
    exact .fail hf
  | exhausted =>
    exact False.elim rel

theorem parent_patterns_exact (patterns : alloc.vec.Vec domain.Pattern)
    (r : Result (alloc.vec.Vec domain.Pattern)) :
    descriptor.register.parent_patterns patterns = r ↔
      ParentPatternsMeaning patterns r := by
  obtain ⟨r0, hr0, hrel0⟩ := parent_patterns_meaning patterns
  constructor
  · intro h
    have : r = r0 := h.symm.trans hr0
    subst this
    exact hrel0
  · intro h
    exact hr0.trans (parentPatternsMeaning_unique hrel0 h)


end AuthzProof.CatalogRegisterMethodsKeys
