module
public import AuthzProof.CatalogRegisterPhases
public import AuthzProof.Pattern

/-! # Resource, pattern and method/key construction phase laws

Independent relational specifications and exactness proofs for the generated
descriptor registration phases that construct resources, methods and keys.
Statements concern the unedited translated definitions in `Generated.lean`.
Capacity premises are explicit wherever the bounded model can fail an
allocation or an out-of-range increment. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.CatalogRegisterMethods

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

private abbrev u8 (n : Nat) (h : n < UScalarTy.U8.size := by decide) : Std.U8 := ⟨n, h⟩

private def clsEq : descriptor.AccessClass → descriptor.AccessClass → Bool
  | .Read, .Read => true
  | .Create, .Create => true
  | .Update, .Update => true
  | .Delete, .Delete => true
  | .Admin, .Admin => true
  | .Execute, .Execute => true
  | _, _ => false

private theorem access_class_eq_clsEq (a b : descriptor.AccessClass) :
    descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq a b =
      .ok (clsEq a b) := by
  cases a <;> cases b <;> rfl

private theorem clsEq_true_iff (a b : descriptor.AccessClass) :
    clsEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [clsEq]

private theorem clsEq_false_iff (a b : descriptor.AccessClass) :
    clsEq a b = false ↔ a ≠ b := by
  cases a <;> cases b <;> simp [clsEq]

-- ---------------------------------------------------------------------------
-- Item filters.

def FilterDeclared (keys : Slice descriptor.Key) (filter : descriptor.Permission) : Prop :=
  ∃ key ∈ keys.val,
    key.permission.resource_type = filter.resource_type ∧
    key.permission.operation = filter.operation ∧
    key.permission.class = descriptor.AccessClass.Read

private theorem filter_declared_loop_spec (keys : Slice descriptor.Key)
    (filter : descriptor.Permission) :
    ∀ (n : Nat) (k : Std.Usize), keys.val.length - k.val = n →
      k.val ≤ keys.val.length →
      ∃ steps out, steps ≤ keys.val.length - k.val + 1 ∧
        Runs (fun j => descriptor.register.filter_declared_loop.body keys filter j)
          k steps (.ok out) ∧
        (out = true ↔ ∃ j, k.val ≤ j ∧ j < keys.val.length ∧
          ∃ (hj : j < keys.val.length),
            let key := keys.val[j]'hj
            key.permission.resource_type = filter.resource_type ∧
            key.permission.operation = filter.operation ∧
            key.permission.class = descriptor.AccessClass.Read) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hrem hk
    by_cases hlt : k.val < keys.val.length
    · have hltU : k < Slice.len keys := by change k.val < keys.val.length; exact hlt
      have hidx : Slice.index_usize keys k = .ok (keys.val[k.val]'hlt) :=
        Slice.index_usize_of_lt keys k hlt
      let key := keys.val[k.val]'hlt
      have hnextBound : k.val + (⟨1, by decide⟩ : Std.Usize).val < UScalarTy.Usize.size := by
        change k.val + 1 < UScalarTy.Usize.size
        have := keys.bound; omega
      let next : Std.Usize := ⟨k.val + 1, hnextBound⟩
      have hnextVal : next.val = k.val + 1 := rfl
      have hinc : k + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := by
        simpa [next] using UScalar.add_of_lt k (⟨1, by decide⟩ : Std.Usize) hnextBound
      have hnextLe : next.val ≤ keys.val.length := by omega
      have hremNext : keys.val.length - next.val = n - 1 := by omega
      have hrtEq : name.Text.Insts.CoreCmpPartialEqText.eq
          (keys.val[k.val]'hlt).permission.resource_type
          filter.resource_type = .ok (decide ((keys.val[k.val]'hlt).permission.resource_type = filter.resource_type)) :=
        AuthzProof.textEquality _ _
      have hopEq : name.Text.Insts.CoreCmpPartialEqText.eq
          (keys.val[k.val]'hlt).permission.operation
          filter.operation = .ok (decide ((keys.val[k.val]'hlt).permission.operation = filter.operation)) :=
        AuthzProof.textEquality _ _
      have hclEq := access_class_eq_clsEq
        (keys.val[k.val]'hlt).permission.class descriptor.AccessClass.Read
      have hbodyEval : descriptor.register.filter_declared_loop.body keys filter k =
          (if decide ((keys.val[k.val]'hlt).permission.resource_type = filter.resource_type) then
            if decide ((keys.val[k.val]'hlt).permission.operation = filter.operation) then
              if clsEq (keys.val[k.val]'hlt).permission.class descriptor.AccessClass.Read then
                Result.ok (.done true)
              else Result.ok (.cont next)
            else Result.ok (.cont next)
           else Result.ok (.cont next)) := by
        unfold descriptor.register.filter_declared_loop.body
        simp only [hltU, ite_true, hidx, bind_ok, hrtEq, hopEq, hclEq, hinc]
      by_cases hrt : key.permission.resource_type = filter.resource_type
      · have hrtT : decide (key.permission.resource_type = filter.resource_type) = true :=
          decide_eq_true hrt
        by_cases hop : key.permission.operation = filter.operation
        · have hopT : decide (key.permission.operation = filter.operation) = true :=
            decide_eq_true hop
          by_cases hcl : key.permission.class = descriptor.AccessClass.Read
          · have hclT : clsEq key.permission.class descriptor.AccessClass.Read = true :=
              (clsEq_true_iff _ _).mpr hcl
            have hstep : descriptor.register.filter_declared_loop.body keys filter k =
                .ok (.done true) := by
              rw [hbodyEval, hrtT, hopT, hclT]; rfl
            refine ⟨1, true, by omega, Runs.done hstep, ?_⟩
            constructor
            · intro _; exact ⟨k.val, Nat.le_refl _, hlt, hlt, hrt, hop, hcl⟩
            · intro _; rfl
          · have hclF : clsEq key.permission.class descriptor.AccessClass.Read = false :=
              (clsEq_false_iff _ _).mpr hcl
            have hstep : descriptor.register.filter_declared_loop.body keys filter k =
                .ok (.cont next) := by
              rw [hbodyEval, hrtT, hopT, hclF]; rfl
            obtain ⟨steps, out, bound, run, spec⟩ :=
              ih (n - 1) (by omega) next hremNext hnextLe
            refine ⟨steps + 1, out, by omega, Runs.cont hstep run, ?_⟩
            rw [spec]
            constructor
            · rintro ⟨j, hle, hjl, hj, hR⟩
              exact ⟨j, by omega, hjl, hj, hR⟩
            · rintro ⟨j, hle, hjl, hj, hR⟩
              have hne : j ≠ k.val := by
                intro hjk; subst hjk
                exact hcl hR.2.2
              exact ⟨j, by omega, hjl, hj, hR⟩
        · have hopF : decide (key.permission.operation = filter.operation) = false :=
            decide_eq_false hop
          have hstep : descriptor.register.filter_declared_loop.body keys filter k =
              .ok (.cont next) := by
            rw [hbodyEval, hrtT, hopF]; rfl
          obtain ⟨steps, out, bound, run, spec⟩ :=
            ih (n - 1) (by omega) next hremNext hnextLe
          refine ⟨steps + 1, out, by omega, Runs.cont hstep run, ?_⟩
          rw [spec]
          constructor
          · rintro ⟨j, hle, hjl, hj, hR⟩
            exact ⟨j, by omega, hjl, hj, hR⟩
          · rintro ⟨j, hle, hjl, hj, hR⟩
            have hne : j ≠ k.val := by
              intro hjk; subst hjk
              exact hop hR.2.1
            exact ⟨j, by omega, hjl, hj, hR⟩
      · have hrtF : decide (key.permission.resource_type = filter.resource_type) = false :=
          decide_eq_false hrt
        have hstep : descriptor.register.filter_declared_loop.body keys filter k =
            .ok (.cont next) := by
          rw [hbodyEval, hrtF]; rfl
        obtain ⟨steps, out, bound, run, spec⟩ :=
          ih (n - 1) (by omega) next hremNext hnextLe
        refine ⟨steps + 1, out, by omega, Runs.cont hstep run, ?_⟩
        rw [spec]
        constructor
        · rintro ⟨j, hle, hjl, hj, hR⟩
          exact ⟨j, by omega, hjl, hj, hR⟩
        · rintro ⟨j, hle, hjl, hj, hR⟩
          have hne : j ≠ k.val := by
            intro hjk; subst hjk
            exact hrt hR.1
          exact ⟨j, by omega, hjl, hj, hR⟩
    · have hdone : descriptor.register.filter_declared_loop.body keys filter k =
          .ok (.done false) := by
        unfold descriptor.register.filter_declared_loop.body
        have hnot : ¬ k < Slice.len keys := by change ¬ k.val < keys.val.length; omega
        simp [hnot]
      refine ⟨1, false, by omega, Runs.done hdone, ?_⟩
      constructor
      · intro h; cases h
      · rintro ⟨j, hle, hjl, _⟩; omega

theorem filter_declared_exact (keys : Slice descriptor.Key) (filter : descriptor.Permission) :
    ∃ b, descriptor.register.filter_declared keys filter = .ok b ∧
      (b = true ↔ FilterDeclared keys filter) := by
  obtain ⟨steps, out, bound, run, spec⟩ :=
    filter_declared_loop_spec keys filter keys.val.length ⟨0, by decide⟩
      (by simp) (Nat.zero_le _)
  refine ⟨out, ?_, ?_⟩
  · unfold descriptor.register.filter_declared
    unfold descriptor.register.filter_declared_loop
    have hb : steps ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      change steps ≤ UScalarTy.Usize.size - 0
      have hlen := keys.bound
      omega
    exact run.iterate_eq hb
  · rw [spec]
    constructor
    · rintro ⟨j, _, hjl, hj, hrt, hop, hcl⟩
      exact ⟨keys.val[j]'hj, List.mem_iff_getElem.mpr ⟨j, hj, rfl⟩, hrt, hop, hcl⟩
    · rintro ⟨key, hmem, hrt, hop, hcl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨j, Nat.zero_le _, hj, hj, hrt, hop, hcl⟩

def ValidateItemFiltersMeaning (methods : Slice descriptor.Method)
    (keys : Slice descriptor.Key) : Answer Unit → Prop
  | .Ok () => ∀ method ∈ methods.val, ∀ filter,
      method.item_filter = some filter → FilterDeclared keys filter
  | .Err error => error = descriptor.RegistrationError.InvalidReference ∧
      ∃ before method after, methods.val = before ++ method :: after ∧
        (∀ m ∈ before, ∀ filter,
          m.item_filter = some filter → FilterDeclared keys filter) ∧
        ∃ filter, method.item_filter = some filter ∧
          ¬ FilterDeclared keys filter

private theorem validate_item_filters_loop_spec (methods : Slice descriptor.Method)
    (keys : Slice descriptor.Key) :
    ∀ (n : Nat) (k : Std.Usize), methods.val.length - k.val = n →
      k.val ≤ methods.val.length →
      ∃ steps out, steps ≤ methods.val.length - k.val + 1 ∧
        Runs (fun idx => descriptor.register.validate_item_filters_loop.body methods keys idx)
          k steps (.ok out) ∧
        (match out with
         | .Ok () => ∀ j, k.val ≤ j → j < methods.val.length →
             ∀ (hj : j < methods.val.length) filter,
               (methods.val[j]'hj).item_filter = some filter →
                 FilterDeclared keys filter
         | .Err error => error = descriptor.RegistrationError.InvalidReference ∧
             ∃ j, k.val ≤ j ∧ j < methods.val.length ∧
               (∀ l, k.val ≤ l → l < j →
                 ∀ (hl : l < methods.val.length) filter,
                   (methods.val[l]'hl).item_filter = some filter →
                     FilterDeclared keys filter) ∧
               ∃ (hj : j < methods.val.length), ∃ filter,
                 (methods.val[j]'hj).item_filter = some filter ∧
                   ¬ FilterDeclared keys filter) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hrem hk
    by_cases hlt : k.val < methods.val.length
    · have hltU : k < Slice.len methods := by change k.val < methods.val.length; exact hlt
      have hidx : Slice.index_usize methods k = .ok (methods.val[k.val]'hlt) :=
        Slice.index_usize_of_lt methods k hlt
      have hnextBound : k.val + (⟨1, by decide⟩ : Std.Usize).val < UScalarTy.Usize.size := by
        change k.val + 1 < UScalarTy.Usize.size
        have := methods.bound; omega
      let next : Std.Usize := ⟨k.val + 1, hnextBound⟩
      have hnextVal : next.val = k.val + 1 := rfl
      have hinc : k + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := by
        simpa [next] using UScalar.add_of_lt k (⟨1, by decide⟩ : Std.Usize) hnextBound
      have hnextLe : next.val ≤ methods.val.length := by rw [hnextVal]; omega
      have hremNext : methods.val.length - next.val = n - 1 := by rw [hnextVal]; omega
      cases hfilter : (methods.val[k.val]'hlt).item_filter with
      | none =>
          have hstep : descriptor.register.validate_item_filters_loop.body methods keys k =
              .ok (.cont next) := by
            unfold descriptor.register.validate_item_filters_loop.body
            simp only [hltU, ite_true, hidx, bind_ok, hfilter, hinc]
          obtain ⟨steps, out, bound, run, spec⟩ :=
            ih (n - 1) (by omega) next hremNext hnextLe
          refine ⟨steps + 1, out, by omega, Runs.cont hstep run, ?_⟩
          cases out with
          | Ok u =>
              cases u with
              | unit =>
                  intro j hjk hjl hj filter hf
                  have hne : j ≠ k.val := by
                    intro hjk'; subst hjk'
                    simp [hfilter] at hf
                  exact spec j (by omega) hjl hj filter hf
          | Err err =>
              obtain ⟨herr, j, hjk, hjl, hbefore, hj, filter, hf, hnot⟩ := spec
              refine ⟨herr, j, by omega, hjl, ?_, hj, filter, hf, hnot⟩
              intro l hkl hlj hl filt hfl
              have hne : l ≠ k.val := by
                intro hlk; subst hlk
                simp [hfilter] at hfl
              exact hbefore l (by omega) hlj hl filt hfl
      | some filter =>
          obtain ⟨b, hdeclEq, hdeclSpec⟩ := filter_declared_exact keys filter
          cases b with
          | true =>
              have hdecl : FilterDeclared keys filter := hdeclSpec.mp rfl
              have hstep : descriptor.register.validate_item_filters_loop.body methods keys k =
                  .ok (.cont next) := by
                unfold descriptor.register.validate_item_filters_loop.body
                simp only [hltU, ite_true, hidx, bind_ok, hfilter, hdeclEq, bind_ok, hinc]
              obtain ⟨steps, out, bound, run, spec⟩ :=
                ih (n - 1) (by omega) next hremNext hnextLe
              refine ⟨steps + 1, out, by omega, Runs.cont hstep run, ?_⟩
              cases out with
              | Ok u =>
                  cases u with
                  | unit =>
                      intro j hjk hjl hj filt hf
                      by_cases hkj : j = k.val
                      · subst hkj
                        have : filt = filter := Option.some.inj (hf.symm.trans hfilter)
                        subst this; exact hdecl
                      · exact spec j (by omega) hjl hj filt hf
              | Err err =>
                  obtain ⟨herr, j, hjk, hjl, hbefore, hj, filt, hf, hnot⟩ := spec
                  refine ⟨herr, j, by omega, hjl, ?_, hj, filt, hf, hnot⟩
                  intro l hkl hlj hl filt' hfl
                  by_cases hlk : l = k.val
                  · subst hlk
                    have : filt' = filter := Option.some.inj (hfl.symm.trans hfilter)
                    subst this; exact hdecl
                  · exact hbefore l (by omega) hlj hl filt' hfl
          | false =>
              have hdecl : ¬ FilterDeclared keys filter := by
                intro hd
                have htrue : false = true := hdeclSpec.mpr hd
                cases htrue
              have hstep : descriptor.register.validate_item_filters_loop.body methods keys k =
                  .ok (.done (.Err descriptor.RegistrationError.InvalidReference)) := by
                unfold descriptor.register.validate_item_filters_loop.body
                simp only [hltU, ite_true, hidx, bind_ok, hfilter, hdeclEq, bind_ok]
                rfl
              refine ⟨1, .Err .InvalidReference, by omega, Runs.done hstep, rfl, ?_⟩
              refine ⟨k.val, Nat.le_refl _, hlt, ?_, hlt, filter, hfilter, hdecl⟩
              intro l hkl hlj hl filt hfl
              exfalso
              omega
    · have hdone : descriptor.register.validate_item_filters_loop.body methods keys k =
          .ok (.done (.Ok ())) := by
        unfold descriptor.register.validate_item_filters_loop.body
        have hnot : ¬ k < Slice.len methods := by change ¬ k.val < methods.val.length; omega
        simp [hnot]
      refine ⟨1, .Ok (), by omega, Runs.done hdone, ?_⟩
      intro j hjk hjl _
      omega

theorem validate_item_filters_exact (methods : Slice descriptor.Method)
    (keys : Slice descriptor.Key) :
    ∃ answer, descriptor.register.validate_item_filters methods keys = .ok answer ∧
      ValidateItemFiltersMeaning methods keys answer := by
  obtain ⟨steps, out, bound, run, spec⟩ :=
    validate_item_filters_loop_spec methods keys methods.val.length ⟨0, by decide⟩
      (by simp) (Nat.zero_le _)
  refine ⟨out, ?_, ?_⟩
  · unfold descriptor.register.validate_item_filters
    unfold descriptor.register.validate_item_filters_loop
    have hb : steps ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      change steps ≤ UScalarTy.Usize.size - 0
      have hlen := methods.bound
      omega
    exact run.iterate_eq hb
  · cases out with
    | Ok u =>
        cases u with
        | unit =>
            intro method hmem filter hf
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
            exact spec j (Nat.zero_le _) hj hj filter hf
    | Err error =>
        obtain ⟨herr, j, _, hjl, hbefore, hj, filter, hf, hnot⟩ := spec
        refine ⟨herr, methods.val.take j, methods.val[j]'hj,
          methods.val.drop (j + 1), ?_, ?_, filter, hf, hnot⟩
        · have htake := List.take_append_drop j methods.val
          have hdrop : methods.val.drop j = methods.val[j]'hj :: methods.val.drop (j + 1) :=
            List.drop_eq_getElem_cons hj
          calc methods.val = methods.val.take j ++ methods.val.drop j := htake.symm
            _ = methods.val.take j ++ (methods.val[j]'hj :: methods.val.drop (j + 1)) := by
                rw [hdrop]
        · intro m hmem filter' hf'
          obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hmem
          have hl' : l < j := by
            rw [List.length_take] at hl
            omega
          have hget : (methods.val.take j)[l]'hl = methods.val[l]'(by omega) :=
            List.getElem_take
          have hf2 : ((methods.val[l]'(by omega)).item_filter = some filter') := by
            rw [← hget]
            exact hf'
          exact hbefore l (Nat.zero_le _) hl' (by omega) filter' hf2

-- ---------------------------------------------------------------------------
-- Pattern conflict and domain checks.

def AtomAgree : domain.Atom → domain.Atom → Prop
  | .Literal x, .Literal y => x = y
  | _, _ => True

private theorem text_ne_eq (a b : name.Text) :
    core.cmp.impls.PartialEqShared.ne name.Text.Insts.CoreCmpPartialEqText a b =
      Result.ok (decide (a ≠ b)) := by
  rw [AuthzProof.Primitives.shared_ne]
  change core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
    Result.ok (decide (a ≠ b))
  rw [AuthzProof.Primitives.trait_ne_exact]
  have hEq : name.Text.Insts.CoreCmpPartialEqText.eq a b =
      Result.ok (decide (a = b)) := AuthzProof.textEquality a b
  simp only [hEq]
  by_cases h : a = b <;> simp [h]

private theorem conflict_loop_spec (v v1 : alloc.vec.Vec domain.Atom) (common : Std.Usize)
    (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (hbody : ∀ (i : Std.Usize), i.val < common.val →
      ∃ (hxi : i.val < v.val.length) (hyi : i.val < v1.val.length),
        let next : Std.Usize := ⟨i.val + 1, by
          have := v.bound; omega⟩
        (AtomAgree (v.val[i.val]'hxi) (v1.val[i.val]'hyi) →
            body i = .ok (.cont next)) ∧
        (¬ AtomAgree (v.val[i.val]'hxi) (v1.val[i.val]'hyi) →
            body i = .ok (.done false)))
    (hbodyDone : ∀ (i : Std.Usize), ¬ i.val < common.val → body i = .ok (.done true)) :
    ∀ (n : Nat) (i : Std.Usize), common.val - i.val = n → i.val ≤ common.val →
      ∃ steps out, steps ≤ common.val - i.val + 1 ∧
        Runs body i steps (.ok out) ∧
        (out = true ↔ ∀ k, i.val ≤ k → k < common.val →
          ∀ (hxk : k < v.val.length) (hyk : k < v1.val.length),
            AtomAgree (v.val[k]'hxk) (v1.val[k]'hyk)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hrem hi
    by_cases hlt : i.val < common.val
    · obtain ⟨hxi, hyi, hgood, hbad⟩ := hbody i hlt
      have hnextBound : i.val + 1 < UScalarTy.Usize.size := by
        have := v.bound; omega
      let next : Std.Usize := ⟨i.val + 1, hnextBound⟩
      have hnextVal : next.val = i.val + 1 := rfl
      by_cases ag : AtomAgree (v.val[i.val]'hxi) (v1.val[i.val]'hyi)
      · have hstep := hgood ag
        have hnlt : common.val - next.val < n := by omega
        have hnextLe : next.val ≤ common.val := by omega
        obtain ⟨steps, out, bound, run, spec⟩ :=
          ih (common.val - next.val) hnlt next rfl hnextLe
        refine ⟨steps + 1, out, by omega, Runs.cont hstep run, ?_⟩
        rw [spec]
        constructor
        · intro hall k hik hkl hxk hyk
          by_cases hki : k = i.val
          · subst hki; exact ag
          · exact hall k (by omega) hkl hxk hyk
        · intro hall k hik hkl hxk hyk
          by_cases hki : k = i.val
          · subst hki; exact ag
          · exact hall k (by omega) hkl hxk hyk
      · have hstep := hbad ag
        refine ⟨1, false, by omega, Runs.done hstep, ?_⟩
        constructor
        · intro h; cases h
        · intro hall
          exact False.elim (ag (hall i.val (Nat.le_refl _) hlt hxi hyi))
    · have hdone := hbodyDone i hlt
      refine ⟨1, true, by omega, Runs.done hdone, ?_⟩
      constructor
      · intro _ k hik hkl _
        exfalso; omega
      · intro _; rfl

private theorem conflicts_loop0_step (v v1 : alloc.vec.Vec domain.Atom) (common i : Std.Usize)
    (hx : common.val ≤ v.val.length) (hy : common.val ≤ v1.val.length) (hi : i.val < common.val) :
    ∃ (hxi : i.val < v.val.length) (hyi : i.val < v1.val.length),
      let next : Std.Usize := ⟨i.val + 1, by
        have := v.bound; have := common.bound; omega⟩
      (AtomAgree (v.val[i.val]'hxi) (v1.val[i.val]'hyi) →
          descriptor.geometry.Pattern.conflicts_loop0.body v v1 common i = .ok (.cont next)) ∧
      (¬ AtomAgree (v.val[i.val]'hxi) (v1.val[i.val]'hyi) →
          descriptor.geometry.Pattern.conflicts_loop0.body v v1 common i = .ok (.done false)) := by
  have hcommonBound : common.val < UScalarTy.Usize.size := common.bound
  have hxi : i.val < v.val.length := by have := v.bound; omega
  have hyi : i.val < v1.val.length := by have := v1.bound; omega
  have hiltU : i < common := by change i.val < common.val; exact hi
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom) v i =
      .ok (v.val[i.val]'hxi) := by
    rw [alloc.vec.Vec.index_usize_eq]; exact Slice.index_usize_of_lt v i hxi
  have hidx1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom) v1 i =
      .ok (v1.val[i.val]'hyi) := by
    rw [alloc.vec.Vec.index_usize_eq]; exact Slice.index_usize_of_lt v1 i hyi
  have hnextBound : i.val + 1 < UScalarTy.Usize.size := by omega
  have hinc : i + (⟨1, by decide⟩ : Std.Usize) =
      Result.ok (⟨i.val + 1, hnextBound⟩ : Std.Usize) := by
    simpa using UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextBound
  refine ⟨hxi, hyi, ?_, ?_⟩
  · intro ag
    cases hv : v.val[i.val]'hxi with
    | Literal x =>
      cases hv1 : v1.val[i.val]'hyi with
      | Literal y =>
          have hxy : x = y := by simpa [AtomAgree, hv, hv1] using ag
          subst hxy
          unfold descriptor.geometry.Pattern.conflicts_loop0.body
          simp only [hiltU, ite_true, hidx, hidx1, bind_ok, hv, hv1, hinc]
          simp [text_ne_eq]
      | Id y =>
          unfold descriptor.geometry.Pattern.conflicts_loop0.body
          simp only [hiltU, ite_true, hidx, hidx1, bind_ok, hv, hv1, hinc]
    | Id x =>
      cases hv1 : v1.val[i.val]'hyi with
      | Literal y =>
          unfold descriptor.geometry.Pattern.conflicts_loop0.body
          simp only [hiltU, ite_true, hidx, hidx1, bind_ok, hv, hv1, hinc]
      | Id y =>
          unfold descriptor.geometry.Pattern.conflicts_loop0.body
          simp only [hiltU, ite_true, hidx, hidx1, bind_ok, hv, hv1, hinc]
  · intro nag
    cases hv : v.val[i.val]'hxi with
    | Literal x =>
      cases hv1 : v1.val[i.val]'hyi with
      | Literal y =>
          have hne : x ≠ y := by simpa [AtomAgree, hv, hv1] using nag
          unfold descriptor.geometry.Pattern.conflicts_loop0.body
          simp only [hiltU, ite_true, hidx, hidx1, bind_ok, hv, hv1]
          rw [text_ne_eq, decide_eq_true hne]
          simp
      | Id y =>
          exact False.elim (nag (by simp [AtomAgree, hv, hv1]))
    | Id x =>
      cases hv1 : v1.val[i.val]'hyi with
      | Literal y => exact False.elim (nag (by simp [AtomAgree, hv, hv1]))
      | Id y => exact False.elim (nag (by simp [AtomAgree, hv, hv1]))

private theorem conflicts_loop0_exact (v v1 : alloc.vec.Vec domain.Atom)
    (common : Std.Usize) (hx : common.val ≤ v.val.length) (hy : common.val ≤ v1.val.length) :
    ∃ steps out, steps ≤ common.val + 1 ∧
      Runs (fun i => descriptor.geometry.Pattern.conflicts_loop0.body v v1 common i)
        (⟨0, by decide⟩ : Std.Usize) steps (.ok out) ∧
      (out = true ↔ ∀ k, k < common.val →
        ∀ (hxk : k < v.val.length) (hyk : k < v1.val.length),
          AtomAgree (v.val[k]'hxk) (v1.val[k]'hyk)) := by
  have hbody : ∀ i : Std.Usize, i.val < common.val →
      ∃ (hxi : i.val < v.val.length) (hyi : i.val < v1.val.length),
        let next : Std.Usize := ⟨i.val + 1, by
          have := v.bound; have := common.bound; omega⟩
        (AtomAgree (v.val[i.val]'hxi) (v1.val[i.val]'hyi) →
            descriptor.geometry.Pattern.conflicts_loop0.body v v1 common i = .ok (.cont next)) ∧
        (¬ AtomAgree (v.val[i.val]'hxi) (v1.val[i.val]'hyi) →
            descriptor.geometry.Pattern.conflicts_loop0.body v v1 common i = .ok (.done false)) :=
    fun i hi => conflicts_loop0_step v v1 common i hx hy hi
  have hbodyDone : ∀ i : Std.Usize, ¬ i.val < common.val →
      descriptor.geometry.Pattern.conflicts_loop0.body v v1 common i = .ok (.done true) := by
    intro i hnot
    have hnotU : ¬ i < common := by change ¬ i.val < common.val; exact hnot
    unfold descriptor.geometry.Pattern.conflicts_loop0.body
    simp [hnotU]
  obtain ⟨steps, out, bound, run, spec⟩ :=
    conflict_loop_spec v v1 common
      (fun i => descriptor.geometry.Pattern.conflicts_loop0.body v v1 common i)
      hbody hbodyDone common.val ⟨0, by decide⟩ (by simp) (Nat.zero_le _)
  refine ⟨steps, out, by omega, run, ?_⟩
  simpa using spec

private theorem conflicts_loop1_eq_loop0 (v v1 : alloc.vec.Vec domain.Atom)
    (common : Std.Usize) :
    (fun i => descriptor.geometry.Pattern.conflicts_loop1.body v v1 common i) =
      (fun i => descriptor.geometry.Pattern.conflicts_loop0.body v v1 common i) := by
  funext i
  unfold descriptor.geometry.Pattern.conflicts_loop1.body
  unfold descriptor.geometry.Pattern.conflicts_loop0.body
  rfl

private theorem conflicts_loop1_exact (v v1 : alloc.vec.Vec domain.Atom)
    (common : Std.Usize) (hx : common.val ≤ v.val.length) (hy : common.val ≤ v1.val.length) :
    ∃ steps out, steps ≤ common.val + 1 ∧
      Runs (fun i => descriptor.geometry.Pattern.conflicts_loop1.body v v1 common i)
        (⟨0, by decide⟩ : Std.Usize) steps (.ok out) ∧
      (out = true ↔ ∀ k, k < common.val →
        ∀ (hxk : k < v.val.length) (hyk : k < v1.val.length),
          AtomAgree (v.val[k]'hxk) (v1.val[k]'hyk)) := by
  obtain ⟨steps, out, bound, run, spec⟩ := conflicts_loop0_exact v v1 common hx hy
  refine ⟨steps, out, bound, ?_, spec⟩
  rw [show (fun i => descriptor.geometry.Pattern.conflicts_loop1.body v v1 common i) =
      (fun i => descriptor.geometry.Pattern.conflicts_loop0.body v v1 common i)
      from conflicts_loop1_eq_loop0 v v1 common]
  exact run

def Conflicts (p q : domain.Pattern) : Prop :=
  let a := p.atoms.val.length
  let b := q.atoms.val.length
  let common := Nat.min a b
  (a = b ∨ common % 2 ≠ 0) ∧
    ∀ k (_hk : k < common) (hpa : k < a) (hqb : k < b),
      AtomAgree (p.atoms.val[k]'hpa) (q.atoms.val[k]'hqb)

theorem filter_declared_true_iff (keys : Slice descriptor.Key)
    (filter : descriptor.Permission) :
    descriptor.register.filter_declared keys filter = .ok true ↔
      FilterDeclared keys filter := by
  obtain ⟨b, hb, hspec⟩ := filter_declared_exact keys filter
  rw [hb, Result.ok.injEq]
  exact hspec

theorem validate_item_filters_total (methods : Slice descriptor.Method)
    (keys : Slice descriptor.Key) :
    ∃ answer, descriptor.register.validate_item_filters methods keys = .ok answer := by
  obtain ⟨answer, heq, _⟩ := validate_item_filters_exact methods keys
  exact ⟨answer, heq⟩

theorem validate_item_filters_success_iff (methods : Slice descriptor.Method)
    (keys : Slice descriptor.Key) :
    descriptor.register.validate_item_filters methods keys = .ok (.Ok ()) ↔
      ∀ method ∈ methods.val, ∀ filter,
        method.item_filter = some filter → FilterDeclared keys filter := by
  obtain ⟨answer, heq, hspec⟩ := validate_item_filters_exact methods keys
  constructor
  · intro h
    have : answer = .Ok () := Result.ok.inj (heq.symm.trans h)
    subst this
    exact hspec
  · intro hall
    have : answer = .Ok () := by
      cases answer with
      | Ok u => cases u; rfl
      | Err e => exact False.elim (by
          have := hspec
          -- refusal cannot hold when every item filter is declared
          obtain ⟨herr, before, method, after, hsplit, hbefore, filter, hf, hnot⟩ := hspec
          have hmem : method ∈ methods.val := by rw [hsplit]; simp
          exact hnot (hall method hmem filter hf))
    rw [heq, this]

theorem api_name_exact_method (resources : Slice descriptor.Resource)
    (explicit : name.Text) (result : Answer (Option name.Text)) :
    descriptor.register.api_name resources explicit = .ok result ↔
      AuthzProof.Service.ApiNameResult resources.val explicit result :=
  AuthzProof.CatalogRegisterPhases.api_name_exact resources explicit result

theorem api_name_total_method (resources : Slice descriptor.Resource)
    (explicit : name.Text) :
    ∃ result, descriptor.register.api_name resources explicit = .ok result :=
  AuthzProof.CatalogRegisterPhases.api_name_total_exact resources explicit

theorem pure_handler_exact_method (methods : Slice descriptor.Method) :
    ∃ b, descriptor.register.pure_handler methods = .ok b ∧
      (b = true ↔ AuthzProof.Service.PureHandler methods.val) :=
  AuthzProof.Service.pure_handler methods

end AuthzProof.CatalogRegisterMethods
