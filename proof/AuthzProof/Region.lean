module
public import AuthzProof.Pattern
public import AuthzProof.SegmentCounts

/-! Scoped-claim region geometry (§§3.5, 4.4). Proves totality, panic freedom,
    and exact biconditional coverage for `domain.Region.covers` and the bounded
    intersection test `domain.Region.intersects`, plus closed kernel reductions
    (`rfl` and `#reduce`). -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open alloc.vec (Vec)
namespace AuthzProof.Region

set_option maxRecDepth 20000

open AuthzProof.Hierarchy
open AuthzProof.SegmentCounts

def InRegion (r : domain.Region) (n : name.Name) : Prop :=
  AuthzProof.Covers r.scope n ∧ ∀ h ∈ r.holes.val, ¬ AuthzProof.Covers h n

private theorem covers_loop_runs (n : name.Name) (holes : List name.Name) :
    ∃ steps b, steps ≤ holes.length + 1 ∧
      Runs (fun it => domain.Region.covers_loop.body n it) ⟨holes⟩ steps (.ok b) ∧
      (b = true ↔ ∀ h ∈ holes, ¬ AuthzProof.Covers h n) := by
  induction holes with
  | nil =>
    exact ⟨1, true, Nat.le_refl _, .done rfl, by simp⟩
  | cons h tail ih =>
    obtain ⟨hc, hce, hciff⟩ := prefixTest h n
    by_cases hcov : AuthzProof.Covers h n
    · have htrue : hc = true := hciff.mpr hcov
      subst htrue
      have hstep : domain.Region.covers_loop.body n ⟨h :: tail⟩ = .ok (.done false) := by
        simp only [domain.Region.covers_loop.body, IteratorSliceIter.next_cons, bind_ok, hce,
          ite_true]
      exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done hstep,
        ⟨Bool.noConfusion, fun all => (all h (List.mem_cons_self ..) hcov).elim⟩⟩
    · have hfalse : hc = false := by
        cases hc
        · rfl
        · exact (hcov (hciff.mp rfl)).elim
      subst hfalse
      obtain ⟨steps, b, bound, run, exact_tail⟩ := ih
      have hstep : domain.Region.covers_loop.body n ⟨h :: tail⟩ = .ok (.cont ⟨tail⟩) := by
        simp only [domain.Region.covers_loop.body, IteratorSliceIter.next_cons, bind_ok, hce,
          Bool.false_eq_true, ite_false]
      refine ⟨steps + 1, b, Nat.succ_le_succ bound, .cont hstep run, ?_⟩
      rw [exact_tail]
      constructor
      · intro rest x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact hcov
        · exact rest x htail
      · intro all x hx
        exact all x (List.mem_cons_of_mem h hx)

theorem covers_total (r : domain.Region) (n : name.Name) :
    ∃ b, domain.Region.covers r n = .ok b ∧ (b = true ↔ InRegion r n) := by
  obtain ⟨sc, sce, sciff⟩ := prefixTest r.scope n
  by_cases hsc : AuthzProof.Covers r.scope n
  · have htrue : sc = true := sciff.mpr hsc
    subst htrue
    obtain ⟨steps, b, bound, run, exact_holes⟩ := covers_loop_runs n r.holes.val
    have hloop : domain.Region.covers_loop ⟨r.holes.val⟩ n = .ok b := run.iterate_eq bound
    refine ⟨b, ?_, ?_⟩
    · simp only [domain.Region.covers, sce, bind_ok, ite_true,
        alloc.vec.Vec.deref_eq, core.slice.Slice.iter, hloop]
    · rw [exact_holes]
      exact ⟨fun h => ⟨hsc, h⟩, fun h => h.2⟩
  · have hfalse : sc = false := by
      cases sc
      · rfl
      · exact (hsc (sciff.mp rfl)).elim
    subst hfalse
    refine ⟨false, ?_, ?_⟩
    · simp only [domain.Region.covers, sce, bind_ok, Bool.false_eq_true, ite_false]
    · exact ⟨Bool.noConfusion, fun h => (hsc h.1).elim⟩

theorem covers_true_iff (r : domain.Region) (n : name.Name) :
    domain.Region.covers r n = .ok true ↔ InRegion r n := by
  obtain ⟨b, eq, iff⟩ := covers_total r n
  rw [eq, Result.ok.injEq]
  exact iff

theorem covers_false_iff (r : domain.Region) (n : name.Name) :
    domain.Region.covers r n = .ok false ↔ ¬ InRegion r n := by
  obtain ⟨b, eq, iff⟩ := covers_total r n
  rw [eq, Result.ok.injEq]
  cases b
  · exact ⟨fun _ => fun h => Bool.noConfusion (iff.mpr h), fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => (h (iff.mp rfl)).elim⟩

theorem covers_hole_excluded (r : domain.Region) (h n : name.Name)
    (hmem : h ∈ r.holes.val) (hcov : AuthzProof.Covers h n) :
    domain.Region.covers r n = .ok false :=
  (covers_false_iff r n).mpr fun hr => hr.2 h hmem hcov

/-! ## Identifier filters and completion budget -/

private def isIdAtom (a : domain.Atom) : Bool :=
  match a with
  | .Id _ => true
  | .Literal _ => false

private def countIDs : List domain.Atom → Nat
  | [] => 0
  | a :: rest => (if isIdAtom a then 1 else 0) + countIDs rest

private theorem countIDs_le_length (xs : List domain.Atom) :
    countIDs xs ≤ xs.length := by
  induction xs with
  | nil => simp [countIDs]
  | cons a rest ih =>
    simp only [countIDs, List.length_cons]
    split <;> omega

private def idCountFrom (atoms : List domain.Atom) (i : Nat) : Nat :=
  countIDs (atoms.drop i)

private theorem idCountFrom_step {atoms : List domain.Atom} {i : Nat}
    (hi : i < atoms.length) :
    idCountFrom atoms i =
      (if isIdAtom (atoms[i]'hi) then 1 else 0) + idCountFrom atoms (i + 1) := by
  unfold idCountFrom
  rw [List.drop_eq_getElem_cons hi]
  rfl

private theorem countIDs_append (xs ys : List domain.Atom) :
    countIDs (xs ++ ys) = countIDs xs + countIDs ys := by
  induction xs with
  | nil => simp [countIDs]
  | cons a rest ih =>
    simp only [List.cons_append, countIDs, ih]
    omega

private abbrev budgetBody (p : domain.Pattern)
    (st : Std.Usize × Std.Usize × Std.Usize) : Result (ControlFlow (Std.Usize × Std.Usize × Std.Usize) (Bool × Std.Usize × Std.Usize)) :=
  match st with
  | (remaining, ids, i) => domain.completion_budget_loop.body p remaining ids i

private theorem budget_loop_runs_aux (p : domain.Pattern) :
    ∀ (d : Nat) (i remaining ids : Std.Usize),
      p.atoms.val.length - i.val = d →
      i.val ≤ p.atoms.val.length →
      remaining.val + CompletionCost p.atoms.val i.val < UScalarTy.Usize.size →
      ids.val + idCountFrom p.atoms.val i.val < UScalarTy.Usize.size →
      ∃ steps b r ids', steps ≤ d + 1 ∧
        Runs (budgetBody p) (remaining, ids, i) steps (.ok (b, r, ids')) ∧
        (b = true ↔ CompletionCost p.atoms.val i.val ≤ remaining.val) ∧
        (b = true → r.val + CompletionCost p.atoms.val i.val = remaining.val ∧
          ids'.val = ids.val + idCountFrom p.atoms.val i.val) ∧
        (b = false → r.val = 0 ∧ ids'.val = 0) := by
  intro d
  induction d with
  | zero =>
    intro i remaining ids hd hi hrem hids
    have heq : i.val = p.atoms.val.length := by omega
    have notlt : ¬ i < alloc.vec.Vec.len p.atoms := by
      change ¬ i.val < (alloc.vec.Vec.len p.atoms).val
      rw [alloc.vec.Vec.len_val]
      omega
    have body : budgetBody p (remaining, ids, i) =
        .ok (.done (true, remaining, ids)) := by
      simp only [budgetBody, domain.completion_budget_loop.body, notlt, ite_false]
    have cost0 : CompletionCost p.atoms.val i.val = 0 := by
      rw [heq]
      exact CompletionCost_end p.atoms.val
    refine ⟨1, true, remaining, ids, by omega, .done body, ?_, ?_, ?_⟩
    · simp [cost0]
    · intro _
      refine ⟨by omega, ?_⟩
      have drop0 : p.atoms.val.drop i.val = [] := by
        rw [heq, List.drop_length]
      have hid0 : idCountFrom p.atoms.val i.val = 0 := by
        unfold idCountFrom
        rw [drop0]
        rfl
      rw [hid0]
      omega
    · intro h; cases h
  | succ d ih =>
    intro i remaining ids hd hi hrem hids
    have hiLt : i.val < p.atoms.val.length := by omega
    have test : i < alloc.vec.Vec.len p.atoms := by
      change i.val < (alloc.vec.Vec.len p.atoms).val
      rw [alloc.vec.Vec.len_val]
      exact hiLt
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        p.atoms i = .ok p.atoms.val[i.val] := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
        Slice.index_usize_of_lt _ _ hiLt]
    have iRoom : i.val + 1 < UScalarTy.Usize.size := by
      have := p.atoms.bound; omega
    let i1 : Std.Usize := ⟨i.val + 1, iRoom⟩
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
      UScalar.add_eq_ok_iff.mpr rfl
    have hd1 : p.atoms.val.length - i1.val = d := by dsimp [i1]; omega
    have hi1 : i1.val ≤ p.atoms.val.length := by dsimp [i1]; omega
    have step := CompletionCost_step (atoms := p.atoms.val) (i := i.val) hiLt
    have kind := idCountFrom_step (atoms := p.atoms.val) (i := i.val) hiLt
    by_cases sepZero : i.val = 0
    · have sepFalse : (i != (⟨0, by decide⟩ : Std.Usize)) = false := by
        rw [bne_eq_false_iff_eq]
        apply UScalar.val_inj
        exact sepZero
      have step0 : CompletionCost p.atoms.val i.val =
          AtomWidth (p.atoms.val[i.val]'hiLt) +
            CompletionCost p.atoms.val i1.val := by
        have := step
        rw [ite_eq_left sepZero] at this
        dsimp [i1]
        simpa [Nat.add_comm] using this
      cases atom : p.atoms.val[i.val] with
      | Literal value =>
        have valueLen : alloc.string.String.len value = .ok value.bytes.len := rfl
        have valueVal : value.bytes.len.val = value.bytes.val.length := Slice.len_val value.bytes
        have aw : AtomWidth (p.atoms.val[i.val]'hiLt) = value.bytes.val.length := by
          rw [atom]; rfl
        have isZero : isIdAtom (p.atoms.val[i.val]'hiLt) = false := by rw [atom]; rfl
        have kind' : idCountFrom p.atoms.val i.val = idCountFrom p.atoms.val i1.val := by
          simpa [isZero] using kind
        have costEq : CompletionCost p.atoms.val i.val =
            value.bytes.val.length + CompletionCost p.atoms.val i1.val := by
          rw [step0, aw]
        by_cases fits : value.bytes.val.length ≤ remaining.val
        · have notGt : ¬ value.bytes.len > remaining := by
            change ¬ remaining.val < value.bytes.len.val
            rw [valueVal]; omega
          let rem1 : Std.Usize := ⟨remaining.val - value.bytes.val.length,
            Nat.lt_of_le_of_lt (Nat.sub_le ..) remaining.bound⟩
          have subEq : remaining - value.bytes.len = Result.ok rem1 := by
            apply UScalar.sub_eq_ok_iff.mpr
            dsimp [rem1, valueVal]
            omega
          have body : budgetBody p (remaining, ids, i) =
              .ok (.cont (rem1, ids, i1)) := by
            simp [budgetBody, domain.completion_budget_loop.body, test, sepFalse, idx,
              atom, valueLen, notGt, subEq, inc]
          have hrem1 : rem1.val + CompletionCost p.atoms.val i1.val < UScalarTy.Usize.size := by
            dsimp [rem1]; omega
          have hids1 : ids.val + idCountFrom p.atoms.val i1.val < UScalarTy.Usize.size := by
            rw [← kind']; exact hids
          obtain ⟨steps, b, r, ids', bound, run, iff, good, bad⟩ :=
            ih i1 rem1 ids hd1 hi1 hrem1 hids1
          refine ⟨steps + 1, b, r, ids', by simp; omega, .cont body run, ?_, ?_, ?_⟩
          · rw [iff, costEq]; dsimp [rem1]; omega
          · intro hb
            obtain ⟨h1, h2⟩ := good hb
            have h1' : r.val + CompletionCost p.atoms.val i1.val =
                remaining.val - value.bytes.val.length := by simpa [rem1] using h1
            refine ⟨?_, ?_⟩
            · rw [costEq]; omega
            · rw [h2, kind']
          · exact bad
        · have too : value.bytes.len > remaining := by
            change remaining.val < value.bytes.len.val
            rw [valueVal]; omega
          have body : budgetBody p (remaining, ids, i) =
              .ok (.done (false, (⟨0, by decide⟩ : Std.Usize),
                (⟨0, by decide⟩ : Std.Usize))) := by
            simp [budgetBody, domain.completion_budget_loop.body, test, sepFalse, idx,
              atom, valueLen, too]
          refine ⟨1, false, ⟨0, by decide⟩, ⟨0, by decide⟩, by simp, .done body, ?_, ?_, ?_⟩
          · simp [costEq]; omega
          · intro h; cases h
          · intro _; exact ⟨rfl, rfl⟩
      | Id label =>
        have aw : AtomWidth (p.atoms.val[i.val]'hiLt) = 1 := by rw [atom]; rfl
        have isOne : isIdAtom (p.atoms.val[i.val]'hiLt) = true := by rw [atom]; rfl
        have kind' : idCountFrom p.atoms.val i.val =
            1 + idCountFrom p.atoms.val i1.val := by
          simpa [isOne] using kind
        have costEq : CompletionCost p.atoms.val i.val =
            1 + CompletionCost p.atoms.val i1.val := by
          rw [step0, aw]
        by_cases zero : remaining.val = 0
        · have eqZero : remaining = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj zero
          have body : budgetBody p (remaining, ids, i) =
              .ok (.done (false, (⟨0, by decide⟩ : Std.Usize),
                (⟨0, by decide⟩ : Std.Usize))) := by
            simp [budgetBody, domain.completion_budget_loop.body, test, sepFalse, idx, atom,
              eqZero]
          refine ⟨1, false, ⟨0, by decide⟩, ⟨0, by decide⟩, by simp, .done body, ?_, ?_, ?_⟩
          · simp [costEq]; omega
          · intro h; cases h
          · intro _; exact ⟨rfl, rfl⟩
        · have pos : 1 ≤ remaining.val := by omega
          let rem1 : Std.Usize := ⟨remaining.val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le ..) remaining.bound⟩
          have subEq : remaining - (⟨1, by decide⟩ : Std.Usize) = Result.ok rem1 := by
            apply UScalar.sub_eq_ok_iff.mpr
            dsimp [rem1]; omega
          have neqZero : ¬ remaining = (⟨0, by decide⟩ : Std.Usize) := by
            intro h; have hv := congrArg UScalar.val h; simp at hv; omega
          have idsRoom : ids.val + 1 < UScalarTy.Usize.size := by omega
          let ids1 : Std.Usize := ⟨ids.val + 1, idsRoom⟩
          have idsEq : ids + (⟨1, by decide⟩ : Std.Usize) = Result.ok ids1 :=
            UScalar.add_eq_ok_iff.mpr rfl
          have body : budgetBody p (remaining, ids, i) =
              .ok (.cont (rem1, ids1, i1)) := by
            simp [budgetBody, domain.completion_budget_loop.body, test, sepFalse, idx, atom,
              neqZero, subEq, idsEq, inc]
          have hrem1 : rem1.val + CompletionCost p.atoms.val i1.val < UScalarTy.Usize.size := by
            dsimp [rem1]; omega
          have hids1 : ids1.val + idCountFrom p.atoms.val i1.val < UScalarTy.Usize.size := by
            dsimp [ids1]; omega
          obtain ⟨steps, b, r, ids', bound, run, iff, good, bad⟩ :=
            ih i1 rem1 ids1 hd1 hi1 hrem1 hids1
          refine ⟨steps + 1, b, r, ids', by simp; omega, .cont body run, ?_, ?_, ?_⟩
          · rw [iff, costEq]; dsimp [rem1]; omega
          · intro hb
            obtain ⟨h1, h2⟩ := good hb
            have h1' : r.val + CompletionCost p.atoms.val i1.val =
                remaining.val - 1 := by simpa [rem1] using h1
            refine ⟨?_, ?_⟩
            · rw [costEq]; omega
            · dsimp [ids1] at h2
              rw [h2, kind']
              omega
          · exact bad
    · have sepTrue : (i != (⟨0, by decide⟩ : Std.Usize)) = true := by
        rw [bne_iff_ne]
        intro h
        exact sepZero (congrArg UScalar.val h)
      by_cases sepPos : 1 ≤ remaining.val
      · let remBase : Std.Usize := ⟨remaining.val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le ..) remaining.bound⟩
        have hBase : remBase.val = remaining.val - 1 := rfl
        have subSep : remaining - (⟨1, by decide⟩ : Std.Usize) = Result.ok remBase := by
          apply UScalar.sub_eq_ok_iff.mpr
          dsimp [remBase]; omega
        have notZero : ¬ remaining = (⟨0, by decide⟩ : Std.Usize) := by
          intro h
          have := congrArg UScalar.val h
          simp at this; omega
        have step1 : CompletionCost p.atoms.val i.val =
            1 + AtomWidth (p.atoms.val[i.val]'hiLt) +
              CompletionCost p.atoms.val i1.val := by
          have := step
          rw [ite_eq_right sepZero] at this
          dsimp [i1]
          omega
        cases atom : p.atoms.val[i.val] with
        | Literal value =>
          have valueLen : alloc.string.String.len value = .ok value.bytes.len := rfl
          have valueVal : value.bytes.len.val = value.bytes.val.length := Slice.len_val value.bytes
          have aw : AtomWidth (p.atoms.val[i.val]'hiLt) = value.bytes.val.length := by
            rw [atom]; rfl
          have isZero : isIdAtom (p.atoms.val[i.val]'hiLt) = false := by rw [atom]; rfl
          have kind' : idCountFrom p.atoms.val i.val = idCountFrom p.atoms.val i1.val := by
            simpa [isZero] using kind
          have costEq : CompletionCost p.atoms.val i.val =
              1 + value.bytes.val.length + CompletionCost p.atoms.val i1.val := by
            rw [step1, aw]
          by_cases fits : value.bytes.val.length ≤ remBase.val
          · have fits' : value.bytes.val.length ≤ remaining.val - 1 := by
              simpa [remBase] using fits
            have notGt : ¬ value.bytes.len > remBase := by
              change ¬ remBase.val < value.bytes.len.val
              rw [valueVal]; omega
            let rem1 : Std.Usize := ⟨remBase.val - value.bytes.val.length,
              Nat.lt_of_le_of_lt (Nat.sub_le ..) remBase.bound⟩
            have subEq : remBase - value.bytes.len = Result.ok rem1 := by
              apply UScalar.sub_eq_ok_iff.mpr
              dsimp [rem1, valueVal]
              omega
            have body : budgetBody p (remaining, ids, i) =
                .ok (.cont (rem1, ids, i1)) := by
              simp [budgetBody, domain.completion_budget_loop.body, test, sepTrue, notZero,
                subSep, idx, atom, valueLen, notGt, subEq, inc]
            have hrem1 : rem1.val + CompletionCost p.atoms.val i1.val < UScalarTy.Usize.size := by
              dsimp [rem1, remBase]; omega
            have hids1 : ids.val + idCountFrom p.atoms.val i1.val < UScalarTy.Usize.size := by
              rw [← kind']; exact hids
            obtain ⟨steps, b, r, ids', bound, run, iff, good, bad⟩ :=
              ih i1 rem1 ids hd1 hi1 hrem1 hids1
            refine ⟨steps + 1, b, r, ids', by simp; omega, .cont body run, ?_, ?_, ?_⟩
            · rw [iff, costEq]
              dsimp [rem1, remBase]
              constructor <;> intro h <;> omega
            · intro hb
              obtain ⟨h1, h2⟩ := good hb
              have h1' : r.val + CompletionCost p.atoms.val i1.val =
                  remaining.val - 1 - value.bytes.val.length := by
                simpa [rem1, remBase] using h1
              refine ⟨?_, ?_⟩
              · rw [costEq]; omega
              · rw [h2, kind']
            · exact bad
          · have fits' : ¬ value.bytes.val.length ≤ remaining.val - 1 := by
              simpa [remBase] using fits
            have too : value.bytes.len > remBase := by
              change remBase.val < value.bytes.len.val
              rw [valueVal]; omega
            have body : budgetBody p (remaining, ids, i) =
                .ok (.done (false, (⟨0, by decide⟩ : Std.Usize),
                  (⟨0, by decide⟩ : Std.Usize))) := by
              simp [budgetBody, domain.completion_budget_loop.body, test, sepTrue, notZero,
                subSep, idx, atom, valueLen, too]
            refine ⟨1, false, ⟨0, by decide⟩, ⟨0, by decide⟩, by simp, .done body, ?_, ?_, ?_⟩
            · simp only [Bool.false_eq_true, false_iff]
              rw [costEq]
              omega
            · intro h; cases h
            · intro _; exact ⟨rfl, rfl⟩
        | Id label =>
          have aw : AtomWidth (p.atoms.val[i.val]'hiLt) = 1 := by rw [atom]; rfl
          have isOne : isIdAtom (p.atoms.val[i.val]'hiLt) = true := by rw [atom]; rfl
          have kind' : idCountFrom p.atoms.val i.val =
              1 + idCountFrom p.atoms.val i1.val := by
            simpa [isOne] using kind
          have costEq : CompletionCost p.atoms.val i.val =
              1 + 1 + CompletionCost p.atoms.val i1.val := by
            rw [step1, aw]
          by_cases zero : remBase.val = 0
          · have eqZero : remBase = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj zero
            have rOne : remaining.val = 1 := by dsimp [remBase] at zero; omega
            have body : budgetBody p (remaining, ids, i) =
                .ok (.done (false, (⟨0, by decide⟩ : Std.Usize),
                  (⟨0, by decide⟩ : Std.Usize))) := by
              simp [budgetBody, domain.completion_budget_loop.body, test, sepTrue, notZero,
                subSep, idx, atom, eqZero]
            refine ⟨1, false, ⟨0, by decide⟩, ⟨0, by decide⟩, by simp, .done body, ?_, ?_, ?_⟩
            · simp only [Bool.false_eq_true, false_iff]
              rw [costEq]
              omega
            · intro h; cases h
            · intro _; exact ⟨rfl, rfl⟩
          · have pos : 1 ≤ remBase.val := by omega
            have pos' : 1 ≤ remaining.val - 1 := by simpa [remBase] using pos
            let rem1 : Std.Usize := ⟨remBase.val - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le ..) remBase.bound⟩
            have subEq : remBase - (⟨1, by decide⟩ : Std.Usize) = Result.ok rem1 := by
              apply UScalar.sub_eq_ok_iff.mpr
              dsimp [rem1]; omega
            have neqZero : ¬ remBase = (⟨0, by decide⟩ : Std.Usize) := by
              intro h; have hv := congrArg UScalar.val h; simp at hv; omega
            have idsRoom : ids.val + 1 < UScalarTy.Usize.size := by omega
            let ids1 : Std.Usize := ⟨ids.val + 1, idsRoom⟩
            have idsEq : ids + (⟨1, by decide⟩ : Std.Usize) = Result.ok ids1 :=
              UScalar.add_eq_ok_iff.mpr rfl
            have body : budgetBody p (remaining, ids, i) =
                .ok (.cont (rem1, ids1, i1)) := by
              simp [budgetBody, domain.completion_budget_loop.body, test, sepTrue, notZero,
                subSep, idx, atom, neqZero, subEq, idsEq, inc]
            have hrem1 : rem1.val + CompletionCost p.atoms.val i1.val < UScalarTy.Usize.size := by
              dsimp [rem1, remBase]; omega
            have hids1 : ids1.val + idCountFrom p.atoms.val i1.val < UScalarTy.Usize.size := by
              dsimp [ids1]; omega
            obtain ⟨steps, b, r, ids', bound, run, iff, good, bad⟩ :=
              ih i1 rem1 ids1 hd1 hi1 hrem1 hids1
            refine ⟨steps + 1, b, r, ids', by simp; omega, .cont body run, ?_, ?_, ?_⟩
            · rw [iff, costEq]
              dsimp [rem1, remBase]
              constructor <;> intro h <;> omega
            · intro hb
              obtain ⟨h1, h2⟩ := good hb
              have h1' : r.val + CompletionCost p.atoms.val i1.val =
                  remaining.val - 1 - 1 := by simpa [rem1, remBase] using h1
              refine ⟨?_, ?_⟩
              · rw [costEq]; omega
              · dsimp [ids1] at h2
                rw [h2, kind']
                omega
            · exact bad
      · have rz : remaining.val = 0 := by omega
        have eqZero : remaining = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj rz
        have body : budgetBody p (remaining, ids, i) =
            .ok (.done (false, (⟨0, by decide⟩ : Std.Usize),
              (⟨0, by decide⟩ : Std.Usize))) := by
          simp [budgetBody, domain.completion_budget_loop.body, test, sepTrue, eqZero]
        have costPos : 1 ≤ CompletionCost p.atoms.val i.val := by
          have s := step
          rw [ite_eq_right sepZero] at s
          omega
        refine ⟨1, false, ⟨0, by decide⟩, ⟨0, by decide⟩, by simp, .done body, ?_, ?_, ?_⟩
        · simp; omega
        · intro h; cases h
        · intro _; exact ⟨rfl, rfl⟩

private theorem budget_loop_runs (p : domain.Pattern) (remaining ids i : Std.Usize)
    (hi : i.val ≤ p.atoms.val.length)
    (hrem : remaining.val + CompletionCost p.atoms.val i.val < UScalarTy.Usize.size)
    (hids : ids.val + idCountFrom p.atoms.val i.val < UScalarTy.Usize.size) :
    ∃ steps b r ids', steps ≤ (p.atoms.val.length - i.val) + 1 ∧
      Runs (budgetBody p)
        (remaining, ids, i) steps (.ok (b, r, ids')) ∧
      (b = true ↔ CompletionCost p.atoms.val i.val ≤ remaining.val) ∧
      (b = true → r.val + CompletionCost p.atoms.val i.val = remaining.val ∧
        ids'.val = ids.val + idCountFrom p.atoms.val i.val) ∧
      (b = false → r.val = 0 ∧ ids'.val = 0) :=
  budget_loop_runs_aux p (p.atoms.val.length - i.val) i remaining ids rfl hi hrem hids

private theorem completion_budget_spec (p : domain.Pattern) (scope : name.Name) :
    ∃ possible budget ids,
      domain.completion_budget p scope = .ok (possible, budget, ids) ∧
      (possible = true ↔ Reaches p scope) ∧
      (possible = true →
        budget.val = 65536 - PathBytes (scope.segments.val.map NameFields.octets) -
          CompletionCost p.atoms.val scope.segments.val.length ∧
        ids.val = idCountFrom p.atoms.val scope.segments.val.length) := by
  obtain ⟨rb, rbe, rbiff⟩ := pattern_reaches p scope
  by_cases hr : Reaches p scope
  · have rbt : rb = true := rbiff.mpr hr
    subst rbt
    obtain ⟨len, lene, lenspec⟩ := spelled_length_spec scope
    obtain ⟨hatoms, hsegs, hcompat, hbudget⟩ := hr
    have within : PathBytes (scope.segments.val.map NameFields.octets) ≤ 65536 := by omega
    have lenVal : len.val = PathBytes (scope.segments.val.map NameFields.octets) := by
      rw [lenspec, ite_eq_left within]
    have notLong : ¬ len > (⟨65536, by decide⟩ : Std.Usize) := by
      change ¬ (65536 < len.val)
      omega
    have sizeLarge : 200000 < UScalarTy.Usize.size := by decide
    let remaining : Std.Usize := ⟨65536 - len.val, by omega⟩
    have hRemVal : remaining.val = 65536 - len.val := rfl
    have toBig : len.val ≤ 65536 := by omega
    have subEq : (⟨65536, by decide⟩ : Std.Usize) - len = Result.ok remaining := by
      apply UScalar.sub_eq_ok_iff.mpr
      dsimp [remaining]; omega
    have iVal : (Slice.len scope.segments).val = scope.segments.val.length := Slice.len_val _
    have segsEq : name.Name.impl.segments scope = .ok scope.segments := rfl
    have hi : (Slice.len scope.segments).val ≤ p.atoms.val.length := by
      rw [iVal]; exact hcompat.1
    have costLe : CompletionCost p.atoms.val scope.segments.val.length ≤ remaining.val := by
      dsimp [remaining]
      rw [lenVal]
      omega
    have remainingSmall : remaining.val ≤ 65536 := by
      dsimp [remaining]; rw [lenVal]; omega
    have hrem : remaining.val + CompletionCost p.atoms.val (Slice.len scope.segments).val <
        UScalarTy.Usize.size := by
      rw [iVal, hRemVal, lenVal]
      omega
    have hids : (⟨0, by decide⟩ : Std.Usize).val +
        idCountFrom p.atoms.val (Slice.len scope.segments).val < UScalarTy.Usize.size := by
      unfold idCountFrom
      rw [iVal]
      simp
      have countLe := countIDs_le_length (p.atoms.val.drop scope.segments.val.length)
      have dropLen : (p.atoms.val.drop scope.segments.val.length).length =
          p.atoms.val.length - scope.segments.val.length := List.length_drop
      omega
    obtain ⟨steps, b, r, ids', bound, run, iff, good, bad⟩ :=
      budget_loop_runs p remaining (⟨0, by decide⟩) (Slice.len scope.segments)
        hi hrem hids
    have stepsSmall : steps ≤ 257 := by
      have hb := hcompat.1
      have ha := hatoms
      rw [iVal] at bound
      omega
    have stepsBound : steps ≤ LoopBound.steps
        ((remaining, ((⟨0, by decide⟩ : Std.Usize), Slice.len scope.segments)) :
          Std.Usize × Std.Usize × Std.Usize) := by
      change steps ≤ UScalarTy.Usize.size - remaining.val
      omega
    have loopEq : domain.completion_budget_loop p remaining (⟨0, by decide⟩)
        (Slice.len scope.segments) = .ok (b, r, ids') := run.iterate_eq stepsBound
    have exec : domain.completion_budget p scope = .ok (b, r, ids') := by
      unfold domain.completion_budget
      simp only [rbe, bind_ok, ite_true, lene, notLong, ite_false, subEq,
        segsEq, loopEq]
    have bIff : b = true ↔ Reaches p scope := by
      rw [iff]
      unfold Reaches
      constructor
      · intro h
        exact ⟨hatoms, hsegs, hcompat, hbudget⟩
      · intro h
        obtain ⟨_, _, _, hb⟩ := h
        rw [iVal, hRemVal, lenVal]
        omega
    refine ⟨b, r, ids', exec, bIff, ?_⟩
    intro hb
    have hb' : b = true := hb
    obtain ⟨goodR, goodIds⟩ := good hb'
    refine ⟨?_, ?_⟩
    · rw [iVal, hRemVal, lenVal] at goodR
      omega
    · rw [goodIds]
      rw [iVal]
      simp
  · have rbf : rb = false := by
      cases rb
      · rfl
      · exact (hr (rbiff.mp rfl)).elim
    subst rbf
    have exec : domain.completion_budget p scope =
        .ok (false, (⟨0, by decide⟩ : Std.Usize), (⟨0, by decide⟩ : Std.Usize)) := by
      unfold domain.completion_budget
      simp only [rbe, bind_ok, Bool.false_eq_true, ite_false]
    refine ⟨false, ⟨0, by decide⟩, ⟨0, by decide⟩, exec, ?_, ?_⟩
    · constructor
      · intro h; cases h
      · intro h; exact (hr h).elim
    · intro h; cases h

/-! ## Common prefix, hole compatibility, ID counts and hole cost -/

private theorem shared_ne_known (a b : Str) :
    core.cmp.impls.PartialEqShared.ne alloc.string.PartialEqString a b =
      .ok (decide (a ≠ b)) := by
  change (alloc.string.String.eq a b >>= _) = _
  rw [textEquality]
  by_cases h : a = b <;> simp [h]

private theorem common_prefix_loop_runs_aux (left right : name.Name) (length : Std.Usize)
    (hl : length.val ≤ left.segments.val.length)
    (hr : length.val ≤ right.segments.val.length) :
    ∀ (d : Nat) (i : Std.Usize), length.val - i.val = d → i.val ≤ length.val →
    ∃ steps b, steps ≤ (length.val - i.val) + 1 ∧
      Runs (fun j => domain.common_prefix_loop.body left right length j) i steps (.ok b) ∧
      (b = true ↔ ∀ j (_h1 : i.val ≤ j) (h2 : j < length.val),
        left.segments.val[j]'(Nat.lt_of_lt_of_le h2 hl) =
          right.segments.val[j]'(Nat.lt_of_lt_of_le h2 hr)) := by
  intro d
  induction d with
  | zero =>
    intro i hd hi
    have heq : i.val = length.val := by omega
    have notlt : ¬ i < length := by
      change ¬ i.val < length.val
      omega
    have body : domain.common_prefix_loop.body left right length i = .ok (.done true) := by
      simp only [domain.common_prefix_loop.body, notlt, ite_false]
    refine ⟨1, true, by omega, .done body, ?_⟩
    simp only [true_iff]
    intro j h1 h2
    omega
  | succ k ih =>
    intro i hd hi
    have hiLt : i.val < length.val := by omega
    have test : i < length := by change i.val < length.val; exact hiLt
    have i1Room : i.val + 1 < UScalarTy.Usize.size := by
      have := left.segments.bound; omega
    let i1 : Std.Usize := ⟨i.val + 1, i1Room⟩
    have i1Val : i1.val = i.val + 1 := rfl
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
      UScalar.add_eq_ok_iff.mpr rfl
    have hiLeft : i.val < left.segments.val.length := by omega
    have hiRight : i.val < right.segments.val.length := by omega
    have idxL : Slice.index_usize left.segments i = .ok left.segments.val[i.val] :=
      Slice.index_usize_of_lt _ _ hiLeft
    have idxR : Slice.index_usize right.segments i = .ok right.segments.val[i.val] :=
      Slice.index_usize_of_lt _ _ hiRight
    have leftSeg : name.Name.impl.segments left = .ok left.segments := rfl
    have rightSeg : name.Name.impl.segments right = .ok right.segments := rfl
    by_cases same : left.segments.val[i.val] = right.segments.val[i.val]
    · have neFalse : core.cmp.impls.PartialEqShared.ne alloc.string.PartialEqString
          left.segments.val[i.val] right.segments.val[i.val] = .ok false := by
        rw [shared_ne_known]
        simp [same]
      have body : domain.common_prefix_loop.body left right length i =
          .ok (.cont i1) := by
        unfold domain.common_prefix_loop.body
        simp only [test, ite_true, leftSeg, rightSeg, bind_ok, idxL, idxR, neFalse,
          Bool.false_eq_true, ite_false, inc]
      obtain ⟨steps, b, bound, run, iff⟩ :=
        ih i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
      refine ⟨steps + 1, b, by dsimp [i1] at bound ⊢; omega, .cont body run, ?_⟩
      rw [iff]
      constructor
      · intro rest j h1 h2
        by_cases eqj : j = i.val
        · subst j; exact same
        · exact rest j (by omega) h2
      · intro all j h1 h2
        have h1' : i.val + 1 ≤ j := by simpa [i1] using h1
        exact all j (by omega) h2
    · have neTrue : core.cmp.impls.PartialEqShared.ne alloc.string.PartialEqString
          left.segments.val[i.val] right.segments.val[i.val] = .ok true := by
        rw [shared_ne_known]
        simp [same]
      have body : domain.common_prefix_loop.body left right length i =
          .ok (.done false) := by
        unfold domain.common_prefix_loop.body
        simp only [test, ite_true, leftSeg, rightSeg, bind_ok, idxL, idxR, neTrue,
          ite_true]
      refine ⟨1, false, by omega, .done body, ?_⟩
      constructor
      · intro impossible; cases impossible
      · intro all
        exact (same (all i.val (Nat.le_refl _) hiLt)).elim

private theorem common_prefix_spec (left right : name.Name) (length : Std.Usize)
    (hl : length.val ≤ left.segments.val.length)
    (hr : length.val ≤ right.segments.val.length) :
    ∃ b, domain.common_prefix left right length = .ok b ∧
      (b = true ↔ ∀ j (hj : j < length.val),
        left.segments.val[j]'(Nat.lt_of_lt_of_le hj hl) =
          right.segments.val[j]'(Nat.lt_of_lt_of_le hj hr)) := by
  have zero : (⟨0, by decide⟩ : Std.Usize).val = 0 := rfl
  obtain ⟨steps, b, bound, run, iff⟩ :=
    common_prefix_loop_runs_aux left right length hl hr
      (length.val - (⟨0, by decide⟩ : Std.Usize).val) ⟨0, by decide⟩ rfl (by simp)
  have stepsBound : steps ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    change steps ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val
    have := left.segments.bound
    omega
  have loopEq : domain.common_prefix_loop left right length ⟨0, by decide⟩ = .ok b :=
    run.iterate_eq stepsBound
  have exec : domain.common_prefix left right length = .ok b := by
    unfold domain.common_prefix
    exact loopEq
  refine ⟨b, exec, ?_⟩
  rw [iff]
  constructor
  · intro h j hj
    exact h j (Nat.zero_le _) hj
  · intro h j h1 h2
    exact h j h2

private def HoleFrom (p : domain.Pattern) (hole : name.Name) (lo hi : Nat) : Prop :=
  ∀ j (_hj : j < hi), lo ≤ j →
    match p.atoms.val[j]? with
    | some (.Literal value) => hole.segments.val[j]? = some value
    | some (.Id _) => ∃ seg, hole.segments.val[j]? = some seg ∧ seg.bytes.val ≠ []
    | none => True

private def HoleCompatible (p : domain.Pattern) (hole : name.Name) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ p.atoms.val.length ∧ hi ≤ hole.segments.val.length ∧
    HoleFrom p hole lo hi

private theorem hole_pattern_compatible_loop_runs_aux (p : domain.Pattern) (hole : name.Name)
    (stop : Std.Usize)
    (htP : stop.val ≤ p.atoms.val.length)
    (htH : stop.val ≤ hole.segments.val.length) :
    ∀ (d : Nat) (i : Std.Usize), stop.val - i.val = d → i.val ≤ stop.val →
    ∃ steps b, steps ≤ (stop.val - i.val) + 1 ∧
      Runs (fun j => domain.hole_pattern_compatible_loop.body p hole stop j) i steps (.ok b) ∧
      (b = true ↔ HoleFrom p hole i.val stop.val) := by
  intro d
  induction d with
  | zero =>
    intro i hd pos
    have heq : i.val = stop.val := by omega
    have notlt : ¬ i < stop := by change ¬ i.val < stop.val; omega
    have body : domain.hole_pattern_compatible_loop.body p hole stop i = .ok (.done true) := by
      simp only [domain.hole_pattern_compatible_loop.body, notlt, ite_false]
    refine ⟨1, true, by omega, .done body, ?_⟩
    simp only [true_iff]
    intro j hj hlo
    omega
  | succ k ih =>
    intro i hd pos
    have hiLt : i.val < stop.val := by omega
    have test : i < stop := by change i.val < stop.val; exact hiLt
    have hiP : i.val < p.atoms.val.length := by omega
    have hiH : i.val < hole.segments.val.length := by omega
    have idxP : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        p.atoms i = .ok p.atoms.val[i.val] := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
        Slice.index_usize_of_lt _ _ hiP]
    have idxH : Slice.index_usize hole.segments i = .ok hole.segments.val[i.val] :=
      Slice.index_usize_of_lt _ _ hiH
    have segEq : name.Name.impl.segments hole = .ok hole.segments := rfl
    have i1Room : i.val + 1 < UScalarTy.Usize.size := by
      have := hole.segments.bound; omega
    let i1 : Std.Usize := ⟨i.val + 1, i1Room⟩
    have i1Val : i1.val = i.val + 1 := rfl
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
      UScalar.add_eq_ok_iff.mpr rfl
    cases atom : p.atoms.val[i.val] with
    | Literal value =>
      have atomSome : p.atoms.val[i.val]? = some (.Literal value) := by
        rw [List.getElem?_eq_getElem hiP, atom]
      have holeSome : hole.segments.val[i.val]? = some hole.segments.val[i.val] :=
        List.getElem?_eq_getElem hiH
      by_cases same : value = hole.segments.val[i.val]
      · have neFalse : core.cmp.impls.PartialEqShared.ne alloc.string.PartialEqString
            value hole.segments.val[i.val] = .ok false := by
          rw [shared_ne_known]
          simp [same]
        have body : domain.hole_pattern_compatible_loop.body p hole stop i =
            .ok (.cont i1) := by
          unfold domain.hole_pattern_compatible_loop.body
          simp only [test, ite_true, segEq, bind_ok, idxH, idxP, atom, neFalse,
            Bool.false_eq_true, ite_false, inc]
        have hd1 : stop.val - i1.val = k := by dsimp [i1]; omega
        obtain ⟨steps, b, bound, run, iff⟩ :=
          ih i1 hd1 (by dsimp [i1]; omega)
        refine ⟨steps + 1, b, by dsimp [i1] at bound ⊢; omega, .cont body run, ?_⟩
        rw [iff]
        constructor
        · intro rest j hj hlo
          by_cases eqj : j = i.val
          · subst j
            simp only [atomSome]
            rw [holeSome]
            exact congrArg some same.symm
          · exact rest j hj (by omega)
        · intro all j hj hlo
          exact all j hj (by omega)
      · have neTrue : core.cmp.impls.PartialEqShared.ne alloc.string.PartialEqString
            value hole.segments.val[i.val] = .ok true := by
          rw [shared_ne_known]
          simp [same]
        have body : domain.hole_pattern_compatible_loop.body p hole stop i =
            .ok (.done false) := by
          unfold domain.hole_pattern_compatible_loop.body
          simp only [test, ite_true, segEq, bind_ok, idxH, idxP, atom, neTrue, ite_true]
        refine ⟨1, false, by omega, .done body, ?_⟩
        constructor
        · intro impossible; cases impossible
        · intro all
          have got := all i.val hiLt (Nat.le_refl _)
          simp only [atomSome] at got
          rw [holeSome] at got
          exact (same (Option.some.inj got).symm).elim
    | Id label =>
      have atomSome : p.atoms.val[i.val]? = some (.Id label) := by
        rw [List.getElem?_eq_getElem hiP, atom]
      have holeSome : hole.segments.val[i.val]? = some hole.segments.val[i.val] :=
        List.getElem?_eq_getElem hiH
      have emptySpec : alloc.string.String.is_empty hole.segments.val[i.val] =
          .ok (decide (hole.segments.val[i.val].bytes.val = [])) := textIsEmpty _
      by_cases empty : hole.segments.val[i.val].bytes.val = []
      · have isEmptyTrue : alloc.string.String.is_empty hole.segments.val[i.val] =
            .ok true := by
          rw [emptySpec]; simp [empty]
        have body : domain.hole_pattern_compatible_loop.body p hole stop i =
            .ok (.done false) := by
          unfold domain.hole_pattern_compatible_loop.body
          simp only [test, ite_true, segEq, bind_ok, idxH, idxP, atom, isEmptyTrue,
            ite_true]
        refine ⟨1, false, by omega, .done body, ?_⟩
        constructor
        · intro impossible; cases impossible
        · intro all
          have got := all i.val hiLt (Nat.le_refl _)
          simp only [atomSome] at got
          obtain ⟨seg, hseg, hnon⟩ := got
          rw [holeSome] at hseg
          have hEq : seg = hole.segments.val[i.val] := (Option.some.inj hseg).symm
          subst seg
          exact (hnon empty).elim
      · have isEmptyFalse : alloc.string.String.is_empty hole.segments.val[i.val] =
            .ok false := by
          rw [emptySpec]; simp [empty]
        have body : domain.hole_pattern_compatible_loop.body p hole stop i =
            .ok (.cont i1) := by
          unfold domain.hole_pattern_compatible_loop.body
          simp only [test, ite_true, segEq, bind_ok, idxH, idxP, atom, isEmptyFalse,
            Bool.false_eq_true, ite_false, inc]
        have hd1 : stop.val - i1.val = k := by dsimp [i1]; omega
        obtain ⟨steps, b, bound, run, iff⟩ :=
          ih i1 hd1 (by dsimp [i1]; omega)
        refine ⟨steps + 1, b, by dsimp [i1] at bound ⊢; omega, .cont body run, ?_⟩
        rw [iff]
        constructor
        · intro rest j hj hlo
          by_cases eqj : j = i.val
          · subst j
            simp only [atomSome]
            exact ⟨hole.segments.val[i.val], holeSome, by simp [empty]⟩
          · exact rest j hj (by omega)
        · intro all j hj hlo
          exact all j hj (by omega)

private theorem hole_pattern_compatible_spec (p : domain.Pattern) (hole : name.Name)
    (lo hi : Std.Usize)
    (hfrom : lo.val ≤ hi.val)
    (htP : hi.val ≤ p.atoms.val.length)
    (htH : hi.val ≤ hole.segments.val.length) :
    ∃ b, domain.hole_pattern_compatible p hole lo hi = .ok b ∧
      (b = true ↔ HoleCompatible p hole lo.val hi.val) := by
  obtain ⟨steps, b, bound, run, iff⟩ :=
    hole_pattern_compatible_loop_runs_aux p hole hi htP htH
      (hi.val - lo.val) lo rfl hfrom
  have stepsBound : steps ≤ LoopBound.steps lo := by
    change steps ≤ UScalarTy.Usize.size - lo.val
    have := hole.segments.bound
    omega
  have loopEq : domain.hole_pattern_compatible_loop p hole hi lo = .ok b :=
    run.iterate_eq stepsBound
  have exec : domain.hole_pattern_compatible p hole lo hi = .ok b := by
    unfold domain.hole_pattern_compatible
    exact loopEq
  refine ⟨b, exec, ?_⟩
  rw [iff]
  exact ⟨fun h => ⟨hfrom, htP, htH, h⟩, fun h => h.2.2.2⟩


private def idCountRange (atoms : List domain.Atom) (i stop : Nat) : Nat :=
  countIDs ((atoms.drop i).take (stop - i))

private theorem idCountRange_step {atoms : List domain.Atom} {i stop : Nat}
    (hi : i < stop) (hstop : stop ≤ atoms.length) :
    idCountRange atoms i stop =
      (if isIdAtom (atoms[i]'(by omega)) then 1 else 0) +
        idCountRange atoms (i + 1) stop := by
  unfold idCountRange
  have hdrop := List.drop_eq_getElem_cons (l := atoms) (i := i) (by omega)
  rw [hdrop]
  have htake : (atoms[i]'(by omega) :: atoms.drop (i + 1)).take (stop - i) =
      atoms[i]'(by omega) :: (atoms.drop (i + 1)).take (stop - (i + 1)) := by
    obtain ⟨k, hk⟩ : ∃ k, stop - i = k + 1 := ⟨stop - i - 1, by omega⟩
    have hk' : stop - (i + 1) = k := by omega
    rw [hk, hk']
    rfl
  rw [htake]
  rfl

private theorem idCountRange_zero {atoms : List domain.Atom} {i stop : Nat}
    (hi : i = stop) : idCountRange atoms i stop = 0 := by
  subst hi
  unfold idCountRange
  simp [countIDs]

private theorem idCountRange_le_length (atoms : List domain.Atom) (i stop : Nat) :
    idCountRange atoms i stop ≤ atoms.length := by
  unfold idCountRange
  have h1 := countIDs_le_length ((atoms.drop i).take (stop - i))
  have h2 : ((atoms.drop i).take (stop - i)).length ≤ atoms.length := by
    rw [List.length_take, List.length_drop]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
  omega

private abbrev idCountBody (p : domain.Pattern) (stop : Std.Usize)
    (st : Std.Usize × Std.Usize) : Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize) :=
  match st with
  | (count, i) => domain.hole_id_count_loop.body p stop count i

private theorem hole_id_count_loop_runs_aux (p : domain.Pattern) (stop : Std.Usize)
    (ht : stop.val ≤ p.atoms.val.length) :
    ∀ (d : Nat) (i count : Std.Usize), stop.val - i.val = d → i.val ≤ stop.val →
      count.val + idCountRange p.atoms.val i.val stop.val < UScalarTy.Usize.size →
      ∃ steps r, steps ≤ (stop.val - i.val) + 1 ∧
        Runs (idCountBody p stop) (count, i) steps (.ok r) ∧
        r.val = count.val + idCountRange p.atoms.val i.val stop.val := by
  intro d
  induction d with
  | zero =>
    intro i count hd pos hcount
    have heq : i.val = stop.val := by omega
    have notlt : ¬ i < stop := by change ¬ i.val < stop.val; omega
    have body : idCountBody p stop (count, i) = .ok (.done count) := by
      simp only [idCountBody, domain.hole_id_count_loop.body, notlt, ite_false]
    refine ⟨1, count, by omega, .done body, ?_⟩
    rw [idCountRange_zero (i := i.val) (stop := stop.val) heq]
    omega
  | succ k ih =>
    intro i count hd pos hcount
    have hiLt : i.val < stop.val := by omega
    have test : i < stop := by change i.val < stop.val; exact hiLt
    have hiP : i.val < p.atoms.val.length := by omega
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        p.atoms i = .ok p.atoms.val[i.val] := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
        Slice.index_usize_of_lt _ _ hiP]
    have iRoom : i.val + 1 < UScalarTy.Usize.size := by
      have := p.atoms.bound; omega
    let i1 : Std.Usize := ⟨i.val + 1, iRoom⟩
    have i1Val : i1.val = i.val + 1 := rfl
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
      UScalar.add_eq_ok_iff.mpr rfl
    have hd1 : stop.val - i1.val = k := by omega
    have pos1 : i1.val ≤ stop.val := by omega
    have stepRange := idCountRange_step (atoms := p.atoms.val) (i := i.val) (stop := stop.val)
      hiLt (by omega)
    cases atom : p.atoms.val[i.val] with
    | Literal label =>
      have isZero : isIdAtom (p.atoms.val[i.val]'(by omega)) = false := by
        rw [atom]; rfl
      have rangeEq : idCountRange p.atoms.val i.val stop.val =
          idCountRange p.atoms.val i1.val stop.val := by
        have := stepRange
        rw [isZero] at this
        have h' : i.val + 1 = i1.val := rfl
        simpa [isZero, h'] using this
      have hcount1 : count.val + idCountRange p.atoms.val i1.val stop.val <
          UScalarTy.Usize.size := by omega
      have body : idCountBody p stop (count, i) = .ok (.cont (count, i1)) := by
        simp [idCountBody, domain.hole_id_count_loop.body, test, idx, atom, inc]
      obtain ⟨steps, r, bound, run, result⟩ := ih i1 count hd1 pos1 hcount1
      refine ⟨steps + 1, r, by omega, .cont body run, ?_⟩
      rw [result, rangeEq]
    | Id label =>
      have isOne : isIdAtom (p.atoms.val[i.val]'(by omega)) = true := by
        rw [atom]; rfl
      have rangeEq : idCountRange p.atoms.val i.val stop.val =
          1 + idCountRange p.atoms.val i1.val stop.val := by
        simpa [isOne, i1] using stepRange
      have countRoom : count.val + 1 < UScalarTy.Usize.size := by omega
      let count1 : Std.Usize := ⟨count.val + 1, countRoom⟩
      have count1Val : count1.val = count.val + 1 := rfl
      have addEq : count + (⟨1, by decide⟩ : Std.Usize) = Result.ok count1 :=
        UScalar.add_eq_ok_iff.mpr rfl
      have hcount1 : count1.val + idCountRange p.atoms.val i1.val stop.val <
          UScalarTy.Usize.size := by omega
      have body : idCountBody p stop (count, i) = .ok (.cont (count1, i1)) := by
        simp [idCountBody, domain.hole_id_count_loop.body, test, idx, atom, addEq, inc]
      obtain ⟨steps, r, bound, run, result⟩ := ih i1 count1 hd1 pos1 hcount1
      refine ⟨steps + 1, r, by omega, .cont body run, ?_⟩
      rw [result]
      omega

private theorem hole_id_count_spec (p : domain.Pattern) (lo stop : Std.Usize)
    (hfrom : lo.val ≤ stop.val)
    (ht : stop.val ≤ p.atoms.val.length) :
    ∃ r, domain.hole_id_count p lo stop = .ok r ∧
      r.val = idCountRange p.atoms.val lo.val stop.val := by
  have hcount : (⟨0, by decide⟩ : Std.Usize).val +
      idCountRange p.atoms.val lo.val stop.val < UScalarTy.Usize.size := by
    have le := idCountRange_le_length p.atoms.val lo.val stop.val
    have bound := p.atoms.bound
    change 0 + idCountRange p.atoms.val lo.val stop.val < UScalarTy.Usize.size
    omega
  obtain ⟨steps, r, bound, run, result⟩ :=
    hole_id_count_loop_runs_aux p stop ht (stop.val - lo.val) lo (⟨0, by decide⟩)
      rfl hfrom hcount
  have stepsBound : steps ≤ LoopBound.steps ((⟨0, by decide⟩ : Std.Usize), lo) := by
    have z : (⟨0, by decide⟩ : Std.Usize).val = 0 := rfl
    change steps ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val
    rw [z]
    have h := p.atoms.bound
    omega
  have loopEq : domain.hole_id_count_loop p stop (⟨0, by decide⟩) lo = .ok r :=
    run.iterate_eq stepsBound
  refine ⟨r, ?_, ?_⟩
  · unfold domain.hole_id_count
    exact loopEq
  · simpa using result

private def holeExtraAt (p : domain.Pattern) (hole : name.Name) (i : Nat) : Nat :=
  match p.atoms.val[i]?, hole.segments.val[i]? with
  | some (.Id _), some seg => seg.bytes.val.length - 1
  | _, _ => 0

private def holeCostAux (p : domain.Pattern) (hole : name.Name) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, i => holeExtraAt p hole i + holeCostAux p hole k (i + 1)

private def holeCostRange (p : domain.Pattern) (hole : name.Name) (i stop : Nat) : Nat :=
  holeCostAux p hole (stop - i) i

private theorem holeCostRange_step (p : domain.Pattern) (hole : name.Name) {i stop : Nat}
    (hi : i < stop) :
    holeCostRange p hole i stop =
      holeExtraAt p hole i + holeCostRange p hole (i + 1) stop := by
  unfold holeCostRange
  have hs : stop - i = (stop - (i + 1)) + 1 := by omega
  rw [hs]
  rfl

private theorem holeCostRange_zero (p : domain.Pattern) (hole : name.Name) {i stop : Nat}
    (hi : i = stop) : holeCostRange p hole i stop = 0 := by
  subst hi
  unfold holeCostRange holeCostAux
  simp

private abbrev holeCostBody (p : domain.Pattern) (hole : name.Name) (stop budget : Std.Usize)
    (st : Std.Usize × Std.Usize) : Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize) :=
  match st with
  | (cost, i) => domain.hole_cost_loop.body p hole stop budget cost i

private theorem hole_cost_loop_runs_aux (p : domain.Pattern) (hole : name.Name)
    (lo stop budget : Std.Usize)
    (htP : stop.val ≤ p.atoms.val.length)
    (htH : stop.val ≤ hole.segments.val.length)
    (hb : budget.val + 1 < UScalarTy.Usize.size)
    (nonempty : ∀ j (_hj : j < stop.val), lo.val ≤ j →
      match p.atoms.val[j]? with
      | some (.Id _) => ∀ seg, hole.segments.val[j]? = some seg → seg.bytes.val ≠ []
      | _ => True) :
    ∀ (d : Nat) (i cost : Std.Usize), stop.val - i.val = d → i.val ≤ stop.val →
      lo.val ≤ i.val → cost.val ≤ budget.val →
      ∃ steps r, steps ≤ (stop.val - i.val) + 1 ∧
        Runs (holeCostBody p hole stop budget) (cost, i) steps (.ok r) ∧
        r.val = if cost.val + holeCostRange p hole i.val stop.val ≤ budget.val
                then cost.val + holeCostRange p hole i.val stop.val
                else budget.val + 1 := by
  intro d
  induction d with
  | zero =>
    intro i cost hd pos hlo hcost
    have heq : i.val = stop.val := by omega
    have notlt : ¬ i < stop := by change ¬ i.val < stop.val; omega
    have body : holeCostBody p hole stop budget (cost, i) = .ok (.done cost) := by
      simp only [holeCostBody, domain.hole_cost_loop.body, notlt, ite_false]
    refine ⟨1, cost, by omega, .done body, ?_⟩
    rw [holeCostRange_zero p hole (i := i.val) (stop := stop.val) heq]
    simp only [Nat.add_zero]
    rw [ite_eq_left hcost]
  | succ k ih =>
    intro i cost hd pos hlo hcost
    have hiLt : i.val < stop.val := by omega
    have test : i < stop := by change i.val < stop.val; exact hiLt
    have hiP : i.val < p.atoms.val.length := by omega
    have hiH : i.val < hole.segments.val.length := by omega
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        p.atoms i = .ok p.atoms.val[i.val] := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
        Slice.index_usize_of_lt _ _ hiP]
    have iRoom : i.val + 1 < UScalarTy.Usize.size := by
      have := p.atoms.bound; omega
    let i1 : Std.Usize := ⟨i.val + 1, iRoom⟩
    have i1Val : i1.val = i.val + 1 := rfl
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
      UScalar.add_eq_ok_iff.mpr rfl
    have hd1 : stop.val - i1.val = k := by omega
    have pos1 : i1.val ≤ stop.val := by omega
    have hlo1 : lo.val ≤ i1.val := by omega
    have rangeStep := holeCostRange_step p hole hiLt
    cases atom : p.atoms.val[i.val] with
    | Literal label =>
      have extraZero : holeExtraAt p hole i.val = 0 := by
        unfold holeExtraAt
        rw [List.getElem?_eq_getElem hiP, atom]
      have rangeEq : holeCostRange p hole i.val stop.val =
          holeCostRange p hole i1.val stop.val := by
        have := rangeStep
        rw [extraZero, Nat.zero_add] at this
        simpa [i1] using this
      have hcost1 : cost.val + holeCostRange p hole i1.val stop.val ≤ budget.val ↔
          cost.val + holeCostRange p hole i.val stop.val ≤ budget.val := by
        rw [rangeEq]
      have body : holeCostBody p hole stop budget (cost, i) =
          .ok (.cont (cost, i1)) := by
        simp [holeCostBody, domain.hole_cost_loop.body, test, idx, atom, inc]
      obtain ⟨steps, r, bound, run, result⟩ := ih i1 cost hd1 pos1 hlo1 hcost
      refine ⟨steps + 1, r, by omega, .cont body run, ?_⟩
      rw [result, rangeEq]
    | Id label =>
      have atomSome : p.atoms.val[i.val]? = some (.Id label) := by
        rw [List.getElem?_eq_getElem hiP, atom]
      have holeSome : hole.segments.val[i.val]? = some hole.segments.val[i.val] :=
        List.getElem?_eq_getElem hiH
      have segNe : hole.segments.val[i.val].bytes.val ≠ [] := by
        have got := nonempty i.val hiLt hlo
        rw [atomSome] at got
        exact got hole.segments.val[i.val] holeSome
      have extraVal : holeExtraAt p hole i.val =
          hole.segments.val[i.val].bytes.val.length - 1 := by
        unfold holeExtraAt
        rw [atomSome, holeSome]
      have rangeEq : holeCostRange p hole i.val stop.val =
          holeExtraAt p hole i.val + holeCostRange p hole i1.val stop.val := by
        simpa [i1] using rangeStep
      have segEq : name.Name.impl.segments hole = .ok hole.segments := rfl
      have idxH : Slice.index_usize hole.segments i = .ok hole.segments.val[i.val] :=
        Slice.index_usize_of_lt _ _ hiH
      have lenSpec : alloc.string.String.len hole.segments.val[i.val] =
          .ok hole.segments.val[i.val].bytes.len := rfl
      have lenVal : hole.segments.val[i.val].bytes.len.val =
          hole.segments.val[i.val].bytes.val.length := Slice.len_val _
      have nonZero : hole.segments.val[i.val].bytes.len ≠
          (⟨0, by decide⟩ : Std.Usize) := by
        intro h
        have hv := congrArg UScalar.val h
        have hlen0 : hole.segments.val[i.val].bytes.val.length = 0 := by
          rw [← lenVal]; simpa using hv
        exact segNe (List.length_eq_zero_iff.mp hlen0)
      let extra : Std.Usize := ⟨hole.segments.val[i.val].bytes.val.length - 1,
        by have := hole.segments.val[i.val].bytes.bound; omega⟩
      have extraVal' : extra.val = hole.segments.val[i.val].bytes.val.length - 1 := rfl
      have lenPos : 1 ≤ hole.segments.val[i.val].bytes.val.length :=
        List.length_pos_iff.mpr segNe
      have subExtra : hole.segments.val[i.val].bytes.len - (⟨1, by decide⟩ : Std.Usize) =
          Result.ok extra := by
        apply UScalar.sub_eq_ok_iff.mpr
        dsimp [extra]; rw [lenVal]; omega
      have remSafe : cost.val ≤ budget.val := hcost
      let rem : Std.Usize := ⟨budget.val - cost.val,
        Nat.lt_of_le_of_lt (Nat.sub_le ..) budget.bound⟩
      have subRem : budget - cost = Result.ok rem := by
        apply UScalar.sub_eq_ok_iff.mpr
        dsimp [rem]; omega
      let budgetPlus : Std.Usize := ⟨budget.val + 1, hb⟩
      have addBudget : budget + (⟨1, by decide⟩ : Std.Usize) = Result.ok budgetPlus :=
        UScalar.add_eq_ok_iff.mpr rfl
      by_cases over : extra.val > rem.val
      · -- no room for this extra cost
        have overU : extra > rem := over
        have body : holeCostBody p hole stop budget (cost, i) =
            .ok (.done budgetPlus) := by
          simp [holeCostBody, domain.hole_cost_loop.body, test, idx, atom, segEq,
            idxH, lenSpec, nonZero, subExtra, subRem, overU, addBudget]
        refine ⟨1, budgetPlus, by omega, .done body, ?_⟩
        have hnot : ¬ cost.val +
            ((hole.segments.val[i.val].bytes.val.length - 1) +
              holeCostRange p hole i1.val stop.val) ≤ budget.val := by
          dsimp [rem, extra] at over
          omega
        rw [rangeEq, extraVal, ite_eq_right hnot]
      · have fits : extra.val ≤ rem.val := by omega
        have addSafe : cost.val + extra.val < UScalarTy.Usize.size := by
          dsimp [rem] at fits; have := budget.bound; omega
        let cost1 : Std.Usize := ⟨cost.val + extra.val, addSafe⟩
        have cost1Val : cost1.val = cost.val + extra.val := rfl
        have addEq : cost + extra = Result.ok cost1 :=
          UScalar.add_eq_ok_iff.mpr rfl
        have hcost1 : cost1.val ≤ budget.val := by
          dsimp [rem] at fits; omega
        have notOverU : ¬ extra > rem := by
          change ¬ extra.val > rem.val; omega
        have body : holeCostBody p hole stop budget (cost, i) =
            .ok (.cont (cost1, i1)) := by
          simp [holeCostBody, domain.hole_cost_loop.body, test, idx, atom, segEq,
            idxH, lenSpec, nonZero, subExtra, subRem, notOverU, addEq, inc]
        obtain ⟨steps, r, bound, run, result⟩ := ih i1 cost1 hd1 pos1 hlo1 hcost1
        refine ⟨steps + 1, r, by omega, .cont body run, ?_⟩
        have hEq : cost1.val + holeCostRange p hole i1.val stop.val =
            cost.val + holeCostRange p hole i.val stop.val := by
          rw [rangeEq, extraVal]
          dsimp [cost1]
          omega
        rw [result, hEq]

private theorem hole_cost_spec (p : domain.Pattern) (hole : name.Name)
    (lo stop budget : Std.Usize)
    (hfrom : lo.val ≤ stop.val)
    (htP : stop.val ≤ p.atoms.val.length)
    (htH : stop.val ≤ hole.segments.val.length)
    (hb : budget.val + 1 < UScalarTy.Usize.size)
    (nonempty : ∀ j (_hj : j < stop.val), lo.val ≤ j →
      match p.atoms.val[j]? with
      | some (.Id _) => ∀ seg, hole.segments.val[j]? = some seg → seg.bytes.val ≠ []
      | _ => True) :
    ∃ r, domain.hole_cost p hole lo stop budget = .ok r ∧
      r.val = if holeCostRange p hole lo.val stop.val ≤ budget.val
              then holeCostRange p hole lo.val stop.val else budget.val + 1 := by
  obtain ⟨steps, r, bound, run, result⟩ :=
    hole_cost_loop_runs_aux p hole lo stop budget htP htH hb nonempty
      (stop.val - lo.val) lo (⟨0, by decide⟩) rfl hfrom (Nat.le_refl _)
      (by change 0 ≤ budget.val; omega)
  have stepsBound : steps ≤ LoopBound.steps
      (((⟨0, by decide⟩ : Std.Usize), lo) : Std.Usize × Std.Usize) := by
    have z : (⟨0, by decide⟩ : Std.Usize).val = 0 := rfl
    change steps ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val
    rw [z]
    have h := p.atoms.bound
    omega
  have loopEq : domain.hole_cost_loop p hole stop budget (⟨0, by decide⟩) lo = .ok r :=
    run.iterate_eq stepsBound
  refine ⟨r, ?_, ?_⟩
  · unfold domain.hole_cost
    exact loopEq
  · simpa using result

/-! ## Escape-cost counting and saturating arithmetic -/

private theorem list_exists_not_mem_of_nodup_card_lt {α β : Type} [DecidableEq α]
    [Fintype β] (f : β → α) (hf : Function.Injective f)
    {l : List α} (nd : l.Nodup) (cover : ∀ a ∈ l, ∃ b, f b = a)
    (hlt : l.length < Fintype.card β) :
    ∃ b : β, f b ∉ l := by
  classical
  let S : Finset α := Finset.univ.image f
  have hS : S.card = Fintype.card β := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  let L : Finset α := l.toFinset
  have hL : L.card = l.length := List.toFinset_card_of_nodup nd
  have sub : L ⊆ S := by
    intro a ha
    rw [List.mem_toFinset] at ha
    obtain ⟨b, hb⟩ := cover a ha
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
  by_contra h
  push Not at h
  have ssub : S ⊆ L := by
    intro a ha
    obtain ⟨b, _hb, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (h b)
  have heq := Finset.Subset.antisymm sub ssub
  have hc := congrArg Finset.card heq
  rw [hS, hL] at hc
  omega

private theorem mem_of_nodup_card_eq {α β : Type} [DecidableEq α]
    [Fintype β] (f : β → α) (hf : Function.Injective f)
    {l : List α} (nd : l.Nodup) (cover : ∀ a ∈ l, ∃ b, f b = a)
    (heq : l.length = Fintype.card β) :
    ∀ b : β, f b ∈ l := by
  classical
  let S : Finset α := Finset.univ.image f
  have hS : S.card = Fintype.card β := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  let L : Finset α := l.toFinset
  have hL : L.card = l.length := List.toFinset_card_of_nodup nd
  have sub : L ⊆ S := by
    intro a ha
    rw [List.mem_toFinset] at ha
    obtain ⟨b, hb⟩ := cover a ha
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
  have eq : L = S := Finset.eq_of_subset_of_card_le sub (by omega)
  intro b
  have memS : f b ∈ S := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
  rw [← eq, List.mem_toFinset] at memS
  exact memS

private def EdgeValid (e : domain.RegionEdge) : Prop :=
  e.length.val = e.label.bytes.val.length ∧ OpenID e.label.bytes.val

private def EdgesValid (edges : List domain.RegionEdge) : Prop :=
  ∀ e ∈ edges, EdgeValid e

private def DistinctLabels : List domain.RegionEdge → Prop
  | [] => True
  | e :: rest => (∀ x ∈ rest, x.label.bytes.val ≠ e.label.bytes.val) ∧
      DistinctLabels rest

private theorem DistinctLabels.nodup_labels (edges : List domain.RegionEdge) :
    DistinctLabels edges →
      (edges.map (fun e => e.label.bytes.val)).Nodup := by
  induction edges with
  | nil => intro _; simp
  | cons e rest ih =>
    intro h
    rw [List.map_cons, List.nodup_cons]
    obtain ⟨ne, dr⟩ := h
    refine ⟨?_, ih dr⟩
    intro mem
    rw [List.mem_map] at mem
    obtain ⟨x, hx, heq⟩ := mem
    exact ne x hx heq

private def edgeLabels (edges : List domain.RegionEdge) : List (List Std.U8) :=
  edges.map (fun e => e.label.bytes.val)

private def countLenEdges (n : Nat) (edges : List domain.RegionEdge) : Nat :=
  (edges.filter (fun e => decide (e.length.val = n))).length

private theorem countLenEdges_step (n : Nat) (e : domain.RegionEdge)
    (rest : List domain.RegionEdge) :
    countLenEdges n (e :: rest) =
      (if e.length.val = n then 1 else 0) + countLenEdges n rest := by
  unfold countLenEdges
  by_cases h : e.length.val = n
  · simp [h]
    exact Nat.add_comm _ 1
  · simp [h]

private theorem countLenEdges_nil (n : Nat) : countLenEdges n [] = 0 := rfl

private theorem filter_cons_length (b : List Std.U8) (l : List (List Std.U8)) (n : Nat) :
    ((b :: l).filter (fun bs => decide (bs.length = n))).length =
      (if b.length = n then 1 else 0) +
        (l.filter (fun bs => decide (bs.length = n))).length := by
  by_cases h : b.length = n
  · simp [h]
    exact Nat.add_comm _ 1
  · simp [h]

private theorem countLenEdges_eq_filter_labels (edges : List domain.RegionEdge)
    (valid : EdgesValid edges) (n : Nat) :
    countLenEdges n edges =
      ((edgeLabels edges).filter (fun bs => decide (bs.length = n))).length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have ve : EdgeValid e := valid e List.mem_cons_self
    have vr : EdgesValid rest := fun x hx => valid x (List.mem_cons_of_mem e hx)
    have ih' := ih vr
    have hfl : ((edgeLabels (e :: rest)).filter
        (fun bs => decide (bs.length = n))).length =
        (if e.label.bytes.val.length = n then 1 else 0) +
          ((edgeLabels rest).filter (fun bs => decide (bs.length = n))).length := by
      unfold edgeLabels
      rw [List.map_cons, filter_cons_length]
    rw [countLenEdges_step, hfl, ih']
    by_cases h : e.length.val = n
    · have hb : e.label.bytes.val.length = n := by rw [← ve.1]; exact h
      simp [h, hb]
    · have hb : e.label.bytes.val.length ≠ n := by
        intro he; apply h; rw [ve.1]; exact he
      simp [h, hb]

private theorem countLenEdges_le_length (n : Nat) (edges : List domain.RegionEdge) :
    countLenEdges n edges ≤ edges.length := by
  unfold countLenEdges
  exact List.length_filter_le _ _

private def countLenFrom (n : Nat) (edges : List domain.RegionEdge) (i : Nat) : Nat :=
  countLenEdges n (edges.drop i)

private theorem countLenFrom_step (n : Nat) (edges : List domain.RegionEdge)
    {i : Nat} (hi : i < edges.length) :
    countLenFrom n edges i =
      (if (edges[i]'hi).length.val = n then 1 else 0) +
        countLenFrom n edges (i + 1) := by
  unfold countLenFrom
  rw [List.drop_eq_getElem_cons hi, countLenEdges_step]

private theorem countLenFrom_length (n : Nat) (edges : List domain.RegionEdge) :
    countLenFrom n edges edges.length = 0 := by
  unfold countLenFrom
  rw [List.drop_length]
  rfl

private theorem filtered_labels_nodup (edges : List domain.RegionEdge)
    (distinct : DistinctLabels edges) (n : Nat) :
    ((edgeLabels edges).filter (fun bs => decide (bs.length = n))).Nodup := by
  apply List.Nodup.filter (p := fun bs : List Std.U8 => decide (bs.length = n))
  exact distinct.nodup_labels edges

private theorem filtered_labels_cover (edges : List domain.RegionEdge)
    (valid : EdgesValid edges) (n : Nat) :
    ∀ bs ∈ (edgeLabels edges).filter (fun bs => decide (bs.length = n)),
      ∃ b : SegmentCounts.OpenIDList n,
        (fun x : SegmentCounts.OpenIDList n => x.val) b = bs := by
  intro bs hbs
  rw [List.mem_filter] at hbs
  obtain ⟨hmem, hlen⟩ := hbs
  unfold edgeLabels at hmem
  rw [List.mem_map] at hmem
  obtain ⟨e, he, rfl⟩ := hmem
  have hv := valid e he
  have hlen' : e.label.bytes.val.length = n := decide_eq_true_eq.mp hlen
  exact ⟨⟨e.label.bytes.val, hlen', hv.2⟩, rfl⟩

private def oneU : Std.Usize := ⟨1, by decide⟩
private def twoU : Std.Usize := ⟨2, by decide⟩
private def c125 : Std.Usize := ⟨125, by decide⟩
private def c1920 : Std.Usize := ⟨1920, by decide⟩
private def c61440 : Std.Usize := ⟨61440, by decide⟩
private def c1048576 : Std.Usize := ⟨1048576, by decide⟩

private theorem nodup_cover_length_le_card {α β : Type} [DecidableEq α] [Fintype β]
    (f : β → α) (hf : Function.Injective f) {l : List α} (nd : l.Nodup)
    (cover : ∀ a ∈ l, ∃ b, f b = a) :
    l.length ≤ Fintype.card β := by
  classical
  let S : Finset α := Finset.univ.image f
  have hS : S.card = Fintype.card β := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  have hL : l.toFinset.card = l.length := List.toFinset_card_of_nodup nd
  have sub : l.toFinset ⊆ S := by
    intro a ha
    rw [List.mem_toFinset] at ha
    obtain ⟨b, hb⟩ := cover a ha
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
  have := Finset.card_le_card sub
  omega

private theorem exists_escape_of_count_lt (edges : List domain.RegionEdge)
    (valid : EdgesValid edges) (distinct : DistinctLabels edges) (n : Nat)
    (hlt : countLenEdges n edges < Fintype.card (SegmentCounts.OpenIDList n)) :
    ∃ bs, OpenID bs ∧ bs.length = n ∧ ∀ e ∈ edges, e.label.bytes.val ≠ bs := by
  let l := (edgeLabels edges).filter (fun bs => decide (bs.length = n))
  have nd := filtered_labels_nodup edges distinct n
  have cover := filtered_labels_cover edges valid n
  have hlen : l.length = countLenEdges n edges :=
    (countLenEdges_eq_filter_labels edges valid n).symm
  have hlt' : l.length < Fintype.card (SegmentCounts.OpenIDList n) := by omega
  obtain ⟨b, hb⟩ := list_exists_not_mem_of_nodup_card_lt
    (fun x : SegmentCounts.OpenIDList n => x.val) Subtype.val_injective nd cover hlt'
  refine ⟨b.val, b.2.2, b.2.1, ?_⟩
  intro e he heq
  apply hb
  rw [List.mem_filter]
  refine ⟨?_, decide_eq_true_eq.mpr b.2.1⟩
  unfold edgeLabels
  exact List.mem_map.mpr ⟨e, he, heq⟩

private theorem label_mem_of_count_le (edges : List domain.RegionEdge)
    (valid : EdgesValid edges) (distinct : DistinctLabels edges) (n : Nat)
    (hle : Fintype.card (SegmentCounts.OpenIDList n) ≤ countLenEdges n edges)
    {bs : List Std.U8} (hopen : OpenID bs) (hlen : bs.length = n) :
    ∃ e ∈ edges, e.label.bytes.val = bs := by
  let l := (edgeLabels edges).filter (fun bs => decide (bs.length = n))
  have nd := filtered_labels_nodup edges distinct n
  have cover := filtered_labels_cover edges valid n
  have hlenEq : l.length = countLenEdges n edges :=
    (countLenEdges_eq_filter_labels edges valid n).symm
  have leCard : l.length ≤ Fintype.card (SegmentCounts.OpenIDList n) :=
    nodup_cover_length_le_card
      (fun x : SegmentCounts.OpenIDList n => x.val) Subtype.val_injective nd cover
  have hlFilter : l.length = ((edgeLabels edges).filter
      (fun bs => decide (bs.length = n))).length := rfl
  have hle' : Fintype.card (SegmentCounts.OpenIDList n) ≤ l.length := by
    rw [hlFilter]
    rwa [countLenEdges_eq_filter_labels edges valid n] at hle
  have heq : l.length = Fintype.card (SegmentCounts.OpenIDList n) := by omega
  have all := mem_of_nodup_card_eq
    (fun x : SegmentCounts.OpenIDList n => x.val) Subtype.val_injective nd cover heq
  have mem : bs ∈ l := all ⟨bs, hlen, hopen⟩
  rw [List.mem_filter] at mem
  obtain ⟨inLabels, _⟩ := mem
  unfold edgeLabels at inLabels
  rw [List.mem_map] at inLabels
  obtain ⟨e, he, heq'⟩ := inLabels
  exact ⟨e, he, heq'⟩

private def countStep (children : Slice domain.RegionEdge) (target : Std.Usize)
    (used i : Std.Usize) : Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize) := do
  let i1 := Slice.len children
  if i < i1
  then
    let re ← Slice.index_usize children i
    let used1 ← if re.length = target then used + oneU else Result.ok used
    let i2 ← i + oneU
    Result.ok (ControlFlow.cont (used1, i2))
  else Result.ok (ControlFlow.done used)

private theorem count_loop_runs (children : Slice domain.RegionEdge) (target : Std.Usize)
    (body : Std.Usize × Std.Usize → Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize))
    (hbody : ∀ used i, body (used, i) = countStep children target used i) :
    ∀ (d : Nat) (i used : Std.Usize), children.val.length - i.val = d →
      i.val ≤ children.val.length →
      used.val + countLenFrom target.val children.val i.val < UScalarTy.Usize.size →
      ∃ steps r, steps ≤ (children.val.length - i.val) + 1 ∧
        Runs body (used, i) steps (.ok r) ∧
        r.val = used.val + countLenFrom target.val children.val i.val := by
  intro d
  induction d with
  | zero =>
    intro i used hd pos hbound
    have heq : i.val = children.val.length := by omega
    have notlt : ¬ i < Slice.len children := by
      change ¬ i.val < (Slice.len children).val
      rw [Slice.len_val]; omega
    have step : countStep children target used i = .ok (.done used) := by
      simp [countStep, notlt]
    have hv : body (used, i) = .ok (.done used) := by rw [hbody, step]
    refine ⟨1, used, by omega, .done hv, ?_⟩
    have h0 : countLenFrom target.val children.val i.val = 0 := by
      rw [heq]
      exact countLenFrom_length target.val children.val
    rw [h0]
    omega
  | succ k ih =>
    intro i used hd pos hbound
    have hiLt : i.val < children.val.length := by omega
    have test : i < Slice.len children := by
      change i.val < (Slice.len children).val
      rw [Slice.len_val]; exact hiLt
    have idx : Slice.index_usize children i = .ok children.val[i.val] :=
      Slice.index_usize_of_lt _ _ hiLt
    have iRoom : i.val + 1 < UScalarTy.Usize.size := by
      have := children.bound; omega
    let i1 : Std.Usize := ⟨i.val + 1, iRoom⟩
    have i1Val : i1.val = i.val + 1 := rfl
    have inc : i + oneU = Result.ok i1 := UScalar.add_eq_ok_iff.mpr rfl
    have hd1 : children.val.length - i1.val = k := by omega
    have pos1 : i1.val ≤ children.val.length := by omega
    have stepCount := countLenFrom_step target.val children.val hiLt
    by_cases same : (children.val[i.val]).length.val = target.val
    · have eqU : children.val[i.val].length = target := UScalar.val_inj same
      have addRoom : used.val + 1 < UScalarTy.Usize.size := by
        have hc := stepCount
        simp [same] at hc
        omega
      let used1 : Std.Usize := ⟨used.val + 1, addRoom⟩
      have used1Val : used1.val = used.val + 1 := rfl
      have addEq : used + oneU = Result.ok used1 := UScalar.add_eq_ok_iff.mpr rfl
      have step : countStep children target used i = .ok (.cont (used1, i1)) := by
        simp [countStep, test, idx, eqU, addEq, inc]
      have hv : body (used, i) = .ok (.cont (used1, i1)) := by rw [hbody, step]
      have hcntI : countLenFrom target.val children.val i.val =
          1 + countLenFrom target.val children.val i1.val := by
        rw [stepCount]
        simp [same, ← i1Val]
      have hbound1 : used1.val + countLenFrom target.val children.val i1.val <
          UScalarTy.Usize.size := by
        rw [hcntI] at hbound
        omega
      obtain ⟨steps, r, bound, run, result⟩ := ih i1 used1 hd1 pos1 hbound1
      refine ⟨steps + 1, r, by omega, .cont hv run, ?_⟩
      rw [result]
      omega
    · have eqFalse : children.val[i.val].length ≠ target := by
        intro h; exact same (congrArg UScalar.val h)
      have step : countStep children target used i = .ok (.cont (used, i1)) := by
        simp [countStep, test, idx, eqFalse, inc]
      have hv : body (used, i) = .ok (.cont (used, i1)) := by rw [hbody, step]
      have hcntI : countLenFrom target.val children.val i.val =
          countLenFrom target.val children.val i1.val := by
        rw [stepCount]
        simp [same, ← i1Val]
      have hbound1 : used.val + countLenFrom target.val children.val i1.val <
          UScalarTy.Usize.size := by
        rw [hcntI] at hbound
        exact hbound
      obtain ⟨steps, r, bound, run, result⟩ := ih i1 used hd1 pos1 hbound1
      refine ⟨steps + 1, r, by omega, .cont hv run, ?_⟩
      rw [result]
      rw [hcntI]


@[reducible] private def satPass (x acc cap c : Std.Usize) (k : Std.Usize → Result β) : Result β := do
  if x != (⟨0, by decide⟩ : Std.Usize) then
    if acc < cap then
      let i ← cap / c
      if x > i then k cap
      else
        let product ← x * c
        let i1 ← cap - acc
        if product > i1 then k cap
        else
          let sum ← acc + product
          k sum
    else k acc
  else k acc

private def satContribution (x acc cap c : Std.Usize) : Result Std.Usize :=
  satPass x acc cap c Result.ok

private theorem satPass_spec (x acc cap c : Std.Usize) (k : Std.Usize → Result β)
    (hc : c.val ≠ 0) (hcap : cap.val < UScalarTy.Usize.size)
    (hacc : acc.val ≤ cap.val) :
    ∃ r, satContribution x acc cap c = Result.ok r ∧
      satPass x acc cap c k = k r ∧
      r.val = min cap.val (acc.val + x.val * c.val) := by
  have hcPos : 0 < c.val := Nat.pos_of_ne_zero hc
  by_cases hx : x.val = 0
  · have hxEq : x = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj hx
    have bn : (x != (⟨0, by decide⟩ : Std.Usize)) = false := by
      rw [bne_eq_false_iff_eq]; exact hxEq
    have body : satPass x acc cap c k = k acc := by
      simp [satPass, bn]
    refine ⟨acc, ?_, body, ?_⟩
    · change satPass x acc cap c Result.ok = Result.ok acc
      simp [satPass, bn]
    · rw [hx, Nat.zero_mul, Nat.add_zero, Nat.min_eq_right hacc]
  · have bn : (x != (⟨0, by decide⟩ : Std.Usize)) = true := by
      rw [bne_iff_ne]
      intro h
      apply hx
      have := congrArg UScalar.val h
      simpa using this
    by_cases haccLt : acc.val < cap.val
    · have ltU : acc < cap := haccLt
      let q : Std.Usize := ⟨cap.val / c.val,
        Nat.lt_of_le_of_lt (Nat.div_le_self cap.val c.val) hcap⟩
      have qVal : q.val = cap.val / c.val := rfl
      have divEq : cap / c = Result.ok q :=
        UScalar.div_eq_ok_iff.mpr ⟨hc, rfl⟩
      by_cases hgt : q.val < x.val
      · have ltUQ : q < x := hgt
        have body : satPass x acc cap c k = k cap := by
          simp [satPass, bn, ltU, divEq, q, ltUQ]
        have res : satContribution x acc cap c = Result.ok cap := by
          change satPass x acc cap c Result.ok = Result.ok cap
          simp [satPass, bn, ltU, divEq, q, ltUQ]
        refine ⟨cap, res, body, ?_⟩
        have divLt : cap.val / c.val < x.val := by rw [← qVal]; exact hgt
        have hltMul : cap.val < x.val * c.val :=
          Nat.lt_mul_of_div_lt divLt hcPos
        rw [Nat.min_eq_left]
        omega
      · have hle : x.val ≤ cap.val / c.val := by
          rw [← qVal]; omega
        have mulLe : x.val * c.val ≤ cap.val :=
          (Nat.le_div_iff_mul_le hcPos).mp hle
        have mulLt : x.val * c.val < UScalarTy.Usize.size := by omega
        let prod : Std.Usize := ⟨x.val * c.val, mulLt⟩
        have prodVal : prod.val = x.val * c.val := rfl
        have mulEq : x * c = Result.ok prod :=
          UScalar.mul_eq_ok_iff.mpr rfl
        have roomLt : cap.val - acc.val < UScalarTy.Usize.size :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) hcap
        let room : Std.Usize := ⟨cap.val - acc.val, roomLt⟩
        have roomVal : room.val = cap.val - acc.val := rfl
        have subEq : cap - acc = Result.ok room := by
          apply UScalar.sub_eq_ok_iff.mpr
          dsimp [room]
          omega
        by_cases over : room.val < prod.val
        · have ltRoom : room < prod := over
          have body : satPass x acc cap c k = k cap := by
            simp [satPass, bn, ltU, divEq, mulEq, subEq, prod, room, ltRoom]
          have res : satContribution x acc cap c = Result.ok cap := by
            change satPass x acc cap c Result.ok = Result.ok cap
            simp [satPass, bn, ltU, divEq, mulEq, subEq, prod, room, ltRoom]
          refine ⟨cap, res, body, ?_⟩
          rw [Nat.min_eq_left]
          dsimp [room, prod] at over
          omega
        · have fits : prod.val ≤ room.val := Nat.le_of_not_gt over
          have sumLt : acc.val + prod.val < UScalarTy.Usize.size := by
            dsimp [room] at fits; omega
          let sum : Std.Usize := ⟨acc.val + prod.val, sumLt⟩
          have sumVal : sum.val = acc.val + prod.val := rfl
          have sumEq : acc + prod = Result.ok sum :=
            UScalar.add_eq_ok_iff.mpr rfl
          have notOverU : ¬ room < prod := by
            change ¬ room.val < prod.val; omega
          have notLtQ : ¬ q < x := fun h => hgt h
          have body : satPass x acc cap c k = k sum := by
            simp [satPass, bn, ltU, divEq, mulEq, subEq, notLtQ, notOverU, sumEq, sum]
          have res : satContribution x acc cap c = Result.ok sum := by
            change satPass x acc cap c Result.ok = Result.ok sum
            simp [satPass, bn, ltU, divEq, mulEq, subEq, notLtQ, notOverU, sumEq, sum]
          refine ⟨sum, res, body, ?_⟩
          have sumLe : acc.val + x.val * c.val ≤ cap.val := by
            dsimp [prod, room] at fits; omega
          rw [Nat.min_eq_right sumLe]
    · have eqCap : acc.val = cap.val := by omega
      have notLt : ¬ acc < cap := fun h => haccLt h
      have body : satPass x acc cap c k = k acc := by
        simp [satPass, bn, notLt]
      have res : satContribution x acc cap c = Result.ok acc := by
        change satPass x acc cap c Result.ok = Result.ok acc
        simp [satPass, bn, notLt]
      refine ⟨acc, res, body, ?_⟩
      rw [Nat.min_eq_left (by omega)]
      omega

private theorem satContribution_spec (x acc cap c : Std.Usize)
    (hc : c.val ≠ 0) (hcap : cap.val < UScalarTy.Usize.size)
    (hacc : acc.val ≤ cap.val) :
    ∃ r, satContribution x acc cap c = Result.ok r ∧
      r.val = min cap.val (acc.val + x.val * c.val) := by
  obtain ⟨r, hres, _, hval⟩ := satPass_spec x acc cap c Result.ok hc hcap hacc
  exact ⟨r, hres, hval⟩

private theorem satPass_of_result {x acc cap c next : Std.Usize}
    {k : Std.Usize → Result β} (hc : c.val ≠ 0)
    (hcap : cap.val < UScalarTy.Usize.size) (hacc : acc.val ≤ cap.val)
    (hres : satContribution x acc cap c = Result.ok next) :
    satPass x acc cap c k = k next := by
  obtain ⟨r, hr, hpass, _⟩ := satPass_spec x acc cap c k hc hcap hacc
  have : r = next := Result.ok.inj (hr.symm.trans hres)
  rw [hpass, this]

private def zeroU : Std.Usize := ⟨0, by decide⟩

private theorem zeroU_val : zeroU.val = 0 := rfl

private theorem min_cap_add (cap a b : Nat) :
    min cap (min cap a + b) = min cap (a + b) := by
  by_cases ha : a ≤ cap
  · rw [Nat.min_eq_right ha]
  · have hca : cap ≤ a := by omega
    rw [Nat.min_eq_left hca]
    rw [Nat.min_eq_left (by omega : cap ≤ cap + b)]
    rw [Nat.min_eq_left (by omega : cap ≤ a + b)]

private theorem min_cap_zero (cap a : Nat) :
    min cap (0 + a) = min cap a := by
  rw [Nat.zero_add]

private theorem prev_combination (wm3 wm2 wm1 w0 L : Nat) (hL : 3 ≤ L)
    (h3 : wm3 = if L = 3 then 0 else encCard (L - 4))
    (h2 : wm2 = encCard (L - 3))
    (h1 : wm1 = encCard (L - 2))
    (h0 : w0 = encCard (L - 1)) :
    w0 * 125 + wm1 * 1920 + wm2 * 61440 + wm3 * 1048576 = encCard L := by
  rw [h3, h2, h1, h0]
  by_cases e3 : L = 3
  · subst L
    rfl
  · rw [ite_eq_right e3]
    by_cases e4 : L = 4
    · subst L
      rfl
    · have hrec : encCard L =
          125 * encCard (L - 1) + 1920 * encCard (L - 2) +
            61440 * encCard (L - 3) + 1048576 * encCard (L - 4) := by
        have hL' : L = (L - 4) + 4 := by omega
        conv_lhs => rw [hL']
        rw [show encCard ((L - 4) + 4) =
            125 * encCard ((L - 4) + 3) + 1920 * encCard ((L - 4) + 2) +
              61440 * encCard ((L - 4) + 1) + 1048576 * encCard (L - 4) from rfl]
        have a0 : L - 1 = (L - 4) + 3 := by omega
        have a1 : L - 2 = (L - 4) + 2 := by omega
        have a2 : L - 3 = (L - 4) + 1 := by omega
        rw [a0, a1, a2]
      rw [hrec]
      omega

private theorem count_loop_via (children : Slice domain.RegionEdge) (target : Std.Usize)
    (body : Std.Usize × Std.Usize → Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize))
    (hbody : ∀ used i, body (used, i) = countStep children target used i) :
    ∃ r, iterate body UScalarTy.Usize.size (zeroU, zeroU) = Result.ok r ∧
      r.val = countLenEdges target.val children.val := by
  have hbound : zeroU.val + countLenFrom target.val children.val zeroU.val <
      UScalarTy.Usize.size := by
    rw [zeroU_val]
    have le := countLenEdges_le_length target.val children.val
    simp only [countLenFrom, List.drop_zero]
    have := children.bound
    omega
  obtain ⟨steps, r, bound, run, result⟩ :=
    count_loop_runs children target body hbody children.val.length zeroU zeroU rfl
      (by simp [zeroU_val]) hbound
  have stepsBound : steps ≤ UScalarTy.Usize.size := by
    have := children.bound
    omega
  refine ⟨r, run.iterate_eq stepsBound, ?_⟩
  simpa [zeroU_val, countLenFrom] using result

private theorem escape_loop0_count (children : Slice domain.RegionEdge) :
    ∃ r, domain.escape_cost_loop0 children zeroU zeroU = Result.ok r ∧
      r.val = countLenEdges 1 children.val := by
  let body : Std.Usize × Std.Usize → Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize) :=
    fun st => match st with
      | (used, i) => domain.escape_cost_loop0.body children used i
  have hbody : ∀ used i, body (used, i) = countStep children oneU used i := by
    intro used i
    rfl
  obtain ⟨r, hiter, hval⟩ := count_loop_via children oneU body hbody
  refine ⟨r, ?_, ?_⟩
  · unfold domain.escape_cost_loop0
    change iterate body UScalarTy.Usize.size (zeroU, zeroU) = Result.ok r
    simpa [body, zeroU, oneU] using hiter
  · simpa [oneU] using hval

private theorem escape_loop1_count (children : Slice domain.RegionEdge) :
    ∃ r, domain.escape_cost_loop1 children zeroU zeroU = Result.ok r ∧
      r.val = countLenEdges 2 children.val := by
  let body : Std.Usize × Std.Usize → Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize) :=
    fun st => match st with
      | (used, i) => domain.escape_cost_loop1.body children used i
  have hbody : ∀ used i, body (used, i) = countStep children twoU used i := by
    intro used i
    rfl
  obtain ⟨r, hiter, hval⟩ := count_loop_via children twoU body hbody
  refine ⟨r, ?_, ?_⟩
  · unfold domain.escape_cost_loop1
    change iterate body UScalarTy.Usize.size (zeroU, zeroU) = Result.ok r
    simpa [body, zeroU] using hiter
  · simpa [twoU] using hval

private theorem escape_loop2_count (children : Slice domain.RegionEdge) (length : Std.Usize) :
    ∃ r, domain.escape_cost_loop2_loop0 children length zeroU zeroU = Result.ok r ∧
      r.val = countLenEdges length.val children.val := by
  let body : Std.Usize × Std.Usize → Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize) :=
    fun st => match st with
      | (used, i) => domain.escape_cost_loop2_loop0.body children length used i
  have hbody : ∀ used i, body (used, i) = countStep children length used i := by
    intro used i
    rfl
  obtain ⟨r, hiter, hval⟩ := count_loop_via children length body hbody
  refine ⟨r, ?_, ?_⟩
  · unfold domain.escape_cost_loop2_loop0
    change iterate body UScalarTy.Usize.size (zeroU, zeroU) = Result.ok r
    simpa [body, zeroU] using hiter
  · exact hval

private theorem escape_loop3_count (children : Slice domain.RegionEdge) (length : Std.Usize) :
    ∃ r, domain.escape_cost_loop3_loop0 children length zeroU zeroU = Result.ok r ∧
      r.val = countLenEdges length.val children.val := by
  let body : Std.Usize × Std.Usize → Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize) :=
    fun st => match st with
      | (used, i) => domain.escape_cost_loop3_loop0.body children length used i
  have hbody : ∀ used i, body (used, i) = countStep children length used i := by
    intro used i
    rfl
  obtain ⟨r, hiter, hval⟩ := count_loop_via children length body hbody
  refine ⟨r, ?_, ?_⟩
  · unfold domain.escape_cost_loop3_loop0
    change iterate body UScalarTy.Usize.size (zeroU, zeroU) = Result.ok r
    simpa [body, zeroU] using hiter
  · exact hval

private abbrev EscapeState :=
  Std.Usize × Std.Usize × Std.Usize × Std.Usize × Std.Usize

private def EscapeInv (edges : List domain.RegionEdge) (maxLen : Std.Usize)
    (wm3 wm2 wm1 w0 length : Std.Usize) : Prop :=
  3 ≤ length.val ∧ length.val ≤ maxLen.val + 2 ∧
    wm3.val = (if length.val = 3 then 0 else encCard (length.val - 4)) ∧
    wm2.val = encCard (length.val - 3) ∧
    wm1.val = encCard (length.val - 2) ∧
    w0.val = encCard (length.val - 1) ∧
    ∀ bs, OpenID bs → bs.length ≤ maxLen.val → bs.length < length.val →
      ∃ e ∈ edges, e.label.bytes.val = bs

private theorem escape_body2_step (children : Slice domain.RegionEdge)
    (inf cap maxLen wm3 wm2 wm1 w0 length next next1 next2 next3 used pre succ : Std.Usize)
    (hn0 : satContribution w0 zeroU cap c125 = Result.ok next)
    (hn1 : satContribution wm1 next cap c1920 = Result.ok next1)
    (hn2 : satContribution wm2 next1 cap c61440 = Result.ok next2)
    (hn3 : satContribution wm3 next2 cap c1048576 = Result.ok next3)
    (hused : domain.escape_cost_loop2_loop0 children length zeroU zeroU = Result.ok used)
    (hpre : length - oneU = Result.ok pre)
    (hsucc : length + oneU = Result.ok succ)
    (hcap : cap.val < UScalarTy.Usize.size)
    (hle : length.val ≤ maxLen.val) :
    domain.escape_cost_loop2.body children inf cap maxLen wm3 wm2 wm1 w0 length =
      if used < next3 then Result.ok (ControlFlow.done pre)
      else Result.ok (ControlFlow.cont (wm2, wm1, w0, next3, succ)) := by
  have hc125 : c125.val ≠ 0 := by decide
  have hc1920 : c1920.val ≠ 0 := by decide
  have hc61440 : c61440.val ≠ 0 := by decide
  have hc1048576 : c1048576.val ≠ 0 := by decide
  have hleNext (x acc : Std.Usize) (hres : satContribution x acc cap c125 = Result.ok next) : True := trivial
  have nextLe : next.val ≤ cap.val := by
    obtain ⟨r, hr, hval⟩ := satContribution_spec w0 zeroU cap c125 hc125 hcap (by rw [zeroU_val]; omega)
    have : r = next := Result.ok.inj (hr.symm.trans hn0)
    rw [← this, hval]; exact Nat.min_le_left _ _
  have next1Le : next1.val ≤ cap.val := by
    obtain ⟨r, hr, hval⟩ := satContribution_spec wm1 next cap c1920 hc1920 hcap nextLe
    have : r = next1 := Result.ok.inj (hr.symm.trans hn1)
    rw [← this, hval]; exact Nat.min_le_left _ _
  have next2Le : next2.val ≤ cap.val := by
    obtain ⟨r, hr, hval⟩ := satContribution_spec wm2 next1 cap c61440 hc61440 hcap next1Le
    have : r = next2 := Result.ok.inj (hr.symm.trans hn2)
    rw [← this, hval]; exact Nat.min_le_left _ _
  unfold domain.escape_cost_loop2.body
  rw [ite_eq_left (show length ≤ maxLen from hle)]
  change satPass w0 zeroU cap c125 (fun next =>
    satPass wm1 next cap c1920 (fun next1 =>
      satPass wm2 next1 cap c61440 (fun next2 =>
        satPass wm3 next2 cap c1048576 (fun next3 => do
          let used ← domain.escape_cost_loop2_loop0 children length zeroU zeroU
          if used < next3 then
            let inf1 ← length - oneU
            Result.ok (ControlFlow.done inf1)
          else
            let length1 ← length + oneU
            Result.ok (ControlFlow.cont (wm2, wm1, w0, next3, length1)))))) =
    (if used < next3 then Result.ok (ControlFlow.done pre)
      else Result.ok (ControlFlow.cont (wm2, wm1, w0, next3, succ)))
  rw [satPass_of_result hc125 hcap (by rw [zeroU_val]; omega) hn0]
  rw [satPass_of_result hc1920 hcap nextLe hn1]
  rw [satPass_of_result hc61440 hcap next1Le hn2]
  rw [satPass_of_result hc1048576 hcap next2Le hn3]
  simp only [hused, bind_ok, hpre, hsucc]

private theorem escape_body3_step (children : Slice domain.RegionEdge)
    (inf cap maxLen wm3 wm2 wm1 w0 length next next1 next2 next3 used pre succ : Std.Usize)
    (hn0 : satContribution w0 zeroU cap c125 = Result.ok next)
    (hn1 : satContribution wm1 next cap c1920 = Result.ok next1)
    (hn2 : satContribution wm2 next1 cap c61440 = Result.ok next2)
    (hn3 : satContribution wm3 next2 cap c1048576 = Result.ok next3)
    (hused : domain.escape_cost_loop3_loop0 children length zeroU zeroU = Result.ok used)
    (hpre : length - oneU = Result.ok pre)
    (hsucc : length + oneU = Result.ok succ)
    (hcap : cap.val < UScalarTy.Usize.size)
    (hle : length.val ≤ maxLen.val) :
    domain.escape_cost_loop3.body children inf cap maxLen wm3 wm2 wm1 w0 length =
      if used < next3 then Result.ok (ControlFlow.done pre)
      else Result.ok (ControlFlow.cont (wm2, wm1, w0, next3, succ)) := by
  have hc125 : c125.val ≠ 0 := by decide
  have hc1920 : c1920.val ≠ 0 := by decide
  have hc61440 : c61440.val ≠ 0 := by decide
  have hc1048576 : c1048576.val ≠ 0 := by decide
  have nextLe : next.val ≤ cap.val := by
    obtain ⟨r, hr, hval⟩ := satContribution_spec w0 zeroU cap c125 hc125 hcap (by rw [zeroU_val]; omega)
    have : r = next := Result.ok.inj (hr.symm.trans hn0)
    rw [← this, hval]; exact Nat.min_le_left _ _
  have next1Le : next1.val ≤ cap.val := by
    obtain ⟨r, hr, hval⟩ := satContribution_spec wm1 next cap c1920 hc1920 hcap nextLe
    have : r = next1 := Result.ok.inj (hr.symm.trans hn1)
    rw [← this, hval]; exact Nat.min_le_left _ _
  have next2Le : next2.val ≤ cap.val := by
    obtain ⟨r, hr, hval⟩ := satContribution_spec wm2 next1 cap c61440 hc61440 hcap next1Le
    have : r = next2 := Result.ok.inj (hr.symm.trans hn2)
    rw [← this, hval]; exact Nat.min_le_left _ _
  unfold domain.escape_cost_loop3.body
  rw [ite_eq_left (show length ≤ maxLen from hle)]
  change satPass w0 zeroU cap c125 (fun next =>
    satPass wm1 next cap c1920 (fun next1 =>
      satPass wm2 next1 cap c61440 (fun next2 =>
        satPass wm3 next2 cap c1048576 (fun next3 => do
          let used ← domain.escape_cost_loop3_loop0 children length zeroU zeroU
          if used < next3 then
            let inf1 ← length - oneU
            Result.ok (ControlFlow.done inf1)
          else
            let length1 ← length + oneU
            Result.ok (ControlFlow.cont (wm2, wm1, w0, next3, length1)))))) =
    (if used < next3 then Result.ok (ControlFlow.done pre)
      else Result.ok (ControlFlow.cont (wm2, wm1, w0, next3, succ)))
  rw [satPass_of_result hc125 hcap (by rw [zeroU_val]; omega) hn0]
  rw [satPass_of_result hc1920 hcap nextLe hn1]
  rw [satPass_of_result hc61440 hcap next1Le hn2]
  rw [satPass_of_result hc1048576 hcap next2Le hn3]
  simp only [hused, bind_ok, hpre, hsucc]

private theorem escape_loop_generic_aux
    (children : Slice domain.RegionEdge)
    (body : EscapeState → Result (ControlFlow EscapeState Std.Usize))
    (countFn : Std.Usize → Result Std.Usize)
    (cap maxLen inf budget : Std.Usize)
    (valid : EdgesValid children.val) (distinct : DistinctLabels children.val)
    (hcap : cap.val = children.val.length + 3)
    (hcapLt : cap.val < UScalarTy.Usize.size)
    (hmax : maxLen.val = budget.val + 1)
    (hinf : inf.val = budget.val + 1)
    (hroom : maxLen.val + 1 < UScalarTy.Usize.size)
    (hcount : ∀ length, ∃ used, countFn length = Result.ok used ∧
      used.val = countLenEdges length.val children.val)
    (hstep : ∀ wm3 wm2 wm1 w0 length next next1 next2 next3 used pre succ,
      satContribution w0 zeroU cap c125 = Result.ok next →
      satContribution wm1 next cap c1920 = Result.ok next1 →
      satContribution wm2 next1 cap c61440 = Result.ok next2 →
      satContribution wm3 next2 cap c1048576 = Result.ok next3 →
      countFn length = Result.ok used →
      length - oneU = Result.ok pre →
      length + oneU = Result.ok succ →
      cap.val < UScalarTy.Usize.size →
      length.val ≤ maxLen.val →
      body (wm3, wm2, wm1, w0, length) =
        (if used < next3 then Result.ok (ControlFlow.done pre)
         else Result.ok (ControlFlow.cont (wm2, wm1, w0, next3, succ))))
    (hstop : ∀ wm3 wm2 wm1 w0 length, maxLen.val < length.val →
      body (wm3, wm2, wm1, w0, length) = Result.ok (ControlFlow.done inf)) :
    ∀ (d : Nat) (wm3 wm2 wm1 w0 length : Std.Usize),
      maxLen.val + 2 - length.val = d →
      EscapeInv children.val maxLen wm3 wm2 wm1 w0 length →
      ∃ steps r, steps ≤ d + 1 ∧
        Runs body (wm3, wm2, wm1, w0, length) steps (.ok r) ∧
        r.val ≤ budget.val + 1 ∧
        ∀ t, t ≤ budget.val →
          (r.val ≤ t ↔ ∃ bs, OpenID bs ∧ bs.length - 1 ≤ t ∧
            ∀ e ∈ children.val, e.label.bytes.val ≠ bs) := by
  intro d
  induction d with
  | zero =>
    intro wm3 wm2 wm1 w0 length hd inv
    obtain ⟨hge3, hleMax, hm3, hm2, hm1, hm0, hcover⟩ := inv
    have hlong : maxLen.val < length.val := by omega
    have hnot : ¬ length ≤ maxLen := by
      change ¬ length.val ≤ maxLen.val; omega
    have bodyEq := hstop wm3 wm2 wm1 w0 length hlong
    refine ⟨1, inf, by omega, .done bodyEq, by rw [hinf], ?_⟩
    intro t ht
    constructor
    · intro hle
      rw [hinf] at hle
      omega
    · rintro ⟨bs, hopen, hcost, hnotlab⟩
      exfalso
      have nonempty : 1 ≤ bs.length := by
        have := hopen.1.1
        exact List.length_pos_iff.mpr this
      have bsLeMax : bs.length ≤ maxLen.val := by omega
      have bsLtLen : bs.length < length.val := by omega
      obtain ⟨e, he, heq⟩ := hcover bs hopen bsLeMax bsLtLen
      exact hnotlab e he heq
  | succ k ih =>
    intro wm3 wm2 wm1 w0 length hd inv
    obtain ⟨hge3, hleMax, hm3, hm2, hm1, hm0, hcover⟩ := inv
    by_cases hle : length.val ≤ maxLen.val
    · have hc125 : c125.val ≠ 0 := by decide
      have hc1920 : c1920.val ≠ 0 := by decide
      have hc61440 : c61440.val ≠ 0 := by decide
      have hc1048576 : c1048576.val ≠ 0 := by decide
      obtain ⟨next, hnext, hnextV⟩ :=
        satContribution_spec w0 zeroU cap c125 hc125 hcapLt (by rw [zeroU_val]; omega)
      have nextLe : next.val ≤ cap.val := by
        rw [hnextV]; exact Nat.min_le_left _ _
      obtain ⟨next1, hnext1, hnext1V⟩ :=
        satContribution_spec wm1 next cap c1920 hc1920 hcapLt nextLe
      have next1Le : next1.val ≤ cap.val := by
        rw [hnext1V]; exact Nat.min_le_left _ _
      obtain ⟨next2, hnext2, hnext2V⟩ :=
        satContribution_spec wm2 next1 cap c61440 hc61440 hcapLt next1Le
      have next2Le : next2.val ≤ cap.val := by
        rw [hnext2V]; exact Nat.min_le_left _ _
      obtain ⟨next3, hnext3, hnext3V⟩ :=
        satContribution_spec wm3 next2 cap c1048576 hc1048576 hcapLt next2Le
      have next3Le : next3.val ≤ cap.val := by
        rw [hnext3V]; exact Nat.min_le_left _ _
      -- Simplify constants and eliminate the initial zero term.
      have hnextV0 : next.val = min cap.val (w0.val * 125) := by
        have := hnextV
        simp only [c125] at this
        rw [zeroU_val, Nat.zero_add] at this
        exact this
      have hnext1V1 : next1.val = min cap.val (next.val + wm1.val * 1920) := by
        have := hnext1V; simp only [c1920] at this; exact this
      have hnext2V1 : next2.val = min cap.val (next1.val + wm2.val * 61440) := by
        have := hnext2V; simp only [c61440] at this; exact this
      have hnext3V1 : next3.val = min cap.val (next2.val + wm3.val * 1048576) := by
        have := hnext3V; simp only [c1048576] at this; exact this
      have hsum1 : next1.val = min cap.val (w0.val * 125 + wm1.val * 1920) := by
        rw [hnext1V1, hnextV0]
        exact min_cap_add cap.val (w0.val * 125) (wm1.val * 1920)
      have hsum2 : next2.val =
          min cap.val (w0.val * 125 + wm1.val * 1920 + wm2.val * 61440) := by
        rw [hnext2V1, hsum1]
        exact min_cap_add cap.val (w0.val * 125 + wm1.val * 1920) (wm2.val * 61440)
      have hsum3 : next3.val =
          min cap.val (w0.val * 125 + wm1.val * 1920 + wm2.val * 61440 +
            wm3.val * 1048576) := by
        rw [hnext3V1, hsum2]
        exact min_cap_add cap.val
          (w0.val * 125 + wm1.val * 1920 + wm2.val * 61440) (wm3.val * 1048576)
      have hprev := prev_combination wm3.val wm2.val wm1.val w0.val length.val
        hge3 hm3 hm2 hm1 hm0
      have hnextCard : next3.val = min cap.val (encCard length.val) := by
        rw [hsum3, hprev]
      obtain ⟨used, husedEq, husedVal⟩ := hcount length
      have usedLe : used.val ≤ children.val.length := by
        rw [husedVal]; exact countLenEdges_le_length length.val children.val
      have usedLtCap : used.val < cap.val := by omega
      -- Build subtraction and addition results used by the body.
      let pre : Std.Usize := ⟨length.val - 1, by
        have := length.bound; omega⟩
      have hOne : oneU.val = 1 := rfl
      have hpre : length - oneU = Result.ok pre := by
        apply UScalar.sub_eq_ok_iff.mpr
        have : pre.val = length.val - 1 := rfl
        omega
      have preVal : pre.val = length.val - 1 := rfl
      let succ : Std.Usize := ⟨length.val + 1, by omega⟩
      have hsucc : length + oneU = Result.ok succ :=
        UScalar.add_eq_ok_iff.mpr rfl
      have succVal : succ.val = length.val + 1 := rfl
      have bodyEq := hstep wm3 wm2 wm1 w0 length next next1 next2 next3 used pre succ
        hnext hnext1 hnext2 hnext3 husedEq hpre hsucc hcapLt hle
      by_cases hlt : used < next3
      · have hdone : body (wm3, wm2, wm1, w0, length) =
            Result.ok (ControlFlow.done pre) := by
          rw [bodyEq, ite_eq_left hlt]
        have hcardLt : countLenEdges length.val children.val <
            Fintype.card (OpenIDList length.val) := by
          rw [openID_card_ge3 length.val hge3]
          change used.val < next3.val at hlt
          rw [hnextCard] at hlt
          by_contra hge
          have hleCard : encCard length.val ≤ used.val := by omega
          have minLe : min cap.val (encCard length.val) ≤ encCard length.val :=
            Nat.min_le_right _ _
          omega
        obtain ⟨bs, hopen, hblen, hnotlab⟩ :=
          exists_escape_of_count_lt children.val valid distinct length.val hcardLt
        refine ⟨1, pre, by omega, .done hdone, ?_, ?_⟩
        · omega
        · intro t ht
          constructor
          · intro hpreLe
            refine ⟨bs, hopen, ?_, hnotlab⟩
            omega
          · rintro ⟨bs', hopen', hcost', hnotlab'⟩
            have nonempty : 1 ≤ bs'.length :=
              List.length_pos_iff.mpr hopen'.1.1
            have bsLeMax : bs'.length ≤ maxLen.val := by
              have := hmax; omega
            have bsGeLen : length.val ≤ bs'.length := by
              by_contra hnot
              have bsLt : bs'.length < length.val := by omega
              obtain ⟨e, he, heq⟩ := hcover bs' hopen' bsLeMax bsLt
              exact hnotlab' e he heq
            omega
      · have hcontBody : body (wm3, wm2, wm1, w0, length) =
            Result.ok (ControlFlow.cont (wm2, wm1, w0, next3, succ)) := by
          rw [bodyEq, ite_eq_right hlt]
        change ¬ used.val < next3.val at hlt
        have husedCardLe : Fintype.card (OpenIDList length.val) ≤
            countLenEdges length.val children.val := by
          rw [openID_card_ge3 length.val hge3]
          have hnextEq := hnextCard
          -- next3 < cap because used < cap and next3 <= used
          have next3LtCap : next3.val < cap.val := by omega
          have hcardLtCap : encCard length.val < cap.val := by
            by_contra hge
            have hleCap : cap.val ≤ encCard length.val := by omega
            have hminCap : min cap.val (encCard length.val) = cap.val :=
              Nat.min_eq_left hleCap
            omega
          have hminEq : min cap.val (encCard length.val) = encCard length.val :=
            Nat.min_eq_right (by omega)
          have hnextEqCard : next3.val = encCard length.val := by
            rw [hnextEq, hminEq]
          have hcardLeUsed : encCard length.val ≤ used.val := by omega
          rw [← husedVal]
          exact hcardLeUsed
        have hcoverL : ∀ bs, OpenID bs → bs.length = length.val →
            ∃ e ∈ children.val, e.label.bytes.val = bs := by
          intro bs hopen hblen
          exact label_mem_of_count_le children.val valid distinct length.val
            husedCardLe hopen hblen
        let newInv : EscapeInv children.val maxLen wm2 wm1 w0 next3 succ := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · omega
          · omega
          · have hne : succ.val ≠ 3 := by omega
            have hsub : succ.val - 4 = length.val - 3 := by omega
            rw [ite_eq_right hne, hsub]
            exact hm2
          · have hsub : succ.val - 3 = length.val - 2 := by omega
            rw [hsub]; exact hm1
          · have hsub : succ.val - 2 = length.val - 1 := by omega
            rw [hsub]; exact hm0
          · have hsub : succ.val - 1 = length.val := by omega
            rw [hsub]
            have hnextEqCard : next3.val = encCard length.val := by
              have hnextEq := hnextCard
              have next3LtCap : next3.val < cap.val := by omega
              have hcardLtCap : encCard length.val < cap.val := by
                by_contra hge
                have hleCap : cap.val ≤ encCard length.val := by omega
                have hminCap : min cap.val (encCard length.val) = cap.val :=
                  Nat.min_eq_left hleCap
                omega
              have hminEq : min cap.val (encCard length.val) = encCard length.val :=
                Nat.min_eq_right (by omega)
              rw [hnextEq, hminEq]
            exact hnextEqCard
          · intro bs hopen hleBs hltSucc
            by_cases hltLen : bs.length < length.val
            · exact hcover bs hopen hleBs hltLen
            · have hblen : bs.length = length.val := by omega
              exact hcoverL bs hopen hblen
        have hd' : maxLen.val + 2 - succ.val = k := by omega
        obtain ⟨steps, r, bound, run, rsmall, rthresh⟩ :=
          ih wm2 wm1 w0 next3 succ hd' newInv
        refine ⟨steps + 1, r, by omega, .cont hcontBody run, rsmall, rthresh⟩
    · have hlong : maxLen.val < length.val := by omega
      have bodyEq := hstop wm3 wm2 wm1 w0 length hlong
      refine ⟨1, inf, by omega, .done bodyEq, by rw [hinf], ?_⟩
      intro t ht
      constructor
      · intro hle
        rw [hinf] at hle
        omega
      · rintro ⟨bs, hopen, hcost, hnotlab⟩
        exfalso
        have nonempty : 1 ≤ bs.length :=
          List.length_pos_iff.mpr hopen.1.1
        have bsLeMax : bs.length ≤ maxLen.val := by
          have := hmax; omega
        have bsLtLen : bs.length < length.val := by omega
        obtain ⟨e, he, heq⟩ := hcover bs hopen bsLeMax bsLtLen
        exact hnotlab e he heq

private def v17545 : Std.Usize := ⟨17545, by decide⟩
private def v3 : Std.Usize := ⟨3, by decide⟩

private theorem escape_loop_result
    (children : Slice domain.RegionEdge)
    (body : EscapeState → Result (ControlFlow EscapeState Std.Usize))
    (countFn : Std.Usize → Result Std.Usize)
    (cap maxLen inf budget : Std.Usize)
    (valid : EdgesValid children.val) (distinct : DistinctLabels children.val)
    (hcap : cap.val = children.val.length + 3)
    (hcapLt : cap.val < UScalarTy.Usize.size)
    (hmax : maxLen.val = budget.val + 1)
    (hinf : inf.val = budget.val + 1)
    (hroom : maxLen.val + 1 < UScalarTy.Usize.size)
    (hcount : ∀ length, ∃ used, countFn length = Result.ok used ∧
      used.val = countLenEdges length.val children.val)
    (hstep : ∀ wm3 wm2 wm1 w0 length next next1 next2 next3 used pre succ,
      satContribution w0 zeroU cap c125 = Result.ok next →
      satContribution wm1 next cap c1920 = Result.ok next1 →
      satContribution wm2 next1 cap c61440 = Result.ok next2 →
      satContribution wm3 next2 cap c1048576 = Result.ok next3 →
      countFn length = Result.ok used →
      length - oneU = Result.ok pre →
      length + oneU = Result.ok succ →
      cap.val < UScalarTy.Usize.size →
      length.val ≤ maxLen.val →
      body (wm3, wm2, wm1, w0, length) =
        (if used < next3 then Result.ok (ControlFlow.done pre)
         else Result.ok (ControlFlow.cont (wm2, wm1, w0, next3, succ))))
    (hstop : ∀ wm3 wm2 wm1 w0 length, maxLen.val < length.val →
      body (wm3, wm2, wm1, w0, length) = Result.ok (ControlFlow.done inf))
    (hcover : ∀ bs, OpenID bs → bs.length ≤ maxLen.val → bs.length < 3 →
      ∃ e ∈ children.val, e.label.bytes.val = bs) :
    ∃ r, iterate body (LoopBound.steps (zeroU, oneU, c125, v17545, v3))
        (zeroU, oneU, c125, v17545, v3) = Result.ok r ∧
      r.val ≤ budget.val + 1 ∧
      ∀ t, t ≤ budget.val →
        (r.val ≤ t ↔ ∃ bs, OpenID bs ∧ bs.length - 1 ≤ t ∧
          ∀ e ∈ children.val, e.label.bytes.val ≠ bs) := by
  have hmaxLen1 : 1 ≤ maxLen.val := by omega
  have hInit : EscapeInv children.val maxLen zeroU oneU c125 v17545 v3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · change 3 ≤ maxLen.val + 2; omega
    · simp [zeroU_val, v3]
    · change oneU.val = encCard (3 - 3); rfl
    · change c125.val = encCard (3 - 2); rfl
    · change v17545.val = encCard (3 - 1); rfl
    · intro bs hopen hleBs hlt
      exact hcover bs hopen hleBs hlt
  have hd : maxLen.val + 2 - v3.val = maxLen.val + 2 - v3.val := rfl
  obtain ⟨steps, r, bound, run, rsmall, rthresh⟩ :=
    escape_loop_generic_aux children body countFn cap maxLen inf budget valid distinct
      hcap hcapLt hmax hinf hroom hcount hstep hstop
      (maxLen.val + 2 - v3.val) zeroU oneU c125 v17545 v3 hd hInit
  have stepsBound : steps ≤ LoopBound.steps (zeroU, oneU, c125, v17545, v3) := by
    have v3Val : v3.val = 3 := rfl
    have bound' : steps ≤ maxLen.val := by
      have := bound
      rw [v3Val] at this
      omega
    change steps ≤ UScalarTy.Usize.size - zeroU.val
    rw [zeroU_val, Nat.sub_zero]
    omega
  refine ⟨r, run.iterate_eq stepsBound, rsmall, rthresh⟩

private theorem countLenEdges_le_card (children : Slice domain.RegionEdge)
    (valid : EdgesValid children.val) (distinct : DistinctLabels children.val) (n : Nat) :
    countLenEdges n children.val ≤ Fintype.card (OpenIDList n) := by
  have nd := filtered_labels_nodup children.val distinct n
  have cover := filtered_labels_cover children.val valid n
  have hle := nodup_cover_length_le_card
    (fun x : OpenIDList n => x.val) Subtype.val_injective nd cover
  rwa [countLenEdges_eq_filter_labels children.val valid n]

private theorem escape_cost_spec (children : Slice domain.RegionEdge) (budget inf : Std.Usize)
    (valid : EdgesValid children.val) (distinct : DistinctLabels children.val)
    (hcapLt : children.val.length + 3 < UScalarTy.Usize.size)
    (hinf : inf.val = budget.val + 1)
    (hroom : budget.val + 2 < UScalarTy.Usize.size) :
    ∃ r, domain.escape_cost children budget inf = Result.ok r ∧
      r.val ≤ budget.val + 1 ∧
      ∀ t, t ≤ budget.val →
        (r.val ≤ t ↔ ∃ bs, OpenID bs ∧ bs.length - 1 ≤ t ∧
          ∀ e ∈ children.val, e.label.bytes.val ≠ bs) := by
  let i := Slice.len children
  have iVal : i.val = children.val.length := Slice.len_val children
  let cap : Std.Usize := ⟨children.val.length + 3, hcapLt⟩
  have capVal : cap.val = children.val.length + 3 := rfl
  have capLt : cap.val < UScalarTy.Usize.size := hcapLt
  have addCap0 : Slice.len children + (⟨3, by decide⟩ : Std.Usize) = Result.ok cap :=
    UScalar.add_eq_ok_iff.mpr (by rw [capVal, Slice.len_val])
  have maxRoom : budget.val + 1 < UScalarTy.Usize.size := by omega
  let maxLen : Std.Usize := ⟨budget.val + 1, maxRoom⟩
  have maxLenVal : maxLen.val = budget.val + 1 := rfl
  have addMax : budget + (⟨1, by decide⟩ : Std.Usize) = Result.ok maxLen :=
    UScalar.add_eq_ok_iff.mpr rfl
  have ge1 : maxLen >= (⟨1, by decide⟩ : Std.Usize) := by
    change maxLen.val ≥ 1; omega
  let c123 : Std.Usize := ⟨123, by decide⟩
  let c17544 : Std.Usize := ⟨17544, by decide⟩
  have hc123 : c123.val = 123 := rfl
  have hc17544 : c17544.val = 17544 := rfl
  obtain ⟨u0, hu0, hu0val⟩ := escape_loop0_count children
  have hu0length : u0.val = countLenEdges 1 children.val := by simpa using hu0val
  -- Evaluate the generated function as far as the loop0 branch.
  have exec0 : domain.escape_cost children budget inf = (do
      if maxLen >= (⟨1, by decide⟩ : Std.Usize) then
        let used ← domain.escape_cost_loop0 children zeroU zeroU
        if used < c123 then Result.ok (⟨0, by decide⟩ : Std.Usize)
        else
          if maxLen >= twoU then
            let used1 ← domain.escape_cost_loop1 children zeroU zeroU
            if used1 < c17544 then Result.ok oneU
            else
              domain.escape_cost_loop2 children inf cap maxLen zeroU oneU c125 v17545 v3
          else
            domain.escape_cost_loop3 children inf cap maxLen zeroU oneU c125 v17545 v3
      else
        if maxLen >= twoU then
          let used ← domain.escape_cost_loop4 children zeroU zeroU
          if used < c17544 then Result.ok oneU
          else domain.escape_cost_loop5 children inf cap maxLen zeroU oneU c125 v17545 v3
        else
          domain.escape_cost_loop6 children inf cap maxLen zeroU oneU c125 v17545 v3) := by
    unfold domain.escape_cost
    dsimp only
    rw [addCap0, addMax]
    rfl
  have exec1 : domain.escape_cost children budget inf = (do
      if u0 < c123 then Result.ok zeroU
       else if maxLen >= twoU then
         let used1 ← domain.escape_cost_loop1 children zeroU zeroU
         if used1 < c17544 then Result.ok oneU
         else domain.escape_cost_loop2 children inf cap maxLen zeroU oneU c125 v17545 v3
       else domain.escape_cost_loop3 children inf cap maxLen zeroU oneU c125 v17545 v3) := by
    rw [exec0, ite_eq_left ge1, hu0]
    rfl
  have hcard1 : Fintype.card (OpenIDList 1) = 123 := openID_card_one
  have hcard2 : Fintype.card (OpenIDList 2) = 17544 := openID_card_two
  by_cases hsmall1 : u0 < c123
  · -- one-byte escape
    have hlt : u0.val < 123 := by change u0.val < c123.val at hsmall1; rw [hc123] at hsmall1; exact hsmall1
    have hcountLt : countLenEdges 1 children.val < Fintype.card (OpenIDList 1) := by
      rw [hcard1, ← hu0length]; exact hlt
    obtain ⟨bs, hopen, hblen, hnotlab⟩ :=
      exists_escape_of_count_lt children.val valid distinct 1 hcountLt
    have hexec : domain.escape_cost children budget inf = Result.ok zeroU := by
      rw [exec1, ite_eq_left hsmall1]
    refine ⟨zeroU, hexec, by rw [zeroU_val]; omega, ?_⟩
    intro t ht
    constructor
    · intro _; refine ⟨bs, hopen, ?_, hnotlab⟩; omega
    · intro _; exact Nat.zero_le t
  · have huge1 : c123.val ≤ u0.val := by
      change ¬ u0.val < c123.val at hsmall1
      rw [hc123] at hsmall1; omega
    have hcount1 : Fintype.card (OpenIDList 1) ≤ countLenEdges 1 children.val := by
      rw [hcard1, ← hu0length]; exact huge1
    have hcount1le : countLenEdges 1 children.val ≤ Fintype.card (OpenIDList 1) :=
      countLenEdges_le_card children valid distinct 1
    have cover1 : ∀ bs, OpenID bs → bs.length = 1 →
        ∃ e ∈ children.val, e.label.bytes.val = bs := by
      intro bs hopen hlen
      exact label_mem_of_count_le children.val valid distinct 1 hcount1 hopen hlen
    have eq1 : u0.val = 123 := by
      have hleu : u0.val ≤ 123 := by
        rw [hu0length]; rw [hcard1] at hcount1le; exact hcount1le
      omega
    by_cases hml2 : maxLen >= twoU
    · obtain ⟨u1, hu1, hu1val⟩ := escape_loop1_count children
      have hu1length : u1.val = countLenEdges 2 children.val := by simpa using hu1val
      have exec2 : domain.escape_cost children budget inf = (do
          if u1 < c17544 then Result.ok oneU
           else domain.escape_cost_loop2 children inf cap maxLen zeroU oneU c125 v17545 v3) := by
        rw [exec1, ite_eq_right hsmall1, ite_eq_left hml2, hu1]
        rfl
      by_cases hsmall2 : u1 < c17544
      · have hlt2 : u1.val < 17544 := by
          change u1.val < c17544.val at hsmall2; rw [hc17544] at hsmall2; exact hsmall2
        have hcountLt2 : countLenEdges 2 children.val < Fintype.card (OpenIDList 2) := by
          rw [hcard2, ← hu1length]; exact hlt2
        obtain ⟨bs2, hopen2, hblen2, hnotlab2⟩ :=
          exists_escape_of_count_lt children.val valid distinct 2 hcountLt2
        have hexec : domain.escape_cost children budget inf = Result.ok oneU := by
          rw [exec2, ite_eq_left hsmall2]
        refine ⟨oneU, hexec, ?_, ?_⟩
        · exact Nat.succ_le_succ (Nat.zero_le budget.val)
        · intro t ht
          constructor
          · intro hone
            change 1 ≤ t at hone
            exact ⟨bs2, hopen2, by omega, hnotlab2⟩
          · rintro ⟨bs, hopen, hcost, hnotlab⟩
            have nonempty : 1 ≤ bs.length := List.length_pos_iff.mpr hopen.1.1
            by_contra hnotOne
            change ¬ (1 : Nat) ≤ t at hnotOne
            have tzero : t = 0 := by omega
            subst t
            have hlen1 : bs.length = 1 := by omega
            obtain ⟨e, he, heq⟩ := cover1 bs hopen hlen1
            exact hnotlab e he heq
      · have huge2 : c17544.val ≤ u1.val := by
          change ¬ u1.val < c17544.val at hsmall2
          rw [hc17544] at hsmall2; omega
        have hcount2 : Fintype.card (OpenIDList 2) ≤ countLenEdges 2 children.val := by
          rw [hcard2, ← hu1length]; exact huge2
        have hcount2le : countLenEdges 2 children.val ≤ Fintype.card (OpenIDList 2) :=
          countLenEdges_le_card children valid distinct 2
        have cover2 : ∀ bs, OpenID bs → bs.length = 2 →
            ∃ e ∈ children.val, e.label.bytes.val = bs := by
          intro bs hopen hlen
          exact label_mem_of_count_le children.val valid distinct 2 hcount2 hopen hlen
        have hinf' : inf.val = budget.val + 1 := hinf
        have hroom' : maxLen.val + 1 < UScalarTy.Usize.size := by
          change budget.val + 1 + 1 < UScalarTy.Usize.size; omega
        have hcoverInit : ∀ bs, OpenID bs → bs.length ≤ maxLen.val → bs.length < 3 →
            ∃ e ∈ children.val, e.label.bytes.val = bs := by
          intro bs hopen hleBs hlt3
          have nonempty : 1 ≤ bs.length := List.length_pos_iff.mpr hopen.1.1
          by_cases h1 : bs.length = 1
          · exact cover1 bs hopen h1
          · have h2 : bs.length = 2 := by omega
            exact cover2 bs hopen h2
        let body : EscapeState → Result (ControlFlow EscapeState Std.Usize) :=
          fun st => match st with
            | (wm3, wm2, wm1, w0, length) =>
                domain.escape_cost_loop2.body children inf cap maxLen wm3 wm2 wm1 w0 length
        have hstop : ∀ wm3 wm2 wm1 w0 length, maxLen.val < length.val →
            body (wm3, wm2, wm1, w0, length) = Result.ok (ControlFlow.done inf) := by
          intro wm3 wm2 wm1 w0 length hlong
          unfold body
          change domain.escape_cost_loop2.body children inf cap maxLen wm3 wm2 wm1 w0 length =
            Result.ok (ControlFlow.done inf)
          unfold domain.escape_cost_loop2.body
          rw [ite_eq_right (show ¬ length ≤ maxLen from by
            change ¬ length.val ≤ maxLen.val; omega)]
        obtain ⟨r, hiter, rsmall, rthresh⟩ :=
          escape_loop_result children body
            (fun length => domain.escape_cost_loop2_loop0 children length zeroU zeroU)
            cap maxLen inf budget valid distinct capVal capLt maxLenVal hinf'
            hroom' (fun length => escape_loop2_count children length)
            (fun wm3 wm2 wm1 w0 length next next1 next2 next3 used pre succ
                h0 h1 h2 h3 hused hpre hsucc hc hle =>
              escape_body2_step children inf cap maxLen wm3 wm2 wm1 w0 length
                next next1 next2 next3 used pre succ h0 h1 h2 h3 hused hpre hsucc hc hle)
            hstop hcoverInit
        have hexec : domain.escape_cost children budget inf = Result.ok r := by
          rw [exec2, ite_eq_right hsmall2]
          have hsteps : LoopBound.steps (zeroU, oneU, c125, v17545, v3) =
              LoopBound.steps (zeroU, oneU, c125, v17545, v3) := rfl
          -- rewrite loop definition to iterate and use hiter
          unfold domain.escape_cost_loop2
          change iterate body (LoopBound.steps (zeroU, oneU, c125, v17545, v3))
            (zeroU, oneU, c125, v17545, v3) = Result.ok r
          exact hiter
        exact ⟨r, hexec, rsmall, rthresh⟩
    · -- maxLen < 2, so maxLen = 1 and budget = 0
      have hml1 : maxLen.val = 1 := by
        change ¬ maxLen.val ≥ 2 at hml2
        change maxLen.val = budget.val + 1 at maxLenVal
        omega
      have hbudget0 : budget.val = 0 := by omega
      have hcoverInit : ∀ bs, OpenID bs → bs.length ≤ maxLen.val → bs.length < 3 →
          ∃ e ∈ children.val, e.label.bytes.val = bs := by
        intro bs hopen hleBs hlt3
        have nonempty : 1 ≤ bs.length := List.length_pos_iff.mpr hopen.1.1
        have h1 : bs.length = 1 := by omega
        exact cover1 bs hopen h1
      let body : EscapeState → Result (ControlFlow EscapeState Std.Usize) :=
        fun st => match st with
          | (wm3, wm2, wm1, w0, length) =>
              domain.escape_cost_loop3.body children inf cap maxLen wm3 wm2 wm1 w0 length
      have hstop : ∀ wm3 wm2 wm1 w0 length, maxLen.val < length.val →
          body (wm3, wm2, wm1, w0, length) = Result.ok (ControlFlow.done inf) := by
        intro wm3 wm2 wm1 w0 length hlong
        unfold body
        change domain.escape_cost_loop3.body children inf cap maxLen wm3 wm2 wm1 w0 length =
          Result.ok (ControlFlow.done inf)
        unfold domain.escape_cost_loop3.body
        rw [ite_eq_right (show ¬ length ≤ maxLen from by
          change ¬ length.val ≤ maxLen.val; omega)]
      have hroom' : maxLen.val + 1 < UScalarTy.Usize.size := by omega
      obtain ⟨r, hiter, rsmall, rthresh⟩ :=
        escape_loop_result children body
          (fun length => domain.escape_cost_loop3_loop0 children length zeroU zeroU)
          cap maxLen inf budget valid distinct capVal capLt maxLenVal hinf
          hroom' (fun length => escape_loop3_count children length)
          (fun wm3 wm2 wm1 w0 length next next1 next2 next3 used pre succ
              h0 h1 h2 h3 hused hpre hsucc hc hle =>
            escape_body3_step children inf cap maxLen wm3 wm2 wm1 w0 length
              next next1 next2 next3 used pre succ h0 h1 h2 h3 hused hpre hsucc hc hle)
          hstop hcoverInit
      have hexec : domain.escape_cost children budget inf = Result.ok r := by
        rw [exec1, ite_eq_right hsmall1, ite_eq_right hml2]
        unfold domain.escape_cost_loop3
        change iterate body (LoopBound.steps (zeroU, oneU, c125, v17545, v3))
          (zeroU, oneU, c125, v17545, v3) = Result.ok r
        exact hiter
      exact ⟨r, hexec, rsmall, rthresh⟩

/-! ## Trie semantics, node DP and completion cost -/

private def shortByte : Std.U8 := ⟨97, by decide⟩
private def shortID : List Std.U8 := [shortByte]

private theorem shortByte_open : OpenID shortID := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [shortID]
    · simp [shortID, shortByte]
    · simp [shortID, shortByte]
    · simp [shortID, shortByte]
    · intro b hb
      simp only [shortID, List.mem_singleton] at hb
      subst b
      simp [shortByte]
  · exact .cons (.ascii (by decide)) .nil

private theorem shortByte_val : shortByte.val = 97 := rfl

private def labelCost (bs : List Std.U8) : Nat := bs.length - 1

private def sumCost (labels : List (List Std.U8)) : Nat :=
  (labels.map labelCost).sum

private theorem sumCost_cons (bs : List Std.U8) (rest : List (List Std.U8)) :
    sumCost (bs :: rest) = labelCost bs + sumCost rest := rfl

private theorem sumCost_replicate_short (k : Nat) :
    sumCost (List.replicate k shortID) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, sumCost_cons]
    have h0 : labelCost shortID = 0 := rfl
    rw [h0, ih]

private theorem cost_zero_labels (k : Nat) :
    ∃ labels : List (List Std.U8), labels.length = k ∧
      (∀ bs ∈ labels, OpenID bs) ∧ sumCost labels = 0 := by
  refine ⟨List.replicate k shortID, List.length_replicate, ?_, sumCost_replicate_short k⟩
  intro bs hbs
  have : bs = shortID := (List.mem_replicate.mp hbs).2
  rw [this]
  exact shortByte_open

private theorem sumCost_nonneg (labels : List (List Std.U8)) : 0 ≤ sumCost labels :=
  Nat.zero_le _

private def RunAvoid (nodes : List domain.RegionNode) : Nat → List (List Std.U8) → Prop
  | idx, [] => ∃ rn, nodes[idx]? = some rn ∧ rn.terminal = false
  | idx, bs :: rest =>
      ∃ rn, nodes[idx]? = some rn ∧ rn.terminal = false ∧
        ((∃ e ∈ rn.children.val, e.label.bytes.val = bs ∧
            RunAvoid nodes e.child.val rest) ∨
          (∀ e ∈ rn.children.val, e.label.bytes.val ≠ bs))

private def EscapeWithin (nodes : List domain.RegionNode) (idx k t : Nat) : Prop :=
  ∃ labels, labels.length = k ∧ (∀ bs ∈ labels, OpenID bs) ∧
    RunAvoid nodes idx labels ∧ sumCost labels ≤ t

private def SingleEscape (edges : List domain.RegionEdge) (t : Nat) : Prop :=
  ∃ bs, OpenID bs ∧ labelCost bs ≤ t ∧
    ∀ e ∈ edges, e.label.bytes.val ≠ bs

private def NodesWF (nodes : List domain.RegionNode) (ids : Nat) : Prop :=
  0 < nodes.length ∧
  (∃ root, nodes[0]? = some root ∧ root.depth.val = 0) ∧
  ∀ i (hi : i < nodes.length),
    (nodes[i]'hi).depth.val ≤ ids ∧
    DistinctLabels (nodes[i]'hi).children.val ∧
    ∀ e ∈ (nodes[i]'hi).children.val,
      e.child.val < nodes.length ∧ i < e.child.val ∧
      (∃ child, nodes[e.child.val]? = some child ∧
        child.depth.val = (nodes[i]'hi).depth.val + 1) ∧
      EdgeValid e

private theorem nodes_opt_of_lt {nodes : List domain.RegionNode} {i : Nat}
    (hi : i < nodes.length) :
    nodes[i]? = some (nodes[i]'hi) := List.getElem?_eq_getElem hi

private theorem nodes_get_of_opt {nodes : List domain.RegionNode} {i : Nat}
    {rn : domain.RegionNode} (h : nodes[i]? = some rn) (hi : i < nodes.length) :
    nodes[i]'hi = rn := by
  rw [List.getElem?_eq_some_iff] at h
  exact h.2

private theorem escapeWithin_terminal {nodes : List domain.RegionNode} {idx : Nat}
    {rn : domain.RegionNode} (h : nodes[idx]? = some rn) (term : rn.terminal = true)
    (k t : Nat) : ¬ EscapeWithin nodes idx k t := by
  rintro ⟨labels, _, _, hrun, _⟩
  cases labels with
  | nil =>
    rcases hrun with ⟨r, hr, ht⟩
    rw [h] at hr
    have hrr : r = rn := (Option.some.inj hr).symm
    subst r
    exact Bool.noConfusion (ht.symm.trans term)
  | cons bs rest =>
    rcases hrun with ⟨r, hr, ht, _⟩
    rw [h] at hr
    have hrr : r = rn := (Option.some.inj hr).symm
    subst r
    exact Bool.noConfusion (ht.symm.trans term)

private theorem escapeWithin_step {nodes : List domain.RegionNode} {ids : Nat}
    (wf : NodesWF nodes ids) {idx : Nat} {rn : domain.RegionNode}
    (hidx : idx < nodes.length) (hnode : nodes[idx]? = some rn)
    (hterm : rn.terminal = false) (hdepth : rn.depth.val < ids) (t : Nat) :
    EscapeWithin nodes idx (ids - rn.depth.val) t ↔
      SingleEscape rn.children.val t ∨
      ∃ e ∈ rn.children.val, EdgeValid e ∧
        (e.length.val - 1) ≤ t ∧
        ∃ child, nodes[e.child.val]? = some child ∧
          EscapeWithin nodes e.child.val (ids - child.depth.val) (t - (e.length.val - 1)) := by
  have hwf := wf.2.2 idx hidx
  have hnodelt : nodes[idx]'hidx = rn := nodes_get_of_opt hnode hidx
  constructor
  · rintro ⟨labels, hlen, hall, hrun, hsum⟩
    cases labels with
    | nil => simp at hlen; omega
    | cons bs rest =>
      rw [sumCost_cons] at hsum
      rcases hrun with ⟨r0, hr0, _ht0, branches⟩
      rw [hnode] at hr0
      have rEq : r0 = rn := (Option.some.inj hr0).symm
      subst r0
      rcases branches with hex | hnone
      · rcases hex with ⟨e, hemem, heq, hchildrun⟩
        have hemem0 : e ∈ (nodes[idx]'hidx).children.val := by rwa [hnodelt]
        have wfE := hwf.2.2 e hemem0
        have hemem' : e ∈ rn.children.val := by rwa [hnodelt] at hemem0
        have eValid : EdgeValid e := wfE.2.2.2
        obtain ⟨child, hchild, hdepth⟩ := wfE.2.2.1
        have depthChild : child.depth.val = rn.depth.val + 1 := by
          simpa [hnodelt] using hdepth
        have hbsOpen : OpenID bs := by
          rw [← heq]; exact eValid.2
        have bsLen : bs.length = e.length.val := by
          rw [← heq, eValid.1]
        have costEq : labelCost bs = e.length.val - 1 := by
          unfold labelCost; rw [bsLen]
        have restLen : rest.length = ids - child.depth.val := by
          simp only [List.length_cons] at hlen
          omega
        have restAll : ∀ b ∈ rest, OpenID b := fun b hb => hall b (List.mem_cons_of_mem _ hb)
        have restCost : sumCost rest ≤ t - (e.length.val - 1) := by omega
        have childEsc : EscapeWithin nodes e.child.val
            (ids - child.depth.val) (t - (e.length.val - 1)) :=
          ⟨rest, restLen, restAll, hchildrun, restCost⟩
        refine Or.inr ⟨e, hemem', eValid, ?_, child, hchild, childEsc⟩
        rw [← costEq]; omega
      · refine Or.inl ⟨bs, hall bs List.mem_cons_self, ?_, ?_⟩
        · omega
        · intro e he neq
          exact hnone e (by simpa [hnodelt] using he) neq
  · intro hgood
    rcases hgood with hsingle | ⟨e, hemem, eValid, ecost, child, hchild, hchildEsc⟩
    · rcases hsingle with ⟨bs, hbsOpen, hcost, hnomatch⟩
      obtain ⟨rest, hrestLen, hrestAll, hrestCost⟩ :=
        cost_zero_labels (ids - rn.depth.val - 1)
      refine ⟨bs :: rest, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, hrestLen]; omega
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hbsOpen
        · exact hrestAll b hb'
      · refine ⟨rn, hnode, hterm, Or.inr ?_⟩
        intro e' he' eq
        exact hnomatch e' (by simpa [hnodelt] using he') eq
      · rw [sumCost_cons, hrestCost, Nat.add_zero]; exact hcost
    · have hemem0 : e ∈ (nodes[idx]'hidx).children.val := by rwa [hnodelt]
      have wfE := hwf.2.2 e hemem0
      obtain ⟨child', hchild', hdepth'⟩ := wfE.2.2.1
      rw [hchild] at hchild'
      have hcc : child' = child := Option.some.inj hchild'.symm
      subst child'
      have depthChild : child.depth.val = rn.depth.val + 1 := by
        simpa [hnodelt] using hdepth'
      rcases hchildEsc with ⟨rest, hrestLen, hrestAll, hrestRun, hrestCost⟩
      refine ⟨e.label.bytes.val :: rest, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, hrestLen]; omega
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact eValid.2
        · exact hrestAll b hb'
      · refine ⟨rn, hnode, hterm, Or.inl ?_⟩
        exact ⟨e, hemem, rfl, hrestRun⟩
      · rw [sumCost_cons]
        have costEq : labelCost e.label.bytes.val = e.length.val - 1 := by
          unfold labelCost; rw [← eValid.1]
        rw [costEq]
        omega

private theorem mem_iff_exists_getElem? {α : Type} :
    ∀ {l : List α} {x : α}, x ∈ l ↔ ∃ k, k < l.length ∧ l[k]? = some x := by
  intro l x
  induction l with
  | nil => simp
  | cons a rest ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨k, hk, hget⟩ := ih.mp h'
        refine ⟨k + 1, by simp; omega, ?_⟩
        simpa using hget
    · rintro ⟨k, hk, hget⟩
      by_cases h0 : k = 0
      · subst k
        simp at hget
        subst x
        exact List.mem_cons_self ..
      · refine List.mem_cons_of_mem a ?_
        apply ih.mpr
        refine ⟨k - 1, ?_, ?_⟩
        · simp only [List.length_cons] at hk; omega
        · have hk' : k = (k - 1) + 1 := by omega
          rw [hk'] at hget
          simpa using hget

private theorem slice_index_of_opt {α : Type} {s : Slice α} {i : Std.Usize} {x : α}
    (h : s.val[i.val]? = some x) : Slice.index_usize s i = .ok x := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp h
  rw [Slice.index_usize_of_lt s i hlt, hget]

private theorem getElem_of_opt {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) (hi : i < l.length) : l[i]'hi = x := by
  rw [List.getElem?_eq_some_iff] at h
  exact h.2

private def GoodUpTo (nodes : List domain.RegionNode) (ids : Nat)
    (edges : List domain.RegionEdge) (count : Nat) (t : Nat) : Prop :=
  SingleEscape edges t ∨
  ∃ k, k < count ∧ ∃ edge, edges[k]? = some edge ∧ EdgeValid edge ∧
    ∃ child, nodes[edge.child.val]? = some child ∧
      (edge.length.val - 1) ≤ t ∧
      EscapeWithin nodes edge.child.val (ids - child.depth.val)
        (t - (edge.length.val - 1))

private def NodeThreshold (dp : Slice Std.Usize) (nodes : List domain.RegionNode)
    (ids budget : Nat) (j : Nat) : Prop :=
  ∃ v rn, dp.val[j]? = some v ∧ nodes[j]? = some rn ∧
    v.val ≤ budget + 1 ∧
    (∀ t, t ≤ budget →
      (v.val ≤ t ↔ EscapeWithin nodes j (ids - rn.depth.val) t))

private theorem GoodUpTo_zero (nodes : List domain.RegionNode) (ids : Nat)
    (edges : List domain.RegionEdge) (t : Nat) :
    GoodUpTo nodes ids edges 0 t ↔ SingleEscape edges t := by
  constructor
  · rintro (h | ⟨k, hk, _⟩)
    · exact h
    · omega
  · intro h; exact Or.inl h

private theorem GoodUpTo_succ {nodes : List domain.RegionNode} {ids : Nat}
    {edges : List domain.RegionEdge} {e : Nat} (he : e < edges.length) (t : Nat) :
    GoodUpTo nodes ids edges (e + 1) t ↔
      GoodUpTo nodes ids edges e t ∨
      ∃ edge, edges[e]? = some edge ∧ EdgeValid edge ∧
        ∃ child, nodes[edge.child.val]? = some child ∧
          (edge.length.val - 1) ≤ t ∧
          EscapeWithin nodes edge.child.val (ids - child.depth.val)
            (t - (edge.length.val - 1)) := by
  have hget : edges[e]? = some (edges[e]'he) := List.getElem?_eq_getElem he
  constructor
  · rintro (h | ⟨k, hk, edge, hkget, hval, child, hchild, hcost, hesc⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hklt : k < e
      · exact Or.inl (Or.inr ⟨k, hklt, edge, hkget, hval, child, hchild, hcost, hesc⟩)
      · have hke : k = e := by omega
        subst k
        rw [hget] at hkget
        have hedge : edges[e]'he = edge := Option.some.inj hkget
        subst edge
        exact Or.inr ⟨edges[e]'he, hget, hval, child, hchild, hcost, hesc⟩
  · rintro (h | ⟨edge, hkget, hval, child, hchild, hcost, hesc⟩)
    · rcases h with hsingle | ⟨k, hk, edge, hkget, hval, child, hchild, hcost, hesc⟩
      · exact Or.inl hsingle
      · exact Or.inr ⟨k, by omega, edge, hkget, hval, child, hchild, hcost, hesc⟩
    · rw [hget] at hkget
      have hedge : edges[e]'he = edge := Option.some.inj hkget
      subst edge
      exact Or.inr ⟨e, Nat.lt_succ_self e, edges[e]'he, hget, hval, child, hchild, hcost, hesc⟩

private theorem node_best_loop_step (nodes : List domain.RegionNode)
    (edges : Slice domain.RegionEdge) (dp : Slice Std.Usize)
    (budget ids best e : Std.Usize)
    (hbudgetLt : budget.val + 1 < UScalarTy.Usize.size)
    (he : e.val < edges.val.length)
    (hbestLe : best.val ≤ budget.val + 1)
    (hbestT : ∀ t, t ≤ budget.val →
      (best.val ≤ t ↔ GoodUpTo nodes ids.val edges.val e.val t))
    (valid : EdgesValid edges.val)
    (hchild : ∀ edge ∈ edges.val, NodeThreshold dp nodes ids.val budget.val edge.child.val) :
    ∃ best1 e1 : Std.Usize,
      domain.node_best_loop.body dp budget edges best e =
        Result.ok (ControlFlow.cont (best1, e1)) ∧
      e1.val = e.val + 1 ∧ best1.val ≤ budget.val + 1 ∧
      (∀ t, t ≤ budget.val →
        (best1.val ≤ t ↔ GoodUpTo nodes ids.val edges.val e1.val t)) := by
  let edge := edges.val[e.val]'he
  have hemem : edge ∈ edges.val := List.getElem_mem he
  have hgetEdge : edges.val[e.val]? = some edge := List.getElem?_eq_getElem he
  have test : e < alloc.vec.Vec.len edges := by
    change e.val < (alloc.vec.Vec.len edges).val
    rw [alloc.vec.Vec.len_val]
    exact he
  have indexEdge : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.RegionEdge)
      edges e = Result.ok edge := by
    rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
      Slice.index_usize_of_lt _ _ he]
  have eRoom : e.val + 1 < UScalarTy.Usize.size := by
    have := edges.bound; omega
  let e1 : Std.Usize := ⟨e.val + 1, eRoom⟩
  have e1Val : e1.val = e.val + 1 := rfl
  have incE : e + (⟨1, by decide⟩ : Std.Usize) = Result.ok e1 :=
    UScalar.add_eq_ok_iff.mpr rfl
  have eValid : EdgeValid edge := valid edge hemem
  have hEdgePos : 1 ≤ edge.length.val := by
    have hn : edge.label.bytes.val ≠ [] := eValid.2.1.1
    have hlen : edge.label.bytes.val.length = edge.length.val := eValid.1.symm
    have := List.length_pos_iff.mpr hn
    omega
  let edgeCost : Std.Usize := ⟨edge.length.val - 1,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) edge.length.bound⟩
  have edgeCostVal : edgeCost.val = edge.length.val - 1 := rfl
  have subEdge : edge.length - (⟨1, by decide⟩ : Std.Usize) = Result.ok edgeCost := by
    apply UScalar.sub_eq_ok_iff.mpr
    change edgeCost.val + 1 = edge.length.val
    omega
  have edgeNeZero : edge.length ≠ (⟨0, by decide⟩ : Std.Usize) := by
    intro h
    have hv := congrArg UScalar.val h
    change edge.length.val = 0 at hv
    omega
  have nonzero : (edge.length != (⟨0, by decide⟩ : Std.Usize)) = true :=
    bne_iff_ne.mpr edgeNeZero
  obtain ⟨tail, childNode, hdpOpt, hnodeOpt, htailLe, htailThresh⟩ :=
    hchild edge hemem
  have indexDp : Slice.index_usize dp edge.child = Result.ok tail :=
    slice_index_of_opt hdpOpt
  -- Convert the new edge contribution into a condition on tail.
  have contribIff (t : Nat) (ht : t ≤ budget.val) :
      (((edge.length.val - 1) ≤ t ∧
        ∃ child, nodes[edge.child.val]? = some child ∧
          EscapeWithin nodes edge.child.val (ids.val - child.depth.val)
            (t - (edge.length.val - 1)))) ↔
        (edgeCost.val ≤ t ∧ tail.val ≤ t - edgeCost.val) := by
    constructor
    · rintro ⟨hcost, child, hchildN, hesc⟩
      rw [hnodeOpt] at hchildN
      have hcEq : child = childNode := (Option.some.inj hchildN).symm
      subst child
      have htsub : t - (edge.length.val - 1) ≤ budget.val + 1 := by omega
      have htsubB : t - (edge.length.val - 1) ≤ budget.val := by omega
      have htailVal := (htailThresh (t - (edge.length.val - 1)) htsubB).mpr hesc
      refine ⟨?_, ?_⟩
      · rw [edgeCostVal]; exact hcost
      · rw [edgeCostVal]; exact htailVal
    · rintro ⟨hcost, htail⟩
      rw [edgeCostVal] at hcost htail
      refine ⟨hcost, childNode, hnodeOpt, ?_⟩
      have htsubB : t - (edge.length.val - 1) ≤ budget.val := by omega
      exact (htailThresh (t - (edge.length.val - 1)) htsubB).mp htail
  have goodSucc (t : Nat) (ht : t ≤ budget.val) :
      GoodUpTo nodes ids.val edges.val (e.val + 1) t ↔
        GoodUpTo nodes ids.val edges.val e.val t ∨
          (edgeCost.val ≤ t ∧ tail.val ≤ t - edgeCost.val) := by
    have hs := GoodUpTo_succ (nodes := nodes) (ids := ids.val) (edges := edges.val) he t
    rw [hs]
    constructor
    · rintro (h | ⟨edge', hget', hval, child, hchildN, hcost, hesc⟩)
      · exact Or.inl h
      · rw [hgetEdge] at hget'
        have hedgeEq : edge' = edge := (Option.some.inj hget').symm
        subst edge'
        exact Or.inr ((contribIff t ht).mp ⟨hcost, child, hchildN, hesc⟩)
    · rintro (h | hcon)
      · exact Or.inl h
      · rcases (contribIff t ht).mpr hcon with ⟨hcost, child, hchildN, hesc⟩
        exact Or.inr ⟨edge, hgetEdge, eValid, child, hchildN, hcost, hesc⟩
  -- room and total
  let room : Std.Usize := ⟨budget.val - edgeCost.val,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) budget.bound⟩
  have roomVal : room.val = budget.val - edgeCost.val := rfl
  -- Case analysis matching the generated loop body.
  by_cases hle : edgeCost.val ≤ budget.val
  · have leU : edgeCost <= budget := hle
    by_cases hltb : edgeCost.val < best.val
    · have ltU : edgeCost < best := hltb
      have subRoom : budget - edgeCost = Result.ok room := by
        apply UScalar.sub_eq_ok_iff.mpr
        dsimp [room]; omega
      by_cases htailRoom : tail.val ≤ room.val
      · have htU : tail <= room := htailRoom
        have totalRoom : edgeCost.val + tail.val < UScalarTy.Usize.size := by
          dsimp [room] at htailRoom; omega
        let total : Std.Usize := ⟨edgeCost.val + tail.val, totalRoom⟩
        have totalVal : total.val = edgeCost.val + tail.val := rfl
        have addTotal : edgeCost + tail = Result.ok total :=
          UScalar.add_eq_ok_iff.mpr rfl
        have totalLeBudget : total.val ≤ budget.val := by
          dsimp [room, total] at htailRoom ⊢; omega
        by_cases htotalBest : total.val < best.val
        · have totalBestU : total < best := htotalBest
          have body : domain.node_best_loop.body dp budget edges best e =
              Result.ok (ControlFlow.cont (total, e1)) := by
            unfold domain.node_best_loop.body
            dsimp only
            simp only [test, ite_true, indexEdge, bind_ok, nonzero, ite_true, subEdge,
              leU, ite_true, ltU, ite_true, indexDp, subRoom, htU, ite_true,
              addTotal, totalBestU, incE]
          refine ⟨total, e1, body, e1Val, by omega, ?_⟩
          intro t ht
          have hgc := goodSucc t ht
          have htotIff : (edgeCost.val ≤ t ∧ tail.val ≤ t - edgeCost.val) ↔
              total.val ≤ t := by
            constructor
            · rintro ⟨h1, h2⟩; dsimp [total]; omega
            · intro h; constructor <;> dsimp [total] at h <;> omega
          rw [hgc, htotIff]
          constructor
          · intro htot; exact Or.inr htot
          · intro h
            rcases h with hold | htot
            · have hb := (hbestT t ht).mpr hold
              omega
            · exact htot
        · have notTotalBest : ¬ total < best := by
            change ¬ total.val < best.val; omega
          have body : domain.node_best_loop.body dp budget edges best e =
              Result.ok (ControlFlow.cont (best, e1)) := by
            unfold domain.node_best_loop.body
            dsimp only
            simp only [test, ite_true, indexEdge, bind_ok, nonzero, ite_true, subEdge,
              leU, ite_true, ltU, ite_true, indexDp, subRoom, htU, ite_true,
              addTotal, notTotalBest, ite_false, incE]
          refine ⟨best, e1, body, e1Val, hbestLe, ?_⟩
          intro t ht
          have hgc := goodSucc t ht
          have htotIff : (edgeCost.val ≤ t ∧ tail.val ≤ t - edgeCost.val) ↔
              total.val ≤ t := by
            constructor
            · rintro ⟨h1, h2⟩; dsimp [total]; omega
            · intro h; constructor <;> dsimp [total] at h <;> omega
          rw [hgc, hbestT t ht, htotIff]
          constructor
          · intro hb; exact Or.inl hb
          · intro h
            rcases h with hb | htot
            · exact hb
            · change ¬ total.val < best.val at notTotalBest
              dsimp [total] at htot
              have hb : best.val ≤ t := by omega
              exact (hbestT t ht).mp hb
      · have htailOver : ¬ tail <= room := htailRoom
        have body : domain.node_best_loop.body dp budget edges best e =
            Result.ok (ControlFlow.cont (best, e1)) := by
          unfold domain.node_best_loop.body
          dsimp only
          simp only [test, ite_true, indexEdge, bind_ok, nonzero, ite_true, subEdge,
            leU, ite_true, ltU, ite_true, indexDp, subRoom, htailOver, ite_false, incE]
        refine ⟨best, e1, body, e1Val, hbestLe, ?_⟩
        intro t ht
        have hgc := goodSucc t ht
        have hfalse : ¬ (edgeCost.val ≤ t ∧ tail.val ≤ t - edgeCost.val) := by
          rintro ⟨h1, h2⟩
          dsimp [room] at htailRoom
          omega
        rw [hgc]
        constructor
        · intro hb; exact Or.inl ((hbestT t ht).mp hb)
        · intro h
          rcases h with hold | hcon
          · exact (hbestT t ht).mpr hold
          · exact False.elim (hfalse hcon)
    · have hnotLt : ¬ edgeCost < best := by
        change ¬ edgeCost.val < best.val; omega
      have hbestLeCost : best.val ≤ edgeCost.val := by
        have h := hnotLt
        change ¬ edgeCost.val < best.val at h
        omega
      have body : domain.node_best_loop.body dp budget edges best e =
          Result.ok (ControlFlow.cont (best, e1)) := by
        unfold domain.node_best_loop.body
        dsimp only
        simp only [test, ite_true, indexEdge, bind_ok, nonzero, ite_true, subEdge,
          leU, ite_true, hnotLt, ite_false, incE]
      refine ⟨best, e1, body, e1Val, hbestLe, ?_⟩
      intro t ht
      rw [goodSucc t ht]
      constructor
      · intro hb; exact Or.inl ((hbestT t ht).mp hb)
      · intro h
        rcases h with hold | hcon
        · exact (hbestT t ht).mpr hold
        · have h1 := hcon.1
          omega
  · have hgt : ¬ edgeCost <= budget := by
      change ¬ edgeCost.val ≤ budget.val; omega
    have body : domain.node_best_loop.body dp budget edges best e =
        Result.ok (ControlFlow.cont (best, e1)) := by
      unfold domain.node_best_loop.body
      dsimp only
      simp only [test, ite_true, indexEdge, bind_ok, nonzero, ite_true, subEdge,
        hgt, ite_false, incE]
    refine ⟨best, e1, body, e1Val, hbestLe, ?_⟩
    intro t ht
    have hgc := goodSucc t ht
    have hfalse : ¬ (edgeCost.val ≤ t ∧ tail.val ≤ t - edgeCost.val) := by
      rintro ⟨h1, _⟩; omega
    rw [hgc]
    constructor
    · intro hb; exact Or.inl ((hbestT t ht).mp hb)
    · intro h
      rcases h with hold | hcon
      · exact (hbestT t ht).mpr hold
      · exact False.elim (hfalse hcon)

private abbrev nodeBestBody (dp : Slice Std.Usize) (budget : Std.Usize)
    (edges : Slice domain.RegionEdge) (st : Std.Usize × Std.Usize) :
    Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize) :=
  match st with
  | (best, e) => domain.node_best_loop.body dp budget edges best e

private theorem node_best_loop_runs_aux (nodes : List domain.RegionNode)
    (edges : Slice domain.RegionEdge) (dp : Slice Std.Usize)
    (budget ids : Std.Usize) (valid : EdgesValid edges.val)
    (hchild : ∀ edge ∈ edges.val,
      NodeThreshold dp nodes ids.val budget.val edge.child.val)
    (hbudgetLt : budget.val + 1 < UScalarTy.Usize.size)
    (_hroom : edges.val.length + budget.val + 3 < UScalarTy.Usize.size) :
    ∀ (d : Nat) (best e : Std.Usize),
      edges.val.length - e.val = d → e.val ≤ edges.val.length →
      best.val ≤ budget.val + 1 →
      (∀ t, t ≤ budget.val →
        (best.val ≤ t ↔ GoodUpTo nodes ids.val edges.val e.val t)) →
      ∃ steps r, steps ≤ d + 1 ∧
        Runs (nodeBestBody dp budget edges) (best, e) steps (Result.ok r) ∧
        r.val ≤ budget.val + 1 ∧
        (∀ t, t ≤ budget.val →
          (r.val ≤ t ↔ GoodUpTo nodes ids.val edges.val edges.val.length t)) := by
  intro d
  induction d with
  | zero =>
    intro best e hd he hbestLe hbestT
    have heq : e.val = edges.val.length := by omega
    have notlt : ¬ e < alloc.vec.Vec.len edges := by
      change ¬ e.val < (alloc.vec.Vec.len edges).val
      rw [alloc.vec.Vec.len_val]
      omega
    have step : domain.node_best_loop.body dp budget edges best e =
        Result.ok (ControlFlow.done best) := by
      unfold domain.node_best_loop.body
      dsimp only
      simp only [notlt, ite_false]
    have hv : nodeBestBody dp budget edges (best, e) =
        Result.ok (ControlFlow.done best) := step
    refine ⟨1, best, by omega, .done hv, hbestLe, ?_⟩
    intro t ht
    rw [hbestT t ht, heq]
  | succ k ih =>
    intro best e hd he hbestLe hbestT
    have eLt : e.val < edges.val.length := by omega
    obtain ⟨best1, e1, hbody, he1, hbest1Le, hbest1T⟩ :=
      node_best_loop_step nodes edges dp budget ids best e hbudgetLt eLt hbestLe hbestT
        valid hchild
    have hv : nodeBestBody dp budget edges (best, e) =
        Result.ok (ControlFlow.cont (best1, e1)) := hbody
    have hd1 : edges.val.length - e1.val = k := by omega
    have he1Le : e1.val ≤ edges.val.length := by omega
    obtain ⟨steps, r, bound, run, rLe, rT⟩ :=
      ih best1 e1 hd1 he1Le hbest1Le hbest1T
    refine ⟨steps + 1, r, by omega, .cont hv run, rLe, rT⟩

private theorem node_best_loop_runs (nodes : List domain.RegionNode)
    (edges : Slice domain.RegionEdge) (dp : Slice Std.Usize)
    (budget ids : Std.Usize) (best e : Std.Usize)
    (valid : EdgesValid edges.val)
    (hchild : ∀ edge ∈ edges.val,
      NodeThreshold dp nodes ids.val budget.val edge.child.val)
    (hbudgetLt : budget.val + 1 < UScalarTy.Usize.size)
    (hroom : edges.val.length + budget.val + 3 < UScalarTy.Usize.size)
    (he : e.val ≤ edges.val.length)
    (hbestLe : best.val ≤ budget.val + 1)
    (hbestT : ∀ t, t ≤ budget.val →
      (best.val ≤ t ↔ GoodUpTo nodes ids.val edges.val e.val t)) :
    ∃ r, domain.node_best_loop dp budget edges best e = Result.ok r ∧
      r.val ≤ budget.val + 1 ∧
      (∀ t, t ≤ budget.val →
        (r.val ≤ t ↔ GoodUpTo nodes ids.val edges.val edges.val.length t)) := by
  obtain ⟨steps, r, bound, run, rLe, rT⟩ :=
    node_best_loop_runs_aux nodes edges dp budget ids valid hchild
      hbudgetLt hroom (edges.val.length - e.val) best e rfl he hbestLe hbestT
  have stepsBound : steps ≤ LoopBound.steps (best, e) := by
    change steps ≤ UScalarTy.Usize.size - best.val
    omega
  have hloop : domain.node_best_loop dp budget edges best e = Result.ok r := by
    unfold domain.node_best_loop
    change iterate (nodeBestBody dp budget edges) (LoopBound.steps (best, e))
      (best, e) = Result.ok r
    exact run.iterate_eq stepsBound
  exact ⟨r, hloop, rLe, rT⟩

private theorem goodUpTo_full_iff (nodes : List domain.RegionNode) (ids : Nat)
    (edges : List domain.RegionEdge) (t : Nat) :
    GoodUpTo nodes ids edges edges.length t ↔
      SingleEscape edges t ∨
      ∃ edge ∈ edges, EdgeValid edge ∧
        (edge.length.val - 1) ≤ t ∧
        ∃ child, nodes[edge.child.val]? = some child ∧
          EscapeWithin nodes edge.child.val (ids - child.depth.val)
            (t - (edge.length.val - 1)) := by
  constructor
  · rintro (h | ⟨k, hk, edge, hget, hval, child, hchild, hcost, hesc⟩)
    · exact Or.inl h
    · refine Or.inr ⟨edge, ?_, hval, hcost, child, hchild, hesc⟩
      exact mem_iff_exists_getElem?.mpr ⟨k, hk, hget⟩
  · rintro (h | ⟨edge, hemem, hval, hcost, child, hchild, hesc⟩)
    · exact Or.inl h
    · obtain ⟨k, hk, hget⟩ := mem_iff_exists_getElem?.mp hemem
      exact Or.inr ⟨k, hk, edge, hget, hval, child, hchild, hcost, hesc⟩

private theorem node_best_spec (nodes : Slice domain.RegionNode) (index : Std.Usize)
    (dp : Slice Std.Usize) (budget ids inf : Std.Usize)
    (wf : NodesWF nodes.val ids.val)
    (hidx : index.val < nodes.val.length)
    (hinf : inf.val = budget.val + 1)
    (hbudgetLt : budget.val + 1 < UScalarTy.Usize.size)
    (hroom : ∀ rn, nodes.val[index.val]? = some rn →
      rn.children.val.length + budget.val + 3 < UScalarTy.Usize.size)
    (hdp : ∀ j (_hj : j < nodes.val.length), index.val < j →
      NodeThreshold dp nodes.val ids.val budget.val j) :
    ∃ hnode : index.val < nodes.val.length,
      let rn := nodes.val[index.val]'hnode
      ∃ r, domain.node_best nodes index dp budget ids inf = Result.ok r ∧
        r.val ≤ budget.val + 1 ∧
        (∀ t, t ≤ budget.val →
          (r.val ≤ t ↔ EscapeWithin nodes.val index.val (ids.val - rn.depth.val) t)) := by
  let rn := nodes.val[index.val]'hidx
  have hrnOpt : nodes.val[index.val]? = some rn := nodes_opt_of_lt hidx
  have indexNodes : Slice.index_usize nodes index = Result.ok rn := by
    rw [Slice.index_usize_of_lt nodes index hidx]
  have wfIdx := wf.2.2 index.val hidx
  have depthLe : rn.depth.val ≤ ids.val := by simpa [rn] using wfIdx.1
  refine ⟨hidx, ?_⟩
  change ∃ r, domain.node_best nodes index dp budget ids inf = Result.ok r ∧
    r.val ≤ budget.val + 1 ∧
    (∀ t, t ≤ budget.val →
      (r.val ≤ t ↔ EscapeWithin nodes.val index.val (ids.val - rn.depth.val) t))
  by_cases hterm : rn.terminal = true
  · have body : domain.node_best nodes index dp budget ids inf = Result.ok inf := by
      unfold domain.node_best
      simp only [indexNodes, bind_ok, hterm, ite_true]
    refine ⟨inf, body, by rw [hinf], ?_⟩
    intro t ht
    have hfalse := escapeWithin_terminal (nodes := nodes.val) (idx := index.val)
      hrnOpt hterm (ids.val - rn.depth.val) t
    constructor
    · intro hle; rw [hinf] at hle; omega
    · intro h; exact False.elim (hfalse h)
  · have htermF : rn.terminal = false := by cases hb : rn.terminal <;> simp_all
    by_cases hdepthGe : rn.depth.val ≥ ids.val
    · have hdepthGeU : rn.depth >= ids := hdepthGe
      have body : domain.node_best nodes index dp budget ids inf = Result.ok zeroU := by
        unfold domain.node_best
        simp only [indexNodes, bind_ok, hterm, Bool.false_eq_true, ite_false,
          hdepthGeU, ite_true]
        apply congrArg Result.ok
        apply UScalar.val_inj
        rfl
      refine ⟨zeroU, body, by rw [zeroU_val]; omega, ?_⟩
      intro t ht
      have hrem0 : ids.val - rn.depth.val = 0 := by omega
      constructor
      · intro _; rw [hrem0]
        refine ⟨[], rfl, by simp, ⟨rn, hrnOpt, htermF⟩, by simp [sumCost]⟩
      · intro _; change 0 ≤ t; omega
    · have hdepthLt : rn.depth.val < ids.val := by omega
      have hdepthNotU : ¬ rn.depth >= ids := by
        change ¬ rn.depth.val ≥ ids.val; omega
      have validChildren : EdgesValid rn.children.val :=
        fun e he => (wfIdx.2.2 e he).2.2.2
      have distinctChildren : DistinctLabels rn.children.val := wfIdx.2.1
      have roomChildren := hroom rn hrnOpt
      have hcapLt : rn.children.val.length + 3 < UScalarTy.Usize.size := by omega
      have roomBudget : budget.val + 2 < UScalarTy.Usize.size := by omega
      obtain ⟨esc, escExec, escLe, escT⟩ :=
        escape_cost_spec rn.children budget inf validChildren distinctChildren
          hcapLt hinf roomBudget
      have escSingle : ∀ t, t ≤ budget.val →
          (esc.val ≤ t ↔ SingleEscape rn.children.val t) := by
        intro t ht
        rw [escT t ht]
        unfold SingleEscape labelCost
        rfl
      have hbest0T : ∀ t, t ≤ budget.val →
          (esc.val ≤ t ↔ GoodUpTo nodes.val ids.val rn.children.val 0 t) := by
        intro t ht
        rw [GoodUpTo_zero]
        exact escSingle t ht
      have hchild : ∀ edge ∈ rn.children.val,
          NodeThreshold dp nodes.val ids.val budget.val edge.child.val := by
        intro edge hemem
        have wfE := wfIdx.2.2 edge hemem
        exact hdp edge.child.val wfE.1 wfE.2.1
      obtain ⟨best, hloopExec, bestLe, bestT⟩ :=
        node_best_loop_runs nodes.val rn.children dp budget ids esc zeroU validChildren
          hchild hbudgetLt roomChildren (by rw [zeroU_val]; omega) escLe hbest0T
      have body : domain.node_best nodes index dp budget ids inf = Result.ok best := by
        unfold domain.node_best
        simp only [indexNodes, bind_ok, hterm, Bool.false_eq_true, ite_false,
          hdepthNotU, ite_false, alloc.vec.Vec.deref, escExec, bind_ok]
        simpa [zeroU] using hloopExec
      refine ⟨best, body, bestLe, ?_⟩
      intro t ht
      rw [bestT t ht, goodUpTo_full_iff,
        escapeWithin_step wf hidx hrnOpt htermF hdepthLt t]

private abbrev comp0Body (nodes : Slice domain.RegionNode) (inf : Std.Usize)
    (st : alloc.vec.Vec Std.Usize × Std.Usize) :
    Result (ControlFlow (alloc.vec.Vec Std.Usize × Std.Usize)
      (alloc.vec.Vec Std.Usize)) :=
  match st with
  | (dp, k) => domain.completion_cost_loop0.body nodes inf dp k

private theorem completion_cost_loop0_runs_aux (nodes : Slice domain.RegionNode)
    (inf : Std.Usize) :
    ∀ (d : Nat) (dp : alloc.vec.Vec Std.Usize) (k : Std.Usize),
      nodes.val.length - k.val = d → k.val ≤ nodes.val.length →
      dp.val.length = k.val →
      (∀ i, i < k.val → dp.val[i]? = some inf) →
      ∃ steps dp', steps ≤ d + 1 ∧
        Runs (comp0Body nodes inf) (dp, k) steps (.ok dp') ∧
        dp'.val.length = nodes.val.length ∧
        (∀ i, i < nodes.val.length → dp'.val[i]? = some inf) := by
  intro d
  induction d with
  | zero =>
    intro dp k hd hk hlen hinf
    have heq : k.val = nodes.val.length := by omega
    have notlt : ¬ k < Slice.len nodes := by
      change ¬ k.val < (Slice.len nodes).val
      rw [Slice.len_val]; omega
    have body : comp0Body nodes inf (dp, k) = Result.ok (ControlFlow.done dp) := by
      change domain.completion_cost_loop0.body nodes inf dp k = Result.ok (ControlFlow.done dp)
      unfold domain.completion_cost_loop0.body
      dsimp only
      simp only [notlt, ite_false]
    refine ⟨1, dp, by omega, .done body, ?_, ?_⟩
    · rw [hlen, heq]
    · intro i hi
      exact hinf i (by omega)
  | succ d ih =>
    intro dp k hd hk hlen hinf
    have kLt : k.val < nodes.val.length := by omega
    have test : k < Slice.len nodes := by
      change k.val < (Slice.len nodes).val
      rw [Slice.len_val]; exact kLt
    have pushLt : dp.val.length + 1 < UScalarTy.Usize.size := by
      have := nodes.bound; omega
    let dp1 : alloc.vec.Vec Std.Usize :=
      ⟨dp.val ++ [inf], by simp; omega⟩
    have push : alloc.vec.Vec.push dp inf = Result.ok dp1 :=
      alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    have kRoom : k.val + 1 < UScalarTy.Usize.size := by
      have := nodes.bound; omega
    let k1 : Std.Usize := ⟨k.val + 1, kRoom⟩
    have k1Val : k1.val = k.val + 1 := rfl
    have incK : k + (⟨1, by decide⟩ : Std.Usize) = Result.ok k1 :=
      UScalar.add_eq_ok_iff.mpr rfl
    have body : comp0Body nodes inf (dp, k) = Result.ok (ControlFlow.cont (dp1, k1)) := by
      change domain.completion_cost_loop0.body nodes inf dp k =
        Result.ok (ControlFlow.cont (dp1, k1))
      unfold domain.completion_cost_loop0.body
      dsimp only
      simp only [test, ite_true, push, bind_ok, incK]
    have hd1 : nodes.val.length - k1.val = d := by omega
    have hk1 : k1.val ≤ nodes.val.length := by omega
    have hlen1 : dp1.val.length = k1.val := by
      dsimp [dp1]; simp [k1Val, hlen]
    have hinf1 : ∀ i, i < k1.val → dp1.val[i]? = some inf := by
      intro i hi
      by_cases hik : i < k.val
      · have hget : dp1.val[i]? = dp.val[i]? := by
          dsimp [dp1]
          have hiLt : i < dp.val.length := by omega
          have hiLt' : i < (dp.val ++ [inf]).length := by simp; omega
          rw [List.getElem?_eq_getElem hiLt', List.getElem?_eq_getElem hiLt]
          simp [List.getElem_append_left hiLt]
        rw [hget]; exact hinf i hik
      · have hieq : i = k.val := by omega
        subst i
        dsimp [dp1]
        rw [← hlen]
        rw [List.getElem?_eq_getElem (by simp)]
        simp
    obtain ⟨steps, dp', bound, run, dpLen, dpInf⟩ :=
      ih dp1 k1 hd1 hk1 hlen1 hinf1
    refine ⟨steps + 1, dp', by omega, .cont body run, dpLen, dpInf⟩

private theorem completion_cost_loop0_runs (nodes : Slice domain.RegionNode)
    (inf : Std.Usize) :
    ∃ dp, domain.completion_cost_loop0 nodes inf (alloc.vec.Vec.new Std.Usize) zeroU =
        Result.ok dp ∧
      dp.val.length = nodes.val.length ∧
      (∀ i, i < nodes.val.length → dp.val[i]? = some inf) := by
  obtain ⟨steps, dp, bound, run, dpLen, dpInf⟩ :=
    completion_cost_loop0_runs_aux nodes inf nodes.val.length
      (alloc.vec.Vec.new Std.Usize) zeroU (by simp [zeroU_val]) (by simp [zeroU_val])
      (by simp [alloc.vec.Vec.new, zeroU_val]) (by simp [zeroU_val])
  have stepsBound : steps ≤ LoopBound.steps
      ((alloc.vec.Vec.new Std.Usize, zeroU) : alloc.vec.Vec Std.Usize × Std.Usize) := by
    change steps ≤ UScalarTy.Usize.size - zeroU.val
    rw [zeroU_val]
    have := nodes.bound
    omega
  have hloop : domain.completion_cost_loop0 nodes inf (alloc.vec.Vec.new Std.Usize) zeroU =
      Result.ok dp := by
    unfold domain.completion_cost_loop0
    change iterate (comp0Body nodes inf) (LoopBound.steps
      ((alloc.vec.Vec.new Std.Usize, zeroU) : alloc.vec.Vec Std.Usize × Std.Usize))
      (alloc.vec.Vec.new Std.Usize, zeroU) = Result.ok dp
    exact run.iterate_eq stepsBound
  exact ⟨dp, hloop, dpLen, dpInf⟩

private abbrev comp1Body (nodes : Slice domain.RegionNode) (budget ids inf : Std.Usize)
    (st : alloc.vec.Vec Std.Usize × Std.Usize) :
    Result (ControlFlow (alloc.vec.Vec Std.Usize × Std.Usize)
      (alloc.vec.Vec Std.Usize)) :=
  match st with
  | (dp, index) => domain.completion_cost_loop1.body nodes budget ids inf dp index

private theorem completion_cost_loop1_runs_aux (nodes : Slice domain.RegionNode)
    (budget ids inf : Std.Usize)
    (wf : NodesWF nodes.val ids.val)
    (hinf : inf.val = budget.val + 1)
    (hbudgetLt : budget.val + 1 < UScalarTy.Usize.size)
    (hroomNode : ∀ i (hi : i < nodes.val.length),
      (nodes.val[i]'hi).children.val.length + budget.val + 3 < UScalarTy.Usize.size) :
    ∀ (d : Nat) (dp : alloc.vec.Vec Std.Usize) (index : Std.Usize),
      index.val = d → index.val ≤ nodes.val.length →
      dp.val.length = nodes.val.length →
      (∀ j (_hj : j < nodes.val.length), index.val ≤ j →
        NodeThreshold dp nodes.val ids.val budget.val j) →
      ∃ steps dp', steps ≤ d + 1 ∧
        Runs (comp1Body nodes budget ids inf) (dp, index) steps (.ok dp') ∧
        dp'.val.length = nodes.val.length ∧
        (∀ j (_hj : j < nodes.val.length),
          NodeThreshold dp' nodes.val ids.val budget.val j) := by
  intro d
  induction d with
  | zero =>
    intro dp index hd hle hlen hdp
    have heq : index.val = 0 := by omega
    have notgt : ¬ index > (⟨0, by decide⟩ : Std.Usize) := by
      change ¬ (0 : Nat) < index.val
      omega
    have body : comp1Body nodes budget ids inf (dp, index) =
        Result.ok (ControlFlow.done dp) := by
      change domain.completion_cost_loop1.body nodes budget ids inf dp index =
        Result.ok (ControlFlow.done dp)
      unfold domain.completion_cost_loop1.body
      dsimp only
      simp only [notgt, ite_false]
    refine ⟨1, dp, by omega, .done body, hlen, ?_⟩
    intro j hj
    exact hdp j hj (by omega)
  | succ d ih =>
    intro dp index hd hle hlen hdp
    have hpos : index > (⟨0, by decide⟩ : Std.Usize) := by
      change 0 < index.val
      omega
    have subSafe : 1 ≤ index.val := by
      have := hpos; change 0 < index.val at this; omega
    let index1 : Std.Usize := ⟨index.val - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) index.bound⟩
    have index1Val : index1.val = index.val - 1 := rfl
    have subEq : index - (⟨1, by decide⟩ : Std.Usize) = Result.ok index1 := by
      apply UScalar.sub_eq_ok_iff.mpr
      change index1.val + 1 = index.val
      omega
    have hidx1 : index1.val < nodes.val.length := by omega
    have hdpChild : ∀ j (hj : j < nodes.val.length), index1.val < j →
        NodeThreshold dp nodes.val ids.val budget.val j := by
      intro j hj hgt
      exact hdp j hj (by omega)
    have hroomIdx : ∀ rn, nodes.val[index1.val]? = some rn →
        rn.children.val.length + budget.val + 3 < UScalarTy.Usize.size := by
      intro rn hrn
      have hget := getElem_of_opt hrn hidx1
      have hroom := hroomNode index1.val hidx1
      rw [hget] at hroom
      exact hroom
    obtain ⟨hidx1', r, bestExec, bestLe, bestT⟩ :=
      node_best_spec nodes index1 dp budget ids inf wf hidx1 hinf hbudgetLt hroomIdx hdpChild
    -- node_best result for index1 and its threshold
    let rnBest := nodes.val[index1.val]'hidx1
    have hrnOpt : nodes.val[index1.val]? = some rnBest := nodes_opt_of_lt hidx1
    have dpLt : index1.val < dp.val.length := by omega
    let dp1 : alloc.vec.Vec Std.Usize := dp.set index1 r
    have setVal : dp1.val = dp.val.set index1.val r := Slice.set_val dp index1 r
    -- Evaluate the loop body.
    have body : comp1Body nodes budget ids inf (dp, index) =
        Result.ok (ControlFlow.cont (dp1, index1)) := by
      change domain.completion_cost_loop1.body nodes budget ids inf dp index =
        Result.ok (ControlFlow.cont (dp1, index1))
      unfold domain.completion_cost_loop1.body
      dsimp only
      simp only [hpos, ite_true, subEq, bind_ok, alloc.vec.Vec.deref, bestExec, bind_ok]
      -- simplify index_mut
      have idxMut : Slice.index_mut_usize dp index1 =
          Result.ok (dp.val[index1.val]'(by exact dpLt), dp.set index1) :=
        Slice.index_mut_usize_of_lt dp index1 dpLt
      simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexUsizeSlice,
        idxMut, bind_ok]
      rfl
    have hd1 : index1.val = d := by omega
    have hle1 : index1.val ≤ nodes.val.length := by omega
    have hlen1 : dp1.val.length = nodes.val.length := by
      rw [setVal]
      simp [List.length_set, hlen]
    have hdp1 : ∀ j (hj : j < nodes.val.length), index1.val ≤ j →
        NodeThreshold dp1 nodes.val ids.val budget.val j := by
      intro j hj hge
      by_cases hjeq : index1.val = j
      · -- new entry at index1
        subst j
        refine ⟨r, rnBest, ?_, hrnOpt, bestLe, ?_⟩
        · rw [setVal]
          exact List.getElem?_set_self (by rw [hlen]; exact hidx1)
        · intro t ht
          have := bestT t ht
          simpa [rnBest] using this
      · -- entries beyond index1 unchanged
        have hjgt : index1.val < j := by omega
        obtain ⟨v, rn, hdv, hrn, hvLe, hvT⟩ := hdp j hj (by omega)
        refine ⟨v, rn, ?_, hrn, hvLe, hvT⟩
        rw [setVal]
        rw [List.getElem?_set]
        have hne : index1.val ≠ j := hjeq -- wait hjeq : index1.val=j neg? Yes
        simp [hjeq, hdv]
    obtain ⟨steps, dp', bound, run, dpLen, dpThreshold⟩ :=
      ih dp1 index1 hd1 hle1 hlen1 hdp1
    refine ⟨steps + 1, dp', by omega, .cont body run, dpLen, dpThreshold⟩

private theorem completion_cost_loop1_runs (nodes : Slice domain.RegionNode)
    (budget ids : Std.Usize) (inf : Std.Usize)
    (wf : NodesWF nodes.val ids.val)
    (hinf : inf.val = budget.val + 1)
    (hbudgetLt : budget.val + 1 < UScalarTy.Usize.size)
    (hroomNode : ∀ i (hi : i < nodes.val.length),
      (nodes.val[i]'hi).children.val.length + budget.val + 3 < UScalarTy.Usize.size)
    (hnodeRoom : 2 * nodes.val.length + 2 < UScalarTy.Usize.size)
    (dp : alloc.vec.Vec Std.Usize)
    (hlen : dp.val.length = nodes.val.length) :
    ∃ dp', domain.completion_cost_loop1 nodes budget ids inf dp (Slice.len nodes) =
        Result.ok dp' ∧
      dp'.val.length = nodes.val.length ∧
      (∀ j (_hj : j < nodes.val.length),
        NodeThreshold dp' nodes.val ids.val budget.val j) := by
  have hdp0 : ∀ j (hj : j < nodes.val.length), (Slice.len nodes).val ≤ j →
      NodeThreshold dp nodes.val ids.val budget.val j := by
    intro j hj hle
    have hlenVal : (Slice.len nodes).val = nodes.val.length := Slice.len_val nodes
    omega
  obtain ⟨steps, dp', bound, run, dpLen, dpT⟩ :=
    completion_cost_loop1_runs_aux nodes budget ids inf wf hinf hbudgetLt hroomNode
      (Slice.len nodes).val dp (Slice.len nodes)
      rfl (by rw [Slice.len_val]) hlen hdp0
  have stepsBound : steps ≤ LoopBound.steps (dp, Slice.len nodes) := by
    change steps ≤ UScalarTy.Usize.size - (Slice.len nodes).val
    rw [Slice.len_val]
    have bound' := bound
    rw [Slice.len_val] at bound'
    omega
  have hloop : domain.completion_cost_loop1 nodes budget ids inf dp (Slice.len nodes) =
      Result.ok dp' := by
    unfold domain.completion_cost_loop1
    change iterate (comp1Body nodes budget ids inf) (LoopBound.steps (dp, Slice.len nodes))
      (dp, Slice.len nodes) = Result.ok dp'
    exact run.iterate_eq stepsBound
  exact ⟨dp', hloop, dpLen, dpT⟩

private theorem completion_cost_spec (nodes : Slice domain.RegionNode)
    (budget ids : Std.Usize)
    (wf : NodesWF nodes.val ids.val)
    (hbudgetLt : budget.val + 1 < UScalarTy.Usize.size)
    (hroomNode : ∀ i (hi : i < nodes.val.length),
      (nodes.val[i]'hi).children.val.length + budget.val + 3 < UScalarTy.Usize.size)
    (hnodeRoom : 2 * nodes.val.length + 2 < UScalarTy.Usize.size) :
    ∃ r, domain.completion_cost nodes budget ids = Result.ok r ∧
      r.val ≤ budget.val + 1 ∧
      (∀ t, t ≤ budget.val →
        (r.val ≤ t ↔ EscapeWithin nodes.val 0 ids.val t)) := by
  let inf : Std.Usize := ⟨budget.val + 1, hbudgetLt⟩
  have infVal : inf.val = budget.val + 1 := rfl
  have addInf : budget + (⟨1, by decide⟩ : Std.Usize) = Result.ok inf :=
    UScalar.add_eq_ok_iff.mpr rfl
  obtain ⟨dp0, loop0Eq, dp0Len, dp0Inf⟩ := completion_cost_loop0_runs nodes inf
  obtain ⟨dp1, loop1Eq, dp1Len, dp1T⟩ :=
    completion_cost_loop1_runs nodes budget ids inf wf infVal hbudgetLt
      hroomNode hnodeRoom dp0 dp0Len
  have hnode0 : 0 < nodes.val.length := wf.1
  have dp1ZeroLt : 0 < dp1.val.length := by rw [dp1Len]; exact hnode0
  obtain ⟨v, rn, hdp1v, hnodeRn, hvLe, hvT⟩ :=
    dp1T 0 hnode0
  have rootInfo := wf.2.1
  obtain ⟨root, hrootOpt, hrootDepth⟩ := rootInfo
  have rnRoot : rn = root := by
    rw [hrootOpt] at hnodeRn
    exact (Option.some.inj hnodeRn).symm
  have rnDepth : rn.depth.val = 0 := by rw [rnRoot]; exact hrootDepth
  have indexVal : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      dp1 (⟨0, by decide⟩ : Std.Usize) = Result.ok v := by
    rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
    have hopt : dp1.val[(⟨0, by decide⟩ : Std.Usize).val]? = some v := by
      simpa using hdp1v
    exact slice_index_of_opt hopt
  have body : domain.completion_cost nodes budget ids = Result.ok v := by
    unfold domain.completion_cost
    dsimp only
    rw [addInf]
    have loop0Lit : domain.completion_cost_loop0 nodes inf (alloc.vec.Vec.new Std.Usize)
        (⟨0, by decide⟩ : Std.Usize) = Result.ok dp0 := by
      simpa [zeroU] using loop0Eq
    change (do
      let dp ← domain.completion_cost_loop0 nodes inf (alloc.vec.Vec.new Std.Usize)
        (⟨0, by decide⟩ : Std.Usize)
      let dp1 ← domain.completion_cost_loop1 nodes budget ids inf dp nodes.len
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) dp1
        (⟨0, by decide⟩ : Std.Usize)) = Result.ok v
    rw [loop0Lit]
    simp only [bind_ok, loop1Eq]
    simpa [zeroU] using indexVal
  refine ⟨v, body, hvLe, ?_⟩
  intro t ht
  have hvt := hvT t ht
  rw [hvt]
  have hdiff : ids.val - rn.depth.val = ids.val - 0 := by rw [rnDepth]
  rw [hdiff, Nat.sub_zero]

private def PrefixCovered (nodes : List domain.RegionNode) :
    Nat → List (List Std.U8) → Prop
  | idx, [] => ∃ rn, nodes[idx]? = some rn ∧ rn.terminal = true
  | idx, bs :: rest =>
      ∃ rn, nodes[idx]? = some rn ∧
        (rn.terminal = true ∨
          ∃ e ∈ rn.children.val, e.label.bytes.val = bs ∧
            PrefixCovered nodes e.child.val rest)

private def Follow (nodes : List domain.RegionNode) :
    Nat → List (List Std.U8) → Nat → Prop
  | idx, [], node => node = idx ∧ ∃ rn, nodes[idx]? = some rn
  | idx, bs :: rest, node =>
      ∃ rn, nodes[idx]? = some rn ∧ rn.terminal = false ∧
        ∃ e ∈ rn.children.val, e.label.bytes.val = bs ∧
          Follow nodes e.child.val rest node

private theorem str_eq_ok (a b : Str) :
    alloc.string.String.eq a b = Result.ok (decide (a = b)) := textEquality a b

private theorem string_len_ok (s : Str) :
    alloc.string.String.len s = Result.ok s.bytes.len := rfl

private theorem clone_ok (s : Str) :
    alloc.string.String.clone s = Result.ok s := rfl

private theorem getElem_set_ne {α : Type} {l : List α} {i j : Nat} {a : α}
    (hij : i ≠ j) : (l.set i a)[j]? = l[j]? := by
  rw [List.getElem?_set]
  simp [hij]


private def UniqueParent (nodes : List domain.RegionNode) : Prop :=
  ∀ i (_ : 0 < i) (_ : i < nodes.length),
    ∃ p rn e, p < i ∧ nodes[p]? = some rn ∧ e ∈ rn.children.val ∧
      e.child.val = i ∧
      ∀ p' rn' e', nodes[p']? = some rn' → e' ∈ rn'.children.val →
        e'.child.val = i → p' = p ∧ e' = e

private def ReachesNode (nodes : List domain.RegionNode) (idx target : Nat) :
    List (List Std.U8) → Prop
  | [] => idx = target
  | bs :: rest =>
      ∃ rn, nodes[idx]? = some rn ∧ rn.terminal = false ∧
        ∃ e ∈ rn.children.val, e.label.bytes.val = bs ∧
          ReachesNode nodes e.child.val target rest

private def EnsureGood (nodes : Vec domain.RegionNode) (ids : Nat) (parent : Std.Usize)
    (label : Str) (child : Std.Usize) (nodes' : Vec domain.RegionNode) : Prop :=
  (∃ rn', nodes'.val[parent.val]? = some rn' ∧
    ∃ e ∈ rn'.children.val, e.label = label ∧ e.child = child) ∧
  NodesWF nodes'.val ids ∧
  UniqueParent nodes'.val ∧
  (∀ idx (_hi : idx < nodes.val.length), ∀ labels,
    PrefixCovered nodes'.val idx labels ↔ PrefixCovered nodes.val idx labels) ∧
  (∀ idx target (_hi : idx < nodes.val.length) (_ht : target < nodes.val.length) labels,
    ReachesNode nodes'.val idx target labels ↔ ReachesNode nodes.val idx target labels) ∧
  (∀ rn rn', nodes.val[parent.val]? = some rn → nodes'.val[parent.val]? = some rn' →
    rn'.terminal = rn.terminal) ∧
  (∀ j (hj : j < nodes'.val.length),
    (nodes'.val[j]'hj).children.val.length ≤
      if h : j < nodes.val.length then
        (nodes.val[j]'h).children.val.length + (if j = parent.val then 1 else 0)
      else 0) ∧
  child.val < nodes'.val.length ∧
  nodes'.val.length ≤ nodes.val.length + 1



private theorem prefixCovered_append_dead
    (nodes : List domain.RegionNode) (parent : Nat)
    (rn newParent : domain.RegionNode) (edge : domain.RegionEdge)
    (dead : domain.RegionNode)
    (hparent : parent < nodes.length)
    (hrn : nodes[parent]? = some rn)
    (hnt : newParent.terminal = rn.terminal)
    (_hnd : newParent.depth = rn.depth)
    (hnc : newParent.children.val = rn.children.val ++ [edge])
    (hechild : edge.child.val = nodes.length)
    (hdt : dead.terminal = false)
    (hdc : dead.children.val = [])
    (hchildOld : ∀ idx (hi : idx < nodes.length),
      ∀ e ∈ (nodes[idx]'hi).children.val, e.child.val < nodes.length) :
    ∀ idx (_hi : idx < nodes.length), ∀ labels,
      PrefixCovered ((nodes ++ [dead]).set parent newParent) idx labels ↔
        PrefixCovered nodes idx labels := by
  let newNodes := (nodes ++ [dead]).set parent newParent
  have hnew : newNodes = (nodes.set parent newParent) ++ [dead] := by
    dsimp [newNodes]
    rw [List.set_append]
    simp [hparent]
  have hlenSet : (nodes.set parent newParent).length = nodes.length := List.length_set ..
  have hoptOld : ∀ i (hi : i < nodes.length),
      newNodes[i]? = if i = parent then some newParent else nodes[i]? := by
    intro i hi
    have hiSet : i < (nodes.set parent newParent).length := by rw [hlenSet]; exact hi
    calc newNodes[i]? = ((nodes.set parent newParent) ++ [dead])[i]? := by rw [hnew]
      _ = (nodes.set parent newParent)[i]? := List.getElem?_append_left hiSet
      _ = if parent = i then (if parent < nodes.length then some newParent else none) else nodes[i]? :=
            List.getElem?_set
      _ = if i = parent then some newParent else nodes[i]? := by
            by_cases h : i = parent
            · subst i; simp [hparent]
            · have h' : parent ≠ i := fun hh => h hh.symm
              simp [h', h]
  have hoptNew : newNodes[nodes.length]? = some dead := by
    have hlenLe : (nodes.set parent newParent).length ≤ nodes.length := by rw [hlenSet]
    calc newNodes[nodes.length]? = ((nodes.set parent newParent) ++ [dead])[nodes.length]? := by rw [hnew]
      _ = [dead][nodes.length - (nodes.set parent newParent).length]? :=
            List.getElem?_append_right hlenLe
      _ = some dead := by rw [hlenSet]; simp
  have deadFalse : ∀ labels, ¬ PrefixCovered newNodes nodes.length labels := by
    intro labels
    induction labels with
    | nil =>
      rintro ⟨r, hr, ht⟩
      rw [hoptNew] at hr
      have hreq : r = dead := (Option.some.inj hr).symm
      subst r
      exact Bool.noConfusion (hdt.symm.trans ht)
    | cons bs rest ih =>
      rintro ⟨r, hr, hcase⟩
      rw [hoptNew] at hr
      have hreq : r = dead := (Option.some.inj hr).symm
      subst r
      rcases hcase with ht | ⟨e, hemem, _⟩
      · exact Bool.noConfusion (hdt.symm.trans ht)
      · rw [hdc] at hemem
        simp at hemem
  have hoptParent : newNodes[parent]? = some newParent := by
    rw [hoptOld parent hparent]; simp
  intro idx hi labels
  revert idx hi
  induction labels with
  | nil =>
    intro idx hi
    constructor
    · rintro ⟨r, hr, ht⟩
      rw [hoptOld idx hi] at hr
      by_cases hip : idx = parent
      · rw [ite_eq_left hip] at hr
        have hreq : r = newParent := (Option.some.inj hr).symm
        subst r
        refine ⟨rn, ?_, ?_⟩
        · rw [hip]; exact hrn
        · rw [hnt] at ht; exact ht
      · rw [ite_eq_right hip] at hr
        exact ⟨r, hr, ht⟩
    · rintro ⟨r, hr, ht⟩
      by_cases hip : idx = parent
      · subst idx
        rw [hrn] at hr
        have hreq : r = rn := (Option.some.inj hr).symm
        subst r
        refine ⟨newParent, hoptParent, ?_⟩
        rw [hnt]; exact ht
      · refine ⟨r, ?_, ht⟩
        rw [hoptOld idx hi, ite_eq_right hip]; exact hr
  | cons bs rest ih =>
    intro idx hi
    constructor
    · rintro ⟨r, hr, hcase⟩
      rw [hoptOld idx hi] at hr
      by_cases hip : idx = parent
      · subst idx
        rw [ite_eq_left rfl] at hr
        have hreq : r = newParent := (Option.some.inj hr).symm
        subst r
        rcases hcase with ht | ⟨e, hemem, heq, hcov⟩
        · refine ⟨rn, hrn, Or.inl ?_⟩
          rw [hnt] at ht; exact ht
        · rw [hnc] at hemem
          rcases List.mem_append.mp hemem with hold | hnewedge
          · refine ⟨rn, hrn, Or.inr ?_⟩
            have hnodeEq : nodes[parent]'hi = rn := getElem_of_opt hrn hi
            refine ⟨e, hold, heq, ?_⟩
            have hememOld : e ∈ (nodes[parent]'hi).children.val := by rw [hnodeEq]; exact hold
            exact (ih e.child.val (hchildOld parent hi e hememOld)).mp hcov
          · rw [List.mem_singleton] at hnewedge
            subst e
            have hfalse : ¬ PrefixCovered newNodes edge.child.val rest := by
              rw [hechild]; exact deadFalse rest
            exact False.elim (hfalse hcov)
      · rw [ite_eq_right hip] at hr
        rcases hcase with ht | ⟨e, hemem, heq, hcov⟩
        · exact ⟨r, hr, Or.inl ht⟩
        · have hnodeEq : nodes[idx]'hi = r := getElem_of_opt hr hi
          have hememOld : e ∈ (nodes[idx]'hi).children.val := by rw [hnodeEq]; exact hemem
          exact ⟨r, hr, Or.inr ⟨e, hemem, heq,
            (ih e.child.val (hchildOld idx hi e hememOld)).mp hcov⟩⟩
    · rintro ⟨r, hr, hcase⟩
      by_cases hip : idx = parent
      · subst idx
        rw [hrn] at hr
        have hreq : r = rn := (Option.some.inj hr).symm
        subst r
        refine ⟨newParent, hoptParent, ?_⟩
        rcases hcase with ht | ⟨e, hemem, heq, hcov⟩
        · exact Or.inl (by rw [hnt]; exact ht)
        · refine Or.inr ⟨e, ?_, heq, ?_⟩
          · rw [hnc]; exact List.mem_append_left _ hemem
          · have hnodeEq : nodes[parent]'hparent = rn := getElem_of_opt hrn hparent
            have hememOld : e ∈ (nodes[parent]'hparent).children.val := by
              rw [hnodeEq]; exact hemem
            exact (ih e.child.val (hchildOld parent hparent e hememOld)).mpr hcov
      · refine ⟨r, ?_, ?_⟩
        · rw [hoptOld idx hi, ite_eq_right hip]; exact hr
        · rcases hcase with ht | ⟨e, hemem, heq, hcov⟩
          · exact Or.inl ht
          · have hnodeEq : nodes[idx]'hi = r := getElem_of_opt hr hi
            have hememOld : e ∈ (nodes[idx]'hi).children.val := by rw [hnodeEq]; exact hemem
            exact Or.inr ⟨e, hemem, heq,
              (ih e.child.val (hchildOld idx hi e hememOld)).mpr hcov⟩


private theorem prefixCovered_false_of_dead {nodes : List domain.RegionNode}
    {idx : Nat} {dead : domain.RegionNode}
    (hget : nodes[idx]? = some dead) (hdt : dead.terminal = false)
    (hdc : dead.children.val = []) :
    ∀ labels, ¬ PrefixCovered nodes idx labels := by
  intro labels
  induction labels with
  | nil =>
    rintro ⟨r, hr, ht⟩
    rw [hget] at hr
    have hreq : r = dead := (Option.some.inj hr).symm
    subst r
    exact Bool.noConfusion (hdt.symm.trans ht)
  | cons bs rest ih =>
    rintro ⟨r, hr, hcase⟩
    rw [hget] at hr
    have hreq : r = dead := (Option.some.inj hr).symm
    subst r
    rcases hcase with ht | ⟨e, hemem, _⟩
    · exact Bool.noConfusion (hdt.symm.trans ht)
    · rw [hdc] at hemem
      simp at hemem

private theorem vec_index_of_lt {α : Type} (v : Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i =
      Result.ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
    Slice.index_usize_of_lt _ _ h]

private theorem slice_index_mut_of_lt {α : Type} (s : Slice α) (i : Std.Usize)
    (h : i.val < s.val.length) :
    Slice.index_mut_usize s i = Result.ok (s.val[i.val], s.set i) :=
  Slice.index_mut_usize_of_lt s i h

private theorem set_append_dead_length (nodes : List domain.RegionNode) (parent : Nat)
    (newParent dead : domain.RegionNode) :
    ((nodes ++ [dead]).set parent newParent).length = nodes.length + 1 := by
  rw [List.length_set, List.length_append]
  simp

private theorem set_append_dead_opt (nodes : List domain.RegionNode) (parent : Nat)
    (newParent dead : domain.RegionNode) (hparent : parent < nodes.length) :
    (∀ i (_hi : i < nodes.length),
      ((nodes ++ [dead]).set parent newParent)[i]? =
        if i = parent then some newParent else nodes[i]?) ∧
    ((nodes ++ [dead]).set parent newParent)[nodes.length]? = some dead := by
  have hnew : (nodes ++ [dead]).set parent newParent =
      (nodes.set parent newParent) ++ [dead] := by
    rw [List.set_append]
    simp [hparent]
  have hlenSet : (nodes.set parent newParent).length = nodes.length := List.length_set ..
  constructor
  · intro i hi
    have hiSet : i < (nodes.set parent newParent).length := by rw [hlenSet]; exact hi
    calc ((nodes ++ [dead]).set parent newParent)[i]?
        = ((nodes.set parent newParent) ++ [dead])[i]? := by rw [hnew]
      _ = (nodes.set parent newParent)[i]? := List.getElem?_append_left hiSet
      _ = if parent = i then (if parent < nodes.length then some newParent else none) else nodes[i]? :=
            List.getElem?_set
      _ = if i = parent then some newParent else nodes[i]? := by
            by_cases h : i = parent
            · subst i; simp [hparent]
            · have h' : parent ≠ i := fun hh => h hh.symm
              simp [h', h]
  · have hlenLe : (nodes.set parent newParent).length ≤ nodes.length := by rw [hlenSet]
    calc ((nodes ++ [dead]).set parent newParent)[nodes.length]?
        = ((nodes.set parent newParent) ++ [dead])[nodes.length]? := by rw [hnew]
      _ = [dead][nodes.length - (nodes.set parent newParent).length]? :=
            List.getElem?_append_right hlenLe
      _ = some dead := by rw [hlenSet]; simp

private theorem reachesNode_append_dead {nodes : List domain.RegionNode}
    (parent : Nat) (rn newParent : domain.RegionNode) (edge : domain.RegionEdge)
    (dead : domain.RegionNode)
    (hparent : parent < nodes.length)
    (hrn : nodes[parent]? = some rn)
    (hnt : newParent.terminal = rn.terminal)
    (hnc : newParent.children.val = rn.children.val ++ [edge])
    (hed : edge.child.val = nodes.length)
    (_hdt : dead.terminal = false)
    (hdc : dead.children.val = [])
    (hchildOld : ∀ idx (hi : idx < nodes.length),
      ∀ e ∈ (nodes[idx]'hi).children.val, e.child.val < nodes.length) :
    ∀ {labels idx target}, idx < nodes.length → target < nodes.length →
      (ReachesNode ((nodes ++ [dead]).set parent newParent) idx target labels ↔
        ReachesNode nodes idx target labels) := by
  have hopts := set_append_dead_opt nodes parent newParent dead hparent
  have hnewDead : ∀ labels target, target < nodes.length →
      ¬ ReachesNode ((nodes ++ [dead]).set parent newParent) nodes.length target labels := by
    intro labels target ht h
    cases labels with
    | nil =>
      simp only [ReachesNode] at h; omega
    | cons bs rest =>
      obtain ⟨rn', hrn', _, e, he, _, _⟩ := h
      rw [hopts.2] at hrn'
      have hrnEq : rn' = dead := (Option.some.inj hrn').symm
      rw [hrnEq] at he
      simp [hdc] at he
  intro labels
  induction labels with
  | nil =>
    intro idx target _ _; simp [ReachesNode]
  | cons bs rest ih =>
    intro idx target hi ht
    have hget := hopts.1 idx hi
    constructor
    · rintro ⟨rn', hrn', hterm, e, he, hlab, htail⟩
      rw [hget] at hrn'
      by_cases hip : idx = parent
      · subst hip
        simp only [ite_true] at hrn'
        have := Option.some.inj hrn'; subst rn'
        rw [hnt] at hterm
        rw [hnc] at he
        rcases List.mem_append.mp he with heOld | heEdge
        · have heLt := hchildOld idx hi e (by rw [getElem_of_opt hrn hi]; exact heOld)
          exact ⟨rn, hrn, hterm, e, heOld, hlab, (ih heLt ht).mp htail⟩
        · rw [List.mem_singleton] at heEdge
          subst e
          rw [hed] at htail
          exact (hnewDead rest target ht htail).elim
      · simp only [hip, ite_false] at hrn'
        have heLt := hchildOld idx hi e (by
          rw [getElem_of_opt (show nodes[idx]? = some rn' from hrn') hi]
          exact he)
        exact ⟨rn', hrn', hterm, e, he, hlab, (ih heLt ht).mp htail⟩
    · rintro ⟨rn', hrn', hterm, e, he, hlab, htail⟩
      have heLt := hchildOld idx hi e (by rw [getElem_of_opt hrn' hi]; exact he)
      by_cases hip : idx = parent
      · subst hip
        have := Option.some.inj (hrn'.symm.trans hrn); subst rn'
        refine ⟨newParent, ?_, by rw [hnt]; exact hterm, e, ?_, hlab, (ih heLt ht).mpr htail⟩
        · rw [hget]; simp
        · rw [hnc]; exact List.mem_append_left _ he
      · refine ⟨rn', ?_, hterm, e, he, hlab, (ih heLt ht).mpr htail⟩
        rw [hget, ite_eq_right hip]
        exact hrn'

private theorem set_append_dead_get_old (nodes : List domain.RegionNode) (parent : Nat)
    (newParent dead : domain.RegionNode) (hparent : parent < nodes.length)
    (i : Nat) (hi : i < nodes.length) :
    ((nodes ++ [dead]).set parent newParent)[i]'
        (by rw [set_append_dead_length nodes parent newParent dead]; omega) =
      if i = parent then newParent else nodes[i]'hi := by
  have hopt := (set_append_dead_opt nodes parent newParent dead hparent).1 i hi
  have hopt' : ((nodes ++ [dead]).set parent newParent)[i]? =
      some (if i = parent then newParent else nodes[i]'hi) := by
    rw [hopt]
    by_cases h : i = parent <;> simp [h]
  exact getElem_of_opt hopt'
    (by rw [set_append_dead_length nodes parent newParent dead]; omega)

private theorem set_append_dead_get_new (nodes : List domain.RegionNode) (parent : Nat)
    (newParent dead : domain.RegionNode) (hparent : parent < nodes.length) :
    ((nodes ++ [dead]).set parent newParent)[nodes.length]'
        (by rw [set_append_dead_length nodes parent newParent dead]; omega) = dead := by
  have hopt := (set_append_dead_opt nodes parent newParent dead hparent).2
  exact getElem_of_opt hopt
    (by rw [set_append_dead_length nodes parent newParent dead]; omega)

private theorem distinctLabels_append_single (edges : List domain.RegionEdge)
    (e : domain.RegionEdge) (d : DistinctLabels edges)
    (ne : ∀ x ∈ edges, x.label.bytes.val ≠ e.label.bytes.val) :
    DistinctLabels (edges ++ [e]) := by
  induction edges with
  | nil => simp [DistinctLabels]
  | cons x rest ih =>
    obtain ⟨hx, hr⟩ := d
    have hneRest : ∀ y ∈ rest, y.label.bytes.val ≠ e.label.bytes.val :=
      fun y hy => ne y (List.mem_cons_of_mem x hy)
    have ih' := ih hr hneRest
    refine ⟨?_, ih'⟩
    intro y hy
    rcases List.mem_append.mp hy with hyRest | hyE
    · exact hx y hyRest
    · rw [List.mem_singleton] at hyE
      subst y
      exact (ne x List.mem_cons_self).symm

private theorem uniqueParent_append_child (nodes : List domain.RegionNode) (parent : Nat)
    (rn newParent : domain.RegionNode) (edge : domain.RegionEdge)
    (dead : domain.RegionNode)
    (uniq : UniqueParent nodes)
    (hparent : parent < nodes.length)
    (hrn : nodes[parent]? = some rn)
    (hnewParent : newParent.children.val = rn.children.val ++ [edge])
    (hechild : edge.child.val = nodes.length)
    (hdead : dead.children.val = [])
    (hchildOld : ∀ idx (hi : idx < nodes.length),
      ∀ e ∈ (nodes[idx]'hi).children.val, e.child.val < nodes.length) :
    UniqueParent ((nodes ++ [dead]).set parent newParent) := by
  let newNodes := (nodes ++ [dead]).set parent newParent
  have hlen : newNodes.length = nodes.length + 1 :=
    set_append_dead_length nodes parent newParent dead
  have hoptOld : ∀ i (hi : i < nodes.length),
      newNodes[i]? = if i = parent then some newParent else nodes[i]? := by
    intro i hi
    dsimp [newNodes]
    exact (set_append_dead_opt nodes parent newParent dead hparent).1 i hi
  have hoptDead : newNodes[nodes.length]? = some dead := by
    dsimp [newNodes]
    exact (set_append_dead_opt nodes parent newParent dead hparent).2
  have hoptParent : newNodes[parent]? = some newParent := by
    have := hoptOld parent hparent
    simp at this
    exact this
  intro i hiPos hiLt
  have hiLt' : i < newNodes.length := hiLt
  by_cases hiOld : i < nodes.length
  · by_cases hip : i = parent
    · subst i
      obtain ⟨p, rn', e, hpLt, hpOpt, heMem, heChild, huniq⟩ := uniq parent hiPos hparent
      have hpOld : p < nodes.length := by omega
      have hpNewOpt : newNodes[p]? = some rn' := by
        have h := hoptOld p hpOld
        have hne : p ≠ parent := by omega
        simp [hne] at h
        rw [hpOpt] at h
        exact h
      refine ⟨p, rn', e, hpLt, hpNewOpt, heMem, heChild, ?_⟩
      intro p' rn'' e' hp'Opt he'Mem he'Child
      have hp'Lt : p' < newNodes.length := (List.getElem?_eq_some_iff.mp hp'Opt).1
      have hp'Lt' : p' < newNodes.length := hp'Lt
      by_cases hp'Old : p' < nodes.length
      · by_cases hp'Par : p' = parent
        · subst p'
          have hnode' : newNodes[parent]? = some newParent := hoptParent
          rw [hnode'] at hp'Opt
          have hrnEq' : rn'' = newParent := (Option.some.inj hp'Opt).symm
          subst rn''
          rw [hnewParent] at he'Mem
          rcases List.mem_append.mp he'Mem with he'Old | he'Edge
          · have hnodeOld : nodes[parent]? = some rn := hrn
            exact huniq parent rn e' hnodeOld he'Old he'Child
          · rw [List.mem_singleton] at he'Edge
            subst e'
            rw [hechild] at he'Child
            omega
        · have hp'Node : newNodes[p']? = nodes[p']? := by
            have h := hoptOld p' hp'Old
            simp [hp'Par] at h
            exact h
          rw [hp'Node] at hp'Opt
          exact huniq p' rn'' e' hp'Opt he'Mem he'Child
      · have hp'Eq : p' = nodes.length := by
          by_contra hne
          have : p' < nodes.length ∨ nodes.length < p' := by omega
          rcases this with hlt | hgt
          · exact hne (by omega)
          · omega
        subst p'
        rw [hoptDead] at hp'Opt
        have hdeadEq : rn'' = dead := (Option.some.inj hp'Opt).symm
        subst rn''
        rw [hdead] at he'Mem
        simp at he'Mem
    · obtain ⟨p, rn', e, hpLt, hpOpt, heMem, heChild, huniq⟩ := uniq i hiPos hiOld
      have hpOld : p < nodes.length := by omega
      by_cases hpp : p = parent
      · subst p
        have hnodeOld : nodes[parent]? = some rn := hrn
        rw [hnodeOld] at hpOpt
        have hrnEq : rn' = rn := (Option.some.inj hpOpt).symm
        subst rn'
        have heMemNew : e ∈ newParent.children.val := by
          rw [hnewParent]; exact List.mem_append_left _ heMem
        refine ⟨parent, newParent, e, hpLt, hoptParent, heMemNew, heChild, ?_⟩
        intro p' rn'' e' hp'Opt he'Mem he'Child
        have hp'Lt : p' < newNodes.length := (List.getElem?_eq_some_iff.mp hp'Opt).1
        have hp'Lt' : p' < newNodes.length := hp'Lt
        by_cases hp'Old : p' < nodes.length
        · by_cases hp'Par : p' = parent
          · subst p'
            have hnode' : newNodes[parent]? = some newParent := hoptParent
            rw [hnode'] at hp'Opt
            have hrnEq' : rn'' = newParent := (Option.some.inj hp'Opt).symm
            subst rn''
            rw [hnewParent] at he'Mem
            rcases List.mem_append.mp he'Mem with he'Old | he'Edge
            · have hnodeOld : nodes[parent]? = some rn := hrn
              exact huniq parent rn e' hnodeOld he'Old he'Child
            · rw [List.mem_singleton] at he'Edge
              subst e'
              rw [hechild] at he'Child
              omega
          · have hp'Node : newNodes[p']? = nodes[p']? := by
              have h := hoptOld p' hp'Old
              simp [hp'Par] at h
              exact h
            rw [hp'Node] at hp'Opt
            exact huniq p' rn'' e' hp'Opt he'Mem he'Child
        · have hp'Eq : p' = nodes.length := by
            by_contra hne
            have : p' < nodes.length ∨ nodes.length < p' := by omega
            rcases this with hlt | hgt
            · exact hne (by omega)
            · omega
          subst p'
          rw [hoptDead] at hp'Opt
          have hdeadEq : rn'' = dead := (Option.some.inj hp'Opt).symm
          subst rn''
          rw [hdead] at he'Mem
          simp at he'Mem
      · have hpNewOpt : newNodes[p]? = some rn' := by
          have h := hoptOld p hpOld
          simp [hpp] at h
          rw [hpOpt] at h
          exact h
        refine ⟨p, rn', e, hpLt, hpNewOpt, heMem, heChild, ?_⟩
        intro p' rn'' e' hp'Opt he'Mem he'Child
        have hp'Lt : p' < newNodes.length := (List.getElem?_eq_some_iff.mp hp'Opt).1
        have hp'Lt' : p' < newNodes.length := hp'Lt
        by_cases hp'Old : p' < nodes.length
        · by_cases hp'Par : p' = parent
          · subst p'
            have hnode' : newNodes[parent]? = some newParent := hoptParent
            rw [hnode'] at hp'Opt
            have hrnEq' : rn'' = newParent := (Option.some.inj hp'Opt).symm
            subst rn''
            rw [hnewParent] at he'Mem
            rcases List.mem_append.mp he'Mem with he'Old | he'Edge
            · have hnodeOld : nodes[parent]? = some rn := hrn
              exact huniq parent rn e' hnodeOld he'Old he'Child
            · rw [List.mem_singleton] at he'Edge
              subst e'
              rw [hechild] at he'Child
              omega
          · have hp'Node : newNodes[p']? = nodes[p']? := by
              have h := hoptOld p' hp'Old
              simp [hp'Par] at h
              exact h
            rw [hp'Node] at hp'Opt
            exact huniq p' rn'' e' hp'Opt he'Mem he'Child
        · have hp'Eq : p' = nodes.length := by
            by_contra hne
            have : p' < nodes.length ∨ nodes.length < p' := by omega
            rcases this with hlt | hgt
            · exact hne (by omega)
            · omega
          subst p'
          rw [hoptDead] at hp'Opt
          have hdeadEq : rn'' = dead := (Option.some.inj hp'Opt).symm
          subst rn''
          rw [hdead] at he'Mem
          simp at he'Mem
  · have hiEq : i = nodes.length := by omega
    subst i
    refine ⟨parent, newParent, edge, hparent, hoptParent, ?_, hechild, ?_⟩
    · rw [hnewParent]; exact List.mem_append_right _ List.mem_cons_self
    · intro p' rn'' e' hp'Opt he'Mem he'Child
      have hp'Lt : p' < newNodes.length := (List.getElem?_eq_some_iff.mp hp'Opt).1
      have hp'Lt' : p' < newNodes.length := hp'Lt
      by_cases hp'Old : p' < nodes.length
      · by_cases hp'Par : p' = parent
        · subst p'
          have hnode' : newNodes[parent]? = some newParent := hoptParent
          rw [hnode'] at hp'Opt
          have hrnEq' : rn'' = newParent := (Option.some.inj hp'Opt).symm
          subst rn''
          rw [hnewParent] at he'Mem
          rcases List.mem_append.mp he'Mem with he'Old | he'Edge
          · have hnodeOld : nodes[parent]? = some rn := hrn
            have hgetOld : nodes[parent]'hp'Old = rn := getElem_of_opt hnodeOld hp'Old
            have heOldMem : e' ∈ (nodes[parent]'hp'Old).children.val := by
              rw [hgetOld]; exact he'Old
            have hlt := hchildOld parent hp'Old e' heOldMem
            omega
          · rw [List.mem_singleton] at he'Edge
            subst e'
            exact ⟨rfl, rfl⟩
        · have hp'Node : newNodes[p']? = nodes[p']? := by
            have h := hoptOld p' hp'Old
            simp [hp'Par] at h
            exact h
          rw [hp'Node] at hp'Opt
          have hgetOld : nodes[p']'hp'Old = rn'' := getElem_of_opt hp'Opt hp'Old
          have heOldMem : e' ∈ (nodes[p']'hp'Old).children.val := by
            rw [hgetOld]; exact he'Mem
          have hlt := hchildOld p' hp'Old e' heOldMem
          omega
      · have hp'Eq : p' = nodes.length := by
          by_contra hne
          have : p' < nodes.length ∨ nodes.length < p' := by omega
          rcases this with hlt | hgt
          · exact hne (by omega)
          · omega
        subst p'
        rw [hoptDead] at hp'Opt
        have hdeadEq : rn'' = dead := (Option.some.inj hp'Opt).symm
        subst rn''
        rw [hdead] at he'Mem
        simp at he'Mem

private theorem ensure_child_loop_runs (nodes : Vec domain.RegionNode)
    (parent : Std.Usize) (label : Str) (rn : domain.RegionNode)
    (ids : Nat)
    (wf : NodesWF nodes.val ids)
    (uniq : UniqueParent nodes.val)
    (hparent : parent.val < nodes.val.length)
    (hnode : nodes.val[parent.val]? = some rn)
    (hlabel : OpenID label.bytes.val)
    (hidsBound : ids < UScalarTy.Usize.size)
    (hparentDepth : rn.depth.val < ids)
    (hroomNodes : nodes.val.length + 1 < UScalarTy.Usize.size)
    (hroomChildren : rn.children.val.length + 1 < UScalarTy.Usize.size) :
    ∀ (d : Nat) (child : Std.Usize),
      rn.children.val.length - child.val = d →
      (hle : child.val ≤ rn.children.val.length) →
      (∀ j (hj : j < child.val),
        (rn.children.val[j]'(by omega)).label ≠ label) →
      ∃ resChild nodes',
        domain.ensure_child_loop nodes parent label child = Result.ok (resChild, nodes') ∧
        EnsureGood nodes ids parent label resChild nodes' := by
  intro d
  induction d with
  | zero =>
    intro child hd hle hnone
    have heq : child.val = rn.children.val.length := by omega
    have notlt : ¬ child < alloc.vec.Vec.len rn.children := by
      change ¬ child.val < (alloc.vec.Vec.len rn.children).val
      rw [alloc.vec.Vec.len_val]
      omega
    have indexParent : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice domain.RegionNode) nodes parent =
        Result.ok rn := by
      have h := vec_index_of_lt nodes parent hparent
      have hget : nodes.val[parent.val]'hparent = rn := getElem_of_opt hnode hparent
      rw [hget] at h
      exact h
    let next : Std.Usize := ⟨nodes.val.length, nodes.bound⟩
    have nextVal : next.val = nodes.val.length := rfl
    have lenNodes : alloc.vec.Vec.len nodes = next := by
      apply UScalar.val_inj
      rw [alloc.vec.Vec.len_val]
    have depthRoom : rn.depth.val + 1 < UScalarTy.Usize.size := by omega
    let nextDepth : Std.Usize := ⟨rn.depth.val + 1, depthRoom⟩
    have nextDepthVal : nextDepth.val = rn.depth.val + 1 := rfl
    have addDepth : rn.depth + (⟨1, by decide⟩ : Std.Usize) = Result.ok nextDepth :=
      UScalar.add_eq_ok_iff.mpr rfl
    let newNode : domain.RegionNode :=
      { depth := nextDepth, children := alloc.vec.Vec.new domain.RegionEdge, terminal := false }
    let nodes1 : Vec domain.RegionNode := ⟨nodes.val ++ [newNode], by simp; omega⟩
    have pushNodes : alloc.vec.Vec.push nodes
        { depth := nextDepth, children := alloc.vec.Vec.new domain.RegionEdge, terminal := false } =
        Result.ok nodes1 := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    have parentLt1 : parent.val < nodes1.val.length := by
      dsimp [nodes1]; simp; omega
    have indexMut : alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice domain.RegionNode) nodes1 parent =
        Result.ok (rn, nodes1.set parent) := by
      rw [alloc.vec.Vec.index_mut_usize_eq]
      change Slice.index_mut_usize nodes1 parent = Result.ok (rn, nodes1.set parent)
      have h := slice_index_mut_of_lt nodes1 parent parentLt1
      rw [h]
      have get : nodes1.val[parent.val]'parentLt1 = rn := by
        dsimp [nodes1]
        rw [List.getElem_append_left hparent]
        exact getElem_of_opt hnode hparent
      rw [get]
    have cloneLabel : alloc.string.String.clone label = Result.ok label := rfl
    let lenVal : Std.Usize := Slice.len label.bytes
    have lenLabel : alloc.string.String.len label = Result.ok lenVal := rfl
    have lenValVal : lenVal.val = label.bytes.val.length := Slice.len_val label.bytes
    let edge : domain.RegionEdge :=
      { label := label, length := lenVal, child := next }
    let v : Vec domain.RegionEdge := ⟨rn.children.val ++ [edge], by simp; omega⟩
    have pushEdge : alloc.vec.Vec.push rn.children
        { label := label, length := lenVal, child := next } = Result.ok v :=
      alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    let newParent : domain.RegionNode := { rn with children := v }
    let nodes2 : Vec domain.RegionNode := nodes1.set parent newParent
    have nodes2Val : nodes2.val = (nodes.val ++ [newNode]).set parent.val newParent := by
      dsimp [nodes2, nodes1]
      rw [Slice.set_val]
    have body : domain.ensure_child_loop.body nodes parent label child =
        Result.ok (ControlFlow.done (next, nodes2)) := by
      unfold domain.ensure_child_loop.body
      dsimp only
      simp only [indexParent, bind_ok, notlt, ite_false,
        lenNodes, addDepth, pushNodes, indexMut, cloneLabel, lenLabel, pushEdge]
      rfl
    have loopEq : domain.ensure_child_loop nodes parent label child =
        Result.ok (next, nodes2) := by
      unfold domain.ensure_child_loop
      change iterate (fun c => domain.ensure_child_loop.body nodes parent label c)
          (UScalarTy.Usize.size - child.val) child = _
      have hpos : 0 < UScalarTy.Usize.size - child.val := by
        have := rn.children.bound; omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hn]
      simp only [iterate, body]
    have hnewParentChildren : newParent.children.val = rn.children.val ++ [edge] := rfl
    have hnewParentTerm : newParent.terminal = rn.terminal := rfl
    have hnewParentDepth : newParent.depth = rn.depth := rfl
    have hnewNodeTerm : newNode.terminal = false := rfl
    have hnewNodeChildren : newNode.children.val = [] := rfl
    have hchildOld : ∀ idx (hi : idx < nodes.val.length),
        ∀ e ∈ (nodes.val[idx]'hi).children.val, e.child.val < nodes.val.length := by
      intro idx hi e he
      exact (wf.2.2 idx hi).2.2 e he |>.1
    have hpres := prefixCovered_append_dead nodes.val parent.val rn newParent edge newNode
      hparent hnode hnewParentTerm hnewParentDepth hnewParentChildren rfl
      hnewNodeTerm hnewNodeChildren hchildOld
    have hpres' : ∀ idx (hi : idx < nodes.val.length), ∀ labels,
        PrefixCovered nodes2.val idx labels ↔ PrefixCovered nodes.val idx labels := by
      intro idx hi labels
      rw [nodes2Val]
      exact hpres idx hi labels
    have hnodes2Len : nodes2.val.length = nodes.val.length + 1 := by
      rw [nodes2Val]
      exact set_append_dead_length nodes.val parent.val newParent newNode
    have hgetOld : ∀ i (hi : i < nodes.val.length),
        nodes2.val[i]'(by rw [hnodes2Len]; omega) =
          if i = parent.val then newParent else nodes.val[i]'hi := by
      intro i hi
      have hopt : nodes2.val[i]? =
          some (if i = parent.val then newParent else nodes.val[i]'hi) := by
        rw [nodes2Val]
        have h := (set_append_dead_opt nodes.val parent.val newParent newNode hparent).1 i hi
        rw [h]
        by_cases h : i = parent.val <;> simp [h]
      exact getElem_of_opt hopt (by rw [hnodes2Len]; omega)
    have hgetNew : nodes2.val[nodes.val.length]'(by rw [hnodes2Len]; omega) = newNode := by
      have hopt : nodes2.val[nodes.val.length]? = some newNode := by
        rw [nodes2Val]
        exact (set_append_dead_opt nodes.val parent.val newParent newNode hparent).2
      exact getElem_of_opt hopt (by rw [hnodes2Len]; omega)
    have hnewDead : ∀ labels, ¬ PrefixCovered nodes2.val nodes.val.length labels := by
      intro labels
      have hopt : nodes2.val[nodes.val.length]? = some newNode := by
        rw [nodes2Val]
        exact (set_append_dead_opt nodes.val parent.val newParent newNode hparent).2
      exact prefixCovered_false_of_dead hopt hnewNodeTerm hnewNodeChildren labels
    have hnodes2WF : NodesWF nodes2.val ids := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hnodes2Len]; omega
      · obtain ⟨root, hrootOpt, hrootDepth⟩ := wf.2.1
        have hrootLt : 0 < nodes.val.length := wf.1
        have hrootGet : nodes.val[0]'hrootLt = root := getElem_of_opt hrootOpt hrootLt
        have h0Lt : 0 < nodes2.val.length := by rw [hnodes2Len]; omega
        have h0Get : nodes2.val[0]'h0Lt = if 0 = parent.val then newParent else root := by
          rw [hgetOld 0 hrootLt]
          by_cases hp0 : 0 = parent.val
          · simp [hp0]
          · simp [hp0, hrootGet]
        have h0Depth : (nodes2.val[0]'h0Lt).depth.val = 0 := by
          rw [h0Get]
          by_cases hp0 : 0 = parent.val
          · rw [ite_eq_left hp0]
            have hparent0 : parent.val = 0 := hp0.symm
            have hrnEq : rn = root := by
              have h1 : nodes.val[parent.val]? = some rn := hnode
              rw [hparent0] at h1
              rw [hrootOpt] at h1
              exact (Option.some.inj h1).symm
            change rn.depth.val = 0
            rw [hrnEq]; exact hrootDepth
          · rw [ite_eq_right hp0]
            exact hrootDepth
        refine ⟨nodes2.val[0]'h0Lt, ?_, h0Depth⟩
        rw [List.getElem?_eq_getElem h0Lt]
      · intro i hi
        by_cases hiOld : i < nodes.val.length
        · by_cases hip : i = parent.val
          · subst i
            have hgetI : nodes2.val[parent.val]'(by omega) = newParent := by
              rw [hgetOld parent.val hparent]; simp
            have hrnGet : nodes.val[parent.val]'hparent = rn := getElem_of_opt hnode hparent
            have wfP := wf.2.2 parent.val hparent
            rw [hrnGet] at wfP
            refine ⟨?_, ?_, ?_⟩
            · rw [hgetI]; exact wfP.1
            · rw [hgetI]
              dsimp [newParent, v]
              apply distinctLabels_append_single
              · exact wfP.2.1
              · intro x hx
                obtain ⟨j, hj, hget⟩ := mem_iff_exists_getElem?.mp hx
                have hxEq : rn.children.val[j]'hj = x := getElem_of_opt hget hj
                have hne := hnone j (by omega)
                rw [hxEq] at hne
                intro hbytes
                have hstr : x.label = label := by
                  have : x.label.bytes.val = label.bytes.val := by
                    simpa [edge] using hbytes
                  exact NameParse.str_ext this
                exact hne hstr
            · intro e he
              rw [hgetI] at he ⊢
              change e ∈ (rn.children.val ++ [edge]) at he
              rcases List.mem_append.mp he with heOld | heEdge
              · have wfE := wfP.2.2 e heOld
                obtain ⟨childNode, hchildOpt, hchildDepth⟩ := wfE.2.2.1
                refine ⟨?_, ?_, ?_, wfE.2.2.2⟩
                · rw [hnodes2Len]; omega
                · exact wfE.2.1
                · refine ⟨nodes2.val[e.child.val]'(by rw [hnodes2Len]; omega), ?_, ?_⟩
                  · rw [List.getElem?_eq_getElem (by rw [hnodes2Len]; omega)]
                  · have hchildNe : e.child.val ≠ parent.val := by
                      have := wfE.2.1; omega
                    have hchildLtOld : e.child.val < nodes.val.length := wfE.1
                    have hgetChild : nodes2.val[e.child.val]'(by rw [hnodes2Len]; omega) =
                        nodes.val[e.child.val]'hchildLtOld := by
                      rw [hgetOld e.child.val hchildLtOld]; simp [hchildNe]
                    rw [hgetChild]
                    have hchildGet : nodes.val[e.child.val]'hchildLtOld = childNode :=
                      getElem_of_opt hchildOpt hchildLtOld
                    rw [hchildGet, hchildDepth]
              · rw [List.mem_singleton] at heEdge
                subst e
                refine ⟨?_, ?_, ?_, ?_⟩
                · change next.val < nodes2.val.length
                  rw [nextVal, hnodes2Len]; omega
                · change parent.val < next.val
                  rw [nextVal]; exact hparent
                · refine ⟨newNode, ?_, ?_⟩
                  · change nodes2.val[next.val]? = some newNode
                    rw [List.getElem?_eq_getElem (by rw [nextVal, hnodes2Len]; omega)]
                    have hnextLt : next.val < nodes2.val.length := by
                      rw [nextVal, hnodes2Len]; omega
                    have hgetNext : nodes2.val[next.val]'hnextLt = newNode := by
                      simpa [nextVal] using hgetNew
                    rw [hgetNext]
                  · dsimp [newNode, nextDepth, newParent]
                · refine ⟨?_, hlabel⟩
                  exact lenValVal
          · have hgetI : nodes2.val[i]'(by rw [hnodes2Len]; omega) =
                nodes.val[i]'hiOld := by
              rw [hgetOld i hiOld]; simp [hip]
            have wfI := wf.2.2 i hiOld
            refine ⟨?_, ?_, ?_⟩
            · rw [hgetI]; exact wfI.1
            · rw [hgetI]; exact wfI.2.1
            · intro e he
              rw [hgetI] at he
              have wfE := wfI.2.2 e he
              obtain ⟨childNode, hchildOpt, hchildDepth⟩ := wfE.2.2.1
              refine ⟨?_, ?_, ?_, wfE.2.2.2⟩
              · rw [hnodes2Len]; omega
              · exact wfE.2.1
              · refine ⟨nodes2.val[e.child.val]'(by rw [hnodes2Len]; omega), ?_, ?_⟩
                · rw [List.getElem?_eq_getElem (by rw [hnodes2Len]; omega)]
                · by_cases hchildPar : e.child.val = parent.val
                  · have hgetChild : nodes2.val[e.child.val]'(by rw [hnodes2Len]; omega) =
                        newParent := by
                      have hopt : nodes2.val[e.child.val]? = some newParent := by
                        rw [hchildPar]
                        rw [nodes2Val]
                        have h := (set_append_dead_opt nodes.val parent.val newParent newNode hparent).1
                          parent.val hparent
                        simpa using h
                      exact getElem_of_opt hopt (by rw [hnodes2Len]; omega)
                    have hchildGetOld : nodes.val[e.child.val]'wfE.1 = childNode :=
                      getElem_of_opt hchildOpt wfE.1
                    have hchildDepth' : childNode.depth.val = (nodes.val[i]'hiOld).depth.val + 1 :=
                      hchildDepth
                    have hrnGet : nodes.val[parent.val]'hparent = rn :=
                      getElem_of_opt hnode hparent
                    have hchildEq : childNode = rn := by
                      have hgetNode : nodes.val[e.child.val]? = some childNode := hchildOpt
                      rw [hchildPar] at hgetNode
                      have h := hgetNode.symm.trans hnode
                      exact Option.some.inj h
                    rw [hgetI, hgetChild]
                    change rn.depth.val = (nodes.val[i]'hiOld).depth.val + 1
                    rw [← hchildEq]
                    exact hchildDepth'
                  · have hgetChild : nodes2.val[e.child.val]'(by rw [hnodes2Len]; omega) =
                        nodes.val[e.child.val]'wfE.1 := by
                      rw [hgetOld e.child.val wfE.1]; simp [hchildPar]
                    rw [hgetChild]
                    have hchildGetOld : nodes.val[e.child.val]'wfE.1 = childNode :=
                      getElem_of_opt hchildOpt wfE.1
                    rw [hchildGetOld, hgetI]
                    exact hchildDepth
        · have hiEq : i = nodes.val.length := by omega
          subst i
          have hgetI : nodes2.val[nodes.val.length]'(by rw [hnodes2Len]; omega) = newNode :=
            hgetNew
          refine ⟨?_, ?_, ?_⟩
          · rw [hgetI]; dsimp [newNode, nextDepth]; omega
          · rw [hgetI]; dsimp [newNode]; exact trivial
          · intro e he
            rw [hgetI] at he
            dsimp [newNode] at he
            simp at he
    have huniq2 : UniqueParent nodes2.val := by
      rw [nodes2Val]
      exact uniqueParent_append_child nodes.val parent.val rn newParent edge newNode
        uniq hparent hnode hnewParentChildren rfl hnewNodeChildren hchildOld
    have hreach2 : ∀ idx target (_hi : idx < nodes.val.length) (_ht : target < nodes.val.length) labels,
        ReachesNode nodes2.val idx target labels ↔ ReachesNode nodes.val idx target labels := by
      intro idx target hi ht labels
      rw [nodes2Val]
      exact reachesNode_append_dead parent.val rn newParent edge newNode
        hparent hnode hnewParentTerm hnewParentChildren rfl hnewNodeTerm hnewNodeChildren hchildOld hi ht
    have hterm2 : ∀ r0 r1, nodes.val[parent.val]? = some r0 → nodes2.val[parent.val]? = some r1 →
        r1.terminal = r0.terminal := by
      intro r0 r1 h0 h1
      rw [nodes2Val] at h1
      have hopt := (set_append_dead_opt nodes.val parent.val newParent newNode hparent).1
        parent.val hparent
      simp only [ite_true] at hopt
      rw [hopt] at h1
      have := Option.some.inj h1; subst r1
      have := Option.some.inj (h0.symm.trans hnode); subst r0
      exact hnewParentTerm
    have hchBound2 : ∀ j (hj : j < nodes2.val.length),
        (nodes2.val[j]'hj).children.val.length ≤
          if h : j < nodes.val.length then
            (nodes.val[j]'h).children.val.length + (if j = parent.val then 1 else 0)
          else 0 := by
      intro j hj
      by_cases hjOld : j < nodes.val.length
      · rw [dite_eq_left hjOld, hgetOld j hjOld]
        by_cases hjp : j = parent.val
        · subst hjp; simp [newParent, v, getElem_of_opt hnode hparent]
        · simp [hjp]
      · have hjEq : j = nodes.val.length := by rw [hnodes2Len] at hj; omega
        subst hjEq
        rw [dite_eq_right (Nat.lt_irrefl _), hgetNew]
        simp [newNode]
    refine ⟨next, nodes2, loopEq, ?_⟩
    refine ⟨?_, hnodes2WF, huniq2, hpres', hreach2, hterm2, hchBound2, ?_, ?_⟩
    · refine ⟨newParent, ?_, edge, ?_, ?_, rfl⟩
      · rw [nodes2Val]
        have hopt := (set_append_dead_opt nodes.val parent.val newParent newNode hparent).1
          parent.val hparent
        simpa using hopt
      · rw [hnewParentChildren]
        exact List.mem_append_right _ List.mem_cons_self
      · rfl
    · rw [nextVal, hnodes2Len]; omega
    · rw [hnodes2Len]
  | succ k ih =>
    intro child hd hle hnone
    have hchildLt : child.val < rn.children.val.length := by omega
    have test : child < alloc.vec.Vec.len rn.children := by
      change child.val < (alloc.vec.Vec.len rn.children).val
      rw [alloc.vec.Vec.len_val]
      exact hchildLt
    have indexParent : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice domain.RegionNode) nodes parent =
        Result.ok rn := by
      have h := vec_index_of_lt nodes parent hparent
      have hget : nodes.val[parent.val]'hparent = rn := getElem_of_opt hnode hparent
      rw [hget] at h
      exact h
    let existing := rn.children.val[child.val]'hchildLt
    have indexChild : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice domain.RegionEdge) rn.children child =
        Result.ok existing :=
      vec_index_of_lt rn.children child hchildLt
    have existingMem : existing ∈ rn.children.val := List.getElem_mem hchildLt
    have hrnGet : nodes.val[parent.val]'hparent = rn := getElem_of_opt hnode hparent
    have existingMem' : existing ∈ (nodes.val[parent.val]'hparent).children.val := by
      rw [hrnGet]; exact existingMem
    have wfE := (wf.2.2 parent.val hparent).2.2 existing existingMem'
    by_cases same : existing.label = label
    · have eqTrue : alloc.string.String.eq existing.label label = Result.ok true := by
        rw [textEquality]
        simp [same]
      have body : domain.ensure_child_loop.body nodes parent label child =
          Result.ok (ControlFlow.done (existing.child, nodes)) := by
        unfold domain.ensure_child_loop.body
        dsimp only
        simp only [indexParent, bind_ok, test, ite_true,
          indexChild, eqTrue, ite_true]
      have loopEq : domain.ensure_child_loop nodes parent label child =
          Result.ok (existing.child, nodes) := by
        unfold domain.ensure_child_loop
        change iterate (fun c => domain.ensure_child_loop.body nodes parent label c)
            (UScalarTy.Usize.size - child.val) child = _
        have hpos : 0 < UScalarTy.Usize.size - child.val := by
          have := rn.children.bound; omega
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hn]
        simp only [iterate, body]
      refine ⟨existing.child, nodes, loopEq, ?_⟩
      refine ⟨?_, wf, uniq, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨rn, hnode, existing, existingMem, same, rfl⟩
      · intro idx hi labels; exact Iff.rfl
      · intro idx target hi ht labels; exact Iff.rfl
      · intro r0 r1 h0 h1; rw [Option.some.inj (h1.symm.trans h0)]
      · intro j hj; rw [dite_eq_left hj]; split <;> omega
      · exact wfE.1
      · exact Nat.le_succ _
    · have eqFalse : alloc.string.String.eq existing.label label = Result.ok false := by
        rw [textEquality]
        simp [same]
      have childRoom : child.val + 1 < UScalarTy.Usize.size := by
        have := rn.children.bound; omega
      let child1 : Std.Usize := ⟨child.val + 1, childRoom⟩
      have child1Val : child1.val = child.val + 1 := rfl
      have inc : child + (⟨1, by decide⟩ : Std.Usize) = Result.ok child1 :=
        UScalar.add_eq_ok_iff.mpr rfl
      have body : domain.ensure_child_loop.body nodes parent label child =
          Result.ok (ControlFlow.cont child1) := by
        unfold domain.ensure_child_loop.body
        dsimp only
        simp only [indexParent, bind_ok, test, ite_true,
          indexChild, eqFalse, Bool.false_eq_true, ite_false, inc]
      have loopEq : domain.ensure_child_loop nodes parent label child =
          domain.ensure_child_loop nodes parent label child1 := by
        unfold domain.ensure_child_loop
        change iterate (fun c => domain.ensure_child_loop.body nodes parent label c)
            (UScalarTy.Usize.size - child.val) child = _
        have hpos : 0 < UScalarTy.Usize.size - child.val := by
          have := rn.children.bound; omega
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hn]
        simp only [iterate, body]
        have hn' : n = UScalarTy.Usize.size - child1.val := by
          dsimp [child1]; omega
        rw [hn']
        rfl
      have hd1 : rn.children.val.length - child1.val = k := by omega
      have hle1 : child1.val ≤ rn.children.val.length := by omega
      have hnone1 : ∀ j (hj : j < child1.val),
          (rn.children.val[j]'(by omega)).label ≠ label := by
        intro j hj
        by_cases hjc : j < child.val
        · exact hnone j hjc
        · have hjeq : j = child.val := by omega
          subst j
          have hget : rn.children.val[child.val]'hchildLt = existing := rfl
          rw [hget]
          exact same
      obtain ⟨resChild, nodes', hrun, hgood⟩ := ih child1 hd1 hle1 hnone1
      exact ⟨resChild, nodes', loopEq.trans hrun, hgood⟩

private theorem ensure_child_spec (nodes : Vec domain.RegionNode)
    (parent : Std.Usize) (label : Str) (ids : Nat)
    (wf : NodesWF nodes.val ids)
    (uniq : UniqueParent nodes.val)
    (hparent : parent.val < nodes.val.length)
    (hlabel : OpenID label.bytes.val)
    (hidsBound : ids < UScalarTy.Usize.size)
    (hparentDepth : (nodes.val[parent.val]'hparent).depth.val < ids)
    (hroomNodes : nodes.val.length + 1 < UScalarTy.Usize.size)
    (hroomChildren : (nodes.val[parent.val]'hparent).children.val.length + 1 < UScalarTy.Usize.size) :
    ∃ resChild nodes',
      domain.ensure_child nodes parent label = Result.ok (resChild, nodes') ∧
      EnsureGood nodes ids parent label resChild nodes' := by
  let rn := nodes.val[parent.val]'hparent
  have hnode : nodes.val[parent.val]? = some rn := List.getElem?_eq_getElem hparent
  exact ensure_child_loop_runs nodes parent label rn ids wf uniq hparent hnode hlabel
    hidsBound hparentDepth hroomNodes hroomChildren rn.children.val.length ⟨0, by decide⟩
    (by simp) (by simp) (fun j hj => by simp at hj)

/-! ## Hole prefix insertion and exact trie semantics -/

private def holeIDsAux (atoms : List domain.Atom) (segs : List Str) :
    Nat → Nat → List (List Std.U8)
  | 0, _ => []
  | k + 1, i =>
      match atoms[i]?, segs[i]? with
      | some (.Id _), some seg => seg.bytes.val :: holeIDsAux atoms segs k (i + 1)
      | _, _ => holeIDsAux atoms segs k (i + 1)

private theorem holeIDsAux_length_eq (atoms : List domain.Atom) (segs : List Str) :
    ∀ k i, i + k ≤ atoms.length → i + k ≤ segs.length →
      (holeIDsAux atoms segs k i).length = idCountRange atoms i (i + k) := by
  intro k
  induction k with
  | zero =>
    intro i _ _
    simp [holeIDsAux, idCountRange_zero]
  | succ k ih =>
    intro i hleA hle
    have hstep := ih (i + 1) (by omega) (by omega)
    have hrange : idCountRange atoms i (i + (k + 1)) =
        (match atoms[i]? with | some (.Id _) => 1 | _ => 0) +
          idCountRange atoms (i + 1) (i + (k + 1)) := by
      by_cases hi : i < atoms.length
      · have hs := idCountRange_step (atoms := atoms) (i := i) (stop := i + (k + 1)) (by omega) (by omega)
        rw [hs, List.getElem?_eq_getElem hi]
        cases atoms[i]'hi <;> simp [isIdAtom]
      · have hnone : atoms[i]? = none := List.getElem?_eq_none (by omega)
        have hdrop : atoms.drop i = [] := List.drop_eq_nil_of_le (by omega)
        have hdrop1 : atoms.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp [idCountRange, hdrop, hdrop1, countIDs, hnone]
    have hseg : ∃ seg, segs[i]? = some seg :=
      ⟨segs[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨seg, hsegEq⟩ := hseg
    have heq : i + (k + 1) = i + 1 + k := by omega
    rw [holeIDsAux, hrange, heq, ← hstep, hsegEq]
    cases h : atoms[i]? with
    | none => simp
    | some a => cases a <;> simp [Nat.add_comm]

private theorem reachesNode_lt_of_wf {nodes : List domain.RegionNode} {ids : Nat}
    (wf : NodesWF nodes ids) :
    ∀ {labels idx target}, ReachesNode nodes idx target labels → idx ≤ target := by
  intro labels
  induction labels with
  | nil =>
    intro idx target h
    exact Nat.le_of_eq h
  | cons bs rest ih =>
    intro idx target h
    obtain ⟨rn, hrn, _, e, he, _, htail⟩ := h
    have hi : idx < nodes.length := (List.getElem?_eq_some_iff.mp hrn).1
    have hget : nodes[idx]'hi = rn := getElem_of_opt hrn hi
    have he' : e ∈ (nodes[idx]'hi).children.val := by rw [hget]; exact he
    have hlt : idx < e.child.val := (wf.2.2 idx hi).2.2 e he' |>.2.1
    exact Nat.le_trans (Nat.le_of_lt hlt) (ih htail)

private theorem reachesNode_snoc {nodes : List domain.RegionNode} :
    ∀ {labels idx mid target bs},
      ReachesNode nodes idx mid labels →
      ReachesNode nodes mid target [bs] →
      ReachesNode nodes idx target (labels ++ [bs]) := by
  intro labels
  induction labels with
  | nil =>
    intro idx mid target bs h1 h2
    simp only [ReachesNode] at h1
    subst h1
    simpa using h2
  | cons a rest ih =>
    intro idx mid target bs h1 h2
    obtain ⟨rn, hrn, ht, e, he, hlab, htail⟩ := h1
    exact ⟨rn, hrn, ht, e, he, hlab, ih htail h2⟩

private theorem reachesNode_unsnoc {nodes : List domain.RegionNode} :
    ∀ {labels idx target bs},
      ReachesNode nodes idx target (labels ++ [bs]) →
      ∃ mid rn e, ReachesNode nodes idx mid labels ∧
        nodes[mid]? = some rn ∧ rn.terminal = false ∧
        e ∈ rn.children.val ∧ e.label.bytes.val = bs ∧ e.child.val = target := by
  intro labels
  induction labels with
  | nil =>
    intro idx target bs h
    obtain ⟨rn, hrn, ht, e, he, hlab, htail⟩ := h
    exact ⟨idx, rn, e, rfl, hrn, ht, he, hlab, htail⟩
  | cons a rest ih =>
    intro idx target bs h
    obtain ⟨rn, hrn, ht, e, he, hlab, htail⟩ := h
    obtain ⟨mid, mrn, me, hpre, hmrn, hmt, hme, hmlab, hmc⟩ := ih htail
    exact ⟨mid, mrn, me, ⟨rn, hrn, ht, e, he, hlab, hpre⟩, hmrn, hmt, hme, hmlab, hmc⟩

private theorem reachesNode_unique_from_root {nodes : List domain.RegionNode} {ids : Nat}
    (wf : NodesWF nodes ids) (uniq : UniqueParent nodes) :
    ∀ target l1 l2,
      ReachesNode nodes 0 target l1 →
      ReachesNode nodes 0 target l2 →
      l1 = l2 := by
  intro target
  induction target using Nat.strong_induction_on with
  | ind target ih =>
    intro l1 l2 h1 h2
    cases target with
    | zero =>
      cases l1 with
      | nil =>
        cases l2 with
        | nil => rfl
        | cons bs rest =>
          obtain ⟨rn, hrn, _, e, he, _, htail⟩ := h2
          have h0 : 0 < nodes.length := wf.1
          have hget : nodes[0]'h0 = rn := getElem_of_opt hrn h0
          have he' : e ∈ (nodes[0]'h0).children.val := by rw [hget]; exact he
          have hpos : 0 < e.child.val := (wf.2.2 0 h0).2.2 e he' |>.2.1
          have hle := reachesNode_lt_of_wf wf htail
          omega
      | cons bs rest =>
        obtain ⟨rn, hrn, _, e, he, _, htail⟩ := h1
        have h0 : 0 < nodes.length := wf.1
        have hget : nodes[0]'h0 = rn := getElem_of_opt hrn h0
        have he' : e ∈ (nodes[0]'h0).children.val := by rw [hget]; exact he
        have hpos : 0 < e.child.val := (wf.2.2 0 h0).2.2 e he' |>.2.1
        have hle := reachesNode_lt_of_wf wf htail
        omega
    | succ t =>
      have hl1ne : l1 ≠ [] := by intro h; subst h; simp [ReachesNode] at h1
      have hl2ne : l2 ≠ [] := by intro h; subst h; simp [ReachesNode] at h2
      obtain ⟨p1, b1, rfl⟩ : ∃ p b, l1 = p ++ [b] :=
        ⟨l1.dropLast, l1.getLast hl1ne, (List.dropLast_append_getLast hl1ne).symm⟩
      obtain ⟨p2, b2, rfl⟩ : ∃ p b, l2 = p ++ [b] :=
        ⟨l2.dropLast, l2.getLast hl2ne, (List.dropLast_append_getLast hl2ne).symm⟩
      obtain ⟨m1, rn1, e1, hp1, hrn1, _, he1, hb1, hc1⟩ := reachesNode_unsnoc h1
      obtain ⟨m2, rn2, e2, hp2, hrn2, _, he2, hb2, hc2⟩ := reachesNode_unsnoc h2
      have hts : t + 1 < nodes.length := by
        have hm1 : m1 < nodes.length := (List.getElem?_eq_some_iff.mp hrn1).1
        have hget : nodes[m1]'hm1 = rn1 := getElem_of_opt hrn1 hm1
        have he' : e1 ∈ (nodes[m1]'hm1).children.val := by rw [hget]; exact he1
        have := (wf.2.2 m1 hm1).2.2 e1 he' |>.1
        omega
      obtain ⟨p, prn, pe, hplt, _, _, _, huniq⟩ := uniq (t + 1) (Nat.succ_pos t) hts
      have eq1 := huniq m1 rn1 e1 hrn1 he1 hc1
      have eq2 := huniq m2 rn2 e2 hrn2 he2 hc2
      have hmEq : m1 = m2 := eq1.1.trans eq2.1.symm
      have heEq : e1 = e2 := eq1.2.trans eq2.2.symm
      have hbEq : b1 = b2 := by rw [← hb1, ← hb2, heEq]
      have hpEq : p1 = p2 := ih m1 (by omega) p1 p2 hp1 (by rw [hmEq]; exact hp2)
      rw [hpEq, hbEq]

private theorem reachesNode_depth {nodes : List domain.RegionNode} {ids : Nat}
    (wf : NodesWF nodes ids) :
    ∀ {labels idx target rn rnt},
      nodes[idx]? = some rn →
      nodes[target]? = some rnt →
      ReachesNode nodes idx target labels →
      rnt.depth.val = rn.depth.val + labels.length := by
  intro labels
  induction labels with
  | nil =>
    intro idx target rn rnt hidx ht hreach
    simp only [ReachesNode] at hreach
    subst hreach
    have heq : rn = rnt := Option.some.inj (hidx.symm.trans ht)
    rw [heq]; simp
  | cons bs rest ih =>
    intro idx target rn rnt hidx ht hreach
    obtain ⟨rn', hrn', _, e, he, _, htail⟩ := hreach
    have hrnEq : rn = rn' := Option.some.inj (hidx.symm.trans hrn')
    have hi : idx < nodes.length := (List.getElem?_eq_some_iff.mp hidx).1
    have hget : nodes[idx]'hi = rn' := getElem_of_opt hrn' hi
    have he' : e ∈ (nodes[idx]'hi).children.val := by rw [hget]; exact he
    rw [hrnEq]
    obtain ⟨child, hchildOpt, hchildDepth⟩ := (wf.2.2 idx hi).2.2 e he' |>.2.2.1
    rw [hget] at hchildDepth
    have hrest := ih hchildOpt ht htail
    simp only [List.length_cons]
    omega


private theorem prefixCovered_set_terminal {nodes : List domain.RegionNode}
    (target : Nat) (rn : domain.RegionNode) (htarget : nodes[target]? = some rn) :
    ∀ labels idx,
      PrefixCovered (nodes.set target { rn with terminal := true }) idx labels ↔
        PrefixCovered nodes idx labels ∨
          ∃ pfx, pfx <+: labels ∧ ReachesNode nodes idx target pfx := by
  let nodes' := nodes.set target { rn with terminal := true }
  have hlen : target < nodes.length := (List.getElem?_eq_some_iff.mp htarget).1
  have hself : nodes'[target]? = some { rn with terminal := true } := by
    dsimp [nodes']
    rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left hlen]
  intro labels
  induction labels with
  | nil =>
    intro idx
    by_cases h : idx = target
    · subst h
      constructor
      · intro _; exact .inr ⟨[], ⟨[], rfl⟩, rfl⟩
      · intro _; exact ⟨{ rn with terminal := true }, hself, rfl⟩
    · have hne : nodes'[idx]? = nodes[idx]? := getElem_set_ne (Ne.symm h)
      change PrefixCovered nodes' idx [] ↔ _
      simp only [PrefixCovered, hne]
      constructor
      · intro hc; exact .inl hc
      · rintro (hc | ⟨pfx, hpre, hreach⟩)
        · exact hc
        · cases pfx with
          | nil => exact (h hreach).elim
          | cons _ _ => obtain ⟨t, ht⟩ := hpre; cases ht
  | cons bs rest ih =>
    intro idx
    by_cases h : idx = target
    · subst h
      constructor
      · intro _; exact .inr ⟨[], ⟨bs :: rest, rfl⟩, rfl⟩
      · intro _; exact ⟨{ rn with terminal := true }, hself, .inl rfl⟩
    · have hne : nodes'[idx]? = nodes[idx]? := getElem_set_ne (Ne.symm h)
      constructor
      · intro hcov
        obtain ⟨rn', hrn', hbody⟩ := hcov
        change nodes'[idx]? = some rn' at hrn'
        rw [hne] at hrn'
        rcases hbody with hterm | ⟨e, he, hlab, htail⟩
        · exact .inl ⟨rn', hrn', .inl hterm⟩
        · rcases (ih e.child.val).mp htail with hcov | ⟨pfx, hpre, hreach⟩
          · exact .inl ⟨rn', hrn', .inr ⟨e, he, hlab, hcov⟩⟩
          · by_cases hterm : rn'.terminal = true
            · exact .inl ⟨rn', hrn', .inl hterm⟩
            · have htermF : rn'.terminal = false := by cases h' : rn'.terminal <;> simp_all
              exact .inr ⟨bs :: pfx, List.cons_prefix_cons.mpr ⟨rfl, hpre⟩,
                ⟨rn', hrn', htermF, e, he, hlab, hreach⟩⟩
      · rintro (⟨rn', hrn', hbody⟩ | ⟨pfx, hpre, hreach⟩)
        · refine ⟨rn', show nodes'[idx]? = some rn' by rw [hne]; exact hrn', ?_⟩
          rcases hbody with hterm | ⟨e, he, hlab, htail⟩
          · exact .inl hterm
          · exact .inr ⟨e, he, hlab, (ih e.child.val).mpr (.inl htail)⟩
        · cases pfx with
          | nil => exact (h hreach).elim
          | cons pbs prest =>
            obtain ⟨rfl, hpre'⟩ := List.cons_prefix_cons.mp hpre
            obtain ⟨rn', hrn', htermF, e, he, hlab, hreach'⟩ := hreach
            exact ⟨rn', show nodes'[idx]? = some rn' by rw [hne]; exact hrn', .inr ⟨e, he, hlab,
              (ih e.child.val).mpr (.inr ⟨prest, hpre', hreach'⟩)⟩⟩

private theorem prefixCovered_of_terminal_prefix {nodes : List domain.RegionNode} :
    ∀ {pref labels idx},
      pref <+: labels →
      PrefixCovered nodes idx pref →
      PrefixCovered nodes idx labels := by
  intro pref
  induction pref with
  | nil =>
    intro labels idx _ hcov
    obtain ⟨rn, hrn, ht⟩ := hcov
    cases labels with
    | nil => exact ⟨rn, hrn, ht⟩
    | cons _ _ => exact ⟨rn, hrn, .inl ht⟩
  | cons bs rest ih =>
    intro labels idx hpre hcov
    cases labels with
    | nil => obtain ⟨t, ht⟩ := hpre; cases ht
    | cons lbs lrest =>
      obtain ⟨rfl, hpre'⟩ := List.cons_prefix_cons.mp hpre
      obtain ⟨rn, hrn, hbody⟩ := hcov
      refine ⟨rn, hrn, ?_⟩
      rcases hbody with ht | ⟨e, he, hlab, htail⟩
      · exact .inl ht
      · exact .inr ⟨e, he, hlab, ih hpre' htail⟩

private theorem prefixCovered_of_reaches_terminal {nodes : List domain.RegionNode} :
    ∀ {pref idx target rn},
      ReachesNode nodes idx target pref →
      nodes[target]? = some rn →
      rn.terminal = true →
      PrefixCovered nodes idx pref := by
  intro pref
  induction pref with
  | nil =>
    intro idx target rn hreach ht hterm
    simp only [ReachesNode] at hreach
    subst hreach
    exact ⟨rn, ht, hterm⟩
  | cons bs rest ih =>
    intro idx target rn hreach ht hterm
    obtain ⟨rn', hrn', _, e, he, hlab, htail⟩ := hreach
    exact ⟨rn', hrn', .inr ⟨e, he, hlab, ih htail ht hterm⟩⟩

private theorem prefixCovered_of_not_terminal_extend {nodes : List domain.RegionNode} :
    ∀ {pref idx target rn labels},
      ReachesNode nodes idx target pref →
      nodes[target]? = some rn →
      rn.terminal = true →
      pref <+: labels →
      PrefixCovered nodes idx labels := fun hr ht hterm hp =>
  prefixCovered_of_terminal_prefix hp (prefixCovered_of_reaches_terminal hr ht hterm)

private theorem insert_hole_prefix_loop_runs (p : domain.Pattern) (hole : name.Name)
    (stop ids : Std.Usize) (startNodes : Vec domain.RegionNode)
    (hstopP : stop.val ≤ p.atoms.val.length)
    (hstopH : stop.val ≤ hole.segments.val.length)
    (hidsBound : ids.val < UScalarTy.Usize.size)
    (hvalidH : ∀ j (hj : j < stop.val), OpenID (hole.segments.val[j]'(by omega)).bytes.val) :
    ∀ (d : Nat) (nodes : Vec domain.RegionNode) (node i : Std.Usize) (pref : List (List Std.U8)),
      stop.val - i.val = d →
      i.val ≤ stop.val →
      node.val < nodes.val.length →
      NodesWF nodes.val ids.val →
      UniqueParent nodes.val →
      ReachesNode nodes.val 0 node.val pref →
      pref.length + idCountRange p.atoms.val i.val stop.val ≤ ids.val →
      (∀ labels, PrefixCovered nodes.val 0 labels ↔ PrefixCovered startNodes.val 0 labels) →
      (∃ rn, nodes.val[0]? = some rn ∧ rn.depth.val = 0) →
      nodes.val.length + idCountRange p.atoms.val i.val stop.val + 1 < UScalarTy.Usize.size →
      (∀ k (hk : k < nodes.val.length),
        (nodes.val[k]'hk).children.val.length + idCountRange p.atoms.val i.val stop.val + 1 <
          UScalarTy.Usize.size) →
      ∃ steps nodes',
        steps ≤ d + 1 ∧
        Runs (fun (n1, nd1, i1) => domain.insert_hole_prefix_loop.body p hole stop n1 nd1 i1)
          (nodes, node, i) steps (Result.ok nodes') ∧
        NodesWF nodes'.val ids.val ∧
        UniqueParent nodes'.val ∧
        nodes'.val.length ≤ nodes.val.length + idCountRange p.atoms.val i.val stop.val ∧
        (∀ labels, PrefixCovered nodes'.val 0 labels ↔
          PrefixCovered startNodes.val 0 labels ∨
            pref ++ holeIDsAux p.atoms.val hole.segments.val (stop.val - i.val) i.val <+: labels) := by
  intro d
  induction d with
  | zero =>
    intro nodes node i pref hd hle hnodeLt wf uniq hreach hdepth hcov hroot hroomNodes _
    have hiEq : i.val = stop.val := by omega
    have notlt : ¬ i < stop := by change ¬ i.val < stop.val; omega
    let rn := nodes.val[node.val]'hnodeLt
    have hrnOpt : nodes.val[node.val]? = some rn := List.getElem?_eq_getElem hnodeLt
    have indexMut : alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice domain.RegionNode) nodes node =
        Result.ok (rn, nodes.set node) := by
      rw [alloc.vec.Vec.index_mut_usize_eq]
      exact slice_index_mut_of_lt nodes node hnodeLt
    let nodes' : Vec domain.RegionNode := nodes.set node { rn with terminal := true }
    have nodes'Val : nodes'.val = nodes.val.set node.val { rn with terminal := true } :=
      Slice.set_val ..
    have body : domain.insert_hole_prefix_loop.body p hole stop nodes node i =
        Result.ok (ControlFlow.done nodes') := by
      unfold domain.insert_hole_prefix_loop.body
      dsimp only
      simp only [notlt, ite_false, indexMut, bind_ok]
      rfl
    -- zero steps = 1
    have hnodes'Len : nodes'.val.length = nodes.val.length := by
      rw [nodes'Val, List.length_set]
    have hopt' : ∀ j, nodes'.val[j]? =
        if j = node.val then some { rn with terminal := true } else nodes.val[j]? := by
      intro j
      rw [nodes'Val, List.getElem?_set]
      by_cases h : node.val = j
      · subst h; simp [hnodeLt]
      · simp [h, Ne.symm h]
    have hget' : ∀ j (hj : j < nodes.val.length),
        nodes'.val[j]'(by rw [hnodes'Len]; exact hj) =
          if j = node.val then { rn with terminal := true } else nodes.val[j]'hj := by
      intro j hj
      have h := hopt' j
      by_cases hjn : j = node.val
      · subst hjn
        simp only [ite_true] at h ⊢
        exact getElem_of_opt h (by rw [hnodes'Len]; exact hj)
      · simp only [hjn, ite_false] at h ⊢
        rw [List.getElem?_eq_getElem hj] at h
        exact getElem_of_opt h (by rw [hnodes'Len]; exact hj)
    have wf' : NodesWF nodes'.val ids.val := by
      refine ⟨by rw [hnodes'Len]; exact wf.1, ?_, ?_⟩
      · obtain ⟨root, hrootOpt, hrootDepth⟩ := wf.2.1
        refine ⟨if 0 = node.val then { rn with terminal := true } else root, ?_, ?_⟩
        · rw [hopt' 0]
          by_cases h0 : 0 = node.val <;> simp [h0, hrootOpt]
        · by_cases h0 : 0 = node.val
          · simp only [h0, ite_true]
            have h1 : rn = root := Option.some.inj (hrnOpt.symm.trans (by rw [← h0]; exact hrootOpt))
            have hn0 : node.val = 0 := h0.symm
            rw [hn0, h1]; exact hrootDepth
          · simp [h0, hrootDepth]
      · intro j hj
        have hjOld : j < nodes.val.length := by rw [← hnodes'Len]; exact hj
        have wfJ := wf.2.2 j hjOld
        have hdepthEq : (nodes'.val[j]'hj).depth = (nodes.val[j]'hjOld).depth := by
          rw [hget' j hjOld]; split <;> rename_i h <;> (try subst h) <;> rfl
        have hchEq : (nodes'.val[j]'hj).children = (nodes.val[j]'hjOld).children := by
          rw [hget' j hjOld]; split <;> rename_i h <;> (try subst h) <;> rfl
        refine ⟨by rw [hdepthEq]; exact wfJ.1, by rw [hchEq]; exact wfJ.2.1, ?_⟩
        intro e he
        rw [hchEq] at he
        have wfE := wfJ.2.2 e he
        obtain ⟨child, hcOpt, hcDepth⟩ := wfE.2.2.1
        refine ⟨by rw [hnodes'Len]; exact wfE.1, wfE.2.1, ?_, wfE.2.2.2⟩
        refine ⟨if e.child.val = node.val then { rn with terminal := true } else child, ?_, ?_⟩
        · rw [hopt' e.child.val]
          by_cases hc : e.child.val = node.val <;> simp [hc, hcOpt]
        · rw [hdepthEq]
          by_cases hc : e.child.val = node.val
          · simp only [hc, ite_true]
            have hcr : child = rn := Option.some.inj (hcOpt.symm.trans (by rw [hc]; exact hrnOpt))
            simpa [hcr] using hcDepth
          · simp only [hc, ite_false]; exact hcDepth
    have uniq' : UniqueParent nodes'.val := by
      intro j hjPos hjLt
      have hjOld : j < nodes.val.length := by rw [← hnodes'Len]; exact hjLt
      obtain ⟨par, prn, e, hplt, hprn, he, hc, huniq⟩ := uniq j hjPos hjOld
      have hprnCh : ∀ prn', nodes'.val[par]? = some prn' → prn'.children = prn.children := by
        intro prn' h
        rw [hopt' par] at h
        by_cases hp : par = node.val
        · simp only [hp, ite_true] at h
          have h1 : prn' = { rn with terminal := true } := (Option.some.inj h).symm
          have h2 : rn = prn := Option.some.inj (hrnOpt.symm.trans (by rw [← hp]; exact hprn))
          rw [h1, h2]
        · simp only [hp, ite_false] at h
          rw [Option.some.inj (h.symm.trans hprn)]
      refine ⟨par, (nodes'.val[par]'(by rw [hnodes'Len]; omega)), e, hplt,
        List.getElem?_eq_getElem (by rw [hnodes'Len]; omega), ?_, hc, ?_⟩
      · rw [hprnCh _ (List.getElem?_eq_getElem (by rw [hnodes'Len]; omega))]; exact he
      · intro p' prn' e' hprn' he' hc'
        have hp'Lt : p' < nodes.val.length := by
          rw [← hnodes'Len]; exact (List.getElem?_eq_some_iff.mp hprn').1
        have hgetOld := List.getElem?_eq_getElem hp'Lt
        rw [hopt' p'] at hprn'
        by_cases hp : p' = node.val
        · simp only [hp, ite_true] at hprn'
          have := Option.some.inj hprn'; subst prn'
          exact huniq p' rn e' (by rw [hp]; exact hrnOpt) he' hc'
        · simp only [hp, ite_false] at hprn'
          exact huniq p' prn' e' hprn' he' hc'
    refine ⟨1, nodes', Nat.le_refl _, .done body, wf', uniq', by rw [hnodes'Len]; omega, ?_⟩
    intro labels
    rw [nodes'Val, prefixCovered_set_terminal node.val rn hrnOpt labels 0, hcov labels]
    have hprefIff : (∃ pfx, pfx <+: labels ∧ ReachesNode nodes.val 0 node.val pfx) ↔
        pref <+: labels := by
      constructor
      · rintro ⟨pfx, hp, hr⟩
        have := reachesNode_unique_from_root wf uniq node.val pfx pref hr hreach
        rwa [← this]
      · intro hp; exact ⟨pref, hp, hreach⟩
    rw [hd]; simp only [hprefIff, holeIDsAux, List.append_nil]
  | succ k ih =>
    intro nodes node i pref hd hle hnodeLt wf uniq hreach hdepth hcov hroot hroomNodes hroomCh
    have hiLt : i.val < stop.val := by omega
    have test : i < stop := hiLt
    let rn := nodes.val[node.val]'hnodeLt
    have hrnOpt : nodes.val[node.val]? = some rn := List.getElem?_eq_getElem hnodeLt
    have indexNode : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice domain.RegionNode) nodes node =
        Result.ok rn := vec_index_of_lt nodes node hnodeLt
    by_cases hterm : rn.terminal = true
    · have body : domain.insert_hole_prefix_loop.body p hole stop nodes node i =
          Result.ok (ControlFlow.done nodes) := by
        unfold domain.insert_hole_prefix_loop.body
        dsimp only
        simp only [test, ite_true, indexNode, bind_ok, hterm]
      refine ⟨1, nodes, Nat.succ_le_succ (Nat.zero_le _), .done body, wf, uniq, by omega, ?_⟩
      intro labels
      rw [hcov labels]
      constructor
      · intro h; exact .inl h
      · rintro (h | hpre)
        · exact h
        · rw [← hcov labels]
          have hpp : pref <+: labels := List.IsPrefix.trans ⟨_, rfl⟩ hpre
          exact prefixCovered_of_not_terminal_extend hreach hrnOpt hterm hpp
    · have htermF : rn.terminal = false := by cases h' : rn.terminal <;> simp_all
      have hiAtom : i.val < p.atoms.val.length := by omega
      let atom := p.atoms.val[i.val]'hiAtom
      have indexAtom : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice domain.Atom) p.atoms i = Result.ok atom :=
        vec_index_of_lt p.atoms i hiAtom
      have iRoom : i.val + 1 < UScalarTy.Usize.size := by
        have := stop.bound; omega
      let i1 : Std.Usize := ⟨i.val + 1, iRoom⟩
      have incI : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
        UScalar.add_eq_ok_iff.mpr rfl
      have hrangeStep : idCountRange p.atoms.val i.val stop.val =
          (if isIdAtom atom then 1 else 0) + idCountRange p.atoms.val i1.val stop.val :=
        idCountRange_step (atoms := p.atoms.val) (i := i.val) (stop := stop.val) hiLt hstopP
      have hhd : stop.val - i1.val = k := by dsimp [i1]; omega
      cases hAtom : atom with
      | Literal _ =>
        have hIdFalse : isIdAtom atom = false := by rw [hAtom]; rfl
        have hrangeEq : idCountRange p.atoms.val i1.val stop.val =
            idCountRange p.atoms.val i.val stop.val := by
          rw [hrangeStep, hIdFalse]; simp
        have hholeEq : holeIDsAux p.atoms.val hole.segments.val (k + 1) i.val =
            holeIDsAux p.atoms.val hole.segments.val k i1.val := by
          rw [holeIDsAux, List.getElem?_eq_getElem hiAtom, show p.atoms.val[i.val]'hiAtom = atom from rfl, hAtom]
        have body : domain.insert_hole_prefix_loop.body p hole stop nodes node i =
            Result.ok (ControlFlow.cont (nodes, node, i1)) := by
          unfold domain.insert_hole_prefix_loop.body
          dsimp only
          simp only [test, ite_true, indexNode, bind_ok, htermF, Bool.false_eq_true, ite_false,
            indexAtom, hAtom, incI]
        obtain ⟨steps, nodes', hsteps, hrun, hwf', huniq', hlen', hcov'⟩ :=
          ih nodes node i1 pref hhd (by dsimp [i1]; omega) hnodeLt wf uniq hreach
            (by rw [hrangeEq]; exact hdepth) hcov hroot
            (by rw [hrangeEq]; exact hroomNodes)
            (fun j hj => by rw [hrangeEq]; exact hroomCh j hj)
        refine ⟨steps + 1, nodes', Nat.succ_le_succ hsteps, .cont body hrun, hwf', huniq', by rw [← hrangeEq]; exact hlen', ?_⟩
        intro labels
        rw [hcov' labels, show stop.val - i.val = k + 1 from hd, hholeEq, hhd]
      | Id _ =>
        have hIdTrue : isIdAtom atom = true := by rw [hAtom]; rfl
        have hrangeEq : idCountRange p.atoms.val i.val stop.val =
            1 + idCountRange p.atoms.val i1.val stop.val := by
          rw [hrangeStep, hIdTrue]; simp
        have hiHole : i.val < hole.segments.val.length := by omega
        let label := hole.segments.val[i.val]'hiHole
        have indexLabel : Slice.index_usize hole.segments i = Result.ok label :=
          slice_index_of_opt (List.getElem?_eq_getElem hiHole)
        have hopenLabel : OpenID label.bytes.val := hvalidH i.val hiLt
        have hdepthRn : rn.depth.val = pref.length := by
          obtain ⟨root, hrootOpt, hrootDepth⟩ := hroot
          have := reachesNode_depth wf hrootOpt hrnOpt hreach
          rw [hrootDepth, Nat.zero_add] at this
          exact this
        have hparentDepth : (nodes.val[node.val]'hnodeLt).depth.val < ids.val := by
          change rn.depth.val < ids.val
          omega
        obtain ⟨node2, nodes2, hensure, hgood⟩ := ensure_child_spec nodes node label ids.val
          wf uniq hnodeLt hopenLabel hidsBound hparentDepth (by omega)
          (by have := hroomCh node.val hnodeLt; omega)
        obtain ⟨⟨rn', hrn'Opt, e, heMem, heLab, heChild⟩, wf2, uniq2, hcov2, hreachPres2, hterm2, hchB2, hnode2Lt, hlen2⟩ :=
          hgood
        have heBytes : e.label.bytes.val = label.bytes.val := by rw [heLab]
        have hrn'Term : rn'.terminal = false := by
          rw [hterm2 rn rn' hrnOpt hrn'Opt, htermF]
        have hholeEq : holeIDsAux p.atoms.val hole.segments.val (k + 1) i.val =
            label.bytes.val :: holeIDsAux p.atoms.val hole.segments.val k i1.val := by
          rw [holeIDsAux, List.getElem?_eq_getElem hiAtom, List.getElem?_eq_getElem hiHole,
            show p.atoms.val[i.val]'hiAtom = atom from rfl, hAtom]
        have body : domain.insert_hole_prefix_loop.body p hole stop nodes node i =
            Result.ok (ControlFlow.cont (nodes2, node2, i1)) := by
          unfold domain.insert_hole_prefix_loop.body
          dsimp only
          have hsegsH : name.Name.impl.segments hole = Result.ok hole.segments := rfl
          simp only [test, ite_true, indexNode, bind_ok, htermF, Bool.false_eq_true, ite_false,
            indexAtom, hAtom, hsegsH, indexLabel, hensure, incI]
        -- Id step advances via Runs
        have hreach2 : ReachesNode nodes2.val 0 node2.val (pref ++ [label.bytes.val]) := by
          have hstep1 : ReachesNode nodes2.val 0 node.val pref :=
            (hreachPres2 0 node.val wf.1 hnodeLt pref).mpr hreach
          exact reachesNode_snoc hstep1 ⟨rn', hrn'Opt, hrn'Term, e, heMem, heBytes, congrArg UScalar.val heChild⟩
        have hcov2' : ∀ labels, PrefixCovered nodes2.val 0 labels ↔
            PrefixCovered startNodes.val 0 labels :=
          fun labels => (hcov2 0 wf.1 labels).trans (hcov labels)
        have hroomCh2 : ∀ j (hj : j < nodes2.val.length),
            (nodes2.val[j]'hj).children.val.length + idCountRange p.atoms.val i1.val stop.val + 1 <
              UScalarTy.Usize.size := by
          intro j hj
          have hb := hchB2 j hj
          by_cases hjOld : j < nodes.val.length
          · rw [dite_eq_left hjOld] at hb
            have hrb := hroomCh j hjOld
            split at hb <;> omega
          · rw [dite_eq_right hjOld] at hb
            have := p.atoms.bound
            have := idCountRange_le_length p.atoms.val i1.val stop.val
            omega
        obtain ⟨steps, nodes', hsteps, hrun, hwf', huniq', hlen', hcov'⟩ :=
          ih nodes2 node2 i1 (pref ++ [label.bytes.val]) hhd (by dsimp [i1]; omega) hnode2Lt
            wf2 uniq2 hreach2 (by simp; omega) hcov2' wf2.2.1 (by omega) hroomCh2
        refine ⟨steps + 1, nodes', Nat.succ_le_succ hsteps, .cont body hrun, hwf', huniq', by omega, ?_⟩
        intro labels
        rw [hcov' labels, show stop.val - i.val = k + 1 from hd, hholeEq, hhd]
        simp only [List.append_assoc, List.singleton_append]

private theorem insert_hole_prefix_spec (nodes : Vec domain.RegionNode) (p : domain.Pattern)
    (hole : name.Name) (lo stop ids : Std.Usize)
    (hlo : lo.val ≤ stop.val)
    (hstopP : stop.val ≤ p.atoms.val.length)
    (hstopH : stop.val ≤ hole.segments.val.length)
    (hids : idCountRange p.atoms.val lo.val stop.val ≤ ids.val)
    (hidsBound : ids.val < UScalarTy.Usize.size)
    (hvalidH : ∀ j (hj : j < stop.val), OpenID (hole.segments.val[j]'(by omega)).bytes.val)
    (wf : NodesWF nodes.val ids.val)
    (uniq : UniqueParent nodes.val)
    (hroomNodes : nodes.val.length + idCountRange p.atoms.val lo.val stop.val + 1 < UScalarTy.Usize.size)
    (hroomCh : ∀ k (hk : k < nodes.val.length),
      (nodes.val[k]'hk).children.val.length + idCountRange p.atoms.val lo.val stop.val + 1 <
        UScalarTy.Usize.size) :
    ∃ nodes',
      domain.insert_hole_prefix nodes p hole lo stop = Result.ok nodes' ∧
      NodesWF nodes'.val ids.val ∧
      UniqueParent nodes'.val ∧
      nodes'.val.length ≤ nodes.val.length + idCountRange p.atoms.val lo.val stop.val ∧
      (∀ labels, PrefixCovered nodes'.val 0 labels ↔
        PrefixCovered nodes.val 0 labels ∨
          holeIDsAux p.atoms.val hole.segments.val (stop.val - lo.val) lo.val <+: labels) := by
  obtain ⟨steps, nodes', hsteps, hrun, hwf', huniq', hlen', hcov'⟩ :=
    insert_hole_prefix_loop_runs p hole stop ids nodes hstopP hstopH hidsBound hvalidH
      (stop.val - lo.val) nodes ⟨0, by decide⟩ lo [] rfl hlo wf.1 wf uniq rfl
      (by simpa using hids) (fun _ => Iff.rfl) wf.2.1 hroomNodes hroomCh
  have hbound : steps ≤ LoopBound.steps (nodes, (⟨0, by decide⟩ : Std.Usize), lo) := by
    change steps ≤ UScalarTy.Usize.size - 0
    have := p.atoms.bound
    omega
  refine ⟨nodes', ?_, hwf', huniq', hlen', by simpa only [List.nil_append] using hcov'⟩
  unfold domain.insert_hole_prefix domain.insert_hole_prefix_loop
  exact hrun.iterate_eq hbound

/-! ## Complementarity between `RunAvoid` and `PrefixCovered` -/

private theorem runAvoid_iff_not_prefixCovered {nodes : List domain.RegionNode} {ids : Nat}
    (wf : NodesWF nodes ids) :
    ∀ labels idx, idx < nodes.length →
      (RunAvoid nodes idx labels ↔ ¬ PrefixCovered nodes idx labels) := by
  intro labels
  induction labels with
  | nil =>
    intro idx hi
    have hrn := List.getElem?_eq_getElem hi
    constructor
    · rintro ⟨rn, hrn', ht⟩ ⟨rn2, hrn2, ht2⟩
      have := Option.some.inj (hrn'.symm.trans hrn2)
      subst rn2; rw [ht] at ht2; cases ht2
    · intro hnot
      refine ⟨nodes[idx]'hi, hrn, ?_⟩
      cases hterm : (nodes[idx]'hi).terminal
      · rfl
      · exact (hnot ⟨nodes[idx]'hi, hrn, hterm⟩).elim
  | cons bs rest ih =>
    intro idx hi
    have hrn := List.getElem?_eq_getElem hi
    let rn := nodes[idx]'hi
    have hwfI := wf.2.2 idx hi
    constructor
    · rintro ⟨rn', hrn', ht, hbody⟩ ⟨rn2, hrn2, hcov'⟩
      have eq1 : rn' = rn := Option.some.inj (hrn'.symm.trans hrn)
      have eq2 : rn2 = rn := Option.some.inj (hrn2.symm.trans hrn)
      subst eq1 eq2
      rcases hcov' with ht2 | ⟨e2, he2, hlab2, htail2⟩
      · rw [ht] at ht2; cases ht2
      · rcases hbody with ⟨e1, he1, hlab1, htail1⟩ | hnone
        · have heq : e1 = e2 := by
            have hnd := hwfI.2.1
            clear htail1 htail2
            generalize rn.children.val = es at hnd he1 he2
            induction es with
            | nil => cases he1
            | cons x xs ihx =>
              rcases List.mem_cons.mp he1 with rfl | h1 <;>
                rcases List.mem_cons.mp he2 with rfl | h2
              · rfl
              · exact (hnd.1 e2 h2 (hlab2.trans hlab1.symm)).elim
              · exact (hnd.1 e1 h1 (hlab1.trans hlab2.symm)).elim
              · exact ihx hnd.2 h1 h2
          subst heq
          have hcLt := (hwfI.2.2 e1 he1).1
          exact (ih e1.child.val hcLt).mp htail1 htail2
        · exact hnone e2 he2 hlab2
    · intro hnot
      cases hterm : rn.terminal
      · refine ⟨rn, hrn, hterm, ?_⟩
        by_cases hex : ∃ e ∈ rn.children.val, e.label.bytes.val = bs
        · obtain ⟨e, he, hlab⟩ := hex
          have hcLt := (hwfI.2.2 e he).1
          refine .inl ⟨e, he, hlab, (ih e.child.val hcLt).mpr ?_⟩
          intro hcov
          exact hnot ⟨rn, hrn, .inr ⟨e, he, hlab, hcov⟩⟩
        · exact .inr (fun e he hlab => hex ⟨e, he, hlab⟩)
      · exact (hnot ⟨rn, hrn, .inl hterm⟩).elim

/-! ## Bijection between ID-label sequences and bounded realizing paths -/

private def spliceAtoms : List domain.Atom → List (List Std.U8) → List (List Std.U8)
  | [], _ => []
  | .Literal v :: rest, labels => v.bytes.val :: spliceAtoms rest labels
  | .Id _ :: rest, b :: labels => b :: spliceAtoms rest labels
  | .Id _ :: rest, [] => spliceAtoms rest []

private def extractAtoms : List domain.Atom → List (List Std.U8) → List (List Std.U8)
  | [], _ => []
  | .Literal _ :: rest, xs => extractAtoms rest xs.tail
  | .Id _ :: rest, x :: xs => x :: extractAtoms rest xs
  | .Id _ :: rest, [] => extractAtoms rest []

private theorem spliceAtoms_length (atoms : List domain.Atom) (labels : List (List Std.U8))
    (hlen : labels.length = countIDs atoms) :
    (spliceAtoms atoms labels).length = atoms.length := by
  induction atoms generalizing labels with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | Literal v =>
      simp only [spliceAtoms, List.length_cons]
      have : labels.length = countIDs rest := by simpa [countIDs, isIdAtom] using hlen
      rw [ih labels this]
    | Id _ =>
      cases labels with
      | nil => simp [countIDs, isIdAtom] at hlen; omega
      | cons b bs =>
        simp only [spliceAtoms, List.length_cons]
        have : bs.length = countIDs rest := by simp [countIDs, isIdAtom] at hlen; omega
        rw [ih bs this]

private theorem spliceAtoms_sum (atoms : List domain.Atom) (labels : List (List Std.U8))
    (hlen : labels.length = countIDs atoms)
    (hopen : ∀ bs ∈ labels, OpenID bs) :
    ((spliceAtoms atoms labels).map List.length).sum =
      (atoms.map AtomWidth).sum + sumCost labels := by
  induction atoms generalizing labels with
  | nil =>
    have : labels = [] := List.eq_nil_of_length_eq_zero hlen
    subst this; rfl
  | cons a rest ih =>
    cases a with
    | Literal v =>
      have hl : labels.length = countIDs rest := by simpa [countIDs, isIdAtom] using hlen
      simp only [spliceAtoms, List.map_cons, List.sum_cons, AtomWidth]
      have := ih labels hl hopen
      omega
    | Id _ =>
      cases labels with
      | nil => simp [countIDs, isIdAtom] at hlen; omega
      | cons b bs =>
        have hl : bs.length = countIDs rest := by simp [countIDs, isIdAtom] at hlen; omega
        have hb : OpenID b := hopen b List.mem_cons_self
        have hbs : ∀ x ∈ bs, OpenID x := fun x hx => hopen x (List.mem_cons_of_mem _ hx)
        have hpos : 1 ≤ b.length := List.length_pos_of_ne_nil hb.1.1
        have := ih bs hl hbs
        simp only [spliceAtoms, List.map_cons, List.sum_cons, AtomWidth, sumCost_cons, labelCost]
        omega

private theorem spliceAtoms_describes (atoms : List domain.Atom) (labels : List (List Std.U8))
    (hlen : labels.length = countIDs atoms)
    (hopen : ∀ bs ∈ labels, OpenID bs) :
    ∀ i (hi : i < atoms.length) (hj : i < (spliceAtoms atoms labels).length),
      Describes (atoms[i]'hi) ((spliceAtoms atoms labels)[i]'hj) := by
  induction atoms generalizing labels with
  | nil => intro i hi; cases hi
  | cons a rest ih =>
    intro i hi hj
    cases i with
    | zero =>
      cases a with
      | Literal v => simp [spliceAtoms, Describes]
      | Id _ =>
        cases labels with
        | nil => simp [countIDs, isIdAtom] at hlen; omega
        | cons b bs => exact hopen b List.mem_cons_self
    | succ i =>
      cases a with
      | Literal v =>
        have hl : labels.length = countIDs rest := by simpa [countIDs, isIdAtom] using hlen
        exact ih labels hl hopen i (by simpa using hi) (by simpa [spliceAtoms] using hj)
      | Id _ =>
        cases labels with
        | nil => simp [countIDs, isIdAtom] at hlen; omega
        | cons b bs =>
          have hl : bs.length = countIDs rest := by simp [countIDs, isIdAtom] at hlen; omega
          exact ih bs hl (fun x hx => hopen x (List.mem_cons_of_mem _ hx)) i
            (by simpa using hi) (by simpa [spliceAtoms] using hj)

private theorem spliceAtoms_of_describes (atoms : List domain.Atom) (suf : Path)
    (hlen : atoms.length = suf.length)
    (hdesc : ∀ i (hi : i < atoms.length) (hj : i < suf.length),
      Describes (atoms[i]'hi) (suf[i]'hj)) :
    ∃ labels, labels.length = countIDs atoms ∧ (∀ bs ∈ labels, OpenID bs) ∧
      suf = spliceAtoms atoms labels := by
  induction atoms generalizing suf with
  | nil =>
    have : suf = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst this; exact ⟨[], rfl, by simp, rfl⟩
  | cons a rest ih =>
    cases suf with
    | nil => simp at hlen
    | cons s ss =>
      have hl : rest.length = ss.length := by simpa using hlen
      have hd0 : Describes a s := hdesc 0 (by simp) (by simp)
      have hdrest : ∀ i (hi : i < rest.length) (hj : i < ss.length),
          Describes (rest[i]'hi) (ss[i]'hj) :=
        fun i hi hj => hdesc (i + 1) (by simpa using hi) (by simpa using hj)
      obtain ⟨labels, hll, hopen, heq⟩ := ih ss hl hdrest
      cases a with
      | Literal v =>
        refine ⟨labels, by simp [countIDs, isIdAtom]; exact hll, hopen, ?_⟩
        simp only [spliceAtoms, ← heq]
        have : v.bytes.val = s := hd0
        rw [this]
      | Id _ =>
        refine ⟨s :: labels, by simp [countIDs, isIdAtom]; omega, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hd0
          · exact hopen x hx
        · simp [spliceAtoms, heq]

private theorem holeIDsAux_eq_drop_take (atoms : List domain.Atom) (segs : List Str)
    (lo k : Nat) (hloA : lo + k ≤ atoms.length) (hloS : lo + k ≤ segs.length) :
    holeIDsAux atoms segs k lo =
      extractAtoms ((atoms.drop lo).take k) ((segs.map NameFields.octets).drop lo |>.take k) := by
  induction k generalizing lo with
  | zero => simp [holeIDsAux, extractAtoms]
  | succ k ih =>
    have hA : lo < atoms.length := by omega
    have hS : lo < segs.length := by omega
    have hdropA : (atoms.drop lo).take (k + 1) =
        (atoms[lo]'hA) :: (atoms.drop (lo + 1)).take k := by
      rw [List.drop_eq_getElem_cons hA, List.take_succ_cons]
    have hdropS : ((segs.map NameFields.octets).drop lo).take (k + 1) =
        (segs[lo]'hS).bytes.val :: ((segs.map NameFields.octets).drop (lo + 1)).take k := by
      have hSm : lo < (segs.map NameFields.octets).length := by simp [hS]
      rw [List.drop_eq_getElem_cons hSm, List.take_succ_cons]
      simp [NameFields.octets]
    rw [holeIDsAux, List.getElem?_eq_getElem hA, List.getElem?_eq_getElem hS, hdropA, hdropS,
      ih (lo + 1) (by omega) (by omega)]
    cases atoms[lo]'hA <;> simp [extractAtoms]

private theorem extract_splice_prefix (atoms : List domain.Atom) (labels : List (List Std.U8))
    (k : Nat) (hk : k ≤ atoms.length) (hlen : labels.length = countIDs atoms)
    (hp : Path) (hcompat : ∀ i (hi : i < k),
      match atoms[i]' (by omega) with
      | .Literal v => hp[i]? = some v.bytes.val
      | .Id _ => ∃ seg, hp[i]? = some seg)
    (hpLen : hp.length = k) :
    extractAtoms (atoms.take k) hp <+: labels ↔ hp <+: spliceAtoms atoms labels := by
  induction k generalizing atoms labels hp with
  | zero =>
    have : hp = [] := List.eq_nil_of_length_eq_zero hpLen
    subst this; simp [extractAtoms]
  | succ k ih =>
    cases atoms with
    | nil => simp at hk
    | cons a rest =>
      cases hp with
      | nil => simp at hpLen
      | cons x xs =>
        have hk' : k ≤ rest.length := by simpa using hk
        have hlen' : xs.length = k := by simpa using hpLen
        have h0 := hcompat 0 (Nat.succ_pos k)
        have hrest : ∀ i (hi : i < k),
            match rest[i]'(by omega) with
            | .Literal v => xs[i]? = some v.bytes.val
            | .Id _ => ∃ seg, xs[i]? = some seg :=
          fun i hi => by simpa using hcompat (i + 1) (Nat.succ_lt_succ hi)
        cases a with
        | Literal v =>
          have hx : x = v.bytes.val := by simpa using h0
          subst hx
          have hl : labels.length = countIDs rest := by simpa [countIDs, isIdAtom] using hlen
          simpa [extractAtoms, spliceAtoms] using ih rest labels hk' hl xs hrest hlen'
        | Id _ =>
          cases labels with
          | nil => simp [countIDs, isIdAtom] at hlen; omega
          | cons b bs =>
            have hl : bs.length = countIDs rest := by simp [countIDs, isIdAtom] at hlen; omega
            simp only [List.take_succ_cons, extractAtoms, spliceAtoms, List.cons_prefix_cons]
            constructor
            · rintro ⟨rfl, htail⟩
              exact ⟨rfl, (ih rest bs hk' hl xs hrest hlen').mp htail⟩
            · rintro ⟨rfl, htail⟩
              exact ⟨rfl, (ih rest bs hk' hl xs hrest hlen').mpr htail⟩

private theorem holeCostRange_eq_sumCost (p : domain.Pattern) (hole : name.Name)
    (lo k : Nat) (hloP : lo + k ≤ p.atoms.val.length) (hloH : lo + k ≤ hole.segments.val.length) :
    holeCostRange p hole lo (lo + k) = sumCost (holeIDsAux p.atoms.val hole.segments.val k lo) := by
  induction k generalizing lo with
  | zero => simp [holeCostRange, holeIDsAux, holeCostAux, sumCost]
  | succ k ih =>
    have hA : lo < p.atoms.val.length := by omega
    have hS : lo < hole.segments.val.length := by omega
    have hs := holeCostRange_step p hole (i := lo) (stop := lo + (k + 1)) (by omega)
    have hEq : lo + (k + 1) = lo + 1 + k := by omega
    rw [hs, holeIDsAux, List.getElem?_eq_getElem hA, List.getElem?_eq_getElem hS, hEq]
    have hih := ih (lo + 1) (by omega) (by omega)
    unfold holeExtraAt
    rw [List.getElem?_eq_getElem hA, List.getElem?_eq_getElem hS]
    cases p.atoms.val[lo]'hA with
    | Literal _ => simpa using hih
    | Id _ => simp [sumCost_cons, labelCost, ← hih]

/-! ## Exact bounded intersection relation -/

/-- Exact nonemptiness of `r` intersected with `p`'s binding domain: there
    exists a legal bounded name realizing `p`, at or below `r.scope`, and
    outside every hole in `r.holes`. -/
def namePath (n : name.Name) : Path := n.segments.val.map NameFields.octets

def Intersects (r : domain.Region) (p : domain.Pattern) : Prop :=
  ∃ x : Path, Realizes p x ∧ namePath r.scope <+: x ∧ BoundedPath x ∧
    ∀ h ∈ r.holes.val, ¬ (namePath h <+: x)

def ValidHoles (holes : List name.Name) : Prop :=
  ∀ h ∈ holes, ∀ seg ∈ h.segments.val, OpenID seg.bytes.val

private theorem hole_covered_iff_prefix (p : domain.Pattern) (scope hole : name.Name)
    (labels : List (List Std.U8))
    (hsLe : scope.segments.val.length ≤ hole.segments.val.length)
    (hhLe : hole.segments.val.length ≤ p.atoms.val.length)
    (hpref : ∀ j (hj : j < scope.segments.val.length),
      scope.segments.val[j]'hj = hole.segments.val[j]'(by omega))
    (hcompat : HoleCompatible p hole scope.segments.val.length hole.segments.val.length)
    (hlen : labels.length = idCountFrom p.atoms.val scope.segments.val.length) :
    holeIDsAux p.atoms.val hole.segments.val (hole.segments.val.length - scope.segments.val.length)
      scope.segments.val.length <+: labels ↔
    hole.segments.val.map NameFields.octets <+:
      scope.segments.val.map NameFields.octets ++
        spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels := by
  let sd := scope.segments.val.length
  let hd := hole.segments.val.length
  let sPfx := scope.segments.val.map NameFields.octets
  let hPfx := hole.segments.val.map NameFields.octets
  have hdropEq : hPfx = sPfx ++ (hPfx.drop sd) := by
    have ht : hPfx.take sd = sPfx := by
      apply List.ext_getElem
      · simp [hPfx, sPfx, sd]; omega
      · intro j h1 h2
        simp only [List.getElem_take, List.getElem_map, NameFields.octets, hPfx, sPfx]
        exact congrArg (fun s : Str => s.bytes.val) (hpref j (by simpa [sPfx] using h2)).symm
    rw [← ht, List.take_append_drop]
  change _ ↔ hPfx <+: sPfx ++ spliceAtoms (p.atoms.val.drop sd) labels
  rw [hdropEq]
  have hpreInj : sPfx ++ hPfx.drop sd <+: sPfx ++ spliceAtoms (p.atoms.val.drop sd) labels ↔
      hPfx.drop sd <+: spliceAtoms (p.atoms.val.drop sd) labels :=
    ⟨fun ⟨t, ht⟩ => ⟨t, List.append_cancel_left (by rw [List.append_assoc] at ht; exact ht)⟩,
     fun ⟨t, ht⟩ => ⟨t, by rw [List.append_assoc, ht]⟩⟩
  rw [hpreInj]
  have hlenTake : (hPfx.drop sd).length = hd - sd := by simp [hPfx, hd, sd]
  have hkLe : hd - sd ≤ (p.atoms.val.drop sd).length := by simp [hd, sd]; omega
  have hlenIds : labels.length = countIDs (p.atoms.val.drop sd) := hlen
  have hcompatDrop : ∀ i (hi : i < hd - sd),
      match (p.atoms.val.drop sd)[i]'(by omega) with
      | .Literal v => (hPfx.drop sd)[i]? = some v.bytes.val
      | .Id _ => ∃ seg, (hPfx.drop sd)[i]? = some seg := by
    intro i hi
    have hidx : sd + i < hd := by omega
    have hfa := hcompat.2.2.2 (sd + i) hidx (by omega)
    have hatom : (p.atoms.val.drop sd)[i]? = p.atoms.val[sd + i]? := List.getElem?_drop
    have hseg : (hPfx.drop sd)[i]? = (hole.segments.val[sd + i]?).map NameFields.octets := by
      rw [List.getElem?_drop, List.getElem?_map]
    rw [← hatom] at hfa
    rw [List.getElem?_eq_getElem (by omega)] at hfa
    rw [hseg]
    cases ha : (p.atoms.val.drop sd)[i]'(by omega) with
    | Literal v =>
      simp only [ha] at hfa
      simp [hfa, NameFields.octets]
    | Id _ =>
      simp only [ha] at hfa
      obtain ⟨seg, hsegEq, _⟩ := hfa
      exact ⟨seg.bytes.val, by simp [hsegEq, NameFields.octets]⟩
  have hbridge := extract_splice_prefix (p.atoms.val.drop sd) labels (hd - sd) hkLe hlenIds
    (hPfx.drop sd) hcompatDrop hlenTake
  have hidsEq := holeIDsAux_eq_drop_take p.atoms.val hole.segments.val sd (hd - sd)
    (by omega) (by omega)
  have htakeAll : (hPfx.drop sd).take (hd - sd) = hPfx.drop sd :=
    List.take_of_length_le (by rw [hlenTake])
  rw [htakeAll] at hidsEq
  rw [hidsEq]
  exact hbridge

private theorem pathBytes_splice (p : domain.Pattern) (scope : name.Name)
    (labels : List (List Std.U8))
    (hreach : Reaches p scope)
    (hlen : labels.length = idCountFrom p.atoms.val scope.segments.val.length)
    (hopen : ∀ bs ∈ labels, OpenID bs) :
    PathBytes (scope.segments.val.map NameFields.octets ++
        spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels) =
      PathBytes (scope.segments.val.map NameFields.octets) +
        CompletionCost p.atoms.val scope.segments.val.length + sumCost labels := by
  let sPfx := scope.segments.val.map NameFields.octets
  let rest := p.atoms.val.drop scope.segments.val.length
  let suf := spliceAtoms rest labels
  have hsufLen : suf.length = rest.length := spliceAtoms_length rest labels hlen
  have hsufSum : (suf.map List.length).sum = (rest.map AtomWidth).sum + sumCost labels :=
    spliceAtoms_sum rest labels hlen hopen
  have hcle : scope.segments.val.length ≤ p.atoms.val.length := hreach.2.2.1.1
  rw [PathBytes_append]
  unfold PathBytes CompletionCost
  have hrestLen : rest.length = p.atoms.val.length - scope.segments.val.length := by
    simp [rest]
  have hsepS : (if sPfx.isEmpty then 0 else sPfx.length - 1) =
      (if scope.segments.val.length = 0 then 0 else scope.segments.val.length - 1) := by
    cases h : scope.segments.val <;> simp [sPfx, h]
  have hsepR : (if suf.isEmpty then 0 else suf.length - 1) =
      (if rest.length = 0 then 0 else rest.length - 1) := by
    cases h : suf with
    | nil => simp [h] at hsufLen; simp [← hsufLen]
    | cons _ _ => simp [h] at hsufLen; simp [← hsufLen]
  have hsepB : (if sPfx.isEmpty ∨ suf.isEmpty then 0 else 1) =
      (if scope.segments.val.length = 0 ∨ rest.length = 0 then 0 else 1) := by
    have hs : sPfx.isEmpty = decide (scope.segments.val.length = 0) := by
      cases h : scope.segments.val <;> simp [sPfx, h]
    have hr : suf.isEmpty = decide (rest.length = 0) := by
      cases h : suf with
      | nil => simp [h] at hsufLen; simp [← hsufLen]
      | cons _ _ => simp [h] at hsufLen; simp [← hsufLen]
    simp [hs, hr]
  rw [hsepS, hsepR, hsepB, hsufSum, hrestLen]
  have hnat : ∀ (sd len : Nat), sd ≤ len →
      (if len - sd = 0 then 0 else len - sd - 1) +
        (if sd = 0 ∨ len - sd = 0 then 0 else 1) =
      if sd = 0 then len - 1 else len - sd := by
    intro sd len hle
    by_cases h1 : sd = 0 <;> by_cases h2 : len - sd = 0 <;> simp [h1, h2] <;> omega
  have hinst := hnat scope.segments.val.length p.atoms.val.length hcle
  have hsumEq : ∀ (a b c d e f g : Nat), d + e = g → a + b + (c + f + d) + e = a + b + (c + g) + f := by
    intro a b c d e f g hg; omega
  exact hsumEq _ _ _ _ _ _ _ hinst

private theorem holeCostRange_le_sumCost_of_prefix (p : domain.Pattern) (scope hole : name.Name)
    (labels : List (List Std.U8))
    (hsLe : scope.segments.val.length ≤ hole.segments.val.length)
    (hhLe : hole.segments.val.length ≤ p.atoms.val.length)
    (hpref : ∀ j (hj : j < scope.segments.val.length),
      scope.segments.val[j]'hj = hole.segments.val[j]'(by omega))
    (hcompat : HoleCompatible p hole scope.segments.val.length hole.segments.val.length)
    (hlen : labels.length = idCountFrom p.atoms.val scope.segments.val.length)
    (hcov : hole.segments.val.map NameFields.octets <+:
      scope.segments.val.map NameFields.octets ++
        spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels) :
    holeCostRange p hole scope.segments.val.length hole.segments.val.length ≤ sumCost labels := by
  have hp := (hole_covered_iff_prefix p scope hole labels hsLe hhLe hpref hcompat hlen).mpr hcov
  obtain ⟨tail, htail⟩ := hp
  have heq : holeCostRange p hole scope.segments.val.length hole.segments.val.length =
      sumCost (holeIDsAux p.atoms.val hole.segments.val
        (hole.segments.val.length - scope.segments.val.length) scope.segments.val.length) := by
    have := holeCostRange_eq_sumCost p hole scope.segments.val.length
      (hole.segments.val.length - scope.segments.val.length) (by omega) (by omega)
    have hsum : scope.segments.val.length + (hole.segments.val.length - scope.segments.val.length) =
        hole.segments.val.length := by omega
    rwa [hsum] at this
  rw [heq, ← htail]
  clear heq htail hcov hcompat hpref
  induction (holeIDsAux p.atoms.val hole.segments.val
      (hole.segments.val.length - scope.segments.val.length) scope.segments.val.length) with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    simp only [List.cons_append, sumCost_cons]
    omega

private theorem children_length_le_nodes {nodes : List domain.RegionNode} {ids : Nat}
    (wf : NodesWF nodes ids) (uniq : UniqueParent nodes)
    (i : Nat) (hi : i < nodes.length) :
    (nodes[i]'hi).children.val.length ≤ nodes.length := by
  have hnd : ((nodes[i]'hi).children.val.map (fun e => e.child.val)).Nodup := by
    have hinj : ∀ e1 ∈ (nodes[i]'hi).children.val, ∀ e2 ∈ (nodes[i]'hi).children.val,
        e1.child.val = e2.child.val → e1 = e2 := by
      intro e1 he1 e2 he2 heq
      have h1wf := (wf.2.2 i hi).2.2 e1 he1
      obtain ⟨_, _, _, _, _, _, _, hu⟩ := uniq e1.child.val (by omega) h1wf.1
      have r1 := hu i (nodes[i]'hi) e1 (List.getElem?_eq_getElem hi) he1 rfl
      have r2 := hu i (nodes[i]'hi) e2 (List.getElem?_eq_getElem hi) he2 heq.symm
      exact r1.2.trans r2.2.symm
    have hdl := (wf.2.2 i hi).2.1
    generalize (nodes[i]'hi).children.val = es at hinj hdl
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hdl.2⟩
      intro hmem
      obtain ⟨e', he', hceq⟩ := List.mem_map.mp hmem
      have := hinj e' (List.mem_cons_of_mem _ he') e List.mem_cons_self hceq
      subst this
      exact hdl.1 e' he' rfl
  have hsub : ∀ x ∈ (nodes[i]'hi).children.val.map (fun e => e.child.val),
      x ∈ List.range nodes.length := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr ((wf.2.2 i hi).2.2 e he).1
  simpa using hnd.length_le_of_subset hsub

private theorem idCountRange_le_idCountFrom (atoms : List domain.Atom) (sd hd : Nat)
    (_hle : sd ≤ hd) :
    idCountRange atoms sd hd ≤ idCountFrom atoms sd := by
  obtain ⟨t, ht⟩ := List.take_prefix (hd - sd) (atoms.drop sd)
  show countIDs ((atoms.drop sd).take (hd - sd)) ≤ countIDs (atoms.drop sd)
  have hle : countIDs ((atoms.drop sd).take (hd - sd)) ≤
      countIDs ((atoms.drop sd).take (hd - sd) ++ t) := by
    rw [countIDs_append]
    exact Nat.le_add_right _ _
  rwa [ht] at hle

private theorem splice_realizes_bounded (p : domain.Pattern) (scope : name.Name)
    (labels : List (List Std.U8))
    (hreach : Reaches p scope)
    (hvalidScope : ValidPrefixIDs p scope)
    (hll : labels.length = idCountFrom p.atoms.val scope.segments.val.length)
    (hopen : ∀ bs ∈ labels, OpenID bs)
    (hsc : sumCost labels ≤ 65536 - PathBytes (namePath scope) -
      CompletionCost p.atoms.val scope.segments.val.length) :
    let x := namePath scope ++ spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels
    Realizes p x ∧ namePath scope <+: x ∧ BoundedPath x := by
  have hcle : scope.segments.val.length ≤ p.atoms.val.length := hreach.2.2.1.1
  have hll' : labels.length = countIDs (p.atoms.val.drop scope.segments.val.length) := hll
  have hsufLen : (spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels).length =
      p.atoms.val.length - scope.segments.val.length := by
    rw [spliceAtoms_length _ _ hll', List.length_drop]
  have hsLen : (namePath scope).length = scope.segments.val.length := List.length_map ..
  let x := namePath scope ++ spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels
  have hxLen : x.length = p.atoms.val.length := by
    dsimp [x]; rw [List.length_append, hsLen, hsufLen]; omega
  have hreal : Realizes p x := by
    refine ⟨hxLen.symm, ?_⟩
    intro i hi hx
    by_cases hlt : i < scope.segments.val.length
    · have hget : x[i]'hx = (scope.segments.val[i]'hlt).bytes.val := by
        dsimp [x]; rw [List.getElem_append_left (by rw [hsLen]; exact hlt)]
        simp [namePath, NameFields.octets]
      rw [hget]
      cases hatom : p.atoms.val[i]'hi with
      | Literal v =>
        have eq := hreach.2.2.1.2 i hlt hi v hatom
        show v.bytes.val = (scope.segments.val[i]'hlt).bytes.val
        rw [eq]
      | Id label => exact hvalidScope i hlt hi label hatom
    · have hge : (namePath scope).length ≤ i := by rw [hsLen]; omega
      have hidxDrop : i - scope.segments.val.length < (p.atoms.val.drop scope.segments.val.length).length := by
        rw [List.length_drop]; omega
      have hidxSuf : i - scope.segments.val.length <
          (spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels).length := by
        rw [hsufLen]; omega
      have hget : x[i]'hx = (spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels)[i - scope.segments.val.length]'hidxSuf := by
        dsimp [x]; rw [List.getElem_append_right hge]; congr 1; omega
      have hat : (p.atoms.val.drop scope.segments.val.length)[i - scope.segments.val.length]'hidxDrop = p.atoms.val[i]'hi := by
        rw [List.getElem_drop]; congr 1; omega
      rw [hget, ← hat]
      exact spliceAtoms_describes _ _ hll' hopen _ hidxDrop hidxSuf
  have hbx : BoundedPath x := by
    refine ⟨by rw [hxLen]; exact hreach.1, ?_⟩
    have hpb := pathBytes_splice p scope labels hreach hll hopen
    have hbud := hreach.2.2.2
    rw [show namePath scope = scope.segments.val.map NameFields.octets from rfl] at hsc
    change PathBytes (scope.segments.val.map NameFields.octets ++
      spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels) ≤ 65536
    rw [hpb]
    omega
  exact ⟨hreal, ⟨_, rfl⟩, hbx⟩

private theorem realizes_to_splice (p : domain.Pattern) (scope : name.Name) (x : Path)
    (hreach : Reaches p scope)
    (hreal : Realizes p x) (hxs : namePath scope <+: x) (hbx : BoundedPath x) :
    ∃ labels, labels.length = idCountFrom p.atoms.val scope.segments.val.length ∧
      (∀ bs ∈ labels, OpenID bs) ∧
      x = namePath scope ++ spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels ∧
      sumCost labels ≤ 65536 - PathBytes (namePath scope) -
        CompletionCost p.atoms.val scope.segments.val.length := by
  obtain ⟨tail, htail⟩ := hxs
  have hsLen : (namePath scope).length = scope.segments.val.length := List.length_map ..
  have hxLen : x.length = p.atoms.val.length := hreal.1.symm
  have htLen : tail.length = p.atoms.val.length - scope.segments.val.length := by
    have := congrArg List.length htail
    rw [List.length_append, hsLen, hxLen] at this; omega
  have hdropLen : (p.atoms.val.drop scope.segments.val.length).length = tail.length := by
    rw [List.length_drop, htLen]
  have hdesc : ∀ i (hi : i < (p.atoms.val.drop scope.segments.val.length).length) (hj : i < tail.length),
      Describes ((p.atoms.val.drop scope.segments.val.length)[i]'hi) (tail[i]'hj) := by
    intro i hi hj
    have hiA : scope.segments.val.length + i < p.atoms.val.length := by rw [List.length_drop] at hi; omega
    have hiX : scope.segments.val.length + i < x.length := by omega
    have hd := hreal.2 (scope.segments.val.length + i) hiA hiX
    have ha : p.atoms.val[scope.segments.val.length + i]'hiA =
        (p.atoms.val.drop scope.segments.val.length)[i]'hi := by rw [List.getElem_drop]
    have hx : x[scope.segments.val.length + i]'hiX = tail[i]'hj := by
      have h1 := congrArg (fun l => l[scope.segments.val.length + i]?) htail
      have hge : (namePath scope).length ≤ scope.segments.val.length + i := by rw [hsLen]; omega
      rw [List.getElem?_append_right hge, hsLen, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hiX, List.getElem?_eq_getElem hj] at h1
      exact (Option.some.inj h1).symm
    rwa [ha, hx] at hd
  obtain ⟨labels, hll, hopen, htailEq⟩ := spliceAtoms_of_describes _ tail hdropLen hdesc
  have hxEq : x = namePath scope ++ spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels := by
    rw [← htailEq]; exact htail.symm
  have hpb := pathBytes_splice p scope labels hreach hll hopen
  have hle : PathBytes (namePath scope ++ spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels) ≤ 65536 := by
    rw [← hxEq]; exact hbx.2
  change PathBytes (scope.segments.val.map NameFields.octets ++
    spliceAtoms (p.atoms.val.drop scope.segments.val.length) labels) ≤ 65536 at hle
  rw [hpb] at hle
  refine ⟨labels, hll, hopen, hxEq, ?_⟩
  change sumCost labels ≤ 65536 - PathBytes (scope.segments.val.map NameFields.octets) -
    CompletionCost p.atoms.val scope.segments.val.length
  omega

private theorem hole_common_prefix_of_cover (scope hole : name.Name) (len : Nat)
    (hs : len ≤ scope.segments.val.length) (hh : len ≤ hole.segments.val.length)
    {x : Path} (hxs : namePath scope <+: x) (hxh : namePath hole <+: x) :
    ∀ j (hj : j < len),
      scope.segments.val[j]'(Nat.lt_of_lt_of_le hj hs) =
        hole.segments.val[j]'(Nat.lt_of_lt_of_le hj hh) := by
  intro j hj
  obtain ⟨ts, hts⟩ := hxs
  obtain ⟨th, hth⟩ := hxh
  have hjh : j < (namePath hole).length := by simp [namePath]; omega
  have hjs : j < (namePath scope).length := by simp [namePath]; omega
  have h1 := congrArg (fun l => l[j]?) (hts.trans hth.symm)
  rw [List.getElem?_append_left hjs, List.getElem?_append_left hjh,
    List.getElem?_eq_getElem hjs, List.getElem?_eq_getElem hjh] at h1
  have hbytes := Option.some.inj h1
  simp only [namePath, List.getElem_map, NameFields.octets] at hbytes
  exact NameParse.str_ext hbytes

private theorem hole_compat_of_cover (p : domain.Pattern) (scope hole : name.Name)
    (hsLe : scope.segments.val.length ≤ hole.segments.val.length)
    (hhLe : hole.segments.val.length ≤ p.atoms.val.length)
    {x : Path} (hreal : Realizes p x) (hxh : namePath hole <+: x) :
    HoleCompatible p hole scope.segments.val.length hole.segments.val.length := by
  refine ⟨hsLe, hhLe, Nat.le_refl _, ?_⟩
  intro i hi _
  have hiA : i < p.atoms.val.length := Nat.lt_of_lt_of_le hi hhLe
  have hiX : i < x.length := by rw [← hreal.1]; exact hiA
  obtain ⟨th, hth⟩ := hxh
  have hih : i < (namePath hole).length := by simp [namePath, hi]
  have h1 := congrArg (fun l => l[i]?) hth
  rw [List.getElem?_append_left hih, List.getElem?_eq_getElem hih,
    List.getElem?_eq_getElem hiX] at h1
  have hbytes : (hole.segments.val[i]'hi).bytes.val = x[i]'hiX := by
    simpa [namePath, NameFields.octets] using Option.some.inj h1
  have hd := hreal.2 i hiA hiX
  rw [List.getElem?_eq_getElem hiA]
  cases ha : p.atoms.val[i]'hiA with
  | Literal v =>
    rw [ha] at hd
    rw [List.getElem?_eq_getElem hi]
    exact congrArg some (NameParse.str_ext (hbytes.trans hd.symm))
  | Id _ =>
    rw [ha] at hd
    exact ⟨hole.segments.val[i]'hi, List.getElem?_eq_getElem hi, by rw [hbytes]; exact hd.1.1⟩

private theorem hole_zero_ids_covers_all (p : domain.Pattern) (scope hole : name.Name)
    (hsLe : scope.segments.val.length ≤ hole.segments.val.length)
    (hhLe : hole.segments.val.length ≤ p.atoms.val.length)
    (hpref : ∀ i (hi : i < scope.segments.val.length),
      scope.segments.val[i]'hi = hole.segments.val[i]'(Nat.lt_of_lt_of_le hi hsLe))
    (hcomp : HoleCompatible p hole scope.segments.val.length hole.segments.val.length)
    (hzero : idCountRange p.atoms.val scope.segments.val.length hole.segments.val.length = 0)
    {x : Path} (hreal : Realizes p x) (hxs : namePath scope <+: x) :
    namePath hole <+: x := by
  obtain ⟨ts, hts⟩ := hxs
  have hxLen : x.length = p.atoms.val.length := hreal.1.symm
  refine ⟨x.drop hole.segments.val.length, ?_⟩
  have htEq : x.take hole.segments.val.length = namePath hole := by
    apply List.ext_getElem
    · simp [namePath]; omega
    · intro i hi1 hi2
      have hiH : i < hole.segments.val.length := by simpa [namePath] using hi2
      have hiX : i < x.length := by omega
      simp only [List.getElem_take, namePath, List.getElem_map, NameFields.octets]
      by_cases hltS : i < scope.segments.val.length
      · have hjs : i < (namePath scope).length := by simp [namePath, hltS]
        have h1 := congrArg (fun l => l[i]?) hts
        rw [List.getElem?_append_left hjs, List.getElem?_eq_getElem hjs,
          List.getElem?_eq_getElem hiX] at h1
        have hb := Option.some.inj h1
        simp only [namePath, List.getElem_map, NameFields.octets] at hb
        rw [← hb]
        exact congrArg (fun s : Str => s.bytes.val) (hpref i hltS)
      · have hiA : i < p.atoms.val.length := Nat.lt_of_lt_of_le hiH hhLe
        have hfa := hcomp.2.2.2 i hiH (by omega)
        rw [List.getElem?_eq_getElem hiA] at hfa
        have hd := hreal.2 i hiA hiX
        cases ha : p.atoms.val[i]'hiA with
        | Literal v =>
          rw [ha] at hfa hd
          rw [List.getElem?_eq_getElem hiH] at hfa
          have hs := Option.some.inj hfa
          exact hd.symm.trans (congrArg (fun s : Str => s.bytes.val) hs.symm)
        | Id _ =>
          exfalso
          have hmem : p.atoms.val[i]'hiA ∈
              (p.atoms.val.drop scope.segments.val.length).take
                (hole.segments.val.length - scope.segments.val.length) := by
            have hidx : i - scope.segments.val.length <
                ((p.atoms.val.drop scope.segments.val.length).take
                  (hole.segments.val.length - scope.segments.val.length)).length := by
              simp; omega
            have hgm := List.getElem_mem hidx
            convert hgm using 1
            rw [List.getElem_take, List.getElem_drop]; congr 1; omega
          have hge1 : 1 ≤ idCountRange p.atoms.val scope.segments.val.length hole.segments.val.length := by
            unfold idCountRange
            generalize (p.atoms.val.drop scope.segments.val.length).take
              (hole.segments.val.length - scope.segments.val.length) = xs at hmem
            induction xs with
            | nil => cases hmem
            | cons a as iha =>
              simp only [countIDs]
              rcases List.mem_cons.mp hmem with rfl | hm
              · rw [ha]; simp [isIdAtom]
              · have := iha hm; omega
          omega
  rw [← htEq, List.take_append_drop]

private theorem common_prefix_imp_prefix (scope hole : name.Name)
    (hle : hole.segments.val.length ≤ scope.segments.val.length)
    (heq : ∀ j (hj : j < hole.segments.val.length),
      scope.segments.val[j]'(Nat.lt_of_lt_of_le hj hle) = hole.segments.val[j]'hj) :
    namePath hole <+: namePath scope := by
  refine ⟨(namePath scope).drop hole.segments.val.length, ?_⟩
  have ht : (namePath scope).take hole.segments.val.length = namePath hole := by
    apply List.ext_getElem
    · simp [namePath]; omega
    · intro j hj1 hj2
      have hjh : j < hole.segments.val.length := by simpa [namePath] using hj2
      simp only [List.getElem_take, namePath, List.getElem_map, NameFields.octets]
      exact congrArg (fun s : Str => s.bytes.val) (heq j hjh)
  rw [← ht, List.take_append_drop]

private theorem intersects_loop_runs (r : domain.Region) (p : domain.Pattern)
    (scopeDepth depth budget ids : Std.Usize)
    (hreach : Reaches p r.scope)
    (hsd : scopeDepth.val = r.scope.segments.val.length)
    (hd : depth.val = p.atoms.val.length)
    (hbud : budget.val = 65536 - PathBytes (namePath r.scope) -
      CompletionCost p.atoms.val r.scope.segments.val.length)
    (hids : ids.val = idCountFrom p.atoms.val r.scope.segments.val.length)
    (hvalidScope : ValidPrefixIDs p r.scope)
    (hvalidHoles : ValidHoles r.holes.val)
    (hroom : 2 * (1 + ids.val * r.holes.val.length) + budget.val + 3 < UScalarTy.Usize.size) :
    ∀ (rem : Nat) (nodes : Vec domain.RegionNode) (h : Std.Usize)
      (_hrem : r.holes.val.length - h.val = rem)
      (hle : h.val ≤ r.holes.val.length),
      NodesWF nodes.val ids.val →
      UniqueParent nodes.val →
      nodes.val.length ≤ 1 + ids.val * h.val →
      (∀ j (hj : j < h.val), ¬ (namePath (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle)) <+:
        namePath r.scope)) →
      (∀ labels, labels.length = ids.val → (∀ bs ∈ labels, OpenID bs) →
        sumCost labels ≤ budget.val →
        (PrefixCovered nodes.val 0 labels ↔
          ∃ j, ∃ (hj : j < h.val),
            namePath (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle)) <+:
              namePath r.scope ++
                spliceAtoms (p.atoms.val.drop r.scope.segments.val.length) labels)) →
      (∀ j (hj : j < h.val)
        (hgt : r.scope.segments.val.length < (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle)).segments.val.length),
        (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle)).segments.val.length ≤ p.atoms.val.length →
        (∀ i (hi : i < r.scope.segments.val.length),
          r.scope.segments.val[i]'hi =
            (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle)).segments.val[i]'(Nat.lt_trans hi hgt)) →
        HoleCompatible p (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle))
          r.scope.segments.val.length (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle)).segments.val.length →
        0 < idCountRange p.atoms.val r.scope.segments.val.length
          (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle)).segments.val.length) →
      ∃ steps b,
        steps ≤ rem + 1 ∧
        Runs (fun (nd, hh) =>
            domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth budget ids nd hh)
          (nodes, h) steps (Result.ok b) ∧
        (b = true ↔ Intersects r p) := by
  have hcle : r.scope.segments.val.length ≤ p.atoms.val.length := hreach.2.2.1.1
  have hbudFit : budget.val + 1 < UScalarTy.Usize.size := by omega
  have hidsBound : ids.val < UScalarTy.Usize.size := by
    have := p.atoms.bound
    have := idCountRange_le_idCountFrom p.atoms.val 0 0 (Nat.le_refl _)
    have hle : idCountFrom p.atoms.val r.scope.segments.val.length ≤ p.atoms.val.length :=
      Nat.le_trans (countIDs_le_length _) (by simp)
    omega
  intro rem
  induction rem with
  | zero =>
    intro nodes h hrem hle wf uniq hnodesLen hnoAnc hcov hnoZero
    have hhEq : h.val = r.holes.val.length := by omega
    have notlt : ¬ h < alloc.vec.Vec.len r.holes := by
      change ¬ h.val < (alloc.vec.Vec.len r.holes).val
      rw [alloc.vec.Vec.len_val]; omega
    by_cases hids0 : ids.val = 0
    · have hidsEq0 : ids = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj hids0
      have body : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
          budget ids nodes h = Result.ok (ControlFlow.done true) := by
        unfold domain.Region.intersects_loop.body
        dsimp only
        simp only [notlt, ite_false, hidsEq0, ite_true]
      refine ⟨1, true, Nat.le_refl _, .done body, ?_⟩
      simp only [true_iff]
      obtain ⟨hreal, hxs, hbx⟩ := splice_realizes_bounded p r.scope [] hreach hvalidScope
        (by rw [← hids, hids0]; rfl) (by simp) (by simp [sumCost])
      refine ⟨_, hreal, hxs, hbx, ?_⟩
      intro hole hmem hcovHole
      obtain ⟨j, hj, hjEq⟩ := mem_iff_exists_getElem?.mp hmem
      have hget : r.holes.val[j]'hj = hole := getElem_of_opt hjEq hj
      have hjh : j < h.val := by omega
      by_cases hsd' : hole.segments.val.length ≤ r.scope.segments.val.length
      · have hcp := hole_common_prefix_of_cover r.scope hole hole.segments.val.length hsd' (Nat.le_refl _) hxs hcovHole
        have : namePath hole <+: namePath r.scope := common_prefix_imp_prefix r.scope hole hsd' hcp
        exact hnoAnc j hjh (by rwa [hget])
      · by_cases hhd' : hole.segments.val.length ≤ p.atoms.val.length
        · have hgt : r.scope.segments.val.length < hole.segments.val.length := by omega
          have hcp := hole_common_prefix_of_cover r.scope hole r.scope.segments.val.length (Nat.le_refl _) (by omega) hxs hcovHole
          have hcomp := hole_compat_of_cover p r.scope hole (by omega) hhd' hreal hcovHole
          have hpos := hnoZero j hjh (by rwa [hget]) (by rwa [hget])
            (by simpa [hget] using hcp) (by simpa [hget] using hcomp)
          have hleIds := idCountRange_le_idCountFrom p.atoms.val r.scope.segments.val.length hole.segments.val.length (by omega)
          rw [hget] at hpos; omega
        · have hlen1 := hcovHole.length_le
          have hlen2 := hreal.1
          rw [← hlen2] at hlen1
          have : (namePath hole).length = hole.segments.val.length := List.length_map ..
          omega
    · have hidsNe : ids ≠ (⟨0, by decide⟩ : Std.Usize) := fun eq => hids0 (congrArg UScalar.val eq)
      have hmul : ids.val * h.val ≤ ids.val * r.holes.val.length := Nat.mul_le_mul_left ids.val hle
      have hroomNode : ∀ i (hi : i < nodes.val.length),
          (nodes.val[i]'hi).children.val.length + budget.val + 3 < UScalarTy.Usize.size := by
        intro i hi
        have := children_length_le_nodes wf uniq i hi
        omega
      have hnodeRoom : 2 * nodes.val.length + 2 < UScalarTy.Usize.size := by omega
      obtain ⟨cost, hcost, _, hcostIff⟩ := completion_cost_spec nodes budget ids wf hbudFit hroomNode hnodeRoom
      have body : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
          budget ids nodes h = Result.ok (ControlFlow.done (decide (cost ≤ budget))) := by
        unfold domain.Region.intersects_loop.body
        dsimp only
        simp only [notlt, ite_false, hidsNe, alloc.vec.Vec.deref_eq, hcost, bind_ok]
      refine ⟨1, decide (cost ≤ budget), Nat.le_refl _, .done body, ?_⟩
      simp only [decide_eq_true_eq]
      change cost.val ≤ budget.val ↔ Intersects r p
      rw [hcostIff budget.val (Nat.le_refl _)]
      constructor
      · rintro ⟨labels, hll, hopen, havoid, hsc⟩
        obtain ⟨hreal, hxs, hbx⟩ := splice_realizes_bounded p r.scope labels hreach hvalidScope
          (by rw [hll, hids]) hopen (by rwa [← hbud])
        refine ⟨_, hreal, hxs, hbx, ?_⟩
        intro hole hmem hcovHole
        obtain ⟨j, hj, hjEq⟩ := mem_iff_exists_getElem?.mp hmem
        have hget : r.holes.val[j]'hj = hole := getElem_of_opt hjEq hj
        have hpc := (hcov labels hll hopen hsc).mpr ⟨j, by omega, by rwa [hget]⟩
        exact (runAvoid_iff_not_prefixCovered wf labels 0 wf.1).mp havoid hpc
      · rintro ⟨x, hreal, hxs, hbx, hnoHole⟩
        obtain ⟨labels, hll, hopen, hxEq, hsc⟩ := realizes_to_splice p r.scope x hreach hreal hxs hbx
        have hll' : labels.length = ids.val := by rw [hll, hids]
        have hsc' : sumCost labels ≤ budget.val := by rwa [hbud]
        refine ⟨labels, hll', hopen, (runAvoid_iff_not_prefixCovered wf labels 0 wf.1).mpr ?_, hsc'⟩
        intro hpc
        obtain ⟨j, hj, hcj⟩ := (hcov labels hll' hopen hsc').mp hpc
        rw [← hxEq] at hcj
        exact hnoHole _ (List.getElem_mem (Nat.lt_of_lt_of_le hj hle)) hcj
  | succ rem ih =>
    intro nodes h hrem hle wf uniq hnodesLen hnoAnc hcov hnoZero
    have hhLt : h.val < r.holes.val.length := by omega
    have testH : h < alloc.vec.Vec.len r.holes := by
      change h.val < (alloc.vec.Vec.len r.holes).val
      rw [alloc.vec.Vec.len_val]; exact hhLt
    let hole := r.holes.val[h.val]'hhLt
    have indexHole : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Name) r.holes h =
        Result.ok hole := vec_index_of_lt r.holes h hhLt
    have hRoomH : h.val + 1 < UScalarTy.Usize.size := by have := r.holes.bound; omega
    let h1 : Std.Usize := ⟨h.val + 1, hRoomH⟩
    have h1Val : h1.val = h.val + 1 := rfl
    have incH : h + (⟨1, by decide⟩ : Std.Usize) = Result.ok h1 := UScalar.add_eq_ok_iff.mpr rfl
    have hle1 : h1.val ≤ r.holes.val.length := by rw [h1Val]; omega
    have hrem1 : r.holes.val.length - h1.val = rem := by rw [h1Val]; omega
    let holeDepth : Std.Usize := Slice.len hole.segments
    have hhdVal : holeDepth.val = hole.segments.val.length := Slice.len_val _
    have liftCont (nodes' : Vec domain.RegionNode)
        (hbody : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
          budget ids nodes h = Result.ok (ControlFlow.cont (nodes', h1)))
        (hnodesLen' : nodes'.val.length ≤ 1 + ids.val * h1.val)
        (wf' : NodesWF nodes'.val ids.val)
        (uniq' : UniqueParent nodes'.val)
        (hnoAnc' : ∀ j (hj : j < h1.val), ¬ (namePath (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle1)) <+:
          namePath r.scope))
        (hcov' : ∀ labels, labels.length = ids.val → (∀ bs ∈ labels, OpenID bs) →
          sumCost labels ≤ budget.val →
          (PrefixCovered nodes'.val 0 labels ↔
            ∃ j, ∃ (hj : j < h1.val),
              namePath (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle1)) <+:
                namePath r.scope ++
                  spliceAtoms (p.atoms.val.drop r.scope.segments.val.length) labels))
        (hnoZero' : ∀ j (hj : j < h1.val)
          (hgt : r.scope.segments.val.length < (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle1)).segments.val.length),
          (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle1)).segments.val.length ≤ p.atoms.val.length →
          (∀ i (hi : i < r.scope.segments.val.length),
            r.scope.segments.val[i]'hi =
              (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle1)).segments.val[i]'(Nat.lt_trans hi hgt)) →
          HoleCompatible p (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle1))
            r.scope.segments.val.length (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle1)).segments.val.length →
          0 < idCountRange p.atoms.val r.scope.segments.val.length
            (r.holes.val[j]'(Nat.lt_of_lt_of_le hj hle1)).segments.val.length) :
        ∃ steps b, steps ≤ rem + 1 + 1 ∧
          Runs (fun (nd, hh) =>
              domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth budget ids nd hh)
            (nodes, h) steps (Result.ok b) ∧ (b = true ↔ Intersects r p) := by
      obtain ⟨steps, b, hst, hrun, hiff⟩ := ih nodes' h1 hrem1 hle1 wf' uniq' hnodesLen' hnoAnc' hcov' hnoZero'
      exact ⟨steps + 1, b, Nat.succ_le_succ hst, .cont hbody hrun, hiff⟩
    have skipHole (hbody : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
          budget ids nodes h = Result.ok (ControlFlow.cont (nodes, h1)))
        (hnoAncH : ¬ (namePath hole <+: namePath r.scope))
        (hnoCover : ∀ labels, labels.length = ids.val → (∀ bs ∈ labels, OpenID bs) →
          sumCost labels ≤ budget.val →
          ¬ (namePath hole <+: namePath r.scope ++
            spliceAtoms (p.atoms.val.drop r.scope.segments.val.length) labels))
        (hnoZeroH : ∀ (hgt : r.scope.segments.val.length < hole.segments.val.length),
          hole.segments.val.length ≤ p.atoms.val.length →
          (∀ i (hi : i < r.scope.segments.val.length),
            r.scope.segments.val[i]'hi = hole.segments.val[i]'(Nat.lt_trans hi hgt)) →
          HoleCompatible p hole r.scope.segments.val.length hole.segments.val.length →
          0 < idCountRange p.atoms.val r.scope.segments.val.length hole.segments.val.length) :
        ∃ steps b, steps ≤ rem + 1 + 1 ∧
          Runs (fun (nd, hh) =>
              domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth budget ids nd hh)
            (nodes, h) steps (Result.ok b) ∧ (b = true ↔ Intersects r p) := by
      refine liftCont nodes hbody (by rw [h1Val, Nat.mul_succ]; omega) wf uniq ?_ ?_ ?_
      · intro j hj
        by_cases hjh : j < h.val
        · exact hnoAnc j hjh
        · have heq : j = h.val := by rw [h1Val] at hj; omega
          subst heq; exact hnoAncH
      · intro labels hll hopen hsc
        rw [hcov labels hll hopen hsc]
        constructor
        · rintro ⟨j, hj, hcj⟩; exact ⟨j, by rw [h1Val]; omega, hcj⟩
        · rintro ⟨j, hj, hcj⟩
          by_cases hjh : j < h.val
          · exact ⟨j, hjh, hcj⟩
          · have heq : j = h.val := by rw [h1Val] at hj; omega
            subst heq; exact (hnoCover labels hll hopen hsc hcj).elim
      · intro j hj
        by_cases hjh : j < h.val
        · exact hnoZero j hjh
        · have heq : j = h.val := by rw [h1Val] at hj; omega
          subst heq; exact hnoZeroH
    by_cases hleSD : holeDepth.val ≤ scopeDepth.val
    · have hleSD' : hole.segments.val.length ≤ r.scope.segments.val.length := by rw [← hhdVal, ← hsd]; exact hleSD
      obtain ⟨cp, hcp, hcpIff⟩ := common_prefix_spec r.scope hole holeDepth (by omega) (by rw [hhdVal])
      cases hcpB : cp
      · subst hcpB
        have hbody : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
            budget ids nodes h = Result.ok (ControlFlow.cont (nodes, h1)) := by
          have hsegsH : name.Name.impl.segments hole = Result.ok hole.segments := rfl
          unfold domain.Region.intersects_loop.body
          rw [ite_eq_left testH]; dsimp only
          rw [indexHole, bind_ok, incH, bind_ok, hsegsH, bind_ok]
          change (if holeDepth <= scopeDepth then _ else _) = _
          rw [ite_eq_left (show holeDepth <= scopeDepth from hleSD), hcp, bind_ok, ite_eq_right Bool.false_ne_true]
        have hne : ¬ (namePath hole <+: namePath r.scope) := by
          intro hpr
          have hcpT := hole_common_prefix_of_cover r.scope hole holeDepth.val (by omega) (by rw [hhdVal])
            (List.prefix_refl _) hpr
          exact Bool.false_ne_true (hcpIff.mpr hcpT)
        exact skipHole hbody hne
          (fun _ _ _ _ hpr => by
            have hcpT := hole_common_prefix_of_cover r.scope hole holeDepth.val (by omega) (by rw [hhdVal])
              ⟨_, rfl⟩ hpr
            exact Bool.false_ne_true (hcpIff.mpr hcpT))
          (fun hgt => absurd hgt (by omega))
      · subst hcpB
        have hbody : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
            budget ids nodes h = Result.ok (ControlFlow.done false) := by
          have hsegsH : name.Name.impl.segments hole = Result.ok hole.segments := rfl
          unfold domain.Region.intersects_loop.body
          rw [ite_eq_left testH]; dsimp only
          rw [indexHole, bind_ok, incH, bind_ok, hsegsH, bind_ok]
          change (if holeDepth <= scopeDepth then _ else _) = _
          rw [ite_eq_left (show holeDepth <= scopeDepth from hleSD), hcp, bind_ok, ite_eq_left rfl]
        refine ⟨1, false, by omega, .done hbody, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨x, _, hxs, _, hnoHole⟩
        exact hnoHole hole (List.getElem_mem hhLt)
          ((common_prefix_imp_prefix r.scope hole hleSD' (fun i hi => hcpIff.mp rfl i (hhdVal.symm ▸ hi))).trans hxs)
    · have hgtSD : r.scope.segments.val.length < hole.segments.val.length := by rw [← hsd, ← hhdVal]; omega
      have hnotAnc : ¬ (namePath hole <+: namePath r.scope) := by
        intro hpr; have := hpr.length_le; simp [namePath] at this; omega
      by_cases hleD : holeDepth.val ≤ depth.val
      · have hleD' : hole.segments.val.length ≤ p.atoms.val.length := by rw [← hhdVal, ← hd]; exact hleD
        obtain ⟨cp, hcp, hcpIff⟩ := common_prefix_spec r.scope hole scopeDepth (by omega) (by omega)
        cases hcpB : cp
        · subst hcpB
          have hbody : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
              budget ids nodes h = Result.ok (ControlFlow.cont (nodes, h1)) := by
            have hsegsH : name.Name.impl.segments hole = Result.ok hole.segments := rfl
            unfold domain.Region.intersects_loop.body
            rw [ite_eq_left testH]; dsimp only
            rw [indexHole, bind_ok, incH, bind_ok, hsegsH, bind_ok]
            change (if holeDepth <= scopeDepth then _ else _) = _
            rw [ite_eq_right (show ¬ holeDepth <= scopeDepth from hleSD), ite_eq_left (show holeDepth <= depth from hleD),
              hcp, bind_ok, ite_eq_right Bool.false_ne_true]
          exact skipHole hbody hnotAnc
            (fun _ _ _ _ hpr => by
              have hcpT := hole_common_prefix_of_cover r.scope hole scopeDepth.val (by omega) (by omega)
                ⟨_, rfl⟩ hpr
              exact Bool.false_ne_true (hcpIff.mpr hcpT))
            (fun _ _ hpr _ => absurd (hcpIff.mpr (fun i hi => hpr i (hsd ▸ hi))) Bool.false_ne_true)
        · subst hcpB
          have hcpProp : ∀ i (hi : i < r.scope.segments.val.length),
              r.scope.segments.val[i]'hi = hole.segments.val[i]'(Nat.lt_trans hi hgtSD) :=
            fun i hi => hcpIff.mp rfl i (hsd ▸ hi)
          obtain ⟨comp, hcomp, hcompIff⟩ := hole_pattern_compatible_spec p hole scopeDepth holeDepth
            (by omega) (by omega) (by rw [hhdVal])
          cases hcompB : comp
          · subst hcompB
            have hbody : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
                budget ids nodes h = Result.ok (ControlFlow.cont (nodes, h1)) := by
              have hsegsH : name.Name.impl.segments hole = Result.ok hole.segments := rfl
              unfold domain.Region.intersects_loop.body
              rw [ite_eq_left testH]; dsimp only
              rw [indexHole, bind_ok, incH, bind_ok, hsegsH, bind_ok]
              change (if holeDepth <= scopeDepth then _ else _) = _
              rw [ite_eq_right (show ¬ holeDepth <= scopeDepth from hleSD), ite_eq_left (show holeDepth <= depth from hleD),
                hcp, bind_ok, ite_eq_left rfl, hcomp, bind_ok, ite_eq_right Bool.false_ne_true]
            have hnotCompat : ¬ HoleCompatible p hole r.scope.segments.val.length hole.segments.val.length := by
              intro hc; exact Bool.false_ne_true (hcompIff.mpr (by simpa [hsd, hhdVal] using hc))
            exact skipHole hbody hnotAnc
              (fun labels hll hopen hsc hpr => by
                obtain ⟨hreal, _, _⟩ := splice_realizes_bounded p r.scope labels hreach hvalidScope
                  (by rw [hll, hids]) hopen (by rwa [← hbud])
                exact hnotCompat (hole_compat_of_cover p r.scope hole (by omega) hleD' hreal hpr))
              (fun _ _ _ hc => (hnotCompat hc).elim)
          · subst hcompB
            have hcompProp : HoleCompatible p hole r.scope.segments.val.length hole.segments.val.length := by
              simpa [hsd, hhdVal] using hcompIff.mp rfl
            obtain ⟨fixedIds, hfid, hfidVal⟩ := hole_id_count_spec p scopeDepth holeDepth (by omega) (by omega)
            have hfidVal' : fixedIds.val = idCountRange p.atoms.val r.scope.segments.val.length hole.segments.val.length := by
              simpa [hsd, hhdVal] using hfidVal
            by_cases hfid0 : fixedIds.val = 0
            · have hfidEq0 : fixedIds = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj hfid0
              have hbody : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
                  budget ids nodes h = Result.ok (ControlFlow.done false) := by
                have hsegsH : name.Name.impl.segments hole = Result.ok hole.segments := rfl
                unfold domain.Region.intersects_loop.body
                rw [ite_eq_left testH]; dsimp only
                rw [indexHole, bind_ok, incH, bind_ok, hsegsH, bind_ok]
                change (if holeDepth <= scopeDepth then _ else _) = _
                rw [ite_eq_right (show ¬ holeDepth <= scopeDepth from hleSD), ite_eq_left (show holeDepth <= depth from hleD),
                  hcp, bind_ok, ite_eq_left rfl, hcomp, bind_ok, ite_eq_left rfl, hfid, bind_ok, hfidEq0, ite_eq_left rfl]
              refine ⟨1, false, by omega, .done hbody, ?_⟩
              simp only [Bool.false_eq_true, false_iff]
              rintro ⟨x, hreal, hxs, _, hnoHole⟩
              exact hnoHole hole (List.getElem_mem hhLt)
                (hole_zero_ids_covers_all p r.scope hole (by omega) hleD' hcpProp hcompProp (by omega) hreal hxs)
            · have hfidNe0 : fixedIds ≠ (⟨0, by decide⟩ : Std.Usize) := fun eq => hfid0 (congrArg UScalar.val eq)
              have hnonempty : ∀ j (_hj : j < holeDepth.val), scopeDepth.val ≤ j →
                  match p.atoms.val[j]? with
                  | some (.Id _) => ∀ seg, hole.segments.val[j]? = some seg → seg.bytes.val ≠ []
                  | _ => True := by
                intro j hj hlo
                have hfa := hcompProp.2.2.2 j (by omega) (by omega)
                cases ha : p.atoms.val[j]? with
                | none => trivial
                | some a =>
                  cases a with
                  | Literal _ => trivial
                  | Id _ =>
                    simp only [ha] at hfa
                    obtain ⟨seg, hsEq, hsNe⟩ := hfa
                    intro seg' hs'; rwa [Option.some.inj (hs'.symm.trans hsEq)]
              obtain ⟨hcost, hhc, hhcVal⟩ := hole_cost_spec p hole scopeDepth holeDepth budget
                (by omega) (by omega) (by rw [hhdVal]) hbudFit hnonempty
              have hnoZeroH : ∀ (hgt : r.scope.segments.val.length < hole.segments.val.length),
                  hole.segments.val.length ≤ p.atoms.val.length →
                  (∀ i (hi : i < r.scope.segments.val.length),
                    r.scope.segments.val[i]'hi = hole.segments.val[i]'(Nat.lt_trans hi hgt)) →
                  HoleCompatible p hole r.scope.segments.val.length hole.segments.val.length →
                  0 < idCountRange p.atoms.val r.scope.segments.val.length hole.segments.val.length :=
                fun _ _ _ _ => by omega
              by_cases hcostOk : hcost.val ≤ budget.val
              · have hfidLeIds : idCountRange p.atoms.val scopeDepth.val holeDepth.val ≤ ids.val := by
                  rw [hsd, hhdVal, hids]; exact idCountRange_le_idCountFrom _ _ _ (by omega)
                have hmul : ids.val * h.val ≤ ids.val * r.holes.val.length := Nat.mul_le_mul_left ids.val hle
                have hidsLe : ids.val ≤ ids.val * r.holes.val.length := by
                  have hpos : 1 ≤ r.holes.val.length := by omega
                  calc ids.val = ids.val * 1 := (Nat.mul_one _).symm
                    _ ≤ ids.val * r.holes.val.length := Nat.mul_le_mul_left ids.val hpos
                have hadd : ids.val * h.val + ids.val ≤ ids.val * r.holes.val.length := by
                  calc ids.val * h.val + ids.val = ids.val * (h.val + 1) := by rw [Nat.mul_succ]
                    _ ≤ ids.val * r.holes.val.length := Nat.mul_le_mul_left ids.val (by omega)
                have hroomCh : ∀ k (hk : k < nodes.val.length),
                    (nodes.val[k]'hk).children.val.length +
                      idCountRange p.atoms.val scopeDepth.val holeDepth.val + 1 < UScalarTy.Usize.size := by
                  intro k hk; have := children_length_le_nodes wf uniq k hk; omega
                obtain ⟨nodes1, hinsert, wf1, uniq1, hlen1, hcov1⟩ :=
                  insert_hole_prefix_spec nodes p hole scopeDepth holeDepth ids
                    (by omega) (by omega) (by rw [hhdVal]) hfidLeIds hidsBound
                    (fun j hj => hvalidHoles hole (List.getElem_mem hhLt) (hole.segments.val[j]'(by omega))
                      (List.getElem_mem (by omega)))
                    wf uniq (by omega) hroomCh
                have hbody : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
                    budget ids nodes h = Result.ok (ControlFlow.cont (nodes1, h1)) := by
                  have hsegsH : name.Name.impl.segments hole = Result.ok hole.segments := rfl
                  unfold domain.Region.intersects_loop.body
                  rw [ite_eq_left testH]; dsimp only
                  rw [indexHole, bind_ok, incH, bind_ok, hsegsH, bind_ok]
                  change (if holeDepth <= scopeDepth then _ else _) = _
                  rw [ite_eq_right (show ¬ holeDepth <= scopeDepth from hleSD), ite_eq_left (show holeDepth <= depth from hleD),
                    hcp, bind_ok, ite_eq_left rfl, hcomp, bind_ok, ite_eq_left rfl, hfid, bind_ok, ite_eq_right hfidNe0,
                    hhc, bind_ok, ite_eq_left (show hcost <= budget from hcostOk), hinsert, bind_ok]
                refine liftCont nodes1 hbody (by rw [h1Val, Nat.mul_succ]; omega) wf1 uniq1 ?_ ?_ ?_
                · intro j hj
                  by_cases hjh : j < h.val
                  · exact hnoAnc j hjh
                  · have heq : j = h.val := by rw [h1Val] at hj; omega
                    subst heq; exact hnotAnc
                · intro labels hll hopen hsc
                  rw [hcov1 labels, hcov labels hll hopen hsc]
                  have hbr := hole_covered_iff_prefix p r.scope hole labels
                    (by omega) hleD' hcpProp hcompProp (by rw [hll, hids])
                  rw [hsd, hhdVal, hbr]
                  constructor
                  · rintro (⟨j, hj, hcj⟩ | hcj)
                    · exact ⟨j, by rw [h1Val]; omega, hcj⟩
                    · exact ⟨h.val, by rw [h1Val]; omega, hcj⟩
                  · rintro ⟨j, hj, hcj⟩
                    by_cases hjh : j < h.val
                    · exact .inl ⟨j, hjh, hcj⟩
                    · have heq : j = h.val := by rw [h1Val] at hj; omega
                      subst heq; exact .inr hcj
                · intro j hj
                  by_cases hjh : j < h.val
                  · exact hnoZero j hjh
                  · have heq : j = h.val := by rw [h1Val] at hj; omega
                    subst heq; exact hnoZeroH
              · have hcostGt : budget.val < holeCostRange p hole r.scope.segments.val.length hole.segments.val.length := by
                  rw [hhcVal] at hcostOk
                  rw [hsd, hhdVal] at hcostOk
                  split at hcostOk <;> omega
                have hbody : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
                    budget ids nodes h = Result.ok (ControlFlow.cont (nodes, h1)) := by
                  have hsegsH : name.Name.impl.segments hole = Result.ok hole.segments := rfl
                  unfold domain.Region.intersects_loop.body
                  rw [ite_eq_left testH]; dsimp only
                  rw [indexHole, bind_ok, incH, bind_ok, hsegsH, bind_ok]
                  change (if holeDepth <= scopeDepth then _ else _) = _
                  rw [ite_eq_right (show ¬ holeDepth <= scopeDepth from hleSD), ite_eq_left (show holeDepth <= depth from hleD),
                    hcp, bind_ok, ite_eq_left rfl, hcomp, bind_ok, ite_eq_left rfl, hfid, bind_ok, ite_eq_right hfidNe0,
                    hhc, bind_ok, ite_eq_right (show ¬ hcost <= budget from hcostOk)]
                exact skipHole hbody hnotAnc
                  (fun labels hll hopen hsc hcj => by
                    have hle := holeCostRange_le_sumCost_of_prefix p r.scope hole labels
                      (by omega) hleD' hcpProp hcompProp (by rw [hll, hids]) hcj
                    omega)
                  hnoZeroH
      · have hgtD : p.atoms.val.length < hole.segments.val.length := by rw [← hd, ← hhdVal]; omega
        have hbody : domain.Region.intersects_loop.body r.scope r.holes p.atoms scopeDepth depth
            budget ids nodes h = Result.ok (ControlFlow.cont (nodes, h1)) := by
          have hsegsH : name.Name.impl.segments hole = Result.ok hole.segments := rfl
          unfold domain.Region.intersects_loop.body
          rw [ite_eq_left testH]; dsimp only
          rw [indexHole, bind_ok, incH, bind_ok, hsegsH, bind_ok]
          change (if holeDepth <= scopeDepth then _ else _) = _
          rw [ite_eq_right (show ¬ holeDepth <= scopeDepth from hleSD), ite_eq_right (show ¬ holeDepth <= depth from hleD)]
        exact skipHole hbody hnotAnc
          (fun labels hll _ _ hpr => by
            have hl := hpr.length_le
            have hll' : labels.length = countIDs (p.atoms.val.drop r.scope.segments.val.length) := by rw [hll, hids]; rfl
            simp only [namePath, List.length_append, List.length_map, spliceAtoms_length _ _ hll', List.length_drop] at hl
            omega)
          (fun _ hle => absurd hle (by omega))

theorem intersects_total (r : domain.Region) (p : domain.Pattern)
    (hvalidScope : ValidPrefixIDs p r.scope)
    (hvalidHoles : ValidHoles r.holes.val)
    (hroom : 2 * (1 + 256 * r.holes.val.length) + 65540 < UScalarTy.Usize.size) :
    ∃ b, domain.Region.intersects r p = .ok b ∧ (b = true ↔ Intersects r p) := by
  obtain ⟨possible, budget, ids, hcb, hpIff, hvals⟩ := completion_budget_spec p r.scope
  by_cases hr : Reaches p r.scope
  · have hpT : possible = true := hpIff.mpr hr
    subst hpT
    obtain ⟨hbud, hids⟩ := hvals rfl
    have hidsLe : ids.val ≤ 256 := by
      have := hr.1
      have : idCountFrom p.atoms.val r.scope.segments.val.length ≤ p.atoms.val.length :=
        Nat.le_trans (countIDs_le_length _) (by simp)
      omega
    have hbudLe : budget.val ≤ 65536 := by omega
    have hroom' : 2 * (1 + ids.val * r.holes.val.length) + budget.val + 3 < UScalarTy.Usize.size := by
      have := Nat.mul_le_mul_right r.holes.val.length hidsLe
      omega
    let root : domain.RegionNode :=
      { depth := (⟨0, by decide⟩ : Std.Usize), children := alloc.vec.Vec.new domain.RegionEdge, terminal := false }
    let nodes0 : Vec domain.RegionNode := ⟨[root], by show 1 < 18446744073709551616; omega⟩
    have pushRoot : alloc.vec.Vec.push (alloc.vec.Vec.new domain.RegionNode) root = Result.ok nodes0 :=
      alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    have wf0 : NodesWF nodes0.val ids.val := by
      refine ⟨Nat.zero_lt_succ 0, ⟨root, rfl, rfl⟩, ?_⟩
      intro i hi
      have : i = 0 := by simp [nodes0] at hi; omega
      subst this
      exact ⟨Nat.zero_le _, trivial, by intro e he; simp [nodes0, root] at he⟩
    have uniq0 : UniqueParent nodes0.val := by
      intro i hpos hlt; simp [nodes0] at hlt; omega
    obtain ⟨steps, b, hst, hrun, hiff⟩ := intersects_loop_runs r p (Slice.len r.scope.segments)
      (alloc.vec.Vec.len p.atoms) budget ids hr (Slice.len_val _) (alloc.vec.Vec.len_val _)
      hbud hids hvalidScope hvalidHoles hroom' r.holes.val.length nodes0 ⟨0, by decide⟩
      (by simp) (by simp) wf0 uniq0 (by simp [nodes0]) (by simp)
      (fun labels _ _ _ => by cases labels <;> simp [PrefixCovered, nodes0, root]) (by simp)
    have hbound : steps ≤ LoopBound.steps (nodes0, (⟨0, by decide⟩ : Std.Usize)) := by
      change steps ≤ UScalarTy.Usize.size - 0
      omega
    refine ⟨b, ?_, hiff⟩
    unfold domain.Region.intersects
    have hsegsS : name.Name.impl.segments r.scope = Result.ok r.scope.segments := rfl
    rw [hsegsS, bind_ok, hcb, bind_ok]
    dsimp only
    rw [ite_eq_left rfl]
    rw [show alloc.vec.Vec.push (alloc.vec.Vec.new domain.RegionNode) root = Result.ok nodes0 from pushRoot, bind_ok]
    exact hrun.iterate_eq hbound
  · have hpF : possible = false := by cases possible <;> simp_all
    subst hpF
    refine ⟨false, ?_, ?_⟩
    · simp only [domain.Region.intersects, show name.Name.impl.segments r.scope = Result.ok r.scope.segments from rfl,
        hcb, bind_ok, Bool.false_eq_true, ite_false]
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨x, hreal, hxs, hbx, _⟩
      exact hr ((reaches_with_valid_ids_iff_realizes p r.scope).mpr ⟨x, hreal, hxs, hbx⟩).1

#print axioms intersects_total

end AuthzProof.Region
