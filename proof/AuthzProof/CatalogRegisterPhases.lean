module
public import AuthzProof.CatalogInterpret
public import AuthzProof.Symbol
public import AuthzProof.Service

/-!
# Registration phase laws

Independent relational specifications and exactness proofs for the generated
descriptor-registration helpers.  All statements concern the unedited
translated definitions in `Generated.lean`; the relations below are
specification-level predicates, not replacements for the algorithms.

Capacity premises are explicit where the bounded model can fail an allocation
or integer increment on an out-of-range live vector.
-/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.CatalogRegisterPhases

open AuthzProof.CatalogInterpret

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

private abbrev u8 (n : Nat) (h : n < UScalarTy.U8.size := by decide) : Std.U8 := ⟨n, h⟩

private theorem u8_le_iff (n : Nat) (h : n < UScalarTy.U8.size) (b : Std.U8) :
    ((⟨n, h⟩ : Std.U8) ≤ b) ↔ n ≤ b.val := by
  simpa using (AuthzProof.Primitives.uscalar_le_iff (⟨n, h⟩ : Std.U8) b)

private theorem first_true_of_letter {b : Std.U8} (hL : AuthzProof.Symbol.Letter b) :
    (if (u8 97 <= b) then
      if b <= u8 122 then Result.ok true
      else if u8 65 <= b then
        if b <= u8 90 then Result.ok true
        else Result.ok (b = u8 95)
      else Result.ok (b = u8 95)
     else if u8 65 <= b then
       if b <= u8 90 then Result.ok true
       else Result.ok (b = u8 95)
     else Result.ok (b = u8 95)) = Result.ok true := by
  unfold AuthzProof.Symbol.Letter at hL
  rcases hL with hA | hBC
  · obtain ⟨h65, h90⟩ := hA
    have hnot97 : ¬ (u8 97 <= b) := by
      intro hh; have := (u8_le_iff 97 (by decide) b).mp hh; omega
    have h65' : u8 65 <= b := (u8_le_iff 65 (by decide) b).mpr h65
    have h90' : b <= u8 90 := (AuthzProof.Primitives.uscalar_le_iff b (u8 90)).mpr h90
    simp [hnot97, h65', h90']
  · rcases hBC with hB | h95
    · obtain ⟨h97, h122⟩ := hB
      have h97' : u8 97 <= b := (u8_le_iff 97 (by decide) b).mpr h97
      have h122' : b <= u8 122 := (AuthzProof.Primitives.uscalar_le_iff b (u8 122)).mpr h122
      simp [h97', h122']
    · have h95' : b = u8 95 := UScalar.val_inj h95
      simp [h95']

private theorem first_false_of_not_letter {b : Std.U8} (hnot : ¬ AuthzProof.Symbol.Letter b) :
    let first := if (u8 97 <= b) then
      if b <= u8 122 then true
      else if u8 65 <= b then
        if b <= u8 90 then true
        else decide (b = u8 95)
      else decide (b = u8 95)
     else if u8 65 <= b then
       if b <= u8 90 then true
       else decide (b = u8 95)
     else decide (b = u8 95)
    first = false := by
  unfold AuthzProof.Symbol.Letter at hnot
  by_cases h97 : (u8 97 <= b)
  · have h97n : 97 ≤ b.val := by simpa using (u8_le_iff 97 (by decide) b).mp h97
    have hnot122 : ¬ (b <= u8 122) := by
      intro hle
      have h122n : b.val ≤ 122 := by simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 122)).mp hle
      exact hnot (Or.inr (Or.inl ⟨h97n, h122n⟩))
    by_cases h65 : (u8 65 <= b)
    · have h65n : 65 ≤ b.val := by simpa using (u8_le_iff 65 (by decide) b).mp h65
      have hnot90 : ¬ (b <= u8 90) := by
        intro hle
        have h90n : b.val ≤ 90 := by simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 90)).mp hle
        exact hnot (Or.inl ⟨h65n, h90n⟩)
      have hneq95 : ¬ (b = u8 95) := by
        intro heq
        exact hnot (Or.inr (Or.inr (congrArg UScalar.val heq)))
      simp [h97, hnot122, h65, hnot90, hneq95]
    · have hneq95 : ¬ (b = u8 95) := by
        intro heq
        have hv := congrArg UScalar.val heq
        simp at hv
        omega
      simp [h97, hnot122, h65, hneq95]
  · by_cases h65 : (u8 65 <= b)
    · have h65n : 65 ≤ b.val := by simpa using (u8_le_iff 65 (by decide) b).mp h65
      have hnot90 : ¬ (b <= u8 90) := by
        intro hle
        have h90n : b.val ≤ 90 := by simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 90)).mp hle
        exact hnot (Or.inl ⟨h65n, h90n⟩)
      have hneq95 : ¬ (b = u8 95) := by
        intro heq
        exact hnot (Or.inr (Or.inr (congrArg UScalar.val heq)))
      simp [h97, h65, hnot90, hneq95]
    · have hneq95 : ¬ (b = u8 95) := by
        intro heq
        exact hnot (Or.inr (Or.inr (congrArg UScalar.val heq)))
      simp [h97, h65, hneq95]

-- ---------------------------------------------------------------------------
-- `valid_field_identifier`: single-component identifier grammar.

private theorem valid_field_body_done (bytes : Slice Std.U8) (i next : Std.Usize)
    (hltVec : i < Slice.len bytes)
    (hne0 : ¬ (i = (⟨0, by decide⟩ : Std.Usize)))
    (hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next)
    (b : Std.U8) (hidx : Slice.index_usize bytes i = Result.ok b)
    (hcont : ¬ (AuthzProof.Symbol.Letter b ∨ AuthzProof.Symbol.Digit b)) :
    descriptor.register.valid_field_identifier_loop.body bytes i = .ok (.done false) := by
  unfold descriptor.register.valid_field_identifier_loop.body
  have hnotL : ¬ AuthzProof.Symbol.Letter b := fun h => hcont (Or.inl h)
  have hnotD : ¬ AuthzProof.Symbol.Digit b := fun h => hcont (Or.inr h)
  unfold AuthzProof.Symbol.Letter at hnotL
  unfold AuthzProof.Symbol.Digit at hnotD
  by_cases h97 : 97 ≤ b.val
  · have h97u : u8 97 <= b := (u8_le_iff 97 (by decide) b).mpr h97
    have h122 : ¬ b ≤ u8 122 := by
      intro hle
      have h122n : b.val ≤ 122 := by
        simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 122)).mp hle
      exact hnotL (Or.inr (Or.inl ⟨h97, h122n⟩))
    have h65 : u8 65 <= b := by
      apply (u8_le_iff 65 (by decide) b).mpr
      omega
    have h90 : ¬ b ≤ u8 90 := by
      intro hle
      have h90n : b.val ≤ 90 := by
        simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 90)).mp hle
      exact hnotL (Or.inl ⟨by omega, h90n⟩)
    have h95 : ¬ b = u8 95 := by
      intro heq
      have hv := congrArg UScalar.val heq
      simp at hv
      omega
    have h48 : u8 48 <= b := by
      apply (u8_le_iff 48 (by decide) b).mpr
      omega
    have h57 : ¬ b ≤ u8 57 := by
      intro hle
      have h57n : b.val ≤ 57 := by
        simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 57)).mp hle
      exact hnotD ⟨by omega, h57n⟩
    simp [hltVec, hidx, hne0, hinc, h97u, h122, h65, h90, h95, h48, h57]
  · have hnot97u : ¬ u8 97 <= b := by
      intro hh
      have hh' : 97 ≤ b.val := by simpa using (u8_le_iff 97 (by decide) b).mp hh
      omega
    by_cases h65 : 65 ≤ b.val
    · have h65u : u8 65 <= b := (u8_le_iff 65 (by decide) b).mpr h65
      have h90 : ¬ b ≤ u8 90 := by
        intro hle
        have h90n : b.val ≤ 90 := by
          simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 90)).mp hle
        exact hnotL (Or.inl ⟨h65, h90n⟩)
      have h95 : ¬ b = u8 95 := by
        intro heq
        apply hnotL
        right; right
        exact congrArg UScalar.val heq
      have h48 : u8 48 <= b := by
        apply (u8_le_iff 48 (by decide) b).mpr
        omega
      have h57 : ¬ b ≤ u8 57 := by
        intro hle
        have h57n : b.val ≤ 57 := by
          simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 57)).mp hle
        omega
      simp [hltVec, hidx, hne0, hinc, hnot97u, h65u, h90, h95, h48, h57]
    · have hnot65u : ¬ u8 65 <= b := by
        intro hh
        have hh' : 65 ≤ b.val := by simpa using (u8_le_iff 65 (by decide) b).mp hh
        omega
      by_cases h48 : 48 ≤ b.val
      · have h48u : u8 48 <= b := (u8_le_iff 48 (by decide) b).mpr h48
        have h57 : ¬ b ≤ u8 57 := by
          intro hle
          have h57n : b.val ≤ 57 := by
            simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 57)).mp hle
          exact hnotD ⟨h48, h57n⟩
        have h95 : ¬ b = u8 95 := by
          intro heq
          have hv := congrArg UScalar.val heq
          simp at hv
          omega
        simp [hltVec, hidx, hne0, hinc, hnot97u, hnot65u, h48u, h57, h95]
      · have hnot48u : ¬ u8 48 <= b := by
          intro hh
          have hh' : 48 ≤ b.val := by simpa using (u8_le_iff 48 (by decide) b).mp hh
          omega
        have h95 : ¬ b = u8 95 := by
          intro heq
          have hv := congrArg UScalar.val heq
          simp at hv
          omega
        simp [hltVec, hidx, hne0, hinc, hnot97u, hnot65u, hnot48u, h95]

private theorem valid_field_body_cont (bytes : Slice Std.U8) (i next : Std.Usize)
    (hltVec : i < Slice.len bytes)
    (hne0 : ¬ (i = (⟨0, by decide⟩ : Std.Usize)))
    (hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next)
    (b : Std.U8) (hidx : Slice.index_usize bytes i = Result.ok b)
    (hcont : AuthzProof.Symbol.Letter b ∨ AuthzProof.Symbol.Digit b) :
    descriptor.register.valid_field_identifier_loop.body bytes i = .ok (.cont next) := by
  unfold descriptor.register.valid_field_identifier_loop.body
  rcases hcont with hL | hD
  · unfold AuthzProof.Symbol.Letter at hL
    rcases hL with hA | hBC
    · obtain ⟨h65, h90⟩ := hA
      have hnot97 : ¬ (u8 97 <= b) := by
        intro hh; have := (u8_le_iff 97 (by decide) b).mp hh; omega
      have h65' : u8 65 <= b := (u8_le_iff 65 (by decide) b).mpr h65
      have h90' : b <= u8 90 := (AuthzProof.Primitives.uscalar_le_iff b (u8 90)).mpr h90
      simp [hltVec, hidx, hne0, hinc, h65', h90', hnot97]
    · rcases hBC with hB | h95
      · obtain ⟨h97, h122⟩ := hB
        have h97' : u8 97 <= b := (u8_le_iff 97 (by decide) b).mpr h97
        have h122' : b <= u8 122 := (AuthzProof.Primitives.uscalar_le_iff b (u8 122)).mpr h122
        simp [hltVec, hidx, hne0, hinc, h97', h122']
      · have h95' : b = u8 95 := UScalar.val_inj h95
        simp [hltVec, hidx, hne0, hinc, h95']
  · unfold AuthzProof.Symbol.Digit at hD
    obtain ⟨h48, h57⟩ := hD
    have hnot97 : ¬ (u8 97 <= b) := by
      intro hh
      have hh' : 97 ≤ b.val := by simpa using (u8_le_iff 97 (by decide) b).mp hh
      omega
    have hnot65 : ¬ (u8 65 <= b) := by
      intro hh
      have hh' : 65 ≤ b.val := by simpa using (u8_le_iff 65 (by decide) b).mp hh
      omega
    have h48' : u8 48 <= b := (u8_le_iff 48 (by decide) b).mpr h48
    have h57' : b <= u8 57 := (AuthzProof.Primitives.uscalar_le_iff b (u8 57)).mpr h57
    simp [hltVec, hidx, hne0, hinc, h48', h57', hnot97, hnot65]

private abbrev zeroU : Std.Usize := ⟨0, by decide⟩
private abbrev oneU : Std.Usize := ⟨1, by decide⟩

private theorem zero_add_one : zeroU + oneU = Result.ok oneU := by
  simpa [zeroU, oneU] using UScalar.add_of_lt zeroU oneU (by decide)

private theorem valid_field_body_zero_cont (bytes : Slice Std.U8)
    (hltVec : zeroU < Slice.len bytes)
    (b : Std.U8) (hidx : Slice.index_usize bytes zeroU = Result.ok b)
    (next : Std.Usize) (hinc : zeroU + oneU = Result.ok next)
    (hL : AuthzProof.Symbol.Letter b) :
    descriptor.register.valid_field_identifier_loop.body bytes zeroU =
      .ok (.cont next) := by
  unfold descriptor.register.valid_field_identifier_loop.body
  unfold AuthzProof.Symbol.Letter at hL
  rcases hL with hA | hBC
  · obtain ⟨h65, h90⟩ := hA
    have hnot97 : ¬ (u8 97 <= b) := by
      intro hh; have := (u8_le_iff 97 (by decide) b).mp hh; omega
    have h65' : u8 65 <= b := (u8_le_iff 65 (by decide) b).mpr h65
    have h90' : b <= u8 90 := (AuthzProof.Primitives.uscalar_le_iff b (u8 90)).mpr h90
    simp [hltVec, hidx, zeroU, hinc, h65', h90', hnot97]
  · rcases hBC with hB | h95
    · obtain ⟨h97, h122⟩ := hB
      have h97' : u8 97 <= b := (u8_le_iff 97 (by decide) b).mpr h97
      have h122' : b <= u8 122 := (AuthzProof.Primitives.uscalar_le_iff b (u8 122)).mpr h122
      simp [hltVec, hidx, zeroU, hinc, h97', h122']
    · have h95' : b = u8 95 := UScalar.val_inj h95
      simp [hltVec, hidx, zeroU, hinc, h95']

private theorem valid_field_body_zero_done (bytes : Slice Std.U8)
    (hltVec : zeroU < Slice.len bytes)
    (b : Std.U8) (hidx : Slice.index_usize bytes zeroU = Result.ok b)
    (hnotL : ¬ AuthzProof.Symbol.Letter b) :
    descriptor.register.valid_field_identifier_loop.body bytes zeroU =
      .ok (.done false) := by
  unfold descriptor.register.valid_field_identifier_loop.body
  unfold AuthzProof.Symbol.Letter at hnotL
  by_cases h97 : 97 ≤ b.val
  · have h97u : u8 97 <= b := (u8_le_iff 97 (by decide) b).mpr h97
    have h122 : ¬ b ≤ u8 122 := by
      intro hle
      have h122n : b.val ≤ 122 := by
        simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 122)).mp hle
      exact hnotL (Or.inr (Or.inl ⟨h97, h122n⟩))
    have h65 : u8 65 <= b := by
      apply (u8_le_iff 65 (by decide) b).mpr
      omega
    have h90 : ¬ b ≤ u8 90 := by
      intro hle
      have h90n : b.val ≤ 90 := by
        simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 90)).mp hle
      exact hnotL (Or.inl ⟨by omega, h90n⟩)
    have h95 : ¬ b = u8 95 := by
      intro heq
      have hv := congrArg UScalar.val heq
      simp at hv
      omega
    simp [hltVec, hidx, zeroU, h97u, h122, h65, h90, h95]
  · have hnot97u : ¬ u8 97 <= b := by
      intro hh
      have hh' : 97 ≤ b.val := by simpa using (u8_le_iff 97 (by decide) b).mp hh
      omega
    by_cases h65 : 65 ≤ b.val
    · have h65u : u8 65 <= b := (u8_le_iff 65 (by decide) b).mpr h65
      have h90 : ¬ b ≤ u8 90 := by
        intro hle
        have h90n : b.val ≤ 90 := by
          simpa using (AuthzProof.Primitives.uscalar_le_iff b (u8 90)).mp hle
        exact hnotL (Or.inl ⟨h65, h90n⟩)
      have h95 : ¬ b = u8 95 := by
        intro heq
        exact hnotL (Or.inr (Or.inr (congrArg UScalar.val heq)))
      simp [hltVec, hidx, zeroU, hnot97u, h65u, h90, h95]
    · have hnot65u : ¬ u8 65 <= b := by
        intro hh
        have hh' : 65 ≤ b.val := by simpa using (u8_le_iff 65 (by decide) b).mp hh
        omega
      have h95 : ¬ b = u8 95 := by
        intro heq
        exact hnotL (Or.inr (Or.inr (congrArg UScalar.val heq)))
      simp [hltVec, hidx, zeroU, hnot97u, hnot65u, h95]

private theorem valid_field_loop_from_one (bytes : Slice Std.U8) :
    ∀ (suffix : List Std.U8) (i : Std.Usize),
      1 ≤ i.val → i.val ≤ bytes.val.length → bytes.val.drop i.val = suffix →
      ∃ steps b, steps ≤ suffix.length + 1 ∧
        Runs (fun j => descriptor.register.valid_field_identifier_loop.body bytes j)
          i steps (.ok b) ∧
        (b = true ↔ ∀ c ∈ suffix,
          AuthzProof.Symbol.Letter c ∨ AuthzProof.Symbol.Digit c) := by
  intro suffix
  induction suffix with
  | nil =>
    intro i hi1 hi hdrop
    have hge : bytes.val.length ≤ i.val := List.drop_eq_nil_iff.mp hdrop
    have hnot : ¬ i < Slice.len bytes := by
      change ¬ i.val < bytes.val.length; omega
    have hbody : descriptor.register.valid_field_identifier_loop.body bytes i =
        .ok (.done true) := by
      unfold descriptor.register.valid_field_identifier_loop.body
      simp [hnot]
    refine ⟨1, true, by simp, Runs.done hbody, by simp⟩
  | cons b rest ih =>
    intro i hi1 hi hdrop
    have hlt : i.val < bytes.val.length := by
      by_cases h : i.val < bytes.val.length
      · exact h
      · have hnil : bytes.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop] at hnil
        cases hnil
    have hltVec : i < Slice.len bytes := by change i.val < bytes.val.length; exact hlt
    have hne0 : ¬ (i = zeroU) := by
      intro h; have hv := congrArg UScalar.val h; dsimp [zeroU] at hv; omega
    have hidx : Slice.index_usize bytes i = .ok (bytes.val[i.val]'hlt) :=
      Slice.index_usize_of_lt bytes i hlt
    have hconsDrop : bytes.val.drop i.val =
        bytes.val[i.val]'hlt :: bytes.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop] at hconsDrop
    have hhead : bytes.val[i.val]'hlt = b := (List.cons.inj hconsDrop).1.symm
    have htail : bytes.val.drop (i.val + 1) = rest := (List.cons.inj hconsDrop).2.symm
    have hheadIndex : Slice.index_usize bytes i = .ok b := by
      simpa [hhead] using hidx
    have hnextBound : i.val + (⟨1, by decide⟩ : Std.Usize).val < UScalarTy.Usize.size := by
      change i.val + 1 < UScalarTy.Usize.size
      have := bytes.bound; omega
    let next : Std.Usize := ⟨i.val + 1, hnextBound⟩
    have hnextVal : next.val = i.val + 1 := rfl
    have hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := by
      simpa [next] using UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextBound
    have hnextLe : next.val ≤ bytes.val.length := by rw [hnextVal]; omega
    have hnextOne : 1 ≤ next.val := by rw [hnextVal]; omega
    have hdropNext : bytes.val.drop next.val = rest := by rw [hnextVal]; exact htail
    by_cases hcont : AuthzProof.Symbol.Letter b ∨ AuthzProof.Symbol.Digit b
    · have hstep : descriptor.register.valid_field_identifier_loop.body bytes i =
          .ok (.cont next) :=
        valid_field_body_cont bytes i next hltVec hne0 hinc b hheadIndex hcont
      obtain ⟨steps, out, bound, run, spec⟩ :=
        ih next hnextOne hnextLe hdropNext
      refine ⟨steps + 1, out, by simpa using Nat.succ_le_succ bound,
        Runs.cont hstep run, ?_⟩
      rw [spec]
      constructor
      · intro hall c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hcont
        · exact hall c hmem
      · intro hall c hc; exact hall c (List.mem_cons_of_mem b hc)
    · have hstep : descriptor.register.valid_field_identifier_loop.body bytes i =
          .ok (.done false) :=
        valid_field_body_done bytes i next hltVec hne0 hinc b hheadIndex hcont
      refine ⟨1, false, by simp, Runs.done hstep, ?_⟩
      constructor
      · intro h; cases h
      · intro hall
        exact False.elim (hcont (hall b List.mem_cons_self))

theorem valid_field_identifier_exact (bytes : Slice Std.U8) :
    ∃ b, descriptor.register.valid_field_identifier bytes = .ok b ∧
      (b = true ↔ ValidFieldBytes bytes.val) := by
  have hempty : core.slice.Slice.is_empty bytes = .ok (decide (bytes.val = [])) :=
    AuthzProof.Primitives.slice_is_empty_exact bytes
  unfold descriptor.register.valid_field_identifier
  rw [hempty]
  simp only [bind_ok]
  by_cases empty : bytes.val = []
  · have hdec : decide (bytes.val = []) = true := decide_eq_true empty
    rw [hdec]
    refine ⟨false, rfl, ?_⟩
    constructor
    · intro h; cases h
    · intro hcomp
      simp [ValidFieldBytes, empty, AuthzProof.Symbol.Component] at hcomp
  · have hdec : decide (bytes.val = []) = false := decide_eq_false empty
    rw [hdec]
    simp only [Bool.false_eq_true, ite_false]
    have hnonempty : bytes.val ≠ [] := empty
    have hlt0 : zeroU.val < bytes.val.length := by
      cases hx : bytes.val with
      | nil => exact absurd hx empty
      | cons _ _ => simp
    have hltVec : zeroU < Slice.len bytes := by change zeroU.val < bytes.val.length; exact hlt0
    have hidx0 : Slice.index_usize bytes zeroU = .ok (bytes.val[0]'hlt0) :=
      Slice.index_usize_of_lt bytes zeroU hlt0
    let tail := bytes.val.drop 1
    have hdropOne : bytes.val.drop oneU.val = tail := rfl
    have hlt0' : 0 < bytes.val.length := hlt0
    have hbound : oneU.val ≤ bytes.val.length := by
      change 1 ≤ bytes.val.length
      omega
    let head := bytes.val[0]'hlt0
    have hcons : bytes.val = head :: tail := by
      have hc := List.drop_eq_getElem_cons (l := bytes.val) (i := 0) hlt0
      simpa [head, tail, oneU] using hc
    by_cases hL : AuthzProof.Symbol.Letter head
    · obtain ⟨steps, out, bound, run, spec⟩ :=
        valid_field_loop_from_one bytes tail oneU (by decide) hbound hdropOne
      have hstep0 : descriptor.register.valid_field_identifier_loop.body bytes zeroU =
          .ok (.cont oneU) :=
        valid_field_body_zero_cont bytes hltVec head hidx0 oneU zero_add_one hL
      have hrun0 : Runs (fun j => descriptor.register.valid_field_identifier_loop.body bytes j)
          zeroU (steps + 1) (.ok out) := Runs.cont hstep0 run
      have hbudget : steps + 1 ≤ UScalarTy.Usize.size - zeroU.val := by
        have hlen := bytes.bound
        have htailLen : tail.length = bytes.val.length - 1 := by simp [tail]
        have hz : zeroU.val = 0 := rfl
        omega
      have hloopEq : descriptor.register.valid_field_identifier_loop bytes zeroU = .ok out := by
        unfold descriptor.register.valid_field_identifier_loop
        exact hrun0.iterate_eq hbudget
      refine ⟨out, by simpa using hloopEq, ?_⟩
      rw [spec]
      constructor
      · intro hall
        show AuthzProof.Symbol.Component bytes.val
        rw [hcons]
        exact ⟨hL, hall⟩
      · intro hcomp c hc
        have hcomp' : AuthzProof.Symbol.Component bytes.val := hcomp
        rw [hcons] at hcomp'
        exact hcomp'.2 c hc
    · have hstep0 : descriptor.register.valid_field_identifier_loop.body bytes zeroU =
          .ok (.done false) :=
        valid_field_body_zero_done bytes hltVec head hidx0 hL
      have hrun0 : Runs (fun j => descriptor.register.valid_field_identifier_loop.body bytes j)
          zeroU 1 (.ok false) := Runs.done hstep0
      have hbudget : (1 : Nat) ≤ UScalarTy.Usize.size - zeroU.val := by
        have hlen := bytes.bound
        have hz : zeroU.val = 0 := rfl
        omega
      have hloopEq : descriptor.register.valid_field_identifier_loop bytes zeroU = .ok false := by
        unfold descriptor.register.valid_field_identifier_loop
        exact hrun0.iterate_eq hbudget
      refine ⟨false, by simpa using hloopEq, ?_⟩
      constructor
      · intro h; cases h
      · intro hcomp
        have hcomp' : AuthzProof.Symbol.Component bytes.val := hcomp
        rw [hcons] at hcomp'
        exact False.elim (hL hcomp'.1)

-- ---------------------------------------------------------------------------
-- `valid_dotted_identifier`: dotted-component identifier grammar.

private abbrev dotByte : Std.U8 := ⟨46, by decide⟩

private theorem byte_eq_dot_iff (b : Std.U8) : (b = dotByte) ↔ b.val = 46 := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact UScalar.val_inj h

private theorem components_nil : AuthzProof.Symbol.Components true [] = [[]] :=
  List.splitOnP_nil

private theorem components_dot_cons (xs : List Std.U8) :
    AuthzProof.Symbol.Components true (dotByte :: xs) =
      [] :: AuthzProof.Symbol.Components true xs := by
  have splitHead := List.splitOnP_cons_eq_ite_modifyHead
    (p := AuthzProof.Symbol.separator true) dotByte xs
  have sep : AuthzProof.Symbol.separator true dotByte = true := by
    simp [AuthzProof.Symbol.separator]
  change List.splitOnP (AuthzProof.Symbol.separator true) (dotByte :: xs) =
    [] :: List.splitOnP (AuthzProof.Symbol.separator true) xs
  rw [splitHead, ite_eq_left sep]

private theorem components_cons_nodot (b : Std.U8) (xs : List Std.U8) (hb : b ≠ dotByte) :
    AuthzProof.Symbol.Components true (b :: xs) =
      (AuthzProof.Symbol.Components true xs).modifyHead (List.cons b) := by
  have splitHead := List.splitOnP_cons_eq_ite_modifyHead
    (p := AuthzProof.Symbol.separator true) b xs
  have notSep : AuthzProof.Symbol.separator true b = false := by
    have hnot : ¬ (b = AuthzProof.Symbol.octet 46) := by
      intro heq
      apply hb
      apply UScalar.val_inj
      have hv := congrArg UScalar.val heq
      simpa [dotByte, AuthzProof.Symbol.octet] using hv
    have hd : decide (b = AuthzProof.Symbol.octet 46) = false := decide_eq_false hnot
    simp [AuthzProof.Symbol.separator, hd]
  change List.splitOnP (AuthzProof.Symbol.separator true) (b :: xs) =
    List.modifyHead (List.cons b) (List.splitOnP (AuthzProof.Symbol.separator true) xs)
  have hnotTrue : ¬ (AuthzProof.Symbol.separator true b = true) := by
    rw [notSep]; intro h; cases h
  rw [splitHead, ite_eq_right hnotTrue]

private theorem components_cons_nodot_eq (b : Std.U8) (xs : List Std.U8)
    (hb : b ≠ dotByte) (part : List Std.U8) (rest : List (List Std.U8))
    (h : AuthzProof.Symbol.Components true xs = part :: rest) :
    AuthzProof.Symbol.Components true (b :: xs) = (b :: part) :: rest := by
  rw [components_cons_nodot b xs hb, h]
  rfl

private theorem components_no_dot (xs : List Std.U8)
    (h : ∀ b ∈ xs, b ≠ dotByte) :
    AuthzProof.Symbol.Components true xs = [xs] := by
  induction xs with
  | nil => exact components_nil
  | cons b bs ih =>
      have hb : b ≠ dotByte := h b List.mem_cons_self
      have hbs : ∀ c ∈ bs, c ≠ dotByte := fun c hc => h c (List.mem_cons_of_mem b hc)
      have hcomp := components_cons_nodot b bs hb
      rw [hcomp, ih hbs]
      rfl

private theorem components_append_dot (pre post : List Std.U8)
    (hpre : ∀ b ∈ pre, b ≠ dotByte) :
    AuthzProof.Symbol.Components true (pre ++ dotByte :: post) =
      pre :: AuthzProof.Symbol.Components true post := by
  induction pre with
  | nil => simpa using components_dot_cons post
  | cons b bs ih =>
      have hb : b ≠ dotByte := hpre b List.mem_cons_self
      have hbs : ∀ c ∈ bs, c ≠ dotByte := fun c hc => hpre c (List.mem_cons_of_mem b hc)
      change AuthzProof.Symbol.Components true (b :: (bs ++ dotByte :: post)) = _
      rw [components_cons_nodot b (bs ++ dotByte :: post) hb,
        ih hbs]
      rfl

private theorem valid_dotted_append_dot_iff (pre post : List Std.U8)
    (hpre : ∀ b ∈ pre, b ≠ dotByte) :
    (ValidDottedBytes (pre ++ dotByte :: post) ↔
      ValidFieldBytes pre ∧ ValidDottedBytes post) := by
  unfold ValidDottedBytes ValidFieldBytes
  rw [components_append_dot pre post hpre]
  constructor
  · intro hall
    exact ⟨hall pre (List.mem_cons_self), fun part hpart =>
      hall part (List.mem_cons_of_mem pre hpart)⟩
  · rintro ⟨hpreValid, hpostValid⟩ part hpart
    rcases List.mem_cons.mp hpart with rfl | htail
    · exact hpreValid
    · exact hpostValid part htail

private def NoDotList (xs : List Std.U8) : Prop :=
  ∀ b ∈ xs, b ≠ dotByte

private def NoDotSlice (bytes : Slice Std.U8) (start j : Std.Usize) : Prop :=
  NoDotList ((bytes.val.drop start.val).take (j.val - start.val))

private theorem noDotList_nil : NoDotList [] := by
  intro b hb; cases hb

private theorem noDotList_append (xs ys : List Std.U8) :
    NoDotList (xs ++ ys) ↔ NoDotList xs ∧ NoDotList ys := by
  constructor
  · intro h
    exact ⟨fun b hb => h b (List.mem_append.mpr (Or.inl hb)),
      fun b hb => h b (List.mem_append.mpr (Or.inr hb))⟩
  · rintro ⟨hx, hy⟩ b hb
    rcases List.mem_append.mp hb with hxb | hyb
    · exact hx b hxb
    · exact hy b hyb

private theorem noDotList_singleton_iff (b : Std.U8) :
    NoDotList [b] ↔ b ≠ dotByte := by
  constructor
  · intro h; exact h b List.mem_cons_self
  · intro hb c hc
    rcases List.mem_cons.mp hc with rfl | hnil
    · exact hb
    · cases hnil

private theorem drop_start_decomp (bytes : Slice Std.U8) (start j : Std.Usize)
    (hle : start.val ≤ j.val) (_hj : j.val ≤ bytes.val.length) :
    bytes.val.drop start.val =
      (bytes.val.drop start.val).take (j.val - start.val) ++ bytes.val.drop j.val := by
  have h := List.take_append_drop (j.val - start.val) (bytes.val.drop start.val)
  rw [List.drop_drop] at h
  have hadd : start.val + (j.val - start.val) = j.val := Nat.add_sub_cancel' hle
  rw [hadd] at h
  exact h.symm

private theorem slice_between_drop (bytes : Slice Std.U8) (start stop : Std.Usize)
    (hle : start.val ≤ stop.val) (hstop : stop.val ≤ bytes.val.length) :
    ∃ out, descriptor.register.slice_between bytes start stop = .ok out ∧
      out.val = (bytes.val.drop start.val).take (stop.val - start.val) := by
  obtain ⟨out, heq, hspec⟩ := slice_between_exact bytes start stop
  refine ⟨out, heq, ?_⟩
  unfold SliceBetweenMeaning at hspec
  have h1 : ¬ start.val > stop.val := by omega
  have h2 : ¬ stop.val > bytes.val.length := by omega
  simpa [h1, h2] using hspec

private theorem noDotSlice_extend (bytes : Slice Std.U8) (start j : Std.Usize)
    (hstart : start.val ≤ j.val) (hj : j.val < bytes.val.length) :
    NoDotSlice bytes start ⟨j.val + 1, by
        have := bytes.bound; omega⟩ ↔
      NoDotSlice bytes start j ∧ (bytes.val[j.val]'hj) ≠ dotByte := by
  unfold NoDotSlice
  let rest := bytes.val.drop start.val
  have hrestLen : j.val - start.val < rest.length := by
    dsimp [rest]; rw [List.length_drop]; omega
  have hsub : (j.val + 1) - start.val = (j.val - start.val) + 1 := by omega
  have htake : rest.take ((j.val + 1) - start.val) =
      rest.take (j.val - start.val) ++ [rest[j.val - start.val]'hrestLen] := by
    rw [hsub, List.take_succ_eq_append_getElem hrestLen]
  have hget : rest[j.val - start.val]'hrestLen = bytes.val[j.val]'hj := by
    dsimp [rest]
    simp [Nat.add_sub_cancel' hstart]
  rw [show (bytes.val.drop start.val).take (j.val + 1 - start.val) =
      rest.take ((j.val + 1) - start.val) from rfl]
  rw [htake, hget, noDotList_append, noDotList_singleton_iff]

private theorem drop_start_noDot_of_end (bytes : Slice Std.U8) (start : Std.Usize)
    (_hstart : start.val ≤ bytes.val.length)
    (hno : NoDotSlice bytes start ⟨bytes.val.length, bytes.bound⟩) :
    NoDotList (bytes.val.drop start.val) := by
  unfold NoDotSlice at hno
  have hEq : (bytes.val.drop start.val).take (bytes.val.length - start.val) =
      bytes.val.drop start.val := by
    apply List.take_of_length_le
    rw [List.length_drop]
    exact Nat.le_refl _
  simpa [hEq] using hno

private theorem dotted_body_nodot_cont (bytes : Slice Std.U8) (start j next : Std.Usize)
    (hle : j ≤ Slice.len bytes) (hneLen : j ≠ Slice.len bytes)
    (b : Std.U8) (hidx : Slice.index_usize bytes j = .ok b) (hb : b ≠ dotByte)
    (hinc : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok next) :
    descriptor.register.valid_dotted_identifier_loop.body bytes start j =
      .ok (.cont (start, next)) := by
  unfold descriptor.register.valid_dotted_identifier_loop.body
  simp [hle, hneLen, hidx, hb, hinc]

private theorem dotted_body_dot_done (bytes : Slice Std.U8) (start j : Std.Usize)
    (hle : j ≤ Slice.len bytes) (hneLen : j ≠ Slice.len bytes)
    (b : Std.U8) (hidx : Slice.index_usize bytes j = .ok b) (hb : b = dotByte)
    (heq : j = start) :
    descriptor.register.valid_dotted_identifier_loop.body bytes start j =
      .ok (.done false) := by
  subst j
  unfold descriptor.register.valid_dotted_identifier_loop.body
  simp [hle, hneLen, hidx, hb]

private theorem dotted_body_dot_field_true (bytes : Slice Std.U8) (start j next : Std.Usize)
    (hle : j ≤ Slice.len bytes) (hneLen : j ≠ Slice.len bytes)
    (b : Std.U8) (seg : Slice Std.U8) (hidx : Slice.index_usize bytes j = .ok b)
    (hb : b = dotByte) (hneStart : j ≠ start)
    (hslice : descriptor.register.slice_between bytes start j = .ok seg)
    (hfield : descriptor.register.valid_field_identifier seg = .ok true)
    (hinc : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok next) :
    descriptor.register.valid_dotted_identifier_loop.body bytes start j =
      .ok (.cont (next, next)) := by
  unfold descriptor.register.valid_dotted_identifier_loop.body
  simp [hle, hneLen, hidx, hb, hneStart, hslice, hfield, hinc]

private theorem dotted_body_dot_field_false (bytes : Slice Std.U8) (start j : Std.Usize)
    (hle : j ≤ Slice.len bytes) (hneLen : j ≠ Slice.len bytes)
    (b : Std.U8) (seg : Slice Std.U8) (hidx : Slice.index_usize bytes j = .ok b)
    (hb : b = dotByte) (hneStart : j ≠ start)
    (hslice : descriptor.register.slice_between bytes start j = .ok seg)
    (hfield : descriptor.register.valid_field_identifier seg = .ok false) :
    descriptor.register.valid_dotted_identifier_loop.body bytes start j =
      .ok (.done false) := by
  unfold descriptor.register.valid_dotted_identifier_loop.body
  simp [hle, hneLen, hidx, hb, hneStart, hslice, hfield]

private theorem dotted_body_end_done (bytes : Slice Std.U8) (start j : Std.Usize)
    (hle : j ≤ Slice.len bytes) (heqLen : j = Slice.len bytes) (heqStart : j = start) :
    descriptor.register.valid_dotted_identifier_loop.body bytes start j =
      .ok (.done false) := by
  subst j
  unfold descriptor.register.valid_dotted_identifier_loop.body
  simp [AuthzProof.Primitives.uscalar_le_iff, heqStart]

private theorem dotted_body_end_field_true (bytes : Slice Std.U8) (start j next : Std.Usize)
    (heqLen : j = Slice.len bytes) (hneStart : j ≠ start)
    (seg : Slice Std.U8)
    (hslice : descriptor.register.slice_between bytes start j = .ok seg)
    (hfield : descriptor.register.valid_field_identifier seg = .ok true)
    (hinc : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok next) :
    descriptor.register.valid_dotted_identifier_loop.body bytes start j =
      .ok (.cont (next, next)) := by
  subst j
  unfold descriptor.register.valid_dotted_identifier_loop.body
  simp [AuthzProof.Primitives.uscalar_le_iff, hneStart, hslice, hfield, hinc]

private theorem dotted_body_end_field_false (bytes : Slice Std.U8) (start j : Std.Usize)
    (heqLen : j = Slice.len bytes) (hneStart : j ≠ start)
    (seg : Slice Std.U8)
    (hslice : descriptor.register.slice_between bytes start j = .ok seg)
    (hfield : descriptor.register.valid_field_identifier seg = .ok false) :
    descriptor.register.valid_dotted_identifier_loop.body bytes start j =
      .ok (.done false) := by
  subst j
  unfold descriptor.register.valid_dotted_identifier_loop.body
  simp [AuthzProof.Primitives.uscalar_le_iff, hneStart, hslice, hfield]

private theorem dotted_body_end_after_done (bytes : Slice Std.U8) (start j : Std.Usize)
    (hgt : ¬ j ≤ Slice.len bytes) :
    descriptor.register.valid_dotted_identifier_loop.body bytes start j =
      .ok (.done true) := by
  unfold descriptor.register.valid_dotted_identifier_loop.body
  simp [hgt]

private theorem validDottedBytes_nil : ¬ ValidDottedBytes [] := by
  intro h
  have hmem : ([] : List Std.U8) ∈ AuthzProof.Symbol.Components true [] := by
    rw [components_nil]
    exact List.mem_cons_self
  have hc := h [] hmem
  simp [AuthzProof.Symbol.Component] at hc

private theorem validDottedBytes_of_noDot (xs : List Std.U8) (hno : NoDotList xs) :
    ValidDottedBytes xs ↔ ValidFieldBytes xs := by
  unfold ValidDottedBytes ValidFieldBytes
  rw [components_no_dot xs hno]
  constructor
  · intro h; exact h xs List.mem_cons_self
  · intro h part hpart
    rcases List.mem_cons.mp hpart with rfl | hnil
    · exact h
    · cases hnil

private theorem valid_dotted_loop_spec (bytes : Slice Std.U8)
    (hcap : bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∀ (n : Nat) (start j : Std.Usize),
      start.val ≤ j.val → j.val ≤ bytes.val.length →
      bytes.val.length - j.val = n →
      NoDotSlice bytes start j →
      ∃ steps out, steps ≤ bytes.val.length - j.val + 2 ∧
        Runs (fun st : Std.Usize × Std.Usize =>
          descriptor.register.valid_dotted_identifier_loop.body bytes st.1 st.2)
          (start, j) steps (.ok out) ∧
        (out = true ↔ ValidDottedBytes (bytes.val.drop start.val)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro start j hstart hle hrem hno
    dsimp [NoDotSlice] at hno
    by_cases hjeq : j.val = bytes.val.length
    · have hjLen : j = Slice.len bytes := UScalar.val_inj (by simpa [Slice.len] using hjeq)
      have hleU : j ≤ Slice.len bytes := (AuthzProof.Primitives.uscalar_le_iff j (Slice.len bytes)).mpr
        (by simpa [Slice.len] using Nat.le_of_eq hjeq)
      by_cases hjeqStart : j = start
      · have hstartLen : start.val = bytes.val.length := by
          have hv := congrArg UScalar.val hjeqStart
          omega
        have hdropNil : bytes.val.drop start.val = [] := List.drop_eq_nil_of_le (by omega)
        have hbody : descriptor.register.valid_dotted_identifier_loop.body bytes start j =
            .ok (.done false) :=
          dotted_body_end_done bytes start j hleU hjLen hjeqStart
        refine ⟨1, false, by omega, Runs.done hbody, ?_⟩
        constructor
        · intro h; cases h
        · intro hv
          rw [hdropNil] at hv
          exact False.elim (validDottedBytes_nil hv)
      · have hneStart : j ≠ start := hjeqStart
        obtain ⟨seg, hslice, hsegVal⟩ :=
          slice_between_drop bytes start j hstart (by omega)
        have hcurFull : (bytes.val.drop start.val).take (j.val - start.val) =
            bytes.val.drop start.val := by
          rw [hjeq]
          apply List.take_of_length_le
          rw [List.length_drop]
          exact Nat.le_refl _
        have hsegEq : seg.val = bytes.val.drop start.val := hsegVal.trans hcurFull
        have hnoEnd : NoDotSlice bytes start ⟨bytes.val.length, bytes.bound⟩ := by
          simpa [NoDotSlice, hjeq] using hno
        have hdropNo : NoDotList (bytes.val.drop start.val) :=
          drop_start_noDot_of_end bytes start (by omega) hnoEnd
        have hsegNo : NoDotList seg.val := by
          rw [hsegEq]; exact hdropNo
        have hvalidEq : ValidDottedBytes (bytes.val.drop start.val) ↔
            ValidFieldBytes seg.val := by
          rw [← hsegEq]
          exact validDottedBytes_of_noDot seg.val hsegNo
        obtain ⟨bf, hfieldEq, hfieldSpec⟩ := valid_field_identifier_exact seg
        cases bf with
        | true =>
            have hfieldValid : ValidFieldBytes seg.val := hfieldSpec.mp rfl
            have hnextBound : j.val + 1 < UScalarTy.Usize.size := by omega
            let next : Std.Usize := ⟨j.val + 1, hnextBound⟩
            have hnextVal : next.val = j.val + 1 := rfl
            have hinc : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := by
              simpa [next] using UScalar.add_of_lt j (⟨1, by decide⟩ : Std.Usize) hnextBound
            have hbody1 : descriptor.register.valid_dotted_identifier_loop.body bytes start j =
                .ok (.cont (next, next)) :=
              dotted_body_end_field_true bytes start j next hjLen hneStart seg hslice
                hfieldEq hinc
            have hgt : ¬ next ≤ Slice.len bytes := by
              intro hleN
              have hv := (AuthzProof.Primitives.uscalar_le_iff next (Slice.len bytes)).mp hleN
              simp [Slice.len, hnextVal] at hv
              omega
            have hbody2 : descriptor.register.valid_dotted_identifier_loop.body bytes next next =
                .ok (.done true) :=
              dotted_body_end_after_done bytes next next hgt
            refine ⟨2, true, by omega, ?_, ?_⟩
            · exact Runs.cont hbody1 (Runs.done hbody2)
            · constructor
              · intro _; exact hvalidEq.mpr hfieldValid
              · intro _; rfl
        | false =>
            have hbody : descriptor.register.valid_dotted_identifier_loop.body bytes start j =
                .ok (.done false) :=
              dotted_body_end_field_false bytes start j hjLen hneStart seg hslice hfieldEq
            refine ⟨1, false, by omega, Runs.done hbody, ?_⟩
            constructor
            · intro h; cases h
            · intro hv
              have hfieldValid : ValidFieldBytes seg.val := hvalidEq.mp hv
              have htrue : false = true := hfieldSpec.mpr hfieldValid
              cases htrue
    · have hlt : j.val < bytes.val.length := by omega
      have hneLen : j ≠ Slice.len bytes := by
        intro heq
        apply hjeq
        have hv := congrArg UScalar.val heq
        simpa [Slice.len] using hv
      have hleU : j ≤ Slice.len bytes :=
        (AuthzProof.Primitives.uscalar_le_iff j (Slice.len bytes)).mpr (by simpa [Slice.len] using hle)
      have hnextBound : j.val + 1 < UScalarTy.Usize.size := by
        have := bytes.bound; omega
      let next : Std.Usize := ⟨j.val + 1, hnextBound⟩
      have hnextVal : next.val = j.val + 1 := rfl
      have hinc : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := by
        simpa [next] using UScalar.add_of_lt j (⟨1, by decide⟩ : Std.Usize) hnextBound
      let b := bytes.val[j.val]'hlt
      have hidx : Slice.index_usize bytes j = .ok b := Slice.index_usize_of_lt bytes j hlt
      have hconsDrop : bytes.val.drop j.val = b :: bytes.val.drop (j.val + 1) :=
        List.drop_eq_getElem_cons hlt
      have hremNext : bytes.val.length - next.val = n - 1 := by
        rw [hnextVal]; omega
      have hnextLe : next.val ≤ bytes.val.length := by rw [hnextVal]; omega
      by_cases hb : b = dotByte
      · by_cases hjeqStart : j = start
        · have hstartJ : start.val = j.val := by
            have hv := congrArg UScalar.val hjeqStart
            omega
          have htake0 : (bytes.val.drop start.val).take (j.val - start.val) = [] := by
            rw [show j.val - start.val = 0 by omega]
            rfl
          have hdropEq : bytes.val.drop start.val =
              dotByte :: bytes.val.drop next.val := by
            have hdecomp := drop_start_decomp bytes start j hstart hle
            rw [htake0, List.nil_append] at hdecomp
            have hcons' : bytes.val.drop j.val = dotByte :: bytes.val.drop next.val := by
              rw [hconsDrop, hb]
            exact hdecomp.trans hcons'
          have hbody : descriptor.register.valid_dotted_identifier_loop.body bytes start j =
              .ok (.done false) :=
            dotted_body_dot_done bytes start j hleU hneLen b hidx hb hjeqStart
          refine ⟨1, false, by omega, Runs.done hbody, ?_⟩
          constructor
          · intro h; cases h
          · intro hv
            rw [hdropEq] at hv
            have hsplit := (valid_dotted_append_dot_iff [] (bytes.val.drop next.val)
              (by intro x hx; cases hx)).mp hv
            simp [ValidFieldBytes, AuthzProof.Symbol.Component] at hsplit
        · have hneStart : j ≠ start := hjeqStart
          obtain ⟨seg, hslice, hsegVal⟩ :=
            slice_between_drop bytes start j hstart hle
          have hsegNo : NoDotList seg.val := by
            rw [hsegVal]; exact hno
          obtain ⟨bf, hfieldEq, hfieldSpec⟩ := valid_field_identifier_exact seg
          have hdropEq : bytes.val.drop start.val =
              seg.val ++ dotByte :: bytes.val.drop next.val := by
            have hdecomp := drop_start_decomp bytes start j hstart hle
            rw [hsegVal]
            exact hdecomp.trans (by rw [hconsDrop, hb])
          have hvalidSplit := valid_dotted_append_dot_iff seg.val
            (bytes.val.drop next.val) hsegNo
          cases bf with
          | true =>
              have hfieldValid : ValidFieldBytes seg.val := hfieldSpec.mp rfl
              have hbody1 : descriptor.register.valid_dotted_identifier_loop.body bytes start j =
                  .ok (.cont (next, next)) :=
                dotted_body_dot_field_true bytes start j next hleU hneLen b seg hidx hb hneStart
                  hslice hfieldEq hinc
              have hnoNext : NoDotSlice bytes next next := by
                unfold NoDotSlice
                intro x hx
                have htake : (bytes.val.drop next.val).take (next.val - next.val) = [] := by
                  rw [Nat.sub_self]; rfl
                rw [htake] at hx
                cases hx
              have hnlt : bytes.val.length - next.val < n := by omega
              obtain ⟨steps, out, bound, run, spec⟩ :=
                ih (bytes.val.length - next.val) hnlt next next (Nat.le_refl _)
                  hnextLe rfl hnoNext
              have hbodyBound : steps + 1 ≤ bytes.val.length - j.val + 2 := by
                have : bytes.val.length - next.val = bytes.val.length - j.val - 1 := by
                  rw [hnextVal]; omega
                omega
              refine ⟨steps + 1, out, hbodyBound, Runs.cont hbody1 run, ?_⟩
              rw [spec, hdropEq, hvalidSplit]
              exact ⟨fun ht => ⟨hfieldValid, ht⟩, fun h => h.2⟩
          | false =>
              have hbody : descriptor.register.valid_dotted_identifier_loop.body bytes start j =
                  .ok (.done false) :=
                dotted_body_dot_field_false bytes start j hleU hneLen b seg hidx hb hneStart
                  hslice hfieldEq
              refine ⟨1, false, by omega, Runs.done hbody, ?_⟩
              constructor
              · intro h; cases h
              · intro hv
                have hbad : ¬ ValidDottedBytes (bytes.val.drop start.val) := by
                  intro hval
                  rw [hdropEq, hvalidSplit] at hval
                  have htrue : false = true := hfieldSpec.mpr hval.1
                  cases htrue
                exact False.elim (hbad hv)
      · have hbody1 : descriptor.register.valid_dotted_identifier_loop.body bytes start j =
            .ok (.cont (start, next)) :=
          dotted_body_nodot_cont bytes start j next hleU hneLen b hidx hb hinc
        have hnoNext : NoDotSlice bytes start next := by
          have hExt := (noDotSlice_extend bytes start j hstart hlt).mpr ⟨hno, hb⟩
          simpa [next] using hExt
        have hnextStart : start.val ≤ next.val := by rw [hnextVal]; omega
        have hnlt : bytes.val.length - next.val < n := by omega
        obtain ⟨steps, out, bound, run, spec⟩ :=
          ih (bytes.val.length - next.val) hnlt start next hnextStart hnextLe rfl hnoNext
        have hbodyBound : steps + 1 ≤ bytes.val.length - j.val + 2 := by
          have : bytes.val.length - next.val = bytes.val.length - j.val - 1 := by
            rw [hnextVal]; omega
          omega
        refine ⟨steps + 1, out, hbodyBound, Runs.cont hbody1 run, ?_⟩
        exact spec

theorem valid_dotted_identifier_exact (bytes : Slice Std.U8)
    (hcap : bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b, descriptor.register.valid_dotted_identifier bytes = .ok b ∧
      (b = true ↔ ValidDottedBytes bytes.val) := by
  have hz : zeroU.val = 0 := rfl
  have hstart : zeroU.val ≤ zeroU.val := Nat.le_refl _
  have hle : zeroU.val ≤ bytes.val.length := by
    rw [hz]; exact Nat.zero_le _
  have hrem : bytes.val.length - zeroU.val = bytes.val.length := by
    rw [hz, Nat.sub_zero]
  have hno : NoDotSlice bytes zeroU zeroU := by
    unfold NoDotSlice
    intro b hb
    have htake : (bytes.val.drop zeroU.val).take (zeroU.val - zeroU.val) = [] := by
      rw [Nat.sub_self]; rfl
    rw [htake] at hb
    cases hb
  obtain ⟨steps, out, bound, run, spec⟩ :=
    valid_dotted_loop_spec bytes hcap bytes.val.length zeroU zeroU hstart hle hrem hno
  have hbudget : steps ≤ UScalarTy.Usize.size - zeroU.val := by
    have hlen := bytes.bound
    have hz : zeroU.val = 0 := rfl
    omega
  refine ⟨out, ?_, ?_⟩
  · unfold descriptor.register.valid_dotted_identifier descriptor.register.valid_dotted_identifier_loop
    exact run.iterate_eq hbudget
  · simpa [zeroU] using spec

-- ---------------------------------------------------------------------------
-- `split_imported_method`: unique slash, non-empty parts, identifier validity.

private theorem uniqueSlashAppend : ∀ (pre1 post1 pre2 post2 : List Std.U8),
    NoSlash pre1 → NoSlash pre2 →
    pre1 ++ slashByte :: post1 = pre2 ++ slashByte :: post2 →
    pre1 = pre2 ∧ post1 = post2
  | [], post1, [], post2, _, _, heq => by
      simp only [List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
  | [], post1, c :: cs, post2, _, h2, heq => by
      rw [List.nil_append, List.cons_append] at heq
      have hc : slashByte = c := (List.cons.inj heq).1
      have hcne : c ≠ slashByte := ((noSlash_cons_iff c cs).mp h2).1
      exact absurd hc.symm hcne
  | b :: bs, post1, [], post2, h1, _, heq => by
      rw [List.cons_append, List.nil_append] at heq
      have hb : b = slashByte := (List.cons.inj heq).1
      have hbne : b ≠ slashByte := ((noSlash_cons_iff b bs).mp h1).1
      exact absurd hb hbne
  | b :: bs, post1, c :: cs, post2, h1, h2, heq => by
      have hb1 : b ≠ slashByte := ((noSlash_cons_iff b bs).mp h1).1
      have hbs : NoSlash bs := ((noSlash_cons_iff b bs).mp h1).2
      have hb2 : c ≠ slashByte := ((noSlash_cons_iff c cs).mp h2).1
      have hcs : NoSlash cs := ((noSlash_cons_iff c cs).mp h2).2
      rw [List.cons_append, List.cons_append] at heq
      have hbc : b = c := (List.cons.inj heq).1
      have htail : bs ++ slashByte :: post1 = cs ++ slashByte :: post2 :=
        (List.cons.inj heq).2
      obtain ⟨hpre, hpost⟩ := uniqueSlashAppend bs post1 cs post2 hbs hcs htail
      exact ⟨by simp [hbc, hpre], hpost⟩

private theorem slice_split_at_local {α : Type} (xs : Slice α) (i : Std.Usize)
    (h : i.val ≤ xs.val.length) :
    ∃ left right, core.slice.Slice.split_at xs i = .ok (left, right) ∧
      left.val = xs.val.take i.val ∧ right.val = xs.val.drop i.val := by
  rw [core.slice.Slice.split_at, ite_eq_left h]
  exact ⟨_, _, rfl, rfl, suffix_eq_drop _ _⟩

private theorem splitWitness_unique_components {method service rpc : name.Text}
    (w : SplitWitness method service rpc) {pre post : List Std.U8}
    (hpre : NoSlash pre) (_hpost : NoSlash post)
    (heq : method.val = pre ++ slashByte :: post) :
    service.val = pre ∧ rpc.val = post := by
  obtain ⟨pre', post', heq', _, _, hpre', _, _, _, _, _, hsvc, hrpc⟩ := w
  obtain ⟨hpreEq, hpostEq⟩ :=
    uniqueSlashAppend pre' post' pre post hpre' hpre (heq'.symm.trans heq)
  exact ⟨hsvc.trans (by rw [hpreEq]), hrpc.trans (by rw [hpostEq])⟩

private theorem splitWitness_validDotted {method service rpc : name.Text}
    (w : SplitWitness method service rpc) : ValidDottedBytes service.val := by
  rcases w with ⟨pre, post, _, _, _, _, _, hvalidD, _, _, _, hsvc, _⟩
  rw [hsvc]; exact hvalidD

private theorem splitWitness_validField {method service rpc : name.Text}
    (w : SplitWitness method service rpc) : ValidFieldBytes rpc.val := by
  rcases w with ⟨pre, post, _, _, _, _, _, _, hvalidF, _, _, _, hrpc⟩
  rw [hrpc]; exact hvalidF

private theorem splitWitness_utf8Service {method service rpc : name.Text}
    (w : SplitWitness method service rpc) : Utf8Valid service.val := by
  rcases w with ⟨pre, post, _, _, _, _, _, _, _, hvalidS, _, hsvc, _⟩
  rw [hsvc]; exact hvalidS

private theorem splitWitness_utf8Rpc {method service rpc : name.Text}
    (w : SplitWitness method service rpc) : Utf8Valid rpc.val := by
  rcases w with ⟨pre, post, _, _, _, _, _, _, _, _, hvalidR, _, hrpc⟩
  rw [hrpc]; exact hvalidR

theorem split_imported_method_exact (method : name.Text) :
    ∃ answer, descriptor.register.split_imported_method method = .ok answer ∧
      SplitMeaning method answer := by
  unfold descriptor.register.split_imported_method
  rw [AuthzProof.textAsBytes]
  simp only [bind_ok]
  obtain ⟨o, oeq, ospec⟩ := single_slash_exact method
  rw [oeq]
  cases o with
  | none =>
      refine ⟨.Err .InvalidReference, by simp, rfl, ?_⟩
      intro service rpc
      exact split_refusal_has_no_witness ospec service rpc
  | some pos =>
      have ospec' : ∃ pre post, method.val = pre ++ slashByte :: post ∧
          NoSlash pre ∧ NoSlash post ∧ pos.val = pre.length := ospec
      obtain ⟨pre, post, heq, hpreNo, hpostNo, hat⟩ := ospec'
      have hpreNo' : NoSlash pre := hpreNo
      have hpostNo' : NoSlash post := hpostNo
      have hmlen : method.val.length = pre.length + 1 + post.length := by
        rw [heq]; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      have hboundM : method.val.length < UScalarTy.Usize.size := method.bound
      by_cases hzero : pos = zeroU
      · have hpreNil : pre = [] := by
          have hv : pos.val = 0 := by rw [hzero]
          have hlen0 : pre.length = 0 := by omega
          cases pre with
          | nil => rfl
          | cons _ _ => simp at hlen0
        have hpreEmpty : pre = [] := hpreNil
        refine ⟨.Err .InvalidReference, ?_, rfl, ?_⟩
        · simp [hzero]
        · intro service rpc w
          obtain ⟨hsvc, _⟩ := splitWitness_unique_components w hpreNo' hpostNo' heq
          rcases w with ⟨pre', post', _, hpreNe, _, _, _, _, _, _, _, hsvc', _⟩
          apply hpreNe
          rw [← hsvc']
          exact hsvc.trans hpreEmpty
      · have hnextBound : pos.val + 1 < UScalarTy.Usize.size := by
          have hv := hat
          omega
        let next : Std.Usize := ⟨pos.val + 1, hnextBound⟩
        have hnextVal : next.val = pos.val + 1 := rfl
        have hinc : pos + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := by
          simpa [next, oneU] using UScalar.add_of_lt pos (⟨1, by decide⟩ : Std.Usize) hnextBound
        by_cases hge : Slice.len method ≤ next
        · refine ⟨.Err .InvalidReference, ?_, rfl, ?_⟩
          · simp [hzero, hinc, hge]
          · intro service rpc w
            obtain ⟨_, hrpc⟩ := splitWitness_unique_components w hpreNo' hpostNo' heq
            rcases w with ⟨pre', post', heq', _, hpostNe, _, _, _, _, _, _, _, hrpc'⟩
            have hpostNil : post = [] := by
              have hgeVal : method.val.length ≤ next.val := by
                simpa [Slice.len] using
                  (AuthzProof.Primitives.uscalar_le_iff (Slice.len method) next).mp hge
              have hlen0 : post.length = 0 := by omega
              exact List.length_eq_zero_iff.mp hlen0
            apply hpostNe
            rw [← hrpc']
            exact hrpc.trans hpostNil
        · have hltNext : next.val < method.val.length := by
            have hnotLe : ¬ (Slice.len method ≤ next) := hge
            have hnotVal : ¬ method.val.length ≤ next.val := by
              intro hval
              apply hnotLe
              apply (AuthzProof.Primitives.uscalar_le_iff (Slice.len method) next).mpr
              simpa [Slice.len] using hval
            omega
          have hpostNonempty : post ≠ [] := by
            intro hp
            have hv := hat
            rw [hp] at hmlen
            simp at hmlen
            omega
          have hpreNonempty : pre ≠ [] := by
            intro hp
            apply hzero
            apply UScalar.val_inj
            have hv : pos.val = 0 := by
              rw [hat, hp]; rfl
            simpa [zeroU] using hv
          have hatLe : pos.val ≤ method.val.length := by
            have hv := hat
            omega
          obtain ⟨service_bytes, rest, hsplit1, hsvcVal, hrestVal⟩ :=
            slice_split_at_local method pos hatLe
          have hsvcPre : service_bytes.val = pre := by
            rw [hsvcVal, heq, hat]
            exact List.take_left
          have hrestPost : rest.val = slashByte :: post := by
            rw [hrestVal, heq, hat]
            exact List.drop_left
          have honeLe : oneU.val ≤ rest.val.length := by
            rw [hrestPost]; simp
          obtain ⟨discard, rpc_bytes, hsplit2, _, hrpcVal⟩ :=
            slice_split_at_local rest oneU honeLe
          have hrpcPost : rpc_bytes.val = post := by
            rw [hrpcVal, hrestPost]
            simp
          have hcapD : service_bytes.val.length + 1 < UScalarTy.Usize.size := by
            rw [hsvcPre]
            omega
          obtain ⟨bd, hdEq, hdSpec⟩ := valid_dotted_identifier_exact service_bytes hcapD
          have hdSpecPre : bd = true ↔ ValidDottedBytes pre := by
            simpa [hsvcPre] using hdSpec
          obtain ⟨bf, hfEq, hfSpec⟩ := valid_field_identifier_exact rpc_bytes
          have hfSpecPost : bf = true ↔ ValidFieldBytes post := by
            simpa [hrpcPost] using hfSpec
          cases bd with
          | false =>
              refine ⟨.Err .InvalidReference, ?_, rfl, ?_⟩
              · simp [hzero, hinc, hsplit1, hsplit2, hdEq]
              · intro service rpc w
                obtain ⟨hsvc, _⟩ := splitWitness_unique_components w hpreNo' hpostNo' heq
                have hvalidD : ValidDottedBytes pre := by
                  rw [← hsvc]; exact splitWitness_validDotted w
                have htrue : false = true := hdSpecPre.mpr hvalidD
                cases htrue
          | true =>
              have hvalidD : ValidDottedBytes pre := hdSpecPre.mp rfl
              cases bf with
              | false =>
                  refine ⟨.Err .InvalidReference, ?_, rfl, ?_⟩
                  · simp [hzero, hinc, hsplit1, hsplit2, hdEq, hfEq]
                  · intro service rpc w
                    obtain ⟨_, hrpc⟩ := splitWitness_unique_components w hpreNo' hpostNo' heq
                    have hvalidF : ValidFieldBytes post := by
                      rw [← hrpc]; exact splitWitness_validField w
                    have htrue : false = true := hfSpecPost.mpr hvalidF
                    cases htrue
              | true =>
                  have hvalidF : ValidFieldBytes post := hfSpecPost.mp rfl
                  rcases AuthzProof.Utf8.parse_total service_bytes with hsv | hsi
                  · rcases AuthzProof.Utf8.parse_total rpc_bytes with hrv | hri
                    · obtain ⟨validS, parseS⟩ := hsv
                      obtain ⟨validR, parseR⟩ := hrv
                      have hsvcUtf8 : Utf8Valid pre := by
                        rw [← hsvcPre]; exact validS
                      have hrpcUtf8 : Utf8Valid post := by
                        rw [← hrpcPost]; exact validR
                      refine ⟨.Ok (service_bytes, rpc_bytes), ?_, ?_⟩
                      · simp [hzero, hinc, hge, hsplit1, hsplit2, hdEq, hfEq,
                          parseS, parseR]
                      · exact ⟨pre, post, heq, hpreNonempty, hpostNonempty,
                          hpreNo', hpostNo', hvalidD, hvalidF, hsvcUtf8, hrpcUtf8,
                          hsvcPre, hrpcPost⟩
                    · obtain ⟨invalidR, parseR⟩ := hri
                      obtain ⟨_, parseS⟩ := hsv
                      have hnotUtf8 : ¬ Utf8Valid post := by
                        rw [← hrpcPost]; exact invalidR
                      refine ⟨.Err .InvalidReference, ?_, rfl, ?_⟩
                      · simp [hzero, hinc, hsplit1, hsplit2, hdEq, hfEq,
                          parseS, parseR]
                      · intro service rpc w
                        obtain ⟨_, hrpc⟩ :=
                          splitWitness_unique_components w hpreNo' hpostNo' heq
                        apply hnotUtf8
                        rw [← hrpc]
                        exact splitWitness_utf8Rpc w
                  · obtain ⟨invalidS, parseS⟩ := hsi
                    have hnotUtf8 : ¬ Utf8Valid pre := by
                      rw [← hsvcPre]; exact invalidS
                    refine ⟨.Err .InvalidReference, ?_, rfl, ?_⟩
                    · simp [hzero, hinc, hsplit1, hsplit2, hdEq, hfEq,
                        parseS]
                    · intro service rpc w
                      obtain ⟨hsvc, _⟩ :=
                        splitWitness_unique_components w hpreNo' hpostNo' heq
                      apply hnotUtf8
                      rw [← hsvc]
                      exact splitWitness_utf8Service w

-- ---------------------------------------------------------------------------
-- Message field lookup and generated string-field accessor.

theorem message_named_exact (self : descriptor.schema.Message) (target : name.Text) :
    ∃ out, descriptor.schema.Message.named self target = .ok out ∧
      FirstMatch (fun c : descriptor.schema.Column => c.name.val = target.val)
        self.fields.val out := by
  have runs : ∀ (xs : List descriptor.schema.Column),
      ∃ n out, n ≤ xs.length + 1 ∧
        Runs (fun it => descriptor.schema.Message.named_loop.body target it)
          ⟨xs⟩ n (.ok out) ∧
        FirstMatch (fun c : descriptor.schema.Column => c.name.val = target.val) xs out := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨1, none, by simp, ?_, trivial⟩
        apply Runs.done
        simp [descriptor.schema.Message.named_loop.body, IteratorSliceIter.next_nil]
    | cons c cs ih =>
        by_cases same : c.name.val = target.val
        · have heq : name.Text.is c.name target = .ok true := by
            rw [AuthzProof.textIs]
            simp [same]
          refine ⟨1, some c, by simp, ?_, Or.inl ⟨same, rfl⟩⟩
          apply Runs.done
          simp [descriptor.schema.Message.named_loop.body, IteratorSliceIter.next_cons, heq]
        · have heq : name.Text.is c.name target = .ok false := by
            rw [AuthzProof.textIs]
            simp [same]
          obtain ⟨n, out, bound, run, spec⟩ := ih
          refine ⟨n + 1, out, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
          · apply Runs.cont (x' := ⟨cs⟩)
            · simp [descriptor.schema.Message.named_loop.body, IteratorSliceIter.next_cons, heq]
            · exact run
          · cases out with
            | none => exact ⟨same, spec⟩
            | some y => exact Or.inr ⟨same, spec⟩
  obtain ⟨n, out, bound, run, spec⟩ := runs self.fields.val
  refine ⟨out, ?_, spec⟩
  unfold descriptor.schema.Message.named
  have hiter : core.slice.Slice.iter (alloc.vec.Vec.deref self.fields) =
      .ok ⟨self.fields.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

theorem message_field_exact (self : descriptor.schema.Message) (target : Std.U32) :
    ∃ out, descriptor.schema.Message.field self target = .ok out ∧
      FirstMatch (fun c : descriptor.schema.Column => c.number = target)
        self.fields.val out := by
  have runs : ∀ (xs : List descriptor.schema.Column),
      ∃ n out, n ≤ xs.length + 1 ∧
        Runs (fun it => descriptor.schema.Message.field_loop.body target it)
          ⟨xs⟩ n (.ok out) ∧
        FirstMatch (fun c : descriptor.schema.Column => c.number = target) xs out := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨1, none, by simp, ?_, trivial⟩
        apply Runs.done
        simp [descriptor.schema.Message.field_loop.body, IteratorSliceIter.next_nil]
    | cons c cs ih =>
        by_cases same : c.number = target
        · refine ⟨1, some c, by simp, ?_, Or.inl ⟨same, rfl⟩⟩
          apply Runs.done
          simp [descriptor.schema.Message.field_loop.body, IteratorSliceIter.next_cons, same]
        · obtain ⟨n, out, bound, run, spec⟩ := ih
          refine ⟨n + 1, out, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
          · apply Runs.cont (x' := ⟨cs⟩)
            · simp [descriptor.schema.Message.field_loop.body, IteratorSliceIter.next_cons, same]
            · exact run
          · cases out with
            | none => exact ⟨same, spec⟩
            | some y => exact Or.inr ⟨same, spec⟩
  obtain ⟨n, out, bound, run, spec⟩ := runs self.fields.val
  refine ⟨out, ?_, spec⟩
  unfold descriptor.schema.Message.field
  have hiter : core.slice.Slice.iter (alloc.vec.Vec.deref self.fields) =
      .ok ⟨self.fields.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

private theorem firstMatch_none_no {α : Type} {p : α → Prop} {xs : List α}
    (h : FirstMatch p xs none) : ∀ x ∈ xs, ¬ p x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
      unfold FirstMatch at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact h.1
      · exact ih h.2 y hmem

private theorem firstMatch_some_decomp {α : Type} {p : α → Prop} {xs : List α} {y : α}
    (h : FirstMatch p xs (some y)) :
    ∃ before after, xs = before ++ y :: after ∧ (∀ c ∈ before, ¬ p c) ∧ p y := by
  induction xs with
  | nil => unfold FirstMatch at h; cases h
  | cons x xs ih =>
      unfold FirstMatch at h
      rcases h with ⟨hp, rfl⟩ | ⟨hnp, rest⟩
      · refine ⟨[], xs, rfl, ?_, hp⟩
        intro c hc; cases hc
      · obtain ⟨before, after, heq, hno, hpy⟩ := ih rest
        refine ⟨x :: before, after, by simp [heq], ?_, hpy⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hnp
        · exact hno c hmem

def StringFieldMeaning (self : descriptor.schema.Message) (target : name.Text)
    (answer : Answer descriptor.schema.Column) : Prop :=
  match answer with
  | .Ok field => ∃ before after, self.fields.val = before ++ field :: after ∧
      (∀ c ∈ before, c.name.val ≠ target.val) ∧ field.name.val = target.val ∧
      field.kind = (⟨9, by decide⟩ : Std.U8) ∧ field.repeated = false
  | .Err error => error = descriptor.RegistrationError.InvalidMethodShape ∧
      ((∀ c ∈ self.fields.val, c.name.val ≠ target.val) ∨
       ∃ before field after, self.fields.val = before ++ field :: after ∧
         (∀ c ∈ before, c.name.val ≠ target.val) ∧ field.name.val = target.val ∧
         (field.kind ≠ (⟨9, by decide⟩ : Std.U8) ∨ field.repeated = true))

theorem message_string_field_exact (self : descriptor.schema.Message) (target : name.Text) :
    ∃ answer, descriptor.register.Message.string_field self target = .ok answer ∧
      StringFieldMeaning self target answer := by
  obtain ⟨out, hnamed, hspec⟩ := message_named_exact self target
  unfold descriptor.register.Message.string_field
  simp only [AuthzProof.textAsBytes, bind_ok]
  rw [hnamed]
  simp only [bind_ok]
  cases out with
  | none =>
      have hnone : ∀ c ∈ self.fields.val, c.name.val ≠ target.val :=
        firstMatch_none_no hspec
      refine ⟨.Err .InvalidMethodShape, by simp, rfl, Or.inl hnone⟩
  | some field =>
      obtain ⟨before, after, heq, hno, hlen⟩ := firstMatch_some_decomp hspec
      by_cases shape : field.kind = (⟨9, by decide⟩ : Std.U8) ∧ field.repeated = false
      · have hkind : field.kind = (⟨9, by decide⟩ : Std.U8) := shape.1
        have hrep : field.repeated = false := shape.2
        refine ⟨.Ok field, ?_, ⟨before, after, heq, hno, hlen, hkind, hrep⟩⟩
        simp [hkind, hrep]
      · have hbad : field.kind ≠ (⟨9, by decide⟩ : Std.U8) ∨ field.repeated = true := by
          by_cases hk : field.kind = (⟨9, by decide⟩ : Std.U8)
          · right
            cases hr : field.repeated <;> simp_all
          · exact Or.inl hk
        refine ⟨.Err .InvalidMethodShape, ?_, rfl, Or.inr ⟨before, field, after, heq, hno, hlen, hbad⟩⟩
        by_cases hk : field.kind = (⟨9, by decide⟩ : Std.U8)
        · have hr : field.repeated = true := by
            cases hrep : field.repeated with
            | false => exact absurd ⟨hk, hrep⟩ shape
            | true => rfl
          simp [hk, hr]
        · simp [hk]

-- ---------------------------------------------------------------------------
-- Reused exact service-name and option-text laws.

theorem option_text_matches_iff (value : Option name.Text) (target : name.Text) :
    ∃ b, descriptor.register.option_text_matches value target = .ok b ∧
      (match value with
       | none => b = false
       | some found => b = decide (found = target)) :=
  AuthzProof.CatalogInterpret.option_text_matches_exact value target

theorem service_prefix_exact (resources : Slice descriptor.Resource) :
    ∃ p, descriptor.register.service_prefix resources = .ok p ∧
      (∀ s, p = some s ↔ AuthzProof.Service.Shared resources.val s) ∧
      (p = none ↔ ¬ ∃ s, AuthzProof.Service.Shared resources.val s) :=
  AuthzProof.Service.service_prefix resources

theorem api_name_exact (resources : Slice descriptor.Resource) (explicit : name.Text)
    (result : Answer (Option name.Text)) :
    descriptor.register.api_name resources explicit = .ok result ↔
      AuthzProof.Service.ApiNameResult resources.val explicit result :=
  AuthzProof.Service.api_name resources explicit result

theorem api_name_total_exact (resources : Slice descriptor.Resource) (explicit : name.Text) :
    ∃ result, descriptor.register.api_name resources explicit = .ok result :=
  AuthzProof.Service.api_name_total resources explicit

end AuthzProof.CatalogRegisterPhases
