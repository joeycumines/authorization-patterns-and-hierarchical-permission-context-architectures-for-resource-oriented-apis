module
public import AuthzProof.GatewaySchemaFull

/-! Companion totality and exactness laws for the remaining gateway
    parsing/routing/normalization helpers and schema pipeline. All
    definitions are the unedited generated ones. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
namespace AuthzProof.GatewaySchemaTotal

-- ---------------------------------------------------------------------------
-- bytes_match_at: total and exact prefix-acceptance relation.

namespace GatewayBytes

def BytesMatch (haystack : Slice Std.U8) (offset : Std.Usize) (needle : Slice Std.U8) : Prop :=
  offset.val + needle.val.length ≤ haystack.val.length ∧
    needle.val <+: haystack.val.drop offset.val

private def LoopMatch (haystack : Slice Std.U8) (offset : Std.Usize)
    (needle : Slice Std.U8) (k : Std.Usize) : Prop :=
  needle.val.drop k.val <+: haystack.val.drop (offset.val + k.val)

private theorem loop_runs (haystack : Slice Std.U8) (offset : Std.Usize)
    (needle : Slice Std.U8) (remaining : Nat) :
    ∀ (k : Std.Usize), k.val ≤ needle.val.length →
      offset.val + needle.val.length ≤ haystack.val.length →
      needle.val.length - k.val = remaining →
      ∃ steps b, steps ≤ needle.val.length - k.val + 1 ∧
        Runs (fun j => request.bytes_match_at_loop.body haystack offset needle j)
          k steps (.ok b) ∧
        (b = true ↔ LoopMatch haystack offset needle k) := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro k hk hbound hrem
    by_cases hlt : k.val < needle.val.length
    · have hlt' : k < Slice.len needle := hlt
      have hidxN : Slice.index_usize needle k = .ok needle.val[k.val] :=
        Slice.index_usize_of_lt needle k hlt
      have haddSafe : offset.val + k.val < UScalarTy.Usize.size := by
        have := haystack.bound
        omega
      let pos : Std.Usize := ⟨offset.val + k.val, haddSafe⟩
      have hadd : offset + k = Result.ok pos :=
        UScalar.add_of_lt offset k haddSafe
      have hAtLe : pos.val < haystack.val.length := by
        dsimp [pos]; omega
      have hidxH : Slice.index_usize haystack pos = .ok haystack.val[pos.val] :=
        Slice.index_usize_of_lt haystack pos hAtLe
      have hnextSafe : k.val + 1 < UScalarTy.Usize.size := by
        have := needle.bound; omega
      let next : Std.Usize := ⟨k.val + 1, hnextSafe⟩
      have hknext : k + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt k (⟨1, by decide⟩ : Std.Usize) hnextSafe
      have hnextLe : next.val ≤ needle.val.length := by dsimp [next]; omega
      have hrem' : needle.val.length - next.val < remaining := by
        rw [← hrem]; dsimp [next]; omega
      have hNdrop : needle.val.drop k.val =
          needle.val[k.val] :: needle.val.drop next.val := by
        have hd := List.drop_eq_getElem_cons (l := needle.val) (i := k.val) (h := hlt)
        simp [next]
      have hHdrop : haystack.val.drop (offset.val + k.val) =
          haystack.val[pos.val] :: haystack.val.drop (offset.val + next.val) := by
        have hd := List.drop_eq_getElem_cons (l := haystack.val)
          (i := offset.val + k.val) (h := hAtLe)
        have hidxEq : haystack.val[offset.val + k.val] = haystack.val[pos.val] := rfl
        have hnextEq : offset.val + next.val = (offset.val + k.val) + 1 := by
          dsimp [next]; omega
        rw [← hnextEq, hidxEq] at hd
        exact hd
      by_cases same : haystack.val[pos.val].val = needle.val[k.val].val
      · have hs : haystack.val[pos.val] = needle.val[k.val] :=
          (AuthzProof.Primitives.uscalar_eq_iff _ _).mpr same
        have hLM : LoopMatch haystack offset needle k ↔
            LoopMatch haystack offset needle next := by
          unfold LoopMatch
          rw [hNdrop, hHdrop]
          have hHdrop' : haystack.val[pos.val] :: haystack.val.drop (offset.val + next.val) =
              needle.val[k.val] :: haystack.val.drop (offset.val + next.val) := by
            rw [hs]
          rw [hHdrop', List.cons_prefix_cons]
          simp
        obtain ⟨steps, b, bound, run, spec⟩ := ih _ hrem' next hnextLe hbound rfl
        refine ⟨steps + 1, b, ?_, ?_, ?_⟩
        · dsimp [next] at bound; omega
        · apply Runs.cont (x' := next)
          · unfold request.bytes_match_at_loop.body
            dsimp only
            rw [ite_eq_left hlt']
            simp only [bind_ok, hadd, hidxH, hidxN]
            generalize hcond : (haystack.val[pos.val] != needle.val[k.val]) = b
            cases b with
            | false => simp [hknext]
            | true =>
              exfalso
              have hneEq : haystack.val[pos.val] ≠ needle.val[k.val] :=
                bne_iff_ne.mp hcond
              exact hneEq hs
          · exact run
        · rw [spec, ← hLM]
      · have hne : haystack.val[pos.val] ≠ needle.val[k.val] := by
          intro h; exact same (congrArg UScalar.val h)
        refine ⟨1, false, by omega, ?_, ?_⟩
        · apply Runs.done
          unfold request.bytes_match_at_loop.body
          dsimp only
          rw [ite_eq_left hlt']
          simp only [bind_ok, hadd, hidxH, hidxN]
          generalize hcond : (haystack.val[pos.val] != needle.val[k.val]) = b
          cases b with
          | true => simp
          | false =>
            exfalso
            have hbneTrue : (haystack.val[pos.val] != needle.val[k.val]) = true :=
              bne_iff_ne.mpr hne
            rw [hcond] at hbneTrue
            cases hbneTrue
        · constructor
          · intro hfalse; cases hfalse
          · intro hM
            exfalso
            unfold LoopMatch at hM
            rw [hNdrop, hHdrop] at hM
            rw [List.cons_prefix_cons] at hM
            exact hne hM.1.symm
    · have hkEq : k.val = needle.val.length := Nat.le_antisymm hk (Nat.le_of_not_gt hlt)
      have hnot : ¬ (k < Slice.len needle) := hlt
      refine ⟨1, true, by omega, ?_, ?_⟩
      · apply Runs.done
        unfold request.bytes_match_at_loop.body
        rw [ite_eq_right hnot]
      · constructor
        · intro _; unfold LoopMatch; rw [hkEq, List.drop_length]; simp
        · intro _; rfl

theorem bytes_match_at_total_and_exact (haystack : Slice Std.U8)
    (offset : Std.Usize) (needle : Slice Std.U8)
    (hfit : offset.val + needle.val.length < UScalarTy.Usize.size) :
    ∃ b, request.bytes_match_at haystack offset needle = .ok b ∧
      (b = true ↔ BytesMatch haystack offset needle) := by
  have haddSafe : offset.val + needle.val.length < UScalarTy.Usize.size := hfit
  let totalEnd : Std.Usize := ⟨offset.val + needle.val.length, haddSafe⟩
  have hadd : offset + Slice.len needle = Result.ok totalEnd :=
    UScalar.add_of_lt offset (Slice.len needle) haddSafe
  unfold request.bytes_match_at
  simp only [bind_ok, hadd]
  by_cases over : totalEnd > Slice.len haystack
  · have hover : totalEnd.val > haystack.val.length := over
    have hnotmem : ¬ BytesMatch haystack offset needle := by
      intro h; exact Nat.not_le_of_gt hover h.1
    refine ⟨false, ?_, by simp [hnotmem]⟩
    rw [ite_eq_left over]
  · have hnotover : ¬ totalEnd > Slice.len haystack := over
    have hle : totalEnd.val ≤ haystack.val.length := Nat.le_of_not_gt over
    have hle' : offset.val + needle.val.length ≤ haystack.val.length := hle
    rw [ite_eq_right hnotover]
    obtain ⟨steps, b, bound, run, spec⟩ :=
      loop_runs haystack offset needle needle.val.length (⟨0, by decide⟩)
        (Nat.zero_le _) hle' (by simp)
    have hboundSteps : steps ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val := by
      have hb := needle.bound
      have hsb := haystack.bound
      have := hle'
      dsimp at bound ⊢
      omega
    refine ⟨b, run.iterate_eq hboundSteps, ?_⟩
    rw [spec]
    unfold LoopMatch BytesMatch
    constructor
    · intro h
      exact ⟨hle', by simpa using h⟩
    · intro h
      exact h.2

end GatewayBytes


private theorem loop_total_by_rank_aux {σ β : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ β)) (Inv : σ → Prop) (rank : σ → Nat)
    (hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y)
    (hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x)
    (hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow)
    (hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x) :
    ∀ x, Inv x → Total (loop body x) := by
  have hrun : ∀ n, ∀ x, Inv x → rank x = n →
      ∃ m y, m ≤ rank x + 1 ∧ Runs body x m (.ok y) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hrankx
      obtain ⟨flow, hflow⟩ := hbody x hx
      cases flow with
      | done y => exact ⟨1, y, by omega, .done hflow⟩
      | cont y =>
        have hy : Inv y := hInv x hx y hflow
        have hlt : rank y < rank x := hrank x y hx hflow
        obtain ⟨m, z, hm, run⟩ := ih (rank y) (by omega) y hy rfl
        exact ⟨m + 1, z, by omega, .cont hflow run⟩
  intro x hx
  obtain ⟨m, y, hm, run⟩ := hrun (rank x) x hx rfl
  have hle : m ≤ LoopBound.steps x := Nat.le_trans hm (hfit x hx)
  exact ⟨y, by simpa [loop] using run.iterate_eq hle⟩

namespace GatewayRouteExtra

theorem append_captured_segment_total_shape (captured : alloc.vec.Vec Std.U8)
    (seg : name.Text)
    (hcap : captured.val.length + seg.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, request.append_captured_segment captured seg = .ok out ∧
      out.val.length ≤ captured.val.length + seg.val.length + 1 := by
  obtain ⟨b, hb⟩ : ∃ b, alloc.vec.Vec.is_empty captured = .ok b :=
    ⟨decide (captured.val = []), AuthzProof.Primitives.slice_is_empty_exact captured⟩
  unfold request.append_captured_segment
  simp only [hb, bind_ok]
  cases b with
  | true =>
    have hfits : captured.val.length + seg.val.length < UScalarTy.Usize.size := by omega
    let out : alloc.vec.Vec Std.U8 :=
      ⟨captured.val ++ seg.val, by simpa using hfits⟩
    have hext := alloc.vec.Vec.extend_from_slice_of_identity
      (inst := core.clone.CloneU8) (v := captured) (out := out) (s := seg)
      (by intros; rfl) hfits rfl
    refine ⟨out, ?_, ?_⟩
    · simp [AuthzProof.textAsBytes, hext]
    · simp [out]
  | false =>
    have hpushFits : captured.val.length + 1 < UScalarTy.Usize.size := by omega
    let pushed : alloc.vec.Vec Std.U8 :=
      ⟨captured.val ++ [⟨47, by decide⟩], by simpa using hpushFits⟩
    have hpush : captured.push (⟨47, by decide⟩ : Std.U8) = .ok pushed :=
      alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    have hfits : pushed.val.length + seg.val.length < UScalarTy.Usize.size := by
      simp [pushed]; omega
    let out : alloc.vec.Vec Std.U8 :=
      ⟨pushed.val ++ seg.val, by simpa using hfits⟩
    have hext := alloc.vec.Vec.extend_from_slice_of_identity
      (inst := core.clone.CloneU8) (v := pushed) (out := out) (s := seg)
      (by intros; rfl) hfits rfl
    refine ⟨out, ?_, ?_⟩
    · simp [AuthzProof.textAsBytes, hpush, hext]
    · simp [out, pushed]; omega

def segmentCostFrom (segments : Slice name.Text) (start : Std.Usize) : Nat :=
  ((segments.val.drop start.val).map fun t => t.val.length + 1).sum

private theorem append_rest_segments_loop_total (segments : Slice name.Text)
    (is_capture : Bool) (captured : alloc.vec.Vec Std.U8) (start : Std.Usize)
    (hstart : start.val ≤ segments.val.length)
    (hcap : captured.val.length + segmentCostFrom segments start <
      UScalarTy.Usize.size) :
    Total (request.append_rest_segments_loop segments is_capture captured start) := by
  let body : alloc.vec.Vec Std.U8 × Std.Usize →
      Result (ControlFlow (alloc.vec.Vec Std.U8 × Std.Usize) (alloc.vec.Vec Std.U8)) :=
    fun x => request.append_rest_segments_loop.body segments is_capture x.1 x.2
  let Inv : alloc.vec.Vec Std.U8 × Std.Usize → Prop := fun x =>
    x.2.val ≤ segments.val.length ∧
      x.1.val.length + segmentCostFrom segments x.2 < UScalarTy.Usize.size
  let rank : alloc.vec.Vec Std.U8 × Std.Usize → Nat :=
    fun x => segments.val.length - x.2.val
  have hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow := by
    rintro ⟨cap, k⟩ hx
    rcases hx with ⟨hk, hroom⟩
    dsimp only at hk hroom
    unfold body request.append_rest_segments_loop.body
    dsimp only
    by_cases hlt : k.val < segments.val.length
    · have hlt' : k < Slice.len segments := hlt
      have hdrop : segments.val.drop k.val =
          segments.val[k.val] :: segments.val.drop (k.val + 1) :=
        List.drop_eq_getElem_cons (l := segments.val) (i := k.val) (h := hlt)
      have hcost : segmentCostFrom segments k =
          (segments.val[k.val].val.length + 1) +
            segmentCostFrom segments ⟨k.val + 1, by have := segments.bound; omega⟩ := by
        unfold segmentCostFrom
        have hnext : (⟨k.val + 1, by have := segments.bound; omega⟩ : Std.Usize).val =
            k.val + 1 := rfl
        rw [hnext, hdrop, List.map_cons, List.sum_cons]
      rw [ite_eq_left hlt']
      have hroom' : cap.val.length + segmentCostFrom segments k <
          UScalarTy.Usize.size := hroom
      cases is_capture with
      | false =>
        have hnextSafe : k.val + 1 < UScalarTy.Usize.size := by
          have := segments.bound; omega
        let next : Std.Usize := ⟨k.val + 1, hnextSafe⟩
        have hadd : k + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
          UScalar.add_of_lt k (⟨1, by decide⟩ : Std.Usize) hnextSafe
        simp only [bind_ok, hadd]
        exact ⟨ControlFlow.cont (cap, next), rfl⟩
      | true =>
        have hidx : Slice.index_usize segments k = .ok segments.val[k.val] :=
          Slice.index_usize_of_lt segments k hlt
        simp only [bind_ok, hidx]
        have hsegRoom : cap.val.length + segments.val[k.val].val.length + 1 <
            UScalarTy.Usize.size := by
          have hc := hcost
          have hrestNonneg : 0 ≤ segmentCostFrom segments
              ⟨k.val + 1, by have := segments.bound; omega⟩ := Nat.zero_le _
          omega
        obtain ⟨out, hout, houtLe⟩ :=
          append_captured_segment_total_shape cap segments.val[k.val] hsegRoom
        rw [hout]
        simp only [bind_ok]
        have hnextSafe : k.val + 1 < UScalarTy.Usize.size := by
          have := segments.bound; omega
        let next : Std.Usize := ⟨k.val + 1, hnextSafe⟩
        have hadd : k + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
          UScalar.add_of_lt k (⟨1, by decide⟩ : Std.Usize) hnextSafe
        simp only [hadd]
        exact ⟨ControlFlow.cont (out, next), rfl⟩
    · have hkEq : k.val = segments.val.length := Nat.le_antisymm hk (Nat.le_of_not_gt hlt)
      have hnot : ¬ (k < Slice.len segments) := hlt
      rw [ite_eq_right hnot]
      exact ⟨_, rfl⟩
  have hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y := by
    rintro ⟨cap, k⟩ hx y hcont
    rcases hx with ⟨hk, hroom⟩
    dsimp only at hk hroom
    unfold body at hcont
    unfold request.append_rest_segments_loop.body at hcont
    dsimp only at hcont
    by_cases hlt : k.val < segments.val.length
    · have hlt' : k < Slice.len segments := hlt
      rw [ite_eq_left hlt'] at hcont
      have hnextSafe : k.val + 1 < UScalarTy.Usize.size := by
        have := segments.bound; omega
      let next : Std.Usize := ⟨k.val + 1, hnextSafe⟩
      have hnextVal : next.val = k.val + 1 := rfl
      have hadd : k + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt k (⟨1, by decide⟩ : Std.Usize) hnextSafe
      have hcost : segmentCostFrom segments k =
          (segments.val[k.val].val.length + 1) + segmentCostFrom segments next := by
        unfold segmentCostFrom
        have hd := List.drop_eq_getElem_cons (l := segments.val) (i := k.val) (h := hlt)
        rw [hd, List.map_cons, List.sum_cons]
        congr 1
      cases is_capture with
      | false =>
        simp only [bind_ok, hadd] at hcont
        have hy : y = (cap, next) := by
          injection hcont with hres
          injection hres with hpair
          exact hpair.symm
        rw [hy]
        refine ⟨?_, ?_⟩
        · show next.val ≤ segments.val.length; dsimp [next]; omega
        · have hc := hcost; have hr : 0 ≤ segmentCostFrom segments next := Nat.zero_le _
          change cap.val.length + segmentCostFrom segments next < UScalarTy.Usize.size
          rw [hc] at hroom
          omega
      | true =>
        have hidx : Slice.index_usize segments k = .ok segments.val[k.val] :=
          Slice.index_usize_of_lt segments k hlt
        simp only [bind_ok, hidx] at hcont
        have hsegRoom : cap.val.length + segments.val[k.val].val.length + 1 <
            UScalarTy.Usize.size := by
          have hc := hcost
          have hr : 0 ≤ segmentCostFrom segments next := Nat.zero_le _
          rw [hc] at hroom
          omega
        obtain ⟨out, hout, houtLe⟩ :=
          append_captured_segment_total_shape cap segments.val[k.val] hsegRoom
        rw [hout] at hcont
        simp only [bind_ok] at hcont
        simp only [hadd] at hcont
        have hy : y = (out, next) := by
          injection hcont with hres
          injection hres with hpair
          exact hpair.symm
        rw [hy]
        refine ⟨?_, ?_⟩
        · show next.val ≤ segments.val.length; dsimp [next]; omega
        · have hc := hcost; have hr : 0 ≤ segmentCostFrom segments next := Nat.zero_le _
          change out.val.length + segmentCostFrom segments next < UScalarTy.Usize.size
          rw [hc] at hroom
          omega
    · have hnot : ¬ (k < Slice.len segments) := hlt
      rw [ite_eq_right hnot] at hcont
      simp at hcont
  have hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x := by
    rintro ⟨cap, k⟩ y hx hcont
    rcases hx with ⟨hk, hroom⟩
    dsimp only at hk hroom
    unfold body at hcont
    unfold request.append_rest_segments_loop.body at hcont
    dsimp only at hcont
    by_cases hlt : k.val < segments.val.length
    · have hlt' : k < Slice.len segments := hlt
      rw [ite_eq_left hlt'] at hcont
      have hnextSafe : k.val + 1 < UScalarTy.Usize.size := by
        have := segments.bound; omega
      let next : Std.Usize := ⟨k.val + 1, hnextSafe⟩
      have hadd : k + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt k (⟨1, by decide⟩ : Std.Usize) hnextSafe
      cases is_capture with
      | false =>
        simp only [bind_ok, hadd] at hcont
        have hy : y = (cap, next) := by
          injection hcont with hres
          injection hres with hpair
          exact hpair.symm
        rw [hy]
        change segments.val.length - next.val < segments.val.length - k.val
        dsimp [next]; omega
      | true =>
        have hidx : Slice.index_usize segments k = .ok segments.val[k.val] :=
          Slice.index_usize_of_lt segments k hlt
        simp only [bind_ok, hidx] at hcont
        have hsegRoom : cap.val.length + segments.val[k.val].val.length + 1 <
            UScalarTy.Usize.size := by
          have hdrop : segments.val.drop k.val =
              segments.val[k.val] :: segments.val.drop (k.val + 1) :=
            List.drop_eq_getElem_cons (l := segments.val) (i := k.val) (h := hlt)
          have hcost : segmentCostFrom segments k =
              (segments.val[k.val].val.length + 1) +
                segmentCostFrom segments ⟨k.val + 1, by have := segments.bound; omega⟩ := by
            unfold segmentCostFrom
            have hnext : (⟨k.val + 1, by have := segments.bound; omega⟩ : Std.Usize).val =
                k.val + 1 := rfl
            rw [hnext, hdrop, List.map_cons, List.sum_cons]
          have hr : 0 ≤ segmentCostFrom segments
              ⟨k.val + 1, by have := segments.bound; omega⟩ := Nat.zero_le _
          omega
        obtain ⟨out, hout, _⟩ :=
          append_captured_segment_total_shape cap segments.val[k.val] hsegRoom
        rw [hout] at hcont
        simp only [bind_ok] at hcont
        simp only [hadd] at hcont
        have hy : y = (out, next) := by
          injection hcont with hres
          injection hres with hpair
          exact hpair.symm
        rw [hy]
        change segments.val.length - next.val < segments.val.length - k.val
        dsimp [next]; omega
    · have hnot : ¬ (k < Slice.len segments) := hlt
      rw [ite_eq_right hnot] at hcont
      simp at hcont
  have hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x := by
    rintro ⟨cap, k⟩ hx
    rcases hx with ⟨hk, hroom⟩
    dsimp only at hk hroom
    change (segments.val.length - k.val) + 1 ≤ UScalarTy.Usize.size - k.val
    have hb := segments.bound
    omega
  exact loop_total_by_rank_aux body Inv rank hInv hfit hbody hrank
    (captured, start) ⟨hstart, hcap⟩

theorem append_rest_segments_total (segments : Slice name.Text) (start : Std.Usize)
    (is_capture : Bool) (captured : alloc.vec.Vec Std.U8)
    (hstart : start.val ≤ segments.val.length)
    (hcap : captured.val.length + segmentCostFrom segments start <
      UScalarTy.Usize.size) :
    Total (request.append_rest_segments segments start is_capture captured) := by
  unfold request.append_rest_segments
  exact append_rest_segments_loop_total segments is_capture captured start hstart hcap

end GatewayRouteExtra


theorem find_query_split_exists (target : Slice Std.U8) :
    ∃ (index : Std.Usize) (front queryRaw : Slice Std.U8),
      request.find_query_start target = .ok index ∧
      core.slice.Slice.split_at target index = .ok (front, queryRaw) := by
  obtain ⟨index, hfind, hle⟩ := GatewaySearch.find_query_start_ok target
  obtain ⟨front, queryRaw, hsplit, _, _⟩ :=
    Aeneas.Bounded.split_at_spec target index hle
  exact ⟨index, front, queryRaw, hfind, hsplit⟩


namespace GatewayParseExtra

theorem match_raw_body_loop_total (raw : Slice Std.U8) (suffix_start : Std.Usize)
    (i : Std.Usize) (hi : i.val ≤ raw.val.length) :
    Total (request.match_raw_body_loop raw suffix_start i) := by
  let body : Std.Usize → Result (ControlFlow Std.Usize Std.Usize) :=
    fun j => request.match_raw_body_loop.body raw suffix_start j
  let Inv : Std.Usize → Prop := fun j => j.val ≤ raw.val.length
  let rank : Std.Usize → Nat := fun j => raw.val.length - j.val
  have hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow := by
    intro x hx
    dsimp only [Inv] at hx
    unfold body request.match_raw_body_loop.body
    dsimp only
    by_cases hlt : x.val < raw.val.length
    · have hlt' : x < Slice.len raw := hlt
      rw [ite_eq_left hlt']
      have hidx : Slice.index_usize raw x = .ok raw.val[x.val] :=
        Slice.index_usize_of_lt raw x hlt
      rw [hidx]
      simp only [bind_ok]
      have hnextSafe : x.val + 1 < UScalarTy.Usize.size := by
        have := raw.bound; omega
      let next : Std.Usize := ⟨x.val + 1, hnextSafe⟩
      have hadd : x + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hnextSafe
      split
      · exact ⟨.done x, rfl⟩
      · simp only [hadd]
        exact ⟨.cont next, rfl⟩
    · have hnot : ¬ (x < Slice.len raw) := hlt
      rw [ite_eq_right hnot]
      exact ⟨.done suffix_start, rfl⟩
  have hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y := by
    intro x hx y hc
    dsimp only [Inv] at hx ⊢
    unfold body at hc
    unfold request.match_raw_body_loop.body at hc
    dsimp only at hc
    by_cases hlt : x.val < raw.val.length
    · have hlt' : x < Slice.len raw := hlt
      rw [ite_eq_left hlt'] at hc
      have hidx : Slice.index_usize raw x = .ok raw.val[x.val] :=
        Slice.index_usize_of_lt raw x hlt
      rw [hidx] at hc
      simp only [bind_ok] at hc
      have hnextSafe : x.val + 1 < UScalarTy.Usize.size := by
        have := raw.bound; omega
      let next : Std.Usize := ⟨x.val + 1, hnextSafe⟩
      have hadd : x + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hnextSafe
      split at hc
      · cases hc
      · simp only [hadd] at hc
        have hy : y = next := by
          injection hc with hres
          injection hres with hpair
          first | exact hpair | exact hpair.symm
        rw [hy]
        show next.val ≤ raw.val.length
        dsimp [next]; omega
    · have hnot : ¬ (x < Slice.len raw) := hlt
      rw [ite_eq_right hnot] at hc
      simp at hc
  have hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x := by
    intro x y hx hc
    dsimp only [Inv] at hx
    unfold body at hc
    unfold request.match_raw_body_loop.body at hc
    dsimp only at hc
    by_cases hlt : x.val < raw.val.length
    · have hlt' : x < Slice.len raw := hlt
      rw [ite_eq_left hlt'] at hc
      have hidx : Slice.index_usize raw x = .ok raw.val[x.val] :=
        Slice.index_usize_of_lt raw x hlt
      rw [hidx] at hc
      simp only [bind_ok] at hc
      have hnextSafe : x.val + 1 < UScalarTy.Usize.size := by
        have := raw.bound; omega
      let next : Std.Usize := ⟨x.val + 1, hnextSafe⟩
      have hadd : x + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hnextSafe
      split at hc
      · cases hc
      · simp only [hadd] at hc
        have hy : y = next := by
          injection hc with hres
          injection hres with hpair
          first | exact hpair | exact hpair.symm
        rw [hy]
        change raw.val.length - next.val < raw.val.length - x.val
        dsimp [next]; omega
    · have hnot : ¬ (x < Slice.len raw) := hlt
      rw [ite_eq_right hnot] at hc
      simp at hc
  have hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x := by
    intro x hx
    dsimp only [Inv] at hx
    change (raw.val.length - x.val) + 1 ≤ UScalarTy.Usize.size - x.val
    have hb := raw.bound
    omega
  exact loop_total_by_rank_aux body Inv rank hInv hfit hbody hrank i hi

theorem match_raw_body_total (template : name.Text) :
    Total (request.match_raw_body template) := by
  obtain ⟨suffixStart, hloop⟩ :=
    match_raw_body_loop_total template (Slice.len template) (⟨0, by decide⟩)
      (Nat.zero_le _)
  unfold request.match_raw_body
  simp only [AuthzProof.textAsBytes, bind_ok, hloop]
  by_cases hsame : suffixStart = Slice.len template
  · have hfrom : name.Text.Insts.CoreConvertFromShared0Str.from
        (Str.ofBytes [42]) = .ok (Str.ofBytes [42]).bytes :=
      AuthzProof.textFrom (Str.ofBytes [42])
    simp only [hsame, ite_true, bind_ok, hfrom]
    exact ⟨some (some (Str.ofBytes [42]).bytes), rfl⟩
  · have hnot : ¬ suffixStart = Slice.len template := hsame
    simp only [hnot, ite_false]
    by_cases hgt : suffixStart > (⟨0, by decide⟩ : Std.Usize)
    · simp only [hgt, ite_true]
      exact ⟨some none, rfl⟩
    · have hnotgt : ¬ suffixStart > (⟨0, by decide⟩ : Std.Usize) := hgt
      simp only [hnotgt, ite_false]
      exact ⟨some none, rfl⟩

end GatewayParseExtra

end AuthzProof.GatewaySchemaTotal
