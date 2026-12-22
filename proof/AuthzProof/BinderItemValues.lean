module
public import AuthzProof.BinderContainer
public import AuthzProof.BinderFlags
public import AuthzProof.Containers
public import AuthzProof.BindingReads

/-! Values supplied by a batch item and its hoisted batch fields (§4.2).
    Proves exact `Gives Eq` contracts for byte matching, `item_field`,
    `first_segment_bytes`, `hoisted_field`, `scalar_item`, `field_text`,
    `top_parent_text`, `inherits_parent`, and `item_values`. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Gives RequestPaths BindingReads

private theorem str_eq_of_bytes {a b : Str} (h : a.bytes.val = b.bytes.val) : a = b := by
  cases a; cases b
  exact congrArg Str.mk (Slice.val_inj h)

private theorem str_ne_eval (a b : Str) :
    core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString a b = .ok (decide (a ≠ b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  change (alloc.string.String.eq a b >>= fun r => Result.ok (!r)) = _
  rw [textEquality a b, bind_ok]
  by_cases h : a = b <;> simp [h]

private theorem from_utf8_total (bs : Slice Std.U8) :
    ∃ r, alloc.string.String.from_utf8 bs = .ok r ∧
      match r with
      | .Ok t => t.bytes.val = bs.val ∧ Utf8Valid bs.val
      | .Err _ => ¬ Utf8Valid bs.val :=
  Triple.total (BindingReads.owned_parse bs) trivial

private theorem parse_text_opt_runs (bytes : Slice Std.U8)
    (live : bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    ∃ o, request.parse_text_opt bytes = .ok o ∧
      Pick (Utf8Valid bytes.val) (fun o' => ∃ t, o' = some t ∧ t.bytes.val = bytes.val)
        (· = none) o := by
  unfold request.parse_text_opt
  rw [(Storage.byte_copy bytes live).1, bind_ok]
  obtain ⟨r, hrun, hr⟩ := from_utf8_total bytes
  rw [hrun, bind_ok]
  cases r with
  | Ok t => exact ⟨some t, rfl, .inl ⟨hr.2, t, rfl, hr.1⟩⟩
  | Err _ => exact ⟨none, rfl, .inr ⟨hr, rfl⟩⟩

private theorem parse_text_opt_input {bytes : Slice Std.U8} {t : Str}
    (h : Pick (Utf8Valid bytes.val) (fun o' => ∃ s, o' = some s ∧ s.bytes.val = bytes.val)
      (· = none) (some t)) :
    Utf8Valid t.bytes.val ∧ t.bytes.val = bytes.val := by
  rcases h with ⟨valid, s, eq, sb⟩ | ⟨_, nope⟩
  · cases Option.some.inj eq; exact ⟨sb.symm ▸ valid, sb⟩
  · cases nope

/-! ## `bytes_match_at` -/

def BytesMatchAt (haystack : List Std.U8) (offset : Nat) (needle : List Std.U8) : Prop :=
  offset + needle.length ≤ haystack.length ∧
    ∀ j < needle.length, haystack[offset + j]? = needle[j]?

private theorem bytes_match_loop_runs (haystack : Slice Std.U8) (offset : Std.Usize) (needle : Slice Std.U8)
    (fit : offset.val + needle.val.length ≤ haystack.val.length)
    (room : offset.val + needle.val.length < UScalarTy.Usize.size) :
    ∀ (k : Std.Usize), k.val ≤ needle.val.length →
      ∃ n b, n ≤ needle.val.length - k.val + 1 ∧
        Runs (request.bytes_match_at_loop.body haystack offset needle) k n (.ok b) ∧
        (b = true ↔ ∀ j, k.val ≤ j → j < needle.val.length →
          haystack.val[offset.val + j]? = needle.val[j]?) := by
  intro k hk
  suffices aux : ∀ (m : Nat) (k : Std.Usize), k.val ≤ needle.val.length →
      needle.val.length - k.val = m →
      ∃ n b, n ≤ m + 1 ∧
        Runs (request.bytes_match_at_loop.body haystack offset needle) k n (.ok b) ∧
        (b = true ↔ ∀ j, k.val ≤ j → j < needle.val.length →
          haystack.val[offset.val + j]? = needle.val[j]?) from
    aux (needle.val.length - k.val) k hk rfl
  intro m
  induction m with
  | zero =>
    intro k hk hm
    have not_lt : ¬ k < needle.len := by change ¬ k.val < needle.len.val; rw [needle.len_val]; omega
    refine ⟨1, true, Nat.le_refl _, .done ?_, by simp; intro j hj1 hj2; omega⟩
    simp only [request.bytes_match_at_loop.body, ite_eq_right not_lt]
  | succ m ih =>
    intro k hk hm
    have more : k.val < needle.val.length := by omega
    have k_lt : k < needle.len := by change k.val < needle.len.val; rw [needle.len_val]; exact more
    have ok_lt : offset.val + k.val < haystack.val.length := by omega
    have ok_room : offset.val + k.val < UScalarTy.Usize.size := by omega
    have add_ok : (offset + k : Result Std.Usize) = .ok ⟨offset.val + k.val, ok_room⟩ :=
      UScalar.add_of_lt offset k ok_room
    have h_idx : Slice.index_usize haystack ⟨offset.val + k.val, ok_room⟩ =
        .ok haystack.val[offset.val + k.val] := Slice.index_usize_of_lt _ _ ok_lt
    have n_idx : Slice.index_usize needle k = .ok needle.val[k.val] := Slice.index_usize_of_lt _ _ more
    by_cases eq : haystack.val[offset.val + k.val] = needle.val[k.val]
    · have k1_room : k.val + 1 < UScalarTy.Usize.size := by omega
      have inc : (k + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨k.val + 1, k1_room⟩ :=
        UScalar.add_of_lt k ⟨1, by decide⟩ k1_room
      have step : request.bytes_match_at_loop.body haystack offset needle k = .ok (.cont ⟨k.val + 1, k1_room⟩) := by
        simp only [request.bytes_match_at_loop.body, ite_eq_left k_lt, add_ok, bind_ok,
          h_idx, n_idx, eq, bne_self_eq_false, Bool.false_eq_true, ite_false, inc]
      obtain ⟨n, b, hn, run, hiff⟩ := ih ⟨k.val + 1, k1_room⟩ (by change k.val + 1 ≤ _; omega)
        (by change needle.val.length - (k.val + 1) = m; omega)
      refine ⟨n + 1, b, Nat.succ_le_succ hn, .cont step run, ?_⟩
      rw [hiff]
      constructor
      · intro h j hj1 hj2
        by_cases je : j = k.val
        · rw [je, List.getElem?_eq_getElem ok_lt, List.getElem?_eq_getElem more, eq]
        · exact h j (show k.val + 1 ≤ j by change k.val ≤ j at hj1; omega) hj2
      · intro h j hj1 hj2
        exact h j (Nat.le_of_succ_le hj1) hj2
    · have neq : (haystack.val[offset.val + k.val] != needle.val[k.val]) = true := bne_iff_ne.mpr eq
      have step : request.bytes_match_at_loop.body haystack offset needle k = .ok (.done false) := by
        simp only [request.bytes_match_at_loop.body, ite_eq_left k_lt, add_ok, bind_ok,
          h_idx, n_idx, neq, ite_true]
      refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done step, ?_⟩
      constructor
      · intro h; cases h
      · intro hall
        have bad := hall k.val (Nat.le_refl _) more
        rw [List.getElem?_eq_getElem ok_lt, List.getElem?_eq_getElem more] at bad
        exact (eq (Option.some.inj bad)).elim

theorem bytes_match_at_exact (haystack : Slice Std.U8) (offset : Std.Usize) (needle : Slice Std.U8)
    (room : offset.val + needle.val.length < UScalarTy.Usize.size) :
    Gives Eq (request.bytes_match_at haystack offset needle)
      (fun b => b = true ↔ BytesMatchAt haystack.val offset.val needle.val) := by
  have sum_eq : (offset + needle.len : Result Std.Usize) =
      .ok ⟨offset.val + needle.val.length, room⟩ := by
    simpa [needle.len_val] using UScalar.add_of_lt offset needle.len (by simpa [needle.len_val] using room)
  have hrun_total : ∃ b, request.bytes_match_at haystack offset needle = .ok b ∧
      (b = true ↔ BytesMatchAt haystack.val offset.val needle.val) := by
    unfold request.bytes_match_at
    dsimp only
    rw [sum_eq, bind_ok]
    by_cases fit : offset.val + needle.val.length ≤ haystack.val.length
    · have not_gt : ¬ (⟨offset.val + needle.val.length, room⟩ : Std.Usize) > haystack.len := by
        change ¬ offset.val + needle.val.length > haystack.len.val
        rw [haystack.len_val]; omega
      rw [ite_eq_right not_gt]
      obtain ⟨n, b, hn, run, hiff⟩ := bytes_match_loop_runs haystack offset needle fit room ⟨0, by decide⟩ (Nat.zero_le _)
      have budget : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
        simp only [LoopBound.steps]
        have := needle.bound
        change n ≤ needle.val.length - 0 + 1 at hn
        omega
      refine ⟨b, run.iterate_eq budget, hiff.trans ?_⟩
      exact ⟨fun h => ⟨fit, fun j hj => h j (Nat.zero_le _) hj⟩, fun h j _ hj => h.2 j hj⟩
    · have gt : (⟨offset.val + needle.val.length, room⟩ : Std.Usize) > haystack.len := by
        change offset.val + needle.val.length > haystack.len.val
        rw [haystack.len_val]; omega
      rw [ite_eq_left gt]
      exact ⟨false, rfl, by simp [BytesMatchAt, fit]⟩
  obtain ⟨b, hb, hiff⟩ := hrun_total
  exact of_total ⟨b, hb, hiff⟩ fun x y hx hy => Bool.eq_iff_iff.mpr (hx.trans hy.symm)

/-! ## `item_field` -/

def BracketedAt (raw pref : List Std.U8) (i : Nat) : Prop :=
  BytesMatchAt raw i pref ∧
    raw[i + pref.length]? = some ⟨91, by decide⟩ ∧
    raw[i + pref.length + 1]? = some ⟨93, by decide⟩

def ItemSuffixStart (raw pref : List Std.U8) (i : Nat) : Nat :=
  let after := i + pref.length + 2
  if raw[after]? = some ⟨46, by decide⟩ then after + 1 else after

def ItemFieldOf (path container out : Str) : Prop :=
  Pick (∃ i, BracketedAt path.bytes.val container.bytes.val i)
    (fun o => ∃ i, BracketedAt path.bytes.val container.bytes.val i ∧
      (∀ j < i, ¬ BracketedAt path.bytes.val container.bytes.val j) ∧
      let tail := path.bytes.val.drop (ItemSuffixStart path.bytes.val container.bytes.val i)
      Pick (Utf8Valid tail) (fun s => s.bytes.val = tail) (· = Str.ofBytes []) o)
    (· = path) out

theorem ItemFieldOf.unique {path container a b : Str}
    (h : ItemFieldOf path container a) (j : ItemFieldOf path container b) : a = b := by
  unfold ItemFieldOf at h j
  by_cases ex : ∃ i, BracketedAt path.bytes.val container.bytes.val i
  · rw [pick_true ex] at h j
    obtain ⟨i, hbi, hfi, hta⟩ := h
    obtain ⟨k, hbk, hfk, htb⟩ := j
    have same : i = k := by
      rcases Nat.lt_trichotomy i k with lt | eq | gt
      · exact (hfk i lt hbi).elim
      · exact eq
      · exact (hfi k gt hbk).elim
    subst k
    dsimp only at hta htb
    by_cases hv : Utf8Valid (path.bytes.val.drop (ItemSuffixStart path.bytes.val container.bytes.val i))
    · rw [pick_true hv] at hta htb
      exact str_eq_of_bytes (hta.trans htb.symm)
    · rw [pick_false hv] at hta htb
      exact hta.trans htb.symm
  · rw [pick_false ex] at h j
    exact h.trans j.symm

theorem ItemFieldOf.input {path container out : Str}
    (valid : Utf8Valid path.bytes.val) (h : ItemFieldOf path container out) :
    Utf8Valid out.bytes.val ∧ out.bytes.val.length ≤ path.bytes.val.length := by
  rcases h with ⟨_, i, _, _, ht⟩ | ⟨_, eq⟩
  · rcases ht with ⟨hv, heq⟩ | ⟨_, eq⟩
    · rw [heq]; exact ⟨hv, List.length_drop .. ▸ Nat.sub_le ..⟩
    · rw [eq]; exact ⟨.nil, Nat.zero_le _⟩
  · rw [eq]; exact ⟨valid, Nat.le_refl _⟩

private theorem item_field_hit_step (path container : Str) (i : Std.Usize)
    (room : path.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size)
    (live : path.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax)
    (fits : i.val + container.bytes.val.length + 2 ≤ path.bytes.val.length)
    (hhit : BracketedAt path.bytes.val container.bytes.val i.val) :
    ∃ out, request.item_field_loop.body path path.bytes container.bytes i = .ok (.done out) ∧
      let tail := path.bytes.val.drop (ItemSuffixStart path.bytes.val container.bytes.val i.val)
      Pick (Utf8Valid tail) (fun s => s.bytes.val = tail) (· = Str.ofBytes []) out := by
  let raw := path.bytes
  let pref := container.bytes
  have hraw : raw.val = path.bytes.val := rfl
  have hpref : pref.val = container.bytes.val := rfl
  have r2 : i.val + pref.val.length < UScalarTy.Usize.size := by rw [hpref]; omega
  have r3 : i.val + pref.val.length + 2 < UScalarTy.Usize.size := by rw [hpref]; omega
  have r1 : i.val + pref.val.length + 1 < UScalarTy.Usize.size := by rw [hpref]; omega
  have add1 : (i + pref.len : Result Std.Usize) = .ok ⟨i.val + pref.val.length, r2⟩ := by
    simpa [pref.len_val] using UScalar.add_of_lt i pref.len (by simpa [pref.len_val] using r2)
  have add2 : ((⟨i.val + pref.val.length, r2⟩ : Std.Usize) + (⟨2, by decide⟩ : Std.Usize) : Result Std.Usize) =
      .ok ⟨i.val + pref.val.length + 2, r3⟩ :=
    UScalar.add_of_lt (⟨i.val + pref.val.length, r2⟩ : Std.Usize) (⟨2, by decide⟩ : Std.Usize) r3
  have add93 : ((⟨i.val + pref.val.length, r2⟩ : Std.Usize) + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) =
      .ok ⟨i.val + pref.val.length + 1, r1⟩ :=
    UScalar.add_of_lt (⟨i.val + pref.val.length, r2⟩ : Std.Usize) (⟨1, by decide⟩ : Std.Usize) r1
  have le_raw : (⟨i.val + pref.val.length + 2, r3⟩ : Std.Usize) ≤ raw.len := by
    change i.val + pref.val.length + 2 ≤ raw.len.val
    rw [raw.len_val, hraw, hpref]; exact fits
  obtain ⟨b, _, bmatch, rfl, bspec⟩ := bytes_match_at_exact raw i pref r2
  have hb : b = true := ((bspec b).mpr rfl).mpr hhit.1
  subst hb
  have idx91_lt : i.val + pref.val.length < raw.val.length := by rw [hraw, hpref]; omega
  have idx93_lt : i.val + pref.val.length + 1 < raw.val.length := by rw [hraw, hpref]; omega
  have h91 : raw.val[i.val + pref.val.length] = ⟨91, by decide⟩ := by
    have := hhit.2.1; rw [← hraw, ← hpref, List.getElem?_eq_getElem idx91_lt, Option.some.injEq] at this; exact this
  have h93 : raw.val[i.val + pref.val.length + 1] = ⟨93, by decide⟩ := by
    have := hhit.2.2; rw [← hraw, ← hpref, List.getElem?_eq_getElem idx93_lt, Option.some.injEq] at this; exact this
  let after := i.val + pref.val.length + 2
  let stVal := ItemSuffixStart raw.val pref.val i.val
  have st_le : stVal ≤ raw.val.length := by
    unfold stVal ItemSuffixStart; dsimp only
    by_cases h : raw.val[after]? = some ⟨46, by decide⟩
    · rw [ite_eq_left h]; have := (List.getElem?_eq_some_iff.mp h).1; omega
    · rw [ite_eq_right h]; omega
  let st : Std.Usize := ⟨stVal, Nat.lt_of_le_of_lt st_le raw.bound⟩
  have split_ok : core.slice.Slice.split_at raw st =
      .ok (⟨raw.val.take stVal, by rw [List.length_take]; exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) raw.bound⟩,
           ⟨raw.val.drop stVal, by rw [List.length_drop]; exact Nat.lt_of_le_of_lt (Nat.sub_le ..) raw.bound⟩) := by
    unfold core.slice.Slice.split_at
    rw [dite_eq_left (by simpa [raw.len_val] using st_le)]
    congr 1
    exact Prod.ext (Slice.val_inj (by rw [Slice.window_val])) (Slice.val_inj (by rw [Slice.window_val, suffix_eq_drop]))
  let tailSlice : Slice Std.U8 :=
    ⟨raw.val.drop stVal, by rw [List.length_drop]; exact Nat.lt_of_le_of_lt (Nat.sub_le ..) raw.bound⟩
  have tail_live : tailSlice.val.length ≤ Aeneas.Bounded.Capacity.isizeMax := by
    simp only [tailSlice, List.length_drop, hraw]; omega
  have copy_ok := (Storage.byte_copy tailSlice tail_live).1
  obtain ⟨res, hutf, hres⟩ := from_utf8_total tailSlice
  have finish_with (start1 : Std.Usize) (hEq : start1 = st) :
      (do
        let __x ← core.slice.Slice.split_at raw start1
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 __x.snd
        let r ← alloc.string.String.from_utf8 v
        match r with
        | .Ok value => Result.ok (ControlFlow.done value : ControlFlow Std.Usize Str)
        | .Err _ => do
          let value ← alloc.string.String.new
          Result.ok (ControlFlow.done value : ControlFlow Std.Usize Str)) =
      (do
        let r ← alloc.string.String.from_utf8 tailSlice
        match r with
        | .Ok value => Result.ok (ControlFlow.done value : ControlFlow Std.Usize Str)
        | .Err _ => do
          let value ← alloc.string.String.new
          Result.ok (ControlFlow.done value : ControlFlow Std.Usize Str)) := by
    rw [hEq, split_ok, bind_ok, copy_ok, bind_ok]
  have hbase : request.item_field_loop.body path raw pref i = (do
      let r ← alloc.string.String.from_utf8 tailSlice
      match r with
      | .Ok value => Result.ok (ControlFlow.done value)
      | .Err _ => do
        let value ← alloc.string.String.new
        Result.ok (ControlFlow.done value)) := by
    unfold request.item_field_loop.body
    simp only [add1, bind_ok, add2, ite_eq_left le_raw, bmatch, ite_true,
      Slice.index_usize_of_lt raw ⟨i.val + pref.val.length, r2⟩ idx91_lt,
      ite_eq_left h91, add93,
      Slice.index_usize_of_lt raw ⟨i.val + pref.val.length + 1, r1⟩ idx93_lt,
      ite_eq_left h93]
    by_cases hlt_after : after < raw.val.length
    · have ha : (⟨i.val + pref.val.length + 2, r3⟩ : Std.Usize) < raw.len := by
        change after < raw.len.val; rw [raw.len_val]; exact hlt_after
      rw [ite_eq_left ha, Slice.index_usize_of_lt raw ⟨i.val + pref.val.length + 2, r3⟩ hlt_after, bind_ok]
      by_cases hdot : raw.val[after] = ⟨46, by decide⟩
      · have hdot' : raw.val[after]? = some ⟨46, by decide⟩ := by
          rw [List.getElem?_eq_getElem hlt_after, hdot]
        rw [ite_eq_left hdot, UScalar.add_of_lt (⟨i.val + pref.val.length + 2, r3⟩ : Std.Usize)
          (⟨1, by decide⟩ : Std.Usize) (Nat.lt_of_le_of_lt hlt_after raw.bound), bind_ok]
        exact finish_with _ (UScalar.val_inj (by
          change after + 1 = ItemSuffixStart raw.val pref.val i.val
          unfold ItemSuffixStart; dsimp only [after]; rw [ite_eq_left hdot']))
      · have hdot' : raw.val[after]? ≠ some ⟨46, by decide⟩ := by
          rw [List.getElem?_eq_getElem hlt_after]; exact fun h => hdot (Option.some.inj h)
        rw [ite_eq_right hdot]
        exact finish_with _ (UScalar.val_inj (by
          change after = ItemSuffixStart raw.val pref.val i.val
          unfold ItemSuffixStart; dsimp only [after]; rw [ite_eq_right hdot']))
    · have ha : ¬ (⟨i.val + pref.val.length + 2, r3⟩ : Std.Usize) < raw.len := by
        change ¬ after < raw.len.val; rw [raw.len_val]; exact hlt_after
      have hnone : raw.val[after]? ≠ some ⟨46, by decide⟩ := by
        rw [List.getElem?_eq_none (by omega)]; simp
      rw [ite_eq_right ha]
      exact finish_with _ (UScalar.val_inj (by
        change after = ItemSuffixStart raw.val pref.val i.val
        unfold ItemSuffixStart; dsimp only [after]; rw [ite_eq_right hnone]))
  rw [hbase, hutf, bind_ok]
  cases res with
  | Ok value => exact ⟨value, rfl, .inl ⟨hres.2, hres.1⟩⟩
  | Err _ => exact ⟨Str.ofBytes [], rfl, .inr ⟨hres, rfl⟩⟩

private theorem item_field_miss_step (path container : Str) (i : Std.Usize)
    (room : path.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size)
    (fits : i.val + container.bytes.val.length + 2 ≤ path.bytes.val.length)
    (hmiss : ¬ BracketedAt path.bytes.val container.bytes.val i.val)
    (incRoom : i.val + 1 < UScalarTy.Usize.size) :
    request.item_field_loop.body path path.bytes container.bytes i = .ok (.cont ⟨i.val + 1, incRoom⟩) := by
  have r2 : i.val + container.bytes.val.length < UScalarTy.Usize.size := by omega
  have r3 : i.val + container.bytes.val.length + 2 < UScalarTy.Usize.size := by omega
  have add1 : (i + container.bytes.len : Result Std.Usize) = .ok ⟨i.val + container.bytes.val.length, r2⟩ := by
    simpa [container.bytes.len_val] using UScalar.add_of_lt i container.bytes.len (by simpa [container.bytes.len_val] using r2)
  have add2 : ((⟨i.val + container.bytes.val.length, r2⟩ : Std.Usize) + (⟨2, by decide⟩ : Std.Usize) : Result Std.Usize) =
      .ok ⟨i.val + container.bytes.val.length + 2, r3⟩ :=
    UScalar.add_of_lt (⟨i.val + container.bytes.val.length, r2⟩ : Std.Usize) (⟨2, by decide⟩ : Std.Usize) r3
  have le_raw : (⟨i.val + container.bytes.val.length + 2, r3⟩ : Std.Usize) ≤ path.bytes.len := by
    change i.val + container.bytes.val.length + 2 ≤ path.bytes.len.val
    rw [path.bytes.len_val]; exact fits
  have i_inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨i.val + 1, incRoom⟩ :=
    UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) incRoom
  obtain ⟨b, _, bmatch, rfl, bspec⟩ := bytes_match_at_exact path.bytes i container.bytes r2
  have bm := (bspec b).mpr rfl
  unfold request.item_field_loop.body
  simp only [add1, bind_ok, add2, ite_eq_left le_raw, bmatch]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, i_inc, bind_ok]
  | true =>
    have hyes : BytesMatchAt path.bytes.val i.val container.bytes.val := bm.mp rfl
    have idx91_lt : i.val + container.bytes.val.length < path.bytes.val.length := by omega
    have idx91 := Slice.index_usize_of_lt path.bytes ⟨i.val + container.bytes.val.length, r2⟩ idx91_lt
    simp only [ite_true, idx91, bind_ok]
    by_cases h91 : path.bytes.val[i.val + container.bytes.val.length] = ⟨91, by decide⟩
    · have r1 : i.val + container.bytes.val.length + 1 < UScalarTy.Usize.size := by omega
      have add93 : ((⟨i.val + container.bytes.val.length, r2⟩ : Std.Usize) + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) =
          .ok ⟨i.val + container.bytes.val.length + 1, r1⟩ :=
        UScalar.add_of_lt (⟨i.val + container.bytes.val.length, r2⟩ : Std.Usize) (⟨1, by decide⟩ : Std.Usize) r1
      have idx93_lt : i.val + container.bytes.val.length + 1 < path.bytes.val.length := by omega
      have idx93 := Slice.index_usize_of_lt path.bytes ⟨i.val + container.bytes.val.length + 1, r1⟩ idx93_lt
      have hne93 : path.bytes.val[i.val + container.bytes.val.length + 1] ≠ ⟨93, by decide⟩ := fun h93 =>
        hmiss ⟨hyes, by rw [List.getElem?_eq_getElem idx91_lt, h91],
          by rw [List.getElem?_eq_getElem idx93_lt, h93]⟩
      simp only [ite_eq_left h91, add93, bind_ok, idx93, ite_eq_right hne93, i_inc]
    · simp only [ite_eq_right h91, i_inc, bind_ok]

private theorem item_field_loop_runs (path container : Str)
    (room : path.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size)
    (live : path.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    ∀ (m : Nat) (i : Std.Usize), i.val ≤ path.bytes.val.length →
      path.bytes.val.length - i.val = m →
      ∃ n out, n ≤ m + 1 ∧
        Runs (request.item_field_loop.body path path.bytes container.bytes) i n (.ok out) ∧
        Pick (∃ k ≥ i.val, BracketedAt path.bytes.val container.bytes.val k)
          (fun o => ∃ k ≥ i.val, BracketedAt path.bytes.val container.bytes.val k ∧
            (∀ j, i.val ≤ j → j < k → ¬ BracketedAt path.bytes.val container.bytes.val j) ∧
            let tail := path.bytes.val.drop (ItemSuffixStart path.bytes.val container.bytes.val k)
            Pick (Utf8Valid tail) (fun s => s.bytes.val = tail) (· = Str.ofBytes []) o)
          (· = path) out := by
  intro m
  induction m with
  | zero =>
    intro i hi hm
    have r2 : i.val + container.bytes.val.length < UScalarTy.Usize.size := by omega
    have r3 : i.val + container.bytes.val.length + 2 < UScalarTy.Usize.size := by omega
    have add1 : (i + container.bytes.len : Result Std.Usize) = .ok ⟨i.val + container.bytes.val.length, r2⟩ := by
      simpa [container.bytes.len_val] using UScalar.add_of_lt i container.bytes.len (by simpa [container.bytes.len_val] using r2)
    have add2 : ((⟨i.val + container.bytes.val.length, r2⟩ : Std.Usize) + (⟨2, by decide⟩ : Std.Usize) : Result Std.Usize) =
        .ok ⟨i.val + container.bytes.val.length + 2, r3⟩ :=
      UScalar.add_of_lt (⟨i.val + container.bytes.val.length, r2⟩ : Std.Usize) (⟨2, by decide⟩ : Std.Usize) r3
    have not_le : ¬ (⟨i.val + container.bytes.val.length + 2, r3⟩ : Std.Usize) ≤ path.bytes.len := by
      change ¬ i.val + container.bytes.val.length + 2 ≤ path.bytes.len.val
      rw [path.bytes.len_val]; omega
    have hdone : request.item_field_loop.body path path.bytes container.bytes i = .ok (.done path) := by
      simp only [request.item_field_loop.body, add1, add2, bind_ok, ite_eq_right not_le, textClone]
    have hno : ¬ ∃ k ≥ i.val, BracketedAt path.bytes.val container.bytes.val k := by
      rintro ⟨k, hk, _, _, h93⟩
      have := (List.getElem?_eq_some_iff.mp h93).1; omega
    exact ⟨1, path, Nat.le_refl _, .done hdone, .inr ⟨hno, rfl⟩⟩
  | succ m ih =>
    intro i hi hm
    by_cases fits : i.val + container.bytes.val.length + 2 ≤ path.bytes.val.length
    · by_cases hhit : BracketedAt path.bytes.val container.bytes.val i.val
      · obtain ⟨out, hdone, hout⟩ := item_field_hit_step path container i room live fits hhit
        exact ⟨1, out, Nat.succ_le_succ (Nat.zero_le _), .done hdone,
          .inl ⟨⟨i.val, Nat.le_refl _, hhit⟩, i.val, Nat.le_refl _, hhit, fun j hj1 hj2 => by omega, hout⟩⟩
      · have incRoom : i.val + 1 < UScalarTy.Usize.size := by omega
        have hstep := item_field_miss_step path container i room fits hhit incRoom
        obtain ⟨n, out, hn, hrun, hout⟩ := ih ⟨i.val + 1, incRoom⟩ (by change i.val + 1 ≤ _; omega)
          (by change path.bytes.val.length - (i.val + 1) = m; omega)
        refine ⟨n + 1, out, Nat.succ_le_succ hn, .cont hstep hrun, ?_⟩
        rcases hout with ⟨⟨k, hk, hbk⟩, k', hk', hbk', hfirst, ht⟩ | ⟨hno, eq⟩
        · have hk'i : k' ≥ i.val := Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self i.val)) hk'
          have hki : k ≥ i.val := Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self i.val)) hk
          refine .inl ⟨⟨k, hki, hbk⟩, k', hk'i, hbk', fun j hj1 hj2 => ?_, ht⟩
          by_cases je : j = i.val
          · exact je.symm ▸ hhit
          · exact hfirst j (by change i.val + 1 ≤ j; omega) hj2
        · refine .inr ⟨?_, eq⟩
          rintro ⟨k, hk, hbk⟩
          by_cases ke : k = i.val
          · exact hhit (ke ▸ hbk)
          · exact hno ⟨k, show i.val + 1 ≤ k by omega, hbk⟩
    · have r2 : i.val + container.bytes.val.length < UScalarTy.Usize.size := by omega
      have r3 : i.val + container.bytes.val.length + 2 < UScalarTy.Usize.size := by omega
      have add1 : (i + container.bytes.len : Result Std.Usize) = .ok ⟨i.val + container.bytes.val.length, r2⟩ := by
        simpa [container.bytes.len_val] using UScalar.add_of_lt i container.bytes.len (by simpa [container.bytes.len_val] using r2)
      have add2 : ((⟨i.val + container.bytes.val.length, r2⟩ : Std.Usize) + (⟨2, by decide⟩ : Std.Usize) : Result Std.Usize) =
          .ok ⟨i.val + container.bytes.val.length + 2, r3⟩ :=
        UScalar.add_of_lt (⟨i.val + container.bytes.val.length, r2⟩ : Std.Usize) (⟨2, by decide⟩ : Std.Usize) r3
      have not_le : ¬ (⟨i.val + container.bytes.val.length + 2, r3⟩ : Std.Usize) ≤ path.bytes.len := by
        change ¬ i.val + container.bytes.val.length + 2 ≤ path.bytes.len.val
        rw [path.bytes.len_val]; omega
      have hdone : request.item_field_loop.body path path.bytes container.bytes i = .ok (.done path) := by
        simp only [request.item_field_loop.body, add1, add2, bind_ok, ite_eq_right not_le, textClone]
      have hno : ¬ ∃ k ≥ i.val, BracketedAt path.bytes.val container.bytes.val k := by
        rintro ⟨k, hk, _, _, h93⟩
        have := (List.getElem?_eq_some_iff.mp h93).1; omega
      exact ⟨1, path, Nat.succ_le_succ (Nat.zero_le _), .done hdone, .inr ⟨hno, rfl⟩⟩

theorem item_field_exact (path container : Str)
    (room : path.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size)
    (live : path.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    Gives Eq (request.item_field path container) (ItemFieldOf path container) := by
  refine of_total ?_ (fun _ _ => ItemFieldOf.unique)
  obtain ⟨n, out, hn, hrun, hout⟩ := item_field_loop_runs path container room live
    (path.bytes.val.length - 0) ⟨0, by decide⟩ (Nat.zero_le _) rfl
  have budget : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    simp only [LoopBound.steps]
    have := path.bytes.bound
    omega
  have call : request.item_field_loop path path.bytes container.bytes ⟨0, by decide⟩ = .ok out :=
    hrun.iterate_eq budget
  refine ⟨out, ?_, ?_⟩
  · unfold request.item_field
    exact call
  · rcases hout with ⟨⟨k, _, hbk⟩, k', _, hbk', hfirst, ht⟩ | ⟨hno, eq⟩
    · exact .inl ⟨⟨k, hbk⟩, k', hbk', fun j hj => hfirst j (Nat.zero_le _) hj, ht⟩
    · exact .inr ⟨fun ⟨k, hk⟩ => hno ⟨k, Nat.zero_le _, hk⟩, eq⟩

/-! ## `first_segment_bytes` -/

def FirstSegmentBytes (bs : List Std.U8) : List Std.U8 :=
  bs.takeWhile (fun b => b != ⟨46, by decide⟩ && b != ⟨91, by decide⟩)

private theorem first_seg_runs : ∀ (xs : List Std.U8) (acc : alloc.vec.Vec Std.U8),
    acc.val.length + xs.length < UScalarTy.Usize.size →
    ∃ n out, n ≤ xs.length + 1 ∧
      Runs (fun (s : core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8) =>
        request.first_segment_bytes_loop.body s.1 s.2) (⟨xs⟩, acc) n (.ok out) ∧
      out.val = acc.val ++ FirstSegmentBytes xs := by
  intro xs
  induction xs with
  | nil =>
    intro acc _
    exact ⟨1, acc, Nat.le_refl _, .done rfl, by simp [FirstSegmentBytes]⟩
  | cons b bs ih =>
    intro acc room
    by_cases hdot : b = ⟨46, by decide⟩
    · refine ⟨1, acc, by simp, .done ?_, by simp [FirstSegmentBytes, hdot]⟩
      simp [request.first_segment_bytes_loop.body, core.slice.iter.IteratorSliceIter.next_cons, hdot]
    · by_cases hbr : b = ⟨91, by decide⟩
      · refine ⟨1, acc, by simp, .done ?_, by simp [FirstSegmentBytes, hbr]⟩
        simp [request.first_segment_bytes_loop.body, core.slice.iter.IteratorSliceIter.next_cons, hbr]
      · obtain ⟨acc', push, hacc'⟩ := Triple.total (Triple.push_spec acc b) (by simp at room; omega)
        have step : request.first_segment_bytes_loop.body (⟨b :: bs⟩ : core.slice.iter.Iter Std.U8) acc =
            .ok (.cont (⟨bs⟩, acc')) := by
          simp [request.first_segment_bytes_loop.body, core.slice.iter.IteratorSliceIter.next_cons, hdot, hbr, push]
        obtain ⟨n, out, hn, hrun, hout⟩ := ih acc' (by rw [hacc']; simp at room ⊢; omega)
        have hcond : (b != ⟨46, by decide⟩ && b != ⟨91, by decide⟩) = true := by simp [hdot, hbr]
        exact ⟨n + 1, out, Nat.succ_le_succ hn, .cont step hrun,
          by simp [FirstSegmentBytes, hcond, hout, hacc', List.append_assoc]⟩

theorem first_segment_bytes_exact (bytes : Slice Std.U8) :
    Gives Eq (request.first_segment_bytes bytes)
      (fun out => out.val = FirstSegmentBytes bytes.val) := by
  refine of_total ?_ (fun _ _ ha hb => Slice.val_inj (ha.trans hb.symm))
  obtain ⟨n, out, hn, hrun, hout⟩ := first_seg_runs bytes.val (alloc.vec.Vec.new Std.U8) (by simpa using bytes.bound)
  have budget : n ≤ LoopBound.steps ((⟨bytes.val⟩ : core.slice.iter.Iter Std.U8), alloc.vec.Vec.new Std.U8) := by
    simp only [LoopBound.steps]; exact hn
  exact ⟨out, hrun.iterate_eq budget, by simpa using hout⟩

/-! ## `hoisted_field` -/

def HoistedFieldOf (d : descriptor.Method) (path : Str) (out : Option Str) : Prop :=
  ∃ part, SchemaRules.ContainerAt path.bytes.val 0 part ∧
    match part, d.batch with
    | some container, some batch =>
      if batch.items = container then
        ∃ itemPath, ItemFieldOf path container itemPath ∧
          let seg := FirstSegmentBytes itemPath.bytes.val
          Pick (Utf8Valid seg)
            (fun o => ∃ name : Str, name.bytes.val = seg ∧
              o = if name ∈ batch.hoisted.val then some itemPath else none)
            (· = none) out
      else out = none
    | _, _ => out = none

theorem HoistedFieldOf.unique {d : descriptor.Method} {path : Str} {a b : Option Str}
    (h : HoistedFieldOf d path a) (j : HoistedFieldOf d path b) : a = b := by
  obtain ⟨pa, hpa, ra⟩ := h
  obtain ⟨pb, hpb, rb⟩ := j
  have peq : pa = pb := by
    cases pa with
    | none =>
      cases pb with
      | none => rfl
      | some tb =>
        obtain ⟨k, hk, hbk, _, _⟩ := hpb
        exact (hpa k hk hbk).elim
    | some ta =>
      cases pb with
      | none =>
        obtain ⟨k, hk, hbk, _, _⟩ := hpa
        exact (hpb k hk hbk).elim
      | some tb =>
        obtain ⟨i, hi, hbi, hfi, ea⟩ := hpa
        obtain ⟨k, hk, hbk, hfk, eb⟩ := hpb
        have eq : i = k := by
          rcases Nat.lt_trichotomy i k with lt | eq | gt
          · exact (hfk i hi lt hbi).elim
          · exact eq
          · exact (hfi k hk gt hbk).elim
        subst k
        exact congrArg some (str_eq_of_bytes (ea.trans eb.symm))
  subst pb
  cases pa with
  | none => exact ra.trans rb.symm
  | some container =>
    cases hb : d.batch with
    | none => rw [hb] at ra rb; exact ra.trans rb.symm
    | some batch =>
      simp only [hb] at ra rb
      by_cases heq : batch.items = container
      · rw [ite_eq_left heq] at ra rb
        obtain ⟨ipa, hipa, pka⟩ := ra
        obtain ⟨ipb, hipb, pkb⟩ := rb
        cases hipa.unique hipb
        by_cases hv : Utf8Valid (FirstSegmentBytes ipa.bytes.val)
        · rw [pick_true hv] at pka pkb
          obtain ⟨na, hna, ea⟩ := pka
          obtain ⟨nb, hnb, eb⟩ := pkb
          cases str_eq_of_bytes (hna.trans hnb.symm)
          exact ea.trans eb.symm
        · rw [pick_false hv] at pka pkb
          exact pka.trans pkb.symm
      · rw [ite_eq_right heq] at ra rb
        exact ra.trans rb.symm

theorem HoistedFieldOf.input {d : descriptor.Method} {path top : Str}
    (valid : Utf8Valid path.bytes.val) (h : HoistedFieldOf d path (some top)) :
    Utf8Valid top.bytes.val ∧ top.bytes.val.length ≤ path.bytes.val.length := by
  obtain ⟨part, _, rest⟩ := h
  cases part with
  | none => cases rest
  | some container =>
    cases hb : d.batch with
    | none => simp [hb] at rest
    | some batch =>
      simp only [hb] at rest
      by_cases heq : batch.items = container
      · rw [ite_eq_left heq] at rest
        obtain ⟨itemPath, hip, pick⟩ := rest
        rcases pick with ⟨_, name, _, eq⟩ | ⟨_, nope⟩
        · by_cases hm : name ∈ batch.hoisted.val
          · rw [ite_eq_left hm] at eq; cases Option.some.inj eq; exact hip.input valid
          · rw [ite_eq_right hm] at eq; cases eq
        · cases nope
      · rw [ite_eq_right heq] at rest; cases rest

theorem hoisted_field_exact (d : descriptor.Method) (path : Str)
    (room : path.bytes.val.length + path.bytes.val.length + 2 < UScalarTy.Usize.size)
    (live : path.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    Gives Eq (request.hoisted_field d path) (HoistedFieldOf d path) := by
  refine of_total ?_ (fun _ _ => HoistedFieldOf.unique)
  obtain ⟨part, _, hpart_run, rfl, hpart_law⟩ := SchemaRules.container_gives path
  have hpart := (hpart_law part).mpr rfl
  unfold request.hoisted_field
  simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, hpart_run]
  cases part with
  | none => exact ⟨none, rfl, none, hpart, rfl⟩
  | some container =>
    have cle : container.bytes.val.length ≤ path.bytes.val.length := by
      obtain ⟨j, _, _, _, eq⟩ := hpart; rw [eq, List.length_take]; omega
    cases hb : d.batch with
    | none => exact ⟨none, rfl, some container, hpart, by simp [hb]⟩
    | some batch =>
      dsimp only
      rw [str_ne_eval batch.items container, bind_ok]
      by_cases eq : batch.items = container
      · simp only [eq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        obtain ⟨itemPath, _, hip_run, rfl, hip_law⟩ := item_field_exact path container (by omega) live
        have hip := (hip_law itemPath).mpr rfl
        obtain ⟨segVec, _, hseg_run, rfl, hseg_law⟩ := first_segment_bytes_exact itemPath.bytes
        have hseg := (hseg_law segVec).mpr rfl
        rw [hip_run, bind_ok, show alloc.string.String.as_bytes itemPath = .ok itemPath.bytes from rfl, bind_ok,
          hseg_run, bind_ok]
        obtain ⟨r, hr_run, hr⟩ := from_utf8_total segVec
        rw [hr_run, bind_ok]
        cases r with
        | Ok name =>
          simp only [alloc.vec.Vec.deref_eq, containsString batch.hoisted name, bind_ok]
          have hv : Utf8Valid (FirstSegmentBytes itemPath.bytes.val) := hseg ▸ hr.2
          have hname : name.bytes.val = FirstSegmentBytes itemPath.bytes.val := hr.1.trans hseg
          by_cases hm : name ∈ batch.hoisted.val
          · refine ⟨some itemPath, by simp [hm], some container, hpart, ?_⟩
            simp only [hb, ite_eq_left eq]
            exact ⟨itemPath, hip, .inl ⟨hv, name, hname, by simp [hm]⟩⟩
          · refine ⟨none, by simp [hm], some container, hpart, ?_⟩
            simp only [hb, ite_eq_left eq]
            exact ⟨itemPath, hip, .inl ⟨hv, name, hname, by simp [hm]⟩⟩
        | Err _ =>
          have hinv : ¬ Utf8Valid (FirstSegmentBytes itemPath.bytes.val) := hseg ▸ hr
          refine ⟨none, rfl, some container, hpart, ?_⟩
          simp only [hb, ite_eq_left eq]
          exact ⟨itemPath, hip, .inr ⟨hinv, rfl⟩⟩
      · refine ⟨none, by simp [eq], some container, hpart, ?_⟩
        simp [hb, eq]

/-! ## `scalar_item`, `field_text`, `top_parent_text`, `inherits_parent` -/

def BytesTextOf (bytes : List Std.U8) (out : Option Str) : Prop :=
  Pick (Utf8Valid bytes) (fun o => ∃ t, o = some t ∧ t.bytes.val = bytes) (· = none) out

private theorem bytes_text_unique {bs : List Std.U8} {a b : Option Str}
    (h : BytesTextOf bs a) (j : BytesTextOf bs b) : a = b := by
  unfold BytesTextOf at h j
  by_cases hv : Utf8Valid bs
  · rw [pick_true hv] at h j
    obtain ⟨ta, rfl, ea⟩ := h
    obtain ⟨tb, rfl, eb⟩ := j
    exact congrArg some (str_eq_of_bytes (ea.trans eb.symm))
  · rw [pick_false hv] at h j
    exact h.trans j.symm

def FieldTextOf (f : request.Field) (out : Option Str) : Prop :=
  match f.values.val with
  | [.Bytes bs] => BytesTextOf bs.val out
  | _ => out = none

theorem FieldTextOf.unique {f : request.Field} {a b : Option Str}
    (h : FieldTextOf f a) (j : FieldTextOf f b) : a = b := by
  unfold FieldTextOf at h j
  cases hv : f.values.val with
  | nil => rw [hv] at h j; exact h.trans j.symm
  | cons v vs =>
    cases vs with
    | cons _ _ =>
      exact (by simpa [hv] using h : a = none).trans (by simpa [hv] using j : b = none).symm
    | nil =>
      cases v with
      | Word _ | Message _ =>
        exact (by simpa [hv] using h : a = none).trans (by simpa [hv] using j : b = none).symm
      | Bytes bs =>
        exact bytes_text_unique (by simpa [hv] using h) (by simpa [hv] using j)

theorem field_text_exact (f : request.Field)
    (slim : ∀ b, request.Value.Bytes b ∈ f.values.val → b.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    Gives Eq (request.field_text f) (FieldTextOf f) := by
  refine of_total ?_ (fun _ _ => FieldTextOf.unique)
  unfold request.field_text
  by_cases one : f.values.val.length = 1
  · obtain ⟨v, hv⟩ : ∃ v, f.values.val = [v] := by
      rcases h : f.values.val with _ | ⟨v, _ | ⟨w, rs⟩⟩ <;> simp_all
    have len_eq : f.values.len = ⟨1, by decide⟩ := UScalar.val_inj (f.values.len_val.trans one)
    have at0 : f.values.val[(⟨0, by decide⟩ : Std.Usize).val]? = some v := by rw [hv]; rfl
    simp only [len_eq, bne_self_eq_false, Bool.false_eq_true, ite_false,
      SchemaRules.index_known at0, bind_ok]
    cases v with
    | Bytes bs =>
      have hbs : bs.val.length ≤ Aeneas.Bounded.Capacity.isizeMax := slim bs (by simp [hv])
      obtain ⟨o, hrun, ho⟩ := parse_text_opt_runs bs.deref hbs
      refine ⟨o, hrun, ?_⟩
      simp only [FieldTextOf, hv]
      exact ho
    | Word _ | Message _ => exact ⟨none, rfl, by simp [FieldTextOf, hv]⟩
  · have ne : f.values.len ≠ ⟨1, by decide⟩ :=
      fun e => one (f.values.len_val.symm.trans (congrArg UScalar.val e))
    simp only [bne_iff_ne.mpr ne, ite_true]
    refine ⟨none, rfl, ?_⟩
    unfold FieldTextOf
    split
    · rename_i bs eq; exact (one (by rw [eq]; rfl)).elim
    · rfl

def TopParentTextOf (m : request.Message) (out : Option Str) : Prop :=
  match m.rows.val[0]?.bind (fun r => named r (pb%"parent").bytes.val) with
  | none => out = none
  | some f => FieldTextOf f out

theorem TopParentTextOf.unique {m : request.Message} {a b : Option Str}
    (h : TopParentTextOf m a) (j : TopParentTextOf m b) : a = b := by
  unfold TopParentTextOf at h j
  cases hp : m.rows.val[0]?.bind (fun r => named r (pb%"parent").bytes.val) with
  | none => rw [hp] at h j; exact h.trans j.symm
  | some f => rw [hp] at h j; exact FieldTextOf.unique h j

theorem TopParentTextOf.input {m : request.Message} {t : Str}
    (sound : Readable m) (h : TopParentTextOf m (some t)) :
    Utf8Valid t.bytes.val ∧ t.bytes.val.length ≤ 16777216 := by
  unfold TopParentTextOf at h
  cases at0 : m.rows.val[0]? with
  | none => simp [at0] at h
  | some row =>
    cases hf : named row (pb%"parent").bytes.val with
    | none => simp [at0, hf] at h
    | some f =>
      simp only [at0, hf, Option.bind_some, FieldTextOf] at h
      split at h
      · rename_i bs eq
        obtain ⟨valid, same⟩ := parse_text_opt_input h
        exact ⟨valid, same ▸ sound.valueBytes row (List.mem_of_getElem? at0) f
          (List.mem_of_find?_eq_some hf) bs (by simp [eq])⟩
      · cases h

theorem top_parent_text_exact (m : request.Message) (sound : Readable m) :
    Gives Eq (request.top_parent_text m) (TopParentTextOf m) := by
  refine of_total ?_ (fun _ _ => TopParentTextOf.unique)
  let row := m.rows.val[0]'sound.tree.root
  have atRow : m.rows.val[(⟨0, by decide⟩ : Std.Usize).val]? = some row :=
    List.getElem?_eq_getElem sound.tree.root
  have at0 : m.rows.val[0]? = some row := atRow
  obtain ⟨o, hfind, hspec⟩ := Triple.total (field_spec row
    (Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize)
      [(⟨112, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8),
       (⟨101, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8)]))) trivial
  unfold request.top_parent_text
  rw [SchemaRules.index_known atRow, bind_ok]
  simp only [lift, bind_ok]
  rw [hfind, bind_ok]
  have hval : (Array.to_slice (Array.make (⟨6, by decide⟩ : Std.Usize)
      [(⟨112, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8),
       (⟨101, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8)])).val =
      (pb%"parent").bytes.val := rfl
  rw [hval] at hspec
  subst o
  cases hf : named row (pb%"parent").bytes.val with
  | none => exact ⟨none, rfl, by simp [TopParentTextOf, at0, hf]⟩
  | some f =>
    obtain ⟨out, _, hrun, rfl, hlaw⟩ := field_text_exact f (fun b hb =>
      Nat.le_trans (sound.valueBytes row (List.mem_of_getElem? at0) f (List.mem_of_find?_eq_some hf) b hb)
        (by decide))
    exact ⟨out, hrun, by simpa [TopParentTextOf, at0, hf] using (hlaw out).mpr rfl⟩

def ScalarItemOf (m : request.Message) (container : Str) (index : Std.Usize) (out : Option Str) : Prop :=
  ∃ slot, ContainerOf m container slot ∧
    match slot.bind (fun f => f.values.val[index.val]?) with
    | some (.Bytes bs) => BytesTextOf bs.val out
    | _ => out = none

theorem ScalarItemOf.unique {m : request.Message} {container : Str} {index : Std.Usize} {a b : Option Str}
    (h : ScalarItemOf m container index a) (j : ScalarItemOf m container index b) : a = b := by
  obtain ⟨sa, hsa, ra⟩ := h
  obtain ⟨sb, hsb, rb⟩ := j
  obtain ⟨la, hla, ca⟩ := hsa
  obtain ⟨lb, hlb, cb⟩ := hsb
  cases labels_unique hla hlb
  cases ca.unique cb
  cases hv : sa.bind (fun f => f.values.val[index.val]?) with
  | none => rw [hv] at ra rb; exact ra.trans rb.symm
  | some v =>
    cases v with
    | Word _ | Message _ => rw [hv] at ra rb; exact ra.trans rb.symm
    | Bytes bs => rw [hv] at ra rb; exact bytes_text_unique ra rb

theorem ScalarItemOf.input {m : request.Message} {container : Str} {index : Std.Usize} {t : Str}
    (sound : Readable m) (h : ScalarItemOf m container index (some t)) :
    Utf8Valid t.bytes.val ∧ t.bytes.val.length ≤ 16777216 := by
  obtain ⟨slot, hslot, rest⟩ := h
  cases slot with
  | none => cases rest
  | some f =>
    cases hv : f.values.val[index.val]? with
    | none => simp [hv] at rest
    | some v =>
      cases v with
      | Word _ | Message _ => simp [hv] at rest
      | Bytes bs =>
        simp only [hv, Option.bind_some] at rest
        obtain ⟨valid, same⟩ := parse_text_opt_input rest
        obtain ⟨_, _, loc⟩ := hslot
        obtain ⟨row, hr, hf⟩ := loc.field_mem
        exact ⟨valid, same ▸ sound.valueBytes row hr f hf bs (List.mem_of_getElem? hv)⟩

theorem scalar_item_exact (m : request.Message) (sound : Readable m) (container : Str) (index : Std.Usize)
    (valid : Utf8Valid container.bytes.val) (room : container.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.scalar_item m container index) (ScalarItemOf m container index) := by
  refine of_total ?_ (fun _ _ => ScalarItemOf.unique)
  obtain ⟨slot, _, hrun, rfl, hlaw⟩ := Binder.container m sound.tree container valid room
  have hslot := (hlaw slot).mpr rfl
  unfold request.scalar_item
  rw [hrun, bind_ok]
  cases slot with
  | none => exact ⟨none, rfl, none, hslot, rfl⟩
  | some f =>
    by_cases lt : index.val < f.values.val.length
    · have not_ge : ¬ index ≥ f.values.len := by
        change ¬ index.val ≥ f.values.len.val; rw [f.values.len_val]; omega
      have atI : f.values.val[index.val]? = some f.values.val[index.val] := List.getElem?_eq_getElem lt
      simp only [ite_eq_right not_ge, SchemaRules.index_known atI, bind_ok]
      cases hv : f.values.val[index.val] with
      | Bytes bs =>
        have hslot0 := hslot
        obtain ⟨_, _, loc⟩ := hslot0
        obtain ⟨row, hr, hf⟩ := loc.field_mem
        have hmem : request.Value.Bytes bs ∈ f.values.val :=
          List.mem_of_getElem? (hv ▸ atI)
        have hbs : bs.val.length ≤ Aeneas.Bounded.Capacity.isizeMax :=
          Nat.le_trans (sound.valueBytes row hr f hf bs hmem) (by decide)
        obtain ⟨o, ho_run, ho⟩ := parse_text_opt_runs bs.deref hbs
        refine ⟨o, ho_run, some f, hslot, ?_⟩
        simp only [Option.bind_some, atI, hv]
        exact ho
      | Word _ | Message _ =>
        exact ⟨none, rfl, some f, hslot, by simp [atI, hv]⟩
    · have ge : index ≥ f.values.len := by
        change index.val ≥ f.values.len.val; rw [f.values.len_val]; omega
      simp only [ite_eq_left ge]
      exact ⟨none, rfl, some f, hslot, by simp [List.getElem?_eq_none (Nat.le_of_not_gt lt)]⟩

def InheritsParent (d : descriptor.Method) (b : descriptor.Binding) : Prop :=
  ∃ batch, d.batch = some batch ∧ Standard d .BatchCreate ∧ batch.parent.isSome = true ∧
    b.target = .Parent (Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115, 91, 93, 46, 112, 97, 114, 101, 110, 116])

theorem inherits_parent_exact (d : descriptor.Method) (b : descriptor.Binding) :
    Gives Eq (request.inherits_parent d b) (fun r => r = true ↔ InheritsParent d b) := by
  have hrun : ∃ r, request.inherits_parent d b = .ok r ∧ (r = true ↔ InheritsParent d b) := by
    unfold request.inherits_parent InheritsParent
    cases hb : d.batch with
    | none => exact ⟨false, rfl, by simp⟩
    | some batch =>
      obtain ⟨std, _, hstd, rfl, hstd_law⟩ := standard d .BatchCreate
      have hs := (hstd_law std).mpr rfl
      dsimp only
      rw [hstd, bind_ok]
      cases std with
      | false =>
        have nstd : ¬ Standard d .BatchCreate := mt hs.mpr Bool.false_ne_true
        exact ⟨false, rfl, by simp [nstd]⟩
      | true =>
        have ystd : Standard d .BatchCreate := hs.mp rfl
        cases hp : batch.parent with
        | none => exact ⟨false, rfl, by simp [ystd, hp]⟩
        | some _ =>
          simp only [core.option.Option.is_none]
          cases bt : b.target with
          | Root | Resource _ | ParentOf _ => exact ⟨false, rfl, by simp⟩
          | Parent path =>
            let target := Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115, 91, 93, 46, 112, 97, 114, 101, 110, 116]
            have teq : Str.eq path target = .ok (decide (path = target)) := textEquality path target
            refine ⟨decide (path = target), by simp only [alloc.string.String.as_str, bind_ok]; exact teq, ?_⟩
            simp [ystd, hp, target]
  obtain ⟨r, hr, hiff⟩ := hrun
  exact of_total ⟨r, hr, hiff⟩ fun x y hx hy => Bool.eq_iff_iff.mpr (hx.trans hy.symm)

/-! ## `item_values` -/

def ItemOwn (m : request.Message) (container : Str) (index : Std.Usize) (itemPath own : Str) : Prop :=
  if itemPath.bytes.val = [] then
    ∃ o, ScalarItemOf m container index o ∧ own = o.getD (Str.ofBytes [])
  else
    ∃ rowOpt, ItemAt m container index rowOpt ∧
      match rowOpt with
      | none => own = Str.ofBytes []
      | some row => PathText m row itemPath own

theorem ItemOwn.unique {m : request.Message} {container : Str} {index : Std.Usize} {itemPath a b : Str}
    (h : ItemOwn m container index itemPath a) (j : ItemOwn m container index itemPath b) : a = b := by
  unfold ItemOwn at h j
  by_cases hemp : itemPath.bytes.val = []
  · rw [ite_eq_left hemp] at h j
    obtain ⟨oa, hoa, rfl⟩ := h
    obtain ⟨ob, hob, rfl⟩ := j
    exact congrArg (Option.getD · (Str.ofBytes [])) (hoa.unique hob)
  · rw [ite_eq_right hemp] at h j
    obtain ⟨ra, hra, ha⟩ := h
    obtain ⟨rb, hrb, hb⟩ := j
    obtain ⟨sa, ⟨la, hla, ca⟩, ea⟩ := hra
    obtain ⟨sb, ⟨lb, hlb, cb⟩, eb⟩ := hrb
    cases labels_unique hla hlb
    cases ca.unique cb
    cases ea.trans eb.symm
    cases ra with
    | none => exact ha.trans hb.symm
    | some row => exact text_unique ha hb

theorem ItemOwn.input {m : request.Message} {container : Str} {index : Std.Usize} {itemPath own : Str}
    (sound : Readable m) (h : ItemOwn m container index itemPath own) :
    Utf8Valid own.bytes.val ∧ own.bytes.val.length ≤ 16777216 := by
  unfold ItemOwn at h
  by_cases hemp : itemPath.bytes.val = []
  · rw [ite_eq_left hemp] at h
    obtain ⟨o, ho, rfl⟩ := h
    cases o with
    | none => exact ⟨.nil, Nat.zero_le _⟩
    | some t => exact ho.input sound
  · rw [ite_eq_right hemp] at h
    obtain ⟨r, _, hr⟩ := h
    cases r with
    | none => rw [hr]; exact ⟨.nil, Nat.zero_le _⟩
    | some row => exact path_text_input sound hr

def ItemValuesList (topOpt : Option Str) (own : Str) (inherited : Option Str) : List Str :=
  let values := match topOpt with
    | some top => if top.bytes.val ≠ [] ∧ top ≠ own then [top] else []
    | none => []
  let own2 := if own.bytes.val = [] then inherited.getD own else own
  if own2.bytes.val ≠ [] ∨ values = [] then values ++ [own2] else values

def ItemValuesOf (m : request.Message) (d : descriptor.Method) (b : descriptor.Binding)
    (container : Str) (index : Std.Usize) (path : Str) (out : alloc.vec.Vec Str) : Prop :=
  ∃ itemPath own hoistedOpt topOpt inherits topParentOpt,
    ItemFieldOf path container itemPath ∧
    ItemOwn m container index itemPath own ∧
    HoistedFieldOf d path hoistedOpt ∧
    (match hoistedOpt with
      | none => topOpt = none
      | some topPath => ∃ t, RootText m topPath t ∧ topOpt = some t) ∧
    (inherits = true ↔ InheritsParent d b) ∧
    (if own.bytes.val = [] ∧ inherits = true then TopParentTextOf m topParentOpt else topParentOpt = none) ∧
    out.val = ItemValuesList topOpt own topParentOpt

theorem ItemValuesOf.unique {m d b container index path a b'}
    (h : ItemValuesOf m d b container index path a) (j : ItemValuesOf m d b container index path b') : a = b' := by
  obtain ⟨ipa, owa, hoa, tpa, ina, tppa, hipa, howna, hhoista, htopa, hinha, htpa, eqa⟩ := h
  obtain ⟨ipb, owb, hob, tpb, inb, tppb, hipb, hownb, hhoistb, htopb, hinhb, htpb, eqb⟩ := j
  cases hipa.unique hipb
  cases howna.unique hownb
  cases hhoista.unique hhoistb
  have htpeq : tpa = tpb := by
    cases hoa with
    | none => exact htopa.trans htopb.symm
    | some topPath =>
      obtain ⟨ta, hta, rfl⟩ := htopa
      obtain ⟨tb, htb, rfl⟩ := htopb
      exact congrArg some (text_unique hta htb)
  subst tpb
  have hineq : ina = inb := Bool.eq_iff_iff.mpr (hinha.trans hinhb.symm)
  subst inb
  have htppeq : tppa = tppb := by
    by_cases hc : owa.bytes.val = [] ∧ ina = true
    · rw [ite_eq_left hc] at htpa htpb; exact TopParentTextOf.unique htpa htpb
    · rw [ite_eq_right hc] at htpa htpb; exact htpa.trans htpb.symm
  subst tppb
  exact Slice.val_inj (eqa.trans eqb.symm)

theorem ItemValuesOf.count {m d b container index path out}
    (h : ItemValuesOf m d b container index path out) :
    1 ≤ out.val.length ∧ out.val.length ≤ 2 := by
  obtain ⟨_, own, _, topOpt, _, topParentOpt, _, _, _, _, _, _, eq⟩ := h
  rw [eq]
  unfold ItemValuesList
  dsimp only
  let vals := match topOpt with
    | some top => if top.bytes.val ≠ [] ∧ top ≠ own then [top] else []
    | none => []
  let o2 := if own.bytes.val = [] then topParentOpt.getD own else own
  have hlen : vals.length ≤ 1 := by
    show (match topOpt with | some top => if top.bytes.val ≠ [] ∧ top ≠ own then [top] else [] | none => []).length ≤ 1
    cases topOpt with
    | none => simp
    | some top => by_cases hc : top.bytes.val ≠ [] ∧ top ≠ own <;> simp [hc]
  change 1 ≤ (if o2.bytes.val ≠ [] ∨ vals = [] then vals ++ [o2] else vals).length ∧
    (if o2.bytes.val ≠ [] ∨ vals = [] then vals ++ [o2] else vals).length ≤ 2
  by_cases hc : o2.bytes.val ≠ [] ∨ vals = []
  · rw [ite_eq_left hc, List.length_append, List.length_singleton]; omega
  · rw [ite_eq_right hc]
    have hne : vals ≠ [] := fun hv => hc (.inr hv)
    have hpos : 1 ≤ vals.length := List.length_pos_iff.mpr hne
    omega

theorem ItemValuesOf.input {m d b container index path out}
    (sound : Readable m) (h : ItemValuesOf m d b container index path out) :
    ∀ t ∈ out.val, Utf8Valid t.bytes.val ∧ t.bytes.val.length ≤ 16777216 := by
  obtain ⟨itemPath, own, hoistedOpt, topOpt, inherits, topParentOpt, _, hown, _, htopOpt, _, htp, eq⟩ := h
  have hown_in := hown.input sound
  have htop_in : ∀ top, topOpt = some top → Utf8Valid top.bytes.val ∧ top.bytes.val.length ≤ 16777216 := by
    intro top ht
    cases hoistedOpt with
    | none => simp [ht] at htopOpt
    | some topPath =>
      obtain ⟨t, hrt, heq⟩ := htopOpt
      cases Option.some.inj (heq.symm.trans ht)
      exact path_text_input sound hrt
  have htp_in : ∀ tp, topParentOpt = some tp → Utf8Valid tp.bytes.val ∧ tp.bytes.val.length ≤ 16777216 := by
    intro tp hte
    by_cases hc : own.bytes.val = [] ∧ inherits = true
    · rw [ite_eq_left hc, hte] at htp; exact htp.input sound
    · rw [ite_eq_right hc, hte] at htp; cases htp
  rw [eq]
  unfold ItemValuesList
  dsimp only
  let vals := match topOpt with
    | some top => if top.bytes.val ≠ [] ∧ top ≠ own then [top] else []
    | none => []
  let o2 := if own.bytes.val = [] then topParentOpt.getD own else own
  have hown2_in : Utf8Valid o2.bytes.val ∧ o2.bytes.val.length ≤ 16777216 := by
    show Utf8Valid (if own.bytes.val = [] then topParentOpt.getD own else own).bytes.val ∧
      (if own.bytes.val = [] then topParentOpt.getD own else own).bytes.val.length ≤ 16777216
    by_cases ho : own.bytes.val = []
    · rw [ite_eq_left ho]
      cases hp : topParentOpt with
      | none => exact hown_in
      | some tp => exact htp_in tp hp
    · rw [ite_eq_right ho]; exact hown_in
  have hvals_in : ∀ t ∈ vals, Utf8Valid t.bytes.val ∧ t.bytes.val.length ≤ 16777216 := by
    intro t ht
    cases topOpt with
    | none => simp [vals] at ht
    | some top =>
      by_cases hc : top.bytes.val ≠ [] ∧ top ≠ own
      · have hmem : t ∈ (if top.bytes.val ≠ [] ∧ top ≠ own then [top] else []) := ht
        rw [ite_eq_left hc] at hmem
        cases List.mem_singleton.mp hmem
        exact htop_in t rfl
      · have hmem : t ∈ (if top.bytes.val ≠ [] ∧ top ≠ own then [top] else []) := ht
        rw [ite_eq_right hc] at hmem
        cases hmem
  intro t ht
  change t ∈ (if o2.bytes.val ≠ [] ∨ vals = [] then vals ++ [o2] else vals) at ht
  by_cases hp : o2.bytes.val ≠ [] ∨ vals = []
  · rw [ite_eq_left hp] at ht
    rcases List.mem_append.mp ht with h1 | h2
    · exact hvals_in t h1
    · cases List.mem_singleton.mp h2; exact hown2_in
  · rw [ite_eq_right hp] at ht
    exact hvals_in t ht

theorem item_values_exact (m : request.Message) (d : descriptor.Method) (b : descriptor.Binding)
    (container : Str) (index : Std.Usize) (path : Str)
    (sound : Readable m)
    (pathValid : Utf8Valid path.bytes.val)
    (containerValid : Utf8Valid container.bytes.val)
    (pathRoom : path.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size)
    (selfRoom : path.bytes.val.length + path.bytes.val.length + 2 < UScalarTy.Usize.size)
    (containerRoom : container.bytes.val.length + 2 < UScalarTy.Usize.size)
    (live : path.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    Gives Eq (request.item_values m d b container index path)
      (ItemValuesOf m d b container index path) := by
  refine of_total ?_ (fun _ _ => ItemValuesOf.unique)
  unfold request.item_values
  obtain ⟨itemPath, _, hip_run, rfl, hip_law⟩ := item_field_exact path container pathRoom live
  have hip := (hip_law itemPath).mpr rfl
  have ⟨ipValid, ipLen⟩ := hip.input pathValid
  have ipRoom : itemPath.bytes.val.length + 1 < UScalarTy.Usize.size := by omega
  rw [hip_run, bind_ok, show alloc.string.String.new = .ok (Str.ofBytes []) from rfl, bind_ok,
    textIsEmpty itemPath, bind_ok]
  have after_own : ∀ own, ItemOwn m container index itemPath own →
      ∃ r, (do
        let o ← request.hoisted_field d path
        let values ← match o with
          | none => Result.ok (alloc.vec.Vec.new Str)
          | some topPath => do
            let top ← request.row_string_or_empty m ⟨0, by decide⟩ topPath
            let b1 ← alloc.string.String.is_empty top
            if b1 then Result.ok (alloc.vec.Vec.new Str)
            else
              let b2 ← core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString top own
              if b2 then alloc.vec.Vec.push (alloc.vec.Vec.new Str) top
              else Result.ok (alloc.vec.Vec.new Str)
        let b1 ← alloc.string.String.is_empty own
        let own2 ← if b1 then do
            let b2 ← request.inherits_parent d b
            if b2 then do
              let o1 ← request.top_parent_text m
              match o1 with | none => Result.ok own | some top => Result.ok top
            else Result.ok own
          else Result.ok own
        let b2 ← alloc.string.String.is_empty own2
        if b2 then
          let b3 ← alloc.vec.Vec.is_empty values
          if b3 then alloc.vec.Vec.push values own2 else Result.ok values
        else alloc.vec.Vec.push values own2) = .ok r ∧ ItemValuesOf m d b container index path r := by
    intro own hown
    obtain ⟨hoistedOpt, _, hhoist_run, rfl, hhoist_law⟩ := hoisted_field_exact d path selfRoom live
    have hhoist := (hhoist_law hoistedOpt).mpr rfl
    rw [hhoist_run, bind_ok]
    have after_top : ∀ (values : alloc.vec.Vec Str) (topOpt : Option Str),
        (match hoistedOpt with
          | none => topOpt = none
          | some topPath => ∃ t, RootText m topPath t ∧ topOpt = some t) →
        values.val = (match topOpt with
          | some top => if top.bytes.val ≠ [] ∧ top ≠ own then [top] else []
          | none => []) →
        ∃ r, (do
          let b1 ← alloc.string.String.is_empty own
          let own2 ← if b1 then do
              let b2 ← request.inherits_parent d b
              if b2 then do
                let o1 ← request.top_parent_text m
                match o1 with | none => Result.ok own | some top => Result.ok top
              else Result.ok own
            else Result.ok own
          let b2 ← alloc.string.String.is_empty own2
          if b2 then
            let b3 ← alloc.vec.Vec.is_empty values
            if b3 then alloc.vec.Vec.push values own2 else Result.ok values
          else alloc.vec.Vec.push values own2) = .ok r ∧ ItemValuesOf m d b container index path r := by
      intro values topOpt htopOpt hvals
      rw [textIsEmpty own, bind_ok]
      obtain ⟨inherits, _, hinh_run, rfl, hinh_law⟩ := inherits_parent_exact d b
      have hinh := (hinh_law inherits).mpr rfl
      have after_own2 : ∀ (own2 : Str) (topParentOpt : Option Str),
          (if own.bytes.val = [] ∧ inherits = true then TopParentTextOf m topParentOpt else topParentOpt = none) →
          own2 = (if own.bytes.val = [] then topParentOpt.getD own else own) →
          ∃ r, (do
            let b2 ← alloc.string.String.is_empty own2
            if b2 then
              let b3 ← alloc.vec.Vec.is_empty values
              if b3 then alloc.vec.Vec.push values own2 else Result.ok values
            else alloc.vec.Vec.push values own2) = .ok r ∧ ItemValuesOf m d b container index path r := by
        intro own2 topParentOpt htp hown2
        have hvals_emp : alloc.vec.Vec.is_empty values = .ok (decide (values.val = [])) := by
          unfold alloc.vec.Vec.is_empty
          by_cases hv : values.val = [] <;> simp [hv]
        have hvals_len : values.val.length ≤ 1 := by
          rw [hvals]
          cases topOpt with
          | none => simp
          | some top => by_cases hc : top.bytes.val ≠ [] ∧ top ≠ own <;> simp [hc]
        simp only [textIsEmpty own2, hvals_emp, bind_ok]
        by_cases hpush_cond : own2.bytes.val ≠ [] ∨ values.val = []
        · obtain ⟨pushed, hpush, hpshape⟩ := Triple.total (Triple.push_spec values own2) (by omega)
          have hfin : (if decide (own2.bytes.val = []) then
              if decide (values.val = []) then alloc.vec.Vec.push values own2 else Result.ok values
            else alloc.vec.Vec.push values own2) = .ok pushed := by
            by_cases h0 : own2.bytes.val = []
            · have hve : values.val = [] := by
                rcases hpush_cond with hne | hve; exact (hne h0).elim; exact hve
              simp only [h0, hve, decide_true, ite_true, hpush]
            · simp only [h0, decide_false, Bool.false_eq_true, ite_false, hpush]
          refine ⟨pushed, hfin, itemPath, own, hoistedOpt, topOpt, inherits, topParentOpt,
            hip, hown, hhoist, ?_, hinh, htp, ?_⟩
          · cases hoistedOpt <;> exact htopOpt
          · unfold ItemValuesList
            rw [← hvals, ← hown2, ite_eq_left hpush_cond, hpshape]
        · have h0 : own2.bytes.val = [] := Classical.byContradiction fun hne => hpush_cond (.inl hne)
          have hvn : values.val ≠ [] := fun hv => hpush_cond (.inr hv)
          have hfin : (if decide (own2.bytes.val = []) then
              if decide (values.val = []) then alloc.vec.Vec.push values own2 else Result.ok values
            else alloc.vec.Vec.push values own2) = .ok values := by
            simp only [h0, hvn, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
          refine ⟨values, hfin, itemPath, own, hoistedOpt, topOpt, inherits, topParentOpt,
            hip, hown, hhoist, ?_, hinh, htp, ?_⟩
          · cases hoistedOpt <;> exact htopOpt
          · unfold ItemValuesList
            rw [← hvals, ← hown2, ite_eq_right hpush_cond]
      by_cases hemp : own.bytes.val = []
      · simp only [hemp, decide_true, ite_true, hinh_run, bind_ok]
        cases inherits with
        | false => exact after_own2 own none (by simp [hemp]) (by simp [hemp])
        | true =>
          obtain ⟨tp, _, htp_run, rfl, htp_law⟩ := top_parent_text_exact m sound
          have htp := (htp_law tp).mpr rfl
          rw [htp_run, bind_ok]
          cases tp with
          | none => exact after_own2 own none (by simp [hemp, htp]) (by simp [hemp])
          | some t => exact after_own2 t (some t) (by simp [hemp, htp]) (by simp [hemp])
      · simp only [hemp, decide_false, Bool.false_eq_true, ite_false, bind_ok]
        exact after_own2 own none (by simp [hemp]) (by simp [hemp])
    cases hoistedOpt with
    | none => exact after_top (alloc.vec.Vec.new Str) none rfl rfl
    | some topPath =>
      have ⟨tpValid, tpLen⟩ := hhoist.input pathValid
      have tpRoom : topPath.bytes.val.length + 1 < UScalarTy.Usize.size := by omega
      obtain ⟨top, _, htop_run, rfl, htop_law⟩ :=
        read_text m ⟨0, by decide⟩ topPath sound.tree sound.tree.root sound.room tpValid tpRoom
      have htop := (htop_law top).mpr rfl
      dsimp only
      rw [htop_run, bind_ok, textIsEmpty top, bind_ok]
      by_cases hemp : top.bytes.val = []
      · rw [decide_eq_true hemp, ite_eq_left rfl]
        exact after_top (alloc.vec.Vec.new Str) (some top) ⟨top, htop, rfl⟩ (by simp [hemp])
      · rw [decide_eq_false hemp, ite_eq_right Bool.false_ne_true, str_ne_eval top own, bind_ok]
        by_cases hne : top ≠ own
        · obtain ⟨pushed, hpush, hpshape⟩ := Triple.total (Triple.push_spec (alloc.vec.Vec.new Str) top) (by decide)
          rw [decide_eq_true hne, ite_eq_left rfl, hpush]
          exact after_top pushed (some top) ⟨top, htop, rfl⟩ (by simpa [hemp, hne] using hpshape)
        · rw [decide_eq_false hne, ite_eq_right Bool.false_ne_true]
          exact after_top (alloc.vec.Vec.new Str) (some top) ⟨top, htop, rfl⟩ (by simp [hemp, hne])
  by_cases hemp : itemPath.bytes.val = []
  · rw [decide_eq_true hemp, ite_eq_left rfl]
    obtain ⟨o, _, ho_run, rfl, ho_law⟩ := scalar_item_exact m sound container index containerValid containerRoom
    have ho := (ho_law o).mpr rfl
    rw [ho_run, bind_ok]
    cases o with
    | none => exact after_own (Str.ofBytes []) (by unfold ItemOwn; rw [ite_eq_left hemp]; exact ⟨none, ho, rfl⟩)
    | some v => exact after_own v (by unfold ItemOwn; rw [ite_eq_left hemp]; exact ⟨some v, ho, rfl⟩)
  · rw [decide_eq_false hemp, ite_eq_right Bool.false_ne_true]
    obtain ⟨o, _, ho_run, rfl, ho_law⟩ := Binder.item_at m sound.tree container index containerValid containerRoom
    have ho := (ho_law o).mpr rfl
    rw [ho_run, bind_ok]
    cases o with
    | none => exact after_own (Str.ofBytes []) (by unfold ItemOwn; rw [ite_eq_right hemp]; exact ⟨none, ho, rfl⟩)
    | some row =>
      obtain ⟨own, _, hown_run, rfl, hown_law⟩ :=
        read_text m row itemPath sound.tree (ItemAt.inside sound.tree ho) sound.room ipValid ipRoom
      dsimp only
      rw [hown_run, bind_ok]
      exact after_own own (by unfold ItemOwn; rw [ite_eq_right hemp]; exact ⟨some row, ho, (hown_law own).mpr rfl⟩)

#print axioms bytes_match_at_exact
#print axioms item_field_exact
#print axioms first_segment_bytes_exact
#print axioms hoisted_field_exact
#print axioms scalar_item_exact
#print axioms item_values_exact

end AuthzProof.Binder
