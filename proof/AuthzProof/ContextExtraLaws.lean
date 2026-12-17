module
public import AuthzProof.FlowSupport
public import AuthzProof.Scan

/-! Universal laws for the response/context validator path and projection
    dispatch (§§3.5–3.7, 4.1).

    * Exact total acceptance/refusal laws for `validate_query_anchors`,
      `validate_response_key_sets` and `validate_response_contexts`.
    * The key-set sort law is stated over the generated `utf16_compare`
      result; totality of that ordering is proved on the UTF-8 domain that
      `Text::parse` establishes for decoded wire text.
    * High-level `project` dispatch and budget omission laws.

    All laws state the exact result of the unedited generated definitions. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open alloc.vec (Vec)
namespace AuthzProof.ContextExtraLaws
open AuthzProof

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- ------------------------------------------------------------------
-- Shared list/slice stepping helpers

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem slice_drop_index {α : Type} (s : Slice α) (i : Std.Usize)
    (x : α) (rest : List α) (hdrop : s.val.drop i.val = x :: rest) :
    Slice.index_usize s i = .ok x := by
  have hhead : s.val[i.val]? = some x := by
    rw [← List.head?_drop, hdrop]
    rfl
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hhead
  apply Slice.index_usize_eq_ok_iff.mpr
  exact ⟨hlt, heq⟩

private theorem slice_drop_index_of_get {α : Type} (s : Slice α) (i : Std.Usize)
    (rest : List α) (hdrop : s.val.drop i.val = rest)
    (k : Nat) (hk : k < rest.length)
    (haddr : i.val + k < UScalarTy.Usize.size) :
    Slice.index_usize s ⟨i.val + k, haddr⟩ = .ok rest[k] := by
  have hlen := congrArg List.length hdrop
  rw [List.length_drop] at hlen
  have hlt : i.val + k < s.val.length := by omega
  apply Slice.index_usize_eq_ok_iff.mpr
  refine ⟨hlt, ?_⟩
  have hget : s.val[i.val + k]? = some rest[k] := by
    have htake : (s.val.drop i.val)[k]? = some rest[k] := by rw [hdrop]; simp [hk]
    rw [← List.getElem?_drop]
    exact htake
  exact (List.getElem?_eq_some_iff.mp hget).2

private theorem add_one_ok (i : Std.Usize) (h : i.val + 1 < UScalarTy.Usize.size) :
    i + (⟨1, by decide⟩ : Std.Usize) = Result.ok (⟨i.val + 1, h⟩ : Std.Usize) := by
  exact UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) h

private theorem lift_eq_ok {α : Type} (x : α) : lift x = Result.ok x := rfl

private theorem name_segments_eq_of_eq {a b : name.Name} (h : a = b) :
    a.segments.val = b.segments.val := by rw [h]

private theorem name_eq_of_segments_eq {a b : name.Name}
    (h : a.segments.val = b.segments.val) : a = b := by
  cases a
  cases b
  exact congrArg name.Name.mk (Slice.val_inj h)

private theorem decide_name_segments_true {a b : name.Name}
    (h : a = b) : decide (a.segments.val = b.segments.val) = true := by
  rw [name_segments_eq_of_eq h]; simp

private theorem decide_name_segments_false {a b : name.Name}
    (h : a ≠ b) : decide (a.segments.val = b.segments.val) = false := by
  have hs : a.segments.val ≠ b.segments.val := fun hh => h (name_eq_of_segments_eq hh)
  simp [hs]

private theorem contains_name_exact (list : Slice name.Name) (value : name.Name) :
    ∃ b, context.contains_name list value = .ok b ∧
      (b = true ↔ ∃ x ∈ list.val, x = value) := by
  have hscan := Scan.any
    (fun iter => context.contains_name_loop.body value iter)
    (fun x : name.Name => x = value)
    (by simp [context.contains_name_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      by_cases same : x = value
      · left
        refine ⟨same, ?_⟩
        simp [context.contains_name_loop.body, IteratorSliceIter.next_cons,
          nameEquality x value, decide_name_segments_true same]
      · right
        refine ⟨same, ?_⟩
        simp [context.contains_name_loop.body, IteratorSliceIter.next_cons,
          nameEquality x value, decide_name_segments_false same])
    list.val
  obtain ⟨b, hloop, spec⟩ := hscan
  refine ⟨b, ?_, spec⟩
  simpa [context.contains_name, context.contains_name_loop] using hloop

-- ------------------------------------------------------------------
-- Exact alias lookup and `alias_matches`

private theorem alias_find_loop_aux (aliases : Slice alias.Alias)
    (supplied : name.Name) :
    ∀ (rest : List alias.Alias) (i : Std.Usize),
      i.val + rest.length = aliases.val.length →
      aliases.val.drop i.val = rest →
      ∃ n opt, n ≤ rest.length + 1 ∧
        Runs (fun j => alias.find_loop.body aliases supplied j) i n (.ok opt) ∧
        (opt.isSome = true ↔ ∃ a ∈ rest, a.supplied = supplied) := by
  intro rest
  induction rest with
  | nil =>
    intro i hfit hdrop
    have hnot : ¬ i < Slice.len aliases := by
      show ¬ i.val < aliases.val.length
      simp at hfit
      omega
    refine ⟨1, none, Nat.le_refl _, .done ?_, by simp⟩
    simp [alias.find_loop.body, hnot]
  | cons a rest ih =>
    intro i hfit hdrop
    have hlt : i.val < aliases.val.length := by
      have hl := congrArg List.length hdrop
      simp at hl
      omega
    have hcond : i < Slice.len aliases := hlt
    have hidx : Slice.index_usize aliases i = .ok a :=
      slice_drop_index aliases i a rest hdrop
    have hfit' : i.val + 1 + rest.length = aliases.val.length := by
      have hc := congrArg List.length hdrop
      simp only [List.length_cons, List.length_drop] at hc
      omega
    have htail : aliases.val.drop (i.val + 1) = rest := by
      have h := (drop_head_eq hlt hdrop).2
      simpa using h
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := aliases.bound
      omega
    let j : Std.Usize := ⟨i.val + 1, hroom⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := add_one_ok i hroom
    have heq := nameEquality a.supplied supplied
    by_cases same : a.supplied = supplied
    · have hdec : decide (a.supplied.segments.val = supplied.segments.val) = true :=
        decide_name_segments_true same
      refine ⟨1, some a, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [alias.find_loop.body, hcond, hidx, heq, hdec]
      · simp [same]
    · have hdec : decide (a.supplied.segments.val = supplied.segments.val) = false :=
        decide_name_segments_false same
      obtain ⟨n, opt, bound, run, spec⟩ :=
        ih j (by simp [j]; omega) (by simpa [j] using htail)
      refine ⟨n + 1, opt, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simp [alias.find_loop.body, hcond, hidx, heq, hdec, hnext]
      · constructor
        · intro h
          rcases spec.mp h with ⟨x, hx, hxs⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hxs⟩
        · intro h
          rcases h with ⟨x, hx, hxs⟩
          rcases List.mem_cons.mp hx with rfl | htailmem
          · exact (same hxs).elim
          · exact spec.mpr ⟨x, htailmem, hxs⟩

private theorem alias_find_exact (aliases : Slice alias.Alias) (supplied : name.Name) :
    ∃ opt, alias.find aliases supplied = .ok opt ∧
      (opt.isSome = true ↔ ∃ a ∈ aliases.val, a.supplied = supplied) := by
  obtain ⟨n, opt, bound, run, spec⟩ :=
    alias_find_loop_aux aliases supplied aliases.val (⟨0, by decide⟩)
      (by simp) (by simp)
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := aliases.bound
    omega
  have exec : alias.find_loop aliases supplied (⟨0, by decide⟩) = .ok opt := by
    unfold alias.find_loop loop
    exact run.iterate_eq steps
  refine ⟨opt, ?_, spec⟩
  simpa [alias.find] using exec

private theorem alias_matches_exact (aliases : Slice alias.Alias) (anchor : name.Name) :
    ∃ b, context.alias_matches aliases anchor = .ok b ∧
      (b = true ↔ ∃ a ∈ aliases.val, a.supplied = anchor) := by
  obtain ⟨opt, hfind, spec⟩ := alias_find_exact aliases anchor
  have hb : context.alias_matches aliases anchor = .ok opt.isSome := by
    simp [context.alias_matches, hfind, core.option.Option.is_some]
  exact ⟨opt.isSome, hb, spec⟩

-- ------------------------------------------------------------------
-- Exact query-anchor validation

def AnchorValid (catalog : descriptor.Catalog) (aliases : Slice alias.Alias)
    (a : name.Name) : Prop :=
  a.segments.val = [] ∨
    AuthzProof.Hierarchy.IsResource catalog a ∨
    ∃ al ∈ aliases.val, al.supplied = a

private theorem validate_query_anchors_body_step
    (catalog : descriptor.Catalog) (aliases : Slice alias.Alias)
    (anchors : Slice name.Name) (seen : Vec name.Name)
    (i : Std.Usize) (a : name.Name) (rest : List name.Name)
    (hfit : i.val < anchors.val.length)
    (hdrop : anchors.val.drop i.val = a :: rest)
    (hroom : seen.val.length + 1 < UScalarTy.Usize.size)
    (hnextroom : i.val + 1 < UScalarTy.Usize.size) :
    let j : Std.Usize := ⟨i.val + 1, hnextroom⟩
    (AnchorValid catalog aliases a ∧ (∀ x ∈ seen.val, x ≠ a) →
      ∃ seen1 : Vec name.Name, seen1.val = seen.val ++ [a] ∧
        context.validate_query_anchors_loop.body catalog anchors aliases seen i =
          .ok (.cont (seen1, j))) ∧
    ((¬ AnchorValid catalog aliases a ∨ ∃ x ∈ seen.val, x = a) →
        context.validate_query_anchors_loop.body catalog anchors aliases seen i =
          .ok (.done (.Err context.ContextError.InvalidQuery))) := by
  intro j
  have hcond : i < Slice.len anchors := hfit
  have hidx : Slice.index_usize anchors i = .ok a :=
    slice_drop_index anchors i a rest hdrop
  have hroot := nameIsRoot a
  obtain ⟨bres, hres, hresiff⟩ :=
    AuthzProof.Hierarchy.catalog_is_resource catalog a
  obtain ⟨ba, ha, haiff⟩ := alias_matches_exact aliases a
  obtain ⟨bc, hc, hciff⟩ := contains_name_exact seen a
  have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := add_one_ok i hnextroom
  have hpush : alloc.vec.Vec.push seen a =
      .ok ⟨seen.val ++ [a], by simpa using hroom⟩ :=
    alloc.vec.Vec.push_of_lt seen a hroom
  have hclone := nameClone a
  have hroot_false : a.segments.val ≠ [] → name.Name.is_root a = .ok false := by
    intro hr; rw [hroot]; simp [hr]
  have hroot_true : a.segments.val = [] → name.Name.is_root a = .ok true := by
    intro hr; rw [hroot]; simp [hr]
  have hbres_true : AuthzProof.Hierarchy.IsResource catalog a → bres = true :=
    fun h => hresiff.mpr h
  have hbres_false : ¬ AuthzProof.Hierarchy.IsResource catalog a → bres = false := by
    intro h; cases bres with
    | false => rfl
    | true => exact absurd (hresiff.mp rfl) h
  have hba_true : (∃ al ∈ aliases.val, al.supplied = a) → ba = true :=
    fun h => haiff.mpr h
  have hba_false : ¬ (∃ al ∈ aliases.val, al.supplied = a) → ba = false := by
    intro h; cases ba with
    | false => rfl
    | true => exact absurd (haiff.mp rfl) h
  have hbc_true : (∃ x ∈ seen.val, x = a) → bc = true := fun h => hciff.mpr h
  have hbc_false : (∀ x ∈ seen.val, x ≠ a) → bc = false := by
    intro hfresh
    cases bc with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hxa⟩ := hciff.mp rfl
      exact (hfresh x hx hxa).elim
  constructor
  · rintro ⟨hvalid, hfresh⟩
    have hbc0 := hbc_false hfresh
    let seen1 : Vec name.Name := ⟨seen.val ++ [a], by simpa using hroom⟩
    refine ⟨seen1, rfl, ?_⟩
    have hpush' : alloc.vec.Vec.push seen a = .ok seen1 := hpush
    by_cases hr : a.segments.val = []
    · have hrootval := hroot_true hr
      simp only [context.validate_query_anchors_loop.body, hcond, ite_true, bind_ok,
        hidx, hrootval, hclone, alloc.vec.Vec.deref_eq, hc, hbc0,
        Bool.false_eq_true, ite_false, hpush', hnext]
    · by_cases hresv : AuthzProof.Hierarchy.IsResource catalog a
      · have hresval := hbres_true hresv
        have hrootval := hroot_false hr
        simp only [context.validate_query_anchors_loop.body, hcond, ite_true, bind_ok,
          hidx, hrootval, Bool.false_eq_true, ite_false, hres, hresval, ite_true,
          hclone, alloc.vec.Vec.deref_eq, hc, hbc0, hpush', hnext]
      · have hresval := hbres_false hresv
        have hrootval := hroot_false hr
        have halias : ∃ al ∈ aliases.val, al.supplied = a := by
          rcases hvalid with h | h | h
          · exact (hr h).elim
          · exact (hresv h).elim
          · exact h
        have haval := hba_true halias
        simp only [context.validate_query_anchors_loop.body, hcond, ite_true, bind_ok,
          hidx, hrootval, Bool.false_eq_true, ite_false, hres, hresval, ha, haval,
          ite_true, hclone, alloc.vec.Vec.deref_eq, hc, hbc0, hpush', hnext]
  · intro h
    by_cases hv : AnchorValid catalog aliases a
    · have hseen : ∃ x ∈ seen.val, x = a := by
        rcases h with hneg | hseen
        · exact (hneg hv).elim
        · exact hseen
      have hbc1 := hbc_true hseen
      by_cases hr : a.segments.val = []
      · have hrootval := hroot_true hr
        simp only [context.validate_query_anchors_loop.body, hcond, ite_true, bind_ok,
          hidx, hrootval, alloc.vec.Vec.deref_eq, hc, hbc1, ite_true]
      · by_cases hresv : AuthzProof.Hierarchy.IsResource catalog a
        · have hresval := hbres_true hresv
          have hrootval := hroot_false hr
          simp only [context.validate_query_anchors_loop.body, hcond, ite_true, bind_ok,
            hidx, hrootval, Bool.false_eq_true, ite_false, hres, hresval, ite_true,
            alloc.vec.Vec.deref_eq, hc, hbc1]
        · by_cases halias : ∃ al ∈ aliases.val, al.supplied = a
          · have haval := hba_true halias
            have hresval := hbres_false hresv
            have hrootval := hroot_false hr
            simp only [context.validate_query_anchors_loop.body, hcond, ite_true,
              bind_ok, hidx, hrootval, Bool.false_eq_true, ite_false, hres, hresval,
              ha, haval, ite_true, alloc.vec.Vec.deref_eq, hc, hbc1]
          · have haval := hba_false halias
            have hresval := hbres_false hresv
            have hrootval := hroot_false hr
            simp only [context.validate_query_anchors_loop.body, hcond, ite_true,
              bind_ok, hidx, hrootval, Bool.false_eq_true, ite_false, hres, hresval,
              ha, haval, ite_false]
    · have hnot : ¬ AnchorValid catalog aliases a := hv
      have hrootne : a.segments.val ≠ [] := by
        intro hr; exact hnot (Or.inl hr)
      have hresnot : ¬ AuthzProof.Hierarchy.IsResource catalog a := by
        intro hres; exact hnot (Or.inr (Or.inl hres))
      have haliasnot : ¬ (∃ al ∈ aliases.val, al.supplied = a) := by
        intro hal; exact hnot (Or.inr (Or.inr hal))
      have hrootval := hroot_false hrootne
      have hresval := hbres_false hresnot
      have haval := hba_false haliasnot
      simp only [context.validate_query_anchors_loop.body, hcond, ite_true, bind_ok,
        hidx, hrootval, Bool.false_eq_true, ite_false, hres, hresval, ha, haval,
        ite_false]

private def QueryAccepted (catalog : descriptor.Catalog) (aliases : Slice alias.Alias)
    (rest : List name.Name) (seen : Vec name.Name) : Prop :=
  rest.Nodup ∧
    (∀ x ∈ seen.val, ∀ y ∈ rest, x ≠ y) ∧
    ∀ a ∈ rest, AnchorValid catalog aliases a

private theorem query_accepted_cons_iff (catalog : descriptor.Catalog)
    (aliases : Slice alias.Alias) (a : name.Name) (tail : List name.Name)
    (seen seen1 : Vec name.Name) (hseen1 : seen1.val = seen.val ++ [a]) :
    QueryAccepted catalog aliases (a :: tail) seen ↔
      AnchorValid catalog aliases a ∧ (∀ x ∈ seen.val, x ≠ a) ∧
        QueryAccepted catalog aliases tail seen1 := by
  unfold QueryAccepted
  rw [hseen1]
  constructor
  · rintro ⟨hnod, hcross, hvalid⟩
    obtain ⟨hat, htail⟩ := List.nodup_cons.mp hnod
    refine ⟨hvalid a List.mem_cons_self, ?_, htail, ?_, ?_⟩
    · intro x hx hxa
      exact hcross x hx a List.mem_cons_self hxa
    · intro x hx y hy
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hcross x hx' y (List.mem_cons_of_mem _ hy)
      · rcases List.mem_singleton.mp hx' with rfl
        exact fun hxy => hat (hxy ▸ hy)
    · intro y hy
      exact hvalid y (List.mem_cons_of_mem _ hy)
  · rintro ⟨hva, hfresh, hnod, hcross, hvalid⟩
    refine ⟨List.nodup_cons.mpr ⟨?_, hnod⟩, ?_, ?_⟩
    · intro hamem
      exact (hcross a (List.mem_append_right seen.val (List.mem_singleton_self a)) a hamem) rfl
    · intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hytail
      · exact hfresh x hx
      · exact hcross x (List.mem_append_left [a] hx) y hytail
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hytail
      · exact hva
      · exact hvalid y hytail

private theorem validate_query_anchors_aux (catalog : descriptor.Catalog)
    (aliases : Slice alias.Alias) (anchors : Slice name.Name) :
    ∀ (rest : List name.Name) (seen : Vec name.Name) (i : Std.Usize),
      i.val + rest.length = anchors.val.length →
      anchors.val.drop i.val = rest →
      seen.val.length + rest.length < UScalarTy.Usize.size →
      ∃ (n : Nat) (answer : core.result.Result Unit context.ContextError), n ≤ rest.length + 1 ∧
        Runs (fun state : Vec name.Name × Std.Usize =>
            context.validate_query_anchors_loop.body catalog anchors aliases
              state.1 state.2)
          (seen, i) n (.ok answer) ∧
        (answer = .Ok () ↔ QueryAccepted catalog aliases rest seen) ∧
        (answer = .Err context.ContextError.InvalidQuery ↔
          ¬ QueryAccepted catalog aliases rest seen) := by
  intro rest
  induction rest with
  | nil =>
    intro seen i hfit hdrop hroom
    have hnot : ¬ i < Slice.len anchors := by
      show ¬ i.val < anchors.val.length
      simp at hfit
      omega
    refine ⟨1, .Ok (), Nat.le_refl _, .done ?_, ?_, ?_⟩
    · simp [context.validate_query_anchors_loop.body, hnot]
    · constructor
      · intro _; exact ⟨List.nodup_nil, by simp, by simp⟩
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro hacc
        exact (hacc ⟨List.nodup_nil, by simp, by simp⟩).elim
  | cons a tail ih =>
    intro seen i hfit hdrop hroom
    have hilt : i.val < anchors.val.length := by
      have hl := congrArg List.length hdrop
      simp at hl
      omega
    have hnextroom : i.val + 1 < UScalarTy.Usize.size := by
      have := anchors.bound
      omega
    let j : Std.Usize := ⟨i.val + 1, hnextroom⟩
    have hdropj : anchors.val.drop j.val = tail := by
      have hh := drop_head_eq hilt hdrop
      simpa [j] using hh.2
    have hfitj : j.val + tail.length = anchors.val.length := by
      have hfit' := hfit
      simp only [List.length_cons] at hfit'
      simp only [j]
      omega
    have hroomj : seen.val.length + 1 + tail.length < UScalarTy.Usize.size := by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hroom
    have hroomStep : seen.val.length + 1 < UScalarTy.Usize.size := by
      simp only [List.length_cons] at hroom
      omega
    have hbody := validate_query_anchors_body_step catalog aliases anchors seen i a tail
      hilt hdrop hroomStep hnextroom
    by_cases hv : AnchorValid catalog aliases a
    · by_cases hmem : ∃ x ∈ seen.val, x = a
      · have hstep := hbody.2 (Or.inr hmem)
        have hPfalse : ¬ QueryAccepted catalog aliases (a :: tail) seen := by
          intro hacc
          obtain ⟨x, hx, hxa⟩ := hmem
          exact (hacc.2.1 x hx a List.mem_cons_self) hxa
        refine ⟨1, .Err context.ContextError.InvalidQuery,
          Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_, ?_⟩
        · constructor
          · intro h; cases h
          · intro hacc; exact (hPfalse hacc).elim
        · constructor
          · intro _; exact hPfalse
          · intro _; rfl
      · have hfresh : ∀ x ∈ seen.val, x ≠ a :=
          fun x hx hxa => hmem ⟨x, hx, hxa⟩
        obtain ⟨seen1, hseen1, hstep⟩ := hbody.1 ⟨hv, hfresh⟩
        have hroom1 : seen1.val.length + tail.length < UScalarTy.Usize.size := by
          rw [hseen1]
          simp only [List.length_append, List.length_singleton]
          omega
        obtain ⟨n, answer, bound, run, hok, herr⟩ :=
          ih seen1 j hfitj hdropj hroom1
        have hP : QueryAccepted catalog aliases (a :: tail) seen ↔
            QueryAccepted catalog aliases tail seen1 := by
          rw [query_accepted_cons_iff catalog aliases a tail seen seen1 hseen1]
          exact ⟨fun h => h.2.2, fun h => ⟨hv, hfresh, h⟩⟩
        refine ⟨n + 1, answer, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_⟩
        · exact hok.trans hP.symm
        · exact herr.trans (not_congr hP).symm
    · have hPfalse : ¬ QueryAccepted catalog aliases (a :: tail) seen :=
        fun hacc => hv (hacc.2.2 a List.mem_cons_self)
      have hstep := hbody.2 (Or.inl hv)
      refine ⟨1, .Err context.ContextError.InvalidQuery,
        Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro hacc; exact (hPfalse hacc).elim
      · constructor
        · intro _; exact hPfalse
        · intro _; rfl

theorem validate_query_anchors_exact (catalog : descriptor.Catalog)
    (anchors : Slice name.Name) (aliases : Slice alias.Alias) :
    (context.validate_query_anchors catalog anchors aliases = .ok (.Ok ()) ↔
      anchors.val.Nodup ∧ ∀ a ∈ anchors.val, AnchorValid catalog aliases a) ∧
    (context.validate_query_anchors catalog anchors aliases =
        .ok (.Err context.ContextError.InvalidQuery) ↔
      ¬ (anchors.val.Nodup ∧ ∀ a ∈ anchors.val, AnchorValid catalog aliases a)) ∧
    (context.validate_query_anchors catalog anchors aliases = .ok (.Ok ()) ∨
      context.validate_query_anchors catalog anchors aliases =
        .ok (.Err context.ContextError.InvalidQuery)) := by
  obtain ⟨n, answer, bound, run, hok, herr⟩ :=
    validate_query_anchors_aux catalog aliases anchors anchors.val
      (alloc.vec.Vec.new name.Name) (⟨0, by decide⟩)
      (by simp) (by simp)
      (by simp; exact anchors.bound)
  have steps : n ≤ LoopBound.steps
      ((alloc.vec.Vec.new name.Name : Vec name.Name), (⟨0, by decide⟩ : Std.Usize)) := by
    show n ≤ UScalarTy.Usize.size - 0
    have hb : n ≤ anchors.val.length + 1 := bound
    have := anchors.bound
    omega
  have exec : context.validate_query_anchors_loop catalog anchors aliases
      (alloc.vec.Vec.new name.Name) (⟨0, by decide⟩) = .ok answer := by
    unfold context.validate_query_anchors_loop loop
    exact run.iterate_eq steps
  have whole : context.validate_query_anchors catalog anchors aliases = .ok answer := by
    simpa [context.validate_query_anchors] using exec
  have acceptedEq : (answer = .Ok () ↔
      anchors.val.Nodup ∧ ∀ a ∈ anchors.val, AnchorValid catalog aliases a) := by
    simpa [QueryAccepted] using hok
  have refusedEq : (answer = .Err context.ContextError.InvalidQuery ↔
      ¬ (anchors.val.Nodup ∧ ∀ a ∈ anchors.val, AnchorValid catalog aliases a)) := by
    simpa [QueryAccepted] using herr
  have refusedResult : (¬ (anchors.val.Nodup ∧
      ∀ a ∈ anchors.val, AnchorValid catalog aliases a)) →
      answer = .Err context.ContextError.InvalidQuery := refusedEq.mpr
  have acceptedResult : (anchors.val.Nodup ∧
      ∀ a ∈ anchors.val, AnchorValid catalog aliases a) → answer = .Ok ():= acceptedEq.mpr
  constructor
  · constructor
    · intro h; exact acceptedEq.mp (Result.ok.inj (whole.symm.trans h))
    · intro hacc; rw [whole, acceptedResult hacc]
  constructor
  · constructor
    · intro h; exact refusedEq.mp (Result.ok.inj (whole.symm.trans h))
    · intro hnot; rw [whole, refusedResult hnot]
  · by_cases hacc : anchors.val.Nodup ∧ ∀ a ∈ anchors.val, AnchorValid catalog aliases a
    · left; rw [whole, acceptedResult hacc]
    · right; rw [whole, refusedResult hacc]

-- ------------------------------------------------------------------
-- UTF-16 ordering totality on UTF-8 valid inputs

private theorem utf16_ascii_step (bytes : Slice Std.U8) (units : Vec Std.U16)
    (i : Std.Usize) (a : Std.U8) (rest : List Std.U8)
    (ha : a.val < 128)
    (hdrop : bytes.val.drop i.val = a :: rest)
    (hroom : units.val.length + (a :: rest).length < UScalarTy.Usize.size)
    (hi_bound : i.val + 1 < UScalarTy.Usize.size) :
    ∃ units' next, context.utf16_bytes units bytes i = .ok (units', next) ∧
      next.val = i.val + 1 ∧ units'.val.length = units.val.length + 1 ∧
      units'.val.length + rest.length < UScalarTy.Usize.size := by
  let i1 : Std.Usize := ⟨i.val + 1, hi_bound⟩
  have hidx : Slice.index_usize bytes i = .ok a := by
    apply Slice.index_usize_eq_ok_iff.mpr
    have hlt : i.val < bytes.val.length := by
      have := congrArg List.length hdrop
      simp at this; omega
    refine ⟨hlt, ?_⟩
    have hh := drop_head_eq hlt hdrop
    exact hh.1
  have hadd1 : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
    UScalar.add_of_lt i _ hi_bound
  have hpush_room : units.val.length + 1 < UScalarTy.Usize.size := by
    simp only [List.length_cons] at hroom; omega
  let u1 : Vec Std.U16 := ⟨units.val ++ [UScalar.cast .U16 a], by
    simp only [List.length_append, List.length_singleton]; exact hpush_room⟩
  have hpush : alloc.vec.Vec.push units (UScalar.cast .U16 a) = Result.ok u1 :=
    alloc.vec.Vec.push_of_lt units _ hpush_room
  have hlt128 : a < (⟨128, by decide⟩ : Std.U8) := ha
  refine ⟨u1, i1, ?_, rfl, ?_, ?_⟩
  · unfold context.utf16_bytes
    rw [hidx]
    conv => lhs; rw [bind_ok]
    rw [hadd1]
    conv => lhs; rw [bind_ok]
    rw [ite_eq_left hlt128]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    rw [hpush]
    conv => lhs; rw [bind_ok]
  · simp only [u1, List.length_append, List.length_singleton]
  · simp only [u1, List.length_append, List.length_singleton]
    simp only [List.length_cons] at hroom
    omega

private theorem utf16_two_step (bytes : Slice Std.U8) (units : Vec Std.U16)
    (i : Std.Usize) (a b : Std.U8) (rest : List Std.U8)
    (ha : 194 ≤ a.val ∧ a.val < 224)
    (hb : 128 ≤ b.val ∧ b.val < 192)
    (hdrop : bytes.val.drop i.val = a :: b :: rest)
    (hroom : units.val.length + (a :: b :: rest).length < UScalarTy.Usize.size)
    (hi_bound : i.val + 2 < UScalarTy.Usize.size) :
    ∃ units' next, context.utf16_bytes units bytes i = .ok (units', next) ∧
      next.val = i.val + 2 ∧ units'.val.length = units.val.length + 1 ∧
      units'.val.length + rest.length < UScalarTy.Usize.size := by
  have h32big : (10000000 : Nat) < UScalarTy.U32.size := by decide
  simp only [List.length_cons] at hroom
  have hlt : i.val < bytes.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hlt1 : i.val + 1 < bytes.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hh := drop_head_eq hlt hdrop
  have hidx : Slice.index_usize bytes i = .ok a := by
    apply Slice.index_usize_eq_ok_iff.mpr
    exact ⟨hlt, hh.1⟩
  let i1 : Std.Usize := ⟨i.val + 1, by omega⟩
  have h1lt : i1.val < bytes.val.length := by simp [i1]; omega
  have hdrop1 : bytes.val.drop i1.val = b :: rest := by simpa [i1] using hh.2
  have hh1 := drop_head_eq h1lt hdrop1
  have hidx1 : Slice.index_usize bytes i1 = .ok b := by
    apply Slice.index_usize_eq_ok_iff.mpr
    exact ⟨h1lt, hh1.1⟩
  have hadd1 : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
    UScalar.add_of_lt i _ (by show i.val + 1 < UScalarTy.Usize.size; omega)
  have hlt128 : ¬ a < (⟨128, by decide⟩ : Std.U8) := by show ¬ a.val < 128; omega
  have hge240 : ¬ a >= (⟨240, by decide⟩ : Std.U8) := by show ¬ 240 ≤ a.val; omega
  have hge224 : ¬ a >= (⟨224, by decide⟩ : Std.U8) := by show ¬ 224 ≤ a.val; omega
  let r2 : Std.U8 := ⟨a.val - 194, by have := a.bound; omega⟩
  have hsub2 : a - (⟨194, by decide⟩ : Std.U8) = Result.ok r2 :=
    UScalar.sub_of_le a _ (by show 194 ≤ a.val; omega)
  have hc1val : (UScalar.cast .U32 r2).val = a.val - 194 := by
    unfold UScalar.cast UScalar.wrap
    apply Nat.mod_eq_of_lt
    simp only [r2]; omega
  let p1 : Std.U32 := ⟨(UScalar.cast .U32 r2).val * 64, by omega⟩
  have hmul1 : UScalar.cast .U32 r2 * (⟨64, by decide⟩ : Std.U32) = Result.ok p1 :=
    UScalar.mul_of_lt (UScalar.cast .U32 r2) (⟨64, by decide⟩ : Std.U32) p1.bound
  let r6 : Std.U8 := ⟨b.val - 128, by have := b.bound; omega⟩
  have hsub6 : b - (⟨128, by decide⟩ : Std.U8) = Result.ok r6 :=
    UScalar.sub_of_le b _ (by show 128 ≤ b.val; omega)
  have hc2val : (UScalar.cast .U32 r6).val = b.val - 128 := by
    unfold UScalar.cast UScalar.wrap
    apply Nat.mod_eq_of_lt
    simp only [r6]; omega
  let cp : Std.U32 := ⟨p1.val + (UScalar.cast .U32 r6).val, by
    have hp : p1.val = (UScalar.cast .U32 r2).val * 64 := rfl
    rw [hp, hc1val, hc2val]; omega⟩
  have hadd2 : p1 + UScalar.cast .U32 r6 = Result.ok cp :=
    UScalar.add_of_lt p1 (UScalar.cast .U32 r6) cp.bound
  let i8 : Std.Usize := ⟨i1.val + 1, by simp [i1]; omega⟩
  have hadd8 : i1 + (⟨1, by decide⟩ : Std.Usize) = Result.ok i8 :=
    UScalar.add_of_lt i1 _ (by show i1.val + 1 < UScalarTy.Usize.size; simp [i1]; omega)
  have hpush_room : units.val.length + 1 < UScalarTy.Usize.size := by
    omega
  let u1 : Vec Std.U16 := ⟨units.val ++ [UScalar.cast .U16 cp], by
    simp only [List.length_append, List.length_singleton]; exact hpush_room⟩
  have hpush : alloc.vec.Vec.push units (UScalar.cast .U16 cp) = Result.ok u1 :=
    alloc.vec.Vec.push_of_lt units _ hpush_room
  refine ⟨u1, i8, ?_, ?_, ?_, ?_⟩
  · unfold context.utf16_bytes
    rw [hidx]
    conv => lhs; rw [bind_ok]
    rw [hadd1]
    conv => lhs; rw [bind_ok]
    rw [ite_eq_right hlt128]
    rw [ite_eq_right hge240]
    rw [ite_eq_right hge224]
    conv => lhs; arg 1; rw [hsub2]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hmul1]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hidx1]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hsub6]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hadd2]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hadd8]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hpush]
    conv => lhs; rw [bind_ok]
  · simp [i8, i1]
  · simp [u1]
  · simp only [u1, List.length_append, List.length_singleton]
    omega

private theorem utf16_three_step (bytes : Slice Std.U8) (units : Vec Std.U16)
    (i : Std.Usize) (a b c : Std.U8) (rest : List Std.U8)
    (ha : 224 ≤ a.val ∧ a.val < 240)
    (hb : 128 ≤ b.val ∧ b.val < 192)
    (hc : 128 ≤ c.val ∧ c.val < 192)
    (hdrop : bytes.val.drop i.val = a :: b :: c :: rest)
    (hroom : units.val.length + (a :: b :: c :: rest).length < UScalarTy.Usize.size)
    (hi_bound : i.val + 3 < UScalarTy.Usize.size) :
    ∃ units' next, context.utf16_bytes units bytes i = .ok (units', next) ∧
      next.val = i.val + 3 ∧ units'.val.length = units.val.length + 1 ∧
      units'.val.length + rest.length < UScalarTy.Usize.size := by
  have h32big : (65536 : Nat) < UScalarTy.U32.size := by decide
  simp only [List.length_cons] at hroom
  have hlt : i.val < bytes.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hlt1 : i.val + 1 < bytes.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hlt2 : i.val + 2 < bytes.val.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hh := drop_head_eq hlt hdrop
  have hidx : Slice.index_usize bytes i = .ok a := by
    apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨hlt, hh.1⟩
  let i1 : Std.Usize := ⟨i.val + 1, by omega⟩
  have h1lt : i1.val < bytes.val.length := by simp [i1]; omega
  have hdrop1 : bytes.val.drop i1.val = b :: c :: rest := by simpa [i1] using hh.2
  have hh1 := drop_head_eq h1lt hdrop1
  have hidx1 : Slice.index_usize bytes i1 = .ok b := by
    apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨h1lt, hh1.1⟩
  have hadd1 : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
    UScalar.add_of_lt i _ (by show i.val + 1 < UScalarTy.Usize.size; omega)
  let i4 : Std.Usize := ⟨i1.val + 1, by simp [i1]; omega⟩
  have h4lt : i4.val < bytes.val.length := by simp [i4, i1]; omega
  have hdrop4 : bytes.val.drop i4.val = c :: rest := by
    have htail : bytes.val.drop (i1.val + 1) = c :: rest := hh1.2
    simpa [i4] using htail
  have hh4 := drop_head_eq h4lt hdrop4
  have hidx4 : Slice.index_usize bytes i4 = .ok c := by
    apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨h4lt, hh4.1⟩
  have hadd4 : i1 + (⟨1, by decide⟩ : Std.Usize) = Result.ok i4 :=
    UScalar.add_of_lt i1 _ (by show i1.val + 1 < UScalarTy.Usize.size; simp [i1]; omega)
  have hlt128 : ¬ a < (⟨128, by decide⟩ : Std.U8) := by show ¬ a.val < 128; omega
  have hge240 : ¬ a >= (⟨240, by decide⟩ : Std.U8) := by show ¬ 240 ≤ a.val; omega
  have hge224 : a >= (⟨224, by decide⟩ : Std.U8) := by show 224 ≤ a.val; omega
  let rb : Std.U8 := ⟨b.val - 128, by have := b.bound; omega⟩
  have hsubb : b - (⟨128, by decide⟩ : Std.U8) = Result.ok rb :=
    UScalar.sub_of_le b _ (by show 128 ≤ b.val; omega)
  have hbval : (UScalar.cast .U32 rb).val = b.val - 128 := by
    unfold UScalar.cast UScalar.wrap
    apply Nat.mod_eq_of_lt
    have hb8 := rb.bound
    change rb.val < UScalarTy.U32.size
    have hs : UScalarTy.U8.size ≤ UScalarTy.U32.size := by decide
    omega
  let rc : Std.U8 := ⟨c.val - 128, by have := c.bound; omega⟩
  have hsubc : c - (⟨128, by decide⟩ : Std.U8) = Result.ok rc :=
    UScalar.sub_of_le c _ (by show 128 ≤ c.val; omega)
  have hcval : (UScalar.cast .U32 rc).val = c.val - 128 := by
    unfold UScalar.cast UScalar.wrap
    apply Nat.mod_eq_of_lt
    have hc8 := rc.bound
    change rc.val < UScalarTy.U32.size
    have hs : UScalarTy.U8.size ≤ UScalarTy.U32.size := by decide
    omega
  let rlead : Std.U8 := ⟨a.val - 224, by have := a.bound; omega⟩
  have hsublead : a - (⟨224, by decide⟩ : Std.U8) = Result.ok rlead :=
    UScalar.sub_of_le a _ (by show 224 ≤ a.val; omega)
  have hleadval : (UScalar.cast .U32 rlead).val = a.val - 224 := by
    unfold UScalar.cast UScalar.wrap
    apply Nat.mod_eq_of_lt
    have hl8 := rlead.bound
    change rlead.val < UScalarTy.U32.size
    have hs : UScalarTy.U8.size ≤ UScalarTy.U32.size := by decide
    omega
  have hlead_le : (UScalar.cast .U32 rlead).val ≤ 15 := by rw [hleadval]; omega
  have hb_le : (UScalar.cast .U32 rb).val ≤ 63 := by rw [hbval]; omega
  have hc_le : (UScalar.cast .U32 rc).val ≤ 63 := by rw [hcval]; omega
  have hp1_bound : (UScalar.cast .U32 rlead).val * 4096 < UScalarTy.U32.size := by
    have le := Nat.mul_le_mul_right 4096 hlead_le
    have hle : (UScalar.cast .U32 rlead).val * 4096 ≤ 61440 := by
      simpa using le
    omega
  let p1 : Std.U32 := ⟨(UScalar.cast .U32 rlead).val * 4096, hp1_bound⟩
  have hmul1 : UScalar.cast .U32 rlead * (⟨4096, by decide⟩ : Std.U32) = Result.ok p1 :=
    UScalar.mul_of_lt (UScalar.cast .U32 rlead) (⟨4096, by decide⟩ : Std.U32) p1.bound
  have hp2_bound : (UScalar.cast .U32 rb).val * 64 < UScalarTy.U32.size := by
    have le := Nat.mul_le_mul_right 64 hb_le
    have hle : (UScalar.cast .U32 rb).val * 64 ≤ 4032 := by
      simpa using le
    omega
  let p2 : Std.U32 := ⟨(UScalar.cast .U32 rb).val * 64, hp2_bound⟩
  have hmul2 : UScalar.cast .U32 rb * (⟨64, by decide⟩ : Std.U32) = Result.ok p2 :=
    UScalar.mul_of_lt (UScalar.cast .U32 rb) (⟨64, by decide⟩ : Std.U32) p2.bound
  have hp1_le : p1.val ≤ 61440 := by
    show (UScalar.cast .U32 rlead).val * 4096 ≤ 61440
    have le := Nat.mul_le_mul_right 4096 hlead_le
    simpa using le
  have hp2_le : p2.val ≤ 4032 := by
    show (UScalar.cast .U32 rb).val * 64 ≤ 4032
    have le := Nat.mul_le_mul_right 64 hb_le
    simpa using le
  have hp3_bound : p1.val + p2.val < UScalarTy.U32.size := by omega
  let p3 : Std.U32 := ⟨p1.val + p2.val, hp3_bound⟩
  have hadd2 : p1 + p2 = Result.ok p3 :=
    UScalar.add_of_lt p1 p2 p3.bound
  have hp3_le : p3.val ≤ 65472 := by
    show p1.val + p2.val ≤ 65472
    omega
  have hcp_bound : p3.val + (UScalar.cast .U32 rc).val < UScalarTy.U32.size := by omega
  let cp : Std.U32 := ⟨p3.val + (UScalar.cast .U32 rc).val, hcp_bound⟩
  have hadd3 : p3 + UScalar.cast .U32 rc = Result.ok cp :=
    UScalar.add_of_lt p3 (UScalar.cast .U32 rc) cp.bound
  let i12 : Std.Usize := ⟨i1.val + 2, by simp [i1]; omega⟩
  have hadd12 : i1 + (⟨2, by decide⟩ : Std.Usize) = Result.ok i12 :=
    UScalar.add_of_lt i1 (⟨2, by decide⟩ : Std.Usize) i12.bound
  have hpush_room : units.val.length + 1 < UScalarTy.Usize.size := by omega
  let u1 : Vec Std.U16 := ⟨units.val ++ [UScalar.cast .U16 cp], by
    simp only [List.length_append, List.length_singleton]; exact hpush_room⟩
  have hpush : alloc.vec.Vec.push units (UScalar.cast .U16 cp) = Result.ok u1 :=
    alloc.vec.Vec.push_of_lt units _ hpush_room
  refine ⟨u1, i12, ?_, ?_, ?_, ?_⟩
  · unfold context.utf16_bytes
    rw [hidx]
    conv => lhs; rw [bind_ok]
    rw [hadd1]
    conv => lhs; rw [bind_ok]
    rw [ite_eq_right hlt128]
    rw [ite_eq_right hge240]
    rw [ite_eq_left hge224]
    conv => lhs; arg 1; rw [hidx1]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hsubb]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hadd4]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hidx4]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hsubc]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hsublead]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hmul1]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hmul2]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hadd2]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hadd3]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hadd12]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hpush]
    conv => lhs; rw [bind_ok]
  · simp [i12, i1]
  · simp [u1]
  · simp only [u1, List.length_append, List.length_singleton]
    omega

private theorem utf16_four_step (bytes : Slice Std.U8) (units : Vec Std.U16)
    (i : Std.Usize) (a b c d : Std.U8) (rest : List Std.U8)
    (ha : 240 ≤ a.val ∧ a.val ≤ 244)
    (hb : 128 ≤ b.val ∧ b.val < 192)
    (hc : 128 ≤ c.val ∧ c.val < 192)
    (hd : 128 ≤ d.val ∧ d.val < 192)
    (hnotOver : a.val = 240 → 144 ≤ b.val)
    (hdrop : bytes.val.drop i.val = a :: b :: c :: d :: rest)
    (hroom : units.val.length + (a :: b :: c :: d :: rest).length < UScalarTy.Usize.size)
    (hi_bound : i.val + 4 < UScalarTy.Usize.size) :
    ∃ units' next, context.utf16_bytes units bytes i = .ok (units', next) ∧
      next.val = i.val + 4 ∧ units'.val.length = units.val.length + 2 ∧
      units'.val.length + rest.length < UScalarTy.Usize.size := by
  have h32big : (2000000 : Nat) < UScalarTy.U32.size := by decide
  simp only [List.length_cons] at hroom
  have hdrop_len : bytes.val.length - i.val = 4 + rest.length := by
    have := congrArg List.length hdrop; simp at this; omega
  have hlt : i.val < bytes.val.length := by omega
  have hh := drop_head_eq hlt hdrop
  have hidx : Slice.index_usize bytes i = .ok a := by
    apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨hlt, hh.1⟩
  let i1 : Std.Usize := ⟨i.val + 1, by omega⟩
  have h1lt : i1.val < bytes.val.length := by simp [i1]; omega
  have hdrop1 : bytes.val.drop i1.val = b :: c :: d :: rest := by simpa [i1] using hh.2
  have hh1 := drop_head_eq h1lt hdrop1
  have hidx1 : Slice.index_usize bytes i1 = .ok b := by
    apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨h1lt, hh1.1⟩
  have hadd1 : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
    UScalar.add_of_lt i _ (by show i.val + 1 < UScalarTy.Usize.size; omega)
  let i4 : Std.Usize := ⟨i1.val + 1, by simp [i1]; omega⟩
  have h4lt : i4.val < bytes.val.length := by simp [i4, i1]; omega
  have hdrop4 : bytes.val.drop i4.val = c :: d :: rest := by
    have htail : bytes.val.drop (i1.val + 1) = c :: d :: rest := hh1.2
    simpa [i4] using htail
  have hh4 := drop_head_eq h4lt hdrop4
  have hidx4 : Slice.index_usize bytes i4 = .ok c := by
    apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨h4lt, hh4.1⟩
  have haddI4 : i1 + (⟨1, by decide⟩ : Std.Usize) = Result.ok i4 :=
    UScalar.add_of_lt i1 _ (by show i1.val + 1 < UScalarTy.Usize.size; simp [i1]; omega)
  let i7 : Std.Usize := ⟨i1.val + 2, by simp [i1]; omega⟩
  have h7lt : i7.val < bytes.val.length := by simp [i7, i1]; omega
  have hdrop7 : bytes.val.drop i7.val = d :: rest := by
    have htail : bytes.val.drop (i1.val + 2) = d :: rest := hh4.2
    simpa [i7] using htail
  have hh7 := drop_head_eq h7lt hdrop7
  have hidx7 : Slice.index_usize bytes i7 = .ok d := by
    apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨h7lt, hh7.1⟩
  have hadd7 : i1 + (⟨2, by decide⟩ : Std.Usize) = Result.ok i7 :=
    UScalar.add_of_lt i1 (⟨2, by decide⟩ : Std.Usize) i7.bound
  have hlt128 : ¬ a < (⟨128, by decide⟩ : Std.U8) := by show ¬ a.val < 128; omega
  have hge240 : a >= (⟨240, by decide⟩ : Std.U8) := by show 240 ≤ a.val; omega
  let rb : Std.U8 := ⟨b.val - 128, by have := b.bound; omega⟩
  have hsubb : b - (⟨128, by decide⟩ : Std.U8) = Result.ok rb :=
    UScalar.sub_of_le b _ (by show 128 ≤ b.val; omega)
  have hbval : (UScalar.cast .U32 rb).val = b.val - 128 := by
    unfold UScalar.cast UScalar.wrap
    apply Nat.mod_eq_of_lt
    have hb8 := rb.bound
    change rb.val < UScalarTy.U32.size
    have hs : UScalarTy.U8.size ≤ UScalarTy.U32.size := by decide
    omega
  let rc : Std.U8 := ⟨c.val - 128, by have := c.bound; omega⟩
  have hsubc : c - (⟨128, by decide⟩ : Std.U8) = Result.ok rc :=
    UScalar.sub_of_le c _ (by show 128 ≤ c.val; omega)
  have hcval : (UScalar.cast .U32 rc).val = c.val - 128 := by
    unfold UScalar.cast UScalar.wrap
    apply Nat.mod_eq_of_lt
    have hc8 := rc.bound
    change rc.val < UScalarTy.U32.size
    have hs : UScalarTy.U8.size ≤ UScalarTy.U32.size := by decide
    omega
  let rd : Std.U8 := ⟨d.val - 128, by have := d.bound; omega⟩
  have hsubd : d - (⟨128, by decide⟩ : Std.U8) = Result.ok rd :=
    UScalar.sub_of_le d _ (by show 128 ≤ d.val; omega)
  have hdval : (UScalar.cast .U32 rd).val = d.val - 128 := by
    unfold UScalar.cast UScalar.wrap
    apply Nat.mod_eq_of_lt
    have hd8 := rd.bound
    change rd.val < UScalarTy.U32.size
    have hs : UScalarTy.U8.size ≤ UScalarTy.U32.size := by decide
    omega
  let rlead : Std.U8 := ⟨a.val - 240, by have := a.bound; omega⟩
  have hsublead : a - (⟨240, by decide⟩ : Std.U8) = Result.ok rlead :=
    UScalar.sub_of_le a _ (by show 240 ≤ a.val; omega)
  have hleadval : (UScalar.cast .U32 rlead).val = a.val - 240 := by
    unfold UScalar.cast UScalar.wrap
    apply Nat.mod_eq_of_lt
    have hl8 := rlead.bound
    change rlead.val < UScalarTy.U32.size
    have hs : UScalarTy.U8.size ≤ UScalarTy.U32.size := by decide
    omega
  have hlead_le : (UScalar.cast .U32 rlead).val ≤ 4 := by rw [hleadval]; omega
  have hb_le : (UScalar.cast .U32 rb).val ≤ 63 := by rw [hbval]; omega
  have hc_le : (UScalar.cast .U32 rc).val ≤ 63 := by rw [hcval]; omega
  have hd_le : (UScalar.cast .U32 rd).val ≤ 63 := by rw [hdval]; omega
  have hlead_low : (a.val = 240) → 16 ≤ (UScalar.cast .U32 rb).val := by
    intro ha240
    rw [hbval]
    have := hnotOver ha240
    omega
  have hp1_bound : (UScalar.cast .U32 rlead).val * 262144 < UScalarTy.U32.size := by
    have le := Nat.mul_le_mul_right 262144 hlead_le
    have hle : (UScalar.cast .U32 rlead).val * 262144 ≤ 1048576 := by simpa using le
    omega
  let p1 : Std.U32 := ⟨(UScalar.cast .U32 rlead).val * 262144, hp1_bound⟩
  have hmul1 : UScalar.cast .U32 rlead * (⟨262144, by decide⟩ : Std.U32) = Result.ok p1 :=
    UScalar.mul_of_lt (UScalar.cast .U32 rlead) (⟨262144, by decide⟩ : Std.U32) p1.bound
  have hp2_bound : (UScalar.cast .U32 rb).val * 4096 < UScalarTy.U32.size := by
    have le := Nat.mul_le_mul_right 4096 hb_le
    have hle : (UScalar.cast .U32 rb).val * 4096 ≤ 258048 := by simpa using le
    omega
  let p2 : Std.U32 := ⟨(UScalar.cast .U32 rb).val * 4096, hp2_bound⟩
  have hmul2 : UScalar.cast .U32 rb * (⟨4096, by decide⟩ : Std.U32) = Result.ok p2 :=
    UScalar.mul_of_lt (UScalar.cast .U32 rb) (⟨4096, by decide⟩ : Std.U32) p2.bound
  have hp1_le : p1.val ≤ 1048576 := by
    show (UScalar.cast .U32 rlead).val * 262144 ≤ 1048576
    have le := Nat.mul_le_mul_right 262144 hlead_le
    simpa using le
  have hp2_le : p2.val ≤ 258048 := by
    show (UScalar.cast .U32 rb).val * 4096 ≤ 258048
    have le := Nat.mul_le_mul_right 4096 hb_le
    simpa using le
  have h32_1310720 : (1310720 : Nat) < UScalarTy.U32.size := by decide
  have hp3_le : p1.val + p2.val ≤ 1306624 :=
    Nat.le_trans (Nat.add_le_add hp1_le hp2_le) (by decide)
  have hp3_le'1280 : p1.val + p2.val ≤ 1310720 :=
    Nat.le_trans hp3_le (by decide)
  have hp3_bound : p1.val + p2.val < UScalarTy.U32.size :=
    Nat.lt_of_le_of_lt hp3_le'1280 h32_1310720
  let p3 : Std.U32 := ⟨p1.val + p2.val, hp3_bound⟩
  have haddP3 : p1 + p2 = Result.ok p3 := UScalar.add_of_lt p1 p2 p3.bound
  have hp3_le' : p3.val ≤ 1306624 := hp3_le
  have hp4_bound_raw : (UScalar.cast .U32 rc).val * 64 ≤ 4032 := by
    have le := Nat.mul_le_mul_right 64 hc_le
    simpa using le
  have hp4_bound : (UScalar.cast .U32 rc).val * 64 < UScalarTy.U32.size :=
    Nat.lt_of_le_of_lt (Nat.le_trans hp4_bound_raw (by decide)) h32_1310720
  let p4 : Std.U32 := ⟨(UScalar.cast .U32 rc).val * 64, hp4_bound⟩
  have hmul3 : UScalar.cast .U32 rc * (⟨64, by decide⟩ : Std.U32) = Result.ok p4 :=
    UScalar.mul_of_lt (UScalar.cast .U32 rc) (⟨64, by decide⟩ : Std.U32) p4.bound
  have hp4_le : p4.val ≤ 4032 := hp4_bound_raw
  have hp5_le : p3.val + p4.val ≤ 1310656 :=
    Nat.le_trans (Nat.add_le_add hp3_le' hp4_le) (by decide)
  have hp5_le'1280 : p3.val + p4.val ≤ 1310720 :=
    Nat.le_trans hp5_le (by decide)
  have hp5_bound : p3.val + p4.val < UScalarTy.U32.size :=
    Nat.lt_of_le_of_lt hp5_le'1280 h32_1310720
  let p5 : Std.U32 := ⟨p3.val + p4.val, hp5_bound⟩
  have haddP5 : p3 + p4 = Result.ok p5 := UScalar.add_of_lt p3 p4 p5.bound
  have hp5_le' : p5.val ≤ 1310656 := hp5_le
  have hrd_le : (UScalar.cast .U32 rd).val ≤ 63 := hd_le
  have hcp_le : p5.val + (UScalar.cast .U32 rd).val ≤ 1310720 :=
    Nat.le_trans (Nat.add_le_add hp5_le' hrd_le) (by decide)
  have hcp_bound : p5.val + (UScalar.cast .U32 rd).val < UScalarTy.U32.size :=
    Nat.lt_of_le_of_lt hcp_le h32_1310720
  let cp : Std.U32 := ⟨p5.val + (UScalar.cast .U32 rd).val, hcp_bound⟩
  have haddCp : p5 + UScalar.cast .U32 rd = Result.ok cp :=
    UScalar.add_of_lt p5 (UScalar.cast .U32 rd) cp.bound
  have hcp_le' : cp.val ≤ 1310720 := hcp_le
  have hp2_le_p5 : p2.val ≤ p5.val :=
    Nat.le_trans (Nat.le_add_left p2.val p1.val)
      (Nat.le_add_right (p1.val + p2.val) p4.val)
  have hp1_le_p5 : p1.val ≤ p5.val :=
    Nat.le_trans (Nat.le_add_right p1.val p2.val)
      (Nat.le_add_right (p1.val + p2.val) p4.val)
  have hp5_le_cp : p5.val ≤ cp.val := Nat.le_add_right p5.val (UScalar.cast .U32 rd).val
  have hcp_low : 65536 ≤ cp.val := by
    by_cases ha240 : a.val = 240
    · have hb_low := hlead_low ha240
      have hmul : 16 * 4096 ≤ (UScalar.cast .U32 rb).val * 4096 :=
        Nat.mul_le_mul_right 4096 hb_low
      have hp2_low : 65536 ≤ p2.val := by
        show 65536 ≤ (UScalar.cast .U32 rb).val * 4096
        rw [show (65536 : Nat) = 16 * 4096 by decide]
        exact hmul
      exact Nat.le_trans hp2_low (Nat.le_trans hp2_le_p5 hp5_le_cp)
    · have hle_low : 1 ≤ (UScalar.cast .U32 rlead).val := by rw [hleadval]; omega
      have hmul : 1 * 262144 ≤ (UScalar.cast .U32 rlead).val * 262144 :=
        Nat.mul_le_mul_right 262144 hle_low
      have hp1_low : 262144 ≤ p1.val := by
        show 262144 ≤ (UScalar.cast .U32 rlead).val * 262144
        rw [show (262144 : Nat) = 1 * 262144 by decide]
        exact hmul
      exact Nat.le_trans (show 65536 ≤ 262144 by decide)
        (Nat.le_trans hp1_low (Nat.le_trans hp1_le_p5 hp5_le_cp))
  have hroff_lt : cp.val - 65536 < UScalarTy.U32.size :=
    Nat.lt_of_le_of_lt (Nat.sub_le cp.val 65536) cp.bound
  let roff : Std.U32 := ⟨cp.val - 65536, hroff_lt⟩
  have hsub_off : cp - (⟨65536, by decide⟩ : Std.U32) = Result.ok roff :=
    UScalar.sub_of_le cp _ (by show 65536 ≤ cp.val; exact hcp_low)
  have hroff_le : roff.val ≤ 1245184 := by
    apply Nat.sub_le_of_le_add
    rw [show (1245184 : Nat) + 65536 = 1310720 by decide]
    exact hcp_le'
  let q : Std.U32 := ⟨roff.val / 1024, by
    have hle : roff.val / 1024 ≤ 1245184 / 1024 := Nat.div_le_div_right hroff_le
    have hlt : roff.val / 1024 < UScalarTy.U32.size :=
      Nat.lt_of_le_of_lt (Nat.le_trans hle (by decide))
        (by decide : (1216 : Nat) < UScalarTy.U32.size)
    exact hlt⟩
  have hdiv : roff / (⟨1024, by decide⟩ : Std.U32) = Result.ok q :=
    UScalar.div_of_ne_zero roff _ (by decide)
  have hq_le : q.val ≤ 1216 := by
    show roff.val / 1024 ≤ 1216
    calc roff.val / 1024 ≤ 1245184 / 1024 := Nat.div_le_div_right hroff_le
      _ = 1216 := by decide
  have hpA_le : 55296 + q.val ≤ 1310720 :=
    Nat.le_trans (Nat.add_le_add (Nat.le_refl 55296) hq_le) (by decide)
  let pA : Std.U32 := ⟨55296 + q.val, Nat.lt_of_le_of_lt hpA_le h32_1310720⟩
  have haddA : (⟨55296, by decide⟩ : Std.U32) + q = Result.ok pA :=
    UScalar.add_of_lt (⟨55296, by decide⟩ : Std.U32) q pA.bound
  have hr_lt : roff.val % 1024 < 1024 := Nat.mod_lt roff.val (by decide)
  let r : Std.U32 := ⟨roff.val % 1024, Nat.lt_of_lt_of_le hr_lt (by decide)⟩
  have hmod : roff % (⟨1024, by decide⟩ : Std.U32) = Result.ok r :=
    UScalar.mod_of_ne_zero roff _ (by decide)
  have hr_le : r.val ≤ 1023 := by
    show roff.val % 1024 ≤ 1023
    omega
  have hpB_le : 56320 + r.val ≤ 1310720 :=
    Nat.le_trans (Nat.add_le_add (Nat.le_refl 56320) hr_le) (by decide)
  let pB : Std.U32 := ⟨56320 + r.val, Nat.lt_of_le_of_lt hpB_le h32_1310720⟩
  have haddB : (⟨56320, by decide⟩ : Std.U32) + r = Result.ok pB :=
    UScalar.add_of_lt (⟨56320, by decide⟩ : Std.U32) r pB.bound
  let i17 : Std.Usize := ⟨i1.val + 3, by simp [i1]; omega⟩
  have hadd17 : i1 + (⟨3, by decide⟩ : Std.Usize) = Result.ok i17 :=
    UScalar.add_of_lt i1 (⟨3, by decide⟩ : Std.Usize) i17.bound
  have hpush_room1 : units.val.length + 1 < UScalarTy.Usize.size := by omega
  have hpush_room2 : units.val.length + 2 < UScalarTy.Usize.size := by omega
  let u1 : Vec Std.U16 := ⟨units.val ++ [UScalar.cast .U16 pA], by
    simp only [List.length_append, List.length_singleton]; exact hpush_room1⟩
  have hpush1 : alloc.vec.Vec.push units (UScalar.cast .U16 pA) = Result.ok u1 :=
    alloc.vec.Vec.push_of_lt units _ hpush_room1
  have hu1room : u1.val.length + 1 < UScalarTy.Usize.size := by
    simp only [u1, List.length_append, List.length_singleton]; omega
  let u2 : Vec Std.U16 := ⟨u1.val ++ [UScalar.cast .U16 pB], by
    simp only [List.length_append, List.length_singleton]; exact hu1room⟩
  have hpush2 : alloc.vec.Vec.push u1 (UScalar.cast .U16 pB) = Result.ok u2 :=
    alloc.vec.Vec.push_of_lt u1 _ hu1room
  refine ⟨u2, i17, ?_, ?_, ?_, ?_⟩
  · unfold context.utf16_bytes
    rw [hidx]; conv => lhs; rw [bind_ok]
    rw [hadd1]; conv => lhs; rw [bind_ok]
    rw [ite_eq_right hlt128]
    rw [ite_eq_left hge240]
    rw [hidx1]; conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hsubb]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [haddI4]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hidx4]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hsubc]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hadd7]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hidx7]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hsubd]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hsublead]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hmul1]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hmul2]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [haddP3]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hmul3]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [haddP5]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [haddCp]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hadd17]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hsub_off]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hdiv]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [haddA]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hpush1]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hmod]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [haddB]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [lift_eq_ok]
    conv => lhs; rw [bind_ok]
    conv => lhs; arg 1; rw [hpush2]
    conv => lhs; rw [bind_ok]
  · simp [i17, i1]
  · simp [u2, u1]
  · simp only [u2, u1, List.length_append, List.length_singleton]
    omega


-- ------------------------------------------------------------------
-- Response context validation

def NameSerializable (n : name.Name) : Prop :=
  ∃ out, name.Name.to_bytes n = .ok out

def SameSpelling (a b : name.Name) : Prop :=
  ∃ x y, name.Name.to_bytes a = .ok x ∧ name.Name.to_bytes b = .ok y ∧ x.val = y.val

theorem sameSpelling_refl {a : name.Name} (h : NameSerializable a) : SameSpelling a a := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, x, hx, hx, rfl⟩

theorem sameSpelling_symm {a b : name.Name} (h : SameSpelling a b) : SameSpelling b a := by
  rcases h with ⟨x, y, hx, hy, hv⟩
  exact ⟨y, x, hy, hx, hv.symm⟩

theorem sameSpelling_trans {a b c : name.Name}
    (hab : SameSpelling a b) (hbc : SameSpelling b c) : SameSpelling a c := by
  rcases hab with ⟨x, y, hx, hy, xy⟩
  rcases hbc with ⟨y', z, hy', hz, yz⟩
  have hyy : y' = y := Result.ok.inj (hy'.symm.trans hy)
  subst hyy
  exact ⟨x, z, hx, hz, by rw [xy, yz]⟩

theorem sameSpelling_left {a b : name.Name} (h : SameSpelling a b) : NameSerializable a := by
  rcases h with ⟨x, y, hx, hy, hv⟩
  exact ⟨x, hx⟩

theorem sameSpelling_right {a b : name.Name} (h : SameSpelling a b) : NameSerializable b := by
  rcases h with ⟨x, y, hx, hy, hv⟩
  exact ⟨y, hy⟩

theorem same_name_exact (left right : name.Name)
    (hl : NameSerializable left) (hr : NameSerializable right) :
    ∃ b, context.same_name left right = .ok b ∧ (b = true ↔ SameSpelling left right) := by
  obtain ⟨x, hx⟩ := hl
  obtain ⟨y, hy⟩ := hr
  have heq := equalBytes x y
  refine ⟨decide (x.val = y.val), ?_, ?_⟩
  · simp only [context.same_name, hx, hy, bind_ok, alloc.vec.Vec.deref_eq, heq]
  · constructor
    · intro hb
      have hxy : x.val = y.val := of_decide_eq_true hb
      exact ⟨x, y, hx, hy, hxy⟩
    · rintro ⟨x', y', hx', hy', hv⟩
      have ex : x' = x := Result.ok.inj (hx'.symm.trans hx)
      have ey : y' = y := Result.ok.inj (hy'.symm.trans hy)
      subst ex
      subst ey
      simp [hv]

private theorem name_occurred_loop_aux (names : Slice name.Name) (target : name.Name)
    (htarget : NameSerializable target) :
    ∀ (rest : List name.Name) (i : Std.Usize),
      i.val + rest.length = names.val.length →
      names.val.drop i.val = rest →
      (∀ x ∈ rest, NameSerializable x) →
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (fun j => context.name_occurred_loop.body names target j) i n (.ok b) ∧
        (b = true ↔ ∃ x ∈ rest, SameSpelling x target) := by
  intro rest
  induction rest with
  | nil =>
    intro i hfit hdrop hser
    have hnot : ¬ i < Slice.len names := by
      show ¬ i.val < names.val.length
      simp at hfit
      omega
    refine ⟨1, false, Nat.le_refl _, .done ?_, ?_⟩
    · simp [context.name_occurred_loop.body, hnot]
    · simp
  | cons a rest ih =>
    intro i hfit hdrop hser
    have ha : NameSerializable a := hser a List.mem_cons_self
    have hrest : ∀ x ∈ rest, NameSerializable x :=
      fun x hx => hser x (List.mem_cons_of_mem _ hx)
    have hlt : i.val < names.val.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hcond : i < Slice.len names := hlt
    have hidx : Slice.index_usize names i = .ok a :=
      slice_drop_index names i a rest hdrop
    have hfit' : i.val + 1 + rest.length = names.val.length := by
      have := congrArg List.length hdrop; simp only [List.length_cons, List.length_drop] at this; omega
    have htail : names.val.drop (i.val + 1) = rest := by
      have h := (drop_head_eq hlt hdrop).2; simpa using h
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := names.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hroom⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := add_one_ok i hroom
    obtain ⟨b0, hb0, hb0iff⟩ := same_name_exact a target ha htarget
    by_cases hs : SameSpelling a target
    · have hb0true : b0 = true := hb0iff.mpr hs
      refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [context.name_occurred_loop.body, hcond, hidx, hb0, hb0true]
      · constructor
        · intro _; exact ⟨a, List.mem_cons_self, hs⟩
        · intro _; rfl
    · have hb0false : b0 = false := by
        cases b0 with
        | false => rfl
        | true => exact absurd (hb0iff.mp rfl) hs
      obtain ⟨n, b, bound, run, spec⟩ :=
        ih j hfit' (by simpa [j] using htail) hrest
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simp [context.name_occurred_loop.body, hcond, hidx, hb0, hb0false, hnext]
      · constructor
        · intro hb
          rcases spec.mp hb with ⟨x, hx, hxs⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hxs⟩
        · intro h
          rcases h with ⟨x, hx, hxs⟩
          rcases List.mem_cons.mp hx with rfl | htailmem
          · exact absurd hxs hs
          · exact spec.mpr ⟨x, htailmem, hxs⟩

theorem name_occurred_exact (names : Slice name.Name) (target : name.Name)
    (htarget : NameSerializable target)
    (hser : ∀ x ∈ names.val, NameSerializable x) :
    ∃ b, context.name_occurred names target = .ok b ∧
      (b = true ↔ ∃ x ∈ names.val, SameSpelling x target) := by
  obtain ⟨n, b, bound, run, spec⟩ :=
    name_occurred_loop_aux names target htarget names.val (⟨0, by decide⟩)
      (by simp) (by simp) hser
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := names.bound; omega
  have exec : context.name_occurred_loop names target (⟨0, by decide⟩) = .ok b := by
    unfold context.name_occurred_loop loop
    exact run.iterate_eq steps
  exact ⟨b, by simpa [context.name_occurred] using exec, spec⟩

private def RecordErr (rest : List name.Name) (loc seen : Vec name.Name) : Prop :=
  ∃ a ∈ rest, (∃ x ∈ seen.val, SameSpelling x a) ∧
    ¬ ∃ y ∈ loc.val, SameSpelling y a

private theorem record_loop_aux (context1 : context.Context) :
    ∀ (rest : List name.Name) (seen loc : Vec name.Name) (r : Std.Usize),
      context1.requested_anchors.val.drop r.val = rest →
      (∀ x ∈ rest, NameSerializable x) →
      (∀ x ∈ loc.val, NameSerializable x) →
      (∀ x ∈ seen.val, NameSerializable x) →
      (∀ a, (∃ y ∈ loc.val, SameSpelling y a) →
        ∃ x ∈ seen.val, SameSpelling x a) →
      loc.val.length ≤ seen.val.length →
      seen.val.length + rest.length < UScalarTy.Usize.size →
      ∃ (n : Nat) (result : core.result.Result Unit context.ContextError)
        (v : Vec name.Name), n ≤ rest.length + 1 ∧
        Runs (fun state : Vec name.Name × Vec name.Name × Std.Usize =>
            context.record_requested_anchors_loop.body context1
              state.1 state.2.1 state.2.2)
          (seen, loc, r) n (.ok (result, v)) ∧
        (result = .Ok () ↔ ¬ RecordErr rest loc seen) ∧
        (result = .Err context.ContextError.MalformedWire ↔ RecordErr rest loc seen) ∧
        (result = .Ok () →
          v.val.length ≤ seen.val.length + rest.length ∧
          (∀ x, (∃ y ∈ v.val, SameSpelling y x) ↔
            (∃ y ∈ seen.val, SameSpelling y x) ∨
              ∃ a ∈ rest, SameSpelling a x) ∧
          (∀ y ∈ v.val, NameSerializable y)) := by
  intro rest
  induction rest with
  | nil =>
    intro seen loc r hdrop hser hlocalSer hseenSer hsub hlen hroom
    have hle : context1.requested_anchors.val.length ≤ r.val :=
      List.drop_eq_nil_iff.mp hdrop
    have hcond : ¬ r < alloc.vec.Vec.len context1.requested_anchors := by
      show ¬ r.val < context1.requested_anchors.val.length; omega
    refine ⟨1, .Ok (), seen, Nat.le_refl _, .done ?_, ?_, ?_, ?_⟩
    · simp [context.record_requested_anchors_loop.body, hcond]
    · constructor
      · intro _; intro herr; rcases herr with ⟨a, ha, _⟩; cases ha
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro herr; rcases herr with ⟨a, ha, _⟩; cases ha
    · intro _
      refine ⟨by simp, ?_, hseenSer⟩
      intro x
      simp
  | cons a tail ih =>
    intro seen loc r hdrop hser hlocalSer hseenSer hsub hlen hroom
    simp only [List.length_cons] at hroom
    have ha : NameSerializable a := hser a List.mem_cons_self
    have htailSer : ∀ x ∈ tail, NameSerializable x :=
      fun x hx => hser x (List.mem_cons_of_mem _ hx)
    have hlt : r.val < context1.requested_anchors.val.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hcond : r < alloc.vec.Vec.len context1.requested_anchors := hlt
    have hhead := drop_head_eq hlt hdrop
    have hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice name.Name)
        context1.requested_anchors r = .ok a := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, hhead.1⟩
    have hdropj : context1.requested_anchors.val.drop (r.val + 1) = tail := by
      have h := (drop_head_eq hlt hdrop).2; simpa using h
    have hroomj : r.val + 1 < UScalarTy.Usize.size := by
      have := context1.requested_anchors.bound; omega
    let j : Std.Usize := ⟨r.val + 1, hroomj⟩
    have hnext : r + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := add_one_ok r hroomj
    have hclone := nameClone a
    obtain ⟨bL, hbL, hbLiff⟩ := name_occurred_exact loc a ha hlocalSer
    obtain ⟨bS, hbS, hbSiff⟩ := name_occurred_exact seen a ha hseenSer
    by_cases hL : ∃ y ∈ loc.val, SameSpelling y a
    · have hbLtrue : bL = true := hbLiff.mpr hL
      obtain ⟨n, result, v, bound, run, hok, herr, hprop⟩ :=
        ih seen loc j (by simpa [j] using hdropj) htailSer hlocalSer hseenSer hsub hlen
          (by omega)
      have hErrEq : RecordErr (a :: tail) loc seen ↔ RecordErr tail loc seen := by
        constructor
        · rintro ⟨b, hb, hbm, hbn⟩
          rcases List.mem_cons.mp hb with rfl | hbt
          · exact (hbn hL).elim
          · exact ⟨b, hbt, hbm, hbn⟩
        · rintro ⟨b, hb, hbm, hbn⟩
          exact ⟨b, List.mem_cons_of_mem _ hb, hbm, hbn⟩
      have hHeadAbsorb : ∀ x, SameSpelling a x →
          (∃ y ∈ seen.val, SameSpelling y x) ∨
            ∃ a' ∈ tail, SameSpelling a' x := by
        intro x hxa
        rcases hL with ⟨y, hy, hya⟩
        have hyx := sameSpelling_trans hya hxa
        obtain ⟨z, hz, hzx⟩ := hsub x ⟨y, hy, hyx⟩
        exact Or.inl ⟨z, hz, hzx⟩
      refine ⟨n + 1, result, v, Nat.succ_le_succ bound, .cont ?_ run, ?_, ?_, ?_⟩
      · simp [context.record_requested_anchors_loop.body, hcond, hidx, hclone,
          hbL, hbLtrue, hnext, alloc.vec.Vec.deref_eq]
      · constructor
        · intro hres he; exact hok.mp hres (hErrEq.mp he)
        · intro hne; exact hok.mpr (fun het => hne (hErrEq.mpr het))
      · constructor
        · intro hres; exact hErrEq.mpr (herr.mp hres)
        · intro he; exact herr.mpr (hErrEq.mp he)
      · intro hres
        obtain ⟨hlen', hmem', hser'⟩ := hprop hres
        refine ⟨Nat.le_trans hlen' (by simp only [List.length_cons]; omega), ?_, hser'⟩
        intro x
        constructor
        · intro hx
          rcases (hmem' _).mp hx with hm | ⟨b, hb, hbx⟩
          · exact Or.inl hm
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hbx⟩
        · intro hx
          rcases hx with hm | ⟨b, hb, hbx⟩
          · exact (hmem' _).mpr (Or.inl hm)
          · rcases List.mem_cons.mp hb with rfl | hbt
            · rcases hHeadAbsorb x hbx with hs | ht
              · exact (hmem' _).mpr (Or.inl hs)
              · exact (hmem' _).mpr (Or.inr ht)
            · exact (hmem' _).mpr (Or.inr ⟨b, hbt, hbx⟩)
    · have hbLfalse : bL = false := by
        cases bL with
        | false => rfl
        | true => exact absurd (hbLiff.mp rfl) hL
      by_cases hS : ∃ x ∈ seen.val, SameSpelling x a
      · have hbStrue : bS = true := hbSiff.mpr hS
        have hErr : RecordErr (a :: tail) loc seen :=
          ⟨a, List.mem_cons_self, hS, hL⟩
        refine ⟨1, .Err context.ContextError.MalformedWire, seen,
          Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_, ?_, ?_⟩
        · simp [context.record_requested_anchors_loop.body, hcond, hidx, hclone,
            hbL, hbLfalse, hbS, hbStrue, alloc.vec.Vec.deref_eq]
        · constructor
          · intro h; cases h
          · intro h; exact (h hErr).elim
        · constructor
          · intro _; exact hErr
          · intro _; rfl
        · intro h; cases h
      · have hbSfalse : bS = false := by
          cases bS with
          | false => rfl
          | true => exact absurd (hbSiff.mp rfl) hS
        have hroomPush : seen.val.length + 1 < UScalarTy.Usize.size := by omega
        have hlocalRoom : loc.val.length + 1 < UScalarTy.Usize.size := by omega
        let local1 : Vec name.Name := ⟨loc.val ++ [a], by
          simp only [List.length_append, List.length_singleton]; exact hlocalRoom⟩
        let seen1 : Vec name.Name := ⟨seen.val ++ [a], by
          simp only [List.length_append, List.length_singleton]; exact hroomPush⟩
        have hpushL : alloc.vec.Vec.push loc a = Result.ok local1 :=
          alloc.vec.Vec.push_of_lt loc a hlocalRoom
        have hpushS : alloc.vec.Vec.push seen a = Result.ok seen1 :=
          alloc.vec.Vec.push_of_lt seen a hroomPush
        have hlocalSer1 : ∀ x ∈ local1.val, NameSerializable x := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h1
          · exact hlocalSer x h1
          · rw [List.mem_singleton] at h1; subst x; exact ha
        have hseenSer1 : ∀ x ∈ seen1.val, NameSerializable x := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h1
          · exact hseenSer x h1
          · rw [List.mem_singleton] at h1; subst x; exact ha
        have hsub1 : ∀ b, (∃ y ∈ local1.val, SameSpelling y b) →
            ∃ x ∈ seen1.val, SameSpelling x b := by
          intro b hb
          rcases hb with ⟨y, hy, hyb⟩
          rcases List.mem_append.mp hy with h1 | h1
          · obtain ⟨x, hx, hxb⟩ := hsub b ⟨y, h1, hyb⟩
            exact ⟨x, List.mem_append_left [a] hx, hxb⟩
          · rw [List.mem_singleton] at h1; subst y
            exact ⟨a, List.mem_append_right seen.val (List.mem_singleton_self a), hyb⟩
        have hlen1 : local1.val.length ≤ seen1.val.length := by
          simp only [local1, seen1, List.length_append, List.length_singleton]; omega
        have hErrEq : RecordErr (a :: tail) loc seen ↔ RecordErr tail local1 seen1 := by
          constructor
          · rintro ⟨b, hb, hbm, hbn⟩
            rcases List.mem_cons.mp hb with rfl | hbt
            · exact (hS hbm).elim
            · have hbmSeen1 : ∃ x ∈ seen1.val, SameSpelling x b := by
                rcases hbm with ⟨x, hx, hxb⟩
                exact ⟨x, List.mem_append_left [a] hx, hxb⟩
              have hbn1 : ¬ ∃ y ∈ local1.val, SameSpelling y b := by
                rintro ⟨y, hy, hyb⟩
                rcases List.mem_append.mp hy with h1 | h1
                · exact hbn ⟨y, h1, hyb⟩
                · rw [List.mem_singleton] at h1; subst y
                  rcases hbm with ⟨x, hx, hxb⟩
                  exact hS ⟨x, hx, sameSpelling_trans hxb (sameSpelling_symm hyb)⟩
              exact ⟨b, hbt, hbmSeen1, hbn1⟩
          · rintro ⟨b, hb, hbm1, hbn1⟩
            have hbm : ∃ x ∈ seen.val, SameSpelling x b := by
              rcases hbm1 with ⟨x, hx, hxb⟩
              rcases List.mem_append.mp hx with h1 | h1
              · exact ⟨x, h1, hxb⟩
              · rw [List.mem_singleton] at h1; subst x
                exact (hbn1 ⟨a, List.mem_append_right loc.val
                  (List.mem_singleton_self a), hxb⟩).elim
            have hbn : ¬ ∃ y ∈ loc.val, SameSpelling y b := by
              rintro ⟨y, hy, hyb⟩
              exact hbn1 ⟨y, List.mem_append_left [a] hy, hyb⟩
            exact ⟨b, List.mem_cons_of_mem _ hb, hbm, hbn⟩
        have hseen1Mem : ∀ x, (∃ y ∈ seen1.val, SameSpelling y x) ↔
            (∃ y ∈ seen.val, SameSpelling y x) ∨ SameSpelling a x := by
          intro x
          constructor
          · rintro ⟨y, hy, hyx⟩
            rcases List.mem_append.mp hy with h1 | h1
            · exact Or.inl ⟨y, h1, hyx⟩
            · rw [List.mem_singleton] at h1; subst y; exact Or.inr hyx
          · rintro (⟨y, hy, hyx⟩ | hax)
            · exact ⟨y, List.mem_append_left [a] hy, hyx⟩
            · exact ⟨a, List.mem_append_right seen.val (List.mem_singleton_self a), hax⟩
        obtain ⟨n, result, v, bound, run, hok, herr, hprop⟩ :=
          ih seen1 local1 j (by simpa [j] using hdropj) htailSer hlocalSer1
            hseenSer1 hsub1 hlen1
            (by
              simp only [seen1, List.length_append, List.length_singleton]
              omega)
        refine ⟨n + 1, result, v, Nat.succ_le_succ bound, .cont ?_ run, ?_, ?_, ?_⟩
        · simp [context.record_requested_anchors_loop.body, hcond, hidx, hclone,
            hbL, hbLfalse, hbS, hbSfalse, hpushL, hpushS, hnext,
            alloc.vec.Vec.deref_eq]
        · constructor
          · intro hres he; exact hok.mp hres (hErrEq.mp he)
          · intro hne; exact hok.mpr (fun het => hne (hErrEq.mpr het))
        · constructor
          · intro hres; exact hErrEq.mpr (herr.mp hres)
          · intro he; exact herr.mpr (hErrEq.mp he)
        · intro hres
          obtain ⟨hlen', hmem', hser'⟩ := hprop hres
          refine ⟨?_, ?_, hser'⟩
          · have hlenSeen1 : seen1.val.length = seen.val.length + 1 := by
              simp only [seen1, List.length_append, List.length_singleton]
            have hconsLen : (a :: tail).length = tail.length + 1 := by simp
            omega
          · intro x
            constructor
            · intro hx
              rcases (hmem' _).mp hx with hm1 | ht
              · rcases (hseen1Mem x).mp hm1 with hm | hax
                · exact Or.inl hm
                · exact Or.inr ⟨a, List.mem_cons_self, hax⟩
              · rcases ht with ⟨b, hb, hbx⟩
                exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hbx⟩
            · intro hx
              apply (hmem' _).mpr
              rcases hx with hm | ⟨b, hb, hbx⟩
              · exact Or.inl ((hseen1Mem x).mpr (Or.inl hm))
              · rcases List.mem_cons.mp hb with rfl | hbt
                · exact Or.inl ((hseen1Mem x).mpr (Or.inr hbx))
                · exact Or.inr ⟨b, hbt, hbx⟩

theorem record_requested_anchors_exact (context1 : context.Context)
    (seen : Vec name.Name)
    (hseen : ∀ x ∈ seen.val, NameSerializable x)
    (hreq : ∀ r ∈ context1.requested_anchors.val, NameSerializable r)
    (hroom : seen.val.length + context1.requested_anchors.val.length <
      UScalarTy.Usize.size) :
    ((∃ v, context.record_requested_anchors context1 seen =
        .ok (.Err context.ContextError.MalformedWire, v)) ↔
      ∃ a ∈ context1.requested_anchors.val,
        ∃ x ∈ seen.val, SameSpelling x a) ∧
    ((¬ ∃ a ∈ context1.requested_anchors.val,
        ∃ x ∈ seen.val, SameSpelling x a) →
      ∃ v, context.record_requested_anchors context1 seen = .ok (.Ok (), v) ∧
        v.val.length ≤ seen.val.length + context1.requested_anchors.val.length ∧
        (∀ x, (∃ y ∈ v.val, SameSpelling y x) ↔
          (∃ y ∈ seen.val, SameSpelling y x) ∨
            ∃ a ∈ context1.requested_anchors.val, SameSpelling a x) ∧
        (∀ y ∈ v.val, NameSerializable y)) := by
  let loc0 : Vec name.Name := alloc.vec.Vec.new name.Name
  have hlocSer : ∀ x ∈ loc0.val, NameSerializable x := by simp [loc0]
  have hsub0 : ∀ a, (∃ y ∈ loc0.val, SameSpelling y a) →
      ∃ x ∈ seen.val, SameSpelling x a := by
    intro a h; rcases h with ⟨y, hy, _⟩; simp [loc0] at hy
  have hlen0 : loc0.val.length ≤ seen.val.length := by simp [loc0]
  obtain ⟨n, result, v, bound, run, hok, herr, hprop⟩ :=
    record_loop_aux context1 context1.requested_anchors.val seen loc0
      (⟨0, by decide⟩) (by simp) hreq hlocSer hseen hsub0 hlen0
      (by simpa [loc0] using hroom)
  have steps : n ≤ LoopBound.steps
      ((seen, loc0, (⟨0, by decide⟩ : Std.Usize))) := by
    show n ≤ UScalarTy.Usize.size - 0
    have hb : n ≤ context1.requested_anchors.val.length + 1 := bound
    have := context1.requested_anchors.bound
    omega
  have exec : context.record_requested_anchors_loop context1 seen loc0
      (⟨0, by decide⟩) = .ok (result, v) := by
    unfold context.record_requested_anchors_loop loop
    exact run.iterate_eq steps
  have whole : context.record_requested_anchors context1 seen = .ok (result, v) := by
    simpa [context.record_requested_anchors, loc0] using exec
  have hErr0 : RecordErr context1.requested_anchors.val loc0 seen ↔
      ∃ a ∈ context1.requested_anchors.val, ∃ x ∈ seen.val, SameSpelling x a := by
    constructor
    · rintro ⟨a, ha, hm, _⟩; exact ⟨a, ha, hm⟩
    · rintro ⟨a, ha, hm⟩
      refine ⟨a, ha, hm, ?_⟩
      rintro ⟨y, hy, _⟩; simp [loc0] at hy
  constructor
  · constructor
    · rintro ⟨v', hv'⟩
      have hpair := Result.ok.inj (hv'.symm.trans whole)
      have hres : result = .Err context.ContextError.MalformedWire := by
        have := congrArg Prod.fst hpair
        simpa using this.symm
      exact hErr0.mp (herr.mp hres)
    · intro hE
      have hres : result = .Err context.ContextError.MalformedWire :=
        herr.mpr (hErr0.mpr hE)
      exact ⟨v, by rw [whole, hres]⟩
  · intro hno
    have hnoErr : ¬ RecordErr context1.requested_anchors.val loc0 seen :=
      fun h => hno (hErr0.mp h)
    have hres : result = .Ok () := hok.mpr hnoErr
    obtain ⟨hlen', hmem', hser'⟩ := hprop hres
    refine ⟨v, by rw [whole, hres], hlen', ?_, hser'⟩
    intro x
    constructor
    · intro hx
      rcases (hmem' x).mp hx with hm | ht
      · exact Or.inl hm
      · rcases ht with ⟨a, ha, hax⟩
        exact Or.inr ⟨a, ha, hax⟩
    · intro hx
      apply (hmem' x).mpr
      rcases hx with hm | ht
      · exact Or.inl hm
      · exact Or.inr ht

def ContextSerializable (c : context.Context) : Prop :=
  NameSerializable c.anchor ∧
    ∀ r ∈ c.requested_anchors.val, NameSerializable r

def reqSum (cs : List context.Context) : Nat :=
  (cs.map (fun c => c.requested_anchors.val.length)).sum

def ResponsesAccepted (contexts : Slice context.Context) : Prop :=
  (∀ c ∈ contexts.val, ContextSerializable c) ∧
  contexts.val.Pairwise (fun a b => ¬ SameSpelling a.anchor b.anchor) ∧
  contexts.val.Pairwise (fun a b =>
    ∀ r ∈ a.requested_anchors.val, ∀ s ∈ b.requested_anchors.val,
      ¬ SameSpelling r s)

structure ContextsOk (rest : List context.Context) (seenA seenR : Vec name.Name) : Prop where
  serializable : ∀ c ∈ rest, ContextSerializable c
  anchors : rest.Pairwise (fun a b => ¬ SameSpelling a.anchor b.anchor)
  requested : rest.Pairwise (fun a b =>
    ∀ r ∈ a.requested_anchors.val, ∀ s ∈ b.requested_anchors.val,
      ¬ SameSpelling r s)
  crossA : ∀ c ∈ rest, ∀ x ∈ seenA.val, ¬ SameSpelling x c.anchor
  crossR : ∀ c ∈ rest, ∀ r ∈ c.requested_anchors.val,
    ∀ x ∈ seenR.val, ¬ SameSpelling x r

private theorem contextsOk_shift (c : context.Context) (tail : List context.Context)
    (seenA seenR seenA1 vR : Vec name.Name)
    (hserC : ContextSerializable c)
    (hseenA1 : seenA1.val = seenA.val ++ [c.anchor])
    (hnoA : ∀ x ∈ seenA.val, ¬ SameSpelling x c.anchor)
    (hnoRec : ∀ r ∈ c.requested_anchors.val,
      ∀ x ∈ seenR.val, ¬ SameSpelling x r)
    (hmemR : ∀ x, (∃ y ∈ vR.val, SameSpelling y x) ↔
      (∃ y ∈ seenR.val, SameSpelling y x) ∨
        ∃ a ∈ c.requested_anchors.val, SameSpelling a x) :
    ContextsOk (c :: tail) seenA seenR ↔ ContextsOk tail seenA1 vR := by
  constructor
  · intro h
    refine { serializable := ?_, anchors := ?_, requested := ?_, crossA := ?_, crossR := ?_ }
    · intro d hd
      exact h.serializable d (List.mem_cons_of_mem _ hd)
    · exact (List.pairwise_cons.mp h.anchors).2
    · exact (List.pairwise_cons.mp h.requested).2
    · intro d hd x hx
      rw [hseenA1] at hx
      rcases List.mem_append.mp hx with hx1 | hx1
      · exact h.crossA d (List.mem_cons_of_mem _ hd) x hx1
      · rw [List.mem_singleton] at hx1
        subst x
        exact (List.pairwise_cons.mp h.anchors).1 d hd
    · intro d hd r hr x hx hs
      rcases (hmemR r).mp ⟨x, hx, hs⟩ with hseen | hc
      · rcases hseen with ⟨y, hy, hyr⟩
        exact h.crossR d (List.mem_cons_of_mem _ hd) r hr y hy hyr
      · rcases hc with ⟨a, ha, har⟩
        exact (List.pairwise_cons.mp h.requested).1 d hd a ha r hr har
  · intro h
    refine { serializable := ?_, anchors := ?_, requested := ?_, crossA := ?_, crossR := ?_ }
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hserC
      · exact h.serializable d hd'
    · apply List.pairwise_cons.mpr
      refine ⟨?_, h.anchors⟩
      intro d hd
      have hmem : c.anchor ∈ seenA1.val := by
        rw [hseenA1]
        exact List.mem_append_right seenA.val (List.mem_singleton_self c.anchor)
      exact h.crossA d hd c.anchor hmem
    · apply List.pairwise_cons.mpr
      refine ⟨?_, h.requested⟩
      intro d hd r hr s hs hsr
      have hmem : ∃ y ∈ vR.val, SameSpelling y s :=
        (hmemR s).mpr (Or.inr ⟨r, hr, hsr⟩)
      rcases hmem with ⟨y, hy, hys⟩
      exact h.crossR d hd s hs y hy hys
    · intro d hd x hx
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hnoA x hx
      · have hmem : x ∈ seenA1.val := by
          rw [hseenA1]
          exact List.mem_append_left [c.anchor] hx
        exact h.crossA d hd' x hmem
    · intro d hd r hr x hx hxr
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hnoRec r hr x hx hxr
      · have hmem : ∃ y ∈ vR.val, SameSpelling y r :=
          (hmemR r).mpr (Or.inl ⟨x, hx, hxr⟩)
        rcases hmem with ⟨y, hy, hyr⟩
        exact h.crossR d hd' r hr y hy hyr

private theorem validate_response_contexts_aux (contexts : Slice context.Context) :
    ∀ (rest : List context.Context) (seenA seenR : Vec name.Name) (i : Std.Usize),
      contexts.val.drop i.val = rest →
      seenA.val.length + rest.length < UScalarTy.Usize.size →
      seenR.val.length + reqSum rest < UScalarTy.Usize.size →
      (∀ x ∈ seenA.val, NameSerializable x) →
      (∀ x ∈ seenR.val, NameSerializable x) →
      (∀ c ∈ rest, ContextSerializable c) →
      ∃ (n : Nat) (answer : core.result.Result Unit context.ContextError),
        n ≤ rest.length + 1 ∧
        Runs (fun state : Vec name.Name × Vec name.Name × Std.Usize =>
            context.validate_response_contexts_loop.body contexts
              state.1 state.2.1 state.2.2)
          (seenA, seenR, i) n (.ok answer) ∧
        (answer = .Ok () ↔ ContextsOk rest seenA seenR) ∧
        (answer = .Err context.ContextError.MalformedWire ↔
          ¬ ContextsOk rest seenA seenR) := by
  intro rest
  induction rest with
  | nil =>
    intro seenA seenR i hdrop hroomA hroomR hserA hserR hserRest
    have hle : contexts.val.length ≤ i.val := List.drop_eq_nil_iff.mp hdrop
    have hcond : ¬ i < Slice.len contexts := by
      show ¬ i.val < contexts.val.length; omega
    have hEmptyOk : ContextsOk [] seenA seenR :=
      { serializable := by simp, anchors := by simp, requested := by simp, crossA := by simp, crossR := by simp }
    refine ⟨1, .Ok (), Nat.le_refl _, .done ?_, ?_, ?_⟩
    · simp [context.validate_response_contexts_loop.body, hcond]
    · constructor
      · intro _; exact hEmptyOk
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro hnot; exact (hnot hEmptyOk).elim
  | cons c tail ih =>
    intro seenA seenR i hdrop hroomA hroomR hserA hserR hserRest
    simp only [List.length_cons] at hroomA
    have hreqSumCons : reqSum (c :: tail) =
        c.requested_anchors.val.length + reqSum tail := by
      simp [reqSum]
    rw [hreqSumCons] at hroomR
    have hcSer : ContextSerializable c := hserRest c List.mem_cons_self
    obtain ⟨hcAnchorSer, hcReqSer⟩ := hcSer
    have htailSer : ∀ d ∈ tail, ContextSerializable d :=
      fun d hd => hserRest d (List.mem_cons_of_mem _ hd)
    have hlt : i.val < contexts.val.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hcond : i < Slice.len contexts := hlt
    have hhead := drop_head_eq hlt hdrop
    have hidx : Slice.index_usize contexts i = .ok c := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, hhead.1⟩
    have hdropj : contexts.val.drop (i.val + 1) = tail := by
      have h := hhead.2; simpa using h
    have hroomj : i.val + 1 < UScalarTy.Usize.size := by
      have := contexts.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hroomj⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := add_one_ok i hroomj
    have hclone := nameClone c.anchor
    obtain ⟨bA, hbA, hbAiff⟩ :=
      name_occurred_exact seenA c.anchor hcAnchorSer hserA
    by_cases hDup : ∃ x ∈ seenA.val, SameSpelling x c.anchor
    · have hbAtrue : bA = true := hbAiff.mpr hDup
      have hstep : context.validate_response_contexts_loop.body contexts seenA seenR i =
          .ok (.done (.Err context.ContextError.MalformedWire)) := by
        simp [context.validate_response_contexts_loop.body, hcond, hidx, hclone,
          hbA, hbAtrue, alloc.vec.Vec.deref_eq]
      have hNot : ¬ ContextsOk (c :: tail) seenA seenR := by
        intro h
        rcases hDup with ⟨x, hx, hxs⟩
        exact h.crossA c List.mem_cons_self x hx hxs
      refine ⟨1, .Err context.ContextError.MalformedWire,
        Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro hc; exact (hNot hc).elim
      · constructor
        · intro _; exact hNot
        · intro _; rfl
    · have hNoA : ∀ x ∈ seenA.val, ¬ SameSpelling x c.anchor :=
        fun x hx hs => hDup ⟨x, hx, hs⟩
      have hbAfalse : bA = false := by
        cases bA with
        | false => rfl
        | true => exact absurd (hbAiff.mp rfl) hDup
      have hroomAPush : seenA.val.length + 1 < UScalarTy.Usize.size := by omega
      let seenA1 : Vec name.Name := ⟨seenA.val ++ [c.anchor], by
        simp only [List.length_append, List.length_singleton]; exact hroomAPush⟩
      have hpushA : alloc.vec.Vec.push seenA c.anchor = Result.ok seenA1 :=
        alloc.vec.Vec.push_of_lt seenA c.anchor hroomAPush
      have hserA1 : ∀ x ∈ seenA1.val, NameSerializable x := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h1
        · exact hserA x h1
        · rw [List.mem_singleton] at h1; subst x; exact hcAnchorSer
      have hroomRec : seenR.val.length + c.requested_anchors.val.length <
          UScalarTy.Usize.size := by omega
      obtain ⟨hRecErrIff, hRecOk⟩ :=
        record_requested_anchors_exact c seenR hserR hcReqSer hroomRec
      by_cases hRecErr : ∃ r ∈ c.requested_anchors.val,
          ∃ x ∈ seenR.val, SameSpelling x r
      · obtain ⟨vR, hvR⟩ := hRecErrIff.mpr hRecErr
        have hstep : context.validate_response_contexts_loop.body contexts seenA seenR i =
            .ok (.done (.Err context.ContextError.MalformedWire)) := by
          simp [context.validate_response_contexts_loop.body, hcond, hidx, hclone,
            hbA, hbAfalse, hpushA, hvR, alloc.vec.Vec.deref_eq,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame]
        have hNot : ¬ ContextsOk (c :: tail) seenA seenR := by
          intro h
          rcases hRecErr with ⟨r, hr, x, hx, hxr⟩
          exact h.crossR c List.mem_cons_self r hr x hx hxr
        refine ⟨1, .Err context.ContextError.MalformedWire,
          Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_, ?_⟩
        · constructor
          · intro h; cases h
          · intro hc; exact (hNot hc).elim
        · constructor
          · intro _; exact hNot
          · intro _; rfl
      · have hNoRec : ∀ r ∈ c.requested_anchors.val,
            ∀ x ∈ seenR.val, ¬ SameSpelling x r := by
          intro r hr x hx hs; exact hRecErr ⟨r, hr, x, hx, hs⟩
        obtain ⟨vR, hvROk, hlenR, hmemR, hserV⟩ := hRecOk hRecErr
        have hstep : context.validate_response_contexts_loop.body contexts seenA seenR i =
            .ok (.cont (seenA1, vR, j)) := by
          simp [context.validate_response_contexts_loop.body, hcond, hidx, hclone,
            hbA, hbAfalse, hpushA, hvROk, hnext, alloc.vec.Vec.deref_eq,
            core.result.Result.Insts.CoreOpsTry.branch]
        have hroomA1 : seenA1.val.length + tail.length < UScalarTy.Usize.size := by
          have : seenA1.val.length = seenA.val.length + 1 := by
            simp [seenA1]
          omega
        have hroomR1 : vR.val.length + reqSum tail < UScalarTy.Usize.size := by omega
        obtain ⟨n, answer, bound, run, hok, herr⟩ :=
          ih seenA1 vR j (by simpa [j] using hdropj) hroomA1 hroomR1
            hserA1 hserV htailSer
        have hshift : ContextsOk (c :: tail) seenA seenR ↔
            ContextsOk tail seenA1 vR :=
          contextsOk_shift c tail seenA seenR seenA1 vR
            ⟨hcAnchorSer, hcReqSer⟩ rfl hNoA hNoRec hmemR
        refine ⟨n + 1, answer, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_⟩
        · exact hok.trans hshift.symm
        · exact herr.trans (not_congr hshift).symm

private theorem contextsOk_empty_iff (contexts : Slice context.Context) :
    ContextsOk contexts.val (alloc.vec.Vec.new name.Name)
      (alloc.vec.Vec.new name.Name) ↔ ResponsesAccepted contexts := by
  constructor
  · intro h
    exact ⟨h.serializable, h.anchors, h.requested⟩
  · rintro ⟨hser, hpa, hpr⟩
    exact { serializable := hser, anchors := hpa, requested := hpr, crossA := by simp, crossR := by simp }

theorem validate_response_contexts_exact (contexts : Slice context.Context)
    (hser : ∀ c ∈ contexts.val, ContextSerializable c)
    (hroom : reqSum contexts.val < UScalarTy.Usize.size) :
    (context.validate_response_contexts contexts = .ok (.Ok ()) ↔
      ResponsesAccepted contexts) ∧
    (context.validate_response_contexts contexts =
        .ok (.Err context.ContextError.MalformedWire) ↔
      ¬ ResponsesAccepted contexts) ∧
    (context.validate_response_contexts contexts = .ok (.Ok ()) ∨
      context.validate_response_contexts contexts =
        .ok (.Err context.ContextError.MalformedWire)) := by
  let empty : Vec name.Name := alloc.vec.Vec.new name.Name
  have hserE : ∀ x ∈ empty.val, NameSerializable x := by simp [empty]
  obtain ⟨n, answer, bound, run, hok, herr⟩ :=
    validate_response_contexts_aux contexts contexts.val empty empty
      (⟨0, by decide⟩) (by simp) (by simpa [empty] using contexts.bound)
      (by simpa [empty] using hroom) hserE hserE hser
  have steps : n ≤ LoopBound.steps
      ((empty, empty, (⟨0, by decide⟩ : Std.Usize))) := by
    show n ≤ UScalarTy.Usize.size - 0
    have hb : n ≤ contexts.val.length + 1 := bound
    have := contexts.bound
    omega
  have exec : context.validate_response_contexts_loop contexts empty empty
      (⟨0, by decide⟩) = .ok answer := by
    unfold context.validate_response_contexts_loop loop
    exact run.iterate_eq steps
  have whole : context.validate_response_contexts contexts = .ok answer := by
    simpa [context.validate_response_contexts, empty] using exec
  have hbridge := contextsOk_empty_iff contexts
  constructor
  · constructor
    · intro h
      have ha : answer = .Ok () := Result.ok.inj (whole.symm.trans h)
      exact hbridge.mp (hok.mp ha)
    · intro hacc
      have ha : answer = .Ok () := hok.mpr (hbridge.mpr hacc)
      rw [whole, ha]
  constructor
  · constructor
    · intro h
      have ha : answer = .Err context.ContextError.MalformedWire :=
        Result.ok.inj (whole.symm.trans h)
      intro hacc
      exact (herr.mp ha) (hbridge.mpr hacc)
    · intro hnot
      have ha : answer = .Err context.ContextError.MalformedWire :=
        herr.mpr (fun hc => hnot (hbridge.mp hc))
      rw [whole, ha]
  · by_cases hacc : ResponsesAccepted contexts
    · left
      have ha : answer = .Ok () := hok.mpr (hbridge.mpr hacc)
      rw [whole, ha]
    · right
      have ha : answer = .Err context.ContextError.MalformedWire :=
        herr.mpr (fun hc => hacc (hbridge.mp hc))
      rw [whole, ha]


-- ------------------------------------------------------------------
-- Exact key-set validation

private theorem utf16_scalar_pos {unit : List Std.U8} (h : Utf8ScalarBytes unit) :
    0 < unit.length := by
  cases h <;> simp

private theorem utf16_bytes_scalar_step (bytes : Slice Std.U8) (units : Vec Std.U16)
    (i : Std.Usize) (unit rest : List Std.U8)
    (hunit : Utf8ScalarBytes unit)
    (hdrop : bytes.val.drop i.val = unit ++ rest)
    (hroom : units.val.length + (unit ++ rest).length < UScalarTy.Usize.size)
    (hi_bound : i.val + unit.length < UScalarTy.Usize.size) :
    ∃ units' next, context.utf16_bytes units bytes i = .ok (units', next) ∧
      next.val = i.val + unit.length ∧
      units'.val.length + rest.length < UScalarTy.Usize.size := by
  have hpos := utf16_scalar_pos hunit
  cases hunit with
  | ascii ha =>
    rename_i a
    have hdrop' : bytes.val.drop i.val = a :: rest := by simpa using hdrop
    obtain ⟨u', nx, heq, hnx, _, hinv⟩ :=
      utf16_ascii_step bytes units i a rest ha hdrop' (by simpa using hroom)
        (by simpa using hi_bound)
    exact ⟨u', nx, heq, by simpa using hnx, hinv⟩
  | two ha hb =>
    rename_i a b
    have hdrop' : bytes.val.drop i.val = a :: b :: rest := by simpa using hdrop
    obtain ⟨u', nx, heq, hnx, _, hinv⟩ :=
      utf16_two_step bytes units i a b rest ha hb hdrop' (by simpa using hroom)
        (by simpa using hi_bound)
    exact ⟨u', nx, heq, by simpa using hnx, hinv⟩
  | three ha hb hnot hsur hc =>
    rename_i a b c
    have hdrop' : bytes.val.drop i.val = a :: b :: c :: rest := by simpa using hdrop
    obtain ⟨u', nx, heq, hnx, _, hinv⟩ :=
      utf16_three_step bytes units i a b c rest ha hb hc hdrop'
        (by simpa using hroom) (by simpa using hi_bound)
    exact ⟨u', nx, heq, by simpa using hnx, hinv⟩
  | four ha hb hnot hrange hc hd =>
    rename_i a b c d
    have hdrop' : bytes.val.drop i.val = a :: b :: c :: d :: rest := by
      simpa using hdrop
    obtain ⟨u', nx, heq, hnx, _, hinv⟩ :=
      utf16_four_step bytes units i a b c d rest ha hb hc hd hnot hdrop'
        (by simpa using hroom) (by simpa using hi_bound)
    exact ⟨u', nx, heq, by simpa using hnx, hinv⟩

private theorem utf16_loop0_cont (bytes : Slice Std.U8) (units : Vec Std.U16)
    (i : Std.Usize) (units' : Vec Std.U16) (next : Std.Usize)
    (hbytes : context.utf16_bytes units bytes i = .ok (units', next))
    (hi : i.val < bytes.val.length) :
    context.utf16_compare_loop0.body bytes units i = .ok (.cont (units', next)) := by
  have hcond : i < Slice.len bytes := hi
  simp [context.utf16_compare_loop0.body, hcond, hbytes]

private theorem utf16_loop0_done (bytes : Slice Std.U8) (units : Vec Std.U16)
    (i : Std.Usize) (hdrop : bytes.val.drop i.val = []) :
    context.utf16_compare_loop0.body bytes units i = .ok (.done units) := by
  have hle : bytes.val.length ≤ i.val := List.drop_eq_nil_iff.mp hdrop
  have hnot : ¬ i < Slice.len bytes := by
    show ¬ i.val < bytes.val.length; omega
  simp [context.utf16_compare_loop0.body, hnot]

private theorem utf16_loop1_cont (bytes : Slice Std.U8) (units : Vec Std.U16)
    (i : Std.Usize) (units' : Vec Std.U16) (next : Std.Usize)
    (hbytes : context.utf16_bytes units bytes i = .ok (units', next))
    (hi : i.val < bytes.val.length) :
    context.utf16_compare_loop1.body bytes units i = .ok (.cont (units', next)) := by
  have hcond : i < Slice.len bytes := hi
  simp [context.utf16_compare_loop1.body, hcond, hbytes]

private theorem utf16_loop1_done (bytes : Slice Std.U8) (units : Vec Std.U16)
    (i : Std.Usize) (hdrop : bytes.val.drop i.val = []) :
    context.utf16_compare_loop1.body bytes units i = .ok (.done units) := by
  have hle : bytes.val.length ≤ i.val := List.drop_eq_nil_iff.mp hdrop
  have hnot : ¬ i < Slice.len bytes := by
    show ¬ i.val < bytes.val.length; omega
  simp [context.utf16_compare_loop1.body, hnot]

private theorem utf16_decode_runs (bytes : Slice Std.U8)
    (body : Vec Std.U16 × Std.Usize →
      Result (ControlFlow (Vec Std.U16 × Std.Usize) (Vec Std.U16)))
    (hcont : ∀ units i units' next,
      context.utf16_bytes units bytes i = .ok (units', next) →
      i.val < bytes.val.length → body (units, i) = .ok (.cont (units', next)))
    (hdone : ∀ units i, bytes.val.drop i.val = [] → body (units, i) = .ok (.done units)) :
    ∀ (rest : List Std.U8) (_hvalid : Utf8Valid rest)
      (units : Vec Std.U16) (i : Std.Usize),
      bytes.val.drop i.val = rest →
      units.val.length + rest.length < UScalarTy.Usize.size →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs body (units, i) n (.ok out) ∧
        out.val.length < UScalarTy.Usize.size := by
  intro rest hvalid
  induction hvalid with
  | nil =>
    intro units i hdrop hroom
    refine ⟨1, units, Nat.le_refl _, .done (hdone units i hdrop), by simpa using hroom⟩
  | cons hu ht ih =>
    rename_i unit rest0
    intro units i hdrop hroom
    have hpos := utf16_scalar_pos hu
    have hdrop_len := congrArg List.length hdrop
    rw [List.length_drop, List.length_append] at hdrop_len
    have hbi := bytes.bound
    have hilt : i.val < bytes.val.length := by omega
    have hi_bound : i.val + unit.length < UScalarTy.Usize.size := by omega
    obtain ⟨units', next, hbytes, hnext, hinv⟩ :=
      utf16_bytes_scalar_step bytes units i unit rest0 hu hdrop
        (by simpa using hroom) hi_bound
    have hstep := hcont units i units' next hbytes hilt
    have hdropNext : bytes.val.drop next.val = rest0 := by
      rw [hnext]
      have hdd : (bytes.val.drop i.val).drop unit.length = rest0 := by
        rw [hdrop]; exact List.drop_left
      rw [List.drop_drop] at hdd
      exact hdd
    obtain ⟨n, out, bound, run, hout⟩ :=
      ih units' next hdropNext hinv
    refine ⟨n + 1, out, ?_, .cont hstep run, hout⟩
    simp only [List.length_append]
    omega

private theorem utf16_compare_loop0_total (bytes : Slice Std.U8)
    (hvalid : Utf8Valid bytes.val) :
    ∃ out, context.utf16_compare_loop0 bytes (Vec.new Std.U16)
        (⟨0, by decide⟩) = .ok out := by
  obtain ⟨n, out, bound, run, _⟩ := utf16_decode_runs bytes
    (fun state => context.utf16_compare_loop0.body bytes state.1 state.2)
    (fun units i units' next hb hi =>
      utf16_loop0_cont bytes units i units' next hb hi)
    (fun units i hd => utf16_loop0_done bytes units i hd)
    bytes.val hvalid (Vec.new Std.U16) (⟨0, by decide⟩) (by simp)
    (by simpa using bytes.bound)
  have steps : n ≤ LoopBound.steps
      ((Vec.new Std.U16 : Vec Std.U16), (⟨0, by decide⟩ : Std.Usize)) := by
    show n ≤ UScalarTy.Usize.size - 0
    have hb : n ≤ bytes.val.length + 1 := bound
    have := bytes.bound; omega
  refine ⟨out, ?_⟩
  unfold context.utf16_compare_loop0 loop
  exact run.iterate_eq steps

private theorem utf16_compare_loop1_total (bytes : Slice Std.U8)
    (hvalid : Utf8Valid bytes.val) :
    ∃ out, context.utf16_compare_loop1 bytes (Vec.new Std.U16)
        (⟨0, by decide⟩) = .ok out := by
  obtain ⟨n, out, bound, run, _⟩ := utf16_decode_runs bytes
    (fun state => context.utf16_compare_loop1.body bytes state.1 state.2)
    (fun units i units' next hb hi =>
      utf16_loop1_cont bytes units i units' next hb hi)
    (fun units i hd => utf16_loop1_done bytes units i hd)
    bytes.val hvalid (Vec.new Std.U16) (⟨0, by decide⟩) (by simp)
    (by simpa using bytes.bound)
  have steps : n ≤ LoopBound.steps
      ((Vec.new Std.U16 : Vec Std.U16), (⟨0, by decide⟩ : Std.Usize)) := by
    show n ≤ UScalarTy.Usize.size - 0
    have hb : n ≤ bytes.val.length + 1 := bound
    have := bytes.bound; omega
  refine ⟨out, ?_⟩
  unfold context.utf16_compare_loop1 loop
  exact run.iterate_eq steps

private theorem compare_loop2_runs (a b : Vec Std.U16) (limit : Std.Usize) :
    ∀ (remaining : Nat) (k : Std.Usize),
      limit.val - k.val = remaining →
      k.val ≤ limit.val →
      limit.val ≤ a.val.length →
      limit.val ≤ b.val.length →
      ∃ n o, n ≤ remaining + 1 ∧
        Runs (fun k => context.utf16_compare_loop2.body a b limit k) k n (.ok o) ∧
        (o = Ordering.lt ∨ o = Ordering.eq ∨ o = Ordering.gt) := by
  intro remaining
  induction remaining with
  | zero =>
    intro k hrem hk hla hlb
    have hnot : ¬ k < limit := by
      show ¬ k.val < limit.val; omega
    by_cases hlt : alloc.vec.Vec.len a < alloc.vec.Vec.len b
    · refine ⟨1, Ordering.lt, Nat.succ_le_succ (Nat.zero_le _), .done ?_, Or.inl rfl⟩
      have hbody : context.utf16_compare_loop2.body a b limit k =
          .ok (.done Ordering.lt) := by
        simp only [context.utf16_compare_loop2.body, hnot, ite_false]
        rw [ite_eq_left hlt]
      exact hbody
    · by_cases hgt : alloc.vec.Vec.len b < alloc.vec.Vec.len a
      · refine ⟨1, Ordering.gt, Nat.succ_le_succ (Nat.zero_le _), .done ?_, Or.inr (Or.inr rfl)⟩
        have hbody : context.utf16_compare_loop2.body a b limit k =
            .ok (.done Ordering.gt) := by
          simp only [context.utf16_compare_loop2.body, hnot, ite_false]
          rw [ite_eq_right hlt, ite_eq_left hgt]
        exact hbody
      · refine ⟨1, Ordering.eq, Nat.succ_le_succ (Nat.zero_le _), .done ?_, Or.inr (Or.inl rfl)⟩
        have hbody : context.utf16_compare_loop2.body a b limit k =
            .ok (.done Ordering.eq) := by
          simp only [context.utf16_compare_loop2.body, hnot, ite_false]
          rw [ite_eq_right hlt, ite_eq_right hgt]
        exact hbody
  | succ rem ih =>
    intro k hrem hk hla hlb
    have hklt : k.val < limit.val := by omega
    have hcond : k < limit := hklt
    have hka : k.val < a.val.length := Nat.lt_of_lt_of_le hklt hla
    have hkb : k.val < b.val.length := Nat.lt_of_lt_of_le hklt hlb
    let va : Std.U16 := a.val[k.val]'hka
    let vb : Std.U16 := b.val[k.val]'hkb
    have hidxa : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice Std.U16) a k = .ok va := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hka, rfl⟩
    have hidxb : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice Std.U16) b k = .ok vb := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hkb, rfl⟩
    by_cases hltv : va.val < vb.val
    · have hcmp : va < vb := hltv
      refine ⟨1, Ordering.lt, Nat.succ_le_succ (Nat.zero_le _), .done ?_, Or.inl rfl⟩
      simp [context.utf16_compare_loop2.body, hcond, hidxa, hidxb, hcmp]
    · by_cases hgtv : vb.val < va.val
      · have hcmp : vb < va := hgtv
        have hnot : ¬ va < vb := by
          intro h; exact hltv h
        refine ⟨1, Ordering.gt, Nat.succ_le_succ (Nat.zero_le _), .done ?_, Or.inr (Or.inr rfl)⟩
        simp [context.utf16_compare_loop2.body, hcond, hidxa, hidxb, hnot, hcmp]
      · have hnot1 : ¬ va < vb := fun h => hltv h
        have hnot2 : ¬ vb < va := fun h => hgtv h
        have hroom : k.val + 1 < UScalarTy.Usize.size := by
          have := a.bound; omega
        let j : Std.Usize := ⟨k.val + 1, hroom⟩
        have hnext : k + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := add_one_ok k hroom
        have hstep : context.utf16_compare_loop2.body a b limit k = .ok (.cont j) := by
          simp [context.utf16_compare_loop2.body, hcond, hidxa, hidxb, hnot1, hnot2, hnext]
        have hremj : limit.val - j.val = rem := by
          show limit.val - (k.val + 1) = rem
          omega
        obtain ⟨n, o, bound, run, ho⟩ := ih j hremj
          (by show j.val ≤ limit.val; simp [j]; omega) hla hlb
        refine ⟨n + 1, o, Nat.succ_le_succ bound, .cont hstep run, ho⟩

private theorem compare_loop2_total (a b : Vec Std.U16) (k limit : Std.Usize)
    (hk : k.val ≤ limit.val) (hla : limit.val ≤ a.val.length)
    (hlb : limit.val ≤ b.val.length) :
    ∃ o, context.utf16_compare_loop2 a b limit k = .ok o := by
  obtain ⟨n, o, bound, run, _⟩ :=
    compare_loop2_runs a b limit (limit.val - k.val) k rfl hk hla hlb
  have steps : n ≤ LoopBound.steps k := by
    show n ≤ UScalarTy.Usize.size - k.val
    have hlen := a.bound
    omega
  refine ⟨o, ?_⟩
  unfold context.utf16_compare_loop2 loop
  exact run.iterate_eq steps

theorem utf16_compare_total (left right : Slice Std.U8)
    (hl : Utf8Valid left.val) (hr : Utf8Valid right.val) :
    ∃ o, context.utf16_compare left right = .ok o := by
  obtain ⟨a, ha⟩ := utf16_compare_loop0_total left hl
  obtain ⟨b, hb⟩ := utf16_compare_loop1_total right hr
  unfold context.utf16_compare
  rw [ha, hb]
  simp only [bind_ok]
  by_cases hcmp : a.val.length < b.val.length
  · have hcond : alloc.vec.Vec.len a < alloc.vec.Vec.len b := hcmp
    obtain ⟨o, ho⟩ := compare_loop2_total a b (⟨0, by decide⟩) (alloc.vec.Vec.len a)
      (by simp) (by simp [alloc.vec.Vec.len, Slice.len])
      (by simp [alloc.vec.Vec.len, Slice.len]; omega)
    refine ⟨o, ?_⟩
    simp [hcond, ho]
  · have hcond : ¬ (alloc.vec.Vec.len a < alloc.vec.Vec.len b) := hcmp
    have hba : b.val.length ≤ a.val.length := by omega
    obtain ⟨o, ho⟩ := compare_loop2_total a b (⟨0, by decide⟩) (alloc.vec.Vec.len b)
      (by simp) (by simp [alloc.vec.Vec.len, Slice.len]; omega)
      (by simp [alloc.vec.Vec.len, Slice.len])
    refine ⟨o, ?_⟩
    simp [hcond, ho]

def SortedFrom (keys : Slice name.Text) (start : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < keys.val.length) (hlo : start ≤ j) (hone : 1 ≤ j),
    context.utf16_compare (keys.val[j - 1]'(by omega)) (keys.val[j]'hj) = .ok .lt

private theorem response_key_set_sorted_aux (keys : Slice name.Text)
    (hvalid : ∀ t ∈ keys.val, Utf8Valid t.val) :
    ∀ (remaining : Nat) (i : Std.Usize),
      keys.val.length - i.val = remaining →
      1 ≤ i.val →
      ∃ n b, n ≤ remaining + 1 ∧
        Runs (fun i => context.response_key_set_sorted_loop.body keys i) i n (.ok b) ∧
        (b = true ↔ SortedFrom keys i.val) ∧
        (b = false ↔ ¬ SortedFrom keys i.val) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i hrem hge
    have hnot : ¬ i < Slice.len keys := by
      show ¬ i.val < keys.val.length; omega
    have hsorted : SortedFrom keys i.val := by
      intro j hj hlo hone; omega
    refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_, ?_⟩
    · simp [context.response_key_set_sorted_loop.body, hnot]
    · constructor
      · intro _; exact hsorted
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro hnot'; exact (hnot' hsorted).elim
  | succ rem ih =>
    intro i hrem hge
    have hib := i.bound
    have hilt : i.val < keys.val.length := by
      omega
    have hcond : i < Slice.len keys := hilt
    let i2 : Std.Usize := ⟨i.val - 1, by omega⟩
    have hsub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok i2 :=
      UScalar.sub_of_le i (⟨1, by decide⟩ : Std.Usize) (by show 1 ≤ i.val; omega)
    have hi2 : i2.val < keys.val.length := by simp [i2]; omega
    have hidxprev : Slice.index_usize keys i2 = .ok (keys.val[i2.val]'hi2) := by
      apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨hi2, rfl⟩
    have hidxcur : Slice.index_usize keys i = .ok (keys.val[i.val]'hilt) := by
      apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨hilt, rfl⟩
    have hvalidPrev : Utf8Valid (keys.val[i2.val]'hi2).val :=
      hvalid _ (List.getElem_mem hi2)
    have hvalidCur : Utf8Valid (keys.val[i.val]'hilt).val :=
      hvalid _ (List.getElem_mem hilt)
    obtain ⟨o, hcmp⟩ := utf16_compare_total
      (keys.val[i2.val]'hi2) (keys.val[i.val]'hilt) hvalidPrev hvalidCur
    have hposnext : i.val + 1 < UScalarTy.Usize.size := by
      have := keys.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hposnext⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := add_one_ok i hposnext
    cases o with
    | lt =>
      have hstep : context.response_key_set_sorted_loop.body keys i = .ok (.cont j) := by
        simp [context.response_key_set_sorted_loop.body, hcond, hsub, hidxprev, hidxcur,
          textAsBytes, hcmp, hnext]
      obtain ⟨n, b, bound, run, htrue, hfalse⟩ :=
        ih j (by show keys.val.length - j.val = rem; simp [j]; omega)
          (by show 1 ≤ j.val; simp [j])
      have hSplit : SortedFrom keys i.val ↔ SortedFrom keys j.val := by
        constructor
        · intro h jj hj hlo hone
          have hmem : jj = i.val ∨ i.val < jj := by simp [j] at hlo; omega
          rcases hmem with rfl | hgt
          · simpa [i2] using hcmp
          · exact h jj hj (by simp [j] at hlo; omega) (by omega)
        · intro h jj hj hlo hone
          by_cases heq : jj = i.val
          · subst heq; simpa [i2] using hcmp
          · apply h jj hj
            · simp [j]; omega
            · omega
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_⟩
      · exact htrue.trans hSplit.symm
      · exact hfalse.trans (not_congr hSplit).symm
    | eq =>
      have hstep : context.response_key_set_sorted_loop.body keys i = .ok (.done false) := by
        simp [context.response_key_set_sorted_loop.body, hcond, hsub, hidxprev, hidxcur,
          textAsBytes, hcmp]
      have hnotSorted : ¬ SortedFrom keys i.val := by
        intro h
        have hlt := h i.val hilt (Nat.le_refl _) hge
        have hlt' : context.utf16_compare
            (keys.val[i.val - 1]'(by omega)) (keys.val[i.val]'hilt) = .ok .lt := by
          simpa [i2] using hlt
        rw [hcmp] at hlt'
        cases hlt'
      refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro hs; exact (hnotSorted hs).elim
      · constructor
        · intro _; exact hnotSorted
        · intro _; rfl
    | gt =>
      have hstep : context.response_key_set_sorted_loop.body keys i = .ok (.done false) := by
        simp [context.response_key_set_sorted_loop.body, hcond, hsub, hidxprev, hidxcur,
          textAsBytes, hcmp]
      have hnotSorted : ¬ SortedFrom keys i.val := by
        intro h
        have hlt := h i.val hilt (Nat.le_refl _) hge
        have hlt' : context.utf16_compare
            (keys.val[i.val - 1]'(by omega)) (keys.val[i.val]'hilt) = .ok .lt := by
          simpa [i2] using hlt
        rw [hcmp] at hlt'
        cases hlt'
      refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro hs; exact (hnotSorted hs).elim
      · constructor
        · intro _; exact hnotSorted
        · intro _; rfl

private theorem response_key_set_sorted_exact (keys : Slice name.Text)
    (hvalid : ∀ t ∈ keys.val, Utf8Valid t.val) :
    ∃ b, context.response_key_set_sorted keys = .ok b ∧
      (b = true ↔ SortedFrom keys 1) ∧
      (b = false ↔ ¬ SortedFrom keys 1) := by
  obtain ⟨n, b, bound, run, htrue, hfalse⟩ :=
    response_key_set_sorted_aux keys hvalid (keys.val.length - 1)
      (⟨1, by decide⟩) (by simp) (by decide)
  have steps : n ≤ LoopBound.steps (⟨1, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 1
    have hb : n ≤ keys.val.length - 1 + 1 := bound
    have hlenle : keys.val.length - 1 + 1 ≤ UScalarTy.Usize.size - 1 := by
      by_cases hz : keys.val.length = 0
      · rw [hz]
        show 1 ≤ UScalarTy.Usize.size - 1
        decide
      · have hpos : 1 ≤ keys.val.length := Nat.pos_of_ne_zero hz
        rw [Nat.sub_add_cancel hpos]
        have := keys.bound
        omega
    omega
  have exec : context.response_key_set_sorted_loop keys (⟨1, by decide⟩) = .ok b := by
    unfold context.response_key_set_sorted_loop loop
    exact run.iterate_eq steps
  exact ⟨b, by simpa [context.response_key_set_sorted] using exec, htrue, hfalse⟩

private def UnusedFrom (sets : Slice context.KeySet) (index : Std.Usize)
    (hindex : index.val < sets.val.length) (j : Nat) : Prop :=
  ∀ (k : Nat) (h1 : j ≤ k) (h2 : k < index.val),
    (sets.val[k]'(by omega)).id ≠ (sets.val[index.val]'hindex).id

private theorem key_set_id_unused_aux (sets : Slice context.KeySet)
    (index : Std.Usize) (hindex : index.val < sets.val.length) :
    ∀ (remaining : Nat) (j : Std.Usize),
      index.val - j.val = remaining →
      j.val ≤ index.val →
      ∃ n b, n ≤ remaining + 1 ∧
        Runs (fun j => context.key_set_id_unused_loop.body sets index j) j n (.ok b) ∧
        (b = true ↔ UnusedFrom sets index hindex j.val) ∧
        (b = false ↔ ¬ UnusedFrom sets index hindex j.val) := by
  intro remaining
  induction remaining with
  | zero =>
    intro j hrem hle
    have hjeq : j.val = index.val := by omega
    have hnot : ¬ j < index := by show ¬ j.val < index.val; omega
    have hunused : UnusedFrom sets index hindex j.val := by
      intro k h1 h2; omega
    refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_, ?_⟩
    · simp [context.key_set_id_unused_loop.body, hnot]
    · constructor
      · intro _; exact hunused
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro hs; exact (hs hunused).elim
  | succ rem ih =>
    intro j hrem hle
    have hjlt : j.val < index.val := by omega
    have hcond : j < index := hjlt
    have hjlen : j.val < sets.val.length := by omega
    have hidxj : Slice.index_usize sets j = .ok (sets.val[j.val]'hjlen) := by
      apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨hjlen, rfl⟩
    have hidxi : Slice.index_usize sets index =
        .ok (sets.val[index.val]'hindex) := by
      apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨hindex, rfl⟩
    by_cases heq : (sets.val[j.val]'hjlen).id = (sets.val[index.val]'hindex).id
    · have hstep : context.key_set_id_unused_loop.body sets index j =
          .ok (.done false) := by
        simp [context.key_set_id_unused_loop.body, hcond, hidxj, hidxi, heq]
      have hnotUnused : ¬ UnusedFrom sets index hindex j.val := by
        intro h
        exact (h j.val (Nat.le_refl _) hjlt).elim heq
      refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro hu; exact (hnotUnused hu).elim
      · constructor
        · intro _; exact hnotUnused
        · intro _; rfl
    · have hroom : j.val + 1 < UScalarTy.Usize.size := by
        have := sets.bound; omega
      let j1 : Std.Usize := ⟨j.val + 1, hroom⟩
      have hnext : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok j1 := add_one_ok j hroom
      have hstep : context.key_set_id_unused_loop.body sets index j =
          .ok (.cont j1) := by
        simp [context.key_set_id_unused_loop.body, hcond, hidxj, hidxi, heq, hnext]
      have hrem1 : index.val - j1.val = rem := by
        show index.val - (j.val + 1) = rem; omega
      obtain ⟨n, b, bound, run, htrue, hfalse⟩ :=
        ih j1 hrem1 (by show j1.val ≤ index.val; simp [j1]; omega)
      have hSplit : UnusedFrom sets index hindex j.val ↔
          UnusedFrom sets index hindex j1.val := by
        constructor
        · intro h k h1 h2
          apply h k (by omega) h2
        · intro h k h1 h2
          by_cases hk : k = j.val
          · subst hk
            intro hcontra
            exact heq (by simpa using hcontra)
          · apply h k
            · simp [j1]; omega
            · exact h2
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_⟩
      · constructor
        · intro hb
          exact hSplit.mpr (htrue.mp hb)
        · intro hs
          exact htrue.mpr (hSplit.mp hs)
      · constructor
        · intro hb
          intro hs
          exact hfalse.mp hb (hSplit.mp hs)
        · intro hns
          exact hfalse.mpr (fun ht => hns (hSplit.mpr ht))

private theorem key_set_id_unused_exact (sets : Slice context.KeySet)
    (index : Std.Usize) (hindex : index.val < sets.val.length) :
    ∃ b, context.key_set_id_unused sets index = .ok b ∧
      (b = true ↔ UnusedFrom sets index hindex 0) ∧
      (b = false ↔ ¬ UnusedFrom sets index hindex 0) := by
  obtain ⟨n, b, bound, run, htrue, hfalse⟩ :=
    key_set_id_unused_aux sets index hindex (index.val - 0) (⟨0, by decide⟩)
      (by simp) (by simp)
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have hb : n ≤ index.val - 0 + 1 := bound
    have := sets.bound; omega
  have exec : context.key_set_id_unused_loop sets index (⟨0, by decide⟩) = .ok b := by
    unfold context.key_set_id_unused_loop loop
    exact run.iterate_eq steps
  exact ⟨b, by simpa [context.key_set_id_unused] using exec, htrue, hfalse⟩

private def KeySetsGoodFrom (sets : Slice context.KeySet) (i : Nat) : Prop :=
  ∀ (k : Nat), i ≤ k → ∀ (hk : k < sets.val.length),
    0 < (sets.val[k]'hk).id.val ∧
    SortedFrom (sets.val[k]'hk).keys 1 ∧
    ∀ (j : Nat) (hj : j < k),
      (sets.val[j]'(by omega)).id ≠ (sets.val[k]'hk).id

private theorem validate_response_key_sets_aux (sets : Slice context.KeySet)
    (hvalid : ∀ ks ∈ sets.val, ∀ t ∈ ks.keys.val, Utf8Valid t.val) :
    ∀ (remaining : Nat) (i : Std.Usize),
      sets.val.length - i.val = remaining →
      i.val ≤ sets.val.length →
      ∃ (n : Nat) (answer : core.result.Result Unit context.ContextError),
        n ≤ remaining + 1 ∧
        Runs (fun i => context.validate_response_key_sets_loop.body sets i) i n (.ok answer) ∧
        (answer = .Ok () ↔ KeySetsGoodFrom sets i.val) ∧
        (answer = .Err context.ContextError.MalformedWire ↔
          ¬ KeySetsGoodFrom sets i.val) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i hrem hle
    have hnot : ¬ i < Slice.len sets := by
      show ¬ i.val < sets.val.length; omega
    have hgood : KeySetsGoodFrom sets i.val := by
      intro k hk hklen; omega
    refine ⟨1, .Ok (), Nat.le_refl _, .done ?_, ?_, ?_⟩
    · simp [context.validate_response_key_sets_loop.body, hnot]
    · constructor
      · intro _; exact hgood
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro hn; exact (hn hgood).elim
  | succ rem ih =>
    intro i hrem hle
    have hilt : i.val < sets.val.length := by omega
    have hcond : i < Slice.len sets := hilt
    have hidx : Slice.index_usize sets i = .ok (sets.val[i.val]'hilt) := by
      apply Slice.index_usize_eq_ok_iff.mpr; exact ⟨hilt, rfl⟩
    let ks := sets.val[i.val]'hilt
    have hvalidks : ∀ t ∈ ks.keys.val, Utf8Valid t.val :=
      hvalid ks (List.getElem_mem hilt)
    by_cases hpos : 0 < ks.id.val
    · have hposSet : 0 < (sets.val[i.val]'hilt).id.val := by simpa [ks] using hpos
      have hnotle : ¬ (sets.val[i.val]'hilt).id ≤ (⟨0, by decide⟩ : Std.I32) := by
        show ¬ (sets.val[i.val]'hilt).id.val ≤ 0; omega
      obtain ⟨bS, hS, hStrue, hSfalse⟩ := response_key_set_sorted_exact ks.keys hvalidks
      have hS' : context.response_key_set_sorted (sets.val[i.val]'hilt).keys =
          Result.ok bS := by simpa [ks] using hS
      by_cases hsorted : SortedFrom ks.keys 1
      · have hbStrue : bS = true := hStrue.mpr hsorted
        obtain ⟨bU, hU, hUtrue, hUfalse⟩ :=
          key_set_id_unused_exact sets i hilt
        by_cases huniq : ∀ j (hj : j < i.val),
            (sets.val[j]'(by omega)).id ≠ (sets.val[i.val]'hilt).id
        · have hbUtrue : bU = true := by
            apply hUtrue.mpr
            intro k h1 h2
            exact huniq k h2
          have hroom : i.val + 1 < UScalarTy.Usize.size := by
            have := sets.bound; omega
          let j : Std.Usize := ⟨i.val + 1, hroom⟩
          have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := add_one_ok i hroom
          have hstep : context.validate_response_key_sets_loop.body sets i =
              .ok (.cont j) := by
            simp [context.validate_response_key_sets_loop.body, hcond, hidx,
              hnotle, hS', hbStrue, alloc.vec.Vec.deref_eq, hU, hbUtrue, hnext]
          obtain ⟨n, answer, bound, run, hok, herr⟩ :=
            ih j (by show sets.val.length - j.val = rem; simp [j]; omega)
              (by show j.val ≤ sets.val.length; simp [j]; omega)
          have hSplit : KeySetsGoodFrom sets i.val ↔
              KeySetsGoodFrom sets j.val := by
            constructor
            · intro h k hk hklen
              exact h k (by simp [j] at hk; omega) hklen
            · intro h k hk hklen
              by_cases hike : k = i.val
              · subst hike
                refine ⟨hposSet, ?_, ?_⟩
                · simpa [ks] using hsorted
                · intro jj hjj
                  exact huniq jj hjj
              · exact h k (by simp [j]; omega) hklen
          refine ⟨n + 1, answer, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_⟩
          · exact hok.trans hSplit.symm
          · exact herr.trans (not_congr hSplit).symm
        · have hbUfalse : bU = false := by
            cases bU with
            | false => rfl
            | true =>
              have hu : UnusedFrom sets i hilt 0 := hUtrue.mp rfl
              exact (huniq (fun j hj => hu j (Nat.zero_le j) hj)).elim
          have hstep : context.validate_response_key_sets_loop.body sets i =
              .ok (.done (.Err context.ContextError.MalformedWire)) := by
            simp [context.validate_response_key_sets_loop.body, hcond, hidx,
              hnotle, hS', hbStrue, alloc.vec.Vec.deref_eq, hU, hbUfalse]
          have hNot : ¬ KeySetsGoodFrom sets i.val := by
            intro hg
            apply huniq
            intro jj hjj
            exact (hg i.val (Nat.le_refl _) hilt).2.2 jj hjj
          refine ⟨1, .Err context.ContextError.MalformedWire,
            Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_, ?_⟩
          · constructor
            · intro h; cases h
            · intro hg; exact (hNot hg).elim
          · constructor
            · intro _; exact hNot
            · intro _; rfl
      · have hbSfalse : bS = false := hSfalse.mpr hsorted
        have hstep : context.validate_response_key_sets_loop.body sets i =
            .ok (.done (.Err context.ContextError.MalformedWire)) := by
          simp [context.validate_response_key_sets_loop.body, hcond, hidx,
            hnotle, hS', hbSfalse, alloc.vec.Vec.deref_eq]
        have hNot : ¬ KeySetsGoodFrom sets i.val := by
          intro hg
          exact hsorted (by simpa [ks] using (hg i.val (Nat.le_refl _) hilt).2.1)
        refine ⟨1, .Err context.ContextError.MalformedWire,
          Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_, ?_⟩
        · constructor
          · intro h; cases h
          · intro hg; exact (hNot hg).elim
        · constructor
          · intro _; exact hNot
          · intro _; rfl
    · have hnonpos : ¬ 0 < (sets.val[i.val]'hilt).id.val := by
        simpa [ks] using hpos
      have hlezero : (sets.val[i.val]'hilt).id ≤ (⟨0, by decide⟩ : Std.I32) := by
        show (sets.val[i.val]'hilt).id.val ≤ 0; omega
      have hstep : context.validate_response_key_sets_loop.body sets i =
          .ok (.done (.Err context.ContextError.MalformedWire)) := by
        simp [context.validate_response_key_sets_loop.body, hcond, hidx, hlezero]
      have hNot : ¬ KeySetsGoodFrom sets i.val := by
        intro hg
        have := (hg i.val (Nat.le_refl _) hilt).1
        omega
      refine ⟨1, .Err context.ContextError.MalformedWire,
        Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro hg; exact (hNot hg).elim
      · constructor
        · intro _; exact hNot
        · intro _; rfl


def KeySetsAccepted (sets : Slice context.KeySet) : Prop :=
  ∀ (i : Nat) (hi : i < sets.val.length),
    0 < (sets.val[i]'hi).id.val ∧ SortedFrom (sets.val[i]'hi).keys 1 ∧
      ∀ (j : Nat) (hj : j < i),
        (sets.val[j]'(by omega)).id ≠ (sets.val[i]'hi).id

theorem validate_response_key_sets_exact (sets : Slice context.KeySet)
    (hvalid : ∀ ks ∈ sets.val, ∀ t ∈ ks.keys.val, Utf8Valid t.val) :
    (context.validate_response_key_sets sets = .ok (.Ok ()) ↔
      KeySetsAccepted sets) ∧
    (context.validate_response_key_sets sets =
        .ok (.Err context.ContextError.MalformedWire) ↔
      ¬ KeySetsAccepted sets) ∧
    (context.validate_response_key_sets sets = .ok (.Ok ()) ∨
      context.validate_response_key_sets sets =
        .ok (.Err context.ContextError.MalformedWire)) := by
  obtain ⟨n, answer, bound, run, hok, herr⟩ :=
    validate_response_key_sets_aux sets hvalid (sets.val.length - 0)
      (⟨0, by decide⟩) (by simp) (by simp)
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have hb : n ≤ sets.val.length - 0 + 1 := bound
    have := sets.bound; omega
  have exec : context.validate_response_key_sets_loop sets (⟨0, by decide⟩) = .ok answer := by
    unfold context.validate_response_key_sets_loop loop
    exact run.iterate_eq steps
  have whole : context.validate_response_key_sets sets = .ok answer := by
    simpa [context.validate_response_key_sets] using exec
  have hbridge : KeySetsGoodFrom sets 0 ↔ KeySetsAccepted sets :=
    ⟨fun h i hi => h i (Nat.zero_le _) hi, fun h k _ hk => h k hk⟩
  have hok' : answer = .Ok () ↔ KeySetsAccepted sets := hok.trans hbridge
  have herr' : answer = .Err context.ContextError.MalformedWire ↔
      ¬ KeySetsAccepted sets := herr.trans (not_congr hbridge)
  constructor
  · constructor
    · intro h; exact hok'.mp (Result.ok.inj (whole.symm.trans h))
    · intro hacc; rw [whole, hok'.mpr hacc]
  constructor
  · constructor
    · intro h
      exact herr'.mp (Result.ok.inj (whole.symm.trans h))
    · intro hnot; rw [whole, herr'.mpr hnot]
  · by_cases hacc : KeySetsAccepted sets
    · left; rw [whole, hok'.mpr hacc]
    · right; rw [whole, herr'.mpr hacc]


-- ------------------------------------------------------------------
-- Projection dispatch, budget omission and privacy laws

private theorem textNe_exact (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (! decide (a = b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  simp only [AuthzProof.textEquality a b, bind_ok]
  cases decide (a = b) <;> rfl

private theorem floor_ref_eq (q : context.Query) :
    (match q.floor with
     | none => Result.ok (none : Option name.Text)
     | some _ => Result.ok q.floor) = Result.ok q.floor := by
  cases q.floor <;> rfl

theorem project_no_service
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (query : context.Query)
    (snapshot : context.Snapshot) (etag subject : name.Text) (aliases : Slice alias.Alias)
    (mode : context.Projection) (errors : policy.ErrorPolicy)
    (h : catalog.service = none) :
    context.project catalog rules query snapshot etag subject aliases mode errors =
      .ok (.Err context.ContextError.InvalidQuery) := by
  simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref, h]

theorem project_service_mismatch
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (query : context.Query)
    (snapshot : context.Snapshot) (etag subject : name.Text) (aliases : Slice alias.Alias)
    (mode : context.Projection) (errors : policy.ErrorPolicy)
    (service : name.Text) (h : catalog.service = some service) (hne : query.service ≠ service) :
    context.project catalog rules query snapshot etag subject aliases mode errors =
      .ok (.Err context.ContextError.InvalidQuery) := by
  have hn : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      query.service service = .ok true := by
    rw [textNe_exact]
    simp [hne]
  simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref, h, hn]

theorem project_empty_anchors
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (query : context.Query)
    (snapshot : context.Snapshot) (etag subject : name.Text) (aliases : Slice alias.Alias)
    (mode : context.Projection) (errors : policy.ErrorPolicy)
    (service : name.Text) (h : catalog.service = some service)
    (hsame : query.service = service) (hempty : query.anchors.val = []) :
    context.project catalog rules query snapshot etag subject aliases mode errors =
      .ok (.Err context.ContextError.InvalidQuery) := by
  have hn : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      query.service service = .ok false := by
    rw [textNe_exact]
    simp [hsame]
  have he : alloc.vec.Vec.is_empty query.anchors = .ok true := by
    simp [alloc.vec.Vec.is_empty, hempty]
  simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
    h, hn, he]

theorem project_too_many_anchors
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (query : context.Query)
    (snapshot : context.Snapshot) (etag subject : name.Text) (aliases : Slice alias.Alias)
    (mode : context.Projection) (errors : policy.ErrorPolicy)
    (service : name.Text) (h : catalog.service = some service)
    (hsame : query.service = service) (_hnonempty : query.anchors.val ≠ [])
    (hbig : 1024 < query.anchors.val.length) :
    context.project catalog rules query snapshot etag subject aliases mode errors =
      .ok (.Err context.ContextError.InvalidQuery) := by
  have hn : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      query.service service = .ok false := by
    rw [textNe_exact]; simp [hsame]
  have he : alloc.vec.Vec.is_empty query.anchors = .ok false :=
    alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr (by show 0 < query.anchors.val.length; omega)
  have hgt : alloc.vec.Vec.len query.anchors > (⟨1024, by decide⟩ : Std.Usize) := by
    show 1024 < query.anchors.val.length; exact hbig
  simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
    h, hn, he, hgt]

private theorem invalid_ne_false
    (query : context.Query) (service : name.Text) (hsame : query.service = service) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      query.service service = .ok false := by
  rw [textNe_exact]; simp [hsame]

private theorem not_empty_false (anchors : Vec name.Name) (hne : anchors.val ≠ []) :
    alloc.vec.Vec.is_empty anchors = .ok false :=
  alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr (by
    have : 0 < anchors.val.length := List.length_pos_iff.mpr hne
    simpa using this)

private theorem not_too_big (anchors : Vec name.Name)
    (h : ¬ 1024 < anchors.val.length) :
    ¬ (alloc.vec.Vec.len anchors > (⟨1024, by decide⟩ : Std.Usize)) := by
  show ¬ 1024 < anchors.val.length; exact h

theorem project_invalid_query_anchors
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (query : context.Query)
    (snapshot : context.Snapshot) (etag subject : name.Text) (aliases : Slice alias.Alias)
    (mode : context.Projection) (errors : policy.ErrorPolicy)
    (service : name.Text) (h : catalog.service = some service)
    (hsame : query.service = service) (hnonempty : query.anchors.val ≠ [])
    (hnotbig : ¬ 1024 < query.anchors.val.length)
    (hval : context.validate_query_anchors catalog
        (alloc.vec.Vec.deref query.anchors) aliases =
      .ok (.Err context.ContextError.InvalidQuery)) :
    context.project catalog rules query snapshot etag subject aliases mode errors =
      .ok (.Err context.ContextError.InvalidQuery) := by
  have hn := invalid_ne_false query service hsame
  have he := not_empty_false query.anchors hnonempty
  have hg := not_too_big query.anchors hnotbig
  have hval' : context.validate_query_anchors catalog query.anchors aliases =
      .ok (.Err context.ContextError.InvalidQuery) := by simpa using hval
  simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
    h, hn, he, hg, hval', core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, alloc.vec.Vec.deref_eq]

theorem project_invalid_snapshot
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (query : context.Query)
    (snapshot : context.Snapshot) (etag subject : name.Text) (aliases : Slice alias.Alias)
    (mode : context.Projection) (errors : policy.ErrorPolicy)
    (service : name.Text) (h : catalog.service = some service)
    (hsame : query.service = service) (hnonempty : query.anchors.val ≠ [])
    (hnotbig : ¬ 1024 < query.anchors.val.length)
    (hval : context.validate_query_anchors catalog
        (alloc.vec.Vec.deref query.anchors) aliases = .ok (.Ok ()))
    (ferr : freshness.FenceError)
    (hfence : freshness.Source.fence snapshot.source query.floor = .ok (.Err ferr)) :
    context.project catalog rules query snapshot etag subject aliases mode errors =
      .ok (.Err context.ContextError.InvalidSnapshot) := by
  have hn := invalid_ne_false query service hsame
  have he := not_empty_false query.anchors hnonempty
  have hg := not_too_big query.anchors hnotbig
  have hfloor := floor_ref_eq query
  have hval' : context.validate_query_anchors catalog query.anchors aliases =
      .ok (.Ok ()) := by simpa using hval
  cases hqf : query.floor with
  | none =>
    have hf : freshness.Source.fence snapshot.source none =
        .ok (.Err ferr) := by simpa [hqf] using hfence
    simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
      h, hn, he, hg, hval', hqf, hf, core.result.Result.Insts.CoreOpsTry.branch,
      alloc.vec.Vec.deref_eq]
  | some v =>
    have hf : freshness.Source.fence snapshot.source (some v) =
        .ok (.Err ferr) := by simpa [hqf] using hfence
    simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
      h, hn, he, hg, hval', hqf, hf, core.result.Result.Insts.CoreOpsTry.branch,
      alloc.vec.Vec.deref_eq]

theorem project_direct_dispatch
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (query : context.Query)
    (snapshot : context.Snapshot) (etag subject : name.Text) (aliases : Slice alias.Alias)
    (errors : policy.ErrorPolicy)
    (service token : name.Text) (exp : freshness.Timestamp)
    (resolved : Vec (name.Name × Vec name.Name))
    (contexts : Vec context.Context) (key_sets : Vec context.KeySet)
    (h : catalog.service = some service)
    (hsame : query.service = service) (hnonempty : query.anchors.val ≠ [])
    (hnotbig : ¬ 1024 < query.anchors.val.length)
    (hval : context.validate_query_anchors catalog
        (alloc.vec.Vec.deref query.anchors) aliases = .ok (.Ok ()))
    (hfence : freshness.Source.fence snapshot.source query.floor = .ok (.Ok token))
    (hexp : freshness.Timestamp.earlier snapshot.proof_expiry snapshot.session_expiry =
      .ok exp)
    (hresolve : context.resolve_anchors catalog
        (alloc.vec.Vec.deref query.anchors) aliases = .ok (.Ok resolved))
    (hloop : context.project_loop
        (⟨resolved.val⟩ : core.slice.iter.Iter (name.Name × Vec name.Name))
        catalog rules context.Profile.GrantShaped none
        (alloc.vec.Vec.new context.Context) (alloc.vec.Vec.new context.KeySet) =
      .ok (contexts, key_sets)) :
    context.project catalog rules query snapshot etag subject aliases
        context.Projection.Direct errors =
      .ok (.Ok
        { stamp :=
            { service := service, descriptor_etag := etag, subject := subject,
              token := token, expires := exp },
          profile := context.Profile.GrantShaped,
          key_sets := key_sets, contexts := contexts }) := by
  have hn := invalid_ne_false query service hsame
  have he := not_empty_false query.anchors hnonempty
  have hg := not_too_big query.anchors hnotbig
  have hval' : context.validate_query_anchors catalog query.anchors aliases =
      .ok (.Ok ()) := by simpa using hval
  have hresolve' : context.resolve_anchors catalog query.anchors aliases =
      .ok (.Ok resolved) := by simpa using hresolve
  cases hqf : query.floor with
  | none =>
    have hf : freshness.Source.fence snapshot.source none =
        .ok (.Ok token) := by simpa [hqf] using hfence
    simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
      h, hn, he, hg, hval', core.result.Result.Insts.CoreOpsTry.branch, hqf, hf,
      hexp, hresolve', core.slice.Slice.iter, hloop, AuthzProof.textClone]
  | some v =>
    have hf : freshness.Source.fence snapshot.source (some v) =
        .ok (.Ok token) := by simpa [hqf] using hfence
    simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
      h, hn, he, hg, hval', core.result.Result.Insts.CoreOpsTry.branch, hqf, hf,
      hexp, hresolve', core.slice.Slice.iter, hloop, AuthzProof.textClone]

theorem project_indexed_dispatch
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (query : context.Query)
    (snapshot : context.Snapshot) (etag subject : name.Text) (aliases : Slice alias.Alias)
    (errors : policy.ErrorPolicy)
    (service token : name.Text) (exp : freshness.Timestamp)
    (maximum : context.Profile) (descendant_budget : Option Std.Usize)
    (resolved : Vec (name.Name × Vec name.Name))
    (contexts : Vec context.Context) (key_sets : Vec context.KeySet)
    (h : catalog.service = some service)
    (hsame : query.service = service) (hnonempty : query.anchors.val ≠ [])
    (hnotbig : ¬ 1024 < query.anchors.val.length)
    (hval : context.validate_query_anchors catalog
        (alloc.vec.Vec.deref query.anchors) aliases = .ok (.Ok ()))
    (hfence : freshness.Source.fence snapshot.source query.floor = .ok (.Ok token))
    (hexp : freshness.Timestamp.earlier snapshot.proof_expiry snapshot.session_expiry =
      .ok exp)
    (hresolve : context.resolve_anchors catalog
        (alloc.vec.Vec.deref query.anchors) aliases = .ok (.Ok resolved))
    (profile : context.Profile)
    (hneg : context.Profile.negotiate maximum query.maximum = .ok profile)
    (hloop : context.project_loop
        (⟨resolved.val⟩ : core.slice.iter.Iter (name.Name × Vec name.Name))
        catalog rules profile descendant_budget
        (alloc.vec.Vec.new context.Context) (alloc.vec.Vec.new context.KeySet) =
      .ok (contexts, key_sets)) :
    context.project catalog rules query snapshot etag subject aliases
        (context.Projection.Indexed maximum descendant_budget) errors =
      .ok (.Ok
        { stamp :=
            { service := service, descriptor_etag := etag, subject := subject,
              token := token, expires := exp },
          profile := profile,
          key_sets := key_sets, contexts := contexts }) := by
  have hn := invalid_ne_false query service hsame
  have he := not_empty_false query.anchors hnonempty
  have hg := not_too_big query.anchors hnotbig
  have hval' : context.validate_query_anchors catalog query.anchors aliases =
      .ok (.Ok ()) := by simpa using hval
  have hresolve' : context.resolve_anchors catalog query.anchors aliases =
      .ok (.Ok resolved) := by simpa using hresolve
  cases hqf : query.floor with
  | none =>
    have hf : freshness.Source.fence snapshot.source none =
        .ok (.Ok token) := by simpa [hqf] using hfence
    simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
      h, hn, he, hg, hval', core.result.Result.Insts.CoreOpsTry.branch, hqf, hf,
      hexp, hneg, hresolve', core.slice.Slice.iter, hloop, AuthzProof.textClone]
  | some v =>
    have hf : freshness.Source.fence snapshot.source (some v) =
        .ok (.Ok token) := by simpa [hqf] using hfence
    simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
      h, hn, he, hg, hval', core.result.Result.Insts.CoreOpsTry.branch, hqf, hf,
      hexp, hneg, hresolve', core.slice.Slice.iter, hloop, AuthzProof.textClone]

private theorem bind_eq_ok {α β : Type} (r : Result α) (k : α → Result β) (y : β)
    (h : (r >>= k) = Result.ok y) : ∃ x, r = Result.ok x ∧ k x = Result.ok y := by
  cases r with
  | ok x => exact ⟨x, rfl, h⟩
  | fail e => simp at h
  | exhausted => simp at h

theorem project_key_budget_omitted
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (key : name.Text)
    (anchor : name.Name) (profile : context.Profile) (limit : Std.Usize)
    (descendants : Vec name.Name)
    (permit sure forbid final : Bool) (root_kind : context.Kind)
    (hanc : context.ancestor_evidence rules key anchor false false false false =
      .ok (permit, sure, forbid, final))
    (hclass : context.classify permit sure forbid final = .ok root_kind)
    (hdesc : context.descendant_scopes rules key anchor = .ok descendants)
    (hbig : limit.val < descendants.val.length) :
    context.project_key catalog rules key anchor profile (some limit) =
      .ok (alloc.vec.Vec.new
        (context.Kind × name.Name × Vec context.Scope), true) := by
  have hgt : alloc.vec.Vec.len descendants > limit := hbig
  simp [context.project_key, hanc, hclass, hdesc, hgt]

theorem project_key_budget_kept_omitted_false
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (key : name.Text)
    (anchor : name.Name) (profile : context.Profile) (limit : Std.Usize)
    (descendants : Vec name.Name)
    (permit sure forbid final : Bool) (root_kind : context.Kind)
    (out : Vec (context.Kind × name.Name × Vec context.Scope)) (omitted : Bool)
    (hanc : context.ancestor_evidence rules key anchor false false false false =
      .ok (permit, sure, forbid, final))
    (hclass : context.classify permit sure forbid final = .ok root_kind)
    (hdesc : context.descendant_scopes rules key anchor = .ok descendants)
    (hnotbig : ¬ limit.val < descendants.val.length)
    (hkey : context.project_key catalog rules key anchor profile (some limit) =
      .ok (out, omitted)) :
    omitted = false := by
  have hge : ¬ (alloc.vec.Vec.len descendants > limit) := by
    show ¬ limit.val < descendants.val.length; exact hnotbig
  simp only [context.project_key, hanc, bind_ok, hclass, hdesc, hge,
    ite_false, nameClone, alloc.vec.Vec.deref_eq, core.slice.Slice.iter,
    bind_ok] at hkey
  rcases bind_eq_ok _ _ _ hkey with ⟨_, _, hkey⟩
  rcases bind_eq_ok _ _ _ hkey with ⟨_, _, hkey⟩
  rcases bind_eq_ok _ _ _ hkey with ⟨_, _, hkey⟩
  rcases bind_eq_ok _ _ _ hkey with ⟨_, _, hkey⟩
  rcases bind_eq_ok _ _ _ hkey with ⟨_, _, hkey⟩
  rcases bind_eq_ok _ _ _ hkey with ⟨_, _, hkey⟩
  rcases bind_eq_ok _ _ _ hkey with ⟨_, _, hkey⟩
  injection hkey with hp
  exact (Prod.mk.inj hp).2.symm

theorem project_key_budget_classification
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (key : name.Text)
    (anchor : name.Name) (profile : context.Profile) (limit : Std.Usize)
    (descendants : Vec name.Name)
    (permit sure forbid final : Bool) (root_kind : context.Kind)
    (out : Vec (context.Kind × name.Name × Vec context.Scope)) (omitted : Bool)
    (hanc : context.ancestor_evidence rules key anchor false false false false =
      .ok (permit, sure, forbid, final))
    (hclass : context.classify permit sure forbid final = .ok root_kind)
    (hdesc : context.descendant_scopes rules key anchor = .ok descendants)
    (hkey : context.project_key catalog rules key anchor profile (some limit) =
      .ok (out, omitted)) :
    (omitted = true ↔ limit.val < descendants.val.length) ∧
    (limit.val < descendants.val.length → out.val = [] ∧ omitted = true) ∧
    (descendants.val.length ≤ limit.val → omitted = false) := by
  by_cases hbig : limit.val < descendants.val.length
  · have hbigOk := project_key_budget_omitted catalog rules key anchor profile limit
      descendants permit sure forbid final root_kind hanc hclass hdesc hbig
    have hp := Result.ok.inj (hbigOk.symm.trans hkey)
    have hout : alloc.vec.Vec.new
        (context.Kind × name.Name × Vec context.Scope) = out := congrArg Prod.fst hp
    have homit : true = omitted := congrArg Prod.snd hp
    have houtval : out.val = [] := by rw [← hout]; rfl
    have homit' : omitted = true := homit.symm
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro _; exact hbig
      · intro _; exact homit'
    · intro _; exact ⟨houtval, homit'⟩
    · intro hle; omega
  · have hle : descendants.val.length ≤ limit.val := Nat.le_of_not_gt hbig
    have hfalse := project_key_budget_kept_omitted_false catalog rules key anchor profile
      limit descendants permit sure forbid final root_kind out omitted
      hanc hclass hdesc hbig hkey
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro ht; rw [hfalse] at ht; cases ht
      · intro hb; exact (hbig hb).elim
    · intro hb; exact (hbig hb).elim
    · intro _; exact hfalse

def KeyMasked (rules : Slice policy.Rule) (anchor : name.Name)
    (key : descriptor.Key) : Prop :=
  descriptor.Key.reaches key anchor = .ok false ∨
    (descriptor.Key.reaches key anchor = .ok true ∧
      context.key_has_private_rule rules key.permission.key anchor = .ok true)

private theorem project_context_loop0_body_skip
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (anchor : name.Name) (profile : context.Profile) (budget : Option Std.Usize)
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text)) (omitted : Bool)
    (key : descriptor.Key) (tail : List descriptor.Key)
    (hsk : KeyMasked rules anchor key) :
    context.project_context_loop0.body catalog rules anchor profile budget
        (⟨key :: tail⟩ : core.slice.iter.Iter descriptor.Key) forms formKeys omitted =
      .ok (.cont ((⟨tail⟩ : core.slice.iter.Iter descriptor.Key), forms, formKeys, omitted)) := by
  rcases hsk with hr | ⟨hr, hp⟩
  · simp [context.project_context_loop0.body, IteratorSliceIter.next_cons, hr]
  · simp [context.project_context_loop0.body, IteratorSliceIter.next_cons, hr, hp]

private theorem project_context_loop0_skip_aux
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (anchor : name.Name) (profile : context.Profile) (budget : Option Std.Usize)
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text)) (omitted : Bool)
    (hforms : forms.val = []) (hfk : formKeys.val = []) (homit : omitted = false) :
    ∀ (rest : List descriptor.Key),
      (∀ key ∈ rest, KeyMasked rules anchor key) →
      ∃ n forms' fk' om',
        n ≤ rest.length + 1 ∧
        Runs (fun state : core.slice.iter.Iter descriptor.Key ×
            Vec (context.Scope × context.Kind × Vec context.Scope) ×
            Vec (Vec name.Text) × Bool =>
            context.project_context_loop0.body catalog rules anchor profile budget
              state.1 state.2.1 state.2.2.1 state.2.2.2)
          ((⟨rest⟩ : core.slice.iter.Iter descriptor.Key), forms, formKeys, omitted)
          n (.ok (forms', fk', om')) ∧
        forms'.val = [] ∧ fk'.val = [] ∧ om' = false := by
  intro rest
  induction rest with
  | nil =>
    intro hskip
    have hbody : context.project_context_loop0.body catalog rules anchor profile budget
        (⟨[]⟩ : core.slice.iter.Iter descriptor.Key) forms formKeys omitted =
        .ok (.done (forms, formKeys, omitted)) := by
      simp [context.project_context_loop0.body, IteratorSliceIter.next_nil]
    exact ⟨1, forms, formKeys, omitted, Nat.le_refl _, .done hbody, hforms, hfk, homit⟩
  | cons key tail ih =>
    intro hskip
    have hsk : KeyMasked rules anchor key := hskip key List.mem_cons_self
    have htail : ∀ key ∈ tail, KeyMasked rules anchor key :=
      fun k hk => hskip k (List.mem_cons_of_mem _ hk)
    have hstep := project_context_loop0_body_skip catalog rules anchor profile budget
      forms formKeys omitted key tail hsk
    obtain ⟨n, forms', fk', om', bound, run, hf, hk', ho⟩ := ih htail
    exact ⟨n + 1, forms', fk', om', Nat.succ_le_succ bound,
      .cont hstep run, hf, hk', ho⟩

private theorem project_context_loop1_empty
    (key_sets : Vec context.KeySet)
    (forms : Vec (context.Scope × context.Kind × Vec context.Scope))
    (formKeys : Vec (Vec name.Text)) (hforms : forms.val = []) :
    context.project_context_loop1 key_sets (alloc.vec.Vec.new context.Group)
      forms formKeys (⟨0, by decide⟩) =
      .ok (key_sets, alloc.vec.Vec.new context.Group) := by
  have hcond : ¬ (⟨0, by decide⟩ : Std.Usize) < alloc.vec.Vec.len forms := by
    show ¬ (0 : Nat) < forms.val.length
    simp [hforms]
  have hbody : context.project_context_loop1.body forms formKeys key_sets
      (alloc.vec.Vec.new context.Group) (⟨0, by decide⟩) =
      .ok (.done (key_sets, alloc.vec.Vec.new context.Group)) := by
    simp [context.project_context_loop1.body, hcond]
  have steps : 1 ≤ LoopBound.steps
      (key_sets, alloc.vec.Vec.new context.Group, (⟨0, by decide⟩ : Std.Usize)) := by
    show 1 ≤ UScalarTy.Usize.size - 0
    decide
  unfold context.project_context_loop1 loop
  exact (Runs.done hbody).iterate_eq steps

theorem project_context_skipped
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (anchor : name.Name) (requested : Slice name.Name)
    (profile : context.Profile) (budget : Option Std.Usize)
    (key_sets : Vec context.KeySet)
    (hskip : ∀ key ∈ catalog.keys.val, KeyMasked rules anchor key) :
    context.project_context catalog rules anchor requested profile budget key_sets =
      .ok (⟨anchor, requested, alloc.vec.Vec.new context.Group, false⟩, key_sets) := by
  obtain ⟨n, forms', fk', om', bound, run, hforms', hfk', hom'⟩ :=
    project_context_loop0_skip_aux catalog rules anchor profile budget
      (alloc.vec.Vec.new (context.Scope × context.Kind × Vec context.Scope))
      (alloc.vec.Vec.new (Vec name.Text)) false
      rfl rfl rfl catalog.keys.val hskip
  have steps : n ≤ LoopBound.steps
      ((⟨catalog.keys.val⟩ : core.slice.iter.Iter descriptor.Key),
        alloc.vec.Vec.new (context.Scope × context.Kind × Vec context.Scope),
        alloc.vec.Vec.new (Vec name.Text), false) := by
    show n ≤ catalog.keys.val.length + 1
    exact bound
  have hloop0 : context.project_context_loop0
      (⟨catalog.keys.val⟩ : core.slice.iter.Iter descriptor.Key)
      catalog rules anchor profile budget
      (alloc.vec.Vec.new (context.Scope × context.Kind × Vec context.Scope))
      (alloc.vec.Vec.new (Vec name.Text)) false =
      .ok (forms', fk', om') := by
    unfold context.project_context_loop0 loop
    exact run.iterate_eq steps
  have hloop1 := project_context_loop1_empty key_sets forms' fk' hforms'
  have htoVec : alloc.slice.Slice.to_vec name.Name.Insts.CoreCloneClone requested =
      .ok requested :=
    alloc.slice.Slice.to_vec_eq_self_iff.mpr (fun x _ => nameClone x)
  have hkeys : descriptor.Catalog.impl.keys catalog = .ok catalog.keys := by
    simp [descriptor.Catalog.impl.keys, alloc.vec.Vec.deref_eq]
  have hiter : core.slice.Slice.iter catalog.keys =
      .ok (⟨catalog.keys.val⟩ : core.slice.iter.Iter descriptor.Key) := rfl
  have hclone := nameClone anchor
  simp only [context.project_context, hkeys, bind_ok, hiter, hloop0, hloop1,
    hom', hclone, htoVec]


theorem project_context_empty_keys
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (anchor : name.Name) (requested : Slice name.Name)
    (profile : context.Profile) (budget : Option Std.Usize)
    (key_sets : Vec context.KeySet)
    (hempty : catalog.keys.val = []) :
    context.project_context catalog rules anchor requested profile budget key_sets =
      .ok (⟨anchor, requested, alloc.vec.Vec.new context.Group, false⟩, key_sets) := by
  apply project_context_skipped
  intro key hk
  simp [hempty] at hk


theorem project_resolve_refused_direct
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (query : context.Query)
    (snapshot : context.Snapshot) (etag subject : name.Text) (aliases : Slice alias.Alias)
    (errors : policy.ErrorPolicy)
    (service token : name.Text) (exp : freshness.Timestamp)
    (err : context.ContextError)
    (h : catalog.service = some service)
    (hsame : query.service = service) (hnonempty : query.anchors.val ≠ [])
    (hnotbig : ¬ 1024 < query.anchors.val.length)
    (hval : context.validate_query_anchors catalog
        (alloc.vec.Vec.deref query.anchors) aliases = .ok (.Ok ()))
    (hfence : freshness.Source.fence snapshot.source query.floor = .ok (.Ok token))
    (hexp : freshness.Timestamp.earlier snapshot.proof_expiry snapshot.session_expiry =
      .ok exp)
    (hresolve : context.resolve_anchors catalog
        (alloc.vec.Vec.deref query.anchors) aliases = .ok (.Err err)) :
    context.project catalog rules query snapshot etag subject aliases
        context.Projection.Direct errors = .ok (.Err err) := by
  have hn := invalid_ne_false query service hsame
  have he := not_empty_false query.anchors hnonempty
  have hg := not_too_big query.anchors hnotbig
  have hval' : context.validate_query_anchors catalog query.anchors aliases =
      .ok (.Ok ()) := by simpa using hval
  have hresolve' : context.resolve_anchors catalog query.anchors aliases =
      .ok (.Err err) := by simpa using hresolve
  cases hqf : query.floor with
  | none =>
    have hf : freshness.Source.fence snapshot.source none =
        .ok (.Ok token) := by simpa [hqf] using hfence
    simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
      h, hn, he, hg, hval', core.result.Result.Insts.CoreOpsTry.branch, hqf, hf,
      hexp, hresolve', core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  | some v =>
    have hf : freshness.Source.fence snapshot.source (some v) =
        .ok (.Ok token) := by simpa [hqf] using hfence
    simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
      h, hn, he, hg, hval', core.result.Result.Insts.CoreOpsTry.branch, hqf, hf,
      hexp, hresolve', core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]

theorem project_resolve_refused_indexed
    (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (query : context.Query)
    (snapshot : context.Snapshot) (etag subject : name.Text) (aliases : Slice alias.Alias)
    (errors : policy.ErrorPolicy)
    (service token : name.Text) (exp : freshness.Timestamp)
    (maximum : context.Profile) (descendant_budget : Option Std.Usize)
    (profile : context.Profile)
    (err : context.ContextError)
    (h : catalog.service = some service)
    (hsame : query.service = service) (hnonempty : query.anchors.val ≠ [])
    (hnotbig : ¬ 1024 < query.anchors.val.length)
    (hval : context.validate_query_anchors catalog
        (alloc.vec.Vec.deref query.anchors) aliases = .ok (.Ok ()))
    (hfence : freshness.Source.fence snapshot.source query.floor = .ok (.Ok token))
    (hexp : freshness.Timestamp.earlier snapshot.proof_expiry snapshot.session_expiry =
      .ok exp)
    (hresolve : context.resolve_anchors catalog
        (alloc.vec.Vec.deref query.anchors) aliases = .ok (.Err err))
    (hneg : context.Profile.negotiate maximum query.maximum = .ok profile) :
    context.project catalog rules query snapshot etag subject aliases
        (context.Projection.Indexed maximum descendant_budget) errors =
      .ok (.Err err) := by
  have hn := invalid_ne_false query service hsame
  have he := not_empty_false query.anchors hnonempty
  have hg := not_too_big query.anchors hnotbig
  have hval' : context.validate_query_anchors catalog query.anchors aliases =
      .ok (.Ok ()) := by simpa using hval
  have hresolve' : context.resolve_anchors catalog query.anchors aliases =
      .ok (.Err err) := by simpa using hresolve
  cases hqf : query.floor with
  | none =>
    have hf : freshness.Source.fence snapshot.source none =
        .ok (.Ok token) := by simpa [hqf] using hfence
    simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
      h, hn, he, hg, hval', core.result.Result.Insts.CoreOpsTry.branch, hqf, hf,
      hexp, hneg, hresolve',
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  | some v =>
    have hf : freshness.Source.fence snapshot.source (some v) =
        .ok (.Ok token) := by simpa [hqf] using hfence
    simp [context.project, descriptor.Catalog.impl.service, core.option.Option.as_ref,
      h, hn, he, hg, hval', core.result.Result.Insts.CoreOpsTry.branch, hqf, hf,
      hexp, hneg, hresolve',
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]


end AuthzProof.ContextExtraLaws
