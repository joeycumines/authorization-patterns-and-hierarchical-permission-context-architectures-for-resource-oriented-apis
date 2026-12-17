module
public import AuthzProof.RequestTotalLaws
public import AuthzProof.NameParse

/-! Inner totality laws for request binding, writer application, batch checks,
and binary/ProtoJSON decoder loops. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open AuthzProof.RequestTotalLaws
namespace AuthzProof.RequestInnerLaws

set_option maxHeartbeats 3000000

def PushRoom {α : Type} (v : alloc.vec.Vec α) : Prop :=
  v.val.length + 1 < UScalarTy.Usize.size

def MessageChildrenInBounds (message : request.Message) : Prop :=
  ∀ row ∈ message.rows.val, ∀ field ∈ row.fields.val, ∀ value ∈ field.values.val,
    match value with
    | request.Value.Message child => child.val < message.rows.val.length
    | _ => True

theorem vec_index_zero_eq {α : Type} (v : alloc.vec.Vec α) (h : v.val ≠ []) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v
      (⟨0, by decide⟩ : Std.Usize) =
      .ok (v.val[0]'(List.length_pos_iff.mpr h)) := by
  have hpos : 0 < v.val.length := List.length_pos_iff.mpr h
  simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
    (Slice.index_usize_of_lt v.deref (⟨0, by decide⟩ : Std.Usize) hpos)

theorem total_of_eq_ok {α : Type} {r : Result α} {a : α} (h : r = .ok a) : Total r :=
  ⟨a, h⟩

-- ---------------------------------------------------------------------------
-- Alias lookup and name parsing

theorem alias_find_loop_total (aliases : Slice alias.Alias) (supplied : name.Name) :
    ∀ i : Std.Usize, i.val ≤ aliases.val.length →
      Total (alias.find_loop aliases supplied i) := by
  classical
  apply loop_total_index
    (fun i => alias.find_loop.body aliases supplied i) (fun i => i) aliases.len
  · intro x; simp [LoopBound.steps]
  · simpa [usize_size] using aliases.bound
  · intro x hx
    unfold alias.find_loop.body
    dsimp only
    by_cases hlt : x < aliases.len
    case pos =>
      rw [ite_eq_left hlt]
      have hltv : x.val < aliases.val.length := hlt
      have hidx : Slice.index_usize aliases x = .ok (aliases.val[x.val]'hltv) :=
        Slice.index_usize_of_lt aliases x hltv
      rw [hidx]
      simp only [bind_ok]
      rw [AuthzProof.nameEquality (aliases.val[x.val]'hltv).supplied supplied]
      simp only [bind_ok]
      by_cases hb : (aliases.val[x.val]'hltv).supplied.segments.val = supplied.segments.val
      · rw [decide_eq_true hb]; simp
      · rw [decide_eq_false hb]; simp only [Bool.false_eq_true, ite_false]
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := aliases.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom]
        exact ⟨_, rfl⟩
    case neg =>
      rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩
  · intro x y hx hbodyEq
    by_cases hlt : x < aliases.len
    case neg =>
      unfold alias.find_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_right hlt] at hbodyEq
      simp at hbodyEq
    case pos =>
      unfold alias.find_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_left hlt] at hbodyEq
      have hltv : x.val < aliases.val.length := hlt
      have hidx : Slice.index_usize aliases x = .ok (aliases.val[x.val]'hltv) :=
        Slice.index_usize_of_lt aliases x hltv
      rw [hidx] at hbodyEq
      simp only [bind_ok] at hbodyEq
      rw [AuthzProof.nameEquality (aliases.val[x.val]'hltv).supplied supplied] at hbodyEq
      simp only [bind_ok] at hbodyEq
      by_cases hb : (aliases.val[x.val]'hltv).supplied.segments.val = supplied.segments.val
      · rw [decide_eq_true hb] at hbodyEq
        simp at hbodyEq
      · rw [decide_eq_false hb] at hbodyEq
        simp only [Bool.false_eq_true, ite_false] at hbodyEq
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := aliases.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
        simp only [bind_ok] at hbodyEq
        injection hbodyEq with hcontEq
        injection hcontEq with hy
        refine ⟨?_, ?_, hlt⟩
        · rw [← hy]
          change x.val + 1 ≤ aliases.val.length
          omega
        · rw [← hy]
  · intro x hx; exact hx

theorem alias_find_total (aliases : Slice alias.Alias) (supplied : name.Name) :
    Total (alias.find aliases supplied) := by
  have h := alias_find_loop_total aliases supplied ⟨0, by decide⟩ (by simp)
  simpa [alias.find] using h

theorem name_Name_parse_total (bytes : Slice Std.U8) :
    Total (name.Name.parse bytes) := by
  obtain ⟨answer, hparse, _⟩ := AuthzProof.NameParse.total AuthzProof.utf8Test bytes
  exact ⟨answer, hparse⟩

theorem alias_find_text_total (aliases : Slice alias.Alias) (supplied : Slice Std.U8) :
    Total (alias.find_text aliases supplied) := by
  unfold Total
  unfold alias.find_text
  obtain ⟨r, hr⟩ := name_Name_parse_total supplied
  rw [hr]
  simp only [bind_ok]
  cases r with
  | Ok name1 =>
    dsimp only
    obtain ⟨opt, hopt⟩ := alias_find_total aliases name1
    rw [hopt]
    exact ⟨opt, rfl⟩
  | Err e => exact ⟨none, rfl⟩

-- ---------------------------------------------------------------------------
-- Structural row helpers

theorem root_field_idx_loop_total_sound (name1 : name.Text) (row : request.Row) :
    ∀ i : Std.Usize, i.val ≤ row.fields.val.length →
      ∃ opt, request.root_field_idx_loop name1 row i = .ok opt ∧
        ∀ idx : Std.Usize, opt = some idx → idx.val < row.fields.val.length := by
  classical
  apply loop_total_index_post
    (fun i => request.root_field_idx_loop.body name1 row i) (fun i => i) row.fields.len
  · intro x; simp [LoopBound.steps]
  · simpa [usize_size] using row.fields.bound
  · intro x hx
    unfold request.root_field_idx_loop.body
    dsimp only
    by_cases hlt : x < row.fields.len
    case pos =>
      rw [ite_eq_left hlt]
      have hltv : x.val < row.fields.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice request.Field) row.fields x =
          .ok (row.fields.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt row.fields.deref x hltv)
      rw [hidx]
      simp only [bind_ok]
      rw [textEquality (row.fields.val[x.val]'hltv).name name1]
      simp only [bind_ok]
      by_cases hb : (row.fields.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb]; simp
      · rw [decide_eq_false hb]; simp only [Bool.false_eq_true, ite_false]
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := row.fields.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom]
        exact ⟨_, rfl⟩
    case neg =>
      rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩
  · intro x y hx hbodyEq
    by_cases hlt : x < row.fields.len
    case neg =>
      unfold request.root_field_idx_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_right hlt] at hbodyEq
      simp at hbodyEq
    case pos =>
      unfold request.root_field_idx_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_left hlt] at hbodyEq
      have hltv : x.val < row.fields.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice request.Field) row.fields x =
          .ok (row.fields.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt row.fields.deref x hltv)
      rw [hidx] at hbodyEq
      simp only [bind_ok] at hbodyEq
      rw [textEquality (row.fields.val[x.val]'hltv).name name1] at hbodyEq
      simp only [bind_ok] at hbodyEq
      by_cases hb : (row.fields.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb] at hbodyEq
        simp at hbodyEq
      · rw [decide_eq_false hb] at hbodyEq
        simp only [Bool.false_eq_true, ite_false] at hbodyEq
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := row.fields.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
        simp only [bind_ok] at hbodyEq
        injection hbodyEq with hcontEq
        injection hcontEq with hy
        refine ⟨?_, ?_, hlt⟩
        · rw [← hy]
          change x.val + 1 ≤ row.fields.val.length
          omega
        · rw [← hy]
  · intro x hx; exact hx
  · intro x opt hx hdone
    unfold request.root_field_idx_loop.body at hdone
    dsimp only at hdone
    by_cases hlt : x < row.fields.len
    case neg =>
      rw [ite_eq_right hlt] at hdone
      simp only [Result.ok.injEq] at hdone
      injection hdone with hopt
      intro idx hidx
      rw [← hopt] at hidx
      cases hidx
    case pos =>
      rw [ite_eq_left hlt] at hdone
      have hltv : x.val < row.fields.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice request.Field) row.fields x =
          .ok (row.fields.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt row.fields.deref x hltv)
      rw [hidx] at hdone
      simp only [bind_ok] at hdone
      rw [textEquality (row.fields.val[x.val]'hltv).name name1] at hdone
      simp only [bind_ok] at hdone
      by_cases hb : (row.fields.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb] at hdone
        simp only [ite_true] at hdone
        injection hdone with hdone'
        injection hdone' with hopt
        intro idx hidxopt
        rw [← hopt] at hidxopt
        injection hidxopt with hsame
        rw [← hsame]
        exact hltv
      · rw [decide_eq_false hb] at hdone
        simp only [Bool.false_eq_true, ite_false] at hdone
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := row.fields.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom] at hdone
        simp only [bind_ok, Result.ok.injEq] at hdone
        cases hdone

noncomputable def rootFieldIdxOut (name1 : name.Text) (row : request.Row) (i : Std.Usize) :
    Option Std.Usize :=
  if h : i.val ≤ row.fields.val.length then
    Classical.choose (root_field_idx_loop_total_sound name1 row i h)
  else none

theorem root_field_idx_loop_eq (name1 : name.Text) (row : request.Row) (i : Std.Usize)
    (h : i.val ≤ row.fields.val.length) :
    request.root_field_idx_loop name1 row i = .ok (rootFieldIdxOut name1 row i) := by
  unfold rootFieldIdxOut
  split
  case isTrue h' =>
    exact (Classical.choose_spec (root_field_idx_loop_total_sound name1 row i h')).1
  case isFalse h' =>
    exact (h' h).elim

theorem root_field_idx_loop_sound (name1 : name.Text) (row : request.Row) (i : Std.Usize)
    (h : i.val ≤ row.fields.val.length) (idx : Std.Usize)
    (hidx : rootFieldIdxOut name1 row i = some idx) :
    idx.val < row.fields.val.length := by
  unfold rootFieldIdxOut at hidx
  split at hidx
  case isTrue h' =>
    exact (Classical.choose_spec (root_field_idx_loop_total_sound name1 row i h')).2 idx hidx
  case isFalse h' =>
    exact (h' h).elim

theorem root_field_idx_total_sound (message : request.Message) (name1 : name.Text)
    (hrows : message.rows.val ≠ []) :
    ∃ opt, request.root_field_idx message name1 = .ok opt ∧
      ∀ idx : Std.Usize, opt = some idx →
        idx.val < (message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val.length := by
  unfold request.root_field_idx
  rw [vec_index_zero_eq message.rows hrows]
  simp only [bind_ok]
  obtain ⟨opt, hopt, hsound⟩ :=
    root_field_idx_loop_total_sound name1
      (message.rows.val[0]'(List.length_pos_iff.mpr hrows)) ⟨0, by decide⟩ (by simp)
  exact ⟨opt, hopt, hsound⟩

theorem item_row_total (message : request.Message) (container : name.Text)
    (index : Std.Usize) (hrows : message.rows.val ≠ []) :
    Total (request.item_row message container index) := by
  unfold request.item_row
  obtain ⟨opt, hopt, hsound⟩ := root_field_idx_total_sound message container hrows
  rw [hopt]
  simp only [bind_ok]
  cases opt with
  | none => exact total_ok none
  | some value =>
    have hvalue : value.val <
        (message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val.length :=
      hsound value rfl
    have hrow := vec_index_zero_eq message.rows hrows
    rw [hrow]
    simp only [bind_ok]
    have hfield : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice request.Field)
        (message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields value =
        .ok ((message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val[value.val]'hvalue) := by
      simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
        (Slice.index_usize_of_lt
          (message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.deref value hvalue)
    rw [hfield]
    simp only [bind_ok]
    by_cases hge : index >=
        ((message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val[value.val]'hvalue).values.len
    · rw [ite_eq_left hge]
      exact total_ok none
    · rw [ite_eq_right hge]
      have hltv : index.val <
          ((message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val[value.val]'hvalue).values.val.length := by
        simpa [alloc.vec.Vec.len] using Nat.lt_of_not_ge hge
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice request.Value)
          ((message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val[value.val]'hvalue).values index =
          .ok (((message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val[value.val]'hvalue).values.val[index.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt
            ((message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val[value.val]'hvalue).values.deref
            index hltv)
      rw [hidx]
      simp only [bind_ok]
      cases ((message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val[value.val]'hvalue).values.val[index.val]'hltv with
      | Bytes bytes => exact total_ok none
      | Word w => exact total_ok none
      | Message child => exact total_ok (some child)

theorem item_row_sound (message : request.Message) (container : name.Text)
    (index : Std.Usize) (hrows : message.rows.val ≠ [])
    (hchildren : MessageChildrenInBounds message) :
    ∃ opt, request.item_row message container index = .ok opt ∧
      ∀ child : Std.Usize, opt = some child → child.val < message.rows.val.length := by
  unfold request.item_row
  obtain ⟨opt0, hopt0, hsound0⟩ := root_field_idx_total_sound message container hrows
  rw [hopt0]
  simp only [bind_ok]
  cases opt0 with
  | none => exact ⟨none, rfl, fun child h => by cases h⟩
  | some value =>
    have hvalue : value.val <
        (message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val.length :=
      hsound0 value rfl
    have hrow := vec_index_zero_eq message.rows hrows
    rw [hrow]
    simp only [bind_ok]
    let head := message.rows.val[0]'(List.length_pos_iff.mpr hrows)
    have hfield : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice request.Field)
        head.fields value =
        .ok (head.fields.val[value.val]'hvalue) := by
      simpa [head, alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
        (Slice.index_usize_of_lt head.fields.deref value hvalue)
    change ∃ o, (do
      let field ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Field) head.fields value
      let i := alloc.vec.Vec.len field.values
      if index >= i then Result.ok (none : Option Std.Usize)
      else do
        let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Value) field.values index
        match v with
        | request.Value.Bytes _ => Result.ok (none : Option Std.Usize)
        | request.Value.Word _ => Result.ok (none : Option Std.Usize)
        | request.Value.Message child => Result.ok (some child)) = .ok o ∧
      ∀ child, o = some child → child.val < message.rows.val.length
    rw [hfield]
    simp only [bind_ok]
    by_cases hge : index >= (head.fields.val[value.val]'hvalue).values.len
    · rw [ite_eq_left hge]
      exact ⟨none, rfl, fun child h => by cases h⟩
    · rw [ite_eq_right hge]
      let fld := head.fields.val[value.val]'hvalue
      have hltv : index.val < fld.values.val.length := by
        simpa [fld, alloc.vec.Vec.len] using Nat.lt_of_not_ge hge
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice request.Value) fld.values index =
          .ok (fld.values.val[index.val]'hltv) := by
        simpa [fld, alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt fld.values.deref index hltv)
      rw [hidx]
      simp only [bind_ok]
      cases hv : fld.values.val[index.val]'hltv with
      | Bytes bytes => exact ⟨none, rfl, fun child h => by cases h⟩
      | Word w => exact ⟨none, rfl, fun child h => by cases h⟩
      | Message child =>
        refine ⟨some child, rfl, ?_⟩
        intro c hc
        injection hc with hceq
        rw [← hceq]
        have hmem := hchildren head (List.getElem_mem (List.length_pos_iff.mpr hrows))
          fld (List.getElem_mem hvalue)
          (fld.values.val[index.val]'hltv) (List.getElem_mem hltv)
        simp only [hv] at hmem
        exact hmem

theorem vec_index_of_lt {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i =
      .ok (v.val[i.val]'h) := by
  simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
    (Slice.index_usize_of_lt v.deref i h)

theorem scalar_item_total (message : request.Message) (container : name.Text)
    (index : Std.Usize) (hrows : message.rows.val ≠ []) :
    Total (request.scalar_item message container index) := by
  unfold request.scalar_item
  obtain ⟨opt0, hopt0, hsound0⟩ := root_field_idx_total_sound message container hrows
  rw [hopt0]
  simp only [bind_ok]
  cases opt0 with
  | none => exact total_ok none
  | some value =>
    have hvalue : value.val <
        (message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val.length :=
      hsound0 value rfl
    have hrow := vec_index_zero_eq message.rows hrows
    rw [hrow]
    simp only [bind_ok]
    let head := message.rows.val[0]'(List.length_pos_iff.mpr hrows)
    have hfield : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice request.Field) head.fields value =
        .ok (head.fields.val[value.val]'hvalue) :=
      vec_index_of_lt head.fields value hvalue
    change ∃ o, (do
      let field ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Field) head.fields value
      let i := alloc.vec.Vec.len field.values
      if index >= i then Result.ok (none : Option name.Text)
      else do
        let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Value) field.values index
        match v with
        | request.Value.Bytes bytes => let s := alloc.vec.Vec.deref bytes; request.parse_text_opt s
        | request.Value.Word _ => Result.ok (none : Option name.Text)
        | request.Value.Message _ => Result.ok (none : Option name.Text)) = .ok o
    rw [hfield]
    simp only [bind_ok]
    by_cases hge : index >= (head.fields.val[value.val]'hvalue).values.len
    · rw [ite_eq_left hge]
      exact total_ok none
    · rw [ite_eq_right hge]
      let fld := head.fields.val[value.val]'hvalue
      have hltv : index.val < fld.values.val.length := by
        simpa [fld, alloc.vec.Vec.len] using Nat.lt_of_not_ge hge
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice request.Value) fld.values index =
          .ok (fld.values.val[index.val]'hltv) :=
        vec_index_of_lt fld.values index hltv
      rw [hidx]
      simp only [bind_ok]
      cases fld.values.val[index.val]'hltv with
      | Bytes bytes =>
        dsimp only
        simp only [alloc.vec.Vec.deref_eq]
        exact parse_text_opt_total bytes
      | Word w => exact total_ok none
      | Message child => exact total_ok none

noncomputable def itemRowOut (message : request.Message) (hrows : message.rows.val ≠ [])
    (container : name.Text) (index : Std.Usize) : Option Std.Usize :=
  Classical.choose (item_row_total message container index hrows)

theorem item_row_eq (message : request.Message) (hrows : message.rows.val ≠ [])
    (container : name.Text) (index : Std.Usize) :
    request.item_row message container index = .ok (itemRowOut message hrows container index) :=
  Classical.choose_spec (item_row_total message container index hrows)

noncomputable def scalarItemOut (message : request.Message) (hrows : message.rows.val ≠ [])
    (container : name.Text) (index : Std.Usize) : Option name.Text :=
  Classical.choose (scalar_item_total message container index hrows)

theorem scalar_item_eq (message : request.Message) (hrows : message.rows.val ≠ [])
    (container : name.Text) (index : Std.Usize) :
    request.scalar_item message container index = .ok (scalarItemOut message hrows container index) :=
  Classical.choose_spec (scalar_item_total message container index hrows)

theorem count_items_total (message : request.Message) (container : name.Text)
    (hrows : message.rows.val ≠ []) :
    Total (request.count_items message container) := by
  unfold request.count_items
  obtain ⟨opt0, hopt0, hsound0⟩ := root_field_idx_total_sound message container hrows
  rw [hopt0]
  simp only [bind_ok]
  cases opt0 with
  | none => exact total_ok (⟨0, by decide⟩ : Std.Usize)
  | some idx =>
    have hidxval : idx.val <
        (message.rows.val[0]'(List.length_pos_iff.mpr hrows)).fields.val.length :=
      hsound0 idx rfl
    have hrow := vec_index_zero_eq message.rows hrows
    rw [hrow]
    simp only [bind_ok]
    let head := message.rows.val[0]'(List.length_pos_iff.mpr hrows)
    have hfield : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice request.Field) head.fields idx =
        .ok (head.fields.val[idx.val]'hidxval) :=
      vec_index_of_lt head.fields idx hidxval
    change ∃ o, (do
      let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Field) head.fields idx
      Result.ok (alloc.vec.Vec.len f.values)) = .ok o
    rw [hfield]
    simp only [bind_ok]
    exact total_ok _

noncomputable def countItemsOut (message : request.Message) (hrows : message.rows.val ≠ [])
    (container : name.Text) : Std.Usize :=
  Classical.choose (count_items_total message container hrows)

theorem count_items_eq (message : request.Message) (hrows : message.rows.val ≠ [])
    (container : name.Text) :
    request.count_items message container = .ok (countItemsOut message hrows container) :=
  Classical.choose_spec (count_items_total message container hrows)

theorem has_top_parent_field_total (message : request.Message) (has_parent : Bool)
    (hrows : message.rows.val ≠ []) :
    Total (request.has_top_parent_field message has_parent) := by
  unfold request.has_top_parent_field
  cases has_parent with
  | false => exact total_ok false
  | true =>
    simp only [ite_true]
    rw [vec_index_zero_eq message.rows hrows]
    simp only [bind_ok, lift, row_field_eq]
    exact total_ok _

noncomputable def hasTopParentFieldOut (message : request.Message)
    (hrows : message.rows.val ≠ []) (has_parent : Bool) : Bool :=
  Classical.choose (has_top_parent_field_total message has_parent hrows)

theorem has_top_parent_field_eq (message : request.Message)
    (hrows : message.rows.val ≠ []) (has_parent : Bool) :
    request.has_top_parent_field message has_parent =
      .ok (hasTopParentFieldOut message hrows has_parent) :=
  Classical.choose_spec (has_top_parent_field_total message has_parent hrows)

theorem item_has_parent_total (message : request.Message) (container : name.Text)
    (index : Std.Usize) (hrows : message.rows.val ≠ [])
    (hchildren : MessageChildrenInBounds message) :
    Total (request.item_has_parent message container index) := by
  unfold request.item_has_parent
  obtain ⟨opt, hopt, hsound⟩ := item_row_sound message container index hrows hchildren
  rw [hopt]
  simp only [bind_ok]
  cases opt with
  | none => exact total_ok false
  | some row_index =>
    dsimp only
    have hbounds : row_index.val < message.rows.val.length := hsound row_index rfl
    let row := message.rows.val[row_index.val]'hbounds
    have hrow : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice request.Row) message.rows row_index =
        .ok row := vec_index_of_lt message.rows row_index hbounds
    rw [hrow]
    simp only [bind_ok, lift, row_field_eq]
    split
    · exact total_ok true
    · exact total_ok false

noncomputable def itemHasParentOut (message : request.Message) (hrows : message.rows.val ≠ [])
    (hchildren : MessageChildrenInBounds message) (container : name.Text) (index : Std.Usize) : Bool :=
  Classical.choose (item_has_parent_total message container index hrows hchildren)

theorem item_has_parent_eq (message : request.Message) (hrows : message.rows.val ≠ [])
    (hchildren : MessageChildrenInBounds message) (container : name.Text) (index : Std.Usize) :
    request.item_has_parent message container index =
      .ok (itemHasParentOut message hrows hchildren container index) :=
  Classical.choose_spec (item_has_parent_total message container index hrows hchildren)

-- ---------------------------------------------------------------------------
-- Text-set and container scans

theorem common_parent_total (left right : name.Text) :
    Total (request.common_parent left right) := by
  have htextEq : ∀ a b : name.Text,
      Total (name.Text.Insts.CoreCmpPartialEqText.eq a b) := by
    intro a b
    exact ⟨decide (a = b), AuthzProof.textEquality a b⟩
  unfold request.common_parent
  simp only [bind_ok, AuthzProof.textIsEmpty, AuthzProof.textIs, lift]
  repeat (first
    | split
    | exact total_ok _
    | exact htextEq _ _
    | (obtain ⟨b, hb⟩ := htextEq left right
       rw [hb]
       simp only [bind_ok]
       cases b with
       | true => exact total_ok _
       | false => exact total_ok _)
    | simp only [bind_ok, lift])

theorem contains_text_loop_total (iter : core.slice.iter.Iter name.Text) (target : name.Text) :
    Total (request.contains_text_loop iter target) := by
  classical
  apply loop_total_iter
    (fun it => request.contains_text_loop.body target it) (fun it => it)
  · intro x; simp [LoopBound.steps]
  · intro it
    obtain ⟨xs⟩ := it
    cases xs with
    | nil =>
      refine ⟨ControlFlow.done false, ?_⟩
      simp [request.contains_text_loop.body]
    | cons item tail =>
      unfold request.contains_text_loop.body
      simp only [IteratorSliceIter.next_cons, bind_ok]
      rw [AuthzProof.textEquality item target]
      simp only [bind_ok]
      by_cases hb : item = target
      · rw [decide_eq_true hb]; simp
      · rw [decide_eq_false hb]; simp only [Bool.false_eq_true, ite_false]
        exact ⟨_, rfl⟩
  · intro x y hcont
    obtain ⟨xs⟩ := x
    obtain ⟨ys⟩ := y
    cases xs with
    | nil =>
      unfold request.contains_text_loop.body at hcont
      simp at hcont
    | cons item tail =>
      unfold request.contains_text_loop.body at hcont
      simp only [IteratorSliceIter.next_cons, bind_ok] at hcont
      rw [AuthzProof.textEquality item target] at hcont
      simp only [bind_ok] at hcont
      by_cases hb : item = target
      · rw [decide_eq_true hb] at hcont
        simp at hcont
      · rw [decide_eq_false hb] at hcont
        simp only [Bool.false_eq_true, ite_false] at hcont
        injection hcont with hc
        injection hc with hy
        exact ⟨item, by rw [← hy]⟩

theorem contains_text_total (list : Slice name.Text) (target : name.Text) :
    Total (request.contains_text list target) := by
  unfold request.contains_text
  simp only [core.slice.Slice.iter, bind_ok]
  exact contains_text_loop_total _ _

theorem all_texts_in_loop_total (left right : Slice name.Text) :
    ∀ i : Std.Usize, i.val ≤ left.val.length →
      Total (request.all_texts_in_loop left right i) := by
  apply loop_total_index
    (fun i => request.all_texts_in_loop.body left right i) (fun i => i) left.len
  · intro x; simp [LoopBound.steps]
  · simpa [usize_size] using left.bound
  · intro x hx
    unfold request.all_texts_in_loop.body
    dsimp only
    by_cases hlt : x < left.len
    case pos =>
      rw [ite_eq_left hlt]
      have hltv : x.val < left.val.length := hlt
      have hidx := Slice.index_usize_of_lt left x hltv
      rw [hidx]
      simp only [bind_ok]
      obtain ⟨b, hb⟩ := contains_text_total right (left.val[x.val]'hltv)
      rw [hb]
      simp only [bind_ok]
      cases b with
      | true =>
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := left.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom]
        exact ⟨_, rfl⟩
      | false => exact ⟨_, rfl⟩
    case neg =>
      rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩
  · intro x y hx hbodyEq
    by_cases hlt : x < left.len
    case neg =>
      unfold request.all_texts_in_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_right hlt] at hbodyEq
      simp at hbodyEq
    case pos =>
      unfold request.all_texts_in_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_left hlt] at hbodyEq
      have hltv : x.val < left.val.length := hlt
      rw [Slice.index_usize_of_lt left x hltv] at hbodyEq
      simp only [bind_ok] at hbodyEq
      obtain ⟨b, hb⟩ := contains_text_total right (left.val[x.val]'hltv)
      rw [hb] at hbodyEq
      simp only [bind_ok] at hbodyEq
      cases b with
      | false =>
        simp at hbodyEq
      | true =>
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := left.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
        simp only [bind_ok] at hbodyEq
        injection hbodyEq with hcontEq
        injection hcontEq with hy
        refine ⟨?_, ?_, hlt⟩
        · rw [← hy]; change x.val + 1 ≤ left.val.length; omega
        · rw [← hy]
  · intro x hx; exact hx

theorem all_texts_in_total (left right : Slice name.Text) :
    Total (request.all_texts_in left right) := by
  have h := all_texts_in_loop_total left right ⟨0, by decide⟩ (by simp)
  simpa [request.all_texts_in] using h

theorem masks_agree_total (left right : Slice name.Text) :
    Total (request.masks_agree left right) := by
  unfold request.masks_agree
  obtain ⟨b, hb⟩ := all_texts_in_total left right
  rw [hb]
  simp only [bind_ok]
  cases b with
  | true => exact all_texts_in_total right left
  | false => exact total_ok false


-- ---------------------------------------------------------------------------
-- Per-item container extraction and writer item counts

theorem split_at_total {α : Type} (s : Slice α) (i : Std.Usize)
    (h : i.val ≤ s.val.length) :
    Total (core.slice.Slice.split_at s i) := by
  unfold core.slice.Slice.split_at
  rw [ite_eq_left h]
  exact total_ok _

theorem per_item_container_loop_step (bytes : Slice Std.U8) (x : Std.Usize)
    (hx : x.val + 1 < UScalarTy.Usize.size) :
    ∃ flow : ControlFlow Std.Usize (Option name.Text),
      request.per_item_container_loop.body bytes x = .ok flow ∧
      match flow with
      | .done _ => True
      | .cont y => y.val = x.val + 1 ∧ x.val < bytes.val.length ∧
          y.val + 1 < UScalarTy.Usize.size := by
  classical
  let next : Std.Usize := ⟨x.val + 1, hx⟩
  have hnextEq : (x + (⟨1, by decide⟩ : Std.Usize)) = Result.ok next :=
    UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hx
  have hnextVal : next.val = x.val + 1 := rfl
  unfold request.per_item_container_loop.body
  rw [hnextEq]
  simp only [bind_ok]
  by_cases hlt : next < Slice.len bytes
  case pos =>
    rw [ite_eq_left hlt]
    have hnextLen : next.val < bytes.val.length := hlt
    have hxLen : x.val < bytes.val.length := by omega
    have hidx := Slice.index_usize_of_lt bytes x hxLen
    rw [hidx]
    simp only [bind_ok]
    by_cases hbracket : bytes.val[x.val]'hxLen = (⟨91, by decide⟩ : Std.U8)
    · simp only [hbracket, ite_true]
      have hidx1 := Slice.index_usize_of_lt bytes next hnextLen
      rw [hidx1]
      simp only [bind_ok]
      by_cases hrbracket : bytes.val[next.val]'hnextLen = (⟨93, by decide⟩ : Std.U8)
      · simp only [hrbracket, ite_true]
        by_cases hpos : x > (⟨0, by decide⟩ : Std.Usize)
        · rw [ite_eq_left hpos]
          have hle : (⟨1, by decide⟩ : Std.Usize).val ≤ x.val := hpos
          let prev : Std.Usize := ⟨x.val - 1, by have hb := x.bound; omega⟩
          have hprevEq : (x - (⟨1, by decide⟩ : Std.Usize)) = Result.ok prev :=
            UScalar.sub_of_le x (⟨1, by decide⟩ : Std.Usize) hle
          rw [hprevEq]
          simp only [bind_ok]
          have hsubVal : prev.val = x.val - 1 := rfl
          have hsubLen : prev.val < bytes.val.length := by omega
          rw [Slice.index_usize_of_lt bytes prev hsubLen]
          simp only [bind_ok]
          by_cases hdot : bytes.val[prev.val]'hsubLen =
              (⟨46, by decide⟩ : Std.U8)
          · simp only [hdot, ite_true]
            have heLe : prev.val ≤ bytes.val.length := by omega
            obtain ⟨pair, hpair⟩ := split_at_total bytes prev heLe
            rw [hpair]
            simp only [bind_ok]
            rcases pair with ⟨head, tail⟩
            obtain ⟨o, ho⟩ := parse_text_opt_total head
            rw [ho]
            exact ⟨.done o, rfl, trivial⟩
          · simp only [hdot, ite_false]
            obtain ⟨pair, hpair⟩ := split_at_total bytes x (by omega)
            rw [hpair]
            simp only [bind_ok]
            rcases pair with ⟨head, tail⟩
            obtain ⟨o, ho⟩ := parse_text_opt_total head
            rw [ho]
            exact ⟨.done o, rfl, trivial⟩
        · rw [ite_eq_right hpos]
          obtain ⟨pair, hpair⟩ := split_at_total bytes x (by omega)
          rw [hpair]
          simp only [bind_ok]
          rcases pair with ⟨head, tail⟩
          obtain ⟨o, ho⟩ := parse_text_opt_total head
          rw [ho]
          exact ⟨.done o, rfl, trivial⟩
      · simp only [hrbracket, ite_false]
        refine ⟨.cont next, rfl, ?_, ?_, ?_⟩
        · exact hnextVal
        · omega
        · have hlen := bytes.bound
          rw [usize_size] at hlen ⊢
          omega
    · simp only [hbracket, ite_false]
      refine ⟨.cont next, rfl, ?_, ?_, ?_⟩
      · exact hnextVal
      · omega
      · have hlen := bytes.bound
        rw [usize_size] at hlen ⊢
        omega
  case neg =>
    rw [ite_eq_right hlt]
    exact ⟨.done none, rfl, trivial⟩

theorem per_item_container_loop_total (bytes : Slice Std.U8) (i : Std.Usize)
    (hroom : i.val + 1 < UScalarTy.Usize.size) :
    Total (request.per_item_container_loop bytes i) := by
  classical
  let Inv : Std.Usize → Prop := fun x => x.val + 1 < UScalarTy.Usize.size
  apply loop_total_index
    (fun i => request.per_item_container_loop.body bytes i) (fun i => i) (UScalar.max .Usize)
    (by intro x; simp [LoopBound.steps])
    (by
      change UScalarTy.Usize.size - 1 < UScalarTy.Usize.size
      rw [usize_size]
      decide)
    Inv
  · intro x hx
    obtain ⟨flow, hflow, _⟩ := per_item_container_loop_step bytes x hx
    exact ⟨flow, hflow⟩
  · intro x y hx hbodyEq
    obtain ⟨flow, hflow, hspec⟩ := per_item_container_loop_step bytes x hx
    rw [hflow] at hbodyEq
    cases flow with
    | done o => simp at hbodyEq
    | cont z =>
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hbodyEq
      subst hbodyEq
      obtain ⟨hzval, hxlen, hyroom⟩ := hspec
      refine ⟨hyroom, hzval, ?_⟩
      change x.val < UScalarTy.Usize.size - 1
      have hb := bytes.bound
      rw [usize_size] at hb
      omega
  · intro x hx
    exact UScalar.le_max x
  · exact hroom

theorem per_item_container_total (path : name.Text) :
    Total (request.per_item_container path) := by
  unfold request.per_item_container
  have hbytes : name.Text.as_bytes path = .ok path := rfl
  rw [hbytes]
  simp only [bind_ok]
  apply per_item_container_loop_total path (⟨0, by decide⟩ : Std.Usize)
  change 0 + 1 < 18446744073709551616
  decide

theorem writer_container_total (body : name.Text) :
    Total (request.writer_container body) := by
  unfold request.writer_container
  obtain ⟨o, ho⟩ := per_item_container_total body
  rw [ho]
  simp only [bind_ok]
  cases o with
  | none =>
    obtain ⟨t, ht⟩ := text_from_total
      (Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115])
    rw [ht]
    exact ⟨t, rfl⟩
  | some value => exact ⟨value, rfl⟩

theorem writer_item_count_total (message : request.Message) (writer : guards.Writer)
    (hrows : message.rows.val ≠ []) :
    Total (request.writer_item_count message writer) := by
  unfold request.writer_item_count
  by_cases hp : writer.binding.per_item = true
  · simp only [hp, ite_true]
    obtain ⟨container, hcontainer⟩ := writer_container_total writer.body
    rw [hcontainer]
    simp only [bind_ok]
    exact count_items_total message container hrows
  · have hpf : writer.binding.per_item = false := by
      cases h : writer.binding.per_item <;> simp_all
    simp only [hpf, Bool.false_eq_true, ite_false]
    exact total_ok (⟨1, by decide⟩ : Std.Usize)

theorem apply_writer_step_total
    (message : request.Message) (method : descriptor.Method) (index : Std.Usize)
    (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias)
    (hSel : ∀ (writer : guards.Writer) (index : Std.Usize),
      Total (request.writer_selection message method writer index))
    (hSelect : ∀ (writer : guards.Writer) (selection : guards.Selection),
      Total (guards.Writer.select writer selection))
    (hSupplied : ∀ (writer : guards.Writer) (index : Std.Usize),
      Total (request.writer_target_supplied message writer index))
    (hGuards : ∀ (writer : guards.Writer) (index : Std.Usize) (upsert : Bool)
        (guards1 : Slice descriptor.Permission) (supplied : name.Text)
        (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.apply_writer_guards message method writer index upsert guards1
        supplied operation items parent_items aliases)) :
    Total (request.apply_writer_step message method index operation items parent_items aliases) := by
  unfold request.apply_writer_step
  cases method.writer with
  | none => exact total_ok (false, operation, items, parent_items)
  | some writer =>
    dsimp only
    obtain ⟨selection, hselection⟩ := hSel writer index
    rw [hselection]
    simp only [bind_ok]
    obtain ⟨writes, hwrites⟩ := hSelect writer selection
    rw [hwrites]
    simp only [bind_ok, alloc.vec.Vec.deref_eq]
    obtain ⟨supplied, hsupplied⟩ := hSupplied writer index
    rw [hsupplied]
    simp only [bind_ok]
    obtain ⟨res, hres⟩ :=
      hGuards writer index selection.upsert writes.guards supplied operation items parent_items
    rw [hres]
    rcases res with ⟨operation1, items1, parent_items1⟩
    simp only [bind_ok]
    exact total_ok (writes.invalid, operation1, items1, parent_items1)

theorem apply_writer_total_full
    (message : request.Message) (method : descriptor.Method)
    (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (hrows : message.rows.val ≠ [])
    (hSel : ∀ (writer : guards.Writer) (index : Std.Usize),
      Total (request.writer_selection message method writer index))
    (hSelect : ∀ (writer : guards.Writer) (selection : guards.Selection),
      Total (guards.Writer.select writer selection))
    (hSupplied : ∀ (writer : guards.Writer) (index : Std.Usize),
      Total (request.writer_target_supplied message writer index))
    (hGuards : ∀ (writer : guards.Writer) (index : Std.Usize) (upsert : Bool)
        (guards1 : Slice descriptor.Permission) (supplied : name.Text)
        (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.apply_writer_guards message method writer index upsert guards1
        supplied operation items parent_items aliases)) :
    Total (request.apply_writer message method operation items parent_items aliases) := by
  apply RequestTotalLaws.apply_writer_total message method operation items parent_items aliases
  · intro writer
    exact writer_item_count_total message writer hrows
  · intro index operation items parent_items
    exact apply_writer_step_total message method index operation items parent_items aliases
      hSel hSelect hSupplied hGuards

-- ---------------------------------------------------------------------------
-- Batch item invalid check

theorem batch_items_invalid_loop_step
    (message : request.Message) (o : Option descriptor.Binding)
    (container : name.Text) (count : Std.Usize) (has_top_parent : Bool)
    (x : Std.Usize) (hrows : message.rows.val ≠ [])
    (hchildren : MessageChildrenInBounds message) (_hx : x.val ≤ count.val) :
    ∃ flow : ControlFlow Std.Usize Bool,
      request.batch_items_invalid_loop.body message o container count has_top_parent x = .ok flow ∧
      match flow with
      | .done _ => True
      | .cont y => y.val = x.val + 1 ∧ x.val < count.val := by
  classical
  unfold request.batch_items_invalid_loop.body
  dsimp only
  by_cases hlt : x < count
  case neg =>
    rw [ite_eq_right hlt]
    exact ⟨.done false, rfl, trivial⟩
  case pos =>
    rw [ite_eq_left hlt]
    have hroom : x.val + 1 < UScalarTy.Usize.size := by
      have hlen := count.bound
      have hltv : x.val < count.val := hlt
      rw [usize_size] at hlen ⊢
      omega
    let next : Std.Usize := ⟨x.val + 1, hroom⟩
    have hadd : (x + (⟨1, by decide⟩ : Std.Usize)) = Result.ok next :=
      UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom
    simp only [bind_ok, item_row_eq message hrows, scalar_item_eq message hrows,
      item_has_parent_eq message hrows hchildren, hadd]
    repeat (first
      | split
      | exact ⟨.cont next, rfl, rfl, hlt⟩
      | exact ⟨_, rfl, trivial⟩
      | simp only [bind_ok])

theorem batch_items_invalid_loop_total
    (message : request.Message) (o : Option descriptor.Binding)
    (container : name.Text) (count : Std.Usize) (has_top_parent : Bool)
    (hrows : message.rows.val ≠ []) (hchildren : MessageChildrenInBounds message) :
    ∀ i : Std.Usize, i.val ≤ count.val →
      Total (request.batch_items_invalid_loop message o container count has_top_parent i) := by
  classical
  apply loop_total_index
    (fun i => request.batch_items_invalid_loop.body message o container count has_top_parent i)
    (fun i => i) count
  · intro x; simp [LoopBound.steps]
  · simpa [usize_size] using count.bound
  · intro x hx
    obtain ⟨flow, hbody, _⟩ := batch_items_invalid_loop_step message o container count
      has_top_parent x hrows hchildren hx
    exact ⟨flow, hbody⟩
  · intro x y hx hbodyEq
    obtain ⟨flow, hflow, hspec⟩ :=
      batch_items_invalid_loop_step message o container count has_top_parent x
        hrows hchildren hx
    rw [hflow] at hbodyEq
    cases flow with
    | done b => simp at hbodyEq
    | cont z =>
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hbodyEq
      subst hbodyEq
      obtain ⟨hzval, hxlt⟩ := hspec
      refine ⟨?_, hzval, hxlt⟩
      omega
  · intro x hx; exact hx

noncomputable def batchItemsInvalidLoopOut
    (message : request.Message) (o : Option descriptor.Binding)
    (container : name.Text) (count : Std.Usize) (has_top_parent : Bool)
    (hrows : message.rows.val ≠ []) (hchildren : MessageChildrenInBounds message)
    (i : Std.Usize) (hi : i.val ≤ count.val) : Bool :=
  Classical.choose
    (batch_items_invalid_loop_total message o container count has_top_parent hrows hchildren i hi)

theorem batch_items_invalid_loop_eq
    (message : request.Message) (o : Option descriptor.Binding)
    (container : name.Text) (count : Std.Usize) (has_top_parent : Bool)
    (hrows : message.rows.val ≠ []) (hchildren : MessageChildrenInBounds message)
    (i : Std.Usize) (hi : i.val ≤ count.val) :
    request.batch_items_invalid_loop message o container count has_top_parent i =
      .ok (batchItemsInvalidLoopOut message o container count has_top_parent hrows hchildren i hi) :=
  Classical.choose_spec
    (batch_items_invalid_loop_total message o container count has_top_parent hrows hchildren i hi)

theorem batch_items_invalid_total (message : request.Message) (method : descriptor.Method)
    (hrows : message.rows.val ≠ []) (hchildren : MessageChildrenInBounds message) :
    Total (request.batch_items_invalid message method) := by
  unfold request.batch_items_invalid
  cases method.batch with
  | none => exact total_ok false
  | some batch =>
    dsimp only
    have hclone := AuthzProof.textClone batch.items
    rw [hclone]
    simp only [bind_ok]
    obtain ⟨count, hcount⟩ := count_items_total message batch.items hrows
    rw [hcount]
    simp only [bind_ok]
    obtain ⟨has_top_parent, hhas⟩ :=
      has_top_parent_field_total message (core.option.Option.is_some batch.parent) hrows
    rw [hhas]
    simp only [bind_ok]
    obtain ⟨res, hres⟩ :=
      batch_items_invalid_loop_total message batch.parent batch.items count has_top_parent
        hrows hchildren ⟨0, by decide⟩ (by simp)
    rw [hres]
    exact ⟨res, rfl⟩

-- ---------------------------------------------------------------------------
-- Bind-one and permission collection decomposition

theorem row_string_or_empty_total (message : request.Message) (row : Std.Usize)
    (path : name.Text)
    (hRowString : ∀ (row : Std.Usize) (path : name.Text),
      Total (request.row_string message row path)) :
    Total (request.row_string_or_empty message row path) := by
  unfold request.row_string_or_empty
  obtain ⟨r, hr⟩ := hRowString row path
  rw [hr]
  simp only [bind_ok]
  cases r with
  | Ok value => exact total_ok value
  | Err e =>
    obtain ⟨t, ht⟩ := text_from_total (Str.ofBytes [])
    rw [ht]
    exact ⟨t, rfl⟩

theorem target_clone_total (target : descriptor.Target) :
    Total (descriptor.Target.Insts.CoreCloneClone.clone target) := by
  unfold Total
  unfold descriptor.Target.Insts.CoreCloneClone.clone
  cases target with
  | Root => exact ⟨descriptor.Target.Root, rfl⟩
  | Resource t =>
    dsimp only
    rw [AuthzProof.textClone t]
    simp only [bind_ok]
    exact ⟨_, rfl⟩
  | Parent t =>
    dsimp only
    rw [AuthzProof.textClone t]
    simp only [bind_ok]
    exact ⟨_, rfl⟩
  | ParentOf t =>
    dsimp only
    rw [AuthzProof.textClone t]
    simp only [bind_ok]
    exact ⟨_, rfl⟩

noncomputable def targetCloneOut (target : descriptor.Target) : descriptor.Target :=
  Classical.choose (target_clone_total target)

theorem target_clone_eq (target : descriptor.Target) :
    descriptor.Target.Insts.CoreCloneClone.clone target = .ok (targetCloneOut target) :=
  Classical.choose_spec (target_clone_total target)


theorem bind_one_total
    (message : request.Message) (binding : descriptor.Binding)
    (permission : descriptor.Permission) (supplied : name.Text)
    (aliases : Slice alias.Alias)
    (hToBytes : ∀ (n : name.Name), Total (name.Name.to_bytes n))
    (hLocate : ∀ (b : descriptor.Binding) (s : name.Text),
      Total (request.locate b s))
    (hParentPatterns : ∀ (patterns : Slice domain.Pattern),
      Total (request.parent_patterns patterns))
    (hParentAddr : ∀ (a : request.Address) (patterns : Slice domain.Pattern),
      Total (request.parent_of_address a patterns)) :
    Total (request.bind_one message binding permission supplied aliases) := by
  unfold request.bind_one
  simp only [alloc.vec.Vec.deref_eq]
  rw [AuthzProof.textClone supplied]
  simp only [bind_ok]
  have hbytes : name.Text.as_bytes supplied = .ok supplied := rfl
  rw [hbytes]
  simp only [bind_ok]
  obtain ⟨o, ho⟩ := alias_find_text_total aliases supplied
  rw [ho]
  simp only [bind_ok]
  cases o with
  | none =>
    dsimp only
    cases ht : binding.target with
    | Root =>
      dsimp only
      rw [AuthzProof.nameRoot]
      simp only [bind_ok]
      obtain ⟨p, hp⟩ := permission_clone_total permission
      rw [hp]
      simp only [bind_ok]
      obtain ⟨t1, ht1⟩ := target_clone_total descriptor.Target.Root
      rw [ht1]
      simp only [bind_ok]
      exact ⟨_, rfl⟩
    | Resource path =>
      dsimp only
      obtain ⟨located, hloc⟩ := hLocate binding supplied
      rw [hloc]
      simp only [bind_ok]
      obtain ⟨p, hp⟩ := permission_clone_total permission
      rw [hp]
      simp only [bind_ok]
      obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.Resource path)
      rw [ht1]
      simp only [bind_ok]
      exact ⟨_, rfl⟩
    | Parent path =>
      dsimp only
      obtain ⟨located, hloc⟩ := hLocate binding supplied
      rw [hloc]
      simp only [bind_ok]
      obtain ⟨p, hp⟩ := permission_clone_total permission
      rw [hp]
      simp only [bind_ok]
      obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.Parent path)
      rw [ht1]
      simp only [bind_ok]
      exact ⟨_, rfl⟩
    | ParentOf path =>
      dsimp only
      obtain ⟨patterns, hpatterns⟩ := hParentPatterns binding.patterns
      rw [hpatterns]
      simp only [bind_ok]
      obtain ⟨located, hloc⟩ := hLocate binding supplied
      rw [hloc]
      simp only [bind_ok]
      obtain ⟨located1, hloc1⟩ := hParentAddr located patterns
      rw [hloc1]
      simp only [bind_ok]
      obtain ⟨p, hp⟩ := permission_clone_total permission
      rw [hp]
      simp only [bind_ok]
      obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.ParentOf path)
      rw [ht1]
      simp only [bind_ok]
      exact ⟨_, rfl⟩
  | some found =>
    dsimp only
    cases hres : found.resolved with
    | none =>
      cases ht : binding.target with
      | Root =>
        dsimp only
        rw [AuthzProof.nameRoot]
        simp only [bind_ok]
        obtain ⟨p, hp⟩ := permission_clone_total permission
        rw [hp]
        simp only [bind_ok]
        obtain ⟨t1, ht1⟩ := target_clone_total descriptor.Target.Root
        rw [ht1]
        simp only [bind_ok]
        exact ⟨_, rfl⟩
      | Resource path =>
        dsimp only
        obtain ⟨located, hloc⟩ := hLocate binding supplied
        rw [hloc]
        simp only [bind_ok]
        obtain ⟨p, hp⟩ := permission_clone_total permission
        rw [hp]
        simp only [bind_ok]
        obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.Resource path)
        rw [ht1]
        simp only [bind_ok]
        exact ⟨_, rfl⟩
      | Parent path =>
        dsimp only
        obtain ⟨located, hloc⟩ := hLocate binding supplied
        rw [hloc]
        simp only [bind_ok]
        obtain ⟨p, hp⟩ := permission_clone_total permission
        rw [hp]
        simp only [bind_ok]
        obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.Parent path)
        rw [ht1]
        simp only [bind_ok]
        exact ⟨_, rfl⟩
      | ParentOf path =>
        dsimp only
        obtain ⟨patterns, hpatterns⟩ := hParentPatterns binding.patterns
        rw [hpatterns]
        simp only [bind_ok]
        obtain ⟨located, hloc⟩ := hLocate binding supplied
        rw [hloc]
        simp only [bind_ok]
        obtain ⟨located1, hloc1⟩ := hParentAddr located patterns
        rw [hloc1]
        simp only [bind_ok]
        obtain ⟨p, hp⟩ := permission_clone_total permission
        rw [hp]
        simp only [bind_ok]
        obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.ParentOf path)
        rw [ht1]
        simp only [bind_ok]
        exact ⟨_, rfl⟩
    | some canonical =>
      dsimp only
      obtain ⟨v, hv⟩ := hToBytes canonical
      rw [hv]
      simp only [bind_ok]
      obtain ⟨rparse, hrparse⟩ := text_parse_total v
      rw [hrparse]
      simp only [bind_ok]
      cases rparse with
      | Ok text =>
        dsimp only
        cases ht : binding.target with
        | Root =>
          dsimp only
          rw [AuthzProof.nameRoot]
          simp only [bind_ok]
          obtain ⟨p, hp⟩ := permission_clone_total permission
          rw [hp]
          simp only [bind_ok]
          obtain ⟨t1, ht1⟩ := target_clone_total descriptor.Target.Root
          rw [ht1]
          simp only [bind_ok]
          exact ⟨_, rfl⟩
        | Resource path =>
          dsimp only
          obtain ⟨located, hloc⟩ := hLocate binding text
          rw [hloc]
          simp only [bind_ok]
          obtain ⟨p, hp⟩ := permission_clone_total permission
          rw [hp]
          simp only [bind_ok]
          obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.Resource path)
          rw [ht1]
          simp only [bind_ok]
          exact ⟨_, rfl⟩
        | Parent path =>
          dsimp only
          obtain ⟨located, hloc⟩ := hLocate binding text
          rw [hloc]
          simp only [bind_ok]
          obtain ⟨p, hp⟩ := permission_clone_total permission
          rw [hp]
          simp only [bind_ok]
          obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.Parent path)
          rw [ht1]
          simp only [bind_ok]
          exact ⟨_, rfl⟩
        | ParentOf path =>
          dsimp only
          obtain ⟨patterns, hpatterns⟩ := hParentPatterns binding.patterns
          rw [hpatterns]
          simp only [bind_ok]
          obtain ⟨located, hloc⟩ := hLocate binding text
          rw [hloc]
          simp only [bind_ok]
          obtain ⟨located1, hloc1⟩ := hParentAddr located patterns
          rw [hloc1]
          simp only [bind_ok]
          obtain ⟨p, hp⟩ := permission_clone_total permission
          rw [hp]
          simp only [bind_ok]
          obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.ParentOf path)
          rw [ht1]
          simp only [bind_ok]
          exact ⟨_, rfl⟩
      | Err e =>
        dsimp only
        cases ht : binding.target with
        | Root =>
          dsimp only
          rw [AuthzProof.nameRoot]
          simp only [bind_ok]
          obtain ⟨p, hp⟩ := permission_clone_total permission
          rw [hp]
          simp only [bind_ok]
          obtain ⟨t1, ht1⟩ := target_clone_total descriptor.Target.Root
          rw [ht1]
          simp only [bind_ok]
          exact ⟨_, rfl⟩
        | Resource path =>
          dsimp only
          obtain ⟨located, hloc⟩ := hLocate binding supplied
          rw [hloc]
          simp only [bind_ok]
          obtain ⟨p, hp⟩ := permission_clone_total permission
          rw [hp]
          simp only [bind_ok]
          obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.Resource path)
          rw [ht1]
          simp only [bind_ok]
          exact ⟨_, rfl⟩
        | Parent path =>
          dsimp only
          obtain ⟨located, hloc⟩ := hLocate binding supplied
          rw [hloc]
          simp only [bind_ok]
          obtain ⟨p, hp⟩ := permission_clone_total permission
          rw [hp]
          simp only [bind_ok]
          obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.Parent path)
          rw [ht1]
          simp only [bind_ok]
          exact ⟨_, rfl⟩
        | ParentOf path =>
          dsimp only
          obtain ⟨patterns, hpatterns⟩ := hParentPatterns binding.patterns
          rw [hpatterns]
          simp only [bind_ok]
          obtain ⟨located, hloc⟩ := hLocate binding supplied
          rw [hloc]
          simp only [bind_ok]
          obtain ⟨located1, hloc1⟩ := hParentAddr located patterns
          rw [hloc1]
          simp only [bind_ok]
          obtain ⟨p, hp⟩ := permission_clone_total permission
          rw [hp]
          simp only [bind_ok]
          obtain ⟨t1, ht1⟩ := target_clone_total (descriptor.Target.ParentOf path)
          rw [ht1]
          simp only [bind_ok]
          exact ⟨_, rfl⟩

theorem collect_permission_total_full
    (message : request.Message) (binding : descriptor.Binding)
    (permission : descriptor.Permission) (aliases : Slice alias.Alias)
    (hRowString : ∀ (row : Std.Usize) (path : name.Text),
      Total (request.row_string message row path))
    (hToBytes : ∀ (n : name.Name), Total (name.Name.to_bytes n))
    (hLocate : ∀ (b : descriptor.Binding) (s : name.Text),
      Total (request.locate b s))
    (hParentPatterns : ∀ (patterns : Slice domain.Pattern),
      Total (request.parent_patterns patterns))
    (hParentAddr : ∀ (a : request.Address) (patterns : Slice domain.Pattern),
      Total (request.parent_of_address a patterns)) :
    Total (request.collect_permission message binding permission aliases) := by
  apply RequestTotalLaws.collect_permission_total message binding permission aliases
  · intro start path
    exact row_string_or_empty_total message start path hRowString
  · intro b p supplied
    exact bind_one_total message b p supplied aliases hToBytes hLocate hParentPatterns hParentAddr

-- ---------------------------------------------------------------------------
-- JSON task-loop totality

theorem json_decode_loop_total
    (schema : descriptor.schema.Schema) (t t1 : name.Text)
    (d : descriptor.Disposition) (me : descriptor.MethodEffect)
    (v : alloc.vec.Vec descriptor.Requirement) (o : Option descriptor.Address)
    (o1 : Option descriptor.Batch) (o2 : Option descriptor.Permission)
    (b : Bool) (o3 : Option guards.Writer)
    (v1 : alloc.vec.Vec json.Value) (i : Std.Usize)
    (hTask : ∀ (rows : alloc.vec.Vec request.Row)
        (work : alloc.vec.Vec request.json.Task) (task : request.json.Task),
      Total (request.json.decode_task schema
        { rpc := t, input := t1, disposition := d, effect := me, requirements := v,
          address := o, batch := o1, item_filter := o2, server_streaming := b, writer := o3 }
        { nodes := v1, root := i } rows work task)) :
    ∀ (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
      (idx : Std.Usize),
      Total (request.json.decode_loop schema t t1 d me v o o1 o2 b o3 v1 i rows work idx) := by
  classical
  let stateTy := alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task × Std.Usize
  let body : stateTy → Result (ControlFlow stateTy
      (core.result.Result request.Message request.DecodeError)) :=
    fun x => request.json.decode_loop.body schema t t1 d me v o o1 o2 b o3 v1 i
      x.1 x.2.1 x.2.2
  let Inv : stateTy → Prop := fun _ => True
  have hloop := loop_total_index body (fun x => x.2.2) (UScalar.max .Usize)
    (by intro x; simp [LoopBound.steps])
    (by
      change UScalarTy.Usize.size - 1 < UScalarTy.Usize.size
      rw [usize_size]; decide)
    Inv
    (by
      intro x _hx
      dsimp [body]
      unfold request.json.decode_loop.body
      dsimp only
      by_cases hlt : x.2.2 < alloc.vec.Vec.len x.2.1
      case pos =>
        rw [ite_eq_left hlt]
        have hltv : x.2.2.val < x.2.1.val.length := hlt
        have hidx : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice request.json.Task) x.2.1 x.2.2 =
            .ok (x.2.1.val[x.2.2.val]'hltv) :=
          vec_index_of_lt x.2.1 x.2.2 hltv
        rw [hidx]
        simp only [bind_ok]
        obtain ⟨res, hres⟩ := hTask x.1 x.2.1 (x.2.1.val[x.2.2.val]'hltv)
        rw [hres]
        rcases res with ⟨inner, rows1, work1⟩
        simp only [bind_ok]
        cases inner with
        | Ok u =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          have hroom : x.2.2.val + 1 < UScalarTy.Usize.size := by
            have hb := x.2.1.bound
            rw [usize_size] at hb ⊢
            omega
          rw [UScalar.add_of_lt x.2.2 (⟨1, by decide⟩ : Std.Usize) hroom]
          exact ⟨_, rfl⟩
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame]
      case neg =>
        rw [ite_eq_right hlt]
        exact ⟨_, rfl⟩)
    (by
      intro x y hx hbodyEq
      by_cases hlt : x.2.2 < alloc.vec.Vec.len x.2.1
      case neg =>
        dsimp [body] at hbodyEq
        unfold request.json.decode_loop.body at hbodyEq
        dsimp only at hbodyEq
        rw [ite_eq_right hlt] at hbodyEq
        simp at hbodyEq
      case pos =>
        dsimp [body] at hbodyEq
        unfold request.json.decode_loop.body at hbodyEq
        dsimp only at hbodyEq
        rw [ite_eq_left hlt] at hbodyEq
        have hltv : x.2.2.val < x.2.1.val.length := hlt
        have hidx : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice request.json.Task) x.2.1 x.2.2 =
            .ok (x.2.1.val[x.2.2.val]'hltv) :=
          vec_index_of_lt x.2.1 x.2.2 hltv
        rw [hidx] at hbodyEq
        simp only [bind_ok] at hbodyEq
        obtain ⟨res, hres⟩ := hTask x.1 x.2.1 (x.2.1.val[x.2.2.val]'hltv)
        rw [hres] at hbodyEq
        rcases res with ⟨inner, rows1, work1⟩
        simp only [bind_ok] at hbodyEq
        cases inner with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hbodyEq
        | Ok u =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hbodyEq
          have hroom : x.2.2.val + 1 < UScalarTy.Usize.size := by
            have hb := x.2.1.bound
            rw [usize_size] at hb ⊢
            omega
          rw [UScalar.add_of_lt x.2.2 (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
          simp only [bind_ok] at hbodyEq
          injection hbodyEq with hcontEq
          injection hcontEq with htuple
          have hyidx : y.2.2.val = x.2.2.val + 1 := by
            cases htuple
            simp
          refine ⟨trivial, hyidx, ?_⟩
          change x.2.2.val < UScalarTy.Usize.size - 1
          have hb := x.2.1.bound
          rw [usize_size] at hb
          omega)
    (by intro x _hx; exact UScalar.le_max x.2.2)
  exact fun rows work idx => hloop (rows, work, idx) trivial

theorem json_decode_total_of_parse_total
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8)
    (hparse : Total (json.parse bytes false))
    (hTask : ∀ (v1 : alloc.vec.Vec json.Value) (i : Std.Usize)
        (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
        (task : request.json.Task),
      Total (request.json.decode_task schema
        { rpc := method.rpc, input := method.input, disposition := method.disposition,
          effect := method.effect, requirements := method.requirements, address := method.address,
          batch := method.batch, item_filter := method.item_filter,
          server_streaming := method.server_streaming, writer := method.writer }
        { nodes := v1, root := i } rows work task)) :
    Total (request.json.decode schema method bytes) := by
  apply RequestTotalLaws.json_decode_total schema method bytes hparse
  intro v1 i rows work idx
  exact json_decode_loop_total schema method.rpc method.input method.disposition method.effect
    method.requirements method.address method.batch method.item_filter method.server_streaming
    method.writer v1 i (fun rows work task => hTask v1 i rows work task) rows work idx

-- ---------------------------------------------------------------------------
-- Item vector growth and writer-selection decomposition

theorem push_bound {α : Type} (v : alloc.vec.Vec α) (x : α)
    (h : v.val.length + 1 < UScalarTy.Usize.size) :
    (v.val ++ [x]).length < UScalarTy.Usize.size := by
  simpa [List.length_append, List.length_cons, List.length_nil] using h

theorem ensure_item_loop_total
    (items : alloc.vec.Vec request.Item) (index : Std.Usize)
    (cur : Std.Usize) (hlen : items.val.length = cur.val)
    (hcap : index.val + 1 < UScalarTy.Usize.size) :
    Total (request.ensure_item_loop items index cur) := by
  classical
  let stateTy := alloc.vec.Vec request.Item × Std.Usize
  let body : stateTy → Result (ControlFlow stateTy (alloc.vec.Vec request.Item)) :=
    fun x => request.ensure_item_loop.body index x.1 x.2
  let Inv : stateTy → Prop := fun x =>
    x.1.val.length = x.2.val ∧ index.val + 1 < UScalarTy.Usize.size
  let rank : stateTy → Nat := fun x => index.val + 1 - x.2.val
  have hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y := by
    intro x hx y hbody
    dsimp [body] at hbody
    unfold request.ensure_item_loop.body at hbody
    by_cases hle : x.2 ≤ index
    case neg =>
      rw [ite_eq_right hle] at hbody
      simp at hbody
    case pos =>
      rw [ite_eq_left hle] at hbody
      have hlenx : x.1.val.length = x.2.val := hx.1
      have hroom : x.2.val + 1 < UScalarTy.Usize.size := by
        have hxle : x.2.val ≤ index.val := hle
        omega
      let nextItem : request.Item :=
        { checks := alloc.vec.Vec.new request.Check,
          address := request.Address.Unbound, invalid := false }
      have hpush : alloc.vec.Vec.push x.1 nextItem =
          .ok ⟨x.1.val ++ [nextItem], push_bound x.1 nextItem (by rw [hlenx]; exact hroom)⟩ :=
        alloc.vec.Vec.push_of_lt x.1 nextItem (by rw [hlenx]; exact hroom)
      rw [hpush] at hbody
      simp only [bind_ok] at hbody
      have hroomCur : x.2.val + 1 < UScalarTy.Usize.size := hroom
      rw [UScalar.add_of_lt x.2 (⟨1, by decide⟩ : Std.Usize) hroomCur] at hbody
      simp only [bind_ok] at hbody
      injection hbody with hcontEq
      injection hcontEq with hy
      have hy1 : y.1.val.length = y.2.val := by
        cases hy
        simp [hlenx]
      have hy2 : index.val + 1 < UScalarTy.Usize.size := hx.2
      exact ⟨hy1, hy2⟩
  have hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x := by
    intro x hx
    simp only [LoopBound.steps]
    dsimp [rank]
    have hcap' : index.val + 1 < 18446744073709551616 := by
      simpa [usize_size] using hx.2
    have hxlt := x.2.bound
    rw [usize_size] at hxlt
    omega
  have hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow := by
    intro x hx
    dsimp [body]
    unfold request.ensure_item_loop.body
    by_cases hle : x.2 ≤ index
    case neg =>
      rw [ite_eq_right hle]
      exact ⟨_, rfl⟩
    case pos =>
      rw [ite_eq_left hle]
      have hlenx : x.1.val.length = x.2.val := hx.1
      have hxle : x.2.val ≤ index.val := hle
      have hroom : x.2.val + 1 < UScalarTy.Usize.size := by
        have hcap' : index.val + 1 < UScalarTy.Usize.size := hx.2
        omega
      let nextItem : request.Item :=
        { checks := alloc.vec.Vec.new request.Check,
          address := request.Address.Unbound, invalid := false }
      have hpush : alloc.vec.Vec.push x.1 nextItem =
          .ok ⟨x.1.val ++ [nextItem], push_bound x.1 nextItem (by rw [hlenx]; exact hroom)⟩ :=
        alloc.vec.Vec.push_of_lt x.1 nextItem (by rw [hlenx]; exact hroom)
      rw [hpush]
      simp only [bind_ok]
      rw [UScalar.add_of_lt x.2 (⟨1, by decide⟩ : Std.Usize) hroom]
      exact ⟨_, rfl⟩
  have hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x := by
    intro x y hx hbodyEq
    dsimp [body] at hbodyEq
    unfold request.ensure_item_loop.body at hbodyEq
    by_cases hle : x.2 ≤ index
    case neg =>
      rw [ite_eq_right hle] at hbodyEq
      simp at hbodyEq
    case pos =>
      rw [ite_eq_left hle] at hbodyEq
      have hlenx : x.1.val.length = x.2.val := hx.1
      have hxle : x.2.val ≤ index.val := hle
      have hroom : x.2.val + 1 < UScalarTy.Usize.size := by
        have hcap' : index.val + 1 < UScalarTy.Usize.size := hx.2
        omega
      let nextItem : request.Item :=
        { checks := alloc.vec.Vec.new request.Check,
          address := request.Address.Unbound, invalid := false }
      have hpush : alloc.vec.Vec.push x.1 nextItem =
          .ok ⟨x.1.val ++ [nextItem], push_bound x.1 nextItem (by rw [hlenx]; exact hroom)⟩ :=
        alloc.vec.Vec.push_of_lt x.1 nextItem (by rw [hlenx]; exact hroom)
      rw [hpush] at hbodyEq
      simp only [bind_ok] at hbodyEq
      rw [UScalar.add_of_lt x.2 (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
      simp only [bind_ok] at hbodyEq
      injection hbodyEq with hcontEq
      injection hcontEq with hy
      have hyval : y.2.val = x.2.val + 1 := by
        cases hy
        rfl
      dsimp [rank]
      have hle' : x.2.val ≤ index.val := hle
      omega
  have hmain := RequestTotalLaws.loop_total_of_invariant body Inv rank hInv hfit hbody hrank
    (items, cur) ⟨hlen, hcap⟩
  exact hmain

theorem ensure_item_total (items : alloc.vec.Vec request.Item) (index : Std.Usize)
    (hcap : index.val + 1 < UScalarTy.Usize.size) :
    Total (request.ensure_item items index) := by
  unfold request.ensure_item
  dsimp only
  obtain ⟨items1, hitems1⟩ :=
    ensure_item_loop_total items index (alloc.vec.Vec.len items) rfl hcap
  rw [hitems1]
  simp only [bind_ok]
  exact total_ok (true, items1)

theorem writer_selection_total
    (message : request.Message) (method : descriptor.Method)
    (writer : guards.Writer) (index : Std.Usize)
    (hResource : ∀ (writer : guards.Writer) (index : Std.Usize),
      Total (request.resource_row message writer index))
    (hMask : ∀ (writer : guards.Writer) (index : Std.Usize),
      Total (request.writer_mask message method writer index))
    (hUpsert : ∀ (writer : guards.Writer) (index : Std.Usize),
      Total (request.writer_upsert message method writer index))
    (hCollect : ∀ (row : Std.Usize) (writer : guards.Writer)
        (out : alloc.vec.Vec name.Text),
      Total (request.collect_populated message row writer out)) :
    Total (request.writer_selection message method writer index) := by
  unfold request.writer_selection
  obtain ⟨o, ho⟩ := hResource writer index
  rw [ho]
  simp only [bind_ok]
  cases o with
  | none =>
    dsimp only
    obtain ⟨o1, ho1⟩ := hMask writer index
    rw [ho1]
    simp only [bind_ok]
    obtain ⟨b, hb⟩ := hUpsert writer index
    rw [hb]
    simp only [bind_ok]
    exact total_ok _
  | some row_index =>
    dsimp only
    obtain ⟨populated, hpop⟩ := hCollect row_index writer (alloc.vec.Vec.new name.Text)
    rw [hpop]
    simp only [bind_ok]
    obtain ⟨o1, ho1⟩ := hMask writer index
    rw [ho1]
    simp only [bind_ok]
    obtain ⟨b, hb⟩ := hUpsert writer index
    rw [hb]
    simp only [bind_ok]
    exact total_ok _

-- ---------------------------------------------------------------------------
-- Exact one-step decoder branch laws

theorem loop_eq_ok_of_body_done {α β : Type} [LoopBound α]
    (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (hstep : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  unfold loop
  cases h : LoopBound.steps x with
  | zero => omega
  | succ n =>
    simp only [iterate, hstep]

theorem binary_decode_loop_steps_pos (decoder : request.binary.Decoder) (offset : Std.Usize) :
    0 < LoopBound.steps (decoder, offset) := by
  simp only [LoopBound.steps]
  have h := offset.bound
  rw [usize_size] at h ⊢
  omega

theorem binary_decode_loop_body_frames_empty (schema : descriptor.schema.Schema)
    (t t1 : name.Text) (d : descriptor.Disposition) (me : descriptor.MethodEffect)
    (v : alloc.vec.Vec descriptor.Requirement) (o : Option descriptor.Address)
    (o1 : Option descriptor.Batch) (o2 : Option descriptor.Permission) (b : Bool)
    (o3 : Option guards.Writer) (bytes : Slice Std.U8)
    (decoder : request.binary.Decoder) (offset : Std.Usize)
    (hempty : decoder.frames.val = []) :
    request.binary.decode_loop.body schema t t1 d me v o o1 o2 b o3 bytes decoder offset =
      .ok (.done (.Ok { rows := decoder.rows })) := by
  unfold request.binary.decode_loop.body
  dsimp only
  have his : alloc.vec.Vec.is_empty decoder.frames = .ok true := by
    simp [alloc.vec.Vec.is_empty, hempty]
  rw [his]
  simp only [bind_ok, ite_true]

theorem binary_decode_loop_frames_empty (schema : descriptor.schema.Schema)
    (t t1 : name.Text) (d : descriptor.Disposition) (me : descriptor.MethodEffect)
    (v : alloc.vec.Vec descriptor.Requirement) (o : Option descriptor.Address)
    (o1 : Option descriptor.Batch) (o2 : Option descriptor.Permission) (b : Bool)
    (o3 : Option guards.Writer) (bytes : Slice Std.U8)
    (decoder : request.binary.Decoder) (offset : Std.Usize)
    (hempty : decoder.frames.val = []) :
    request.binary.decode_loop schema t t1 d me v o o1 o2 b o3 bytes decoder offset =
      .ok (.Ok { rows := decoder.rows }) := by
  apply loop_eq_ok_of_body_done
  · exact binary_decode_loop_body_frames_empty schema t t1 d me v o o1 o2 b o3 bytes decoder offset hempty
  · exact binary_decode_loop_steps_pos decoder offset

theorem binary_decode_loop_body_malformed
    (schema : descriptor.schema.Schema)
    (t t1 : name.Text) (d : descriptor.Disposition) (me : descriptor.MethodEffect)
    (v : alloc.vec.Vec descriptor.Requirement) (o : Option descriptor.Address)
    (o1 : Option descriptor.Batch) (o2 : Option descriptor.Permission) (b : Bool)
    (o3 : Option guards.Writer) (bytes : Slice Std.U8)
    (decoder : request.binary.Decoder) (offset : Std.Usize)
    (frame : request.binary.Frame)
    (hne : decoder.frames.val ≠ [])
    (hlast : decoder.frames.val[decoder.frames.val.length - 1]'(by
      have hpos : 0 < decoder.frames.val.length := List.length_pos_iff.mpr hne
      omega) = frame)
    (hoff : offset = frame.end)
    (hdelim : frame.delimiter ≠ (⟨0, by decide⟩ : Std.U32)) :
    request.binary.decode_loop.body schema t t1 d me v o o1 o2 b o3 bytes decoder offset =
      .ok (.done (.Err .Malformed)) := by
  classical
  unfold request.binary.decode_loop.body
  dsimp only
  have his : alloc.vec.Vec.is_empty decoder.frames = .ok false := by
    have hlen : 0 < decoder.frames.val.length := List.length_pos_iff.mpr hne
    exact alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr (by simpa [alloc.vec.Vec.len] using hlen)
  rw [his]
  simp only [bind_ok, Bool.false_eq_true, ite_false]
  have hpos : 0 < decoder.frames.val.length := List.length_pos_iff.mpr hne
  have hroom : (⟨1, by decide⟩ : Std.Usize).val ≤ (alloc.vec.Vec.len decoder.frames).val := by
    simp only [alloc.vec.Vec.len_val]
    omega
  have hsub : (alloc.vec.Vec.len decoder.frames - (⟨1, by decide⟩ : Std.Usize)) =
      Result.ok ⟨decoder.frames.val.length - 1, by
        have hb := decoder.frames.bound
        have hp : 0 < decoder.frames.val.length := List.length_pos_iff.mpr hne
        rw [usize_size] at hb ⊢
        omega⟩ := by
    have h := UScalar.sub_of_le (alloc.vec.Vec.len decoder.frames)
      (⟨1, by decide⟩ : Std.Usize) hroom
    exact h
  rw [hsub]
  simp only [bind_ok]
  have hidx : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice request.binary.Frame) decoder.frames
      (⟨decoder.frames.val.length - 1, by
        have hb := decoder.frames.bound
        have hp : 0 < decoder.frames.val.length := List.length_pos_iff.mpr hne
        rw [usize_size] at hb ⊢
        omega⟩ : Std.Usize) = .ok frame := by
    have h := vec_index_of_lt decoder.frames
      (⟨decoder.frames.val.length - 1, by
        have hb := decoder.frames.bound
        have hp : 0 < decoder.frames.val.length := List.length_pos_iff.mpr hne
        rw [usize_size] at hb ⊢
        omega⟩ : Std.Usize) (by
          have hp : 0 < decoder.frames.val.length := List.length_pos_iff.mpr hne
          change decoder.frames.val.length - 1 < decoder.frames.val.length
          omega)
    simpa [hlast] using h
  rw [hidx]
  simp only [bind_ok]
  rw [show offset = frame.end from hoff]
  simp only [ite_true]
  have hbne : (frame.delimiter != (⟨0, by decide⟩ : Std.U32)) = true := by
    simp [bne_iff_ne, hdelim]
  rw [hbne]
  simp only [ite_true]

theorem binary_decode_loop_malformed
    (schema : descriptor.schema.Schema)
    (t t1 : name.Text) (d : descriptor.Disposition) (me : descriptor.MethodEffect)
    (v : alloc.vec.Vec descriptor.Requirement) (o : Option descriptor.Address)
    (o1 : Option descriptor.Batch) (o2 : Option descriptor.Permission) (b : Bool)
    (o3 : Option guards.Writer) (bytes : Slice Std.U8)
    (decoder : request.binary.Decoder) (offset : Std.Usize)
    (frame : request.binary.Frame)
    (hne : decoder.frames.val ≠ [])
    (hlast : decoder.frames.val[decoder.frames.val.length - 1]'(by
      have hpos : 0 < decoder.frames.val.length := List.length_pos_iff.mpr hne
      omega) = frame)
    (hoff : offset = frame.end)
    (hdelim : frame.delimiter ≠ (⟨0, by decide⟩ : Std.U32)) :
    request.binary.decode_loop schema t t1 d me v o o1 o2 b o3 bytes decoder offset =
      .ok (.Err .Malformed) := by
  apply loop_eq_ok_of_body_done
  · exact binary_decode_loop_body_malformed schema t t1 d me v o o1 o2 b o3 bytes
      decoder offset frame hne hlast hoff hdelim
  · exact binary_decode_loop_steps_pos decoder offset

theorem json_decode_loop_body_empty_work
    (schema : descriptor.schema.Schema)
    (t t1 : name.Text) (d : descriptor.Disposition) (me : descriptor.MethodEffect)
    (v : alloc.vec.Vec descriptor.Requirement) (o : Option descriptor.Address)
    (o1 : Option descriptor.Batch) (o2 : Option descriptor.Permission) (b : Bool)
    (o3 : Option guards.Writer) (v1 : alloc.vec.Vec json.Value) (i : Std.Usize)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
    (idx : Std.Usize) (hempty : work.val = []) :
    request.json.decode_loop.body schema t t1 d me v o o1 o2 b o3 v1 i rows work idx =
      .ok (.done (.Ok { rows := rows })) := by
  unfold request.json.decode_loop.body
  dsimp only
  have hcond : ¬ idx < alloc.vec.Vec.len work := by
    intro h
    have hv : idx.val < work.val.length := h
    simp [hempty] at hv
  rw [ite_eq_right hcond]

theorem json_decode_loop_steps_pos (rows : alloc.vec.Vec request.Row)
    (work : alloc.vec.Vec request.json.Task) (idx : Std.Usize) :
    0 < LoopBound.steps (rows, work, idx) := by
  simp only [LoopBound.steps]
  have h := idx.bound
  rw [usize_size] at h ⊢
  omega

theorem json_decode_loop_empty_work
    (schema : descriptor.schema.Schema)
    (t t1 : name.Text) (d : descriptor.Disposition) (me : descriptor.MethodEffect)
    (v : alloc.vec.Vec descriptor.Requirement) (o : Option descriptor.Address)
    (o1 : Option descriptor.Batch) (o2 : Option descriptor.Permission) (b : Bool)
    (o3 : Option guards.Writer) (v1 : alloc.vec.Vec json.Value) (i : Std.Usize)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
    (idx : Std.Usize) (hempty : work.val = []) :
    request.json.decode_loop schema t t1 d me v o o1 o2 b o3 v1 i rows work idx =
      .ok (.Ok { rows := rows }) := by
  unfold request.json.decode_loop
  apply loop_eq_ok_of_body_done
  · exact json_decode_loop_body_empty_work schema t t1 d me v o o1 o2 b o3 v1 i
      rows work idx hempty
  · exact json_decode_loop_steps_pos rows work idx
