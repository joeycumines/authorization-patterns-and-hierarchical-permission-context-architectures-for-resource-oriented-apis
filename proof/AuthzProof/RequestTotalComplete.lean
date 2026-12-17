module
public import AuthzProof.RequestInnerLaws
public import AuthzProof.RequestShape
public import AuthzProof.Frame

/-! Complete totality laws for request decoding and binding. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open AuthzProof.RequestTotalLaws
open AuthzProof.RequestInnerLaws

namespace AuthzProof.RequestTotalComplete

set_option maxHeartbeats 4000000

theorem total_of_eq_ok' {α : Type} {r : Result α} {a : α} (h : r = .ok a) : Total r :=
  ⟨a, h⟩

theorem usize_add_one_succ (i : Std.Usize) (h : i.val + 1 < UScalarTy.Usize.size) :
    ∃ next : Std.Usize,
      i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next ∧ next.val = i.val + 1 := by
  let next : Std.Usize := ⟨i.val + 1, h⟩
  refine ⟨next, ?_, rfl⟩
  exact UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) h

theorem usize_add_val_ok (a b : Std.Usize) (h : a.val + b.val < UScalarTy.Usize.size) :
    ∃ next : Std.Usize, a + b = Result.ok next ∧ next.val = a.val + b.val :=
  ⟨⟨a.val + b.val, h⟩, UScalar.add_of_lt a b h, rfl⟩

-- ---------------------------------------------------------------------------
-- Wire primitives (reuse exact totality laws, expose exact refusal branches)

theorem wire_decode_too_large_complete (input : Slice Std.U8) (frame : wire.Frame)
    (h : AuthzProof.Frame.limit frame < input.val.length) :
    wire.decode input frame = .ok (.Err .TooLarge) := by
  cases frame <;> simp only [AuthzProof.Frame.limit] at h
  · unfold wire.decode
    change (_ : Result (core.result.Result (alloc.vec.Vec wire.Field) wire.Error)) = _
    simp only [bind_ok]
    have hgt : Slice.len input > (⟨16777216, by decide⟩ : Std.Usize) := h
    rw [ite_eq_left hgt]
  · unfold wire.decode
    simp only [bind_ok]
    have hgt : Slice.len input > (⟨4194304, by decide⟩ : Std.Usize) := h
    rw [ite_eq_left hgt]

theorem wire_decode_total_complete (input : Slice Std.U8) (frame : wire.Frame) :
    Total (wire.decode input frame) := by
  obtain ⟨_, h, _⟩ := AuthzProof.Frame.total input frame
  exact ⟨_, h⟩

theorem wire_field_total_complete (input : Slice Std.U8) :
    Total (wire.field input) := by
  obtain ⟨_, h, _⟩ := AuthzProof.Field.total input
  exact ⟨_, h⟩

theorem wire_varint_total_complete (input : Slice Std.U8) :
    Total (wire.varint input) := by
  obtain ⟨_, h, _⟩ := AuthzProof.Varint.total input
  exact ⟨_, h⟩

theorem wire_tag_total_complete (input : Slice Std.U8) :
    Total (wire.tag input) := by
  obtain ⟨_, h, _⟩ := AuthzProof.Field.tag_total input
  exact ⟨_, h⟩

theorem wire_length_total_complete (input : Slice Std.U8) :
    Total (wire.length input) := by
  obtain ⟨_, h, _⟩ := AuthzProof.Field.length_total input
  exact ⟨_, h⟩

theorem wire_varint_ok_pos_bound (input : Slice Std.U8) {n : Std.Usize} {v : Std.U64}
    (h : wire.varint input = .ok (.Ok (n, v))) :
    0 < n.val ∧ n.val ≤ input.val.length := by
  have hm : AuthzProof.Varint.Spelling 0 input.val (.Ok (n.val, v.val)) :=
    (AuthzProof.Varint.exact_result input (.Ok (n, v))).mp h
  exact ⟨(AuthzProof.Varint.Spelling.consumption (p := 0) hm (by decide)).1,
    (AuthzProof.Varint.Spelling.consumption (p := 0) hm (by decide)).2.1⟩

theorem wire_varint_ok_bound (input : Slice Std.U8) {n : Std.Usize} {v : Std.U64}
    (h : wire.varint input = .ok (.Ok (n, v))) : n.val ≤ input.val.length :=
  (wire_varint_ok_pos_bound input h).2

theorem wire_tag_ok_props (input : Slice Std.U8) {head : Std.Usize} {tag : Std.U64}
    (h : wire.tag input = .ok (.Ok (head, tag))) :
    head.val ≤ input.val.length ∧ head.val ≤ 5 ∧ 8 ≤ tag.val ∧ tag.val < 4294967296 := by
  have ht : AuthzProof.Field.Tag input.val (.Ok (head, tag)) :=
    (AuthzProof.Field.tag_iff input (.Ok (head, tag))).mp h
  cases ht with
  | valid spelling header =>
    have hc := AuthzProof.Varint.Spelling.consumption (p := 0) spelling (by decide)
    exact ⟨hc.2.1, header.1, header.2.1, header.2.2⟩

theorem wire_length_ok_props (input : Slice Std.U8) {n len : Std.Usize}
    (h : wire.length input = .ok (.Ok (n, len))) :
    n.val ≤ input.val.length ∧ n.val + len.val ≤ input.val.length := by
  have ht : AuthzProof.Field.Length input.val (.Ok (n, len)) :=
    (AuthzProof.Field.length_iff input (.Ok (n, len))).mp h
  cases ht with
  | valid spelling room =>
    have hc := AuthzProof.Varint.Spelling.consumption (p := 0) spelling (by decide)
    exact ⟨hc.2.1, room⟩

theorem wire_fixed_ok_bound (input : Slice Std.U8) (width : Std.Usize) (small : width.val ≤ 8)
    {value : Std.U64} (h : wire.fixed input width = .ok (.Ok value)) :
    width.val ≤ input.val.length := by
  have hm : AuthzProof.Fixed.Meaning input.val width.val (.Ok value) :=
    (AuthzProof.Fixed.exact_result input width small (.Ok value)).mp h
  exact hm.1

private theorem u64_div2_branch_total (n c : Std.U64) (hfit : n.val / 2 ≤ c.val) :
    Total (do
      let i ← n % (⟨2, by decide⟩ : Std.U64)
      if i = (⟨0, by decide⟩ : Std.U64)
      then n / (⟨2, by decide⟩ : Std.U64)
      else do
        let i1 ← lift c
        let i2 ← n / (⟨2, by decide⟩ : Std.U64)
        i1 - i2) := by
  let m : Std.U64 := ⟨n.val % 2, Nat.lt_of_le_of_lt (Nat.mod_le ..) n.bound⟩
  have hm : n % (⟨2, by decide⟩ : Std.U64) = Result.ok m :=
    UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
  have hdiv : n / (⟨2, by decide⟩ : Std.U64) = Result.ok ⟨n.val / 2,
      Nat.lt_of_le_of_lt (Nat.div_le_self ..) n.bound⟩ :=
    UScalar.div_of_ne_zero n (⟨2, by decide⟩ : Std.U64) (by decide)
  rw [hm]
  simp only [bind_ok]
  by_cases hm0 : m = (⟨0, by decide⟩ : Std.U64)
  · simp only [hm0, ite_true]
    rw [hdiv]
    exact ⟨_, rfl⟩
  · simp only [hm0, ite_false]
    rw [hdiv]
    simp only [bind_ok]
    have hle : n.val / 2 ≤ c.val := hfit
    exact ⟨_, UScalar.sub_of_le c ⟨n.val / 2,
      Nat.lt_of_le_of_lt (Nat.div_le_self ..) n.bound⟩ hle⟩

theorem binary_normalized_total (kind : Std.U8) (raw : Std.U64) :
    Total (request.binary.normalized kind raw) := by
  classical
  rcases kind with ⟨k, hk⟩
  by_cases h5 : k = 5
  · subst k
    unfold request.binary.normalized
    simp only [bind_ok]
    exact ⟨_, rfl⟩
  by_cases h13 : k = 13
  · subst k
    unfold request.binary.normalized
    simp only [bind_ok]
    exact ⟨_, rfl⟩
  by_cases h14 : k = 14
  · subst k
    unfold request.binary.normalized
    simp only [bind_ok]
    exact ⟨_, rfl⟩
  by_cases h17 : k = 17
  · subst k
    unfold request.binary.normalized
    simp only [bind_ok]
    let n : Std.U64 := UScalar.cast .U64 (UScalar.cast .U32 raw)
    have hnDef : n = UScalar.cast .U64 (UScalar.cast .U32 raw) := rfl
    have hnBound : n.val ≤ 4294967295 := by
      rw [hnDef, UScalar.cast_val_of_bits_le _ (by decide), UScalar.cast_val]
      change raw.val % 4294967296 ≤ 4294967295
      have hlt := Nat.mod_lt raw.val (show 0 < 4294967296 by decide)
      omega
    have hcVal : (UScalar.cast .U64 core.num.U32.MAX).val = 4294967295 := by
      rw [UScalar.cast_val_of_bits_le _ (by decide)]
      rfl
    change Total (do
      let i ← n % (⟨2, by decide⟩ : Std.U64)
      if i = (⟨0, by decide⟩ : Std.U64)
      then n / (⟨2, by decide⟩ : Std.U64)
      else do
        let i1 ← lift (UScalar.cast .U64 core.num.U32.MAX)
        let i2 ← n / (⟨2, by decide⟩ : Std.U64)
        i1 - i2)
    exact u64_div2_branch_total n (UScalar.cast .U64 core.num.U32.MAX) (by rw [hcVal]; omega)
  by_cases h8 : k = 8
  · subst k
    unfold request.binary.normalized
    simp only [bind_ok]
    exact ⟨_, rfl⟩
  by_cases h18 : k = 18
  · subst k
    unfold request.binary.normalized
    simp only [bind_ok]
    let n : Std.U64 := raw
    have hcVal : core.num.U64.MAX.val = 18446744073709551615 := rfl
    change Total (do
      let i ← n % (⟨2, by decide⟩ : Std.U64)
      if i = (⟨0, by decide⟩ : Std.U64)
      then n / (⟨2, by decide⟩ : Std.U64)
      else do
        let i1 ← n / (⟨2, by decide⟩ : Std.U64)
        core.num.U64.MAX - i1)
    let m : Std.U64 := ⟨n.val % 2, Nat.lt_of_le_of_lt (Nat.mod_le ..) n.bound⟩
    have hm : n % (⟨2, by decide⟩ : Std.U64) = Result.ok m :=
      UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
    have hdiv : n / (⟨2, by decide⟩ : Std.U64) = Result.ok ⟨n.val / 2,
        Nat.lt_of_le_of_lt (Nat.div_le_self ..) n.bound⟩ :=
      UScalar.div_of_ne_zero n (⟨2, by decide⟩ : Std.U64) (by decide)
    rw [hm]
    simp only [bind_ok]
    by_cases hm0 : m = (⟨0, by decide⟩ : Std.U64)
    · simp only [hm0, ite_true]
      rw [hdiv]
      exact ⟨_, rfl⟩
    · simp only [hm0, ite_false]
      rw [hdiv]
      simp only [bind_ok]
      have hfit : n.val / 2 ≤ core.num.U64.MAX.val := by
        rw [hcVal]
        have hb := n.bound
        change n.val < 18446744073709551616 at hb
        omega
      exact ⟨_, UScalar.sub_of_le core.num.U64.MAX
        ⟨n.val / 2, Nat.lt_of_le_of_lt (Nat.div_le_self ..) n.bound⟩ hfit⟩
  · unfold request.binary.normalized
    split
    · rename_i bound heq
      exact False.elim (h8 (congrArg UScalar.val heq))
    · rename_i bound heq
      exact False.elim (h17 (congrArg UScalar.val heq))
    · rename_i bound heq
      exact False.elim (h18 (congrArg UScalar.val heq))
    · split
      · rename_i bound heq
        exact False.elim (h5 (congrArg UScalar.val heq))
      · rename_i bound heq
        exact False.elim (h13 (congrArg UScalar.val heq))
      · rename_i bound heq
        exact False.elim (h14 (congrArg UScalar.val heq))
      · rename_i bound heq
        exact False.elim (h17 (congrArg UScalar.val heq))
      · simp only [bind_ok]
        exact ⟨raw, rfl⟩

-- ---------------------------------------------------------------------------
-- Weighted row/decoder bounds used by the binary decoder

private theorem list_mem_le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp only [List.sum_cons]; omega
    · have := ih ht; simp only [List.sum_cons]; omega

def fieldWeight (f : request.Field) : Nat :=
  f.values.val.length + f.occurrences.val

def rowWeight (r : request.Row) : Nat :=
  r.fields.val.length + (r.fields.val.map fieldWeight).sum

def rowsWeight (rows : alloc.vec.Vec request.Row) : Nat :=
  rows.val.length + (rows.val.map rowWeight).sum

def decoderWeight (d : request.binary.Decoder) : Nat :=
  rowsWeight d.rows + d.frames.val.length

def ValueChildBound (n : Nat) (v : request.Value) : Prop :=
  match v with
  | request.Value.Message child => child.val < n
  | _ => True

def ValuesChildBound (n : Nat) (values : alloc.vec.Vec request.Value) : Prop :=
  ∀ v ∈ values.val, ValueChildBound n v

def RowChildren (n : Nat) (row : request.Row) : Prop :=
  ∀ f ∈ row.fields.val, ValuesChildBound n f.values

private theorem list_map_sum_set_le_add {α : Type} (f : α → Nat)
    (l : List α) (i : Nat) (x : α) (h : i < l.length)
    (hx : f x ≤ f (l[i]'h) + 1) :
    ((l.set i x).map f).sum ≤ (l.map f).sum + 1 := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero =>
      have hx0 : f x ≤ f a + 1 := by simpa using hx
      simp only [List.set, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.set, List.map_cons, List.sum_cons]
      have hi : i < t.length := Nat.succ_lt_succ_iff.mp h
      have hx' : f x ≤ f (t[i]'hi) + 1 := by
        have h' := hx
        simp only [List.getElem_cons_succ] at h'
        exact h'
      have hle := ih i hi hx'
      omega

private theorem list_map_sum_set_le {α : Type} (f : α → Nat)
    (l : List α) (i : Nat) (x : α) (h : i < l.length)
    (hx : f x ≤ f (l[i]'h)) :
    ((l.set i x).map f).sum ≤ (l.map f).sum := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero =>
      have hx0 : f x ≤ f a := by simpa using hx
      simp only [List.set, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.set, List.map_cons, List.sum_cons]
      have hi : i < t.length := Nat.succ_lt_succ_iff.mp h
      have hx' : f x ≤ f (t[i]'hi) := by
        have h' := hx
        simp only [List.getElem_cons_succ] at h'
        exact h'
      have hle := ih i hi hx'
      omega

private theorem fieldWeight_le_rowWeight {r : request.Row} {f : request.Field}
    (hf : f ∈ r.fields.val) : fieldWeight f ≤ rowWeight r := by
  unfold rowWeight
  have hmem : fieldWeight f ∈ r.fields.val.map fieldWeight :=
    List.mem_map.mpr ⟨f, hf, rfl⟩
  have := list_mem_le_sum hmem
  omega

private theorem field_values_len_le_rowWeight {r : request.Row} {f : request.Field}
    (hf : f ∈ r.fields.val) : f.values.val.length ≤ rowWeight r := by
  have h := fieldWeight_le_rowWeight hf
  unfold fieldWeight at h
  omega

private theorem field_occ_le_rowWeight {r : request.Row} {f : request.Field}
    (hf : f ∈ r.fields.val) : f.occurrences.val ≤ rowWeight r := by
  have h := fieldWeight_le_rowWeight hf
  unfold fieldWeight at h
  omega

private theorem rowWeight_le_rowsWeight {rows : alloc.vec.Vec request.Row} {r : request.Row}
    (hr : r ∈ rows.val) : rowWeight r ≤ rowsWeight rows := by
  unfold rowsWeight
  have hmem : rowWeight r ∈ rows.val.map rowWeight :=
    List.mem_map.mpr ⟨r, hr, rfl⟩
  have := list_mem_le_sum hmem
  omega

private theorem rowsWeight_le_decoderWeight (d : request.binary.Decoder) :
    rowsWeight d.rows ≤ decoderWeight d := by
  unfold decoderWeight; omega

private theorem vec_index_mut_of_lt {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      Result.ok (v.val[i.val]'h, v.set i) := by
  simpa [alloc.vec.Vec.index_mut, alloc.vec.Vec.deref,
    core.slice.index.SliceIndexUsizeSlice] using
    (Slice.index_mut_usize_of_lt v.deref i h)

private theorem rowWeight_set_field_le_add (r : request.Row) (i : Std.Usize)
    (h : i.val < r.fields.val.length) (f : request.Field)
    (hf : fieldWeight f ≤ fieldWeight (r.fields.val[i.val]'h) + 1) :
    rowWeight { r with fields := r.fields.set i f } ≤ rowWeight r + 1 := by
  unfold rowWeight
  simp only [Slice.set]
  have hlen : (r.fields.val.set i.val f).length = r.fields.val.length := List.length_set
  have hsum := list_map_sum_set_le_add fieldWeight r.fields.val i.val f h hf
  rw [hlen]
  omega

private theorem rowWeight_set_field_le (r : request.Row) (i : Std.Usize)
    (h : i.val < r.fields.val.length) (f : request.Field)
    (hf : fieldWeight f ≤ fieldWeight (r.fields.val[i.val]'h)) :
    rowWeight { r with fields := r.fields.set i f } ≤ rowWeight r := by
  unfold rowWeight
  simp only [Slice.set]
  have hlen : (r.fields.val.set i.val f).length = r.fields.val.length := List.length_set
  have hsum := list_map_sum_set_le fieldWeight r.fields.val i.val f h hf
  rw [hlen]
  omega

private theorem option_text_clone_total (o : Option name.Text) :
    Total (core.option.Option.clone name.Text.Insts.CoreCloneClone o) := by
  cases o with
  | none => exact ⟨none, rfl⟩
  | some t =>
    simp only [core.option.Option.clone]
    rw [AuthzProof.textClone t]
    exact ⟨some t, rfl⟩

private theorem vec_set_get_eq {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    v.set i (v.val[i.val]'h) = v := by
  apply Slice.val_inj
  simp [Slice.set, List.set_getElem_self h]

theorem binary_row_empty_spec :
    ∃ r : request.Row, request.binary.Row.empty = .ok r ∧
      r.fields.val = [] ∧ r.unknown = false ∧ rowWeight r = 0 := by
  refine ⟨{ fields := alloc.vec.Vec.new request.Field, unknown := false }, rfl, rfl, rfl, ?_⟩
  simp [rowWeight]

private theorem mem_list_set' {α : Type} {l : List α} {i : Nat} {x y : α}
    (h : y ∈ l.set i x) : y = x ∨ y ∈ l := by
  rw [List.mem_iff_getElem] at h
  obtain ⟨j, hj, hget⟩ := h
  rw [List.length_set] at hj
  rw [List.getElem_set (by rw [List.length_set]; exact hj)] at hget
  by_cases hij : i = j
  · rw [show (if i = j then x else l[j]) = x from by simp [hij]] at hget
    exact .inl hget.symm
  · rw [show (if i = j then x else l[j]) = l[j] from by simp [hij]] at hget
    exact .inr (List.mem_iff_getElem.mpr ⟨j, hj, hget⟩)

private theorem row_children_set_field {n : Nat} {row : request.Row}
    (h : RowChildren n row) (i : Std.Usize) (f : request.Field)
    (hf : ValuesChildBound n f.values) :
    RowChildren n { row with fields := row.fields.set i f } := by
  intro g hg
  have hgset : g ∈ row.fields.val.set i.val f := hg
  rcases mem_list_set' hgset with rfl | hold
  · exact hf
  · exact h g hold

private theorem values_children_empty (n : Nat) :
    ValuesChildBound n (alloc.vec.Vec.new request.Value) := by
  intro v hv
  simp [alloc.vec.Vec.new] at hv

private theorem value_child_word (n : Nat) (x : Std.U64) :
    ValueChildBound n (request.Value.Word x) := trivial

private theorem value_child_bytes (n : Nat) (b : Slice Std.U8) :
    ValueChildBound n (request.Value.Bytes b) := trivial

private theorem values_children_congr {n : Nat} {a b : alloc.vec.Vec request.Value}
    (heq : a.val = b.val) (h : ValuesChildBound n a) : ValuesChildBound n b := by
  intro v hv
  have hv' : v ∈ a.val := by rw [heq]; exact hv
  exact h v hv'
private theorem clear_siblings_step_spec
    (n : Nat) (base : request.Row) (selected : Std.Usize) (group : name.Text)
    (st : request.Row × Std.Usize)
    (_hi : st.2.val ≤ base.fields.val.length)
    (hlen : st.1.fields.val.length = base.fields.val.length)
    (hw : rowWeight st.1 ≤ rowWeight base)
    (hunknown : st.1.unknown = base.unknown)
    (hchild : RowChildren n st.1)
    (hsize : base.fields.val.length < UScalarTy.Usize.size) :
    ∃ flow, request.binary.Row.clear_siblings_loop.body selected group st.1 st.2 = .ok flow ∧
      match flow with
      | .cont next =>
          st.2.val < base.fields.val.length ∧
          next.2.val = st.2.val + 1 ∧
          next.2.val ≤ base.fields.val.length ∧
          next.1.fields.val.length = base.fields.val.length ∧
          rowWeight next.1 ≤ rowWeight base ∧
          next.1.unknown = base.unknown ∧
          RowChildren n next.1
      | .done res =>
          res.1.val.length = base.fields.val.length ∧
          rowWeight { fields := res.1, unknown := res.2 } ≤ rowWeight base ∧
          res.2 = base.unknown ∧
          RowChildren n { fields := res.1, unknown := res.2 } := by
  classical
  unfold request.binary.Row.clear_siblings_loop.body
  dsimp only
  by_cases hlt : st.2 < alloc.vec.Vec.len st.1.fields
  · rw [ite_eq_left hlt]
    have hltv : st.2.val < st.1.fields.val.length := hlt
    have hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice request.Field) st.1.fields st.2 =
        .ok (st.1.fields.val[st.2.val]'hltv) := vec_index_of_lt st.1.fields st.2 hltv
    rw [hidx]
    simp only [bind_ok]
    have hnextSafe : st.2.val + 1 < UScalarTy.Usize.size := by
      have := st.2.bound
      omega
    obtain ⟨nextU, hnextEq, hnextVal⟩ := usize_add_one_succ st.2 hnextSafe
    have hnextLe : nextU.val ≤ base.fields.val.length := by
      rw [hnextVal]; omega
    by_cases hsel : st.2 = selected
    · have hbne : (st.2 != selected) = false := by simp [hsel]
      simp only [hbne, Bool.false_eq_true, ite_false, hnextEq, bind_ok]
      refine ⟨.cont (st.1, nextU), rfl, ?_⟩
      exact ⟨by show st.2.val < base.fields.val.length; rw [← hlen]; exact hltv, hnextVal, hnextLe, hlen, hw, hunknown, hchild⟩
    · have hbne : (st.2 != selected) = true := by
        simpa [bne_iff_ne] using hsel
      simp only [hbne, ite_true]
      cases hone : (st.1.fields.val[st.2.val]'hltv).oneof with
      | none =>
        simp only [hnextEq, bind_ok]
        refine ⟨.cont (st.1, nextU), rfl, ?_⟩
        exact ⟨by show st.2.val < base.fields.val.length; rw [← hlen]; exact hltv, hnextVal, hnextLe, hlen, hw, hunknown, hchild⟩
      | some other =>
        dsimp only
        have heqTotal : Total (name.Text.Insts.CoreCmpPartialEqText.eq other group) :=
          ⟨decide (other = group), AuthzProof.textEquality other group⟩
        obtain ⟨bb, hbb⟩ := heqTotal
        rw [hbb]
        simp only [bind_ok]
        cases bb with
        | false =>
          simp only [Bool.false_eq_true, ite_false, hnextEq, bind_ok]
          refine ⟨.cont (st.1, nextU), rfl, ?_⟩
          exact ⟨by show st.2.val < base.fields.val.length; rw [← hlen]; exact hltv, hnextVal, hnextLe, hlen, hw, hunknown, hchild⟩
        | true =>
          simp only [ite_true]
          have hltv1 : st.2.val < st.1.fields.val.length := hltv
          have hloan1 := vec_index_mut_of_lt st.1.fields st.2 hltv1
          rw [hloan1]
          simp only [bind_ok]
          let f1 : request.Field :=
            { st.1.fields.val[st.2.val]'hltv1 with
              values := alloc.vec.Vec.new request.Value }
          let fields1 : alloc.vec.Vec request.Field := st.1.fields.set st.2 f1
          have hlen1 : fields1.val.length = st.1.fields.val.length := by
            simp [fields1, Slice.set]
          have hmem1 : st.1.fields.val[st.2.val]'hltv1 ∈ st.1.fields.val :=
            List.getElem_mem hltv1
          have hweight1 : rowWeight { st.1 with fields := fields1 } ≤ rowWeight st.1 := by
            apply rowWeight_set_field_le st.1 st.2 hltv1 f1
            unfold fieldWeight f1
            change 0 + (st.1.fields.val[st.2.val]'hltv1).occurrences.val ≤
              (st.1.fields.val[st.2.val]'hltv1).values.val.length +
              (st.1.fields.val[st.2.val]'hltv1).occurrences.val
            omega
          have hltv1' : st.2.val < fields1.val.length := by rwa [hlen1]
          have hloan2 := vec_index_mut_of_lt fields1 st.2 hltv1'
          rw [hloan2]
          simp only [bind_ok]
          let f2 : request.Field :=
            { fields1.val[st.2.val]'hltv1' with populated := false }
          let finalField : request.Field := { f1 with populated := false }
          have hfinal : fields1.set st.2 f2 =
              st.1.fields.set st.2 finalField := by
            apply Slice.val_inj
            simp [fields1, f2, finalField, Slice.set]
          rw [hfinal]
          let rowSet : request.Row :=
            { fields := (Slice.set st.1.fields st.2 finalField), unknown := st.1.unknown }
          have hrowSetEq : st.1.fields.set st.2 finalField = rowSet.fields := rfl
          have hweight2 : rowWeight rowSet ≤ rowWeight st.1 := by
            have hfEq : fieldWeight finalField = fieldWeight f1 := rfl
            apply rowWeight_set_field_le st.1 st.2 hltv1
            rw [hfEq]
            unfold fieldWeight f1
            change 0 + (st.1.fields.val[st.2.val]'hltv1).occurrences.val ≤
              (st.1.fields.val[st.2.val]'hltv1).values.val.length +
              (st.1.fields.val[st.2.val]'hltv1).occurrences.val
            omega
          simp only [hnextEq, bind_ok]
          refine ⟨.cont (rowSet, nextU), rfl, ?_⟩
          have hchildRowSet : RowChildren n rowSet := by
            apply row_children_set_field hchild st.2 finalField
            show ValuesChildBound n (alloc.vec.Vec.new request.Value)
            exact values_children_empty n
          refine ⟨by show st.2.val < base.fields.val.length; rw [← hlen]; exact hltv,
            hnextVal, hnextLe, ?_, ?_, hunknown, hchildRowSet⟩
          · show rowSet.fields.val.length = base.fields.val.length
            simp only [rowSet]
            rw [show (Slice.set st.1.fields st.2 finalField).val.length =
              st.1.fields.val.length by simp [Slice.set, List.length_set]]
            exact hlen
          · exact Nat.le_trans hweight2 hw
  · rw [ite_eq_right hlt]
    -- here i >= fields.len; with hi this implies i == fields.len
    have hnotlt : ¬ st.2.val < st.1.fields.val.length := hlt
    have hge : st.1.fields.val.length ≤ st.2.val := Nat.le_of_not_gt hnotlt
    -- the body still executes completion; no more fields are inspected
    refine ⟨.done (st.1.fields, st.1.unknown), rfl, ?_⟩
    exact ⟨by rw [hlen], hw, hunknown, hchild⟩

theorem binary_clear_siblings_total_weight (n : Nat) (self : request.Row)
    (selected : Std.Usize) (group : name.Text)
    (hchild : RowChildren n self)
    (hsize : self.fields.val.length < UScalarTy.Usize.size) :
    ∃ out, request.binary.Row.clear_siblings self selected group = .ok out ∧
      out.fields.val.length = self.fields.val.length ∧
      rowWeight out ≤ rowWeight self ∧ out.unknown = self.unknown ∧
      RowChildren n out := by
  classical
  unfold request.binary.Row.clear_siblings
  let st0 : request.Row × Std.Usize := (self, ⟨0, by decide⟩)
  let body : request.Row × Std.Usize →
      Result (ControlFlow (request.Row × Std.Usize) ((alloc.vec.Vec request.Field) × Bool)) :=
    fun st => request.binary.Row.clear_siblings_loop.body selected group st.1 st.2
  let Inv : request.Row × Std.Usize → Prop := fun st =>
    st.2.val ≤ self.fields.val.length ∧
    st.1.fields.val.length = self.fields.val.length ∧
    rowWeight st.1 ≤ rowWeight self ∧ st.1.unknown = self.unknown ∧
    RowChildren n st.1
  have hspec : ∀ st, Inv st → ∃ flow, body st = .ok flow ∧
      match flow with
      | .cont next =>
          Inv next ∧ next.2.val = st.2.val + 1 ∧ st.2.val < self.fields.val.length
      | .done res =>
          res.1.val.length = self.fields.val.length ∧
          rowWeight { fields := res.1, unknown := res.2 } ≤ rowWeight self ∧
          res.2 = self.unknown ∧
          RowChildren n { fields := res.1, unknown := res.2 } := by
    intro st hst
    obtain ⟨flow, hf, hs⟩ := clear_siblings_step_spec n self selected group st
      hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2 hsize
    refine ⟨flow, hf, ?_⟩
    cases flow with
    | cont next =>
      exact ⟨⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩,
        hs.2.1, hs.1⟩
    | done res => exact hs
  have htotal := RequestTotalLaws.loop_total_index_post
    (fun st => request.binary.Row.clear_siblings_loop.body selected group st.1 st.2)
    (fun st => st.2) (alloc.vec.Vec.len self.fields)
    (by intro x; simp [LoopBound.steps])
    (by simpa [usize_size] using self.fields.bound)
    Inv
    (by
      intro st hst
      obtain ⟨flow, hf, _⟩ := hspec st hst
      exact ⟨flow, hf⟩)
    (by
      intro st nxt hst hbody
      obtain ⟨flow, hf, hs⟩ := hspec st hst
      change body st = Result.ok (ControlFlow.cont nxt) at hbody
      rw [hf] at hbody
      cases flow with
      | cont next =>
        have hEq : next = nxt := by
          injection hbody with hc
          injection hc
        cases hEq
        exact ⟨hs.1, hs.2.1, hs.2.2⟩
      | done res => simp at hbody)
    (by intro st hst; exact hst.1)
    (fun res => res.1.val.length = self.fields.val.length ∧
      rowWeight { fields := res.1, unknown := res.2 } ≤ rowWeight self ∧
      res.2 = self.unknown ∧
      RowChildren n { fields := res.1, unknown := res.2 })
    (by
      intro st res hst hdone
      obtain ⟨flow, hf, hs⟩ := hspec st hst
      change body st = Result.ok (ControlFlow.done res) at hdone
      rw [hf] at hdone
      cases flow with
      | cont next => simp at hdone
      | done out =>
        have hOut : out = res := by
          injection hdone with hc
          injection hc
        cases hOut
        exact hs)
    st0 ⟨Nat.zero_le _, rfl, Nat.le_refl _, rfl, hchild⟩
  obtain ⟨res, hloop, hpost⟩ := htotal
  refine ⟨{ fields := res.1, unknown := res.2 }, ?_, hpost.1, hpost.2.1,
    hpost.2.2.1, hpost.2.2.2⟩
  unfold request.binary.Row.clear_siblings_loop
  change (do
    let __x ← loop (fun st : request.Row × Std.Usize =>
      request.binary.Row.clear_siblings_loop.body selected group st.1 st.2) st0
    Result.ok ({ fields := __x.1, unknown := __x.2 } : request.Row)) =
    Result.ok ({ fields := res.1, unknown := res.2 } : request.Row)
  rw [hloop]
  rfl

private theorem slot_loop_total_spec (n : Nat) (row : request.Row)
    (column : descriptor.schema.Column) (hchild : RowChildren n row)
    (start : Std.Usize) (hstart : start.val ≤ row.fields.val.length)
    (hpush : row.fields.val.length + 1 < UScalarTy.Usize.size) :
    ∃ res : Std.Usize × alloc.vec.Vec request.Field × Bool,
      request.binary.Row.slot_loop row column start = .ok res ∧
      res.1.val < res.2.1.val.length ∧
      res.2.2 = row.unknown ∧
      (res.2.1.val.length = row.fields.val.length ∨
        res.2.1.val.length = row.fields.val.length + 1) ∧
      rowWeight { fields := res.2.1, unknown := res.2.2 } ≤ rowWeight row + 1 ∧
      RowChildren n { fields := res.2.1, unknown := res.2.2 } := by
  classical
  let Post : Std.Usize × alloc.vec.Vec request.Field × Bool → Prop := fun res =>
    res.1.val < res.2.1.val.length ∧ res.2.2 = row.unknown ∧
      (res.2.1.val.length = row.fields.val.length ∨
        res.2.1.val.length = row.fields.val.length + 1) ∧
      rowWeight { fields := res.2.1, unknown := res.2.2 } ≤ rowWeight row + 1 ∧
      RowChildren n { fields := res.2.1, unknown := res.2.2 }
  have htotal := RequestTotalLaws.loop_total_index_post
    (fun i => request.binary.Row.slot_loop.body row column i)
    (fun i => i) row.fields.len
    (by intro x; simp [LoopBound.steps])
    (by simpa [usize_size] using row.fields.bound)
    (fun i => i.val ≤ row.fields.val.length)
    (by
      intro i hi
      unfold request.binary.Row.slot_loop.body
      dsimp only
      by_cases hlt : i < alloc.vec.Vec.len row.fields
      · rw [ite_eq_left hlt]
        have hltv : i.val < row.fields.val.length := hlt
        have hidx := vec_index_of_lt row.fields i hltv
        rw [hidx]
        simp only [bind_ok]
        rw [AuthzProof.textEquality (row.fields.val[i.val]'hltv).name column.name]
        simp only [bind_ok]
        split
        · exact ⟨_, rfl⟩
        · have hroom : i.val + 1 < UScalarTy.Usize.size := by
            have := row.fields.bound; omega
          obtain ⟨nextU, hnextEq, _⟩ := usize_add_one_succ i hroom
          rw [hnextEq]
          exact ⟨_, rfl⟩
      · rw [ite_eq_right hlt]
        obtain ⟨t, ht⟩ := (⟨_, AuthzProof.textClone column.name⟩ :
          ∃ t, name.Text.Insts.CoreCloneClone.clone column.name = .ok t)
        rw [ht]
        simp only [bind_ok]
        obtain ⟨o, ho⟩ := option_text_clone_total column.real_oneof
        rw [ho]
        simp only [bind_ok]
        have hroom : row.fields.val.length + 1 < UScalarTy.Usize.size := hpush
        let newField : request.Field :=
          { name := t, values := alloc.vec.Vec.new request.Value,
            populated := false, oneof := o,
            occurrences := (⟨0, by decide⟩ : Std.Usize) }
        have hnew : alloc.vec.Vec.push row.fields newField =
            Result.ok ⟨row.fields.val ++ [newField],
              by simpa [List.length_append] using hroom⟩ :=
          alloc.vec.Vec.push_of_lt row.fields newField hroom
        rw [hnew]
        exact ⟨_, rfl⟩)
    (by
      intro i j hi hbody
      unfold request.binary.Row.slot_loop.body at hbody
      dsimp only at hbody
      by_cases hlt : i < alloc.vec.Vec.len row.fields
      · rw [ite_eq_left hlt] at hbody
        have hltv : i.val < row.fields.val.length := hlt
        have hidx := vec_index_of_lt row.fields i hltv
        rw [hidx] at hbody
        simp only [bind_ok] at hbody
        rw [AuthzProof.textEquality (row.fields.val[i.val]'hltv).name column.name] at hbody
        simp only [bind_ok] at hbody
        split at hbody
        · simp at hbody
        · have hroom : i.val + 1 < UScalarTy.Usize.size := by
            have := row.fields.bound; omega
          obtain ⟨nextU, hnextEq, hnextVal⟩ := usize_add_one_succ i hroom
          rw [hnextEq] at hbody
          injection hbody with hc
          injection hc with hEq
          refine ⟨?_, ?_, hlt⟩
          · rw [← hEq, hnextVal]; omega
          · rw [← hEq, hnextVal]
      · rw [ite_eq_right hlt] at hbody
        obtain ⟨t, ht⟩ := (⟨_, AuthzProof.textClone column.name⟩ :
          ∃ t, name.Text.Insts.CoreCloneClone.clone column.name = .ok t)
        rw [ht] at hbody
        simp only [bind_ok] at hbody
        obtain ⟨o, ho⟩ := option_text_clone_total column.real_oneof
        rw [ho] at hbody
        simp only [bind_ok] at hbody
        have hroom : row.fields.val.length + 1 < UScalarTy.Usize.size := hpush
        let newField : request.Field :=
          { name := t, values := alloc.vec.Vec.new request.Value,
            populated := false, oneof := o,
            occurrences := (⟨0, by decide⟩ : Std.Usize) }
        have hpushEq : alloc.vec.Vec.push row.fields newField =
            Result.ok ⟨row.fields.val ++ [newField],
              by simpa [List.length_append] using hroom⟩ :=
          alloc.vec.Vec.push_of_lt row.fields newField hroom
        rw [hpushEq] at hbody
        simp only [bind_ok] at hbody
        cases hbody)
    (by intro i hi; exact hi)
    Post
    (by
      intro i res hi hdone
      unfold request.binary.Row.slot_loop.body at hdone
      dsimp only at hdone
      by_cases hlt : i < alloc.vec.Vec.len row.fields
      · rw [ite_eq_left hlt] at hdone
        have hltv : i.val < row.fields.val.length := hlt
        have hidx := vec_index_of_lt row.fields i hltv
        rw [hidx] at hdone
        simp only [bind_ok] at hdone
        rw [AuthzProof.textEquality (row.fields.val[i.val]'hltv).name column.name] at hdone
        simp only [bind_ok] at hdone
        split at hdone
        · rename_i hb
          simp only [Result.ok.injEq] at hdone
          cases hdone
          refine ⟨?_, rfl, Or.inl rfl, ?_, hchild⟩
          · exact hltv
          · change rowWeight row ≤ rowWeight row + 1
            omega
        · have hroom : i.val + 1 < UScalarTy.Usize.size := by
            have := row.fields.bound; omega
          obtain ⟨nextU, hnextEq, _⟩ := usize_add_one_succ i hroom
          rw [hnextEq] at hdone
          simp only [bind_ok] at hdone
          cases hdone
      · rw [ite_eq_right hlt] at hdone
        have hge : row.fields.val.length ≤ i.val := Nat.le_of_not_gt hlt
        obtain ⟨t, ht⟩ := (⟨_, AuthzProof.textClone column.name⟩ :
          ∃ t, name.Text.Insts.CoreCloneClone.clone column.name = .ok t)
        rw [ht] at hdone
        simp only [bind_ok] at hdone
        obtain ⟨o, ho⟩ := option_text_clone_total column.real_oneof
        rw [ho] at hdone
        simp only [bind_ok] at hdone
        have hroom : row.fields.val.length + 1 < UScalarTy.Usize.size := hpush
        let newField : request.Field :=
          { name := t, values := alloc.vec.Vec.new request.Value,
            populated := false, oneof := o,
            occurrences := (⟨0, by decide⟩ : Std.Usize) }
        have hpushEq : alloc.vec.Vec.push row.fields newField =
            Result.ok ⟨row.fields.val ++ [newField],
              by simpa [List.length_append] using hroom⟩ :=
          alloc.vec.Vec.push_of_lt row.fields newField hroom
        rw [hpushEq] at hdone
        injection hdone with h1
        injection h1 with h2
        cases h2
        have hlenApp : (row.fields.val ++ [newField]).length =
            row.fields.val.length + 1 := by simp
        refine ⟨?_, rfl, Or.inr hlenApp, ?_, ?_⟩
        · change i.val < (row.fields.val ++ [newField]).length
          rw [hlenApp]
          omega
        · simp only [rowWeight, List.length_append, List.length_cons, List.length_nil]
          have hfw : fieldWeight newField = 0 := by
            unfold fieldWeight
            simp [newField, alloc.vec.Vec.new]
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, hfw, Nat.add_zero]
          omega
        · intro g hg
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hg
          rcases hg with hg | rfl
          · exact hchild g hg
          · exact values_children_empty n)
  obtain ⟨res, hloop, hpost⟩ := htotal start hstart
  exact ⟨res, hloop, hpost⟩

theorem binary_row_slot_total_weight (n : Nat) (row : request.Row)
    (column : descriptor.schema.Column) (hchild : RowChildren n row)
    (hpush : row.fields.val.length + 1 < UScalarTy.Usize.size) :
    ∃ idx : Std.Usize, ∃ out : request.Row,
      request.binary.Row.slot row column = .ok (idx, out) ∧
      idx.val < out.fields.val.length ∧
      out.unknown = row.unknown ∧
      (out.fields.val.length = row.fields.val.length ∨
        out.fields.val.length = row.fields.val.length + 1) ∧
      rowWeight out ≤ rowWeight row + 1 ∧
      RowChildren n out := by
  unfold request.binary.Row.slot
  obtain ⟨res, hloop, hidx, hunk, hlen, hw, hchildOut⟩ :=
    slot_loop_total_spec n row column hchild ⟨0, by decide⟩ (Nat.zero_le _) hpush
  simp only [hloop, bind_ok]
  refine ⟨res.1, { fields := res.2.1, unknown := res.2.2 }, rfl, hidx, hunk, hlen, hw,
    hchildOut⟩

theorem binary_row_count_total_weight (n : Nat) (self : request.Row)
    (index limit : Std.Usize) (hchild : RowChildren n self)
    (hidx : index.val < self.fields.val.length)
    (hocc : (self.fields.val[index.val]'hidx).occurrences.val + 1 <
      UScalarTy.Usize.size) :
    ∃ inner : core.result.Result Unit request.DecodeError, ∃ out : request.Row,
      request.binary.Row.count self index limit = .ok (inner, out) ∧
      out.fields.val.length = self.fields.val.length ∧
      rowWeight out ≤ rowWeight self + 1 ∧
      RowChildren n out := by
  unfold request.binary.Row.count
  have hloan := vec_index_mut_of_lt self.fields index hidx
  rw [hloan]
  simp only [bind_ok]
  by_cases heq : (self.fields.val[index.val]'hidx).occurrences = limit
  · simp only [heq, ite_true]
    have hback : Slice.set self.fields index (self.fields.val[index.val]'hidx) = self.fields :=
      vec_set_get_eq self.fields index hidx
    rw [hback]
    refine ⟨_, _, rfl, rfl, ?_, hchild⟩
    change rowWeight self ≤ rowWeight self + 1
    omega
  · simp only [heq, ite_false]
    let nextOcc : Std.Usize :=
      ⟨(self.fields.val[index.val]'hidx).occurrences.val + 1,
        Nat.lt_of_le_of_lt (Nat.le_refl _) hocc⟩
    have hadd : (self.fields.val[index.val]'hidx).occurrences +
        (⟨1, by decide⟩ : Std.Usize) = Result.ok nextOcc :=
      UScalar.add_of_lt _ _ hocc
    rw [hadd]
    simp only [bind_ok]
    refine ⟨_, _, rfl, ?_, ?_, ?_⟩
    · simp [Slice.set, List.length_set]
    · apply rowWeight_set_field_le_add self index hidx
      · unfold fieldWeight
        change (self.fields.val[index.val]'hidx).values.val.length +
          ((self.fields.val[index.val]'hidx).occurrences.val + 1) ≤
          ((self.fields.val[index.val]'hidx).values.val.length +
            (self.fields.val[index.val]'hidx).occurrences.val) + 1
        omega
    · have holdChild : ValuesChildBound n (self.fields.val[index.val]'hidx).values :=
        hchild _ (List.getElem_mem hidx)
      exact row_children_set_field hchild index
        { self.fields.val[index.val]'hidx with occurrences := nextOcc } holdChild

private theorem push_value_populated_total (column : descriptor.schema.Column)
    (value : request.Value) :
    ∃ b : Bool,
      (if column.explicit then Result.ok (value, true)
       else if column.repeated then Result.ok (value, true)
       else
         match value with
         | request.Value.Bytes bytes => do
           let b2 ← alloc.vec.Vec.is_empty bytes
           Result.ok (value, Bool.not b2)
         | request.Value.Word n =>
           Result.ok (value, n != (⟨0, by decide⟩ : Std.U64))
         | request.Value.Message _ => Result.ok (value, true)) =
        Result.ok (value, b) := by
  by_cases hexp : column.explicit
  · simp [hexp]
  · by_cases hrep : column.repeated
    · simp [hexp, hrep]
    · simp only [hexp, hrep, Bool.false_eq_true, ite_false]
      cases value with
      | Bytes bytes =>
        simp only [alloc.vec.Vec.is_empty, bind_ok]
        exact ⟨_, rfl⟩
      | Word n => exact ⟨_, rfl⟩
      | Message m => exact ⟨_, rfl⟩

private theorem binary_row_put_body (n : Nat) (self : request.Row) (index : Std.Usize)
    (column : descriptor.schema.Column) (value : request.Value)
    (hidx : index.val < self.fields.val.length)
    (hweight : rowWeight self + 1 < UScalarTy.Usize.size)
    (hchild : RowChildren n self) (hvalueChild : ValueChildBound n value) :
    ∃ out, (do
      let (field, index_mut_back) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice request.Field) self.fields index
      let field1 ← if column.repeated then Result.ok field else
        Result.ok { field with values := alloc.vec.Vec.new request.Value }
      let (value1, b) ←
        if column.explicit then Result.ok (value, true)
        else if column.repeated then Result.ok (value, true)
        else
          match value with
          | request.Value.Bytes bytes => do
            let b2 ← alloc.vec.Vec.is_empty bytes
            Result.ok (value, Bool.not b2)
          | request.Value.Word n =>
            Result.ok (value, n != (⟨0, by decide⟩ : Std.U64))
          | request.Value.Message _ => Result.ok (value, true)
      let v ← alloc.vec.Vec.push field1.values value1
      let v1 := index_mut_back { field1 with values := v, populated := b }
      Result.ok { self with fields := v1 }) = .ok out ∧
      out.fields.val.length = self.fields.val.length ∧
      rowWeight out ≤ rowWeight self + 1 ∧
      RowChildren n out := by
  classical
  have hloan := vec_index_mut_of_lt self.fields index hidx
  rw [hloan]
  simp only [bind_ok]
  have holdChild : ValuesChildBound n (self.fields.val[index.val]'hidx).values :=
    hchild _ (List.getElem_mem hidx)
  by_cases hrep : column.repeated
  · simp only [hrep, ite_true]
    by_cases hexp : column.explicit
    · simp only [hexp, ite_true]
      have hroom : (self.fields.val[index.val]'hidx).values.val.length + 1 <
          UScalarTy.Usize.size := by
        have hf := field_values_len_le_rowWeight (r := self)
          (f := self.fields.val[index.val]'hidx) (List.getElem_mem hidx)
        omega
      let pushed : alloc.vec.Vec request.Value :=
        ⟨(self.fields.val[index.val]'hidx).values.val ++ [value],
          by simpa [List.length_append] using hroom⟩
      have hpush : alloc.vec.Vec.push (self.fields.val[index.val]'hidx).values value =
          Result.ok pushed :=
        alloc.vec.Vec.push_of_lt _ value hroom
      rw [hpush]
      simp only [bind_ok]
      let newField : request.Field :=
        { self.fields.val[index.val]'hidx with values := pushed, populated := true }
      have hvals : ValuesChildBound n newField.values := by
        intro v hv
        have hv' : v ∈ (self.fields.val[index.val]'hidx).values.val ++ [value] := by
          simpa [newField, pushed] using hv
        rcases List.mem_append.mp hv' with hvold | hmem
        · exact holdChild v hvold
        · rcases List.mem_cons.mp hmem with rfl | hnil
          · exact hvalueChild
          · simp at hnil
      refine ⟨{ self with fields := Slice.set self.fields index newField }, rfl, ?_, ?_, ?_⟩
      · simp [Slice.set, List.length_set]
      · apply rowWeight_set_field_le_add self index hidx
        unfold fieldWeight newField pushed
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · exact row_children_set_field hchild index newField hvals
    · simp only [hexp, Bool.false_eq_true, ite_false]
      have hroom : (self.fields.val[index.val]'hidx).values.val.length + 1 <
          UScalarTy.Usize.size := by
        have hf := field_values_len_le_rowWeight (r := self)
          (f := self.fields.val[index.val]'hidx) (List.getElem_mem hidx)
        omega
      let pushed : alloc.vec.Vec request.Value :=
        ⟨(self.fields.val[index.val]'hidx).values.val ++ [value],
          by simpa [List.length_append] using hroom⟩
      have hpush : alloc.vec.Vec.push (self.fields.val[index.val]'hidx).values value =
          Result.ok pushed :=
        alloc.vec.Vec.push_of_lt _ value hroom
      rw [hpush]
      simp only [bind_ok]
      let newField : request.Field :=
        { self.fields.val[index.val]'hidx with values := pushed, populated := true }
      have hvals : ValuesChildBound n newField.values := by
        intro v hv
        have hv' : v ∈ (self.fields.val[index.val]'hidx).values.val ++ [value] := by
          simpa [newField, pushed] using hv
        rcases List.mem_append.mp hv' with hvold | hmem
        · exact holdChild v hvold
        · rcases List.mem_cons.mp hmem with rfl | hnil
          · exact hvalueChild
          · simp at hnil
      refine ⟨{ self with fields := Slice.set self.fields index newField }, rfl, ?_, ?_, ?_⟩
      · simp [Slice.set, List.length_set]
      · apply rowWeight_set_field_le_add self index hidx
        unfold fieldWeight newField pushed
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · exact row_children_set_field hchild index newField hvals
  · simp only [hrep, Bool.false_eq_true, ite_false]
    have hroom : 0 + 1 < UScalarTy.Usize.size := by
      change 1 < 18446744073709551616
      decide
    let pushed : alloc.vec.Vec request.Value := ⟨[value], hroom⟩
    have hpush : alloc.vec.Vec.push (alloc.vec.Vec.new request.Value) value =
        Result.ok pushed := by
      simpa [pushed] using
        alloc.vec.Vec.push_of_lt (alloc.vec.Vec.new request.Value) value hroom
    by_cases hexp : column.explicit
    · simp only [hexp, ite_true]
      rw [hpush]
      simp only [bind_ok]
      let newField : request.Field :=
        { self.fields.val[index.val]'hidx with values := pushed, populated := true }
      have hvals : ValuesChildBound n newField.values := by
        intro v hv
        have hv' : v ∈ [value] := by simpa [newField, pushed] using hv
        rcases List.mem_cons.mp hv' with rfl | hnil
        · exact hvalueChild
        · simp at hnil
      refine ⟨{ self with fields := Slice.set self.fields index newField }, rfl, ?_, ?_, ?_⟩
      · simp [Slice.set, List.length_set]
      · apply rowWeight_set_field_le_add self index hidx
        unfold fieldWeight newField pushed
        simp only [List.length_cons, List.length_nil]
        have hf := field_values_len_le_rowWeight (r := self)
          (f := self.fields.val[index.val]'hidx) (List.getElem_mem hidx)
        omega
      · exact row_children_set_field hchild index newField hvals
    · simp only [hexp, Bool.false_eq_true, ite_false]
      cases value with
      | Bytes bytes =>
        simp only [alloc.vec.Vec.is_empty, bind_ok]
        rw [hpush]
        simp only [bind_ok]
        let pop : Bool := Bool.not bytes.val.isEmpty
        let newField : request.Field :=
          { self.fields.val[index.val]'hidx with values := pushed, populated := pop }
        have hvals : ValuesChildBound n newField.values := by
          intro v hv
          have hv' : v ∈ [request.Value.Bytes bytes] := by simpa [newField, pushed] using hv
          rcases List.mem_cons.mp hv' with rfl | hnil
          · exact value_child_bytes n bytes
          · simp at hnil
        refine ⟨{ self with fields := Slice.set self.fields index newField }, rfl, ?_, ?_, ?_⟩
        · simp [Slice.set, List.length_set]
        · apply rowWeight_set_field_le_add self index hidx
          unfold fieldWeight newField pushed
          simp only [List.length_cons, List.length_nil]
          have hf := field_values_len_le_rowWeight (r := self)
            (f := self.fields.val[index.val]'hidx) (List.getElem_mem hidx)
          omega
        · exact row_children_set_field hchild index newField hvals
      | Word w =>
        rw [hpush]
        simp only [bind_ok]
        let pop : Bool := w != (⟨0, by decide⟩ : Std.U64)
        let newField : request.Field :=
          { self.fields.val[index.val]'hidx with values := pushed, populated := pop }
        have hvals : ValuesChildBound n newField.values := by
          intro v hv
          have hv' : v ∈ [request.Value.Word w] := by simpa [newField, pushed] using hv
          rcases List.mem_cons.mp hv' with rfl | hnil
          · exact value_child_word n w
          · simp at hnil
        refine ⟨{ self with fields := Slice.set self.fields index newField }, rfl, ?_, ?_, ?_⟩
        · simp [Slice.set, List.length_set]
        · apply rowWeight_set_field_le_add self index hidx
          unfold fieldWeight newField pushed
          simp only [List.length_cons, List.length_nil]
          have hf := field_values_len_le_rowWeight (r := self)
            (f := self.fields.val[index.val]'hidx) (List.getElem_mem hidx)
          omega
        · exact row_children_set_field hchild index newField hvals
      | Message m =>
        rw [hpush]
        simp only [bind_ok]
        let newField : request.Field :=
          { self.fields.val[index.val]'hidx with values := pushed, populated := true }
        have hvals : ValuesChildBound n newField.values := by
          intro v hv
          have hv' : v ∈ [request.Value.Message m] := by simpa [newField, pushed] using hv
          rcases List.mem_cons.mp hv' with rfl | hnil
          · exact hvalueChild
          · simp at hnil
        refine ⟨{ self with fields := Slice.set self.fields index newField }, rfl, ?_, ?_, ?_⟩
        · simp [Slice.set, List.length_set]
        · apply rowWeight_set_field_le_add self index hidx
          unfold fieldWeight newField pushed
          simp only [List.length_cons, List.length_nil]
          have hf := field_values_len_le_rowWeight (r := self)
            (f := self.fields.val[index.val]'hidx) (List.getElem_mem hidx)
          omega
        · exact row_children_set_field hchild index newField hvals

theorem binary_row_put_total_weight (n : Nat) (self : request.Row) (index : Std.Usize)
    (column : descriptor.schema.Column) (value : request.Value)
    (hidx : index.val < self.fields.val.length)
    (hweight : rowWeight self + 1 < UScalarTy.Usize.size)
    (hchild : RowChildren n self) (hvalueChild : ValueChildBound n value) :
    ∃ out, request.binary.Row.put self index column value = .ok out ∧
      out.fields.val.length = self.fields.val.length ∧
      rowWeight out ≤ rowWeight self + 1 ∧
      RowChildren n out := by
  classical
  unfold request.binary.Row.put
  have hsize : self.fields.val.length < UScalarTy.Usize.size := self.fields.bound
  cases hcol : column.real_oneof with
  | none =>
    simp only [bind_ok]
    exact binary_row_put_body n self index column value hidx hweight hchild hvalueChild
  | some group =>
    obtain ⟨self1, hclear, hlenC, hwC, _hunkC, hchildC⟩ :=
      binary_clear_siblings_total_weight n self index group hchild hsize
    simp only [hclear, bind_ok]
    have hidx1 : index.val < self1.fields.val.length := by rw [hlenC]; exact hidx
    have hweight1 : rowWeight self1 + 1 < UScalarTy.Usize.size := by omega
    obtain ⟨out, hput, hlen, hw, hchildOut⟩ :=
      binary_row_put_body n self1 index column value hidx1 hweight1 hchildC hvalueChild
    refine ⟨out, hput, ?_, ?_, hchildOut⟩
    · rw [hlen, hlenC]
    · omega

private theorem slice_to_vec_u8_eq (bytes : Slice Std.U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 bytes = .ok bytes :=
  alloc.slice.Slice.to_vec_eq_self_iff.mpr (fun _ _ => rfl)

private theorem row_children_mono {n m : Nat} (h : n ≤ m) {r : request.Row}
    (hc : RowChildren n r) : RowChildren m r := by
  intro f hf v hv
  have hc' := hc f hf v hv
  cases v with
  | Message child =>
    simp only [ValueChildBound] at hc' ⊢
    omega
  | Bytes _ => trivial
  | Word _ => trivial

private theorem rows_children_set_row (rows : alloc.vec.Vec request.Row) (i : Std.Usize)
    (newRow : request.Row)
    (h : ∀ r ∈ rows.val, RowChildren rows.val.length r)
    (hnew : RowChildren rows.val.length newRow) :
    ∀ r ∈ (rows.set i newRow).val, RowChildren (rows.set i newRow).val.length r := by
  intro r hr
  have hlen : (rows.set i newRow).val.length = rows.val.length := by
    simp [Slice.set, List.length_set]
  rw [hlen]
  have hr' : r ∈ rows.val.set i.val newRow := hr
  rcases mem_list_set' hr' with rfl | hold
  · exact hnew
  · exact h r hold

private theorem rows_children_push_row (rows : alloc.vec.Vec request.Row) (newRow : request.Row)
    (out : alloc.vec.Vec request.Row)
    (hpush : alloc.vec.Vec.push rows newRow = .ok out)
    (h : ∀ r ∈ rows.val, RowChildren rows.val.length r)
    (hnew : RowChildren (rows.val.length + 1) newRow) :
    ∀ r ∈ out.val, RowChildren out.val.length r := by
  rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
  have houtLen : out.val.length = rows.val.length + 1 := by
    rw [hpush]; simp
  intro r hr
  rw [hpush] at hr
  have hrMem : r ∈ rows.val ++ [newRow] := hr
  have houtVals : out.val = rows.val ++ [newRow] := hpush
  rw [houtLen]
  rcases List.mem_append.mp hrMem with hold | hnewMem
  · exact row_children_mono (Nat.le_succ _) (h r hold)
  · rcases List.mem_cons.mp hnewMem with rfl | hnil
    · exact hnew
    · simp at hnil

private theorem rowsWeight_set_le_add (rows : alloc.vec.Vec request.Row) (i : Std.Usize)
    (newRow : request.Row) (h : i.val < rows.val.length)
    (hrow : rowWeight newRow ≤ rowWeight (rows.val[i.val]'h) + 1) :
    rowsWeight (rows.set i newRow) ≤ rowsWeight rows + 1 := by
  unfold rowsWeight
  simp only [Slice.set]
  have hlen : (rows.val.set i.val newRow).length = rows.val.length := List.length_set
  have hsum := list_map_sum_set_le_add rowWeight rows.val i.val newRow h hrow
  rw [hlen]
  omega

private theorem rowsWeight_push_le_add (rows : alloc.vec.Vec request.Row) (newRow : request.Row)
    (out : alloc.vec.Vec request.Row)
    (hpush : alloc.vec.Vec.push rows newRow = .ok out)
    (hnew : rowWeight newRow = 0) :
    rowsWeight out ≤ rowsWeight rows + 1 := by
  rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
  unfold rowsWeight
  have hval : out.val = rows.val ++ [newRow] := hpush
  rw [hval]
  simp only [List.length_append, List.length_cons, List.length_nil,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

private theorem rowWeight_empty_le_one (r : request.Row) (hfields : r.fields.val = []) :
    rowWeight r = 0 := by
  unfold rowWeight; simp [hfields]

-- Frame-stack ordering and properties
private theorem list_decomp_last {α : Type} {l : List α} (hne : l ≠ []) :
    l = l.dropLast ++ [l.getLast hne] := by
  have hget : l.getLast? = some (l.getLast hne) := List.getLast?_eq_some_getLast hne
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hget
  have hdrop : l.dropLast = ys := by rw [hys, List.dropLast_concat]
  rw [hdrop]
  exact hys

private theorem frame_order_decomp {ys : List request.binary.Frame}
    {f : request.binary.Frame}
    (ho : (ys ++ [f]).Pairwise (fun a b : request.binary.Frame => b.end.val ≤ a.end.val)) :
    ys.Pairwise (fun a b : request.binary.Frame => b.end.val ≤ a.end.val) ∧
      ∀ g ∈ ys, f.end.val ≤ g.end.val := by
  have hp := List.pairwise_append.mp ho
  refine ⟨hp.1, ?_⟩
  intro g hg
  exact hp.2.2 g hg f (List.mem_singleton_self f)

private theorem frame_order_push {l : List request.binary.Frame} {x : request.binary.Frame}
    (ho : l.Pairwise (fun a b : request.binary.Frame => b.end.val ≤ a.end.val))
    (hlast : ∀ y, l.getLast? = some y → x.end.val ≤ y.end.val) :
    (l ++ [x]).Pairwise (fun a b : request.binary.Frame => b.end.val ≤ a.end.val) := by
  rw [List.pairwise_append]
  refine ⟨ho, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst b
  by_cases hne : l = []
  · subst l; simp at ha
  · have hdec := list_decomp_last hne
    have hlastSome : l.getLast? = some (l.getLast hne) := List.getLast?_eq_some_getLast hne
    have hxle := hlast _ hlastSome
    have hpair := frame_order_decomp (ys := l.dropLast) (f := l.getLast hne)
      (hdec ▸ ho)
    have ha' : a ∈ l.dropLast ++ [l.getLast hne] := hdec ▸ ha
    have hmem := List.mem_append.mp ha'
    rcases hmem with haDrop | haLast
    · have := hpair.2 a haDrop
      omega
    · simp only [List.mem_singleton] at haLast
      subst a
      exact hxle

private theorem frame_order_top_le {ys : List request.binary.Frame} {f : request.binary.Frame}
    (ho : (ys ++ [f]).Pairwise (fun a b : request.binary.Frame => b.end.val ≤ a.end.val))
    {g : request.binary.Frame} (hg : g ∈ ys ++ [f]) : f.end.val ≤ g.end.val := by
  have hmem := List.mem_append.mp hg
  rcases hmem with hys | hf
  · exact (frame_order_decomp ho).2 g hys
  · simp only [List.mem_singleton] at hf
    subst g
    exact Nat.le_refl _

-- ---------------------------------------------------------------------------
-- Iterator search loops used by binary and JSON decoders

theorem binary_declared_loop_total (iter : core.slice.iter.Iter (name.Text × Std.I32))
    (n : Std.I32) :
    Total (request.binary.declared_loop iter n) := by
  apply loop_total_iter
    (fun it => request.binary.declared_loop.body n it) (fun it => it)
  · intro x; simp [LoopBound.steps]
  · intro it
    obtain ⟨xs⟩ := it
    cases xs with
    | nil =>
      refine ⟨.done false, ?_⟩
      simp [request.binary.declared_loop.body]
    | cons p ps =>
      rcases p with ⟨pname, value⟩
      unfold request.binary.declared_loop.body
      simp only [IteratorSliceIter.next_cons, bind_ok]
      by_cases h : value = n
      · rw [ite_eq_left h]; exact ⟨_, rfl⟩
      · rw [ite_eq_right h]
        exact ⟨_, rfl⟩
  · intro x y hcont
    obtain ⟨xs⟩ := x
    obtain ⟨ys⟩ := y
    cases xs with
    | nil =>
      unfold request.binary.declared_loop.body at hcont
      simp at hcont
    | cons p ps =>
      rcases p with ⟨pname, value⟩
      unfold request.binary.declared_loop.body at hcont
      simp only [IteratorSliceIter.next_cons, bind_ok] at hcont
      by_cases h : value = n
      · rw [ite_eq_left h] at hcont; simp at hcont
      · rw [ite_eq_right h] at hcont
        cases hcont
        exact ⟨(pname, value), rfl⟩

theorem binary_declared_total (values : Slice (name.Text × Std.I32)) (n : Std.I32) :
    Total (request.binary.declared values n) := by
  unfold request.binary.declared
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.slice.Slice.iter, bind_ok]
  exact binary_declared_loop_total ⟨values.val⟩ n

theorem schema_enumeration_loop_total (iter : core.slice.iter.Iter descriptor.schema.Enum)
    (name1 : name.Text) :
    Total (descriptor.schema.Schema.enumeration_loop iter name1) := by
  apply loop_total_iter
    (fun it => descriptor.schema.Schema.enumeration_loop.body name1 it) (fun it => it)
  · intro x; simp [LoopBound.steps]
  · intro it
    obtain ⟨xs⟩ := it
    cases xs with
    | nil =>
      refine ⟨.done none, ?_⟩
      simp [descriptor.schema.Schema.enumeration_loop.body]
    | cons e es =>
      unfold descriptor.schema.Schema.enumeration_loop.body
      simp only [IteratorSliceIter.next_cons, bind_ok]
      rw [AuthzProof.textEquality e.name name1]
      simp only [bind_ok]
      by_cases h : e.name = name1
      · rw [decide_eq_true h]; exact ⟨_, rfl⟩
      · rw [decide_eq_false h]; exact ⟨_, rfl⟩
  · intro x y hcont
    obtain ⟨xs⟩ := x
    obtain ⟨ys⟩ := y
    cases xs with
    | nil =>
      unfold descriptor.schema.Schema.enumeration_loop.body at hcont
      simp at hcont
    | cons e es =>
      unfold descriptor.schema.Schema.enumeration_loop.body at hcont
      simp only [IteratorSliceIter.next_cons, bind_ok] at hcont
      rw [AuthzProof.textEquality e.name name1] at hcont
      simp only [bind_ok] at hcont
      by_cases h : e.name = name1
      · rw [decide_eq_true h] at hcont; simp at hcont
      · rw [decide_eq_false h] at hcont
        simp only [Bool.false_eq_true, ite_false] at hcont
        cases hcont
        exact ⟨e, rfl⟩

theorem schema_enumeration_total (schema : descriptor.schema.Schema) (name1 : name.Text) :
    Total (descriptor.schema.Schema.enumeration schema name1) := by
  unfold descriptor.schema.Schema.enumeration
  simp only [alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok]
  exact schema_enumeration_loop_total ⟨schema.enums.val⟩ name1

theorem schema_message_field_loop_total (iter : core.slice.iter.Iter descriptor.schema.Column)
    (number : Std.U32) :
    Total (descriptor.schema.Message.field_loop iter number) := by
  apply loop_total_iter
    (fun it => descriptor.schema.Message.field_loop.body number it) (fun it => it)
  · intro x; simp [LoopBound.steps]
  · intro it
    obtain ⟨xs⟩ := it
    cases xs with
    | nil =>
      refine ⟨.done none, ?_⟩
      simp [descriptor.schema.Message.field_loop.body]
    | cons f fs =>
      unfold descriptor.schema.Message.field_loop.body
      simp only [IteratorSliceIter.next_cons, bind_ok]
      by_cases h : f.number = number
      · rw [ite_eq_left h]; exact ⟨_, rfl⟩
      · rw [ite_eq_right h]; exact ⟨_, rfl⟩
  · intro x y hcont
    obtain ⟨xs⟩ := x
    obtain ⟨ys⟩ := y
    cases xs with
    | nil =>
      unfold descriptor.schema.Message.field_loop.body at hcont
      simp at hcont
    | cons f fs =>
      unfold descriptor.schema.Message.field_loop.body at hcont
      simp only [IteratorSliceIter.next_cons, bind_ok] at hcont
      by_cases h : f.number = number
      · rw [ite_eq_left h] at hcont; simp at hcont
      · rw [ite_eq_right h] at hcont
        cases hcont
        exact ⟨f, rfl⟩

theorem schema_message_field_total (message : descriptor.schema.Message) (number : Std.U32) :
    Total (descriptor.schema.Message.field message number) := by
  unfold descriptor.schema.Message.field
  simp only [alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok]
  exact schema_message_field_loop_total ⟨message.fields.val⟩ number

theorem method_item_limit_total (method : descriptor.Method) (row : Std.Usize)
    (field : name.Text) :
    Total (request.Method.item_limit method row field) := by
  unfold request.Method.item_limit
  by_cases hrow : row = (⟨0, by decide⟩ : Std.Usize)
  · simp only [hrow, ite_true]
    cases hb : method.batch with
    | none =>
      exact ⟨_, rfl⟩
    | some batch =>
      dsimp only
      rw [AuthzProof.textEquality batch.items field]
      simp only [bind_ok]
      split <;> exact ⟨_, rfl⟩
  · simp only [hrow, ite_false]
    exact ⟨_, rfl⟩

theorem binary_recognized_total (schema : descriptor.schema.Schema)
    (column : descriptor.schema.Column) (n : Std.U64) :
    Total (request.binary.recognized schema column n) := by
  classical
  unfold request.binary.recognized
  by_cases hkind : column.kind = (⟨14, by decide⟩ : Std.U8)
  · have hb : (column.kind != (⟨14, by decide⟩ : Std.U8)) = false := by
      simp [hkind]
    simp only [hb, Bool.false_eq_true, ite_false]
    cases hname : column.type_name with
    | none => exact ⟨.Err .UnknownType, rfl⟩
    | some name1 =>
      dsimp only
      obtain ⟨eo, heo⟩ := schema_enumeration_total schema name1
      rw [heo]
      simp only [bind_ok]
      cases eo with
      | none => exact ⟨.Err .UnknownType, rfl⟩
      | some enumeration =>
        dsimp only
        by_cases hclosed : enumeration.closed = true
        · rw [ite_eq_left hclosed]
          simp only [alloc.vec.Vec.deref_eq, bind_ok, lift]
          obtain ⟨b, hb⟩ := binary_declared_total enumeration.values
            (UScalar.hcast .I32 n)
          rw [hb]
          simp only [bind_ok]
          exact ⟨.Ok b, rfl⟩
        · rw [ite_eq_right hclosed]
          exact ⟨.Ok true, rfl⟩
  · have hbne : (column.kind != (⟨14, by decide⟩ : Std.U8)) = true := by
      simp [hkind]
    simp only [hbne, ite_true]
    exact ⟨.Ok true, rfl⟩

theorem binary_word_total_bounds (bytes : Slice Std.U8) (encoding : Std.U8) :
    ∃ r : core.result.Result (Std.Usize × Std.U64) request.DecodeError,
      request.binary.word bytes encoding = .ok r ∧
      (match r with
       | .Ok (size, _) => 1 ≤ size.val ∧ size.val ≤ bytes.val.length
       | .Err _ => True) := by
  classical
  unfold request.binary.word
  split
  · obtain ⟨vr, hvar⟩ := wire_varint_total_complete bytes
    rw [hvar]
    cases vr with
    | Ok p =>
      refine ⟨.Ok p, rfl, ?_⟩
      rcases p with ⟨size, value⟩
      obtain ⟨hpos, hle⟩ := wire_varint_ok_pos_bound bytes hvar
      exact ⟨hpos, hle⟩
    | Err e => exact ⟨.Err .Malformed, rfl, trivial⟩
  · rename_i bound
    have heq : ({ val := 1, bound := bound } : Std.U8) = ⟨1, by decide⟩ :=
      UScalar.val_inj rfl
    rw [ite_eq_left heq]
    simp only [bind_ok]
    obtain ⟨fr, hfix, hfixMean⟩ := AuthzProof.Fixed.total bytes ⟨8, by decide⟩ (by decide)
    rw [hfix]
    cases fr with
    | Ok value =>
      refine ⟨.Ok (⟨8, by decide⟩, value), rfl, ?_⟩
      exact ⟨by decide, hfixMean.1⟩
    | Err e => exact ⟨.Err .Malformed, rfl, trivial⟩
  · rename_i bound
    have hne : ({ val := 5, bound := bound } : Std.U8) ≠ ⟨1, by decide⟩ := by
      intro h; have := congrArg UScalar.val h; simp at this
    rw [ite_eq_right hne]
    simp only [bind_ok]
    obtain ⟨fr, hfix, hfixMean⟩ := AuthzProof.Fixed.total bytes ⟨4, by decide⟩ (by decide)
    rw [hfix]
    cases fr with
    | Ok value =>
      refine ⟨.Ok (⟨4, by decide⟩, value), rfl, ?_⟩
      exact ⟨by decide, hfixMean.1⟩
    | Err e => exact ⟨.Err .Malformed, rfl, trivial⟩
  · exact ⟨.Err .Malformed, rfl, trivial⟩

theorem binary_row_bytes_total_weight (n : Nat) (self : request.Row)
    (column : descriptor.schema.Column) (bytes : Slice Std.U8) (limit : Std.Usize)
    (hchild : RowChildren n self)
    (hweight : rowWeight self + 3 < UScalarTy.Usize.size) :
    ∃ inner : core.result.Result Unit request.DecodeError, ∃ out : request.Row,
      request.binary.Row.bytes self column bytes limit = .ok (inner, out) ∧
      rowWeight out ≤ rowWeight self + 3 ∧
      RowChildren n out := by
  classical
  unfold request.binary.Row.bytes
  have hpushField : self.fields.val.length + 1 < UScalarTy.Usize.size := by
    have hf : self.fields.val.length ≤ rowWeight self := by
      unfold rowWeight; omega
    omega
  obtain ⟨idx, self1, hslot, hidx1, _hunk, _hlen, hw1, hchild1⟩ :=
    binary_row_slot_total_weight n self column hchild hpushField
  rw [hslot]
  simp only [bind_ok]
  have putBytes : ∀ (row : request.Row) (i : Std.Usize)
      (hi : i.val < row.fields.val.length)
      (hw : rowWeight row + 1 < UScalarTy.Usize.size)
      (hc : RowChildren n row),
      ∃ out : request.Row,
        request.binary.Row.put row i column (.Bytes bytes) = .ok out ∧
        rowWeight out ≤ rowWeight row + 1 ∧ RowChildren n out := by
    intro row i hi hw hc
    obtain ⟨out, hput, _hlen, hwput, hcout⟩ :=
      binary_row_put_total_weight n row i column (.Bytes bytes) hi hw hc
        (value_child_bytes n bytes)
    exact ⟨out, hput, hwput, hcout⟩
  by_cases hrep : column.repeated = true
  · rw [ite_eq_left hrep]
    have hocc : (self1.fields.val[idx.val]'hidx1).occurrences.val + 1 <
        UScalarTy.Usize.size := by
      have hf := field_occ_le_rowWeight (r := self1)
        (f := self1.fields.val[idx.val]'hidx1) (List.getElem_mem hidx1)
      omega
    obtain ⟨inner, self2, hcount, hlen2, hw2, hchild2⟩ :=
      binary_row_count_total_weight n self1 idx limit hchild1 hidx1 hocc
    rw [hcount]
    simp only [bind_ok]
    cases inner with
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hweight2 : rowWeight self2 + 1 < UScalarTy.Usize.size := by omega
      have hidx2 : idx.val < self2.fields.val.length := by rw [hlen2]; exact hidx1
      by_cases hkind : column.kind = (⟨9, by decide⟩ : Std.U8)
      · rw [ite_eq_left hkind]
        by_cases hverify : column.verify_utf8 = true
        · rw [ite_eq_left hverify]
          obtain ⟨vf, hvf, _⟩ := AuthzProof.utf8Test bytes
          rw [hvf]
          simp only [bind_ok]
          cases vf with
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            exact ⟨.Err .InvalidUtf8, self2, rfl, by omega, hchild2⟩
          | true =>
            simp only [ite_true]
            have hcopy := slice_to_vec_u8_eq bytes
            rw [hcopy]
            simp only [bind_ok]
            obtain ⟨out, hput, hwput, hcout⟩ := putBytes self2 idx hidx2 hweight2 hchild2
            rw [hput]
            exact ⟨.Ok (), out, rfl, by omega, hcout⟩
        · rw [ite_eq_right hverify]
          have hcopy := slice_to_vec_u8_eq bytes
          rw [hcopy]
          simp only [bind_ok]
          obtain ⟨out, hput, hwput, hcout⟩ := putBytes self2 idx hidx2 hweight2 hchild2
          rw [hput]
          exact ⟨.Ok (), out, rfl, by omega, hcout⟩
      · rw [ite_eq_right hkind]
        have hcopy := slice_to_vec_u8_eq bytes
        rw [hcopy]
        simp only [bind_ok]
        obtain ⟨out, hput, hwput, hcout⟩ := putBytes self2 idx hidx2 hweight2 hchild2
        rw [hput]
        exact ⟨.Ok (), out, rfl, by omega, hcout⟩
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
      exact ⟨.Err e, self2, rfl, by omega, hchild2⟩
  · rw [ite_eq_right hrep]
    have hweight1' : rowWeight self1 + 1 < UScalarTy.Usize.size := by omega
    by_cases hkind : column.kind = (⟨9, by decide⟩ : Std.U8)
    · rw [ite_eq_left hkind]
      by_cases hverify : column.verify_utf8 = true
      · rw [ite_eq_left hverify]
        obtain ⟨vf, hvf, _⟩ := AuthzProof.utf8Test bytes
        rw [hvf]
        simp only [bind_ok]
        cases vf with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact ⟨.Err .InvalidUtf8, self1, rfl, by omega, hchild1⟩
        | true =>
          simp only [ite_true]
          have hcopy := slice_to_vec_u8_eq bytes
          rw [hcopy]
          simp only [bind_ok]
          obtain ⟨out, hput, hwput, hcout⟩ := putBytes self1 idx hidx1 hweight1' hchild1
          rw [hput]
          exact ⟨.Ok (), out, rfl, by omega, hcout⟩
      · rw [ite_eq_right hverify]
        have hcopy := slice_to_vec_u8_eq bytes
        rw [hcopy]
        simp only [bind_ok]
        obtain ⟨out, hput, hwput, hcout⟩ := putBytes self1 idx hidx1 hweight1' hchild1
        rw [hput]
        exact ⟨.Ok (), out, rfl, by omega, hcout⟩
    · rw [ite_eq_right hkind]
      have hcopy := slice_to_vec_u8_eq bytes
      rw [hcopy]
      simp only [bind_ok]
      obtain ⟨out, hput, hwput, hcout⟩ := putBytes self1 idx hidx1 hweight1' hchild1
      rw [hput]
      exact ⟨.Ok (), out, rfl, by omega, hcout⟩

theorem binary_row_numeric_total_weight (nNodes : Nat) (self : request.Row)
    (schema : descriptor.schema.Schema) (column : descriptor.schema.Column)
    (n : Std.U64) (limit : Std.Usize)
    (hchild : RowChildren nNodes self)
    (hweight : rowWeight self + 3 < UScalarTy.Usize.size) :
    ∃ inner : core.result.Result Unit request.DecodeError, ∃ out : request.Row,
      request.binary.Row.numeric self schema column n limit = .ok (inner, out) ∧
      rowWeight out ≤ rowWeight self + 3 ∧
      RowChildren nNodes out := by
  classical
  unfold request.binary.Row.numeric
  have hpushField : self.fields.val.length + 1 < UScalarTy.Usize.size := by
    have hf : self.fields.val.length ≤ rowWeight self := by
      unfold rowWeight; omega
    omega
  obtain ⟨idx, self1, hslot, hidx1, _hunk, _hlen, hw1, hchild1⟩ :=
    binary_row_slot_total_weight nNodes self column hchild hpushField
  rw [hslot]
  simp only [bind_ok]
  have hputWord : ∀ (row : request.Row) (i : Std.Usize)
      (hi : i.val < row.fields.val.length)
      (hw : rowWeight row + 1 < UScalarTy.Usize.size) (value : Std.U64)
      (hc : RowChildren nNodes row),
      ∃ out : request.Row,
        request.binary.Row.put row i column (request.Value.Word value) = .ok out ∧
        rowWeight out ≤ rowWeight row + 1 ∧ RowChildren nNodes out := by
    intro row i hi hw value hc
    obtain ⟨out, hput, _hlen, hwput, hcout⟩ :=
      binary_row_put_total_weight nNodes row i column (.Word value) hi hw hc
        (value_child_word nNodes value)
    exact ⟨out, hput, hwput, hcout⟩
  by_cases hrep : column.repeated = true
  · rw [ite_eq_left hrep]
    have hocc : (self1.fields.val[idx.val]'hidx1).occurrences.val + 1 <
        UScalarTy.Usize.size := by
      have hf := field_occ_le_rowWeight (r := self1)
        (f := self1.fields.val[idx.val]'hidx1) (List.getElem_mem hidx1)
      omega
    obtain ⟨inner, self2, hcount, hlen2, hw2, hchild2⟩ :=
      binary_row_count_total_weight nNodes self1 idx limit hchild1 hidx1 hocc
    rw [hcount]
    simp only [bind_ok]
    cases inner with
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨value, hnorm⟩ := binary_normalized_total column.kind n
      rw [hnorm]
      simp only [bind_ok]
      obtain ⟨rec, hrec⟩ := binary_recognized_total schema column value
      rw [hrec]
      simp only [bind_ok]
      have hweight2 : rowWeight self2 + 1 < UScalarTy.Usize.size := by omega
      have hidx2 : idx.val < self2.fields.val.length := by rw [hlen2]; exact hidx1
      cases rec with
      | Ok recognized =>
        cases recognized with
        | true =>
          obtain ⟨out, hput, hwput, hcout⟩ :=
            hputWord self2 idx hidx2 hweight2 value hchild2
          rw [hput]
          exact ⟨.Ok (), out, rfl, by omega, hcout⟩
        | false =>
          refine ⟨.Ok (), { self2 with unknown := true }, rfl, ?_, hchild2⟩
          change rowWeight self2 ≤ rowWeight self + 3
          omega
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok]
        change ∃ inner out,
          Result.ok (core.result.Result.Err e, self2) = Result.ok (inner, out) ∧
          rowWeight out ≤ rowWeight self + 3 ∧ RowChildren nNodes out
        exact ⟨.Err e, self2, rfl, by omega, hchild2⟩
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
      exact ⟨.Err e, self2, rfl, by omega, hchild2⟩
  · rw [ite_eq_right hrep]
    have hweight1' : rowWeight self1 + 1 < UScalarTy.Usize.size := by omega
    obtain ⟨value, hnorm⟩ := binary_normalized_total column.kind n
    rw [hnorm]
    simp only [bind_ok]
    obtain ⟨rec, hrec⟩ := binary_recognized_total schema column value
    rw [hrec]
    simp only [bind_ok]
    cases rec with
    | Ok recognized =>
      cases recognized with
      | true =>
        obtain ⟨out, hput, hwput, hcout⟩ :=
          hputWord self1 idx hidx1 hweight1' value hchild1
        rw [hput]
        exact ⟨.Ok (), out, rfl, by omega, hcout⟩
      | false =>
        refine ⟨.Ok (), { self1 with unknown := true }, rfl, ?_, hchild1⟩
        change rowWeight self1 ≤ rowWeight self + 3
        omega
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
      exact ⟨.Err e, self1, rfl, by omega, hchild1⟩

private theorem binary_packed_step_spec
    (nNodes : Nat) (schema : descriptor.schema.Schema) (column : descriptor.schema.Column)
    (bytes : Slice Std.U8) (kind : Std.U8) (limit : Std.Usize)
    (base : request.Row) (st : request.Row × Std.Usize)
    (hi : st.2.val ≤ bytes.val.length)
    (hbound : rowWeight base + 3 * bytes.val.length + 3 < UScalarTy.Usize.size)
    (hwInv : rowWeight st.1 ≤ rowWeight base + 3 * st.2.val)
    (hchild : RowChildren nNodes st.1) :
    ∃ flow,
      request.binary.Row.packed_loop.body schema column bytes kind limit st.1 st.2 =
        .ok flow ∧
      match flow with
      | .cont next =>
          st.2.val < bytes.val.length ∧
          st.2.val < next.2.val ∧
          next.2.val ≤ bytes.val.length ∧
          rowWeight next.1 ≤ rowWeight base + 3 * next.2.val ∧
          RowChildren nNodes next.1
      | .done res =>
          rowWeight res.2 ≤ rowWeight base + 3 * bytes.val.length ∧
          RowChildren nNodes res.2 := by
  classical
  unfold request.binary.Row.packed_loop.body
  dsimp only
  by_cases hlt : st.2 < Slice.len bytes
  · rw [ite_eq_left hlt]
    have hltv : st.2.val < bytes.val.length := hlt
    obtain ⟨left, rest, hsplit, hcat, hleftLen⟩ :=
      split_at_spec bytes st.2 hi
    rw [hsplit]
    simp only [bind_ok]
    have hrestLen : rest.val.length = bytes.val.length - st.2.val := by
      have hlen := congrArg List.length hcat
      simp only [List.length_append, hleftLen] at hlen
      omega
    obtain ⟨wr, hword, hwordBound⟩ := binary_word_total_bounds rest kind
    rw [hword]
    simp only [bind_ok]
    cases wr with
    | Ok p =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases p with
      | mk width word =>
        obtain ⟨wpos, wle⟩ := hwordBound
        have hwle : width.val ≤ bytes.val.length - st.2.val := by
          rw [← hrestLen]; exact wle
        have hroom : st.2.val + width.val < UScalarTy.Usize.size := by
          have := bytes.bound; omega
        have hweight : rowWeight st.1 + 3 < UScalarTy.Usize.size := by
          omega
        obtain ⟨inner, self1, hnum, hwnum, hchild1⟩ :=
          binary_row_numeric_total_weight nNodes st.1 schema column word limit hchild hweight
        rw [hnum]
        simp only [bind_ok]
        cases inner with
        | Ok u =>
          cases u
          simp only [bind_ok]
          obtain ⟨nextU, hadd, hnextVal⟩ := usize_add_val_ok st.2 width hroom
          rw [hadd]
          simp only [bind_ok]
          refine ⟨.cont (self1, nextU), rfl, ?_⟩
          refine ⟨hltv, ?_, ?_, ?_, hchild1⟩
          · rw [hnextVal]; omega
          · rw [hnextVal]; omega
          · change rowWeight self1 ≤ rowWeight base + 3 * nextU.val
            rw [hnextVal]
            have : 3 * st.2.val + 3 ≤ 3 * (st.2.val + width.val) := by omega
            omega
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, bind_ok]
          refine ⟨.done (.Err e, self1), rfl, ?_⟩
          refine ⟨?_, hchild1⟩
          change rowWeight self1 ≤ rowWeight base + 3 * bytes.val.length
          have hle : 3 * st.2.val + 3 ≤ 3 * bytes.val.length := by omega
          omega
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
      refine ⟨.done (.Err e, st.1), rfl, ?_⟩
      refine ⟨?_, hchild⟩
      change rowWeight st.1 ≤ rowWeight base + 3 * bytes.val.length
      have : 3 * st.2.val ≤ 3 * bytes.val.length := Nat.mul_le_mul_left 3 (Nat.le_of_lt hltv)
      omega
  · rw [ite_eq_right hlt]
    have hge : bytes.val.length ≤ st.2.val := Nat.le_of_not_gt hlt
    have hEq : st.2.val = bytes.val.length := Nat.le_antisymm hi hge
    refine ⟨.done (.Ok (), st.1), rfl, ?_⟩
    refine ⟨?_, hchild⟩
    rw [← hEq]; exact hwInv

theorem binary_row_packed_total_weight
    (nNodes : Nat) (self : request.Row) (schema : descriptor.schema.Schema)
    (column : descriptor.schema.Column) (bytes : Slice Std.U8)
    (kind : Std.U8) (limit : Std.Usize)
    (hchild : RowChildren nNodes self)
    (hbound : rowWeight self + 3 * bytes.val.length + 3 < UScalarTy.Usize.size) :
    ∃ inner : core.result.Result Unit request.DecodeError, ∃ out : request.Row,
      request.binary.Row.packed self schema column bytes kind limit = .ok (inner, out) ∧
      rowWeight out ≤ rowWeight self + 3 * bytes.val.length ∧
      RowChildren nNodes out := by
  classical
  unfold request.binary.Row.packed
  let body : request.Row × Std.Usize →
      Result (ControlFlow (request.Row × Std.Usize)
        (core.result.Result Unit request.DecodeError × request.Row)) :=
    fun st => request.binary.Row.packed_loop.body schema column bytes kind limit st.1 st.2
  let Inv : request.Row × Std.Usize → Prop := fun st =>
    st.2.val ≤ bytes.val.length ∧
    rowWeight st.1 ≤ rowWeight self + 3 * st.2.val ∧
    RowChildren nNodes st.1
  let rank : request.Row × Std.Usize → Nat := fun st => bytes.val.length - st.2.val
  let Post : core.result.Result Unit request.DecodeError × request.Row → Prop :=
    fun res => rowWeight res.2 ≤ rowWeight self + 3 * bytes.val.length ∧
      RowChildren nNodes res.2
  have hstep := fun st (hst : Inv st) =>
    binary_packed_step_spec nNodes schema column bytes kind limit self st
      hst.1 hbound hst.2.1 hst.2.2
  have hbody : ∀ st, Inv st → ∃ flow, body st = .ok flow := by
    intro st hst; obtain ⟨flow, hf, _⟩ := hstep st hst; exact ⟨flow, hf⟩
  have hInv : ∀ st, Inv st → ∀ nxt, body st = .ok (.cont nxt) → Inv nxt := by
    intro st hst nxt hc
    obtain ⟨flow, hf, hs⟩ := hstep st hst
    change request.binary.Row.packed_loop.body schema column bytes kind limit
      st.1 st.2 = Result.ok (ControlFlow.cont nxt) at hc
    rw [hf] at hc
    cases hc
    exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  have hrank : ∀ st nxt, Inv st → body st = .ok (.cont nxt) →
      rank nxt < rank st := by
    intro st nxt hst hc
    obtain ⟨flow, hf, hs⟩ := hstep st hst
    change request.binary.Row.packed_loop.body schema column bytes kind limit
      st.1 st.2 = Result.ok (ControlFlow.cont nxt) at hc
    rw [hf] at hc
    cases hc
    dsimp [rank]
    omega
  have hfit : ∀ st, Inv st → rank st + 1 ≤ LoopBound.steps st := by
    intro st hst
    rcases st with ⟨row, i⟩
    rcases hst with ⟨hile, _hw, _hc⟩
    dsimp only at hile
    dsimp only [rank]
    simp only [LoopBound.steps]
    change bytes.val.length - i.val + 1 ≤ UScalarTy.Usize.size - i.val
    have hle : bytes.val.length + 1 ≤ UScalarTy.Usize.size := by
      have hb := bytes.bound
      rw [usize_size] at hb ⊢
      omega
    have heq : bytes.val.length - i.val + 1 = bytes.val.length + 1 - i.val := by omega
    rw [heq]
    exact Nat.sub_le_sub_right hle i.val
  have hdone : ∀ st res, Inv st → body st = .ok (.done res) → Post res := by
    intro st res hst hd
    obtain ⟨flow, hf, hs⟩ := hstep st hst
    change request.binary.Row.packed_loop.body schema column bytes kind limit
      st.1 st.2 = Result.ok (ControlFlow.done res) at hd
    rw [hf] at hd
    cases hd
    exact hs
  have htot := RequestTotalLaws.loop_total_of_invariant_post body Inv rank Post
    hInv hfit hbody hrank hdone
  obtain ⟨res, hloop, hpost⟩ :=
    htot (self, (⟨0, by decide⟩ : Std.Usize)) ⟨Nat.zero_le _, by simp [rowWeight], hchild⟩
  refine ⟨res.1, res.2, ?_, hpost.1, hpost.2⟩
  simpa [body, request.binary.Row.packed_loop, request.binary.Row.packed] using hloop


-- ---------------------------------------------------------------------------
-- Exact decoder refusal and conditional totality wrappers

theorem binary_decode_too_large_complete (schema : descriptor.schema.Schema)
    (method : descriptor.Method) (bytes : Slice Std.U8)
    (big : 4194304 < bytes.val.length) :
    request.binary.decode schema method bytes = .ok (.Err .TooLarge) :=
  RequestTotalLaws.binary_decode_too_large schema method bytes big

theorem binary_decode_total_complete (schema : descriptor.schema.Schema)
    (method : descriptor.Method) (bytes : Slice Std.U8)
    (hLoop : ∀ (decoder : request.binary.Decoder) (offset : Std.Usize),
      Total (request.binary.decode_loop schema method.rpc method.input
        method.disposition method.effect method.requirements method.address
        method.batch method.item_filter method.server_streaming method.writer
        bytes decoder offset)) :
    Total (request.binary.decode schema method bytes) :=
  RequestTotalLaws.binary_decode_total schema method bytes hLoop

theorem json_decode_too_large_complete (schema : descriptor.schema.Schema)
    (method : descriptor.Method) (bytes : Slice Std.U8)
    (big : 4194304 < bytes.val.length) :
    request.json.decode schema method bytes = .ok (.Err .TooLarge) :=
  AuthzProof.ProtoJson.decode_oversized schema method bytes big

theorem json_decode_total_complete (schema : descriptor.schema.Schema)
    (method : descriptor.Method) (bytes : Slice Std.U8)
    (hparse : Total (json.parse bytes false))
    (hLoop : ∀ (v1 : alloc.vec.Vec json.Value) (i : Std.Usize)
        (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
        (idx : Std.Usize),
      Total (request.json.decode_loop schema method.rpc method.input
        method.disposition method.effect method.requirements method.address
        method.batch method.item_filter method.server_streaming method.writer
        v1 i rows work idx)) :
    Total (request.json.decode schema method bytes) :=
  RequestTotalLaws.json_decode_total schema method bytes hparse hLoop

-- ---------------------------------------------------------------------------
-- Binding wrappers with explicit remaining premises

theorem bind_message_with_aliases_total_complete
    (method : descriptor.Method) (message : request.Message) (aliases : Slice alias.Alias)
    (hCollect : ∀ (r : descriptor.Requirement) (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.collect_requirement message method r operation items parent_items aliases))
    (hApplyWriter : ∀ (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.apply_writer message method operation items parent_items aliases))
    (hCollectPermission : ∀ (binding : descriptor.Binding)
        (permission : descriptor.Permission),
      Total (request.collect_permission message binding permission aliases))
    (hBatchHoisted : ∀ (m : descriptor.Method),
      Total (request.batch_hoisted_conflict message m))
    (hBatchInvalid : ∀ (m : descriptor.Method),
      Total (request.batch_items_invalid message m))
    (hHoistedAllow : ∀ (m : descriptor.Method),
      Total (request.hoisted_allow_missing message m))
    (hBatchPartial : ∀ (m : descriptor.Method),
      Total (request.batch_partial m message))
    (hFlag : ∀ (bytes : Slice Std.U8), Total (request.flag message bytes)) :
    Total (request.bind_message_with_aliases method message aliases) :=
  RequestTotalLaws.bind_message_with_aliases_total method message aliases hCollect
    hApplyWriter hCollectPermission hBatchHoisted hBatchInvalid hHoistedAllow
    hBatchPartial hFlag

theorem bind_with_aliases_with_total
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (body : request.Body) (aliases : Slice alias.Alias)
    (hBinary : ∀ bytes : Slice Std.U8,
      Total (request.binary.decode schema method bytes))
    (hJson : ∀ bytes : Slice Std.U8,
      Total (request.json.decode schema method bytes))
    (hBind : ∀ message : request.Message,
      Total (request.bind_message_with_aliases method message aliases)) :
    Total (request.bind_with_aliases schema method body aliases) :=
  RequestTotalLaws.bind_with_aliases_total schema method body aliases
    hBinary hJson hBind

theorem bind_with_aliases_with_total_rows_nonempty
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (body : request.Body) (aliases : Slice alias.Alias)
    (hBinary : ∀ bytes : Slice Std.U8,
      Total (request.binary.decode schema method bytes))
    (hJson : ∀ bytes : Slice Std.U8,
      Total (request.json.decode schema method bytes))
    (hCollect : ∀ (message : request.Message) (r : descriptor.Requirement)
        (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.collect_requirement message method r operation items parent_items aliases))
    (hApplyWriter : ∀ (message : request.Message)
        (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.apply_writer message method operation items parent_items aliases))
    (hCollectPermission : ∀ (message : request.Message)
        (binding : descriptor.Binding) (permission : descriptor.Permission),
      Total (request.collect_permission message binding permission aliases))
    (hBatchHoisted : ∀ (message : request.Message) (m : descriptor.Method),
      Total (request.batch_hoisted_conflict message m))
    (hBatchInvalid : ∀ (message : request.Message) (m : descriptor.Method),
      Total (request.batch_items_invalid message m))
    (hRowsNonempty : ∀ (message : request.Message), message.rows.val ≠ []) :
    Total (request.bind_with_aliases schema method body aliases) := by
  apply RequestTotalLaws.bind_with_aliases_total schema method body aliases hBinary hJson
  intro message
  exact RequestTotalLaws.bind_message_with_aliases_total_rows_nonempty method message
    aliases (hRowsNonempty message) (hCollect message) (hApplyWriter message)
    (hCollectPermission message) (hBatchHoisted message) (hBatchInvalid message)

end AuthzProof.RequestTotalComplete
