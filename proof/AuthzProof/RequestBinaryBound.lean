module
public import AuthzProof.ShapeBound

/-! Standalone totality and output-shape bounds for `request.binary.decode`.

    For any `schema`, `method`, and raw `bytes : Slice Std.U8`:
    1. `request.binary.decode schema method bytes` returns `.ok r`
       (never `.fail` or `.exhausted`).
    2. Whenever `request.binary.decode schema method bytes = .ok (.Ok msg)`:
       - `0 < msg.rows.val.length` (root row 0 exists),
       - every `Value.Message idx` in any row satisfies `idx.val < msg.rows.val.length`,
       - every `Value.Bytes b` in any row satisfies `b.val.length ≤ bytes.val.length`
         and `b.val.length ≤ 4194304`. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open AuthzProof.ShapeBound (loop_invariant bind_ok_iff index_eq)

namespace AuthzProof.RequestBinaryBound

set_option maxHeartbeats 2000000

/-! ## Section 1: Basic helper lemmas -/

private theorem usize_size : UScalarTy.Usize.size = 18446744073709551616 := rfl
private theorem u8_size : UScalarTy.U8.size = 256 := rfl
private theorem u64_size : UScalarTy.U64.size = 18446744073709551616 := rfl

private theorem branch_eq {α ε : Type} (r : core.result.Result α ε) :
    core.result.Result.Insts.CoreOpsTry.branch r =
      (match r with
       | .Ok x => .ok (.Continue x)
       | .Err e => .ok (.Break (.Err e))) := by
  cases r <;> rfl

private theorem from_residual_eq {α ε : Type} (r : core.result.Result Never ε) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame ε) r =
      (match r with
       | .Err e => Result.ok (core.result.Result.Err e)) := by
  cases r with
  | Ok x => cases x
  | Err e => rfl

private theorem to_vec_u8 (s : Slice Std.U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok s :=
  alloc.slice.Slice.to_vec_eq_self_iff.mpr fun _ _ => rfl

private theorem split_at_of_le {α : Type} (xs : Slice α) (i : Std.Usize)
    (h : i.val ≤ xs.val.length) :
    ∃ left right, core.slice.Slice.split_at xs i = .ok (left, right) ∧
      left.val = xs.val.take i.val ∧ right.val = xs.val.drop i.val := by
  rw [core.slice.Slice.split_at, ite_eq_left h]
  exact ⟨_, _, rfl, rfl, suffix_eq_drop _ _⟩

private theorem split_at_val {α : Type} {xs left right : Slice α} {i : Std.Usize}
    (h : core.slice.Slice.split_at xs i = .ok (left, right)) :
    i.val ≤ xs.val.length ∧ left.val = xs.val.take i.val ∧ right.val = xs.val.drop i.val := by
  unfold core.slice.Slice.split_at at h
  split at h
  · rename_i hle
    cases h
    exact ⟨hle, rfl, suffix_eq_drop _ _⟩
  · cases h

private theorem vec_index_mut_eq {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      .ok (v.val[i.val]'h, v.set i) := by
  rw [alloc.vec.Vec.index_mut_usize_eq, alloc.vec.Vec.deref_eq]
  exact Slice.index_mut_usize_of_lt v i h

private theorem list_exists_snoc {α : Type} : ∀ (l : List α), l ≠ [] →
    ∃ (front : List α) (last : α), l = front ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ =>
    let ⟨front, last, h⟩ := list_exists_snoc (y :: rest) (List.cons_ne_nil _ _)
    ⟨x :: front, last, by rw [h]; rfl⟩

private theorem vec_pop_eq_of_nonempty {α : Type} (v : alloc.vec.Vec α)
    (h : 0 < v.val.length) :
    ∃ top rest, alloc.vec.Vec.pop v = .ok (some top, rest) ∧
      rest.val = v.val.dropLast ∧ rest.val.length = v.val.length - 1 ∧
      v.val = rest.val ++ [top] := by
  have hne : v.val ≠ [] := List.ne_nil_of_length_pos h
  obtain ⟨restList, top, hsplit⟩ := list_exists_snoc v.val hne
  have hlen : restList.length < UScalarTy.Usize.size := by
    have := v.bound
    have : v.val.length = restList.length + 1 := by rw [hsplit]; simp
    omega
  refine ⟨top, ⟨restList, hlen⟩, ?_, ?_, ?_, hsplit⟩
  · simp [alloc.vec.Vec.pop_eq, hsplit]; rw [hsplit, List.dropLast_concat]
  · change restList = v.val.dropLast; rw [hsplit, List.dropLast_concat]
  · change restList.length = v.val.length - 1; rw [hsplit]; simp

private theorem slice_set_val {α : Type} (v : Slice α) (i : Std.Usize) (x : α) :
    (Slice.set v i x).val = v.val.set i.val x := rfl

private theorem mem_list_set {α : Type} {l : List α} {i : Nat} {x y : α}
    (h : y ∈ l.set i x) : y = x ∨ y ∈ l := by
  rw [List.mem_iff_getElem] at h
  obtain ⟨j, hj, hget⟩ := h
  rw [List.length_set] at hj
  rw [List.getElem_set (by rw [List.length_set]; exact hj)] at hget
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte] at hget
    exact .inl hget.symm
  · simp only [hij, ↓reduceIte] at hget
    exact .inr (List.mem_iff_getElem.mpr ⟨j, hj, hget⟩)

private theorem list_mem_le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp only [List.sum_cons]; omega
    · have := ih ht; simp only [List.sum_cons]; omega

private theorem list_map_sum_set_le_add {α : Type} (f : α → Nat)
    (l : List α) (i : Nat) (x : α) (h : i < l.length) (k : Nat)
    (hx : f x ≤ f (l[i]'h) + k) :
    ((l.set i x).map f).sum ≤ (l.map f).sum + k := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero =>
      change f x ≤ f a + k at hx
      simp only [List.set, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.set, List.map_cons, List.sum_cons]
      have hi : i < t.length := Nat.succ_lt_succ_iff.mp h
      have hx' : f x ≤ f (t[i]'hi) + k := by simpa using hx
      have hle := ih i hi hx'
      omega

private theorem loop_total_post {α β : Type} [LoopBound α]
    (body : α → Result (ControlFlow α β)) (Inv : α → Prop) (rank : α → Nat)
    (Post : β → Prop)
    (hInv : ∀ x y, Inv x → body x = .ok (.cont y) → Inv y)
    (hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x)
    (hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow)
    (hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x)
    (hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post y)
    {x : α} (hx : Inv x) : ∃ y, loop body x = .ok y ∧ Post y := by
  have hrun : ∀ n, ∀ x, Inv x → rank x = n →
      ∃ m y, m ≤ rank x + 1 ∧ Runs body x m (.ok y) ∧ Post y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hrankx
      obtain ⟨flow, hflow⟩ := hbody x hx
      cases flow with
      | done y =>
        exact ⟨1, y, by omega, .done hflow, hdone x y hx hflow⟩
      | cont y =>
        have hy := hInv x y hx hflow
        have hlt := hrank x y hx hflow
        obtain ⟨m, z, hm, run, post⟩ := ih (rank y) (by omega) y hy rfl
        exact ⟨m + 1, z, by omega, .cont hflow run, post⟩
  obtain ⟨m, y, hm, run, post⟩ := hrun (rank x) x hx rfl
  refine ⟨y, ?_, post⟩
  have hle : m ≤ LoopBound.steps x := Nat.le_trans hm (hfit x hx)
  simpa [loop] using run.iterate_eq hle

private theorem loop_total {α β : Type} [LoopBound α]
    (body : α → Result (ControlFlow α β)) (Inv : α → Prop) (rank : α → Nat)
    (hInv : ∀ x y, Inv x → body x = .ok (.cont y) → Inv y)
    (hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x)
    (hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow)
    (hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x)
    {x : α} (hx : Inv x) : ∃ y, loop body x = .ok y := by
  obtain ⟨y, hy, _⟩ := loop_total_post body Inv rank (fun _ => True) hInv hfit hbody hrank
    (fun _ _ _ _ => trivial) hx
  exact ⟨y, hy⟩

/-! ## Section 2: Weight and invariant definitions -/

def fieldWeight (f : request.Field) : Nat :=
  1 + f.values.val.length + f.occurrences.val

def rowWeight (r : request.Row) : Nat :=
  1 + (r.fields.val.map fieldWeight).sum

def rowsWeight (rows : alloc.vec.Vec request.Row) : Nat :=
  (rows.val.map rowWeight).sum

def decoderWeight (d : request.binary.Decoder) : Nat :=
  rowsWeight d.rows + d.frames.val.length

private theorem fieldWeight_le_rowWeight {r : request.Row} {f : request.Field}
    (hf : f ∈ r.fields.val) : fieldWeight f ≤ rowWeight r := by
  unfold rowWeight
  have := list_mem_le_sum (List.mem_map.mpr ⟨f, hf, rfl⟩ : fieldWeight f ∈ r.fields.val.map fieldWeight)
  omega

private theorem rowWeight_le_rowsWeight {rows : alloc.vec.Vec request.Row} {r : request.Row}
    (hr : r ∈ rows.val) : rowWeight r ≤ rowsWeight rows := by
  unfold rowsWeight
  exact list_mem_le_sum (List.mem_map.mpr ⟨r, hr, rfl⟩)

private theorem rows_len_le_rowsWeight (rows : alloc.vec.Vec request.Row) :
    rows.val.length ≤ rowsWeight rows := by
  unfold rowsWeight
  induction rows.val with
  | nil => simp
  | cons r rs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have : 1 ≤ rowWeight r := by unfold rowWeight; omega
    omega

private theorem fields_len_le_rowWeight (r : request.Row) :
    r.fields.val.length ≤ rowWeight r := by
  unfold rowWeight
  have h : r.fields.val.length ≤ (r.fields.val.map fieldWeight).sum := by
    induction r.fields.val with
    | nil => simp
    | cons f fs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have : 1 ≤ fieldWeight f := by unfold fieldWeight; omega
      omega
  omega

private theorem values_len_le_fieldWeight (f : request.Field) :
    f.values.val.length ≤ fieldWeight f := by
  unfold fieldWeight; omega

private theorem occurrences_le_fieldWeight (f : request.Field) :
    f.occurrences.val ≤ fieldWeight f := by
  unfold fieldWeight; omega

private theorem rowsWeight_set_le_add (rows : alloc.vec.Vec request.Row) (i : Std.Usize)
    (r : request.Row) (hi : i.val < rows.val.length) (k : Nat)
    (hr : rowWeight r ≤ rowWeight (rows.val[i.val]'hi) + k) :
    rowsWeight (rows.set i r) ≤ rowsWeight rows + k := by
  unfold rowsWeight
  rw [slice_set_val]
  exact list_map_sum_set_le_add rowWeight rows.val i.val r hi k hr

private theorem rowWeight_set_field_le_add (r : request.Row) (i : Std.Usize)
    (f : request.Field) (hi : i.val < r.fields.val.length) (k : Nat)
    (hf : fieldWeight f ≤ fieldWeight (r.fields.val[i.val]'hi) + k) :
    rowWeight { r with fields := r.fields.set i f } ≤ rowWeight r + k := by
  unfold rowWeight
  simp only [slice_set_val]
  have := list_map_sum_set_le_add fieldWeight r.fields.val i.val f hi k hf
  omega

/-- Output value bound: message indices stay in `[0, numRows)` and byte
    payloads stay within `maxBytes`. -/
def ValueOk (numRows maxBytes : Nat) : request.Value → Prop
  | .Word _ => True
  | .Bytes b => b.val.length ≤ maxBytes
  | .Message idx => idx.val < numRows

def FieldOk (numRows maxBytes : Nat) (f : request.Field) : Prop :=
  ∀ v ∈ f.values.val, ValueOk numRows maxBytes v

def RowOk (numRows maxBytes : Nat) (r : request.Row) : Prop :=
  ∀ f ∈ r.fields.val, FieldOk numRows maxBytes f

def RowsOk (rows : alloc.vec.Vec request.Row) (maxBytes : Nat) : Prop :=
  ∀ r ∈ rows.val, RowOk rows.val.length maxBytes r

private theorem ValueOk.mono {n n' m m' : Nat} {v : request.Value}
    (hn : n ≤ n') (hm : m ≤ m') (h : ValueOk n m v) : ValueOk n' m' v := by
  cases v with
  | Word _ => trivial
  | Bytes b => exact Nat.le_trans h hm
  | Message idx => exact Nat.lt_of_lt_of_le h hn

private theorem FieldOk.mono {n n' m m' : Nat} {f : request.Field}
    (hn : n ≤ n') (hm : m ≤ m') (h : FieldOk n m f) : FieldOk n' m' f :=
  fun v hv => (h v hv).mono hn hm

private theorem RowOk.mono {n n' m m' : Nat} {r : request.Row}
    (hn : n ≤ n') (hm : m ≤ m') (h : RowOk n m r) : RowOk n' m' r :=
  fun f hf => (h f hf).mono hn hm

private theorem rowOk_empty (n m : Nat) :
    RowOk n m { fields := alloc.vec.Vec.new request.Field, unknown := false } := by
  intro f hf; simp [alloc.vec.Vec.new] at hf

private theorem rowsOk_set {rows : alloc.vec.Vec request.Row} {m : Nat}
    {i : Std.Usize} {r : request.Row}
    (hrows : RowsOk rows m) (hr : RowOk rows.val.length m r) :
    RowsOk (rows.set i r) m := by
  intro x hx
  have hlen : (rows.set i r).val.length = rows.val.length := by simp [slice_set_val]
  rw [hlen]
  rw [slice_set_val] at hx
  rcases mem_list_set hx with rfl | hmem
  · exact hr
  · exact hrows x hmem

private theorem rowsOk_push_empty {rows : alloc.vec.Vec request.Row} {m : Nat}
    (hrows : RowsOk rows m) (hcap : rows.val.length + 1 < UScalarTy.Usize.size) :
    RowsOk ⟨rows.val ++ [{ fields := alloc.vec.Vec.new request.Field, unknown := false }],
      by simpa using hcap⟩ m := by
  intro x hx
  have hlen : (rows.val ++ [({ fields := alloc.vec.Vec.new request.Field, unknown := false } : request.Row)]).length =
      rows.val.length + 1 := by simp
  rw [hlen]
  rcases List.mem_append.mp hx with hmem | hmem
  · exact (hrows x hmem).mono (Nat.le_succ _) (Nat.le_refl _)
  · have : x = ({ fields := alloc.vec.Vec.new request.Field, unknown := false } : request.Row) := by
      simpa using hmem
    subst this
    exact rowOk_empty _ _

def FrameOk (f : request.binary.Frame) (numRows numMsgs bytesLen : Nat) : Prop :=
  f.row.val < numRows ∧
  f.end.val ≤ bytesLen ∧
  (∀ m, f.message = some m → m.val < numMsgs)

def FramesEndChain : List request.binary.Frame → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b.end.val ≤ a.end.val ∧ FramesEndChain (b :: rest)

private theorem framesEndChain_dropLast : ∀ (l : List request.binary.Frame),
    FramesEndChain l → FramesEndChain l.dropLast
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | _ :: b :: c :: rest, ⟨h1, h2⟩ => ⟨h1, framesEndChain_dropLast (b :: c :: rest) h2⟩

private theorem framesEndChain_append_singleton (l : List request.binary.Frame)
    (top f : request.binary.Frame)
    (h : FramesEndChain (l ++ [top])) (hle : f.end.val ≤ top.end.val) :
    FramesEndChain (l ++ [top, f]) := by
  induction l with
  | nil => exact ⟨hle, trivial⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      obtain ⟨h1, _⟩ := h
      exact ⟨h1, hle, trivial⟩
    | cons b rs =>
      obtain ⟨h1, h2⟩ := h
      exact ⟨h1, ih h2⟩

private theorem framesEndChain_last_pair (l : List request.binary.Frame)
    (a b : request.binary.Frame)
    (h : FramesEndChain (l ++ [a, b])) : b.end.val ≤ a.end.val := by
  induction l with
  | nil => exact h.1
  | cons _ rest ih =>
    cases rest with
    | nil => exact h.2.1
    | cons _ _ => exact ih h.2

/-- Full invariant for `request.binary.decode_loop`. -/
def DecodeInv (numMsgs bytesLen : Nat) (d : request.binary.Decoder) (off : Std.Usize) : Prop :=
  bytesLen ≤ 4194304 ∧
  off.val ≤ bytesLen ∧
  0 < d.rows.val.length ∧
  decoderWeight d ≤ 2 + 5 * off.val ∧
  RowsOk d.rows bytesLen ∧
  (∀ f ∈ d.frames.val, FrameOk f d.rows.val.length numMsgs bytesLen) ∧
  FramesEndChain d.frames.val ∧
  (∀ top, d.frames.val.getLast? = some top → off.val ≤ top.end.val)

/-! ## Section 3: Leaf helper totality -/

private theorem message_id_total (schema : descriptor.schema.Schema) (target : name.Text) :
    ∃ r, request.binary.message_id schema target = .ok r ∧
      ∀ idx, r = .Ok idx → idx.val < schema.messages.val.length := by
  refine loop_total_post
    (body := fun i => request.binary.message_id_loop.body schema target i)
    (Inv := fun (i : Std.Usize) => i.val ≤ schema.messages.val.length)
    (rank := fun (i : Std.Usize) => schema.messages.val.length - i.val)
    (Post := fun r => ∀ idx, r = .Ok idx → idx.val < schema.messages.val.length)
    (x := (⟨0, by decide⟩ : Std.Usize)) ?_ ?_ ?_ ?_ ?_ (Nat.zero_le _)
  · intro i j hi hb
    unfold request.binary.message_id_loop.body at hb
    simp only at hb
    split at hb
    · rename_i hlt
      simp only [index_eq _ _ hlt, bind_ok, Lookup.equal] at hb
      split at hb
      · cases hb
      · obtain ⟨next, hnext, hb⟩ := bind_ok_iff.mp hb
        cases hb
        have : j.val = i.val + 1 := UScalar.add_eq_ok_iff.mp hnext
        have hlt' : i.val < schema.messages.val.length := hlt
        omega
    · cases hb
  · intro i hi
    simp only [LoopBound.steps]
    have := schema.messages.bound
    omega
  · intro i hi
    unfold request.binary.message_id_loop.body
    simp only
    by_cases hlt : i.val < schema.messages.val.length
    · have hlt' : i < alloc.vec.Vec.len schema.messages := hlt
      simp only [ite_eq_left hlt', index_eq _ _ hlt, bind_ok, Lookup.equal]
      split
      · exact ⟨_, rfl⟩
      · have hsafe : i.val + 1 < UScalarTy.Usize.size := by have := schema.messages.bound; omega
        refine ⟨.cont ⟨i.val + 1, hsafe⟩, ?_⟩
        simp [UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hsafe]
    · have hge : ¬ i < alloc.vec.Vec.len schema.messages := hlt
      simp [ite_eq_right hge]
  · intro i j hi hb
    unfold request.binary.message_id_loop.body at hb
    simp only at hb
    split at hb
    · rename_i hlt
      simp only [index_eq _ _ hlt, bind_ok, Lookup.equal] at hb
      split at hb
      · cases hb
      · obtain ⟨next, hnext, hb⟩ := bind_ok_iff.mp hb
        cases hb
        have : j.val = i.val + 1 := UScalar.add_eq_ok_iff.mp hnext
        have hlt' : i.val < schema.messages.val.length := hlt
        omega
    · cases hb
  · intro i r hi hb idx hr
    unfold request.binary.message_id_loop.body at hb
    simp only at hb
    split at hb
    · rename_i hlt
      simp only [index_eq _ _ hlt, bind_ok, Lookup.equal] at hb
      split at hb
      · cases hb; cases hr; exact hlt
      · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb; cases hb
    · cases hb; cases hr

private theorem child_type_total (col : descriptor.schema.Column)
    (schema : descriptor.schema.Schema) (map_entry : Bool) :
    ∃ r, request.binary.Column.child_type col schema map_entry = .ok r ∧
      ∀ idx g, r = .Ok (idx, g) → idx.val < schema.messages.val.length := by
  unfold request.binary.Column.child_type
  cases col.type_name with
  | none => exact ⟨_, rfl, by intro _ _ h; cases h⟩
  | some name1 =>
    obtain ⟨r, hr, hbound⟩ := message_id_total schema name1
    simp only [hr, bind_ok, branch_eq]
    cases r with
    | Err e =>
      exact ⟨.Err e, by simp only [bind_ok, from_residual_eq], by intro _ _ h; cases h⟩
    | Ok idx =>
      have hlt := hbound idx rfl
      by_cases hd : col.delimited
      · by_cases hm : map_entry
        · exact ⟨.Ok (idx, false), by simp [hd, hm], fun _ _ h => by cases h; exact hlt⟩
        · exact ⟨.Ok (idx, !schema.messages.val[idx.val].map_entry),
            by simp [hd, hm, Slice.index_usize_of_lt _ _ hlt],
            fun _ _ h => by cases h; exact hlt⟩
      · exact ⟨.Ok (idx, false), by simp [hd], fun _ _ h => by cases h; exact hlt⟩

private theorem encoding_total (kind : Std.U8) :
    ∃ r, request.binary.encoding kind = .ok r := by
  unfold request.binary.encoding
  split
  · split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

private theorem normalized_total (kind : Std.U8) (raw : Std.U64) :
    ∃ v, request.binary.normalized kind raw = .ok v := by
  unfold request.binary.normalized
  cases kind with
  | mk v hv =>
    by_cases h17 : v = 17
    · subst h17
      let n : Std.U64 := UScalar.cast .U64 (UScalar.cast .U32 raw)
      have h32 : (UScalar.cast .U32 raw).val < 4294967296 := (UScalar.cast .U32 raw).bound
      have hn_le : n.val ≤ 4294967295 := by
        have h64 : n.val = (UScalar.cast .U32 raw).val % 18446744073709551616 := rfl
        rw [h64]; omega
      have hmod : n % (⟨2, by decide⟩ : Std.U64) =
          Result.ok ⟨n.val % 2, by have := n.bound; omega⟩ :=
        UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
      have hdiv : n / (⟨2, by decide⟩ : Std.U64) =
          Result.ok ⟨n.val / 2, by have := n.bound; omega⟩ :=
        UScalar.div_eq_ok_iff.mpr ⟨by decide, rfl⟩
      change ∃ w, (do
        let i ← n % (⟨2, by decide⟩ : Std.U64)
        if i = (⟨0, by decide⟩ : Std.U64)
        then n / (⟨2, by decide⟩ : Std.U64)
        else do
          let i1 ← lift (UScalar.cast .U64 core.num.U32.MAX)
          let i2 ← n / (⟨2, by decide⟩ : Std.U64)
          i1 - i2) = .ok w
      simp only [hmod, bind_ok]
      split
      · exact ⟨_, hdiv⟩
      · simp only [lift, bind_ok, hdiv]
        have hle : (⟨n.val / 2, by have := n.bound; omega⟩ : Std.U64).val ≤
            (UScalar.cast .U64 core.num.U32.MAX).val := by
          change n.val / 2 ≤ 4294967295; omega
        exact ⟨_, UScalar.sub_of_le _ _ hle⟩
    · by_cases h18 : v = 18
      · subst h18
        have hmod : raw % (⟨2, by decide⟩ : Std.U64) =
            Result.ok ⟨raw.val % 2, by have := raw.bound; omega⟩ :=
          UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
        have hdiv : raw / (⟨2, by decide⟩ : Std.U64) =
            Result.ok ⟨raw.val / 2, by have := raw.bound; omega⟩ :=
          UScalar.div_eq_ok_iff.mpr ⟨by decide, rfl⟩
        change ∃ w, (do
          let i ← raw % (⟨2, by decide⟩ : Std.U64)
          if i = (⟨0, by decide⟩ : Std.U64)
          then raw / (⟨2, by decide⟩ : Std.U64)
          else do
            let i1 ← raw / (⟨2, by decide⟩ : Std.U64)
            core.num.U64.MAX - i1) = .ok w
        simp only [hmod, bind_ok]
        split
        · exact ⟨_, hdiv⟩
        · simp only [hdiv, bind_ok]
          have hle : (⟨raw.val / 2, by have := raw.bound; omega⟩ : Std.U64).val ≤
              core.num.U64.MAX.val := by
            have := raw.bound
            change raw.val / 2 ≤ 18446744073709551615
            have : UScalarTy.U64.size = 18446744073709551616 := rfl
            omega
          exact ⟨_, UScalar.sub_of_le _ _ hle⟩
      · by_cases h5 : v = 5
        · subst h5; exact ⟨_, rfl⟩
        · by_cases h13 : v = 13
          · subst h13; exact ⟨_, rfl⟩
          · by_cases h14 : v = 14
            · subst h14; exact ⟨_, rfl⟩
            · by_cases h8 : v = 8
              · subst h8; exact ⟨_, rfl⟩
              · exact ⟨raw, by split <;> (try simp_all); try (split <;> simp_all)⟩

private theorem declared_total (values : Slice (name.Text × Std.I32)) (n : Std.I32) :
    ∃ b, request.binary.declared values n = .ok b := by
  unfold request.binary.declared request.binary.declared_loop
  simp only [core.slice.iter.into_iter_eq_ok, bind_ok]
  refine loop_total
    (body := fun it => request.binary.declared_loop.body n it)
    (Inv := fun (it : Iter (name.Text × Std.I32)) => it.remaining.length ≤ values.val.length)
    (rank := fun (it : Iter (name.Text × Std.I32)) => it.remaining.length)
    (x := ⟨values.val⟩) ?_ ?_ ?_ ?_ (Nat.le_refl _)
  · rintro ⟨xs⟩ ⟨ys⟩ _ hb
    cases xs with
    | nil => simp [request.binary.declared_loop.body] at hb
    | cons x xs =>
      simp only [request.binary.declared_loop.body, IteratorSliceIter.next_cons, bind_ok] at hb
      split at hb
      · cases hb
      · cases hb; simp only [List.length_cons] at *; omega
  · rintro ⟨xs⟩ _
    simp only [LoopBound.steps]
    omega
  · rintro ⟨xs⟩ _
    cases xs with
    | nil => exact ⟨_, rfl⟩
    | cons x xs =>
      simp only [request.binary.declared_loop.body, IteratorSliceIter.next_cons, bind_ok]
      split <;> exact ⟨_, rfl⟩
  · rintro ⟨xs⟩ ⟨ys⟩ _ hb
    cases xs with
    | nil => simp [request.binary.declared_loop.body] at hb
    | cons x xs =>
      simp only [request.binary.declared_loop.body, IteratorSliceIter.next_cons, bind_ok] at hb
      split at hb
      · cases hb
      · cases hb; simp

private theorem recognized_total (schema : descriptor.schema.Schema)
    (col : descriptor.schema.Column) (n : Std.U64) :
    ∃ r, request.binary.recognized schema col n = .ok r := by
  unfold request.binary.recognized
  split
  · exact ⟨_, rfl⟩
  · cases col.type_name with
    | none => exact ⟨_, rfl⟩
    | some name1 =>
      obtain ⟨found, hfound, _⟩ := Lookup.enumeration schema name1
      simp only [hfound, bind_ok]
      cases found with
      | none => exact ⟨_, rfl⟩
      | some e =>
        cases hc : e.closed with
        | false => exact ⟨core.result.Result.Ok true, by simp [hc]⟩
        | true =>
          obtain ⟨b, hb⟩ := declared_total e.values (UScalar.hcast .I32 n)
          exact ⟨core.result.Result.Ok b, by simp [hc, lift, hb]⟩

private theorem item_limit_total (method : descriptor.Method) (row : Std.Usize) (field : name.Text) :
    ∃ lim, request.Method.item_limit method row field = .ok lim := by
  unfold request.Method.item_limit
  split
  · cases method.batch with
    | none => exact ⟨_, rfl⟩
    | some b =>
      simp only [Lookup.equal, bind_ok]
      split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem if_ok_exists {α : Type} (c : Prop) [Decidable c] {t e : Result α}
    (ht : ∃ x, t = .ok x) (he : ∃ x, e = .ok x) : ∃ x, (if c then t else e) = .ok x := by
  by_cases hc : c
  · simpa [hc] using ht
  · simpa [hc] using he

private theorem if_cont_eq {α β : Type} (c : Prop) [Decidable c] {t e : Result (ControlFlow α β)}
    {P : α → Prop} (ht : ∀ s, t = .ok (.cont s) → P s) (he : ∀ s, e = .ok (.cont s) → P s)
    {s : α} (h : (if c then t else e) = .ok (.cont s)) : P s := by
  by_cases hc : c
  · exact ht s (by simpa [hc] using h)
  · exact he s (by simpa [hc] using h)

private theorem valid_utf8_total (bytes : Slice Std.U8) :
    ∃ b, name.valid_utf8 bytes = .ok b := by
  unfold name.valid_utf8 name.valid_utf8_loop
  simp only [core.slice.iter.into_iter_eq_ok, bind_ok]
  have hcont_ys : ∀ (xs : List Std.U8) (x rem lo hi : Std.U8) (s' : Iter Std.U8 × Std.U8 × Std.U8 × Std.U8),
      name.valid_utf8_loop.body ⟨x :: xs⟩ rem lo hi = .ok (.cont s') → s'.1.remaining = xs := by
    intro xs x rem lo hi s' hb
    unfold name.valid_utf8_loop.body at hb
    simp only [IteratorSliceIter.next_cons, bind_ok] at hb
    refine if_cont_eq (P := fun s => s.1.remaining = xs) _ ?_ ?_ hb
    · intro s hs
      refine if_cont_eq (P := fun s => s.1.remaining = xs) _ (fun _ h => by cases h) ?_ hs
      intro s hs
      refine if_cont_eq (P := fun s => s.1.remaining = xs) _ (fun _ h => by cases h) ?_ hs
      intro s hs
      obtain ⟨_, _, hs⟩ := bind_ok_iff.mp hs; cases hs; rfl
    · intro s hs
      have htree : ∀ {α β : Type} {c : Prop} [Decidable c] {t e : Result (ControlFlow α β)}
          {P : α → Prop} {s : α},
          (if c then t else e) = .ok (.cont s) →
          (∀ s, t = .ok (.cont s) → P s) → (∀ s, e = .ok (.cont s) → P s) → P s := by
        intro _ _ c _ t e P s h ht he
        by_cases hc : c
        · exact ht s (by simpa [hc] using h)
        · exact he s (by simpa [hc] using h)
      have hstep : ∀ {α β : Type} {c : Prop} [Decidable c] {t e : Result (ControlFlow α β)}
          {P : α → Prop},
          (∀ s, t = .ok (.cont s) → P s) → (∀ s, e = .ok (.cont s) → P s) →
          ∀ s, (if c then t else e) = .ok (.cont s) → P s := fun ht he s h => htree h ht he
      revert s hs
      repeat' (first
        | exact fun _ h => by cases h; rfl
        | exact fun _ h => by cases h
        | apply hstep)
  have hstep_ok : ∀ (xs : List Std.U8) (rem lo hi : Std.U8),
      ∃ flow, name.valid_utf8_loop.body ⟨xs⟩ rem lo hi = .ok flow := by
    intro xs rem lo hi
    cases xs with
    | nil => exact ⟨_, rfl⟩
    | cons x xs =>
      unfold name.valid_utf8_loop.body
      simp only [IteratorSliceIter.next_cons, bind_ok]
      by_cases hrem : (rem != (⟨0, by decide⟩ : Std.U8)) = true
      · have hpos : 1 ≤ rem.val := by
          have : rem.val ≠ 0 := by
            intro h0
            have : rem = (⟨0, by decide⟩ : Std.U8) := UScalar.val_inj h0
            simp [this] at hrem
          omega
        simp only [hrem, ite_true]
        apply if_ok_exists _ ⟨_, rfl⟩
        apply if_ok_exists _ ⟨_, rfl⟩
        have hsub := UScalar.sub_of_le rem (⟨1, by decide⟩ : Std.U8) hpos
        simp only [hsub, bind_ok]
        exact ⟨_, rfl⟩
      · simp only [hrem, Bool.false_eq_true, ite_false]
        repeat' (first | (apply if_ok_exists _) | exact ⟨_, rfl⟩)
  refine loop_total
    (body := fun (it, rem, lo, hi) => name.valid_utf8_loop.body it rem lo hi)
    (Inv := fun (s : Iter Std.U8 × Std.U8 × Std.U8 × Std.U8) =>
      s.1.remaining.length ≤ bytes.val.length)
    (rank := fun (s : Iter Std.U8 × Std.U8 × Std.U8 × Std.U8) => s.1.remaining.length)
    (x := (⟨bytes.val⟩, ⟨0, by decide⟩, ⟨128, by decide⟩, ⟨191, by decide⟩))
    ?_ ?_ ?_ ?_ (Nat.le_refl _)
  · rintro ⟨⟨xs⟩, rem, lo, hi⟩ s' hle hb
    cases xs with
    | nil => simp [name.valid_utf8_loop.body] at hb
    | cons x xs =>
      have := hcont_ys xs x rem lo hi s' hb
      dsimp only at hle ⊢; rw [this]; simp only [List.length_cons] at hle; omega
  · rintro ⟨⟨xs⟩, _, _, _⟩ _
    simp only [LoopBound.steps]; omega
  · rintro ⟨⟨xs⟩, rem, lo, hi⟩ _
    exact hstep_ok xs rem lo hi
  · rintro ⟨⟨xs⟩, rem, lo, hi⟩ s' _ hb
    cases xs with
    | nil => simp [name.valid_utf8_loop.body] at hb
    | cons x xs =>
      have := hcont_ys xs x rem lo hi s' hb
      dsimp only; rw [this]; simp

/-! ## Section 3b: Wire decoding totality and bounds -/

private theorem wire_fixed_total (input : Slice Std.U8) (width : Std.Usize)
    (hw : width.val ≤ 8) :
    ∃ r, wire.fixed input width = .ok r ∧
      ∀ n, r = .Ok n → width.val ≤ input.val.length := by
  unfold wire.fixed
  by_cases hgt : input.val.length < width.val
  · exact ⟨core.result.Result.Err wire.Error.Truncated,
      by simp [show width > Slice.len input from hgt], fun _ h => by cases h⟩
  · have hle : width.val ≤ input.val.length := Nat.le_of_not_gt hgt
    have hloop : ∃ v, wire.fixed_loop input width ⟨0, by decide⟩ ⟨0, by decide⟩ = .ok v := by
      unfold wire.fixed_loop
      refine loop_total
        (body := fun (i, val) => wire.fixed_loop.body input width i val)
        (Inv := fun (s : Std.Usize × Std.U64) =>
          s.1.val ≤ width.val ∧ s.2.val < 256 ^ s.1.val)
        (rank := fun (s : Std.Usize × Std.U64) => width.val - s.1.val)
        (x := (⟨0, by decide⟩, ⟨0, by decide⟩)) ?_ ?_ ?_ ?_ ⟨Nat.zero_le _, by simp⟩
      · rintro ⟨i, val⟩ ⟨i', val'⟩ ⟨hi, hval⟩ hb
        unfold wire.fixed_loop.body at hb
        simp only at hb
        split at hb
        · rename_i hlt
          have hlt' : i.val < width.val := hlt
          obtain ⟨i1, hi1, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨i2, hi2, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨i3, hi3, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨i4, hi4, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨i5, hi5, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨v1, hv1, hb⟩ := bind_ok_iff.mp hb
          cases hb
          have h1 : i'.val = i.val + 1 := UScalar.add_eq_ok_iff.mp hi1
          have h2 : i2.val = val.val * 256 := UScalar.mul_eq_ok_iff.mp hi2
          have h5 : i5.val = i4.val := by
            have : i5 = UScalar.cast .U64 i4 := by simpa [lift] using hi5.symm
            subst this
            have hb4 : i4.val < 256 := i4.bound
            change i4.val % 18446744073709551616 = i4.val
            omega
          have hv : val'.val = i2.val + i5.val := UScalar.add_eq_ok_iff.mp hv1
          have hb4 : i4.val < 256 := i4.bound
          dsimp only at hi hval ⊢
          refine ⟨by omega, ?_⟩
          rw [hv, h2, h5, h1, Nat.pow_succ]
          have hstep : (val.val + 1) * 256 ≤ 256 ^ i.val * 256 := Nat.mul_le_mul_right 256 hval
          rw [Nat.add_mul] at hstep
          omega
        · cases hb
      · rintro ⟨i, val⟩ ⟨hi, _⟩
        dsimp only at hi
        simp only [LoopBound.steps]
        have := width.bound
        omega
      · rintro ⟨i, val⟩ ⟨hi, hval⟩
        unfold wire.fixed_loop.body
        dsimp only at hi hval ⊢
        by_cases hlt : i.val < width.val
        · have hi1_safe : i.val + 1 < UScalarTy.Usize.size := by rw [usize_size]; omega
          have hi1 := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hi1_safe
          have hpow : 256 ^ i.val ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
          have hval7 : val.val < 256 ^ 7 := Nat.lt_of_lt_of_le hval hpow
          have hval_mul : val.val * 256 < UScalarTy.U64.size := by
            have : UScalarTy.U64.size = 18446744073709551616 := rfl
            have : 256 ^ 7 = 72057594037927936 := by decide
            omega
          have hi2 := UScalar.mul_of_lt val (⟨256, by decide⟩ : Std.U64) hval_mul
          have hsub_le : (⟨i.val + 1, hi1_safe⟩ : Std.Usize).val ≤ width.val := by
            change i.val + 1 ≤ width.val; omega
          have hi3 := UScalar.sub_of_le width ⟨i.val + 1, hi1_safe⟩ hsub_le
          have idx_lt : width.val - (i.val + 1) < input.val.length := by omega
          have hlt_b : width.val - (i.val + 1) < UScalarTy.Usize.size := by
            have := input.bound; omega
          let idxU : Std.Usize := ⟨width.val - (i.val + 1), hlt_b⟩
          have hi4 := Slice.index_usize_of_lt input idxU idx_lt
          let bval : Std.U8 := input.val[width.val - (i.val + 1)]'idx_lt
          have hcast_eq : (UScalar.cast .U64 bval).val = bval.val := by
            have := bval.bound; rw [u8_size] at this
            change bval.val % 18446744073709551616 = bval.val
            omega
          have hadd_safe : (⟨val.val * 256, hval_mul⟩ : Std.U64).val +
              (UScalar.cast .U64 bval).val < UScalarTy.U64.size := by
            have hb_lt : bval.val < 256 := by have := bval.bound; rw [u8_size] at this; exact this
            have hv_lt : val.val ≤ 72057594037927935 := by
              have h256 : (256 : Nat) ^ 7 = 72057594037927936 := by decide
              exact Nat.le_pred_of_lt (Nat.lt_of_lt_of_le hval (h256 ▸ hpow))
            have hmul_le : val.val * 256 ≤ 72057594037927935 * 256 := Nat.mul_le_mul_right 256 hv_lt
            rw [show (⟨val.val * 256, hval_mul⟩ : Std.U64).val = val.val * 256 from rfl,
              hcast_eq, u64_size]
            have hmax : 72057594037927935 * 256 + 256 ≤ 18446744073709551616 := by decide
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hmul_le hb_lt) hmax
          have hv1 := UScalar.add_of_lt ⟨val.val * 256, hval_mul⟩ (UScalar.cast .U64 bval) hadd_safe
          have hlt' : i < width := hlt
          have h1 : wire.fixed_loop.body input width i val =
              (do
                let i1 ← i + (⟨1, by decide⟩ : Std.Usize)
                let i2 ← val * (⟨256, by decide⟩ : Std.U64)
                let i3 ← width - i1
                let i4 ← Slice.index_usize input i3
                let i5 ← lift (UScalar.cast .U64 i4)
                let value1 ← i2 + i5
                Result.ok (ControlFlow.cont (i1, value1))) := by
            unfold wire.fixed_loop.body
            rw [ite_eq_left hlt']
          have hstep : (do
                let i1 ← i + (⟨1, by decide⟩ : Std.Usize)
                let i2 ← val * (⟨256, by decide⟩ : Std.U64)
                let i3 ← width - i1
                let i4 ← Slice.index_usize input i3
                let i5 ← lift (UScalar.cast .U64 i4)
                let value1 ← i2 + i5
                (Result.ok (ControlFlow.cont (i1, value1)) :
                  Result (ControlFlow (Std.Usize × Std.U64) Std.U64))) =
              (Result.ok (ControlFlow.cont (⟨i.val + 1, hi1_safe⟩,
                ⟨val.val * 256 + (UScalar.cast .U64 bval).val, hadd_safe⟩)) :
                Result (ControlFlow (Std.Usize × Std.U64) Std.U64)) := by
            rw [hi1]; dsimp only [bind_ok]
            rw [hi2]; dsimp only [bind_ok]
            rw [hi3]; dsimp only [bind_ok]
            rw [hi4]; dsimp only [bind_ok, lift]
            exact congrArg (fun x => x >>= fun v =>
              (Result.ok (ControlFlow.cont (⟨i.val + 1, hi1_safe⟩, v)) :
                Result (ControlFlow (Std.Usize × Std.U64) Std.U64))) hv1
          exact ⟨_, h1.trans hstep⟩
        · have hge' : ¬ i < width := hlt
          exact ⟨.done val, by simp [ite_eq_right hge']⟩
      · rintro ⟨i, val⟩ ⟨i', val'⟩ ⟨hi, _⟩ hb
        unfold wire.fixed_loop.body at hb
        simp only at hb
        split at hb
        · rename_i hlt
          have hlt' : i.val < width.val := hlt
          obtain ⟨i1, hi1, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          cases hb
          dsimp only at hi ⊢
          have : i'.val = i.val + 1 := UScalar.add_eq_ok_iff.mp hi1
          omega
        · cases hb
    obtain ⟨v, hv⟩ := hloop
    exact ⟨core.result.Result.Ok v, by simp [show ¬ width > Slice.len input from hgt, hv],
      fun _ _ => hle⟩

private theorem wire_varint_total (input : Slice Std.U8) :
    ∃ r, wire.varint input = .ok r ∧
      ∀ width value, r = .Ok (width, value) → 1 ≤ width.val ∧ width.val ≤ input.val.length := by
  unfold wire.varint wire.varint_loop
  simp only [core.slice.iter.into_iter_eq_ok, bind_ok]
  refine loop_total_post
    (body := fun (it, w, p, v) => wire.varint_loop.body it w p v)
    (Inv := fun (s : Iter Std.U8 × Std.Usize × Std.U64 × Std.U64) =>
      s.2.1.val ≤ 9 ∧
      s.2.1.val + s.1.remaining.length = input.val.length ∧
      s.2.2.1.val = 128 ^ s.2.1.val ∧
      s.2.2.2.val < 128 ^ s.2.1.val)
    (rank := fun (s : Iter Std.U8 × Std.Usize × Std.U64 × Std.U64) => s.1.remaining.length)
    (Post := fun r => ∀ width value, r = .Ok (width, value) →
      1 ≤ width.val ∧ width.val ≤ input.val.length)
    (x := (⟨input.val⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩))
    ?_ ?_ ?_ ?_ ?_
    ⟨by change 0 ≤ 9; decide, by change 0 + input.val.length = input.val.length; omega,
     by change 1 = 128 ^ 0; decide, by change 0 < 128 ^ 0; decide⟩
  · rintro ⟨⟨xs⟩, w, p, v⟩ ⟨⟨ys⟩, w', p', v'⟩ ⟨hw, hlen, hp, hv⟩ hb
    cases xs with
    | nil => simp [wire.varint_loop.body] at hb
    | cons byte rest =>
      unfold wire.varint_loop.body at hb
      simp only [IteratorSliceIter.next_cons, bind_ok] at hb
      split at hb
      · rename_i hw9
        split at hb
        · cases hb
        · rename_i hb1
          obtain ⟨i, hi, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨i1, hi1, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨i2, hi2, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨v1, hv1, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨w1, hw1, hb⟩ := bind_ok_iff.mp hb
          split at hb
          · cases hb
          · rename_i hge128
            have hb_le : byte.val ≤ 1 := Nat.le_of_not_gt hb1
            have : ¬ byte.val < 128 := hge128
            omega
      · rename_i hne9
        obtain ⟨i, hi, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨i1, hi1, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨i2, hi2, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨v1, hv1, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨w1, hw1, hb⟩ := bind_ok_iff.mp hb
        split at hb
        · cases hb
        · obtain ⟨p1, hp1, hb⟩ := bind_ok_iff.mp hb
          cases hb
          have hw_lt : w.val < 9 := by
            dsimp only at hw
            have : w.val ≠ 9 := fun h => hne9 (UScalar.val_inj h)
            omega
          have hi_val : i.val = byte.val % 128 := (UScalar.mod_eq_ok_iff.mp hi).2
          have hi1_val : i1.val = i.val := by
            have : i1 = UScalar.cast .U64 i := by simpa [lift] using hi1.symm
            subst this
            have := i.bound
            change i.val % 18446744073709551616 = i.val
            omega
          have hi2_val : i2.val = i1.val * p.val := UScalar.mul_eq_ok_iff.mp hi2
          have hv1_val : v'.val = v.val + i2.val := UScalar.add_eq_ok_iff.mp hv1
          have hw1_val : w'.val = w.val + 1 := UScalar.add_eq_ok_iff.mp hw1
          have hp1_val : p'.val = p.val * 128 := UScalar.mul_eq_ok_iff.mp hp1
          dsimp only at hlen hp hv ⊢
          refine ⟨by omega, ?_, ?_, ?_⟩
          · simp only [List.length_cons] at hlen; omega
          · rw [hp1_val, hp, hw1_val, Nat.pow_succ]
          · rw [hv1_val, hi2_val, hi1_val, hi_val, hp, hw1_val, Nat.pow_succ]
            have hb_mod : byte.val % 128 ≤ 127 := by omega
            have hmul_le : (byte.val % 128) * 128 ^ w.val ≤ 127 * 128 ^ w.val :=
              Nat.mul_le_mul_right _ hb_mod
            have h128 : 128 ^ w.val * 128 = 128 ^ w.val + 127 * 128 ^ w.val := by
              rw [Nat.mul_comm (128 ^ w.val) 128]
              calc 128 * 128 ^ w.val = (1 + 127) * 128 ^ w.val := rfl
                _ = 1 * 128 ^ w.val + 127 * 128 ^ w.val := Nat.add_mul ..
                _ = 128 ^ w.val + 127 * 128 ^ w.val := by rw [Nat.one_mul]
            omega
  · rintro ⟨⟨xs⟩, w, p, v⟩ ⟨hw, _, _, _⟩
    dsimp only at hw
    simp only [LoopBound.steps]
    omega
  · rintro ⟨⟨xs⟩, w, p, v⟩ ⟨hw, hlen, hp, hv⟩
    cases xs with
    | nil => exact ⟨.done (core.result.Result.Err wire.Error.Truncated), rfl⟩
    | cons byte rest =>
      unfold wire.varint_loop.body
      simp only [IteratorSliceIter.next_cons, bind_ok]
      have hpow_le : 128 ^ w.val ≤ 128 ^ 9 := Nat.pow_le_pow_right (by decide) hw
      have hpow9 : 128 ^ 9 = 9223372036854775808 := by decide
      have hu64 : UScalarTy.U64.size = 18446744073709551616 := rfl
      have hrem : byte % (⟨128, by decide⟩ : Std.U8) =
          Result.ok ⟨byte.val % 128, by have := byte.bound; omega⟩ :=
        UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
      have hcast_mod : (UScalar.cast .U64 (⟨byte.val % 128, by have := byte.bound; omega⟩ : Std.U8)).val =
          byte.val % 128 := by
        change (byte.val % 128) % 18446744073709551616 = byte.val % 128; omega
      by_cases hw9 : w = (⟨9, by decide⟩ : Std.Usize)
      · simp only [ite_eq_left hw9]
        by_cases hb1 : byte > (⟨1, by decide⟩ : Std.U8)
        · exact ⟨.done (core.result.Result.Err wire.Error.Overflow), by simp [ite_eq_left hb1]⟩
        · have hbv : byte.val ≤ 1 := Nat.le_of_not_gt hb1
          have hwv : w.val = 9 := congrArg UScalar.val hw9
          have hbv_mod : byte.val % 128 = byte.val := Nat.mod_eq_of_lt (by omega)
          have hmul_ok : (UScalar.cast .U64 (⟨byte.val % 128, by have := byte.bound; omega⟩ : Std.U8)).val *
              p.val < UScalarTy.U64.size := by
            rw [hcast_mod, hp, hwv, hbv_mod, hu64, hpow9]
            have : byte.val * 9223372036854775808 ≤ 1 * 9223372036854775808 :=
              Nat.mul_le_mul_right _ hbv
            omega
          have hadd_ok : v.val +
              (⟨(UScalar.cast .U64 (⟨byte.val % 128, by have := byte.bound; omega⟩ : Std.U8)).val * p.val, hmul_ok⟩ : Std.U64).val <
              UScalarTy.U64.size := by
            have hv9 : v.val < 128 ^ 9 := by simpa [hwv] using hv
            change v.val + _ * p.val < _
            rw [hcast_mod, hp, hwv, hbv_mod, hu64, hpow9]
            have : byte.val * 9223372036854775808 ≤ 1 * 9223372036854775808 :=
              Nat.mul_le_mul_right _ hbv
            omega
          have hw_ok : w.val + 1 < UScalarTy.Usize.size := by rw [usize_size, hwv]; omega
          have hlt128 : byte < (⟨128, by decide⟩ : Std.U8) := by change byte.val < 128; omega
          simp only [ite_eq_right hb1, hrem, bind_ok, lift,
            UScalar.mul_of_lt _ _ hmul_ok, UScalar.add_of_lt _ _ hadd_ok,
            UScalar.add_of_lt w (⟨1, by decide⟩ : Std.Usize) hw_ok,
            ite_eq_left hlt128]
          exact ⟨_, rfl⟩
      · dsimp only at hw hp hv
        have hw_lt : w.val < 9 := by
          have : w.val ≠ 9 := fun h => hw9 (UScalar.val_inj h)
          omega
        have hp_le8 : p.val ≤ 72057594037927936 := by
          rw [hp]
          have : 128 ^ w.val ≤ 128 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
          have : 128 ^ 8 = 72057594037927936 := by decide
          omega
        have hv_lt8 : v.val < 72057594037927936 := by
          have : 128 ^ w.val ≤ 128 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
          have : 128 ^ 8 = 72057594037927936 := by decide
          omega
        have hb_le127 : byte.val % 128 ≤ 127 := by omega
        have hmul_le : (byte.val % 128) * p.val ≤ 127 * 72057594037927936 :=
          Nat.mul_le_mul hb_le127 hp_le8
        have hmul_ok : (UScalar.cast .U64 (⟨byte.val % 128, by have := byte.bound; omega⟩ : Std.U8)).val *
            p.val < UScalarTy.U64.size := by
          rw [hcast_mod, hu64]; omega
        have hadd_ok : v.val +
            (⟨(UScalar.cast .U64 (⟨byte.val % 128, by have := byte.bound; omega⟩ : Std.U8)).val * p.val, hmul_ok⟩ : Std.U64).val <
            UScalarTy.U64.size := by
          change v.val + _ * p.val < _
          rw [hcast_mod, hu64]; omega
        have hw_ok : w.val + 1 < UScalarTy.Usize.size := by rw [usize_size]; omega
        have hp_mul_ok : p.val * 128 < UScalarTy.U64.size := by rw [hu64]; omega
        simp only [ite_eq_right hw9, hrem, bind_ok, lift,
          UScalar.mul_of_lt _ _ hmul_ok, UScalar.add_of_lt _ _ hadd_ok,
          UScalar.add_of_lt w (⟨1, by decide⟩ : Std.Usize) hw_ok]
        split
        · exact ⟨_, rfl⟩
        · simp only [UScalar.mul_of_lt p (⟨128, by decide⟩ : Std.U64) hp_mul_ok]
          exact ⟨_, rfl⟩
  · rintro ⟨⟨xs⟩, w, p, v⟩ ⟨⟨ys⟩, w', p', v'⟩ ⟨hw, _, _, _⟩ hb
    cases xs with
    | nil => simp [wire.varint_loop.body] at hb
    | cons byte rest =>
      unfold wire.varint_loop.body at hb
      simp only [IteratorSliceIter.next_cons, bind_ok] at hb
      split at hb
      · split at hb
        · cases hb
        · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨w1, hw1, hb⟩ := bind_ok_iff.mp hb
          split at hb
          · cases hb
          · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
            cases hb
            simp
      · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨w1, hw1, hb⟩ := bind_ok_iff.mp hb
        split at hb
        · cases hb
        · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          cases hb
          simp
  · rintro ⟨⟨xs⟩, w, p, v⟩ r ⟨hw, hlen, _, _⟩ hb width value hr
    cases xs with
    | nil => simp [wire.varint_loop.body] at hb; cases hb; cases hr
    | cons byte rest =>
      unfold wire.varint_loop.body at hb
      simp only [IteratorSliceIter.next_cons, bind_ok] at hb
      split at hb
      · split at hb
        · cases hb; cases hr
        · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
          obtain ⟨w1, hw1, hb⟩ := bind_ok_iff.mp hb
          split at hb
          · cases hb; cases hr
            have : width.val = w.val + 1 := UScalar.add_eq_ok_iff.mp hw1
            simp only [List.length_cons] at hlen; omega
          · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb; cases hb
      · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
        obtain ⟨w1, hw1, hb⟩ := bind_ok_iff.mp hb
        split at hb
        · cases hb; cases hr
          have : width.val = w.val + 1 := UScalar.add_eq_ok_iff.mp hw1
          simp only [List.length_cons] at hlen; omega
        · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb; cases hb

private theorem word_total (bytes : Slice Std.U8) (enc : Std.U8) :
    ∃ r, request.binary.word bytes enc = .ok r ∧
      ∀ width val, r = .Ok (width, val) → 1 ≤ width.val ∧ width.val ≤ bytes.val.length := by
  unfold request.binary.word
  cases enc with
  | mk v hv =>
    by_cases h0 : v = 0
    · subst h0
      obtain ⟨r, hr, hb⟩ := wire_varint_total bytes
      simp only [hr, bind_ok]
      cases r with
      | Ok p => exact ⟨_, rfl, fun w val h => by cases h; exact hb w val rfl⟩
      | Err _ => exact ⟨_, rfl, fun _ _ h => by cases h⟩
    · by_cases h1 : v = 1
      · subst h1
        obtain ⟨r, hr, hrb⟩ := wire_fixed_total bytes ⟨8, by decide⟩ (by decide)
        simp only [ite_true, bind_ok, hr]
        cases r with
        | Ok n =>
          have hle := hrb n rfl
          exact ⟨_, rfl, fun w _ h => by cases h; exact ⟨by decide, hle⟩⟩
        | Err _ => exact ⟨_, rfl, fun _ _ h => by cases h⟩
      · by_cases h5 : v = 5
        · subst h5
          obtain ⟨r, hr, hrb⟩ := wire_fixed_total bytes ⟨4, by decide⟩ (by decide)
          have hne : (⟨5, hv⟩ : Std.U8) ≠ ⟨1, by decide⟩ := fun h => by
            have : (5 : Nat) = 1 := congrArg UScalar.val h; omega
          simp only [ite_eq_right hne, bind_ok, hr]
          cases r with
          | Ok n =>
            have hle := hrb n rfl
            exact ⟨_, rfl, fun w _ h => by cases h; exact ⟨by decide, hle⟩⟩
          | Err _ => exact ⟨_, rfl, fun _ _ h => by cases h⟩
        · exact ⟨core.result.Result.Err request.DecodeError.Malformed,
            by split <;> simp_all, fun _ _ h => by cases h⟩

private theorem wire_length_total (input : Slice Std.U8) :
    ∃ r, wire.length input = .ok r ∧
      ∀ n count, r = .Ok (n, count) → n.val + count.val ≤ input.val.length := by
  unfold wire.length
  obtain ⟨r, hr, hb⟩ := wire_varint_total input
  simp only [hr, bind_ok, branch_eq]
  cases r with
  | Err e =>
    exact ⟨core.result.Result.Err e, by simp only [bind_ok, from_residual_eq],
      fun _ _ h => by cases h⟩
  | Ok p =>
    obtain ⟨n, size⟩ := p
    have ⟨hn1, hn_le⟩ := hb n size rfl
    have hsub : Slice.len input - n =
        Result.ok (⟨input.val.length - n.val, by have := input.bound; omega⟩ : Std.Usize) :=
      UScalar.sub_of_le (Slice.len input) n hn_le
    simp only [hsub, bind_ok, lift]
    let rem : Std.Usize := ⟨input.val.length - n.val, by have := input.bound; omega⟩
    by_cases hgt : size > UScalar.cast .U64 rem
    · exact ⟨core.result.Result.Err wire.Error.Truncated,
        by rw [ite_eq_left hgt], fun _ _ h => by cases h⟩
    · have hle : size.val ≤ input.val.length - n.val := by
        have := Nat.le_of_not_gt hgt
        have hlen_lt : input.val.length - n.val < 18446744073709551616 := by
          have := input.bound; rw [usize_size] at this; omega
        change size.val ≤ ((input.val.length - n.val) % 18446744073709551616) at this
        omega
      refine ⟨core.result.Result.Ok (n, UScalar.cast .Usize size),
        by rw [ite_eq_right hgt], fun _ _ h => ?_⟩
      cases h
      have hcast : (UScalar.cast .Usize size).val = size.val := by
        change size.val % 18446744073709551616 = size.val
        have := input.bound
        rw [usize_size] at this
        omega
      omega

private theorem wire_tag_total (input : Slice Std.U8) :
    ∃ r, wire.tag input = .ok r ∧
      ∀ width tag, r = .Ok (width, tag) → 1 ≤ width.val ∧ width.val ≤ input.val.length := by
  unfold wire.tag
  obtain ⟨r, hr, hb⟩ := wire_varint_total input
  simp only [hr, bind_ok, branch_eq]
  cases r with
  | Err e =>
    exact ⟨core.result.Result.Err e, by simp only [bind_ok, from_residual_eq],
      fun _ _ h => by cases h⟩
  | Ok p =>
    obtain ⟨head, tag⟩ := p
    have hbound := hb head tag rfl
    simp only [bind_ok, lift]
    repeat' first
      | (split; try exact ⟨_, rfl, fun _ _ h => by cases h⟩)
      | exact ⟨_, rfl, fun _ _ h => by cases h; exact hbound⟩

private theorem occurrence_total (bytes : Slice Std.U8) (off endPos : Std.Usize)
    (hoff : off.val ≤ endPos.val) (hend : endPos.val ≤ bytes.val.length) :
    ∃ r, request.binary.occurrence bytes off endPos = .ok r ∧
      ∀ item, r = .Ok item →
        off.val < item.start.val ∧ item.start.val ≤ item.end.val ∧ item.end.val ≤ endPos.val := by
  unfold request.binary.occurrence
  obtain ⟨msg, _, hsp1, hmsg_val, _⟩ := split_at_of_le bytes endPos hend
  have hmsg_len : msg.val.length = endPos.val := by rw [hmsg_val, List.length_take]; omega
  obtain ⟨_, rem, hsp2, _, hrem_val⟩ := split_at_of_le msg off (by omega)
  have hrem_len : rem.val.length = endPos.val - off.val := by
    rw [hrem_val, List.length_drop, hmsg_len]
  obtain ⟨r, hr, hrb⟩ := wire_tag_total rem
  simp only [hsp1, bind_ok, hsp2, hr]
  cases r with
  | Err _ => exact ⟨_, rfl, fun _ h => by cases h⟩
  | Ok p =>
    obtain ⟨width, tag⟩ := p
    have ⟨hw1, hw_le⟩ := hrb width tag rfl
    obtain ⟨_, rest, hsp3, _, hrest_val⟩ := split_at_of_le rem width (by omega)
    have hrest_len : rest.val.length = endPos.val - off.val - width.val := by
      rw [hrest_val, List.length_drop, hrem_len]
    have hrem8 : tag % (⟨8, by decide⟩ : Std.U64) =
        Result.ok ⟨tag.val % 8, by have := tag.bound; omega⟩ :=
      UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
    have hstart_safe : off.val + width.val < UScalarTy.Usize.size := by
      have := bytes.bound; omega
    have hstart := UScalar.add_of_lt off width hstart_safe
    simp only [hsp3, bind_ok, hrem8, lift, hstart]
    have hdiv8 : tag / (⟨8, by decide⟩ : Std.U64) =
        Result.ok ⟨tag.val / 8, by have := tag.bound; omega⟩ :=
      UScalar.div_eq_ok_iff.mpr ⟨by decide, rfl⟩
    generalize henc_def : UScalar.cast .U8 (⟨tag.val % 8, by have := tag.bound; omega⟩ : Std.U64) = enc
    cases enc with
    | mk ev ehv =>
    by_cases h2 : ev = 2
    · subst h2
      obtain ⟨r1, hr1, hr1b⟩ := wire_length_total rest
      change ∃ r, (do
        let r1 ← wire.length rest
        match r1 with
        | .Ok p1 =>
          let start1 ← (⟨off.val + width.val, hstart_safe⟩ : Std.Usize) + p1.1
          let i1 ← tag / (⟨8, by decide⟩ : Std.U64)
          let i2 ← lift (UScalar.cast .U32 i1)
          let i3 ← start1 + p1.2
          Result.ok (core.result.Result.Ok
            ({ number := i2, encoding := ⟨2, ehv⟩, start := start1, «end» := i3,
               word := (⟨0, by decide⟩ : Std.U64) } : request.binary.Occurrence))
        | .Err _ => Result.ok (core.result.Result.Err request.DecodeError.Malformed)) = .ok r ∧ _
      rw [hr1]; simp only [bind_ok]
      cases r1 with
      | Err _ => exact ⟨_, rfl, fun _ h => by cases h⟩
      | Ok p1 =>
        obtain ⟨n, count⟩ := p1
        have hnc := hr1b n count rfl
        have hs1_safe : off.val + width.val + n.val < UScalarTy.Usize.size := by
          have := bytes.bound; omega
        have hs1 := UScalar.add_of_lt ⟨off.val + width.val, hstart_safe⟩ n hs1_safe
        have he_safe : off.val + width.val + n.val + count.val < UScalarTy.Usize.size := by
          have := bytes.bound; omega
        have he := UScalar.add_of_lt ⟨off.val + width.val + n.val, hs1_safe⟩ count he_safe
        simp only [hs1, bind_ok, hdiv8, lift, he]
        exact ⟨_, rfl, fun item h => by cases h; dsimp only; exact ⟨by omega, by omega, by omega⟩⟩
    · by_cases h3 : ev = 3
      · subst h3
        have he := UScalar.add_of_lt ⟨off.val + width.val, hstart_safe⟩
          (⟨0, by decide⟩ : Std.Usize) (by omega)
        change ∃ r, (do
          let i1 ← tag / (⟨8, by decide⟩ : Std.U64)
          let i2 ← lift (UScalar.cast .U32 i1)
          let i3 ← (⟨off.val + width.val, hstart_safe⟩ : Std.Usize) + (⟨0, by decide⟩ : Std.Usize)
          Result.ok (core.result.Result.Ok
            ({ number := i2, encoding := ⟨3, ehv⟩,
               start := ⟨off.val + width.val, hstart_safe⟩, «end» := i3,
               word := (⟨0, by decide⟩ : Std.U64) } : request.binary.Occurrence))) = .ok r ∧ _
        simp only [hdiv8, bind_ok, lift, he]
        exact ⟨_, rfl, fun item h => by cases h; dsimp only; exact ⟨by omega, by omega, by omega⟩⟩
      · by_cases h4 : ev = 4
        · subst h4
          have he := UScalar.add_of_lt ⟨off.val + width.val, hstart_safe⟩
            (⟨0, by decide⟩ : Std.Usize) (by omega)
          change ∃ r, (do
            let i1 ← tag / (⟨8, by decide⟩ : Std.U64)
            let i2 ← lift (UScalar.cast .U32 i1)
            let i3 ← (⟨off.val + width.val, hstart_safe⟩ : Std.Usize) + (⟨0, by decide⟩ : Std.Usize)
            Result.ok (core.result.Result.Ok
              ({ number := i2, encoding := ⟨4, ehv⟩,
                 start := ⟨off.val + width.val, hstart_safe⟩, «end» := i3,
                 word := (⟨0, by decide⟩ : Std.U64) } : request.binary.Occurrence))) = .ok r ∧ _
          simp only [hdiv8, bind_ok, lift, he]
          exact ⟨_, rfl, fun item h => by cases h; dsimp only; exact ⟨by omega, by omega, by omega⟩⟩
        · obtain ⟨r1, hr1, hr1b⟩ := word_total rest ⟨ev, ehv⟩
          have hev_lt : ev < 8 := by
            have hcast : ev = (tag.val % 8) % 256 := congrArg UScalar.val henc_def.symm
            omega
          have hcases : ev = 0 ∨ ev = 1 ∨ ev = 5 ∨ ev = 6 ∨ ev = 7 := by omega
          have hfin : ∀ (ev' : Nat) (hehv' : ev' < UScalarTy.U8.size),
              (∃ r, request.binary.word rest ⟨ev', hehv'⟩ = .ok r ∧
                ∀ w val, r = .Ok (w, val) → 1 ≤ w.val ∧ w.val ≤ rest.val.length) →
              ∃ r, (do
                let r1 ← request.binary.word rest ⟨ev', hehv'⟩
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf with
                | .Continue val =>
                  let i1 ← tag / (⟨8, by decide⟩ : Std.U64)
                  let i2 ← lift (UScalar.cast .U32 i1)
                  let i3 ← (⟨off.val + width.val, hstart_safe⟩ : Std.Usize) + val.1
                  Result.ok (core.result.Result.Ok
                    ({ number := i2, encoding := ⟨ev', hehv'⟩,
                       start := ⟨off.val + width.val, hstart_safe⟩, «end» := i3, word := val.2 } :
                      request.binary.Occurrence))
                | .Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    request.binary.Occurrence (core.convert.FromSame request.DecodeError) residual) = .ok r ∧
              ∀ item, r = .Ok item →
                off.val < item.start.val ∧ item.start.val ≤ item.end.val ∧ item.end.val ≤ endPos.val := by
            intro ev' hehv' ⟨r0, hr0, hr0b⟩
            rw [hr0]; simp only [bind_ok, branch_eq]
            cases r0 with
            | Err e =>
              exact ⟨core.result.Result.Err e, by simp only [bind_ok, from_residual_eq],
                fun _ h => by cases h⟩
            | Ok p1 =>
              obtain ⟨size, wval⟩ := p1
              have hsz := (hr0b size wval rfl).2
              have he_safe : off.val + width.val + size.val < UScalarTy.Usize.size := by
                have := bytes.bound; omega
              have he := UScalar.add_of_lt ⟨off.val + width.val, hstart_safe⟩ size he_safe
              simp only [hdiv8, bind_ok, lift, he]
              exact ⟨_, rfl, fun item h => by cases h; dsimp only; exact ⟨by omega, by omega, by omega⟩⟩
          rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
            exact hfin _ ehv ⟨r1, hr1, hr1b⟩

/-! ## Section 4: Row and Decoder helpers -/

private theorem clear_siblings_step_ok (r : request.Row) (selected : Std.Usize) (group : name.Text)
    (i : Std.Usize) (hlt : i.val < r.fields.val.length) :
    ∃ v, (if i != selected then do
        let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Field) r.fields i
        match f.oneof with
        | none => Result.ok r.fields
        | some other => do
          let b ← name.Text.Insts.CoreCmpPartialEqText.eq other group
          if b then do
            let (f1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Field) r.fields i
            let v1 := back { f1 with values := alloc.vec.Vec.new request.Value }
            let (f2, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Field) v1 i
            Result.ok (back1 { f2 with populated := false })
          else Result.ok r.fields
      else Result.ok r.fields) = Result.ok v ∧
      v.val.length = r.fields.val.length ∧
      rowWeight { fields := v, unknown := r.unknown } ≤ rowWeight r ∧
      ∀ n m, RowOk n m r → RowOk n m { fields := v, unknown := r.unknown } := by
  by_cases hne : (i != selected) = true
  · simp only [hne, ite_true, index_eq _ _ hlt, bind_ok]
    cases h1 : (r.fields.val[i.val]'hlt).oneof with
    | none => exact ⟨r.fields, rfl, rfl, Nat.le_refl _, fun _ _ h => h⟩
    | some other =>
      simp only [Lookup.equal, bind_ok]
      by_cases heq : other = group
      · simp only [decide_eq_true heq, ite_true, vec_index_mut_eq _ _ hlt, bind_ok]
        let v1 := r.fields.set i { r.fields.val[i.val]'hlt with values := alloc.vec.Vec.new request.Value }
        have hlt1 : i.val < v1.val.length := by simp [v1, slice_set_val, hlt]
        rw [vec_index_mut_eq _ _ hlt1]; simp only [bind_ok]
        have hv1_w : rowWeight { r with fields := v1 } ≤ rowWeight r := by
          have := rowWeight_set_field_le_add r i
            { r.fields.val[i.val]'hlt with values := alloc.vec.Vec.new request.Value } hlt 0
            (by unfold fieldWeight; simp [alloc.vec.Vec.new])
          omega
        have hv2_w : rowWeight { r with fields := v1.set i { v1.val[i.val]'hlt1 with populated := false } } ≤
            rowWeight { r with fields := v1 } := by
          have := rowWeight_set_field_le_add { r with fields := v1 } i
            { v1.val[i.val]'hlt1 with populated := false } hlt1 0
            (by unfold fieldWeight; simp)
          omega
        refine ⟨_, rfl, by simp [v1, slice_set_val], Nat.le_trans hv2_w hv1_w, fun n m h x hx => ?_⟩
        have h1ok : RowOk n m { r with fields := v1 } := by
          intro y hy
          simp only [v1, slice_set_val] at hy
          rcases mem_list_set hy with rfl | hmem
          · intro z hz; simp [alloc.vec.Vec.new] at hz
          · exact h y hmem
        simp only [slice_set_val] at hx
        rcases mem_list_set hx with rfl | hmem
        · exact h1ok (v1.val[i.val]'hlt1) (List.getElem_mem hlt1)
        · exact h1ok x hmem
      · simp only [decide_eq_false heq, Bool.false_eq_true, ite_false]
        exact ⟨r.fields, rfl, rfl, Nat.le_refl _, fun _ _ h => h⟩
  · simp only [hne, Bool.false_eq_true, ite_false]
    exact ⟨r.fields, rfl, rfl, Nat.le_refl _, fun _ _ h => h⟩

private theorem row_clear_siblings_spec (self : request.Row) (selected : Std.Usize) (group : name.Text) :
    ∃ r, request.binary.Row.clear_siblings self selected group = .ok r ∧
      r.fields.val.length = self.fields.val.length ∧
      rowWeight r ≤ rowWeight self ∧
      ∀ n m, RowOk n m self → RowOk n m r := by
  unfold request.binary.Row.clear_siblings request.binary.Row.clear_siblings_loop
  suffices ∃ (res : alloc.vec.Vec request.Field × Bool),
      loop (fun (s, i) => request.binary.Row.clear_siblings_loop.body selected group s i)
        (self, ⟨0, by decide⟩) = .ok res ∧
      res.1.val.length = self.fields.val.length ∧
      rowWeight { fields := res.1, unknown := res.2 } ≤ rowWeight self ∧
      ∀ n m, RowOk n m self → RowOk n m { fields := res.1, unknown := res.2 } by
    obtain ⟨⟨v, b⟩, hloop, hlen, hw, hok⟩ := this
    exact ⟨{ fields := v, unknown := b }, by simp [hloop], hlen, hw, hok⟩
  have hbody_cont : ∀ (r : request.Row) (i : Std.Usize) (hlt : i.val < r.fields.val.length)
      (hi_safe : i.val + 1 < UScalarTy.Usize.size),
      ∃ v, request.binary.Row.clear_siblings_loop.body selected group r i =
          .ok (.cont ({ r with fields := v }, ⟨i.val + 1, hi_safe⟩)) ∧
        v.val.length = r.fields.val.length ∧
        rowWeight { fields := v, unknown := r.unknown } ≤ rowWeight r ∧
        ∀ n m, RowOk n m r → RowOk n m { fields := v, unknown := r.unknown } := by
    intro r i hlt hi_safe
    have hlt' : i < alloc.vec.Vec.len r.fields := hlt
    have hadd := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hi_safe
    unfold request.binary.Row.clear_siblings_loop.body
    by_cases hne : (i != selected) = true
    · simp only [ite_eq_left hlt', hne, ite_true, index_eq _ _ hlt, bind_ok]
      cases h1 : (r.fields.val[i.val]'hlt).oneof with
      | none => exact ⟨r.fields, by simp [hadd], rfl, Nat.le_refl _, fun _ _ h => h⟩
      | some other =>
        simp only [Lookup.equal, bind_ok]
        by_cases heq : other = group
        · simp only [decide_eq_true heq, ite_true, vec_index_mut_eq _ _ hlt, bind_ok]
          let v1 := r.fields.set i { r.fields.val[i.val]'hlt with values := alloc.vec.Vec.new request.Value }
          have hlt1 : i.val < v1.val.length := by simp [v1, slice_set_val, hlt]
          rw [vec_index_mut_eq _ _ hlt1]; simp only [bind_ok]
          have hv1_w : rowWeight { r with fields := v1 } ≤ rowWeight r := by
            have := rowWeight_set_field_le_add r i
              { r.fields.val[i.val]'hlt with values := alloc.vec.Vec.new request.Value } hlt 0
              (by unfold fieldWeight; simp [alloc.vec.Vec.new])
            omega
          have hv2_w : rowWeight { r with fields := v1.set i { v1.val[i.val]'hlt1 with populated := false } } ≤
              rowWeight { r with fields := v1 } := by
            have := rowWeight_set_field_le_add { r with fields := v1 } i
              { v1.val[i.val]'hlt1 with populated := false } hlt1 0
              (by unfold fieldWeight; simp)
            omega
          refine ⟨_, by simp [hadd], by simp [v1, slice_set_val], Nat.le_trans hv2_w hv1_w, fun n m h x hx => ?_⟩
          have h1ok : RowOk n m { r with fields := v1 } := by
            intro y hy
            simp only [v1, slice_set_val] at hy
            rcases mem_list_set hy with rfl | hmem
            · intro z hz; simp [alloc.vec.Vec.new] at hz
            · exact h y hmem
          simp only [slice_set_val] at hx
          rcases mem_list_set hx with rfl | hmem
          · exact h1ok (v1.val[i.val]'hlt1) (List.getElem_mem hlt1)
          · exact h1ok x hmem
        · simp only [decide_eq_false heq, Bool.false_eq_true, ite_false]
          exact ⟨r.fields, by simp [hadd], rfl, Nat.le_refl _, fun _ _ h => h⟩
    · simp only [ite_eq_left hlt', hne, Bool.false_eq_true, ite_false]
      exact ⟨r.fields, by simp [hadd], rfl, Nat.le_refl _, fun _ _ h => h⟩
  have hbody_done : ∀ (r : request.Row) (i : Std.Usize), ¬ i.val < r.fields.val.length →
      request.binary.Row.clear_siblings_loop.body selected group r i = .ok (.done (r.fields, r.unknown)) := by
    intro r i hge
    have hge' : ¬ i < alloc.vec.Vec.len r.fields := hge
    unfold request.binary.Row.clear_siblings_loop.body
    simp only [ite_eq_right hge']
  refine loop_total_post
    (body := fun (s, i) => request.binary.Row.clear_siblings_loop.body selected group s i)
    (Inv := fun (p : request.Row × Std.Usize) =>
      p.2.val ≤ p.1.fields.val.length ∧
      p.1.fields.val.length = self.fields.val.length ∧
      rowWeight p.1 ≤ rowWeight self ∧
      (∀ n m, RowOk n m self → RowOk n m p.1))
    (rank := fun (p : request.Row × Std.Usize) => self.fields.val.length - p.2.val)
    (Post := fun (r : alloc.vec.Vec request.Field × Bool) =>
      r.1.val.length = self.fields.val.length ∧
      rowWeight { fields := r.1, unknown := r.2 } ≤ rowWeight self ∧
      (∀ n m, RowOk n m self → RowOk n m { fields := r.1, unknown := r.2 }))
    (x := (self, ⟨0, by decide⟩))
    ?_ ?_ ?_ ?_ ?_ ⟨Nat.zero_le _, rfl, Nat.le_refl _, fun _ _ h => h⟩
  · rintro ⟨r, i⟩ ⟨r', i'⟩ ⟨hi, hfl, hrw, hrok⟩ hb
    dsimp only at hi hfl hrw hrok hb ⊢
    by_cases hlt : i.val < r.fields.val.length
    · have hi_safe : i.val + 1 < UScalarTy.Usize.size := by have := r.fields.bound; omega
      obtain ⟨v, hbc, hvlen, hvw, hvok⟩ := hbody_cont r i hlt hi_safe
      rw [hbc] at hb; cases hb
      exact ⟨by dsimp only; omega, hvlen.trans hfl, Nat.le_trans hvw hrw,
        fun n m h => hvok n m (hrok n m h)⟩
    · rw [hbody_done r i hlt] at hb; cases hb
  · rintro ⟨r, i⟩ ⟨hi, hfl, _, _⟩
    dsimp only at hi hfl ⊢
    simp only [LoopBound.steps]
    have := r.fields.bound; omega
  · rintro ⟨r, i⟩ ⟨hi, hfl, _, _⟩
    dsimp only at hi hfl ⊢
    by_cases hlt : i.val < r.fields.val.length
    · have hi_safe : i.val + 1 < UScalarTy.Usize.size := by have := r.fields.bound; omega
      obtain ⟨v, hbc, _, _, _⟩ := hbody_cont r i hlt hi_safe
      exact ⟨_, hbc⟩
    · exact ⟨_, hbody_done r i hlt⟩
  · rintro ⟨r, i⟩ ⟨r', i'⟩ ⟨hi, hfl, _, _⟩ hb
    dsimp only at hi hfl hb ⊢
    by_cases hlt : i.val < r.fields.val.length
    · have hi_safe : i.val + 1 < UScalarTy.Usize.size := by have := r.fields.bound; omega
      obtain ⟨v, hbc, _, _, _⟩ := hbody_cont r i hlt hi_safe
      rw [hbc] at hb; cases hb; dsimp only; omega
    · rw [hbody_done r i hlt] at hb; cases hb
  · rintro ⟨r, i⟩ out ⟨hi, hfl, hrw, hrok⟩ hb
    dsimp only at hi hfl hrw hrok hb ⊢
    by_cases hlt : i.val < r.fields.val.length
    · have hi_safe : i.val + 1 < UScalarTy.Usize.size := by have := r.fields.bound; omega
      obtain ⟨v, hbc, _, _, _⟩ := hbody_cont r i hlt hi_safe
      rw [hbc] at hb; cases hb
    · rw [hbody_done r i hlt] at hb; cases hb
      exact ⟨hfl, hrw, hrok⟩

private theorem row_slot_spec (self : request.Row) (col : descriptor.schema.Column)
    (hcap : self.fields.val.length + 1 < UScalarTy.Usize.size) :
    ∃ idx r, request.binary.Row.slot self col = .ok (idx, r) ∧
      idx.val < r.fields.val.length ∧
      rowWeight r ≤ rowWeight self + 1 ∧
      ∀ n m, RowOk n m self → RowOk n m r := by
  unfold request.binary.Row.slot request.binary.Row.slot_loop
  suffices ∃ (res : Std.Usize × alloc.vec.Vec request.Field × Bool),
      loop (fun i => request.binary.Row.slot_loop.body self col i)
        (⟨0, by decide⟩ : Std.Usize) = .ok res ∧
      res.1.val < res.2.1.val.length ∧
      rowWeight { fields := res.2.1, unknown := res.2.2 } ≤ rowWeight self + 1 ∧
      ∀ n m, RowOk n m self → RowOk n m { fields := res.2.1, unknown := res.2.2 } by
    obtain ⟨⟨idx, v, b⟩, hloop, hlt, hw, hok⟩ := this
    exact ⟨idx, { fields := v, unknown := b }, by simp [hloop], hlt, hw, hok⟩
  refine loop_total_post
    (body := fun i => request.binary.Row.slot_loop.body self col i)
    (Inv := fun (i : Std.Usize) => i.val ≤ self.fields.val.length)
    (rank := fun (i : Std.Usize) => self.fields.val.length - i.val)
    (Post := fun (p : Std.Usize × alloc.vec.Vec request.Field × Bool) =>
      p.1.val < p.2.1.val.length ∧
      rowWeight { fields := p.2.1, unknown := p.2.2 } ≤ rowWeight self + 1 ∧
      (∀ n m, RowOk n m self → RowOk n m { fields := p.2.1, unknown := p.2.2 }))
    (x := ⟨0, by decide⟩) ?_ ?_ ?_ ?_ ?_ (Nat.zero_le _)
  · intro i j hi hb
    unfold request.binary.Row.slot_loop.body at hb
    simp only at hb
    split at hb
    · rename_i hlt
      simp only [index_eq _ _ hlt, bind_ok, Lookup.equal] at hb
      split at hb
      · cases hb
      · obtain ⟨i2, hi2, hb⟩ := bind_ok_iff.mp hb
        cases hb
        have : j.val = i.val + 1 := UScalar.add_eq_ok_iff.mp hi2
        have hlt' : i.val < self.fields.val.length := hlt
        omega
    · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
      obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
      obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
      cases hb
  · intro i hi
    simp only [LoopBound.steps]
    have := self.fields.bound
    omega
  · intro i hi
    unfold request.binary.Row.slot_loop.body
    simp only
    by_cases hlt : i.val < self.fields.val.length
    · have hlt' : i < alloc.vec.Vec.len self.fields := hlt
      simp only [ite_eq_left hlt', index_eq _ _ hlt, bind_ok, Lookup.equal]
      split
      · exact ⟨_, rfl⟩
      · have hsafe : i.val + 1 < UScalarTy.Usize.size := by omega
        refine ⟨.cont ⟨i.val + 1, hsafe⟩, ?_⟩
        simp [UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hsafe]
    · have hge : ¬ i < alloc.vec.Vec.len self.fields := hlt
      have ho : core.option.Option.clone name.Text.Insts.CoreCloneClone col.real_oneof =
          .ok col.real_oneof := by
        cases col.real_oneof with
        | none => rfl
        | some t => simp [core.option.Option.clone, textClone]
      simp only [ite_eq_right hge, textClone, bind_ok, ho]
      let newF : request.Field :=
        { «name» := col.name, values := alloc.vec.Vec.new request.Value,
          populated := false, oneof := col.real_oneof, occurrences := ⟨0, by decide⟩ }
      have hpush : alloc.vec.Vec.push self.fields newF =
          .ok ⟨self.fields.val ++ [newF], by simpa using hcap⟩ :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      rw [hpush]
      exact ⟨_, rfl⟩
  · intro i j hi hb
    unfold request.binary.Row.slot_loop.body at hb
    simp only at hb
    split at hb
    · rename_i hlt
      simp only [index_eq _ _ hlt, bind_ok, Lookup.equal] at hb
      split at hb
      · cases hb
      · obtain ⟨i2, hi2, hb⟩ := bind_ok_iff.mp hb
        cases hb
        have : j.val = i.val + 1 := UScalar.add_eq_ok_iff.mp hi2
        have hlt' : i.val < self.fields.val.length := hlt
        omega
    · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
      obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
      obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
      cases hb
  · intro i out hi hb
    unfold request.binary.Row.slot_loop.body at hb
    simp only at hb
    split at hb
    · rename_i hlt
      simp only [index_eq _ _ hlt, bind_ok, Lookup.equal] at hb
      split at hb
      · cases hb
        exact ⟨hlt, Nat.le_succ _, fun _ _ h => h⟩
      · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb; cases hb
    · rename_i hge
      have hieq : i.val = self.fields.val.length := by
        have hge' : ¬ i.val < self.fields.val.length := hge
        omega
      obtain ⟨t, ht, hb⟩ := bind_ok_iff.mp hb
      obtain ⟨o, ho, hb⟩ := bind_ok_iff.mp hb
      obtain ⟨v, hv, hb⟩ := bind_ok_iff.mp hb
      cases hb
      have hpush := alloc.vec.Vec.push_eq_ok_iff.mp hv
      refine ⟨by rw [hpush]; simp [hieq], ?_, ?_⟩
      · dsimp only
        unfold rowWeight
        rw [hpush, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton, fieldWeight, alloc.vec.Vec.new,
          List.length_nil]
        exact Nat.le_refl _
      · intro n m h f hf
        rw [hpush] at hf
        rcases List.mem_append.mp hf with hmem | hmem
        · exact h f hmem
        · have : f = request.Field.mk t (alloc.vec.Vec.new request.Value) false o ⟨0, by decide⟩ := by
            simpa using hmem
          subst this
          intro val hval; simp [alloc.vec.Vec.new] at hval

private theorem row_count_spec (self : request.Row) (idx lim : Std.Usize)
    (hidx : idx.val < self.fields.val.length)
    (hocc : self.fields.val[idx.val].occurrences.val + 1 < UScalarTy.Usize.size) :
    ∃ r row', request.binary.Row.count self idx lim = .ok (r, row') ∧
      rowWeight row' ≤ rowWeight self + 1 ∧
      ∀ n m, RowOk n m self → RowOk n m row' := by
  unfold request.binary.Row.count
  simp only [vec_index_mut_eq _ _ hidx, bind_ok]
  split
  · refine ⟨.Err .TooManyItems, _, rfl, ?_, ?_⟩
    · have := rowWeight_set_field_le_add self idx (self.fields.val[idx.val]'hidx) hidx 1 (by omega)
      omega
    · intro n m h f hf
      simp only [slice_set_val] at hf
      rcases mem_list_set hf with rfl | hmem
      · intro v hv
        exact h (self.fields.val[idx.val]'hidx) (List.getElem_mem hidx) v hv
      · exact h f hmem
  · have hadd := UScalar.add_of_lt (self.fields.val[idx.val]'hidx).occurrences ⟨1, by decide⟩ hocc
    simp only [hadd, bind_ok]
    refine ⟨.Ok (), _, rfl, ?_, ?_⟩
    · have := rowWeight_set_field_le_add self idx
        { self.fields.val[idx.val]'hidx with
          occurrences := ⟨(self.fields.val[idx.val]'hidx).occurrences.val + 1, hocc⟩ }
        hidx 1 (by unfold fieldWeight; simp; omega)
      omega
    · intro n m h f hf
      simp only [slice_set_val] at hf
      rcases mem_list_set hf with rfl | hmem
      · intro v hv
        exact h (self.fields.val[idx.val]'hidx) (List.getElem_mem hidx) v hv
      · exact h f hmem

private theorem row_put_spec (self : request.Row) (idx : Std.Usize)
    (col : descriptor.schema.Column) (val : request.Value)
    (hidx : idx.val < self.fields.val.length)
    (hcap : rowWeight self + 1 < UScalarTy.Usize.size) :
    ∃ row', request.binary.Row.put self idx col val = .ok row' ∧
      rowWeight row' ≤ rowWeight self + 1 ∧
      ∀ n m, RowOk n m self → ValueOk n m val → RowOk n m row' := by
  unfold request.binary.Row.put
  have hstep1 : ∃ s1, (match col.real_oneof with
    | none => Result.ok self
    | some group => request.binary.Row.clear_siblings self idx group) = .ok s1 ∧
    s1.fields.val.length = self.fields.val.length ∧
    rowWeight s1 ≤ rowWeight self ∧
    (∀ n m, RowOk n m self → RowOk n m s1) := by
    cases col.real_oneof with
    | none => exact ⟨self, rfl, rfl, Nat.le_refl _, fun _ _ h => h⟩
    | some g => exact row_clear_siblings_spec self idx g
  obtain ⟨s1, hs1, hfl1, hrw1, hok1⟩ := hstep1
  have hidx1 : idx.val < s1.fields.val.length := by omega
  simp only [hs1, bind_ok, vec_index_mut_eq _ _ hidx1]
  let f0 := s1.fields.val[idx.val]'hidx1
  let f1 := if col.repeated then f0 else { f0 with values := alloc.vec.Vec.new request.Value }
  have hf1_le : f1.values.val.length ≤ f0.values.val.length := by
    dsimp [f1]; split
    · exact Nat.le_refl _
    · simp [alloc.vec.Vec.new]
  have hf1_fw : fieldWeight f1 ≤ fieldWeight f0 := by
    unfold fieldWeight; dsimp [f1]; split
    · exact Nat.le_refl _
    · simp [alloc.vec.Vec.new]
  have hf1_cap : f1.values.val.length + 1 < UScalarTy.Usize.size := by
    have := fieldWeight_le_rowWeight (r := s1) (f := f0) (List.getElem_mem hidx1)
    have := values_len_le_fieldWeight f0
    omega
  have hb_tot : ∃ b : Bool, (if col.explicit then Result.ok (val, true)
      else if col.repeated then Result.ok (val, true)
      else do
        let b1 ← match val with
          | request.Value.Bytes bytes => do
            let b2 ← alloc.vec.Vec.is_empty bytes
            Result.ok (Bool.not b2)
          | request.Value.Word n => Result.ok (n != ⟨0, by decide⟩)
          | request.Value.Message _ => Result.ok true
        Result.ok (val, b1)) = .ok (val, b) := by
    split
    · exact ⟨true, rfl⟩
    · split
      · exact ⟨true, rfl⟩
      · cases val with
        | Bytes bytes => exact ⟨!bytes.val.isEmpty, by simp [alloc.vec.Vec.is_empty]⟩
        | Word n => exact ⟨n != ⟨0, by decide⟩, rfl⟩
        | Message _ => exact ⟨true, rfl⟩
  obtain ⟨b, hb⟩ := hb_tot
  have hpush : alloc.vec.Vec.push f1.values val =
      .ok ⟨f1.values.val ++ [val], by simpa using hf1_cap⟩ :=
    alloc.vec.Vec.push_eq_ok_iff.mpr rfl
  have hmatch : (if col.repeated then Result.ok f0
      else Result.ok { f0 with values := alloc.vec.Vec.new request.Value }) = .ok f1 := by
    cases hrep : col.repeated <;> simp [f1, hrep]
  have hb_step : (if col.explicit then Result.ok (val, true)
      else if col.repeated then Result.ok (val, true)
      else do
        let b1 ← match val with
          | request.Value.Bytes bytes => do
            let b2 ← alloc.vec.Vec.is_empty bytes
            Result.ok (Bool.not b2)
          | request.Value.Word n => Result.ok (n != ⟨0, by decide⟩)
          | request.Value.Message _ => Result.ok true
        Result.ok (val, b1)) = .ok (val, b) := hb
  have hpush_f : alloc.vec.Vec.push f1.values val =
      .ok ⟨f1.values.val ++ [val], by simpa using hf1_cap⟩ := hpush
  let newF : request.Field :=
    { f1 with values := ⟨f1.values.val ++ [val], by simpa using hf1_cap⟩, populated := b }
  have hres : ∃ row', request.binary.Row.put self idx col val = .ok row' ∧
      row' = { s1 with fields := s1.fields.set idx newF } := by
    refine ⟨_, ?_, rfl⟩
    unfold request.binary.Row.put
    have h1 := hs1
    cases hro : col.real_oneof with
    | none =>
      simp only [hro] at h1 ⊢
      cases h1
      simp only [bind_ok, vec_index_mut_eq _ _ hidx1]
      cases hrep : col.repeated <;> cases hexp : col.explicit <;>
        cases val <;>
        simp only [hrep, hexp, Bool.false_eq_true, ite_true, ite_false,
          alloc.vec.Vec.is_empty, bind_ok]
      all_goals
        simp only [f1, hrep, Bool.false_eq_true, ite_true, ite_false] at hpush
        rw [hpush]; simp only [bind_ok]
        congr 1; congr 1
        simp only [newF, f1, hrep, hexp, Bool.false_eq_true, ite_true, ite_false,
          alloc.vec.Vec.is_empty, bind_ok] at hb ⊢
        cases hb; rfl
    | some g =>
      simp only [hro] at h1 ⊢
      simp only [h1, bind_ok, vec_index_mut_eq _ _ hidx1]
      cases hrep : col.repeated <;> cases hexp : col.explicit <;>
        cases val <;>
        simp only [hrep, hexp, Bool.false_eq_true, ite_true, ite_false,
          alloc.vec.Vec.is_empty, bind_ok]
      all_goals
        simp only [f1, hrep, Bool.false_eq_true, ite_true, ite_false] at hpush
        rw [hpush]; simp only [bind_ok]
        congr 1; congr 1
        simp only [newF, f1, hrep, hexp, Bool.false_eq_true, ite_true, ite_false,
          alloc.vec.Vec.is_empty, bind_ok] at hb ⊢
        cases hb; rfl
  obtain ⟨row', hrow', hreq⟩ := hres
  refine ⟨row', hrow', ?_, ?_⟩
  · subst hreq
    have hnewF_w : fieldWeight newF ≤ fieldWeight f0 + 1 := by
      unfold fieldWeight at hf1_fw ⊢
      dsimp only [newF]
      simp only [List.length_append, List.length_singleton]
      omega
    have h := rowWeight_set_field_le_add s1 idx newF hidx1 1 hnewF_w
    omega
  · subst hreq
    intro n m hrow hval f hf
    simp only [slice_set_val] at hf
    rcases mem_list_set hf with rfl | hmem
    · intro x hx
      dsimp only [newF] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hold | rfl
      · dsimp [f1] at hold
        split at hold
        · exact hok1 n m hrow f0 (List.getElem_mem hidx1) x hold
        · simp [alloc.vec.Vec.new] at hold
      · exact hval
    · exact hok1 n m hrow f hmem

private theorem row_numeric_spec (self : request.Row) (schema : descriptor.schema.Schema)
    (col : descriptor.schema.Column) (n : Std.U64) (lim : Std.Usize)
    (hcap : rowWeight self + 3 < UScalarTy.Usize.size) :
    ∃ r row', request.binary.Row.numeric self schema col n lim = .ok (r, row') ∧
      rowWeight row' ≤ rowWeight self + 3 ∧
      ∀ nr m, RowOk nr m self → RowOk nr m row' := by
  unfold request.binary.Row.numeric
  obtain ⟨idx, s1, hslot, hidx, hw1, hok1⟩ := row_slot_spec self col (by
    have := fields_len_le_rowWeight self; omega)
  rw [hslot]; simp only [bind_ok]
  split
  · have hocc : (s1.fields.val[idx.val]'hidx).occurrences.val + 1 < UScalarTy.Usize.size := by
      have := fieldWeight_le_rowWeight (List.getElem_mem hidx)
      have := occurrences_le_fieldWeight (s1.fields.val[idx.val]'hidx)
      omega
    obtain ⟨rc, s2, hcnt, hw2, hok2⟩ := row_count_spec s1 idx lim hidx hocc
    simp only [hcnt, bind_ok, branch_eq]
    cases rc with
    | Err e =>
      exact ⟨.Err e, s2, by simp only [bind_ok, from_residual_eq], by omega,
        fun nr m h => hok2 nr m (hok1 nr m h)⟩
    | Ok _ =>
      obtain ⟨val, hval⟩ := normalized_total col.kind n
      obtain ⟨rr, hrec⟩ := recognized_total schema col val
      simp only [hval, bind_ok, hrec, branch_eq]
      cases rr with
      | Err e =>
        exact ⟨.Err e, s2, by simp only [bind_ok, from_residual_eq], by omega,
          fun nr m h => hok2 nr m (hok1 nr m h)⟩
      | Ok okb =>
        cases okb with
        | false =>
          refine ⟨.Ok (), { s2 with unknown := true }, rfl, ?_, ?_⟩
          · change rowWeight s2 ≤ rowWeight self + 3; omega
          · intro nr m h; exact hok2 nr m (hok1 nr m h)
        | true =>
          have hidx2 : idx.val < s2.fields.val.length := by
            have := congrArg (fun x => x.fields.val.length) (show s2 = s2 from rfl)
            unfold request.binary.Row.count at hcnt
            simp only [vec_index_mut_eq _ _ hidx, bind_ok] at hcnt
            split at hcnt
            · cases hcnt
            · obtain ⟨_, _, hcnt⟩ := bind_ok_iff.mp hcnt
              cases hcnt; simp [slice_set_val, hidx]
          obtain ⟨s3, hput, hw3, hok3⟩ := row_put_spec s2 idx col (.Word val) hidx2 (by omega)
          exact ⟨.Ok (), s3, by simp [hput], by omega,
            fun nr m h => hok3 nr m (hok2 nr m (hok1 nr m h)) trivial⟩
  · obtain ⟨val, hval⟩ := normalized_total col.kind n
    obtain ⟨rr, hrec⟩ := recognized_total schema col val
    simp only [hval, bind_ok, hrec, branch_eq]
    cases rr with
    | Err e =>
      exact ⟨.Err e, s1, by simp only [bind_ok, from_residual_eq], by omega, hok1⟩
    | Ok okb =>
      cases okb with
      | false =>
        refine ⟨.Ok (), { s1 with unknown := true }, rfl, ?_, hok1⟩
        change rowWeight s1 ≤ rowWeight self + 3; omega
      | true =>
        obtain ⟨s2, hput, hw2, hok2⟩ := row_put_spec s1 idx col (.Word val) hidx (by omega)
        exact ⟨.Ok (), s2, by simp [hput], by omega,
          fun nr m h => hok2 nr m (hok1 nr m h) trivial⟩

private theorem row_bytes_spec (self : request.Row) (col : descriptor.schema.Column)
    (bytes : Slice Std.U8) (lim : Std.Usize)
    (hcap : rowWeight self + 3 < UScalarTy.Usize.size) :
    ∃ r row', request.binary.Row.bytes self col bytes lim = .ok (r, row') ∧
      rowWeight row' ≤ rowWeight self + 3 ∧
      ∀ nr m, RowOk nr m self → bytes.val.length ≤ m → RowOk nr m row' := by
  unfold request.binary.Row.bytes
  obtain ⟨idx, s1, hslot, hidx, hw1, hok1⟩ := row_slot_spec self col (by
    have := fields_len_le_rowWeight self; omega)
  rw [hslot]; simp only [bind_ok]
  have hput_bytes : ∀ (s : request.Row) (hi : idx.val < s.fields.val.length)
      (hws : rowWeight s ≤ rowWeight self + 2)
      (hoks : ∀ nr m, RowOk nr m self → RowOk nr m s),
      ∃ r row', (if col.kind = (⟨9, by decide⟩ : Std.U8) then
        if col.verify_utf8 then do
          let b ← name.valid_utf8 bytes
          if b then do
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
            let s' ← request.binary.Row.put s idx col (request.Value.Bytes v)
            Result.ok (core.result.Result.Ok (), s')
          else Result.ok (core.result.Result.Err request.DecodeError.InvalidUtf8, s)
        else do
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
          let s' ← request.binary.Row.put s idx col (request.Value.Bytes v)
          Result.ok (core.result.Result.Ok (), s')
      else do
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
        let s' ← request.binary.Row.put s idx col (request.Value.Bytes v)
        Result.ok (core.result.Result.Ok (), s')) = .ok (r, row') ∧
        rowWeight row' ≤ rowWeight self + 3 ∧
        ∀ nr m, RowOk nr m self → bytes.val.length ≤ m → RowOk nr m row' := by
    intro s hi hws hoks
    have hdo_put : ∃ row', (do
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
        let s' ← request.binary.Row.put s idx col (request.Value.Bytes v)
        Result.ok ((core.result.Result.Ok () : core.result.Result Unit request.DecodeError), s')) =
        .ok ((core.result.Result.Ok () : core.result.Result Unit request.DecodeError), row') ∧
        rowWeight row' ≤ rowWeight self + 3 ∧
        ∀ nr m, RowOk nr m self → bytes.val.length ≤ m → RowOk nr m row' := by
      obtain ⟨s', hput, hw', hok'⟩ := row_put_spec s idx col (.Bytes bytes) hi (by omega)
      exact ⟨s', by simp [to_vec_u8, hput], by omega,
        fun nr m h hm => hok' nr m (hoks nr m h) hm⟩
    obtain ⟨s', hs', hws', hoks'⟩ := hdo_put
    split
    · split
      · obtain ⟨b, hb⟩ := valid_utf8_total bytes
        simp only [hb, bind_ok]
        split
        · exact ⟨_, s', hs', hws', hoks'⟩
        · exact ⟨_, s, rfl, by omega, fun nr m h _ => hoks nr m h⟩
      · exact ⟨_, s', hs', hws', hoks'⟩
    · exact ⟨_, s', hs', hws', hoks'⟩
  split
  · have hocc : (s1.fields.val[idx.val]'hidx).occurrences.val + 1 < UScalarTy.Usize.size := by
      have := fieldWeight_le_rowWeight (List.getElem_mem hidx)
      have := occurrences_le_fieldWeight (s1.fields.val[idx.val]'hidx)
      omega
    obtain ⟨rc, s2, hcnt, hw2, hok2⟩ := row_count_spec s1 idx lim hidx hocc
    simp only [hcnt, bind_ok, branch_eq]
    cases rc with
    | Err e =>
      exact ⟨.Err e, s2, by simp only [bind_ok, from_residual_eq], by omega,
        fun nr m h _ => hok2 nr m (hok1 nr m h)⟩
    | Ok _ =>
      have hidx2 : idx.val < s2.fields.val.length := by
        unfold request.binary.Row.count at hcnt
        simp only [vec_index_mut_eq _ _ hidx, bind_ok] at hcnt
        split at hcnt
        · cases hcnt
        · obtain ⟨_, _, hcnt⟩ := bind_ok_iff.mp hcnt
          cases hcnt; simp [slice_set_val, hidx]
      exact hput_bytes s2 hidx2 (by omega) (fun nr m h => hok2 nr m (hok1 nr m h))
  · exact hput_bytes s1 hidx (by omega) hok1

private theorem row_packed_spec (self : request.Row) (schema : descriptor.schema.Schema)
    (col : descriptor.schema.Column) (bytes : Slice Std.U8) (kind : Std.U8) (lim : Std.Usize)
    (hcap : rowWeight self + 3 * bytes.val.length < UScalarTy.Usize.size) :
    ∃ r row', request.binary.Row.packed self schema col bytes kind lim = .ok (r, row') ∧
      rowWeight row' ≤ rowWeight self + 3 * bytes.val.length ∧
      ∀ nr m, RowOk nr m self → RowOk nr m row' := by
  unfold request.binary.Row.packed request.binary.Row.packed_loop
  suffices ∃ out, loop (fun (s, i) => request.binary.Row.packed_loop.body schema col bytes kind lim s i)
      (self, ⟨0, by decide⟩) = .ok out ∧
      rowWeight out.2 ≤ rowWeight self + 3 * bytes.val.length ∧
      ∀ nr m, RowOk nr m self → RowOk nr m out.2 by
    obtain ⟨⟨r, row'⟩, hl, hp⟩ := this
    exact ⟨r, row', hl, hp⟩
  have hstep : ∀ (s : request.Row) (i : Std.Usize),
      i.val ≤ bytes.val.length →
      rowWeight s ≤ rowWeight self + 3 * i.val →
      (∀ nr m, RowOk nr m self → RowOk nr m s) →
      ∃ flow, request.binary.Row.packed_loop.body schema col bytes kind lim s i = .ok flow ∧
        (∀ s' i', flow = .cont (s', i') →
          i.val < i'.val ∧ i'.val ≤ bytes.val.length ∧
          rowWeight s' ≤ rowWeight self + 3 * i'.val ∧
          (∀ nr m, RowOk nr m self → RowOk nr m s')) ∧
        (∀ out, flow = .done out →
          rowWeight out.2 ≤ rowWeight self + 3 * bytes.val.length ∧
          (∀ nr m, RowOk nr m self → RowOk nr m out.2)) := by
    intro s i hi hrw hok
    unfold request.binary.Row.packed_loop.body
    by_cases hlt : i.val < bytes.val.length
    · have hlt' : i < Slice.len bytes := hlt
      obtain ⟨_, rest, hsp, _, hrest_val⟩ := split_at_of_le bytes i (by omega)
      have hrest_len : rest.val.length = bytes.val.length - i.val := by
        rw [hrest_val, List.length_drop]
      obtain ⟨rw_, hrw_, hwb⟩ := word_total rest kind
      simp only [ite_eq_left hlt', hsp, bind_ok, hrw_, branch_eq]
      cases rw_ with
      | Err e =>
        refine ⟨.done (core.result.Result.Err e, s), by simp only [bind_ok, from_residual_eq],
          (fun _ _ h => by cases h),
          (fun _ h => by cases h; dsimp only; exact ⟨by omega, hok⟩)⟩
      | Ok p =>
        obtain ⟨width, nval⟩ := p
        have ⟨hw_pos, hw_le⟩ := hwb width nval rfl
        obtain ⟨rn, s1, hnum, hwn, hokn⟩ := row_numeric_spec s schema col nval lim (by omega)
        simp only [hnum, bind_ok, branch_eq]
        cases rn with
        | Err e =>
          refine ⟨.done (core.result.Result.Err e, s1), by simp only [bind_ok, from_residual_eq],
            (fun _ _ h => by cases h),
            (fun _ h => by cases h; dsimp only; exact ⟨by omega, fun nr m h => hokn nr m (hok nr m h)⟩)⟩
        | Ok _ =>
          have hi_safe : i.val + width.val < UScalarTy.Usize.size := by
            have := bytes.bound; omega
          simp only [UScalar.add_of_lt i width hi_safe, bind_ok]
          refine ⟨.cont (s1, ⟨i.val + width.val, hi_safe⟩), rfl,
            (fun _ _ h => by cases h; dsimp only; exact ⟨by omega, by omega, by omega,
              fun nr m h => hokn nr m (hok nr m h)⟩),
            (fun _ h => by cases h)⟩
    · have hge : ¬ i < Slice.len bytes := hlt
      refine ⟨.done (core.result.Result.Ok (), s), by simp only [ite_eq_right hge],
        (fun _ _ h => by cases h), (fun _ h => by cases h; dsimp only; exact ⟨by omega, hok⟩)⟩
  refine loop_total_post
    (body := fun (s, i) => request.binary.Row.packed_loop.body schema col bytes kind lim s i)
    (Inv := fun (p : request.Row × Std.Usize) =>
      p.2.val ≤ bytes.val.length ∧
      rowWeight p.1 ≤ rowWeight self + 3 * p.2.val ∧
      ∀ nr m, RowOk nr m self → RowOk nr m p.1)
    (rank := fun (p : request.Row × Std.Usize) => bytes.val.length - p.2.val)
    (Post := fun (out : core.result.Result Unit request.DecodeError × request.Row) =>
      rowWeight out.2 ≤ rowWeight self + 3 * bytes.val.length ∧
      ∀ nr m, RowOk nr m self → RowOk nr m out.2)
    (x := (self, ⟨0, by decide⟩))
    ?_ ?_ ?_ ?_ ?_ ⟨Nat.zero_le _, by simp, fun _ _ h => h⟩
  · rintro ⟨s, i⟩ ⟨s', i'⟩ ⟨hi, hrw, hok⟩ hb
    obtain ⟨flow, hf, hcont, _⟩ := hstep s i hi hrw hok
    dsimp only at hb; rw [hf] at hb; cases hb
    have := hcont s' i' rfl
    exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩
  · rintro ⟨s, i⟩ ⟨hi, _, _⟩
    dsimp only at hi ⊢; simp only [LoopBound.steps]; have := bytes.bound; omega
  · rintro ⟨s, i⟩ ⟨hi, hrw, hok⟩
    obtain ⟨flow, hf, _, _⟩ := hstep s i hi hrw hok
    exact ⟨flow, hf⟩
  · rintro ⟨s, i⟩ ⟨s', i'⟩ ⟨hi, hrw, hok⟩ hb
    obtain ⟨flow, hf, hcont, _⟩ := hstep s i hi hrw hok
    dsimp only at hb; rw [hf] at hb; cases hb
    have := hcont s' i' rfl
    dsimp only at hi ⊢; omega
  · rintro ⟨s, i⟩ out ⟨hi, hrw, hok⟩ hb
    obtain ⟨flow, hf, _, hdone⟩ := hstep s i hi hrw hok
    dsimp only at hb; rw [hf] at hb; cases hb
    exact hdone out rfl

private theorem decoder_child_spec (self : request.binary.Decoder) (rowIdx : Std.Usize)
    (field : descriptor.schema.Column) (lim : Std.Usize) (maxBytes : Nat)
    (hrow : rowIdx.val < self.rows.val.length)
    (hrowsOk : RowsOk self.rows maxBytes)
    (hcap : rowsWeight self.rows + 4 < UScalarTy.Usize.size) :
    ∃ r self', request.binary.Decoder.child self rowIdx field lim = .ok (r, self') ∧
      self'.frames = self.frames ∧
      self.rows.val.length ≤ self'.rows.val.length ∧
      rowsWeight self'.rows ≤ rowsWeight self.rows + 4 ∧
      RowsOk self'.rows maxBytes ∧
      ∀ next, r = .Ok next → next.val < self'.rows.val.length := by
  unfold request.binary.Decoder.child
  simp only [vec_index_mut_eq _ _ hrow, bind_ok]
  let r0 := self.rows.val[rowIdx.val]'hrow
  have hr0_w : rowWeight r0 ≤ rowsWeight self.rows := rowWeight_le_rowsWeight (List.getElem_mem hrow)
  obtain ⟨i, r1, hslot, hi, hr1_w, hr1_ok⟩ := row_slot_spec r0 field (by
    have := fields_len_le_rowWeight r0; omega)
  rw [hslot]; simp only [bind_ok]
  let v := self.rows.set rowIdx r1
  have hv_len : v.val.length = self.rows.val.length := by simp [v, slice_set_val]
  have hv_w : rowsWeight v ≤ rowsWeight self.rows + 1 :=
    rowsWeight_set_le_add self.rows rowIdx r1 hrow 1 hr1_w
  have hv_ok : RowsOk v maxBytes := rowsOk_set hrowsOk (hr1_ok self.rows.val.length maxBytes (hrowsOk r0 (List.getElem_mem hrow)))
  have hrow_v : rowIdx.val < v.val.length := by omega
  have hpush_and_put : ∀ (base : alloc.vec.Vec request.Row)
      (hrow_b : rowIdx.val < base.val.length)
      (hlen_b : self.rows.val.length ≤ base.val.length)
      (hw_b : rowsWeight base ≤ rowsWeight self.rows + 2)
      (hok_b : RowsOk base maxBytes)
      (hi_b : i.val < (base.val[rowIdx.val]'hrow_b).fields.val.length),
      ∃ self_rows, (do
        let next := alloc.vec.Vec.len base
        let r3 ← request.binary.Row.empty
        let v1 ← alloc.vec.Vec.push base r3
        let (r4, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) v1 rowIdx
        let r5 ← request.binary.Row.put r4 i field (request.Value.Message next)
        Result.ok (back1 r5)) = .ok self_rows ∧
      self.rows.val.length ≤ self_rows.val.length ∧
      rowsWeight self_rows ≤ rowsWeight self.rows + 4 ∧
      RowsOk self_rows maxBytes ∧
      base.val.length < self_rows.val.length := by
    intro base hrow_b hlen_b hw_b hok_b hi_b
    have hcap_b : base.val.length + 1 < UScalarTy.Usize.size := by
      have := rows_len_le_rowsWeight base; omega
    let emptyRow : request.Row := { fields := alloc.vec.Vec.new request.Field, unknown := false }
    have hpush : alloc.vec.Vec.push base emptyRow =
        .ok ⟨base.val ++ [emptyRow], by simpa using hcap_b⟩ :=
      alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    let v1 : alloc.vec.Vec request.Row := ⟨base.val ++ [emptyRow], by simpa using hcap_b⟩
    have hv1_len : v1.val.length = base.val.length + 1 := by simp [v1]
    have hrow_v1 : rowIdx.val < v1.val.length := by omega
    have hv1_get : v1.val[rowIdx.val]'hrow_v1 = base.val[rowIdx.val]'hrow_b := by
      simp [v1, List.getElem_append_left hrow_b]
    have hv1_w : rowsWeight v1 = rowsWeight base + 1 := by
      unfold rowsWeight
      simp only [v1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        emptyRow, rowWeight, alloc.vec.Vec.new, List.map_nil, List.sum_nil]
      omega
    have hv1_ok : RowsOk v1 maxBytes := rowsOk_push_empty hok_b hcap_b
    have hcap_r4 : rowWeight (v1.val[rowIdx.val]'hrow_v1) + 1 < UScalarTy.Usize.size := by
      have := rowWeight_le_rowsWeight (List.getElem_mem hrow_v1); omega
    obtain ⟨r5, hput, hr5_w, hr5_ok⟩ := row_put_spec (v1.val[rowIdx.val]'hrow_v1) i field
      (.Message (alloc.vec.Vec.len base)) (by rw [hv1_get]; exact hi_b) hcap_r4
    have hval_ok : ValueOk v1.val.length maxBytes (.Message (alloc.vec.Vec.len base)) := by
      change base.val.length < v1.val.length; omega
    refine ⟨v1.set rowIdx r5, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [request.binary.Row.empty, bind_ok]
      rw [hpush]; simp only [bind_ok]
      rw [vec_index_mut_eq _ _ hrow_v1]; simp only [bind_ok]
      rw [hput]; simp only [bind_ok]
    · simp [slice_set_val]; omega
    · have := rowsWeight_set_le_add v1 rowIdx r5 hrow_v1 1 hr5_w
      omega
    · refine rowsOk_set hv1_ok (hr5_ok v1.val.length maxBytes ?_ hval_ok)
      rw [hv1_get]
      exact (hok_b _ (List.getElem_mem hrow_b)).mono (by omega) (Nat.le_refl _)
    · simp [slice_set_val]; omega
  split
  · have hocc : ((v.val[rowIdx.val]'hrow_v).fields.val[i.val]'(by
        have : v.val[rowIdx.val]'hrow_v = r1 := by simp [v, slice_set_val]
        rw [this]; exact hi)).occurrences.val + 1 < UScalarTy.Usize.size := by
      have hv_get : v.val[rowIdx.val]'hrow_v = r1 := by simp [v, slice_set_val]
      have hfw := fieldWeight_le_rowWeight (r := r1) (List.getElem_mem hi)
      have hoc := occurrences_le_fieldWeight (r1.fields.val[i.val]'hi)
      have hocc_le : (r1.fields.val[i.val]'hi).occurrences.val ≤ rowWeight r1 := Nat.le_trans hoc hfw
      simp only [hv_get]
      omega
    have hi_v : i.val < (v.val[rowIdx.val]'hrow_v).fields.val.length := by
      have : v.val[rowIdx.val]'hrow_v = r1 := by simp [v, slice_set_val]
      rw [this]; exact hi
    obtain ⟨r3, r4, hcnt, hr4_w, hr4_ok⟩ := row_count_spec (v.val[rowIdx.val]'hrow_v) i lim hi_v hocc
    rw [vec_index_mut_eq v rowIdx hrow_v]
    simp only [bind_ok, hcnt, branch_eq]
    cases r3 with
    | Err e =>
      refine ⟨core.result.Result.Err e, { self with rows := v.set rowIdx r4 },
        by simp only [bind_ok, from_residual_eq], rfl, by simp [slice_set_val]; omega, ?_, ?_,
        (fun _ h => by cases h)⟩
      · have htmp := rowsWeight_set_le_add v rowIdx r4 hrow_v 1 hr4_w
        change rowsWeight (v.set rowIdx r4) ≤ rowsWeight self.rows + 4
        omega
      · exact rowsOk_set hv_ok (hr4_ok v.val.length maxBytes (hv_ok _ (List.getElem_mem hrow_v)))
    | Ok _ =>
      let v1 := v.set rowIdx r4
      have hv1_len : v1.val.length = self.rows.val.length := by simp [v1, slice_set_val, hv_len]
      have hv1_w : rowsWeight v1 ≤ rowsWeight self.rows + 2 := by
        have htmp := rowsWeight_set_le_add v rowIdx r4 hrow_v 1 hr4_w
        exact Nat.le_trans htmp (by omega)
      have hv1_ok : RowsOk v1 maxBytes :=
        rowsOk_set hv_ok (hr4_ok v.val.length maxBytes (hv_ok _ (List.getElem_mem hrow_v)))
      have hi_v1 : i.val < (v1.val[rowIdx.val]'(by omega)).fields.val.length := by
        have hget : v1.val[rowIdx.val]'(by omega) = r4 := by simp [v1, slice_set_val]
        rw [hget]
        unfold request.binary.Row.count at hcnt
        simp only [vec_index_mut_eq _ _ hi_v, bind_ok] at hcnt
        split at hcnt
        · cases hcnt
        · obtain ⟨_, _, hcnt⟩ := bind_ok_iff.mp hcnt
          cases hcnt; simp [slice_set_val, hi_v]
      obtain ⟨res_rows, hres, hlen_r, hw_r, hok_r, hlt_r⟩ :=
        hpush_and_put v1 (by omega) (by omega) hv1_w hv1_ok hi_v1
      exact ⟨core.result.Result.Ok (alloc.vec.Vec.len v1), { self with rows := res_rows },
        by
          dsimp only at hres ⊢
          simp only [bind_ok]
          have := hres
          simp only [request.binary.Row.empty, bind_ok] at this ⊢
          obtain ⟨v2, hp, this⟩ := bind_ok_iff.mp this
          rw [hp]; simp only [bind_ok]
          obtain ⟨⟨r6, back2⟩, hm, this⟩ := bind_ok_iff.mp this
          rw [hm]; simp only [bind_ok]
          obtain ⟨r7, hput, this⟩ := bind_ok_iff.mp this
          rw [hput]; simp only [bind_ok]
          cases this; rfl,
        rfl, hlen_r, hw_r, hok_r, (fun next h => by cases h; exact hlt_r)⟩
  · have hv_get : v.val[rowIdx.val]'hrow_v = r1 := by simp [v, slice_set_val]
    have hi_v : i.val < (v.val[rowIdx.val]'hrow_v).fields.val.length := by rw [hv_get]; exact hi
    let f := (v.val[rowIdx.val]'hrow_v).fields.val[i.val]'hi_v
    have hidx1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Row) v rowIdx =
        .ok (v.val[rowIdx.val]'hrow_v) := index_eq v rowIdx hrow_v
    have hidx2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Field)
        (v.val[rowIdx.val]'hrow_v).fields i = .ok f := index_eq _ i hi_v
    rw [hidx1]; simp only [bind_ok]
    rw [hidx2]; simp only [bind_ok]
    have hb_emp : alloc.vec.Vec.is_empty f.values = .ok f.values.val.isEmpty := rfl
    have hfinish : ∀ res_rows,
        (do
          let r3 ← request.binary.Row.empty
          let v1 ← alloc.vec.Vec.push v r3
          let (r4, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) v1 rowIdx
          let r5 ← request.binary.Row.put r4 i field (request.Value.Message (alloc.vec.Vec.len v))
          Result.ok (back1 r5)) = .ok res_rows →
        (do
          let r3 ← request.binary.Row.empty
          let v1 ← alloc.vec.Vec.push v r3
          let (r4, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) v1 rowIdx
          let r5 ← request.binary.Row.put r4 i field (request.Value.Message (alloc.vec.Vec.len v))
          Result.ok ((core.result.Result.Ok (alloc.vec.Vec.len v) : core.result.Result Std.Usize request.DecodeError), { self with rows := back1 r5 })) =
        .ok ((core.result.Result.Ok (alloc.vec.Vec.len v) : core.result.Result Std.Usize request.DecodeError), { self with rows := res_rows }) := by
      intro res_rows hres
      simp only [request.binary.Row.empty, bind_ok] at hres ⊢
      obtain ⟨v1, hp, hres⟩ := bind_ok_iff.mp hres
      rw [hp]; simp only [bind_ok]
      obtain ⟨⟨r4, back1⟩, hm, hres⟩ := bind_ok_iff.mp hres
      rw [hm]; simp only [bind_ok]
      obtain ⟨r5, hput, hres⟩ := bind_ok_iff.mp hres
      rw [hput]; simp only [bind_ok]
      cases hres; rfl
    by_cases hemp : f.values.val.isEmpty
    · obtain ⟨res_rows, hres, hlen_r, hw_r, hok_r, hlt_r⟩ :=
        hpush_and_put v hrow_v (by omega) (by omega) hv_ok hi_v
      refine ⟨.Ok (alloc.vec.Vec.len v), { self with rows := res_rows }, ?_, rfl, hlen_r, hw_r, hok_r,
        fun next h => by cases h; exact hlt_r⟩
      rw [hb_emp]; simp only [bind_ok, hemp, ite_true]
      exact hfinish res_rows hres
    · have hpos : 0 < f.values.val.length := by
        cases h : f.values.val with
        | nil => simp [h] at hemp
        | cons _ _ => simp
      have hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Value)
          f.values (⟨0, by decide⟩ : Std.Usize) = .ok (f.values.val[0]'hpos) :=
        index_eq f.values ⟨0, by decide⟩ hpos
      rw [hb_emp]; simp only [bind_ok, hemp, Bool.false_eq_true, ite_false]
      rw [hidx0]; simp only [bind_ok]
      cases hval0 : f.values.val[0]'hpos with
      | Bytes _ =>
        obtain ⟨res_rows, hres, hlen_r, hw_r, hok_r, hlt_r⟩ :=
          hpush_and_put v hrow_v (by omega) (by omega) hv_ok hi_v
        exact ⟨.Ok (alloc.vec.Vec.len v), { self with rows := res_rows },
          hfinish res_rows hres, rfl, hlen_r, hw_r, hok_r, fun next h => by cases h; exact hlt_r⟩
      | Word _ =>
        obtain ⟨res_rows, hres, hlen_r, hw_r, hok_r, hlt_r⟩ :=
          hpush_and_put v hrow_v (by omega) (by omega) hv_ok hi_v
        exact ⟨.Ok (alloc.vec.Vec.len v), { self with rows := res_rows },
          hfinish res_rows hres, rfl, hlen_r, hw_r, hok_r, fun next h => by cases h; exact hlt_r⟩
      | Message id =>
        have hid_lt : id.val < v.val.length := by
          have := hv_ok _ (List.getElem_mem hrow_v) f (List.getElem_mem hi_v) (.Message id)
            (by rw [← hval0]; exact List.getElem_mem hpos)
          exact this
        exact ⟨.Ok id, { self with rows := v }, rfl, rfl, Nat.le_of_eq hv_len.symm, Nat.le_trans hv_w (by omega), hv_ok,
          fun next h => by cases h; exact hid_lt⟩

private theorem decoder_skip_spec (self : request.binary.Decoder)
    (parent : request.binary.Frame) (item : request.binary.Occurrence)
    (numMsgs bytesLen : Nat)
    (hrow : parent.row.val < self.rows.val.length)
    (hparent : FrameOk parent self.rows.val.length numMsgs bytesLen)
    (hframes_cap : self.frames.val.length + 1 < UScalarTy.Usize.size)
    (hrowsOk : RowsOk self.rows bytesLen)
    (hframesOk : ∀ f ∈ self.frames.val, FrameOk f self.rows.val.length numMsgs bytesLen)
    (hchain : FramesEndChain self.frames.val)
    (htop : self.frames.val.getLast? = some parent) :
    ∃ nextOff self', request.binary.Decoder.skip self parent item = .ok (nextOff, self') ∧
      nextOff = item.end ∧
      self.rows.val.length = self'.rows.val.length ∧
      decoderWeight self' ≤ decoderWeight self + 1 ∧
      RowsOk self'.rows bytesLen ∧
      (∀ f ∈ self'.frames.val, FrameOk f self'.rows.val.length numMsgs bytesLen) ∧
      FramesEndChain self'.frames.val ∧
      (∀ top, self'.frames.val.getLast? = some top → top.end = parent.end) := by
  unfold request.binary.Decoder.skip
  simp only [vec_index_mut_eq _ _ hrow, bind_ok]
  have hrow_eq : self.rows.val.length = (self.rows.set parent.row
      { self.rows.val[parent.row.val]'hrow with unknown := true }).val.length := by
    simp [slice_set_val]
  have hrows_w : rowsWeight (self.rows.set parent.row
      { self.rows.val[parent.row.val]'hrow with unknown := true }) ≤ rowsWeight self.rows := by
    have := rowsWeight_set_le_add self.rows parent.row
      { self.rows.val[parent.row.val]'hrow with unknown := true } hrow 0
      (by unfold rowWeight; simp)
    omega
  have hrows_ok' : RowsOk (self.rows.set parent.row
      { self.rows.val[parent.row.val]'hrow with unknown := true }) bytesLen :=
    rowsOk_set hrowsOk (fun f hf => hrowsOk _ (List.getElem_mem hrow) f hf)
  split
  · let childF : request.binary.Frame :=
      { parent with message := none, delimiter := item.number }
    have hpush : alloc.vec.Vec.push self.frames childF =
        .ok ⟨self.frames.val ++ [childF], by simpa using hframes_cap⟩ :=
      alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    have hpush_f : alloc.vec.Vec.push self.frames childF =
        .ok ⟨self.frames.val ++ [childF], by simpa using hframes_cap⟩ := hpush
    rw [hpush_f]; simp only [bind_ok]
    refine ⟨item.end, _, rfl, rfl, hrow_eq, ?_, hrows_ok', ?_, ?_, ?_⟩
    · unfold decoderWeight; dsimp only; simp only [List.length_append, List.length_singleton]
      have h0 : rowsWeight (Slice.set self.rows parent.row
          (request.Row.mk (self.rows.val[parent.row.val]'hrow).fields true)) ≤ rowsWeight self.rows := by
        simpa using rowsWeight_set_le_add self.rows parent.row
          (request.Row.mk (self.rows.val[parent.row.val]'hrow).fields true) hrow 0 (by unfold rowWeight; simp)
      omega
    · intro f hf
      simp only [List.mem_append, List.mem_singleton] at hf
      rcases hf with hmem | rfl
      · have := hframesOk f hmem; exact ⟨by rw [← hrow_eq]; exact this.1, this.2.1, this.2.2⟩
      · refine ⟨by rw [← hrow_eq]; exact hparent.1, hparent.2.1, fun _ h => by cases h⟩
    · have hsplit : self.frames.val = self.frames.val.dropLast ++ [parent] := by
        obtain ⟨front, hfront⟩ := List.getLast?_eq_some_iff.mp htop
        have hdl : self.frames.val.dropLast = front := by rw [hfront, List.dropLast_concat]
        rw [hdl]; exact hfront
      have hch_sp : FramesEndChain (self.frames.val.dropLast ++ [parent]) := by
        rw [← hsplit]; exact hchain
      show FramesEndChain (self.frames.val ++ [childF])
      rw [hsplit]
      simpa [List.append_assoc] using
        framesEndChain_append_singleton _ parent childF hch_sp (Nat.le_refl _)
    · intro top hlast
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hlast
      cases hlast; rfl
  · refine ⟨item.end, _, rfl, rfl, hrow_eq, ?_, hrows_ok', ?_, hchain, ?_⟩
    · unfold decoderWeight; dsimp only
      have hrows_w' : rowsWeight (Slice.set self.rows parent.row
          { self.rows.val[parent.row.val]'hrow with unknown := true }) ≤ rowsWeight self.rows := hrows_w
      exact Nat.le_trans (Nat.add_le_add_right hrows_w' _) (Nat.le_succ _)
    · intro f hf; have := hframesOk f hf; exact ⟨by rw [← hrow_eq]; exact this.1, this.2.1, this.2.2⟩
    · intro top hlast
      rw [htop] at hlast; cases hlast; rfl

private theorem decoder_nested_spec (self : request.binary.Decoder)
    (schema : descriptor.schema.Schema) (parent : request.binary.Frame)
    (map_entry : Bool) (field : descriptor.schema.Column)
    (item : request.binary.Occurrence) (lim : Std.Usize) (bytesLen : Nat)
    (hstart_le : item.start.val ≤ item.end.val)
    (hitem_end : item.end.val ≤ parent.end.val)
    (hrow : parent.row.val < self.rows.val.length)
    (hparent : FrameOk parent self.rows.val.length schema.messages.val.length bytesLen)
    (hcap : decoderWeight self + 5 < UScalarTy.Usize.size)
    (hrowsOk : RowsOk self.rows bytesLen)
    (hframesOk : ∀ f ∈ self.frames.val, FrameOk f self.rows.val.length schema.messages.val.length bytesLen)
    (hchain : FramesEndChain self.frames.val)
    (htop : self.frames.val.getLast? = some parent) :
    ∃ r self', request.binary.Decoder.nested self schema parent map_entry field item lim = .ok (r, self') ∧
      self.rows.val.length ≤ self'.rows.val.length ∧
      self'.frames.val.length ≤ self.frames.val.length + 1 ∧
      decoderWeight self' ≤ decoderWeight self + 5 ∧
      RowsOk self'.rows bytesLen ∧
      (∀ f ∈ self'.frames.val, FrameOk f self'.rows.val.length schema.messages.val.length bytesLen) ∧
      FramesEndChain self'.frames.val ∧
      (∀ nextOff, r = .Ok nextOff →
        (nextOff = item.start ∨ nextOff = item.end) ∧
        (∀ top, self'.frames.val.getLast? = some top → nextOff.val ≤ top.end.val)) := by
  unfold request.binary.Decoder.nested
  obtain ⟨rc, hrc, hmsg_lt⟩ := child_type_total field schema map_entry
  simp only [hrc, bind_ok, branch_eq]
  cases rc with
  | Err e =>
    refine ⟨.Err e, self, by simp only [bind_ok, from_residual_eq],
      Nat.le_refl _, Nat.le_succ _, by omega, hrowsOk, hframesOk, hchain, fun _ h => by cases h⟩
  | Ok p =>
    obtain ⟨msg, group⟩ := p
    have hm_lt := hmsg_lt msg group rfl
    have hframes_cap : self.frames.val.length + 1 < UScalarTy.Usize.size := by
      unfold decoderWeight at hcap; omega
    by_cases hmis : (item.encoding != if group then (⟨3, by decide⟩ : Std.U8) else ⟨2, by decide⟩) = true
    · obtain ⟨nextOff, self', hskip, hnext, hreq, hw, hok, hfo, hch, htop'⟩ :=
        decoder_skip_spec self parent item schema.messages.val.length bytesLen
          hrow hparent hframes_cap hrowsOk hframesOk hchain htop
      have hfl_le : self'.frames.val.length ≤ self.frames.val.length + 1 := by
        unfold request.binary.Decoder.skip at hskip
        simp only [vec_index_mut_eq _ _ hrow, bind_ok] at hskip
        split at hskip
        · obtain ⟨_, hp, hskip⟩ := bind_ok_iff.mp hskip
          cases hskip; rw [alloc.vec.Vec.push_eq_ok_iff.mp hp]; simp
        · cases hskip; exact Nat.le_succ _
      refine ⟨core.result.Result.Ok nextOff, self', ?_,
        by omega, hfl_le, by omega, hok, hfo, hch,
        fun _ h => by cases h; exact ⟨.inr hnext, fun top ht => by
          have := htop' top ht; subst hnext; rw [this]; exact hitem_end⟩⟩
      cases group with
      | true =>
        simp only [ite_true] at hmis ⊢
        simp only [bind_ok, hmis, ite_true, hskip]
      | false =>
        have hmis' : (item.encoding != (⟨2, by decide⟩ : Std.U8)) = true := by
          simpa using hmis
        simp only [ite_false, bind_ok, hmis', ite_true, hskip]
        rfl
    · have hmatch_enc : (item.encoding != if group then (⟨3, by decide⟩ : Std.U8) else ⟨2, by decide⟩) = false := by
        cases h : (item.encoding != if group then (⟨3, by decide⟩ : Std.U8) else ⟨2, by decide⟩) <;> simp_all
      obtain ⟨r1, self1, hchild, hfr1, hlen1, hw1, hok1, hval1⟩ :=
        decoder_child_spec self parent.row field lim bytesLen hrow hrowsOk (by
          dsimp only [decoderWeight] at hcap; omega)
      have hframes_cap1 : self1.frames.val.length + 1 < UScalarTy.Usize.size := by
        rw [hfr1]; exact hframes_cap
      have hfo1 : ∀ f ∈ self1.frames.val,
          FrameOk f self1.rows.val.length schema.messages.val.length bytesLen := by
        intro f hf; rw [hfr1] at hf
        have := hframesOk f hf
        exact ⟨Nat.lt_of_lt_of_le this.1 hlen1, this.2.1, this.2.2⟩
      have hch1 : FramesEndChain self1.frames.val := by rw [hfr1]; exact hchain
      have htop1 : self1.frames.val.getLast? = some parent := by rw [hfr1]; exact htop
      cases r1 with
      | Err e =>
        refine ⟨core.result.Result.Err e, self1, ?_,
          hlen1, by rw [hfr1]; exact Nat.le_succ _,
          by change rowsWeight self1.rows + self1.frames.val.length ≤ rowsWeight self.rows + self.frames.val.length + 5; rw [hfr1]; omega,
          hok1, hfo1, hch1,
          fun _ h => by cases h⟩
        cases group with
        | true =>
          simp only [ite_true] at hmatch_enc ⊢
          simp only [bind_ok, hmatch_enc, Bool.false_eq_true, ite_false, hchild, branch_eq, from_residual_eq]
          rfl
        | false =>
          have hme' : (item.encoding != (⟨2, by decide⟩ : Std.U8)) = false := by
            simpa using hmatch_enc
          simp only [ite_false, bind_ok, hme', Bool.false_eq_true, ite_false, hchild, branch_eq, from_residual_eq]
      | Ok childRow =>
        have hcr_lt := hval1 childRow rfl
        let newF : request.binary.Frame :=
          { message := some msg, row := childRow,
            «end» := if group then parent.end else item.end,
            delimiter := if group then item.number else ⟨0, by decide⟩ }
        have hpush : alloc.vec.Vec.push self1.frames newF =
            .ok ⟨self1.frames.val ++ [newF], by simpa using hframes_cap1⟩ :=
          alloc.vec.Vec.push_eq_ok_iff.mpr rfl
        have hnew_end_le : newF.end.val ≤ parent.end.val := by
          dsimp [newF]; split <;> omega
        have hnew_ok : FrameOk newF self1.rows.val.length schema.messages.val.length bytesLen := by
          refine ⟨hcr_lt, Nat.le_trans hnew_end_le hparent.2.1, fun m hm => by cases hm; exact hm_lt⟩
        have hch' : FramesEndChain (self1.frames.val ++ [newF]) := by
          have hsplit : self1.frames.val = self1.frames.val.dropLast ++ [parent] := by
            obtain ⟨front, hfront⟩ := List.getLast?_eq_some_iff.mp htop1
            have hdl : self1.frames.val.dropLast = front := by rw [hfront, List.dropLast_concat]
            rw [hdl]; exact hfront
          have hch_sp : FramesEndChain (self1.frames.val.dropLast ++ [parent]) := by
            rw [← hsplit]; exact hch1
          rw [hsplit]
          simpa [List.append_assoc] using
            framesEndChain_append_singleton _ parent newF hch_sp hnew_end_le
        refine ⟨core.result.Result.Ok item.start,
          { self1 with frames := ⟨self1.frames.val ++ [newF], by simpa using hframes_cap1⟩ }, ?_,
          hlen1, by simp [hfr1],
          by change rowsWeight self1.rows + (self1.frames.val ++ [newF]).length ≤ rowsWeight self.rows + self.frames.val.length + 5; simp only [List.length_append, List.length_singleton]; rw [hfr1]; omega,
          hok1, ?_, hch', ?_⟩
        · cases group with
          | true =>
            simp only [ite_true] at hmatch_enc ⊢
            simp only [bind_ok, hmatch_enc, Bool.false_eq_true, ite_false, hchild, branch_eq, ite_true]
            dsimp only [newF] at hpush ⊢
            simp only [ite_true] at hpush ⊢
            rw [hpush]; rfl
          | false =>
            have hme' : (item.encoding != (⟨2, by decide⟩ : Std.U8)) = false := by
              simpa using hmatch_enc
            simp only [ite_false, bind_ok, hme', Bool.false_eq_true, hchild, branch_eq]
            dsimp only [newF] at hpush ⊢
            simp only [Bool.false_eq_true, ite_false] at hpush ⊢
            rw [hpush]; rfl
        · intro f hf
          simp only [List.mem_append, List.mem_singleton] at hf
          rcases hf with hmem | rfl
          · exact hfo1 f hmem
          · exact hnew_ok
        · intro _ h; cases h
          refine ⟨.inl rfl, fun top ht => ?_⟩
          simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at ht
          cases ht; dsimp [newF]; split <;> omega

private theorem consume_skip_spec (self : request.binary.Decoder)
    (numMsgs bytesLen : Nat)
    (parent : request.binary.Frame) (item : request.binary.Occurrence) (off : Std.Usize)
    (hoff_lt : off.val < item.start.val)
    (hstart_le : item.start.val ≤ item.end.val)
    (hend_le : item.end.val ≤ parent.end.val)
    (hmax : bytesLen ≤ 4194304)
    (hrows_pos : 0 < self.rows.val.length)
    (hw : decoderWeight self ≤ 2 + 5 * off.val)
    (hrowsOk : RowsOk self.rows bytesLen)
    (hframesOk : ∀ f ∈ self.frames.val, FrameOk f self.rows.val.length numMsgs bytesLen)
    (hchain : FramesEndChain self.frames.val)
    (htop : self.frames.val.getLast? = some parent)
    (hparent : FrameOk parent self.rows.val.length numMsgs bytesLen)
    (hrow_lt : parent.row.val < self.rows.val.length)
    (hframes_cap : self.frames.val.length + 1 < UScalarTy.Usize.size) :
    ∃ (r : core.result.Result Std.Usize request.DecodeError) (self' : request.binary.Decoder), (do
        let (i, self1) ← request.binary.Decoder.skip self parent item
        Result.ok (core.result.Result.Ok i, self1)) = .ok (r, self') ∧
      (∀ nextOff, r = .Ok nextOff →
        DecodeInv numMsgs bytesLen self' nextOff ∧
        2 * (bytesLen - nextOff.val) + self'.frames.val.length <
          2 * (bytesLen - off.val) + self.frames.val.length) ∧
      (∀ e, r = .Err e → True) := by
  obtain ⟨nextOff, self', hskip, hnext, hreq, hw', hok', hfo', hch', htop'⟩ :=
    decoder_skip_spec self parent item numMsgs bytesLen
      hrow_lt hparent hframes_cap hrowsOk hframesOk hchain htop
  refine ⟨core.result.Result.Ok nextOff, self', by simp [hskip], ?_, (fun _ h => by cases h)⟩
  intro _ h; cases h; subst hnext
  have hfl_le : self'.frames.val.length ≤ self.frames.val.length + 1 := by
    unfold request.binary.Decoder.skip at hskip
    simp only [vec_index_mut_eq _ _ hrow_lt, bind_ok] at hskip
    split at hskip
    · obtain ⟨_, hp, hsk⟩ := bind_ok_iff.mp hskip
      cases hsk; rw [alloc.vec.Vec.push_eq_ok_iff.mp hp]; simp
    · cases hskip; exact Nat.le_succ _
  have hpos' : 0 < self'.rows.val.length := by rw [← hreq]; exact hrows_pos
  have hw_bound : decoderWeight self' ≤ 2 + 5 * item.end.val := by omega
  have htop_bound : ∀ top, self'.frames.val.getLast? = some top → item.end.val ≤ top.end.val := by
    intro top ht; rw [htop' top ht]; exact hend_le
  have hrank : 2 * (bytesLen - item.end.val) + self'.frames.val.length <
      2 * (bytesLen - off.val) + self.frames.val.length := by
    have := hparent.2.1; omega
  exact ⟨⟨hmax, Nat.le_trans hend_le hparent.2.1, hpos', hw_bound, hok', hfo', hch', htop_bound⟩, hrank⟩

private theorem consume_numeric_spec (self : request.binary.Decoder)
    (schema : descriptor.schema.Schema) (bytesLen : Nat)
    (parent : request.binary.Frame) (col : descriptor.schema.Column)
    (item : request.binary.Occurrence) (lim off : Std.Usize)
    (hoff_lt : off.val < item.start.val)
    (hstart_le : item.start.val ≤ item.end.val)
    (hend_le : item.end.val ≤ parent.end.val)
    (hmax : bytesLen ≤ 4194304)
    (hrows_pos : 0 < self.rows.val.length)
    (hw : decoderWeight self ≤ 2 + 5 * off.val)
    (hrowsOk : RowsOk self.rows bytesLen)
    (hframesOk : ∀ f ∈ self.frames.val, FrameOk f self.rows.val.length schema.messages.val.length bytesLen)
    (hchain : FramesEndChain self.frames.val)
    (htop : self.frames.val.getLast? = some parent)
    (hparent : FrameOk parent self.rows.val.length schema.messages.val.length bytesLen)
    (hrow_lt : parent.row.val < self.rows.val.length)
    (hrow_cap : rowWeight (self.rows.val[parent.row.val]'hrow_lt) + 3 < UScalarTy.Usize.size) :
    ∃ r self', (do
        let (r1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) self.rows parent.row
        let (r2, r3) ← request.binary.Row.numeric r1 schema col item.word lim
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | .Continue _ => Result.ok (core.result.Result.Ok item.end, { self with rows := back r3 })
        | .Break residual => do
          let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Std.Usize (core.convert.FromSame request.DecodeError) residual
          Result.ok (r4, { self with rows := back r3 })) = .ok (r, self') ∧
      (∀ nextOff, r = .Ok nextOff →
        DecodeInv schema.messages.val.length bytesLen self' nextOff ∧
        2 * (bytesLen - nextOff.val) + self'.frames.val.length <
          2 * (bytesLen - off.val) + self.frames.val.length) ∧
      (∀ e, r = .Err e → True) := by
  obtain ⟨r2, r3, hnum, hw3, hok3⟩ := row_numeric_spec
    (self.rows.val[parent.row.val]'hrow_lt) schema col item.word lim hrow_cap
  simp only [vec_index_mut_eq _ _ hrow_lt, bind_ok, hnum, branch_eq]
  cases r2 with
  | Err e =>
    exact ⟨.Err e, { self with rows := self.rows.set parent.row r3 },
      by simp only [bind_ok, from_residual_eq], (fun _ h => by cases h), (fun _ _ => trivial)⟩
  | Ok _ =>
    have hlen_eq : (self.rows.set parent.row r3).val.length = self.rows.val.length := by
      simp [slice_set_val]
    have hdw : decoderWeight { self with rows := self.rows.set parent.row r3 } ≤ decoderWeight self + 3 := by
      change rowsWeight (self.rows.set parent.row r3) + self.frames.val.length ≤ rowsWeight self.rows + self.frames.val.length + 3
      have := rowsWeight_set_le_add self.rows parent.row r3 hrow_lt 3 hw3
      omega
    have hrank : 2 * (bytesLen - item.end.val) + self.frames.val.length <
        2 * (bytesLen - off.val) + self.frames.val.length := by
      have := hparent.2.1; omega
    refine ⟨.Ok item.end, { self with rows := self.rows.set parent.row r3 }, rfl, ?_, fun _ h => by cases h⟩
    · intro _ h; cases h
      exact ⟨⟨hmax, Nat.le_trans hend_le hparent.2.1, by change 0 < (self.rows.set parent.row r3).val.length; omega, by omega,
        rowsOk_set hrowsOk (hok3 _ _ (hrowsOk _ (List.getElem_mem hrow_lt))),
        by intro f hf; simpa [← hlen_eq] using hframesOk f hf,
        hchain, fun top ht => by rw [htop] at ht; cases ht; exact hend_le⟩, hrank⟩

private theorem consume_lenpref_spec (self : request.binary.Decoder)
    (schema : descriptor.schema.Schema) (bytes : Slice Std.U8)
    (parent : request.binary.Frame) (col : descriptor.schema.Column)
    (item : request.binary.Occurrence) (enc : Std.U8) (lim off : Std.Usize)
    (hoff_lt : off.val < item.start.val)
    (hstart_le : item.start.val ≤ item.end.val)
    (hend_le : item.end.val ≤ parent.end.val)
    (hmax : bytes.val.length ≤ 4194304)
    (hrows_pos : 0 < self.rows.val.length)
    (hw : decoderWeight self ≤ 2 + 5 * off.val)
    (hrowsOk : RowsOk self.rows bytes.val.length)
    (hframesOk : ∀ f ∈ self.frames.val, FrameOk f self.rows.val.length schema.messages.val.length bytes.val.length)
    (hchain : FramesEndChain self.frames.val)
    (htop : self.frames.val.getLast? = some parent)
    (hparent : FrameOk parent self.rows.val.length schema.messages.val.length bytes.val.length)
    (hrow_lt : parent.row.val < self.rows.val.length)
    (hrow_cap : rowWeight (self.rows.val[parent.row.val]'hrow_lt) +
        3 * (item.end.val - item.start.val) < UScalarTy.Usize.size)
    (hrow_cap3 : rowWeight (self.rows.val[parent.row.val]'hrow_lt) + 3 < UScalarTy.Usize.size) :
    ∃ r self', (do
        let (pfx, _) ← core.slice.Slice.split_at bytes item.end
        let (_, contents) ← core.slice.Slice.split_at pfx item.start
        if enc = (⟨2, by decide⟩ : Std.U8) then do
          let (r1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) self.rows parent.row
          let (r2, r3) ← request.binary.Row.bytes r1 col contents lim
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | .Continue _ => Result.ok (core.result.Result.Ok item.end, { self with rows := back r3 })
          | .Break residual => do
            let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Std.Usize (core.convert.FromSame request.DecodeError) residual
            Result.ok (r4, { self with rows := back r3 })
        else do
          let (r1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) self.rows parent.row
          let (r2, r3) ← request.binary.Row.packed r1 schema col contents enc lim
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | .Continue _ => Result.ok (core.result.Result.Ok item.end, { self with rows := back r3 })
          | .Break residual => do
            let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Std.Usize (core.convert.FromSame request.DecodeError) residual
            Result.ok (r4, { self with rows := back r3 })) = .ok (r, self') ∧
      (∀ nextOff, r = .Ok nextOff →
        DecodeInv schema.messages.val.length bytes.val.length self' nextOff ∧
        2 * (bytes.val.length - nextOff.val) + self'.frames.val.length <
          2 * (bytes.val.length - off.val) + self.frames.val.length) ∧
      (∀ e, r = .Err e → True) := by
  obtain ⟨pfx, _, hsp1, hpfx_val, _⟩ :=
    split_at_of_le bytes item.end (Nat.le_trans hend_le hparent.2.1)
  have hpfx_len : pfx.val.length = item.end.val := by
    have := hparent.2.1; rw [hpfx_val, List.length_take]; omega
  obtain ⟨_, contents, hsp2, _, hcont_val⟩ :=
    split_at_of_le pfx item.start (by omega)
  have hcont_len : contents.val.length = item.end.val - item.start.val := by
    rw [hcont_val, List.length_drop, hpfx_len]
  have hrank : 2 * (bytes.val.length - item.end.val) + self.frames.val.length <
      2 * (bytes.val.length - off.val) + self.frames.val.length := by
    have := hparent.2.1; omega
  simp only [hsp1, bind_ok, hsp2]
  by_cases h2 : enc = (⟨2, by decide⟩ : Std.U8)
  · obtain ⟨r2, r3, hby, hw3, hok3⟩ := row_bytes_spec
      (self.rows.val[parent.row.val]'hrow_lt) col contents lim hrow_cap3
    simp only [ite_eq_left h2, vec_index_mut_eq _ _ hrow_lt, bind_ok, hby, branch_eq]
    cases r2 with
    | Err e =>
      exact ⟨.Err e, { self with rows := self.rows.set parent.row r3 },
        by simp only [bind_ok, from_residual_eq], (fun _ h => by cases h), (fun _ _ => trivial)⟩
    | Ok _ =>
      have hlen_eq : (self.rows.set parent.row r3).val.length = self.rows.val.length := by
        simp [slice_set_val]
      have hdw : decoderWeight { self with rows := self.rows.set parent.row r3 } ≤ decoderWeight self + 3 := by
        change rowsWeight (self.rows.set parent.row r3) + self.frames.val.length ≤ rowsWeight self.rows + self.frames.val.length + 3
        have := rowsWeight_set_le_add self.rows parent.row r3 hrow_lt 3 hw3
        omega
      refine ⟨.Ok item.end, { self with rows := self.rows.set parent.row r3 }, rfl, ?_, fun _ h => by cases h⟩
      intro _ h; cases h
      exact ⟨⟨hmax, Nat.le_trans hend_le hparent.2.1, by change 0 < (self.rows.set parent.row r3).val.length; omega, by omega,
        rowsOk_set hrowsOk (hok3 _ _ (hrowsOk _ (List.getElem_mem hrow_lt)) (by have := hparent.2.1; omega)),
        by intro f hf; simpa [← hlen_eq] using hframesOk f hf,
        hchain, fun top ht => by rw [htop] at ht; cases ht; exact hend_le⟩, hrank⟩
  · obtain ⟨r2, r3, hpk, hw3, hok3⟩ := row_packed_spec
      (self.rows.val[parent.row.val]'hrow_lt) schema col contents enc lim (by rw [hcont_len]; exact hrow_cap)
    simp only [ite_eq_right h2, vec_index_mut_eq _ _ hrow_lt, bind_ok, hpk, branch_eq]
    cases r2 with
    | Err e =>
      exact ⟨.Err e, { self with rows := self.rows.set parent.row r3 },
        by simp only [bind_ok, from_residual_eq], (fun _ h => by cases h), (fun _ _ => trivial)⟩
    | Ok _ =>
      have hlen_eq : (self.rows.set parent.row r3).val.length = self.rows.val.length := by
        simp [slice_set_val]
      have hdw : decoderWeight { self with rows := self.rows.set parent.row r3 } ≤
          decoderWeight self + 3 * (item.end.val - item.start.val) := by
        change rowsWeight (self.rows.set parent.row r3) + self.frames.val.length ≤
          rowsWeight self.rows + self.frames.val.length + 3 * (item.end.val - item.start.val)
        have := rowsWeight_set_le_add self.rows parent.row r3 hrow_lt
          (3 * contents.val.length) hw3
        rw [hcont_len] at this
        omega
      refine ⟨.Ok item.end, { self with rows := self.rows.set parent.row r3 }, rfl, ?_, fun _ h => by cases h⟩
      intro _ h; cases h
      exact ⟨⟨hmax, Nat.le_trans hend_le hparent.2.1, by change 0 < (self.rows.set parent.row r3).val.length; omega, by omega,
        rowsOk_set hrowsOk (hok3 _ _ (hrowsOk _ (List.getElem_mem hrow_lt))),
        by intro f hf; simpa [← hlen_eq] using hframesOk f hf,
        hchain, fun top ht => by rw [htop] at ht; cases ht; exact hend_le⟩, hrank⟩

private theorem decoder_consume_spec (self : request.binary.Decoder)
    (schema : descriptor.schema.Schema) (method : descriptor.Method) (bytes : Slice Std.U8)
    (parent : request.binary.Frame) (item : request.binary.Occurrence) (off : Std.Usize)
    (hoff_lt : off.val < item.start.val)
    (hstart_le : item.start.val ≤ item.end.val)
    (hend_le : item.end.val ≤ parent.end.val)
    (hinv : DecodeInv schema.messages.val.length bytes.val.length self off)
    (htop : self.frames.val.getLast? = some parent) :
    ∃ r self', request.binary.Decoder.consume self schema method bytes parent item = .ok (r, self') ∧
      (∀ nextOff, r = .Ok nextOff →
        DecodeInv schema.messages.val.length bytes.val.length self' nextOff ∧
        2 * (bytes.val.length - nextOff.val) + self'.frames.val.length <
          2 * (bytes.val.length - off.val) + self.frames.val.length) ∧
      (∀ e, r = .Err e → True) := by
  obtain ⟨hmax, hoff_le, hrows_pos, hw, hrowsOk, hframesOk, hchain, htop_le⟩ := hinv
  have hparent : FrameOk parent self.rows.val.length schema.messages.val.length bytes.val.length :=
    hframesOk parent (List.mem_of_getLast? htop)
  have hrow_lt : parent.row.val < self.rows.val.length := hparent.1
  have hcap5 : decoderWeight self + 5 < UScalarTy.Usize.size := by rw [usize_size]; omega
  unfold request.binary.Decoder.consume
  by_cases h4 : item.encoding = (⟨4, by decide⟩ : Std.U8)
  · simp only [ite_eq_left h4]
    by_cases hdelim : (parent.delimiter != item.number) = true
    · exact ⟨core.result.Result.Err request.DecodeError.Malformed, self,
        by simp [hdelim], (fun _ h => by cases h), (fun _ _ => trivial)⟩
    · have hfr_pos : 0 < self.frames.val.length := by
        cases h : self.frames.val with
        | nil => simp [h] at htop
        | cons _ _ => simp
      obtain ⟨top', rest, hpop, hrest_dl, hrest_len, hsplit⟩ := vec_pop_eq_of_nonempty self.frames hfr_pos
      have htop_eq : top' = parent := by
        obtain ⟨f, hf⟩ := List.getLast?_eq_some_iff.mp htop
        have hlist : rest.val ++ [top'] = f ++ [parent] := by rw [← hsplit, hf]
        have := congrArg List.getLast? hlist
        simpa using this
      rw [htop_eq] at hsplit
      refine ⟨core.result.Result.Ok item.end, { self with frames := rest },
        by simp [hdelim, hpop], ?_, (fun _ h => by cases h)⟩
      intro _ h; cases h
      have hrank : 2 * (bytes.val.length - item.end.val) + rest.val.length <
          2 * (bytes.val.length - off.val) + self.frames.val.length := by
        have := hparent.2.1; omega
      refine ⟨⟨hmax, Nat.le_trans hend_le hparent.2.1, hrows_pos, ?_, hrowsOk, ?_, ?_, ?_⟩, hrank⟩
      · unfold decoderWeight at hw ⊢; dsimp only; omega
      · intro f hf
        apply hframesOk f
        rw [hsplit]; exact List.mem_append_left _ hf
      · rw [hrest_dl]; exact framesEndChain_dropLast _ hchain
      · intro below hlast
        obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hlast
        have hch' : FramesEndChain (pre ++ [below, parent]) := by
          rw [hsplit, hpre] at hchain; simpa [List.append_assoc] using hchain
        have hpend := framesEndChain_last_pair pre below parent hch'
        omega
  · simp only [ite_eq_right h4]
    have hframes_cap : self.frames.val.length + 1 < UScalarTy.Usize.size := by
      unfold decoderWeight at hcap5; omega
    cases hpm : parent.message with
    | none =>
      exact consume_skip_spec self schema.messages.val.length bytes.val.length parent item off
        hoff_lt hstart_le hend_le hmax hrows_pos hw hrowsOk hframesOk hchain htop hparent hrow_lt hframes_cap
    | some msgIdx =>
      have hm_lt : msgIdx.val < schema.messages.val.length := hparent.2.2 msgIdx hpm
      simp only [index_eq _ _ hm_lt, bind_ok]
      obtain ⟨found, hfound, _⟩ := Lookup.field (schema.messages.val[msgIdx.val]'hm_lt) item.number
      simp only [hfound, bind_ok]
      cases found with
      | none =>
        exact consume_skip_spec self schema.messages.val.length bytes.val.length parent item off
          hoff_lt hstart_le hend_le hmax hrows_pos hw hrowsOk hframesOk hchain htop hparent hrow_lt hframes_cap
      | some col =>
        obtain ⟨lim, hlim⟩ := item_limit_total method parent.row col.name
        simp only [hlim, bind_ok]
        by_cases h11 : col.kind = (⟨11, by decide⟩ : Std.U8)
        · obtain ⟨rn, self', hnest, hlen_r, hfl_le, hw', hok', hfo', hch', hpost⟩ :=
            decoder_nested_spec self schema parent (schema.messages.val[msgIdx.val]'hm_lt).map_entry
              col item lim bytes.val.length hstart_le hend_le hrow_lt hparent hcap5 hrowsOk hframesOk hchain htop
          refine ⟨rn, self', by simp [h11, hnest], ?_, fun _ _ => trivial⟩
          intro nextOff hr
          obtain ⟨hcases, htop'⟩ := hpost nextOff hr
          have hoff_lt' : off.val < nextOff.val := by rcases hcases with rfl | rfl <;> omega
          have hnext_le : nextOff.val ≤ bytes.val.length := by
            rcases hcases with rfl | rfl <;> exact Nat.le_trans (by omega) hparent.2.1
          exact ⟨⟨hmax, hnext_le, by omega, by omega, hok', hfo', hch', htop'⟩, by omega⟩
        · obtain ⟨re, hre⟩ := encoding_total col.kind
          simp only [ite_eq_right h11, hre, bind_ok, branch_eq]
          cases re with
          | Err e =>
            exact ⟨.Err e, self, by simp only [bind_ok, from_residual_eq],
              (fun _ h => by cases h), (fun _ _ => trivial)⟩
          | Ok enc =>
            simp only [bind_ok]
            have hrow_cap : rowWeight (self.rows.val[parent.row.val]'hrow_lt) +
                3 * (item.end.val - item.start.val) < UScalarTy.Usize.size := by
              have := rowWeight_le_rowsWeight (List.getElem_mem hrow_lt)
              have := hparent.2.1
              unfold decoderWeight at hw; rw [usize_size]; omega
            have hrow_cap3 : rowWeight (self.rows.val[parent.row.val]'hrow_lt) + 3 < UScalarTy.Usize.size := by
              have := rowWeight_le_rowsWeight (List.getElem_mem hrow_lt)
              unfold decoderWeight at hw; rw [usize_size]; omega
            by_cases hlenpref : item.encoding = (⟨2, by decide⟩ : Std.U8)
            · simp only [ite_eq_left hlenpref]
              by_cases henc2 : enc = (⟨2, by decide⟩ : Std.U8)
              · have h := consume_lenpref_spec self schema bytes parent col item enc lim off
                  hoff_lt hstart_le hend_le hmax hrows_pos hw hrowsOk hframesOk hchain htop hparent hrow_lt hrow_cap hrow_cap3
                simp only [ite_eq_left henc2] at h ⊢
                exact h
              · simp only [ite_eq_right henc2]
                by_cases hrep : col.repeated = true
                · have h := consume_lenpref_spec self schema bytes parent col item enc lim off
                    hoff_lt hstart_le hend_le hmax hrows_pos hw hrowsOk hframesOk hchain htop hparent hrow_lt hrow_cap hrow_cap3
                  simp only [hrep, ite_true, ite_eq_right henc2] at h ⊢
                  exact h
                · simp only [hrep, Bool.false_eq_true, ite_false]
                  by_cases heq_enc : item.encoding = enc
                  · simp only [ite_eq_left heq_enc]
                    exact consume_numeric_spec self schema bytes.val.length parent col item lim off
                      hoff_lt hstart_le hend_le hmax hrows_pos hw hrowsOk hframesOk hchain htop hparent hrow_lt hrow_cap3
                  · simp only [ite_eq_right heq_enc]
                    exact consume_skip_spec self schema.messages.val.length bytes.val.length parent item off
                      hoff_lt hstart_le hend_le hmax hrows_pos hw hrowsOk hframesOk hchain htop hparent hrow_lt hframes_cap
            · simp only [ite_eq_right hlenpref]
              by_cases heq_enc : item.encoding = enc
              · simp only [ite_eq_left heq_enc]
                exact consume_numeric_spec self schema bytes.val.length parent col item lim off
                  hoff_lt hstart_le hend_le hmax hrows_pos hw hrowsOk hframesOk hchain htop hparent hrow_lt hrow_cap3
              · simp only [ite_eq_right heq_enc]
                exact consume_skip_spec self schema.messages.val.length bytes.val.length parent item off
                  hoff_lt hstart_le hend_le hmax hrows_pos hw hrowsOk hframesOk hchain htop hparent hrow_lt hframes_cap

/-! ## Section 5: Top-level totality and output bounds -/

private theorem decode_loop_step_spec (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (d : request.binary.Decoder) (off : Std.Usize)
    (hinv : DecodeInv schema.messages.val.length bytes.val.length d off) :
    ∃ flow, request.binary.decode_loop.body schema method.rpc method.input method.disposition
        method.effect method.requirements method.address method.batch method.item_filter
        method.server_streaming method.writer bytes d off = .ok flow ∧
      (∀ st', flow = .cont st' →
        DecodeInv schema.messages.val.length bytes.val.length st'.1 st'.2 ∧
        2 * (bytes.val.length - st'.2.val) + st'.1.frames.val.length <
          2 * (bytes.val.length - off.val) + d.frames.val.length) ∧
      (∀ r, flow = .done r → ∀ msg, r = .Ok msg →
        0 < msg.rows.val.length ∧ RowsOk msg.rows bytes.val.length ∧
          rowsWeight msg.rows ≤ 2 + 5 * bytes.val.length) := by
  obtain ⟨hmax', hoff_le, hrows_pos, hw, hrowsOk, hframesOk, hchain, htop_le⟩ := hinv
  unfold request.binary.decode_loop.body
  by_cases hemp : d.frames.val.isEmpty
  · refine ⟨.done (core.result.Result.Ok { rows := d.rows }), by simp [alloc.vec.Vec.is_empty, hemp],
      (fun _ h => by cases h),
      (fun _ h msg hm => by cases h; cases hm; exact ⟨hrows_pos, hrowsOk, by unfold decoderWeight at hw; dsimp only; omega⟩)⟩
  · have hfr_pos : 0 < d.frames.val.length := by
      cases h : d.frames.val with
      | nil => simp [h] at hemp
      | cons _ _ => simp
    have hsub : alloc.vec.Vec.len d.frames - (⟨1, by decide⟩ : Std.Usize) =
        Result.ok (⟨d.frames.val.length - 1, by have := d.frames.bound; omega⟩ : Std.Usize) :=
      UScalar.sub_of_le (alloc.vec.Vec.len d.frames) (⟨1, by decide⟩ : Std.Usize) hfr_pos
    have hlast_idx : d.frames.val.length - 1 < d.frames.val.length := by omega
    let top := d.frames.val[d.frames.val.length - 1]'hlast_idx
    have htop : d.frames.val.getLast? = some top := by
      rw [List.getLast?_eq_getElem?]
      simp [hlast_idx, top]
    have htop_ok := hframesOk top (List.mem_of_getLast? htop)
    have hoff_top : off.val ≤ top.end.val := htop_le top htop
    have hidx_top : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.binary.Frame)
        d.frames ⟨d.frames.val.length - 1, by have := d.frames.bound; omega⟩ = .ok top :=
      index_eq d.frames ⟨d.frames.val.length - 1, by have := d.frames.bound; omega⟩ hlast_idx
    simp only [alloc.vec.Vec.is_empty, hemp, Bool.false_eq_true, ite_false,
      hsub, bind_ok, hidx_top]
    by_cases heq_end : off = top.end
    · simp only [heq_end, ite_true]
      by_cases hdel : (top.delimiter != (⟨0, by decide⟩ : Std.U32)) = true
      · refine ⟨.done (core.result.Result.Err request.DecodeError.Malformed), ?_,
          (fun _ h => by cases h), (fun _ h _ hm => by cases h; cases hm)⟩
        simp only [hdel, ite_true]
      · have hdel_f : (top.delimiter != (⟨0, by decide⟩ : Std.U32)) = false := by
          cases h : (top.delimiter != (⟨0, by decide⟩ : Std.U32)) <;> simp_all
        obtain ⟨top', rest, hpop, hrest_dl, hrest_len, hsplit⟩ :=
          vec_pop_eq_of_nonempty d.frames hfr_pos
        refine ⟨.cont ({ d with frames := rest }, top.end), ?_, ?_, (fun _ h => by cases h)⟩
        · simp only [hdel_f, Bool.false_eq_true, ite_false, hpop, bind_ok]
        · intro _ h; cases h
          have htop_eq : top' = top := by
            obtain ⟨f, hf⟩ := List.getLast?_eq_some_iff.mp htop
            have hlist : rest.val ++ [top'] = f ++ [top] := by rw [← hsplit, hf]
            have := congrArg List.getLast? hlist
            simpa using this
          rw [htop_eq] at hsplit
          have hw' : decoderWeight { d with frames := rest } ≤ 2 + 5 * top.end.val := by
            dsimp only [decoderWeight] at hw ⊢; rw [heq_end] at hw; omega
          refine ⟨⟨hmax', heq_end ▸ hoff_le, hrows_pos, hw', hrowsOk,
            fun f hf => hframesOk f (by rw [hsplit]; exact List.mem_append_left _ hf),
            by rw [hrest_dl]; exact framesEndChain_dropLast _ hchain, ?_⟩,
            by dsimp only; omega⟩
          intro below hlast
          obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hlast
          have hch' : FramesEndChain (pre ++ [below, top]) := by
            rw [hsplit, hpre] at hchain; simpa [List.append_assoc] using hchain
          have := framesEndChain_last_pair pre below top hch'
          omega
    · obtain ⟨ri, hri, hrib⟩ := occurrence_total bytes off top.end hoff_top htop_ok.2.1
      simp only [ite_eq_right heq_end, hri, bind_ok, branch_eq]
      cases ri with
      | Err e =>
        refine ⟨.done (core.result.Result.Err e), ?_,
          (fun _ h => by cases h), (fun _ h _ hm => by cases h; cases hm)⟩
        simp only [bind_ok, from_residual_eq]
      | Ok item =>
        have ⟨h1, h2, h3⟩ := hrib item rfl
        obtain ⟨rc, d', hcons, hcons_ok, _⟩ :=
          decoder_consume_spec d schema method bytes top item off h1 h2 h3
            ⟨hmax', hoff_le, hrows_pos, hw, hrowsOk, hframesOk, hchain, htop_le⟩ htop
        simp only [bind_ok, hcons, branch_eq]
        cases rc with
        | Err e =>
          refine ⟨.done (core.result.Result.Err e), ?_,
            (fun _ h => by cases h), (fun _ h _ hm => by cases h; cases hm)⟩
          simp only [bind_ok, from_residual_eq]
        | Ok nextOff =>
          exact ⟨.cont (d', nextOff), by simp only [bind_ok],
            (fun _ h => by cases h; exact hcons_ok nextOff rfl),
            (fun _ h => by cases h)⟩

private theorem decode_loop_spec (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (root : Std.Usize)
    (hmax : bytes.val.length ≤ 4194304)
    (hroot_lt : root.val < schema.messages.val.length) :
    let row0 : request.Row := { fields := alloc.vec.Vec.new request.Field, unknown := false }
    let frame0 : request.binary.Frame :=
      { message := some root, row := ⟨0, by decide⟩, «end» := Slice.len bytes, delimiter := ⟨0, by decide⟩ }
    let initRows : alloc.vec.Vec request.Row :=
      ⟨[row0], by simp [usize_size]⟩
    let initFrames : alloc.vec.Vec request.binary.Frame :=
      ⟨[frame0], by simp [usize_size]⟩
    ∃ r, request.binary.decode_loop schema method.rpc method.input method.disposition
        method.effect method.requirements method.address method.batch method.item_filter
        method.server_streaming method.writer bytes { rows := initRows, frames := initFrames }
        ⟨0, by decide⟩ = .ok r ∧
      ∀ msg, r = .Ok msg → 0 < msg.rows.val.length ∧ RowsOk msg.rows bytes.val.length ∧
          rowsWeight msg.rows ≤ 2 + 5 * bytes.val.length := by
  intro row0 frame0 initRows initFrames
  unfold request.binary.decode_loop
  let body := fun (d, off) =>
    request.binary.decode_loop.body schema method.rpc method.input method.disposition
      method.effect method.requirements method.address method.batch method.item_filter
      method.server_streaming method.writer bytes d off
  have hinit : DecodeInv schema.messages.val.length bytes.val.length
      { rows := initRows, frames := initFrames } ⟨0, by decide⟩ := by
    refine ⟨hmax, Nat.zero_le _, by simp [initRows], ?_, ?_, ?_, trivial, ?_⟩
    · unfold decoderWeight rowsWeight; simp [initRows, initFrames, row0, rowWeight, alloc.vec.Vec.new]
    · intro r hr; simp [initRows, row0] at hr; subst hr; exact rowOk_empty _ _
    · intro f hf; simp [initFrames, frame0] at hf; subst hf
      exact ⟨by change 0 < 1; decide, Nat.le_refl _, fun m hm => by cases hm; exact hroot_lt⟩
    · intro top ht; simp [initFrames, frame0] at ht; subst ht; exact Nat.zero_le _
  have hstep : ∀ (st : request.binary.Decoder × Std.Usize),
      DecodeInv schema.messages.val.length bytes.val.length st.1 st.2 →
      ∃ flow, body st = .ok flow ∧
        (∀ st', flow = .cont st' →
          DecodeInv schema.messages.val.length bytes.val.length st'.1 st'.2 ∧
          2 * (bytes.val.length - st'.2.val) + st'.1.frames.val.length <
            2 * (bytes.val.length - st.2.val) + st.1.frames.val.length) ∧
        (∀ r, flow = .done r → ∀ msg, r = .Ok msg →
          0 < msg.rows.val.length ∧ RowsOk msg.rows bytes.val.length ∧
          rowsWeight msg.rows ≤ 2 + 5 * bytes.val.length) :=
    fun ⟨d, off⟩ hinv => decode_loop_step_spec schema method bytes d off hinv
  exact loop_total_post body
    (fun st => DecodeInv schema.messages.val.length bytes.val.length st.1 st.2)
    (fun st => 2 * (bytes.val.length - st.2.val) + st.1.frames.val.length)
    (fun r => ∀ msg, r = .Ok msg → 0 < msg.rows.val.length ∧ RowsOk msg.rows bytes.val.length ∧
          rowsWeight msg.rows ≤ 2 + 5 * bytes.val.length)
    (x := ({ rows := initRows, frames := initFrames }, ⟨0, by decide⟩))
    (fun st st' hst hc => by
      obtain ⟨flow, hf, hcont, _⟩ := hstep st hst
      rw [hf] at hc; cases hc; exact (hcont st' rfl).1)
    (fun st hst => by
      have ⟨hmax', hoff_le, _, hw, _, _, _, _⟩ := hst
      have : st.1.frames.val.length ≤ decoderWeight st.1 := by unfold decoderWeight; omega
      simp only [LoopBound.steps]; rw [usize_size]; omega)
    (fun st hst => by obtain ⟨flow, hf, _, _⟩ := hstep st hst; exact ⟨flow, hf⟩)
    (fun st st' hst hc => by
      obtain ⟨flow, hf, hcont, _⟩ := hstep st hst
      rw [hf] at hc; cases hc; exact (hcont st' rfl).2)
    (fun st r hst hd => by
      obtain ⟨flow, hf, _, hdone⟩ := hstep st hst
      rw [hf] at hd; cases hd; exact hdone r rfl)
    hinit

/-- `request.binary.decode` always returns `.ok r` and, whenever `r = .Ok msg`,
    `msg` has root row `0`, every `Value.Message idx` is in bounds of `msg.rows`,
    and every `Value.Bytes b` has length at most `bytes.val.length` (and `4194304`). -/
theorem decode_spec (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) :
    ∃ r, request.binary.decode schema method bytes = .ok r ∧
      ∀ msg, r = .Ok msg →
        0 < msg.rows.val.length ∧
        rowsWeight msg.rows ≤ 2 + 5 * bytes.val.length ∧
        (∀ row ∈ msg.rows.val, ∀ f ∈ row.fields.val, ∀ v ∈ f.values.val,
          (∀ idx, v = .Message idx → idx.val < msg.rows.val.length) ∧
          (∀ b, v = .Bytes b → b.val.length ≤ bytes.val.length ∧ b.val.length ≤ 4194304)) := by
  unfold request.binary.decode
  by_cases hbig : bytes.val.length > 4194304
  · exact ⟨.Err .TooLarge, by simp [show Slice.len bytes > ⟨4194304, by decide⟩ from hbig],
      fun _ h => by cases h⟩
  · have hmax : bytes.val.length ≤ 4194304 := Nat.le_of_not_gt hbig
    obtain ⟨rid, hrid, hrid_lt⟩ := message_id_total schema method.input
    simp only [ite_eq_right (show ¬ Slice.len bytes > ⟨4194304, by decide⟩ from hbig),
      hrid, bind_ok, branch_eq]
    cases rid with
    | Err e =>
      exact ⟨.Err e, by simp only [bind_ok, from_residual_eq], fun _ h => by cases h⟩
    | Ok root =>
      have hroot_lt := hrid_lt root rfl
      let row0 : request.Row := { fields := alloc.vec.Vec.new request.Field, unknown := false }
      let frame0 : request.binary.Frame :=
        { message := some root, row := ⟨0, by decide⟩, «end» := Slice.len bytes, delimiter := ⟨0, by decide⟩ }
      let initFrames : alloc.vec.Vec request.binary.Frame := ⟨[frame0], by simp [usize_size]⟩
      have hpush_f : alloc.vec.Vec.push (alloc.vec.Vec.new request.binary.Frame) frame0 = .ok initFrames :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      simp only [request.binary.Row.empty, bind_ok, hpush_f]
      obtain ⟨res, hloop, hpost⟩ := decode_loop_spec schema method bytes root hmax hroot_lt
      refine ⟨res, hloop, fun msg hm => ?_⟩
      obtain ⟨hpos, hok, weight⟩ := hpost msg hm
      refine ⟨hpos, weight, fun row hr f hf v hv => ⟨fun idx hvi => ?_, fun b hvb => ?_⟩⟩
      · subst hvi; exact hok row hr f hf (.Message idx) hv
      · subst hvb
        have := hok row hr f hf (.Bytes b) hv
        exact ⟨this, Nat.le_trans this hmax⟩

/-- Totality: `request.binary.decode` never fails or exhausts its loop bound. -/
theorem decode_total (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) :
    ∃ r, request.binary.decode schema method bytes = .ok r := by
  obtain ⟨r, hr, _⟩ := decode_spec schema method bytes
  exact ⟨r, hr⟩

/-- Soundness bounds on any successfully decoded message. -/
theorem decode_ok_bounds (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (msg : request.Message)
    (h : request.binary.decode schema method bytes = .ok (.Ok msg)) :
    0 < msg.rows.val.length ∧
    rowsWeight msg.rows ≤ 2 + 5 * bytes.val.length ∧
    (∀ row ∈ msg.rows.val, ∀ f ∈ row.fields.val, ∀ v ∈ f.values.val,
      (∀ idx, v = .Message idx → idx.val < msg.rows.val.length) ∧
      (∀ b, v = .Bytes b → b.val.length ≤ bytes.val.length ∧ b.val.length ≤ 4194304)) := by
  obtain ⟨r, hr, hpost⟩ := decode_spec schema method bytes
  rw [hr] at h; cases h
  exact hpost msg rfl

end AuthzProof.RequestBinaryBound
