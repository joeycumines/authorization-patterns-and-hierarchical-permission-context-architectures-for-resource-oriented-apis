module
public import AuthzProof.BinderId
public import AuthzProof.BinderPaths
public import AuthzProof.Binary
public import AuthzProof.RequestBinaryTree
public import AuthzProof.RequestBinaryBound

/-! Read a single UTF-8 value at a request path. Ambiguous, missing, or
    non-text values supply no string to the binding. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Binder
open Gives RequestPaths

def TextValue (f : Option request.Field) (t : Str) : Prop :=
  match f with
  | some field =>
    match field.values.val with
    | [.Bytes bs] => Pick (Utf8Valid bs.val) (fun s => s.bytes = bs) (· = Str.ofBytes []) t
    | _ => t = Str.ofBytes []
  | none => t = Str.ofBytes []

def PathLabels (path : Str) (segments : List Str) : Prop :=
  segments.map (·.bytes.val) = (path.bytes.val.splitOn RequestSegments.dot).map RequestSegments.label

def PathText (m : request.Message) (start : Std.Usize) (path t : Str) : Prop :=
  ∃ segments rows, PathLabels path segments ∧ Walk m segments [start] rows ∧
    match segments.getLast?, rows with
    | some last, [i] => TextValue (m.rows.val[i.val]?.bind (fun row => named row last.bytes.val)) t
    | _, _ => t = Str.ofBytes []

def RootText : TextRead := fun m path t => PathText m ⟨0, by decide⟩ path t

/-- What's needed of either wire decoder before walking paths. -/
structure Readable (m : request.Message) : Prop where
  tree : Tree m
  room : m.rows.val.length + 1 < UScalarTy.Usize.size
  valueBytes : ∀ row ∈ m.rows.val, ∀ f ∈ row.fields.val, ∀ b,
    request.Value.Bytes b ∈ f.values.val → b.val.length ≤ 16777216

theorem readable_binary {s : descriptor.schema.Schema} [NameTables.Indexed s] {d : descriptor.Method} {bytes : Slice Std.U8}
    {m : request.Message} (accepted : request.binary.decode s d bytes = .ok (.Ok m)) : Readable m := by
  obtain ⟨_, weight, values⟩ := RequestBinaryBound.decode_ok_bounds s d bytes m accepted
  have short : bytes.val.length ≤ 4194304 := by
    apply Nat.le_of_not_gt
    intro tooLarge
    rw [Binary.decode_oversized s d bytes tooLarge] at accepted
    cases accepted
  have rows : m.rows.val.length ≤ RequestBinaryBound.rowsWeight m.rows := by
    unfold RequestBinaryBound.rowsWeight
    induction m.rows.val with
    | nil => simp
    | cons row rest ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have head : 1 ≤ RequestBinaryBound.rowWeight row := Nat.le_add_right ..
      omega
  refine ⟨RequestBinaryTree.decode_tree accepted, ?_, ?_⟩
  · have word : UScalarTy.Usize.size = 18446744073709551616 := rfl
    omega
  · intro row hr f hf b hb
    exact Nat.le_trans ((values row hr f hf _ hb).2 b rfl).2 (by decide)

theorem text_value_input {m} (sound : Readable m) {r : Std.Usize} {path t : Str}
    (text : TextValue (m.rows.val[r.val]?.bind (fun row => named row path.bytes.val)) t) :
    Utf8Valid t.bytes.val ∧ t.bytes.val.length ≤ 16777216 := by
  have empty (h : t = Str.ofBytes []) : Utf8Valid t.bytes.val ∧ t.bytes.val.length ≤ 16777216 :=
    h ▸ ⟨.nil, by decide⟩
  cases here : m.rows.val[r.val]? with
  | none => exact empty (by simpa [here, TextValue] using text)
  | some row =>
    cases slot : named row path.bytes.val with
    | none => exact empty (by simpa [here, slot, TextValue] using text)
    | some f =>
      simp only [here, Option.bind_some, slot, TextValue] at text
      split at text
      · rename_i bs only
        rcases text with ⟨valid, eq⟩ | ⟨_, eq⟩
        · rw [eq]
          exact ⟨valid, sound.valueBytes row (List.mem_of_getElem? here) f
            (List.mem_of_find?_eq_some slot) bs (by simp [only])⟩
        · exact empty eq
      · exact empty text

theorem path_text_input {m} (sound : Readable m) {r : Std.Usize} {path t : Str}
    (text : PathText m r path t) :
    Utf8Valid t.bytes.val ∧ t.bytes.val.length ≤ 16777216 := by
  obtain ⟨segments, rows, _, _, value⟩ := text
  split at value
  · exact text_value_input sound value
  · rw [value]
    exact ⟨.nil, by decide⟩

private theorem same_bytes {t u : Str} (h : t.bytes = u.bytes) : t = u := by
  cases t
  cases u
  cases h
  rfl

theorem textValue_unique {f t u} (h : TextValue f t) (j : TextValue f u) : t = u := by
  cases f with
  | none => exact h.trans j.symm
  | some field =>
    rcases e : field.values.val with _ | ⟨v, _ | ⟨w, rest⟩⟩
    · simp only [TextValue, e] at h j
      exact h.trans j.symm
    · cases v with
      | Bytes bs =>
        simp only [TextValue, e] at h j
        by_cases good : Utf8Valid bs.val
        · rw [pick_true good] at h j
          exact same_bytes (h.trans j.symm)
        · rw [pick_false good] at h j
          exact h.trans j.symm
      | Word _ | Message _ =>
        simp only [TextValue, e] at h j
        exact h.trans j.symm
    · simp only [TextValue, e] at h j
      exact h.trans j.symm

private def readResult (r : core.result.Result Str wire.DecodeError) : Str :=
  match r with
  | .Ok s => s
  | .Err _ => Str.ofBytes []

private theorem read_value (row : request.Row) (path : Str) :
    ∃ r, request.Row.string row path = .ok r ∧ TextValue (named row path.bytes.val) (readResult r) := by
  obtain ⟨_, seen, rfl⟩ := Triple.total (field_spec row path.bytes) trivial
  unfold request.Row.string
  rw [show alloc.string.String.as_bytes path = .ok path.bytes from rfl, bind_ok, seen, bind_ok]
  cases entry : named row path.bytes.val with
  | none => exact ⟨_, rfl, rfl⟩
  | some f =>
    by_cases one : f.values.val.length = 1
    · have eq : f.values.len = (⟨1, by decide⟩ : Std.Usize) :=
        UScalar.val_inj (f.values.len_val.trans one)
      obtain ⟨v, only⟩ : ∃ v, f.values.val = [v] := by
        rcases h : f.values.val with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> simp_all
      have at0 : f.values.val[(⟨0, by decide⟩ : Std.Usize).val]? = some v := by rw [only]; rfl
      simp only [eq, bne_self_eq_false, Bool.false_eq_true, ite_false, SchemaRules.index_known at0, bind_ok]
      cases v with
      | Message _ | Word _ => exact ⟨_, rfl, by simp [TextValue, only, readResult]⟩
      | Bytes bs =>
        simp only [alloc.vec.Vec.deref_eq, StringBytes.copy, bind_ok]
        rcases StringBytes.parse_total bs with ⟨valid, parse⟩ | ⟨bad, error, parse⟩
        · rw [parse, bind_ok]
          exact ⟨_, rfl, by simp [TextValue, only, readResult, pick_true valid]⟩
        · rw [parse, bind_ok]
          exact ⟨_, rfl, by simp [TextValue, only, readResult, pick_false bad]⟩
    · have ne : f.values.len ≠ (⟨1, by decide⟩ : Std.Usize) :=
        fun h => one (f.values.len_val.symm.trans (congrArg UScalar.val h))
      refine ⟨.Err .Malformed, ?_, ?_⟩
      · simp [bne_iff_ne.mpr ne]
      · rcases e : f.values.val with _ | ⟨v, _ | ⟨w, rest⟩⟩
        · simp [TextValue, e, readResult]
        · exact (one (by simp [e])).elim
        · simp [TextValue, e, readResult]

theorem labels_unique {path : Str} {as bs : List Str}
    (h : PathLabels path as) (j : PathLabels path bs) : as = bs := by
  apply List.map_inj_right (f := fun (s : Str) => s.bytes.val) ?_ |>.mp (h.trans j.symm)
  intro a b eq
  exact same_bytes (Slice.val_inj eq)

theorem text_unique {m : request.Message} {start : Std.Usize} {path t u : Str}
    (h : PathText m start path t) (j : PathText m start path u) : t = u := by
  obtain ⟨ps, xs, p, x, h⟩ := h
  obtain ⟨qs, ys, q, y, j⟩ := j
  cases labels_unique p q
  cases x.unique y
  split at h <;> split at j <;> simp_all <;> first | exact textValue_unique h j | exact h.trans j.symm

theorem read_text (m : request.Message) (start : Std.Usize) (path : Str)
    (tree : Tree m) (inside : start.val < m.rows.val.length)
    (rowsRoom : m.rows.val.length + 1 < UScalarTy.Usize.size)
    (valid : Utf8Valid path.bytes.val) (room : path.bytes.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (request.row_string_or_empty m start path) (PathText m start path) := by
  obtain ⟨segments, split, labels, _, _⟩ := RequestSegments.split path valid room
  have pathLabels : PathLabels path segments.val := labels
  have nonempty : segments.val ≠ [] := by
    intro eq
    rw [eq] at labels
    exact List.splitOn_ne_nil _ _ (List.map_eq_nil_iff.mp labels.symm)
  have hasLast : segments.val.getLast?.isSome := by
    cases eq : segments.val with
    | nil => exact (nonempty eq).elim
    | cons head tail => simp
  obtain ⟨last, final⟩ := Option.isSome_iff_exists.mp hasLast
  have segLen : 0 < segments.val.length := List.length_pos_iff.mpr nonempty
  obtain ⟨rows, reaches, walk, within⟩ := Triple.total (walk_exact m start segments tree inside rowsRoom) trivial
  have go : alloc.vec.Vec.is_empty segments = .ok false := by
    rw [Enforcement.empty, decide_eq_false_iff_not.mpr nonempty]
  apply of_total _ (fun _ _ => text_unique)
  unfold request.row_string_or_empty request.row_string
  simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, split, go, Bool.false_eq_true,
    ite_false, alloc.vec.Vec.deref_eq, reaches]
  cases len : rows.val with
  | nil =>
    have empty := Enforcement.empty rows
    simp only [len] at empty
    have ne : rows.len ≠ (⟨1, by decide⟩ : Std.Usize) := by
      intro eq; have := rows.len_val; rw [eq, len] at this; cases this
    refine ⟨Str.ofBytes [], ?_, segments.val, rows.val, pathLabels, walk, by simp [len]⟩
    simp [bne_iff_ne.mpr ne, empty, alloc.string.String.new] <;> rfl
  | cons i tail =>
    cases tail with
    | nil =>
      have same : rows.len = (⟨1, by decide⟩ : Std.Usize) :=
        UScalar.val_inj (by rw [rows.len_val, len]; rfl)
      have index₀ : rows.val[(⟨0, by decide⟩ : Std.Usize).val]? = some i := by rw [len]; rfl
      have has := within.inside i (by simp [len])
      let row := m.rows.val[i.val]
      have indexRow : m.rows.val[i.val]? = some row := List.getElem?_eq_getElem has
      let endIndex : Std.Usize := ⟨segments.val.length - 1, by have := segments.bound; omega⟩
      have sub : (segments.len - (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok endIndex :=
        UScalar.sub_eq_ok_iff.mpr (by rw [segments.len_val]; dsimp [endIndex]; omega)
      have atEnd : segments.val[endIndex.val]? = some last := by
        change segments.val[segments.val.length - 1]? = some last
        rwa [← List.getLast?_eq_getElem?]
      obtain ⟨v, ran, meaning⟩ := read_value row last
      refine ⟨readResult v, ?_, segments.val, rows.val, pathLabels, walk, ?_⟩
      · simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false,
          SchemaRules.index_known index₀, SchemaRules.index_known indexRow, bind_ok, sub,
          SchemaRules.index_known atEnd, ran]
        cases v <;> rfl
      · simpa [final, len, indexRow] using meaning
    | cons j rest =>
      have ne : rows.len ≠ (⟨1, by decide⟩ : Std.Usize) := by
        intro eq; have := rows.len_val; rw [eq, len] at this; simp at this
      have empty := Enforcement.empty rows
      simp only [len, List.cons_ne_nil, decide_false] at empty
      refine ⟨Str.ofBytes [], ?_, segments.val, rows.val, pathLabels, walk, by simp [len]⟩
      simp [bne_iff_ne.mpr ne, empty, alloc.string.String.new] <;> rfl

theorem chosen_text {c : descriptor.Catalog} (live : Resident c) {m : request.Message} (sound : Readable m)
    {r : descriptor.Resource} (mem : r ∈ c.resources.val) {path : Str} (field : IdField.NameOf r.noun path) :
    Gives Eq (request.row_string_or_empty m ⟨0, by decide⟩ path) (RootText m path) := by
  have ⟨valid, length⟩ : Utf8Valid path.bytes.val ∧ path.bytes.val.length ≤ 2 * r.noun.bytes.val.length + 3 := by
    obtain ⟨_, ⟨pre, spelled, rfl⟩, ok | bad⟩ := field
    · obtain ⟨valid, bytes⟩ := ok
      have len := IdField.spelled_length spelled
      rw [bytes]
      refine ⟨valid, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · obtain ⟨_, bytes⟩ := bad
      rw [bytes]
      exact ⟨.nil, Nat.zero_le _⟩
  have room : path.bytes.val.length + 1 < UScalarTy.Usize.size :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans length (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (noun_live live mem)) 3)) 1) (by decide)
  exact read_text m _ path sound.tree sound.tree.root sound.room valid room

#print axioms read_text
#print axioms readable_binary
#print axioms chosen_text

end AuthzProof.Binder
