module
public import AuthzProof.Triple
public import AuthzProof.Prefix

/-! Every path into a decoded message is walked to a value.

    A decoded message is a tree held in a list of rows. Walking a path collects
    rows, and collects each at most once only because a row has one parent;
    without that a short path could name more rows than memory can hold. -/

@[expose] public section
-- The pinned Aeneas triples use Std.Do. The replacement vcgen expects Std.WP.
set_option linter.deprecated.syntax false
open Aeneas.Bounded authz Std.Do

namespace AuthzProof.RequestPaths
open Triple

/-- The message a value refers to, if it is one. -/
def child : request.Value → Option Std.Usize
  | .Message c => some c
  | _ => none

def children (f : request.Field) : List Std.Usize := f.values.val.filterMap child

/-- Every reference to a row from any field of any row. -/
def references (rows : List request.Row) : List Std.Usize :=
  rows.flatMap fun row => row.fields.val.flatMap children

/-- A decoded message has a root row, refers only to rows it has, refers to each
    from one place, and never to the root. So nothing under the root leads back. -/
structure Tree (m : request.Message) : Prop where
  root : 0 < m.rows.val.length
  inside : ∀ c ∈ references m.rows.val, c.val < m.rows.val.length
  single : (references m.rows.val).Nodup
  top : ∀ c ∈ references m.rows.val, c.val ≠ 0

/-- Distinct rows of the message. -/
structure Rows (m : request.Message) (xs : List Std.Usize) : Prop where
  inside : ∀ x ∈ xs, x.val < m.rows.val.length
  nodup : xs.Nodup

theorem Rows.length_le {m xs} (h : Rows m xs) : xs.length ≤ m.rows.val.length := by
  have hn : (xs.map (·.val)).Nodup :=
    List.pairwise_map.mpr (h.nodup.imp fun ne e => ne (UScalar.val_inj e))
  have hs : ∀ n ∈ xs.map (·.val), n ∈ List.range m.rows.val.length := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    exact List.mem_range.mpr (h.inside x hx)
  simpa using List.Nodup.length_le_of_subset hn hs

theorem Rows.sublist {m xs ys} (h : Rows m ys) (s : xs.Sublist ys) : Rows m xs :=
  ⟨fun x hx => h.inside x (s.subset hx), h.nodup.sublist s⟩

theorem Rows.nil (m) : Rows m [] := ⟨by simp, by simp⟩

theorem Rows.one {m} {x : Std.Usize} (h : x.val < m.rows.val.length) : Rows m [x] :=
  ⟨by simpa using h, by simp⟩

/-- The field a lookup by name finds: the first of that name with a value. -/
def named (row : request.Row) (n : List Std.U8) : Option request.Field :=
  row.fields.val.find? fun f => !f.values.val.isEmpty && decide (f.name.val = n)

/-- Where one segment leads from a row: to the row itself at the last segment,
    otherwise to the messages the field holds. -/
def visit (m : request.Message) (n : List Std.U8) (last : Bool) (r : Std.Usize) : List Std.Usize :=
  match m.rows.val[r.val]? with
  | none => []
  | some row => match named row n with
    | none => []
    | some f => if last then [r] else children f

section
variable {m : request.Message} {n : List Std.U8} {last : Bool} {r : Std.Usize} {row : request.Row}
  {f : request.Field} (hr : m.rows.val[r.val]? = some row)
include hr

theorem visit_absent (hf : named row n = none) : visit m n last r = [] := by
  simp [visit, hr, hf]

theorem visit_last (hf : named row n = some f) : visit m n true r = [r] := by
  simp [visit, hr, hf]

theorem visit_inner (hf : named row n = some f) : visit m n false r = children f := by
  simp [visit, hr, hf]
end

theorem children_mem {m : request.Message} {r : Nat} {row : request.Row} {f : request.Field} {c}
    (hr : m.rows.val[r]? = some row) (hf : f ∈ row.fields.val) (hc : c ∈ children f) :
    c ∈ references m.rows.val :=
  List.mem_flatMap.mpr ⟨row, List.mem_of_getElem? hr, List.mem_flatMap.mpr ⟨f, hf, hc⟩⟩

theorem Rows.step {m : request.Message} (tree : Tree m) {xs} (h : Rows m xs) (n last) :
    Rows m (xs.flatMap (visit m n last)) := by
  have unique : ∀ r r' c, c ∈ visit m n last r → c ∈ visit m n last r' → r = r' := by
    intro r r' c hc hc'
    unfold visit at hc hc'
    cases last with
    | true => grind
    | false =>
      split at hc
      · simp at hc
      rename_i row hr
      split at hc
      · simp at hc
      rename_i f hf
      split at hc'
      · simp at hc'
      rename_i row' hr'
      split at hc'
      · simp at hc'
      rename_i f' hf'
      have hm := List.mem_of_find?_eq_some hf
      have hm' := List.mem_of_find?_eq_some hf'
      simp only [Bool.false_eq_true, ite_false] at hc hc'
      apply UScalar.val_inj
      have hp := (List.pairwise_flatMap.mp tree.single).2
      rw [List.pairwise_iff_getElem] at hp
      obtain ⟨hl, er⟩ := List.getElem?_eq_some_iff.mp hr
      obtain ⟨hl', er'⟩ := List.getElem?_eq_some_iff.mp hr'
      have mr : c ∈ row.fields.val.flatMap children := List.mem_flatMap.mpr ⟨f, hm, hc⟩
      have mr' : c ∈ row'.fields.val.flatMap children := List.mem_flatMap.mpr ⟨f', hm', hc'⟩
      rcases Nat.lt_trichotomy r.val r'.val with lt | e | lt
      · exact absurd rfl (hp _ _ hl hl' lt c (er ▸ mr) c (er' ▸ mr'))
      · exact e
      · exact absurd rfl (hp _ _ hl' hl lt c (er' ▸ mr') c (er ▸ mr))
  have each : ∀ r, Rows m (visit m n last r) := by
    intro r
    unfold visit
    split
    · exact .nil m
    · rename_i row hr
      split
      · exact .nil m
      · rename_i f hf
        have hm := List.mem_of_find?_eq_some hf
        split
        · exact .one (List.getElem?_eq_some_iff.mp hr).1
        · refine ⟨fun c hc => tree.inside c (children_mem hr hm hc), ?_⟩
          exact (List.pairwise_flatMap.mp ((List.pairwise_flatMap.mp tree.single).1 row
            (List.mem_of_getElem? hr))).1 f hm
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨r, _, hx⟩ := List.mem_flatMap.mp hx
    exact (each r).inside x hx
  · refine List.pairwise_flatMap.mpr ⟨fun r _ => (each r).nodup, h.nodup.imp ?_⟩
    intro r r' ne c hc c' hc' e
    subst e
    exact ne (unique _ _ _ hc hc')

@[spec] theorem text_is_spec (a : name.Text) (b : Slice Std.U8) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 (decide (a.val = b.val))⦄ name.Text.is a b ⦃Q⦄ := by
  rw [textIs]; exact fun h => h

/-! ## One field of a row -/

@[spec] theorem field_spec (row : request.Row) (n : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.Row.field row n ⦃⇓ r => ⌜r = named row n.val⌝⦄ := by
  have walk := loop_total (body := fun it => request.Row.field_loop.body n it)
    (fun it => named row n.val =
      it.remaining.find? fun f => !f.values.val.isEmpty && decide (f.name.val = n.val))
    (fun it => it.remaining.length) (fun r => r = named row n.val)
    (by
      intro it inv
      unfold request.Row.field_loop.body
      mvcgen <;> grind)
    ⟨row.fields.val⟩ rfl (Nat.lt_succ_self _)
  exact walk

/-! ## Splitting a dotted path -/

@[spec] theorem split_dotted_spec (path : name.Text) :
    ⦃⌜path.val.length + 1 < UScalarTy.Usize.size⌝⦄ request.split_dotted path
    ⦃⇓ out => ⌜out.val.length ≤ path.val.length + 1⌝⦄ := by
  refine total_iff.mpr fun room => total (P := True) ?_ trivial
  have loop := loop_total
    (body := fun (s : core.slice.iter.Iter Std.U8 × alloc.vec.Vec name.Text × alloc.vec.Vec Std.U8) =>
      request.split_dotted_loop.body s.1 s.2.1 s.2.2)
    (fun s => s.2.1.val.length + s.2.2.val.length + s.1.remaining.length ≤ path.val.length)
    (fun s => s.1.remaining.length)
    (fun r => r.1.val.length + r.2.val.length ≤ path.val.length)
    (by
      rintro ⟨it, parts, cur⟩ inv
      dsimp only at inv ⊢
      unfold request.split_dotted_loop.body
      mvcgen <;> grind)
    (⟨path.val⟩, alloc.vec.Vec.new _, alloc.vec.Vec.new _) (by simp) (Nat.lt_succ_self _)
  unfold request.split_dotted request.split_dotted_loop
  mvcgen [loop] <;> grind

@[spec] theorem parse_segment_spec (part : name.Text) :
    ⦃⌜True⌝⦄ request.parse_segment part
    ⦃⇓ s => ⌜s.name.val.length ≤ part.val.length⌝⦄ := by
  unfold request.parse_segment
  mvcgen <;> grind

@[spec] theorem split_segments_spec (path : name.Text) :
    ⦃⌜path.val.length + 1 < UScalarTy.Usize.size⌝⦄ request.split_segments path
    ⦃⇓ out => ⌜out.val.length ≤ path.val.length + 1⌝⦄ := by
  refine total_iff.mpr fun room => total (P := True) ?_ trivial
  have loop (raw : alloc.vec.Vec name.Text) := loop_total
    (body := fun (s : core.slice.iter.Iter name.Text × alloc.vec.Vec request.Segment) =>
      request.split_segments_loop.body s.1 s.2)
    (fun s => s.2.val.length + s.1.remaining.length = raw.val.length)
    (fun s => s.1.remaining.length)
    (fun r => r.val.length = raw.val.length)
    (by
      rintro ⟨it, out⟩ inv
      have := raw.bound
      dsimp only at inv ⊢
      unfold request.split_segments_loop.body
      mvcgen <;> grind)
    (⟨raw.val⟩, alloc.vec.Vec.new _) (by simp) (Nat.lt_succ_self _)
  unfold request.split_segments request.split_segments_loop
  mvcgen [loop] <;> grind

/-! ## Walking the rows -/

@[spec] theorem push_children_spec (field : request.Field) (next : alloc.vec.Vec Std.Usize) :
    ⦃⌜next.val.length + (children field).length < UScalarTy.Usize.size⌝⦄
    request.push_message_children field next
    ⦃⇓ out => ⌜out.val = next.val ++ children field⌝⦄ := by
  refine total_iff.mpr fun room => total (P := True) ?_ trivial
  have len := field.values.bound
  have walk := loop_total
    (body := fun (s : alloc.vec.Vec Std.Usize × Std.Usize) =>
      request.push_message_children_loop.body field s.1 s.2)
    (fun s => s.2.val ≤ field.values.val.length ∧
      s.1.val ++ (field.values.val.drop s.2.val).filterMap child = next.val ++ children field)
    (fun s => field.values.val.length - s.2.val)
    (fun out => out.val = next.val ++ children field)
    (by
      rintro ⟨acc, k⟩ ⟨hk, inv⟩
      dsimp only at hk inv ⊢
      have cut : ∀ v, field.values.val[k.val]? = some v →
          field.values.val.drop k.val = v :: field.values.val.drop (k.val + 1) := by
        intro v h
        obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp h
        exact List.drop_eq_getElem_cons hl
      have total := congrArg List.length inv
      unfold request.push_message_children_loop.body
      mvcgen <;> grind [child])
    (next, ⟨0, by decide⟩) (by simp [children])
    (by simp only [LoopBound.steps]; grind)
  exact walk

@[spec] theorem step_rows_spec (m : request.Message) (current : Slice Std.Usize)
    (n : Slice Std.U8) (last : Bool) :
    ⦃⌜Tree m ∧ Rows m current.val ∧ m.rows.val.length + 1 < UScalarTy.Usize.size⌝⦄
    request.step_rows_inclusive m current n last
    ⦃⇓ out => ⌜out.val = current.val.flatMap (visit m n.val last) ∧ Rows m out.val⌝⦄ := by
  refine total_iff.mpr fun ⟨tree, rows, small⟩ => total (P := True) ?_ trivial
  have len := current.bound
  have walk := loop_total
    (body := fun (s : alloc.vec.Vec Std.Usize × Std.Usize) =>
      request.step_rows_inclusive_loop.body m current n last s.1 s.2)
    (fun s => s.2.val ≤ current.val.length ∧
      s.1.val = (current.val.take s.2.val).flatMap (visit m n.val last))
    (fun s => current.val.length - s.2.val)
    (fun out => out.val = current.val.flatMap (visit m n.val last))
    (by
      rintro ⟨next, j⟩ ⟨hj, inv⟩
      dsimp only at hj inv ⊢
      have grown : ∀ r, current.val[j.val]? = some r →
          (current.val.take (j.val + 1)).flatMap (visit m n.val last) =
            next.val ++ visit m n.val last r := by
        intro r h
        rw [List.take_add_one, h, List.flatMap_append, inv]; simp
      have room := ((rows.sublist (List.take_sublist (j.val + 1) _)).step tree n.val last).length_le
      have known : ∀ r, current.val[j.val]? = some r → r.val < m.rows.val.length :=
        fun r h => rows.inside r (List.mem_of_getElem? h)
      have whole : ¬ j.val < current.val.length → current.val.take j.val = current.val :=
        fun h => List.take_of_length_le (by omega)
      unfold request.step_rows_inclusive_loop.body
      mvcgen <;> grind [visit_absent, visit_last, visit_inner, Option.isSome_iff_exists, Option.not_isSome_iff_eq_none])
    (alloc.vec.Vec.new _, ⟨0, by decide⟩) (by simp)
    (by simp only [LoopBound.steps]; grind)
  obtain ⟨out, run, eq⟩ := total walk trivial
  exact total_iff.mpr fun _ => ⟨out, run, eq, eq ▸ rows.step tree n.val last⟩

@[spec] theorem path_rows_spec (m : request.Message) (start : Std.Usize)
    (segments : Slice request.Segment) :
    ⦃⌜Tree m ∧ start.val < m.rows.val.length ∧ m.rows.val.length + 1 < UScalarTy.Usize.size⌝⦄
    request.path_rows_inclusive m start segments
    ⦃⇓ out => ⌜Rows m out.val⌝⦄ := by
  refine total_iff.mpr fun ⟨tree, inside, small⟩ => total (P := True) ?_ trivial
  have len := segments.bound
  have walk (first : alloc.vec.Vec Std.Usize) (h : Rows m first.val) := loop_total
    (body := fun (s : alloc.vec.Vec Std.Usize × Std.Usize) =>
      request.path_rows_inclusive_loop.body m segments s.1 s.2)
    (fun s => s.2.val ≤ segments.val.length ∧ Rows m s.1.val)
    (fun s => segments.val.length - s.2.val)
    (fun out => Rows m out.val)
    (by
      rintro ⟨cur, i⟩ ⟨hi, rows⟩
      dsimp only at hi rows ⊢
      unfold request.path_rows_inclusive_loop.body
      mvcgen <;> grind)
    (first, ⟨0, by decide⟩) ⟨by simp, h⟩
    (by simp only [LoopBound.steps]; grind)
  unfold request.path_rows_inclusive request.path_rows_inclusive_loop
  mvcgen [walk] <;> grind [Rows.one]

end AuthzProof.RequestPaths
