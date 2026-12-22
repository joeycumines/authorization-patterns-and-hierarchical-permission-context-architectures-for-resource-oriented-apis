module
public import AuthzProof.JsonRows
public import AuthzProof.RequestTree

/-! Exact writes to a decoded row. Fields keep the order of their first
    occurrence; later occurrences append values and accumulate presence. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple RequestTree

def NoFieldBefore (fields : List request.Field) (name : Str) (stop : Nat) : Prop :=
  ∀ (j : Nat) f, j < stop → fields[j]? = some f → f.name ≠ name

structure FieldContent (f : request.Field) (name : Str) (values : List request.Value)
    (populated : Bool) (oneof : Option Str) (count : Nat) : Prop where
  spelling : f.name = name
  contents : f.values.val = values
  presence : f.populated = populated
  group : f.oneof = oneof
  occurrences : f.occurrences.val = count

theorem FieldContent.unique {f g name values populated oneof count}
    (h : FieldContent f name values populated oneof count)
    (h' : FieldContent g name values populated oneof count) : f = g := by
  have nameEq := h.spelling.trans h'.spelling.symm
  have valuesEq := Slice.val_inj (h.contents.trans h'.contents.symm)
  have populatedEq := h.presence.trans h'.presence.symm
  have groupEq := h.group.trans h'.group.symm
  have countEq := UScalar.val_inj (h.occurrences.trans h'.occurrences.symm)
  cases f; cases g
  dsimp only at nameEq valuesEq populatedEq groupEq countEq
  cases nameEq; cases valuesEq; cases populatedEq; cases groupEq; cases countEq
  rfl

inductive WriteField (c : descriptor.schema.Column) (v : request.Value) (p : Bool)
    (fields : List request.Field) : List request.Field → Prop
  | create (fresh : NoFieldBefore fields c.name fields.length) {f}
      (content : FieldContent f c.name [v] p c.real_oneof 1) :
      WriteField c v p fields (fields ++ [f])
  | extend {i f g} (first : NoFieldBefore fields c.name i)
      (old : fields[i]? = some f) (key : f.name = c.name)
      (content : FieldContent g f.name (f.values.val ++ [v]) (f.populated || p) f.oneof
        (f.occurrences.val + 1)) :
      WriteField c v p fields (fields.set i g)

theorem WriteField.unique {c v p fields a b}
    (h : WriteField c v p fields a) (h' : WriteField c v p fields b) : a = b := by
  cases h with
  | create fresh content =>
    cases h' with
    | create _ content' => rw [content.unique content']
    | extend _ old key => exact (fresh _ _ (List.getElem?_eq_some_iff.mp old).1 old key).elim
  | @extend i f g first old key content =>
    cases h' with
    | create fresh _ => exact (fresh _ _ (List.getElem?_eq_some_iff.mp old).1 old key).elim
    | @extend j f' g' first' old' key' content' =>
      have indices : i = j := by
        apply Nat.le_antisymm
        · exact Nat.le_of_not_gt fun h => first _ _ h old' key'
        · exact Nat.le_of_not_gt fun h => first' _ _ h old key
      subst j
      have same : f = f' := Option.some.inj (old.symm.trans old')
      subst f'
      rw [content.unique content']

private theorem noField_next {fs name i f} (past : NoFieldBefore fs name i)
    (read : fs[i]? = some f) (different : f.name ≠ name) :
    NoFieldBefore fs name (i + 1) := by
  intro j g lt got
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lt) with before | rfl
  · exact past j g before got
  · have same : f = g := Option.some.inj (read.symm.trans got)
    exact same ▸ different

private theorem clone_group_eq (o : Option Str) :
    core.option.Option.clone alloc.string.CloneString o = .ok o := by
  cases o <;> rfl

def Writes (r : request.Row) (c : descriptor.schema.Column) (v : request.Value) (p : Bool)
    (out : request.Row) : Prop :=
  WriteField c v p r.fields.val out.fields.val ∧ out.unknown = r.unknown

theorem Writes.unique {r c v p a b} (h : Writes r c v p a) (h' : Writes r c v p b) : a = b := by
  have fieldsEq := Slice.val_inj (h.1.unique h'.1)
  have unknownEq := h.2.trans h'.2.symm
  cases a; cases b
  dsimp only at fieldsEq unknownEq
  cases fieldsEq; cases unknownEq
  rfl

set_option maxHeartbeats 4000000 in
theorem push_field_sound (r : request.Row) (c v p) :
    ⦃⌜True⌝⦄ request.json.push_field r c v p ⦃⇓? o => ⌜Writes r c v p o⌝⦄ := by
  have walk : ⦃⌜True⌝⦄ request.json.push_field_loop r c v p ⟨0, by decide⟩
      ⦃⇓? o => ⌜Writes r c v p ⟨o.1, o.2⟩⌝⦄ := by
    refine loop_partial (body := fun i => request.json.push_field_loop.body r c v p i)
      (fun i : Std.Usize => NoFieldBefore r.fields.val c.name i.val)
      (fun o : alloc.vec.Vec request.Field × Bool => Writes r c v p ⟨o.1, o.2⟩) ?_ _
      (fun _ _ lt => (Nat.not_lt_zero _ lt).elim)
    intro i inv
    unfold request.json.push_field_loop.body
    rw [clone_group_eq]
    returned
    all_goals try solve
      | (intro j f lt read
         apply inv j f (by grind) read)
      | (have past := noField_next inv (by assumption) (by grind)
         grind)
    · rename_i one _ _ _ two _ _ _ _ three
      have e2 := JsonRows.read_back one.1 (one.2 _) two.1
      have s2 := fun y => (two.2 y).trans (by rw [one.2, List.set_set])
      have e3 := JsonRows.read_back one.1 (s2 _) three.1
      have s3 := fun y => (three.2 y).trans (by rw [s2, List.set_set])
      refine ⟨?_, rfl⟩
      rw [s3]
      exact .extend inv one.1 (by grind) (by constructor <;> simp [*])
    · rename_i one _ _ _ two _ _ _
      have e2 := JsonRows.read_back one.1 (one.2 _) two.1
      have s2 := fun y => (two.2 y).trans (by rw [one.2, List.set_set])
      refine ⟨?_, rfl⟩
      rw [s2]
      exact .extend inv one.1 (by grind) (by constructor <;> simp [*])
    · rename_i fieldsEq
      refine ⟨?_, rfl⟩
      rw [fieldsEq]
      exact .create (fun j f lt read => inv j f (by grind) read) (by constructor <;> simp [*])
  unfold request.json.push_field
  returned [walk]

theorem push_field_iff (r : request.Row) (c v p) (o : request.Row)
    (small : RequestBinaryBound.rowWeight r < 2 ^ 40) :
    request.json.push_field r c v p = .ok o ↔ Writes r c v p o := by
  obtain ⟨out, run, _⟩ := total (JsonRows.push_field_spec r c v p) small
  have law := of_ok (push_field_sound r c v p) trivial run
  rw [run, Result.ok.injEq]
  exact ⟨fun same => same ▸ law, law.unique⟩

structure WritesSynthetic (r : request.Row) (name : Str) (values : List request.Value)
    (populated : Bool) (o : request.Row) : Prop where
  field : ∃ f, o.fields.val = r.fields.val ++ [f] ∧
    FieldContent f name values populated none values.length
  unknown : o.unknown = r.unknown

theorem WritesSynthetic.unique {r name values populated a b}
    (h : WritesSynthetic r name values populated a) (h' : WritesSynthetic r name values populated b) :
    a = b := by
  obtain ⟨⟨f, af, ha⟩, au⟩ := h
  obtain ⟨⟨g, bg, hb⟩, bu⟩ := h'
  have fieldsEq : a.fields = b.fields := Slice.val_inj (by rw [af, bg, ha.unique hb])
  have unknownEq := au.trans bu.symm
  cases a; cases b
  dsimp only at fieldsEq unknownEq
  cases fieldsEq; cases unknownEq
  rfl

theorem push_synthetic_text_sound (r : request.Row) (name vs p) :
    ⦃⌜True⌝⦄ request.json.push_synthetic_text_field r name vs p
    ⦃⇓? o => ⌜WritesSynthetic r name vs.val p o⌝⦄ := by
  unfold request.json.push_synthetic_text_field
  returned
  rename_i e
  exact ⟨⟨_, e, rfl, rfl, rfl, rfl, by simp⟩, rfl⟩

theorem push_synthetic_sound (r : request.Row) (name vs p) :
    ⦃⌜True⌝⦄ request.json.push_synthetic_field r name vs p
    ⦃⇓? o => ⌜WritesSynthetic r name vs.val p o⌝⦄ := by
  unfold request.json.push_synthetic_field
  returned
  rename_i e
  exact ⟨⟨_, e, rfl, rfl, rfl, rfl, by simp⟩, rfl⟩

end AuthzProof.ProtoJson
