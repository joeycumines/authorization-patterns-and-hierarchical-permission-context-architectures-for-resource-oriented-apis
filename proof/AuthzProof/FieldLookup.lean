module
public import AuthzProof.Gives
public import AuthzProof.Prefix
public import AuthzProof.StandardOutput

/-! Field lookup by name, and the bool-field test that `read_batch` uses to decide whether a
    request declares `return_partial_success`.

Contract: index.html §4.2 (the `partial_success` rule) and its reference model at lines 4314 to
4315: `REQUEST_SELECTED` requires a bool `return_partial_success` field. The protobuf type code for
a bool is 8 (`TYPE_BOOL`); a repeated field is never a bool selector.

`Message::named` returns the first field whose name is the query, which is the field a protobuf
message with unique field names has. The law below states exactly that first-match result, so
it is exact even if a malformed message repeated a name. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.FieldLookup
open Gives

/-- The first field of `m` named `n`: the result of `Message::named`. -/
def Named (m : descriptor.schema.Message) (n : List Std.U8) : Option descriptor.schema.Column :=
  m.fields.val.find? fun c => decide (c.name.val = n)

/-- `m` declares a non-repeated bool field named `n`: the test of `declares_bool_field`. -/
def BoolField (m : descriptor.schema.Message) (n : name.Text) : Prop :=
  ∃ c, Named m n.val = some c ∧ c.kind.val = 8 ∧ c.repeated = false

/-! ## `Message::named` -/

private theorem named_hit {s : Slice Std.U8} {c : descriptor.schema.Column}
    {cs : List descriptor.schema.Column} (hit : c.name.val = s.val) :
    descriptor.schema.Message.named_loop.body s ⟨c :: cs⟩ = .ok (.done (some c)) := by
  unfold descriptor.schema.Message.named_loop.body
  simp [IteratorSliceIter.next_cons, AuthzProof.textIs, hit]

private theorem named_miss {s : Slice Std.U8} {c : descriptor.schema.Column}
    {cs : List descriptor.schema.Column} (miss : c.name.val ≠ s.val) :
    descriptor.schema.Message.named_loop.body s ⟨c :: cs⟩ = .ok (.cont ⟨cs⟩) := by
  unfold descriptor.schema.Message.named_loop.body
  simp [IteratorSliceIter.next_cons, AuthzProof.textIs, miss]

private theorem named_run (s : Slice Std.U8) : ∀ (xs : List descriptor.schema.Column),
    ∃ n, n ≤ xs.length + 1 ∧
      Runs (fun it => descriptor.schema.Message.named_loop.body s it) ⟨xs⟩ n
        (.ok (xs.find? fun c => decide (c.name.val = s.val)))
  | [] =>
      ⟨1, by simp, Runs.done (by simp [descriptor.schema.Message.named_loop.body,
        IteratorSliceIter.next_nil])⟩
  | c :: cs => by
      by_cases hit : c.name.val = s.val
      · refine ⟨1, by simp, ?_⟩
        simp only [List.find?_cons, hit, decide_true]
        exact Runs.done (named_hit hit)
      · obtain ⟨n, bound, run⟩ := named_run s cs
        refine ⟨n + 1, by simpa using Nat.succ_le_succ bound, ?_⟩
        simp only [List.find?_cons, hit, decide_false]
        exact Runs.cont (named_miss hit) run

theorem named_ok (m : descriptor.schema.Message) (s : Slice Std.U8) :
    descriptor.schema.Message.named m s = .ok (Named m s.val) := by
  obtain ⟨n, bound, run⟩ := named_run s m.fields.val
  unfold descriptor.schema.Message.named
  have iter : core.slice.Slice.iter (alloc.vec.Vec.deref m.fields) = .ok ⟨m.fields.val⟩ := rfl
  simp only [iter, bind_ok]
  unfold descriptor.schema.Message.named_loop
  exact run.iterate_eq bound

/-! ## `declares_bool_field` -/

theorem declares_bool_field_gives (m : descriptor.schema.Message) (n : name.Text) :
    Gives Eq (descriptor.register.declares_bool_field m n) (fun b => b = true ↔ BoolField m n) := by
  apply AuthzProof.SchemaRules.gives_bool
  unfold descriptor.register.declares_bool_field
  simp only [name.Text.as_bytes, alloc.vec.Vec.deref, bind_ok, named_ok]
  cases hN : Named m n.val with
  | none =>
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, BoolField, hN]
      rintro ⟨c, h, -⟩
      cases h
  | some c =>
      by_cases kd : c.kind.val = 8
      · have kd' : c.kind = (⟨8, by decide⟩ : Std.U8) := UScalar.val_inj kd
        refine ⟨!c.repeated, ?_, ?_⟩
        · simp [kd']
        · cases hr : c.repeated
          · simp [BoolField, hN, kd, hr]
          · simp [BoolField, hN, kd, hr]
      · have ne : c.kind ≠ (⟨8, by decide⟩ : Std.U8) := fun h => kd (by rw [h])
        refine ⟨false, by simp [ne], ?_⟩
        simp only [Bool.false_eq_true, false_iff, BoolField, hN]
        rintro ⟨c', h, kd2, -⟩
        cases h
        exact kd kd2

/-! ## `repeated_message_name`

The first repeated message field: the container of a batch's items (index.html §4.2, batch
items are indexed from one repeated field, such as `records`). -/

/-- A column is a repeated message field (kind 11, TYPE_MESSAGE). -/
def IsRepMsg (c : descriptor.schema.Column) : Bool := c.repeated && decide (c.kind.val = 11)

private theorem rep_hit {c : descriptor.schema.Column} {cs : List descriptor.schema.Column}
    (hit : IsRepMsg c = true) :
    descriptor.register.repeated_message_name_loop.body ⟨c :: cs⟩ = .ok (.done (some c.name)) := by
  have both : c.repeated = true ∧ c.kind.val = 11 := by simpa [IsRepMsg] using hit
  obtain ⟨rep, kd⟩ := both
  have kd' : c.kind = (⟨11, by decide⟩ : Std.U8) := UScalar.val_inj kd
  unfold descriptor.register.repeated_message_name_loop.body
  simp [IteratorSliceIter.next_cons, rep, kd', textClone]

private theorem rep_miss {c : descriptor.schema.Column} {cs : List descriptor.schema.Column}
    (miss : IsRepMsg c = false) :
    descriptor.register.repeated_message_name_loop.body ⟨c :: cs⟩ = .ok (.cont ⟨cs⟩) := by
  unfold descriptor.register.repeated_message_name_loop.body
  simp only [IteratorSliceIter.next_cons, bind_ok]
  by_cases rep : c.repeated = true
  · have ne : c.kind ≠ (⟨11, by decide⟩ : Std.U8) := fun h => by
      have : IsRepMsg c = true := by simp [IsRepMsg, rep, h]
      rw [miss] at this
      cases this
    simp [rep, ne]
  · simp [rep]

private theorem rep_run : ∀ (xs : List descriptor.schema.Column),
    ∃ n, n ≤ xs.length + 1 ∧
      Runs (fun it => descriptor.register.repeated_message_name_loop.body it) ⟨xs⟩ n
        (.ok ((xs.find? IsRepMsg).map fun c => c.name))
  | [] =>
      ⟨1, by simp, Runs.done (by simp [descriptor.register.repeated_message_name_loop.body,
        IteratorSliceIter.next_nil])⟩
  | c :: cs => by
      by_cases hit : IsRepMsg c = true
      · refine ⟨1, by simp, ?_⟩
        simp only [List.find?_cons, hit, Option.map_some]
        exact Runs.done (rep_hit hit)
      · have miss' : IsRepMsg c = false := by simpa using hit
        obtain ⟨n, bound, run⟩ := rep_run cs
        refine ⟨n + 1, by simpa using Nat.succ_le_succ bound, ?_⟩
        simp only [List.find?_cons, miss']
        exact Runs.cont (rep_miss miss') run

/-- `Message::repeated_message_name` returns the name of the first repeated message field. -/
theorem repeated_message_name_ok (m : descriptor.schema.Message) :
    descriptor.register.repeated_message_name m = .ok ((m.fields.val.find? IsRepMsg).map fun c => c.name) := by
  obtain ⟨n, bound, run⟩ := rep_run m.fields.val
  unfold descriptor.register.repeated_message_name
  have iter : core.slice.Slice.iter (alloc.vec.Vec.deref m.fields) = .ok ⟨m.fields.val⟩ := rfl
  simp only [iter, bind_ok]
  unfold descriptor.register.repeated_message_name_loop
  exact run.iterate_eq bound

#print axioms repeated_message_name_ok
#print axioms declares_bool_field_gives
#print axioms named_ok

end AuthzProof.FieldLookup
