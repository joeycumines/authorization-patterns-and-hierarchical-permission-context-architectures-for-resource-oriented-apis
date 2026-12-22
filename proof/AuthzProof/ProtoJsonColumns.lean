module
public import AuthzProof.ProtoJsonPresence

/-! The two ProtoJSON spellings select the same descriptor field. A spelling
shared by different fields is ambiguous even if the raw key occurs once. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple

def NamedColumn (fields : List descriptor.schema.Column) (name : Str) (i : Nat) : Prop :=
  ∃ c, fields[i]? = some c ∧ (c.name = name ∨ c.json_name = name)

def UniqueColumn (fields : List descriptor.schema.Column) (name : Str) (i : Nat) : Prop :=
  NamedColumn fields name i ∧ ∀ j, NamedColumn fields name j → j = i

inductive ResolvesColumn (fields : List descriptor.schema.Column) (name : Str) :
    core.result.Result Std.Usize wire.DecodeError → Prop
  | found {i} (only : UniqueColumn fields name i.val) : ResolvesColumn fields name (.Ok i)
  | refused (none : ¬ ∃ i, UniqueColumn fields name i) : ResolvesColumn fields name (.Err .Malformed)

theorem ResolvesColumn.unique {fields name a b}
    (h : ResolvesColumn fields name a) (h' : ResolvesColumn fields name b) : a = b := by
  cases h with
  | found only =>
    cases h' with
    | found other => exact congrArg core.result.Result.Ok (UScalar.val_inj (other.2 _ only.1))
    | refused none => exact (none ⟨_, only⟩).elim
  | refused none =>
    cases h' with
    | found only => exact (none ⟨_, only⟩).elim
    | refused _ => rfl

private def ColumnPrefix (fields : List descriptor.schema.Column) (name : Str)
    (stop : Nat) (found : Option Std.Usize) : Prop :=
  match found with
  | none => ∀ j, j < stop → ¬ NamedColumn fields name j
  | some i => i.val < stop ∧ NamedColumn fields name i.val ∧
      ∀ j, j < stop → NamedColumn fields name j → j = i.val

private theorem namedColumn_bound {fields name i} (h : NamedColumn fields name i) :
    i < fields.length := by
  obtain ⟨c, read, _⟩ := h
  exact (List.getElem?_eq_some_iff.mp read).1

private theorem prefix_miss {fields name i found} (prior : ColumnPrefix fields name i found)
    (miss : ¬ NamedColumn fields name i) : ColumnPrefix fields name (i + 1) found := by
  cases found with
  | none =>
    intro j lt named
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lt) with lt | rfl
    · exact prior j lt named
    · exact miss named
  | some prev =>
    refine ⟨by have := prior.1; omega, prior.2.1, ?_⟩
    intro j lt named
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lt) with lt | rfl
    · exact prior.2.2 j lt named
    · exact (miss named).elim

private theorem prefix_hit {fields name} {i : Std.Usize} (prior : ColumnPrefix fields name i.val none)
    (hit : NamedColumn fields name i.val) : ColumnPrefix fields name (i.val + 1) (some i) := by
  refine ⟨Nat.lt_succ_self _, hit, fun j lt named => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lt) with lt | same
  · exact (prior j lt named).elim
  · exact same

private theorem prefix_ambiguous {fields name} {i found : Std.Usize}
    (prior : ColumnPrefix fields name i.val (some found)) (hit : NamedColumn fields name i.val) :
    ResolvesColumn fields name (.Err .Malformed) := by
  refine .refused ?_
  rintro ⟨j, _, only⟩
  have old := only _ prior.2.1
  have new := only _ hit
  have earlier := prior.1
  omega

private theorem prefix_done {fields name i found} (prior : ColumnPrefix fields name i found)
    (done : fields.length ≤ i) :
    ResolvesColumn fields name (match found with | none => .Err .Malformed | some j => .Ok j) := by
  cases found with
  | none =>
    refine .refused ?_
    rintro ⟨j, named, _⟩
    exact prior j (Nat.lt_of_lt_of_le (namedColumn_bound named) done) named
  | some j =>
    exact .found ⟨prior.2.1, fun k named =>
      prior.2.2 k (Nat.lt_of_lt_of_le (namedColumn_bound named) done) named⟩

theorem resolve_column_spec (fields : Slice descriptor.schema.Column) (name : Str) :
    ⦃⌜True⌝⦄ request.json.resolve_column fields name
    ⦃⇓ r => ⌜ResolvesColumn fields.val name r⌝⦄ := by
  unfold request.json.resolve_column request.json.resolve_column_loop
  have size := fields.bound
  refine loop_total (body := fun (t : Option Std.Usize × Std.Usize) =>
      request.json.resolve_column_loop.body fields name t.1 t.2)
    (fun t => ColumnPrefix fields.val name t.2.val t.1)
    (fun t => fields.val.length - t.2.val) (ResolvesColumn fields.val name) ?_ _
    (fun _ lt => (Nat.not_lt_zero _ lt).elim) ?_
  · rintro ⟨found, i⟩ inv
    dsimp only at inv ⊢
    have named : ∀ c, fields.val[i.val]? = some c →
        (NamedColumn fields.val name i.val ↔ c.name = name ∨ c.json_name = name) := by
      intro c read
      simp [NamedColumn, read]
    unfold request.json.resolve_column_loop.body
    cases found with
    | none =>
      have done (h : fields.val.length ≤ i.val) := prefix_done inv h
      have hit := prefix_hit inv
      have miss := prefix_miss inv
      mvcgen <;> grind
    | some prev =>
      have done (h : fields.val.length ≤ i.val) := prefix_done inv h
      have hit := prefix_ambiguous inv
      have miss := prefix_miss inv
      mvcgen <;> grind
  · simp only [LoopBound.steps]
    omega

theorem resolve_column_iff (fields : Slice descriptor.schema.Column) (name : Str)
    (r : core.result.Result Std.Usize wire.DecodeError) :
    request.json.resolve_column fields name = .ok r ↔ ResolvesColumn fields.val name r := by
  obtain ⟨actual, run, spec⟩ := total (resolve_column_spec fields name) trivial
  rw [run, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec, spec.unique⟩

/-- Descriptor message lookup takes the first declaration with the requested
    full name. The law also describes the refusal when no name matches. -/
def NamedMessage (schema : descriptor.schema.Schema) (name : Str) (i : Nat) : Prop :=
  ∃ msg, schema.messages.val[i]? = some msg ∧ msg.name = name

inductive ResolvesMessage (schema : descriptor.schema.Schema) (name : Str) :
    core.result.Result Std.Usize wire.DecodeError → Prop
  | found {i} (hit : NamedMessage schema name i.val)
      (first : ∀ j, j < i.val → ¬ NamedMessage schema name j) :
      ResolvesMessage schema name (.Ok i)
  | refused (none : ∀ j, ¬ NamedMessage schema name j) :
      ResolvesMessage schema name (.Err .UnknownType)

theorem ResolvesMessage.unique {schema name a b}
    (h : ResolvesMessage schema name a) (h' : ResolvesMessage schema name b) : a = b := by
  cases h with
  | found hit first =>
    cases h' with
    | found hit' first' =>
      congr 1
      apply UScalar.val_inj
      have le := Nat.le_of_not_gt fun lt => first _ lt hit'
      have ge := Nat.le_of_not_gt fun lt => first' _ lt hit
      omega
    | refused none => exact (none _ hit).elim
  | refused none =>
    cases h' with
    | found hit _ => exact (none _ hit).elim
    | refused _ => rfl

theorem message_id_spec (schema : descriptor.schema.Schema) (name : Str) :
    ⦃⌜True⌝⦄ request.json.message_id schema name ⦃⇓ r => ⌜ResolvesMessage schema name r⌝⦄ := by
  unfold request.json.message_id request.json.message_id_loop
  have size := schema.messages.bound
  refine loop_total (body := fun i => request.json.message_id_loop.body schema name i)
    (fun i => ∀ j, j < i.val → ¬ NamedMessage schema name j)
    (fun i => schema.messages.val.length - i.val) (ResolvesMessage schema name) ?_ _
    (fun _ lt => (Nat.not_lt_zero _ lt).elim) ?_
  · intro i prior
    have named : ∀ m, schema.messages.val[i.val]? = some m →
        (NamedMessage schema name i.val ↔ m.name = name) := by
      intro m read
      simp [NamedMessage, read]
    have outside (stop : schema.messages.val.length ≤ i.val) :
        ResolvesMessage schema name (.Err .UnknownType) := by
      refine .refused fun j ⟨m, read, _⟩ => ?_
      exact prior j (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp read).1 stop) ⟨m, read, ‹m.name = name›⟩
    have hit (h : NamedMessage schema name i.val) :
        ResolvesMessage schema name (.Ok i) := .found h prior
    have miss (h : ¬ NamedMessage schema name i.val) (j) (lt : j < i.val + 1) :
        ¬ NamedMessage schema name j := by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lt) with before | rfl
      · exact prior j before
      · exact h
    unfold request.json.message_id_loop.body
    mvcgen <;> grind
  · simp only [LoopBound.steps]
    omega

theorem message_id_iff (schema : descriptor.schema.Schema) (name : Str)
    (r : core.result.Result Std.Usize wire.DecodeError) :
    request.json.message_id schema name = .ok r ↔ ResolvesMessage schema name r := by
  obtain ⟨actual, run, spec⟩ := total (message_id_spec schema name) trivial
  rw [run, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec, spec.unique⟩

def IsBatchList (method : descriptor.Method) (row : Std.Usize) (field : Str) : Prop :=
  row.val = 0 ∧ ∃ batch, method.batch = some batch ∧ batch.items = field

/-- Only the selected item field in the outer request uses the batch cap. -/
theorem item_limit_spec (method : descriptor.Method) (row : Std.Usize) (field : Str) :
    ⦃⌜True⌝⦄ request.Method.item_limit method row field
    ⦃⇓ cap => ⌜(IsBatchList method row field ∧ cap.val = 1000) ∨
      (¬ IsBatchList method row field ∧ cap.val = 10000)⌝⦄ := by
  unfold request.Method.item_limit
  mvcgen <;> (try simp only [Primitives.uscalar_eq_iff] at *) <;> grind [IsBatchList]

end AuthzProof.ProtoJson
