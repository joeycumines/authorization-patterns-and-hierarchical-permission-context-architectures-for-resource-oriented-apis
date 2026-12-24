module
public import AuthzProof.ProtoJsonObjectSteps
public import AuthzProof.ProtoJsonLookups
public import AuthzProof.ProtoJsonQueueEffects

/-! Map entries are read in wire order. The key text is read by the key
    column's type into a new row, the value joins that row, and the row is
    linked to the field last. The first refusal ends the map. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple RequestTree

/-- What an integer field of the given width and sign reads from decimal text. -/
abbrev IntegerReading :=
  List Std.U8 → Std.U8 → Bool → core.result.Result Std.U64 wire.DecodeError → Prop

def IntegerDeterministic (integer : IntegerReading) : Prop :=
  ∀ raw width unsigned a b, integer raw width unsigned a → integer raw width unsigned b → a = b

def TrueText : Str := Str.ofBytes [116, 114, 117, 101]
def FalseText : Str := Str.ofBytes [102, 97, 108, 115, 101]

/-- The protobuf kinds carried by a 64-bit word: every integer but an enum. -/
def IntegerKind (k : Nat) : Prop := (3 ≤ k ∧ k ≤ 7) ∨ k = 13 ∨ (15 ≤ k ∧ k ≤ 18)

def integerWidth (k : Nat) : Std.U8 :=
  if k = 5 ∨ k = 7 ∨ k = 13 ∨ k = 15 ∨ k = 17 then ⟨32, by decide⟩ else ⟨64, by decide⟩

def integerUnsigned (k : Nat) : Bool := decide (k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 13)

inductive MapKey (integer : IntegerReading) (c : descriptor.schema.Column) (text : Str) :
    core.result.Result request.Value wire.DecodeError → Prop
  | yes {w : Std.U64} (kind : c.kind.val = 8) (spelled : text = TrueText) (one : w.val = 1) :
      MapKey integer c text (.Ok (.Word w))
  | no {w : Std.U64} (kind : c.kind.val = 8) (spelled : text = FalseText) (zero : w.val = 0) :
      MapKey integer c text (.Ok (.Word w))
  | notBoolean (kind : c.kind.val = 8) (neither : text ≠ TrueText ∧ text ≠ FalseText) :
      MapKey integer c text (.Err .Malformed)
  | text {bytes : alloc.vec.Vec Std.U8} (kind : c.kind.val = 9) (same : bytes.val = text.bytes.val) :
      MapKey integer c text (.Ok (.Bytes bytes))
  | integer {w} (kind : IntegerKind c.kind.val)
      (read : integer text.bytes.val (integerWidth c.kind.val) (integerUnsigned c.kind.val) (.Ok w)) :
      MapKey integer c text (.Ok (.Word w))
  | notInteger {e} (kind : IntegerKind c.kind.val)
      (read : integer text.bytes.val (integerWidth c.kind.val) (integerUnsigned c.kind.val) (.Err e)) :
      MapKey integer c text (.Err e)
  | unkeyed (kind : c.kind.val ≠ 8 ∧ c.kind.val ≠ 9 ∧ ¬ IntegerKind c.kind.val) :
      MapKey integer c text (.Err .UnknownType)

theorem MapKey.unique {integer c text a b} (deterministic : IntegerDeterministic integer)
    (h : MapKey integer c text a) (h' : MapKey integer c text b) : a = b := by
  have differ : TrueText ≠ FalseText := by decide
  unfold IntegerDeterministic at deterministic
  cases h <;> cases h' <;> grind [IntegerKind]

inductive MapEntry (integer : IntegerReading) (scalar : ScalarReading) (schema : descriptor.schema.Schema)
    (doc : json.Document) (row : Std.Usize) (c keyed valued : descriptor.schema.Column)
    (entry : ObjectEntry) (s : RowsAndWork) : Answer RowsAndWork wire.DecodeError → Prop
  | badKey {e} (key : MapKey integer keyed entry.1 (.Err e)) :
      MapEntry integer scalar schema doc row c keyed valued entry s (.Err e)
  | nullValue {k v} (key : MapKey integer keyed entry.1 (.Ok k))
      (read : doc.nodes.val[entry.2.val]? = some v) (invalid : ¬ ElementPresent valued v) :
      MapEntry integer scalar schema doc row c keyed valued entry s (.Err .Malformed)
  | untyped {k v e} (key : MapKey integer keyed entry.1 (.Ok k))
      (read : doc.nodes.val[entry.2.val]? = some v) (present : ElementPresent valued v)
      (kind : valued.kind.val = 11) (type : ChildType schema valued (.Err e)) :
      MapEntry integer scalar schema doc row c keyed valued entry s (.Err e)
  | badScalar {k v e} (key : MapKey integer keyed entry.1 (.Ok k))
      (read : doc.nodes.val[entry.2.val]? = some v) (present : ElementPresent valued v)
      (kind : valued.kind.val ≠ 11) (parsed : scalar valued v (.Err e)) :
      MapEntry integer scalar schema doc row c keyed valued entry s (.Err e)
  | message {k v child} {named filled linked : alloc.vec.Vec request.Row} {queue}
      (key : MapKey integer keyed entry.1 (.Ok k))
      (read : doc.nodes.val[entry.2.val]? = some v) (present : ElementPresent valued v)
      (kind : valued.kind.val = 11) (type : ChildType schema valued (.Ok child))
      (name : EditsRow (s.1.val ++ [EmptyRow]) s.1.len.val keyed k true named.val)
      (fill : AddsChild (named, s.2) s.1.len valued child entry.2 (filled, queue))
      (link : EditsRow filled.val row.val c (.Message s.1.len) true linked.val) :
      MapEntry integer scalar schema doc row c keyed valued entry s (.Ok (linked, queue))
  | scalar {k v value pop} {named filled linked : alloc.vec.Vec request.Row}
      (key : MapKey integer keyed entry.1 (.Ok k))
      (read : doc.nodes.val[entry.2.val]? = some v) (present : ElementPresent valued v)
      (kind : valued.kind.val ≠ 11) (parsed : scalar valued v (.Ok (value, pop)))
      (name : EditsRow (s.1.val ++ [EmptyRow]) s.1.len.val keyed k true named.val)
      (fill : EditsRow named.val s.1.len.val valued value pop filled.val)
      (link : EditsRow filled.val row.val c (.Message s.1.len) true linked.val) :
      MapEntry integer scalar schema doc row c keyed valued entry s (.Ok (linked, s.2))

set_option maxHeartbeats 4000000 in
theorem MapEntry.unique {integer scalar schema doc row c keyed valued entry s a b}
    (integers : IntegerDeterministic integer) (scalars : ScalarDeterministic scalar)
    (h : MapEntry integer scalar schema doc row c keyed valued entry s a)
    (h' : MapEntry integer scalar schema doc row c keyed valued entry s b) : a = b := by
  have keys {x y} (one : MapKey integer keyed entry.1 x) (other : MapKey integer keyed entry.1 y) : x = y :=
    one.unique integers other
  unfold ScalarDeterministic at scalars
  cases h <;> cases h' <;>
    grind [→ EditsRow.unique, → AddsChild.unique, → ChildType.unique]

/-- A map entry message declares its key as field 1 and its value as field 2. -/
inductive MapField (integer : IntegerReading) (scalar : ScalarReading) (schema : descriptor.schema.Schema)
    (doc : json.Document) (row : Std.Usize) (c : descriptor.schema.Column) (child : Std.Usize)
    (entries : List ObjectEntry) (limit : Nat) (s : RowsAndWork) :
    Answer RowsAndWork wire.DecodeError → Prop
  | limit (oversized : limit < entries.length) :
      MapField integer scalar schema doc row c child entries limit s (.Err .TooManyItems)
  | undeclared {msg} (fits : entries.length ≤ limit) (type : schema.messages.val[child.val]? = some msg)
      (missing : FieldNumber msg ⟨1, by decide⟩ = none ∨ FieldNumber msg ⟨2, by decide⟩ = none) :
      MapField integer scalar schema doc row c child entries limit s (.Err .UnknownType)
  | entries {msg keyed valued r} (fits : entries.length ≤ limit)
      (type : schema.messages.val[child.val]? = some msg)
      (key : FieldNumber msg ⟨1, by decide⟩ = some keyed) (value : FieldNumber msg ⟨2, by decide⟩ = some valued)
      (all : Walk (MapEntry integer scalar schema doc row c keyed valued) entries s r) :
      MapField integer scalar schema doc row c child entries limit s r

theorem map_deterministic {integer scalar schema doc} (integers : IntegerDeterministic integer)
    (scalars : ScalarDeterministic scalar) : MapDeterministic (MapField integer scalar schema doc) := by
  intro row c child entries limit s a b h h'
  have walks {keyed valued x y}
      (one : Walk (MapEntry integer scalar schema doc row c keyed valued) entries s x)
      (other : Walk (MapEntry integer scalar schema doc row c keyed valued) entries s y) : x = y :=
    one.unique (fun _ _ _ _ p q => p.unique integers scalars q) other
  cases h <;> cases h' <;> grind

theorem map_enqueues {integer scalar schema doc} : MapEnqueues (MapField integer scalar schema doc) := by
  intro row c child entries limit s out read
  cases read with
  | entries _ _ _ _ all =>
    refine all.enqueues Prod.snd (fun _ _ _ there => ?_) _ rfl
    cases there with
    | message _ _ _ _ _ _ fill _ => exact ⟨_, fill.2⟩
    | scalar _ _ _ _ _ _ _ _ => exact Enqueues.refl _

/-- Names short enough to have come from an accepted request. -/
def ShortNames (entries : List ObjectEntry) : Prop := ∀ e ∈ entries, e.1.bytes.val.length ≤ 8388608

private abbrev Cursor :=
  core.slice.iter.Iter ObjectEntry × alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task

/-- What one step owes when it stands at `entry`. -/
private abbrev Owes (visit : ObjectEntry → RowsAndWork → Answer RowsAndWork wire.DecodeError → Prop)
    (entry : ObjectEntry) (rest : core.slice.iter.Iter ObjectEntry) (s : RowsAndWork) :
    ControlFlow Cursor FieldReturns → Prop
  | .cont next => next.1 = rest ∧ visit entry s (.Ok next.2)
  | .done r => ∃ e, r.1 = .Err e ∧ visit entry s (.Err e)

private theorem owed {visit entry} {rest : core.slice.iter.Iter ObjectEntry} {t : Cursor} {x : Aeneas.Bounded.Result (ControlFlow Cursor FieldReturns)}
    (short : ShortNames t.1.remaining) (taken : t.1.remaining = entry :: rest.remaining)
    (h : ⦃⌜True⌝⦄ x ⦃⇓? flow => ⌜Owes visit entry rest t.2 flow⌝⦄) :
    ⦃⌜True⌝⦄ x ⦃⇓? flow => ⌜WalkStep visit (fun t : Cursor => ShortNames t.1.remaining) (·.1.remaining) (·.2) FieldReport t flow⌝⦄ := by
  refine partial_iff.mpr fun _ flow run => ?_
  have post := of_ok h trivial run
  cases flow with
  | cont next =>
    obtain ⟨rfl, here⟩ := post
    exact ⟨fun e m => short e (by rw [taken]; exact List.mem_cons_of_mem _ m), entry, taken, here⟩
  | done r =>
    obtain ⟨e, failed, here⟩ := post
    change Walk visit t.1.remaining t.2 (FieldReport r)
    rw [taken, FieldReport, failed]
    exact .refused here

private theorem kind_is {k : Std.U8} {b} (h : k = (⟨11, b⟩ : Std.U8)) : k.val = 11 := congrArg UScalar.val h

private theorem kind_differs {k : Std.U8} {b} (h : ¬ k = (⟨11, b⟩ : Std.U8)) : k.val ≠ 11 :=
  fun same => h (UScalar.val_inj same)

private theorem spelled {a b : Str} (h : decide (a = b) = true) : a = b := of_decide_eq_true h

private theorem misspelled {a b : Str} (h : ¬ decide (a = b) = true) : a ≠ b := fun same => h (decide_eq_true same)

/-- What a `?` passes on is what was read, and it stops at the error read. -/
def Passed {α : Type} (r : Answer α wire.DecodeError)
    (cf : core.ops.control_flow.ControlFlow (Answer Never wire.DecodeError) α) : Prop :=
  (∀ a, cf = .Continue a → r = .Ok a) ∧ ∀ e, cf = .Break (.Err e) → r = .Err e

theorem branch_passed {α : Type} (r : Answer α wire.DecodeError) :
    ⦃⌜True⌝⦄ core.result.Result.Insts.CoreOpsTry.branch r ⦃⇓ cf => ⌜Passed r cf⌝⦄ :=
  total_iff.mpr fun _ => by
    cases r with
    | Ok a => exact ⟨.Continue a, rfl, fun _ h => (by cases h; rfl), fun _ h => (by cases h)⟩
    | Err e => exact ⟨.Break (.Err e), rfl, fun _ h => (by cases h), fun _ h => (by cases h; rfl)⟩

private theorem type_ok {schema} {c : descriptor.schema.Column} {name r i}
    (named : c.type_name = some name) (type : ResolvesMessage schema name r) (h : Passed r (.Continue i)) :
    ChildType schema c (.Ok i) := .reference named (h.1 _ rfl ▸ type)

private theorem type_err {schema} {c : descriptor.schema.Column} {name r e}
    (named : c.type_name = some name) (type : ResolvesMessage schema name r) (h : Passed r (.Break (.Err e))) :
    ChildType schema c (.Err e) := .reference named (h.2 _ rfl ▸ type)

private theorem scalar_ok {scalar : ScalarReading} {c v r p}
    (read : scalar c v r) (h : Passed r (.Continue p)) : scalar c v (.Ok (p.1, p.2)) := h.1 _ rfl ▸ read

private theorem scalar_err {scalar : ScalarReading} {c v r e}
    (read : scalar c v r) (h : Passed r (.Break (.Err e))) : scalar c v (.Err e) := h.2 _ rfl ▸ read

private theorem integer_ok {integer : IntegerReading} {c : descriptor.schema.Column} {text : Str} {r w}
    (kind : IntegerKind c.kind.val)
    (read : integer text.bytes.val (integerWidth c.kind.val) (integerUnsigned c.kind.val) r)
    (h : Passed r (.Continue w)) : MapKey integer c text (.Ok (.Word w)) := .integer kind (h.1 _ rfl ▸ read)

private theorem integer_err {integer : IntegerReading} {c : descriptor.schema.Column} {text : Str} {r e}
    (kind : IntegerKind c.kind.val)
    (read : integer text.bytes.val (integerWidth c.kind.val) (integerUnsigned c.kind.val) r)
    (h : Passed r (.Break (.Err e))) : MapKey integer c text (.Err e) := .notInteger kind (h.2 _ rfl ▸ read)

private theorem null_present {c b} (yes : b = true) (h : b = true ↔ CarriesNull c) : ElementPresent c .Null :=
  .inr (h.mp yes)

private theorem null_absent {c b} (no : ¬ b = true) (h : b = true ↔ CarriesNull c) : ¬ ElementPresent c .Null :=
  fun present => present.elim (fun other => other trivial) fun carries => no (h.mpr carries)

macro "read_key" : tactic => `(tactic| first
  | exact .yes (w := ⟨1, by decide⟩) (by assumption) (spelled (by assumption)) rfl
  | exact .no (w := ⟨0, by decide⟩) (by assumption) (spelled (by assumption)) rfl
  | exact .text (bytes := _) (by assumption) rfl
  | exact integer_ok (by assumption) (by assumption) (by assumption))

macro "value_present" : tactic => `(tactic| first
  | exact null_present (b := true) rfl (by assumption)
  | exact .inl fun null => null)

set_option hygiene false in
/-- Walk the steps that follow a key of a known kind. -/
macro "value_steps" : tactic => `(tactic| (
  mvcgen [-Triple.add_spec, -Triple.sub_spec, -Triple.push_spec, -Triple.vec_index_spec,
    -Triple.vec_index_mut_spec, -Triple.slice_index_spec, -JsonLookup.message_id_spec,
    -JsonLookup.decode_scalar_spec, -JsonRows.push_field_spec, -JsonInteger.parse_integer_spec,
    -Triple.branch_spec, branch_passed,
    push_any, index_any, index_mut_any, typeStep, scalarStep, readInteger, push_field_sound]
  all_goals try
    first
    | (rename_i residual _
       let _ : Answer Never wire.DecodeError := residual
       cases residual)
    | (rename_i residual _ _
       let _ : Answer Never wire.DecodeError := residual
       cases residual)
    | (rename_i residual _ _ _
       let _ : Answer Never wire.DecodeError := residual
       cases residual)
    all_goals try exact False.elim (by cases ‹Never›)
  all_goals try subst_vars
  all_goals try dsimp only [Owes]
  all_goals first
    | exact List.mem_of_getElem? (by assumption)
    | assumption
    | exact ⟨_, rfl, .badKey (.notBoolean (by assumption) ⟨misspelled (by assumption), misspelled (by assumption)⟩)⟩
    | exact ⟨_, rfl, .badKey (integer_err (by assumption) (by assumption) (by assumption))⟩
    | exact ⟨_, rfl, .nullValue (by read_key) (by assumption) (null_absent (by assumption) (by assumption))⟩
    | exact ⟨_, rfl, .untyped (by read_key) (by assumption) (by value_present)
        (kind_is (by assumption)) (.noName (by assumption))⟩
    | exact ⟨_, rfl, .untyped (by read_key) (by assumption) (by value_present)
        (kind_is (by assumption)) (type_err (by assumption) (by assumption) (by assumption))⟩
    | exact ⟨_, rfl, .badScalar (by read_key) (by assumption) (by value_present)
        (kind_differs (by assumption)) (scalar_err (by assumption) (by assumption))⟩
    | exact ⟨rfl, .message (by read_key) (by assumption) (by value_present)
        (kind_is (by assumption)) (type_ok (by assumption) (by assumption) (by assumption))
        (child_write (by assumption) (by with_reducible assumption) (by with_reducible assumption))
        ⟨child_write (by assumption) (by with_reducible assumption) (by with_reducible assumption), by assumption⟩
        (edits_row (by with_reducible assumption) (by with_reducible assumption))⟩
    | exact ⟨rfl, .scalar (by read_key) (by assumption) (by value_present)
        (kind_differs (by assumption)) (scalar_ok (by assumption) (by assumption))
        (child_write (by assumption) (by with_reducible assumption) (by with_reducible assumption))
        (edits_row (by with_reducible assumption) (by with_reducible assumption))
        (edits_row (by with_reducible assumption) (by with_reducible assumption))⟩))

private abbrev Meets (visit : ObjectEntry → RowsAndWork → Answer RowsAndWork wire.DecodeError → Prop)
    (entry : ObjectEntry) (rest : core.slice.iter.Iter ObjectEntry) (s : RowsAndWork)
    (x : Aeneas.Bounded.Result (ControlFlow Cursor FieldReturns)) : Prop :=
  ⦃⌜True⌝⦄ x ⦃⇓? flow => ⌜Owes visit entry rest s flow⌝⦄

private theorem Meets.arms {visit entry rest s} {c : Prop} [Decidable c] {a b}
    (yes : c → Meets visit entry rest s a) (no : ¬ c → Meets visit entry rest s b) :
    Meets visit entry rest s (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact yes h
  · rw [ite_eq_right h]; exact no h

private theorem unkeyed_stops {integer scalar schema doc row c valued entry s}
    {keyed : descriptor.schema.Column} {rest : core.slice.iter.Iter ObjectEntry} {rows work}
    (kind : keyed.kind.val ≠ 8 ∧ keyed.kind.val ≠ 9 ∧ ¬ IntegerKind keyed.kind.val) :
    Meets (MapEntry integer scalar schema doc row c keyed valued) entry rest s
      (.ok (.done (.Err .UnknownType, rows, work))) :=
  partial_iff.mpr fun _ _ run => by
    cases run
    exact ⟨_, rfl, .badKey (.unkeyed kind)⟩

/-- A kind that matched no literal has none of their numbers. -/
private theorem unlike {k : Std.U8} {n : Nat} : (∀ bound : n < UScalarTy.U8.size, ¬ k = ⟨n, bound⟩) ↔ k.val ≠ n :=
  ⟨fun h same => h (same ▸ k.bound) (UScalar.val_inj same), fun h _ same => h (congrArg UScalar.val same)⟩

private theorem alike {k : Std.U8} {n : Nat} {bound} : k = (⟨n, bound⟩ : Std.U8) ↔ k.val = n :=
  ⟨congrArg UScalar.val, fun h => UScalar.val_inj h⟩

set_option hygiene false in
/-- Decide which integer kind reaches a branch from its number. -/
macro "by_number" : tactic => `(tactic| (
  try clear all_wide
  try clear all_width
  try clear all_sign
  simp only [unlike, alike, IntegerKind] at *
  grind))

set_option hygiene false in
/-- An integer key: the kind decides its width and its sign before the shared steps. -/
macro "integer_steps" : tactic => `(tactic| (
  extract_lets -underBinder +onlyGivenNames wide
  have all_wide : ∀ b, b = decide (integerWidth keyed.kind.val = ⟨32, by decide⟩) →
      Meets visit (text, node) rest (rows, work) (wide b) := by
    intro b wideness
    simp (config := { zeta := false, zetaHave := false }) only [wide]
    extract_lets -underBinder +onlyGivenNames width
    have all_width : ∀ w, w = integerWidth keyed.kind.val →
        Meets visit (text, node) rest (rows, work) (width w) := by
      intro w widthIs
      simp (config := { zeta := false, zetaHave := false }) only [width]
      extract_lets -underBinder +onlyGivenNames sign
      have all_sign : ∀ u, u = integerUnsigned keyed.kind.val →
          Meets visit (text, node) rest (rows, work) (sign u) := by
        intro u signIs
        simp (config := { zeta := false, zetaHave := false }) only [sign]
        subst widthIs signIs
        dsimp only [Meets, visit]
        value_steps
      clear_value sign
      split <;> exact all_sign _ (by unfold integerUnsigned; by_number)
    clear_value width
    split <;> exact all_width _ (by unfold integerWidth at *; split at * <;> simp_all)
  clear_value wide
  split <;> exact all_wide _ (by unfold integerWidth; by_number)))

set_option maxHeartbeats 4000000 in
private theorem entry_sound (integer : IntegerReading) (scalar : ScalarReading)
    (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (doc : json.Document) (row : Std.Usize)
    (c keyed valued : descriptor.schema.Column)
    (readInteger : ∀ raw w u, ⦃⌜raw.val.length ≤ 8388608⌝⦄ json.scalar.parse_integer raw w u ⦃⇓? r => ⌜integer raw.val w u r⌝⦄)
    (readScalar : ∀ c v, ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar schema c v ⦃⇓? r => ⌜scalar c v r⌝⦄)
    (t : Cursor) (short : ShortNames t.1.remaining) :
    ⦃⌜True⌝⦄ request.json.decode_map_entries_loop.body schema.extension_package schema.tags
      schema.core_client schema.files schema.messages schema.enums schema.services schema.extensions schema.file_names schema.symbols schema.links schema.annotators
      doc row c keyed valued t.1 t.2.1 t.2.2
    ⦃⇓? flow => ⌜WalkStep (MapEntry integer scalar schema doc row c keyed valued)
      (fun t : Cursor => ShortNames t.1.remaining) (·.1.remaining) (·.2) FieldReport t flow⌝⦄ := by
  obtain ⟨iter, rows, work⟩ := t
  have scalarStep c v :
      ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar
        ⟨schema.extension_package, schema.tags, schema.core_client, schema.files, schema.messages,
          schema.enums, schema.services, schema.extensions, schema.file_names, schema.symbols, schema.links, schema.annotators⟩ c v ⦃⇓? r => ⌜scalar c v r⌝⦄ := readScalar c v
  have typeStep name :
      ⦃⌜True⌝⦄ request.json.message_id
        ⟨schema.extension_package, schema.tags, schema.core_client, schema.files, schema.messages,
          schema.enums, schema.services, schema.extensions, schema.file_names, schema.symbols, schema.links, schema.annotators⟩ name
      ⦃⇓ r => ⌜ResolvesMessage schema name r⌝⦄ := message_id_spec schema name
  unfold request.json.decode_map_entries_loop.body
  obtain ⟨⟨o, rest⟩, eq, fin, next⟩ := total (next_spec iter) trivial
  rw [show ∀ {β} (f : _ → Aeneas.Bounded.Result β), (core.slice.iter.IteratorSliceIter.next iter >>= f) = f (o, rest)
    from fun f => by rw [eq]; rfl]
  dsimp (config := { zeta := false, zetaHave := false }) only at fin next ⊢
  rcases o with _ | ⟨text, node⟩
  · refine partial_iff.mpr fun _ _ run => ?_
    cases run
    change Walk _ iter.remaining (rows, work) (.Ok (rows, work))
    rw [fin rfl]
    exact .finished
  refine owed (rest := rest) short (next _ rfl) ?_
  have textShort : text.bytes.val.length ≤ 8388608 := short (text, node) (by rw [next _ rfl]; exact List.mem_cons_self)
  clear short
  dsimp (config := { zeta := false, zetaHave := false }) only
  split
  · have kind : keyed.kind.val = 8 := congrArg UScalar.val (by assumption : keyed.kind = _)
    value_steps
  · have kind : keyed.kind.val = 9 := congrArg UScalar.val (by assumption : keyed.kind = _)
    value_steps
  · let visit := MapEntry integer scalar schema doc row c keyed valued
    have kind : IntegerKind keyed.kind.val := by
      have : keyed.kind.val = 13 := congrArg UScalar.val (by assumption : keyed.kind = _)
      exact .inr (.inl this)
    integer_steps
  · rename_i not8 not9 not13
    have no8 : keyed.kind.val ≠ 8 := fun h => not8 (by decide) (UScalar.val_inj h)
    have no9 : keyed.kind.val ≠ 9 := fun h => not9 (by decide) (UScalar.val_inj h)
    have no13 : keyed.kind.val ≠ 13 := fun h => not13 (by decide) (UScalar.val_inj h)
    let visit := MapEntry integer scalar schema doc row c keyed valued
    change Meets visit _ _ _ _
    have le {a b : Std.U8} (h : a ≤ b) : a.val ≤ b.val := h
    have nle {a b : Std.U8} (h : ¬ a ≤ b) : ¬ a.val ≤ b.val := h
    refine .arms (fun lo => .arms (fun hi => ?_) fun hi => ?_) fun lo => ?_
    · have kind : IntegerKind keyed.kind.val := .inl ⟨le lo, le hi⟩
      dsimp (config := { zeta := false, zetaHave := false }) only [Meets]
      integer_steps
    all_goals
      refine .arms (fun lo' => .arms (fun hi' => ?_) fun hi' => ?_) fun lo' => ?_
      · have kind : IntegerKind keyed.kind.val := .inr (.inr ⟨le lo', le hi'⟩)
        dsimp (config := { zeta := false, zetaHave := false }) only [Meets]
        integer_steps
      all_goals
        apply unkeyed_stops
        refine ⟨no8, no9, ?_⟩
        unfold IntegerKind
        first
          | (have a := nle hi; have b := nle hi'; dsimp only at a b; omega)
          | (have a := nle hi; have b := nle lo'; dsimp only at a b; omega)
          | (have a := nle lo; have b := nle hi'; dsimp only at a b; omega)
          | (have a := nle lo; have b := nle lo'; dsimp only at a b; omega)

/-- Every map field, whatever its bytes: the rows and queue it leaves, or its first refusal. -/
theorem map_field_sound (integer : IntegerReading) (scalar : ScalarReading)
    (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (doc : json.Document)
    (readInteger : ∀ raw w u, ⦃⌜raw.val.length ≤ 8388608⌝⦄ json.scalar.parse_integer raw w u ⦃⇓? r => ⌜integer raw.val w u r⌝⦄)
    (readScalar : ∀ c v, ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar schema c v ⦃⇓? r => ⌜scalar c v r⌝⦄)
    (named : ∀ entries, json.Value.Object entries ∈ doc.nodes.val → ShortNames entries.val) :
    MapSound schema doc (MapField integer scalar schema doc) := by
  intro rows work row c child entries limit
  refine partial_iff.mpr fun inside o run => ?_
  unfold request.json.decode_map_entries at run
  by_cases over : entries.len > limit
  · rw [ite_eq_left over] at run
    cases run
    exact .limit (by have : limit.val < entries.len.val := over; simpa using this)
  have fits : entries.val.length ≤ limit.val := by
    have : ¬ limit.val < entries.len.val := over
    simpa using this
  rw [ite_eq_right over] at run
  cases found : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
      schema.messages child with
  | fail _ => rw [found] at run; cases run
  | exhausted => rw [found] at run; cases run
  | ok msg =>
    have type := of_ok (index_any schema.messages child) trivial found
    rw [found, bind_ok] at run
    obtain ⟨key, keyRun, keyIs⟩ := total (field_number_spec msg ⟨1, by decide⟩) trivial
    rw [keyRun, bind_ok] at run
    cases key with
    | none =>
      cases run
      exact .undeclared fits type (.inl keyIs.symm)
    | some keyed =>
      dsimp only at run
      obtain ⟨value, valueRun, valueIs⟩ := total (field_number_spec msg ⟨2, by decide⟩) trivial
      rw [valueRun, bind_ok] at run
      cases value with
      | none =>
        cases run
        exact .undeclared fits type (.inr valueIs.symm)
      | some valued =>
        refine .entries fits type keyIs.symm valueIs.symm (of_ok (walk_sound
          (body := fun t : Cursor => request.json.decode_map_entries_loop.body schema.extension_package
            schema.tags schema.core_client schema.files schema.messages schema.enums schema.services
            schema.extensions schema.file_names schema.symbols schema.links schema.annotators doc row c keyed valued t.1 t.2.1 t.2.2)
          (MapEntry integer scalar schema doc row c keyed valued) (fun t => ShortNames t.1.remaining)
          (·.1.remaining) (·.2) FieldReport (fun t short => entry_sound integer scalar schema doc row c keyed valued
            readInteger readScalar t short)
          (⟨entries.val⟩, rows, work) (named entries inside)) trivial run)

end AuthzProof.ProtoJson
