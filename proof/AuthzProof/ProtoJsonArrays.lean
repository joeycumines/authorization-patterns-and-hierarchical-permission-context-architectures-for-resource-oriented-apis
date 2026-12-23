module
public import AuthzProof.ProtoJsonWalk
public import AuthzProof.ProtoJsonRowUpdates
public import AuthzProof.ProtoJsonScalars
public import AuthzProof.JsonItems

/-! Repeated fields preserve element order. Each element either supplies a
    scalar value or adds a child row and schedules its own decoding. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple RequestTree

abbrev ScalarReading := descriptor.schema.Column → json.Value → ScalarResult → Prop
abbrev RowsAndWork := alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task
abbrev FieldReturns := Answer Unit wire.DecodeError × RowsAndWork

def ScalarDeterministic (scalar : ScalarReading) : Prop :=
  ∀ c v a b, scalar c v a → scalar c v b → a = b

def FieldReport (r : FieldReturns) : Answer RowsAndWork wire.DecodeError :=
  match r.1 with
  | .Ok _ => .Ok r.2
  | .Err e => .Err e

def EmptyRow : request.Row := ⟨alloc.vec.Vec.new _, false⟩

def EditsRow (rows : List request.Row) (i : Nat) (c : descriptor.schema.Column)
    (v : request.Value) (populated : Bool) (out : List request.Row) : Prop :=
  ∃ before after, rows[i]? = some before ∧ Writes before c v populated after ∧
    out = rows.set i after

theorem edits_row {rows i c v p a} {m : request.Row × (request.Row → alloc.vec.Vec request.Row)}
    (borrowed : rows[i]? = some m.1 ∧ ∀ y, (m.2 y).val = rows.set i y)
    (written : Writes m.1 c v p a) : EditsRow rows i c v p (m.2 a).val :=
  ⟨m.1, a, borrowed.1, written, borrowed.2 a⟩

theorem EditsRow.unique {rows i c v p a b} (h : EditsRow rows i c v p a)
    (h' : EditsRow rows i c v p b) : a = b := by
  obtain ⟨before, after, read, written, rfl⟩ := h
  obtain ⟨before', after', read', written', rfl⟩ := h'
  have same := Option.some.inj (read.symm.trans read')
  subst before'
  rw [written.unique written']

def ElementPresent (column : descriptor.schema.Column) (node : json.Value) : Prop :=
  ¬ IsNull node ∨ CarriesNull column

def AddsChild (s : RowsAndWork) (row : Std.Usize) (c : descriptor.schema.Column)
    (child node : Std.Usize) (next : RowsAndWork) : Prop :=
  EditsRow (s.1.val ++ [EmptyRow]) row.val c (.Message s.1.len) true next.1.val ∧
    next.2.val = s.2.val ++ [⟨child, s.1.len, node⟩]

theorem AddsChild.unique {s row c child node a b} (h : AddsChild s row c child node a)
    (h' : AddsChild s row c child node b) : a = b :=
  Prod.ext (Slice.val_inj (h.1.unique h'.1)) (Slice.val_inj (h.2.trans h'.2.symm))

inductive ArrayElement (scalar : ScalarReading) (doc : json.Document) (row : Std.Usize)
    (c : descriptor.schema.Column) (child : Option Std.Usize) (idx : Std.Usize)
    (s : RowsAndWork) : Answer RowsAndWork wire.DecodeError → Prop
  | ignoredNull {v} (read : doc.nodes.val[idx.val]? = some v) (invalid : ¬ ElementPresent c v) :
      ArrayElement scalar doc row c child idx s (.Err .Malformed)
  | invalidScalar {v e} (read : doc.nodes.val[idx.val]? = some v) (present : ElementPresent c v)
      (plain : child = none) (converted : scalar c v (.Err e)) :
      ArrayElement scalar doc row c child idx s (.Err e)
  | scalarValue {v value pop} {after : alloc.vec.Vec request.Row}
      (read : doc.nodes.val[idx.val]? = some v) (present : ElementPresent c v)
      (plain : child = none) (converted : scalar c v (.Ok (value, pop)))
      (written : EditsRow s.1.val row.val c value true after.val) :
      ArrayElement scalar doc row c child idx s (.Ok (after, s.2))
  | message {v msg next} (read : doc.nodes.val[idx.val]? = some v) (present : ElementPresent c v)
      (target : child = some msg) (linked : AddsChild s row c msg idx next) :
      ArrayElement scalar doc row c child idx s (.Ok next)

/-- An over-limit array refuses before reading even the first element. -/
inductive ArrayField (scalar : ScalarReading) (doc : json.Document) (row : Std.Usize)
    (c : descriptor.schema.Column) (child : Option Std.Usize) (items : List Std.Usize)
    (limit : Nat) (s : RowsAndWork) : Answer RowsAndWork wire.DecodeError → Prop
  | limit (oversized : limit < items.length) : ArrayField scalar doc row c child items limit s (.Err .TooManyItems)
  | elements {r} (fits : items.length ≤ limit) (all : Walk (ArrayElement scalar doc row c child) items s r) :
      ArrayField scalar doc row c child items limit s r

theorem ArrayElement.unique {scalar doc row c child idx s a b}
    (deterministic : ScalarDeterministic scalar)
    (h : ArrayElement scalar doc row c child idx s a) (h' : ArrayElement scalar doc row c child idx s b) :
    a = b := by
  unfold ScalarDeterministic at deterministic
  cases h <;> cases h' <;> first
    | rfl
    | grind [→ AddsChild.unique, → EditsRow.unique]

theorem ArrayField.unique {scalar doc row c child items limit s a b}
    (deterministic : ScalarDeterministic scalar)
    (h : ArrayField scalar doc row c child items limit s a)
    (h' : ArrayField scalar doc row c child items limit s b) : a = b := by
  cases h with
  | limit oversized =>
    cases h' with
    | limit _ => rfl
    | elements fits _ => omega
  | elements fits read =>
    cases h' with
    | limit oversized => omega
    | elements _ read' =>
      exact Walk.unique (visit := ArrayElement scalar doc row c child)
        (fun _ _ _ _ one other => ArrayElement.unique deterministic one other) read read'

private abbrev Cursor :=
  core.slice.iter.Iter Std.Usize × alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task × Option Std.Usize

private def arrayView (t : Cursor) : RowsAndWork := (t.2.1, t.2.2.1)

private theorem item_head {α : Type} {l : List α}
    {next : Option α × core.slice.iter.Iter α} {a : α}
    (read : JsonItems.Given l next) (got : next.1 = some a) :
    l = a :: next.2.remaining :=
  read.2 a got

private theorem array_refused_at {scalar doc row c child l s e}
    {next : Option Std.Usize × core.slice.iter.Iter Std.Usize} {idx : Std.Usize}
    (read : JsonItems.Given l next) (got : next.1 = some idx)
    (bad : ArrayElement scalar doc row c child idx s (.Err e)) :
    Walk (ArrayElement scalar doc row c child) l s (.Err e) := by
  rw [item_head read got]
  exact .refused bad

theorem child_write {rows grown : alloc.vec.Vec request.Row} {i c v a}
    {m : request.Row × (request.Row → alloc.vec.Vec request.Row)}
    (added : grown.val = rows.val ++ [EmptyRow])
    (borrowed : grown.val[i]? = some m.1 ∧ ∀ y, (m.2 y).val = grown.val.set i y)
    (written : Writes m.1 c v true a) : EditsRow (rows.val ++ [EmptyRow]) i c v true (m.2 a).val := by
  rw [← added]
  exact edits_row borrowed written

private theorem scalar_continues {scalar : ScalarReading} {doc : json.Document} {row : Std.Usize}
    {c : descriptor.schema.Column} {l : List Std.Usize} {rows : alloc.vec.Vec request.Row}
    {work : alloc.vec.Vec request.json.Task}
    {next : Option Std.Usize × core.slice.iter.Iter Std.Usize} {idx : Std.Usize}
    {v input : json.Value} {a : ScalarResult} {decoded : request.Value × Bool}
    {m : request.Row × (request.Row → alloc.vec.Vec request.Row)} {out : request.Row}
    (head : JsonItems.Given l next) (got : next.1 = some idx)
    (read : doc.nodes.val[idx.val]? = some v) (inputEq : input = v) (present : ElementPresent c v)
    (scalarRead : scalar c input a)
    (ok : (match a with
      | .Ok x => core.ops.control_flow.ControlFlow.Continue x
      | .Err e => core.ops.control_flow.ControlFlow.Break (.Err e : Answer Never wire.DecodeError)) =
        core.ops.control_flow.ControlFlow.Continue decoded)
    (borrowed : rows.val[row.val]? = some m.1 ∧ ∀ y, (m.2 y).val = rows.val.set row.val y)
    (written : Writes m.1 c decoded.1 true out) :
    ∃ i, l = i :: next.2.remaining ∧
      ArrayElement scalar doc row c none i (rows, work) (.Ok (m.2 out, work)) := by
  have actual : a = .Ok decoded := by cases a <;> cases ok <;> rfl
  rw [actual, inputEq] at scalarRead
  obtain ⟨value, pop⟩ := decoded
  exact ⟨idx, item_head head got, .scalarValue read present rfl scalarRead (edits_row borrowed written)⟩

private theorem message_continues {scalar doc row c l msg}
    {rows grown : alloc.vec.Vec request.Row} {work out : alloc.vec.Vec request.json.Task}
    {next : Option Std.Usize × core.slice.iter.Iter Std.Usize} {idx : Std.Usize}
    {v : json.Value} {m : request.Row × (request.Row → alloc.vec.Vec request.Row)} {newrow : request.Row}
    (head : JsonItems.Given l next) (got : next.1 = some idx)
    (read : doc.nodes.val[idx.val]? = some v) (present : ElementPresent c v)
    (added : grown.val = rows.val ++ [EmptyRow])
    (borrowed : grown.val[row.val]? = some m.1 ∧ ∀ y, (m.2 y).val = grown.val.set row.val y)
    (written : Writes m.1 c (.Message rows.len) true newrow)
    (queued : out.val = work.val ++ [⟨msg, rows.len, idx⟩]) :
    ∃ i, l = i :: next.2.remaining ∧
      ArrayElement scalar doc row c (some msg) i (rows, work) (.Ok (m.2 newrow, out)) :=
  ⟨idx, item_head head got, .message read present rfl ⟨child_write added borrowed written, queued⟩⟩

private theorem scalar_refused {scalar : ScalarReading} {doc : json.Document} {row : Std.Usize}
    {c : descriptor.schema.Column} {l : List Std.Usize} {rows : alloc.vec.Vec request.Row}
    {work : alloc.vec.Vec request.json.Task}
    {next : Option Std.Usize × core.slice.iter.Iter Std.Usize} {idx : Std.Usize}
    {v : json.Value} {error : wire.DecodeError}
    (head : JsonItems.Given l next) (got : next.1 = some idx)
    (read : doc.nodes.val[idx.val]? = some v) (present : ElementPresent c v)
    (scalarRead : scalar c v (.Err error)) :
    Walk (ArrayElement scalar doc row c none) l (rows, work) (.Err error) :=
  array_refused_at head got (.invalidScalar read present rfl scalarRead)

set_option maxHeartbeats 3000000 in
private theorem array_body_sound (schema : descriptor.schema.Schema) (scalar : ScalarReading)
    (doc : json.Document) (decode : ∀ c v, ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar schema c v
      ⦃⇓? r => ⌜scalar c v r⌝⦄)
    (row : Std.Usize) (c : descriptor.schema.Column) (child : Option Std.Usize) :
    ∀ t : Cursor, t.2.2.2 = child →
    ⦃⌜True⌝⦄ request.json.decode_array_items_loop.body schema doc row c t.1 t.2.1 t.2.2.1 t.2.2.2
    ⦃⇓? flow => ⌜WalkStep (ArrayElement scalar doc row c child)
      (fun s : Cursor => s.2.2.2 = child) (·.1.remaining) arrayView FieldReport t flow⌝⦄ := by
  rintro ⟨iter, rows, work, target⟩ rfl
  cases target <;> unfold request.json.decode_array_items_loop.body <;>
    mvcgen [-Triple.add_spec, -Triple.sub_spec, -Triple.push_spec, -Triple.vec_index_spec,
      -Triple.vec_index_mut_spec, -Triple.slice_index_spec, -Triple.split_at_spec,
      -JsonLookup.decode_scalar_spec, -JsonRows.push_field_spec,
      add_any, sub_any, push_any, index_any, index_mut_any, at_any, decode, push_field_sound]
  all_goals try dsimp only [WalkStep, FieldReport, arrayView]
  all_goals try
    first
    | (rename_i residual _
       let _ : Answer Never wire.DecodeError := residual
       cases residual)
    | (rename_i residual _ _
       let _ : Answer Never wire.DecodeError := residual
       cases residual)
    all_goals try exact False.elim (by cases ‹Never›)
  all_goals try dsimp only
  all_goals first
    | (subst_vars; exact List.mem_of_getElem? (by assumption))
    | (rw [show iter.remaining = [] by grind]; exact .finished)
    | (refine ⟨rfl, ?_⟩
       apply scalar_continues
       all_goals try with_reducible assumption
       all_goals try grind [ElementPresent, IsNull])
    | (refine ⟨rfl, ?_⟩
       apply message_continues (by with_reducible assumption) (by assumption) (by assumption)
       case added => assumption
       case borrowed => with_reducible assumption
       case written => with_reducible assumption
       case queued => assumption
       case present => grind [ElementPresent, IsNull])
    | (apply array_refused_at (by with_reducible assumption) (by assumption)
       exact .ignoredNull (by assumption) (by grind [ElementPresent, IsNull]))
    | (apply scalar_refused (by with_reducible assumption) (by assumption) (by assumption)
       case scalarRead => grind
       case present => grind [ElementPresent, IsNull])

theorem array_field_sound (schema : descriptor.schema.Schema) (scalar : ScalarReading)
    (doc : json.Document) (decode : ∀ c v, ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar schema c v
      ⦃⇓? r => ⌜scalar c v r⌝⦄)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
    (row : Std.Usize) (c : descriptor.schema.Column) (child : Option Std.Usize)
    (items : Slice Std.Usize) (limit : Std.Usize) :
    ⦃⌜True⌝⦄ request.json.decode_array_items schema doc rows work row c child items limit
    ⦃⇓? o => ⌜ArrayField scalar doc row c child items.val limit.val (rows, work) (FieldReport o)⌝⦄ := by
  have walk (iter : core.slice.iter.Iter Std.Usize) :
      ⦃⌜True⌝⦄ request.json.decode_array_items_loop iter schema doc rows work row c child
      ⦃⇓? o => ⌜Walk (ArrayElement scalar doc row c child) iter.remaining (rows, work) (FieldReport o)⌝⦄ :=
    walk_sound (body := fun t : Cursor =>
      request.json.decode_array_items_loop.body schema doc row c t.1 t.2.1 t.2.2.1 t.2.2.2)
      (ArrayElement scalar doc row c child) (fun t : Cursor => t.2.2.2 = child)
      (·.1.remaining) arrayView FieldReport (array_body_sound schema scalar doc decode row c child)
      (iter, rows, work, child) rfl
  refine partial_iff.mpr fun _ o execute => ?_
  unfold request.json.decode_array_items at execute
  by_cases over : items.len > limit
  · simp only [ite_eq_left over] at execute
    cases execute
    exact .limit (by have : limit.val < items.len.val := over; simpa using this)
  · simp only [ite_eq_right over] at execute
    change request.json.decode_array_items_loop ⟨items.val⟩ schema doc rows work row c child = .ok o at execute
    refine .elements ?_ (of_ok (walk ⟨items.val⟩) trivial execute)
    have : ¬ limit.val < items.len.val := over
    simpa using Nat.le_of_not_gt this

theorem array_field_iff (schema : descriptor.schema.Schema) (scalar : ScalarReading)
    (deterministic : ScalarDeterministic scalar)
    (doc : json.Document) (decode : ∀ c v, ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar schema c v
      ⦃⇓? r => ⌜scalar c v r⌝⦄)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
    (row : Std.Usize) (c : descriptor.schema.Column) (child : Option Std.Usize)
    (items : Slice Std.Usize) (limit : Std.Usize)
    (returns : ⦃⌜True⌝⦄ request.json.decode_array_items schema doc rows work row c child items limit
      ⦃⇓ _ => ⌜True⌝⦄)
    (r : Answer RowsAndWork wire.DecodeError) :
    (∃ o, request.json.decode_array_items schema doc rows work row c child items limit =
      .ok o ∧ FieldReport o = r) ↔ ArrayField scalar doc row c child items.val limit.val (rows, work) r := by
  obtain ⟨actual, run, _⟩ := total returns trivial
  have post := of_ok (array_field_sound schema scalar doc decode rows work row c child items limit) trivial run
  constructor
  · rintro ⟨o, execution, meaning⟩
    have eq := Result.ok.inj (run.symm.trans execution)
    subst o
    exact meaning ▸ post
  · intro meaning
    exact ⟨actual, run, post.unique deterministic meaning⟩

end AuthzProof.ProtoJson
