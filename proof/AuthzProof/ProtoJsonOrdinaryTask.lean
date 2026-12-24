module
public import AuthzProof.ProtoJsonObjectSteps
public import AuthzProof.ProtoJsonTaskKinds

/-! An ordinary message task accepts an object. Its rows and refusal are the
    outcome of the object's members, in wire order. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple RequestTree

inductive OrdinaryValue (scalar : ScalarReading) (map : MapReading)
    (schema : descriptor.schema.Schema) (doc : json.Document) (method : descriptor.Method)
    (row : Std.Usize) (msg : descriptor.schema.Message) (state : RowsAndWork) :
    json.Value → Answer RowsAndWork wire.DecodeError → Prop
  | object {entries : alloc.vec.Vec ObjectEntry} {r}
      (members : ObjectFields scalar map schema doc method row msg entries.val ⟨state, ⟨[], []⟩⟩ r) :
      OrdinaryValue scalar map schema doc method row msg state (.Object entries) r
  | wrongShape {node} (wrong : ∀ entries, node ≠ .Object entries) :
      OrdinaryValue scalar map schema doc method row msg state node (.Err .Malformed)

theorem OrdinaryValue.unique {scalar map schema doc method row msg state node a b}
    (scalarUnique : ScalarDeterministic scalar) (mapUnique : MapDeterministic map)
    (h : OrdinaryValue scalar map schema doc method row msg state node a)
    (h' : OrdinaryValue scalar map schema doc method row msg state node b) : a = b := by
  cases h with
  | object first =>
    cases h' with
    | object second => exact ObjectFields.unique scalarUnique mapUnique first second
    | wrongShape wrong => exact (wrong _ rfl).elim
  | wrongShape wrong =>
    cases h' with
    | object _ => exact (wrong _ rfl).elim
    | wrongShape _ => rfl

private theorem index_read {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (read : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x := by
  obtain ⟨other, run, found⟩ := total (vec_index_spec v i) (List.getElem?_eq_some_iff.mp read).1
  exact run.trans (congrArg Result.ok (Option.some.inj (found.symm.trans read)))

theorem ordinary_task_sound (scalar : ScalarReading) (map : MapReading)
    (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (doc : json.Document) (method : descriptor.Method)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task) (t : request.json.Task)
    (msg : descriptor.schema.Message) (v : json.Value)
    (message : schema.messages.val[t.message_idx.val]? = some msg)
    (node : doc.nodes.val[t.node_idx.val]? = some v) (ordinary : TaskKind msg.name .Ordinary)
    (grounded : JsonParse.Grounded doc.nodes.val)
    (readScalar : ∀ c v, ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar schema c v ⦃⇓? r => ⌜scalar c v r⌝⦄)
    (readMap : MapSound schema doc map) :
    ⦃⌜True⌝⦄ request.json.decode_task schema method doc rows work t
    ⦃⇓? o => ⌜OrdinaryValue scalar map schema doc method t.row_idx msg (rows, work) v (FieldReport o)⌝⦄ := by
  unfold request.json.decode_task
  simp only [index_read message, bind_ok, index_read node, (ordinary_kind_iff msg.name).mpr ordinary]
  cases v with
  | Object entries =>
    refine partial_iff.mpr fun _ o run => ?_
    have children (e : ObjectEntry) (h : e ∈ entries.val) : e.2.val < doc.nodes.val.length := by
      have root := (List.getElem?_eq_some_iff.mp node).1
      have below := grounded _ _ node e.2.val (List.mem_map_of_mem h)
      exact Nat.lt_trans below root
    exact .object (of_ok (object_fields_sound scalar map schema doc method rows work t.message_idx t.row_idx
      entries.deref msg message (by simpa using children) readScalar readMap) trivial run)
  | _ =>
    refine partial_iff.mpr fun _ _ run => ?_
    cases run
    exact .wrongShape (by intro entries incompatible; cases incompatible)

theorem ordinary_task_iff (scalar : ScalarReading) (map : MapReading)
    (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (doc : json.Document) (method : descriptor.Method)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task) (t : request.json.Task)
    (msg : descriptor.schema.Message) (v : json.Value)
    (message : schema.messages.val[t.message_idx.val]? = some msg)
    (node : doc.nodes.val[t.node_idx.val]? = some v) (ordinary : TaskKind msg.name .Ordinary)
    (grounded : JsonParse.Grounded doc.nodes.val)
    (readScalar : ∀ c v, ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar schema c v ⦃⇓? r => ⌜scalar c v r⌝⦄)
    (readMap : MapSound schema doc map) (scalarUnique : ScalarDeterministic scalar)
    (mapUnique : MapDeterministic map)
    (returns : ⦃⌜True⌝⦄ request.json.decode_task schema method doc rows work t ⦃⇓ _ => ⌜True⌝⦄)
    (r : Answer RowsAndWork wire.DecodeError) :
    (∃ o, request.json.decode_task schema method doc rows work t = .ok o ∧ FieldReport o = r) ↔
    OrdinaryValue scalar map schema doc method t.row_idx msg (rows, work) v r := by
  obtain ⟨actual, run, _⟩ := total returns trivial
  have checked := of_ok (ordinary_task_sound scalar map schema doc method rows work t msg v message
    node ordinary grounded readScalar readMap) trivial run
  constructor
  · rintro ⟨other, execution, exactResult⟩
    have same := Result.ok.inj (run.symm.trans execution)
    subst other
    exact exactResult ▸ checked
  · intro expected
    exact ⟨actual, run, OrdinaryValue.unique scalarUnique mapUnique checked expected⟩

end AuthzProof.ProtoJson
