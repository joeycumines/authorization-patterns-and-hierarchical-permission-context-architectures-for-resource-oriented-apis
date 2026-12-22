module
public import AuthzProof.Triple
public import AuthzProof.ProtoJsonColumns

/-! The decoder checks the outer shape of `Struct` and `ListValue`. Their
    contents do not produce authorization fields or additional work. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple

inductive ContainerKind
  | struct
  | list

def ContainerKind.fullName : ContainerKind → Str
  | .struct => Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46,
      83, 116, 114, 117, 99, 116]
  | .list => Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46,
      76, 105, 115, 116, 86, 97, 108, 117, 101]

inductive ContainerShape : ContainerKind → json.Value → Prop
  | object (entries) : ContainerShape .struct (.Object entries)
  | array (items) : ContainerShape .list (.Array items)

inductive ProjectsContainer (k : ContainerKind) (v : json.Value) :
    core.result.Result Unit wire.DecodeError → Prop
  | accepted (shape : ContainerShape k v) : ProjectsContainer k v (.Ok ())
  | refused (wrong : ¬ ContainerShape k v) : ProjectsContainer k v (.Err .Malformed)

theorem ProjectsContainer.unique {k v a b} (h : ProjectsContainer k v a)
    (h' : ProjectsContainer k v b) : a = b := by
  cases h <;> cases h' <;> simp_all

private theorem index_of_read {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (a : α)
    (read : v.val[i.val]? = some a) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok a := by
  have inside := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨other, run, witness⟩ := total (vec_index_spec v i) inside
  rw [read] at witness
  cases witness
  exact run

theorem container_task_spec (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (doc : json.Document) (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
    (t : request.json.Task) (k : ContainerKind) (msg : descriptor.schema.Message) (v : json.Value)
    (message : schema.messages.val[t.message_idx.val]? = some msg)
    (named : msg.name = k.fullName) (node : doc.nodes.val[t.node_idx.val]? = some v) :
    ⦃⌜True⌝⦄ request.json.decode_task schema method doc rows work t
    ⦃⇓ r => ⌜ProjectsContainer k v r.1 ∧ r.2.1 = rows ∧ r.2.2 = work⌝⦄ := by
  unfold request.json.decode_task
  rw [index_of_read _ _ _ message, bind_ok, index_of_read _ _ _ node, bind_ok, named]
  refine total_iff.mpr fun _ => ?_
  cases k <;> cases v <;>
    first
    | exact ⟨_, rfl, .accepted (.object _), rfl, rfl⟩
    | exact ⟨_, rfl, .accepted (.array _), rfl, rfl⟩
    | exact ⟨_, rfl, .refused (by intro shape; cases shape), rfl, rfl⟩

theorem container_task_iff (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (doc : json.Document) (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
    (t : request.json.Task) (k : ContainerKind) (msg : descriptor.schema.Message) (v : json.Value)
    (message : schema.messages.val[t.message_idx.val]? = some msg)
    (named : msg.name = k.fullName) (node : doc.nodes.val[t.node_idx.val]? = some v)
    (r : core.result.Result Unit wire.DecodeError) :
    request.json.decode_task schema method doc rows work t = .ok (r, rows, work) ↔
      ProjectsContainer k v r := by
  obtain ⟨⟨actual, _, _⟩, run, spec, rowsEq, workEq⟩ :=
    total (container_task_spec schema method doc rows work t k msg v message named node) trivial
  dsimp only at rowsEq workEq spec
  subst_vars
  constructor
  · intro same
    have result : actual = r := congrArg Prod.fst (Result.ok.inj (run.symm.trans same))
    exact result ▸ spec
  · intro other
    rw [← spec.unique other]
    exact run

/-- A successfully decoded `Struct` or `ListValue` root leaves one empty row. -/
def ContainerMessage : request.Message :=
  ⟨⟨[⟨alloc.vec.Vec.new _, false⟩], by decide⟩⟩

def ContainerResult (r : core.result.Result Unit wire.DecodeError) :
    core.result.Result request.Message wire.DecodeError :=
  match r with
  | .Ok () => .Ok ContainerMessage
  | .Err e => .Err e

theorem decode_container {schema : descriptor.schema.Schema} {method : descriptor.Method}
    {bytes : Slice Std.U8} {doc : json.Document} {i : Std.Usize}
    {k : ContainerKind} {msg : descriptor.schema.Message} {v : json.Value}
    (parsed : json.parse bytes false = .ok (.Ok doc))
    (resolved : ResolvesMessage schema method.input (.Ok i))
    (msgAt : schema.messages.val[i.val]? = some msg) (named : msg.name = k.fullName)
    (node : doc.nodes.val[doc.root.val]? = some v) {r} (projects : ProjectsContainer k v r) :
    request.json.decode schema method bytes = .ok (ContainerResult r) := by
  let task : request.json.Task := ⟨i, ⟨0, by decide⟩, doc.root⟩
  let work : alloc.vec.Vec request.json.Task :=
    ⟨[task], by change 1 < UScalarTy.Usize.size; decide⟩
  let zero : Std.Usize := ⟨0, by decide⟩
  let one : Std.Usize := ⟨1, by decide⟩
  have runs := (container_task_iff schema method doc ContainerMessage.rows work task k msg v
    msgAt named node r).mpr projects
  have root := (message_id_iff schema method.input _).mpr resolved
  simp only [request.json.decode, parsed, root, bind_ok]
  change request.json.decode_loop schema method.rpc method.input method.disposition method.effect
    method.requirements method.address method.batch method.item_filter method.server_streaming
    method.writer doc.nodes doc.root ContainerMessage.rows work zero = _
  unfold request.json.decode_loop
  let body := fun (s : alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task × Std.Usize) =>
    request.json.decode_loop.body schema method.rpc method.input method.disposition method.effect
      method.requirements method.address method.batch method.item_filter method.server_streaming
      method.writer doc.nodes doc.root s.1 s.2.1 s.2.2
  change loop body (ContainerMessage.rows, work, zero) = _
  have readWork := index_of_read work zero task (by rfl)
  have below : zero < work.len := by change (0 : Nat) < 1; decide
  have endOfWork : ¬ one < work.len := by change ¬ (1 : Nat) < 1; decide
  have stop : body (ContainerMessage.rows, work, one) = .ok (.done (.Ok ContainerMessage)) := by
    simp only [body, request.json.decode_loop.body, ite_eq_right endOfWork] <;> rfl
  have first : body (ContainerMessage.rows, work, zero) =
      .ok (match r with
        | .Ok _ => .cont (ContainerMessage.rows, work, one)
        | .Err e => .done (.Err e)) := by
    simp only [body, request.json.decode_loop.body, ite_eq_left below, readWork, bind_ok]
    change (request.json.decode_task schema method doc ContainerMessage.rows work task >>= _) = _
    conv =>
      lhs
      rw [runs]
    cases r with
    | Ok _ => rfl
    | Err _ => rfl
  cases r with
  | Ok accepted =>
    cases accepted
    exact (Runs.cont first (Runs.done stop)).iterate_eq
      (by change 2 ≤ UScalarTy.Usize.size - 0; decide)
  | Err _ =>
    exact (Runs.done first).iterate_eq
      (by change 1 ≤ UScalarTy.Usize.size - 0; decide)

theorem decode_container_iff {schema : descriptor.schema.Schema} {method : descriptor.Method}
    {bytes : Slice Std.U8} {doc : json.Document} {i : Std.Usize}
    {k : ContainerKind} {msg : descriptor.schema.Message} {v : json.Value}
    (parsed : json.parse bytes false = .ok (.Ok doc))
    (resolved : ResolvesMessage schema method.input (.Ok i))
    (msgAt : schema.messages.val[i.val]? = some msg) (named : msg.name = k.fullName)
    (node : doc.nodes.val[doc.root.val]? = some v)
    (out : core.result.Result request.Message wire.DecodeError) :
    request.json.decode schema method bytes = .ok out ↔
      ∃ r, ProjectsContainer k v r ∧ out = ContainerResult r := by
  constructor
  · intro accepted
    have meaning : ∃ r, ProjectsContainer k v r := by
      cases k <;> cases v <;> first
        | exact ⟨_, .accepted (.object _)⟩
        | exact ⟨_, .accepted (.array _)⟩
        | exact ⟨_, .refused (by intro shape; cases shape)⟩
    obtain ⟨r, projects⟩ := meaning
    have run := decode_container parsed resolved msgAt named node projects
    exact ⟨r, projects, Result.ok.inj (accepted.symm.trans run)⟩
  · rintro ⟨r, projects, rfl⟩
    exact decode_container parsed resolved msgAt named node projects

theorem array_limit_refused (schema : descriptor.schema.Schema) (doc : json.Document)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
    (row : Std.Usize) (column : descriptor.schema.Column) (child : Option Std.Usize)
    (items : Slice Std.Usize) (cap : Std.Usize) (tooMany : cap.val < items.val.length) :
    request.json.decode_array_items schema doc rows work row column child items cap =
      .ok (.Err .TooManyItems, rows, work) := by
  have over : items.len > cap := by
    change cap.val < items.len.val
    simpa using tooMany
  simp only [request.json.decode_array_items, ite_eq_left over]

theorem map_limit_refused (schema : descriptor.schema.Schema) (doc : json.Document)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
    (row : Std.Usize) (column : descriptor.schema.Column) (entryType : Std.Usize)
    (entries : Slice (Str × Std.Usize)) (cap : Std.Usize) (tooMany : cap.val < entries.val.length) :
    request.json.decode_map_entries schema doc rows work row column entryType entries cap =
      .ok (.Err .TooManyItems, rows, work) := by
  have over : entries.len > cap := by
    change cap.val < entries.len.val
    simpa using tooMany
  simp only [request.json.decode_map_entries, ite_eq_left over]

/-- A dynamic protobuf `Value` records the arm selected by the outer JSON kind. -/
inductive ValueArm : json.Value → Str → Prop
  | null : ValueArm .Null (Str.ofBytes [110, 117, 108, 108, 95, 118, 97, 108, 117, 101])
  | bool (b) : ValueArm (.Bool b) (Str.ofBytes [98, 111, 111, 108, 95, 118, 97, 108, 117, 101])
  | number (raw) :
      ValueArm (.Number raw) (Str.ofBytes [110, 117, 109, 98, 101, 114, 95, 118, 97, 108, 117, 101])
  | string (text) :
      ValueArm (.String text) (Str.ofBytes [115, 116, 114, 105, 110, 103, 95, 118, 97, 108, 117, 101])
  | list (items) :
      ValueArm (.Array items) (Str.ofBytes [108, 105, 115, 116, 95, 118, 97, 108, 117, 101])
  | struct (entries) :
      ValueArm (.Object entries) (Str.ofBytes [115, 116, 114, 117, 99, 116, 95, 118, 97, 108, 117, 101])

theorem value_arm_iff (v : json.Value) (name : Str) :
    request.json.value_arm_name v = .ok name ↔ ValueArm v name := by
  constructor
  · intro run
    cases v <;> cases run <;> constructor
  · intro rule
    cases rule <;> rfl

end AuthzProof.ProtoJson
