module
public import AuthzProof.ProtoJsonSpecial
public import AuthzProof.ProtoJsonFrame
public import AuthzProof.ProtoJsonScalarExact
public import AuthzProof.ProtoJsonIngress

/-! The exact meaning of every decoding task, and with it the exact request that each accepted document
    stands for. Nothing is assumed about tasks: the parser's own bounds discharge every size condition. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple RequestTree

/-! ## Sizes -/

theorem short_value {v : json.Value} (h : JsonParse.own v ≤ 8388608) : ShortValue v := by
  intro raw spelled
  cases spelled <;> simp only [JsonParse.own] at h <;> omega

theorem short_names {entries : List ObjectEntry}
    (h : 1 + (entries.map fun m => 1 + m.1.bytes.val.length).sum ≤ 8388608) : ShortNames entries := by
  induction entries with
  | nil => intro e there; cases there
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons] at h
    intro e there
    rcases List.mem_cons.mp there with rfl | rest
    · omega
    · exact ih (by omega) e rest

theorem light_of_bounded {doc : json.Document} {n : Nat} (short : n ≤ 4194304)
    (bounded : JsonParse.Bounded doc (2 * n)) : Light doc := fun v there => by
  have := bounded.each v there
  omega

/-! ## The reading -/

abbrev FieldMeaning (schema : descriptor.schema.Schema) (doc : json.Document) : MapReading :=
  MapField (fun raw w u r => JsonDecimal.IntegerText raw w u r) (Scalar schema) schema doc

theorem map_sound {schema : descriptor.schema.Schema} [NameTables.Indexed schema] {doc : json.Document} (light : Light doc) :
    MapSound schema doc (FieldMeaning schema doc) :=
  map_field_sound _ _ schema doc
    (fun raw w u => partial_iff.mpr fun short => partial_iff.mp (weaken (JsonDecimal.parse_integer_exact raw w u) short) trivial)
    (fun c v => partial_iff.mpr fun there =>
      partial_iff.mp (weaken (scalar_exact schema c v) (short_value (light v there))) trivial)
    (fun _ there => short_names (light _ there))

/-- A wrapper writes its value as field 1 of the message. -/
inductive WrapperMeans (schema : descriptor.schema.Schema) (msg : descriptor.schema.Message) (row : Nat)
    (v : json.Value) (rows : alloc.vec.Vec request.Row) :
    Answer (alloc.vec.Vec request.Row) wire.DecodeError → Prop
  | undeclared (missing : FieldNumber msg ⟨1, by decide⟩ = none) : WrapperMeans schema msg row v rows (.Err .UnknownType)
  | refused {c e} (declared : FieldNumber msg ⟨1, by decide⟩ = some c) (read : Scalar schema c v (.Err e)) :
      WrapperMeans schema msg row v rows (.Err e)
  | written {c value pop} {out : alloc.vec.Vec request.Row} (declared : FieldNumber msg ⟨1, by decide⟩ = some c)
      (read : Scalar schema c v (.Ok (value, pop))) (edited : EditsRow rows.val row c value pop out.val) :
      WrapperMeans schema msg row v rows (.Ok out)

theorem WrapperMeans.unique {schema msg row v rows a b} (h : WrapperMeans schema msg row v rows a)
    (h' : WrapperMeans schema msg row v rows b) : a = b := by
  have scalars := scalar_deterministic schema
  unfold ScalarDeterministic at scalars
  cases h <;> cases h' <;> grind [→ EditsRow.unique]

/-- What a task means once its message, value and kind are known. -/
inductive KindMeans (schema : descriptor.schema.Schema) (method : descriptor.Method) (doc : json.Document)
    (row : Std.Usize) (msg : descriptor.schema.Message) (v : json.Value) (rows : alloc.vec.Vec request.Row) :
    request.json.Wkt → Answer (alloc.vec.Vec request.Row × List request.json.Task) wire.DecodeError → Prop
  | object {out queue} (means : OrdinaryValue (Scalar schema) (FieldMeaning schema doc) schema doc method row msg
      (rows, alloc.vec.Vec.new _) v (.Ok (out, queue))) :
      KindMeans schema method doc row msg v rows .Ordinary (.Ok (out, queue.val))
  | badObject {e} (means : OrdinaryValue (Scalar schema) (FieldMeaning schema doc) schema doc method row msg
      (rows, alloc.vec.Vec.new _) v (.Err e)) : KindMeans schema method doc row msg v rows .Ordinary (.Err e)
  | wrapper {out} (means : WrapperMeans schema msg row.val v rows (.Ok out)) :
      KindMeans schema method doc row msg v rows .Wrapper (.Ok (out, []))
  | badWrapper {e} (means : WrapperMeans schema msg row.val v rows (.Err e)) :
      KindMeans schema method doc row msg v rows .Wrapper (.Err e)
  | special {k fields} {out : alloc.vec.Vec request.Row} (means : SpecialMeans schema doc k v (.Ok fields))
      (added : Adds row.val fields rows.val out.val) : KindMeans schema method doc row msg v rows k (.Ok (out, []))
  /-- A dynamic value that is a list or a struct points at a row that says whether it has members. -/
  | held {name inner some child} {out : alloc.vec.Vec request.Row} (holds : Holds v inner some) (arm : ValueArm v name)
      (fresh : WritesSynthetic ⟨alloc.vec.Vec.new _, false⟩ inner [.Word one] some child)
      (added : AddsOne row.val ⟨name, [.Message rows.len], true⟩ (rows.val ++ [child]) out.val) :
      KindMeans schema method doc row msg v rows .Value (.Ok (out, []))
  | badSpecial {k e} (means : SpecialMeans schema doc k v (.Err e)) :
      KindMeans schema method doc row msg v rows k (.Err e)

/-- The meaning of a task: the kind of its message type decides how its value is read. -/
def TaskMeaning (schema : descriptor.schema.Schema) (method : descriptor.Method) (doc : json.Document) :
    TaskReading := fun t rows r =>
  ∃ msg v k, schema.messages.val[t.message_idx.val]? = some msg ∧ doc.nodes.val[t.node_idx.val]? = some v ∧
    request.json.classify_wkt msg.name = .ok k ∧ KindMeans schema method doc t.row_idx msg v rows k r

/-- Only a task that says something plain has a fixed list of fields. -/
theorem SpecialMeans.flat {schema doc v r inner some} (h : SpecialMeans schema doc .Value v r) (holds : Holds v inner some) : False := by
  cases h with
  | notText kind => rcases kind with h | h | h <;> cases h
  | value plain => exact plain ⟨_, _, holds⟩
  | infinite => cases holds

theorem SpecialMeans.kind {schema doc k v r} (h : SpecialMeans schema doc k v r) : k ≠ .Wrapper ∧ k ≠ .Ordinary := by
  cases h <;> simp_all <;> rename_i h _ <;> rcases h with rfl | rfl | rfl <;> simp

theorem KindMeans.unique {schema method doc row msg v rows k a b}
    (h : KindMeans schema method doc row msg v rows k a) (h' : KindMeans schema method doc row msg v rows k b) :
    a = b := by
  have objects {x y} (p : OrdinaryValue (Scalar schema) (FieldMeaning schema doc) schema doc method row msg
      (rows, alloc.vec.Vec.new _) v x) (q : OrdinaryValue (Scalar schema) (FieldMeaning schema doc) schema doc
      method row msg (rows, alloc.vec.Vec.new _) v y) : x = y :=
    p.unique (scalar_deterministic schema)
      (map_deterministic (fun _ _ _ _ _ p q => p.unique q) (scalar_deterministic schema)) q
  have wrappers {x y} (p : WrapperMeans schema msg row.val v rows x) (q : WrapperMeans schema msg row.val v rows y) :
      x = y := p.unique q
  have specials {k x y} (p : SpecialMeans schema doc k v x) (q : SpecialMeans schema doc k v y) : x = y := p.unique q
  have kinds {k r} (p : SpecialMeans schema doc k v r) := p.kind
  have adding {fs x y} (p : Adds row.val fs rows.val x) (q : Adds row.val fs rows.val y) : x = y := p.unique q
  cases h with
  | held holds arm fresh added =>
    cases h' with
    | held holds' arm' fresh' added' =>
      obtain ⟨rfl, rfl⟩ := holds.unique holds'
      cases arm.unique arm'
      cases fresh.unique fresh'
      cases Slice.val_inj (added.unique added')
      rfl
    | special means | badSpecial means => exact (means.flat holds).elim
  | special means | badSpecial means =>
    cases h' with
    | held holds => exact (means.flat holds).elim
    | _ => grind
  | _ => cases h' <;> grind

theorem task_deterministic (schema : descriptor.schema.Schema) (method : descriptor.Method) (doc : json.Document) :
    TaskDeterministic (TaskMeaning schema method doc) := by
  rintro t rows a b ⟨msg, v, k, message, node, kind, means⟩ ⟨msg', v', k', message', node', kind', means'⟩
  cases message.symm.trans message'
  cases node.symm.trans node'
  cases kind.symm.trans kind'
  exact means.unique means'

private theorem read_at {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (read : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x := by
  obtain ⟨other, run, found⟩ := total (vec_index_spec v i) (List.getElem?_eq_some_iff.mp read).1
  exact run.trans (congrArg Result.ok (Option.some.inj (found.symm.trans read)))

theorem wrapper_sound (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (doc : json.Document) (method : descriptor.Method)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task) (t : request.json.Task)
    (msg : descriptor.schema.Message) (v : json.Value)
    (message : schema.messages.val[t.message_idx.val]? = some msg)
    (node : doc.nodes.val[t.node_idx.val]? = some v) (kind : request.json.classify_wkt msg.name = .ok .Wrapper)
    (short : ShortValue v) :
    ⦃⌜True⌝⦄ request.json.decode_task schema method doc rows work t
    ⦃⇓? o => ⌜o.2.2 = work ∧ WrapperMeans schema msg t.row_idx.val v rows (match o.1 with
      | .Ok _ => .Ok o.2.1
      | .Err e => .Err e)⌝⦄ := by
  unfold request.json.decode_task
  simp only [read_at message, bind_ok, read_at node, kind]
  refine pcut _ (weaken (field_number_spec msg _) trivial) fun o found => ?_
  cases o with
  | none => exact finish ⟨rfl, .undeclared found.symm⟩
  | some c =>
    refine pcut _ (weaken (scalar_exact schema c v) short) fun r read => ?_
    cases r with
    | Err e => exact finish ⟨rfl, .refused found.symm read⟩
    | Ok p =>
      obtain ⟨value, pop⟩ := p
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      refine pcut _ (index_mut_any _ _) fun ⟨before, back⟩ borrowed => ?_
      refine pcut _ (push_field_sound before c value pop) fun after wrote => ?_
      exact finish ⟨rfl, .written found.symm read (edits_row borrowed wrote)⟩

/-- **Every task means what the table says**, for any rows already decoded and any work already queued. -/
theorem task_sound (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method) (doc : json.Document)
    (grounded : JsonParse.Grounded doc.nodes.val) (light : Light doc) :
    TaskSound schema method doc (TaskMeaning schema method doc) := by
  intro rows work t
  refine partial_iff.mpr fun _ o run => ?_
  obtain ⟨msg, message⟩ : ∃ msg, schema.messages.val[t.message_idx.val]? = some msg := by
    unfold request.json.decode_task at run
    cases h : schema.messages.val[t.message_idx.val]? with
    | some m => exact ⟨m, rfl⟩
    | none =>
      cases e : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
          schema.messages t.message_idx with
      | ok m => exact ⟨m, (h ▸ of_ok (index_any schema.messages t.message_idx) trivial e)⟩
      | _ => rw [e] at run; cases run
  obtain ⟨v, node⟩ : ∃ v, doc.nodes.val[t.node_idx.val]? = some v := by
    unfold request.json.decode_task at run
    rw [read_at message, bind_ok] at run
    cases h : doc.nodes.val[t.node_idx.val]? with
    | some m => exact ⟨m, rfl⟩
    | none =>
      cases e : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes t.node_idx with
      | ok m => exact ⟨m, (h ▸ of_ok (index_any doc.nodes t.node_idx) trivial e)⟩
      | _ => rw [e] at run; cases run
  obtain ⟨k, kind, named⟩ := total (task_kind_spec msg.name) trivial
  have meaning {r} (h : KindMeans schema method doc t.row_idx msg v rows k r) : TaskMeaning schema method doc t rows r :=
    ⟨msg, v, k, message, node, kind, h⟩
  have there := List.mem_of_getElem? node
  obtain ⟨result, out, queue⟩ := o
  by_cases wrap : k = .Wrapper
  · subst wrap
    obtain ⟨rfl, means⟩ := of_ok (wrapper_sound schema doc method rows work t msg v message node kind
      (short_value (light v there))) trivial run
    cases result with
    | Err e => exact meaning (.badWrapper means)
    | Ok _ => exact ⟨[], by simp, meaning (.wrapper means)⟩
  by_cases plain : k = .Ordinary
  · subst plain
    have means := of_ok (ordinary_task_sound (Scalar schema) (FieldMeaning schema doc) schema doc method rows work t
      msg v message node named grounded (fun c v => partial_iff.mpr fun there =>
        partial_iff.mp (weaken (scalar_exact schema c v) (short_value (light v there))) trivial) (map_sound light)) trivial run
    have ahead : Ahead work.val (rows, work) (rows, alloc.vec.Vec.new _) := ⟨rfl, (List.append_nil _).symm⟩
    obtain ⟨r', like, means'⟩ := means.alike map_alike ahead
    cases result with
    | Err e =>
      cases like
      exact meaning (.badObject means')
    | Ok _ =>
      cases like with
      | ok ahead =>
        rename_i b
        obtain ⟨out', queue'⟩ := b
        obtain ⟨rfl, more⟩ := ahead
        exact ⟨_, more, meaning (.object means')⟩
  by_cases inside : k = .Value ∧ ∃ inner some, Holds v inner some
  · obtain ⟨rfl, inner, some, holds⟩ := inside
    obtain ⟨rfl, rfl, name, child, arm, fresh, added⟩ := of_ok (held_sound schema doc method rows work t msg v message node kind holds) trivial run
    exact ⟨[], by simp, meaning (.held holds arm fresh added)⟩
  obtain ⟨r, means, added⟩ := of_ok (special_sound schema doc method rows work t msg v k message node kind
    ⟨wrap, plain⟩ (fun is h => inside ⟨is, h⟩) grounded light) trivial run
  cases r <;> cases result <;> simp only [Added] at added
  · obtain ⟨added, rfl⟩ := added
    exact ⟨[], by simp, meaning (.special means added)⟩
  · subst added
    exact meaning (.badSpecial means)

/-! ## Whole requests -/

/-- **A JSON body decodes to a message exactly when it is a document whose tasks, taken in order, build it.** -/
theorem decode_accepts_iff (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method)
    (bytes : Slice Std.U8) (m : request.Message) :
    request.json.decode schema method bytes = .ok (.Ok m) ↔
      ∃ doc, JsonRules.Reads 10000 bytes.val doc ∧
        DocumentOutcome schema method doc (TaskMeaning schema method doc) (.Ok m) :=
  decode_accepts_iff_of_tasks schema method bytes _
    (fun doc short bounded => task_sound schema method doc bounded.grounded (light_of_bounded short bounded))
    (task_deterministic schema method) m

/-- **A JSON body is refused exactly when it stands for no message.** -/
theorem decode_refuses_iff (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method)
    (bytes : Slice Std.U8) :
    (∃ e, request.json.decode schema method bytes = .ok (.Err e)) ↔
      ¬ ∃ doc m, JsonRules.Reads 10000 bytes.val doc ∧
        DocumentOutcome schema method doc (TaskMeaning schema method doc) (.Ok m) :=
  decode_refuses_iff_of_tasks schema method bytes _
    (fun doc short bounded => task_sound schema method doc bounded.grounded (light_of_bounded short bounded))
    (task_deterministic schema method)

end AuthzProof.ProtoJson
