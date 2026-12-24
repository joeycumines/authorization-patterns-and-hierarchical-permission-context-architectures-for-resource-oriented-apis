module
public import AuthzProof.ProtoJsonObjectWalk

/-! One ordinary object member is read in wire order: resolve its spelling,
    record presence, then apply the column's scalar or container rule. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple RequestTree

def ObjectLive (doc : json.Document) (cap : Nat) (s : ObjectCursor) : Prop :=
  s.2.2.2.1.val.length + s.1.remaining.length ≤ cap ∧
  s.2.2.2.2.val.length + s.1.remaining.length ≤ cap ∧
  ∀ e ∈ s.1.remaining, e.2.val < doc.nodes.val.length

def MapSound (schema : descriptor.schema.Schema) (doc : json.Document) (map : MapReading) : Prop :=
  ∀ rows work row c child (entries : Slice ObjectEntry) (limit : Std.Usize),
    ⦃⌜json.Value.Object entries ∈ doc.nodes.val⌝⦄
    request.json.decode_map_entries schema doc rows work row c child entries limit
    ⦃⇓? o => ⌜map row c child entries.val limit.val (rows, work) (FieldReport o)⌝⦄

theorem MemberPresence.growth {c v ns gs r ns' gs'} (h : MemberPresence c v ns gs r ns' gs') :
    ns'.length ≤ ns.length + 1 ∧ gs'.length ≤ gs.length + 1 := by
  cases h <;> simp

private theorem objectLive_next {doc cap s next e}
    (live : ObjectLive doc cap s) (taken : s.1.remaining = e :: next.1.remaining)
    (numbers : next.2.2.2.1.val.length ≤ s.2.2.2.1.val.length + 1)
    (groups : next.2.2.2.2.val.length ≤ s.2.2.2.2.val.length + 1) :
    ObjectLive doc cap next := by
  obtain ⟨someNumbers, someGroups, known⟩ := live
  rw [taken] at someNumbers someGroups known
  simp only [List.length_cons] at someNumbers someGroups
  exact ⟨by omega, by omega, fun item tail => known item (List.mem_cons_of_mem _ tail)⟩

private theorem index_read {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (read : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x := by
  obtain ⟨other, run, found⟩ := total (vec_index_spec v i) (List.getElem?_eq_some_iff.mp read).1
  exact run.trans (congrArg Result.ok (Option.some.inj (found.symm.trans read)))

private theorem next_member {scalar map schema doc method row msg cap s next entry}
    (live : ObjectLive doc cap s) (taken : s.1.remaining = entry :: next.1.remaining)
    (numbers : next.2.2.2.1.val.length ≤ s.2.2.2.1.val.length + 1)
    (groups : next.2.2.2.2.val.length ≤ s.2.2.2.2.val.length + 1)
    (one : ObjectMember scalar map schema doc method row msg entry (objectView s) (.Ok (objectView next))) :
    ObjectStep scalar map schema doc method row msg (ObjectLive doc cap) s (.cont next) :=
  ⟨objectLive_next live taken numbers groups, entry, taken, one⟩

private theorem refuses_member {scalar map schema doc method row msg cap s entry rest err rs ws}
    (taken : s.1.remaining = entry :: rest)
    (one : ObjectMember scalar map schema doc method row msg entry (objectView s) (.Err err)) :
    ObjectStep scalar map schema doc method row msg (ObjectLive doc cap) s (.done (.Err err, rs, ws)) := by
  change Walk (ObjectMember scalar map schema doc method row msg) s.1.remaining (objectView s) (.Err err)
  rw [taken]
  exact .refused one

private theorem continued {α : Type} {r : Answer α wire.DecodeError} {value : α}
    (h : (match r with
      | .Ok result => core.ops.control_flow.ControlFlow.Continue result
      | .Err e => core.ops.control_flow.ControlFlow.Break (.Err e : Answer Never wire.DecodeError)) =
        core.ops.control_flow.ControlFlow.Continue value) :
    r = .Ok value := by
  cases r <;> cases h <;> rfl

private theorem broken {α : Type} {r : Answer α wire.DecodeError} {error : wire.DecodeError}
    (h : (match r with
      | .Ok result => core.ops.control_flow.ControlFlow.Continue result
      | .Err e => core.ops.control_flow.ControlFlow.Break (.Err e : Answer Never wire.DecodeError)) =
        core.ops.control_flow.ControlFlow.Break (.Err error)) :
    r = .Err error := by
  cases r <;> cases h <;> rfl

private theorem reports_ok {o : FieldReturns} {done : Unit} (ok : o.1 = .Ok done) :
    FieldReport o = .Ok o.2 := by
  unfold FieldReport
  rw [ok]

private theorem reports_err {o : FieldReturns} {e : wire.DecodeError} (err : o.1 = .Err e) :
    FieldReport o = .Err e := by
  unfold FieldReport
  rw [err]

private theorem array_applies_ok {scalar : ScalarReading} {map : MapReading} {doc : json.Document}
    {method : descriptor.Method} {row idx : Std.Usize} {c : descriptor.schema.Column}
    {state : RowsAndWork} {child : Option Std.Usize} {limit : Nat} {o : FieldReturns} {done : Unit}
    {items : alloc.vec.Vec Std.Usize} (cap : MemberLimit method row c.name limit)
    (read : ArrayField scalar doc row c child items.val limit state (FieldReport o))
    (ok : o.1 = .Ok done) :
    AppliesRoute scalar map doc method row c idx state (.array child) (.Array items) (.Ok o.2) :=
  .array cap (reports_ok ok ▸ read)

private theorem array_applies_err {scalar : ScalarReading} {map : MapReading} {doc : json.Document}
    {method : descriptor.Method} {row idx : Std.Usize} {c : descriptor.schema.Column}
    {state : RowsAndWork} {child : Option Std.Usize} {limit : Nat} {o : FieldReturns} {error : wire.DecodeError}
    {items : alloc.vec.Vec Std.Usize} (cap : MemberLimit method row c.name limit)
    (read : ArrayField scalar doc row c child items.val limit state (FieldReport o))
    (err : o.1 = .Err error) :
    AppliesRoute scalar map doc method row c idx state (.array child) (.Array items) (.Err error) :=
  .array cap (reports_err err ▸ read)

private theorem map_applies_ok {scalar : ScalarReading} {map : MapReading} {doc : json.Document}
    {method : descriptor.Method} {row idx child : Std.Usize} {c : descriptor.schema.Column}
    {state : RowsAndWork} {limit : Nat} {o : FieldReturns} {done : Unit}
    {items : alloc.vec.Vec ObjectEntry} (cap : MemberLimit method row c.name limit)
    (read : map row c child items.val limit state (FieldReport o)) (ok : o.1 = .Ok done) :
    AppliesRoute scalar map doc method row c idx state (.map child) (.Object items) (.Ok o.2) :=
  .map cap (reports_ok ok ▸ read)

private theorem map_applies_err {scalar : ScalarReading} {map : MapReading} {doc : json.Document}
    {method : descriptor.Method} {row idx child : Std.Usize} {c : descriptor.schema.Column}
    {state : RowsAndWork} {limit : Nat} {o : FieldReturns} {error : wire.DecodeError}
    {items : alloc.vec.Vec ObjectEntry} (cap : MemberLimit method row c.name limit)
    (read : map row c child items.val limit state (FieldReport o)) (err : o.1 = .Err error) :
    AppliesRoute scalar map doc method row c idx state (.map child) (.Object items) (.Err error) :=
  .map cap (reports_err err ▸ read)

private theorem kind_ne_eleven {k : Std.U8}
    (h : ¬ k = (⟨11, descriptor.register.Schema.resolve_field_path_loop.body._proof_1⟩ : Std.U8)) :
    k.val ≠ 11 := fun hk => h (UScalar.val_inj hk)

macro "member_reference" : tactic => `(tactic| (
  apply ChildType.reference
  case type => first | assumption | grind [→ continued, → broken]
  case named => assumption))

macro "member_scalar_array" : tactic => `(tactic| (
  apply RoutesMember.arrayScalar
  case repeated => assumption
  case kind => exact kind_ne_eleven (by assumption)))

macro "member_message_array" : tactic => `(tactic| (
  apply RoutesMember.arrayMessage
  case repeated => assumption
  case kind => grind [Primitives.uscalar_eq_iff]
  case child => member_reference
  case read => assumption
  case array => grind))

macro "member_map" : tactic => `(tactic| (
  apply RoutesMember.map
  case repeated => assumption
  case kind => grind [Primitives.uscalar_eq_iff]
  case child => member_reference
  case read => assumption
  case mapEntry => assumption))

set_option maxHeartbeats 4000000 in
theorem object_body_sound (scalar : ScalarReading) (map : MapReading)
    (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (doc : json.Document) (method : descriptor.Method)
    (row : Std.Usize) (msg : descriptor.schema.Message) (cap : Nat) (fits : cap < UScalarTy.Usize.size)
    (readScalar : ∀ c v, ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar schema c v ⦃⇓? r => ⌜scalar c v r⌝⦄)
    (readMap : MapSound schema doc map) :
    ObjectBodySound scalar map schema doc method row msg (ObjectLive doc cap) := by
  rintro ⟨iter, rows, work, fields, groups⟩ live
  have scalarStep c v :
      ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar
        ⟨schema.extension_package, schema.tags, schema.core_client, schema.files, schema.messages,
          schema.enums, schema.services, schema.extensions, schema.file_names, schema.symbols, schema.links, schema.annotators⟩ c v ⦃⇓? r => ⌜scalar c v r⌝⦄ := readScalar c v
  have arrayStep rs ws c child items limit :
      ⦃⌜True⌝⦄ request.json.decode_array_items
        ⟨schema.extension_package, schema.tags, schema.core_client, schema.files, schema.messages,
          schema.enums, schema.services, schema.extensions, schema.file_names, schema.symbols, schema.links, schema.annotators⟩ doc rs ws row c child items limit
      ⦃⇓? o => ⌜ArrayField scalar doc row c child items.val limit.val (rs, ws) (FieldReport o)⌝⦄ :=
    array_field_sound schema scalar doc readScalar rs ws row c child items limit
  have mapStep rs ws c child entries limit :
      ⦃⌜json.Value.Object entries ∈ doc.nodes.val⌝⦄ request.json.decode_map_entries
        ⟨schema.extension_package, schema.tags, schema.core_client, schema.files, schema.messages,
          schema.enums, schema.services, schema.extensions, schema.file_names, schema.symbols, schema.links, schema.annotators⟩ doc rs ws row c child entries limit
      ⦃⇓? o => ⌜map row c child entries.val limit.val (rs, ws) (FieldReport o)⌝⦄ :=
    readMap rs ws row c child entries limit
  have typeStep name :
      ⦃⌜True⌝⦄ request.json.message_id
        ⟨schema.extension_package, schema.tags, schema.core_client, schema.files, schema.messages,
          schema.enums, schema.services, schema.extensions, schema.file_names, schema.symbols, schema.links, schema.annotators⟩ name
      ⦃⇓ r => ⌜ResolvesMessage schema name r⌝⦄ := message_id_spec schema name
  have selectStep spelling :
      ⦃⌜True⌝⦄ request.json.resolve_column msg.fields.deref spelling
      ⦃⇓ r => ⌜ResolvesColumn msg.fields.val spelling r⌝⦄ := resolve_column_spec msg.fields.deref spelling
  have limitStep c : ⦃⌜True⌝⦄ request.Method.item_limit method row c
      ⦃⇓ r => ⌜MemberLimit method row c r.val⌝⦄ := item_limit_spec method row c
  unfold request.json.decode_object_fields_loop.body
  obtain ⟨⟨entry, rest⟩, iterated, empty, cons⟩ := total (next_spec iter) trivial
  rw [iterated, bind_ok]
  cases entry with
  | none =>
    refine partial_iff.mpr fun _ _ eq => ?_
    cases eq
    have h := empty rfl
    change ∃ seen : Seen, Walk (ObjectMember scalar map schema doc method row msg)
      iter.remaining (objectView (iter, rows, work, fields, groups)) (.Ok ⟨(rows, work), seen⟩)
    rw [h]
    exact ⟨⟨fields.val, groups.val⟩, .finished⟩
  | some entry =>
    let s : ObjectCursor := (iter, rows, work, fields, groups)
    have taken := cons entry rfl
    have sizes : fields.val.length + 1 < UScalarTy.Usize.size ∧
        groups.val.length + 1 < UScalarTy.Usize.size := by
      have ⟨n, g, _⟩ := live
      change fields.val.length + iter.remaining.length ≤ cap at n
      change groups.val.length + iter.remaining.length ≤ cap at g
      rw [taken] at n g
      simp only [List.length_cons] at n g
      omega
    obtain ⟨selection, lookup, resolved⟩ := total (selectStep entry.1) trivial
    simp only [lookup, bind_ok]
    cases resolved with
    | refused absent =>
      exact partial_iff.mpr fun _ _ eq => by
        cases eq
        exact refuses_member taken (.unknown absent)
    | @found i unique =>
      obtain ⟨col, colRead, _⟩ := unique.1
      have ci : ∃ v, doc.nodes.val[entry.2.val]? = some v := by
        have inside := live.2.2 entry (taken ▸ List.mem_cons_self)
        exact ⟨doc.nodes.val[entry.2.val], List.getElem?_eq_getElem inside⟩
      obtain ⟨v, valRead⟩ := ci
      have selected : Selected msg doc entry col v := ⟨⟨i.val, unique, colRead⟩, valRead⟩
      have decl := index_read colRead
      have value := index_read valRead
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, decl, value]
      obtain ⟨⟨present, seenFields, seenGroups⟩, executed, gate⟩ :=
        total (field_present_spec col v fields groups) sizes
      have growth := MemberPresence.growth gate
      simp only [executed, bind_ok]
      cases present with
      | Err err =>
        exact partial_iff.mpr fun _ _ eq => by
          cases eq
          exact refuses_member taken (.presenceFailure selected gate)
      | Ok yes =>
        cases yes with
        | false =>
          exact partial_iff.mpr fun _ _ eq => by
            cases eq
            exact next_member live taken growth.1 growth.2 (.unset selected gate)
        | true =>
          have rejects (err : wire.DecodeError) (rs ws) (read : RoutedValue scalar map schema doc method row col entry.2
              (rows, work) v (.Err err)) :
              ObjectStep scalar map schema doc method row msg (ObjectLive doc cap) s (.done (.Err err, rs, ws)) :=
            refuses_member taken (.valueFailure selected gate read)
          have keeps (rs ws) (read : RoutedValue scalar map schema doc method row col entry.2
              (rows, work) v (.Ok (rs, ws))) :
              ObjectStep scalar map schema doc method row msg (ObjectLive doc cap) s
                (.cont (rest, rs, ws, seenFields, seenGroups)) :=
            next_member live taken growth.1 growth.2 (.value selected gate read)
          mvcgen [-JsonLookup.item_limit_spec, -JsonLookup.message_id_spec, -JsonLookup.decode_scalar_spec,
            -JsonRows.push_field_spec, -Triple.add_spec, -Triple.sub_spec, -Triple.push_spec,
            -Triple.vec_index_spec, -Triple.vec_index_mut_spec, -Triple.slice_index_spec,
            limitStep, typeStep, arrayStep, mapStep, scalarStep, push_field_sound,
            add_any, sub_any, push_any, index_any, index_mut_any, at_any]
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
          all_goals try simp only [alloc.vec.Vec.deref_eq] at *
          all_goals try subst_vars
          all_goals first
            | exact List.mem_of_getElem? valRead
            | (apply rejects
               apply RoutedValue.untyped
               apply RoutesMember.unknown
               case kind => grind [Primitives.uscalar_eq_iff]
               case missing => exact .noName (by assumption))
            | (apply rejects
               apply RoutedValue.untyped
               apply RoutesMember.unknown
               case kind => grind [Primitives.uscalar_eq_iff]
               case missing => member_reference)
            | (apply keeps
               apply RoutedValue.typed
               case known =>
                 apply RoutesMember.scalar
                 case singular => grind
                 case kind => exact kind_ne_eleven (by assumption)
               case meaning =>
                 apply AppliesRoute.scalarRead
                 case edited => exact edits_row (by with_reducible assumption) (by with_reducible assumption)
                 case parsed => grind [→ continued])
            | (apply rejects
               apply RoutedValue.typed
               case known =>
                 apply RoutesMember.scalar
                 case singular => grind
                 case kind => exact kind_ne_eleven (by assumption)
               case meaning => apply AppliesRoute.scalarRefused; grind [→ broken])
            | (apply keeps
               apply RoutedValue.typed
               case meaning =>
                 apply AppliesRoute.message
                 constructor
                 · exact child_write (by assumption) (by with_reducible assumption) (by with_reducible assumption)
                 · assumption
               case known =>
                 apply RoutesMember.message
                 case singular => grind
                 case kind => grind [Primitives.uscalar_eq_iff]
                 case child => member_reference)
            | (apply keeps
               apply RoutedValue.typed
               case meaning =>
                 let result : FieldReturns := by assumption
                 apply array_applies_ok (o := result)
                 case read => assumption
                 case cap => assumption
                 case ok => first | assumption | grind [→ continued]
               case known => first | member_scalar_array | member_message_array)
            | (apply keeps
               apply RoutedValue.typed
               case meaning =>
                 let result : FieldReturns := by assumption
                 apply map_applies_ok (o := result)
                 case read => assumption
                 case cap => assumption
                 case ok => first | assumption | grind [→ continued]
               case known => member_map)
            | (apply rejects
               apply RoutedValue.typed
               case meaning =>
                 let result : FieldReturns := by assumption
                 apply array_applies_err (o := result)
                 case read => assumption
                 case cap => assumption
                 case err => grind [→ broken]
               case known => first | member_scalar_array | member_message_array)
            | (apply rejects
               apply RoutedValue.typed
               case meaning =>
                 let result : FieldReturns := by assumption
                 apply map_applies_err (o := result)
                 case read => assumption
                 case cap => assumption
                 case err => grind [→ broken]
               case known => member_map)
            | (apply rejects
               apply RoutedValue.typed
               case known => first | member_scalar_array | member_message_array
               case meaning => apply AppliesRoute.notArray; intro _ e; cases e)
            | (apply rejects
               apply RoutedValue.typed
               case known => member_map
               case meaning => apply AppliesRoute.notMap; intro _ e; cases e)

theorem object_fields_sound (scalar : ScalarReading) (map : MapReading) (schema : descriptor.schema.Schema) [NameTables.Indexed schema]
    (doc : json.Document) (method : descriptor.Method) (rows : alloc.vec.Vec request.Row)
    (work : alloc.vec.Vec request.json.Task) (message row : Std.Usize) (entries : Slice ObjectEntry)
    (msg : descriptor.schema.Message) (declared : schema.messages.val[message.val]? = some msg)
    (inside : ∀ e ∈ entries.val, e.2.val < doc.nodes.val.length)
    (readScalar : ∀ c v, ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar schema c v ⦃⇓? r => ⌜scalar c v r⌝⦄)
    (readMap : MapSound schema doc map) :
    ⦃⌜True⌝⦄ request.json.decode_object_fields schema method doc rows work message row entries
    ⦃⇓? o => ⌜ObjectFields scalar map schema doc method row msg entries.val
      ⟨(rows, work), ⟨[], []⟩⟩ (FieldReport o)⌝⦄ := by
  let state : ObjectCursor :=
    (⟨entries.val⟩, rows, work, alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Str)
  have start : ObjectLive doc entries.val.length state :=
    ⟨by simp [state], by simp [state], fun e he => inside e he⟩
  have walk := object_walk_sound scalar map schema doc method row msg _
    (object_body_sound scalar map schema doc method row msg entries.val.length entries.bound readScalar readMap)
    state start
  refine partial_iff.mpr fun _ o run => ?_
  unfold request.json.decode_object_fields at run
  rw [index_read declared, bind_ok] at run
  exact of_ok walk trivial run

theorem object_fields_iff (scalar : ScalarReading) (map : MapReading) (schema : descriptor.schema.Schema) [NameTables.Indexed schema]
    (doc : json.Document) (method : descriptor.Method) (rows : alloc.vec.Vec request.Row)
    (work : alloc.vec.Vec request.json.Task) (message row : Std.Usize) (entries : Slice ObjectEntry)
    (msg : descriptor.schema.Message) (declared : schema.messages.val[message.val]? = some msg)
    (inside : ∀ e ∈ entries.val, e.2.val < doc.nodes.val.length)
    (readScalar : ∀ c v, ⦃⌜v ∈ doc.nodes.val⌝⦄ request.json.decode_scalar schema c v ⦃⇓? r => ⌜scalar c v r⌝⦄)
    (readMap : MapSound schema doc map) (scalarUnique : ScalarDeterministic scalar)
    (mapUnique : MapDeterministic map)
    (returns : ⦃⌜True⌝⦄ request.json.decode_object_fields schema method doc rows work message row entries
      ⦃⇓ _ => ⌜True⌝⦄) (r : Answer RowsAndWork wire.DecodeError) :
    (∃ o, request.json.decode_object_fields schema method doc rows work message row entries = .ok o ∧
      FieldReport o = r) ↔
    ObjectFields scalar map schema doc method row msg entries.val ⟨(rows, work), ⟨[], []⟩⟩ r := by
  obtain ⟨actual, run, _⟩ := total returns trivial
  have checked := of_ok (object_fields_sound scalar map schema doc method rows work message row entries
    msg declared inside readScalar readMap) trivial run
  constructor
  · rintro ⟨other, execution, exactResult⟩
    have same := Result.ok.inj (run.symm.trans execution)
    subst other
    exact exactResult ▸ checked
  · intro expected
    exact ⟨actual, run, ObjectFields.unique scalarUnique mapUnique checked expected⟩

end AuthzProof.ProtoJson
