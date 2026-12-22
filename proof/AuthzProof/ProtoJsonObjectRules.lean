module
public import AuthzProof.ProtoJsonArrays
public import AuthzProof.ProtoJsonColumns

/-! The semantics of an ordinary ProtoJSON object, including the identity and
    presence of each member, field shape, and order of row writes. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.ProtoJson

abbrev ObjectEntry := Str × Std.Usize

abbrev MapReading :=
  Std.Usize → descriptor.schema.Column → Std.Usize → List ObjectEntry → Nat → RowsAndWork →
    Answer RowsAndWork wire.DecodeError → Prop

structure Seen where
  fields : List Std.U32
  groups : List Str

structure ObjectState where
  storage : RowsAndWork
  seen : Seen

inductive ChildType (schema : descriptor.schema.Schema) (c : descriptor.schema.Column) :
    Answer Std.Usize wire.DecodeError → Prop
  | noName (unnamed : c.type_name = none) : ChildType schema c (.Err .UnknownType)
  | reference {name r} (named : c.type_name = some name) (type : ResolvesMessage schema name r) :
      ChildType schema c r

inductive MemberRoute
  | scalar
  | child (msg : Std.Usize)
  | array (msg : Option Std.Usize)
  | map (entry : Std.Usize)

inductive RoutesMember (schema : descriptor.schema.Schema) (c : descriptor.schema.Column) :
    Answer MemberRoute wire.DecodeError → Prop
  | unknown {e} (kind : c.kind.val = 11) (missing : ChildType schema c (.Err e)) :
      RoutesMember schema c (.Err e)
  | scalar (singular : c.repeated = false) (kind : c.kind.val ≠ 11) :
      RoutesMember schema c (.Ok .scalar)
  | message {i} (singular : c.repeated = false) (kind : c.kind.val = 11)
      (child : ChildType schema c (.Ok i)) : RoutesMember schema c (.Ok (.child i))
  | arrayScalar (repeated : c.repeated = true) (kind : c.kind.val ≠ 11) :
      RoutesMember schema c (.Ok (.array none))
  | arrayMessage {i msg} (repeated : c.repeated = true) (kind : c.kind.val = 11)
      (child : ChildType schema c (.Ok i)) (read : schema.messages.val[i.val]? = some msg)
      (array : msg.map_entry = false) : RoutesMember schema c (.Ok (.array (some i)))
  | map {i msg} (repeated : c.repeated = true) (kind : c.kind.val = 11)
      (child : ChildType schema c (.Ok i)) (read : schema.messages.val[i.val]? = some msg)
      (mapEntry : msg.map_entry = true) : RoutesMember schema c (.Ok (.map i))

def MemberLimit (method : descriptor.Method) (row : Std.Usize) (name : Str) (limit : Nat) : Prop :=
  (IsBatchList method row name ∧ limit = 1000) ∨
    (¬ IsBatchList method row name ∧ limit = 10000)

inductive AppliesRoute (scalar : ScalarReading) (map : MapReading) (doc : json.Document)
    (method : descriptor.Method) (row : Std.Usize) (c : descriptor.schema.Column) (idx : Std.Usize)
    (s : RowsAndWork) : MemberRoute → json.Value → Answer RowsAndWork wire.DecodeError → Prop
  | scalarRefused {v e} (failure : scalar c v (.Err e)) :
      AppliesRoute scalar map doc method row c idx s .scalar v (.Err e)
  | scalarRead {v value pop} {rows : alloc.vec.Vec request.Row}
      (parsed : scalar c v (.Ok (value, pop)))
      (edited : EditsRow s.1.val row.val c value pop rows.val) :
      AppliesRoute scalar map doc method row c idx s .scalar v (.Ok (rows, s.2))
  | message {v child out} (scheduled : AddsChild s row c child idx out) :
      AppliesRoute scalar map doc method row c idx s (.child child) v (.Ok out)
  | array {child limit r} {items : alloc.vec.Vec Std.Usize} (limitAt : MemberLimit method row c.name limit)
      (read : ArrayField scalar doc row c child items.val limit s r) :
      AppliesRoute scalar map doc method row c idx s (.array child) (.Array items) r
  | notArray {child v} (wrong : ∀ items, v ≠ .Array items) :
      AppliesRoute scalar map doc method row c idx s (.array child) v (.Err .Malformed)
  | map {child limit r} {entries : alloc.vec.Vec ObjectEntry} (limitAt : MemberLimit method row c.name limit)
      (read : map row c child entries.val limit s r) :
      AppliesRoute scalar map doc method row c idx s (.map child) (.Object entries) r
  | notMap {child v} (wrong : ∀ entries, v ≠ .Object entries) :
      AppliesRoute scalar map doc method row c idx s (.map child) v (.Err .Malformed)

inductive RoutedValue (scalar : ScalarReading) (map : MapReading) (schema : descriptor.schema.Schema)
    (doc : json.Document) (method : descriptor.Method) (row : Std.Usize) (c : descriptor.schema.Column)
    (idx : Std.Usize) (s : RowsAndWork) (v : json.Value) :
    Answer RowsAndWork wire.DecodeError → Prop
  | untyped {err} (route : RoutesMember schema c (.Err err)) :
      RoutedValue scalar map schema doc method row c idx s v (.Err err)
  | typed {route r} (known : RoutesMember schema c (.Ok route))
      (meaning : AppliesRoute scalar map doc method row c idx s route v r) :
      RoutedValue scalar map schema doc method row c idx s v r

def Selected (msg : descriptor.schema.Message) (doc : json.Document) (entry : ObjectEntry)
    (column : descriptor.schema.Column) (value : json.Value) : Prop :=
  (∃ i, UniqueColumn msg.fields.val entry.1 i ∧ msg.fields.val[i]? = some column) ∧
    doc.nodes.val[entry.2.val]? = some value

inductive ObjectMember (scalar : ScalarReading) (map : MapReading) (schema : descriptor.schema.Schema)
    (doc : json.Document) (method : descriptor.Method) (row : Std.Usize) (msg : descriptor.schema.Message)
    (entry : ObjectEntry) (state : ObjectState) : Answer ObjectState wire.DecodeError → Prop
  | unknown (absent : ¬ ∃ i, UniqueColumn msg.fields.val entry.1 i) :
      ObjectMember scalar map schema doc method row msg entry state (.Err .Malformed)
  | presenceFailure {c v err fields groups} (chosen : Selected msg doc entry c v)
      (present : MemberPresence c v state.seen.fields state.seen.groups (.Err err) fields groups) :
      ObjectMember scalar map schema doc method row msg entry state (.Err err)
  | unset {c v fields groups} (chosen : Selected msg doc entry c v)
      (present : MemberPresence c v state.seen.fields state.seen.groups (.Ok false) fields groups) :
      ObjectMember scalar map schema doc method row msg entry state (.Ok ⟨state.storage, ⟨fields, groups⟩⟩)
  | valueFailure {c v err fields groups} (chosen : Selected msg doc entry c v)
      (present : MemberPresence c v state.seen.fields state.seen.groups (.Ok true) fields groups)
      (read : RoutedValue scalar map schema doc method row c entry.2 state.storage v (.Err err)) :
      ObjectMember scalar map schema doc method row msg entry state (.Err err)
  | value {c v next fields groups} (chosen : Selected msg doc entry c v)
      (present : MemberPresence c v state.seen.fields state.seen.groups (.Ok true) fields groups)
      (read : RoutedValue scalar map schema doc method row c entry.2 state.storage v (.Ok next)) :
      ObjectMember scalar map schema doc method row msg entry state (.Ok ⟨next, ⟨fields, groups⟩⟩)

/-- The seen sets belong to the object and are discarded when it finishes. -/
def ObjectFields (scalar : ScalarReading) (map : MapReading) (schema : descriptor.schema.Schema)
    (doc : json.Document) (method : descriptor.Method) (row : Std.Usize) (msg : descriptor.schema.Message)
    (entries : List ObjectEntry) (state : ObjectState) : Answer RowsAndWork wire.DecodeError → Prop
  | .Err err => Walk (ObjectMember scalar map schema doc method row msg) entries state (.Err err)
  | .Ok out => ∃ seen, Walk (ObjectMember scalar map schema doc method row msg) entries state (.Ok ⟨out, seen⟩)

def MapDeterministic (map : MapReading) : Prop :=
  ∀ row c child entries limit start a b, map row c child entries limit start a →
    map row c child entries limit start b → a = b

theorem ChildType.unique {schema c a b} (h : ChildType schema c a) (h' : ChildType schema c b) : a = b := by
  cases h <;> cases h' <;> grind [→ ResolvesMessage.unique]

theorem RoutesMember.unique {schema c a b} (h : RoutesMember schema c a)
    (h' : RoutesMember schema c b) : a = b := by
  cases h <;> cases h' <;> grind [→ ChildType.unique]

theorem MemberLimit.unique {method row name a b} (h : MemberLimit method row name a)
    (h' : MemberLimit method row name b) : a = b := by
  unfold MemberLimit at *
  grind

theorem AppliesRoute.unique {scalar map doc method row c idx s plan v a b}
    (scalarUnique : ScalarDeterministic scalar) (mapUnique : MapDeterministic map)
    (h : AppliesRoute scalar map doc method row c idx s plan v a)
    (h' : AppliesRoute scalar map doc method row c idx s plan v b) : a = b := by
  have arrays {child items limit state x y}
      (one : ArrayField scalar doc row c child items limit state x)
      (other : ArrayField scalar doc row c child items limit state y) : x = y :=
    one.unique scalarUnique other
  unfold ScalarDeterministic at scalarUnique
  unfold MapDeterministic at mapUnique
  cases h <;> cases h' <;> grind [→ MemberLimit.unique, → AddsChild.unique, → EditsRow.unique]

theorem RoutedValue.unique {scalar map schema doc method row c idx s v a b}
    (scalarUnique : ScalarDeterministic scalar) (mapUnique : MapDeterministic map)
    (h : RoutedValue scalar map schema doc method row c idx s v a)
    (h' : RoutedValue scalar map schema doc method row c idx s v b) : a = b := by
  have payload {route x y} (one : AppliesRoute scalar map doc method row c idx s route v x)
      (other : AppliesRoute scalar map doc method row c idx s route v y) : x = y :=
    one.unique scalarUnique mapUnique other
  cases h <;> cases h' <;> grind [→ RoutesMember.unique]

theorem Selected.unique {msg doc entry c c' v v'}
    (h : Selected msg doc entry c v) (h' : Selected msg doc entry c' v') : c = c' ∧ v = v' := by
  obtain ⟨⟨i, first, read⟩, node⟩ := h
  obtain ⟨⟨j, first', read'⟩, node'⟩ := h'
  have indexEq := first.2 j first'.1
  subst j
  exact ⟨Option.some.inj (read.symm.trans read'), Option.some.inj (node.symm.trans node')⟩

theorem Selected.exists_column {msg doc entry c v} (h : Selected msg doc entry c v) :
    ∃ i, UniqueColumn msg.fields.val entry.1 i := by
  obtain ⟨⟨i, first, _⟩, _⟩ := h
  exact ⟨i, first⟩

set_option maxHeartbeats 2000000 in
theorem ObjectMember.unique {scalar map schema doc method row msg entry state a b}
    (scalarUnique : ScalarDeterministic scalar) (mapUnique : MapDeterministic map)
    (h : ObjectMember scalar map schema doc method row msg entry state a)
    (h' : ObjectMember scalar map schema doc method row msg entry state b) : a = b := by
  have payload {c v x y} (one : RoutedValue scalar map schema doc method row c entry.2 state.storage v x)
      (other : RoutedValue scalar map schema doc method row c entry.2 state.storage v y) : x = y :=
    one.unique scalarUnique mapUnique other
  cases h <;> cases h' <;>
    grind [→ Selected.unique, → Selected.exists_column, → MemberPresence.unique]

theorem ObjectFields.unique {scalar map schema doc method row msg entries state a b}
    (scalarUnique : ScalarDeterministic scalar) (mapUnique : MapDeterministic map)
    (h : ObjectFields scalar map schema doc method row msg entries state a)
    (h' : ObjectFields scalar map schema doc method row msg entries state b) : a = b := by
  have deterministic := fun entry state a b =>
    @ObjectMember.unique scalar map schema doc method row msg entry state a b scalarUnique mapUnique
  have uniq {first second}
      (one : Walk (ObjectMember scalar map schema doc method row msg) entries state first)
      (other : Walk (ObjectMember scalar map schema doc method row msg) entries state second) :
      first = second := Walk.unique deterministic one other
  cases a <;> cases b <;> dsimp only [ObjectFields] at h h'
  · obtain ⟨seen, one⟩ := h
    obtain ⟨seen', other⟩ := h'
    have eq := core.result.Result.Ok.inj (uniq one other)
    exact congrArg core.result.Result.Ok (congrArg ObjectState.storage eq)
  · obtain ⟨_, one⟩ := h
    cases uniq one h'
  · obtain ⟨_, other⟩ := h'
    cases uniq h other
  · cases uniq h h'
    rfl

end AuthzProof.ProtoJson
