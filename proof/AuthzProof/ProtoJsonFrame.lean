module
public import AuthzProof.ProtoJsonOrdinaryTask
public import AuthzProof.ProtoJsonMapExact

/-! Work already queued has no effect on how an object is read: reading with an empty queue gives the same
    rows, the same refusal, and exactly the tasks that would have been appended. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.ProtoJson

/-- `s` is `s'` with `work` queued in front. -/
def Ahead (work : List request.json.Task) (s s' : RowsAndWork) : Prop :=
  s.1 = s'.1 ∧ s.2.val = work ++ s'.2.val

/-- Both refuse alike, or both succeed with related results. -/
inductive Alike {σ ε : Type} (related : σ → σ → Prop) : Answer σ ε → Answer σ ε → Prop
  | ok {a b} (h : related a b) : Alike related (.Ok a) (.Ok b)
  | err (e) : Alike related (.Err e) (.Err e)

theorem Walk.alike {α σ ε : Type} {visit : α → σ → Answer σ ε → Prop} (related : σ → σ → Prop)
    (step : ∀ a s s' r, related s s' → visit a s r → ∃ r', Alike related r r' ∧ visit a s' r')
    {items s r} (walk : Walk visit items s r) :
    ∀ s', related s s' → ∃ r', Alike related r r' ∧ Walk visit items s' r' := by
  induction walk with
  | finished => exact fun s' same => ⟨_, .ok same, .finished⟩
  | refused here =>
    intro s' same
    obtain ⟨_, like, here'⟩ := step _ _ _ _ same here
    cases like
    exact ⟨_, .err _, .refused here'⟩
  | continued here _ ih =>
    intro s' same
    obtain ⟨_, like, here'⟩ := step _ _ _ _ same here
    cases like with
    | ok next =>
      obtain ⟨r', like', later⟩ := ih _ next
      exact ⟨r', like', .continued here' later⟩

variable {work : List request.json.Task}

theorem AddsChild.alike {s s' row c child node next} (same : Ahead work s s')
    (h : AddsChild s row c child node next) : ∃ next', Ahead work next next' ∧ AddsChild s' row c child node next' := by
  obtain ⟨rows, queue⟩ := s
  obtain ⟨rows', queue'⟩ := s'
  obtain ⟨eq, front⟩ := same
  dsimp only at eq front
  subst eq
  obtain ⟨edited, queued⟩ := h
  have room := next.2.bound
  have fits : (queue'.val ++ [(⟨child, rows.len, node⟩ : request.json.Task)]).length < UScalarTy.Usize.size := by
    dsimp only at queued
    rw [queued, front] at room
    simp at room ⊢
    omega
  exact ⟨(next.1, ⟨_, fits⟩), ⟨rfl, by dsimp only at queued ⊢; rw [queued, front, List.append_assoc]⟩, edited, rfl⟩

theorem ArrayElement.alike {scalar doc row c child idx s s' r} (same : Ahead work s s')
    (h : ArrayElement scalar doc row c child idx s r) :
    ∃ r', Alike (Ahead work) r r' ∧ ArrayElement scalar doc row c child idx s' r' := by
  cases h with
  | ignoredNull read invalid => exact ⟨_, .err _, .ignoredNull read invalid⟩
  | invalidScalar read present plain bad => exact ⟨_, .err _, .invalidScalar read present plain bad⟩
  | scalarValue read present plain good written =>
    exact ⟨.Ok (_, s'.2), .ok ⟨rfl, same.2⟩, .scalarValue read present plain good (same.1 ▸ written)⟩
  | message read present target linked =>
    obtain ⟨_, ahead, linked'⟩ := linked.alike same
    exact ⟨_, .ok ahead, .message read present target linked'⟩

theorem ArrayField.alike {scalar doc row c child items limit s s' r} (same : Ahead work s s')
    (h : ArrayField scalar doc row c child items limit s r) :
    ∃ r', Alike (Ahead work) r r' ∧ ArrayField scalar doc row c child items limit s' r' := by
  cases h with
  | limit over => exact ⟨_, .err _, .limit over⟩
  | elements fits all =>
    obtain ⟨r', like, all'⟩ := Walk.alike (Ahead work) (visit := ArrayElement scalar doc row c child)
      (fun _ _ _ _ same h => ArrayElement.alike same h) all _ same
    exact ⟨r', like, .elements fits all'⟩

def MapAlike (map : MapReading) : Prop :=
  ∀ work row c child entries limit s s' r, Ahead work s s' → map row c child entries limit s r →
    ∃ r', Alike (Ahead work) r r' ∧ map row c child entries limit s' r'

theorem MapEntry.alike {integer scalar schema doc row c keyed valued entry s s' r} (same : Ahead work s s')
    (h : MapEntry integer scalar schema doc row c keyed valued entry s r) :
    ∃ r', Alike (Ahead work) r r' ∧ MapEntry integer scalar schema doc row c keyed valued entry s' r' := by
  cases h with
  | badKey key => exact ⟨_, .err _, .badKey key⟩
  | nullValue key read invalid => exact ⟨_, .err _, .nullValue key read invalid⟩
  | untyped key read present kind type => exact ⟨_, .err _, .untyped key read present kind type⟩
  | badScalar key read present kind parsed => exact ⟨_, .err _, .badScalar key read present kind parsed⟩
  | @message _ _ _ named _ _ _ key read present kind type name fill link =>
    obtain ⟨⟨_, queue'⟩, ⟨eq, ahead⟩, fill'⟩ := AddsChild.alike (work := work) (s := (named, s.2)) (s' := (named, s'.2)) ⟨rfl, same.2⟩ fill
    dsimp only at eq ahead
    subst eq
    exact ⟨.Ok (_, queue'), .ok ⟨rfl, ahead⟩, .message key read present kind type (same.1 ▸ name) (same.1 ▸ fill') (same.1 ▸ link)⟩
  | scalar key read present kind parsed name fill link =>
    exact ⟨.Ok (_, s'.2), .ok ⟨rfl, same.2⟩,
      .scalar key read present kind parsed (same.1 ▸ name) (same.1 ▸ fill) (same.1 ▸ link)⟩

theorem map_alike {integer scalar schema doc} : MapAlike (MapField integer scalar schema doc) := by
  intro work row c child entries limit s s' r same h
  cases h with
  | limit over => exact ⟨_, .err _, .limit over⟩
  | undeclared fits type missing => exact ⟨_, .err _, .undeclared fits type missing⟩
  | entries fits type key value all =>
    obtain ⟨r', like, all'⟩ := Walk.alike (Ahead work) (visit := MapEntry integer scalar schema doc row c _ _)
      (fun _ _ _ _ same h => MapEntry.alike same h) all _ same
    exact ⟨r', like, .entries fits type key value all'⟩

theorem AppliesRoute.alike {scalar map doc method row c idx s s' route v r} (maps : MapAlike map)
    (same : Ahead work s s') (h : AppliesRoute scalar map doc method row c idx s route v r) :
    ∃ r', Alike (Ahead work) r r' ∧ AppliesRoute scalar map doc method row c idx s' route v r' := by
  cases h with
  | scalarRefused failure => exact ⟨_, .err _, .scalarRefused failure⟩
  | scalarRead parsed edited => exact ⟨.Ok (_, s'.2), .ok ⟨rfl, same.2⟩, .scalarRead parsed (same.1 ▸ edited)⟩
  | message scheduled =>
    obtain ⟨_, ahead, scheduled'⟩ := scheduled.alike same
    exact ⟨_, .ok ahead, .message scheduled'⟩
  | array limitAt read =>
    obtain ⟨r', like, read'⟩ := read.alike same
    exact ⟨r', like, .array limitAt read'⟩
  | notArray wrong => exact ⟨_, .err _, .notArray wrong⟩
  | map limitAt read =>
    obtain ⟨r', like, read'⟩ := maps _ _ _ _ _ _ _ _ _ same read
    exact ⟨r', like, .map limitAt read'⟩
  | notMap wrong => exact ⟨_, .err _, .notMap wrong⟩

theorem RoutedValue.alike {scalar map schema doc method row c idx s s' v r} (maps : MapAlike map)
    (same : Ahead work s s') (h : RoutedValue scalar map schema doc method row c idx s v r) :
    ∃ r', Alike (Ahead work) r r' ∧ RoutedValue scalar map schema doc method row c idx s' v r' := by
  cases h with
  | untyped route => exact ⟨_, .err _, .untyped route⟩
  | typed known meaning =>
    obtain ⟨r', like, meaning'⟩ := meaning.alike maps same
    exact ⟨r', like, .typed known meaning'⟩

def SameMembers (work : List request.json.Task) (s s' : ObjectState) : Prop :=
  Ahead work s.storage s'.storage ∧ s.seen = s'.seen

theorem ObjectMember.alike {scalar map schema doc method row msg entry s s' r} (maps : MapAlike map)
    (same : SameMembers work s s') (h : ObjectMember scalar map schema doc method row msg entry s r) :
    ∃ r', Alike (SameMembers work) r r' ∧ ObjectMember scalar map schema doc method row msg entry s' r' := by
  obtain ⟨storage, seen⟩ := s
  obtain ⟨storage', seen'⟩ := s'
  obtain ⟨ahead, eq⟩ := same
  dsimp only at ahead eq
  subst eq
  cases h with
  | unknown absent => exact ⟨_, .err _, .unknown absent⟩
  | presenceFailure chosen present => exact ⟨_, .err _, .presenceFailure chosen present⟩
  | unset chosen present => exact ⟨.Ok ⟨storage', _⟩, .ok ⟨ahead, rfl⟩, .unset (state := ⟨storage', seen⟩) chosen present⟩
  | valueFailure chosen present read =>
    obtain ⟨_, like, read'⟩ := read.alike maps ahead
    cases like
    exact ⟨_, .err _, .valueFailure chosen present read'⟩
  | value chosen present read =>
    obtain ⟨_, like, read'⟩ := read.alike maps ahead
    cases like with
    | @ok _ next' next => exact ⟨.Ok ⟨next', _⟩, .ok ⟨next, rfl⟩, .value (state := ⟨storage', seen⟩) chosen present read'⟩

theorem ObjectFields.alike {scalar map schema doc method row msg entries s s' seen r} (maps : MapAlike map)
    (same : Ahead work s s') (h : ObjectFields scalar map schema doc method row msg entries ⟨s, seen⟩ r) :
    ∃ r', Alike (Ahead work) r r' ∧ ObjectFields scalar map schema doc method row msg entries ⟨s', seen⟩ r' := by
  have step := fun a s s' r => @ObjectMember.alike work scalar map schema doc method row msg a s s' r maps
  cases r with
  | Err e =>
    obtain ⟨_, like, walk⟩ := Walk.alike (SameMembers work) step h ⟨s', seen⟩ ⟨same, rfl⟩
    cases like
    exact ⟨_, .err _, walk⟩
  | Ok out =>
    obtain ⟨last, walk⟩ := h
    obtain ⟨_, like, walk'⟩ := Walk.alike (SameMembers work) step walk ⟨s', seen⟩ ⟨same, rfl⟩
    cases like with
    | ok next => exact ⟨_, .ok next.1, _, walk'⟩

theorem OrdinaryValue.alike {scalar map schema doc method row msg s s' v r} (maps : MapAlike map)
    (same : Ahead work s s') (h : OrdinaryValue scalar map schema doc method row msg s v r) :
    ∃ r', Alike (Ahead work) r r' ∧ OrdinaryValue scalar map schema doc method row msg s' v r' := by
  cases h with
  | object members =>
    obtain ⟨r', like, members'⟩ := members.alike maps same
    exact ⟨r', like, .object members'⟩
  | wrongShape wrong => exact ⟨_, .err _, .wrongShape wrong⟩

end AuthzProof.ProtoJson
