module
public import AuthzProof.ContextJsonFields

/-! Scopes and anchors in ProtoJSON (§4.1): an object that sets exactly one arm.
    Setting two is malformed. Setting none, or a name that is no resource name,
    is an error of its own context. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextJson
open Triple ContextWire

/-- One text and the name it spells. -/
def NameAt (doc : json.Document) (i : Std.Usize) (make : name.Name → context.Scope) : Answer context.Scope → Prop :=
  Then (Text doc i) fun t => NamedScope t make

/-- The service root is an empty object. -/
def RootAt (doc : json.Document) (i : Std.Usize) : Answer context.Scope → Prop :=
  Then (Pairs_ doc i) fun pairs r => r = if pairs.val = [] then .Ok .Root else .Err .MalformedWire

/-- The one arm that is set. -/
def Arm (doc : json.Document) : Option Std.Usize → Option Std.Usize → Option Std.Usize → Answer context.Scope → Prop
  | none, none, none => (· = .Err .InvalidContext)
  | some i, none, none => RootAt doc i
  | none, some i, none => NameAt doc i .Resource
  | none, none, some i => NameAt doc i .Collection
  | _, _, _ => (· = .Err .MalformedWire)

def ScopeAt (doc : json.Document) (i : Std.Usize) : Answer context.Scope → Prop :=
  Then (Pairs_ doc i) fun pairs =>
    Then (Field doc pairs.val (bytes% "serviceRoot").val (bytes% "service_root").val) fun root =>
    Then (Field doc pairs.val (bytes% "resource").val (bytes% "resource").val) fun resource =>
    Then (Field doc pairs.val (bytes% "collection").val (bytes% "collection").val) fun collection =>
    Arm doc root resource collection

theorem sole_name_at (doc i make) : Sole (NameAt doc i make) := (sole_text _ _).stage fun _ => sole_named _ _
theorem sole_root_at (doc i) : Sole (RootAt doc i) := (sole_pairs _ _).stage fun _ => sole_eq _

theorem sole_arm_at (doc a b c) : Sole (Arm doc a b c) := by
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    first | exact sole_eq _ | exact sole_root_at _ _ | exact sole_name_at _ _ _

theorem sole_scope_at (doc i) : Sole (ScopeAt doc i) :=
  (sole_pairs _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ => (sole_field _ _ _ _).stage fun _ =>
    (sole_field _ _ _ _).stage fun _ => sole_arm_at _ _ _ _

/-- A name read from the text of a node. -/
private theorem name_at_total {doc : json.Document} (sound : Sound doc) {i} (h : Here doc i) (resource : Bool) : Runs1 (do
    let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes i
    let r ← context.codec.json_text v
    match ← core.result.Result.Insts.CoreOpsTry.branch r with
    | .Continue t =>
      let s ← alloc.string.String.deref t
      match ← name.Name.parse s with
      | .Ok n =>
        let made ← context.codec.make_scope resource n
        .ok (.Ok made)
      | .Err _ => .ok (.Err .InvalidContext)
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual context.Scope (core.convert.FromSame context.ContextError) residual)
    (NameAt doc i (armScope resource)) := by
  obtain ⟨v, a⟩ := h.at_
  rw [a.index, bind_ok]
  cases v with
  | String t =>
    refine stage_ok (a := t) a ?_
    obtain ⟨r, run, law⟩ := NameParse.parse_total t (sound.valid a)
    simp only [context.codec.json_text, core.result.Result.Insts.CoreOpsTry.branch, alloc.string.String.deref,
      alloc.string.String.as_str, bind_ok, run]
    cases r with
    | Err e =>
      refine ⟨.Err .InvalidContext, rfl, rfl, ?_⟩
      rintro ⟨n, h⟩
      cases NameParse.Meaning.unique (a := .Err e) (b := .Ok n) law h
    | Ok n => exact ⟨.Ok (armScope resource n), by cases resource <;> rfl, n, law, rfl⟩
  | Null | Bool _ | Number _ | Object _ | Array _ =>
    exact stage_err (e := .MalformedWire) ⟨rfl, fun ⟨_, b⟩ => by cases a.unique b⟩ rfl

private theorem root_at_total {doc : json.Document} {i} (h : Here doc i) : Runs1 (do
    let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes i
    let r ← context.codec.obj_pairs v
    match ← core.result.Result.Insts.CoreOpsTry.branch r with
    | .Continue pairs =>
      let b ← core.slice.Slice.is_empty pairs
      if b then .ok (.Ok context.Scope.Root) else .ok (.Err .MalformedWire)
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual context.Scope (core.convert.FromSame context.ContextError) residual)
    (RootAt doc i) := by
  obtain ⟨v, a⟩ := h.at_
  rw [a.index, bind_ok]
  cases v with
  | Object pairs =>
    refine stage_ok (a := pairs) a ?_
    simp only [context.codec.obj_pairs, core.result.Result.Insts.CoreOpsTry.branch, Vec.deref_eq, bind_ok]
    by_cases none_ : pairs.val = []
    · exact ⟨.Ok .Root, by simp [core.slice.Slice.is_empty, none_], by rw [ite_eq_left none_]⟩
    · exact ⟨.Err .MalformedWire, by simp [core.slice.Slice.is_empty, none_], by rw [ite_eq_right none_]⟩
  | Null | Bool _ | Number _ | String _ | Array _ =>
    exact stage_err (e := .MalformedWire) ⟨rfl, fun ⟨_, b⟩ => by cases a.unique b⟩ rfl

/-- Read the pairs of an object and go on, as every message does first. -/
theorem object_stage {doc : json.Document} {i} {β : Type} {next : Slice (Str × Std.Usize) → Answer β → Prop} (h : Here doc i)
    {k : Answer (Slice (Str × Std.Usize)) → Result (Answer β)}
    (ok : ∀ pairs, At doc i (.Object pairs) → Runs1 (k (.Ok pairs)) (next pairs)) (err : ∀ e, k (.Err e) = .ok (.Err e)) :
    Runs1 (do
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes i
      let r ← context.codec.obj_pairs v
      k r) (Then (Pairs_ doc i) next) := by
  obtain ⟨r, run, law⟩ := pairs_total h
  obtain ⟨v, a⟩ := h.at_
  rw [a.index, bind_ok] at run ⊢
  rw [run, bind_ok]
  cases r with
  | Ok a => exact stage_ok law (ok a law)
  | Err e => exact stage_err law (err e)

theorem scope_at_total {doc : json.Document} (sound : Sound doc) {i} (h : Here doc i) :
    Runs1 (context.codec.parse_scope_json doc i) (ScopeAt doc i) := by
  unfold context.codec.parse_scope_json
  refine object_stage h (fun pairs a => ?_) (fun _ => rfl)
  have led := sound.led a
  refine stage_bind (field_total doc pairs _ _ led) (fun root f => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun resource g => ?_) (fun _ => rfl)
  refine stage_bind (field_total doc pairs _ _ led) (fun collection k => ?_) (fun _ => rfl)
  have f := f.inside led; have g := g.inside led; have k := k.inside led
  cases root with
  | none => cases resource with
    | none => cases collection with
      | none => exact ⟨_, rfl, rfl⟩
      | some i => exact name_at_total sound (k i rfl) false
    | some i => cases collection with
      | none => exact name_at_total sound (g i rfl) true
      | some _ => exact ⟨_, rfl, rfl⟩
  | some i => cases resource with
    | none => cases collection with
      | none => exact root_at_total (f i rfl)
      | some _ => exact ⟨_, rfl, rfl⟩
    | some _ => exact ⟨_, rfl, rfl⟩

/-! ## Anchors -/

/-- An anchor is a scope without the collection arm. -/
def AnchorAt (doc : json.Document) (i : Std.Usize) : Answer name.Name → Prop :=
  Then (ScopeAt doc i) fun s r => r = match s with
    | .Root => .Ok rootName
    | .Resource n => .Ok n
    | .Collection _ => .Err .InvalidContext

theorem sole_anchor_at (doc i) : Sole (AnchorAt doc i) := (sole_scope_at _ _).stage fun _ => sole_eq _

theorem anchor_at_total {doc : json.Document} (sound : Sound doc) {i} (h : Here doc i) :
    Runs1 (context.codec.parse_anchor_json doc i) (AnchorAt doc i) := by
  unfold context.codec.parse_anchor_json
  refine stage_bind (scope_at_total sound h) (fun s _ => ?_) (fun _ => rfl)
  cases s <;> exact ⟨_, rfl, rfl⟩

/-- A repeated field whose items are each read alone, as the callers of the loops use it. -/
theorem list_stage {β γ : Type} {items : Slice Std.Usize} {read : Std.Usize → Answer β → Prop} {p : Result (Answer Unit × Vec β)}
    (filled : Runs1 p (Filled read items.val))
    {k : Answer Unit × Vec β → Result (Answer γ)} {next : Vec β → Answer γ → Prop}
    (ok : ∀ all, Each read items.val (.Ok all) → Runs1 (k (.Ok (), all)) (next all)) (err : ∀ e all, k (.Err e, all) = .ok (.Err e)) :
    Runs1 (p >>= k) (Then (Each read items.val) next) := by
  obtain ⟨⟨r, acc⟩, run, all, law, same⟩ := filled
  rw [run, bind_ok]
  cases all with
  | Ok all => cases same; exact stage_ok law (ok _ law)
  | Err e => cases same; exact stage_err law (err e _)

theorem anchors_filled {doc : json.Document} (sound : Sound doc) (items : Slice Std.Usize) (inside : ∀ i ∈ items.val, Here doc i) :
    Runs1 (context.codec.parse_anchors_json doc items (Vec.new _)) (Filled (AnchorAt doc) items.val) := by
  unfold context.codec.parse_anchors_json context.codec.parse_anchors_json_loop
  rw [core.slice.Slice.iter, bind_ok]
  change Runs1 (loop (fun s : Iter Std.Usize × Vec name.Name => context.codec.parse_anchors_json_loop.body doc s.1 s.2) (⟨items.val⟩, Vec.new _)) _
  refine fill_total items (context.codec.parse_anchor_json doc) (fun i m => anchor_at_total sound (inside i m))
    (body := fun s => context.codec.parse_anchors_json_loop.body doc s.1 s.2) (fun _ => rfl) (fun i rest acc => ?_)
  simp only [context.codec.parse_anchors_json_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
  refine congrArg _ (funext fun r => ?_)
  cases r <;> rfl

theorem holes_filled {doc : json.Document} (sound : Sound doc) (items : Slice Std.Usize) (inside : ∀ i ∈ items.val, Here doc i) :
    Runs1 (context.codec.parse_holes_json doc items (Vec.new _)) (Filled (ScopeAt doc) items.val) := by
  unfold context.codec.parse_holes_json context.codec.parse_holes_json_loop
  rw [core.slice.Slice.iter, bind_ok]
  change Runs1 (loop (fun s : Iter Std.Usize × Vec context.Scope => context.codec.parse_holes_json_loop.body doc s.1 s.2) (⟨items.val⟩, Vec.new _)) _
  refine fill_total items (context.codec.parse_scope_json doc) (fun i m => scope_at_total sound (inside i m))
    (body := fun s => context.codec.parse_holes_json_loop.body doc s.1 s.2) (fun _ => rfl) (fun i rest acc => ?_)
  simp only [context.codec.parse_holes_json_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
  refine congrArg _ (funext fun r => ?_)
  cases r <;> rfl

end AuthzProof.ContextJson
