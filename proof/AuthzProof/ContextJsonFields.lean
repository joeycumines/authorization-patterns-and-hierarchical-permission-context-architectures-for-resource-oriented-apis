module
public import AuthzProof.ContextWireContexts
public import AuthzProof.ContextWireKeys
public import AuthzProof.Prefix
public import AuthzProof.RawJsonBody

/-! Reading one field of a ProtoJSON object (§§4.1, 4.4). A field has two
    spellings, `null` is absence, and naming one field twice is malformed.
    Names no field has are ignored. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextJson
open Triple ContextWire

/-- Bytes spelled as text. -/
syntax:max "bytes%" str : term
macro_rules
  | `(bytes% $text) => do
    let list := text.getString.toUTF8.data.map fun b => Lean.Syntax.mkNumLit (toString b.toNat)
    `((Str.ofBytes [$list,*]).bytes)

/-- A parsed document: every node comes after the nodes it contains, and every text is text. -/
structure Sound (doc : json.Document) : Prop where
  grounded : JsonParse.Grounded doc.nodes.val
  root : doc.root.val < doc.nodes.val.length
  text : ∀ t, json.Value.String t ∈ doc.nodes.val → Utf8Valid t.bytes.val
  light : ∀ v ∈ doc.nodes.val, JsonParse.own v ≤ 8388608
  few : ∀ items, json.Value.Array items ∈ doc.nodes.val → items.val.length ≤ 4194304

/-- What every node the grammar makes satisfies. -/
private def Made (limit : Nat) (ns : List json.Value) : Prop :=
  (∀ t, json.Value.String t ∈ ns → Utf8Valid t.bytes.val) ∧ ∀ items, json.Value.Array items ∈ ns → items.val.length ≤ limit

private def Part.short (limit : Nat) : JsonRules.Part → Prop
  | .items xs => xs.val.length ≤ limit
  | _ => True

private theorem Made.push {limit ns} {v : json.Value} (h : Made limit ns) (t : ∀ t, v = .String t → Utf8Valid t.bytes.val)
    (a : ∀ items, v = .Array items → items.val.length ≤ limit) : Made limit (ns ++ [v]) := by
  refine ⟨fun s m => ?_, fun s m => ?_⟩ <;> rcases List.mem_append.mp m with m | m
  · exact h.1 s m
  · exact t s (List.mem_singleton.mp m).symm
  · exact h.2 s m
  · exact a s (List.mem_singleton.mp m).symm

private theorem parsed_made {limit part d l before rest after} (h : JsonRules.Parse limit part d l before rest after) :
    Part.short limit part → Made limit before → Made limit after := by
  induction h with
  | leaf l => intro _ m; refine m.push ?_ ?_ <;> rintro x rfl <;> cases l
              rename_i q; obtain ⟨_, _, _, _, _, valid⟩ := q; exact valid
  | noItems => intro _ m; exact m.push (fun _ h => by cases h) (fun _ h => by cases h; exact Nat.zero_le _)
  | items _ _ pos _ _ _ one _ first rest =>
    intro _ m; exact rest (by rw [Part.short, one]; exact pos) (first trivial m)
  | lastItem => intro s m; exact m.push (fun _ h => by cases h) (fun _ h => by cases h; exact s)
  | nextItem _ _ room _ _ grown _ first rest =>
    intro _ m; exact rest (by rw [Part.short, grown, List.length_append]; exact room) (first trivial m)
  | noMembers | lastMember => intro _ m; exact m.push (fun _ h => by cases h) (fun _ h => by cases h)
  | members _ _ _ _ _ _ _ first rest => intro _ m; exact rest trivial (first trivial m)
  | nextMember _ _ _ _ _ _ _ _ first rest => intro _ m; exact rest trivial (first trivial m)

/-- Every document the parser accepts is sound. -/
theorem Sound.of_reads {bytes : Slice Std.U8} {doc} (h : JsonRules.Reads (JsonRules.arrayLimit true) bytes.val doc) : Sound doc := by
  obtain ⟨r, run, law⟩ := total (JsonParse.parse_spec bytes true) trivial
  rw [(JsonRules.parse_ok_iff bytes true doc).mpr h] at run
  obtain ⟨size, bounded⟩ := law doc (Result.ok.inj run).symm
  obtain ⟨_, _, _, made, _, _⟩ := h
  have made := parsed_made made trivial ⟨by simp, by simp⟩
  exact ⟨bounded.grounded, bounded.root, made.1, fun v m => by have := bounded.each v m; omega, made.2⟩

/-- The node an index stands for. -/
def At (doc : json.Document) (i : Std.Usize) (v : json.Value) : Prop := doc.nodes.val[i.val]? = some v

theorem At.unique {doc i v w} (a : At doc i v) (b : At doc i w) : v = w := Option.some.inj (a.symm.trans b)

theorem At.index {doc i v} (a : At doc i v) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes i = .ok v := by
  exact SchemaRules.index_known a

/-- An index within the document. -/
def Here (doc : json.Document) (i : Std.Usize) : Prop := i.val < doc.nodes.val.length

theorem Here.at_ {doc i} (h : Here doc i) : ∃ v, At doc i v := ⟨_, List.getElem?_eq_getElem h⟩

theorem Sound.kids {doc} (s : Sound doc) {i v} (a : At doc i v) : ∀ c ∈ JsonParse.kids v, c < doc.nodes.val.length := fun c m => by
  have := s.grounded _ _ a c m
  have := (List.getElem?_eq_some_iff.mp a).1
  omega

abbrev Pairs := List (Str × Std.Usize)

/-- The pairs of an object lead to nodes. -/
def Led (doc : json.Document) (pairs : Pairs) : Prop := ∀ p ∈ pairs, Here doc p.2

theorem Sound.led {doc} (s : Sound doc) {i} {pairs : Vec (Str × Std.Usize)} (a : At doc i (.Object pairs)) :
    Led doc pairs.val := fun p m => s.kids a p.2.val (List.mem_map.mpr ⟨p, m, rfl⟩)

theorem Sound.items {doc} (s : Sound doc) {i} {items : Vec Std.Usize} (a : At doc i (.Array items)) :
    ∀ j ∈ items.val, Here doc j := fun j m => s.kids a j.val (List.mem_map.mpr ⟨j, m, rfl⟩)

theorem Sound.valid {doc} (s : Sound doc) {i t} (a : At doc i (.String t)) : Utf8Valid t.bytes.val :=
  s.text t (List.mem_of_getElem? a)

/-! ## Finding a field -/

def isNull (doc : json.Document) (i : Std.Usize) : Bool := match doc.nodes.val[i.val]? with
  | some .Null => true
  | _ => false

/-- The nodes under either spelling of a field. -/
def named (camel snake : List Std.U8) (pairs : Pairs) : List Std.Usize :=
  (pairs.filter fun p => decide (p.1.bytes.val = camel) || decide (p.1.bytes.val = snake)).map (·.2)

/-- The value of a field, if it has one. -/
def Field (doc : json.Document) (pairs : Pairs) (camel snake : List Std.U8) : Answer (Option Std.Usize) → Prop
  | .Ok o => (named camel snake pairs).length ≤ 1 ∧ o = (named camel snake pairs).find? (fun i => !isNull doc i)
  | .Err e => e = .MalformedWire ∧ 1 < (named camel snake pairs).length

theorem sole_field (doc pairs camel snake) : Sole (Field doc pairs camel snake) := by
  intro a b h g
  cases a <;> cases b
  · exact congrArg _ (h.2.trans g.2.symm)
  · have := h.1; have := g.2; omega
  · have := h.2; have := g.1; omega
  · exact congrArg _ (h.1.trans g.1.symm)

theorem null_runs {doc i} (h : Here doc i) : context.codec.is_json_null doc i = .ok (isNull doc i) := by
  obtain ⟨v, a⟩ := h.at_
  unfold context.codec.is_json_null isNull
  rw [a.index, bind_ok, a]
  cases v <;> rfl

private theorem named_append (camel snake a b) : named camel snake (a ++ b) = named camel snake a ++ named camel snake b := by
  simp [named]

/-- A field found is a node of the document that is not `null`. -/
theorem Field.here {doc pairs camel snake i} (led : Led doc pairs) (f : Field doc pairs camel snake (.Ok (some i))) :
    Here doc i ∧ isNull doc i = false := by
  have found := f.2.symm
  have m := List.mem_of_find?_eq_some found
  have n := List.find?_some found
  obtain ⟨p, inside, rfl⟩ := List.mem_map.mp m
  exact ⟨led p (List.mem_filter.mp inside).1, by simpa using n⟩

theorem field_total (doc : json.Document) (pairs : Slice (Str × Std.Usize)) (camel snake : Slice Std.U8) (led : Led doc pairs.val) :
    Runs1 (context.codec.json_field doc pairs camel snake) (Field doc pairs.val camel.val snake.val) := by
  unfold context.codec.json_field context.codec.json_field_loop
  change Runs1 (loop (fun s : Iter (Str × Std.Usize) × Option Std.Usize × Bool =>
    context.codec.json_field_loop.body doc camel snake s.1 s.2.1 s.2.2) (⟨pairs.val⟩, none, false)) _
  refine turns_total (fun s => ∃ before, pairs.val = before ++ s.1.remaining ∧
      s.2.1 = (named camel.val snake.val before).find? (fun i => !isNull doc i) ∧
      (named camel.val snake.val before).length = if s.2.2 then 1 else 0)
    (fun s => s.1.remaining.length) _ ?_ _ ⟨[], rfl, rfl, rfl⟩ (Nat.lt_succ_self _)
  rintro ⟨⟨rest⟩, found, seen⟩ ⟨before, split, isFound, count⟩
  dsimp only at split isFound count
  unfold context.codec.json_field_loop.body
  cases rest with
  | nil =>
    refine .inr ⟨.Ok found, by rw [core.slice.iter.IteratorSliceIter.next_nil, bind_ok], ?_⟩
    rw [List.append_nil] at split
    rw [split]
    exact ⟨by rw [count]; split <;> omega, isFound⟩
  | cons p rest =>
    obtain ⟨s, i⟩ := p
    have here : Here doc i := led (s, i) (by rw [split]; simp)
    have next : pairs.val = (before ++ [(s, i)]) ++ rest := by rw [split]; simp
    rw [core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    dsimp only
    simp only [textAsBytes, equalBytes, bind_ok, decide_eq_true_eq, null_runs here]
    by_cases hit : s.bytes.val = camel.val ∨ s.bytes.val = snake.val
    · have one : named camel.val snake.val [(s, i)] = [i] := by
        simp only [named, List.filter_cons, List.filter_nil]; rw [ite_eq_left (by simpa using hit)]; rfl
      have grown : named camel.val snake.val (before ++ [(s, i)]) = named camel.val snake.val before ++ [i] := by rw [named_append, one]
      cases seen with
      | true =>
        refine .inr ⟨.Err .MalformedWire, ?_, rfl, ?_⟩
        · by_cases c : s.bytes.val = camel.val
          · simp [c]
          · simp [hit.resolve_left c]
        · rw [next, named_append, grown]; simp only [List.length_append, count]; simp; omega
      | false =>
        have none_ : named camel.val snake.val before = [] := List.eq_nil_of_length_eq_zero (by simpa using count)
        refine .inl ⟨(⟨rest⟩, if isNull doc i then found else some i, true), ?_, ⟨before ++ [(s, i)], next, ?_, ?_⟩, Nat.lt_succ_self _⟩
        · by_cases c : s.bytes.val = camel.val
          · cases isNull doc i <;> simp [c]
          · cases isNull doc i <;> simp [hit.resolve_left c]
        · rw [grown, none_]; rw [none_] at isFound
          cases n : isNull doc i <;> simp [n, isFound]
        · rw [grown, none_]; rfl
    · have one : named camel.val snake.val [(s, i)] = [] := by
        simp only [named, List.filter_cons, List.filter_nil]; rw [ite_eq_right (by simpa using hit)]; rfl
      have grown : named camel.val snake.val (before ++ [(s, i)]) = named camel.val snake.val before := by rw [named_append, one, List.append_nil]
      rw [not_or] at hit
      refine .inl ⟨(⟨rest⟩, found, seen), by simp [hit.1, hit.2], ⟨before ++ [(s, i)], next, ?_, ?_⟩, Nat.lt_succ_self _⟩
      · rw [grown]; exact isFound
      · rw [grown]; exact count

theorem field_exact (doc : json.Document) (pairs : Slice (Str × Std.Usize)) (camel snake : Slice Std.U8) (led : Led doc pairs.val) (r) :
    context.codec.json_field doc pairs camel snake = .ok r ↔ Field doc pairs.val camel.val snake.val r :=
  exact_of (field_total doc pairs camel snake led) (sole_field _ _ _ _) r

/-! ## Reading in stages -/

/-- A stage that refuses ends the reading, and the next runs on what it found. -/
theorem stage_bind {α β : Type} {p : Result (Answer α)} {read : Answer α → Prop} {k : Answer α → Result (Answer β)}
    {next : α → Answer β → Prop} (first : Runs1 p read) (ok : ∀ a, read (.Ok a) → Runs1 (k (.Ok a)) (next a))
    (err : ∀ e, k (.Err e) = .ok (.Err e)) : Runs1 (p >>= k) (Then read next) := by
  obtain ⟨r, run, law⟩ := first
  rw [run, bind_ok]
  cases r with
  | Ok a => exact stage_ok law (ok a law)
  | Err e => exact stage_err law (err e)

/-! ## The node itself -/

/-- An object and its pairs. -/
def Pairs_ (doc : json.Document) (i : Std.Usize) : Answer (Slice (Str × Std.Usize)) → Prop
  | .Ok pairs => At doc i (.Object pairs)
  | .Err e => e = .MalformedWire ∧ ¬ ∃ pairs, At doc i (.Object pairs)

theorem sole_pairs (doc i) : Sole (Pairs_ doc i) := by
  intro a b h g
  cases a <;> cases b
  · cases At.unique h g; rfl
  · exact (g.2 ⟨_, h⟩).elim
  · exact (h.2 ⟨_, g⟩).elim
  · exact congrArg _ (h.1.trans g.1.symm)

/-- An object's fields, read from the node an index stands for. -/
theorem pairs_total {doc i} (h : Here doc i) : Runs1 (do
    let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes i
    context.codec.obj_pairs v) (Pairs_ doc i) := by
  obtain ⟨v, a⟩ := h.at_
  rw [a.index, bind_ok]
  cases v with
  | Object pairs => exact ⟨.Ok pairs, rfl, a⟩
  | Null | Bool _ | Number _ | String _ | Array _ =>
    exact ⟨.Err .MalformedWire, rfl, rfl, fun ⟨_, b⟩ => by cases a.unique b⟩

def Text (doc : json.Document) (i : Std.Usize) : Answer Str → Prop
  | .Ok t => At doc i (.String t)
  | .Err e => e = .MalformedWire ∧ ¬ ∃ t, At doc i (.String t)

theorem sole_text (doc i) : Sole (Text doc i) := by
  intro a b h g
  cases a <;> cases b
  · cases At.unique h g; rfl
  · exact (g.2 ⟨_, h⟩).elim
  · exact (h.2 ⟨_, g⟩).elim
  · exact congrArg _ (h.1.trans g.1.symm)

theorem text_total {doc i} (h : Here doc i) : Runs1 (do
    let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes i
    context.codec.json_text v) (Text doc i) := by
  obtain ⟨v, a⟩ := h.at_
  rw [a.index, bind_ok]
  cases v with
  | String t => exact ⟨.Ok t, rfl, a⟩
  | Null | Bool _ | Number _ | Object _ | Array _ =>
    exact ⟨.Err .MalformedWire, rfl, rfl, fun ⟨_, b⟩ => by cases a.unique b⟩

/-- A string field, empty when absent. -/
def TextField (doc : json.Document) : Option Std.Usize → Answer Str → Prop
  | none, r => r = .Ok (Str.ofBytes [])
  | some i, r => Text doc i r

theorem sole_text_field (doc o) : Sole (TextField doc o) := by
  cases o
  · exact sole_eq _
  · exact sole_text _ _

/-- The items of a repeated field, none when absent. -/
def Items (doc : json.Document) : Option Std.Usize → Answer (Slice Std.Usize) → Prop
  | none, r => ∃ s : Slice Std.Usize, s.val = [] ∧ r = .Ok s
  | some i, .Ok items => At doc i (.Array items)
  | some i, .Err e => e = .MalformedWire ∧ ¬ ∃ items, At doc i (.Array items)

theorem sole_items (doc o) : Sole (Items doc o) := by
  intro a b h g
  cases o with
  | none =>
    obtain ⟨s, z, rfl⟩ := h; obtain ⟨t, y, rfl⟩ := g
    exact congrArg _ (Slice.val_inj (z.trans y.symm))
  | some i =>
    cases a <;> cases b
    · cases At.unique h g; rfl
    · exact (g.2 ⟨_, h⟩).elim
    · exact (h.2 ⟨_, g⟩).elim
    · exact congrArg _ (h.1.trans g.1.symm)

/-- A field's node, when it has one, lies in the document. -/
def Inside (doc : json.Document) (o : Option Std.Usize) : Prop := ∀ i, o = some i → Here doc i

theorem Field.inside {doc pairs camel snake o} (led : Led doc pairs) (f : Field doc pairs camel snake (.Ok o)) : Inside doc o := by
  rintro i rfl; exact (f.here led).1

theorem text_field_total {doc o} (h : Inside doc o) : Runs1 (context.codec.json_string_field doc o) (TextField doc o) := by
  cases o with
  | none => exact ⟨_, rfl, rfl⟩
  | some i =>
    obtain ⟨v, a⟩ := (h i rfl).at_
    unfold context.codec.json_string_field
    dsimp only
    rw [a.index, bind_ok]
    cases v with
    | String t => exact ⟨.Ok t, rfl, a⟩
    | Null | Bool _ | Number _ | Object _ | Array _ =>
      exact ⟨.Err .MalformedWire, rfl, rfl, fun ⟨_, b⟩ => by cases a.unique b⟩

theorem items_total {doc o} (h : Inside doc o) : Runs1 (context.codec.json_items doc o) (Items doc o) := by
  cases o with
  | none => exact ⟨_, rfl, _, rfl, rfl⟩
  | some i =>
    obtain ⟨v, a⟩ := (h i rfl).at_
    unfold context.codec.json_items
    dsimp only
    rw [a.index, bind_ok]
    cases v with
    | Array t => exact ⟨.Ok t, rfl, a⟩
    | Null | Bool _ | Number _ | Object _ | String _ =>
      exact ⟨.Err .MalformedWire, rfl, rfl, fun ⟨_, b⟩ => by cases a.unique b⟩

theorem Items.here {doc o items} (s : Sound doc) (h : Items doc o (.Ok items)) : ∀ j ∈ items.val, Here doc j := by
  cases o with
  | none => obtain ⟨t, z, e⟩ := h; cases e; rw [z]; simp
  | some i => exact s.items h

/-! ## Repeated fields -/

/-- How a list loop ends: with every item, or with what refused the first bad one. -/
def Ended {β : Type} (r : Answer Unit × Vec β) : Answer (Vec β) → Prop
  | .Ok all => r = (.Ok (), all)
  | .Err e => r.1 = .Err e

def Filled {β : Type} (read : Std.Usize → Answer β → Prop) (items : List Std.Usize) (r : Answer Unit × Vec β) : Prop :=
  ∃ all, Each read items all ∧ Ended r all

/-- The loop every repeated field is read with. It appends to a list its caller made, and says how it ended. -/
theorem fill_total {β : Type} (items : Slice Std.Usize) {read : Std.Usize → Answer β → Prop} (single : Std.Usize → Result (Answer β))
    (reads : ∀ i ∈ items.val, Runs1 (single i) (read i))
    {body : Iter Std.Usize × Vec β → Result (ControlFlow (Iter Std.Usize × Vec β) (Answer Unit × Vec β))}
    (stop : ∀ acc, body (⟨[]⟩, acc) = .ok (.done (.Ok (), acc)))
    (turn : ∀ i rest acc, body (⟨i :: rest⟩, acc) = (do
      let r ← single i
      match r with
      | .Ok b => do
        let next ← alloc.vec.Vec.push acc b
        .ok (.cont (⟨rest⟩, next))
      | .Err e => .ok (.done (.Err e, acc)))) :
    Runs1 (loop body (⟨items.val⟩, Vec.new β)) (Filled read items.val) := by
  have bound := items.bound
  refine turns_total (fun s => ∃ pre, items.val = pre ++ s.1.remaining ∧ s.2.val.length = pre.length ∧ ListReads read pre (.Ok s.2.val))
    (fun s => s.1.remaining.length) _ ?_ _ ⟨[], rfl, rfl, .empty⟩ (Nat.lt_succ_self _)
  rintro ⟨⟨rest⟩, acc⟩ ⟨pre, split, count, inv⟩
  dsimp only at split count inv
  cases rest with
  | nil =>
    rw [List.append_nil] at split
    exact .inr ⟨_, stop acc, .Ok acc, by rw [split]; exact inv, rfl⟩
  | cons i rest =>
    obtain ⟨r, run, law⟩ := reads i (by rw [split]; simp)
    rw [turn, run, bind_ok]
    cases r with
    | Err e => exact .inr ⟨_, rfl, .Err e, by rw [split]; exact inv.fails law, rfl⟩
    | Ok b =>
      dsimp only
      have long : items.val.length = pre.length + (rest.length + 1) := by rw [split]; simp
      rw [alloc.vec.Vec.push_of_lt acc b (by omega), bind_ok]
      exact .inl ⟨_, rfl, ⟨pre ++ [i], by simp [split], by simp [count], inv.snoc law⟩, Nat.lt_succ_self _⟩

end AuthzProof.ContextJson
