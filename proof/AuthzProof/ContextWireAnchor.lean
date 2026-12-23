module
public import AuthzProof.ContextWireFields

/-! Anchors and scopes (§§4.1, 4.4): a `oneof` of the service root, a resource
    and, for a scope, a collection. The last arm on the wire is the one that is
    set. Every arm must decode, and only the one that is set must be a name. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

def rootName : name.Name := ⟨Str.ofBytes [], Vec.new Str⟩

/-- A field that sets an arm. An anchor does not declare the collection. -/
def arm (collections : Bool) (f : wire.Field) : Option (Nat × Vec Std.U8) := match f.value with
  | .Bytes b => if f.number.val = 1 ∨ f.number.val = 2 ∨ (f.number.val = 3 ∧ collections = true)
      then some (f.number.val, b) else none
  | _ => none

inductive Chosen where
  | root
  | named (resource : Bool) (text : Str)

def ArmRead (a : Nat × Vec Std.U8) : Answer Chosen → Prop
  | .Ok .root => a.1 = 1 ∧ ∃ raw, Framed a.2.val raw
  | .Ok (.named resource text) => a.1 ≠ 1 ∧ resource = (a.1 == 2) ∧ text.bytes = a.2 ∧ Utf8Valid a.2.val
  | .Err e => (a.1 = 1 ∧ e = .MalformedWire ∧ ¬ ∃ raw, Framed a.2.val raw) ∨
      (a.1 ≠ 1 ∧ e = .InvalidUtf8 ∧ ¬ Utf8Valid a.2.val)

theorem sole_arm (a) : Sole (ArmRead a) := by
  intro x y h g
  rcases x with (_ | ⟨r, ⟨s⟩⟩) | e <;> rcases y with (_ | ⟨r', ⟨s'⟩⟩) | e' <;> simp only [ArmRead] at h g
  · rfl
  · exact (g.1 h.1).elim
  · rcases g with g | g
    · exact (g.2.2 h.2).elim
    · exact (g.1 h.1).elim
  · exact (h.1 g.1).elim
  · obtain ⟨_, rfl, rfl, _⟩ := h; obtain ⟨_, rfl, rfl, _⟩ := g; rfl
  · rcases g with g | g
    · exact (h.1 g.1).elim
    · exact (g.2.2 h.2.2.2).elim
  · rcases h with h | h
    · exact (h.2.2 g.2).elim
    · exact (h.1 g.1).elim
  · rcases h with h | h
    · exact (g.1 h.1).elim
    · exact (h.2.2 g.2.2.2).elim
  · rcases h with h | h <;> rcases g with g | g
    · rw [h.2.1, g.2.1]
    · exact (g.1 h.1).elim
    · exact (h.1 g.1).elim
    · rw [h.2.1, g.2.1]

/-- A resource or collection scope carries one valid name. -/
def NamedScope (text : Str) (make : name.Name → context.Scope) : Answer context.Scope → Prop
  | .Ok s => ∃ n, Spells text.bytes.val n ∧ s = make n
  | .Err e => e = .InvalidContext ∧ ¬ ∃ n, Spells text.bytes.val n

theorem sole_named (text make) : Sole (NamedScope text make) := by
  intro a b h g
  cases a <;> cases b
  · obtain ⟨n, p, rfl⟩ := h; obtain ⟨m, q, rfl⟩ := g
    cases core.result.Result.Ok.inj (NameParse.Meaning.unique (a := .Ok n) (b := .Ok m) p q); rfl
  · obtain ⟨n, p, _⟩ := h; exact (g.2 ⟨n, p⟩).elim
  · obtain ⟨n, p, _⟩ := g; exact (h.2 ⟨n, p⟩).elim
  · exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

def armScope : Bool → name.Name → context.Scope
  | true => .Resource
  | false => .Collection

/-- The scope an arm sets. With no arm set the target is unusable. -/
def Settled : Option Chosen → Answer context.Scope → Prop
  | none, out => out = .Err .InvalidContext
  | some .root, out => out = .Ok .Root
  | some (.named resource text), out => NamedScope text (armScope resource) out

theorem sole_settled (last) : Sole (Settled last) := by
  intro a b h g
  rcases last with _ | _ | ⟨r, t⟩
  · exact Eq.trans h (Eq.symm g)
  · exact Eq.trans h (Eq.symm g)
  · exact sole_named _ _ _ _ h g

def TargetReads (collections : Bool) : FieldLaw context.Scope := fun fs =>
  Then (ListReads ArmRead (fs.filterMap (arm collections))) fun all => Settled all.getLast?

theorem sole_target (collections fs) : Sole (TargetReads collections fs) :=
  Sole.stage (fun _ _ => ListReads.unique fun a => sole_arm a _ _) fun _ => sole_settled _

/-- The program's two variables for the arm set so far. -/
private def Held : Option Chosen → Std.U32 → Str → Prop
  | none, number, _ => number.val = 0
  | some .root, number, _ => number.val = 1
  | some (.named resource text), number, held => number.val = (if resource then 2 else 3) ∧ held = text ∧ Utf8Valid text.bytes.val

private theorem settle_total (collections : Bool) (last : Option Chosen) (number : Std.U32) (text : Str) (held : Held last number text) :
    ∃ r, context.codec.decode_target_loop.body collections ⟨[]⟩ number text = .ok (.done r) ∧ Settled last r := by
  have differs (n : Nat) (fits : n < UScalarTy.U32.size) (h : number.val ≠ n) : number ≠ (⟨n, fits⟩ : Std.U32) :=
    fun e => h (congrArg UScalar.val e)
  rcases last with _ | _ | ⟨resource, spelled⟩
  · have : number = (⟨0, by decide⟩ : Std.U32) := UScalar.val_inj held
    subst this
    exact ⟨_, rfl, rfl⟩
  · have : number = (⟨1, by decide⟩ : Std.U32) := UScalar.val_inj held
    subst this
    exact ⟨_, rfl, rfl⟩
  · obtain ⟨which, rfl, valid⟩ := held
    obtain ⟨parsed, call, law⟩ := NameParse.parse_total text valid
    have n0 := differs 0 (by decide) (by rw [which]; split <;> decide)
    have n1 := differs 1 (by decide) (by rw [which]; split <;> decide)
    change ∃ r, (if number = (⟨0, by decide⟩ : Std.U32) then _ else if number = (⟨1, by decide⟩ : Std.U32) then _ else do
        let s ← alloc.string.String.deref text
        let r ← name.Name.parse s
        match r with
        | .Ok n => do
          let s1 ← context.codec.make_scope (number = (⟨2, by decide⟩ : Std.U32)) n
          .ok (.done (.Ok s1))
        | .Err _ => .ok (.done (.Err .InvalidContext)) : Result (ControlFlow _ (Answer context.Scope))) = .ok (.done r) ∧ _
    rw [ite_eq_right n0, ite_eq_right n1]
    simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, call]
    cases parsed with
    | Err e =>
      refine ⟨.Err .InvalidContext, rfl, rfl, ?_⟩
      rintro ⟨n, h⟩
      cases NameParse.Meaning.unique (a := .Err e) (b := .Ok n) law h
    | Ok n =>
      refine ⟨.Ok (armScope resource n), ?_, n, law, rfl⟩
      cases resource with
      | true =>
        have : number = (⟨2, by decide⟩ : Std.U32) := UScalar.val_inj which
        subst this; rfl
      | false =>
        have : number = (⟨3, by decide⟩ : Std.U32) := UScalar.val_inj which
        subst this; rfl

theorem arm_some {collections : Bool} {f : wire.Field} {a} (h : arm collections f = some a) :
    ∃ b, f = ⟨f.number, .Bytes b⟩ ∧ a = (f.number.val, b) ∧
      (f.number.val = 1 ∨ f.number.val = 2 ∨ (f.number.val = 3 ∧ collections = true)) := by
  obtain ⟨n, v⟩ := f
  cases v with
  | Bytes b =>
    simp only [arm] at h
    split at h
    · rename_i which; cases h; exact ⟨b, rfl, rfl, which⟩
    · cases h
  | Varint | Fixed64 | Start | End | Fixed32 => cases h

private abbrev TargetState := Iter wire.Field × Std.U32 × Str

theorem target_total (fields : Slice wire.Field) (collections : Bool) :
    Runs1 (context.codec.decode_target fields collections) (TargetReads collections fields.val) := by
  unfold context.codec.decode_target
  refine turns_total (body := fun s : TargetState => context.codec.decode_target_loop.body collections s.1 s.2.1 s.2.2)
    (fun s => ∃ pre all, fields.val = pre ++ s.1.remaining ∧
      ListReads ArmRead (pre.filterMap (arm collections)) (.Ok all) ∧ Held all.getLast? s.2.1 s.2.2)
    (fun s => s.1.remaining.length) _ ?_
    (⟨fields.val⟩, ⟨0, by decide⟩, Str.ofBytes []) ⟨[], [], rfl, .empty, rfl⟩ (by simp [LoopBound.steps])
  rintro ⟨⟨rest⟩, number, text⟩ ⟨pre, all, split, reads, held⟩
  dsimp only at split held
  cases rest with
  | nil =>
    obtain ⟨r, run, law⟩ := settle_total collections _ number text held
    exact .inr ⟨r, run, by rw [split, List.append_nil]; exact .ok reads law⟩
  | cons f rest =>
  have grown : (pre ++ [f]).filterMap (arm collections) = pre.filterMap (arm collections) ++ (arm collections f).toList := by
    rw [List.filterMap_append]
    cases h : arm collections f <;> simp [h]
  dsimp only
  have number_eq (n : Nat) (fits : n < UScalarTy.U32.size) : f.number = (⟨n, fits⟩ : Std.U32) ↔ f.number.val = n :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_inj h⟩
  cases hit : arm collections f with
  | none =>
    rw [hit, Option.toList_none, List.append_nil] at grown
    refine .inl ⟨(⟨rest⟩, number, text), ?_, ⟨pre ++ [f], all, by simp [split], by rw [grown]; exact reads, held⟩, by simp⟩
    obtain ⟨n, v⟩ := f
    cases v with
    | Varint | Fixed64 | Start | End | Fixed32 => rfl
    | Bytes b =>
      simp only [arm] at hit
      split at hit
      · cases hit
      rename_i other
      dsimp only at number_eq
      have n1 := mt (number_eq 1 (by decide)).mp fun h => other (.inl h)
      have n2 := mt (number_eq 2 (by decide)).mp fun h => other (.inr (.inl h))
      by_cases n3 : n = (⟨3, by decide⟩ : Std.U32)
      · have off : collections = false := by
          cases collections
          · rfl
          · exact (other (.inr (.inr ⟨(number_eq 3 (by decide)).mp n3, rfl⟩))).elim
        subst off n3
        rfl
      · simp only [context.codec.decode_target_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok, n1, n2, n3, ↓reduceIte]
  | some a =>
    have fatal {e} (bad : ArmRead a (.Err e)) : TargetReads collections fields.val (.Err e) := by
      refine .err ?_
      rw [split, List.filterMap_append, List.filterMap_cons_some hit]
      exact reads.fails bad
    have move {c number' text'} (good : ArmRead a (.Ok c)) (now : Held (some c) number' text') :
        ∃ pre all, fields.val = pre ++ rest ∧ ListReads ArmRead (pre.filterMap (arm collections)) (.Ok all) ∧
          Held all.getLast? number' text' := by
      rw [hit] at grown
      exact ⟨pre ++ [f], all ++ [c], by simp [split], by rw [grown]; exact reads.snoc good, by simpa using now⟩
    obtain ⟨b, shape, rfl, which⟩ := arm_some hit
    generalize f.number = n at shape which number_eq fatal move
    subst shape
    by_cases n1 : n = (⟨1, by decide⟩ : Std.U32)
    · subst n1
      obtain ⟨r, run, flat⟩ := flat_total b
      have step : context.codec.decode_target_loop.body collections ⟨⟨⟨1, by decide⟩, .Bytes b⟩ :: rest⟩ number text = (do
          let r ← context.codec.message_fields b
          match r with
          | .Ok _ => .ok (.cont (⟨rest⟩, (⟨1, by decide⟩ : Std.U32), text))
          | .Err e => .ok (.done (.Err e))) := by
        simp only [context.codec.decode_target_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok, ↓reduceIte, Vec.deref_eq, run]
        cases r <;> rfl
      rw [step, run, bind_ok]
      cases r with
      | Ok inner =>
        obtain ⟨raw, framed, _⟩ := flat
        exact .inl ⟨(_, _, _), rfl, move (c := .root) ⟨rfl, raw, framed⟩ rfl, by simp⟩
      | Err e => exact .inr ⟨_, rfl, fatal (.inl ⟨rfl, flat⟩)⟩
    · have other := mt (number_eq 1 (by decide)).mpr n1
      have here := which.resolve_left other
      -- The two name arms run the same code.
      have run : context.codec.decode_target_loop.body collections ⟨⟨n, .Bytes b⟩ :: rest⟩ number text = (do
          let r ← alloc.string.String.from_utf8 b
          match r with
          | .Ok s => .ok (.cont (⟨rest⟩, n, s))
          | .Err _ => .ok (.done (.Err .InvalidUtf8))) := by
        rcases here with h | ⟨h, rfl⟩
        · have n2 := (number_eq 2 (by decide)).mpr h
          simp only [context.codec.decode_target_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok, n2, ↓reduceIte,
            Vec.deref_eq, StringBytes.copy]
          rfl
        · have n3 := (number_eq 3 (by decide)).mpr h
          subst n3
          simp only [context.codec.decode_target_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok, ↓reduceIte,
            Vec.deref_eq, StringBytes.copy]
          rfl
      rw [run]
      rcases StringBytes.parse_total b with ⟨good, eq⟩ | ⟨bad, _, eq⟩
      · rw [eq, bind_ok]
        refine .inl ⟨(_, _, _), rfl, move (c := .named (n.val == 2) ⟨b⟩) ⟨other, rfl, rfl, good⟩ ⟨?_, rfl, good⟩, by simp⟩
        rcases here with h | ⟨h, _⟩ <;> rw [h] <;> rfl
      · rw [eq, bind_ok]
        exact .inr ⟨_, rfl, fatal (.inr ⟨other, rfl, bad⟩)⟩

abbrev ScopeReads := Message (TargetReads true)

theorem sole_scope (bytes : Bytes) : Sole (ScopeReads bytes) := .message (sole_target true) _

/-! ## Anchors -/

def targetName : context.Scope → name.Name
  | .Root => rootName
  | .Resource n | .Collection n => n

def AnchorLaw : FieldLaw name.Name := fun fs => Then (TargetReads false fs) fun s out => out = .Ok (targetName s)
abbrev AnchorReads := Message AnchorLaw

theorem sole_eq {α : Type} (x : α) : Sole (· = x) := fun _ _ h g => h.trans g.symm

theorem sole_anchor_law (fs) : Sole (AnchorLaw fs) := (sole_target _ _).stage fun _ => sole_eq _
theorem sole_anchor (bytes : Bytes) : Sole (AnchorReads bytes) := .message sole_anchor_law _

theorem anchor_total (fields : Slice wire.Field) : Runs1 (context.codec.decode_anchor fields) (AnchorLaw fields.val) := by
  unfold context.codec.decode_anchor
  obtain ⟨r, run, law⟩ := target_total fields false
  rw [run, bind_ok]
  cases r with
  | Err e => exact stage_err law rfl
  | Ok s => exact stage_ok law (by cases s <;> exact ⟨_, rfl, rfl⟩)

theorem anchor_exact (fields : Slice wire.Field) (out : Answer name.Name) :
    context.codec.decode_anchor fields = .ok out ↔ AnchorLaw fields.val out :=
  exact_of (anchor_total fields) (sole_anchor_law _) out

/-- Framing a part and then reading its fields. -/
def framedThen {α : Type} (read : Slice wire.Field → Result (Answer α)) (input : Slice Std.U8) : Result (Answer α) := do
  let r ← context.codec.message_fields input
  match r with
  | .Ok fs => read fs
  | .Err e => .ok (.Err e)

theorem framed_total {α : Type} {read : Slice wire.Field → Result (Answer α)} {law : FieldLaw α}
    (reads : ∀ fs, Runs1 (read fs) (law fs.val)) (input : Slice Std.U8) :
    Runs1 (framedThen read input) (Message law input.val) := by
  obtain ⟨r, run, flat⟩ := flat_total input
  unfold framedThen
  rw [run, bind_ok]
  cases r with
  | Err e => exact stage_err flat rfl
  | Ok fs => exact stage_ok flat (reads fs)

theorem anchors_each (raw : ByteVectors) : Runs1 (context.codec.decode_anchors_list raw)
    (Each (fun v : Vec Std.U8 => AnchorReads v.val) raw.val) := by
  refine list_total raw (single := fun v => framedThen (fun fs => context.codec.decode_anchor fs) v)
    (fun v => framed_total anchor_total v) (body := fun s => context.codec.decode_anchors_list_loop.body raw s.1 s.2) ?_ ?_
  · intro acc i past
    have h : ¬ i < Slice.len raw := by change ¬ i.val < (Slice.len raw).val; simp; omega
    simp only [context.codec.decode_anchors_list_loop.body, h, ↓reduceIte]
  · intro acc i v here
    obtain ⟨lt, at_⟩ := List.getElem?_eq_some_iff.mp here
    have h : i < Slice.len raw := by change i.val < (Slice.len raw).val; simpa using lt
    simp only [context.codec.decode_anchors_list_loop.body, h, ↓reduceIte, Slice.index_usize_of_lt raw i lt, at_, bind_ok, Vec.deref_eq, framedThen]
    obtain ⟨r, run, _⟩ := flat_total v
    rw [run]
    cases r with
    | Err e => rfl
    | Ok fs =>
      obtain ⟨r, run, _⟩ := anchor_total fs
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, run]
      cases r <;> rfl

theorem anchors_exact (raw : ByteVectors) (r : Answer Names) :
    context.codec.decode_anchors_list raw = .ok r ↔ Each (fun v : Vec Std.U8 => AnchorReads v.val) raw.val r :=
  exact_of (anchors_each raw) (sole_each (fun v : Vec Std.U8 => sole_anchor v.val) _) r

end AuthzProof.ContextWire
