module
public import AuthzProof.Comparison

/-! §3.7. What a release changes in the methods, keys and types of an API,
    whoever holds which role. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
open AuthzProof.Grants (Tests)
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Evolution
open Comparison (Reported MethodTable KeyTable TypeTable GuardRoom is_empty)
open policy.evolution

/-- A kind of declaration: its name, whether a release counts it, and which
    of its parts differ. -/
structure Kind (α κ : Type) where
  name : α → Str
  live : α → Prop
  table : α → α → List (κ × Prop)

/-- An RPC that a release does not implement is not part of its API. -/
def methodKind : Kind descriptor.Method MethodPart := ⟨(·.rpc), (·.disposition ≠ .Unimplemented), MethodTable⟩
def keyKind : Kind descriptor.Key KeyPart := ⟨(·.permission.key), fun _ => True, KeyTable⟩
def typeKind : Kind descriptor.Resource ResourcePart := ⟨(·.resource_type), fun _ => True, TypeTable⟩

namespace Kind
variable {α κ γ : Type} (k : Kind α κ)

/-- What `xs` declares as `id`. -/
def At (xs : List α) (id : Str) : Option α → Prop := Scan.Lookup (fun x => k.name x = id ∧ k.live x) xs

abbrev Entry (κ : Type) := Str × Change × List κ

/-- What is reported about an old declaration, given what the new release has under its name. -/
def Fate (old : α) : Option α → Entry κ → Prop
  | none, entry => entry = (k.name old, .Removed, [])
  | some new, entry => ∃ parts, Reported (k.table old new) parts ∧ parts ≠ [] ∧ entry = (k.name old, .Edited, parts)

def Left (after : List α) (old : α) (entry : Entry κ) : Prop := k.live old ∧ ∃ found, k.At after (k.name old) found ∧ k.Fate old found entry

def Added (before : List α) (new : α) (entry : Entry κ) : Prop := k.live new ∧ k.At before (k.name new) none ∧ entry = (k.name new, .Added, [])

/-- First what was removed or edited, in the old order, then what was added, in the new one. -/
def Changes (before after : List α) (entries : List (Entry κ)) : Prop :=
  ∃ left added, entries = left ++ added ∧ Kept (k.Left after) before left ∧ Kept (k.Added before) after added

variable {k}

theorem Left.unique {after old a b} (h : k.Left after old a) (l : k.Left after old b) : a = b := by
  obtain ⟨_, f, at_, h⟩ := h; obtain ⟨_, g, at', l⟩ := l
  cases Scan.Lookup.unique at_ at'
  cases f with
  | none => exact h.trans l.symm
  | some new =>
    obtain ⟨p, h, _, rfl⟩ := h; obtain ⟨q, l, _, rfl⟩ := l
    rw [Reported.unique h l]

theorem Changes.unique {before after a b} (h : k.Changes before after a) (l : k.Changes before after b) : a = b := by
  obtain ⟨_, _, rfl, h₁, h₂⟩ := h; obtain ⟨_, _, rfl, l₁, l₂⟩ := l
  rw [Kept.unique (R := k.Left after) (fun h l => h.unique l) h₁ l₁, Kept.unique (R := k.Added before) (fun h l => h.2.2.trans l.2.2.symm) h₂ l₂]

end Kind

/-- A loop that appends what `read` shows as `R` of an entry, or nothing. -/
theorem collect {α β γ : Type} {R : α → β → Prop} (read : γ → β) {body : Iter α × alloc.vec.Vec γ → Result (ControlFlow (Iter α × alloc.vec.Vec γ) (alloc.vec.Vec γ))}
    (stop : ∀ v, body (⟨[]⟩, v) = .ok (.done v)) : ∀ (xs : List α) (v : alloc.vec.Vec γ),
    (∀ x ∈ xs, ∀ rest v, ∃ found : Option γ, (∀ y, R x y ↔ found.map read = some y) ∧ body (⟨x :: rest⟩, v) = (match found with
      | none => .ok (.cont (⟨rest⟩, v))
      | some y => alloc.vec.Vec.push v y >>= fun w => .ok (.cont (⟨rest⟩, w)))) →
    v.val.length + xs.length < UScalarTy.Usize.size →
    ∃ out more, loop body (⟨xs⟩, v) = .ok out ∧ out.val = v.val ++ more ∧ more.length ≤ xs.length ∧ Kept R xs (more.map read)
  | [], v, _, _ => ⟨v, [], (Runs.done (stop v)).iterate_eq (Nat.le_refl 1), by simp, Nat.le_refl _, .nil⟩
  | x :: xs, v, step, room => by
    simp only [List.length_cons] at room
    obtain ⟨found, law, go⟩ := step x (by simp) xs v
    have tail := fun y (m : y ∈ xs) => step y (by simp [m])
    cases found with
    | none =>
      obtain ⟨out, more, run, same, few, kept⟩ := collect read stop xs v tail (by omega)
      exact ⟨out, more, (SchemaRules.iterate_step (n := xs.length + 1) go).trans run, same, by simp; omega, .skip (fun y r => by simpa using (law y).mp r) kept⟩
    | some y =>
      obtain ⟨w, push, grew⟩ := grown v y (by omega)
      have go : body (⟨x :: xs⟩, v) = .ok (.cont (⟨xs⟩, w)) := by rw [go]; dsimp only; rw [push, bind_ok]
      obtain ⟨out, more, run, same, few, kept⟩ := collect read stop xs w tail (by rw [grew]; simp; omega)
      exact ⟨out, y :: more, (SchemaRules.iterate_step (n := xs.length + 1) go).trans run, by rw [same, grew]; simp, by simp; omega, .keep ((law _).mpr rfl) kept⟩

theorem same_name (a b : Str) : alloc.string.String.eq_slice a b = .ok (decide (a = b)) := textEquality a b
theorem same_self (a : Str) : alloc.string.String.deref a = .ok a := rfl

theorem find_key (xs : Slice descriptor.Key) (id : Str) : ∃ found, policy.evolution.find_key xs id = .ok found ∧ keyKind.At xs.val id found := by
  refine Scan.lookup (find_key_loop.body id) _ rfl (fun x xs h => ?_) (fun x xs h => ?_) xs.val
  · have h : x.permission.key = id := h.1
    simp only [find_key_loop.body, IteratorSliceIter.next_cons, bind_ok, same_name, h, decide_true, ite_true]
  · have h : ¬ x.permission.key = id := fun e => h ⟨e, trivial⟩
    simp only [find_key_loop.body, IteratorSliceIter.next_cons, bind_ok, same_name, h, decide_false, Bool.false_eq_true, ite_false]

theorem find_type (xs : Slice descriptor.Resource) (id : Str) : ∃ found, policy.evolution.find_type xs id = .ok found ∧ typeKind.At xs.val id found := by
  refine Scan.lookup (find_type_loop.body id) _ rfl (fun x xs h => ?_) (fun x xs h => ?_) xs.val
  · have h : x.resource_type = id := h.1
    simp only [find_type_loop.body, IteratorSliceIter.next_cons, bind_ok, same_name, h, decide_true, ite_true]
  · have h : ¬ x.resource_type = id := fun e => h ⟨e, trivial⟩
    simp only [find_type_loop.body, IteratorSliceIter.next_cons, bind_ok, same_name, h, decide_false, Bool.false_eq_true, ite_false]

theorem served (xs : Slice descriptor.Method) (id : Str) : ∃ found, policy.evolution.served xs id = .ok found ∧ methodKind.At xs.val id found := by
  refine Scan.lookup (served_loop.body id) _ rfl (fun x xs h => ?_) (fun x xs h => ?_) xs.val
  · obtain ⟨rfl, live⟩ : x.rpc = id ∧ x.disposition ≠ .Unimplemented := h
    obtain ⟨_, _, d, _, _, _, _, _, _, _⟩ := x
    simp only [served_loop.body, IteratorSliceIter.next_cons, bind_ok, same_name, decide_true, ite_true]
    cases d <;> first | exact (live rfl).elim | rfl
  · have h : ¬ (x.rpc = id ∧ x.disposition ≠ .Unimplemented) := h
    simp only [served_loop.body, IteratorSliceIter.next_cons, bind_ok, same_name]
    by_cases e : x.rpc = id
    · have dead : x.disposition = .Unimplemented := Classical.not_not.mp fun no => h ⟨e, no⟩
      simp only [e, decide_true, ite_true, dead]
    · simp only [e, decide_false, Bool.false_eq_true, ite_false]

/-! ## The entry of one declaration -/

/-- The parts of an edited entry, or no entry when nothing differs. -/
theorem edited {κ γ : Type} (read : γ → Kind.Entry κ) {T : List (κ × Prop)} {parts : alloc.vec.Vec κ} (h : Reported T parts.val) (id : Str) (make : γ)
    (as : read make = (id, .Edited, parts.val)) : ∃ o : Option γ, (alloc.vec.Vec.is_empty parts >>= fun b => if b = true then .ok none else .ok (some make)) = Result.ok o ∧
      ∀ y, (∃ ps, Reported T ps ∧ ps ≠ [] ∧ y = (id, Change.Edited, ps)) ↔ o.map read = some y := by
  rw [is_empty, bind_ok]
  by_cases e : parts.val = []
  · refine ⟨none, by simp [e], fun y => ⟨fun ⟨ps, r, some_, _⟩ => (some_ ((r.unique h).trans e)).elim, fun h => by simp at h⟩⟩
  · refine ⟨some make, by simp [e], fun y => ⟨fun ⟨ps, r, _, eq⟩ => ?_, fun eq => ⟨_, h, e, ?_⟩⟩⟩
    · rw [eq, r.unique h]; exact congrArg some as
    · rw [← as]; exact (Option.some.inj eq).symm

theorem left_entry {α κ γ : Type} {k : Kind α κ} (read : γ → Kind.Entry κ) {after : List α} {old : α} (live : k.live old) {found} (at_ : k.At after (k.name old) found) {o : Option γ}
    (h : ∀ y, k.Fate old found y ↔ o.map read = some y) (y : Kind.Entry κ) : k.Left after old y ↔ o.map read = some y := by
  rw [← h]
  exact ⟨fun ⟨_, g, at', r⟩ => by cases Scan.Lookup.unique at_ at'; exact r, fun r => ⟨live, found, at_, r⟩⟩

def methodEntry (c : MethodChange) : Kind.Entry MethodPart := (c.rpc, c.change, c.parts.val)
def keyEntry (c : KeyChange) : Kind.Entry KeyPart := (c.key, c.change, c.parts.val)
def typeEntry (c : ResourceChange) : Kind.Entry ResourcePart := (c.resource_type, c.change, c.parts.val)

theorem removed {κ γ : Type} (read : γ → Kind.Entry κ) {id : Str} {c : γ} (as : read c = (id, .Removed, [])) (y : Kind.Entry κ) : y = (id, .Removed, []) ↔ (some c).map read = some y := by
  rw [Option.map_some, as, Option.some.injEq]; exact eq_comm

theorem method_change (old : descriptor.Method) (after : Slice descriptor.Method) (live : old.disposition ≠ .Unimplemented) (ro : GuardRoom old.writer) (rn : ∀ m ∈ after.val, GuardRoom m.writer) :
    ∃ o, policy.evolution.method_change old after = .ok o ∧ ∀ y, methodKind.Left after.val old y ↔ o.map methodEntry = some y := by
  obtain ⟨found, hit, at_⟩ := served after old.rpc
  suffices ∃ o, policy.evolution.method_change old after = .ok o ∧ ∀ y, methodKind.Fate old found y ↔ o.map methodEntry = some y by
    obtain ⟨o, run, law⟩ := this
    exact ⟨o, run, left_entry methodEntry live at_ law⟩
  simp only [policy.evolution.method_change, same_self, bind_ok, hit]
  cases found with
  | none => exact ⟨_, rfl, removed methodEntry rfl⟩
  | some new =>
    have first : Scan.First (fun m : descriptor.Method => m.rpc = old.rpc ∧ m.disposition ≠ .Unimplemented) after.val new := at_
    obtain ⟨parts, run, listed⟩ := Comparison.method_parts old new ro (rn new first.mem)
    obtain ⟨o, go, law⟩ := edited methodEntry listed old.rpc ⟨old.rpc, .Edited, parts⟩ rfl
    exact ⟨o, by dsimp only; rw [run, bind_ok]; exact go, law⟩

theorem key_change (old : descriptor.Key) (after : Slice descriptor.Key) :
    ∃ o, policy.evolution.key_change old after = .ok o ∧ ∀ y, keyKind.Left after.val old y ↔ o.map keyEntry = some y := by
  obtain ⟨found, hit, at_⟩ := find_key after old.permission.key
  suffices ∃ o, policy.evolution.key_change old after = .ok o ∧ ∀ y, keyKind.Fate old found y ↔ o.map keyEntry = some y by
    obtain ⟨o, run, law⟩ := this
    exact ⟨o, run, left_entry keyEntry trivial at_ law⟩
  simp only [policy.evolution.key_change, same_self, bind_ok, hit]
  cases found with
  | none => exact ⟨_, rfl, removed keyEntry rfl⟩
  | some new =>
    obtain ⟨parts, run, listed⟩ := Comparison.key_parts old new
    obtain ⟨o, go, law⟩ := edited keyEntry listed old.permission.key ⟨old.permission.key, .Edited, parts⟩ rfl
    exact ⟨o, by dsimp only; rw [run, bind_ok]; exact go, law⟩

theorem resource_change (old : descriptor.Resource) (after : Slice descriptor.Resource) :
    ∃ o, policy.evolution.resource_change old after = .ok o ∧ ∀ y, typeKind.Left after.val old y ↔ o.map typeEntry = some y := by
  obtain ⟨found, hit, at_⟩ := find_type after old.resource_type
  suffices ∃ o, policy.evolution.resource_change old after = .ok o ∧ ∀ y, typeKind.Fate old found y ↔ o.map typeEntry = some y by
    obtain ⟨o, run, law⟩ := this
    exact ⟨o, run, left_entry typeEntry trivial at_ law⟩
  simp only [policy.evolution.resource_change, same_self, bind_ok, hit]
  cases found with
  | none => exact ⟨_, rfl, removed typeEntry rfl⟩
  | some new =>
    obtain ⟨parts, run, listed⟩ := Comparison.resource_parts old new
    obtain ⟨o, go, law⟩ := edited typeEntry listed old.resource_type ⟨old.resource_type, .Edited, parts⟩ rfl
    exact ⟨o, by dsimp only; rw [run, bind_ok]; exact go, law⟩

/-! ## Whole lists -/

/-- What the two loops of a comparison give together. -/
theorem changes_of {α κ γ : Type} {k : Kind α κ} (read : γ → Kind.Entry κ) {before after : List α} {v w : alloc.vec.Vec γ} {left added : List γ}
    (one : v.val = left) (two : w.val = v.val ++ added) (h : Kept (k.Left after) before (left.map read)) (l : Kept (k.Added before) after (added.map read)) :
    k.Changes before after (w.val.map read) :=
  ⟨_, _, by rw [two, one, List.map_append], h, l⟩

theorem fresh {α κ γ : Type} {k : Kind α κ} (read : γ → Kind.Entry κ) {before : List α} {x : α} (live : k.live x) {found} (at_ : k.At before (k.name x) found) {make : γ}
    (as : read make = (k.name x, .Added, [])) (y : Kind.Entry κ) : k.Added before x y ↔ (if found.isNone then some make else none).map read = some y := by
  cases found with
  | none => exact ⟨fun h => by rw [h.2.2, ← as]; rfl, fun h => ⟨live, at_, by rw [← as]; exact (Option.some.inj h).symm⟩⟩
  | some z =>
    refine ⟨fun h => ?_, fun h => by simp at h⟩
    have := Scan.Lookup.unique (P := fun z => k.name z = k.name x ∧ k.live z) at_ h.2.1
    cases this

theorem method_changes (before after : Slice descriptor.Method) (ro : ∀ m ∈ before.val, GuardRoom m.writer) (rn : ∀ m ∈ after.val, GuardRoom m.writer)
    (room : before.val.length + after.val.length < UScalarTy.Usize.size) :
    ∃ out, policy.evolution.method_changes before after = .ok out ∧ methodKind.Changes before.val after.val (out.val.map methodEntry) := by
  obtain ⟨v, left, r₁, s₁, few, k₁⟩ := collect (R := methodKind.Left after.val) methodEntry (body := fun p => method_changes_loop0.body after p.1 p.2) (fun _ => rfl)
    before.val (alloc.vec.Vec.new _) (fun old m rest v => by
      by_cases live : old.disposition = .Unimplemented
      · refine ⟨none, fun y => ⟨fun h => (h.1 live).elim, fun h => by cases h⟩, ?_⟩
        simp only [method_changes_loop0.body, IteratorSliceIter.next_cons, bind_ok, live, ite_true]
      · obtain ⟨o, run, law⟩ := method_change old after live (ro old m) rn
        refine ⟨o, law, ?_⟩
        obtain ⟨_, _, d, _, _, _, _, _, _, _⟩ := old
        cases d <;> first | exact (live rfl).elim | (simp only [method_changes_loop0.body, IteratorSliceIter.next_cons, bind_ok, Bool.false_eq_true, ite_false, run]; cases o <;> rfl))
    (by simp; omega)
  obtain ⟨w, added, r₂, s₂, _, k₂⟩ := collect (R := methodKind.Added before.val) methodEntry (body := fun p => method_changes_loop1.body before p.1 p.2) (fun _ => rfl)
    after.val v (fun new m rest v => by
      obtain ⟨found, run, at_⟩ := served before new.rpc
      by_cases live : new.disposition = .Unimplemented
      · refine ⟨none, fun y => ⟨fun h => (h.1 live).elim, fun h => by cases h⟩, ?_⟩
        simp only [method_changes_loop1.body, IteratorSliceIter.next_cons, bind_ok, live, ite_true]
      · refine ⟨_, fresh methodEntry live at_ (make := ⟨new.rpc, .Added, alloc.vec.Vec.new _⟩) rfl, ?_⟩
        simp only [method_changes_loop1.body, IteratorSliceIter.next_cons, bind_ok, same_self, run, textClone]
        cases e : new.disposition <;> first | exact (live e).elim | (cases found <;> rfl))
    (by rw [s₁]; simp; omega)
  exact ⟨w, by simp only [policy.evolution.method_changes]; exact (Comparison.run r₁ _).trans r₂, changes_of methodEntry (by simpa using s₁) s₂ k₁ k₂⟩

theorem key_changes (before after : Slice descriptor.Key) (room : before.val.length + after.val.length < UScalarTy.Usize.size) :
    ∃ out, policy.evolution.key_changes before after = .ok out ∧ keyKind.Changes before.val after.val (out.val.map keyEntry) := by
  obtain ⟨v, left, r₁, s₁, few, k₁⟩ := collect (R := keyKind.Left after.val) keyEntry (body := fun p => key_changes_loop0.body after p.1 p.2) (fun _ => rfl)
    before.val (alloc.vec.Vec.new _) (fun old _ rest v => by
      obtain ⟨o, run, law⟩ := key_change old after
      refine ⟨o, law, ?_⟩
      simp only [key_changes_loop0.body, IteratorSliceIter.next_cons, bind_ok, run]
      cases o <;> rfl) (by simp; omega)
  obtain ⟨w, added, r₂, s₂, _, k₂⟩ := collect (R := keyKind.Added before.val) keyEntry (body := fun p => key_changes_loop1.body before p.1 p.2) (fun _ => rfl)
    after.val v (fun new _ rest v => by
      obtain ⟨found, run, at_⟩ := find_key before new.permission.key
      refine ⟨_, fresh (k := keyKind) keyEntry trivial at_ (make := ⟨new.permission.key, .Added, alloc.vec.Vec.new _⟩) rfl, ?_⟩
      simp only [key_changes_loop1.body, IteratorSliceIter.next_cons, bind_ok, same_self, run, textClone]
      cases found <;> rfl) (by rw [s₁]; simp; omega)
  exact ⟨w, by simp only [policy.evolution.key_changes]; exact (Comparison.run r₁ _).trans r₂, changes_of keyEntry (by simpa using s₁) s₂ k₁ k₂⟩

theorem resource_changes (before after : Slice descriptor.Resource) (room : before.val.length + after.val.length < UScalarTy.Usize.size) :
    ∃ out, policy.evolution.resource_changes before after = .ok out ∧ typeKind.Changes before.val after.val (out.val.map typeEntry) := by
  obtain ⟨v, left, r₁, s₁, few, k₁⟩ := collect (R := typeKind.Left after.val) typeEntry (body := fun p => resource_changes_loop0.body after p.1 p.2) (fun _ => rfl)
    before.val (alloc.vec.Vec.new _) (fun old _ rest v => by
      obtain ⟨o, run, law⟩ := resource_change old after
      refine ⟨o, law, ?_⟩
      simp only [resource_changes_loop0.body, IteratorSliceIter.next_cons, bind_ok, run]
      cases o <;> rfl) (by simp; omega)
  obtain ⟨w, added, r₂, s₂, _, k₂⟩ := collect (R := typeKind.Added before.val) typeEntry (body := fun p => resource_changes_loop1.body before p.1 p.2) (fun _ => rfl)
    after.val v (fun new _ rest v => by
      obtain ⟨found, run, at_⟩ := find_type before new.resource_type
      refine ⟨_, fresh (k := typeKind) typeEntry trivial at_ (make := ⟨new.resource_type, .Added, alloc.vec.Vec.new _⟩) rfl, ?_⟩
      simp only [resource_changes_loop1.body, IteratorSliceIter.next_cons, bind_ok, same_self, run, textClone]
      cases found <;> rfl) (by rw [s₁]; simp; omega)
  exact ⟨w, by simp only [policy.evolution.resource_changes]; exact (Comparison.run r₁ _).trans r₂, changes_of typeEntry (by simpa using s₁) s₂ k₁ k₂⟩

/-- A method that both releases implement and whose effect changed. -/
def EffectChanged (after : List descriptor.Method) (old : descriptor.Method) (change : EffectChange) : Prop :=
  old.disposition ≠ .Unimplemented ∧ ∃ new, methodKind.At after old.rpc (some new) ∧ old.effect ≠ new.effect ∧ change = ⟨old.rpc, old.effect, new.effect⟩

theorem EffectChanged.unique {after old a b} (h : EffectChanged after old a) (k : EffectChanged after old b) : a = b := by
  obtain ⟨_, _, at_, _, rfl⟩ := h; obtain ⟨_, _, at', _, rfl⟩ := k
  cases Scan.Lookup.unique at_ at'; rfl

theorem effect_changes (before after : Slice descriptor.Method) :
    ∃ out, policy.evolution.effect_changes before after = .ok out ∧ Kept (EffectChanged after.val) before.val out.val := by
  obtain ⟨v, more, run, same, _, kept⟩ := collect (R := EffectChanged after.val) id (body := fun p => effect_changes_loop.body after p.1 p.2) (fun _ => rfl)
    before.val (alloc.vec.Vec.new _) (fun old _ rest v => by
      obtain ⟨found, run, at_⟩ := served after old.rpc
      by_cases live : old.disposition = .Unimplemented
      · refine ⟨none, fun y => ⟨fun h => (h.1 live).elim, fun h => by cases h⟩, ?_⟩
        simp only [effect_changes_loop.body, IteratorSliceIter.next_cons, bind_ok, live, ite_true]
      cases found with
      | none =>
        refine ⟨none, fun y => ⟨fun ⟨_, new, h, _⟩ => ?_, fun h => by cases h⟩, ?_⟩
        · have := Scan.Lookup.unique (P := fun z : descriptor.Method => z.rpc = old.rpc ∧ z.disposition ≠ .Unimplemented) at_ h
          cases this
        · simp only [effect_changes_loop.body, IteratorSliceIter.next_cons, bind_ok, same_self, run]
          cases e : old.disposition <;> first | exact (live e).elim | rfl
      | some new =>
        have only (y) (h : EffectChanged after.val old y) : old.effect ≠ new.effect ∧ y = ⟨old.rpc, old.effect, new.effect⟩ := by
          obtain ⟨_, _, h, r⟩ := h
          cases Scan.Lookup.unique (P := fun z : descriptor.Method => z.rpc = old.rpc ∧ z.disposition ≠ .Unimplemented) at_ h
          exact r
        have ne : ∃ b, core.cmp.PartialEq.ne.trait_default descriptor.MethodEffect.Insts.CoreCmpPartialEqMethodEffect old.effect new.effect = .ok b ∧
            (b = true ↔ old.effect ≠ new.effect) := by
          generalize old.effect = a; generalize new.effect = b
          cases a <;> cases b <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩
        obtain ⟨b, differs, law⟩ := ne
        refine ⟨if b then some ⟨old.rpc, old.effect, new.effect⟩ else none, fun y => ?_, ?_⟩
        · cases b with
          | true => exact ⟨fun h => by rw [(only y h).2]; rfl, fun h => ⟨live, new, at_, law.mp rfl, (Option.some.inj h).symm⟩⟩
          | false => exact ⟨fun h => (Bool.false_ne_true (law.mpr (only y h).1)).elim, fun h => by simp at h⟩
        · simp only [effect_changes_loop.body, IteratorSliceIter.next_cons, bind_ok, same_self, run, differs, textClone]
          cases e : old.disposition <;> first | exact (live e).elim | (cases b <;> rfl)) (by simpa using before.bound)
  exact ⟨v, run, by rw [same]; simpa using kept⟩

/-- The RPCs that a set of keys is enough for at every resource, whatever a
    request asks for besides: its unconditional requirements. -/
def Open (keys : List Str) (m : descriptor.Method) (rpc : Str) : Prop :=
  m.disposition = .Requirements ∧ (∀ r ∈ m.requirements.val, r.condition = none → r.permission.key ∈ keys) ∧ rpc = m.rpc

theorem holds (rs : Slice descriptor.Requirement) (keys : Slice Str) :
    Tests (policy.evolution.holds rs keys) (∀ r ∈ rs.val, r.condition = none → r.permission.key ∈ keys.val) := by
  refine Scan.all (holds_loop.body keys) (fun r => r.condition = none → r.permission.key ∈ keys.val) rfl (fun r rest => ?_) rs.val
  simp only [holds_loop.body, IteratorSliceIter.next_cons, bind_ok, containsString]
  cases r.condition <;> by_cases h : r.permission.key ∈ keys.val <;> simp [core.option.Option.is_none, h]

theorem opened (methods : Slice descriptor.Method) (keys : Slice Str) :
    ∃ out, policy.evolution.open methods keys = .ok out ∧ Kept (Open keys.val) methods.val out.val := by
  obtain ⟨v, more, run, same, _, kept⟩ := collect (R := Open keys.val) id (body := fun p => open_loop.body keys p.1 p.2) (fun _ => rfl)
    methods.val (alloc.vec.Vec.new _) (fun m _ rest v => by
      obtain ⟨b, go, law⟩ := holds m.requirements keys
      by_cases stated : m.disposition = .Requirements
      · refine ⟨if b then some m.rpc else none, fun y => ?_, ?_⟩
        · cases b with
          | true => exact ⟨fun h => by rw [h.2.2]; rfl, fun h => ⟨stated, law.mp rfl, (Option.some.inj h).symm⟩⟩
          | false => exact ⟨fun h => (Bool.false_ne_true (law.mpr h.2.1)).elim, fun h => by simp at h⟩
        · simp only [open_loop.body, IteratorSliceIter.next_cons, bind_ok, stated, ite_true, alloc.vec.Vec.deref_eq, go, textClone]
          cases b <;> rfl
      · refine ⟨none, fun y => ⟨fun h => (stated h.1).elim, fun h => by cases h⟩, ?_⟩
        simp only [open_loop.body, IteratorSliceIter.next_cons, bind_ok]
        cases e : m.disposition <;> first | exact (stated e).elim | rfl) (by simpa using methods.bound)
  exact ⟨v, run, by rw [same]; simpa using kept⟩

end AuthzProof.Evolution
