module
public import AuthzProof.PolicyGeometry
public import AuthzProof.GuardList
public import AuthzProof.Kept
public import Mathlib.Data.List.Forall2

/-! §3.7. What a comparison of two releases looks at in each declaration. Every
    test decides whether both sides have the same view, and a view is a
    projection of the declaration. -/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.Grants (Tests)
open AuthzProof.Evolution (Kept grown)
set_option autoImplicit false
namespace AuthzProof.Comparison
open policy.evolution

/-! ## Options -/

theorem same_child (a b : Option Std.Usize) : Tests (policy.evolution.same_child a b) (a = b) := by
  cases a <;> cases b <;> exact yes (by simp)

theorem same_text (a b : Option Str) : Tests (policy.evolution.same_text a b) (a = b) := by
  cases a <;> cases b <;> simp only [Option.some.injEq, reduceCtorEq] <;> first | exact text _ _ | exact yes (by simp)

theorem same_filter (a b : Option descriptor.Permission) : Tests (policy.evolution.same_filter a b) (a.map (·.key) = b.map (·.key)) := by
  cases a <;> cases b <;> simp only [Option.map, Option.some.injEq, reduceCtorEq] <;> first | exact text _ _ | exact yes (by simp)

/-- What a write can do to a field: where it leads, whether it is a list or a
    map, whether writes leave it out, its `oneof`, and the key of its guard. -/
def FieldView (f : descriptor.WriteField) := (f.name, f.child, f.collection, f.excluded, f.oneof, f.guard.map (·.key))

theorem same_fields (xs ys : Slice descriptor.WriteField) : Tests (policy.evolution.same_fields xs ys) (xs.val.map FieldView = ys.val.map FieldView) := by
  refine lists FieldView xs ys fun len => entries FieldView xs ys (body := policy.evolution.same_fields_loop.body xs ys) len (fun i no => ?_) (fun i next h add => ?_)
  · simp only [policy.evolution.same_fields_loop.body, inside, no, ite_false]
  · simp only [policy.evolution.same_fields_loop.body, inside, h, ite_true, Slice.index_usize_of_lt _ _ h, Slice.index_usize_of_lt ys i (len ▸ h), bind_ok, text_ne, add, FieldView, Prod.mk.injEq]
    generalize xs.val[i.val] = a; generalize ys.val[i.val]'(len ▸ h) = b
    by_cases e₁ : a.name = b.name
    case neg => exact ⟨false, by simp [e₁], by simp [e₁]⟩
    obtain ⟨c, run₂, e₂⟩ := same_child a.child b.child
    obtain ⟨o, run₅, e₅⟩ := same_text a.oneof b.oneof
    obtain ⟨g, run₆, e₆⟩ := same_filter a.guard b.guard
    refine ⟨c && a.collection == b.collection && a.excluded == b.excluded && o && g, by simp [e₁, ← e₂, ← e₅, ← e₆, and_assoc], ?_⟩
    simp only [e₁, run₂, run₅, run₆, bind_ok, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    cases c <;> cases o <;> cases g <;> cases a.collection <;> cases b.collection <;> cases a.excluded <;> cases b.excluded <;> rfl

def ShapeView (s : Slice (alloc.vec.Vec descriptor.WriteField)) := s.val.map fun fields => fields.val.map FieldView

theorem same_shape (xs ys : Slice (alloc.vec.Vec descriptor.WriteField)) : Tests (policy.evolution.same_shape xs ys) (ShapeView xs = ShapeView ys) := by
  refine lists _ xs ys fun len => entries _ xs ys (body := policy.evolution.same_shape_loop.body xs ys) len (fun i no => ?_) (fun i next h add => ?_)
  · simp only [policy.evolution.same_shape_loop.body, inside, no, ite_false]
  · simp only [policy.evolution.same_shape_loop.body, inside, h, ite_true, Slice.index_usize_of_lt _ _ h, Slice.index_usize_of_lt ys i (len ▸ h), bind_ok, alloc.vec.Vec.deref_eq]
    exact turn (same_fields _ _) add

/-! ## The parts of a method -/

theorem disposition (a b : descriptor.Disposition) : Tests (same_disposition a b) (a = b) := by
  cases a <;> cases b <;> simp only [descriptor.Disposition.HandlerPolicy.injEq, reduceCtorEq] <;> first | exact text _ _ | exact yes (by simp)

/-- The standard method that a method is, and the resource it is about. -/
def AddressView (a : descriptor.Address) := (a.operation, a.resource_type, a.binding.target)

theorem target (a b : descriptor.Target) : Tests (descriptor.Target.is_same a b) (a = b) := by
  cases a <;> cases b <;> simp only [descriptor.Target.Resource.injEq, descriptor.Target.Parent.injEq, descriptor.Target.ParentOf.injEq, reduceCtorEq] <;>
    first | exact text _ _ | exact yes (by simp)

theorem address (a b : Option descriptor.Address) : Tests (same_address a b) (a.map AddressView = b.map AddressView) := by
  cases a with
  | none => cases b <;> exact yes (by simp)
  | some a =>
    cases b with
    | none => exact yes (by simp)
    | some b =>
      have op : Tests (descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a.operation b.operation) (a.operation = b.operation) := by
        generalize a.operation = x; generalize b.operation = y
        cases x <;> cases y <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩
      exact (both op (both (text _ _) (target _ _))).same (by simp [AddressView])

/-- How a method writes its resource, and from which field of its request. -/
def WriterView (w : descriptor.Writer) := (w.operation, w.upsert_declared, w.body)

theorem writer (a b : Option descriptor.Writer) : Tests (same_writer a b) (a.map WriterView = b.map WriterView) := by
  cases a with
  | none => cases b <;> exact yes (by simp)
  | some a =>
    cases b with
    | none => exact yes (by simp)
    | some b =>
      have op : Tests (descriptor.Write.Insts.CoreCmpPartialEqWrite.eq a.operation b.operation) (a.operation = b.operation) := by
        generalize a.operation = x; generalize b.operation = y
        cases x <;> cases y <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩
      refine (both op (y := if a.upsert_declared = b.upsert_declared then alloc.string.String.eq a.body b.body else .ok false)
        (Q := a.upsert_declared = b.upsert_declared ∧ a.body = b.body) ?_).same (by simp [WriterView])
      by_cases e : a.upsert_declared = b.upsert_declared
      · simpa only [e, ite_true, true_and] using text a.body b.body
      · simp only [e, ite_false, false_and]; exact yes (by simp)

/-- Where the parent of a batch is, what it can be, and which wildcards it takes. -/
def ParentView (b : descriptor.Binding) := (b.target, b.patterns, b.wildcard_variables)

theorem parent (a b : Option descriptor.Binding) : Tests (same_parent a b) (a.map ParentView = b.map ParentView) := by
  cases a with
  | none => cases b <;> exact yes (by simp)
  | some a =>
    cases b with
    | none => exact yes (by simp)
    | some b => exact (both (target _ _) (both (patterns _ _) (texts _ _))).same (by simp [ParentView])

/-- The items of a batch, the fields they share, whether they can fail
    separately, the parent of the batch, and what names an item. -/
def BatchView (b : descriptor.Batch) := (b.items, b.hoisted, b.partial, b.parent.map ParentView, b.item_id)

theorem batch (a b : Option descriptor.Batch) : Tests (same_batch a b) (a.map BatchView = b.map BatchView) := by
  cases a with
  | none => cases b <;> exact yes (by simp)
  | some a =>
    cases b with
    | none => exact yes (by simp)
    | some b =>
      have part : Tests (descriptor.PartialSuccess.Insts.CoreCmpPartialEqPartialSuccess.eq a.partial b.partial) (a.partial = b.partial) := by
        generalize a.partial = x; generalize b.partial = y
        cases x <;> cases y <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩
      exact (both (text a.items b.items) (both (texts a.hoisted b.hoisted) (both part
        (both (parent a.parent b.parent) (same_text a.item_id b.item_id))))).same (by simp [BatchView])

theorem keys (xs ys : Slice descriptor.Requirement) : Tests (same_keys xs ys) (xs.val.map (·.permission.key) = ys.val.map (·.permission.key)) := by
  refine lists _ xs ys fun len => entries _ xs ys (body := same_keys_loop.body xs ys) len (fun i no => ?_) (fun i next h add => ?_)
  · simp only [same_keys_loop.body, inside, no, ite_false]
  · refine ⟨decide (xs.val[i.val].permission.key = (ys.val[i.val]'(len ▸ h)).permission.key), by simp, ?_⟩
    simp only [same_keys_loop.body, inside, h, ite_true, Slice.index_usize_of_lt _ _ h, Slice.index_usize_of_lt ys i (len ▸ h), bind_ok, text_ne, add]
    by_cases e : xs.val[i.val].permission.key = (ys.val[i.val]'(len ▸ h)).permission.key <;> simp [e]

/-- One part of two requirement lists that name the same keys. -/
theorem requirements {κ : Type} (part : MethodPart) (f : descriptor.Requirement → κ) (one : ∀ a b, Tests (same_requirement a b part) (f a = f b))
    (xs ys : Slice descriptor.Requirement) (len : xs.val.length = ys.val.length) :
    Tests (same_requirements xs ys part) (xs.val.map f = ys.val.map f) := by
  refine entries f xs ys (body := same_requirements_loop.body xs ys part) len (fun i no => ?_) (fun i next h add => ?_)
  · simp only [same_requirements_loop.body, inside, no, ite_false]
  · simp only [same_requirements_loop.body, inside, h, len ▸ h, ite_true, Slice.index_usize_of_lt _ _ h, Slice.index_usize_of_lt ys i (len ▸ h), bind_ok]
    exact turn (one _ _) add

theorem targets (a b : descriptor.Requirement) :
    Tests (same_requirement a b .Targets) ((a.binding.target, a.binding.per_item) = (b.binding.target, b.binding.per_item)) := by
  exact (both (target a.binding.target b.binding.target) (y := .ok (a.binding.per_item = b.binding.per_item))
    (Q := a.binding.per_item = b.binding.per_item) (yes (by simp))).same (by simp)

theorem wildcards (a b : descriptor.Requirement) :
    Tests (same_requirement a b .Wildcards) (a.binding.wildcard_variables = b.binding.wildcard_variables) := texts _ _

theorem places (a b : descriptor.Requirement) : Tests (same_requirement a b .Patterns) (a.binding.patterns = b.binding.patterns) := patterns _ _

theorem conditions (a b : descriptor.Requirement) : Tests (same_requirement a b .Conditions) (a.condition = b.condition) := same_text _ _

/-- A write that some guard can stop. -/
def Guarded (w : descriptor.Writer) : Prop := ∃ fields ∈ w.shape.messages.val, ∃ f ∈ fields.val, f.guard ≠ none

/-- Guards that no write meets differ in nothing. Once either side has one, every field counts: a field that is new and has
    none is a write without that guard. -/
def SameGuards : Option descriptor.Writer → Option descriptor.Writer → Prop
  | some a, some b => Guarded a ∨ Guarded b → ShapeView a.shape.messages = ShapeView b.shape.messages
  | none, some b => ¬ Guarded b
  | some a, none => ¬ Guarded a
  | none, none => True

def GuardRoom (w : Option descriptor.Writer) : Prop := ∀ x, w = some x → (SchemaRules.AllGuards x.shape.messages.val).length < UScalarTy.Usize.size

theorem is_empty {α : Type} (v : alloc.vec.Vec α) : alloc.vec.Vec.is_empty v = .ok (decide (v.val = [])) := by
  by_cases h : v.val = [] <;> simp [alloc.vec.Vec.is_empty, h]

theorem guarded (w : descriptor.Writer) (room : GuardRoom (some w)) : Tests (is_guarded (some w)) (Guarded w) := by
  obtain ⟨v, run, all⟩ := SchemaRules.guard_list w.shape (room w rfl)
  refine ⟨!decide (v.val = []), by simp only [is_guarded, run, bind_ok, is_empty], ?_⟩
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, all, SchemaRules.AllGuards, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff, Guarded]
  grind

theorem guards (a b : Option descriptor.Writer) (ra : GuardRoom a) (rb : GuardRoom b) : Tests (same_guards a b) (SameGuards a b) := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨true, rfl, by simp [SameGuards]⟩
    | some b =>
      obtain ⟨y, run, law⟩ := guarded b rb
      refine ⟨decide (false = y), by simp only [same_guards, run, bind_ok]; rfl, ?_⟩
      simp only [SameGuards, ← law]; cases y <;> simp
  | some a =>
    obtain ⟨x, run, law⟩ := guarded a ra
    cases b with
    | none =>
      refine ⟨decide (x = false), by simp only [same_guards, run, bind_ok]; rfl, ?_⟩
      simp only [SameGuards, ← law]; cases x <;> simp
    | some b =>
      obtain ⟨y, run', law'⟩ := guarded b rb
      obtain ⟨s, same, view⟩ := same_shape a.shape.messages b.shape.messages
      simp only [same_guards, run, run', bind_ok, SameGuards, ← law, ← law', ← view, alloc.vec.Vec.deref_eq, same]
      cases x <;> cases y <;> simp only [Bool.false_eq_true, ite_true, ite_false, or_false, or_true, true_implies, false_implies] <;>
        first | exact yes Iff.rfl | exact yes (by simp)

/-! ## Lists of parts -/

/-- A table of parts, each with the condition under which it is reported. -/
def Reported {κ : Type} : List (κ × Prop) → List κ → Prop := Kept fun t p => t.2 ∧ p = t.1

theorem Reported.unique {κ : Type} {T : List (κ × Prop)} {a b} (h : Reported T a) (k : Reported T b) : a = b :=
  Kept.unique (R := fun (t : κ × Prop) p => t.2 ∧ p = t.1) (fun h k => h.2.trans k.2.symm) h k

/-- The table with the parts that do not count left out. -/
theorem Reported.off {κ : Type} {T U : List (κ × Prop)} {parts} (h : Reported T parts) (off : ∀ t ∈ U, ¬ t.2) : Reported (T ++ U) parts := by
  suffices Reported U [] by have := Kept.append h this; rwa [List.append_nil] at this
  induction U with
  | nil => exact .nil
  | cons t U ih => exact .skip (fun _ r => off t (by simp) r.1) (ih fun t m => off t (by simp [m]))

theorem Reported.same {κ : Type} {T U : List (κ × Prop)} {parts} (h : Reported T parts) (eq : List.Forall₂ (fun t u => t.1 = u.1 ∧ (t.2 ↔ u.2)) T U) : Reported U parts := by
  induction eq generalizing parts with
  | nil => exact h
  | cons e _ ih => cases h with
    | keep r h => exact .keep ⟨e.2.mp r.1, r.2.trans e.1⟩ (ih h)
    | skip no h => exact .skip (fun _ r => no _ ⟨e.2.mpr r.1, rfl⟩) (ih h)

/-- One more row: its part is added unless the test passes. -/
theorem row {κ : Type} {T : List (κ × Prop)} {parts : alloc.vec.Vec κ} (h : Reported T parts.val) (small : T.length < 64) (p : κ) {b : Bool} {P : Prop}
    (law : b = true ↔ P) : ∃ out, (if b = true then .ok parts else alloc.vec.Vec.push parts p) = Result.ok out ∧ Reported (T ++ [(p, ¬ P)]) out.val := by
  cases b with
  | true => exact ⟨parts, rfl, h.off fun t m => by cases List.mem_singleton.mp m; exact not_not_intro (law.mp rfl)⟩
  | false =>
    have few := h.length
    obtain ⟨out, run, more⟩ := grown parts p (Nat.lt_of_le_of_lt (Nat.add_le_add_right few 1) (Nat.lt_of_le_of_lt small (by decide)))
    exact ⟨out, run, by rw [more]; exact Kept.append h (.keep ⟨fun q => Bool.false_ne_true (law.mpr q), rfl⟩ .nil)⟩

/-- The translation resumes with the parts in each branch, rather than after both. -/
theorem resume {κ β : Type} {parts out : alloc.vec.Vec κ} {p : κ} {b : Bool} (h : (if b = true then .ok parts else alloc.vec.Vec.push parts p) = Result.ok out)
    (rest : alloc.vec.Vec κ → Result β) : (if b = true then (.ok parts >>= rest) else (alloc.vec.Vec.push parts p >>= rest)) = rest out := by
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> rw [h, bind_ok]

theorem run {α β : Type} {x : Result α} {a : α} (h : x = .ok a) (rest : α → Result β) : (x >>= rest) = rest a := by rw [h, bind_ok]

def MethodTable (old new : descriptor.Method) : List (MethodPart × Prop) :=
  let same {κ : Type} (f : descriptor.Requirement → κ) := old.requirements.val.map f = new.requirements.val.map f
  let named := same (·.permission.key)
  [(.Disposition, old.disposition ≠ new.disposition),
    (.Signature, old.input ≠ new.input ∨ old.server_streaming ≠ new.server_streaming),
    (.Shape, old.address.map AddressView ≠ new.address.map AddressView ∨ old.writer.map WriterView ≠ new.writer.map WriterView),
    (.Permissions, ¬ named),
    (.Targets, named ∧ ¬ same fun r => (r.binding.target, r.binding.per_item)),
    (.Patterns, named ∧ ¬ same (·.binding.patterns)),
    (.Conditions, named ∧ ¬ same (·.condition)),
    (.Wildcards, named ∧ ¬ same (·.binding.wildcard_variables)),
    (.ItemFilter, old.item_filter.map (·.key) ≠ new.item_filter.map (·.key)),
    (.Batch, old.batch.map BatchView ≠ new.batch.map BatchView),
    (.Guards, ¬ SameGuards old.writer new.writer)]

theorem requirement_rows {T : List (MethodPart × Prop)} {parts} (h : Reported T parts.val) (small : T.length < 32) (xs ys : Slice descriptor.Requirement)
    (len : xs.val.length = ys.val.length) : ∃ out, requirement_parts xs ys parts = .ok out ∧
      Reported (T ++ [(.Targets, ¬ xs.val.map (fun r => (r.binding.target, r.binding.per_item)) = ys.val.map fun r => (r.binding.target, r.binding.per_item)),
        (.Patterns, ¬ xs.val.map (·.binding.patterns) = ys.val.map (·.binding.patterns)), (.Conditions, ¬ xs.val.map (·.condition) = ys.val.map (·.condition)),
        (.Wildcards, ¬ xs.val.map (·.binding.wildcard_variables) = ys.val.map (·.binding.wildcard_variables))]) out.val := by
  obtain ⟨b₁, r₁, l₁⟩ := requirements .Targets _ targets xs ys len
  obtain ⟨b₂, r₂, l₂⟩ := requirements .Patterns _ places xs ys len
  obtain ⟨b₃, r₃, l₃⟩ := requirements .Conditions _ conditions xs ys len
  obtain ⟨b₄, r₄, l₄⟩ := requirements .Wildcards _ wildcards xs ys len
  obtain ⟨p₁, s₁, h⟩ := row h (by omega) .Targets l₁
  obtain ⟨p₂, s₂, h⟩ := row h (by simp; omega) .Patterns l₂
  obtain ⟨p₃, s₃, h⟩ := row h (by simp; omega) .Conditions l₃
  obtain ⟨p₄, s₄, h⟩ := row h (by simp; omega) .Wildcards l₄
  exact ⟨p₄, (run r₁ _).trans <| (resume s₁ _).trans <| (run r₂ _).trans <| (resume s₂ _).trans <| (run r₃ _).trans <| (resume s₃ _).trans <|
    (run r₄ _).trans s₄, by simpa using h⟩

theorem method_parts (old new : descriptor.Method) (ro : GuardRoom old.writer) (rn : GuardRoom new.writer) :
    ∃ parts, policy.evolution.method_parts old new = .ok parts ∧ Reported (MethodTable old new) parts.val := by
  obtain ⟨b₁, r₁, l₁⟩ := disposition old.disposition new.disposition
  obtain ⟨b₃, r₃, l₃⟩ := address old.address new.address
  obtain ⟨b₄, r₄, l₄⟩ := writer old.writer new.writer
  obtain ⟨b₅, r₅, l₅⟩ := keys old.requirements new.requirements
  obtain ⟨b₆, r₆, l₆⟩ := same_filter old.item_filter new.item_filter
  obtain ⟨b₇, r₇, l₇⟩ := batch old.batch new.batch
  obtain ⟨b₈, r₈, l₈⟩ := guards old.writer new.writer ro rn
  obtain ⟨p₁, s₁, h⟩ := row (T := []) (parts := alloc.vec.Vec.new _) .nil (by decide) MethodPart.Disposition l₁
  obtain ⟨p₂, s₂, h⟩ := row (b := decide (old.input = new.input) && old.server_streaming == new.server_streaming)
    (P := old.input = new.input ∧ old.server_streaming = new.server_streaming) h (by simp) MethodPart.Signature (by simp)
  obtain ⟨p₃, s₃, h⟩ := row (b := b₃ && b₄) h (by simp) MethodPart.Shape (by rw [Bool.and_eq_true, l₃, l₄])
  have signature (rest : alloc.vec.Vec MethodPart → Result (alloc.vec.Vec MethodPart)) :
      (if decide (old.input ≠ new.input) = true then (alloc.vec.Vec.push p₁ MethodPart.Signature >>= rest)
        else if (old.server_streaming != new.server_streaming) = true then (alloc.vec.Vec.push p₁ .Signature >>= rest) else (.ok p₁ >>= rest)) = rest p₂ := by
    refine Eq.trans ?_ (resume s₂ rest); by_cases e : old.input = new.input <;> cases old.server_streaming <;> cases new.server_streaming <;> simp [e]
  have shape (rest : alloc.vec.Vec MethodPart → Result (alloc.vec.Vec MethodPart)) :
      (if b₃ = true then (same_writer old.writer new.writer >>= fun b => if b = true then (.ok p₂ >>= rest) else (alloc.vec.Vec.push p₂ .Shape >>= rest))
        else (alloc.vec.Vec.push p₂ .Shape >>= rest)) = rest p₃ := by
    refine Eq.trans ?_ (resume s₃ rest); rw [r₄, bind_ok]; cases b₃ <;> cases b₄ <;> rfl
  have middle : ∃ p₄, (∀ rest : alloc.vec.Vec MethodPart → Result (alloc.vec.Vec MethodPart),
        (if b₅ = true then (requirement_parts old.requirements new.requirements p₃ >>= rest) else (alloc.vec.Vec.push p₃ .Permissions >>= rest)) = rest p₄) ∧
      Reported ((MethodTable old new).take 8) p₄.val := by
    by_cases named : old.requirements.val.map (·.permission.key) = new.requirements.val.map (·.permission.key)
    · rw [l₅.mpr named]
      obtain ⟨p₄, s₄, h⟩ := requirement_rows (h.off (U := [(.Permissions, ¬ True)]) (by simp)) (by simp) old.requirements new.requirements
        (by simpa using congrArg List.length named)
      exact ⟨p₄, fun _ => run s₄ _, h.same (by simp [MethodTable, named]; grind)⟩
    · obtain ⟨p₄, s₄, h⟩ := row (b := false) (P := False) h (by simp) .Permissions (by simp)
      rw [Bool.eq_false_iff.mpr (mt l₅.mp named)]
      refine ⟨p₄, fun _ => run s₄ _, (h.off (U := [(.Targets, False), (.Patterns, False), (.Conditions, False), (.Wildcards, False)]) (by simp)).same ?_⟩
      simp [MethodTable, named]; grind
  obtain ⟨p₄, s₄, h⟩ := middle
  obtain ⟨p₆, s₆, h⟩ := row h (by simp [MethodTable]) .ItemFilter l₆
  obtain ⟨p₇, s₇, h⟩ := row h (by simp [MethodTable]) .Batch l₇
  obtain ⟨p₈, s₈, h⟩ := row h (by simp [MethodTable]) .Guards l₈
  exact ⟨p₈, (run r₁ _).trans <| (resume s₁ _).trans <| (run (text_ne _ _) _).trans <| (signature _).trans <| (run r₃ _).trans <| (shape _).trans <|
    (run r₅ _).trans <| (s₄ _).trans <| (run r₆ _).trans <| (resume s₆ _).trans <| (run r₇ _).trans <| (resume s₇ _).trans <| (run r₈ _).trans s₈,
    by simpa [MethodTable] using h⟩

/-! ## The parts of a key and of a type -/

theorem has (xs : Slice domain.Pattern) (p : domain.Pattern) : Tests (policy.evolution.has xs p) (p ∈ xs.val) := by
  obtain ⟨b, run, spec⟩ := Scan.any (has_loop.body p) (fun q => q = p) rfl (fun q qs => Grants.Tests.step (pattern q p)) xs.val
  exact ⟨b, run, by simpa using spec⟩

theorem includes (all part : Slice domain.Pattern) : Tests (policy.evolution.includes all part) (∀ p ∈ part.val, p ∈ all.val) := by
  refine Scan.all (includes_loop.body all) (fun p => p ∈ all.val) rfl (fun p ps => ?_) part.val
  obtain ⟨b, run, spec⟩ := has all p
  simp only [includes_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, run, ← spec]
  cases b <;> simp

/-- The same patterns, in any order. -/
def SameSet (xs ys : List domain.Pattern) : Prop := xs.length = ys.length ∧ ∀ p, p ∈ xs ↔ p ∈ ys

theorem same_set (xs ys : Slice domain.Pattern) : Tests (policy.evolution.same_set xs ys) (SameSet xs.val ys.val) := by
  have len : Slice.len xs = Slice.len ys ↔ xs.val.length = ys.val.length := by
    have := lengths xs ys
    by_cases e : xs.val.length = ys.val.length <;> simp_all
  by_cases e : xs.val.length = ys.val.length
  · refine Tests.same (P := (∀ p ∈ ys.val, p ∈ xs.val) ∧ ∀ p ∈ xs.val, p ∈ ys.val) ?_ ⟨fun h => ⟨e, fun p => ⟨h.2 p, h.1 p⟩⟩, fun h => ⟨fun p => (h.2 p).mpr, fun p => (h.2 p).mp⟩⟩
    simp only [policy.evolution.same_set, len.mpr e, ite_true]
    exact both (includes xs ys) (includes ys xs)
  · simp only [policy.evolution.same_set, mt len.mp e, ite_false]
    exact yes ⟨fun h => (Bool.false_ne_true h).elim, fun h => (e h.1).elim⟩

def KeyTable (old new : descriptor.Key) : List (KeyPart × Prop) :=
  [(.ResourceType, old.permission.resource_type ≠ new.permission.resource_type), (.Class, old.permission.class ≠ new.permission.class),
    (.ExplicitGrantOnly, old.permission.explicit_only ≠ new.permission.explicit_only), (.Patterns, ¬ SameSet old.patterns.val new.patterns.val)]

/-- As `row`, for a test that passes when the two sides differ. -/
theorem differ {κ : Type} {T : List (κ × Prop)} {parts : alloc.vec.Vec κ} (h : Reported T parts.val) (small : T.length < 64) (p : κ) {b : Bool} {P : Prop}
    (law : b = true ↔ ¬ P) : ∃ out, (∀ {β : Type} (rest : alloc.vec.Vec κ → Result β),
      (if b = true then (alloc.vec.Vec.push parts p >>= rest) else (.ok parts >>= rest)) = rest out) ∧ Reported (T ++ [(p, ¬ P)]) out.val := by
  obtain ⟨out, run, h⟩ := row h small p (b := !b) (P := P) (by cases b <;> simp_all)
  exact ⟨out, fun rest => by rw [← resume run rest]; cases b <;> rfl, h⟩

theorem key_parts (old new : descriptor.Key) : ∃ parts, policy.evolution.key_parts old new = .ok parts ∧ Reported (KeyTable old new) parts.val := by
  have cls : ∃ b, core.cmp.PartialEq.ne.trait_default descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass old.permission.class new.permission.class = .ok b ∧
      (b = true ↔ ¬ old.permission.class = new.permission.class) := by
    generalize old.permission.class = a; generalize new.permission.class = b
    cases a <;> cases b <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩
  obtain ⟨c, r₂, l₂⟩ := cls
  obtain ⟨b, r₄, l₄⟩ := same_set old.patterns new.patterns
  obtain ⟨p₁, s₁, h⟩ := differ (T := []) (parts := alloc.vec.Vec.new _) .nil (by simp) KeyPart.ResourceType
    (b := decide (old.permission.resource_type ≠ new.permission.resource_type)) (P := old.permission.resource_type = new.permission.resource_type) (by simp)
  obtain ⟨p₂, s₂, h⟩ := differ h (by simp) KeyPart.Class l₂
  obtain ⟨p₃, s₃, h⟩ := differ h (by simp) KeyPart.ExplicitGrantOnly (b := old.permission.explicit_only != new.permission.explicit_only)
    (P := old.permission.explicit_only = new.permission.explicit_only) (by simp)
  obtain ⟨p₄, s₄, h⟩ := row h (by simp) KeyPart.Patterns l₄
  exact ⟨p₄, (run (text_ne _ _) _).trans <| (s₁ _).trans <| (run r₂ _).trans <| (s₂ _).trans <| (s₃ _).trans <| (run r₄ _).trans s₄, by simpa [KeyTable] using h⟩

def TypeTable (old new : descriptor.Resource) : List (ResourcePart × Prop) :=
  [(.Plural, old.plural ≠ new.plural), (.Patterns, old.patterns ≠ new.patterns)]

theorem resource_parts (old new : descriptor.Resource) : ∃ parts, policy.evolution.resource_parts old new = .ok parts ∧ Reported (TypeTable old new) parts.val := by
  obtain ⟨b, r₂, l₂⟩ := patterns old.patterns new.patterns
  obtain ⟨p₁, s₁, h⟩ := differ (T := []) (parts := alloc.vec.Vec.new _) .nil (by simp) ResourcePart.Plural
    (b := decide (old.plural ≠ new.plural)) (P := old.plural = new.plural) (by simp)
  obtain ⟨p₂, s₂, h⟩ := row h (by simp) ResourcePart.Patterns l₂
  exact ⟨p₂, (run (text_ne _ _) _).trans <| (s₁ _).trans <| (run r₂ _).trans s₂, by simpa [TypeTable] using h⟩

end AuthzProof.Comparison
