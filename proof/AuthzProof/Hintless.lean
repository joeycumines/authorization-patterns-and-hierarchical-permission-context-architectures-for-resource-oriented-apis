module
public import AuthzProof.RequestAddress
public import AuthzProof.PolicyGeometry

/-! §§3.4, 4.4. With no alias hints, the client binds a call exactly as a server
    with no aliases does: same plan, or same refusal to decode. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false

namespace AuthzProof.Hintless

abbrev Hintless : alias.Aliases := .Advisory (alloc.vec.Vec.new _)
abbrev Plainly : alias.Aliases := .Verified (alloc.vec.Vec.new _)

theorem resolve_name (b s) : request.resolve_name b s Hintless = request.resolve_name b s Plainly := by
  have a : alias.Aliases.is_empty Hintless = .ok true := by simp [alias.Aliases.is_empty, Primitives.slice_is_empty_exact]
  have b : alias.Aliases.is_empty Plainly = .ok true := by simp [alias.Aliases.is_empty, Primitives.slice_is_empty_exact]
  simp only [request.resolve_name, a, b, bind_ok, ↓reduceIte]

/-! ## A loop that carries the aliases along -/

/-- Two answers alike but for the state they go on with. -/
def Alike {α β : Type} (R : α → α → Prop) : Result (ControlFlow α β) → Result (ControlFlow α β) → Prop
  | .ok (.cont x), .ok (.cont y) => R x y
  | a, b => a = b

theorem alike_bind {α β γ : Type} {R : α → α → Prop} {x : Result γ} {f g : γ → Result (ControlFlow α β)} (h : ∀ c, Alike R (f c) (g c)) :
    Alike R (x >>= f) (x >>= g) := by
  cases x with
  | ok c => exact h c
  | fail e => exact rfl
  | exhausted => exact rfl

theorem iterate_alike {α β : Type} {R : α → α → Prop} {f : α → Result (ControlFlow α β)} (step : ∀ x y, R x y → Alike R (f x) (f y)) (n : Nat) :
    ∀ x y, R x y → iterate f n x = iterate f n y := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro x y r
    have h := step x y r
    simp only [iterate]
    rcases ex : f x with (a | a) | e | _ <;> rcases ey : f y with (b | b) | e' | _ <;> rw [ex, ey] at h <;>
      first | exact ih _ _ h | (simp only [Alike, Result.ok.injEq, ControlFlow.done.injEq, Result.fail.injEq, reduceCtorEq] at h; try simp [h])

theorem bind_one (x0 x1 x2 x3) :
    request.bind_one x0 x1 x2 x3 Hintless = request.bind_one x0 x1 x2 x3 Plainly := by
  simp only [request.bind_one, resolve_name]

theorem collect_permission (x0 x1 x2) :
    request.collect_permission x0 x1 x2 Hintless = request.collect_permission x0 x1 x2 Plainly := by
  simp only [request.collect_permission, bind_one]

theorem batch_parent (x0 x1) :
    request.batch_parent x0 x1 Hintless = request.batch_parent x0 x1 Plainly := by
  simp only [request.batch_parent, collect_permission]

theorem singular_target (x0 x1) :
    request.singular_target x0 x1 Hintless = request.singular_target x0 x1 Plainly := by
  simp only [request.singular_target, collect_permission]

abbrev Guarding := descriptor.Writer × alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × alias.Aliases × Std.Usize

/-- The same writer, checks and cursor, one side with no hints and the other with no aliases. -/
def Paired (x y : Guarding) : Prop := ∃ w o i j, x = (w, o, i, Hintless, j) ∧ y = (w, o, i, Plainly, j)

theorem apply_writer_guards_loop (x0 x1 x2 x3 x4 x5 x6 x7 x8) :
    request.apply_writer_guards_loop x0 x1 x2 x3 x4 x5 x6 x7 Hintless x8 = request.apply_writer_guards_loop x0 x1 x2 x3 x4 x5 x6 x7 Plainly x8 := by
  unfold request.apply_writer_guards_loop
  refine iterate_alike (R := Paired) ?_ _ _ _ ⟨_, _, _, _, rfl, rfl⟩
  rintro _ _ ⟨w, o, i, j, rfl, rfl⟩
  dsimp only
  unfold request.apply_writer_guards_loop.body
  simp only [bind_one]
  split
  case isFalse => exact rfl
  refine alike_bind fun p => alike_bind fun check => alike_bind fun ⟨o1, i1⟩ => ?_
  cases x3
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    refine alike_bind fun k => ?_
    exact ⟨_, _, _, _, rfl, rfl⟩
  cases w.operation
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    refine alike_bind fun k => ?_
    exact ⟨_, _, _, _, rfl, rfl⟩
  all_goals
    cases w.binding.target <;> simp only [↓reduceIte, bind_ok]
    case Resource =>
      refine alike_bind fun _ => alike_bind fun _ => alike_bind fun _ => alike_bind fun _ => alike_bind fun _ => alike_bind fun _ => ?_
      exact ⟨_, _, _, _, rfl, rfl⟩
    all_goals
      refine alike_bind fun k => ?_
      exact ⟨_, _, _, _, rfl, rfl⟩

theorem apply_writer_guards (x0 x1 x2 x3 x4 x5 x6 x7) :
    request.apply_writer_guards x0 x1 x2 x3 x4 x5 x6 x7 Hintless = request.apply_writer_guards x0 x1 x2 x3 x4 x5 x6 x7 Plainly := by
  simp only [request.apply_writer_guards, apply_writer_guards_loop]

theorem apply_writer_names_loop_body (x0 x1 x2 x3 x4 x5 x6 x7) :
    request.apply_writer_names_loop.body x0 x1 x2 x3 x4 Hintless x5 x6 x7 = request.apply_writer_names_loop.body x0 x1 x2 x3 x4 Plainly x5 x6 x7 := by
  simp only [request.apply_writer_names_loop.body, apply_writer_guards]

theorem apply_writer_names_loop (x0 x1 x2 x3 x4 x5 x6 x7) :
    request.apply_writer_names_loop x0 x1 x2 x3 x4 x5 x6 x7 Hintless = request.apply_writer_names_loop x0 x1 x2 x3 x4 x5 x6 x7 Plainly := by
  simp only [request.apply_writer_names_loop, apply_writer_names_loop_body]

theorem apply_writer_names (x0 x1 x2 x3 x4 x5 x6 x7) :
    request.apply_writer_names x0 x1 x2 x3 x4 x5 x6 x7 Hintless = request.apply_writer_names x0 x1 x2 x3 x4 x5 x6 x7 Plainly := by
  simp only [request.apply_writer_names, apply_writer_names_loop]

theorem apply_writer_step (x0 x1 x2 x3 x4 x5 x6) :
    request.apply_writer_step x0 x1 x2 x3 x4 x5 x6 Hintless = request.apply_writer_step x0 x1 x2 x3 x4 x5 x6 Plainly := by
  simp only [request.apply_writer_step, apply_writer_names]

theorem apply_writer_loop_body (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18) :
    request.apply_writer_loop.body x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 Hintless x11 x12 x13 x14 x15 x16 x17 x18 = request.apply_writer_loop.body x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 Plainly x11 x12 x13 x14 x15 x16 x17 x18 := by
  simp only [request.apply_writer_loop.body, apply_writer_step]

theorem apply_writer_loop (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18) :
    request.apply_writer_loop x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 Hintless x14 x15 x16 x17 x18 = request.apply_writer_loop x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 Plainly x14 x15 x16 x17 x18 := by
  simp only [request.apply_writer_loop, apply_writer_loop_body]

theorem apply_writer (x0 x1 x2 x3 x4 x5) :
    request.apply_writer x0 x1 x2 x3 x4 x5 Hintless = request.apply_writer x0 x1 x2 x3 x4 x5 Plainly := by
  simp only [request.apply_writer, apply_writer_loop]

theorem item_address (x0 x1 x2 x3 x4) :
    request.item_address x0 x1 x2 x3 x4 Hintless = request.item_address x0 x1 x2 x3 x4 Plainly := by
  simp only [request.item_address, bind_one]

theorem name_items_loop_body (x0 x1 x2 x3 x4 x5 x6) :
    request.name_items_loop.body x0 x1 x2 x3 Hintless x4 x5 x6 = request.name_items_loop.body x0 x1 x2 x3 Plainly x4 x5 x6 := by
  simp only [request.name_items_loop.body, item_address]

theorem name_items_loop (x0 x1 x2 x3 x4 x5 x6) :
    request.name_items_loop x0 x1 x2 x3 x4 Hintless x5 x6 = request.name_items_loop x0 x1 x2 x3 x4 Plainly x5 x6 := by
  simp only [request.name_items_loop, name_items_loop_body]

theorem name_items (x0 x1 x2 x3 x4) :
    request.name_items x0 x1 x2 x3 x4 Hintless = request.name_items x0 x1 x2 x3 x4 Plainly := by
  simp only [request.name_items, name_items_loop]

theorem bind_item_addresses (x0 x1 x2) :
    request.bind_item_addresses x0 x1 x2 Hintless = request.bind_item_addresses x0 x1 x2 Plainly := by
  simp only [request.bind_item_addresses, name_items]

theorem bind_item_checks_loop_body (x0 x1 x2 x3 x4 x5 x6 x7 x8) :
    request.bind_item_checks_loop.body x0 x1 x2 x3 x4 x5 x6 Hintless x7 x8 = request.bind_item_checks_loop.body x0 x1 x2 x3 x4 x5 x6 Plainly x7 x8 := by
  simp only [request.bind_item_checks_loop.body, bind_one]

theorem bind_item_checks_loop (x0 x1 x2 x3 x4 x5 x6 x7 x8) :
    request.bind_item_checks_loop x0 x1 x2 x3 x4 x5 x6 x7 x8 Hintless = request.bind_item_checks_loop x0 x1 x2 x3 x4 x5 x6 x7 x8 Plainly := by
  simp only [request.bind_item_checks_loop, bind_item_checks_loop_body]

theorem bind_item_checks (x0 x1 x2 x3 x4 x5) :
    request.bind_item_checks x0 x1 x2 x3 x4 x5 Hintless = request.bind_item_checks x0 x1 x2 x3 x4 x5 Plainly := by
  simp only [request.bind_item_checks, collect_permission, bind_item_checks_loop]

theorem collect_requirement_loop_body (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) :
    request.collect_requirement_loop.body x0 x1 x2 x3 x4 x5 x6 x7 Hintless x8 x9 x10 x11 = request.collect_requirement_loop.body x0 x1 x2 x3 x4 x5 x6 x7 Plainly x8 x9 x10 x11 := by
  simp only [request.collect_requirement_loop.body, bind_item_checks]

theorem collect_requirement_loop (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) :
    request.collect_requirement_loop x0 x1 x2 x3 x4 x5 x6 x7 x8 Hintless x9 x10 x11 = request.collect_requirement_loop x0 x1 x2 x3 x4 x5 x6 x7 x8 Plainly x9 x10 x11 := by
  simp only [request.collect_requirement_loop, collect_requirement_loop_body]

theorem collect_requirement (x0 x1 x2 x3 x4) :
    request.collect_requirement x0 x1 x2 x3 x4 Hintless = request.collect_requirement x0 x1 x2 x3 x4 Plainly := by
  simp only [request.collect_requirement, collect_permission, collect_requirement_loop]

theorem bind_message_with_aliases_loop0_body (x0 x1 x2 x3 x4) :
    request.bind_message_with_aliases_loop0.body x0 x1 Hintless x2 x3 x4 = request.bind_message_with_aliases_loop0.body x0 x1 Plainly x2 x3 x4 := by
  simp only [request.bind_message_with_aliases_loop0.body, collect_requirement]

theorem bind_message_with_aliases_loop0 (x0 x1 x2 x3 x4) :
    request.bind_message_with_aliases_loop0 x0 x1 Hintless x2 x3 x4 = request.bind_message_with_aliases_loop0 x0 x1 Plainly x2 x3 x4 := by
  simp only [request.bind_message_with_aliases_loop0, bind_message_with_aliases_loop0_body]

theorem bind_message_with_aliases (x0 x1) :
    request.bind_message_with_aliases x0 x1 Hintless = request.bind_message_with_aliases x0 x1 Plainly := by
  simp only [request.bind_message_with_aliases, batch_parent, singular_target, apply_writer, bind_item_addresses, bind_message_with_aliases_loop0]

theorem bind_with_aliases (x0 x1 x2) :
    request.bind_with_aliases x0 x1 x2 Hintless = request.bind_with_aliases x0 x1 x2 Plainly := by
  simp only [request.bind_with_aliases, bind_message_with_aliases]

#print axioms bind_with_aliases
end AuthzProof.Hintless
