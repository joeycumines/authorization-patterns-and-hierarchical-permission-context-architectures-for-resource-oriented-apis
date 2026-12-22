module
public import AuthzProof.GuardRules

/-! Nothing a mask path writes lies outside the resource (§4.5), so a write of the whole resource
    covers every one of them. -/

@[expose] public section
open Aeneas.Bounded authz
open scoped Classical

namespace AuthzProof.GuardsReach
open GuardRules
open GuardsTotal (Members)

/-- The message types of the resource: its own, and every type below it. -/
inductive Reach (ms : List Members) : Nat → Prop
  | resource : ms ≠ [] → Reach ms 0
  | inner {i at_ m c} : Reach ms i → Holds ms i at_ m → m.child = some c → Reach ms c.val

/-- The message type a place is in. -/
def type : Place → Nat
  | .message i => i
  | .element i => i

theorem stands_reach {ms ts p} (h : Stands ms ts p) : Reach ms (type p) := by
  induction h with
  | resource h => exact .resource h
  | next _ s ih =>
    cases s with
    | key => exact ih
    | field held _ child =>
      have := ih.inner held child
      unfold into; split <;> exact this

theorem named_reach {ms clears ts i j} (h : Named ms clears ts i j) : Reach ms i := by
  obtain ⟨_, _, _, _, _, s, _⟩ := h; exact stands_reach s
theorem cleared_reach {ms clears ts i j} (h : Cleared ms clears ts i j) : Reach ms i := by
  obtain ⟨_, _, _, _, _, _, _, s, _⟩ := h; exact stands_reach s
theorem fills_reach {ms clears ts i} (h : Fills ms clears ts i) : Reach ms i := by
  rcases h with s | s | ⟨_, _, _, _, c, held, child, rfl⟩
  · exact stands_reach s
  · exact stands_reach s
  · exact (cleared_reach c).inner held child

theorem holds_some {ms : List Members} {i j m} (h : Holds ms i j m) : ms ≠ [] := by
  rintro rfl; obtain ⟨_, e, _⟩ := h; simp at e

section
variable {op : descriptor.Write} {ms : List Members} {s : guards.Selection}

/-- If every field is written, the whole messages are exactly those of the resource. -/
theorem whole_everything (all : Everything op ms s) (some_message : ms ≠ []) {i} : Whole op ms s i ↔ Reach ms i := by
  constructor
  · intro h
    induction h with
    | everything => exact .resource some_message
    | filled _ _ f => exact fills_reach f
    | inner _ held child ih => exact ih.inner held child
  · intro h
    induction h with
    | resource => exact .everything all
    | inner _ held child ih => exact .inner ih held child

theorem written_everything (all : Everything op ms s) {i j m} (held : Holds ms i j m) : Written op ms s i j ↔ Reach ms i := by
  have whole := whole_everything all (holds_some held) (i := i)
  constructor
  · rintro (h | ⟨_, _, _, _, _, n | c⟩)
    · exact whole.mp h
    · exact named_reach n
    · exact cleared_reach c
  · exact fun h => .inl (whole.mpr h)
end

end AuthzProof.GuardsReach
