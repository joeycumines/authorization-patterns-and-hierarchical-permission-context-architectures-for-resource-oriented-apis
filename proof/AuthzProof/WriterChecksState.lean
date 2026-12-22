module
public import AuthzProof.BinderItems
public import AuthzProof.BinderVerified

/-! Guard checks either append to the operation or update one original item
    slot. Padding creates empty slots and never shifts a supplied item. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
namespace AuthzProof.Binder
open Gives Triple

abbrev CheckPair := alloc.vec.Vec request.Check × alloc.vec.Vec request.Item

def Slot (xs : List request.Item) (i : Std.Usize) : request.Item := (xs[i.val]?).getD EmptyItem

def GuardRoom (per : Bool) (i : Std.Usize) (n : Nat) (st : CheckPair) : Prop :=
  (per = false → st.1.val.length + n < UScalarTy.Usize.size) ∧
  (per = true → i.val + 1 < UScalarTy.Usize.size ∧ (Slot st.2.val i).checks.val.length + n < UScalarTy.Usize.size)

theorem GuardRoom.less {per i n st} (h : GuardRoom per i n st) {k} (le : k ≤ n) :
    GuardRoom per i k st := ⟨fun e => by have := h.1 e; omega, fun e => ⟨(h.2 e).1, by have := (h.2 e).2; omega⟩⟩

theorem Appended.slot {i c op xs out} (h : Appended true i c op xs out) :
    (Slot out.2.val i).checks.val = (Slot xs i).checks.val ++ [c] := by
  obtain ⟨padded, it, reserved, atI, _, checks, grow, set⟩ := h
  have inside := Reserved.inside reserved
  have old : Slot xs i = it := by
    rw [reserved.2] at atI
    unfold Slot
    by_cases lt : i.val < xs.length
    · rw [List.getElem?_append_left lt] at atI
      simp [atI]
    · rw [List.getElem?_append_right (Nat.le_of_not_gt lt), List.getElem?_replicate,
        ite_eq_left (by omega)] at atI
      simp [List.getElem?_eq_none (Nat.le_of_not_gt lt), ← Option.some.inj atI]
  rw [old]
  simp [Slot, set, List.getElem?_set_self inside, grow]

theorem GuardRoom.after {per i n before after c} (room : GuardRoom per i (n + 1) before)
    (added : Appended per i c before.1.val before.2.val after) :
    GuardRoom per i n after := by
  cases per
  · have before := room.1 rfl
    have len : after.1.val.length = _ := congrArg List.length added.1
    refine ⟨fun _ => ?_, by simp⟩
    simp at len
    omega
  · obtain ⟨index, room⟩ := room.2 rfl
    have len := congrArg List.length added.slot
    simp only [List.length_append, List.length_singleton] at len
    exact ⟨by simp, fun _ => ⟨index, by omega⟩⟩

theorem push_guard (w : descriptor.Writer) (i : Std.Usize) (c : request.Check) (st : CheckPair)
    (room : GuardRoom w.binding.per_item i 1 st) :
    Gives Eq (request.push_writer_check w i c st.1 st.2) (Appended w.binding.per_item i c st.1.val st.2.val) := by
  by_cases per : w.binding.per_item = true
  · exact push_writer_check w i c st.1 st.2 room.1 (fun e => (room.2 e).1)
      (fun it atI => by simpa [Slot, atI] using (room.2 per).2)
  · have whole := Bool.eq_false_iff.mpr per
    obtain ⟨op, e, appended⟩ := total (push_spec st.1 c) (room.1 whole)
    unfold request.push_writer_check Appended
    simp only [ite_eq_right per, e, bind_ok]
    refine (ret rfl).same fun out => ?_
    exact ⟨fun h => Prod.ext (Slice.val_inj (h.1.trans appended.symm)) (Slice.val_inj h.2),
      fun h => h.symm ▸ ⟨appended, rfl⟩⟩

inductive GuardAppends (per : Bool) (i : Std.Usize) : List request.Check → CheckPair → CheckPair → Prop
  | nil : GuardAppends per i [] st st
  | cons : Appended per i c st.1.val st.2.val next → GuardAppends per i cs next out →
      GuardAppends per i (c :: cs) st out

theorem GuardAppends.append {per i cs ds start mid out}
    (first : GuardAppends per i cs start mid) (last : GuardAppends per i ds mid out) :
    GuardAppends per i (cs ++ ds) start out := by
  induction first with
  | nil => exact last
  | cons head _ ih => exact .cons head (ih last)

theorem GuardAppends.room {per i cs start out} (p : GuardAppends per i cs start out) {n}
    (h : GuardRoom per i (n + cs.length) start) : GuardRoom per i n out := by
  induction p with
  | nil => exact h
  | cons head _ ih => exact ih (GuardRoom.after (by simpa [Nat.add_assoc] using h) head)

end AuthzProof.Binder
