module
public import AuthzProof.Gives

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Gives

variable {α σ δ γ τ : Type}

theorem indexed_any (slice : Slice α) (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (P : α → Prop)
    (last : ∀ i : Std.Usize, i.val = slice.val.length → body i = .ok (.done false))
    (turn : ∀ (i j : Std.Usize) (x : α), i.val < slice.val.length →
      slice.val[i.val]? = some x → j.val = i.val + 1 →
      (P x ∧ body i = .ok (.done true)) ∨ (¬ P x ∧ body i = .ok (.cont j))) :
    ∃ b, iterate body UScalarTy.Usize.size ⟨0,by decide⟩ = .ok b ∧ (b = true ↔ ∃ x ∈ slice.val, P x) := by
  suffices aux : ∀ xs (i : Std.Usize) (n : Nat),
      i.val + xs.length = slice.val.length → slice.val.drop i.val = xs → xs.length < n →
      ∃ b, iterate body n i = .ok b ∧ (b = true ↔ ∃ x ∈ xs, P x) from
    aux slice.val ⟨0,by decide⟩ _ (Nat.zero_add _) rfl slice.bound
  intro xs
  induction xs with
  | nil =>
    intro i n len _ budget
    cases n with
    | zero => omega
    | succ n => exact ⟨false,by rw [iterate,last i len],by simp⟩
  | cons x xs ih =>
    intro i n len state budget
    rw [List.length_cons] at len budget
    have lt : i.val < slice.val.length := by omega
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at state
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt slice.bound⟩
    have at_x : slice.val[i.val]? = some x := by rw [List.getElem?_eq_getElem lt,state.1]
    cases n with
    | zero => omega
    | succ n =>
      rcases turn i j x lt at_x rfl with ⟨yes,stop⟩ | ⟨no,next⟩
      · exact ⟨true,by rw [iterate,stop],by simp [yes]⟩
      obtain ⟨b,run,spec⟩ := ih j n (by dsimp [j];omega) state.2 (by omega)
      exact ⟨b,by rw [iterate,next];exact run,by simpa [no] using spec⟩

inductive Advanced (pack : σ → Std.Usize → δ) (V : γ → Ans τ → Prop) (j : Std.Usize) :
    ControlFlow δ γ → Ans σ → Prop where
  | on {s} : Advanced pack V j (.cont (pack s j)) (.Ok s)
  | err {c e} : V c (.Err e) → Advanced pack V j (.done c) (.Err e)

/-- An increasing usize cursor visiting a slice. The loop may carry several
accumulators, so pack describes the translated tuple layout. -/
theorem indexed {body : δ → Result (ControlFlow δ γ)} {V : γ → Ans τ → Prop} {step stop}
    (slice : Slice α) (pack : σ → Std.Usize → δ) (Inv : List α → σ → Prop)
    (last : ∀ i : Std.Usize, i.val = slice.val.length →
      ∀ s, Inv [] s → Gives (Ended V) (body (pack s i)) (stop s))
    (turn : ∀ (i j : Std.Usize) (x : α) xs s, i.val < slice.val.length →
      slice.val[i.val]? = some x → j.val = i.val + 1 → Inv (x :: xs) s →
      Gives (Advanced pack V j) (body (pack s i)) (step s x) ∧
      ∀ w, step s x (.Ok w) → Inv xs w)
    (s : σ) (inv : Inv slice.val s) :
    Gives V (iterate body UScalarTy.Usize.size (pack s ⟨0, by decide⟩)) (Goes step stop s slice.val) := by
  suffices aux : ∀ (xs : List α) (s : σ) (i : Std.Usize) (n : Nat),
      i.val + xs.length = slice.val.length → slice.val.drop i.val = xs →
      Inv xs s → xs.length < n → Gives V (iterate body n (pack s i)) (Goes step stop s xs) from
    aux _ _ ⟨0, by decide⟩ _ (Nat.zero_add _) (by simp) inv slice.bound
  intro xs
  induction xs with
  | nil =>
    intro s i n len _ h fuel
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨_, b, e, ⟨v⟩, q⟩ := last i len s h
      refine ⟨_, b, by rw [iterate, e], v, fun y => ⟨fun g => ?_, fun g => .nil ((q y).mpr g)⟩⟩
      cases g with | nil g => exact (q y).mp g
  | cons x xs ih =>
    intro s i n len drop h fuel
    simp only [List.length_cons] at len fuel
    cases n with
    | zero => omega
    | succ n =>
      have bound := slice.bound
      let j : Std.Usize := ⟨i.val + 1, by omega⟩
      have here : slice.val[i.val]? = some x := by
        simpa using congrArg List.head? drop
      obtain ⟨⟨_, r, e, v, q⟩, keep⟩ := turn i j x xs s (by omega) here rfl h
      cases v with
      | @on w =>
        have st := (q _).mpr rfl
        obtain ⟨c, b, e', v, q'⟩ := ih w j n (by dsimp [j]; omega)
          (by dsimp [j]; rw [← List.tail_drop, drop]; rfl) (keep w st) (by omega)
        refine ⟨c, b, by rw [iterate, e]; exact e', v, fun y => ⟨fun g => ?_, fun g => .on st ((q' y).mpr g)⟩⟩
        cases g with
        | err g => cases (q _).mp g
        | on g tail => cases (q _).mp g; exact (q' y).mp tail
      | @err c er v =>
        refine ⟨c, .Err er, by rw [iterate, e], v, fun y => ⟨fun g => ?_, fun g => g ▸ .err ((q _).mpr rfl)⟩⟩
        cases g with
        | err g => cases (q _).mp g; rfl
        | on g _ => cases (q _).mp g

end AuthzProof.Gives
