module
public import AuthzProof.Laws

/-! Saying at once that a call returns and exactly what it returns.

`Gives V x Q`: the call `x` returns a value, that value stands for `b` in the sense of `V`, and the rule `Q`
holds of `b` and of nothing else. So `x` neither panics nor runs on, `Q` is sound and complete for it, and `Q`
has exactly one answer. There is one law for each way the translation puts calls together. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter (Iter)

namespace AuthzProof

def Gives {β γ : Type} (V : γ → β → Prop) (x : Result γ) (Q : β → Prop) : Prop :=
  ∃ c b, x = .ok c ∧ V c b ∧ ∀ b', Q b' ↔ b' = b

namespace Gives
variable {α β γ δ σ τ ε : Type} {V : γ → β → Prop}

/-- What registration functions return. -/
abbrev Ans (α : Type) := core.result.Result α descriptor.RegistrationError

/-! ## Rules -/

/-- The first rule's success goes on to the second. Its error is the answer. -/
def Then (P : core.result.Result α ε → Prop) (Q : α → core.result.Result β ε → Prop) (o : core.result.Result β ε) : Prop :=
  (∃ a, P (.Ok a) ∧ Q a o) ∨ ∃ e, P (.Err e) ∧ o = .Err e

/-- If `p` holds the first rule speaks, and otherwise the second. -/
def Pick (p : Prop) (P Q : β → Prop) (o : β) : Prop := (p ∧ P o) ∨ (¬ p ∧ Q o)

/-- Each item in order moves the state on, until one gives an error. `stop` says what the last state gives. -/
inductive Goes (step : σ → α → core.result.Result σ ε → Prop) (stop : σ → core.result.Result τ ε → Prop) :
    σ → List α → core.result.Result τ ε → Prop
  | nil {s r} : stop s r → Goes step stop s [] r
  | err {s x xs e} : step s x (.Err e) → Goes step stop s (x :: xs) (.Err e)
  | on {s s' x xs r} : step s x (.Ok s') → Goes step stop s' xs r → Goes step stop s (x :: xs) r

/-! ## What a returned value stands for -/

/-- A function that also returns the state it changed: an error leaves no state to speak of. -/
inductive Settled : core.result.Result Unit ε × σ → core.result.Result σ ε → Prop
  | ok {s} : Settled (.Ok (), s) (.Ok s)
  | err {e s} : Settled (.Err e, s) (.Err e)

/-- One turn of a loop that has `xs` left. -/
inductive Turned (V : γ → core.result.Result τ ε → Prop) (xs : List α) :
    ControlFlow (Iter α × σ) γ → core.result.Result σ ε → Prop
  | on {s} : Turned V xs (.cont (⟨xs⟩, s)) (.Ok s)
  | err {c e} : V c (.Err e) → Turned V xs (.done c) (.Err e)

/-- The end of a loop. -/
inductive Ended (V : γ → β → Prop) : ControlFlow δ γ → β → Prop
  | done {c b} : V c b → Ended V (.done c) b

/-! ## Laws -/

theorem total {x : Result γ} {Q} (h : Gives V x Q) : ∃ c, x = .ok c := by obtain ⟨c, _, e, _⟩ := h; exact ⟨c, e⟩

theorem iff {x : Result β} {Q} (h : Gives Eq x Q) (r : β) : x = .ok r ↔ Q r := by
  obtain ⟨c, b, rfl, rfl, q⟩ := h
  rw [q, Result.ok.injEq]; exact eq_comm

theorem unique {x : Result γ} {Q a b} (h : Gives V x Q) (p : Q a) (q : Q b) : a = b := by
  obtain ⟨_, _, _, _, u⟩ := h; rw [(u a).mp p, (u b).mp q]

/-- A call proved exact by other means. -/
theorem of_total {x : Result β} {Q : β → Prop} (t : ∃ r, x = .ok r ∧ Q r) (u : ∀ a b, Q a → Q b → a = b) : Gives Eq x Q := by
  obtain ⟨r, e, q⟩ := t; exact ⟨r, r, e, rfl, fun b => ⟨fun h => u _ _ h q, fun h => h ▸ q⟩⟩
theorem of_iff {x : Result β} {Q : β → Prop} (t : ∃ r, x = .ok r) (i : ∀ r, x = .ok r ↔ Q r) : Gives Eq x Q := by
  obtain ⟨r, e⟩ := t
  exact of_total ⟨r, e, (i r).mp e⟩ fun a b p q => Result.ok.inj (((i a).mpr p).symm.trans ((i b).mpr q))

/-- The same rule in other words. -/
theorem same {x : Result γ} {Q Q' : β → Prop} (h : Gives V x Q) (i : ∀ b, Q' b ↔ Q b) : Gives V x Q' := by
  obtain ⟨c, b, e, v, q⟩ := h; exact ⟨c, b, e, v, fun b' => (i b').trans (q b')⟩

theorem ret {c b} (v : V c b) : Gives V (.ok c) (· = b) := ⟨c, b, rfl, v, fun _ => Iff.rfl⟩

/-- A call whose value is known. -/
theorem known {x : Result δ} {d} {g : δ → Result γ} {Q} (e : x = .ok d) (h : Gives V (g d) Q) : Gives V (x >>= g) Q := by
  rw [e]; exact h

/-- The operator `?`. -/
theorem tries {x : Result (core.result.Result α ε)} {P} {Q : α → core.result.Result β ε → Prop} {V : γ → core.result.Result β ε → Prop}
    {g : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α → Result γ} (hx : Gives Eq x P)
    (on : ∀ a, P (.Ok a) → Gives V (g (.Continue a)) (Q a))
    (off : ∀ e, ∃ c, g (.Break (.Err e)) = .ok c ∧ V c (.Err e)) :
    Gives V (x >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= g) (Then P Q) := by
  obtain ⟨r, _, rfl, rfl, u⟩ := hx
  cases r with
  | Ok a =>
    obtain ⟨c, b, e, v, q⟩ := on a ((u _).mpr rfl)
    refine ⟨c, b, e, v, fun b' => ⟨?_, fun h => .inl ⟨a, (u _).mpr rfl, (q b').mpr h⟩⟩⟩
    rintro (⟨a', p, q'⟩ | ⟨e', p, _⟩)
    · cases (u _).mp p; exact (q b').mp q'
    · cases (u _).mp p
  | Err e =>
    obtain ⟨c, e', v⟩ := off e
    refine ⟨c, .Err e, e', v, fun b' => ⟨?_, fun h => .inr ⟨e, (u _).mpr rfl, h⟩⟩⟩
    rintro (⟨a', p, _⟩ | ⟨e', p, h⟩)
    · cases (u _).mp p
    · cases (u _).mp p; exact h

/-- The operator `?` on a call that also changes the state. -/
theorem tries_state {x : Result (core.result.Result Unit ε × σ)} {P} {Q : σ → core.result.Result β ε → Prop}
    {V : γ → core.result.Result β ε → Prop} {g : core.result.Result Unit ε × σ → Result γ} (hx : Gives Settled x P)
    (on : ∀ s, P (.Ok s) → Gives V (g (.Ok (), s)) (Q s)) (off : ∀ e s, ∃ c, g (.Err e, s) = .ok c ∧ V c (.Err e)) :
    Gives V (x >>= g) (Then P Q) := by
  obtain ⟨c, r, rfl, v, u⟩ := hx
  cases v with
  | @ok s =>
    obtain ⟨c, b, e, v, q⟩ := on s ((u _).mpr rfl)
    refine ⟨c, b, e, v, fun b' => ⟨?_, fun h => .inl ⟨s, (u _).mpr rfl, (q b').mpr h⟩⟩⟩
    rintro (⟨a', p, q'⟩ | ⟨e', p, _⟩)
    · cases (u _).mp p; exact (q b').mp q'
    · cases (u _).mp p
  | @err e s =>
    obtain ⟨c, e', v⟩ := off e s
    refine ⟨c, .Err e, e', v, fun b' => ⟨?_, fun h => .inr ⟨e, (u _).mpr rfl, h⟩⟩⟩
    rintro (⟨a', p, _⟩ | ⟨e', p, h⟩)
    · cases (u _).mp p
    · cases (u _).mp p; exact h

theorem pick {p : Prop} [Decidable p] {x y : Result γ} {P Q : β → Prop} (hx : p → Gives V x P) (hy : ¬ p → Gives V y Q) :
    Gives V (if p then x else y) (Pick p P Q) := by
  split
  · rename_i h; exact (hx h).same fun b => ⟨fun | .inl k => k.2 | .inr k => (k.1 h).elim, fun k => .inl ⟨h, k⟩⟩
  · rename_i h; exact (hy h).same fun b => ⟨fun | .inl k => (h k.1).elim | .inr k => k.2, fun k => .inr ⟨h, k⟩⟩

/-- A loop over a list. `Inv` is what each turn keeps true of the items left and the state. -/
theorem each {body : Iter α × σ → Result (ControlFlow (Iter α × σ) γ)} {V : γ → core.result.Result τ ε → Prop} {step stop}
    (Inv : List α → σ → Prop) (last : ∀ s, Inv [] s → Gives (Ended V) (body (⟨[]⟩, s)) (stop s))
    (turn : ∀ x xs s, Inv (x :: xs) s → Gives (Turned V xs) (body (⟨x :: xs⟩, s)) (step s x) ∧ ∀ s', step s x (.Ok s') → Inv xs s')
    (xs : List α) (s : σ) (inv : Inv xs s) : Gives V (loop body (⟨xs⟩, s)) (Goes step stop s xs) := by
  change Gives V (iterate body (xs.length + 1) (⟨xs⟩, s)) _
  induction xs generalizing s with
  | nil =>
    obtain ⟨_, b, e, ⟨v⟩, q⟩ := last s inv
    refine ⟨_, b, by simp [iterate, e], v, fun b' => ⟨fun h => ?_, fun h => .nil ((q b').mpr h)⟩⟩
    cases h with | nil h => exact (q b').mp h
  | cons x xs ih =>
    obtain ⟨⟨_, r, e, v, q⟩, keep⟩ := turn x xs s inv
    cases v with
    | @on s' =>
      have st := (q _).mpr rfl
      obtain ⟨c, b, e', v, q'⟩ := ih s' (keep s' st)
      refine ⟨c, b, by rw [List.length_cons, iterate, e]; exact e', v, fun b' => ⟨fun h => ?_, fun h => .on st ((q' b').mpr h)⟩⟩
      cases h with
      | err h => cases (q _).mp h
      | on h g => cases (q _).mp h; exact (q' b').mp g
    | @err c e' v =>
      refine ⟨c, .Err e', by simp [iterate, e], v, fun b' => ⟨fun h => ?_, fun h => h ▸ .err ((q _).mpr rfl)⟩⟩
      cases h with
      | err h => cases (q _).mp h; rfl
      | on h g => cases (q _).mp h
/-! ## When the code keeps something else than the rule speaks of -/

/-- One turn of a loop that has `xs` left, where `R` says what the code's state stands for. -/
inductive TurnedAs {ρ : Type} (R : ρ → σ → Prop) (V : γ → core.result.Result τ ε → Prop) (xs : List α) :
    ControlFlow (Iter α × ρ) γ → core.result.Result σ ε → Prop
  | on {c s} : R c s → TurnedAs R V xs (.cont (⟨xs⟩, c)) (.Ok s)
  | err {c e} : V c (.Err e) → TurnedAs R V xs (.done c) (.Err e)

/-- A loop over a list. `Inv` relates what the code keeps to what the rule speaks of, for the items left. -/
theorem each_as {ρ : Type} {body : Iter α × ρ → Result (ControlFlow (Iter α × ρ) γ)} {V : γ → core.result.Result τ ε → Prop} {step stop}
    (Inv : List α → ρ → σ → Prop) (last : ∀ c s, Inv [] c s → Gives (Ended V) (body (⟨[]⟩, c)) (stop s))
    (turn : ∀ x xs c s, Inv (x :: xs) c s → Gives (TurnedAs (Inv xs) V xs) (body (⟨x :: xs⟩, c)) (step s x))
    (xs : List α) (c : ρ) (s : σ) (inv : Inv xs c s) : Gives V (loop body (⟨xs⟩, c)) (Goes step stop s xs) := by
  change Gives V (iterate body (xs.length + 1) (⟨xs⟩, c)) _
  induction xs generalizing c s with
  | nil =>
    obtain ⟨_, b, e, ⟨v⟩, q⟩ := last c s inv
    refine ⟨_, b, by simp [iterate, e], v, fun b' => ⟨fun h => ?_, fun h => .nil ((q b').mpr h)⟩⟩
    cases h with | nil h => exact (q b').mp h
  | cons x xs ih =>
    obtain ⟨_, r, e, v, q⟩ := turn x xs c s inv
    cases v with
    | @on c' s' rel =>
      have st := (q _).mpr rfl
      obtain ⟨d, b, e', v, q'⟩ := ih c' s' rel
      refine ⟨d, b, by rw [List.length_cons, iterate, e]; exact e', v, fun b' => ⟨fun h => ?_, fun h => .on st ((q' b').mpr h)⟩⟩
      cases h with
      | err h => cases (q _).mp h
      | on h g => cases (q _).mp h; exact (q' b').mp g
    | @err d e' v =>
      refine ⟨d, .Err e', by simp [iterate, e], v, fun b' => ⟨fun h => ?_, fun h => h ▸ .err ((q _).mpr rfl)⟩⟩
      cases h with
      | err h => cases (q _).mp h; rfl
      | on h g => cases (q _).mp h

/-- The operator `?` on a call that returns more than its result. -/
theorem tries_as {x : Result δ} {W : δ → core.result.Result α ε → Prop} {P} {Q : α → core.result.Result β ε → Prop}
    {V : γ → core.result.Result β ε → Prop} {g : δ → Result γ} (hx : Gives W x P)
    (on : ∀ c a, W c (.Ok a) → P (.Ok a) → Gives V (g c) (Q a)) (off : ∀ c e, W c (.Err e) → ∃ r, g c = .ok r ∧ V r (.Err e)) :
    Gives V (x >>= g) (Then P Q) := by
  obtain ⟨c, r, rfl, w, u⟩ := hx
  cases r with
  | Ok a =>
    obtain ⟨d, b, e, v, q⟩ := on c a w ((u _).mpr rfl)
    refine ⟨d, b, e, v, fun b' => ⟨?_, fun h => .inl ⟨a, (u _).mpr rfl, (q b').mpr h⟩⟩⟩
    rintro (⟨a', p, q'⟩ | ⟨e', p, _⟩)
    · cases (u _).mp p; exact (q b').mp q'
    · cases (u _).mp p
  | Err e =>
    obtain ⟨d, e', v⟩ := off c e w
    refine ⟨d, .Err e, e', v, fun b' => ⟨?_, fun h => .inr ⟨e, (u _).mpr rfl, h⟩⟩⟩
    rintro (⟨a', p, _⟩ | ⟨e', p, h⟩)
    · cases (u _).mp p
    · cases (u _).mp p; exact h
end Gives
end AuthzProof

/-! ## Rewriting rules, so that a rule given in parts matches a call that repeats what follows -/
namespace AuthzProof.Gives
variable {α β γ δ ε : Type}

theorem then_then (P : core.result.Result α ε → Prop) (Q : α → core.result.Result β ε → Prop) (R : β → core.result.Result γ ε → Prop) :
    Then (Then P Q) R = Then P fun a => Then (Q a) R := by
  funext o; apply propext; constructor
  · rintro (⟨b, ⟨a, p, q⟩ | ⟨e, _, h⟩, r⟩ | ⟨e, ⟨a, p, q⟩ | ⟨e', p, h⟩, rfl⟩)
    · exact .inl ⟨a, p, .inl ⟨b, q, r⟩⟩
    · cases h
    · exact .inl ⟨a, p, .inr ⟨e, q, rfl⟩⟩
    · cases h; exact .inr ⟨e, p, rfl⟩
  · rintro (⟨a, p, ⟨b, q, r⟩ | ⟨e, q, rfl⟩⟩ | ⟨e, p, rfl⟩)
    · exact .inl ⟨b, .inl ⟨a, p, q⟩, r⟩
    · exact .inr ⟨e, .inl ⟨a, p, q⟩, rfl⟩
    · exact .inr ⟨e, .inr ⟨e, p, rfl⟩, rfl⟩

theorem then_pick (p : Prop) (P Q : core.result.Result α ε → Prop) (R : α → core.result.Result β ε → Prop) :
    Then (Pick p P Q) R = Pick p (Then P R) (Then Q R) := by
  funext o; apply propext
  by_cases h : p <;> simp [Then, Pick, h]

theorem then_ok (a : α) (R : α → core.result.Result β ε → Prop) : Then (fun o => o = .Ok a) R = R a := by
  funext o; apply propext; simp [Then]
theorem then_err (e : ε) (R : α → core.result.Result β ε → Prop) : Then (fun o => o = .Err e) R = fun o => o = .Err e := by
  funext o; apply propext; simp [Then]

variable {V : γ → β → Prop} {c p q : Prop} [Decidable c] {x y : Result γ} {P Q : β → Prop}

theorem pick_iff (i : c ↔ p) (hx : p → Gives V x P) (hy : ¬ p → Gives V y Q) : Gives V (if c then x else y) (Pick p P Q) := by
  cases propext i; exact pick hx hy
/-- The same, with the branches the other way round. -/
theorem pick_not (i : c ↔ ¬ p) (hx : p → Gives V x P) (hy : ¬ p → Gives V y Q) : Gives V (if c then y else x) (Pick p P Q) := by
  split
  · rename_i h; exact (hy (i.mp h)).same fun b => ⟨fun | .inl k => (i.mp h k.1).elim | .inr k => k.2, fun k => .inr ⟨i.mp h, k⟩⟩
  · rename_i h
    have h' : p := Classical.byContradiction fun n => h (i.mpr n)
    exact (hx h').same fun b => ⟨fun | .inl k => k.2 | .inr k => (k.1 h').elim, fun k => .inl ⟨h', k⟩⟩

theorem pick_or : Pick (p ∨ q) P Q = Pick p P (Pick q P Q) := by
  funext o; apply propext; by_cases h : p <;> by_cases h' : q <;> simp [Pick, h, h']
theorem pick_true (h : p) : Pick p P Q = P := by funext o; apply propext; simp [Pick, h]
theorem pick_false (h : ¬ p) : Pick p P Q = Q := by funext o; apply propext; simp [Pick, h]
end AuthzProof.Gives
