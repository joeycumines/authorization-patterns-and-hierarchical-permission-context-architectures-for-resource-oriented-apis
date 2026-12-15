module
public import AuthzProof.Laws

/-!
Composition rules for extracted functions. `Exact` includes totality:
neither an exhausted loop nor a panic can count as a Rust refusal.
`FollowedBy` describes the first failing check, independently of the
translation of `?`. The continuation law is needed only on accepted inputs.
-/
@[expose] public section
open Aeneas.Bounded
namespace AuthzProof

structure Exact (call : Result α) (meaning : α → Prop) : Prop where
  total : ∃ x, call = .ok x
  iff : ∀ x, call = .ok x ↔ meaning x

theorem Exact.out {call : Result α} {meaning} (h : Exact call meaning) :
    ∃ x, call = .ok x ∧ meaning x := by
  obtain ⟨x, eq⟩ := h.total
  exact ⟨x, eq, (h.iff x).mp eq⟩

theorem Exact.unique {call : Result α} {meaning} (h : Exact call meaning)
    {x y} (left : meaning x) (right : meaning y) : x = y :=
  Result.ok.inj (((h.iff x).mpr left).symm.trans ((h.iff y).mpr right))

theorem Exact.of_result {call : Result α} {meaning : α → Prop} {x}
    (computed : call = .ok x) (law : ∀ y, meaning y ↔ y = x) : Exact call meaning := by
  refine ⟨⟨x, computed⟩, fun y => ?_⟩
  rw [computed, Result.ok.injEq, law, eq_comm]

theorem Exact.of_total {call : Result α} {meaning : α → Prop}
    (total : ∃ x, call = .ok x ∧ meaning x)
    (unique : ∀ ⦃x y⦄, meaning x → meaning y → x = y) : Exact call meaning := by
  obtain ⟨x, computed, spec⟩ := total
  exact .of_result computed fun _ => ⟨fun other => unique other spec, fun h => h.symm ▸ spec⟩

def Check (condition : Prop) (error : ε) : core.result.Result Unit ε → Prop
  | .Ok _ => condition
  | .Err e => ¬ condition ∧ e = error

theorem Exact.accept {call : Result (core.result.Result Unit ε)} {p : Prop} {e}
    (computed : call = .ok (.Ok ())) (yes : p) : Exact call (Check p e) := by
  apply Exact.of_result computed
  intro r
  cases r <;> simp [Check, yes]

theorem Exact.reject {call : Result (core.result.Result Unit ε)} {p : Prop} {e}
    (computed : call = .ok (.Err e)) (no : ¬ p) : Exact call (Check p e) := by
  apply Exact.of_result computed
  intro r
  cases r <;> simp [Check, no]

def FollowedBy (first : core.result.Result α ε → Prop)
    (next : α → core.result.Result β ε → Prop) (out : core.result.Result β ε) : Prop :=
  (∃ e, first (.Err e) ∧ out = .Err e) ∨ (∃ x, first (.Ok x) ∧ next x out)

theorem check_pass {p : Prop} (yes : p) (e : ε)
    (next : Unit → core.result.Result α ε → Prop) :
    FollowedBy (Check p e) next = next () := by
  funext r
  apply propext
  constructor
  · rintro (⟨_, ⟨no, _⟩, _⟩ | ⟨⟨⟩, _, pass⟩)
    · exact (no yes).elim
    · exact pass
  · exact fun h => .inr ⟨(), yes, h⟩

@[simp] theorem followed_ok {first : core.result.Result α ε → Prop}
    {next : α → core.result.Result β ε → Prop} {x} :
    FollowedBy first next (.Ok x) ↔ ∃ v, first (.Ok v) ∧ next v (.Ok x) := by
  simp [FollowedBy]

@[simp] theorem followed_err {first : core.result.Result α ε → Prop}
    {next : α → core.result.Result β ε → Prop} {e} :
    FollowedBy first next (.Err e) ↔ first (.Err e) ∨ ∃ v, first (.Ok v) ∧ next v (.Err e) := by
  simp [FollowedBy]

theorem Exact.chain {call : Result (core.result.Result α ε)} {first}
    {k : core.result.Result α ε → Result (core.result.Result β ε)} {next}
    (h : Exact call first)
    (refuse : ∀ e, first (.Err e) → k (.Err e) = .ok (.Err e))
    (proceed : ∀ v, first (.Ok v) → Exact (k (.Ok v)) (next v)) :
    Exact (call >>= k) (FollowedBy first next) := by
  obtain ⟨r, computed, spec⟩ := h.out
  rw [computed, bind_ok]
  cases r with
  | Err e =>
    apply Exact.of_result (refuse e spec)
    intro out
    constructor
    · rintro (⟨_, he, rfl⟩ | ⟨_, hv, _⟩)
      · exact congrArg core.result.Result.Err (core.result.Result.Err.inj (h.unique he spec))
      · cases h.unique hv spec
    · exact fun eq => .inl ⟨e, spec, eq⟩
  | Ok v =>
    have later := proceed v spec
    refine ⟨later.total, fun out => ?_⟩
    rw [later.iff]
    refine ⟨fun good => .inr ⟨v, spec, good⟩, ?_⟩
    rintro (⟨_, he, _⟩ | ⟨_, hv, good⟩)
    · cases h.unique he spec
    · cases h.unique hv spec; exact good

end AuthzProof
