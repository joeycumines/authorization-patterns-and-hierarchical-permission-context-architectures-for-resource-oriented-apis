module
public import Generated

@[expose] public section
open Aeneas.Bounded

namespace AuthzProof.History

/-! Lift a one-call equivalence to an arbitrary finite sequence. Recording
each intermediate state makes the result usable even when the next input
was chosen after observing the previous output. No new loop bound is
needed for a sequence of separate public calls. -/

variable {S I O : Type}

inductive Trace (step : S → I → O × S → Prop) : S → List I → List (O × S) → S → Prop
  | nil {s} : Trace step s [] [] s
  | cons {s i o is os last} : step s i o → Trace step o.2 is os last →
      Trace step s (i :: is) (o :: os) last

theorem Trace.append {step : S → I → O × S → Prop} {s is os mid js ps last}
    (left : Trace step s is os mid) (right : Trace step mid js ps last) :
    Trace step s (is ++ js) (os ++ ps) last := by
  induction left with
  | nil => exact right
  | cons first _ ih => exact .cons first (ih right)

def Executes (call : S → I → Result (O × S)) (s : S) (i : I) (o : O × S) :=
  call s i = .ok o

/-- To extend a protocol, add its input and observable reply to the call
wrapper, then describe each allowed result and state by a law constructor.
Prove that some constructor applies, each constructor executes, and
each preserves the invariant. Determinism of the generated call gives
uniqueness and the converse for free. For a protocol allowing several
outcomes, include the choice in the explicit environment before using
this exact theorem. See ClientHistory.client_history for the instantiation. -/
theorem compose (call : S → I → Result (O × S)) (law : S → I → O × S → Prop) (inv : S → Prop)
    (enabled : ∀ s, inv s → ∀ i, ∃ o, law s i o)
    (sound : ∀ {s i o}, law s i o → inv s → call s i = .ok o)
    (preserve : ∀ {s i o}, law s i o → inv s → inv o.2)
    (s : S) (initial : inv s) (inputs : List I) :
    ∃ outputs last, Trace (Executes call) s inputs outputs last ∧ inv last ∧
      ∀ os t, (Trace (Executes call) s inputs os t ↔ Trace law s inputs os t) ∧
        (Trace law s inputs os t ↔ os = outputs ∧ t = last) := by
  induction inputs generalizing s with
  | nil =>
    refine ⟨[],s,.nil,initial,fun os t => ?_⟩
    exact ⟨⟨fun h => by cases h; exact .nil, fun h => by cases h; exact .nil⟩,
      ⟨fun h => by cases h; exact ⟨rfl,rfl⟩, by rintro ⟨rfl,rfl⟩; exact .nil⟩⟩
  | cons i is ih =>
    obtain ⟨o,h⟩ := enabled s initial i
    have run := sound h initial
    obtain ⟨outs,last,rest,valid,exactly⟩ := ih o.2 (preserve h initial)
    refine ⟨o :: outs,last,.cons run rest,valid,fun os t => ?_⟩
    constructor
    · constructor
      · intro chain
        cases chain with
        | @cons _ _ a tail _ _ first more =>
          have eq : o = a := Result.ok.inj (run.symm.trans first)
          subst a
          exact .cons h ((exactly _ _).1.mp more)
      · intro chain
        cases chain with
        | @cons _ _ a _ _ _ first more =>
          have eq : o = a := Result.ok.inj (run.symm.trans (sound first initial))
          subst a
          exact .cons run ((exactly _ _).1.mpr more)
    · constructor
      · intro chain
        cases chain with
        | @cons _ _ a _ _ _ first more =>
          have eq : o = a := Result.ok.inj (run.symm.trans (sound first initial))
          subst a
          obtain ⟨rfl,rfl⟩ := (exactly _ _).2.mp more
          exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact .cons h ((exactly _ _).1.mp rest)

end AuthzProof.History
