module
public import AuthzProof.JsonLex

/-! Scanning a number reads exactly the number of the grammar.

Unfinished: `number_any` does not check yet. The walk leaves goals where an exponent follows a fraction,
because `exponent_tail` does not apply there. Nothing imports this file. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonRules
open Triple RequestTree

/-- The fraction before the place in the goal. -/
macro "fraction" : tactic => `(tactic| first
  | exact fraction_none (by assumption) (val_not (by assumption))
  | exact fraction_none (by assumption) (by decide)
  | exact fraction_out (by assumption)
  | exact fraction_some (by assumption) (val_of (by assumption)) (by assumption) (by assumption)
      (fun e => absurd (UScalar.val_eq_imp _ _ e) (by assumption)))

/-- Walk through what follows a whole part. -/
macro "after" sign:ident whole:ident on:ident : tactic => `(tactic| repeat' first
  | contradiction
  | with_reducible refine Meets.cases (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Meets.cases_bind (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Meets.assoc ?_
  | with_reducible refine Meets.pass ?_
  | with_reducible refine Meets.read (fun _ _ => ?_)
  | (refine exponent_tail steps $sign $whole (by fraction) ?_ (by assumption)
      (by first | exact .inl rfl | exact .inr rfl | exact .inl (val_of (by assumption)) | exact .inr (val_of (by assumption)))
     have := $on
     grind [DigitsAt])
  | with_reducible refine Meets.next (fun _ _ => ?_)
  | refine Meets.step steps (fun _ _ => ?_)
  | with_reducible refine Meets.ok ?_
  | with_reducible split
  | with_reducible simp only [])

/-- Everything that can follow a whole part. -/
macro "finish" sign:ident whole:ident on:ident : tactic => `(tactic| all_goals first
  | contradiction
  | (refine ⟨?_, ?_, number_at $sign $whole (by fraction) ?_⟩
     · have := $on; grind [DigitsAt]
     · have := $on; grind [DigitsAt]
     · first
        | exact exponent_out (by assumption)
        | exact exponent_none (by assumption) (val_never (by assumption)) (val_never (by assumption)))
  | (refine no_fraction $sign $whole ?_
     subst ‹_ = _›
     exact fraction_bad (by assumption) (val_of (by assumption)) (by assumption) (by assumption)))

set_option maxHeartbeats 4000000 in
theorem number_any (bytes : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜True⌝⦄ json.scan_number bytes start ⦃⇓? r => ⌜Scanned bytes.val start.val r⌝⦄ := by
  refine partial_iff.mpr fun _ => ?_
  change Meets _ _
  unfold json.scan_number
  refine sign_block fun j sign on => ?_
  refine Meets.cases (fun out => .ok (no_whole sign (whole_out (Nat.not_lt.mpr out)))) fun inside => ?_
  refine Meets.read fun b hb => ?_
  split
  · refine Meets.next fun k hk => ?_
    refine Meets.cases (fun lt => ?_) fun out => ?_
    · refine Meets.read fun c hc => ?_
      by_cases d : 48 ≤ c.val ∧ c.val ≤ 57
      · refine Meets.cases (fun _ => ?_) fun no => (no d.1).elim
        refine Meets.cases (fun _ => ?_) fun no => (no d.2).elim
        exact .ok (no_whole sign (whole_long hb rfl hk hc d))
      · have whole := whole_zero hb rfl hk hc d
        have on : start.val < k.val ∧ k.val ≤ bytes.val.length := ⟨by omega, by have : k.val < bytes.val.length := lt; omega⟩
        after sign whole on
        all_goals try exact absurd ⟨by assumption, by assumption⟩ d
        finish sign whole on
    · have whole := whole_end hb rfl hk out
      have on : start.val < k.val ∧ k.val ≤ bytes.val.length :=
        ⟨by omega, by have : j.val < bytes.val.length := Nat.not_le.mp inside; omega⟩
      after sign whole on
      finish sign whole on
  · refine Meets.cases (fun lo => ?_) fun no => .ok (no_whole sign (whole_bad hb fun d => ?_))
    · refine Meets.cases (fun hi => ?_) fun no => .ok (no_whole sign (whole_bad hb fun d => no d.2))
      refine Meets.next fun k hk => Meets.step steps fun m hm => ?_
      have whole := whole_more hb ⟨lo, hi⟩ hk hm
      have on : start.val < m.val ∧ m.val ≤ bytes.val.length := by
        have : j.val < bytes.val.length := Nat.not_le.mp inside
        have := hm.1; have := hm.2.1 (by omega); omega
      after sign whole on
      finish sign whole on
    · rename_i n
      have := val_never n
      have : ¬ 49 ≤ b.val := no
      omega
end AuthzProof.JsonRules
