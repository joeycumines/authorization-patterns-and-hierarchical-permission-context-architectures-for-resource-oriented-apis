module
public import AuthzProof.Lifetime

/-! §§1.4, 3.3, 3.5. **What an informed client is not kept from.** Soundness alone would let a server answer
    every query with nothing. Under additive grants a projection leaves nothing out: wherever a grant reaches a
    name the caller asked about, the answer holds an ALLOW that covers it. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.AdviceComplete
open ContextWire ContextLaws ProjectionCells ProjectionClaims ProjectionContext Hierarchy

/-- §3.5. Every rule is an unconditional permit that cannot fail. -/
def Additive (rules : List policy.Rule) : Prop := ∀ r ∈ rules, SurePermit r

variable {rules : List policy.Rule} {key : Str} {anchor n : name.Name}

theorem additive_allow (add : Additive rules) {s} : CellVerdict rules key s .Allow ↔ Has rules key s SurePermit := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun ⟨r, m, _, f⟩ => ?_⟩⟩
  have p := (add r m).1
  rw [CandidatePermit] at p; rw [CandidateForbid, p] at f; cases f

open ContextProjectionGeometry

theorem starts_covered {s} (h : Starts rules key anchor s) : Covers anchor s := by
  rcases h with rfl | h
  · exact List.prefix_rfl
  · exact h.1.1

theorem has_below {s t P} (h : Has rules key s P) (c : Covers s t) : Has rules key t P := by
  obtain ⟨r, m, ⟨over, holds⟩, p⟩ := h
  exact ⟨r, m, ⟨over.trans c, holds⟩, p⟩

/-- Once additive rules allow a scope, nothing under it differs. -/
theorem additive_uniform (add : Additive rules) {s} (h : CellVerdict rules key s .Allow) : Uniform rules key anchor s := by
  intro r _ below k
  have g : CellVerdict rules key r .Allow := (additive_allow add).mpr (has_below ((additive_allow add).mp h) below.1)
  exact ⟨fun x => by cases CellVerdict.unique x g; exact h, fun x => by cases CellVerdict.unique x h; exact g⟩

/-- **§3.3. No false hide in a projection.** If a grant allows the key at `n`, a Grant-Shaped answer at any anchor over
    `n` claims ALLOW, without holes, over a scope that covers `n`. -/
theorem grant_claimed (add : Additive rules) (over : Covers anchor n) (allowed : CellVerdict rules key n .Allow) :
    ∃ s, Covers s n ∧ Covers anchor s ∧ Starts rules key anchor s ∧ CellVerdict rules key s .Allow ∧ Uniform rules key anchor s ∧
      ∀ e, Encloses rules key anchor e s → ¬ Uniform rules key anchor e := by
  classical
  -- Some start over `n` is allowed: the anchor, or the scope of the grant.
  have some_ : ∃ len, ∃ s, s.segments.val.length = len ∧ Covers s n ∧ Starts rules key anchor s ∧ CellVerdict rules key s .Allow := by
    obtain ⟨r, m, ⟨reach, holds⟩, sure⟩ := allowed.1
    rcases List.prefix_or_prefix_of_prefix reach over with up | down
    · exact ⟨_, anchor, rfl, over, .inl rfl, (additive_allow add).mpr ⟨r, m, ⟨up, holds⟩, sure⟩⟩
    · by_cases same : anchor.segments.val.length = r.scope.segments.val.length
      · have eq := down.eq_of_length same
        exact ⟨_, anchor, rfl, over, .inl rfl, (additive_allow add).mpr ⟨r, m, ⟨by unfold Covers; rw [eq], holds⟩, sure⟩⟩
      · exact ⟨_, r.scope, rfl, reach, .inr ⟨⟨down, by have := down.length_le; omega⟩, r, m, holds, rfl⟩,
          (additive_allow add).mpr ⟨r, m, ⟨List.prefix_rfl, holds⟩, sure⟩⟩
  -- The highest of them is the one listed.
  obtain ⟨s, len, cover, start, allow⟩ := Nat.find_spec some_
  refine ⟨s, cover, starts_covered start, start, allow, additive_uniform add allow, fun e enc uni => ?_⟩
  have up : CellVerdict rules key e .Allow := (uni s start enc.2.1 .Allow).mp allow
  exact Nat.find_min some_ (len ▸ enc.2.1.2) ⟨e, rfl, enc.2.1.1.trans cover, enc.1, up⟩

/-- **The answer says so.** The key is within budget and no boundary hides it, so the response lists that ALLOW. -/
theorem grant_told {catalog : descriptor.Catalog} {boundaries : Slice policy.document.Boundary} {budget : Option Std.Usize} {k : descriptor.Key}
    (listed : k ∈ catalog.keys.val) (named : k.permission.key = key) (add : Additive rules) (canon : ∀ r ∈ rules, Canonical r.scope)
    (ca : Canonical anchor) (cn : Canonical n) (over : Covers anchor n) (binds : ∃ p ∈ k.patterns.val, Realizes p (Region.namePath n))
    (open_ : Exposed rules boundaries anchor k) (within : ¬ OverBudget rules key anchor budget) (allowed : CellVerdict rules key n .Allow) :
    ∃ f, Told catalog rules boundaries anchor .GrantShaped budget catalog.keys.val key f ∧ f.2.1 = .Allow ∧ f.2.2.val = [] ∧
      Covers (ScopeName f.1) n := by
  obtain ⟨s, cover, _, start, allow, uni, top⟩ := grant_claimed add over allowed
  obtain ⟨tag, _, tagged⟩ := scope_kind_exact catalog s
  have cs := start.canonical ca canon
  refine ⟨(tag, .Allow, alloc.vec.Vec.new _), ⟨k, listed, named, open_, within, (.Allow, s, alloc.vec.Vec.new _),
    ⟨start, allow, ?_, rfl, rfl, uni, top⟩, tagged, rfl, rfl⟩, rfl, rfl, ?_⟩
  · obtain ⟨p, mp, real⟩ := binds
    exact ⟨p, mp, Region.namePath n, real, cover.map _, ProjectionMeaning.path_bounded cn, fun h m => absurd m (by simp [alloc.vec.Vec.new])⟩
  · rw [ClientTruth.tag_name cs tagged]; exact cover

#print axioms grant_claimed
#print axioms grant_told
end AuthzProof.AdviceComplete
