module
public import AuthzProof.Resolver
public import AuthzProof.Pattern
public import AuthzProof.DescriptorHelpers
public import AuthzProof.ServerCapacity
import all Aeneas.Bounded.Capacity

/-!
Privacy marking during stored-assignment resolution (§3.3).

The generated resolver does not assume that stored bindings carry no
privacy mark. It expands each stored assignment and passes the resulting
rule through `mark_private_keys` before appending it. This module proves
that the marking helper is total on its use domain, characterizes the
generated marking computation exactly, and derives an explicit relational
semantics for the whole generated `effective_grants` entry point without
`Assignments.NoPrivacyMark`.
-/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter

namespace AuthzProof.ResolverPrivacy

/-- The loop over `visible_prefixes` starts with root and may append one
    prefix per scope segment. Both its iterator budget and its final vector
    push need `length + 1 < usize::MAX + 1`. -/
def ScopeRoom (s : name.Name) : Prop :=
  s.segments.val.length + 1 < UScalarTy.Usize.size

def PrivacyRoom (p : store.Policy) : Prop :=
  ∀ a ∈ p.bindings.val, ScopeRoom a.grant.scope

/-! ## Generic finite scan laws -/

private theorem scanRuns {α β : Type}
    (body : core.slice.iter.Iter α → Result (ControlFlow (core.slice.iter.Iter α) β))
    (empty : ∃ b, body ⟨[]⟩ = .ok (.done b))
    (step : ∀ x xs, ∃ b, body ⟨x :: xs⟩ = .ok (.done b) ∨
      body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) :
    ∀ xs : List α, ∃ n b, n ≤ xs.length + 1 ∧ Runs body ⟨xs⟩ n (.ok b) := by
  intro xs
  induction xs with
  | nil =>
    obtain ⟨b, hb⟩ := empty
    exact ⟨1, b, Nat.le_refl _, .done hb⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := step x xs
    rcases hb with hb | hb
    · exact ⟨1, b, Nat.succ_le_succ (Nat.zero_le _), .done hb⟩
    · obtain ⟨n, b', bound, run⟩ := ih
      refine ⟨n + 1, b', Nat.succ_le_succ bound, .cont hb run⟩

private theorem scan_total {α β : Type}
    (body : core.slice.iter.Iter α → Result (ControlFlow (core.slice.iter.Iter α) β))
    (empty : ∃ b, body ⟨[]⟩ = .ok (.done b))
    (step : ∀ x xs, ∃ b, body ⟨x :: xs⟩ = .ok (.done b) ∨
      body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) :
    ∀ xs : List α, ∃ b, loop body (⟨xs⟩ : core.slice.iter.Iter α) = .ok b := by
  intro xs
  obtain ⟨n, b, bound, run⟩ := scanRuns body empty step xs
  refine ⟨b, ?_⟩
  unfold loop
  exact run.iterate_eq (show n ≤ xs.length + 1 from bound)

/-! ## Total boolean helpers used by the privacy walk -/

private theorem text_eq_total (a b : name.Text) :
    ∃ r : Bool, name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok r :=
  ⟨_, Lookup.equal a b⟩

private theorem text_ne_total (a b : name.Text) :
    ∃ r : Bool, core.cmp.PartialEq.ne.trait_default
      name.Text.Insts.CoreCmpPartialEqText a b = .ok r := by
  simp only [Primitives.trait_ne_exact, Lookup.equal]
  exact ⟨_, rfl⟩

private theorem name_eq_total (a b : name.Name) :
    ∃ r : Bool, name.Name.Insts.CoreCmpPartialEqName.eq a b = .ok r :=
  ⟨_, nameEquality a b⟩

private theorem name_covers_total (a b : name.Name) :
    ∃ r : Bool, name.Name.covers a b = .ok r := by
  obtain ⟨r, h, _⟩ := prefixTest a b
  exact ⟨r, h⟩

private theorem effect_eq_total (a b : policy.Effect) :
    ∃ r : Bool, policy.Effect.Insts.CoreCmpPartialEqEffect.eq a b = .ok r := by
  obtain ⟨r, h, _⟩ := Selectors.effect_eq a b
  exact ⟨r, h⟩

private theorem effect_ne_total (a b : policy.Effect) :
    ∃ r : Bool, core.cmp.PartialEq.ne.trait_default
      policy.Effect.Insts.CoreCmpPartialEqEffect a b = .ok r := by
  obtain ⟨r, h, _⟩ := Selectors.effect_ne a b
  exact ⟨r, h⟩

private theorem access_class_ne_total (a b : descriptor.AccessClass) :
    ∃ r : Bool, core.cmp.PartialEq.ne.trait_default
      descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass a b = .ok r := by
  obtain ⟨r, h, _⟩ := Selectors.access_class_ne a b
  exact ⟨r, h⟩

private theorem standard_ne_total (a b : descriptor.Standard) :
    ∃ r : Bool, core.cmp.PartialEq.ne.trait_default
      descriptor.Standard.Insts.CoreCmpPartialEqStandard a b = .ok r := by
  cases a <;> cases b <;> exact ⟨_, rfl⟩

private theorem name_parent_total (value : name.Name) :
    ∃ parent, name.Name.parent value = .ok parent := by
  refine ⟨_, nameParent value⟩

private theorem name_prefix_total (value : name.Name) (limit : Std.Usize) :
    ∃ out, name.Name.prefix value limit = .ok out := by
  refine ⟨_, namePrefix value limit⟩

private theorem name_clone_total (value : name.Name) :
    ∃ out, name.Name.Insts.CoreCloneClone.clone value = .ok out :=
  ⟨value, nameClone value⟩

private theorem bool_match_total {α : Type}
    (f : α → Result Bool) (h : ∀ x, ∃ b, f x = .ok b) (x : α) :
    ∃ b, f x = .ok b := h x

/-! ## Pattern coverage and the stored-boundary test -/

private theorem covered_by_loop_runs (pattern : domain.Pattern) (scope : name.Name) :
    ∀ (remaining : Nat) (i : Std.Usize),
      i.val + remaining = scope.segments.val.length →
      scope.segments.val.length ≤ pattern.atoms.val.length →
      ∃ n b, n ≤ remaining + 1 ∧
        Runs (fun i => policy.expand.covered_by_pattern_loop.body
          pattern.atoms scope i) i n (.ok b) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i hpos _hfit
    have stop : ¬ i.val < scope.segments.val.length := by omega
    have hcond : ¬ i < Slice.len scope.segments := stop
    refine ⟨1, true, Nat.le_refl _, .done ?_⟩
    simp only [policy.expand.covered_by_pattern_loop.body, nameSegments, bind_ok,
      ite_eq_right hcond]
  | succ remaining ih =>
    intro i hpos hfit
    have hlt : i.val < scope.segments.val.length := by omega
    have hcond : i < Slice.len scope.segments := hlt
    have hpi : i.val < pattern.atoms.val.length := by omega
    have room : i.val + 1 < UScalarTy.Usize.size := by
      have := scope.segments.bound
      omega
    have add := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) room
    let next : Std.Usize := ⟨i.val + 1, room⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := add
    have hposNext : next.val + remaining = scope.segments.val.length := by
      dsimp [next]; omega
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        pattern.atoms i = Result.ok (pattern.atoms.val[i.val]'hpi) := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt _ _ hpi
    have hseg : Slice.index_usize scope.segments i =
        Result.ok (scope.segments.val[i.val]'hlt) :=
      Slice.index_usize_of_lt _ _ hlt
    cases atom : pattern.atoms.val[i.val]'hpi with
    | Id label =>
      obtain ⟨n, b, bound, run⟩ := ih next hposNext hfit
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
      simp only [policy.expand.covered_by_pattern_loop.body, nameSegments, bind_ok,
        ite_eq_left hcond, hidx, atom, hnext]
    | Literal value =>
      obtain ⟨r, hr⟩ := text_ne_total value (scope.segments.val[i.val]'hlt)
      cases r with
      | false =>
        obtain ⟨n, b, bound, run⟩ := ih next hposNext hfit
        refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
        simp only [policy.expand.covered_by_pattern_loop.body, nameSegments, bind_ok,
          ite_eq_left hcond, hidx, atom, hseg, hr, Bool.false_eq_true, ite_false, hnext]
      | true =>
        refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
        simp only [policy.expand.covered_by_pattern_loop.body, nameSegments, bind_ok,
          ite_eq_left hcond, hidx, atom, hseg, hr, ite_true]

private theorem covered_by_pattern_total (pattern : domain.Pattern) (scope : name.Name) :
    ∃ b, policy.expand.covered_by_pattern pattern scope = .ok b := by
  by_cases over : pattern.atoms.val.length < scope.segments.val.length
  · have hgt : Slice.len scope.segments > alloc.vec.Vec.len pattern.atoms := over
    refine ⟨false, ?_⟩
    simp only [policy.expand.covered_by_pattern, nameSegments, bind_ok, ite_eq_left hgt]
  · have hle : scope.segments.val.length ≤ pattern.atoms.val.length := Nat.le_of_not_gt over
    have hnot : ¬ Slice.len scope.segments > alloc.vec.Vec.len pattern.atoms :=
      fun h => over h
    obtain ⟨n, b, bound, run⟩ := covered_by_loop_runs pattern scope
      scope.segments.val.length (⟨0, by decide⟩ : Std.Usize) (by simp) hle
    have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      have := scope.segments.bound
      change n ≤ UScalarTy.Usize.size - 0
      omega
    refine ⟨b, ?_⟩
    simp only [policy.expand.covered_by_pattern, nameSegments, bind_ok, ite_eq_right hnot]
    unfold policy.expand.covered_by_pattern_loop loop
    exact run.iterate_eq steps

private theorem below_loop_runs (pattern : domain.Pattern) (scope : name.Name) :
    ∀ (remaining : Nat) (i : Std.Usize),
      i.val + remaining = pattern.atoms.val.length →
      pattern.atoms.val.length < scope.segments.val.length →
      ∃ n b, n ≤ remaining + 1 ∧
        Runs (fun i => policy.expand.below_pattern_loop.body
          pattern.atoms scope i) i n (.ok b) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i hpos _hbelow
    have stop : ¬ i.val < pattern.atoms.val.length := by omega
    have hcond : ¬ i < alloc.vec.Vec.len pattern.atoms := stop
    refine ⟨1, true, Nat.le_refl _, .done ?_⟩
    simp only [policy.expand.below_pattern_loop.body, ite_eq_right hcond]
  | succ remaining ih =>
    intro i hpos hbelow
    have hlt : i.val < pattern.atoms.val.length := by omega
    have hcond : i < alloc.vec.Vec.len pattern.atoms := hlt
    have hscope : i.val < scope.segments.val.length := by omega
    have room : i.val + 1 < UScalarTy.Usize.size := by
      have := pattern.atoms.bound
      omega
    have add := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) room
    let next : Std.Usize := ⟨i.val + 1, room⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := add
    have hposNext : next.val + remaining = pattern.atoms.val.length := by
      dsimp [next]; omega
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        pattern.atoms i = Result.ok (pattern.atoms.val[i.val]'hlt) := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt _ _ hlt
    have hseg : Slice.index_usize scope.segments i =
        Result.ok (scope.segments.val[i.val]'hscope) :=
      Slice.index_usize_of_lt _ _ hscope
    cases atom : pattern.atoms.val[i.val]'hlt with
    | Id label =>
      obtain ⟨n, b, bound, run⟩ := ih next hposNext hbelow
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
      simp [policy.expand.below_pattern_loop.body, ite_eq_left hcond, hidx,
        atom, hnext]
    | Literal value =>
      obtain ⟨r, hr⟩ := text_ne_total value (scope.segments.val[i.val]'hscope)
      cases r with
      | false =>
        obtain ⟨n, b, bound, run⟩ := ih next hposNext hbelow
        refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
        simp only [policy.expand.below_pattern_loop.body, ite_eq_left hcond, hidx,
          atom, nameSegments, bind_ok, hseg, hr, Bool.false_eq_true, ite_false, hnext]
      | true =>
        refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
        simp only [policy.expand.below_pattern_loop.body, ite_eq_left hcond, hidx,
          atom, nameSegments, bind_ok, hseg, hr, ite_true]

private theorem below_pattern_total (pattern : domain.Pattern) (scope : name.Name) :
    ∃ b, policy.expand.below_pattern pattern scope = .ok b := by
  by_cases short : scope.segments.val.length ≤ pattern.atoms.val.length
  · have hle : Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms := short
    refine ⟨false, ?_⟩
    simp only [policy.expand.below_pattern, nameSegments, bind_ok, ite_eq_left hle]
  · have hbelow : pattern.atoms.val.length < scope.segments.val.length :=
      Nat.lt_of_not_ge short
    have hnot : ¬ Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms :=
      fun h => short h
    obtain ⟨n, b, bound, run⟩ := below_loop_runs pattern scope
      pattern.atoms.val.length (⟨0, by decide⟩ : Std.Usize) (by simp) hbelow
    have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      have := pattern.atoms.bound
      change n ≤ UScalarTy.Usize.size - 0
      omega
    refine ⟨b, ?_⟩
    simp only [policy.expand.below_pattern, nameSegments, bind_ok, ite_eq_right hnot]
    unfold policy.expand.below_pattern_loop loop
    exact run.iterate_eq steps

private theorem pattern_below_loop_runs (pattern : domain.Pattern) (scope : name.Name) :
    ∀ (remaining : Nat) (i : Std.Usize),
      i.val + remaining = pattern.atoms.val.length →
      pattern.atoms.val.length < scope.segments.val.length →
      ∃ n b, n ≤ remaining + 1 ∧
        Runs (fun i => store.pattern_below_loop.body
          pattern.atoms scope i) i n (.ok b) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i hpos _hbelow
    have stop : ¬ i.val < pattern.atoms.val.length := by omega
    have hcond : ¬ i < alloc.vec.Vec.len pattern.atoms := stop
    refine ⟨1, true, Nat.le_refl _, .done ?_⟩
    simp only [store.pattern_below_loop.body, ite_eq_right hcond]
  | succ remaining ih =>
    intro i hpos hbelow
    have hlt : i.val < pattern.atoms.val.length := by omega
    have hcond : i < alloc.vec.Vec.len pattern.atoms := hlt
    have hscope : i.val < scope.segments.val.length := by omega
    have room : i.val + 1 < UScalarTy.Usize.size := by
      have := pattern.atoms.bound
      omega
    have add := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) room
    let next : Std.Usize := ⟨i.val + 1, room⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := add
    have hposNext : next.val + remaining = pattern.atoms.val.length := by
      dsimp [next]; omega
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        pattern.atoms i = Result.ok (pattern.atoms.val[i.val]'hlt) := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt _ _ hlt
    have hseg : Slice.index_usize scope.segments i =
        Result.ok (scope.segments.val[i.val]'hscope) :=
      Slice.index_usize_of_lt _ _ hscope
    cases atom : pattern.atoms.val[i.val]'hlt with
    | Id label =>
      obtain ⟨n, b, bound, run⟩ := ih next hposNext hbelow
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
      simp [store.pattern_below_loop.body, ite_eq_left hcond, hidx,
        atom, hnext]
    | Literal value =>
      obtain ⟨r, hr⟩ := text_ne_total value (scope.segments.val[i.val]'hscope)
      cases r with
      | false =>
        obtain ⟨n, b, bound, run⟩ := ih next hposNext hbelow
        refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
        simp only [store.pattern_below_loop.body, ite_eq_left hcond, hidx,
          atom, nameSegments, bind_ok, hseg, hr, Bool.false_eq_true, ite_false, hnext]
      | true =>
        refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
        simp only [store.pattern_below_loop.body, ite_eq_left hcond, hidx,
          atom, nameSegments, bind_ok, hseg, hr, ite_true]

private theorem pattern_below_total (pattern : domain.Pattern) (scope : name.Name) :
    ∃ b, store.pattern_below pattern scope = .ok b := by
  by_cases short : scope.segments.val.length ≤ pattern.atoms.val.length
  · have hle : Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms := short
    refine ⟨false, ?_⟩
    simp only [store.pattern_below, nameSegments, bind_ok, ite_eq_left hle]
  · have hbelow : pattern.atoms.val.length < scope.segments.val.length :=
      Nat.lt_of_not_ge short
    have hnot : ¬ Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms :=
      fun h => short h
    obtain ⟨n, b, bound, run⟩ := pattern_below_loop_runs pattern scope
      pattern.atoms.val.length (⟨0, by decide⟩ : Std.Usize) (by simp) hbelow
    have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      have := pattern.atoms.bound
      change n ≤ UScalarTy.Usize.size - 0
      omega
    refine ⟨b, ?_⟩
    simp only [store.pattern_below, nameSegments, bind_ok, ite_eq_right hnot]
    unfold store.pattern_below_loop loop
    exact run.iterate_eq steps

private theorem contains_name_total (names : Slice name.Name) (candidate : name.Name) :
    ∃ b, policy.expand.contains_name names candidate = .ok b := by
  let body := policy.expand.contains_name_loop.body candidate
  obtain ⟨b, hloop⟩ := scan_total body
    (by simp [body, policy.expand.contains_name_loop.body])
    (by
      intro x xs
      obtain ⟨r, hr⟩ := name_eq_total x candidate
      cases r with
      | true =>
        exact ⟨true, Or.inl (by simp [body, policy.expand.contains_name_loop.body, hr])⟩
      | false =>
        exact ⟨false, Or.inr (by simp [body, policy.expand.contains_name_loop.body, hr])⟩)
    names.val
  refine ⟨b, ?_⟩
  simpa [policy.expand.contains_name, policy.expand.contains_name_loop] using hloop

private theorem any_pattern_covers_total (patterns : Slice domain.Pattern) (scope : name.Name) :
    ∃ b, policy.expand.any_pattern_covers patterns scope = .ok b := by
  let body := policy.expand.any_pattern_covers_loop.body scope
  obtain ⟨b, hloop⟩ := scan_total body
    (by simp [body, policy.expand.any_pattern_covers_loop.body])
    (by
      intro pattern rest
      obtain ⟨r, hr⟩ := covered_by_pattern_total pattern scope
      cases r with
      | true =>
        exact ⟨true, Or.inl (by simp [body, policy.expand.any_pattern_covers_loop.body, hr])⟩
      | false =>
        exact ⟨false, Or.inr (by simp [body, policy.expand.any_pattern_covers_loop.body, hr])⟩)
    patterns.val
  refine ⟨b, ?_⟩
  simpa [policy.expand.any_pattern_covers, policy.expand.any_pattern_covers_loop] using hloop

private theorem key_reaches_name_total (key : descriptor.Key) (name1 : name.Name) :
    ∃ b, policy.expand.key_reaches_name key name1 = .ok b := by
  let body := policy.expand.key_reaches_name_loop.body name1
  obtain ⟨b, hloop⟩ := scan_total body
    (by simp [body, policy.expand.key_reaches_name_loop.body])
    (by
      intro pattern rest
      obtain ⟨r, hr⟩ := covered_by_pattern_total pattern name1
      cases r with
      | true =>
        exact ⟨true, Or.inl (by simp [body, policy.expand.key_reaches_name_loop.body, hr])⟩
      | false =>
        exact ⟨false, Or.inr (by simp [body, policy.expand.key_reaches_name_loop.body, hr])⟩)
    key.patterns.val
  refine ⟨b, ?_⟩
  simpa [policy.expand.key_reaches_name, policy.expand.key_reaches_name_loop,
    alloc.vec.Vec.deref_eq] using hloop

private theorem pattern_matches_name_total (pattern : domain.Pattern) (name1 : name.Name) :
    ∃ b, policy.expand.pattern_matches_name pattern name1 = .ok b := by
  by_cases same : pattern.atoms.val.length = name1.segments.val.length
  · have hEq : alloc.vec.Vec.len pattern.atoms = Slice.len name1.segments :=
      UScalar.val_inj same
    obtain ⟨r, hr⟩ := covered_by_pattern_total pattern name1
    refine ⟨r, ?_⟩
    simp only [policy.expand.pattern_matches_name, nameSegments, bind_ok,
      ite_eq_left hEq, hr]
  · have hNe : ¬ alloc.vec.Vec.len pattern.atoms = Slice.len name1.segments :=
      fun h => same (congrArg UScalar.val h)
    refine ⟨false, ?_⟩
    simp only [policy.expand.pattern_matches_name, nameSegments, bind_ok,
      ite_eq_right hNe]

private theorem patterns_match_name_total (patterns : Slice domain.Pattern) (name1 : name.Name) :
    ∃ b, policy.expand.patterns_match_name patterns name1 = .ok b := by
  let body := policy.expand.patterns_match_name_loop.body name1
  obtain ⟨b, hloop⟩ := scan_total body
    (by simp [body, policy.expand.patterns_match_name_loop.body])
    (by
      intro pattern rest
      obtain ⟨r, hr⟩ := pattern_matches_name_total pattern name1
      cases r with
      | true =>
        exact ⟨true, Or.inl (by simp [body, policy.expand.patterns_match_name_loop.body, hr])⟩
      | false =>
        exact ⟨false, Or.inr (by simp [body, policy.expand.patterns_match_name_loop.body, hr])⟩)
    patterns.val
  refine ⟨b, ?_⟩
  simpa [policy.expand.patterns_match_name, policy.expand.patterns_match_name_loop] using hloop

private theorem resource_patterns_match_total (resource : descriptor.Resource) (scope : name.Name) :
    ∃ b, policy.expand.resource_patterns_match resource scope = .ok b := by
  obtain ⟨b, hb⟩ := patterns_match_name_total resource.patterns scope
  refine ⟨b, ?_⟩
  simpa [policy.expand.resource_patterns_match, alloc.vec.Vec.deref_eq] using hb

private theorem binding_matches_target_total (binding : descriptor.Binding) (target : name.Name) :
    ∃ b, policy.expand.binding_matches_target binding target = .ok b := by
  obtain ⟨patterns, hp⟩ := DescriptorHelpers.target_patterns_total binding
  let body := policy.expand.binding_matches_target_loop.body target
  obtain ⟨b, hloop⟩ := scan_total body
    (by simp [body, policy.expand.binding_matches_target_loop.body])
    (by
      intro pattern rest
      obtain ⟨r, hr⟩ := pattern_matches_name_total pattern target
      cases r with
      | true =>
        exact ⟨true, Or.inl (by simp [body, policy.expand.binding_matches_target_loop.body, hr])⟩
      | false =>
        exact ⟨false, Or.inr (by simp [body, policy.expand.binding_matches_target_loop.body, hr])⟩)
    patterns.val
  refine ⟨b, ?_⟩
  simp only [policy.expand.binding_matches_target, hp, bind_ok,
    alloc.vec.Vec.deref_eq, iter_eq_ok]
  exact hloop

private theorem lookup_key_total (c : descriptor.Catalog) (name1 : name.Text) :
    ∃ o, policy.expand.Catalog.lookup_key c name1 = .ok o := by
  let P : descriptor.Key → Prop := fun key => key.permission.key = name1
  obtain ⟨o, hloop, _⟩ := Scan.lookup (policy.expand.Catalog.lookup_key_loop.body name1) P
    (by simp [policy.expand.Catalog.lookup_key_loop.body])
    (by
      intro key rest hp
      change key.permission.key = name1 at hp
      simp [policy.expand.Catalog.lookup_key_loop.body, IteratorSliceIter.next_cons,
        Lookup.equal, hp])
    (by
      intro key rest hp
      change ¬ key.permission.key = name1 at hp
      simp [policy.expand.Catalog.lookup_key_loop.body, IteratorSliceIter.next_cons,
        Lookup.equal, hp])
    c.keys.val
  obtain ⟨_, _, hkeys⟩ := Lookup.catalog_views c
  refine ⟨o, ?_⟩
  simp only [policy.expand.Catalog.lookup_key, hkeys, bind_ok, into_iter_eq_ok]
  exact hloop

private theorem is_root_total (value : name.Name) :
    ∃ b, name.Name.is_root value = .ok b :=
  ⟨_, nameIsRoot value⟩

private theorem store_is_private_rule_total (p : store.Policy) (key : name.Text)
    (scope : name.Name) (explicit : Bool) :
    ∃ b, store.is_private_rule p key scope explicit = .ok b := by
  by_cases marked : explicit
  · refine ⟨true, ?_⟩
    simp [store.is_private_rule, marked]
  · let body := store.is_private_rule_loop.body key scope
    obtain ⟨b, hloop⟩ := scan_total body
      (by simp [body, store.is_private_rule_loop.body])
      (by
        intro boundary rest
        obtain ⟨r, hr⟩ := text_eq_total boundary.key key
        cases r with
        | false =>
          exact ⟨false, Or.inr (by
            simp [body, store.is_private_rule_loop.body, hr])⟩
        | true =>
          obtain ⟨q, hq⟩ := pattern_below_total boundary.level scope
          cases q with
          | true =>
            exact ⟨true, Or.inl (by
              simp [body, store.is_private_rule_loop.body, hr, hq])⟩
          | false =>
            exact ⟨false, Or.inr (by
              simp [body, store.is_private_rule_loop.body, hr, hq])⟩)
      p.boundaries.val
    refine ⟨b, ?_⟩
    simp only [store.is_private_rule, marked, Bool.false_eq_true, ite_false,
      alloc.vec.Vec.deref_eq, iter_eq_ok, bind_ok]
    simpa [store.is_private_rule_loop] using hloop

private theorem is_private_rule_for_key_total (p : store.Policy) (key : name.Text)
    (scope : name.Name) (explicit : Bool) :
    ∃ b, policy.expand.Policy.is_private_rule_for_key p key scope explicit = .ok b := by
  simpa [policy.expand.Policy.is_private_rule_for_key]
    using store_is_private_rule_total p key scope explicit

private theorem group_contains_total (p : store.Policy) (group subject : name.Text) :
    ∃ b, policy.expand.Policy.group_contains p group subject = .ok b := by
  let body := policy.expand.Policy.group_contains_loop.body group subject
  obtain ⟨b, hloop⟩ := scan_total body
    (by simp [body, policy.expand.Policy.group_contains_loop.body])
    (by
      intro entry rest
      obtain ⟨g, hg⟩ := text_eq_total entry.group group
      cases g with
      | false =>
        exact ⟨false, Or.inr (by
          simp [body, policy.expand.Policy.group_contains_loop.body, hg])⟩
      | true =>
        obtain ⟨s, hs⟩ := text_eq_total entry.subject subject
        cases s with
        | true =>
          exact ⟨true, Or.inl (by
            simp [body, policy.expand.Policy.group_contains_loop.body, hg, hs])⟩
        | false =>
          exact ⟨false, Or.inr (by
            simp [body, policy.expand.Policy.group_contains_loop.body, hg, hs])⟩)
    p.memberships.val
  refine ⟨b, ?_⟩
  simpa [policy.expand.Policy.group_contains,
    policy.expand.Policy.group_contains_loop] using hloop

private theorem subject_member_total (p : store.Policy) (subject : name.Text)
    (recipient : store.Recipient) :
    ∃ b, policy.expand.Policy.subject_member p subject recipient = .ok b := by
  cases recipient with
  | Subject id =>
    obtain ⟨b, hb⟩ := text_eq_total id subject
    exact ⟨b, by simpa [policy.expand.Policy.subject_member] using hb⟩
  | Group group =>
    obtain ⟨b, hb⟩ := group_contains_total p group subject
    exact ⟨b, by simpa [policy.expand.Policy.subject_member] using hb⟩

private theorem resource_matches_exact_total (catalog : descriptor.Catalog) (scope : name.Name) :
    ∃ b, policy.expand.Policy.resource_matches_exact catalog scope = .ok b := by
  let body := policy.expand.Policy.resource_matches_exact_loop.body scope
  obtain ⟨b, hloop⟩ := scan_total body
    (by simp [body, policy.expand.Policy.resource_matches_exact_loop.body])
    (by
      intro resource rest
      obtain ⟨r, hr⟩ := resource_patterns_match_total resource scope
      cases r with
      | true =>
        exact ⟨true, Or.inl (by
          simp [body, policy.expand.Policy.resource_matches_exact_loop.body, hr])⟩
      | false =>
        exact ⟨false, Or.inr (by
          simp [body, policy.expand.Policy.resource_matches_exact_loop.body, hr])⟩)
    catalog.resources.val
  refine ⟨b, ?_⟩
  simpa [policy.expand.Policy.resource_matches_exact,
    policy.expand.Policy.resource_matches_exact_loop] using hloop

private theorem local_parent_total (catalog : descriptor.Catalog) (scope : name.Name) :
    ∃ b, policy.expand.Policy.local_parent catalog scope = .ok b := by
  obtain ⟨root, hroot⟩ := is_root_total scope
  cases root with
  | true =>
    exact ⟨true, by simp [policy.expand.Policy.local_parent, hroot]⟩
  | false =>
    obtain ⟨res, hres, _⟩ := Hierarchy.catalog_is_resource catalog scope
    cases res with
    | false =>
      exact ⟨true, by simp [policy.expand.Policy.local_parent, hroot, hres]⟩
    | true =>
      obtain ⟨m, hm⟩ := resource_matches_exact_total catalog scope
      cases m with
      | true =>
        exact ⟨false, by simp [policy.expand.Policy.local_parent, hroot, hres, hm]⟩
      | false =>
        exact ⟨true, by simp [policy.expand.Policy.local_parent, hroot, hres, hm]⟩

private theorem is_collection_prefix_total (catalog : descriptor.Catalog) (scope : name.Name) :
    ∃ b, policy.expand.Policy.is_collection_prefix catalog scope = .ok b := by
  obtain ⟨root, hroot⟩ := is_root_total scope
  cases root with
  | true =>
    exact ⟨false, by simp [policy.expand.Policy.is_collection_prefix, hroot]⟩
  | false =>
    obtain ⟨n, hn⟩ : ∃ n : Std.Usize,
        Slice.len scope.segments % (⟨2, by decide⟩ : Std.Usize) = Result.ok n :=
      ⟨_, UScalar.mod_of_ne_zero (Slice.len scope.segments)
        (⟨2, by decide⟩ : Std.Usize) (by decide)⟩
    by_cases zero : n = (⟨0, by decide⟩ : Std.Usize)
    · exact ⟨false, by
        simp [policy.expand.Policy.is_collection_prefix, hroot, nameSegments, hn, zero]⟩
    · let body := policy.expand.Policy.is_collection_prefix_loop.body scope
      obtain ⟨b, hloop⟩ := scan_total body
        (by simp [body, policy.expand.Policy.is_collection_prefix_loop.body])
        (by
          intro resource rest
          obtain ⟨r, hr⟩ := any_pattern_covers_total resource.patterns scope
          cases r with
          | true =>
            exact ⟨true, Or.inl (by
              simp [body, policy.expand.Policy.is_collection_prefix_loop.body,
                alloc.vec.Vec.deref_eq, hr])⟩
          | false =>
            exact ⟨false, Or.inr (by
              simp [body, policy.expand.Policy.is_collection_prefix_loop.body,
                alloc.vec.Vec.deref_eq, hr])⟩)
        catalog.resources.val
      refine ⟨b, ?_⟩
      simp only [policy.expand.Policy.is_collection_prefix, hroot, nameSegments, bind_ok,
        hn, zero, Bool.false_eq_true, ite_false, alloc.vec.Vec.deref_eq, iter_eq_ok]
      simpa [policy.expand.Policy.is_collection_prefix_loop] using hloop

private theorem read_target_total (requirement : descriptor.Requirement) (scope : name.Name) :
    ∃ out, policy.expand.Policy.read_target requirement scope = .ok out := by
  cases ht : requirement.binding.target with
  | Root =>
    exact ⟨⟨alloc.vec.Vec.new name.Text⟩, by
      simp [policy.expand.Policy.read_target, ht, nameRoot]⟩
  | Resource _ =>
    exact ⟨scope, by simp [policy.expand.Policy.read_target, ht, nameClone]⟩
  | Parent _ =>
    obtain ⟨out, hout⟩ := name_parent_total scope
    exact ⟨out, by simp [policy.expand.Policy.read_target, ht, hout]⟩
  | ParentOf _ =>
    obtain ⟨out, hout⟩ := name_parent_total scope
    exact ⟨out, by simp [policy.expand.Policy.read_target, ht, hout]⟩

private theorem strict_descendant_total (parent child : name.Name) :
    ∃ b, policy.expand.strict_descendant parent child = .ok b := by
  obtain ⟨c, hc⟩ := name_covers_total parent child
  cases c with
  | false =>
    exact ⟨false, by simp [policy.expand.strict_descendant, hc]⟩
  | true =>
    obtain ⟨s, hs⟩ := name_eq_total parent child
    cases s with
    | true =>
      exact ⟨false, by simp [policy.expand.strict_descendant, policy.expand.same_name, hc, hs]⟩
    | false =>
      exact ⟨true, by simp [policy.expand.strict_descendant, policy.expand.same_name, hc, hs]⟩

private theorem grant_requirement_permit_total (self : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (assignment : store.Assignment)
    (key : descriptor.Key) (candidate target : name.Name)
    (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.grant_requirement_permit self catalog subject
      assignment key candidate target visible_prefixes = .ok b := by
  unfold policy.expand.Policy.grant_requirement_permit
  obtain ⟨c, hc⟩ := name_covers_total assignment.grant.scope target
  cases c with
  | false =>
    exact ⟨false, by simp [hc]⟩
  | true =>
    obtain ⟨m, hm, _⟩ := Selection.grant self assignment.grant key.permission
    cases m with
    | false =>
      exact ⟨false, by simp [hc, hm]⟩
    | true =>
      obtain ⟨f, hf⟩ := effect_eq_total assignment.grant.effect .Forbid
      cases f with
      | true =>
        exact ⟨false, by simp [hc, hm, hf]⟩
      | false =>
        by_cases explicit : assignment.grant.private
        · exact ⟨false, by simp [hc, hm, hf, explicit]⟩
        · by_cases pred : assignment.grant.predicate.isSome
          · exact ⟨false, by simp [hc, hm, hf, explicit, pred, core.option.Option.is_some]⟩
          · by_cases risk : assignment.grant.may_error
            · exact ⟨false, by simp [hc, hm, hf, explicit, pred, risk,
                core.option.Option.is_some]⟩
            · obtain ⟨priv, hpriv⟩ := is_private_rule_for_key_total self key.permission.key
                assignment.grant.scope false
              cases priv with
              | true =>
                exact ⟨false, by simp [hc, hm, hf, explicit, pred, risk,
                  core.option.Option.is_some, hpriv]⟩
              | false =>
                cases recipient : assignment.recipient with
                | Subject id =>
                  exact ⟨true, by simp [hc, hm, hf, explicit, pred, risk,
                    core.option.Option.is_some, hpriv]⟩
                | Group group =>
                  obtain ⟨d, hd⟩ := strict_descendant_total assignment.grant.scope candidate
                  cases d with
                  | false =>
                    exact ⟨false, by simp [hc, hm, hf, explicit, pred, risk,
                      core.option.Option.is_some, hpriv, hd]⟩
                  | true =>
                    obtain ⟨has, hhas⟩ := contains_name_total visible_prefixes
                      assignment.grant.scope
                    cases has with
                    | true =>
                      exact ⟨true, by simp [hc, hm, hf, explicit, pred, risk,
                        core.option.Option.is_some, hpriv, hd, hhas]⟩
                    | false =>
                      exact ⟨false, by simp [hc, hm, hf, explicit, pred, risk,
                        core.option.Option.is_some, hpriv, hd, hhas]⟩

private theorem selected_keys_loop_runs (self : store.Policy)
    (grant : policy.Grant) :
    ∀ (remaining : List descriptor.Key) (keys : alloc.vec.Vec name.Text),
      keys.val.length + remaining.length < UScalarTy.Usize.size →
      ∃ n out, n ≤ remaining.length + 1 ∧
        Runs (fun state : core.slice.iter.Iter descriptor.Key × alloc.vec.Vec name.Text =>
          policy.expand.Policy.selected_keys_loop.body self grant state.1 state.2)
          ((⟨remaining⟩ : core.slice.iter.Iter descriptor.Key), keys) n (.ok out) := by
  intro remaining
  induction remaining with
  | nil =>
    intro keys _room
    refine ⟨1, keys, Nat.le_refl _, .done ?_⟩
    simp [policy.expand.Policy.selected_keys_loop.body]
  | cons key rest ih =>
    intro keys room
    have hroom : keys.val.length + 1 < UScalarTy.Usize.size := by simp at room; omega
    obtain ⟨b, hb, _⟩ := Selection.grant self grant key.permission
    cases b with
    | false =>
      obtain ⟨n, out, bound, run⟩ := ih keys (by simp at room; omega)
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run⟩
      simp [policy.expand.Policy.selected_keys_loop.body, hb]
    | true =>
      let next : alloc.vec.Vec name.Text :=
        ⟨keys.val ++ [key.permission.key], by simpa using hroom⟩
      have hpush : alloc.vec.Vec.push keys key.permission.key = .ok next :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      obtain ⟨n, out, bound, run⟩ := ih next (by
        simp only [List.length_cons] at room
        simp [next]
        omega)
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run⟩
      simp [policy.expand.Policy.selected_keys_loop.body, hb, textClone, hpush]

private theorem selected_keys_total (self : store.Policy)
    (catalog : descriptor.Catalog) (grant : policy.Grant) :
    ∃ out, policy.expand.Policy.selected_keys self catalog grant = .ok out := by
  obtain ⟨n, out, bound, run⟩ := selected_keys_loop_runs self grant
    catalog.keys.val (alloc.vec.Vec.new name.Text) (by simpa using catalog.keys.bound)
  obtain ⟨_, _, hkeys⟩ := Lookup.catalog_views catalog
  refine ⟨out, ?_⟩
  simp only [policy.expand.Policy.selected_keys, hkeys, bind_ok, into_iter_eq_ok]
  unfold policy.expand.Policy.selected_keys_loop loop
  exact run.iterate_eq (by simpa using bound)

private theorem grant_has_readable_key_reaching_total (self : store.Policy)
    (catalog : descriptor.Catalog) (grant : policy.Grant) (scope : name.Name) :
    ∃ b, policy.expand.Policy.grant_has_readable_key_reaching self catalog grant scope = .ok b := by
  obtain ⟨keys, hkeys⟩ := selected_keys_total self catalog grant
  let body := policy.expand.Policy.grant_has_readable_key_reaching_loop.body catalog scope
  obtain ⟨b, hloop⟩ := scan_total body
    (by simp [body, policy.expand.Policy.grant_has_readable_key_reaching_loop.body])
    (by
      intro keyName rest
      obtain ⟨found, hfound⟩ := lookup_key_total catalog keyName
      cases found with
      | none =>
        exact ⟨false, Or.inr (by
          simp [body, policy.expand.Policy.grant_has_readable_key_reaching_loop.body,
            hfound])⟩
      | some key =>
        obtain ⟨r, hr⟩ := key_reaches_name_total key scope
        cases r with
        | false =>
          exact ⟨false, Or.inr (by
            simp [body, policy.expand.Policy.grant_has_readable_key_reaching_loop.body,
              hfound, hr])⟩
        | true =>
          cases hclass : key.permission.class <;>
            simp [body, policy.expand.Policy.grant_has_readable_key_reaching_loop.body,
              hfound, hr, hclass])
    keys.val
  refine ⟨b, ?_⟩
  simp only [policy.expand.Policy.grant_has_readable_key_reaching, hkeys, bind_ok,
    alloc.vec.Vec.deref_eq, iter_eq_ok]
  simpa [policy.expand.Policy.grant_has_readable_key_reaching_loop] using hloop

private theorem text_shared_ne_total (a b : name.Text) :
    ∃ r : Bool, core.cmp.impls.PartialEqShared.ne
      name.Text.Insts.CoreCmpPartialEqText a b = .ok r := by
  have h := text_ne_total a b
  rw [Primitives.shared_ne]
  exact h

private theorem same_name_total (left right : name.Name) :
    ∃ r : Bool, policy.expand.same_name left right = .ok r := by
  obtain ⟨r, hr⟩ := name_eq_total left right
  refine ⟨r, ?_⟩
  simpa [policy.expand.same_name] using hr

private theorem declared_visible_total (self : store.Policy) (subject : name.Text)
    (scope : name.Name) :
    ∃ b, policy.expand.Policy.declared_visible self subject scope = .ok b := by
  let body := policy.expand.Policy.declared_visible_loop.body subject scope
  obtain ⟨b, hloop⟩ := scan_total body
    (by simp [body, policy.expand.Policy.declared_visible_loop.body])
    (by
      intro entry rest
      obtain ⟨sub, hsub⟩ := text_eq_total entry.subject subject
      cases sub with
      | false =>
        exact ⟨false, Or.inr (by
          simp [body, policy.expand.Policy.declared_visible_loop.body, hsub])⟩
      | true =>
        obtain ⟨same, hsame⟩ := name_eq_total entry.scope scope
        cases same with
        | true =>
          exact ⟨true, Or.inl (by
            simp [body, policy.expand.Policy.declared_visible_loop.body,
              hsub, policy.expand.same_name, hsame])⟩
        | false =>
          exact ⟨false, Or.inr (by
            simp [body, policy.expand.Policy.declared_visible_loop.body,
              hsub, policy.expand.same_name, hsame])⟩)
    self.visible_parents.val
  refine ⟨b, ?_⟩
  simp only [policy.expand.Policy.declared_visible, alloc.vec.Vec.deref_eq, iter_eq_ok,
    bind_ok]
  simpa [policy.expand.Policy.declared_visible_loop] using hloop

private theorem direct_visibility_total (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) :
    ∃ b, policy.expand.Policy.direct_visibility self catalog subject scope = .ok b := by
  obtain ⟨root, hroot⟩ := is_root_total scope
  cases root with
  | true =>
    exact ⟨true, by simp [policy.expand.Policy.direct_visibility, hroot]⟩
  | false =>
    let body := policy.expand.Policy.direct_visibility_loop.body self.roles self.bindings
      self.memberships self.boundaries self.visible_parents self.ceilings
      self.as_written_types catalog subject scope
    obtain ⟨b, hloop⟩ := scan_total body
      (by simp [body, policy.expand.Policy.direct_visibility_loop.body])
      (by
        intro assignment rest
        cases recipient : assignment.recipient with
        | Group group =>
          exact ⟨false, Or.inr (by
            simp [body, policy.expand.Policy.direct_visibility_loop.body, recipient])⟩
        | Subject id =>
          obtain ⟨n1, hn1⟩ := text_shared_ne_total id subject
          cases n1 with
          | true =>
            exact ⟨false, Or.inr (by
              simp [body, policy.expand.Policy.direct_visibility_loop.body,
                recipient, hn1])⟩
          | false =>
            obtain ⟨e1, he1⟩ := effect_ne_total assignment.grant.effect .Permit
            cases e1 with
            | true =>
              exact ⟨false, Or.inr (by
                simp [body, policy.expand.Policy.direct_visibility_loop.body,
                  recipient, hn1, he1])⟩
            | false =>
              by_cases priv : assignment.grant.private
              · exact ⟨false, Or.inr (by
                  simp [body, policy.expand.Policy.direct_visibility_loop.body,
                    recipient, hn1, he1, priv])⟩
              · by_cases pred : assignment.grant.predicate.isSome
                · exact ⟨false, Or.inr (by
                    simp [body, policy.expand.Policy.direct_visibility_loop.body,
                      recipient, hn1, he1, priv, pred, core.option.Option.is_some])⟩
                · by_cases risk : assignment.grant.may_error
                  · exact ⟨false, Or.inr (by
                      simp [body, policy.expand.Policy.direct_visibility_loop.body,
                        recipient, hn1, he1, priv, pred, risk,
                        core.option.Option.is_some])⟩
                  · obtain ⟨s, hs⟩ := name_eq_total assignment.grant.scope scope
                    cases s with
                    | false =>
                      exact ⟨false, Or.inr (by
                        simp [body, policy.expand.Policy.direct_visibility_loop.body,
                          recipient, hn1, he1, priv, pred, risk,
                          core.option.Option.is_some, policy.expand.same_name, hs])⟩
                    | true =>
                      obtain ⟨readable, hreadable⟩ :=
                        grant_has_readable_key_reaching_total self catalog
                          assignment.grant scope
                      cases readable with
                      | true =>
                        exact ⟨true, Or.inl (by
                          simp [body, policy.expand.Policy.direct_visibility_loop.body,
                            recipient, hn1, he1, priv, pred, risk,
                            core.option.Option.is_some, policy.expand.same_name,
                            hs, hreadable])⟩
                      | false =>
                        exact ⟨false, Or.inr (by
                          simp [body, policy.expand.Policy.direct_visibility_loop.body,
                            recipient, hn1, he1, priv, pred, risk,
                            core.option.Option.is_some, policy.expand.same_name,
                            hs, hreadable])⟩)
      self.bindings.val
    refine ⟨b, ?_⟩
    simp only [policy.expand.Policy.direct_visibility, hroot, Bool.false_eq_true,
      ite_false, alloc.vec.Vec.deref_eq, iter_eq_ok, bind_ok]
    simpa [policy.expand.Policy.direct_visibility_loop] using hloop

private theorem requirement_readable_loop_runs (self : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name)
    (target : name.Name) (key : descriptor.Key) (visible_prefixes : Slice name.Name) :
    ∀ (xs : List store.Assignment) (permit : Bool),
      ∃ n b, n ≤ xs.length + 1 ∧
        Runs (fun state : core.slice.iter.Iter store.Assignment × Bool =>
          policy.expand.Policy.requirement_readable_loop.body self.roles self.bindings
            self.memberships self.boundaries self.visible_parents self.ceilings
            self.as_written_types catalog subject candidate target key visible_prefixes
            state.1 state.2)
          ((⟨xs⟩ : core.slice.iter.Iter store.Assignment), permit) n (.ok b) := by
  intro xs
  induction xs with
  | nil =>
    intro permit
    refine ⟨1, permit, Nat.le_refl _, .done ?_⟩
    simp [policy.expand.Policy.requirement_readable_loop.body]
  | cons assignment rest ih =>
    intro permit
    let body := policy.expand.Policy.requirement_readable_loop.body self.roles self.bindings
      self.memberships self.boundaries self.visible_parents self.ceilings
      self.as_written_types catalog subject candidate target key visible_prefixes
    have go : ∀ (permit' : Bool),
        body (⟨assignment :: rest⟩ : core.slice.iter.Iter store.Assignment) permit =
          .ok (.cont ((⟨rest⟩ : core.slice.iter.Iter store.Assignment), permit')) →
        ∃ n b, n ≤ (assignment :: rest).length + 1 ∧
          Runs (fun state : core.slice.iter.Iter store.Assignment × Bool =>
            body state.1 state.2)
            ((⟨assignment :: rest⟩ : core.slice.iter.Iter store.Assignment), permit)
            n (.ok b) := by
      intro permit' hstep
      obtain ⟨n, b, bound, run⟩ := ih permit'
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
      simpa [body, IteratorSliceIter.next_cons] using hstep
    obtain ⟨member, hmember⟩ := subject_member_total self subject assignment.recipient
    cases member with
    | false =>
      exact go permit (by
        simp [body, policy.expand.Policy.requirement_readable_loop.body, hmember])
    | true =>
      obtain ⟨cov, hcov⟩ := name_covers_total assignment.grant.scope target
      cases cov with
      | false =>
        exact go permit (by
          simp [body, policy.expand.Policy.requirement_readable_loop.body, hmember, hcov])
      | true =>
        obtain ⟨mat, hmat, _⟩ := Selection.grant self assignment.grant key.permission
        cases mat with
        | false =>
          exact go permit (by
            simp [body, policy.expand.Policy.requirement_readable_loop.body,
              hmember, hcov, hmat])
        | true =>
          obtain ⟨eff, heff⟩ := effect_eq_total assignment.grant.effect .Forbid
          cases eff with
          | true =>
            exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done (by
              simp [policy.expand.Policy.requirement_readable_loop.body,
                hmember, hcov, hmat, heff])⟩
          | false =>
            obtain ⟨grant, hgrant⟩ := grant_requirement_permit_total self catalog
              subject assignment key candidate target visible_prefixes
            cases grant with
            | true =>
              exact go true (by
                simp [body, policy.expand.Policy.requirement_readable_loop.body,
                  hmember, hcov, hmat, heff, hgrant])
            | false =>
              exact go permit (by
                simp [body, policy.expand.Policy.requirement_readable_loop.body,
                  hmember, hcov, hmat, heff, hgrant])

private theorem requirement_readable_total (self : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name)
    (target : name.Name) (key : descriptor.Key) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.requirement_readable self catalog subject candidate
      target key visible_prefixes = .ok b := by
  obtain ⟨n, b, bound, run⟩ := requirement_readable_loop_runs self catalog subject
    candidate target key visible_prefixes self.bindings.val false
  refine ⟨b, ?_⟩
  simp only [policy.expand.Policy.requirement_readable, alloc.vec.Vec.deref_eq,
    iter_eq_ok, bind_ok]
  unfold policy.expand.Policy.requirement_readable_loop loop
  exact run.iterate_eq (by
    show n ≤ self.bindings.val.length + 1
    exact bound)

private theorem vec_is_empty_total {α : Type} (v : alloc.vec.Vec α) :
    ∃ b, alloc.vec.Vec.is_empty v = .ok b :=
  ⟨_, rfl⟩

private theorem method_observes_read_loop_total (self : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name)
    (visible_prefixes : Slice name.Name) :
    ∀ (requirements : List descriptor.Requirement),
      ∃ b, loop (policy.expand.Policy.method_observes_read_loop.body self catalog
        subject candidate visible_prefixes)
        (⟨requirements⟩ : core.slice.iter.Iter descriptor.Requirement) = .ok b := by
  apply scan_total (policy.expand.Policy.method_observes_read_loop.body self catalog
    subject candidate visible_prefixes)
  · simp [policy.expand.Policy.method_observes_read_loop.body]
  · intro requirement rest
    cases cond : core.option.Option.is_some requirement.condition with
    | true =>
      exact ⟨false, Or.inl (by
        simp [policy.expand.Policy.method_observes_read_loop.body, cond])⟩
    | false =>
      obtain ⟨found, hfound⟩ := lookup_key_total catalog requirement.permission.key
      cases found with
      | none =>
        exact ⟨false, Or.inl (by
          simp [policy.expand.Policy.method_observes_read_loop.body, cond, hfound])⟩
      | some key =>
        obtain ⟨target, htarget⟩ := read_target_total requirement candidate
        obtain ⟨bound, hbound⟩ := binding_matches_target_total requirement.binding target
        cases bound with
        | false =>
          exact ⟨false, Or.inl (by
            simp [policy.expand.Policy.method_observes_read_loop.body, cond, hfound,
              htarget, hbound])⟩
        | true =>
          obtain ⟨readable, hreadable⟩ := requirement_readable_total self catalog
            subject candidate target key visible_prefixes
          cases readable with
          | false =>
            exact ⟨false, Or.inl (by
              simp [policy.expand.Policy.method_observes_read_loop.body, cond, hfound,
                htarget, hbound, hreadable])⟩
          | true =>
            exact ⟨true, Or.inr (by
              simp [policy.expand.Policy.method_observes_read_loop.body, cond, hfound,
                htarget, hbound, hreadable])⟩

private theorem method_observes_read_total (self : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name)
    (method : descriptor.Method) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.method_observes_read self catalog subject candidate
      method visible_prefixes = .ok b := by
  obtain ⟨empty, hempty⟩ := vec_is_empty_total method.requirements
  cases empty with
  | true =>
    exact ⟨false, by simp [policy.expand.Policy.method_observes_read, hempty]⟩
  | false =>
    obtain ⟨b, hloop⟩ := method_observes_read_loop_total self catalog subject candidate
      visible_prefixes method.requirements.val
    refine ⟨b, ?_⟩
    simp only [policy.expand.Policy.method_observes_read, hempty, Bool.false_eq_true,
      ite_false, alloc.vec.Vec.deref_eq, iter_eq_ok, bind_ok]
    simpa [policy.expand.Policy.method_observes_read_loop] using hloop

private theorem any_read_method_allowed_total (self : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name)
    (resource_type : name.Text) (operation : descriptor.Standard)
    (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.any_read_method_allowed self catalog subject candidate
      resource_type operation visible_prefixes = .ok b := by
  let body := policy.expand.Policy.any_read_method_allowed_loop.body self catalog
    subject candidate resource_type operation visible_prefixes
  obtain ⟨b, hloop⟩ := scan_total body
    (by simp [body, policy.expand.Policy.any_read_method_allowed_loop.body])
    (by
      intro method rest
      cases addr : method.address with
      | none =>
        exact ⟨false, Or.inr (by
          simp [body, policy.expand.Policy.any_read_method_allowed_loop.body, addr])⟩
      | some address =>
        obtain ⟨opNe, hopNe⟩ := standard_ne_total address.operation operation
        cases opNe with
        | true =>
          exact ⟨false, Or.inr (by
            simp [body, policy.expand.Policy.any_read_method_allowed_loop.body,
              addr, hopNe])⟩
        | false =>
          obtain ⟨typeNe, htypeNe⟩ := text_ne_total address.resource_type resource_type
          cases typeNe with
          | true =>
            exact ⟨false, Or.inr (by
              simp [body, policy.expand.Policy.any_read_method_allowed_loop.body,
                addr, hopNe, htypeNe])⟩
          | false =>
            cases disp : method.disposition with
            | Requirements =>
              cases itemFilter : core.option.Option.is_some method.item_filter with
              | true =>
                exact ⟨false, Or.inr (by
                  simp [body, policy.expand.Policy.any_read_method_allowed_loop.body,
                    addr, hopNe, htypeNe, disp, itemFilter])⟩
              | false =>
                cases batch : core.option.Option.is_some method.batch with
                | true =>
                  exact ⟨false, Or.inr (by
                    simp [body, policy.expand.Policy.any_read_method_allowed_loop.body,
                      addr, hopNe, htypeNe, disp, itemFilter, batch])⟩
                | false =>
                  obtain ⟨obs, hobs⟩ := method_observes_read_total self catalog
                    subject candidate
                    { method with disposition := .Requirements, address := some address }
                    visible_prefixes
                  cases obs with
                  | true =>
                    exact ⟨true, Or.inl (by
                      simp [body, policy.expand.Policy.any_read_method_allowed_loop.body,
                        addr, hopNe, htypeNe, disp, itemFilter, batch, hobs])⟩
                  | false =>
                    exact ⟨false, Or.inr (by
                      simp [body, policy.expand.Policy.any_read_method_allowed_loop.body,
                        addr, hopNe, htypeNe, disp, itemFilter, batch, hobs])⟩
            | HandlerPolicy name =>
              exact ⟨false, Or.inr (by
                simp [body, policy.expand.Policy.any_read_method_allowed_loop.body,
                  addr, hopNe, htypeNe, disp])⟩
            | Unimplemented =>
              exact ⟨false, Or.inr (by
                simp [body, policy.expand.Policy.any_read_method_allowed_loop.body,
                  addr, hopNe, htypeNe, disp])⟩
            | Undeclared =>
              exact ⟨false, Or.inr (by
                simp [body, policy.expand.Policy.any_read_method_allowed_loop.body,
                  addr, hopNe, htypeNe, disp])⟩)
    catalog.methods.val
  obtain ⟨_, hmethods, _⟩ := Lookup.catalog_views catalog
  refine ⟨b, ?_⟩
  simp only [policy.expand.Policy.any_read_method_allowed, hmethods, bind_ok,
    into_iter_eq_ok]
  simpa [policy.expand.Policy.any_read_method_allowed_loop] using hloop

private theorem type_read_allowed_total (self : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (candidate : name.Name)
    (resource_type : name.Text) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.type_read_allowed self catalog subject candidate
      resource_type visible_prefixes = .ok b := by
  unfold policy.expand.Policy.type_read_allowed
  obtain ⟨get, hget⟩ := any_read_method_allowed_total self catalog subject candidate
    resource_type .Get visible_prefixes
  cases get with
  | true =>
    exact ⟨true, by simp [hget]⟩
  | false =>
    obtain ⟨list, hlist⟩ := any_read_method_allowed_total self catalog subject candidate
      resource_type .List visible_prefixes
    exact ⟨list, by simp [hget, hlist]⟩

private theorem observed_read_total (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (candidate : name.Name) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.observed_read self catalog subject candidate
      visible_prefixes = .ok b := by
  let body := policy.expand.Policy.observed_read_loop.body self catalog.service
    catalog.resources catalog.methods catalog.keys catalog.schema subject candidate
    visible_prefixes
  obtain ⟨b, hloop⟩ := scan_total body
    (by simp [body, policy.expand.Policy.observed_read_loop.body])
    (by
      intro resource rest
      obtain ⟨matchPat, hmatchPat⟩ :=
        resource_patterns_match_total resource candidate
      cases matchPat with
      | false =>
        exact ⟨false, Or.inr (by
          simp [body, policy.expand.Policy.observed_read_loop.body, hmatchPat])⟩
      | true =>
        obtain ⟨readable, hreadable⟩ := type_read_allowed_total self catalog
          subject candidate resource.resource_type visible_prefixes
        cases readable with
        | true =>
          exact ⟨true, Or.inl (by
            simp [body, policy.expand.Policy.observed_read_loop.body,
              hmatchPat, hreadable])⟩
        | false =>
          exact ⟨false, Or.inr (by
            simp [body, policy.expand.Policy.observed_read_loop.body,
              hmatchPat, hreadable])⟩)
    catalog.resources.val
  refine ⟨b, ?_⟩
  simp only [policy.expand.Policy.observed_read, alloc.vec.Vec.deref_eq, iter_eq_ok,
    bind_ok]
  simpa [policy.expand.Policy.observed_read_loop] using hloop

private theorem visible_step_total (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.visible_step self catalog subject scope
      visible_prefixes = .ok b := by
  unfold policy.expand.Policy.visible_step
  obtain ⟨direct, hdirect⟩ := direct_visibility_total self catalog subject scope
  cases direct with
  | true =>
    exact ⟨true, by simp [hdirect]⟩
  | false =>
    obtain ⟨declared, hdeclared⟩ := declared_visible_total self subject scope
    cases declared with
    | true =>
      exact ⟨true, by simp [hdirect, hdeclared]⟩
    | false =>
      obtain ⟨root, hroot⟩ := is_root_total scope
      cases root with
      | true =>
        obtain ⟨loc, hloc⟩ := local_parent_total catalog scope
        cases loc with
        | true =>
          exact ⟨false, by simp [hdirect, hdeclared, hroot, hloc]⟩
        | false =>
          obtain ⟨obs, hobs⟩ := observed_read_total self catalog subject scope
            visible_prefixes
          exact ⟨obs, by simp [hdirect, hdeclared, hroot, hloc, hobs]⟩
      | false =>
        obtain ⟨resource, hresource, _⟩ := Hierarchy.catalog_is_resource catalog scope
        cases resource with
        | true =>
          obtain ⟨loc, hloc⟩ := local_parent_total catalog scope
          cases loc with
          | true =>
            exact ⟨false, by simp [hdirect, hdeclared, hroot, hresource, hloc]⟩
          | false =>
            obtain ⟨obs, hobs⟩ := observed_read_total self catalog subject scope
              visible_prefixes
            exact ⟨obs, by simp [hdirect, hdeclared, hroot, hresource, hloc, hobs]⟩
        | false =>
          obtain ⟨collection, hcollection⟩ :=
            is_collection_prefix_total catalog scope
          cases collection with
          | false =>
            exact ⟨false, by simp [hdirect, hdeclared, hroot, hresource, hcollection]⟩
          | true =>
            obtain ⟨parent, hparent⟩ := name_parent_total scope
            obtain ⟨contained, hcontained⟩ := contains_name_total visible_prefixes parent
            exact ⟨contained, by
              simp [hdirect, hdeclared, hroot, hresource, hcollection, hparent, hcontained]⟩
private theorem name_root_total :
    ∃ root : name.Name, name.Name.root = .ok root :=
  ⟨_, nameRoot⟩


private theorem visible_prefixes_loop_runs (self : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (scope : name.Name) :
    ∀ (remaining : Nat) (depth : Std.Usize) (visible : alloc.vec.Vec name.Name),
      depth.val + remaining = scope.segments.val.length + 1 →
      visible.val.length ≤ depth.val →
      scope.segments.val.length + 1 < UScalarTy.Usize.size →
      ∃ n out, n ≤ remaining + 1 ∧
        Runs (fun state : alloc.vec.Vec name.Name × Std.Usize =>
          policy.expand.Policy.visible_prefixes_loop.body self catalog subject scope
            state.1 state.2)
          (visible, depth) n (.ok out) := by
  intro remaining
  induction remaining with
  | zero =>
    intro depth visible hpos _hlen _room
    have stop : ¬ depth ≤ Slice.len scope.segments := by
      change ¬ depth.val ≤ scope.segments.val.length
      omega
    refine ⟨1, visible, Nat.le_refl _, .done ?_⟩
    simp only [policy.expand.Policy.visible_prefixes_loop.body, nameSegments, bind_ok,
      ite_eq_right stop]
  | succ remaining ih =>
    intro depth visible hpos hlen room
    have hcond : depth ≤ Slice.len scope.segments := by
      change depth.val ≤ scope.segments.val.length
      omega
    have depthRoom : depth.val + 1 < UScalarTy.Usize.size := by omega
    let nextDepth : Std.Usize := ⟨depth.val + 1, depthRoom⟩
    have hadd : depth + (⟨1, by decide⟩ : Std.Usize) = Result.ok nextDepth :=
      UScalar.add_of_lt depth (⟨1, by decide⟩ : Std.Usize) depthRoom
    have hposNext : nextDepth.val + remaining = scope.segments.val.length + 1 := by
      dsimp [nextDepth]; omega
    obtain ⟨pref, hpref⟩ := name_prefix_total scope depth
    obtain ⟨chosen, hchosen⟩ := visible_step_total self catalog subject pref visible
    cases chosen with
    | true =>
      have pushRoom : visible.val.length + 1 < UScalarTy.Usize.size := by
        omega
      let nextVisible : alloc.vec.Vec name.Name :=
        ⟨visible.val ++ [pref], by simpa using pushRoom⟩
      have hpush : alloc.vec.Vec.push visible pref = .ok nextVisible :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      obtain ⟨n, out, bound, run⟩ := ih nextDepth nextVisible
        hposNext (by simp [nextVisible, nextDepth]; omega) room
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run⟩
      simp [policy.expand.Policy.visible_prefixes_loop.body, nameSegments,
        ite_eq_left hcond, hpref, hchosen, hpush, hadd]
    | false =>
      obtain ⟨n, out, bound, run⟩ := ih nextDepth visible
        hposNext (by dsimp [nextDepth]; omega) room
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run⟩
      simp [policy.expand.Policy.visible_prefixes_loop.body, nameSegments,
        ite_eq_left hcond, hpref, hchosen, hadd]

private theorem visible_prefixes_total (self : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (scope : name.Name)
    (room : scope.segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, policy.expand.Policy.visible_prefixes self catalog subject scope = .ok out := by
  obtain ⟨root, hroot⟩ := name_root_total
  let visible0 : alloc.vec.Vec name.Name := ⟨[root], by
    show 1 < UScalarTy.Usize.size
    decide⟩
  have hpush : alloc.vec.Vec.push (alloc.vec.Vec.new name.Name) root = .ok visible0 :=
    alloc.vec.Vec.push_eq_ok_iff.mpr rfl
  obtain ⟨n, out, bound, run⟩ := visible_prefixes_loop_runs self catalog subject scope
    scope.segments.val.length (⟨1, by decide⟩ : Std.Usize) visible0
    (by simp; omega) (by simp [visible0]) room
  refine ⟨out, ?_⟩
  simp only [policy.expand.Policy.visible_prefixes, hroot, bind_ok, hpush]
  unfold policy.expand.Policy.visible_prefixes_loop loop
  refine run.iterate_eq ?_
  have count : n ≤ scope.segments.val.length + 1 := by simpa using bound
  change n ≤ UScalarTy.Usize.size - 1
  omega

private theorem is_visible_total (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name)
    (room : scope.segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b, policy.expand.Policy.is_visible self catalog subject scope = .ok b := by
  unfold policy.expand.Policy.is_visible
  obtain ⟨root, hroot⟩ := is_root_total scope
  cases root with
  | true =>
    exact ⟨true, by simp [hroot]⟩
  | false =>
    obtain ⟨visible, hvisible⟩ := visible_prefixes_total self catalog subject scope room
    obtain ⟨b, hb⟩ := contains_name_total visible scope
    refine ⟨b, ?_⟩
    simp only [hroot, Bool.false_eq_true, ite_false, hvisible, bind_ok,
      alloc.vec.Vec.deref_eq]
    exact hb

theorem is_private_for_subject_and_key_total (self : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (assignment : store.Assignment)
    (key : name.Text)
    (room : assignment.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b, policy.expand.Policy.is_private_for_subject_and_key self catalog subject
      assignment key = .ok b := by
  unfold policy.expand.Policy.is_private_for_subject_and_key
  obtain ⟨marked, hmarked⟩ := is_private_rule_for_key_total self key
    assignment.grant.scope assignment.grant.private
  cases marked with
  | true =>
    exact ⟨true, by simp [hmarked]⟩
  | false =>
    obtain ⟨visible, hvisible⟩ := is_visible_total self catalog subject
      assignment.grant.scope room
    refine ⟨!visible, ?_⟩
    simp [hmarked, hvisible]

private theorem mark_private_keys_loop_runs (catalog : descriptor.Catalog)
    (p : store.Policy) (caller : server.Caller) (assignment : store.Assignment)
    (room : ScopeRoom assignment.grant.scope) :
    ∀ (keys : List name.Text) (start : Bool),
      ∃ n b, n ≤ keys.length + 1 ∧
        Runs (fun state : core.slice.iter.Iter name.Text × Bool =>
          policy.expand.mark_private_keys_loop.body catalog p caller assignment
            state.1 state.2)
          ((⟨keys⟩ : core.slice.iter.Iter name.Text), start) n (.ok b) ∧
        (b = true ↔ start = true ∨ ∃ key ∈ keys,
          policy.expand.Policy.is_private_for_subject_and_key p catalog
            caller.principal assignment key = .ok true) := by
  intro keys
  induction keys with
  | nil =>
    intro start
    refine ⟨1, start, Nat.le_refl _, .done (by
      simp [policy.expand.mark_private_keys_loop.body]), ?_⟩
    simp
  | cons key rest ih =>
    intro start
    obtain ⟨bk, hbk⟩ := is_private_for_subject_and_key_total p catalog
      caller.principal assignment key room
    cases bk with
    | true =>
      obtain ⟨n, b, bound, run, spec⟩ := ih true
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simp [policy.expand.mark_private_keys_loop.body, hbk]
      · rw [spec]
        simp [hbk]
    | false =>
      obtain ⟨n, b, bound, run, spec⟩ := ih start
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simp [policy.expand.mark_private_keys_loop.body, hbk]
      · rw [spec]
        simp [hbk]

theorem mark_private_keys_exact (catalog : descriptor.Catalog) (p : store.Policy)
    (caller : server.Caller) (assignment : store.Assignment) (rule : policy.Rule)
    (room : ScopeRoom assignment.grant.scope) :
    ∃ b, policy.expand.mark_private_keys catalog p caller assignment rule =
        .ok { rule with «private» := b } ∧
      (b = true ↔ rule.private = true ∨ ∃ key ∈ rule.keys.val,
        policy.expand.Policy.is_private_for_subject_and_key p catalog
          caller.principal assignment key = .ok true) := by
  obtain ⟨n, b, bound, run, spec⟩ := mark_private_keys_loop_runs catalog p caller
    assignment room rule.keys.val rule.private
  refine ⟨b, ?_, spec⟩
  simp only [policy.expand.mark_private_keys, alloc.vec.Vec.deref_eq,
    iter_eq_ok, bind_ok]
  unfold policy.expand.mark_private_keys_loop loop
  have steps : n ≤ LoopBound.steps
      (((⟨rule.keys.val⟩ : core.slice.iter.Iter name.Text), rule.private) :
        core.slice.iter.Iter name.Text × Bool) := by
    show n ≤ rule.keys.val.length + 1
    exact bound
  rw [run.iterate_eq steps]
  rfl

theorem mark_private_keys_total (catalog : descriptor.Catalog) (p : store.Policy)
    (caller : server.Caller) (assignment : store.Assignment) (rule : policy.Rule)
    (room : ScopeRoom assignment.grant.scope) :
    ∃ out, policy.expand.mark_private_keys catalog p caller assignment rule = .ok out := by
  obtain ⟨b, h, _⟩ := mark_private_keys_exact catalog p caller assignment rule room
  exact ⟨_, h⟩

/-! ## Relational semantics with generated privacy marking -/

abbrev Checked (α : Type) := core.result.Result α policy.expand.PolicyError

abbrev Reply := Checked (Slice policy.Rule)

def PrivateKey (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (a : store.Assignment) (key : name.Text) : Prop :=
  policy.expand.Policy.is_private_for_subject_and_key p c caller.principal a key = .ok true

/-- The generated `mark_private_keys` result, related to the unmarked rule. -/
def Marked (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (a : store.Assignment) (before after : policy.Rule) : Prop :=
  ∃ b : Bool, after = { before with «private» := b } ∧
    (b = true ↔ before.private = true ∨
      ∃ key ∈ before.keys.val, PrivateKey c p caller a key)

theorem Marked.unique {c p caller a before after1 after2}
    (h1 : Marked c p caller a before after1)
    (h2 : Marked c p caller a before after2) : after1 = after2 := by
  obtain ⟨b1, rfl, s1⟩ := h1
  obtain ⟨b2, rfl, s2⟩ := h2
  have same : b1 = b2 := by
    cases b1 <;> cases b2
    · rfl
    · have hp := s2.mp rfl
      cases s1.mpr hp
    · have hp := s1.mp rfl
      cases s2.mpr hp
    · rfl
  subst same
  rfl

theorem Marked.fields {c p caller a before after}
    (h : Marked c p caller a before after) :
    after.scope = before.scope ∧ after.keys = before.keys ∧
      after.effect = before.effect ∧ after.predicate = before.predicate ∧
      after.may_error = before.may_error ∧ after.final_rule = before.final_rule ∧
      after.source = before.source := by
  obtain ⟨b, rfl, _⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Marked.private_iff {c p caller a before after}
    (h : Marked c p caller a before after) :
    after.private = true ↔ before.private = true ∨
      ∃ key ∈ before.keys.val, PrivateKey c p caller a key := by
  obtain ⟨b, rfl, spec⟩ := h
  exact spec

/-- Marked expansion of one stored assignment: the baseline is exactly
    `Expansion.Expanded`, and `mark_private_keys` changes only the final
    privacy bit as characterized by `Marked`. -/
def MarkedExpanded (p : store.Policy) (c : descriptor.Catalog)
    (cred : policy.Ceiling) (caller : server.Caller) (a : store.Assignment)
    (origin : Std.Usize) (rule : policy.Rule) : Prop :=
  ∃ base : policy.Rule,
    Expansion.Expanded p a.grant cred c.keys.val origin base ∧
      Marked c p caller a base rule

theorem MarkedExpanded.unique {p c cred caller a origin r r'}
    (h : MarkedExpanded p c cred caller a origin r)
    (h' : MarkedExpanded p c cred caller a origin r') : r = r' := by
  obtain ⟨base, exp, marked⟩ := h
  obtain ⟨base', exp', marked'⟩ := h'
  have same : base = base' := Expansion.Expanded.unique exp exp'
  subst same
  exact Marked.unique marked marked'

theorem MarkedExpanded.keys_ordered {p c cred caller a origin rule}
    (h : MarkedExpanded p c cred caller a origin rule) :
    Expansion.Ordered (Expansion.Included p a.grant cred) c.keys.val rule.keys.val := by
  obtain ⟨base, exp, marked⟩ := h
  obtain ⟨_, keys, _, _, _, _, _⟩ := Marked.fields marked
  rw [keys]
  exact exp.2.1

theorem MarkedExpanded.safe {p c cred caller a origin rule}
    (h : MarkedExpanded p c cred caller a origin rule) :
    ¬ ∃ k ∈ c.keys.val, Expansion.UnsafeSite p a.grant cred k := by
  obtain ⟨base, exp, _⟩ := h
  exact exp.2.2

theorem MarkedExpanded.metadata {p c cred caller a origin rule}
    (h : MarkedExpanded p c cred caller a origin rule) :
    rule.scope = a.grant.scope ∧ rule.effect = a.grant.effect ∧
      rule.predicate = a.grant.predicate ∧ rule.may_error = a.grant.may_error ∧
      rule.source = origin ∧
      (rule.final_rule = true ↔
        a.grant.final_rule = true ∧ a.grant.predicate = none ∧ a.grant.may_error = false) := by
  obtain ⟨base, exp, marked⟩ := h
  obtain ⟨sc, keys, ef, pr, mr, fr, src⟩ := Marked.fields marked
  obtain ⟨msc, mef, mpr, mmr, mpriv, msrc, mfin⟩ := exp.1
  refine ⟨sc.trans msc, ef.trans mef, pr.trans mpr, mr.trans mmr, src.trans msrc, ?_⟩
  rw [fr]
  exact mfin

theorem MarkedExpanded.keys_exact {p c cred caller a origin rule}
    (h : MarkedExpanded p c cred caller a origin rule) (name : name.Text) :
    name ∈ rule.keys.val ↔
      ∃ k ∈ c.keys.val, k.permission.key = name ∧
        Expansion.Included p a.grant cred k := by
  rw [← Expansion.Ordered.membership (MarkedExpanded.keys_ordered h) name]

theorem MarkedExpanded.private_iff {p c cred caller a origin rule}
    (h : MarkedExpanded p c cred caller a origin rule) :
    rule.private = true ↔ a.grant.private = true ∨
      ∃ key ∈ rule.keys.val, PrivateKey c p caller a key := by
  obtain ⟨base, exp, marked⟩ := h
  obtain ⟨_, mef, mpr, mmr, mpriv, msrc, mfin⟩ := exp.1
  have priv := marked.private_iff
  have keys := (Marked.fields marked).2.1
  rw [← keys, mpriv] at priv
  exact priv

/-- A stored-assignment roster retains the assignment itself, which the
    generated marking helper consumes. -/
abbrev StoredSource := Std.Usize × store.Assignment

inductive StoredRoster (p : store.Policy) (principal : name.Text) :
    Nat → List store.Assignment → List StoredSource → Prop
  | nil : StoredRoster p principal i [] []
  | includeBinding {origin : Std.Usize} (number : origin.val = i)
      (hit : Assignments.Member p principal a.recipient)
      (later : StoredRoster p principal (i + 1) rest sources) :
      StoredRoster p principal i (a :: rest) ((origin, a) :: sources)
  | skipBinding (miss : ¬ Assignments.Member p principal a.recipient)
      (later : StoredRoster p principal i rest sources) :
      StoredRoster p principal i (a :: rest) sources

theorem StoredRoster.unique {p principal i xs ss ts}
    (h : StoredRoster p principal i xs ss)
    (h' : StoredRoster p principal i xs ts) : ss = ts := by
  induction h generalizing ts with
  | nil => cases h'; rfl
  | includeBinding n m _ ih =>
    cases h' with
    | skipBinding => contradiction
    | includeBinding n' _ rest => rw [UScalar.val_inj (n.trans n'.symm), ih rest]
  | skipBinding _ _ ih => cases h' <;> first | contradiction | apply ih; assumption

theorem StoredRoster.bound {p principal i xs ss}
    (h : StoredRoster p principal i xs ss) : ss.length ≤ xs.length := by
  induction h <;> simp_all <;> omega

theorem StoredRoster.indices {p principal i xs sources}
    (h : StoredRoster p principal i xs sources) :
    sources.map (fun x => x.1.val) = List.range' i sources.length := by
  induction h with
  | nil => rfl
  | includeBinding num _ _ ih => simp [List.range', num, ih]
  | skipBinding _ _ ih => exact ih

theorem StoredRoster.toAssignments {p principal i xs sources}
    (h : StoredRoster p principal i xs sources) :
    Assignments.Roster p principal i xs (sources.map fun x => (x.1, x.2.grant)) := by
  induction h with
  | nil => exact .nil
  | includeBinding num hit _ ih =>
    simpa [List.map] using Assignments.Roster.includeBinding (p := p)
      (principal := principal) (a := _) (rest := _) (sources := _) num hit ih
  | skipBinding miss _ ih =>
    simpa [List.map] using Assignments.Roster.skipBinding (p := p)
      (principal := principal) (a := _) (rest := _) (sources := _) miss ih

inductive MarkedCompilation (p : store.Policy) (c : descriptor.Catalog)
    (caller : server.Caller) :
    List StoredSource → List policy.Rule → Prop
  | nil : MarkedCompilation p c caller [] []
  | cons {origin : Std.Usize} {a : store.Assignment} {rule : policy.Rule}
      {sources rules} (expansion : MarkedExpanded p c caller.credential caller a origin rule)
      (tail : MarkedCompilation p c caller sources rules) :
      MarkedCompilation p c caller ((origin, a) :: sources) (rule :: rules)

theorem MarkedCompilation.unique {p c caller sources rules other}
    (h : MarkedCompilation p c caller sources rules)
    (h' : MarkedCompilation p c caller sources other) : rules = other := by
  induction h generalizing other with
  | nil => cases h'; rfl
  | cons expanded _ ih =>
    cases h' with
    | cons expanded' rest =>
      rw [MarkedExpanded.unique expanded expanded', ih rest]

theorem MarkedCompilation.length {p c caller sources rules}
    (h : MarkedCompilation p c caller sources rules) : rules.length = sources.length := by
  induction h <;> simp_all

def AssignedMeaning (p : store.Policy) (c : descriptor.Catalog)
    (caller : server.Caller) : Reply → Prop
  | .Ok rules =>
      ∃ sources : List StoredSource,
        StoredRoster p caller.principal 0 p.bindings.val sources ∧
        MarkedCompilation p c caller sources rules.val
  | .Err err =>
      err = .BroaderThanCeiling ∧
        ∃ a ∈ p.bindings.val, Assignments.Bad p c caller a

private theorem marked_safe {p c caller i xs sources rules}
    (chosen : StoredRoster p caller.principal i xs sources)
    (compiled : MarkedCompilation p c caller sources rules) :
    ∀ a ∈ xs, ¬ Assignments.Bad p c caller a := by
  induction chosen generalizing rules with
  | nil => simp
  | includeBinding _ _ _ ih =>
    cases compiled with
    | cons expansion tail =>
      rw [List.forall_mem_cons]
      refine ⟨?_, ih tail⟩
      obtain ⟨base, expanded, _⟩ := expansion
      intro bad
      exact expanded.2.2 bad.2
  | skipBinding miss _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨fun bad => miss bad.1, ih compiled⟩

theorem AssignedMeaning.unique {p c caller a b}
    (h : AssignedMeaning p c caller a) (h' : AssignedMeaning p c caller b) : a = b := by
  cases a <;> cases b <;> simp only [AssignedMeaning] at h h'
  · obtain ⟨_, left, compiled⟩ := h
    obtain ⟨_, right, compiled'⟩ := h'
    cases left.unique right
    exact congrArg core.result.Result.Ok
      (Slice.val_inj (MarkedCompilation.unique compiled compiled'))
  · obtain ⟨_, chosen, compiled⟩ := h
    obtain ⟨_, x, mem, bad⟩ := h'
    exact (marked_safe chosen compiled x mem bad).elim
  · obtain ⟨_, chosen, compiled⟩ := h'
    obtain ⟨_, x, mem, bad⟩ := h
    exact (marked_safe chosen compiled x mem bad).elim
  · exact congrArg core.result.Result.Err (h.1.trans h'.1.symm)

private abbrev assignedBody (c : descriptor.Catalog) (p : store.Policy)
    (caller : server.Caller) :=
  fun (it, rules) => policy.expand.assigned_loop.body c p.roles p.bindings
    p.memberships p.boundaries p.visible_parents p.ceilings p.as_written_types
    caller it rules

private theorem assigned_scan (reach : Expansion.Reachability)
    (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (xs : List store.Assignment) (rules : Slice policy.Rule)
    (room : rules.val.length + xs.length < UScalarTy.Usize.size)
    (priv : ∀ a ∈ xs, ScopeRoom a.grant.scope) :
    ∃ n reply, n ≤ xs.length + 1 ∧
      Runs (assignedBody c p caller) ((⟨xs⟩ : core.slice.iter.Iter store.Assignment), rules)
        n (.ok reply) ∧
      ((reply = .Err .BroaderThanCeiling ∧
          ∃ a ∈ xs, Assignments.Bad p c caller a) ∨
        ∃ result : Slice policy.Rule, ∃ sources more,
          reply = .Ok result ∧
          StoredRoster p caller.principal rules.val.length xs sources ∧
          MarkedCompilation p c caller sources more ∧
          result.val = rules.val ++ more) := by
  induction xs generalizing rules with
  | nil =>
    exact ⟨1, .Ok rules, Nat.le_refl _, .done rfl,
      .inr ⟨rules, [], [], rfl, .nil, .nil, by simp⟩⟩
  | cons a xs ih =>
    simp only [List.length_cons] at room
    obtain ⟨hit, membership, meaning⟩ := Assignments.member p caller.principal a.recipient
    cases hit with
    | false =>
      have skip : assignedBody c p caller
          ((⟨a :: xs⟩ : core.slice.iter.Iter store.Assignment), rules) =
          .ok (.cont ((⟨xs⟩ : core.slice.iter.Iter store.Assignment), rules)) := by
        simp [assignedBody, policy.expand.assigned_loop.body, membership]
      obtain ⟨n, reply, bound, run, result⟩ :=
        ih rules (by omega) (fun b hb => priv b (List.mem_cons_of_mem _ hb))
      refine ⟨n + 1, reply, Nat.succ_le_succ bound, .cont skip run, ?_⟩
      rcases result with ⟨err, x, mem, bad⟩ | ⟨out, sources, more, eq, roster, compiled, finish⟩
      · exact .inl ⟨err, x, List.mem_cons_of_mem _ mem, bad⟩
      exact .inr ⟨out, sources, more, eq,
        .skipBinding (fun h => Bool.false_ne_true (meaning.mpr h)) roster,
        compiled, finish⟩
    | true =>
      have applies := meaning.mp rfl
      obtain ⟨outcome, eq, spec⟩ :=
        Expansion.total_of_reach reach p a.grant caller.credential c (alloc.vec.Vec.len rules)
      cases outcome with
      | Err e =>
        obtain ⟨rfl, conflict⟩ := spec
        refine ⟨1, .Err .BroaderThanCeiling, by omega, .done ?_,
          .inl ⟨rfl, a, List.mem_cons_self, applies, conflict⟩⟩
        simp only [assignedBody, policy.expand.assigned_loop.body,
          core.slice.iter.IteratorSliceIter.next, bind_ok, membership, ↓reduceIte, eq]
        rfl
      | Ok base =>
        obtain ⟨b, hmark, hbit⟩ :=
          mark_private_keys_exact c p caller a base (priv a List.mem_cons_self)
        let marked : policy.Rule := { base with «private» := b }
        have fits : rules.val.length + 1 < UScalarTy.Usize.size := by omega
        let extended : Slice policy.Rule := ⟨rules.val ++ [marked], by simpa using fits⟩
        have push : alloc.vec.Vec.push rules marked = .ok extended :=
          alloc.vec.Vec.push_eq_ok_iff.mpr rfl
        have step : assignedBody c p caller
            ((⟨a :: xs⟩ : core.slice.iter.Iter store.Assignment), rules) =
            .ok (.cont ((⟨xs⟩ : core.slice.iter.Iter store.Assignment), extended)) := by
          simp only [assignedBody, policy.expand.assigned_loop.body,
            core.slice.iter.IteratorSliceIter.next, bind_ok, membership, ↓reduceIte,
            eq, core.result.Result.Insts.CoreOpsTry.branch, hmark, marked, push]
        have len : extended.val.length = rules.val.length + 1 := by simp [extended]
        obtain ⟨n, reply, bound, run, result⟩ :=
          ih extended (by rw [len]; omega) (fun b hb => priv b (List.mem_cons_of_mem _ hb))
        refine ⟨n + 1, reply, Nat.succ_le_succ bound, .cont step run, ?_⟩
        rcases result with ⟨err, x, mem, bad⟩ | ⟨out, sources, more, result, roster, compiled, finish⟩
        · exact .inl ⟨err, x, List.mem_cons_of_mem _ mem, bad⟩
        rw [len] at roster
        have expanded : MarkedExpanded p c caller.credential caller a rules.len marked :=
          ⟨base, spec, ⟨b, rfl, hbit⟩⟩
        exact .inr ⟨out, (rules.len, a) :: sources, marked :: more, result,
          .includeBinding rfl applies roster, .cons expanded compiled,
          by simp [finish, extended]⟩

theorem assigned_exact (reach : Expansion.Reachability) (c : descriptor.Catalog)
    (p : store.Policy) (caller : server.Caller) (room : PrivacyRoom p) :
    Exact (policy.expand.assigned c p caller) (AssignedMeaning p c caller) := by
  obtain ⟨n, reply, bound, run, result⟩ := assigned_scan reach c p caller
    p.bindings.val (alloc.vec.Vec.new policy.Rule) (by simpa using p.bindings.bound)
    (fun a ha => room a ha)
  have call : policy.expand.assigned c p caller = .ok reply := by
    have hloop : policy.expand.assigned_loop
        (⟨p.bindings.val⟩ : core.slice.iter.Iter store.Assignment) c p.roles p.bindings
        p.memberships p.boundaries p.visible_parents p.ceilings p.as_written_types
        caller (alloc.vec.Vec.new policy.Rule) = .ok reply :=
      run.iterate_eq (by simpa using bound)
    simp only [policy.expand.assigned, alloc.vec.Vec.deref_eq, iter_eq_ok, bind_ok]
    exact hloop
  refine .of_total ⟨reply, call, ?_⟩ ?_
  · rcases result with ⟨rfl, bad⟩ | ⟨out, sources, more, rfl, roster, compiled, finish⟩
    · exact ⟨rfl, bad⟩
    · exact ⟨sources, roster, by simpa [finish] using compiled⟩
  · intro x y hx hy
    exact AssignedMeaning.unique hx hy

theorem assigned_iff (reach : Expansion.Reachability) (c : descriptor.Catalog)
    (p : store.Policy) (caller : server.Caller) (room : PrivacyRoom p)
    (reply : Reply) :
    policy.expand.assigned c p caller = .ok reply ↔ AssignedMeaning p c caller reply := by
  obtain ⟨out, eq, spec⟩ := (assigned_exact reach c p caller room).out
  rw [eq, Result.ok.injEq]
  constructor
  · rintro rfl; exact spec
  · intro h
    exact AssignedMeaning.unique spec h

/-! ## Caller-provided dynamic grants and the composed effective meaning -/

def Identity (caller : server.Caller) : Prop :=
  caller.principal.val ≠ [] ∧ caller.subject_context.val ≠ []

def DirectPrivate (direct : Bool) (g : policy.Grant)
    (e : policy.expand.PolicyError) : Prop :=
  direct = true ∧ g.private = true ∧ e = .InvalidPrivacy

def DynamicRejects (valid : policy.Ceiling → Prop) (c : descriptor.Catalog)
    (p : store.Policy) (cred : policy.Ceiling) (direct : Bool) (g : policy.Grant)
    (e : policy.expand.PolicyError) : Prop :=
  DirectPrivate direct g e ∨
    (¬ (direct = true ∧ g.private = true) ∧
      Resolver.Rejects valid c p cred direct g e)

def DynamicExtension (valid : policy.Ceiling → Prop) (c : descriptor.Catalog)
    (p : store.Policy) (cred : policy.Ceiling) (direct : Bool)
    (gs : List policy.Grant) (prior : Slice policy.Rule) : Reply → Prop
  | .Err e =>
      ∃ g, Scan.First (fun g => ∃ e, DynamicRejects valid c p cred direct g e) gs g ∧
        DynamicRejects valid c p cred direct g e
  | .Ok out =>
      (∀ g ∈ gs, Admission.Grant valid c p g direct false (.Ok ())) ∧
      (∀ g ∈ gs, ¬ (direct = true ∧ g.private = true)) ∧
      ∃ sources more, Resolver.Numbered prior.val.length gs sources ∧
        Proposition.Compilation p c cred sources more ∧
        out.val = prior.val ++ more

def ModeDirect (mode : context.Projection) : Bool :=
  match mode with | .Direct => true | .Indexed .. => false

def EffectiveMeaning (valid : policy.Ceiling → Prop) (c : descriptor.Catalog)
    (p : store.Policy) (caller : server.Caller) (mode : context.Projection) : Reply → Prop :=
  FollowedBy (Check (Identity caller) .InvalidSubject) fun _ =>
  FollowedBy (Check (valid caller.credential) .InvalidResourceType) fun _ =>
  FollowedBy (AssignedMeaning p c caller) fun prior =>
    DynamicExtension valid c p caller.credential (ModeDirect mode) caller.grants.val prior

private theorem reject_unique {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    {p cred d g e e'} (left : Resolver.Rejects valid c p cred d g e)
    (right : Resolver.Rejects valid c p cred d g e') : e = e' := by
  have grant := Admission.check_grant limit resource bound p g d false
  rcases left with bad | ⟨good, rfl, _⟩ <;> rcases right with bad' | ⟨good', rfl, _⟩
  · exact core.result.Result.Err.inj (grant.unique bad bad')
  · cases grant.unique bad good'
  · cases grant.unique good bad'
  · rfl

private theorem dynamic_reject_unique {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    {p cred d g e e'} (left : DynamicRejects valid c p cred d g e)
    (right : DynamicRejects valid c p cred d g e') : e = e' := by
  rcases left with dp | ⟨notdp, r⟩
  · rcases right with dp' | ⟨notdp', _⟩
    · rcases dp with ⟨_, _, rfl⟩
      rcases dp' with ⟨_, _, rfl⟩
      rfl
    · exact (notdp' ⟨dp.1, dp.2.1⟩).elim
  · rcases right with dp' | ⟨notdp', r'⟩
    · exact (notdp ⟨dp'.1, dp'.2.1⟩).elim
    · exact reject_unique limit resource bound r r'

private theorem dynamic_consistent {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    {p cred direct gs prior out}
    (h : DynamicExtension valid c p cred direct gs prior (.Ok out)) :
    ∀ g ∈ gs, ¬ ∃ e, DynamicRejects valid c p cred direct g e := by
  obtain ⟨ok, nopriv, sources, more, numbered, compiled, suffix⟩ := h
  clear suffix
  generalize prior.val.length = i at numbered
  induction numbered generalizing more with
  | nil => simp
  | @cons _ _ _ g _ _ _ ih =>
    cases compiled with
    | cons head tail =>
      rw [List.forall_mem_cons] at ok nopriv ⊢
      refine ⟨?_, ih ok.2 nopriv.2 _ tail⟩
      rintro ⟨e, dp | ⟨notdp, failed | ⟨good, _, bad⟩⟩⟩
      · rcases dp with ⟨hdir, priv, _⟩
        exact nopriv.1 ⟨hdir, priv⟩
      · cases (Admission.check_grant limit resource bound p g direct false).unique
          ok.1 failed
      · exact head.2.2 bad

private theorem dynamic_unique {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    {p cred d gs prior x y}
    (left : DynamicExtension valid c p cred d gs prior x)
    (right : DynamicExtension valid c p cred d gs prior y) : x = y := by
  cases x <;> cases y
  · obtain ⟨_, _, _, more, numbered, compiled, lhs⟩ := left
    obtain ⟨_, _, _, more', numbered', compiled', rhs⟩ := right
    cases Resolver.Numbered.unique numbered numbered'
    cases Assignments.Compilation_unique compiled compiled'
    exact congrArg core.result.Result.Ok (Slice.val_inj (lhs.trans rhs.symm))
  · obtain ⟨_, first, _⟩ := right
    exact (dynamic_consistent limit resource bound left _ first.mem first.1).elim
  · obtain ⟨_, first, _⟩ := left
    exact (dynamic_consistent limit resource bound right _ first.mem first.1).elim
  · obtain ⟨_, head, err⟩ := left
    obtain ⟨_, head', err'⟩ := right
    cases head.unique head'
    exact congrArg core.result.Result.Err
      (dynamic_reject_unique limit resource bound err err')

private abbrev dynamicBody (catalog : descriptor.Catalog) (p : store.Policy)
    (cred : policy.Ceiling) (d : Bool) :
    core.slice.iter.Iter policy.Grant × alloc.vec.Vec policy.Rule →
      Result (ControlFlow (core.slice.iter.Iter policy.Grant × alloc.vec.Vec policy.Rule)
        (core.result.Result (alloc.vec.Vec policy.Rule) policy.expand.PolicyError)) :=
  fun state =>
    policy.expand.effective_grants_loop.body catalog p cred d state.1 state.2

private theorem dynamic_scan {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (cred : policy.Ceiling)
    (d : Bool) (gs : List policy.Grant) (prior : Slice policy.Rule)
    (room : prior.val.length + gs.length < UScalarTy.Usize.size) :
    ∃ n reply, n ≤ gs.length + 1 ∧
      Runs (dynamicBody c p cred d)
        (((⟨gs⟩ : core.slice.iter.Iter policy.Grant), prior)) n (.ok reply) ∧
      DynamicExtension valid c p cred d gs prior reply := by
  induction gs generalizing prior with
  | nil =>
    exact ⟨1, .Ok prior, Nat.le_refl _, .done rfl,
      by simp, by simp, [], [], .nil, .nil, by simp⟩
  | cons g gs ih =>
    simp only [List.length_cons] at room
    have law := Admission.check_grant limit resource bound p g d false
    obtain ⟨r, exec, spec⟩ := law.out
    have stop (e : policy.expand.PolicyError)
        (hrej : DynamicRejects valid c p cred d g e)
        (step : dynamicBody c p cred d
          (((⟨g :: gs⟩ : core.slice.iter.Iter policy.Grant), prior)) =
          .ok (.done (.Err e))) :
        ∃ n reply, n ≤ (g :: gs).length + 1 ∧
          Runs (dynamicBody c p cred d)
            (((⟨g :: gs⟩ : core.slice.iter.Iter policy.Grant), prior)) n (.ok reply) ∧
          DynamicExtension valid c p cred d (g :: gs) prior reply :=
      ⟨1, .Err e, by simp, .done step,
        g, Scan.First.cons.mpr (.inl ⟨rfl, e, hrej⟩), hrej⟩
    by_cases privateDirect : d = true ∧ g.private = true
    · rcases privateDirect with ⟨hd, hpriv⟩
      apply stop .InvalidPrivacy (Or.inl ⟨hd, hpriv, rfl⟩)
      subst hd
      simp [dynamicBody, policy.expand.effective_grants_loop.body,
        IteratorSliceIter.next_cons, hpriv]
    · cases r with
      | Err e =>
        apply stop e (Or.inr ⟨privateDirect, Or.inl spec⟩)
        cases d with
        | false =>
          simp only [dynamicBody, policy.expand.effective_grants_loop.body,
            core.slice.iter.IteratorSliceIter.next, bind_ok, exec,
            Bool.false_eq_true, ↓reduceIte]
          rfl
        | true =>
          have hprivFalse : g.private = false := by
            cases hg : g.private <;> simp_all
          simp only [dynamicBody, policy.expand.effective_grants_loop.body,
            core.slice.iter.IteratorSliceIter.next, bind_ok, hprivFalse,
            Bool.false_eq_true, ↓reduceIte, exec]
          rfl
      | Ok _unit =>
        obtain ⟨expanded, compiled, meaning⟩ :=
          Expansion.total_of_reach reach p g cred c (alloc.vec.Vec.len prior)
        cases expanded with
        | Err e =>
          apply stop e (Or.inr ⟨privateDirect, Or.inr ⟨spec, meaning.1, meaning.2⟩⟩)
          cases d with
          | false =>
            simp only [dynamicBody, policy.expand.effective_grants_loop.body,
              core.slice.iter.IteratorSliceIter.next, bind_ok, exec,
              core.result.Result.Insts.CoreOpsTry.branch, compiled,
              Bool.false_eq_true, ↓reduceIte]
            rfl
          | true =>
            have hprivFalse : g.private = false := by
              cases hg : g.private <;> simp_all
            simp only [dynamicBody, policy.expand.effective_grants_loop.body,
              core.slice.iter.IteratorSliceIter.next, bind_ok, hprivFalse,
              core.result.Result.Insts.CoreOpsTry.branch, exec, compiled,
              Bool.false_eq_true, ↓reduceIte]
            rfl
        | Ok rule =>
          have good : ¬ ∃ e, DynamicRejects valid c p cred d g e := by
            rintro ⟨e, dp | ⟨notdp, failed | ⟨goodg, _, bad⟩⟩⟩
            · exact privateDirect ⟨dp.1, dp.2.1⟩
            · cases law.unique spec failed
            · exact meaning.2.2 bad
          let next : Slice policy.Rule := ⟨prior.val ++ [rule], by simp; omega⟩
          have len : next.val.length = prior.val.length + 1 := by simp [next]
          have push : alloc.vec.Vec.push prior rule = .ok next :=
            alloc.vec.Vec.push_eq_ok_iff.mpr rfl
          have step : dynamicBody c p cred d
              (((⟨g :: gs⟩ : core.slice.iter.Iter policy.Grant), prior)) =
              .ok (.cont (((⟨gs⟩ : core.slice.iter.Iter policy.Grant), next))) := by
            cases d with
            | false =>
              simp only [dynamicBody, policy.expand.effective_grants_loop.body,
                core.slice.iter.IteratorSliceIter.next, bind_ok, exec,
                core.result.Result.Insts.CoreOpsTry.branch, compiled, push,
                Bool.false_eq_true, ↓reduceIte]
            | true =>
              have hprivFalse : g.private = false := by
                cases hg : g.private <;> simp_all
              simp only [dynamicBody, policy.expand.effective_grants_loop.body,
                core.slice.iter.IteratorSliceIter.next, bind_ok, hprivFalse,
                core.result.Result.Insts.CoreOpsTry.branch, exec, compiled, push,
                Bool.false_eq_true, ↓reduceIte]
          obtain ⟨n, reply, budget, run, result⟩ :=
            ih next (by rw [len]; omega)
          refine ⟨n + 1, reply, Nat.succ_le_succ budget, .cont step run, ?_⟩
          cases reply with
          | Err e =>
            obtain ⟨later, first, err⟩ := result
            exact ⟨later, Scan.First.cons.mpr (.inr ⟨good, first⟩), err⟩
          | Ok rules =>
            obtain ⟨rest, noPriv, sources, more, numbered, tail, eq⟩ := result
            rw [len] at numbered
            exact ⟨List.forall_mem_cons.mpr ⟨spec, rest⟩,
              List.forall_mem_cons.mpr ⟨privateDirect, noPriv⟩,
              (prior.len, g) :: sources, rule :: more,
              .cons rfl numbered, .cons meaning tail,
              by simp [eq, next]⟩

private theorem dynamic_extend {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (caller : server.Caller)
    (d : Bool)
    (size : p.bindings.val.length + caller.grants.val.length < UScalarTy.Usize.size)
    (prior : Slice policy.Rule)
    (accepted : AssignedMeaning p c caller (.Ok prior)) :
    Exact (policy.expand.effective_grants_loop ⟨caller.grants.val⟩ c p
        caller.credential d prior)
      (DynamicExtension valid c p caller.credential d caller.grants.val prior) := by
  obtain ⟨_, roster, compiled⟩ := accepted
  have enough : prior.val.length + caller.grants.val.length < UScalarTy.Usize.size := by
    rw [MarkedCompilation.length compiled]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add roster.bound (Nat.le_refl _)) size
  obtain ⟨_, reply, budget, run, result⟩ := dynamic_scan limit resource bound reach p
    caller.credential d caller.grants.val prior enough
  exact .of_total ⟨reply, run.iterate_eq budget, result⟩
    (fun _ _ => dynamic_unique limit resource bound)

theorem effective_exact {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    Exact (policy.expand.effective_grants c p caller mode)
      (EffectiveMeaning valid c p caller mode) := by
  have room := Storage.resolver_capacity p caller stored provided
  have size : p.bindings.val.length + caller.grants.val.length < UScalarTy.Usize.size := room.1
  unfold policy.expand.effective_grants EffectiveMeaning
  by_cases identity : Identity caller
  · rw [check_pass identity]
    obtain ⟨principal, session⟩ := identity
    simp only [textIsEmpty, principal, session, decide_false, bind_ok,
      Bool.false_eq_true, ite_false]
    refine Exact.chain (limit caller.credential) (by intros; rfl) ?_
    intro _ _
    have assigned : Exact (policy.expand.assigned c p caller) (AssignedMeaning p c caller) :=
      assigned_exact reach c p caller privacy
    cases mode <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] <;>
      refine Exact.chain assigned (by intros; rfl) ?_
    · exact dynamic_extend limit resource bound reach p caller true size
    · exact dynamic_extend limit resource bound reach p caller false size
  · apply Exact.of_result (x := .Err .InvalidSubject)
    · by_cases empty : caller.principal.val = []
      · simp [textIsEmpty, empty]
      by_cases session : caller.subject_context.val = []
      · simp [textIsEmpty, empty, session]
      · exact False.elim (identity ⟨empty, session⟩)
    · intro r
      simp [FollowedBy, Check, identity]

theorem effective_iff {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) (reply : Reply) :
    policy.expand.effective_grants c p caller mode = .ok reply ↔
      EffectiveMeaning valid c p caller mode reply :=
  (effective_exact limit resource bound reach p caller mode privacy stored provided).iff reply

theorem EffectiveMeaning.unique {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
    {a b} (ha : EffectiveMeaning valid c p caller mode a)
    (hb : EffectiveMeaning valid c p caller mode b) : a = b :=
  (effective_exact limit resource bound reach p caller mode privacy stored provided).unique ha hb

theorem effective_unique {c p caller mode reply1 reply2}
    (h1 : policy.expand.effective_grants c p caller mode = .ok reply1)
    (h2 : policy.expand.effective_grants c p caller mode = .ok reply2) : reply1 = reply2 :=
  Result.ok.inj (h1.symm.trans h2)

theorem effective_total {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    ∃ result : core.result.Result (Slice policy.Rule) policy.expand.PolicyError,
      policy.expand.effective_grants c p caller mode = .ok result :=
  (effective_exact limit resource bound reach p caller mode privacy stored provided).total

theorem effective_grants_total_of_invariants
    (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (valid : policy.Ceiling → Prop)
    (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    ∃ result : core.result.Result (alloc.vec.Vec policy.Rule) policy.expand.PolicyError,
      policy.expand.effective_grants c p caller mode = .ok result :=
  effective_total limit resource bound reach p caller mode privacy stored provided

theorem admission_resourceLaw_catalog (c : descriptor.Catalog) :
    Admission.ResourceLaw c := by
  intro s
  obtain ⟨b, hb, hiff⟩ := Hierarchy.catalog_is_resource c s
  exact ⟨b, hb, by
    simpa [Admission.Resource, Hierarchy.IsResource,
      Hierarchy.HasResourceAt] using hiff⟩

theorem expansion_reachability :
    Expansion.Reachability := by
  intro k s
  obtain ⟨b, hb, hiff⟩ := Hierarchy.key_reaches k s
  exact ⟨b, hb, hiff⟩

theorem effective_grants_total_catalog
    (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (valid : policy.Ceiling → Prop)
    (limit : Admission.LimitLaw valid) (bound : Authoring.ServiceBound c)
    (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    ∃ result : core.result.Result (alloc.vec.Vec policy.Rule) policy.expand.PolicyError,
      policy.expand.effective_grants c p caller mode = .ok result :=
  effective_total limit (admission_resourceLaw_catalog c) bound
    expansion_reachability p caller mode privacy stored provided

/-- For a Server flow whose binding scopes satisfy the explicit namespace
    room invariant, generated resolution always returns an outer `ok` (a
    core `Ok rules` or a specified `PolicyError`) without assuming no
    privacy mark on stored assignments or caller grants. -/
theorem effective_grants_ok_iff_of_invariants
    (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (valid : policy.Ceiling → Prop)
    (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
    (reply : Reply) :
    policy.expand.effective_grants c p caller mode = .ok reply ↔
      EffectiveMeaning valid c p caller mode reply :=
  effective_iff limit resource bound reach p caller mode privacy stored provided reply

theorem mark_private_keys_ok_iff (catalog : descriptor.Catalog) (p : store.Policy)
    (caller : server.Caller) (assignment : store.Assignment) (rule out : policy.Rule)
    (room : ScopeRoom assignment.grant.scope) :
    policy.expand.mark_private_keys catalog p caller assignment rule = .ok out ↔
      ∃ b : Bool, out = { rule with «private» := b } ∧
        (b = true ↔ rule.private = true ∨ ∃ key ∈ rule.keys.val,
          policy.expand.Policy.is_private_for_subject_and_key p catalog
            caller.principal assignment key = .ok true) := by
  obtain ⟨b, h, spec⟩ := mark_private_keys_exact catalog p caller assignment rule room
  constructor
  · intro eq
    have same : out = { rule with «private» := b } := Result.ok.inj (eq.symm.trans h)
    exact ⟨b, same, spec⟩
  · rintro ⟨b', rfl, spec'⟩
    have same : b' = b := by
      let P := rule.private = true ∨ ∃ key ∈ rule.keys.val,
        policy.expand.Policy.is_private_for_subject_and_key p catalog
          caller.principal assignment key = .ok true
      by_cases hp : P
      · have hb' : b' = true := spec'.mpr hp
        have hb : b = true := spec.mpr hp
        exact hb'.trans hb.symm
      · have hb' : b' = false := by
          cases b' with
          | false => rfl
          | true => exact (hp (spec'.mp rfl)).elim
        have hb : b = false := by
          cases b with
          | false => rfl
          | true => exact (hp (spec.mp rfl)).elim
        exact hb'.trans hb.symm
    subst same
    exact h

theorem mark_private_keys_preserves_fields (catalog : descriptor.Catalog) (p : store.Policy)
    (caller : server.Caller) (assignment : store.Assignment) (rule out : policy.Rule)
    (room : ScopeRoom assignment.grant.scope)
    (h : policy.expand.mark_private_keys catalog p caller assignment rule = .ok out) :
    out.scope = rule.scope ∧ out.keys = rule.keys ∧ out.effect = rule.effect ∧
      out.predicate = rule.predicate ∧ out.may_error = rule.may_error ∧
      out.final_rule = rule.final_rule ∧ out.source = rule.source ∧
      (out.private = true ↔ rule.private = true ∨ ∃ key ∈ rule.keys.val,
        policy.expand.Policy.is_private_for_subject_and_key p catalog
          caller.principal assignment key = .ok true) := by
  obtain ⟨b, same, spec⟩ := (mark_private_keys_ok_iff catalog p caller assignment rule out room).mp h
  subst same
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, spec⟩

def EffectiveOrigins (p : store.Policy) (caller : server.Caller)
    (stored : List StoredSource) (provided : List Proposition.Source) : Prop :=
  StoredRoster p caller.principal 0 p.bindings.val stored ∧
    Resolver.Numbered stored.length caller.grants.val provided

theorem EffectiveOrigins.unique {p caller stored stored' provided provided'}
    (h : EffectiveOrigins p caller stored provided)
    (k : EffectiveOrigins p caller stored' provided') :
    stored = stored' ∧ provided = provided' := by
  obtain ⟨left, numbered⟩ := h
  obtain ⟨right, numbered'⟩ := k
  have sameStored : stored = stored' := left.unique right
  subst sameStored
  exact ⟨rfl, Resolver.Numbered.unique numbered numbered'⟩

theorem EffectiveOrigins.indices {p caller stored provided}
    (h : EffectiveOrigins p caller stored provided) :
    ((stored.map fun x => x.1.val) ++ (provided.map fun x => x.1.val)).Nodup := by
  obtain ⟨roster, numbered⟩ := h
  have chosen := StoredRoster.indices roster
  have given := Resolver.Numbered.indices numbered
  rw [chosen, given]
  have seq := List.range'_append_1 (s := 0) (m := stored.length)
    (n := caller.grants.val.length)
  rw [Nat.zero_add] at seq
  rw [seq]
  exact List.nodup_range'

theorem AssignedMeaning.decomposition {p c caller reply}
    (h : AssignedMeaning p c caller reply) :
    match reply with
    | .Ok rules =>
        ∃ sources : List StoredSource,
          StoredRoster p caller.principal 0 p.bindings.val sources ∧
          MarkedCompilation p c caller sources rules.val ∧
          rules.val.length = sources.length
    | .Err err =>
        err = .BroaderThanCeiling ∧
          ∃ a ∈ p.bindings.val, Assignments.Bad p c caller a := by
  cases reply with
  | Ok rules =>
    obtain ⟨sources, roster, compiled⟩ := h
    exact ⟨sources, roster, compiled, MarkedCompilation.length compiled⟩
  | Err err => exact h

theorem EffectiveMeaning.decomposition {valid c p caller mode rules}
    (h : EffectiveMeaning valid c p caller mode (.Ok rules)) :
    ∃ (stored : List StoredSource) (provided : List Proposition.Source)
      (storedRules dynamicRules : List policy.Rule),
      EffectiveOrigins p caller stored provided ∧
      MarkedCompilation p c caller stored storedRules ∧
      Proposition.Compilation p c caller.credential provided dynamicRules ∧
      (∀ g ∈ caller.grants.val,
        Admission.Grant valid c p g (ModeDirect mode) false (.Ok ())) ∧
      (∀ g ∈ caller.grants.val, ¬ (ModeDirect mode = true ∧ g.private = true)) ∧
      rules.val = storedRules ++ dynamicRules := by
  simp only [EffectiveMeaning, followed_ok] at h
  obtain ⟨_, _, _, _, prior, ⟨stored, roster, marked⟩, grantOk, noPriv,
    provided, dynamicRules, numbered, compiled, append⟩ := h
  have length := MarkedCompilation.length marked
  rw [length] at numbered
  refine ⟨stored, provided, prior.val, dynamicRules,
    ⟨roster, numbered⟩, marked, compiled, grantOk, noPriv, ?_⟩
  rw [append]

theorem dynamic_compilation_metadata {p c cred sources rules}
    (h : Proposition.Compilation p c cred sources rules) {rule : policy.Rule}
    (mem : rule ∈ rules) :
    ∃ origin g, (origin, g) ∈ sources ∧ Expansion.Metadata g origin rule := by
  induction h with
  | nil => cases mem
  | cons expansion tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, _, List.mem_cons_self, expansion.1⟩
    · obtain ⟨origin, g, member, metadata⟩ := ih later
      exact ⟨origin, g, List.mem_cons_of_mem _ member, metadata⟩

theorem dynamic_compilation_private {p c cred sources rules}
    (h : Proposition.Compilation p c cred sources rules) {rule : policy.Rule}
    (mem : rule ∈ rules) :
    ∃ origin g, (origin, g) ∈ sources ∧ rule.private = g.private := by
  obtain ⟨origin, g, member, metadata⟩ := dynamic_compilation_metadata h mem
  exact ⟨origin, g, member, metadata.2.2.2.2.1⟩

theorem expanded_keys_exact {p g cred catalog id rule}
    (h : Expansion.Expanded p g cred catalog id rule) (name : name.Text) :
    name ∈ rule.keys.val ↔
      ∃ k ∈ catalog, k.permission.key = name ∧ Expansion.Included p g cred k := by
  rw [Expansion.Ordered.membership h.2.1]

theorem effective_grants_ok_of_meaning {valid c p caller mode}
    (limit : Admission.LimitLaw valid) (resource : Admission.ResourceLaw c)
    (bound : Authoring.ServiceBound c) (reach : Expansion.Reachability)
    (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
    {rules : Slice policy.Rule}
    (h : EffectiveMeaning valid c p caller mode (.Ok rules)) :
    policy.expand.effective_grants c p caller mode = .ok (.Ok rules) :=
  (effective_iff limit resource bound reach p caller mode privacy stored provided (.Ok rules)).mpr h

theorem effective_grants_total_of_bounds
    (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (valid : policy.Ceiling → Prop)
    (limit : Admission.LimitLaw valid) (bound : ServerCapacity.CatalogBound c)
    (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    ∃ result : core.result.Result (alloc.vec.Vec policy.Rule) policy.expand.PolicyError,
      policy.expand.effective_grants c p caller mode = .ok result :=
  effective_total limit (admission_resourceLaw_catalog c) bound.1
    expansion_reachability p caller mode privacy stored provided

theorem effective_grants_ok_iff_of_bounds
    (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (valid : policy.Ceiling → Prop)
    (limit : Admission.LimitLaw valid) (bound : ServerCapacity.CatalogBound c)
    (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
    (reply : Reply) :
    policy.expand.effective_grants c p caller mode = .ok reply ↔
      EffectiveMeaning valid c p caller mode reply :=
  effective_iff limit (admission_resourceLaw_catalog c) bound.1
    expansion_reachability p caller mode privacy stored provided reply

theorem scopeRoom_of_le (s : name.Name) (h : s.segments.val.length ≤ 256) :
    ScopeRoom s := by
  unfold ScopeRoom
  change s.segments.val.length + 1 < 18446744073709551616
  omega

theorem privacyRoom_of_bounds (p : store.Policy)
    (h : ∀ a ∈ p.bindings.val, a.grant.scope.segments.val.length ≤ 256) :
    PrivacyRoom p :=
  fun a ha => scopeRoom_of_le a.grant.scope (h a ha)

theorem effective_grants_exact {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    Exact (policy.expand.effective_grants c p caller mode)
      (EffectiveMeaning valid c p caller mode) :=
  effective_exact limit resource bound reach p caller mode privacy stored provided

theorem effective_grants_total {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) (privacy : PrivacyRoom p)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    ∃ result : core.result.Result (alloc.vec.Vec policy.Rule) policy.expand.PolicyError,
      policy.expand.effective_grants c p caller mode = .ok result :=
  effective_total limit resource bound reach p caller mode privacy stored provided

end AuthzProof.ResolverPrivacy
