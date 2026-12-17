module
public import AuthzProof.Registration
public import AuthzProof.Pattern
public import AuthzProof.Rpc
public import AuthzProof.ServerCapacity
public import AuthzProof.FlowInvariants

/-! General registration laws without assuming a policy is privacy-free.

The predicates in this file are independent mathematical relations mirroring
the generated validation checks. The generated Rust-derived functions are
proved total and exact with respect to them under explicit capacity,
allocation, reachability, catalog and limit-law assumptions. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
open AuthzProof
open AuthzProof.Expansion (Checked)
open AuthzProof.Selection (Selected)
open Classical
namespace AuthzProof.RegistrationGeneral

/-! ## Direct mode and allocation rooms -/

def DirectMode : context.Projection → Bool
  | .Direct => true
  | .Indexed _ _ => false

/-- The `visible_prefixes` walk pushes at most one prefix per scope segment,
    after pushing root. -/
def ScopeRoom (scope : name.Name) : Prop :=
  scope.segments.val.length + 1 < UScalarTy.Usize.size

def ValidationRoom (p : store.Policy) : Prop :=
  ∀ a ∈ p.bindings.val, ScopeRoom a.grant.scope

/-! ## Small equality and geometry helpers -/

private theorem bool_true_of_spec {f : Result Bool} {P : Prop}
    (spec : ∃ b, f = .ok b ∧ (b = true ↔ P)) (h : P) : f = .ok true := by
  obtain ⟨b, hf, hb⟩ := spec
  rw [hf]
  exact congrArg Result.ok (hb.mpr h)

private theorem bool_false_of_spec {f : Result Bool} {P : Prop}
    (spec : ∃ b, f = .ok b ∧ (b = true ↔ P)) (h : ¬ P) : f = .ok false := by
  obtain ⟨b, hf, hb⟩ := spec
  cases b with
  | true => exact (h (hb.mp rfl)).elim
  | false => exact hf

private theorem bool_false_eq {b : Bool} {P : Prop} (hspec : b = true ↔ P) (h : ¬ P) :
    b = false := by
  cases b with
  | true => exact (h (hspec.mp rfl)).elim
  | false => rfl

private theorem text_ne_exact (a b : name.Text) :
    ∃ r, core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok r ∧ (r = true ↔ a ≠ b) := by
  have h := Lookup.equal a b
  refine ⟨!(decide (a = b)), ?_, ?_⟩
  · simp only [Primitives.trait_ne_exact, h]
  · by_cases same : a = b <;> simp [same]

private theorem effect_ne_exact (a b : policy.Effect) :
    ∃ r, core.cmp.PartialEq.ne.trait_default policy.Effect.Insts.CoreCmpPartialEqEffect a b =
      .ok r ∧ (r = true ↔ a ≠ b) :=
  Selectors.effect_ne a b

private theorem standard_ne_exact (a b : descriptor.Standard) :
    ∃ r, core.cmp.PartialEq.ne.trait_default descriptor.Standard.Insts.CoreCmpPartialEqStandard a b =
      .ok r ∧ (r = true ↔ a ≠ b) := by
  cases a <;> cases b <;>
    first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

private theorem same_name_exact (a b : name.Name) :
    ∃ r, policy.expand.same_name a b = .ok r ∧ (r = true ↔ a = b) := by
  refine ⟨decide (a.segments.val = b.segments.val), ?_, ?_⟩
  · simpa [policy.expand.same_name] using nameEquality a b
  · rw [decide_eq_true_eq]
    constructor
    · intro h; cases a; cases b; exact congrArg name.Name.mk (Slice.val_inj h)
    · intro h; subst b; rfl

private theorem contains_name_exact (names : Slice name.Name) (candidate : name.Name) :
    ∃ b, policy.expand.contains_name names candidate = .ok b ∧
      (b = true ↔ candidate ∈ names.val) := by
  have spec := Scan.any (policy.expand.contains_name_loop.body candidate)
    (fun x : name.Name => x = candidate) rfl (by
      intro x xs
      by_cases same : x = candidate
      · subst x
        left
        refine ⟨rfl, ?_⟩
        have eq : name.Name.Insts.CoreCmpPartialEqName.eq candidate candidate = .ok true := by
          rw [nameEquality]; simp
        simp [policy.expand.contains_name_loop.body, IteratorSliceIter.next_cons, eq]
      · right
        refine ⟨same, ?_⟩
        have neq : name.Name.Insts.CoreCmpPartialEqName.eq x candidate = .ok false := by
          rw [nameEquality]
          have hne : ¬ (x.segments.val = candidate.segments.val) := by
            intro h
            apply same
            cases x; cases candidate
            exact congrArg name.Name.mk (Slice.val_inj h)
          simp [hne]
        simp [policy.expand.contains_name_loop.body, IteratorSliceIter.next_cons, neq])
    names.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, found.trans (by simp)⟩
  simpa [policy.expand.contains_name, policy.expand.contains_name_loop,
    into_iter_eq_ok, bind_ok] using run

private theorem strict_descendant_exact (parent child : name.Name) :
    ∃ b, policy.expand.strict_descendant parent child = .ok b ∧
      (b = true ↔ Covers parent child ∧ parent ≠ child) := by
  obtain ⟨c, hcov, hc⟩ := prefixTest parent child
  cases c with
  | false =>
    have ncover : ¬ Covers parent child := fun h => Bool.noConfusion (hc.mpr h)
    refine ⟨false, ?_, ?_⟩
    · simp only [policy.expand.strict_descendant, hcov]
      rfl
    · simp [ncover]
  | true =>
    have cover : Covers parent child := hc.mp rfl
    obtain ⟨r, hr, hspec⟩ := same_name_exact parent child
    refine ⟨!r, ?_, ?_⟩
    · simp only [policy.expand.strict_descendant, hcov, bind_ok, hr, ite_true]
    · by_cases same : parent = child
      · have rtrue : r = true := hspec.mpr same
        simp [same, rtrue]
      · have rfalse : r = false := by
          cases r with
          | true => exact (same (hspec.mp rfl)).elim
          | false => rfl
        constructor
        · intro _
          exact ⟨cover, same⟩
        · intro _
          simp [rfalse]

/-! ## Atom prefix agreement -/

def AtomAgrees (atom : domain.Atom) (segment : name.Text) : Prop :=
  match atom with
  | .Literal value => value = segment
  | .Id _ => True

def AtomPrefixAgree (pattern : domain.Pattern) (scope : name.Name) (limit : Nat) : Prop :=
  ∀ i (_hi : i < limit) (hp : i < pattern.atoms.val.length)
    (hs : i < scope.segments.val.length),
    AtomAgrees (pattern.atoms.val[i]'hp) (scope.segments.val[i]'hs)

def BelowPattern (pattern : domain.Pattern) (scope : name.Name) : Prop :=
  pattern.atoms.val.length < scope.segments.val.length ∧
    AtomPrefixAgree pattern scope pattern.atoms.val.length

def AsWrittenPatternCovers (pattern : domain.Pattern) (scope : name.Name) : Prop :=
  pattern.atoms.val.length ≤ scope.segments.val.length ∧
    AtomPrefixAgree pattern scope pattern.atoms.val.length

def MatchesPatternName (pattern : domain.Pattern) (scope : name.Name) : Prop :=
  pattern.atoms.val.length = scope.segments.val.length ∧
    AtomPrefixAgree pattern scope pattern.atoms.val.length

theorem reaches_iff_atomPrefix {pattern : domain.Pattern} {scope : name.Name} :
    Hierarchy.Reaches pattern scope ↔
      scope.segments.val.length ≤ pattern.atoms.val.length ∧
        AtomPrefixAgree pattern scope scope.segments.val.length := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro i hi hp hs
    cases atom : pattern.atoms.val[i]'hp with
    | Id _ => trivial
    | Literal v =>
      have hs' := h.2 i hi hp v atom
      exact hs'.symm
  · intro h
    refine ⟨h.1, ?_⟩
    intro i hi hj v lit
    have ag := h.2 i hi hj hi
    rw [lit] at ag
    exact ag.symm

theorem binds_iff_atomPrefix {pattern : domain.Pattern} {scope : name.Name} :
    Hierarchy.Binds pattern scope ↔ MatchesPatternName pattern scope := by
  unfold Hierarchy.Binds MatchesPatternName
  rw [reaches_iff_atomPrefix]
  constructor
  · rintro ⟨⟨le, ag⟩, eq⟩
    exact ⟨eq.symm, fun i hi hp hs => ag i (by omega) hp hs⟩
  · rintro ⟨eq, ag⟩
    exact ⟨⟨by omega, fun i hi hp hs => ag i (by omega) hp hs⟩, eq.symm⟩

private theorem iterator_loop_nil_done {α β : Type}
    (body : Iter α → Result (ControlFlow (Iter α) β)) (y : β)
    (h : body ⟨[]⟩ = .ok (.done y)) :
    loop body (⟨[]⟩ : Iter α) = .ok y := by
  unfold loop
  change iterate body 1 ⟨[]⟩ = .ok y
  rw [iterate, h]

private theorem iterator_loop_cons_done {α β : Type}
    (body : Iter α → Result (ControlFlow (Iter α) β)) (x : α) (xs : List α) (y : β)
    (h : body ⟨x :: xs⟩ = .ok (.done y)) :
    loop body (⟨x :: xs⟩ : Iter α) = .ok y := by
  unfold loop
  change iterate body (xs.length + 1 + 1) ⟨x :: xs⟩ = .ok y
  rw [iterate, h]

private theorem iterator_loop_cons_cont {α β : Type}
    (body : Iter α → Result (ControlFlow (Iter α) β)) (x : α) (xs : List α)
    (h : body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) :
    loop body (⟨x :: xs⟩ : Iter α) = loop body (⟨xs⟩ : Iter α) := by
  unfold loop
  change iterate body (xs.length + 1 + 1) ⟨x :: xs⟩ =
    iterate body (xs.length + 1) ⟨xs⟩
  rw [iterate, h]

/-! ## Generic monotone scan to a machine-word limit -/

private theorem scanToLimit_runs (limit : Std.Usize)
    (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (P : Nat → Prop)
    (stop : ∀ i, limit.val ≤ i.val → body i = .ok (.done true))
    (go : ∀ i (hi : i.val < limit.val), P i.val →
      body i = .ok (.cont (⟨i.val + 1,
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) limit.bound⟩ : Std.Usize)))
    (fail : ∀ i (_hi : i.val < limit.val), ¬ P i.val →
      body i = .ok (.done false)) :
    ∀ remaining (i : Std.Usize), i.val + remaining = limit.val →
      ∃ n b, n ≤ remaining + 1 ∧ Runs body i n (.ok b) ∧
        (b = true ↔ ∀ j, i.val ≤ j → j < limit.val → P j) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i hpos
    refine ⟨1, true, Nat.le_refl _, .done (stop i (by omega)), ?_⟩
    constructor
    · intro _ j hj hlt; omega
    · intro _; rfl
  | succ rest ih =>
    intro i hpos
    have hlt : i.val < limit.val := by omega
    by_cases good : P i.val
    · let next : Std.Usize :=
        ⟨i.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) limit.bound⟩
      have hpos' : next.val + rest = limit.val := by dsimp [next]; omega
      obtain ⟨n, b, bound, run, spec⟩ := ih next hpos'
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simpa [next] using go i hlt good
      · rw [spec]
        constructor
        · intro h j hj hltj
          by_cases same : j = i.val
          · subst j; exact good
          · exact h j (by dsimp [next] at hj ⊢; omega) hltj
        · intro h j hj hltj
          exact h j (by dsimp [next] at hj ⊢; omega) hltj
    · refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
        .done (fail i hlt good), ?_⟩
      constructor
      · intro h; cases h
      · intro h
        exact (good (h i.val (Nat.le_refl _) hlt)).elim

private theorem scanToLimit_exact (limit : Std.Usize)
    (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (P : Nat → Prop)
    (stop : ∀ i, limit.val ≤ i.val → body i = .ok (.done true))
    (go : ∀ i (hi : i.val < limit.val), P i.val →
      body i = .ok (.cont (⟨i.val + 1,
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) limit.bound⟩ : Std.Usize)))
    (fail : ∀ i (_hi : i.val < limit.val), ¬ P i.val →
      body i = .ok (.done false)) :
    ∃ b, loop body (⟨0, by decide⟩ : Std.Usize) = .ok b ∧
      (b = true ↔ ∀ j, j < limit.val → P j) := by
  obtain ⟨n, b, bound, run, spec⟩ := scanToLimit_runs limit body P stop go fail
    limit.val (⟨0, by decide⟩ : Std.Usize) (by simp)
  refine ⟨b, ?_, by simpa using spec⟩
  unfold loop
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := limit.bound
    omega
  exact run.iterate_eq steps

/-! ## Lexical pattern helpers -/

def PatternTokenOK (segment : name.Text) : Prop :=
  segment.val ≠ [] ∧ Segment segment.val ∧
    ∀ b ∈ segment.val, b.val ≠ 123 ∧ b.val ≠ 125 ∧ b.val ≠ 42

private theorem not_forbidden_iff (byte : Std.U8) :
    ¬ (byte.val = 123 ∨ byte.val = 125 ∨ byte.val = 42) ↔
      byte.val ≠ 123 ∧ byte.val ≠ 125 ∧ byte.val ≠ 42 := by
  constructor
  · intro h
    exact ⟨fun e => h (.inl e), fun e => h (.inr (.inl e)), fun e => h (.inr (.inr e))⟩
  · intro h hor
    rcases hor with e | e | e
    · exact h.1 e
    · exact h.2.1 e
    · exact h.2.2 e

private theorem valid_pattern_token_exact (segment : name.Text) :
    ∃ b, policy.expand.valid_pattern_token segment = .ok b ∧
      (b = true ↔ PatternTokenOK segment) := by
  by_cases empty : segment.val = []
  · refine ⟨false, ?_, ?_⟩
    · have h := AuthzProof.textIsEmpty segment
      simp [policy.expand.valid_pattern_token, h, empty]
    · simp [PatternTokenOK, empty]
  · have hemp : name.Text.is_empty segment = .ok false := by
      rw [AuthzProof.textIsEmpty]; simp [empty]
    obtain ⟨s, hs, sspec⟩ := segmentTest segment
    cases s with
    | false =>
      have nseg : ¬ Segment segment.val := fun h => Bool.noConfusion (sspec.mpr h)
      refine ⟨false, ?_, ?_⟩
      · simp [policy.expand.valid_pattern_token, hemp, AuthzProof.textAsBytes, hs]
      · simp [PatternTokenOK, nseg]
    | true =>
      have segOK : Segment segment.val := sspec.mp rfl
      obtain ⟨b, exec, spec⟩ :=
        Scan.all policy.expand.valid_pattern_token_loop.body
          (fun byte : Std.U8 => ¬ (byte.val = 123 ∨ byte.val = 125 ∨ byte.val = 42))
          rfl (by
            intro byte rest
            by_cases bad : byte.val = 123 ∨ byte.val = 125 ∨ byte.val = 42
            · left
              refine ⟨?_, ?_⟩
              · intro h; exact h bad
              · rcases byte with ⟨v, hv⟩
                rcases bad with h | h | h
                · change v = 123 at h; subst v
                  simp [policy.expand.valid_pattern_token_loop.body,
                    IteratorSliceIter.next_cons]
                · change v = 125 at h; subst v
                  simp [policy.expand.valid_pattern_token_loop.body,
                    IteratorSliceIter.next_cons]
                · change v = 42 at h; subst v
                  simp [policy.expand.valid_pattern_token_loop.body,
                    IteratorSliceIter.next_cons]
            · right
              refine ⟨bad, ?_⟩
              rcases byte with ⟨v, hv⟩
              have h123 : v ≠ 123 := fun h => bad (.inl h)
              have h125 : v ≠ 125 := fun h => bad (.inr (.inl h))
              have h42 : v ≠ 42 := fun h => bad (.inr (.inr h))
              simp [policy.expand.valid_pattern_token_loop.body,
                IteratorSliceIter.next_cons, h123, h125, h42])
          segment.val
      have full : policy.expand.valid_pattern_token segment = .ok b := by
        simp only [policy.expand.valid_pattern_token, hemp, Bool.false_eq_true, ite_false,
          AuthzProof.textAsBytes, bind_ok, hs, ite_true, into_iter_eq_ok,
          policy.expand.valid_pattern_token_loop]
        exact exec
      refine ⟨b, full, ?_⟩
      rw [spec]
      constructor
      · intro h
        refine ⟨empty, segOK, ?_⟩
        intro byte mem
        exact (not_forbidden_iff byte).mp (h byte mem)
      · intro h byte mem
        exact (not_forbidden_iff byte).mpr (h.2.2 byte mem)


/-! ## Resource pattern grammar -/

def AtomWeight : domain.Atom → Nat
  | .Literal value => value.val.length
  | .Id _ => 1

def PrefixWeight (atoms : List domain.Atom) (k : Nat) : Nat :=
  ((atoms.take k).map AtomWeight).sum + (k - 1)

def DuplicateVariableBefore (pattern : domain.Pattern) (name : name.Text) (limit : Nat) : Prop :=
  ∃ (j : Nat) (hj : j < pattern.atoms.val.length),
    j < limit ∧ pattern.atoms.val[j]'hj = .Id name

def AtomShapeOK (pattern : domain.Pattern) (i : Nat)
    (hi : i < pattern.atoms.val.length) : Prop :=
  match pattern.atoms.val[i]'hi with
  | .Literal value => i % 2 = 0 ∧ PatternTokenOK value
  | .Id name => i % 2 = 1 ∧ PatternTokenOK name ∧
      ¬ DuplicateVariableBefore pattern name i

def ValidResourcePrefix (pattern : domain.Pattern) (k : Nat) : Prop :=
  (∀ i (_hi : i < k) (hlen : i < pattern.atoms.val.length),
      AtomShapeOK pattern i hlen) ∧
    (∀ j, 1 ≤ j → j ≤ k → PrefixWeight pattern.atoms.val j ≤ 65536)

def ValidResourcePattern (pattern : domain.Pattern) : Prop :=
  0 < pattern.atoms.val.length ∧ pattern.atoms.val.length ≤ 256 ∧
    ValidResourcePrefix pattern pattern.atoms.val.length

private theorem prefixWeight_zero (atoms : List domain.Atom) : PrefixWeight atoms 0 = 0 := rfl

private theorem prefixWeight_succ (atoms : List domain.Atom) (i : Nat)
    (hi : i < atoms.length) :
    PrefixWeight atoms (i + 1) =
      PrefixWeight atoms i + (if i = 0 then 0 else 1) + AtomWeight (atoms[i]'hi) := by
  induction atoms generalizing i with
  | nil => cases hi
  | cons a rest ih =>
    cases i with
    | zero =>
      simp [PrefixWeight, AtomWeight]
    | succ i =>
      have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
      have hrec := ih i hi'
      have hstep : (a :: rest).take (i + 1 + 1) = a :: rest.take (i + 1) := by
        simp [List.take_succ_cons]
      have hstep0 : (a :: rest).take (i + 1) = a :: rest.take i := by
        simp [List.take_succ_cons]
      simp only [PrefixWeight, hstep, hstep0, List.map_cons, List.sum_cons]
      have hadd := hrec
      simp only [PrefixWeight] at hadd
      have hnat : i + 1 + 1 - 1 = (i + 1 - 1) + 1 + 0 := by omega
      -- direct arithmetic with exponent index
      have hidx : (a :: rest)[i + 1]'hi = rest[i]'hi' := rfl
      rw [hidx]
      simp only [Nat.succ_ne_zero, reduceIte]
      -- compare expressions
      have hrec' : ((rest.take (i + 1)).map AtomWeight).sum + (i + 1 - 1) =
          ((rest.take i).map AtomWeight).sum + (i - 1) +
            (if i = 0 then 0 else 1) + AtomWeight (rest[i]'hi') := hrec
      by_cases h : i = 0
      · subst i
        simp at hrec' ⊢
        omega
      · rw [ite_eq_right h] at hrec'
        omega

private theorem duplicate_variable_exact (pattern : domain.Pattern) (target : name.Text)
    (limit : Std.Usize) (hlimit : limit.val ≤ pattern.atoms.val.length) :
    ∃ b, policy.expand.duplicate_variable pattern target limit = .ok b ∧
      (b = true ↔ DuplicateVariableBefore pattern target limit.val) := by
  let body := policy.expand.duplicate_variable_loop.body pattern target limit
  have runs : ∀ remaining (i : Std.Usize), i.val + remaining = limit.val →
      ∃ n b, n ≤ remaining + 1 ∧ Runs body i n (.ok b) ∧
        (b = true ↔ ∃ j, i.val ≤ j ∧ j < limit.val ∧
          ∃ (hj : j < pattern.atoms.val.length),
            pattern.atoms.val[j]'hj = .Id target) := by
    intro remaining
    induction remaining with
    | zero =>
      intro i hpos
      have hstop : ¬ i < limit := by show ¬ i.val < limit.val; omega
      refine ⟨1, false, Nat.le_refl _, .done ?_, ?_⟩
      · simp [body, policy.expand.duplicate_variable_loop.body, hstop]
      · constructor
        · intro h; cases h
        · intro h; omega
    | succ rest ih =>
      intro i hpos
      have hlt : i.val < limit.val := by omega
      have hcond : i < limit := hlt
      have hi : i.val < pattern.atoms.val.length := by omega
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
          pattern.atoms i = .ok (pattern.atoms.val[i.val]'hi) := by
        rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
        exact Slice.index_usize_of_lt _ _ hi
      have room : i.val + 1 < UScalarTy.Usize.size :=
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) limit.bound
      let next : Std.Usize := ⟨i.val + 1, room⟩
      have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt i _ room
      have hpos' : next.val + rest = limit.val := by dsimp [next]; omega
      cases atom : pattern.atoms.val[i.val]'hi with
      | Literal value =>
        obtain ⟨n, b, bound, run, spec⟩ := ih next hpos'
        refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
        · simp only [body, policy.expand.duplicate_variable_loop.body, hcond, hidx,
            bind_ok, atom, hadd]
          rfl
        · rw [spec]
          constructor
          · rintro ⟨j, hj1, hj2, hj3⟩
            exact ⟨j, by dsimp [next] at hj1; omega, hj2, hj3⟩
          · rintro ⟨j, hj1, hj2, hj3⟩
            by_cases same : j = i.val
            · subst j
              obtain ⟨_, heq⟩ := hj3
              rw [atom] at heq
              cases heq
            · exact ⟨j, by dsimp [next] at hj1 ⊢; omega, hj2, hj3⟩
      | Id existing =>
        have eq := Lookup.equal existing target
        by_cases same : existing = target
        · have htrue : name.Text.Insts.CoreCmpPartialEqText.eq existing target = .ok true := by
            rw [eq]; simp [same]
          have hstop : body i = .ok (.done true) := by
            simp only [body, policy.expand.duplicate_variable_loop.body, hcond, hidx,
              bind_ok, atom, htrue, ite_true]
          refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done hstop, ?_⟩
          constructor
          · intro _
            refine ⟨i.val, Nat.le_refl _, hlt, hi, ?_⟩
            rw [atom, same]
          · intro _; rfl
        · have hfalse : name.Text.Insts.CoreCmpPartialEqText.eq existing target = .ok false := by
            rw [eq]; simp [same]
          obtain ⟨n, b, bound, run, spec⟩ := ih next hpos'
          refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
          · simp only [body, policy.expand.duplicate_variable_loop.body, hcond, hidx,
              bind_ok, atom, hfalse, Bool.false_eq_true, ite_false, hadd]
            rfl
          · rw [spec]
            constructor
            · rintro ⟨j, hj1, hj2, hj3⟩
              exact ⟨j, by dsimp [next] at hj1; omega, hj2, hj3⟩
            · rintro ⟨j, hj1, hj2, hj3⟩
              by_cases samej : j = i.val
              · subst j
                obtain ⟨_, heq⟩ := hj3
                rw [atom] at heq
                injection heq with hval
                exact (same hval).elim
              · exact ⟨j, by dsimp [next] at hj1 ⊢; omega, hj2, hj3⟩
  obtain ⟨n, b, bound, run, spec⟩ := runs limit.val (⟨0, by decide⟩ : Std.Usize) (by simp)
  refine ⟨b, ?_, ?_⟩
  · simp only [policy.expand.duplicate_variable, policy.expand.duplicate_variable_loop]
    unfold loop
    have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      show n ≤ UScalarTy.Usize.size - 0
      have := limit.bound
      omega
    exact run.iterate_eq steps
  · simpa [DuplicateVariableBefore] using spec


/-! ## Resource pattern validation -/

def PatternAtomsRoom (pattern : domain.Pattern) : Prop :=
  ∀ atom ∈ pattern.atoms.val, AtomWeight atom ≤ 65536

private abbrev zeroUsize : Std.Usize := ⟨0, by decide⟩

private theorem usize_mod_two_eq (i : Std.Usize) :
    i % (⟨2, by decide⟩ : Std.Usize) =
      Result.ok ⟨i.val % 2, Nat.lt_of_le_of_lt (Nat.mod_le i.val 2) i.bound⟩ :=
  UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩

private theorem usize_eq_zero_iff (a : Std.Usize) :
    a = zeroUsize ↔ a.val = 0 := by
  constructor
  · intro h; rw [h]
  · intro h
    exact UScalar.val_inj (by simpa [zeroUsize] using h)

private theorem usize_bne_zero_eq (a : Std.Usize) :
    (a != zeroUsize) = decide (a.val ≠ 0) := by
  by_cases h : a.val = 0
  · have heq : a = zeroUsize := (usize_eq_zero_iff a).mpr h
    subst a
    simp [zeroUsize]
  · have hne' : a ≠ zeroUsize := fun e => h ((usize_eq_zero_iff a).mp e)
    rw [bne_iff_ne.mpr hne']
    simp [h]

private theorem usize_beq_zero_eq (a : Std.Usize) :
    (a == zeroUsize) = decide (a.val = 0) := by
  by_cases h : a.val = 0
  · have heq : a = zeroUsize := (usize_eq_zero_iff a).mpr h
    subst a
    simp [zeroUsize]
  · have hne : a ≠ zeroUsize := fun e => h ((usize_eq_zero_iff a).mp e)
    have hbeq : (a == zeroUsize) = false := by
      cases hb : (a == zeroUsize) with
      | false => rfl
      | true => exact (hne (beq_iff_eq.mp hb)).elim
    rw [hbeq]; simp [h]

private def StepGood (pattern : domain.Pattern) (i : Nat)
    (hi : i < pattern.atoms.val.length) : Prop :=
  AtomShapeOK pattern i hi ∧ PrefixWeight pattern.atoms.val (i + 1) ≤ 65536

private theorem usize_bne_zero_true_iff (a : Std.Usize) :
    (a != zeroUsize) = true ↔ a.val ≠ 0 := by
  rw [bne_iff_ne]
  exact ⟨fun h hv => h ((usize_eq_zero_iff a).mpr hv),
    fun h he => h ((usize_eq_zero_iff a).mp he)⟩

private theorem valid_resource_step (pattern : domain.Pattern)
    (hroom : PatternAtomsRoom pattern)
    (length : Std.Usize) (_hlen : length.val = pattern.atoms.val.length)
    (size i : Std.Usize) (hi : i.val < pattern.atoms.val.length)
    (hlt : i.val < length.val)
    (hsize : size.val = PrefixWeight pattern.atoms.val i.val)
    (hcur : PrefixWeight pattern.atoms.val i.val ≤ 65536) :
    (StepGood pattern i.val hi ∧
      ∃ (next size2 : Std.Usize), next.val = i.val + 1 ∧
        size2.val = PrefixWeight pattern.atoms.val (i.val + 1) ∧
        policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
          .ok (.cont (size2, next))) ∨
    (¬ StepGood pattern i.val hi ∧
      policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
        .ok (.done false)) := by
  have hcond : i < length := hlt
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
      pattern.atoms i = .ok (pattern.atoms.val[i.val]'hi) := by
    rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
    exact Slice.index_usize_of_lt _ _ hi
  have hroomAtom : AtomWeight (pattern.atoms.val[i.val]'hi) ≤ 65536 :=
    hroom _ (List.getElem_mem hi)
  have roomNext : i.val + 1 < UScalarTy.Usize.size :=
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) length.bound
  let next : Std.Usize := ⟨i.val + 1, roomNext⟩
  have haddNext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
    UScalar.add_of_lt i _ roomNext
  let rem : Std.Usize := ⟨i.val % 2, Nat.lt_of_le_of_lt (Nat.mod_le i.val 2) i.bound⟩
  have hmodv : i % (⟨2, by decide⟩ : Std.Usize) = Result.ok rem := usize_mod_two_eq i
  have hremval : rem.val = i.val % 2 := rfl
  have hsumRoom (a b : Nat) (ha : a ≤ 65537) (hb : b ≤ 65536) :
      a + b < UScalarTy.Usize.size := by
    have hsizeConst : UScalarTy.Usize.size = 18446744073709551616 := rfl
    omega
  have hweightSucc : PrefixWeight pattern.atoms.val next.val =
      PrefixWeight pattern.atoms.val i.val + (if i.val = 0 then 0 else 1) +
        AtomWeight (pattern.atoms.val[i.val]'hi) := by
    dsimp [next]
    exact prefixWeight_succ pattern.atoms.val i.val hi
  cases atom : pattern.atoms.val[i.val]'hi with
  | Literal value =>
    -- reduce the two parity arms first
    have hremEqZero : (rem = zeroUsize) ↔ i.val % 2 = 0 := by
      rw [usize_eq_zero_iff, hremval]
    have hbneIff : (rem != zeroUsize) = true ↔ i.val % 2 ≠ 0 := by
      rw [usize_bne_zero_true_iff, hremval]
    obtain ⟨tokB, tokEq, tokSpec⟩ := valid_pattern_token_exact value
    by_cases odd : i.val % 2 ≠ 0
    · have hpar : (rem != zeroUsize) = true := hbneIff.mpr odd
      have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
          .ok (.done false) := by
        simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
          hmodv, bind_ok, hpar, ite_true]
      refine Or.inr ⟨?_, body⟩
      intro good
      have sh : i.val % 2 = 0 ∧ PatternTokenOK value := by
        simpa [StepGood, AtomShapeOK, atom] using good.1
      exact odd sh.1
    · have even : i.val % 2 = 0 := by omega
      have hparFalse : ¬ (rem != zeroUsize) = true := fun h => odd (hbneIff.mp h)
      by_cases tokenOK : PatternTokenOK value
      · have tokTrue : tokB = true := tokSpec.mpr tokenOK
        have hshape : AtomShapeOK pattern i.val hi := by
          simp only [AtomShapeOK, atom]
          exact ⟨even, tokenOK⟩
        -- size1
        by_cases pos : i.val > 0
        · have hposI : i > zeroUsize := pos
          have room1 : size.val + 1 < UScalarTy.Usize.size := by
            rw [hsize]
            exact hsumRoom (PrefixWeight pattern.atoms.val i.val) 1 (by omega) (by omega)
          let size1 : Std.Usize := ⟨size.val + 1, room1⟩
          have hsize1Eq : size + (⟨1, by decide⟩ : Std.Usize) = Result.ok size1 :=
            UScalar.add_of_lt size _ room1
          have hsize1Val : size1.val = PrefixWeight pattern.atoms.val i.val + 1 := by
            dsimp [size1]; rw [hsize]
          have hbytes : name.Text.as_bytes value = .ok value := AuthzProof.textAsBytes value
          have hi2 : (Slice.len value).val = value.val.length := rfl
          have weightEq : AtomWeight (.Literal value) = value.val.length := rfl
          have hweight : value.val.length ≤ 65536 := by
            have := hroomAtom; rw [atom] at this; exact this
          have room2 : size1.val + (Slice.len value).val < UScalarTy.Usize.size := by
            rw [hi2]
            exact hsumRoom size1.val value.val.length (by omega) hweight
          let size2 : Std.Usize := ⟨size1.val + (Slice.len value).val, room2⟩
          have hsize2Eq : size1 + Slice.len value = Result.ok size2 :=
            UScalar.add_of_lt size1 _ room2
          have hsize2Val : size2.val = PrefixWeight pattern.atoms.val next.val := by
            dsimp [size2, next]
            rw [hsize1Val]
            have hif : (if i.val = 0 then 0 else 1) = 1 := by
              have : i.val ≠ 0 := by omega
              simp [this]
            have hpw : PrefixWeight pattern.atoms.val (i.val + 1) =
                PrefixWeight pattern.atoms.val i.val +
                  (if i.val = 0 then 0 else 1) + value.val.length := by
              have h := hweightSucc
              rw [atom] at h
              simpa [next, AtomWeight] using h
            rw [hpw, hif]
          by_cases big : 65536 < size2.val
          · have hbig : size2 > (⟨65536, by decide⟩ : Std.Usize) := big
            have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
                .ok (.done false) := by
              simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
                hmodv, bind_ok, hparFalse, Bool.false_eq_true, ite_false,
                tokEq, tokTrue, ite_true, hposI, hsize1Eq, hbytes, hsize2Eq,
                hbig, ite_true]
            refine Or.inr ⟨?_, body⟩
            intro good
            have hpw := good.2
            have hle : size2.val ≤ 65536 := by
              rw [hsize2Val]
              exact hpw
            omega
          · have hnbig : ¬ size2 > (⟨65536, by decide⟩ : Std.Usize) := by
              intro h; exact big h
            have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
                .ok (.cont (size2, next)) := by
              simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
                hmodv, bind_ok, hparFalse, Bool.false_eq_true, ite_false,
                tokEq, tokTrue, ite_true, hposI, hsize1Eq, hbytes, hsize2Eq,
                hnbig, ite_false, haddNext]
            refine Or.inl ⟨⟨hshape, ?_⟩, next, size2, rfl, hsize2Val, body⟩
            simpa [hsize2Val] using Nat.le_of_not_gt hnbig
        · have hposI : ¬ i > zeroUsize := pos
          have hsize0 : i.val = 0 := by omega
          have hsizeEq : size.val = 0 := by rw [hsize, hsize0]; rfl
          have hbytes : name.Text.as_bytes value = .ok value := AuthzProof.textAsBytes value
          have hi2 : (Slice.len value).val = value.val.length := rfl
          have weightEq : AtomWeight (.Literal value) = value.val.length := rfl
          have hweight : value.val.length ≤ 65536 := by
            have := hroomAtom; rw [atom] at this; exact this
          have room2 : size.val + (Slice.len value).val < UScalarTy.Usize.size := by
            rw [hi2]
            exact hsumRoom size.val value.val.length (by omega) hweight
          let size2 : Std.Usize := ⟨size.val + (Slice.len value).val, room2⟩
          have hsize2Eq : size + Slice.len value = Result.ok size2 :=
            UScalar.add_of_lt size _ room2
          have hsize2Val : size2.val = PrefixWeight pattern.atoms.val next.val := by
            dsimp [size2, next]
            have hif : (if i.val = 0 then 0 else 1) = 0 := by simp [hsize0]
            have hpw : PrefixWeight pattern.atoms.val (i.val + 1) =
                PrefixWeight pattern.atoms.val i.val +
                  (if i.val = 0 then 0 else 1) + value.val.length := by
              have h := hweightSucc
              rw [atom] at h
              simpa [next, AtomWeight] using h
            rw [hpw, hif, ← hsize]
            simp
          by_cases big : 65536 < size2.val
          · have hbig : size2 > (⟨65536, by decide⟩ : Std.Usize) := big
            have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
                .ok (.done false) := by
              simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
                hmodv, bind_ok, hparFalse, Bool.false_eq_true, ite_false,
                tokEq, tokTrue, ite_true, hposI, ite_false,
                hbytes, hsize2Eq, hbig, ite_true]
            refine Or.inr ⟨?_, body⟩
            intro good
            have hpw := good.2
            have hle : size2.val ≤ 65536 := by
              rw [hsize2Val]
              exact hpw
            omega
          · have hnbig : ¬ size2 > (⟨65536, by decide⟩ : Std.Usize) := by
              intro h; exact big h
            have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
                .ok (.cont (size2, next)) := by
              simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
                hmodv, bind_ok, hparFalse, Bool.false_eq_true, ite_false,
                tokEq, tokTrue, ite_true, hposI, ite_false,
                hbytes, hsize2Eq, hnbig, ite_false, haddNext]
            refine Or.inl ⟨⟨hshape, ?_⟩, next, size2, rfl, hsize2Val, body⟩
            simpa [hsize2Val] using Nat.le_of_not_gt hnbig
      · have tokFalse : tokB = false := by
          cases tokB with
          | true => exact (tokenOK (tokSpec.mp rfl)).elim
          | false => rfl
        have hfalseShape : ¬ AtomShapeOK pattern i.val hi := by
          intro h
          have h' : i.val % 2 = 0 ∧ PatternTokenOK value := by
            simpa [AtomShapeOK, atom] using h
          exact tokenOK h'.2
        have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
            .ok (.done false) := by
          simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
            hmodv, bind_ok, hparFalse, Bool.false_eq_true, ite_false,
            tokEq, tokFalse, Bool.false_eq_true, ite_false, ite_true]
        refine Or.inr ⟨?_, body⟩
        intro good
        exact hfalseShape good.1
  | Id label =>
    have hremEqZero : (rem = zeroUsize) ↔ i.val % 2 = 0 := by
      rw [usize_eq_zero_iff, hremval]
    obtain ⟨tokB, tokEq, tokSpec⟩ := valid_pattern_token_exact label
    obtain ⟨dupB, dupEq, dupSpec⟩ :=
      duplicate_variable_exact { atoms := pattern.atoms } label i (by omega)
    have dupSpec' : dupB = true ↔ DuplicateVariableBefore pattern label i.val := dupSpec
    by_cases even : i.val % 2 = 0
    · have hcondZero : rem = zeroUsize := hremEqZero.mpr even
      have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
          .ok (.done false) := by
        simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
          hmodv, bind_ok, hcondZero, ite_true]
      refine Or.inr ⟨?_, body⟩
      intro good
      have sh : i.val % 2 = 1 ∧ PatternTokenOK label ∧
          ¬ DuplicateVariableBefore pattern label i.val := by
        simpa [StepGood, AtomShapeOK, atom] using good.1
      omega
    · have odd : i.val % 2 = 1 := by omega
      have hcondZeroF : ¬ rem = zeroUsize := fun h => even (hremEqZero.mp h)
      by_cases tokenOK : PatternTokenOK label
      · have tokTrue : tokB = true := tokSpec.mpr tokenOK
        by_cases dup : DuplicateVariableBefore pattern label i.val
        · have dupTrue : dupB = true := dupSpec'.mpr dup
          have hshape : ¬ AtomShapeOK pattern i.val hi := by
            intro h
            have h' : i.val % 2 = 1 ∧ PatternTokenOK label ∧
                ¬ DuplicateVariableBefore pattern label i.val := by
              simpa [AtomShapeOK, atom] using h
            exact h'.2.2 dup
          have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
              .ok (.done false) := by
            simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
              hmodv, bind_ok, hcondZeroF, ite_false, tokEq, tokTrue, ite_true,
              dupEq, dupTrue, ite_true]
          refine Or.inr ⟨fun good => hshape good.1, body⟩
        · have dupFalse : dupB = false := by
            cases dupB with
            | true => exact (dup (dupSpec'.mp rfl)).elim
            | false => rfl
          have hshape : AtomShapeOK pattern i.val hi := by
            simp only [AtomShapeOK, atom]
            exact ⟨odd, tokenOK, dup⟩
          by_cases pos : i.val > 0
          · have hposI : i > zeroUsize := pos
            have room1 : size.val + 1 < UScalarTy.Usize.size := by
              rw [hsize]
              exact hsumRoom (PrefixWeight pattern.atoms.val i.val) 1 (by omega) (by omega)
            let size1 : Std.Usize := ⟨size.val + 1, room1⟩
            have hsize1Eq : size + (⟨1, by decide⟩ : Std.Usize) = Result.ok size1 :=
              UScalar.add_of_lt size _ room1
            have hsize1Val : size1.val = PrefixWeight pattern.atoms.val i.val + 1 := by
              dsimp [size1]; rw [hsize]
            have room2 : size1.val + 1 < UScalarTy.Usize.size := by
              have : UScalarTy.Usize.size = 18446744073709551616 := rfl
              rw [hsize1Val]; omega
            let size2 : Std.Usize := ⟨size1.val + 1, room2⟩
            have hsize2Eq : size1 + (⟨1, by decide⟩ : Std.Usize) = Result.ok size2 :=
              UScalar.add_of_lt size1 _ room2
            have hsize2Val : size2.val = PrefixWeight pattern.atoms.val next.val := by
              dsimp [size2, next]
              rw [hsize1Val]
              have hif : (if i.val = 0 then 0 else 1) = 1 := by
                have : i.val ≠ 0 := by omega
                simp [this]
              have hpw : PrefixWeight pattern.atoms.val (i.val + 1) =
                  PrefixWeight pattern.atoms.val i.val +
                    (if i.val = 0 then 0 else 1) + 1 := by
                have h := hweightSucc
                rw [atom] at h
                simpa [next, AtomWeight] using h
              rw [hpw, hif]
            by_cases big : 65536 < size2.val
            · have hbig : size2 > (⟨65536, by decide⟩ : Std.Usize) := big
              have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
                  .ok (.done false) := by
                simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
                  hmodv, bind_ok, hcondZeroF, ite_false, tokEq, tokTrue, ite_true,
                  dupEq, dupFalse, Bool.false_eq_true, ite_false, hposI, hsize1Eq,
                  hsize2Eq, hbig, ite_true]
              refine Or.inr ⟨?_, body⟩
              intro good
              have hpw := good.2
              have hle : size2.val ≤ 65536 := by
                rw [hsize2Val]
                exact hpw
              omega
            · have hnbig : ¬ size2 > (⟨65536, by decide⟩ : Std.Usize) := by
                intro h; exact big h
              have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
                  .ok (.cont (size2, next)) := by
                simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
                  hmodv, bind_ok, hcondZeroF, ite_false, tokEq, tokTrue, ite_true,
                  dupEq, dupFalse, Bool.false_eq_true, ite_false, hposI, hsize1Eq,
                  hsize2Eq, hnbig, ite_false, haddNext]
              refine Or.inl ⟨⟨hshape, ?_⟩, next, size2, rfl, hsize2Val, body⟩
              simpa [hsize2Val] using Nat.le_of_not_gt hnbig
          · have hposI : ¬ i > zeroUsize := pos
            have hsize0 : i.val = 0 := by omega
            have hsizeEq : size.val = 0 := by rw [hsize, hsize0]; rfl
            have room2 : size.val + 1 < UScalarTy.Usize.size := by
              have : UScalarTy.Usize.size = 18446744073709551616 := rfl
              omega
            let size2 : Std.Usize := ⟨size.val + 1, room2⟩
            have hsize2Eq : size + (⟨1, by decide⟩ : Std.Usize) = Result.ok size2 :=
              UScalar.add_of_lt size _ room2
            have hsize2Val : size2.val = PrefixWeight pattern.atoms.val next.val := by
              dsimp [size2, next]
              have hif : (if i.val = 0 then 0 else 1) = 0 := by simp [hsize0]
              have hpw : PrefixWeight pattern.atoms.val (i.val + 1) =
                  PrefixWeight pattern.atoms.val i.val +
                    (if i.val = 0 then 0 else 1) + 1 := by
                have h := hweightSucc
                rw [atom] at h
                simpa [next, AtomWeight] using h
              rw [hpw, hif]
              have hpzero : PrefixWeight pattern.atoms.val i.val = 0 := by
                rw [← hsize, hsizeEq]
              rw [hpzero, hsizeEq]
            by_cases big : 65536 < size2.val
            · have hbig : size2 > (⟨65536, by decide⟩ : Std.Usize) := big
              have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
                  .ok (.done false) := by
                simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
                  hmodv, bind_ok, hcondZeroF, ite_false, tokEq, tokTrue, ite_true,
                  dupEq, dupFalse, Bool.false_eq_true, ite_false, hposI, ite_false,
                  hsize2Eq, hbig, ite_true]
              refine Or.inr ⟨?_, body⟩
              intro good
              have hpw := good.2
              have hle : size2.val ≤ 65536 := by
                rw [hsize2Val]
                exact hpw
              omega
            · have hnbig : ¬ size2 > (⟨65536, by decide⟩ : Std.Usize) := by
                intro h; exact big h
              have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
                  .ok (.cont (size2, next)) := by
                simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
                  hmodv, bind_ok, hcondZeroF, ite_false, tokEq, tokTrue, ite_true,
                  dupEq, dupFalse, Bool.false_eq_true, ite_false, hposI, ite_false,
                  hsize2Eq, hnbig, ite_false, haddNext]
              refine Or.inl ⟨⟨hshape, ?_⟩, next, size2, rfl, hsize2Val, body⟩
              simpa [hsize2Val] using Nat.le_of_not_gt hnbig
      · have tokFalse : tokB = false := by
          cases tokB with
          | true => exact (tokenOK (tokSpec.mp rfl)).elim
          | false => rfl
        have hshape : ¬ AtomShapeOK pattern i.val hi := by
          intro h
          have h' : i.val % 2 = 1 ∧ PatternTokenOK label ∧
              ¬ DuplicateVariableBefore pattern label i.val := by
            simpa [AtomShapeOK, atom] using h
          exact tokenOK h'.2.1
        have body : policy.expand.valid_resource_pattern_loop.body pattern.atoms length size i =
            .ok (.done false) := by
          simp only [policy.expand.valid_resource_pattern_loop.body, hcond, hidx, atom,
            hmodv, bind_ok, hcondZeroF, ite_false, tokEq, tokFalse,
            Bool.false_eq_true, ite_false, ite_true]
        refine Or.inr ⟨fun good => hshape good.1, body⟩


private theorem valid_resource_loop_runs (pattern : domain.Pattern)
    (hroom : PatternAtomsRoom pattern)
    (length : Std.Usize) (hlen : length.val = pattern.atoms.val.length) :
    ∀ (remaining : Nat) (size i : Std.Usize),
      i.val + remaining = length.val →
      size.val = PrefixWeight pattern.atoms.val i.val →
      PrefixWeight pattern.atoms.val i.val ≤ 65536 →
      ∃ n b, n ≤ remaining + 1 ∧
        Runs (fun st : Std.Usize × Std.Usize =>
          policy.expand.valid_resource_pattern_loop.body pattern.atoms length st.1 st.2)
          (size, i) n (.ok b) ∧
        (b = true ↔
          (∀ j (_ : i.val ≤ j) (_ : j < length.val)
              (hj : j < pattern.atoms.val.length),
              AtomShapeOK pattern j hj) ∧
          (∀ k, i.val < k → k ≤ length.val →
            PrefixWeight pattern.atoms.val k ≤ 65536)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro size i hpos hsize hcur
    have hle : length.val ≤ i.val := by omega
    have hstop : ¬ i < length := by show ¬ i.val < length.val; omega
    refine ⟨1, true, Nat.le_refl _, .done ?_, ?_⟩
    · simp [policy.expand.valid_resource_pattern_loop.body, hstop]
    · constructor
      · intro _
        constructor
        · intro j hji hjl; omega
        · intro k hik hkl; omega
      · intro _; rfl
  | succ rest ih =>
    intro size i hpos hsize hcur
    have hlt : i.val < length.val := by omega
    have hi : i.val < pattern.atoms.val.length := by omega
    rcases valid_resource_step pattern hroom length hlen size i hi hlt hsize hcur with
      ⟨good, next, size2, hnext, hsize2, hbody⟩ | ⟨notGood, hbody⟩
    · have hshapeI := good.1
      have hboundI := good.2
      have hpos' : next.val + rest = length.val := by omega
      have hcur2 : PrefixWeight pattern.atoms.val next.val ≤ 65536 := by
        rw [hnext]; exact hboundI
      have hsize2next : size2.val = PrefixWeight pattern.atoms.val next.val := by
        rw [hnext]; exact hsize2
      obtain ⟨n, b, bound, run, spec⟩ := ih size2 next hpos' hsize2next hcur2
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont hbody run, ?_⟩
      rw [spec]
      constructor
      · intro h
        constructor
        · intro j hji hjl hjlen
          by_cases same : j = i.val
          · subst j; exact hshapeI
          · exact h.1 j (by omega) hjl hjlen
        · intro k hik hkl
          by_cases same : k = i.val + 1
          · subst k; exact hboundI
          · exact h.2 k (by omega) hkl
      · intro h
        constructor
        · intro j hji hjl hjlen
          exact h.1 j (by omega) hjl hjlen
        · intro k hik hkl
          exact h.2 k (by omega) hkl
    · refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done hbody, ?_⟩
      constructor
      · intro h; cases h
      · intro hspec
        have hshape := hspec.1 i.val (Nat.le_refl _) hlt hi
        have hbound := hspec.2 (i.val + 1) (by omega) (by omega)
        exact (notGood ⟨hshape, hbound⟩).elim

theorem valid_resource_pattern_exact (pattern : domain.Pattern)
    (hroom : PatternAtomsRoom pattern) :
    ∃ b, policy.expand.valid_resource_pattern pattern = .ok b ∧
      (b = true ↔ ValidResourcePattern pattern) := by
  let length := pattern.atoms.len
  have hlen : length.val = pattern.atoms.val.length := rfl
  by_cases empty : pattern.atoms.val.length = 0
  · have hzero : length = zeroUsize := UScalar.val_inj (by simpa [length, zeroUsize] using empty)
    refine ⟨false, ?_, ?_⟩
    · simp [policy.expand.valid_resource_pattern, length, hzero]
    · simp [ValidResourcePattern, empty]
  · have nonzero : length ≠ zeroUsize := fun h =>
      empty (by have := congrArg UScalar.val h; simpa [length, zeroUsize] using this)
    by_cases tooLong : pattern.atoms.val.length > 256
    · have htoo : (⟨256, by decide⟩ : Std.Usize) < length := by
        show (256 : Nat) < pattern.atoms.val.length
        exact tooLong
      refine ⟨false, ?_, ?_⟩
      · simp [policy.expand.valid_resource_pattern, length, nonzero, htoo]
      · have hnotLe : ¬ pattern.atoms.val.length ≤ 256 := by omega
        simp [ValidResourcePattern, hnotLe]
    · have le256 : pattern.atoms.val.length ≤ 256 := Nat.le_of_not_gt tooLong
      have hnotLong : ¬ ((⟨256, by decide⟩ : Std.Usize) < length) := by
        intro h
        exact tooLong (show (256 : Nat) < pattern.atoms.val.length from h)
      obtain ⟨n, b, bound, run, spec⟩ :=
        valid_resource_loop_runs pattern hroom length hlen length.val
          (⟨0, by decide⟩ : Std.Usize) (⟨0, by decide⟩ : Std.Usize)
          (by simp [length]) (by simp [PrefixWeight]) (by simp [PrefixWeight])
      have loopEq : policy.expand.valid_resource_pattern_loop pattern.atoms length
          (⟨0, by decide⟩ : Std.Usize) (⟨0, by decide⟩ : Std.Usize) = .ok b := by
        unfold policy.expand.valid_resource_pattern_loop loop
        have steps : n ≤ LoopBound.steps
            (((⟨0, by decide⟩ : Std.Usize), (⟨0, by decide⟩ : Std.Usize))) := by
          show n ≤ UScalarTy.Usize.size - 0
          have := length.bound
          omega
        exact run.iterate_eq steps
      have full : policy.expand.valid_resource_pattern pattern = .ok b := by
        simp only [policy.expand.valid_resource_pattern, length, nonzero, ite_false,
          hnotLong]
        simpa [length] using loopEq
      refine ⟨b, full, ?_⟩
      rw [spec]
      constructor
      · intro h
        refine ⟨by omega, le256, ?_, ?_⟩
        · intro j hj hjlen
          exact h.1 j (Nat.zero_le j) (by omega) hjlen
        · intro j hj1 hj2
          exact h.2 j (by show (0 : Nat) < j; omega) (by rw [hlen]; exact hj2)
      · intro h
        rcases h with ⟨_, _, hshape, hsize⟩
        constructor
        · intro j _ hjl hjlen
          exact hshape j (by rw [← hlen]; exact hjl) hjlen
        · intro k hk1 hk2
          exact hsize k (by show (0 : Nat) < k; omega) (by rw [← hlen]; exact hk2)


/-! ## First-match key lookup and pattern coverage -/

private theorem lookup_key_exact (catalog : descriptor.Catalog) (target : name.Text) :
    ∃ o, policy.expand.Catalog.lookup_key catalog target = .ok o ∧
      Scan.Lookup (fun k : descriptor.Key => k.permission.key = target) catalog.keys.val o := by
  have spec := Scan.lookup (policy.expand.Catalog.lookup_key_loop.body target)
    (fun k : descriptor.Key => k.permission.key = target) rfl (by
      intro key xs same
      have heq := Lookup.equal key.permission.key target
      have htrue : name.Text.Insts.CoreCmpPartialEqText.eq key.permission.key target =
          .ok true := by rw [heq]; simp [same]
      simp [policy.expand.Catalog.lookup_key_loop.body, IteratorSliceIter.next_cons,
        htrue]) (by
      intro key xs different
      have heq := Lookup.equal key.permission.key target
      have hfalse : name.Text.Insts.CoreCmpPartialEqText.eq key.permission.key target =
          .ok false := by
        rw [heq]
        have hdec : decide (key.permission.key = target) = false :=
          decide_eq_false_iff_not.mpr different
        simp [hdec]
      simp [policy.expand.Catalog.lookup_key_loop.body, IteratorSliceIter.next_cons,
        hfalse]) catalog.keys.val
  obtain ⟨o, run, lookupSpec⟩ := spec
  refine ⟨o, ?_, lookupSpec⟩
  have keys : descriptor.Catalog.impl.keys catalog = .ok catalog.keys := rfl
  have loopEq : policy.expand.Catalog.lookup_key_loop
      (⟨catalog.keys.val⟩ : core.slice.iter.Iter descriptor.Key) target =
      .ok o := by
    simpa [policy.expand.Catalog.lookup_key_loop] using run
  simpa [policy.expand.Catalog.lookup_key, keys, bind_ok, into_iter_eq_ok] using loopEq

private theorem covered_by_pattern_exact (pattern : domain.Pattern) (scope : name.Name) :
    ∃ b, policy.expand.covered_by_pattern pattern scope = .ok b ∧
      (b = true ↔ Hierarchy.Reaches pattern scope) := by
  let limit : Std.Usize := Slice.len scope.segments
  have hlim : limit.val = scope.segments.val.length := rfl
  by_cases over : pattern.atoms.val.length < scope.segments.val.length
  · have hgt : limit > alloc.vec.Vec.len pattern.atoms := by
      show pattern.atoms.val.length < scope.segments.val.length
      exact over
    have nreach : ¬ Hierarchy.Reaches pattern scope := by
      intro h; exact Nat.not_le_of_gt over h.1
    refine ⟨false, ?_, by simp [nreach]⟩
    simp [policy.expand.covered_by_pattern, limit, nameSegments, bind_ok, hgt]
  · have hle : scope.segments.val.length ≤ pattern.atoms.val.length := Nat.le_of_not_gt over
    have hnot : ¬ limit > alloc.vec.Vec.len pattern.atoms := by
      show ¬ (pattern.atoms.val.length < scope.segments.val.length)
      exact over
    let body : Std.Usize → Result (ControlFlow Std.Usize Bool) :=
      policy.expand.covered_by_pattern_loop.body pattern.atoms scope
    let P : Nat → Prop := fun j =>
      ∀ (hp : j < pattern.atoms.val.length) (hs : j < scope.segments.val.length),
        AtomAgrees (pattern.atoms.val[j]'hp) (scope.segments.val[j]'hs)
    have stop : ∀ i, limit.val ≤ i.val → body i = .ok (.done true) := by
      intro i hi
      have hstop : ¬ i < limit := by show ¬ i.val < limit.val; omega
      have hstop' : ¬ i < Slice.len scope.segments := hstop
      dsimp only [body]
      simp only [policy.expand.covered_by_pattern_loop.body, nameSegments, bind_ok,
        hstop']
      rfl
    have go : ∀ i (hi : i.val < limit.val), P i.val →
        body i = .ok (.cont (⟨i.val + 1,
          Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) limit.bound⟩ : Std.Usize)) := by
      intro i hi ags
      have hcond' : i < Slice.len scope.segments := hi
      have hival : i.val < scope.segments.val.length := hi
      have hip : i.val < pattern.atoms.val.length :=
        Nat.lt_of_lt_of_le (by rw [← hlim]; exact hi) hle
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
          pattern.atoms i = .ok (pattern.atoms.val[i.val]'hip) := by
        rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
        exact Slice.index_usize_of_lt _ _ hip
      have hseg : Slice.index_usize scope.segments i =
          .ok (scope.segments.val[i.val]'hival) :=
        Slice.index_usize_of_lt _ _ hival
      have room : i.val + 1 < UScalarTy.Usize.size :=
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) limit.bound
      have hadd : i + (⟨1, by decide⟩ : Std.Usize) =
          Result.ok ⟨i.val + 1, room⟩ := UScalar.add_of_lt i _ room
      cases atom : pattern.atoms.val[i.val]'hip with
      | Id label =>
        dsimp only [body]
        simp only [policy.expand.covered_by_pattern_loop.body, nameSegments,
          bind_ok, hcond', hidx, atom, hadd, ite_true]
      | Literal value =>
        have ag : value = scope.segments.val[i.val]'hival := by
          have h := ags hip hival
          rw [atom] at h
          exact h
        have hne : core.cmp.PartialEq.ne.trait_default
            name.Text.Insts.CoreCmpPartialEqText value (scope.segments.val[i.val]'hival) =
            .ok false :=
          bool_false_of_spec (text_ne_exact value _) (fun h => h ag)
        dsimp only [body]
        simp only [policy.expand.covered_by_pattern_loop.body, nameSegments,
          bind_ok, hcond', hidx, atom, hseg, hne, Bool.false_eq_true, ite_false,
          hadd, ite_true]
    have fail : ∀ i (_hi : i.val < limit.val), ¬ P i.val →
        body i = .ok (.done false) := by
      intro i hi notp
      have hcond' : i < Slice.len scope.segments := hi
      have hival : i.val < scope.segments.val.length := hi
      have hip : i.val < pattern.atoms.val.length :=
        Nat.lt_of_lt_of_le (by rw [← hlim]; exact hi) hle
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
          pattern.atoms i = .ok (pattern.atoms.val[i.val]'hip) := by
        rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
        exact Slice.index_usize_of_lt _ _ hip
      have hseg : Slice.index_usize scope.segments i =
          .ok (scope.segments.val[i.val]'hival) :=
        Slice.index_usize_of_lt _ _ hival
      cases atom : pattern.atoms.val[i.val]'hip with
      | Id label =>
        exact (notp (fun hp hs => by
          show AtomAgrees (pattern.atoms.val[i.val]'hip) (scope.segments.val[i.val]'hs)
          rw [atom]
          trivial)).elim
      | Literal value =>
        have hneVal : value ≠ scope.segments.val[i.val]'hival := by
          intro same
          apply notp
          intro hp hs
          show AtomAgrees (pattern.atoms.val[i.val]'hip) (scope.segments.val[i.val]'hs)
          rw [atom]
          exact same
        have hne : core.cmp.PartialEq.ne.trait_default
            name.Text.Insts.CoreCmpPartialEqText value (scope.segments.val[i.val]'hival) =
            .ok true :=
          bool_true_of_spec (text_ne_exact value _) hneVal
        dsimp only [body]
        simp only [policy.expand.covered_by_pattern_loop.body, nameSegments,
          bind_ok, hcond', hidx, atom, hseg, hne, ite_true]
    obtain ⟨b, loopEq, loopSpec⟩ := scanToLimit_exact limit body P stop go fail
    refine ⟨b, ?_, ?_⟩
    · have outer : policy.expand.covered_by_pattern pattern scope =
          policy.expand.covered_by_pattern_loop pattern.atoms scope
            (⟨0, by decide⟩ : Std.Usize) := by
        simp only [policy.expand.covered_by_pattern, limit, nameSegments, bind_ok,
          hnot, ite_false]
      rw [outer]
      have heq : policy.expand.covered_by_pattern_loop pattern.atoms scope
          (⟨0, by decide⟩ : Std.Usize) = loop body (⟨0, by decide⟩ : Std.Usize) := rfl
      rw [heq]
      exact loopEq
    · rw [loopSpec, reaches_iff_atomPrefix]
      constructor
      · intro h
        refine ⟨hle, ?_⟩
        intro j hj hp hs
        exact h j hj hp hs
      · rintro ⟨_, ag⟩ j hj
        exact ag j hj


/-! ## Pattern overlap and pattern lists -/

def AtomOverlaps (left right : domain.Atom) : Prop :=
  match left, right with
  | .Literal a, .Literal b => a = b
  | _, _ => True

def PatternsOverlap (left right : domain.Pattern) : Prop :=
  ∀ i (hl : i < left.atoms.val.length) (hr : i < right.atoms.val.length),
    AtomOverlaps (left.atoms.val[i]'hl) (right.atoms.val[i]'hr)

private theorem atom_overlaps_exact (left right : domain.Atom) :
    ∃ b, policy.expand.atom_overlaps left right = .ok b ∧
      (b = true ↔ AtomOverlaps left right) := by
  cases left with
  | Literal a =>
    cases right with
    | Literal b =>
      rw [policy.expand.atom_overlaps]
      have h := Lookup.equal a b
      refine ⟨decide (a = b), ?_, ?_⟩
      · simpa [policy.expand.atom_overlaps] using h
      · simp [AtomOverlaps]
    | Id b => exact ⟨true, by rfl, by simp [AtomOverlaps]⟩
  | Id a =>
    cases right with
    | Literal b => exact ⟨true, by rfl, by simp [AtomOverlaps]⟩
    | Id b => exact ⟨true, by rfl, by simp [AtomOverlaps]⟩

private theorem patterns_overlap_exact (left right : domain.Pattern) :
    ∃ b, policy.expand.patterns_overlap left right = .ok b ∧
      (b = true ↔ PatternsOverlap left right) := by
  let minLen := Nat.min left.atoms.val.length right.atoms.val.length
  let limit : Std.Usize := ⟨minLen,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) left.atoms.bound⟩
  let body : Std.Usize → Result (ControlFlow Std.Usize Bool) :=
    policy.expand.patterns_overlap_loop.body left right
  let P : Nat → Prop := fun i =>
    ∀ (hl : i < left.atoms.val.length) (hr : i < right.atoms.val.length),
      AtomOverlaps (left.atoms.val[i]'hl) (right.atoms.val[i]'hr)
  have stop : ∀ i, limit.val ≤ i.val → body i = .ok (.done true) := by
    intro i hi
    have hnotMin : ¬ i.val < minLen := by
      have hlimV : limit.val = minLen := rfl
      omega
    by_cases hl : i < left.atoms.len
    · have hleftVal : i.val < left.atoms.val.length := hl
      have hnotRight : ¬ i < right.atoms.len := by
        intro hr
        have hrv : i.val < right.atoms.val.length := hr
        have : i.val < minLen := Nat.lt_min.mpr ⟨hleftVal, hrv⟩
        omega
      have hnotRight' : ¬ i.val < right.atoms.val.length := hnotRight
      have hcondL : i < alloc.vec.Vec.len left.atoms := hl
      have hcondR : ¬ i < alloc.vec.Vec.len right.atoms := hnotRight
      dsimp only [body]
      simp only [policy.expand.patterns_overlap_loop.body, hcondL, ite_true,
        hcondR, ite_false]
    · have hcondL : ¬ i < alloc.vec.Vec.len left.atoms := hl
      dsimp only [body]
      simp only [policy.expand.patterns_overlap_loop.body, hcondL, ite_false]
  have go : ∀ i (hi : i.val < limit.val), P i.val →
      body i = .ok (.cont (⟨i.val + 1,
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) limit.bound⟩ : Std.Usize)) := by
    intro i hi prop
    have hltMin : i.val < minLen := hi
    have hlVal : i.val < left.atoms.val.length := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hrVal : i.val < right.atoms.val.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
    have hcondL : i < alloc.vec.Vec.len left.atoms := hlVal
    have hcondR : i < alloc.vec.Vec.len right.atoms := hrVal
    have hidxL : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        left.atoms i = .ok (left.atoms.val[i.val]'hlVal) := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt _ _ hlVal
    have hidxR : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        right.atoms i = .ok (right.atoms.val[i.val]'hrVal) := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt _ _ hrVal
    obtain ⟨b, hb, hspec⟩ := atom_overlaps_exact
      (left.atoms.val[i.val]'hlVal) (right.atoms.val[i.val]'hrVal)
    have htrue : b = true := hspec.mpr (prop hlVal hrVal)
    have room : i.val + 1 < UScalarTy.Usize.size :=
      Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) limit.bound
    have hadd : i + (⟨1, by decide⟩ : Std.Usize) =
        Result.ok ⟨i.val + 1, room⟩ := UScalar.add_of_lt i _ room
    dsimp only [body]
    simp only [policy.expand.patterns_overlap_loop.body, hcondL, ite_true,
      hcondR, hidxL, hidxR, bind_ok, hb, htrue, ite_true, hadd]
  have fail : ∀ i (_hi : i.val < limit.val), ¬ P i.val →
      body i = .ok (.done false) := by
    intro i hi notp
    have hltMin : i.val < minLen := hi
    have hlVal : i.val < left.atoms.val.length := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hrVal : i.val < right.atoms.val.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
    have hcondL : i < alloc.vec.Vec.len left.atoms := hlVal
    have hcondR : i < alloc.vec.Vec.len right.atoms := hrVal
    have hidxL : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        left.atoms i = .ok (left.atoms.val[i.val]'hlVal) := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt _ _ hlVal
    have hidxR : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        right.atoms i = .ok (right.atoms.val[i.val]'hrVal) := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt _ _ hrVal
    obtain ⟨b, hb, hspec⟩ := atom_overlaps_exact
      (left.atoms.val[i.val]'hlVal) (right.atoms.val[i.val]'hrVal)
    have hnotAtom : ¬ AtomOverlaps (left.atoms.val[i.val]'hlVal)
        (right.atoms.val[i.val]'hrVal) := by
      intro h
      apply notp
      intro hl hr
      exact h
    have hfalse : b = false := bool_false_eq hspec hnotAtom
    dsimp only [body]
    simp only [policy.expand.patterns_overlap_loop.body, hcondL, ite_true,
      hcondR, hidxL, hidxR, bind_ok, hb, hfalse, Bool.false_eq_true,
      ite_false]
  obtain ⟨b, loopEq, loopSpec⟩ := scanToLimit_exact limit body P stop go fail
  refine ⟨b, ?_, ?_⟩
  · have heq : policy.expand.patterns_overlap left right =
        loop body (⟨0, by decide⟩ : Std.Usize) := rfl
    rw [heq]
    exact loopEq
  · rw [loopSpec]
    constructor
    · intro h i hl hr
      exact h i (Nat.lt_min.mpr ⟨hl, hr⟩) hl hr
    · intro h i hi
      intro hl hr
      exact h i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))
        (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))

def KeyPatternsOverlapLevel (patterns : Slice domain.Pattern) (level : domain.Pattern) : Prop :=
  ∃ pattern ∈ patterns.val,
    level.atoms.val.length ≤ pattern.atoms.val.length ∧
      PatternsOverlap level pattern

private theorem key_patterns_overlap_level_exact
    (patterns : Slice domain.Pattern) (level : domain.Pattern) :
    ∃ b, policy.expand.key_patterns_overlap_level patterns level = .ok b ∧
      (b = true ↔ KeyPatternsOverlapLevel patterns level) := by
  have spec := Scan.any (policy.expand.key_patterns_overlap_level_loop.body level)
    (fun pattern : domain.Pattern =>
      level.atoms.val.length ≤ pattern.atoms.val.length ∧
        PatternsOverlap level pattern) rfl (by
      intro pattern rest
      by_cases lenOK : level.atoms.val.length ≤ pattern.atoms.val.length
      · have hcond : level.atoms.len ≤ pattern.atoms.len := lenOK
        obtain ⟨b, hb, hspec⟩ := patterns_overlap_exact level pattern
        by_cases overlap : PatternsOverlap level pattern
        · have htrue : b = true := hspec.mpr overlap
          left
          refine ⟨⟨lenOK, overlap⟩, ?_⟩
          simp [policy.expand.key_patterns_overlap_level_loop.body,
            IteratorSliceIter.next_cons, hcond, hb, htrue]
        · have hfalse : b = false := bool_false_eq hspec (fun h => overlap h)
          right
          refine ⟨fun h => overlap h.2, ?_⟩
          simp [policy.expand.key_patterns_overlap_level_loop.body,
            IteratorSliceIter.next_cons, hcond, hb, hfalse]
      · right
        refine ⟨fun h => lenOK h.1, ?_⟩
        have hcond : ¬ level.atoms.len ≤ pattern.atoms.len := lenOK
        simp [policy.expand.key_patterns_overlap_level_loop.body,
          IteratorSliceIter.next_cons, hcond]) patterns.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, ?_⟩
  · simpa [policy.expand.key_patterns_overlap_level,
      policy.expand.key_patterns_overlap_level_loop, iter_eq_ok, bind_ok] using run
  · simpa [KeyPatternsOverlapLevel] using found

private theorem key_reaches_name_exact (key : descriptor.Key) (scope : name.Name) :
    ∃ b, policy.expand.key_reaches_name key scope = .ok b ∧
      (b = true ↔ Hierarchy.ReachKey key scope) := by
  have spec := Scan.any (policy.expand.key_reaches_name_loop.body scope)
    (fun pattern : domain.Pattern => Hierarchy.Reaches pattern scope) rfl (by
      intro pattern rest
      obtain ⟨b, hb, hspec⟩ := covered_by_pattern_exact pattern scope
      by_cases good : Hierarchy.Reaches pattern scope
      · have htrue : b = true := hspec.mpr good
        left
        refine ⟨good, ?_⟩
        simp [policy.expand.key_reaches_name_loop.body, IteratorSliceIter.next_cons,
          hb, htrue]
      · have hfalse : b = false := bool_false_eq hspec (fun h => good h)
        right
        refine ⟨good, ?_⟩
        simp [policy.expand.key_reaches_name_loop.body, IteratorSliceIter.next_cons,
          hb, hfalse]) key.patterns.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, ?_⟩
  · simpa [policy.expand.key_reaches_name, policy.expand.key_reaches_name_loop,
      alloc.vec.Vec.deref_eq, iter_eq_ok, bind_ok] using run
  · simpa [Hierarchy.ReachKey] using found

private theorem any_pattern_covers_exact (patterns : Slice domain.Pattern) (scope : name.Name) :
    ∃ b, policy.expand.any_pattern_covers patterns scope = .ok b ∧
      (b = true ↔ ∃ pattern ∈ patterns.val, Hierarchy.Reaches pattern scope) := by
  have spec := Scan.any (policy.expand.any_pattern_covers_loop.body scope)
    (fun pattern : domain.Pattern => Hierarchy.Reaches pattern scope) rfl (by
      intro pattern rest
      obtain ⟨b, hb, hspec⟩ := covered_by_pattern_exact pattern scope
      by_cases good : Hierarchy.Reaches pattern scope
      · have htrue : b = true := hspec.mpr good
        left
        refine ⟨good, ?_⟩
        simp [policy.expand.any_pattern_covers_loop.body, IteratorSliceIter.next_cons,
          hb, htrue]
      · have hfalse : b = false := bool_false_eq hspec (fun h => good h)
        right
        refine ⟨good, ?_⟩
        simp [policy.expand.any_pattern_covers_loop.body, IteratorSliceIter.next_cons,
          hb, hfalse]) patterns.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, ?_⟩
  · simpa [policy.expand.any_pattern_covers, policy.expand.any_pattern_covers_loop,
      iter_eq_ok, bind_ok] using run
  · simpa using found

private theorem pattern_matches_name_exact (pattern : domain.Pattern) (scope : name.Name) :
    ∃ b, policy.expand.pattern_matches_name pattern scope = .ok b ∧
      (b = true ↔ Hierarchy.Binds pattern scope) := by
  obtain ⟨c, hcov, hspec⟩ := covered_by_pattern_exact pattern scope
  by_cases lengths : pattern.atoms.val.length = scope.segments.val.length
  · have hlenEq : alloc.vec.Vec.len pattern.atoms = Slice.len scope.segments :=
      UScalar.val_inj lengths
    have full : policy.expand.pattern_matches_name pattern scope =
        policy.expand.covered_by_pattern pattern scope := by
      simp only [policy.expand.pattern_matches_name, nameSegments, bind_ok]
      rw [ite_eq_left hlenEq]
    refine ⟨c, ?_, ?_⟩
    · rw [full]; exact hcov
    · rw [hspec]
      unfold Hierarchy.Binds
      constructor
      · intro h; exact ⟨h, lengths.symm⟩
      · intro h; exact h.1
  · have hlenNe : ¬ (alloc.vec.Vec.len pattern.atoms = Slice.len scope.segments) :=
      fun h => lengths (congrArg UScalar.val h)
    have full : policy.expand.pattern_matches_name pattern scope = .ok false := by
      simp only [policy.expand.pattern_matches_name, nameSegments, bind_ok]
      rw [ite_eq_right hlenNe]
    refine ⟨false, full, ?_⟩
    · have nb : ¬ Hierarchy.Binds pattern scope := by
        intro hb; exact lengths hb.2.symm
      simp [nb]

private theorem patterns_match_name_exact (patterns : Slice domain.Pattern)
    (scope : name.Name) :
    ∃ b, policy.expand.patterns_match_name patterns scope = .ok b ∧
      (b = true ↔ ∃ pattern ∈ patterns.val, Hierarchy.Binds pattern scope) := by
  have spec := Scan.any (policy.expand.patterns_match_name_loop.body scope)
    (fun pattern : domain.Pattern => Hierarchy.Binds pattern scope) rfl (by
      intro pattern rest
      obtain ⟨b, hb, hspec⟩ := pattern_matches_name_exact pattern scope
      by_cases good : Hierarchy.Binds pattern scope
      · have htrue : b = true := hspec.mpr good
        left
        refine ⟨good, ?_⟩
        simp [policy.expand.patterns_match_name_loop.body, IteratorSliceIter.next_cons,
          hb, htrue]
      · have hfalse : b = false := bool_false_eq hspec (fun h => good h)
        right
        refine ⟨good, ?_⟩
        simp [policy.expand.patterns_match_name_loop.body, IteratorSliceIter.next_cons,
          hb, hfalse]) patterns.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, ?_⟩
  · simpa [policy.expand.patterns_match_name, policy.expand.patterns_match_name_loop,
      into_iter_eq_ok, bind_ok] using run
  · simpa using found

private theorem resource_patterns_match_exact (resource : descriptor.Resource)
    (scope : name.Name) :
    ∃ b, policy.expand.resource_patterns_match resource scope = .ok b ∧
      (b = true ↔ ∃ pattern ∈ resource.patterns.val, Hierarchy.Binds pattern scope) := by
  obtain ⟨b, hb, hspec⟩ := patterns_match_name_exact resource.patterns scope
  exact ⟨b, by simpa [policy.expand.resource_patterns_match, alloc.vec.Vec.deref_eq] using hb, hspec⟩


/-! ## Below and as-written pattern coverage -/

private theorem below_style_loop_exact (pattern : domain.Pattern) (scope : name.Name)
    (hle : pattern.atoms.val.length ≤ scope.segments.val.length) :
    ∃ b, policy.expand.below_pattern_loop pattern.atoms scope
        (⟨0, by decide⟩ : Std.Usize) = .ok b ∧
      (b = true ↔ AtomPrefixAgree pattern scope pattern.atoms.val.length) := by
  let limit := alloc.vec.Vec.len pattern.atoms
  have hlim : limit.val = pattern.atoms.val.length := rfl
  let body : Std.Usize → Result (ControlFlow Std.Usize Bool) :=
    policy.expand.below_pattern_loop.body pattern.atoms scope
  let P : Nat → Prop := fun j =>
    ∀ (hp : j < pattern.atoms.val.length) (hs : j < scope.segments.val.length),
      AtomAgrees (pattern.atoms.val[j]'hp) (scope.segments.val[j]'hs)
  have stop : ∀ i, limit.val ≤ i.val → body i = .ok (.done true) := by
    intro i hi
    have hstop : ¬ i < alloc.vec.Vec.len pattern.atoms := by
      show ¬ i.val < limit.val; omega
    dsimp only [body]
    simp only [policy.expand.below_pattern_loop.body, hstop, ite_false]
  have go : ∀ i (hi : i.val < limit.val), P i.val →
      body i = .ok (.cont (⟨i.val + 1,
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) limit.bound⟩ : Std.Usize)) := by
    intro i hi prop
    have hipat : i.val < pattern.atoms.val.length := hi
    have hiscope : i.val < scope.segments.val.length :=
      Nat.lt_of_lt_of_le hipat hle
    have hcond : i < alloc.vec.Vec.len pattern.atoms := hi
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        pattern.atoms i = .ok (pattern.atoms.val[i.val]'hipat) := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt _ _ hipat
    have hseg : Slice.index_usize scope.segments i =
        .ok (scope.segments.val[i.val]'hiscope) :=
      Slice.index_usize_of_lt _ _ hiscope
    have room : i.val + 1 < UScalarTy.Usize.size :=
      Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) limit.bound
    have hadd : i + (⟨1, by decide⟩ : Std.Usize) =
        Result.ok ⟨i.val + 1, room⟩ := UScalar.add_of_lt i _ room
    cases atom : pattern.atoms.val[i.val]'hipat with
    | Id label =>
      dsimp only [body]
      simp only [policy.expand.below_pattern_loop.body, hcond, ite_true, hidx, bind_ok,
        atom, nameSegments, hadd]
    | Literal value =>
      have ag : value = scope.segments.val[i.val]'hiscope := by
        have h := prop hipat hiscope
        rw [atom] at h
        exact h
      have hne : core.cmp.PartialEq.ne.trait_default
          name.Text.Insts.CoreCmpPartialEqText value (scope.segments.val[i.val]'hiscope) =
          .ok false :=
        bool_false_of_spec (text_ne_exact value _) (fun h => h ag)
      dsimp only [body]
      simp only [policy.expand.below_pattern_loop.body, hcond, ite_true, hidx, bind_ok,
        atom, nameSegments, hseg, hne, Bool.false_eq_true, ite_false, hadd]
  have fail : ∀ i (_hi : i.val < limit.val), ¬ P i.val →
      body i = .ok (.done false) := by
    intro i hi notp
    have hipat : i.val < pattern.atoms.val.length := hi
    have hiscope : i.val < scope.segments.val.length :=
      Nat.lt_of_lt_of_le hipat hle
    have hcond : i < alloc.vec.Vec.len pattern.atoms := hi
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        pattern.atoms i = .ok (pattern.atoms.val[i.val]'hipat) := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt _ _ hipat
    have hseg : Slice.index_usize scope.segments i =
        .ok (scope.segments.val[i.val]'hiscope) :=
      Slice.index_usize_of_lt _ _ hiscope
    cases atom : pattern.atoms.val[i.val]'hipat with
    | Id label =>
      exact (notp (fun hp hs => by
        show AtomAgrees (pattern.atoms.val[i.val]'hipat) (scope.segments.val[i.val]'hs)
        rw [atom]; trivial)).elim
    | Literal value =>
      have hneVal : value ≠ scope.segments.val[i.val]'hiscope := by
        intro same
        apply notp
        intro hp hs
        show AtomAgrees (pattern.atoms.val[i.val]'hipat) (scope.segments.val[i.val]'hs)
        rw [atom]; exact same
      have hne : core.cmp.PartialEq.ne.trait_default
          name.Text.Insts.CoreCmpPartialEqText value (scope.segments.val[i.val]'hiscope) =
          .ok true :=
        bool_true_of_spec (text_ne_exact value _) hneVal
      dsimp only [body]
      simp only [policy.expand.below_pattern_loop.body, hcond, ite_true, hidx, bind_ok,
        atom, nameSegments, hseg, hne, ite_true]
  obtain ⟨b, loopEq, loopSpec⟩ := scanToLimit_exact limit body P stop go fail
  refine ⟨b, ?_, ?_⟩
  · have heq : policy.expand.below_pattern_loop pattern.atoms scope
        (⟨0, by decide⟩ : Std.Usize) = loop body (⟨0, by decide⟩ : Std.Usize) := rfl
    rw [heq]; exact loopEq
  · rw [loopSpec]
    constructor
    · intro h i _ hp hs
      exact h i (by omega) hp hs
    · intro h i hi hp hs
      exact h i (by omega) hp hs

private theorem below_pattern_exact (pattern : domain.Pattern) (scope : name.Name) :
    ∃ b, policy.expand.below_pattern pattern scope = .ok b ∧
      (b = true ↔ BelowPattern pattern scope) := by
  by_cases over : scope.segments.val.length ≤ pattern.atoms.val.length
  · have hle : ¬ (pattern.atoms.val.length < scope.segments.val.length) := by omega
    have hcond : Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms := over
    refine ⟨false, ?_, ?_⟩
    · simp [policy.expand.below_pattern, nameSegments, bind_ok, hcond]
    · simp [BelowPattern, hle]
  · have strict : pattern.atoms.val.length < scope.segments.val.length := Nat.lt_of_not_ge over
    have hnot : ¬ Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms :=
      fun h => over h
    obtain ⟨b, loopEq, loopSpec⟩ := below_style_loop_exact pattern scope (Nat.le_of_lt strict)
    refine ⟨b, ?_, ?_⟩
    · have outer : policy.expand.below_pattern pattern scope =
          policy.expand.below_pattern_loop pattern.atoms scope
            (⟨0, by decide⟩ : Std.Usize) := by
        simp only [policy.expand.below_pattern, nameSegments, bind_ok, hnot, ite_false]
      rw [outer]; exact loopEq
    · rw [loopSpec]
      unfold BelowPattern
      constructor
      · intro h; exact ⟨strict, h⟩
      · intro h; exact h.2

private theorem store_pattern_below_exact (pattern : domain.Pattern) (scope : name.Name) :
    ∃ b, store.pattern_below pattern scope = .ok b ∧
      (b = true ↔ BelowPattern pattern scope) := by
  by_cases over : scope.segments.val.length ≤ pattern.atoms.val.length
  · have hle : ¬ (pattern.atoms.val.length < scope.segments.val.length) := by omega
    have hcond : Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms := over
    refine ⟨false, ?_, ?_⟩
    · simp [store.pattern_below, nameSegments, bind_ok, hcond]
    · simp [BelowPattern, hle]
  · have strict : pattern.atoms.val.length < scope.segments.val.length := Nat.lt_of_not_ge over
    have hnot : ¬ Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms :=
      fun h => over h
    obtain ⟨b, loopEq, loopSpec⟩ := below_style_loop_exact pattern scope (Nat.le_of_lt strict)
    have loopSame : store.pattern_below_loop pattern.atoms scope
        (⟨0, by decide⟩ : Std.Usize) =
        policy.expand.below_pattern_loop pattern.atoms scope
          (⟨0, by decide⟩ : Std.Usize) := rfl
    refine ⟨b, ?_, ?_⟩
    · have outer : store.pattern_below pattern scope =
          store.pattern_below_loop pattern.atoms scope
            (⟨0, by decide⟩ : Std.Usize) := by
        simp only [store.pattern_below, nameSegments, bind_ok, hnot, ite_false]
      rw [outer, loopSame]; exact loopEq
    · rw [loopSpec]
      unfold BelowPattern
      constructor
      · intro h; exact ⟨strict, h⟩
      · intro h; exact h.2

private theorem as_written_pattern_covers_exact (pattern : domain.Pattern)
    (scope : name.Name) :
    ∃ b, policy.expand.as_written_pattern_covers pattern scope = .ok b ∧
      (b = true ↔ AsWrittenPatternCovers pattern scope) := by
  by_cases short : scope.segments.val.length < pattern.atoms.val.length
  · have hcond : Slice.len scope.segments < alloc.vec.Vec.len pattern.atoms := short
    have hle : ¬ AsWrittenPatternCovers pattern scope := by
      intro h; exact Nat.not_le_of_gt short h.1
    refine ⟨false, ?_, by simp [hle]⟩
    simp [policy.expand.as_written_pattern_covers, nameSegments, bind_ok, hcond]
  · have le : pattern.atoms.val.length ≤ scope.segments.val.length := Nat.le_of_not_gt short
    have hnot : ¬ Slice.len scope.segments < alloc.vec.Vec.len pattern.atoms := short
    obtain ⟨b, loopEq, loopSpec⟩ := below_style_loop_exact pattern scope le
    have loopSame : policy.expand.as_written_pattern_covers_loop pattern.atoms scope
        (⟨0, by decide⟩ : Std.Usize) =
        policy.expand.below_pattern_loop pattern.atoms scope
          (⟨0, by decide⟩ : Std.Usize) := rfl
    refine ⟨b, ?_, ?_⟩
    · have outer : policy.expand.as_written_pattern_covers pattern scope =
          policy.expand.as_written_pattern_covers_loop pattern.atoms scope
            (⟨0, by decide⟩ : Std.Usize) := by
        simp only [policy.expand.as_written_pattern_covers, nameSegments, bind_ok,
          hnot, ite_false]
      rw [outer, loopSame]; exact loopEq
    · rw [loopSpec]
      unfold AsWrittenPatternCovers
      constructor
      · intro h; exact ⟨le, h⟩
      · intro h; exact h.2


/-! ## As-written resource type coverage -/

def AsWrittenResourceCovers (resource : descriptor.Resource) (scope : name.Name) : Prop :=
  ∃ pattern ∈ resource.patterns.val, AsWrittenPatternCovers pattern scope

def AsWrittenTypeCovers (catalog : descriptor.Catalog) (typeName : name.Text)
    (scope : name.Name) : Prop :=
  ∃ resource : descriptor.Resource,
    Scan.First (fun r : descriptor.Resource => r.resource_type = typeName)
      catalog.resources.val resource ∧
    AsWrittenResourceCovers resource scope

private theorem as_written_resource_covers_exact (resource : descriptor.Resource)
    (scope : name.Name) :
    ∃ b, policy.expand.as_written_resource_covers resource scope = .ok b ∧
      (b = true ↔ AsWrittenResourceCovers resource scope) := by
  have spec := Scan.any (policy.expand.as_written_resource_covers_loop.body scope)
    (fun pattern : domain.Pattern => AsWrittenPatternCovers pattern scope) rfl (by
      intro pattern rest
      obtain ⟨b, hb, hspec⟩ := as_written_pattern_covers_exact pattern scope
      by_cases good : AsWrittenPatternCovers pattern scope
      · have htrue : b = true := hspec.mpr good
        left
        refine ⟨good, ?_⟩
        simp [policy.expand.as_written_resource_covers_loop.body,
          IteratorSliceIter.next_cons, hb, htrue]
      · have hfalse : b = false := bool_false_eq hspec good
        right
        refine ⟨good, ?_⟩
        simp [policy.expand.as_written_resource_covers_loop.body,
          IteratorSliceIter.next_cons, hb, hfalse]) resource.patterns.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, ?_⟩
  · simpa [policy.expand.as_written_resource_covers,
      policy.expand.as_written_resource_covers_loop, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok] using run
  · simpa [AsWrittenResourceCovers] using found

private theorem as_written_type_loop_exact (typeName : name.Text) (scope : name.Name) :
    ∀ (resources : List descriptor.Resource),
      ∃ b, policy.expand.as_written_type_covers_loop ⟨resources⟩ typeName scope = .ok b ∧
        (b = true ↔ ∃ resource : descriptor.Resource,
          Scan.First (fun r : descriptor.Resource => r.resource_type = typeName)
            resources resource ∧ AsWrittenResourceCovers resource scope) := by
  intro resources
  let body : Iter descriptor.Resource → Result
      (ControlFlow (Iter descriptor.Resource) Bool) :=
    fun it => policy.expand.as_written_type_covers_loop.body typeName scope it
  have loopEq (xs : List descriptor.Resource) :
      policy.expand.as_written_type_covers_loop ⟨xs⟩ typeName scope =
        loop body ⟨xs⟩ := rfl
  induction resources with
  | nil =>
    have hnil : body ⟨[]⟩ = .ok (.done false) := by
      simp [body, policy.expand.as_written_type_covers_loop.body]
    refine ⟨false, ?_, ?_⟩
    · rw [loopEq]; exact iterator_loop_nil_done body false hnil
    · simp [Scan.First]
  | cons resource rest ih =>
    obtain ⟨bRest, hbRest, hspecRest⟩ := ih
    obtain ⟨bMat, hbMat, hspecMat⟩ := as_written_resource_covers_exact resource scope
    have eq := Lookup.equal resource.resource_type typeName
    by_cases same : resource.resource_type = typeName
    · have htrue : name.Text.Insts.CoreCmpPartialEqText.eq resource.resource_type typeName =
          .ok true := by rw [eq]; simp [same]
      have hstep : body ⟨resource :: rest⟩ = .ok (.done bMat) := by
        simp only [body, policy.expand.as_written_type_covers_loop.body,
          IteratorSliceIter.next_cons, htrue, ite_true, bind_ok, hbMat]
      refine ⟨bMat, ?_, ?_⟩
      · rw [loopEq]; exact iterator_loop_cons_done body resource rest bMat hstep
      · rw [hspecMat]
        constructor
        · intro good
          refine ⟨resource, Scan.First.cons.mpr (.inl ⟨rfl, same⟩), good⟩
        · rintro ⟨r, first, good⟩
          rw [Scan.First.cons] at first
          rcases first with ⟨rfl, _⟩ | ⟨notSame, _⟩
          · exact good
          · exact (notSame same).elim
    · have hfalse : name.Text.Insts.CoreCmpPartialEqText.eq resource.resource_type typeName =
          .ok false := by
        rw [eq]
        have hdec : decide (resource.resource_type = typeName) = false :=
          decide_eq_false_iff_not.mpr same
        simp [hdec]
      have hstep : body ⟨resource :: rest⟩ = .ok (.cont ⟨rest⟩) := by
        simp only [body, policy.expand.as_written_type_covers_loop.body,
          IteratorSliceIter.next_cons, hfalse, Bool.false_eq_true, ite_false, bind_ok]
      refine ⟨bRest, ?_, ?_⟩
      · rw [loopEq]
        rw [iterator_loop_cons_cont body resource rest hstep]
        rw [← loopEq rest]
        exact hbRest
      · rw [hspecRest]
        constructor
        · intro good
          obtain ⟨r, first, covers⟩ := good
          refine ⟨r, Scan.First.cons.mpr (.inr ⟨same, first⟩), covers⟩
        · rintro ⟨r, first, covers⟩
          rw [Scan.First.cons] at first
          rcases first with ⟨rfl, hEq⟩ | ⟨_, first⟩
          · exact (same hEq).elim
          · exact ⟨r, first, covers⟩

private theorem as_written_type_covers_exact (catalog : descriptor.Catalog)
    (typeName : name.Text) (scope : name.Name) :
    ∃ b, policy.expand.as_written_type_covers catalog typeName scope = .ok b ∧
      (b = true ↔ AsWrittenTypeCovers catalog typeName scope) := by
  obtain ⟨b, run, spec⟩ := as_written_type_loop_exact typeName scope catalog.resources.val
  refine ⟨b, ?_, ?_⟩
  · simpa [policy.expand.as_written_type_covers, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok] using run
  · simpa [AsWrittenTypeCovers] using spec

def AsWrittenForbidsScope (p : store.Policy) (catalog : descriptor.Catalog)
    (scope : name.Name) : Prop :=
  ∃ typeName ∈ p.as_written_types.val, AsWrittenTypeCovers catalog typeName scope

private theorem as_written_forbids_scope_exact (p : store.Policy)
    (catalog : descriptor.Catalog) (scope : name.Name) :
    ∃ b, policy.expand.Policy.as_written_forbids_scope p catalog scope = .ok b ∧
      (b = true ↔ AsWrittenForbidsScope p catalog scope) := by
  have spec := Scan.any (policy.expand.Policy.as_written_forbids_scope_loop.body catalog scope)
    (fun typeName : name.Text => AsWrittenTypeCovers catalog typeName scope) rfl (by
      intro typeName rest
      obtain ⟨b, hb, hspec⟩ := as_written_type_covers_exact catalog typeName scope
      by_cases good : AsWrittenTypeCovers catalog typeName scope
      · have htrue : b = true := hspec.mpr good
        left
        refine ⟨good, ?_⟩
        simp [policy.expand.Policy.as_written_forbids_scope_loop.body,
          IteratorSliceIter.next_cons, hb, htrue]
      · have hfalse : b = false := bool_false_eq hspec good
        right
        refine ⟨good, ?_⟩
        simp [policy.expand.Policy.as_written_forbids_scope_loop.body,
          IteratorSliceIter.next_cons, hb, hfalse]) p.as_written_types.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, ?_⟩
  · simpa [policy.expand.Policy.as_written_forbids_scope,
      policy.expand.Policy.as_written_forbids_scope_loop,
      alloc.vec.Vec.deref_eq, iter_eq_ok, bind_ok] using run
  · simpa [AsWrittenForbidsScope] using found


/-! ## Pattern parents and binding target matching -/

def patternParent (pattern : domain.Pattern) : domain.Pattern :=
  ⟨⟨pattern.atoms.val.take (pattern.atoms.val.length - 2),
    Nat.lt_of_le_of_lt (by rw [List.length_take]; exact Nat.min_le_right ..)
      pattern.atoms.bound⟩⟩

private theorem atom_clone_identity (a : domain.Atom) :
    domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]

private theorem pattern_clone_identity (p : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  cases p with
  | mk atoms =>
    have hc : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone atoms = .ok atoms :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atom_clone_identity a)
    simp [domain.Pattern.Insts.CoreCloneClone.clone, hc]

private theorem take_concat_length (xs : List domain.Atom) (x : domain.Atom) :
    (xs ++ [x]).take xs.length = xs :=
  List.take_left

private theorem dropLast_eq_take_pred (xs : List domain.Atom) :
    xs.dropLast = xs.take (xs.length - 1) :=
  List.dropLast_eq_take

private theorem pattern_parent_exact (p : domain.Pattern) :
    descriptor.geometry.Pattern.parent p = .ok (patternParent p) := by
  rcases p with ⟨atoms⟩
  rcases atoms with ⟨xs, hbound⟩
  have hcloneAtoms : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone
      (⟨xs, hbound⟩ : alloc.vec.Vec domain.Atom) = .ok ⟨xs, hbound⟩ :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atom_clone_identity a)
  unfold descriptor.geometry.Pattern.parent
  simp only [hcloneAtoms, bind_ok, alloc.vec.Vec.pop]
  cases hlast : xs.getLast? with
  | none =>
    have hnil : xs = [] := List.getLast?_eq_none_iff.mp hlast
    subst hnil
    simp [patternParent]
  | some last =>
    obtain ⟨before, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    simp only [List.dropLast_concat]
    cases last with
    | Id label =>
      cases hb : before.getLast? with
      | none =>
        have hnil : before = [] := List.getLast?_eq_none_iff.mp hb
        subst hnil
        simp [patternParent]
      | some prev =>
        obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hb
        simp only [List.dropLast_concat]
        cases prev <;> simp [patternParent]
    | Literal value =>
      cases hb : before.getLast? with
      | none =>
        have hnil : before = [] := List.getLast?_eq_none_iff.mp hb
        subst hnil
        simp [patternParent]
      | some prev =>
        obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hb
        simp only [List.dropLast_concat]
        cases prev <;> simp [patternParent]


def TargetPatternFold : List domain.Pattern → List domain.Pattern → List domain.Pattern → Prop
  | [], out, final => final = out
  | p :: rest, out, final =>
      ((∃ r ∈ out, r.atoms.val.length = (patternParent p).atoms.val.length ∧
          Hierarchy.Overlaps r (patternParent p)) ∧
        TargetPatternFold rest out final) ∨
      ((¬ ∃ r ∈ out, r.atoms.val.length = (patternParent p).atoms.val.length ∧
          Hierarchy.Overlaps r (patternParent p)) ∧
        TargetPatternFold rest (out ++ [patternParent p]) final)

private theorem target_fold_unique {rest out a b : List domain.Pattern}
    (ha : TargetPatternFold rest out a) (hb : TargetPatternFold rest out b) : a = b := by
  induction rest generalizing out with
  | nil =>
    simp only [TargetPatternFold] at ha hb
    exact ha.trans hb.symm
  | cons p ps ih =>
    rcases ha with ⟨dupA, foldA⟩ | ⟨nodupA, foldA⟩ <;>
      rcases hb with ⟨dupB, foldB⟩ | ⟨nodupB, foldB⟩
    · exact ih foldA foldB
    · exact (nodupB dupA).elim
    · exact (nodupA dupB).elim
    · exact ih foldA foldB

def TargetPatternsBinding (binding : descriptor.Binding) (final : List domain.Pattern) : Prop :=
  match binding.target with
  | .ParentOf _ => TargetPatternFold binding.patterns.val [] final
  | _ => final = binding.patterns.val

def BindingMatchesTarget (binding : descriptor.Binding) (target : name.Name) : Prop :=
  ∃ final, TargetPatternsBinding binding final ∧
    ∃ pattern ∈ final, Hierarchy.Binds pattern target

private theorem target_inner_exact (out : alloc.vec.Vec domain.Pattern)
    (parent : domain.Pattern) :
    ∃ r : domain.Pattern × Bool,
      descriptor.Binding.target_patterns_loop0_loop0 out parent
        (⟨0, by decide⟩ : Std.Usize) = .ok r ∧
      r.1 = parent ∧
      (r.2 = true ↔ ∃ q ∈ out.val,
        q.atoms.val.length = parent.atoms.val.length ∧ Hierarchy.Overlaps q parent) := by
  let body := descriptor.Binding.target_patterns_loop0_loop0.body out parent
  have runs : ∀ remaining (j : Std.Usize), j.val + remaining = out.val.length →
      ∃ n r, n ≤ remaining + 1 ∧ Runs body j n (.ok r) ∧
        r.1 = parent ∧
        (r.2 = true ↔ ∃ q ∈ out.val.drop j.val,
          q.atoms.val.length = parent.atoms.val.length ∧ Hierarchy.Overlaps q parent) := by
    intro remaining
    induction remaining with
    | zero =>
      intro j hpos
      have hstop : ¬ j < alloc.vec.Vec.len out := by
        show ¬ j.val < out.val.length; omega
      have hdrop : out.val.drop j.val = [] := by
        rw [List.drop_eq_nil_iff]; omega
      refine ⟨1, (parent, false), Nat.le_refl _, .done ?_, rfl, ?_⟩
      · simp [body, descriptor.Binding.target_patterns_loop0_loop0.body, hstop]
      · simp [hdrop]
    | succ rest ih =>
      intro j hpos
      have hlt : j.val < out.val.length := by omega
      have hcond : j < alloc.vec.Vec.len out := hlt
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Pattern)
          out j = .ok (out.val[j.val]'hlt) := by
        rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
        exact Slice.index_usize_of_lt _ _ hlt
      let q := out.val[j.val]'hlt
      have hdropJ : out.val.drop j.val = q :: out.val.drop (j.val + 1) :=
        List.drop_eq_getElem_cons hlt
      have roomJ : j.val + 1 < UScalarTy.Usize.size :=
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) out.bound
      let next : Std.Usize := ⟨j.val + 1, roomJ⟩
      have haddJ : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt j _ roomJ
      have hpos' : next.val + rest = out.val.length := by dsimp [next]; omega
      by_cases sameLen : alloc.vec.Vec.len q.atoms = alloc.vec.Vec.len parent.atoms
      · have lenEq : q.atoms.val.length = parent.atoms.val.length := congrArg UScalar.val sameLen
        obtain ⟨b, hb, hspec⟩ := Hierarchy.pattern_overlaps q parent
        by_cases overlap : Hierarchy.Overlaps q parent
        · have htrue : b = true := hspec.mpr overlap
          refine ⟨1, (parent, true), Nat.succ_le_succ (Nat.zero_le _), .done ?_,
            rfl, ?_⟩
          · simp only [body, q, descriptor.Binding.target_patterns_loop0_loop0.body, hcond,
              hidx, bind_ok, sameLen, ite_true, hb, htrue, ite_true]
          · constructor
            · intro _
              exact ⟨q, by rw [hdropJ]; exact List.mem_cons_self, lenEq, overlap⟩
            · intro _; rfl
        · have hfalse : b = false := bool_false_eq hspec overlap
          obtain ⟨n, r, bound, run, hrst, hspecRest⟩ := ih next hpos'
          refine ⟨n + 1, r, Nat.succ_le_succ bound, .cont ?_ run, hrst, ?_⟩
          · simp only [body, q, descriptor.Binding.target_patterns_loop0_loop0.body, hcond,
              hidx, bind_ok, sameLen, ite_true, hb, hfalse, Bool.false_eq_true,
              ite_false, haddJ]
          · have hspecNext := hspecRest
            dsimp [next] at hspecNext
            rw [hspecNext, hdropJ]
            constructor
            · intro hh
              rcases hh with ⟨r0, mem, hlen0, hov0⟩
              exact ⟨r0, List.mem_cons_of_mem _ mem, hlen0, hov0⟩
            · intro hh
              rcases hh with ⟨r0, mem, hlen0, hov0⟩
              rcases List.mem_cons.mp mem with rfl | tail
              · exact (overlap hov0).elim
              · exact ⟨r0, tail, hlen0, hov0⟩
      · have lenNe : alloc.vec.Vec.len q.atoms ≠ alloc.vec.Vec.len parent.atoms := sameLen
        have lenNot : ¬ (q.atoms.val.length = parent.atoms.val.length) :=
          fun h => lenNe (UScalar.val_inj h)
        obtain ⟨n, r, bound, run, hrst, hspecRest⟩ := ih next hpos'
        refine ⟨n + 1, r, Nat.succ_le_succ bound, .cont ?_ run, hrst, ?_⟩
        · simp only [body, q, descriptor.Binding.target_patterns_loop0_loop0.body, hcond,
            hidx, bind_ok, sameLen, ite_false, haddJ, ite_true]
        · have hspecNext := hspecRest
          dsimp [next] at hspecNext
          rw [hspecNext, hdropJ]
          constructor
          · intro hh
            rcases hh with ⟨r0, mem, hlen0, hov0⟩
            exact ⟨r0, List.mem_cons_of_mem _ mem, hlen0, hov0⟩
          · intro hh
            rcases hh with ⟨r0, mem, hlen0, hov0⟩
            rcases List.mem_cons.mp mem with rfl | tail
            · exact (lenNot hlen0).elim
            · exact ⟨r0, tail, hlen0, hov0⟩
  obtain ⟨n, r, bound, run, hfirst, hsecond⟩ :=
    runs out.val.length (⟨0, by decide⟩ : Std.Usize) (by simp)
  refine ⟨r, ?_, hfirst, by simpa using hsecond⟩
  unfold descriptor.Binding.target_patterns_loop0_loop0 loop
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := out.bound
    omega
  exact run.iterate_eq steps


private theorem target_outer_runs (v : alloc.vec.Vec domain.Pattern) :
    ∀ (rest : List domain.Pattern) (out : alloc.vec.Vec domain.Pattern) (i : Std.Usize),
      i.val + rest.length = v.val.length →
      v.val.drop i.val = rest →
      out.val.length + rest.length ≤ v.val.length →
      ∃ n final, n ≤ rest.length + 1 ∧
        Runs (fun st : alloc.vec.Vec domain.Pattern × Std.Usize =>
          descriptor.Binding.target_patterns_loop0.body v st.1 st.2)
          (out, i) n (.ok final) ∧
        TargetPatternFold rest out.val final.val ∧
        final.val.length ≤ v.val.length := by
  intro rest
  induction rest with
  | nil =>
    intro out i hpos hdrop hbound
    have hstop : ¬ i < alloc.vec.Vec.len v := by
      have hp := hpos
      simp only [List.length_nil, Nat.add_zero] at hp
      show ¬ i.val < v.val.length; omega
    refine ⟨1, out, Nat.le_refl _, .done ?_, ?_, ?_⟩
    · simp [descriptor.Binding.target_patterns_loop0.body, hstop]
    · simp [TargetPatternFold]
    · omega
  | cons q tail ih =>
    intro out i hpos hdrop hbound
    have hlt : i.val < v.val.length := by simp only [List.length_cons] at hpos; omega
    have hcond : i < alloc.vec.Vec.len v := hlt
    have hd := List.drop_eq_getElem_cons hlt
    rw [hdrop] at hd
    have hhead : q = v.val[i.val]'hlt := (List.cons.inj hd).1
    have htailDrop : v.val.drop (i.val + 1) = tail := (List.cons.inj hd).2.symm
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Pattern)
        v i = .ok q := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      have hget := Slice.index_usize_of_lt v i hlt
      simpa [← hhead] using hget
    have hparent := pattern_parent_exact q
    obtain ⟨r, hinner, hr1, hr2⟩ := target_inner_exact out (patternParent q)
    rcases r with ⟨parent1, dup⟩
    have hr1' : parent1 = patternParent q := hr1
    have hroom : i.val + 1 < UScalarTy.Usize.size :=
      Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) v.bound
    let next : Std.Usize := ⟨i.val + 1, hroom⟩
    have haddNext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt i _ hroom
    have hpos' : next.val + tail.length = v.val.length := by
      simp only [List.length_cons] at hpos; dsimp [next]; omega
    have hdrop' : v.val.drop next.val = tail := by
      dsimp [next]; exact htailDrop
    have hboundTail : out.val.length + tail.length ≤ v.val.length := by
      simp only [List.length_cons] at hbound; omega
    by_cases dupTrue : dup = true
    · have overlap : ∃ r ∈ out.val,
          r.atoms.val.length = (patternParent q).atoms.val.length ∧
            Hierarchy.Overlaps r (patternParent q) := hr2.mp dupTrue
      have hstep : descriptor.Binding.target_patterns_loop0.body v out i =
          .ok (.cont (out, next)) := by
        simp only [descriptor.Binding.target_patterns_loop0.body, hcond, hidx, bind_ok,
          hparent, hinner, hr1', dupTrue, ite_true, haddNext]
      obtain ⟨n, final, bound, run, fold, lenBound⟩ :=
        ih out next hpos' hdrop' hboundTail
      refine ⟨n + 1, final, Nat.succ_le_succ bound, .cont hstep run, ?_, lenBound⟩
      exact Or.inl ⟨overlap, fold⟩
    · have dupFalse : dup = false := by
        cases dup with
        | true => exact (dupTrue rfl).elim
        | false => rfl
      have noOverlap : ¬ ∃ r ∈ out.val,
          r.atoms.val.length = (patternParent q).atoms.val.length ∧
            Hierarchy.Overlaps r (patternParent q) := by
        intro h
        have : dup = true := hr2.mpr h
        exact dupTrue this
      have room : out.val.length + 1 < UScalarTy.Usize.size := by
        simp only [List.length_cons] at hbound
        have := v.bound
        omega
      let out1 : alloc.vec.Vec domain.Pattern := ⟨out.val ++ [patternParent q],
        by simpa using room⟩
      have hpush : alloc.vec.Vec.push out (patternParent q) = .ok out1 :=
        alloc.vec.Vec.push_of_lt out (patternParent q) room
      have hstep : descriptor.Binding.target_patterns_loop0.body v out i =
          .ok (.cont (out1, next)) := by
        simp only [descriptor.Binding.target_patterns_loop0.body, hcond, hidx, bind_ok,
          hparent, hinner, hr1', dupFalse, Bool.false_eq_true, ite_false, ite_true,
          hpush, haddNext]
      have hbound1 : out1.val.length + tail.length ≤ v.val.length := by
        dsimp [out1]; simp only [List.length_append, List.length_singleton]
        simp only [List.length_cons] at hbound
        omega
      obtain ⟨n, final, bound, run, fold, lenBound⟩ :=
        ih out1 next hpos' hdrop' hbound1
      refine ⟨n + 1, final, Nat.succ_le_succ bound, .cont hstep run, ?_, lenBound⟩
      exact Or.inr ⟨noOverlap, fold⟩

private theorem target_fold_length (rest out final : List domain.Pattern)
    (h : TargetPatternFold rest out final) : final.length ≤ out.length + rest.length := by
  induction rest generalizing out with
  | nil =>
    simp only [TargetPatternFold] at h
    subst final; simp
  | cons p ps ih =>
    rcases h with ⟨_, fold⟩ | ⟨_, fold⟩
    · have := ih out fold; simp only [List.length_cons]; omega
    · have := ih (out ++ [patternParent p]) fold
      simp only [List.length_append, List.length_singleton] at this
      simp only [List.length_cons]; omega

private theorem target_patterns_exact (binding : descriptor.Binding) :
    ∃ out, descriptor.Binding.target_patterns binding = .ok out ∧
      TargetPatternsBinding binding out.val := by
  have hclone : alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone
      binding.patterns = .ok binding.patterns :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => pattern_clone_identity a)
  cases htarget : binding.target with
  | Root =>
    refine ⟨binding.patterns, ?_, ?_⟩
    · simp [descriptor.Binding.target_patterns, htarget, hclone]
    · simp [TargetPatternsBinding, htarget]
  | Resource field =>
    refine ⟨binding.patterns, ?_, ?_⟩
    · simp [descriptor.Binding.target_patterns, htarget, hclone]
    · simp [TargetPatternsBinding, htarget]
  | Parent text =>
    refine ⟨binding.patterns, ?_, ?_⟩
    · simp [descriptor.Binding.target_patterns, htarget, hclone]
    · simp [TargetPatternsBinding, htarget]
  | ParentOf text =>
    obtain ⟨n, final, bound, run, fold, lenBound⟩ :=
      target_outer_runs binding.patterns binding.patterns.val
        (alloc.vec.Vec.new domain.Pattern) (⟨0, by decide⟩ : Std.Usize)
        (by simp) (by simp) (by simp)
    have loopEq : descriptor.Binding.target_patterns_loop0 binding.patterns
        (alloc.vec.Vec.new domain.Pattern) (⟨0, by decide⟩ : Std.Usize) =
        .ok final := by
      unfold descriptor.Binding.target_patterns_loop0 loop
      have steps : n ≤ LoopBound.steps
          (((alloc.vec.Vec.new domain.Pattern), (⟨0, by decide⟩ : Std.Usize))) := by
        show n ≤ UScalarTy.Usize.size - 0
        have := binding.patterns.bound
        omega
      exact run.iterate_eq steps
    refine ⟨final, ?_, ?_⟩
    · simp [descriptor.Binding.target_patterns, htarget, loopEq]
    · simpa [TargetPatternsBinding, htarget] using fold

private theorem target_patterns_binding_unique {binding : descriptor.Binding}
    {a b : List domain.Pattern} (ha : TargetPatternsBinding binding a)
    (hb : TargetPatternsBinding binding b) : a = b := by
  cases htarget : binding.target with
  | Root => simp [TargetPatternsBinding, htarget] at ha hb; exact ha.trans hb.symm
  | Resource field => simp [TargetPatternsBinding, htarget] at ha hb; exact ha.trans hb.symm
  | Parent text => simp [TargetPatternsBinding, htarget] at ha hb; exact ha.trans hb.symm
  | ParentOf text =>
    simp [TargetPatternsBinding, htarget] at ha hb
    exact target_fold_unique ha hb

private theorem binding_matches_target_exact (binding : descriptor.Binding)
    (target : name.Name) :
    ∃ b, policy.expand.binding_matches_target binding target = .ok b ∧
      (b = true ↔ BindingMatchesTarget binding target) := by
  obtain ⟨out, htp, htpSpec⟩ := target_patterns_exact binding
  have spec := Scan.any (policy.expand.binding_matches_target_loop.body target)
    (fun pattern : domain.Pattern => Hierarchy.Binds pattern target) rfl (by
      intro pattern rest
      obtain ⟨b, hb, hspec⟩ := pattern_matches_name_exact pattern target
      by_cases good : Hierarchy.Binds pattern target
      · have htrue : b = true := hspec.mpr good
        left
        refine ⟨good, ?_⟩
        simp [policy.expand.binding_matches_target_loop.body,
          IteratorSliceIter.next_cons, hb, htrue]
      · have hfalse : b = false := bool_false_eq hspec good
        right
        refine ⟨good, ?_⟩
        simp [policy.expand.binding_matches_target_loop.body,
          IteratorSliceIter.next_cons, hb, hfalse]) out.val
  obtain ⟨b, run, found⟩ := spec
  have loopEq : policy.expand.binding_matches_target_loop
      (⟨out.val⟩ : Iter domain.Pattern) target = .ok b := by
    simpa [policy.expand.binding_matches_target_loop] using run
  have full : policy.expand.binding_matches_target binding target = .ok b := by
    simp only [policy.expand.binding_matches_target, htp, bind_ok, alloc.vec.Vec.deref_eq,
      iter_eq_ok]
    exact loopEq
  refine ⟨b, full, ?_⟩
  rw [found]
  constructor
  · intro h
    exact ⟨out.val, htpSpec, h⟩
  · rintro ⟨final, hfinal, pattern, mem, binds⟩
    have same := target_patterns_binding_unique htpSpec hfinal
    exact ⟨pattern, by rw [same]; exact mem, binds⟩


/-! ## Generic check-list composition -/

def ListCheckEntries (check : α → Checked Unit → Prop) (entries : List α) :
    Checked Unit → Prop
  | .Ok _ => ∀ x ∈ entries, check x (.Ok ())
  | .Err e => ∃ x, Scan.First (fun x => ¬ check x (.Ok ())) entries x ∧ check x (.Err e)

private theorem exists_unit_reg (p : Unit → Prop) : (∃ u, p u) ↔ p () :=
  ⟨fun ⟨(), yes⟩ => yes, fun yes => ⟨(), yes⟩⟩

private theorem check_unique_reg {e : policy.expand.PolicyError} {p : Prop} {a b : Checked Unit}
    (left : Check p e a) (right : Check p e b) : a = b := by
  cases a <;> cases b <;> simp_all [Check]

private theorem list_check_exact (check : α → Checked Unit → Prop)
    (body : Iter α → Result (ControlFlow (Iter α) (Checked Unit)))
    (empty : body ⟨[]⟩ = .ok (.done (.Ok ())))
    (unique : ∀ x ⦃a b⦄, check x a → check x b → a = b)
    (step : ∀ x xs, ∃ r, check x r ∧
      body ⟨x :: xs⟩ = .ok (match r with | .Ok _ => .cont ⟨xs⟩ | .Err _ => .done r))
    (entries : List α) :
    Exact (loop body ⟨entries⟩) (ListCheckEntries check entries) := by
  have passes (x : α) : (¬ ∃ e, check x (.Err e)) ↔ check x (.Ok ()) := by
    constructor
    · intro noError
      obtain ⟨r, spec, _⟩ := step x []
      cases r with
      | Ok u => cases u; exact spec
      | Err e => exact (noError ⟨e, spec⟩).elim
    · intro good
      rintro ⟨_, bad⟩
      cases unique x good bad
  obtain ⟨_, reply, budget, run, meaning⟩ := Authoring.entry_scan
    (fun x e => check x (.Err e)) body empty (by
      intro x xs
      obtain ⟨r, spec, effect⟩ := step x xs
      cases r with
      | Ok u => cases u; exact .inl ⟨(passes x).mpr spec, effect⟩
      | Err e => exact .inr ⟨e, spec, effect⟩) entries
  have badEntry : (fun x => ∃ e, check x (.Err e)) = (fun x => ¬ check x (.Ok ())) := by
    exact funext fun x => propext (by
      rw [← passes x]
      exact ⟨fun h no => no h, Classical.not_not.mp⟩)
  have meaning_iff (r : Checked Unit) :
      Authoring.EntryListMeaning (fun x e => check x (.Err e)) entries r ↔
        ListCheckEntries check entries r := by
    cases r with
    | Ok _ => simp only [Authoring.EntryListMeaning, ListCheckEntries, passes]
    | Err _ => simp only [Authoring.EntryListMeaning, ListCheckEntries, badEntry]
  exact .of_total ⟨reply, run.iterate_eq budget, (meaning_iff _).mp meaning⟩
    (fun _ _ a b => Authoring.list_unique
      (invalid := fun x e => check x (.Err e))
      (fun a b => core.result.Result.Err.inj (unique _ a b))
      ((meaning_iff _).mpr a) ((meaning_iff _).mpr b))

/-! ## Boundary, visible-parent, membership and as-written lists -/

def BoundaryLevelOK (catalog : descriptor.Catalog) (boundary : store.Boundary) : Prop :=
  ∃ key : descriptor.Key,
    Scan.First (fun k : descriptor.Key => k.permission.key = boundary.key)
      catalog.keys.val key ∧
    ValidResourcePattern boundary.level ∧
    KeyPatternsOverlapLevel key.patterns boundary.level

private theorem boundary_level_ok_exact (catalog : descriptor.Catalog)
    (boundary : store.Boundary) (hroom : PatternAtomsRoom boundary.level) :
    ∃ b, policy.expand.boundary_level_ok catalog boundary = .ok b ∧
      (b = true ↔ BoundaryLevelOK catalog boundary) := by
  obtain ⟨o, hlookup, hlookupSpec⟩ := lookup_key_exact catalog boundary.key
  obtain ⟨validB, hvalid, hvalidSpec⟩ := valid_resource_pattern_exact boundary.level hroom
  unfold policy.expand.boundary_level_ok
  rw [hlookup]
  simp only [bind_ok]
  cases o with
  | none =>
    have noMatch : ∀ k ∈ catalog.keys.val, ¬ k.permission.key = boundary.key := hlookupSpec
    refine ⟨false, rfl, ?_⟩
    constructor
    · intro h; cases h
    · intro h
      simp only [BoundaryLevelOK] at h
      rcases h with ⟨key, hrest⟩
      rcases hrest with ⟨first, valid, hov⟩
      exact (noMatch key first.mem first.1).elim
  | some key =>
    have first : Scan.First (fun k : descriptor.Key => k.permission.key = boundary.key)
        catalog.keys.val key := hlookupSpec
    obtain ⟨overB, hover, hoverSpec⟩ :=
      key_patterns_overlap_level_exact key.patterns boundary.level
    cases validB with
    | false =>
      have nvalid : ¬ ValidResourcePattern boundary.level := fun h =>
        Bool.noConfusion (hvalidSpec.mpr h)
      refine ⟨false, ?_, ?_⟩
      · simp only [hvalid, bind_ok, Bool.false_eq_true, ite_false]
      · constructor
        · intro h; cases h
        · intro h
          simp only [BoundaryLevelOK] at h
          rcases h with ⟨key', hrest⟩
          rcases hrest with ⟨first', valid', hov⟩
          exact (nvalid valid').elim
    | true =>
      have validOK : ValidResourcePattern boundary.level := hvalidSpec.mp rfl
      refine ⟨overB, ?_, ?_⟩
      · simp only [hvalid, bind_ok, ite_true, alloc.vec.Vec.deref_eq, hover]
      · rw [hoverSpec]
        constructor
        · intro h
          exact ⟨key, first, validOK, h⟩
        · intro h
          simp only [BoundaryLevelOK] at h
          rcases h with ⟨key', hrest⟩
          rcases hrest with ⟨first', valid', hov⟩
          have sameKey : key' = key := first'.unique first
          subst key'
          exact hov

def BoundaryCheck (catalog : descriptor.Catalog) (boundary : store.Boundary) :
    Checked Unit → Prop :=
  Check (BoundaryLevelOK catalog boundary) .InvalidPrivacy

def BoundaryGrammarRoom : Prop :=
  ∀ boundary : store.Boundary, PatternAtomsRoom boundary.level

private theorem validate_boundaries_exact (catalog : descriptor.Catalog)
    (p : store.Policy) (hroom : BoundaryGrammarRoom) :
    Exact (policy.expand.Policy.validate_boundaries p catalog)
      (ListCheckEntries (BoundaryCheck catalog) p.boundaries.val) := by
  let body := policy.expand.Policy.validate_boundaries_loop.body catalog
  have hloop : Exact (loop body ⟨p.boundaries.val⟩)
      (ListCheckEntries (BoundaryCheck catalog) p.boundaries.val) := by
    apply list_check_exact (BoundaryCheck catalog) body
      (by simp [body, policy.expand.Policy.validate_boundaries_loop.body, IteratorSliceIter.next_nil])
    · intro x a b ha hb
      exact check_unique_reg ha hb
    · intro x xs
      obtain ⟨b, hb, hspec⟩ := boundary_level_ok_exact catalog x (hroom x)
      by_cases good : BoundaryLevelOK catalog x
      · have htrue : b = true := hspec.mpr good
        refine ⟨.Ok (), good, ?_⟩
        · simp only [body, policy.expand.Policy.validate_boundaries_loop.body,
            IteratorSliceIter.next_cons, bind_ok, hb, htrue, ite_true]
      · have hfalse : b = false := bool_false_eq hspec good
        refine ⟨.Err .InvalidPrivacy, ⟨good, rfl⟩, ?_⟩
        · simp only [body, policy.expand.Policy.validate_boundaries_loop.body,
            IteratorSliceIter.next_cons, bind_ok, hb, hfalse,
            Bool.false_eq_true, ite_false]
  obtain ⟨out, eqOut, spec⟩ := hloop.out
  have full : policy.expand.Policy.validate_boundaries p catalog = .ok out := by
    simp only [policy.expand.Policy.validate_boundaries,
      policy.expand.Policy.validate_boundaries_loop, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok]
    exact eqOut
  exact ⟨⟨out, full⟩, fun r => by
    rw [full, Result.ok.injEq]
    exact ⟨fun h => h ▸ spec, hloop.unique spec⟩⟩

def VisibleParentOK (catalog : descriptor.Catalog) (parent : store.VisibleParent) : Prop :=
  parent.subject.val ≠ [] ∧ parent.scope.segments.val ≠ [] ∧
    Hierarchy.IsResource catalog parent.scope

def VisibleParentCheck (catalog : descriptor.Catalog) (parent : store.VisibleParent) :
    Checked Unit → Prop
  | .Ok _ => VisibleParentOK catalog parent
  | .Err e =>
      (parent.subject.val = [] ∧ e = .InvalidSubject) ∨
        (parent.subject.val ≠ [] ∧ e = .InvalidScope ∧
          (parent.scope.segments.val = [] ∨ ¬ Hierarchy.IsResource catalog parent.scope))

private theorem visible_parent_check_unique {catalog parent a b}
    (ha : VisibleParentCheck catalog parent a) (hb : VisibleParentCheck catalog parent b) :
    a = b := by
  cases a with
  | Ok u =>
    cases b with
    | Ok v => cases u; cases v; rfl
    | Err e =>
      have ha' : VisibleParentOK catalog parent := ha
      have hb' : ((parent.subject.val = [] ∧ e = .InvalidSubject) ∨
          (parent.subject.val ≠ [] ∧ e = .InvalidScope ∧
            (parent.scope.segments.val = [] ∨
              ¬ Hierarchy.IsResource catalog parent.scope))) := hb
      rcases hb' with ⟨hempty, _⟩ | ⟨_, _, hbad⟩
      · exact (ha'.1 hempty).elim
      · rcases hbad with root | notres
        · exact (ha'.2.1 root).elim
        · exact (notres ha'.2.2).elim
  | Err e =>
    cases b with
    | Ok v =>
      have hb' : VisibleParentOK catalog parent := hb
      have ha' : ((parent.subject.val = [] ∧ e = .InvalidSubject) ∨
          (parent.subject.val ≠ [] ∧ e = .InvalidScope ∧
            (parent.scope.segments.val = [] ∨
              ¬ Hierarchy.IsResource catalog parent.scope))) := ha
      rcases ha' with ⟨hempty, _⟩ | ⟨_, _, hbad⟩
      · exact (hb'.1 hempty).elim
      · rcases hbad with root | notres
        · exact (hb'.2.1 root).elim
        · exact (notres hb'.2.2).elim
    | Err e' =>
      have ha' : ((parent.subject.val = [] ∧ e = .InvalidSubject) ∨
          (parent.subject.val ≠ [] ∧ e = .InvalidScope ∧
            (parent.scope.segments.val = [] ∨
              ¬ Hierarchy.IsResource catalog parent.scope))) := ha
      have hb' : ((parent.subject.val = [] ∧ e' = .InvalidSubject) ∨
          (parent.subject.val ≠ [] ∧ e' = .InvalidScope ∧
            (parent.scope.segments.val = [] ∨
              ¬ Hierarchy.IsResource catalog parent.scope))) := hb
      rcases ha' with ⟨hempty, rfl⟩ | ⟨hne, rfl, _⟩ <;>
        rcases hb' with ⟨hempty', rfl⟩ | ⟨hne', rfl, _⟩
      · rfl
      · exact (hne' hempty).elim
      · exact (hne hempty').elim
      · rfl

private theorem validate_visible_parents_exact (catalog : descriptor.Catalog)
    (p : store.Policy) :
    Exact (policy.expand.Policy.validate_visible_parents p catalog)
      (ListCheckEntries (VisibleParentCheck catalog) p.visible_parents.val) := by
  let body := policy.expand.Policy.validate_visible_parents_loop.body catalog
  have hloop : Exact (loop body ⟨p.visible_parents.val⟩)
      (ListCheckEntries (VisibleParentCheck catalog) p.visible_parents.val) := by
    apply list_check_exact (VisibleParentCheck catalog) body
      (by simp [body, policy.expand.Policy.validate_visible_parents_loop.body, IteratorSliceIter.next_nil])
    · intro x a b ha hb
      exact visible_parent_check_unique ha hb
    · intro parent xs
      have hemp := AuthzProof.textIsEmpty parent.subject
      have hroot := AuthzProof.nameIsRoot parent.scope
      obtain ⟨resB, resEq, resSpec⟩ := Hierarchy.catalog_is_resource catalog parent.scope
      by_cases subjectEmpty : parent.subject.val = []
      · have hempT : name.Text.is_empty parent.subject = .ok true := by
          rw [hemp]; simp [subjectEmpty]
        refine ⟨.Err .InvalidSubject, ?_, ?_⟩
        · exact .inl ⟨subjectEmpty, rfl⟩
        · simp [body, policy.expand.Policy.validate_visible_parents_loop.body,
            IteratorSliceIter.next_cons, hempT]
      · have hempF : name.Text.is_empty parent.subject = .ok false := by
          rw [hemp]; simp [subjectEmpty]
        by_cases root : parent.scope.segments.val = []
        · have hrootT : name.Name.is_root parent.scope = .ok true := by
            rw [hroot]; simp [root]
          refine ⟨.Err .InvalidScope, ?_, ?_⟩
          · exact .inr ⟨subjectEmpty, rfl, .inl root⟩
          · simp [body, policy.expand.Policy.validate_visible_parents_loop.body,
              IteratorSliceIter.next_cons, hempF, hrootT]
        · have hrootF : name.Name.is_root parent.scope = .ok false := by
            rw [hroot]; simp [root]
          by_cases resource : Hierarchy.IsResource catalog parent.scope
          · have resM : resB = true := resSpec.mpr resource
            have resT : descriptor.Catalog.is_resource catalog parent.scope = .ok true := by
              rw [resEq, resM]
            refine ⟨.Ok (), ?_, ?_⟩
            · exact ⟨subjectEmpty, root, resource⟩
            · simp [body, policy.expand.Policy.validate_visible_parents_loop.body,
                IteratorSliceIter.next_cons, hempF, hrootF, resT]
          · have resF : descriptor.Catalog.is_resource catalog parent.scope = .ok false := by
              cases resB with
              | false => exact resEq
              | true => exact (resource (resSpec.mp rfl)).elim
            refine ⟨.Err .InvalidScope, ?_, ?_⟩
            · exact .inr ⟨subjectEmpty, rfl, .inr resource⟩
            · simp [body, policy.expand.Policy.validate_visible_parents_loop.body,
                IteratorSliceIter.next_cons, hempF, hrootF, resF]
  obtain ⟨out, eqOut, spec⟩ := hloop.out
  have full : policy.expand.Policy.validate_visible_parents p catalog = .ok out := by
    simp only [policy.expand.Policy.validate_visible_parents,
      policy.expand.Policy.validate_visible_parents_loop, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok]
    exact eqOut
  exact ⟨⟨out, full⟩, fun r => by
    rw [full, Result.ok.injEq]
    exact ⟨fun h => h ▸ spec, hloop.unique spec⟩⟩

def MembershipOK (membership : store.Membership) : Prop :=
  membership.group.val ≠ [] ∧ membership.subject.val ≠ []

def MembershipCheck (membership : store.Membership) : Checked Unit → Prop :=
  Check (MembershipOK membership) .InvalidSubject

private theorem validate_memberships_exact (p : store.Policy) :
    Exact (policy.expand.Policy.validate_memberships p)
      (ListCheckEntries MembershipCheck p.memberships.val) := by
  let body := policy.expand.Policy.validate_memberships_loop.body
  have hloop : Exact (loop body ⟨p.memberships.val⟩)
      (ListCheckEntries MembershipCheck p.memberships.val) := by
    apply list_check_exact MembershipCheck body
      (by simp [body, policy.expand.Policy.validate_memberships_loop.body, IteratorSliceIter.next_nil])
    · intro x a b ha hb
      exact check_unique_reg ha hb
    · intro membership xs
      have hg := AuthzProof.textIsEmpty membership.group
      have hs := AuthzProof.textIsEmpty membership.subject
      by_cases groupEmpty : membership.group.val = []
      · have hgT : name.Text.is_empty membership.group = .ok true := by
          rw [hg]; simp [groupEmpty]
        refine ⟨.Err .InvalidSubject, ?_, ?_⟩
        · exact ⟨fun h => h.1 groupEmpty, rfl⟩
        · simp [body, policy.expand.Policy.validate_memberships_loop.body,
            IteratorSliceIter.next_cons, hgT]
      · have hgF : name.Text.is_empty membership.group = .ok false := by
          rw [hg]; simp [groupEmpty]
        by_cases subjectEmpty : membership.subject.val = []
        · have hsT : name.Text.is_empty membership.subject = .ok true := by
            rw [hs]; simp [subjectEmpty]
          refine ⟨.Err .InvalidSubject, ?_, ?_⟩
          · exact ⟨fun h => h.2 subjectEmpty, rfl⟩
          · simp [body, policy.expand.Policy.validate_memberships_loop.body,
              IteratorSliceIter.next_cons, hgF, hsT]
        · have hsF : name.Text.is_empty membership.subject = .ok false := by
            rw [hs]; simp [subjectEmpty]
          refine ⟨.Ok (), ?_, ?_⟩
          · exact ⟨groupEmpty, subjectEmpty⟩
          · simp [body, policy.expand.Policy.validate_memberships_loop.body,
              IteratorSliceIter.next_cons, hgF, hsF]
  obtain ⟨out, eqOut, spec⟩ := hloop.out
  have full : policy.expand.Policy.validate_memberships p = .ok out := by
    simp only [policy.expand.Policy.validate_memberships,
      policy.expand.Policy.validate_memberships_loop, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok]
    exact eqOut
  exact ⟨⟨out, full⟩, fun r => by
    rw [full, Result.ok.injEq]
    exact ⟨fun h => h ▸ spec, hloop.unique spec⟩⟩

def AsWrittenDeclared (catalog : descriptor.Catalog) (typeName : name.Text) : Prop :=
  ∃ resource ∈ catalog.resources.val, resource.resource_type = typeName

def AsWrittenCheck (catalog : descriptor.Catalog) (typeName : name.Text) :
    Checked Unit → Prop :=
  Check (AsWrittenDeclared catalog typeName) .InvalidResourceType

private theorem as_written_declared_loop_exact (typeName : name.Text) :
    ∀ (resources : List descriptor.Resource) (start : Bool),
      ∃ n b, n ≤ resources.length + 1 ∧
        Runs (fun st : Iter descriptor.Resource × Bool =>
            policy.expand.Policy.validate_as_written_loop0_loop0.body typeName st.1 st.2)
          ((⟨resources⟩ : Iter descriptor.Resource), start) n (.ok b) ∧
        (b = true ↔ start = true ∨ ∃ r ∈ resources, r.resource_type = typeName) := by
  intro resources
  induction resources with
  | nil =>
    intro start
    refine ⟨1, start, Nat.le_refl _, .done ?_, ?_⟩
    · simp [policy.expand.Policy.validate_as_written_loop0_loop0.body]
    · simp
  | cons resource rest ih =>
    intro start
    have eq := Lookup.equal resource.resource_type typeName
    by_cases same : resource.resource_type = typeName
    · have htrue : name.Text.Insts.CoreCmpPartialEqText.eq resource.resource_type typeName =
          .ok true := by rw [eq]; simp [same]
      have hstep : policy.expand.Policy.validate_as_written_loop0_loop0.body typeName
          (⟨resource :: rest⟩ : Iter descriptor.Resource) start =
          .ok (.cont ((⟨rest⟩ : Iter descriptor.Resource), true)) := by
        simp only [policy.expand.Policy.validate_as_written_loop0_loop0.body,
          IteratorSliceIter.next_cons, bind_ok, htrue, ite_true]
      obtain ⟨n, b, bound, run, spec⟩ := ih true
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont hstep run, ?_⟩
      rw [spec]
      constructor
      · intro _
        exact Or.inr ⟨resource, List.mem_cons_self, same⟩
      · intro _; exact Or.inl rfl
    · have hfalse : name.Text.Insts.CoreCmpPartialEqText.eq resource.resource_type typeName =
          .ok false := by
        rw [eq]
        have hdec : decide (resource.resource_type = typeName) = false :=
          decide_eq_false_iff_not.mpr same
        simp [hdec]
      have hstep : policy.expand.Policy.validate_as_written_loop0_loop0.body typeName
          (⟨resource :: rest⟩ : Iter descriptor.Resource) start =
          .ok (.cont ((⟨rest⟩ : Iter descriptor.Resource), start)) := by
        simp only [policy.expand.Policy.validate_as_written_loop0_loop0.body,
          IteratorSliceIter.next_cons, bind_ok, hfalse, Bool.false_eq_true, ite_false]
      obtain ⟨n, b, bound, run, spec⟩ := ih start
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont hstep run, ?_⟩
      rw [spec]
      constructor
      · intro h
        rcases h with hs | ⟨r, mem, eqr⟩
        · exact Or.inl hs
        · exact Or.inr ⟨r, List.mem_cons_of_mem _ mem, eqr⟩
      · intro h
        rcases h with hs | ⟨r, mem, eqr⟩
        · exact Or.inl hs
        · rcases List.mem_cons.mp mem with rfl | tail
          · exact (same eqr).elim
          · exact Or.inr ⟨r, tail, eqr⟩

private theorem as_written_declared_exact (catalog : descriptor.Catalog)
    (typeName : name.Text) :
    ∃ b, policy.expand.Policy.validate_as_written_loop0_loop0
        (⟨catalog.resources.val⟩ : Iter descriptor.Resource) typeName false = .ok b ∧
      (b = true ↔ AsWrittenDeclared catalog typeName) := by
  obtain ⟨n, b, bound, run, spec⟩ :=
    as_written_declared_loop_exact typeName catalog.resources.val false
  refine ⟨b, ?_, ?_⟩
  · unfold policy.expand.Policy.validate_as_written_loop0_loop0 loop
    have steps : n ≤ LoopBound.steps
        (((⟨catalog.resources.val⟩ : Iter descriptor.Resource), false)) := by
      show n ≤ catalog.resources.val.length + 1
      exact bound
    exact run.iterate_eq steps
  · simpa [AsWrittenDeclared] using spec

private theorem validate_as_written_exact (catalog : descriptor.Catalog)
    (p : store.Policy) :
    Exact (policy.expand.Policy.validate_as_written p catalog)
      (ListCheckEntries (AsWrittenCheck catalog) p.as_written_types.val) := by
  let body := policy.expand.Policy.validate_as_written_loop0.body catalog
  have hloop : Exact (loop body ⟨p.as_written_types.val⟩)
      (ListCheckEntries (AsWrittenCheck catalog) p.as_written_types.val) := by
    apply list_check_exact (AsWrittenCheck catalog) body
      (by simp [body, policy.expand.Policy.validate_as_written_loop0.body, IteratorSliceIter.next_nil])
    · intro x a b ha hb
      exact check_unique_reg ha hb
    · intro typeName xs
      obtain ⟨b, hb, hspec⟩ := as_written_declared_exact catalog typeName
      by_cases declared : AsWrittenDeclared catalog typeName
      · have htrue : b = true := hspec.mpr declared
        refine ⟨.Ok (), declared, ?_⟩
        simp only [body, policy.expand.Policy.validate_as_written_loop0.body,
          IteratorSliceIter.next_cons, bind_ok, alloc.vec.Vec.deref_eq,
          core.slice.iter.iter_eq_ok, hb, htrue, ite_true]
      · have hfalse : b = false := bool_false_eq hspec declared
        refine ⟨.Err .InvalidResourceType, ⟨declared, rfl⟩, ?_⟩
        simp only [body, policy.expand.Policy.validate_as_written_loop0.body,
          IteratorSliceIter.next_cons, bind_ok, alloc.vec.Vec.deref_eq,
          core.slice.iter.iter_eq_ok, hb, hfalse, Bool.false_eq_true, ite_false]
  obtain ⟨out, eqOut, spec⟩ := hloop.out
  have full : policy.expand.Policy.validate_as_written p catalog = .ok out := by
    simp only [policy.expand.Policy.validate_as_written,
      policy.expand.Policy.validate_as_written_loop0, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok]
    exact eqOut
  exact ⟨⟨out, full⟩, fun r => by
    rw [full, Result.ok.injEq]
    exact ⟨fun h => h ▸ spec, hloop.unique spec⟩⟩


/-! ## Selected keys and readable-key reachability -/

def SelectedFrom (p : store.Policy) (g : policy.Grant) :
    List descriptor.Key → List name.Text → List name.Text → Prop
  | [], out, final => final = out
  | key :: rest, out, final =>
      (Selected p g key.permission ∧
        SelectedFrom p g rest (out ++ [key.permission.key]) final) ∨
      (¬ Selected p g key.permission ∧ SelectedFrom p g rest out final)

def SelectedKeys (p : store.Policy) (c : descriptor.Catalog) (g : policy.Grant)
    (out : List name.Text) : Prop :=
  SelectedFrom p g c.keys.val [] out

private theorem selected_from_unique {p g keys out a b}
    (ha : SelectedFrom p g keys out a) (hb : SelectedFrom p g keys out b) : a = b := by
  induction keys generalizing out with
  | nil =>
    simp only [SelectedFrom] at ha hb
    exact ha.trans hb.symm
  | cons key rest ih =>
    rcases ha with ⟨selA, foldA⟩ | ⟨nselA, foldA⟩ <;>
      rcases hb with ⟨selB, foldB⟩ | ⟨nselB, foldB⟩
    · exact ih foldA foldB
    · exact (nselB selA).elim
    · exact (nselA selB).elim
    · exact ih foldA foldB

private theorem selected_keys_loop_exact (p : store.Policy) (_c : descriptor.Catalog)
    (g : policy.Grant) :
    ∀ (keys : List descriptor.Key) (out : alloc.vec.Vec name.Text),
      out.val.length + keys.length < UScalarTy.Usize.size →
      ∃ n finalVec, n ≤ keys.length + 1 ∧
        Runs (fun st : Iter descriptor.Key × alloc.vec.Vec name.Text =>
          policy.expand.Policy.selected_keys_loop.body p g st.1 st.2)
          ((⟨keys⟩ : Iter descriptor.Key), out) n (.ok finalVec) ∧
        SelectedFrom p g keys out.val finalVec.val := by
  intro keys
  induction keys with
  | nil =>
    intro out room
    refine ⟨1, out, Nat.le_refl _, .done ?_, ?_⟩
    · simp [policy.expand.Policy.selected_keys_loop.body]
    · simp [SelectedFrom]
  | cons key rest ih =>
    intro out room
    simp only [List.length_cons] at room
    have roomRest : out.val.length + rest.length < UScalarTy.Usize.size := by omega
    obtain ⟨b, hb, hspec⟩ := Selection.grant p g key.permission
    by_cases sel : Selected p g key.permission
    · have htrue : b = true := hspec.mpr sel
      have pushRoom : out.val.length + 1 < UScalarTy.Usize.size := by omega
      let out1 : alloc.vec.Vec name.Text := ⟨out.val ++ [key.permission.key],
        by simpa using pushRoom⟩
      have hpush : alloc.vec.Vec.push out key.permission.key = .ok out1 :=
        alloc.vec.Vec.push_of_lt out key.permission.key pushRoom
      have hstep : policy.expand.Policy.selected_keys_loop.body p g
          (⟨key :: rest⟩ : Iter descriptor.Key) out = .ok (.cont (⟨rest⟩, out1)) := by
        simp only [policy.expand.Policy.selected_keys_loop.body, IteratorSliceIter.next_cons,
          bind_ok, hb, htrue, ite_true, textClone, hpush]
      have room1 : out1.val.length + rest.length < UScalarTy.Usize.size := by
        dsimp [out1]; simp only [List.length_append, List.length_singleton]; omega
      obtain ⟨n, finalVec, bound, run, fold⟩ := ih out1 room1
      refine ⟨n + 1, finalVec, Nat.succ_le_succ bound, .cont hstep run, ?_⟩
      exact Or.inl ⟨sel, fold⟩
    · have hfalse : b = false := bool_false_eq hspec sel
      have hstep : policy.expand.Policy.selected_keys_loop.body p g
          (⟨key :: rest⟩ : Iter descriptor.Key) out = .ok (.cont (⟨rest⟩, out)) := by
        simp only [policy.expand.Policy.selected_keys_loop.body, IteratorSliceIter.next_cons,
          bind_ok, hb, hfalse, Bool.false_eq_true, ite_false]
      obtain ⟨n, finalVec, bound, run, fold⟩ := ih out roomRest
      refine ⟨n + 1, finalVec, Nat.succ_le_succ bound, .cont hstep run, ?_⟩
      exact Or.inr ⟨sel, fold⟩

private theorem selected_keys_exact (p : store.Policy) (c : descriptor.Catalog)
    (g : policy.Grant) :
    ∃ out : alloc.vec.Vec name.Text,
      policy.expand.Policy.selected_keys p c g = .ok out ∧
      SelectedKeys p c g out.val := by
  obtain ⟨n, finalVec, bound, run, fold⟩ :=
    selected_keys_loop_exact p c g c.keys.val (alloc.vec.Vec.new name.Text)
      (by simpa using c.keys.bound)
  have loopEq : policy.expand.Policy.selected_keys_loop
      (⟨c.keys.val⟩ : Iter descriptor.Key) p g (alloc.vec.Vec.new name.Text) =
      .ok finalVec := by
    unfold policy.expand.Policy.selected_keys_loop loop
    have steps : n ≤ LoopBound.steps
        (((⟨c.keys.val⟩ : Iter descriptor.Key), alloc.vec.Vec.new name.Text)) := by
      show n ≤ c.keys.val.length + 1
      exact bound
    exact run.iterate_eq steps
  refine ⟨finalVec, ?_, fold⟩
  have keys : descriptor.Catalog.impl.keys c = .ok c.keys := rfl
  simp only [policy.expand.Policy.selected_keys, keys, bind_ok, into_iter_eq_ok]
  exact loopEq

def KeysValidForScope (c : descriptor.Catalog) (p : store.Policy) (g : policy.Grant)
    (scope : name.Name) : Prop :=
  ∀ out, SelectedKeys p c g out →
    ∀ name1 ∈ out, ∀ key : descriptor.Key,
      Scan.First (fun k : descriptor.Key => k.permission.key = name1) c.keys.val key →
        Hierarchy.ReachKey key scope

private theorem keys_valid_for_scope_exact (c : descriptor.Catalog) (p : store.Policy)
    (g : policy.Grant) (scope : name.Name) :
    ∃ b, policy.expand.Policy.keys_valid_for_scope p c g scope = .ok b ∧
      (b = true ↔ KeysValidForScope c p g scope) := by
  obtain ⟨out, hsel, hselSpec⟩ := selected_keys_exact p c g
  have spec := Scan.all (policy.expand.Policy.keys_valid_for_scope_loop.body c scope)
    (fun name1 : name.Text =>
      ∀ key : descriptor.Key,
        Scan.First (fun k : descriptor.Key => k.permission.key = name1)
          c.keys.val key → Hierarchy.ReachKey key scope) rfl (by
      intro name1 rest
      obtain ⟨o, hlookup, hlookupSpec⟩ := lookup_key_exact c name1
      cases o with
      | none =>
        have noFirst : ¬ ∃ key : descriptor.Key,
            Scan.First (fun k : descriptor.Key => k.permission.key = name1)
              c.keys.val key := by
          rintro ⟨key, first⟩
          exact hlookupSpec key first.mem first.1
        have prop : (∀ key : descriptor.Key,
            Scan.First (fun k : descriptor.Key => k.permission.key = name1)
              c.keys.val key → Hierarchy.ReachKey key scope) := by
          intro key first
          exact (noFirst ⟨key, first⟩).elim
        right
        refine ⟨prop, ?_⟩
        simp [policy.expand.Policy.keys_valid_for_scope_loop.body,
          IteratorSliceIter.next_cons, hlookup]
      | some key =>
        have first : Scan.First (fun k : descriptor.Key => k.permission.key = name1)
            c.keys.val key := hlookupSpec
        obtain ⟨b, hb, hbspec⟩ := key_reaches_name_exact key scope
        by_cases good : Hierarchy.ReachKey key scope
        · have htrue : b = true := hbspec.mpr good
          have prop : (∀ key' : descriptor.Key,
              Scan.First (fun k : descriptor.Key => k.permission.key = name1)
                c.keys.val key' → Hierarchy.ReachKey key' scope) := by
            intro key' first'
            have eq := first'.unique first
            subst key'
            exact good
          right
          refine ⟨prop, ?_⟩
          simp [policy.expand.Policy.keys_valid_for_scope_loop.body,
            IteratorSliceIter.next_cons, hlookup, hb, htrue]
        · have hfalse : b = false := bool_false_eq hbspec good
          have nprop : ¬ (∀ key' : descriptor.Key,
              Scan.First (fun k : descriptor.Key => k.permission.key = name1)
                c.keys.val key' → Hierarchy.ReachKey key' scope) := by
            intro all
            exact good (all key first)
          left
          refine ⟨nprop, ?_⟩
          simp [policy.expand.Policy.keys_valid_for_scope_loop.body,
            IteratorSliceIter.next_cons, hlookup, hb, hfalse]) out.val
  obtain ⟨b, run, found⟩ := spec
  have loopEq : policy.expand.Policy.keys_valid_for_scope_loop
      (⟨out.val⟩ : Iter name.Text) c scope = .ok b := by
    simpa [policy.expand.Policy.keys_valid_for_scope_loop] using run
  have full : policy.expand.Policy.keys_valid_for_scope p c g scope = .ok b := by
    simp only [policy.expand.Policy.keys_valid_for_scope, hsel, bind_ok,
      alloc.vec.Vec.deref_eq, iter_eq_ok]
    exact loopEq
  refine ⟨b, full, ?_⟩
  rw [found]
  constructor
  · intro h out' selSpec name1 mem key first
    have same := selected_from_unique selSpec hselSpec
    subst out'
    exact h name1 mem key first
  · intro h name1 mem
    exact h out.val hselSpec name1 mem

def GrantHasReadableKeyReaching (c : descriptor.Catalog) (p : store.Policy)
    (g : policy.Grant) (scope : name.Name) : Prop :=
  ∃ out, SelectedKeys p c g out ∧
    ∃ name1 ∈ out, ∃ key : descriptor.Key,
      Scan.First (fun k : descriptor.Key => k.permission.key = name1) c.keys.val key ∧
        Hierarchy.ReachKey key scope ∧ key.permission.class = .Read

private theorem grant_has_readable_key_reaching_exact (c : descriptor.Catalog)
    (p : store.Policy) (g : policy.Grant) (scope : name.Name) :
    ∃ b, policy.expand.Policy.grant_has_readable_key_reaching p c g scope = .ok b ∧
      (b = true ↔ GrantHasReadableKeyReaching c p g scope) := by
  obtain ⟨out, hsel, hselSpec⟩ := selected_keys_exact p c g
  have spec := Scan.any
    (policy.expand.Policy.grant_has_readable_key_reaching_loop.body c scope)
    (fun name1 : name.Text =>
      ∃ key : descriptor.Key,
        Scan.First (fun k : descriptor.Key => k.permission.key = name1) c.keys.val key ∧
          Hierarchy.ReachKey key scope ∧ key.permission.class = .Read) rfl (by
      intro name1 rest
      obtain ⟨o, hlookup, hlookupSpec⟩ := lookup_key_exact c name1
      cases o with
      | none =>
        have noFirst : ¬ ∃ key : descriptor.Key,
            Scan.First (fun k : descriptor.Key => k.permission.key = name1)
              c.keys.val key := by
          rintro ⟨key, first⟩
          exact hlookupSpec key first.mem first.1
        have nprop : ¬ ∃ key : descriptor.Key,
            Scan.First (fun k : descriptor.Key => k.permission.key = name1) c.keys.val key ∧
              Hierarchy.ReachKey key scope ∧ key.permission.class = .Read := by
          rintro ⟨key, first, _, _⟩
          exact noFirst ⟨key, first⟩
        right
        refine ⟨nprop, ?_⟩
        simp [policy.expand.Policy.grant_has_readable_key_reaching_loop.body,
          IteratorSliceIter.next_cons, hlookup]
      | some key =>
        have first : Scan.First (fun k : descriptor.Key => k.permission.key = name1)
            c.keys.val key := hlookupSpec
        obtain ⟨b, hb, hbspec⟩ := key_reaches_name_exact key scope
        by_cases reaches : Hierarchy.ReachKey key scope
        · have htrue : b = true := hbspec.mpr reaches
          by_cases readClass : key.permission.class = .Read
          · have prop : ∃ key' : descriptor.Key,
                Scan.First (fun k : descriptor.Key => k.permission.key = name1)
                  c.keys.val key' ∧ Hierarchy.ReachKey key' scope ∧
                  key'.permission.class = .Read :=
              ⟨key, first, reaches, readClass⟩
            left
            refine ⟨prop, ?_⟩
            simp [policy.expand.Policy.grant_has_readable_key_reaching_loop.body,
              IteratorSliceIter.next_cons, hlookup, hb, htrue, readClass]
          · have nprop : ¬ ∃ key' : descriptor.Key,
                Scan.First (fun k : descriptor.Key => k.permission.key = name1)
                  c.keys.val key' ∧ Hierarchy.ReachKey key' scope ∧
                  key'.permission.class = .Read := by
              rintro ⟨key', first', reaches', cls'⟩
              have eq := first'.unique first
              subst key'
              exact readClass cls'
            right
            refine ⟨nprop, ?_⟩
            cases hcls : key.permission.class <;>
              simp_all [policy.expand.Policy.grant_has_readable_key_reaching_loop.body,
                IteratorSliceIter.next_cons]
        · have hfalse : b = false := bool_false_eq hbspec reaches
          have nprop : ¬ ∃ key' : descriptor.Key,
              Scan.First (fun k : descriptor.Key => k.permission.key = name1)
                c.keys.val key' ∧ Hierarchy.ReachKey key' scope ∧
                key'.permission.class = .Read := by
            rintro ⟨key', first', reaches', _⟩
            have eq := first'.unique first
            subst key'
            exact reaches reaches'
          right
          refine ⟨nprop, ?_⟩
          simp [policy.expand.Policy.grant_has_readable_key_reaching_loop.body,
            IteratorSliceIter.next_cons, hlookup, hb, hfalse]) out.val
  obtain ⟨b, run, found⟩ := spec
  have loopEq : policy.expand.Policy.grant_has_readable_key_reaching_loop
      (⟨out.val⟩ : Iter name.Text) c scope = .ok b := by
    simpa [policy.expand.Policy.grant_has_readable_key_reaching_loop] using run
  have full : policy.expand.Policy.grant_has_readable_key_reaching p c g scope = .ok b := by
    simp only [policy.expand.Policy.grant_has_readable_key_reaching, hsel, bind_ok,
      alloc.vec.Vec.deref_eq, iter_eq_ok]
    exact loopEq
  refine ⟨b, full, ?_⟩
  rw [found]
  constructor
  · intro h
    exact ⟨out.val, hselSpec, h⟩
  · rintro ⟨out', hsel', hprop⟩
    have same := selected_from_unique hsel' hselSpec
    subst out'
    exact hprop


/-! ## Declared visibility, exact resource match, local parents and collection prefixes -/

def DeclaredVisible (p : store.Policy) (subject : name.Text) (scope : name.Name) : Prop :=
  ∃ entry ∈ p.visible_parents.val, entry.subject = subject ∧ entry.scope = scope

private theorem declared_visible_exact (p : store.Policy) (subject : name.Text)
    (scope : name.Name) :
    ∃ b, policy.expand.Policy.declared_visible p subject scope = .ok b ∧
      (b = true ↔ DeclaredVisible p subject scope) := by
  have spec := Scan.any (policy.expand.Policy.declared_visible_loop.body subject scope)
    (fun entry : store.VisibleParent => entry.subject = subject ∧ entry.scope = scope)
    rfl (by
      intro entry rest
      have eqSubj := Lookup.equal entry.subject subject
      obtain ⟨bScope, hbScope, hSpecScope⟩ := same_name_exact entry.scope scope
      by_cases subj : entry.subject = subject
      · have htrueSubj : name.Text.Insts.CoreCmpPartialEqText.eq entry.subject subject =
            .ok true := by rw [eqSubj]; simp [subj]
        by_cases sc : entry.scope = scope
        · have htrueScope : bScope = true := hSpecScope.mpr sc
          left
          refine ⟨⟨subj, sc⟩, ?_⟩
          simp [policy.expand.Policy.declared_visible_loop.body,
            IteratorSliceIter.next_cons, htrueSubj, hbScope, htrueScope]
        · have hfalseScope : bScope = false := bool_false_eq hSpecScope sc
          right
          refine ⟨fun h => sc h.2, ?_⟩
          simp [policy.expand.Policy.declared_visible_loop.body,
            IteratorSliceIter.next_cons, htrueSubj, hbScope, hfalseScope]
      · have hfalseSubj : name.Text.Insts.CoreCmpPartialEqText.eq entry.subject subject =
            .ok false := by
          rw [eqSubj]
          have hdec : decide (entry.subject = subject) = false :=
            decide_eq_false_iff_not.mpr subj
          simp [hdec]
        right
        refine ⟨fun h => subj h.1, ?_⟩
        simp [policy.expand.Policy.declared_visible_loop.body,
          IteratorSliceIter.next_cons, hfalseSubj]) p.visible_parents.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, ?_⟩
  · simpa [policy.expand.Policy.declared_visible,
      policy.expand.Policy.declared_visible_loop, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok] using run
  · simpa [DeclaredVisible] using found

def ResourceMatchesExact (catalog : descriptor.Catalog) (scope : name.Name) : Prop :=
  ∃ resource ∈ catalog.resources.val, ∃ pattern ∈ resource.patterns.val,
    Hierarchy.Binds pattern scope

private theorem resource_matches_exact_exact (catalog : descriptor.Catalog)
    (scope : name.Name) :
    ∃ b, policy.expand.Policy.resource_matches_exact catalog scope = .ok b ∧
      (b = true ↔ ResourceMatchesExact catalog scope) := by
  have spec := Scan.any (policy.expand.Policy.resource_matches_exact_loop.body scope)
    (fun resource : descriptor.Resource =>
      ∃ pattern ∈ resource.patterns.val, Hierarchy.Binds pattern scope) rfl (by
      intro resource rest
      obtain ⟨b, hb, hspec⟩ := resource_patterns_match_exact resource scope
      by_cases good : ∃ pattern ∈ resource.patterns.val, Hierarchy.Binds pattern scope
      · have htrue : b = true := hspec.mpr good
        left
        refine ⟨good, ?_⟩
        simp [policy.expand.Policy.resource_matches_exact_loop.body,
          IteratorSliceIter.next_cons, hb, htrue]
      · have hfalse : b = false := bool_false_eq hspec good
        right
        refine ⟨good, ?_⟩
        simp [policy.expand.Policy.resource_matches_exact_loop.body,
          IteratorSliceIter.next_cons, hb, hfalse]) catalog.resources.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, ?_⟩
  · simpa [policy.expand.Policy.resource_matches_exact,
      policy.expand.Policy.resource_matches_exact_loop, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok] using run
  · simpa [ResourceMatchesExact] using found

def LocalParent (catalog : descriptor.Catalog) (scope : name.Name) : Prop :=
  scope.segments.val = [] ∨ ¬ Hierarchy.IsResource catalog scope ∨
    ¬ ResourceMatchesExact catalog scope

private theorem local_parent_exact (catalog : descriptor.Catalog) (scope : name.Name) :
    ∃ b, policy.expand.Policy.local_parent catalog scope = .ok b ∧
      (b = true ↔ LocalParent catalog scope) := by
  have hroot := AuthzProof.nameIsRoot scope
  obtain ⟨resB, resEq, resSpec⟩ := Hierarchy.catalog_is_resource catalog scope
  obtain ⟨exactB, hExactEq, hExactSpec⟩ := resource_matches_exact_exact catalog scope
  by_cases root : scope.segments.val = []
  · have hrootT : name.Name.is_root scope = .ok true := by rw [hroot]; simp [root]
    refine ⟨true, ?_, ?_⟩
    · simp [policy.expand.Policy.local_parent, hrootT]
    · simp [LocalParent, root]
  · have hrootF : name.Name.is_root scope = .ok false := by rw [hroot]; simp [root]
    by_cases resource : Hierarchy.IsResource catalog scope
    · have resT : descriptor.Catalog.is_resource catalog scope = .ok true := by
        have hb : resB = true := resSpec.mpr resource
        rw [resEq, hb]
      by_cases exact : ResourceMatchesExact catalog scope
      · have hExactT : exactB = true := hExactSpec.mpr exact
        refine ⟨false, ?_, ?_⟩
        · simp [policy.expand.Policy.local_parent, hrootF, resT, hExactEq, hExactT]
        · constructor
          · intro h; cases h
          · intro h
            rcases h with hroot' | hnres | hnexact
            · exact (root hroot').elim
            · exact (hnres resource).elim
            · exact (hnexact exact).elim
      · have hExactF : exactB = false := bool_false_eq hExactSpec exact
        refine ⟨true, ?_, ?_⟩
        · simp [policy.expand.Policy.local_parent, hrootF, resT, hExactEq, hExactF]
        · constructor
          · intro _; exact .inr (.inr exact)
          · intro _; rfl
    · have resF : descriptor.Catalog.is_resource catalog scope = .ok false := by
        cases resB with
        | false => exact resEq
        | true => exact (resource (resSpec.mp rfl)).elim
      refine ⟨true, ?_, ?_⟩
      · simp [policy.expand.Policy.local_parent, hrootF, resF]
      · constructor
        · intro _; exact .inr (.inl resource)
        · intro _; rfl

def IsCollectionPrefix (catalog : descriptor.Catalog) (scope : name.Name) : Prop :=
  scope.segments.val ≠ [] ∧ scope.segments.val.length % 2 ≠ 0 ∧
    ∃ resource ∈ catalog.resources.val, ∃ pattern ∈ resource.patterns.val,
      Hierarchy.Reaches pattern scope

private theorem is_collection_prefix_exact (catalog : descriptor.Catalog)
    (scope : name.Name) :
    ∃ b, policy.expand.Policy.is_collection_prefix catalog scope = .ok b ∧
      (b = true ↔ IsCollectionPrefix catalog scope) := by
  have hroot := AuthzProof.nameIsRoot scope
  by_cases root : scope.segments.val = []
  · have hrootT : name.Name.is_root scope = .ok true := by rw [hroot]; simp [root]
    refine ⟨false, ?_, ?_⟩
    · simp [policy.expand.Policy.is_collection_prefix, hrootT]
    · constructor
      · intro h; cases h
      · intro h; exact (h.1 root).elim
  · have hrootF : name.Name.is_root scope = .ok false := by rw [hroot]; simp [root]
    have hsegs := AuthzProof.nameSegments scope
    let rem : Std.Usize := ⟨scope.segments.val.length % 2,
      Nat.lt_of_le_of_lt (Nat.mod_le _ 2) scope.segments.bound⟩
    have hmod : Slice.len scope.segments % (⟨2, by decide⟩ : Std.Usize) =
        Result.ok rem :=
      usize_mod_two_eq (Slice.len scope.segments)
    have hremval : rem.val = scope.segments.val.length % 2 := rfl
    by_cases even : scope.segments.val.length % 2 = 0
    · have hremZero : rem = zeroUsize := (usize_eq_zero_iff rem).mpr (by
        simpa [hremval] using even)
      refine ⟨false, ?_, ?_⟩
      · simp only [policy.expand.Policy.is_collection_prefix, hrootF, hsegs, bind_ok,
          zeroUsize, hmod, hremZero, ite_true, Bool.false_eq_true, ite_false]
      · constructor
        · intro h; cases h
        · intro h; exact (h.2.1 even).elim
    · have hremNotZero : ¬ rem = zeroUsize := fun h =>
        even (by have := (usize_eq_zero_iff rem).mp h; simpa [hremval] using this)
      have hspec := Scan.any (policy.expand.Policy.is_collection_prefix_loop.body scope)
        (fun resource : descriptor.Resource =>
          ∃ pattern ∈ resource.patterns.val, Hierarchy.Reaches pattern scope) rfl (by
          intro resource rest
          obtain ⟨b, hb, hbspec⟩ := any_pattern_covers_exact resource.patterns scope
          by_cases good : ∃ pattern ∈ resource.patterns.val, Hierarchy.Reaches pattern scope
          · have htrue : b = true := hbspec.mpr good
            left
            refine ⟨good, ?_⟩
            simp [policy.expand.Policy.is_collection_prefix_loop.body,
              IteratorSliceIter.next_cons, hb, htrue]
          · have hfalse : b = false := bool_false_eq hbspec good
            right
            refine ⟨good, ?_⟩
            simp [policy.expand.Policy.is_collection_prefix_loop.body,
              IteratorSliceIter.next_cons, hb, hfalse]) catalog.resources.val
      obtain ⟨b, run, found⟩ := hspec
      have loopEq : policy.expand.Policy.is_collection_prefix_loop
          (⟨catalog.resources.val⟩ : Iter descriptor.Resource) scope = .ok b := by
        simpa [policy.expand.Policy.is_collection_prefix_loop] using run
      have full : policy.expand.Policy.is_collection_prefix catalog scope = .ok b := by
        simp only [policy.expand.Policy.is_collection_prefix, hrootF, hsegs, bind_ok,
          hmod, hremNotZero, ite_false, Bool.false_eq_true,
          alloc.vec.Vec.deref_eq, iter_eq_ok]
        exact loopEq
      refine ⟨b, full, ?_⟩
      rw [found]
      constructor
      · intro h
        exact ⟨root, even, h⟩
      · intro h
        exact h.2.2


def DirectVisibleBinding (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) (a : store.Assignment) : Prop :=
  a.recipient = .Subject subject ∧
    a.grant.effect = .Permit ∧
    a.grant.private = false ∧
    a.grant.predicate = none ∧
    a.grant.may_error = false ∧
    a.grant.scope = scope ∧
    GrantHasReadableKeyReaching c p a.grant scope

def DirectVisibility (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) : Prop :=
  scope.segments.val = [] ∨
    ∃ a ∈ p.bindings.val, DirectVisibleBinding p c subject scope a

private theorem text_shared_ne_exact (a b : name.Text) :
    ∃ r, core.cmp.impls.PartialEqShared.ne name.Text.Insts.CoreCmpPartialEqText a b =
      .ok r ∧ (r = true ↔ a ≠ b) := by
  rw [Primitives.shared_ne]
  exact text_ne_exact a b

private theorem direct_visibility_exact (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) :
    ∃ b, policy.expand.Policy.direct_visibility p c subject scope = .ok b ∧
      (b = true ↔ DirectVisibility p c subject scope) := by
  have hroot := AuthzProof.nameIsRoot scope
  by_cases root : scope.segments.val = []
  · have hrootT : name.Name.is_root scope = .ok true := by rw [hroot]; simp [root]
    refine ⟨true, ?_, ?_⟩
    · simp [policy.expand.Policy.direct_visibility, hrootT]
    · simp [DirectVisibility, root]
  · have hrootF : name.Name.is_root scope = .ok false := by rw [hroot]; simp [root]
    let bd : Iter store.Assignment →
        Result (ControlFlow (Iter store.Assignment) Bool) :=
      policy.expand.Policy.direct_visibility_loop.body p.roles p.bindings
        p.memberships p.boundaries p.visible_parents p.ceilings p.as_written_types
        c subject scope
    have step : ∀ a xs, (DirectVisibleBinding p c subject scope a ∧
        bd ⟨a :: xs⟩ = .ok (.done true)) ∨
      (¬ DirectVisibleBinding p c subject scope a ∧
        bd ⟨a :: xs⟩ = .ok (.cont ⟨xs⟩)) := by
      intro a xs
      cases hrec : a.recipient with
      | Group g =>
        right
        refine ⟨?_, ?_⟩
        · intro h
          simp only [DirectVisibleBinding] at h
          have : (store.Recipient.Group g) = store.Recipient.Subject subject := by
            rw [← hrec]; exact h.1
          cases this
        · simp [bd, policy.expand.Policy.direct_visibility_loop.body,
            IteratorSliceIter.next_cons, bind_ok, hrec]
      | Subject id =>
        obtain ⟨rSubj, hrSubj, hSubjSpec⟩ := text_shared_ne_exact id subject
        by_cases sameSubject : id = subject
        · have hsubjFalse : rSubj = false := bool_false_eq hSubjSpec
            (fun hneq => hneq sameSubject)
          obtain ⟨rEff, hrEff, hEffSpec⟩ := effect_ne_exact a.grant.effect .Permit
          by_cases permit : a.grant.effect = .Permit
          · have heffFalse : rEff = false := bool_false_eq hEffSpec
              (fun hneq => hneq permit)
            by_cases priv : a.grant.private = true
            · right
              refine ⟨?_, ?_⟩
              · intro h
                simp only [DirectVisibleBinding] at h
                have hp : a.grant.private = false := h.2.2.1
                have hp' : a.grant.private = true := priv
                rw [hp'] at hp; cases hp
              · simp [bd, policy.expand.Policy.direct_visibility_loop.body,
                  IteratorSliceIter.next_cons, bind_ok, hrec, hrSubj, hsubjFalse, hrEff, heffFalse,
                  priv]
            · have privFalse : a.grant.private = false := by
                cases h : a.grant.private with
                | true => exact (priv h).elim
                | false => rfl
              by_cases predNone : a.grant.predicate = none
              · have isSomeFalse : core.option.Option.is_some a.grant.predicate = false := by
                  rw [predNone]; rfl
                by_cases mayErr : a.grant.may_error = true
                · right
                  refine ⟨?_, ?_⟩
                  · intro h
                    simp only [DirectVisibleBinding] at h
                    have hm : a.grant.may_error = false := h.2.2.2.2.1
                    have hm' : a.grant.may_error = true := mayErr
                    rw [hm'] at hm; cases hm
                  · simp [bd, policy.expand.Policy.direct_visibility_loop.body,
                      IteratorSliceIter.next_cons, bind_ok, hrec, hrSubj, hsubjFalse, hrEff,
                      heffFalse, privFalse, isSomeFalse, mayErr]
                · have mayFalse : a.grant.may_error = false := by
                    cases h : a.grant.may_error with
                    | true => exact (mayErr h).elim
                    | false => rfl
                  obtain ⟨rScope, hrScope, hScopeSpec⟩ := same_name_exact a.grant.scope scope
                  by_cases sameScope : a.grant.scope = scope
                  · have rScopeTrue : rScope = true := hScopeSpec.mpr sameScope
                    obtain ⟨rb, hb, hbspec⟩ :=
                      grant_has_readable_key_reaching_exact c p a.grant scope
                    have hbRec : policy.expand.Policy.grant_has_readable_key_reaching
                        ⟨p.roles, p.bindings, p.memberships, p.boundaries,
                          p.visible_parents, p.ceilings, p.as_written_types⟩
                        c a.grant scope = Result.ok rb := hb
                    by_cases readable : GrantHasReadableKeyReaching c p a.grant scope
                    · have rbTrue : rb = true := hbspec.mpr readable
                      left
                      refine ⟨?_, ?_⟩
                      · refine ⟨?_, ?_, ?_, ?_, ?_, sameScope, readable⟩
                        · rw [hrec, sameSubject]
                        · exact permit
                        · exact privFalse
                        · exact predNone
                        · exact mayFalse
                      · simp only [bd, policy.expand.Policy.direct_visibility_loop.body,
                          IteratorSliceIter.next_cons, bind_ok, hrec, hrSubj, hsubjFalse, hrEff,
                          heffFalse, privFalse, isSomeFalse, mayFalse, hrScope, rScopeTrue,
                          hbRec, rbTrue, ite_true, Bool.false_eq_true, ite_false]
                    · have rbFalse : rb = false := bool_false_eq hbspec readable
                      right
                      refine ⟨?_, ?_⟩
                      · intro h
                        exact readable h.2.2.2.2.2.2
                      · simp only [bd, policy.expand.Policy.direct_visibility_loop.body,
                          IteratorSliceIter.next_cons, bind_ok, hrec, hrSubj, hsubjFalse, hrEff,
                          heffFalse, privFalse, isSomeFalse, mayFalse, hrScope, rScopeTrue,
                          hbRec, rbFalse, Bool.false_eq_true, ite_false, ite_true]
                  · have rScopeFalse : rScope = false := bool_false_eq hScopeSpec sameScope
                    right
                    refine ⟨?_, ?_⟩
                    · intro h
                      simp only [DirectVisibleBinding] at h
                      exact sameScope h.2.2.2.2.2.1
                    · simp [bd, policy.expand.Policy.direct_visibility_loop.body,
                        IteratorSliceIter.next_cons, bind_ok, hrec, hrSubj, hsubjFalse, hrEff,
                        heffFalse, privFalse, isSomeFalse, mayFalse, hrScope, rScopeFalse,
                        Bool.false_eq_true]
              · cases hpred : a.grant.predicate with
                | none => exact (predNone hpred).elim
                | some pred =>
                  have isSomeTrue : core.option.Option.is_some a.grant.predicate = true := by
                    rw [hpred]; rfl
                  right
                  refine ⟨?_, ?_⟩
                  · intro h
                    simp only [DirectVisibleBinding] at h
                    have hpnone : a.grant.predicate = none := h.2.2.2.1
                    rw [hpred] at hpnone; cases hpnone
                  · simp [bd, policy.expand.Policy.direct_visibility_loop.body,
                      IteratorSliceIter.next_cons, bind_ok, hrec, hrSubj, hsubjFalse, hrEff,
                      heffFalse, privFalse, isSomeTrue]
          · have heffTrue : rEff = true := hEffSpec.mpr (by
              intro h; exact permit h)
            right
            refine ⟨?_, ?_⟩
            · intro h
              simp only [DirectVisibleBinding] at h
              exact permit h.2.1
            · simp [bd, policy.expand.Policy.direct_visibility_loop.body,
                IteratorSliceIter.next_cons, bind_ok, hrec, hrSubj, hsubjFalse, hrEff, heffTrue]
        · have hsubjTrue : rSubj = true := hSubjSpec.mpr (by
            intro h; exact sameSubject h)
          right
          refine ⟨?_, ?_⟩
          · intro h
            simp only [DirectVisibleBinding] at h
            have hRecv := h.1
            rw [hrec] at hRecv
            injection hRecv with hid
            exact sameSubject hid
          · simp [bd, policy.expand.Policy.direct_visibility_loop.body,
              IteratorSliceIter.next_cons, bind_ok, hrec, hrSubj, hsubjTrue]
    have spec := Scan.any bd
      (fun a : store.Assignment => DirectVisibleBinding p c subject scope a) rfl step
      p.bindings.val
    obtain ⟨b, run, found⟩ := spec
    have loopEq : policy.expand.Policy.direct_visibility_loop
        (⟨p.bindings.val⟩ : Iter store.Assignment) p.roles p.bindings p.memberships
        p.boundaries p.visible_parents p.ceilings p.as_written_types c subject scope =
        .ok b := by
      simpa [policy.expand.Policy.direct_visibility_loop] using run
    have full : policy.expand.Policy.direct_visibility p c subject scope = .ok b := by
      simp only [policy.expand.Policy.direct_visibility, hrootF, Bool.false_eq_true,
        ite_false, alloc.vec.Vec.deref_eq, iter_eq_ok, bind_ok]
      exact loopEq
    refine ⟨b, full, ?_⟩
    rw [found]
    constructor
    · intro h; exact .inr h
    · intro h
      rcases h with root' | hvis
      · exact (root root').elim
      · exact hvis


/-! ## Boundaries, private capability and read targets -/

def BelowBoundary (p : store.Policy) (key : name.Text) (scope : name.Name) : Prop :=
  ∃ boundary ∈ p.boundaries.val, boundary.key = key ∧ BelowPattern boundary.level scope

def PrivateCapable (p : store.Policy) (key : name.Text) (scope : name.Name) : Prop :=
  ∃ boundary ∈ p.boundaries.val, boundary.key = key ∧ Hierarchy.Reaches boundary.level scope

def StorePrivateRule (p : store.Policy) (key : name.Text) (scope : name.Name)
    (explicit : Bool) : Prop :=
  explicit = true ∨ BelowBoundary p key scope

private theorem store_private_rule_exact (p : store.Policy) (key : name.Text)
    (scope : name.Name) (explicit : Bool) :
    ∃ b, store.is_private_rule p key scope explicit = .ok b ∧
      (b = true ↔ StorePrivateRule p key scope explicit) := by
  by_cases isExplicit : explicit = true
  · refine ⟨true, ?_, ?_⟩
    · simp [store.is_private_rule, isExplicit]
    · simp [StorePrivateRule, isExplicit]
  · have exFalse : explicit = false := by
      cases explicit with
      | true => exact (isExplicit rfl).elim
      | false => rfl
    have spec := Scan.any (store.is_private_rule_loop.body key scope)
      (fun boundary : store.Boundary =>
        boundary.key = key ∧ BelowPattern boundary.level scope) rfl (by
        intro boundary rest
        have eq := Lookup.equal boundary.key key
        obtain ⟨b, hb, hspec⟩ := store_pattern_below_exact boundary.level scope
        by_cases keyEq : boundary.key = key
        · have htrueKey : name.Text.Insts.CoreCmpPartialEqText.eq boundary.key key =
              .ok true := by rw [eq]; simp [keyEq]
          by_cases below : BelowPattern boundary.level scope
          · have htrue : b = true := hspec.mpr below
            left
            refine ⟨⟨keyEq, below⟩, ?_⟩
            simp [store.is_private_rule_loop.body, IteratorSliceIter.next_cons,
              htrueKey, hb, htrue]
          · have hfalse : b = false := bool_false_eq hspec below
            right
            refine ⟨fun h => below h.2, ?_⟩
            simp [store.is_private_rule_loop.body, IteratorSliceIter.next_cons,
              htrueKey, hb, hfalse]
        · have hfalseKey : name.Text.Insts.CoreCmpPartialEqText.eq boundary.key key =
              .ok false := by
            rw [eq]
            have hdec : decide (boundary.key = key) = false :=
              decide_eq_false_iff_not.mpr keyEq
            simp [hdec]
          right
          refine ⟨fun h => keyEq h.1, ?_⟩
          simp [store.is_private_rule_loop.body, IteratorSliceIter.next_cons, hfalseKey])
      p.boundaries.val
    obtain ⟨b, run, found⟩ := spec
    refine ⟨b, ?_, ?_⟩
    · have full : store.is_private_rule p key scope explicit = .ok b := by
        simp only [store.is_private_rule, exFalse, Bool.false_eq_true, ite_false,
          alloc.vec.Vec.deref_eq, iter_eq_ok]
        have hloop : store.is_private_rule_loop
            (⟨p.boundaries.val⟩ : Iter store.Boundary) key scope = .ok b := by
          simpa [store.is_private_rule_loop] using run
        exact hloop
      exact full
    · rw [found]
      simp [StorePrivateRule, exFalse, BelowBoundary]

private theorem is_private_rule_for_key_exact (p : store.Policy) (key : name.Text)
    (scope : name.Name) (explicit : Bool) :
    ∃ b, policy.expand.Policy.is_private_rule_for_key p key scope explicit = .ok b ∧
      (b = true ↔ StorePrivateRule p key scope explicit) := by
  simpa [policy.expand.Policy.is_private_rule_for_key] using
    store_private_rule_exact p key scope explicit

private theorem below_boundary_exact (p : store.Policy) (key : name.Text)
    (scope : name.Name) :
    ∃ b, policy.expand.Policy.below_boundary p key scope = .ok b ∧
      (b = true ↔ BelowBoundary p key scope) := by
  have spec := Scan.any (policy.expand.Policy.below_boundary_loop.body key scope)
    (fun boundary : store.Boundary =>
      boundary.key = key ∧ BelowPattern boundary.level scope) rfl (by
      intro boundary rest
      have eq := Lookup.equal boundary.key key
      obtain ⟨b, hb, hspec⟩ := below_pattern_exact boundary.level scope
      by_cases keyEq : boundary.key = key
      · have htrueKey : name.Text.Insts.CoreCmpPartialEqText.eq boundary.key key =
            .ok true := by rw [eq]; simp [keyEq]
        by_cases below : BelowPattern boundary.level scope
        · have htrue : b = true := hspec.mpr below
          left
          refine ⟨⟨keyEq, below⟩, ?_⟩
          simp [policy.expand.Policy.below_boundary_loop.body,
            IteratorSliceIter.next_cons, htrueKey, hb, htrue]
        · have hfalse : b = false := bool_false_eq hspec below
          right
          refine ⟨fun h => below h.2, ?_⟩
          simp [policy.expand.Policy.below_boundary_loop.body,
            IteratorSliceIter.next_cons, htrueKey, hb, hfalse]
      · have hfalseKey : name.Text.Insts.CoreCmpPartialEqText.eq boundary.key key =
            .ok false := by
          rw [eq]
          have hdec : decide (boundary.key = key) = false :=
            decide_eq_false_iff_not.mpr keyEq
          simp [hdec]
        right
        refine ⟨fun h => keyEq h.1, ?_⟩
        simp [policy.expand.Policy.below_boundary_loop.body,
          IteratorSliceIter.next_cons, hfalseKey]) p.boundaries.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, ?_⟩
  · simpa [policy.expand.Policy.below_boundary,
      policy.expand.Policy.below_boundary_loop, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok] using run
  · simpa [BelowBoundary] using found

private theorem private_capable_exact (p : store.Policy) (key : name.Text)
    (scope : name.Name) :
    ∃ b, policy.expand.Policy.private_capable p key scope = .ok b ∧
      (b = true ↔ PrivateCapable p key scope) := by
  have spec := Scan.any (policy.expand.Policy.private_capable_loop.body key scope)
    (fun boundary : store.Boundary =>
      boundary.key = key ∧ Hierarchy.Reaches boundary.level scope) rfl (by
      intro boundary rest
      have eq := Lookup.equal boundary.key key
      obtain ⟨b, hb, hspec⟩ := covered_by_pattern_exact boundary.level scope
      by_cases keyEq : boundary.key = key
      · have htrueKey : name.Text.Insts.CoreCmpPartialEqText.eq boundary.key key =
            .ok true := by rw [eq]; simp [keyEq]
        by_cases cover : Hierarchy.Reaches boundary.level scope
        · have htrue : b = true := hspec.mpr cover
          left
          refine ⟨⟨keyEq, cover⟩, ?_⟩
          simp [policy.expand.Policy.private_capable_loop.body,
            IteratorSliceIter.next_cons, htrueKey, hb, htrue]
        · have hfalse : b = false := bool_false_eq hspec cover
          right
          refine ⟨fun h => cover h.2, ?_⟩
          simp [policy.expand.Policy.private_capable_loop.body,
            IteratorSliceIter.next_cons, htrueKey, hb, hfalse]
      · have hfalseKey : name.Text.Insts.CoreCmpPartialEqText.eq boundary.key key =
            .ok false := by
          rw [eq]
          have hdec : decide (boundary.key = key) = false :=
            decide_eq_false_iff_not.mpr keyEq
          simp [hdec]
        right
        refine ⟨fun h => keyEq h.1, ?_⟩
        simp [policy.expand.Policy.private_capable_loop.body,
          IteratorSliceIter.next_cons, hfalseKey]) p.boundaries.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, ?_⟩
  · simpa [policy.expand.Policy.private_capable,
      policy.expand.Policy.private_capable_loop, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok] using run
  · simpa [PrivateCapable] using found

def parentName (value : name.Name) : name.Name :=
  ⟨⟨value.segments.val.take
      (value.segments.val.length - (if value.segments.val.length % 2 = 0 then 2 else 1)),
    Nat.lt_of_le_of_lt (by rw [List.length_take]; exact Nat.min_le_right ..)
      value.segments.bound⟩⟩

private theorem parent_name_exact (value : name.Name) :
    name.Name.parent value = .ok (parentName value) := by
  simpa [parentName] using AuthzProof.nameParent value

def readRoot : name.Name := ⟨⟨[], by decide⟩⟩

def readTarget (requirement : descriptor.Requirement) (candidate : name.Name) : name.Name :=
  match requirement.binding.target with
  | .Root => readRoot
  | .Resource _ => candidate
  | .Parent _ => parentName candidate
  | .ParentOf _ => parentName candidate

private theorem read_target_exact (requirement : descriptor.Requirement)
    (candidate : name.Name) :
    policy.expand.Policy.read_target requirement candidate = .ok (readTarget requirement candidate) := by
  unfold policy.expand.Policy.read_target
  cases htarget : requirement.binding.target with
  | Root =>
    simpa [readTarget, htarget, readRoot, alloc.vec.Vec.new] using AuthzProof.nameRoot
  | Resource field =>
    simpa [readTarget, htarget] using AuthzProof.nameClone candidate
  | Parent text =>
    simpa [readTarget, htarget] using parent_name_exact candidate
  | ParentOf text =>
    simpa [readTarget, htarget] using parent_name_exact candidate


def GrantRequirementPermit (p : store.Policy) (a : store.Assignment) (key : descriptor.Key)
    (candidate target : name.Name) (visible_prefixes : List name.Name) : Prop :=
  Covers a.grant.scope target ∧
    Selected p a.grant key.permission ∧
    a.grant.effect ≠ .Forbid ∧
    a.grant.private = false ∧
    a.grant.predicate = none ∧
    a.grant.may_error = false ∧
    ¬ BelowBoundary p key.permission.key a.grant.scope ∧
    match a.recipient with
    | .Subject _ => True
    | .Group _ =>
        Covers a.grant.scope candidate ∧ a.grant.scope ≠ candidate ∧
          a.grant.scope ∈ visible_prefixes

private theorem grant_requirement_permit_exact (p : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (a : store.Assignment)
    (key : descriptor.Key) (candidate target : name.Name) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.grant_requirement_permit p catalog subject a key candidate target
        visible_prefixes = .ok b ∧
      (b = true ↔ GrantRequirementPermit p a key candidate target visible_prefixes.val) := by
  obtain ⟨cCover, hCover, hCoverSpec⟩ := prefixTest a.grant.scope target
  obtain ⟨mB, hMatch, hMatchSpec⟩ := Selection.grant p a.grant key.permission
  obtain ⟨eB, hEff, hEffSpec⟩ := Selectors.effect_eq a.grant.effect .Forbid
  obtain ⟨pB, hPrivRule, hPrivRuleSpec⟩ :=
    is_private_rule_for_key_exact p key.permission.key a.grant.scope false
  obtain ⟨sB, hStrict, hStrictSpec⟩ := strict_descendant_exact a.grant.scope candidate
  obtain ⟨nB, hContains, hContainsSpec⟩ :=
    contains_name_exact visible_prefixes a.grant.scope
  have hPrivRuleSpec' : pB = true ↔ BelowBoundary p key.permission.key a.grant.scope := by
    rw [hPrivRuleSpec]
    simp [StorePrivateRule]
  by_cases cover : Covers a.grant.scope target
  · have cCoverT : cCover = true := hCoverSpec.mpr cover
    by_cases matched : Selected p a.grant key.permission
    · have mBT : mB = true := hMatchSpec.mpr matched
      by_cases forbid : a.grant.effect = .Forbid
      · have eBT : eB = true := hEffSpec.mpr forbid
        refine ⟨false, ?_, ?_⟩
        · simp [policy.expand.Policy.grant_requirement_permit, hCover, cCoverT,
            hMatch, mBT, hEff, eBT]
        · constructor
          · intro h; cases h
          · intro h; exact (h.2.2.1 forbid).elim
      · have eBF : eB = false := bool_false_eq hEffSpec forbid
        by_cases priv : a.grant.private = true
        · refine ⟨false, ?_, ?_⟩
          · simp [policy.expand.Policy.grant_requirement_permit, hCover, cCoverT,
              hMatch, mBT, hEff, eBF, priv]
          · constructor
            · intro h; cases h
            · intro h
              have hp : a.grant.private = false := h.2.2.2.1
              rw [priv] at hp; cases hp
        · have privFalse : a.grant.private = false := by
            cases h : a.grant.private with
            | true => exact (priv h).elim
            | false => rfl
          by_cases predNone : a.grant.predicate = none
          · have isSomeFalse : core.option.Option.is_some a.grant.predicate = false := by
              rw [predNone]; rfl
            by_cases mayErr : a.grant.may_error = true
            · refine ⟨false, ?_, ?_⟩
              · simp [policy.expand.Policy.grant_requirement_permit, hCover, cCoverT,
                  hMatch, mBT, hEff, eBF, privFalse, isSomeFalse, mayErr]
              · constructor
                · intro h; cases h
                · intro h
                  have hm : a.grant.may_error = false := h.2.2.2.2.2.1
                  rw [mayErr] at hm; cases hm
            · have mayFalse : a.grant.may_error = false := by
                cases h : a.grant.may_error with
                | true => exact (mayErr h).elim
                | false => rfl
              by_cases belowB : BelowBoundary p key.permission.key a.grant.scope
              · have pBT : pB = true := hPrivRuleSpec'.mpr belowB
                refine ⟨false, ?_, ?_⟩
                · simp [policy.expand.Policy.grant_requirement_permit, hCover, cCoverT,
                    hMatch, mBT, hEff, eBF, privFalse, isSomeFalse, mayFalse,
                    hPrivRule, pBT]
                · constructor
                  · intro h; cases h
                  · intro h; exact (h.2.2.2.2.2.2.1 belowB).elim
              · have pBF : pB = false := bool_false_eq hPrivRuleSpec' belowB
                cases hrec : a.recipient with
                | Subject id =>
                  refine ⟨true, ?_, ?_⟩
                  · simp [policy.expand.Policy.grant_requirement_permit, hCover, cCoverT,
                      hMatch, mBT, hEff, eBF, privFalse, isSomeFalse, mayFalse,
                      hPrivRule, pBF, hrec]
                  · constructor
                    · intro _
                      have hGRP : GrantRequirementPermit p a key candidate target visible_prefixes.val := by
                        unfold GrantRequirementPermit
                        rw [hrec]
                        exact ⟨cover, matched, forbid, privFalse, predNone, mayFalse,
                          belowB, trivial⟩
                      simpa using hGRP
                    · intro _; rfl
                | Group group =>
                  by_cases strict : Covers a.grant.scope candidate ∧
                      a.grant.scope ≠ candidate
                  · have sBT : sB = true := hStrictSpec.mpr strict
                    by_cases contains : a.grant.scope ∈ visible_prefixes.val
                    · have nBT : nB = true := hContainsSpec.mpr contains
                      refine ⟨true, ?_, ?_⟩
                      · simp [policy.expand.Policy.grant_requirement_permit, hCover,
                          cCoverT, hMatch, mBT, hEff, eBF, privFalse, isSomeFalse,
                          mayFalse, hPrivRule, pBF, hrec, hStrict, sBT, hContains, nBT]
                      · constructor
                        · intro _
                          have hGRP : GrantRequirementPermit p a key candidate target
                              visible_prefixes.val := by
                            unfold GrantRequirementPermit
                            rw [hrec]
                            exact ⟨cover, matched, forbid, privFalse, predNone, mayFalse,
                              belowB, strict.1, strict.2, contains⟩
                          simpa using hGRP
                        · intro _; rfl
                    · have nBF : nB = false := bool_false_eq hContainsSpec contains
                      refine ⟨false, ?_, ?_⟩
                      · simp [policy.expand.Policy.grant_requirement_permit, hCover,
                          cCoverT, hMatch, mBT, hEff, eBF, privFalse, isSomeFalse,
                          mayFalse, hPrivRule, pBF, hrec, hStrict, sBT, hContains, nBF]
                      · constructor
                        · intro h; cases h
                        · intro h
                          simp only [GrantRequirementPermit, hrec] at h
                          exact (contains h.2.2.2.2.2.2.2.2.2).elim
                  · have sBF : sB = false := bool_false_eq hStrictSpec strict
                    refine ⟨false, ?_, ?_⟩
                    · simp [policy.expand.Policy.grant_requirement_permit, hCover, cCoverT,
                        hMatch, mBT, hEff, eBF, privFalse, isSomeFalse, mayFalse,
                        hPrivRule, pBF, hrec, hStrict, sBF]
                    · constructor
                      · intro h; cases h
                      · intro h
                        simp only [GrantRequirementPermit, hrec] at h
                        exact (strict ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩).elim
          · cases hpred : a.grant.predicate with
            | none => exact (predNone hpred).elim
            | some pred =>
              have isSomeTrue : core.option.Option.is_some a.grant.predicate = true := by
                rw [hpred]; rfl
              refine ⟨false, ?_, ?_⟩
              · simp [policy.expand.Policy.grant_requirement_permit, hCover, cCoverT,
                  hMatch, mBT, hEff, eBF, privFalse, isSomeTrue]
              · constructor
                · intro h; cases h
                · intro h
                  have hpn : a.grant.predicate = none := h.2.2.2.2.1
                  rw [hpred] at hpn; cases hpn
    · have mBF : mB = false := bool_false_eq hMatchSpec matched
      refine ⟨false, ?_, ?_⟩
      · simp [policy.expand.Policy.grant_requirement_permit, hCover, cCoverT,
          hMatch, mBF]
      · constructor
        · intro h; cases h
        · intro h; exact (matched h.2.1).elim
  · have cCoverF : cCover = false := bool_false_eq hCoverSpec cover
    refine ⟨false, ?_, ?_⟩
    · simp [policy.expand.Policy.grant_requirement_permit, hCover, cCoverF]
    · constructor
      · intro h; cases h
      · intro h; exact (cover h.1).elim

/-! ## Requirement readability -/

private theorem group_contains_exact (p : store.Policy) (group subject : name.Text) :
    ∃ b, policy.expand.Policy.group_contains p group subject = .ok b ∧
      (b = true ↔ ∃ link ∈ p.memberships.val,
        link.group = group ∧ link.subject = subject) := by
  have spec := Scan.any (policy.expand.Policy.group_contains_loop.body group subject)
    (fun link : store.Membership => link.group = group ∧ link.subject = subject) rfl (by
    intro link rest
    have eqG := Lookup.equal link.group group
    have eqS := Lookup.equal link.subject subject
    by_cases sameG : link.group = group
    · have htrueG : name.Text.Insts.CoreCmpPartialEqText.eq link.group group = .ok true := by
        rw [eqG]; simp [sameG]
      by_cases sameS : link.subject = subject
      · have htrueS : name.Text.Insts.CoreCmpPartialEqText.eq link.subject subject = .ok true := by
          rw [eqS]; simp [sameS]
        left
        refine ⟨⟨sameG, sameS⟩, ?_⟩
        simp [policy.expand.Policy.group_contains_loop.body,
          IteratorSliceIter.next_cons, htrueG, htrueS]
      · have hfalseS : name.Text.Insts.CoreCmpPartialEqText.eq link.subject subject = .ok false := by
          rw [eqS]
          have hdec : decide (link.subject = subject) = false :=
            decide_eq_false_iff_not.mpr sameS
          simp [hdec]
        right
        refine ⟨fun h => sameS h.2, ?_⟩
        simp [policy.expand.Policy.group_contains_loop.body,
          IteratorSliceIter.next_cons, htrueG, hfalseS]
    · have hfalseG : name.Text.Insts.CoreCmpPartialEqText.eq link.group group = .ok false := by
        rw [eqG]
        have hdec : decide (link.group = group) = false :=
          decide_eq_false_iff_not.mpr sameG
        simp [hdec]
      right
      refine ⟨fun h => sameG h.1, ?_⟩
      simp [policy.expand.Policy.group_contains_loop.body,
        IteratorSliceIter.next_cons, hfalseG]) p.memberships.val
  obtain ⟨b, run, found⟩ := spec
  refine ⟨b, ?_, found⟩
  simpa [policy.expand.Policy.group_contains, policy.expand.Policy.group_contains_loop,
    alloc.vec.Vec.deref_eq, iter_eq_ok, bind_ok] using run

private theorem subject_member_exact (p : store.Policy) (subject : name.Text)
    (recipient : store.Recipient) :
    ∃ b, policy.expand.Policy.subject_member p subject recipient = .ok b ∧
      (b = true ↔ Assignments.Member p subject recipient) := by
  cases recipient with
  | Subject id =>
    have eq := Lookup.equal id subject
    refine ⟨decide (id = subject), ?_, ?_⟩
    · simp [policy.expand.Policy.subject_member, eq]
    · simp [Assignments.Member]
  | Group group =>
    simpa [policy.expand.Policy.subject_member, Assignments.Member] using
      group_contains_exact p group subject

def RelevantForbid (p : store.Policy) (subject : name.Text) (target : name.Name)
    (key : descriptor.Key) (a : store.Assignment) : Prop :=
  Assignments.Member p subject a.recipient ∧ Covers a.grant.scope target ∧
    Selected p a.grant key.permission ∧ a.grant.effect = .Forbid

def RelevantPermit (p : store.Policy) (subject : name.Text) (candidate target : name.Name)
    (key : descriptor.Key) (visible_prefixes : List name.Name)
    (a : store.Assignment) : Prop :=
  Assignments.Member p subject a.recipient ∧
    GrantRequirementPermit p a key candidate target visible_prefixes

def RequirementReadable (p : store.Policy) (subject : name.Text)
    (candidate target : name.Name) (key : descriptor.Key)
    (visible_prefixes : List name.Name) : Prop :=
  (∀ a ∈ p.bindings.val, ¬ RelevantForbid p subject target key a) ∧
    ∃ a ∈ p.bindings.val, RelevantPermit p subject candidate target key visible_prefixes a

private theorem no_forbid_cons (p : store.Policy) (subject : name.Text)
    (target : name.Name) (key : descriptor.Key) (a : store.Assignment)
    (rest : List store.Assignment) :
    (∀ x ∈ a :: rest, ¬ RelevantForbid p subject target key x) ↔
      ¬ RelevantForbid p subject target key a ∧
        (∀ x ∈ rest, ¬ RelevantForbid p subject target key x) := by
  constructor
  · intro h
    exact ⟨h a List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  · rintro ⟨head, tail⟩ x hx
    rcases List.mem_cons.mp hx with rfl | htail
    · exact head
    · exact tail x htail

private theorem permit_cons_of_not_head (p : store.Policy) (subject : name.Text)
    (candidate target : name.Name) (key : descriptor.Key)
    (visible_prefixes : List name.Name) (a : store.Assignment)
    (rest : List store.Assignment) (nhead : ¬ RelevantPermit p subject candidate target
      key visible_prefixes a) :
    (∃ x ∈ a :: rest, RelevantPermit p subject candidate target key visible_prefixes x) ↔
      ∃ x ∈ rest, RelevantPermit p subject candidate target key visible_prefixes x := by
  constructor
  · rintro ⟨x, hx, hprop⟩
    rcases List.mem_cons.mp hx with rfl | htail
    · exact (nhead hprop).elim
    · exact ⟨x, htail, hprop⟩
  · rintro ⟨x, hx, hprop⟩
    exact ⟨x, List.mem_cons_of_mem _ hx, hprop⟩

private theorem requirement_readable_loop_runs (p : store.Policy)
    (catalog : descriptor.Catalog) (subject : name.Text) (candidate target : name.Name)
    (key : descriptor.Key) (visible_prefixes : Slice name.Name) :
    ∀ (xs : List store.Assignment) (start : Bool),
      ∃ n b, n ≤ xs.length + 1 ∧
        Runs (fun st : Iter store.Assignment × Bool =>
          policy.expand.Policy.requirement_readable_loop.body p.roles p.bindings
            p.memberships p.boundaries p.visible_parents p.ceilings p.as_written_types
            catalog subject candidate target key visible_prefixes st.1 st.2)
          ((⟨xs⟩ : Iter store.Assignment), start) n (.ok b) ∧
        (b = true ↔
          (∀ a ∈ xs, ¬ RelevantForbid p subject target key a) ∧
            (start = true ∨ ∃ a ∈ xs,
              RelevantPermit p subject candidate target key visible_prefixes.val a)) := by
  intro xs
  induction xs with
  | nil =>
    intro start
    refine ⟨1, start, Nat.le_refl _, .done ?_, ?_⟩
    · simp [policy.expand.Policy.requirement_readable_loop.body]
    · simp
  | cons a rest ih =>
    intro start
    have hpol : (⟨p.roles, p.bindings, p.memberships, p.boundaries,
        p.visible_parents, p.ceilings, p.as_written_types⟩ : store.Policy) = p := rfl
    obtain ⟨mB, hMember, hMemberSpec⟩ := subject_member_exact p subject a.recipient
    obtain ⟨cB, hCover, hCoverSpec⟩ := prefixTest a.grant.scope target
    obtain ⟨sB, hMatch, hMatchSpec⟩ := Selection.grant p a.grant key.permission
    obtain ⟨eB, hEff, hEffSpec⟩ := Selectors.effect_eq a.grant.effect .Forbid
    obtain ⟨gB, hGrant, hGrantSpec⟩ :=
      grant_requirement_permit_exact p catalog subject a key candidate target visible_prefixes
    by_cases member : Assignments.Member p subject a.recipient
    · have mBT : mB = true := hMemberSpec.mpr member
      by_cases cover : Covers a.grant.scope target
      · have cBT : cB = true := hCoverSpec.mpr cover
        by_cases matched : Selected p a.grant key.permission
        · have sBT : sB = true := hMatchSpec.mpr matched
          by_cases forbid : a.grant.effect = .Forbid
          · have eBT : eB = true := hEffSpec.mpr forbid
            refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
            · simp only [policy.expand.Policy.requirement_readable_loop.body,
                IteratorSliceIter.next_cons, bind_ok, hpol, hMember, mBT,
                hCover, cBT, hMatch, sBT, hEff, eBT, ite_true]
            · constructor
              · intro h; cases h
              · intro hh
                exact (hh.1 a List.mem_cons_self
                  ⟨member, cover, matched, forbid⟩).elim
          · have eBF : eB = false := bool_false_eq hEffSpec forbid
            by_cases gp : GrantRequirementPermit p a key candidate target visible_prefixes.val
            · have gBT : gB = true := hGrantSpec.mpr gp
              obtain ⟨n, b, bound, run, spec⟩ := ih true
              refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
              · simp only [policy.expand.Policy.requirement_readable_loop.body,
                  IteratorSliceIter.next_cons, bind_ok, hpol, hMember, mBT,
                  hCover, cBT, hMatch, sBT, hEff, eBF, Bool.false_eq_true, ite_false,
                  hGrant, gBT, ite_true]
              · rw [spec]
                have hnoForbidA : ¬ RelevantForbid p subject target key a := by
                  rintro ⟨_, _, _, hEffForbid⟩; exact forbid hEffForbid
                have hpermitA : RelevantPermit p subject candidate target key visible_prefixes.val a :=
                  ⟨member, gp⟩
                rw [no_forbid_cons]
                constructor
                · intro h
                  refine ⟨⟨hnoForbidA, h.1⟩, Or.inr ⟨a, List.mem_cons_self, hpermitA⟩⟩
                · intro h
                  refine ⟨h.1.2, Or.inl rfl⟩
            · have gBF : gB = false := bool_false_eq hGrantSpec gp
              obtain ⟨n, b, bound, run, spec⟩ := ih start
              refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
              · simp only [policy.expand.Policy.requirement_readable_loop.body,
                  IteratorSliceIter.next_cons, bind_ok, hpol, hMember, mBT,
                  hCover, cBT, hMatch, sBT, hEff, eBF, Bool.false_eq_true, ite_false,
                  hGrant, gBF, Bool.false_eq_true, ite_false, ite_true]
              · rw [spec]
                have hnoForbidA : ¬ RelevantForbid p subject target key a := by
                  rintro ⟨_, _, _, hEffForbid⟩; exact forbid hEffForbid
                have npermitA : ¬ RelevantPermit p subject candidate target key visible_prefixes.val a := by
                  rintro ⟨_, hgp⟩; exact gp hgp
                rw [no_forbid_cons, permit_cons_of_not_head p subject candidate target key
                  visible_prefixes.val a rest npermitA]
                constructor
                · intro h
                  exact ⟨⟨hnoForbidA, h.1⟩, h.2⟩
                · intro h
                  exact ⟨h.1.2, h.2⟩
        · have sBF : sB = false := bool_false_eq hMatchSpec matched
          obtain ⟨n, b, bound, run, spec⟩ := ih start
          refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
          · simp only [policy.expand.Policy.requirement_readable_loop.body,
              IteratorSliceIter.next_cons, bind_ok, hpol, hMember, mBT,
              hCover, cBT, hMatch, sBF, Bool.false_eq_true, ite_false, ite_true]
          · rw [spec]
            have hnoForbidA : ¬ RelevantForbid p subject target key a := by
              rintro ⟨_, _, hsel, _⟩; exact matched hsel
            have npermitA : ¬ RelevantPermit p subject candidate target key visible_prefixes.val
                a := by
              rintro ⟨_, hgp⟩; exact matched hgp.2.1
            rw [no_forbid_cons, permit_cons_of_not_head p subject candidate target key
              visible_prefixes.val a rest npermitA]
            constructor
            · intro h
              exact ⟨⟨hnoForbidA, h.1⟩, h.2⟩
            · intro h
              exact ⟨h.1.2, h.2⟩
      · have cBF : cB = false := bool_false_eq hCoverSpec cover
        obtain ⟨n, b, bound, run, spec⟩ := ih start
        refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
        · simp only [policy.expand.Policy.requirement_readable_loop.body,
            IteratorSliceIter.next_cons, bind_ok, hpol, hMember, mBT,
            hCover, cBF, Bool.false_eq_true, ite_false, ite_true]
        · rw [spec]
          have hnoForbidA : ¬ RelevantForbid p subject target key a := by
            rintro ⟨_, hcov, _, _⟩; exact cover hcov
          have npermitA : ¬ RelevantPermit p subject candidate target key visible_prefixes.val
              a := by
            rintro ⟨_, hgp⟩; exact cover hgp.1
          rw [no_forbid_cons, permit_cons_of_not_head p subject candidate target key
            visible_prefixes.val a rest npermitA]
          constructor
          · intro h
            exact ⟨⟨hnoForbidA, h.1⟩, h.2⟩
          · intro h
            exact ⟨h.1.2, h.2⟩
    · have mBF : mB = false := bool_false_eq hMemberSpec member
      obtain ⟨n, b, bound, run, spec⟩ := ih start
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simp only [policy.expand.Policy.requirement_readable_loop.body,
          IteratorSliceIter.next_cons, bind_ok, hpol, hMember, mBF,
          Bool.false_eq_true, ite_false]
      · rw [spec]
        have hnoForbidA : ¬ RelevantForbid p subject target key a := by
          rintro ⟨hm, _, _, _⟩; exact member hm
        have npermitA : ¬ RelevantPermit p subject candidate target key visible_prefixes.val
            a := by
          rintro ⟨hm, _⟩; exact member hm
        rw [no_forbid_cons, permit_cons_of_not_head p subject candidate target key
          visible_prefixes.val a rest npermitA]
        constructor
        · intro h
          exact ⟨⟨hnoForbidA, h.1⟩, h.2⟩
        · intro h
          exact ⟨h.1.2, h.2⟩

private theorem requirement_readable_exact (p : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (candidate target : name.Name) (key : descriptor.Key)
    (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.requirement_readable p catalog subject candidate target key
        visible_prefixes = .ok b ∧
      (b = true ↔ RequirementReadable p subject candidate target key visible_prefixes.val) := by
  obtain ⟨n, b, bound, run, spec⟩ :=
    requirement_readable_loop_runs p catalog subject candidate target key visible_prefixes
      p.bindings.val false
  have loopEq : policy.expand.Policy.requirement_readable_loop
      (⟨p.bindings.val⟩ : Iter store.Assignment) p.roles p.bindings p.memberships
      p.boundaries p.visible_parents p.ceilings p.as_written_types catalog subject
      candidate target key visible_prefixes false = .ok b := by
    unfold policy.expand.Policy.requirement_readable_loop loop
    have steps : n ≤ LoopBound.steps
        (((⟨p.bindings.val⟩ : Iter store.Assignment), false)) := by
      show n ≤ p.bindings.val.length + 1
      exact bound
    exact run.iterate_eq steps
  have full : policy.expand.Policy.requirement_readable p catalog subject candidate target
      key visible_prefixes = .ok b := by
    simp only [policy.expand.Policy.requirement_readable, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok]
    exact loopEq
  refine ⟨b, full, ?_⟩
  rw [spec]
  simp only [Bool.false_eq_true, false_or]
  rfl


/-! ## Requirement and method read observation -/

def MethodRequirementOK (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text)
    (candidate : name.Name) (visible_prefixes : List name.Name)
    (req : descriptor.Requirement) : Prop :=
  req.condition = none ∧
    ∃ key : descriptor.Key,
      Scan.First (fun k : descriptor.Key => k.permission.key = req.permission.key)
        c.keys.val key ∧
      BindingMatchesTarget req.binding (readTarget req candidate) ∧
      RequirementReadable p subject candidate (readTarget req candidate) key visible_prefixes

def MethodObservesRead (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text)
    (candidate : name.Name) (method : descriptor.Method)
    (visible_prefixes : List name.Name) : Prop :=
  method.requirements.val ≠ [] ∧
    ∀ req ∈ method.requirements.val,
      MethodRequirementOK p c subject candidate visible_prefixes req

private theorem vec_is_empty_exact {α : Type} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.is_empty v = .ok (decide (v.val = [])) := by
  change Result.ok v.val.isEmpty = .ok (decide (v.val = []))
  cases v.val <;> rfl

private theorem method_observes_read_exact (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (candidate : name.Name) (method : descriptor.Method)
    (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.method_observes_read p c subject candidate method
        visible_prefixes = .ok b ∧
      (b = true ↔ MethodObservesRead p c subject candidate method visible_prefixes.val) := by
  have hempty := vec_is_empty_exact method.requirements
  by_cases empty : method.requirements.val = []
  · have htrue : decide (method.requirements.val = []) = true := by simp [empty]
    refine ⟨false, ?_, ?_⟩
    · simp [policy.expand.Policy.method_observes_read, hempty, htrue]
    · constructor
      · intro h; cases h
      · intro h; exact (h.1 empty).elim
  · have hfalse : decide (method.requirements.val = []) = false := by
      rw [decide_eq_false_iff_not]; exact empty
    have spec := Scan.all (policy.expand.Policy.method_observes_read_loop.body p c subject
        candidate visible_prefixes)
      (fun req : descriptor.Requirement =>
        MethodRequirementOK p c subject candidate visible_prefixes.val req) rfl (by
      intro req rest
      have hcond := core.option.Option.is_some req.condition
      by_cases condSome : req.condition = none
      · have condFalse : core.option.Option.is_some req.condition = false := by
          rw [condSome]; rfl
        obtain ⟨o, hlookup, hlookupSpec⟩ := lookup_key_exact c req.permission.key
        cases o with
        | none =>
          have noFirst : ¬ ∃ key : descriptor.Key,
              Scan.First (fun k : descriptor.Key =>
                k.permission.key = req.permission.key) c.keys.val key := by
            rintro ⟨key, first⟩
            exact hlookupSpec key first.mem first.1
          have nprop : ¬ MethodRequirementOK p c subject candidate visible_prefixes.val req := by
            rintro ⟨_, key, first, _, _⟩
            exact noFirst ⟨key, first⟩
          left
          refine ⟨nprop, ?_⟩
          simp [policy.expand.Policy.method_observes_read_loop.body,
            IteratorSliceIter.next_cons, condFalse, hlookup]
        | some key =>
          have first : Scan.First (fun k : descriptor.Key =>
              k.permission.key = req.permission.key) c.keys.val key := hlookupSpec
          have htarget := read_target_exact req candidate
          obtain ⟨tb, hbind, hbindSpec⟩ :=
            binding_matches_target_exact req.binding (readTarget req candidate)
          by_cases bindOK : BindingMatchesTarget req.binding (readTarget req candidate)
          · have tbTrue : tb = true := hbindSpec.mpr bindOK
            obtain ⟨rb, hreadable, hreadableSpec⟩ :=
              requirement_readable_exact p c subject candidate (readTarget req candidate)
                key visible_prefixes
            by_cases readOK : RequirementReadable p subject candidate
                (readTarget req candidate) key visible_prefixes.val
            · have rbTrue : rb = true := hreadableSpec.mpr readOK
              have prop : MethodRequirementOK p c subject candidate visible_prefixes.val req :=
                ⟨condSome, key, first, bindOK, readOK⟩
              right
              refine ⟨prop, ?_⟩
              simp [policy.expand.Policy.method_observes_read_loop.body,
                IteratorSliceIter.next_cons, condFalse, hlookup, htarget, hbind,
                tbTrue, hreadable, rbTrue]
            · have rbFalse : rb = false := bool_false_eq hreadableSpec readOK
              have nprop : ¬ MethodRequirementOK p c subject candidate visible_prefixes.val req := by
                rintro ⟨_, key', first', bind', read'⟩
                have eq := first'.unique first
                subst key'
                exact readOK read'
              left
              refine ⟨nprop, ?_⟩
              simp [policy.expand.Policy.method_observes_read_loop.body,
                IteratorSliceIter.next_cons, condFalse, hlookup, htarget, hbind,
                tbTrue, hreadable, rbFalse]
          · have tbFalse : tb = false := bool_false_eq hbindSpec bindOK
            have nprop : ¬ MethodRequirementOK p c subject candidate visible_prefixes.val req := by
              rintro ⟨_, key', first', bind', _⟩
              have eq := first'.unique first
              subst key'
              exact bindOK bind'
            left
            refine ⟨nprop, ?_⟩
            simp [policy.expand.Policy.method_observes_read_loop.body,
              IteratorSliceIter.next_cons, condFalse, hlookup, htarget, hbind, tbFalse]
      · cases hc : req.condition with
        | none => exact (condSome hc).elim
        | some val =>
          have condTrue : core.option.Option.is_some req.condition = true := by
            rw [hc]; rfl
          have nprop : ¬ MethodRequirementOK p c subject candidate visible_prefixes.val req := by
            rintro ⟨hcondNone, _⟩
            rw [hc] at hcondNone; cases hcondNone
          left
          refine ⟨nprop, ?_⟩
          simp [policy.expand.Policy.method_observes_read_loop.body,
            IteratorSliceIter.next_cons, condTrue]) method.requirements.val
    obtain ⟨b, run, found⟩ := spec
    have loopEq : policy.expand.Policy.method_observes_read_loop
        (⟨method.requirements.val⟩ : Iter descriptor.Requirement) p c subject candidate
        visible_prefixes = .ok b := by
      simpa [policy.expand.Policy.method_observes_read_loop] using run
    have full : policy.expand.Policy.method_observes_read p c subject candidate method
        visible_prefixes = .ok b := by
      simp only [policy.expand.Policy.method_observes_read, hempty, hfalse,
        Bool.false_eq_true, ite_false, alloc.vec.Vec.deref_eq, iter_eq_ok, bind_ok]
      exact loopEq
    refine ⟨b, full, ?_⟩
    rw [found]
    constructor
    · intro h
      exact ⟨empty, h⟩
    · intro h
      exact h.2


def MethodReadCandidate (resourceType : name.Text) (operation : descriptor.Standard)
    (method : descriptor.Method) : Prop :=
  ∃ address : descriptor.Address,
    method.address = some address ∧
    address.operation = operation ∧
    address.resource_type = resourceType ∧
    method.disposition = .Requirements ∧
    method.item_filter = none ∧
    method.batch = none

def AnyReadMethodAllowed (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (candidate : name.Name) (resourceType : name.Text)
    (operation : descriptor.Standard) (visible_prefixes : List name.Name) : Prop :=
  ∃ method ∈ c.methods.val,
    MethodReadCandidate resourceType operation method ∧
      MethodObservesRead p c subject candidate method visible_prefixes

private theorem not_candidate_of (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (candidate : name.Name)
    (resourceType : name.Text) (operation : descriptor.Standard)
    (method : descriptor.Method)
    (h : ¬ MethodReadCandidate resourceType operation method) :
    ¬ (MethodReadCandidate resourceType operation method ∧
        MethodObservesRead p c subject candidate method visible_prefixes) :=
  fun hp => h hp.1

private theorem any_read_method_allowed_exact (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (candidate : name.Name) (resourceType : name.Text)
    (operation : descriptor.Standard) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.any_read_method_allowed p c subject candidate resourceType
        operation visible_prefixes = .ok b ∧
      (b = true ↔ AnyReadMethodAllowed p c subject candidate resourceType operation
        visible_prefixes.val) := by
  let P : descriptor.Method → Prop := fun method =>
    MethodReadCandidate resourceType operation method ∧
      MethodObservesRead p c subject candidate method visible_prefixes.val
  have spec := Scan.any
    (policy.expand.Policy.any_read_method_allowed_loop.body p c subject candidate
      resourceType operation visible_prefixes)
    P rfl (by
    intro method rest
    cases haddr : method.address with
    | none =>
      have ncand : ¬ MethodReadCandidate resourceType operation method := by
        simp only [MethodReadCandidate]
        rintro ⟨address, hsome, _⟩
        rw [haddr] at hsome; cases hsome
      right
      refine ⟨not_candidate_of p c subject candidate resourceType operation method ncand, ?_⟩
      simp [policy.expand.Policy.any_read_method_allowed_loop.body,
        IteratorSliceIter.next_cons, haddr]
    | some address =>
      obtain ⟨opR, hop, hopSpec⟩ :=
        standard_ne_exact address.operation operation
      by_cases sameOp : address.operation = operation
      · have opFalse : opR = false := bool_false_eq hopSpec (by
          intro h; exact h sameOp)
        obtain ⟨trR, htr, htrSpec⟩ := text_ne_exact address.resource_type resourceType
        by_cases sameType : address.resource_type = resourceType
        · have trFalse : trR = false := bool_false_eq htrSpec (by
            intro h; exact h sameType)
          cases hdisp : method.disposition with
          | Requirements =>
            by_cases filterNone : method.item_filter = none
            · have filterFalse : core.option.Option.is_some method.item_filter = false := by
                rw [filterNone]; rfl
              by_cases batchNone : method.batch = none
              · have batchFalse : core.option.Option.is_some method.batch = false := by
                  rw [batchNone]; rfl
                have hEq : ({ method with disposition := descriptor.Disposition.Requirements } :
                    descriptor.Method) = method := by
                  rw [← hdisp]
                rw [haddr] at hEq
                obtain ⟨mb, hObs, hObsSpec⟩ :=
                  method_observes_read_exact p c subject candidate method visible_prefixes
                have cand : MethodReadCandidate resourceType operation method := by
                  simp only [MethodReadCandidate]
                  exact ⟨address, haddr, sameOp, sameType, hdisp, filterNone, batchNone⟩
                by_cases obs : MethodObservesRead p c subject candidate method visible_prefixes.val
                · have mbTrue : mb = true := hObsSpec.mpr obs
                  left
                  refine ⟨⟨cand, obs⟩, ?_⟩
                  simp only [policy.expand.Policy.any_read_method_allowed_loop.body,
                    IteratorSliceIter.next_cons, bind_ok, haddr, hop, opFalse, htr,
                    trFalse, hdisp, filterFalse, batchFalse, ite_true, ite_false,
                    Bool.false_eq_true, hEq, hObs, mbTrue]
                · have mbFalse : mb = false := bool_false_eq hObsSpec obs
                  right
                  refine ⟨fun h => obs h.2, ?_⟩
                  simp only [policy.expand.Policy.any_read_method_allowed_loop.body,
                    IteratorSliceIter.next_cons, bind_ok, haddr, hop, opFalse, htr,
                    trFalse, hdisp, filterFalse, batchFalse, ite_true, ite_false,
                    Bool.false_eq_true, hEq, hObs, mbFalse]
              · cases hb : method.batch with
                | none => exact (batchNone hb).elim
                | some batch =>
                  have batchTrue : core.option.Option.is_some method.batch = true := by
                    rw [hb]; rfl
                  have ncand : ¬ MethodReadCandidate resourceType operation method := by
                    simp only [MethodReadCandidate]
                    rintro ⟨_, _, _, _, _, _, hbnone⟩
                    rw [hb] at hbnone; cases hbnone
                  right
                  refine ⟨not_candidate_of p c subject candidate resourceType operation method ncand, ?_⟩
                  simp [policy.expand.Policy.any_read_method_allowed_loop.body,
                    IteratorSliceIter.next_cons, haddr, hop, opFalse, htr, trFalse,
                    hdisp, filterFalse, batchTrue]
            · cases hf : method.item_filter with
              | none => exact (filterNone hf).elim
              | some filter =>
                have filterTrue : core.option.Option.is_some method.item_filter = true := by
                  rw [hf]; rfl
                have ncand : ¬ MethodReadCandidate resourceType operation method := by
                  simp only [MethodReadCandidate]
                  rintro ⟨_, _, _, _, _, hfnone, _⟩
                  rw [hf] at hfnone; cases hfnone
                right
                refine ⟨not_candidate_of p c subject candidate resourceType operation method ncand, ?_⟩
                simp [policy.expand.Policy.any_read_method_allowed_loop.body,
                  IteratorSliceIter.next_cons, haddr, hop, opFalse, htr, trFalse,
                  hdisp, filterTrue]
          | HandlerPolicy name =>
            have ncand : ¬ MethodReadCandidate resourceType operation method := by
              simp only [MethodReadCandidate]
              rintro ⟨_, _, _, _, hdispReq, _, _⟩
              rw [hdisp] at hdispReq; cases hdispReq
            right
            refine ⟨not_candidate_of p c subject candidate resourceType operation method ncand, ?_⟩
            simp [policy.expand.Policy.any_read_method_allowed_loop.body,
              IteratorSliceIter.next_cons, haddr, hop, opFalse, htr, trFalse, hdisp]
          | Unimplemented =>
            have ncand : ¬ MethodReadCandidate resourceType operation method := by
              simp only [MethodReadCandidate]
              rintro ⟨_, _, _, _, hdispReq, _, _⟩
              rw [hdisp] at hdispReq; cases hdispReq
            right
            refine ⟨not_candidate_of p c subject candidate resourceType operation method ncand, ?_⟩
            simp [policy.expand.Policy.any_read_method_allowed_loop.body,
              IteratorSliceIter.next_cons, haddr, hop, opFalse, htr, trFalse, hdisp]
          | Undeclared =>
            have ncand : ¬ MethodReadCandidate resourceType operation method := by
              simp only [MethodReadCandidate]
              rintro ⟨_, _, _, _, hdispReq, _, _⟩
              rw [hdisp] at hdispReq; cases hdispReq
            right
            refine ⟨not_candidate_of p c subject candidate resourceType operation method ncand, ?_⟩
            simp [policy.expand.Policy.any_read_method_allowed_loop.body,
              IteratorSliceIter.next_cons, haddr, hop, opFalse, htr, trFalse, hdisp]
        · have trTrue : trR = true := htrSpec.mpr (by intro h; exact sameType h)
          have ncand : ¬ MethodReadCandidate resourceType operation method := by
            simp only [MethodReadCandidate]
            rintro ⟨addr, hsome, _, htype, _, _, _⟩
            have haddrEq : addr = address :=
              Option.some.inj (hsome.symm.trans haddr)
            rw [haddrEq] at htype
            exact sameType htype
          right
          refine ⟨not_candidate_of p c subject candidate resourceType operation method ncand, ?_⟩
          simp [policy.expand.Policy.any_read_method_allowed_loop.body,
            IteratorSliceIter.next_cons, haddr, hop, opFalse, htr, trTrue]
      · have opTrue : opR = true := hopSpec.mpr (by intro h; exact sameOp h)
        have ncand : ¬ MethodReadCandidate resourceType operation method := by
          simp only [MethodReadCandidate]
          rintro ⟨addr, hsome, hopEq, _, _, _, _⟩
          have haddrEq : addr = address :=
            Option.some.inj (hsome.symm.trans haddr)
          rw [haddrEq] at hopEq
          exact sameOp hopEq
        right
        refine ⟨not_candidate_of p c subject candidate resourceType operation method ncand, ?_⟩
        simp [policy.expand.Policy.any_read_method_allowed_loop.body,
          IteratorSliceIter.next_cons, haddr, hop, opTrue]) c.methods.val
  obtain ⟨b, run, found⟩ := spec
  have methods : descriptor.Catalog.impl.methods c = .ok c.methods := rfl
  have loopEq : policy.expand.Policy.any_read_method_allowed_loop
      (⟨c.methods.val⟩ : Iter descriptor.Method) p c subject candidate resourceType
      operation visible_prefixes = .ok b := by
    simpa [policy.expand.Policy.any_read_method_allowed_loop] using run
  have full : policy.expand.Policy.any_read_method_allowed p c subject candidate
      resourceType operation visible_prefixes = .ok b := by
    simp only [policy.expand.Policy.any_read_method_allowed, methods, bind_ok,
      into_iter_eq_ok]
    exact loopEq
  refine ⟨b, full, ?_⟩
  simpa [AnyReadMethodAllowed, P] using found

def TypeReadAllowed (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text)
    (candidate : name.Name) (resourceType : name.Text)
    (visible_prefixes : List name.Name) : Prop :=
  AnyReadMethodAllowed p c subject candidate resourceType .Get visible_prefixes ∨
    AnyReadMethodAllowed p c subject candidate resourceType .List visible_prefixes

private theorem type_read_allowed_exact (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (candidate : name.Name) (resourceType : name.Text)
    (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.type_read_allowed p c subject candidate resourceType
        visible_prefixes = .ok b ∧
      (b = true ↔ TypeReadAllowed p c subject candidate resourceType visible_prefixes.val) := by
  obtain ⟨gb, hGet, hGetSpec⟩ :=
    any_read_method_allowed_exact p c subject candidate resourceType .Get visible_prefixes
  obtain ⟨lb, hList, hListSpec⟩ :=
    any_read_method_allowed_exact p c subject candidate resourceType .List visible_prefixes
  by_cases getOK : AnyReadMethodAllowed p c subject candidate resourceType .Get
      visible_prefixes.val
  · have gbTrue : gb = true := hGetSpec.mpr getOK
    refine ⟨true, ?_, ?_⟩
    · simp [policy.expand.Policy.type_read_allowed, hGet, gbTrue]
    · constructor
      · intro _; exact Or.inl getOK
      · intro _; rfl
  · have gbFalse : gb = false := bool_false_eq hGetSpec getOK
    refine ⟨lb, ?_, ?_⟩
    · simp [policy.expand.Policy.type_read_allowed, hGet, gbFalse, hList]
    · rw [hListSpec]
      constructor
      · intro h; exact Or.inr h
      · rintro (hget | hlist)
        · exact (getOK hget).elim
        · exact hlist

def ObservedRead (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text)
    (candidate : name.Name) (visible_prefixes : List name.Name) : Prop :=
  ∃ resource ∈ c.resources.val,
    (∃ pattern ∈ resource.patterns.val, Hierarchy.Binds pattern candidate) ∧
      TypeReadAllowed p c subject candidate resource.resource_type visible_prefixes

private theorem observed_read_exact (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (candidate : name.Name) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.observed_read p c subject candidate visible_prefixes = .ok b ∧
      (b = true ↔ ObservedRead p c subject candidate visible_prefixes.val) := by
  have spec := Scan.any (policy.expand.Policy.observed_read_loop.body p c.service
      c.resources c.methods c.keys c.schema subject candidate visible_prefixes)
    (fun resource : descriptor.Resource =>
      (∃ pattern ∈ resource.patterns.val, Hierarchy.Binds pattern candidate) ∧
        TypeReadAllowed p c subject candidate resource.resource_type visible_prefixes.val)
    rfl (by
    intro resource rest
    obtain ⟨mb, hMatch, hMatchSpec⟩ := resource_patterns_match_exact resource candidate
    by_cases matched : ∃ pattern ∈ resource.patterns.val, Hierarchy.Binds pattern candidate
    · have mbTrue : mb = true := hMatchSpec.mpr matched
      obtain ⟨tb, hType, hTypeSpec⟩ :=
        type_read_allowed_exact p c subject candidate resource.resource_type visible_prefixes
      have hcat : (⟨c.service, c.resources, c.methods, c.keys, c.schema⟩ :
          descriptor.Catalog) = c := rfl
      by_cases typeOK : TypeReadAllowed p c subject candidate resource.resource_type
          visible_prefixes.val
      · have tbTrue : tb = true := hTypeSpec.mpr typeOK
        left
        refine ⟨⟨matched, typeOK⟩, ?_⟩
        simp [policy.expand.Policy.observed_read_loop.body,
          IteratorSliceIter.next_cons, hMatch, mbTrue, hType, hcat, tbTrue]
      · have tbFalse : tb = false := bool_false_eq hTypeSpec typeOK
        right
        refine ⟨fun h => typeOK h.2, ?_⟩
        simp [policy.expand.Policy.observed_read_loop.body,
          IteratorSliceIter.next_cons, hMatch, mbTrue, hType, hcat, tbFalse]
    · have mbFalse : mb = false := bool_false_eq hMatchSpec matched
      right
      refine ⟨fun h => matched h.1, ?_⟩
      simp [policy.expand.Policy.observed_read_loop.body,
        IteratorSliceIter.next_cons, hMatch, mbFalse]) c.resources.val
  obtain ⟨b, run, found⟩ := spec
  have loopEq : policy.expand.Policy.observed_read_loop
      (⟨c.resources.val⟩ : Iter descriptor.Resource) p c.service c.resources c.methods
      c.keys c.schema subject candidate visible_prefixes = .ok b := by
    simpa [policy.expand.Policy.observed_read_loop] using run
  have full : policy.expand.Policy.observed_read p c subject candidate visible_prefixes =
      .ok b := by
    simp only [policy.expand.Policy.observed_read, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok]
    exact loopEq
  refine ⟨b, full, ?_⟩
  simpa [ObservedRead] using found


def truncateName (scope : name.Name) (depth : Nat) : name.Name :=
  ⟨⟨scope.segments.val.take depth,
    Nat.lt_of_le_of_lt (by rw [List.length_take]; exact Nat.min_le_right ..)
      scope.segments.bound⟩⟩

def VisibleStepList (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text)
    (scope : name.Name) (visible_prefixes : List name.Name) : Prop :=
  DirectVisibility p c subject scope ∨ DeclaredVisible p subject scope ∨
    (scope.segments.val ≠ [] ∧ Hierarchy.IsResource c scope ∧
      ¬ LocalParent c scope ∧ ObservedRead p c subject scope visible_prefixes) ∨
    (scope.segments.val ≠ [] ∧ ¬ Hierarchy.IsResource c scope ∧
      IsCollectionPrefix c scope ∧ parentName scope ∈ visible_prefixes)

def VisibleStepPred (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text)
    (scope : name.Name) (visible_prefixes : Slice name.Name) : Prop :=
  VisibleStepList p c subject scope visible_prefixes.val

private theorem visible_step_exact (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.visible_step p c subject scope visible_prefixes = .ok b ∧
      (b = true ↔ VisibleStepPred p c subject scope visible_prefixes) := by
  obtain ⟨dvB, hDV, hDVSpec⟩ := direct_visibility_exact p c subject scope
  obtain ⟨dcB, hDC, hDCSpec⟩ := declared_visible_exact p subject scope
  have hroot := AuthzProof.nameIsRoot scope
  obtain ⟨resB, hRes, hResSpec⟩ := Hierarchy.catalog_is_resource c scope
  obtain ⟨lpB, hLP, hLPSpec⟩ := local_parent_exact c scope
  obtain ⟨obsB, hObs, hObsSpec⟩ := observed_read_exact p c subject scope visible_prefixes
  obtain ⟨colB, hCol, hColSpec⟩ := is_collection_prefix_exact c scope
  have hPar := parent_name_exact scope
  obtain ⟨conB, hCon, hConSpec⟩ := contains_name_exact visible_prefixes (parentName scope)
  by_cases direct : DirectVisibility p c subject scope
  · have dvT : dvB = true := hDVSpec.mpr direct
    refine ⟨true, ?_, ?_⟩
    · simp [policy.expand.Policy.visible_step, hDV, dvT]
    · constructor
      · intro _; exact .inl direct
      · intro _; rfl
  · have dvF : dvB = false := bool_false_eq hDVSpec direct
    by_cases decl : DeclaredVisible p subject scope
    · have dcT : dcB = true := hDCSpec.mpr decl
      refine ⟨true, ?_, ?_⟩
      · simp [policy.expand.Policy.visible_step, hDV, dvF, hDC, dcT]
      · constructor
        · intro _; exact .inr (.inl decl)
        · intro _; rfl
    · have dcF : dcB = false := bool_false_eq hDCSpec decl
      by_cases root : scope.segments.val = []
      · have rootT : name.Name.is_root scope = .ok true := by rw [hroot]; simp [root]
        have lpTrue : LocalParent c scope := .inl root
        have lpBT : lpB = true := hLPSpec.mpr lpTrue
        refine ⟨false, ?_, ?_⟩
        · simp [policy.expand.Policy.visible_step, hDV, dvF, hDC, dcF, rootT, hLP, lpBT]
        · constructor
          · intro h; cases h
          · intro h
            rcases h with hdir | hdecl | ⟨hnonroot, _⟩ | ⟨hnonroot, _⟩
            · exact (direct hdir).elim
            · exact (decl hdecl).elim
            · exact (hnonroot root).elim
            · exact (hnonroot root).elim
      · have rootF : name.Name.is_root scope = .ok false := by rw [hroot]; simp [root]
        by_cases resource : Hierarchy.IsResource c scope
        · have resBTrue : resB = true := hResSpec.mpr resource
          by_cases localP : LocalParent c scope
          · have lpBT : lpB = true := hLPSpec.mpr localP
            refine ⟨false, ?_, ?_⟩
            · simp [policy.expand.Policy.visible_step, hDV, dvF, hDC, dcF, rootF,
                hRes, resBTrue, hLP, lpBT]
            · constructor
              · intro h; cases h
              · intro h
                rcases h with hdir | hdecl | ⟨_, hres, hnotlp, _⟩ | ⟨_, hnotres, _⟩
                · exact (direct hdir).elim
                · exact (decl hdecl).elim
                · exact (hnotlp localP).elim
                · exact (hnotres resource).elim
          · have lpBF : lpB = false := bool_false_eq hLPSpec localP
            by_cases observed : ObservedRead p c subject scope visible_prefixes.val
            · have obT : obsB = true := hObsSpec.mpr observed
              refine ⟨true, ?_, ?_⟩
              · simp [policy.expand.Policy.visible_step, hDV, dvF, hDC, dcF, rootF,
                  hRes, resBTrue, hLP, lpBF, hObs, obT]
              · constructor
                · intro _; exact .inr (.inr (.inl ⟨fun h => root h, resource, localP, observed⟩))
                · intro _; rfl
            · have obF : obsB = false := bool_false_eq hObsSpec observed
              refine ⟨false, ?_, ?_⟩
              · simp [policy.expand.Policy.visible_step, hDV, dvF, hDC, dcF, rootF,
                  hRes, resBTrue, hLP, lpBF, hObs, obF]
              · constructor
                · intro h; cases h
                · intro h
                  rcases h with hdir | hdecl | ⟨_, _, hnotlp, hobs⟩ | ⟨_, hnotres, _⟩
                  · exact (direct hdir).elim
                  · exact (decl hdecl).elim
                  · exact (observed hobs).elim
                  · exact (hnotres resource).elim
        · have resBFalse : resB = false := bool_false_eq hResSpec resource
          by_cases coll : IsCollectionPrefix c scope
          · have colT : colB = true := hColSpec.mpr coll
            by_cases inVisible : parentName scope ∈ visible_prefixes.val
            · have conT : conB = true := hConSpec.mpr inVisible
              refine ⟨true, ?_, ?_⟩
              · simp [policy.expand.Policy.visible_step, hDV, dvF, hDC, dcF, rootF,
                  hRes, resBFalse, hCol, colT, hPar, hCon, conT]
              · constructor
                · intro _; exact .inr (.inr (.inr ⟨fun h => root h, resource, coll, inVisible⟩))
                · intro _; rfl
            · have conF : conB = false := bool_false_eq hConSpec inVisible
              refine ⟨false, ?_, ?_⟩
              · simp [policy.expand.Policy.visible_step, hDV, dvF, hDC, dcF, rootF,
                  hRes, resBFalse, hCol, colT, hPar, hCon, conF]
              · constructor
                · intro h; cases h
                · intro h
                  rcases h with hdir | hdecl | ⟨_, hres, _, _⟩ | ⟨_, _, _, hin⟩
                  · exact (direct hdir).elim
                  · exact (decl hdecl).elim
                  · exact (resource hres).elim
                  · exact (inVisible hin).elim
          · have colF : colB = false := bool_false_eq hColSpec coll
            refine ⟨false, ?_, ?_⟩
            · simp [policy.expand.Policy.visible_step, hDV, dvF, hDC, dcF, rootF,
                hRes, resBFalse, hCol, colF]
            · constructor
              · intro h; cases h
              · intro h
                rcases h with hdir | hdecl | ⟨_, hres, _, _⟩ | ⟨_, _, hc, _⟩
                · exact (direct hdir).elim
                · exact (decl hdecl).elim
                · exact (resource hres).elim
                · exact (coll hc).elim

noncomputable def visiblePrefixesAt (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) : Nat → List name.Name
  | 0 => [readRoot]
  | k + 1 =>
      let previous := visiblePrefixesAt p c subject scope k
      if k + 1 ≤ scope.segments.val.length then
        let pref := truncateName scope (k + 1)
        if VisibleStepList p c subject pref previous then previous ++ [pref]
        else previous
      else previous

noncomputable def VisiblePrefixes (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text)
    (scope : name.Name) : List name.Name :=
  visiblePrefixesAt p c subject scope scope.segments.val.length

private theorem visiblePrefixesAt_succ_eq (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) (k : Nat) :
    visiblePrefixesAt p c subject scope (k + 1) =
      let previous := visiblePrefixesAt p c subject scope k
      if k + 1 ≤ scope.segments.val.length then
        let pref := truncateName scope (k + 1)
        if VisibleStepList p c subject pref previous then previous ++ [pref]
        else previous
      else previous := rfl

private theorem visiblePrefixesAt_len_le (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) :
    ∀ k, (visiblePrefixesAt p c subject scope k).length ≤ k + 1 := by
  intro k
  induction k with
  | zero => simp [visiblePrefixesAt]
  | succ k ih =>
    rw [visiblePrefixesAt_succ_eq]
    dsimp only
    by_cases hk : k + 1 ≤ scope.segments.val.length
    · simp only [hk, ite_true]
      by_cases step : VisibleStepList p c subject (truncateName scope (k + 1))
          (visiblePrefixesAt p c subject scope k)
      · simp only [step, ite_true, List.length_append, List.length_singleton]
        omega
      · simp only [step, ite_false]
        omega
    · simp only [hk, ite_false]
      omega

private theorem visible_prefixes_loop_runs (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) (room : ScopeRoom scope) :
    let body : alloc.vec.Vec name.Name × Std.Usize →
        Result (ControlFlow (alloc.vec.Vec name.Name × Std.Usize) (alloc.vec.Vec name.Name)) :=
      fun st => policy.expand.Policy.visible_prefixes_loop.body p c subject scope st.1 st.2
    ∀ (remaining : Nat) (depth : Std.Usize) (visible : alloc.vec.Vec name.Name),
      depth.val + remaining = scope.segments.val.length + 1 →
      1 ≤ depth.val →
      visible.val = visiblePrefixesAt p c subject scope (depth.val - 1) →
      ∃ n final, n ≤ remaining + 1 ∧
        Runs body (visible, depth) n (.ok final) ∧
        final.val = VisiblePrefixes p c subject scope := by
  intro body
  intro remaining
  induction remaining with
  | zero =>
    intro depth visible hd hge hvis
    have hstop : ¬ depth ≤ Slice.len scope.segments := by
      show ¬ depth.val ≤ scope.segments.val.length; omega
    refine ⟨1, visible, Nat.le_refl _, .done ?_, ?_⟩
    · simp only [body, policy.expand.Policy.visible_prefixes_loop.body, nameSegments,
        bind_ok, hstop, ite_false]
    · rw [hvis]
      have hidx : depth.val - 1 = scope.segments.val.length := by omega
      rw [hidx]
      rfl
  | succ rest ih =>
    intro depth visible hd hge hvis
    have hleLen : depth.val ≤ scope.segments.val.length := by omega
    have hleU : depth ≤ Slice.len scope.segments := hleLen
    let pref := truncateName scope depth.val
    have hprefixEq : name.Name.prefix scope depth = .ok pref := by
      simpa [pref, truncateName] using AuthzProof.namePrefix scope depth
    obtain ⟨vb, hStep, hStepSpec⟩ :=
      visible_step_exact p c subject pref visible
    let seen := visiblePrefixesAt p c subject scope (depth.val - 1)
    have hseenEq : visible.val = seen := by simpa [seen] using hvis
    have stepIff : VisibleStepList p c subject pref seen ↔ VisibleStepPred p c subject pref visible := by
      simp only [VisibleStepPred, hseenEq]
    by_cases step : VisibleStepList p c subject pref seen
    · have stepPred : VisibleStepPred p c subject pref visible := stepIff.mp step
      have vbT : vb = true := hStepSpec.mpr stepPred
      have lenPrev : visible.val.length ≤ depth.val := by
        rw [hseenEq]
        change (visiblePrefixesAt p c subject scope (depth.val - 1)).length ≤ depth.val
        have := visiblePrefixesAt_len_le p c subject scope (depth.val - 1)
        omega
      have pushRoom : visible.val.length + 1 < UScalarTy.Usize.size := by
        have := room
        unfold ScopeRoom at this
        omega
      let nextVec : alloc.vec.Vec name.Name :=
        ⟨visible.val ++ [pref], by simpa using pushRoom⟩
      have hpush : alloc.vec.Vec.push visible pref = .ok nextVec :=
        alloc.vec.Vec.push_of_lt visible pref pushRoom
      have depthRoom : depth.val + 1 < UScalarTy.Usize.size := by
        have := room
        unfold ScopeRoom at this
        omega
      let nextDepth : Std.Usize := ⟨depth.val + 1, depthRoom⟩
      have hadd : depth + (⟨1, by decide⟩ : Std.Usize) = Result.ok nextDepth :=
        UScalar.add_of_lt depth _ depthRoom
      have hbodyStep : body (visible, depth) = .ok (.cont (nextVec, nextDepth)) := by
        simp only [body, policy.expand.Policy.visible_prefixes_loop.body, nameSegments,
          bind_ok, hleU, ite_true, hprefixEq, alloc.vec.Vec.deref_eq, hStep, vbT,
          ite_true, hpush, hadd]
      have hpos : nextDepth.val + rest = scope.segments.val.length + 1 := by
        dsimp [nextDepth]; omega
      have hnextVis : nextVec.val = visiblePrefixesAt p c subject scope (nextDepth.val - 1) := by
        dsimp [nextVec, nextDepth]
        rw [hseenEq]
        have hdEq : depth.val = (depth.val - 1) + 1 := by omega
        have hleLen' : (depth.val - 1) + 1 ≤ scope.segments.val.length := by omega
        have hRhs : visiblePrefixesAt p c subject scope depth.val =
            visiblePrefixesAt p c subject scope ((depth.val - 1) + 1) :=
          congrArg (visiblePrefixesAt p c subject scope) hdEq
        rw [hRhs, visiblePrefixesAt_succ_eq]
        simp only [hleLen', ite_true]
        have hprefEq : pref = truncateName scope ((depth.val - 1) + 1) := by
          dsimp [pref]; exact congrArg (truncateName scope) hdEq
        have hstep' : VisibleStepList p c subject
            (truncateName scope ((depth.val - 1) + 1))
            (visiblePrefixesAt p c subject scope (depth.val - 1)) := by
          have s := step
          dsimp [seen] at s
          rw [← hprefEq]; exact s
        simp only [hstep', ite_true]
        rw [show seen = visiblePrefixesAt p c subject scope (depth.val - 1) from rfl,
          hprefEq]
      obtain ⟨n, final, bound, run, finalEq⟩ :=
        ih nextDepth nextVec hpos (by dsimp [nextDepth]; omega) hnextVis
      refine ⟨n + 1, final, Nat.succ_le_succ bound, .cont hbodyStep run, finalEq⟩
    · have stepPredF : ¬ VisibleStepPred p c subject pref visible := by
        intro h; exact step (stepIff.mpr h)
      have vbF : vb = false := bool_false_eq hStepSpec stepPredF
      have depthRoom : depth.val + 1 < UScalarTy.Usize.size := by
        have := room
        unfold ScopeRoom at this
        omega
      let nextDepth : Std.Usize := ⟨depth.val + 1, depthRoom⟩
      have hadd : depth + (⟨1, by decide⟩ : Std.Usize) = Result.ok nextDepth :=
        UScalar.add_of_lt depth _ depthRoom
      have hbodyStep : body (visible, depth) = .ok (.cont (visible, nextDepth)) := by
        simp only [body, policy.expand.Policy.visible_prefixes_loop.body, nameSegments,
          bind_ok, hleU, ite_true, hprefixEq, alloc.vec.Vec.deref_eq, hStep, vbF,
          Bool.false_eq_true, ite_false, hadd]
      have hpos : nextDepth.val + rest = scope.segments.val.length + 1 := by
        dsimp [nextDepth]; omega
      have hnextVis : visible.val = visiblePrefixesAt p c subject scope (nextDepth.val - 1) := by
        rw [hseenEq]
        dsimp [nextDepth]
        have hdEq : depth.val = (depth.val - 1) + 1 := by omega
        have hleLen' : (depth.val - 1) + 1 ≤ scope.segments.val.length := by omega
        have hRhs : visiblePrefixesAt p c subject scope depth.val =
            visiblePrefixesAt p c subject scope ((depth.val - 1) + 1) :=
          congrArg (visiblePrefixesAt p c subject scope) hdEq
        rw [hRhs, visiblePrefixesAt_succ_eq]
        simp only [hleLen', ite_true]
        have hprefEq : pref = truncateName scope ((depth.val - 1) + 1) := by
          dsimp [pref]; exact congrArg (truncateName scope) hdEq
        have hstepF' : ¬ VisibleStepList p c subject
            (truncateName scope ((depth.val - 1) + 1))
            (visiblePrefixesAt p c subject scope (depth.val - 1)) := by
          have s := step
          dsimp [seen] at s
          rw [← hprefEq]; exact s
        simp only [hstepF', ite_false]
        rfl
      obtain ⟨n, final, bound, run, finalEq⟩ :=
        ih nextDepth visible hpos (by dsimp [nextDepth]; omega) hnextVis
      refine ⟨n + 1, final, Nat.succ_le_succ bound, .cont hbodyStep run, finalEq⟩

private theorem visible_prefixes_exact (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) (room : ScopeRoom scope) :
    ∃ out : alloc.vec.Vec name.Name,
      policy.expand.Policy.visible_prefixes p c subject scope = .ok out ∧
      out.val = VisiblePrefixes p c subject scope := by
  have hroot : name.Name.root = .ok readRoot := by
    simpa [readRoot, alloc.vec.Vec.new] using AuthzProof.nameRoot
  have pushRoom : 0 + 1 < UScalarTy.Usize.size := by decide
  let initialVec : alloc.vec.Vec name.Name :=
    ⟨([] : List name.Name) ++ [readRoot], by simpa using pushRoom⟩
  have hpush : alloc.vec.Vec.push (alloc.vec.Vec.new name.Name) readRoot = .ok initialVec := by
    have := alloc.vec.Vec.push_of_lt (alloc.vec.Vec.new name.Name) readRoot (by simpa using pushRoom)
    simpa [initialVec] using this
  have hinitVar : initialVec.val = visiblePrefixesAt p c subject scope (1 - 1) := by
    simp [initialVec, visiblePrefixesAt]
  obtain ⟨n, final, bound, run, finalEq⟩ :=
    visible_prefixes_loop_runs p c subject scope room scope.segments.val.length
      (⟨1, by decide⟩ : Std.Usize) initialVec
      (by exact Nat.add_comm 1 scope.segments.val.length) (by decide) hinitVar
  have loopEq : policy.expand.Policy.visible_prefixes_loop p c subject scope
      initialVec (⟨1, by decide⟩ : Std.Usize) = .ok final := by
    unfold policy.expand.Policy.visible_prefixes_loop loop
    have steps : n ≤ LoopBound.steps
        ((initialVec, (⟨1, by decide⟩ : Std.Usize))) := by
      show n ≤ UScalarTy.Usize.size - 1
      have := bound
      have := scope.segments.bound
      have := room
      unfold ScopeRoom at this
      omega
    exact run.iterate_eq steps
  refine ⟨final, ?_, finalEq⟩
  simp only [policy.expand.Policy.visible_prefixes, hroot, bind_ok, hpush]
  exact loopEq

noncomputable def Visible (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text)
    (scope : name.Name) : Prop :=
  scope.segments.val = [] ∨ scope ∈ VisiblePrefixes p c subject scope

private theorem is_visible_exact (p : store.Policy) (c : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) (room : ScopeRoom scope) :
    ∃ b, policy.expand.Policy.is_visible p c subject scope = .ok b ∧
      (b = true ↔ Visible p c subject scope) := by
  have hroot := AuthzProof.nameIsRoot scope
  by_cases root : scope.segments.val = []
  · have rootT : name.Name.is_root scope = .ok true := by rw [hroot]; simp [root]
    refine ⟨true, ?_, ?_⟩
    · simp [policy.expand.Policy.is_visible, rootT]
    · simp [Visible, root]
  · have rootF : name.Name.is_root scope = .ok false := by rw [hroot]; simp [root]
    obtain ⟨out, hprefix, hval⟩ := visible_prefixes_exact p c subject scope room
    obtain ⟨b, hcontains, hspec⟩ := contains_name_exact out scope
    have full : policy.expand.Policy.is_visible p c subject scope = .ok b := by
      simp only [policy.expand.Policy.is_visible, rootF, Bool.false_eq_true, ite_false,
        hprefix, bind_ok, alloc.vec.Vec.deref_eq]
      exact hcontains
    refine ⟨b, full, ?_⟩
    rw [hspec]
    constructor
    · intro h; exact Or.inr (by rwa [← hval])
    · intro h
      rcases h with hr | hm
      · exact (root hr).elim
      · rwa [hval]


def GroupMemberUnnameable (p : store.Policy) (c : descriptor.Catalog)
    (group : name.Text) (scope : name.Name) : Prop :=
  ∃ link ∈ p.memberships.val, link.group = group ∧ ¬ Visible p c link.subject scope

private theorem any_group_member_unnameable_exact (p : store.Policy)
    (c : descriptor.Catalog) (group : name.Text) (scope : name.Name)
    (room : ScopeRoom scope) :
    ∃ b, policy.expand.Policy.any_group_member_unnameable p c group scope = .ok b ∧
      (b = true ↔ GroupMemberUnnameable p c group scope) := by
  have spec := Scan.any (policy.expand.Policy.any_group_member_unnameable_loop.body
      p.roles p.bindings p.memberships p.boundaries p.visible_parents p.ceilings
      p.as_written_types c group scope)
    (fun link : store.Membership => link.group = group ∧
      ¬ Visible p c link.subject scope) rfl (by
    intro link rest
    have eqG := Lookup.equal link.group group
    by_cases sameG : link.group = group
    · have htrueG : name.Text.Insts.CoreCmpPartialEqText.eq link.group group = .ok true := by
        rw [eqG]; simp [sameG]
      obtain ⟨vb, hVis, hVisSpec⟩ := is_visible_exact p c link.subject scope room
      have hpol : (⟨p.roles, p.bindings, p.memberships, p.boundaries,
          p.visible_parents, p.ceilings, p.as_written_types⟩ : store.Policy) = p := rfl
      by_cases vis : Visible p c link.subject scope
      · have vbT : vb = true := hVisSpec.mpr vis
        right
        refine ⟨fun h => h.2 vis, ?_⟩
        simp only [policy.expand.Policy.any_group_member_unnameable_loop.body,
          IteratorSliceIter.next_cons, bind_ok, htrueG, hpol, hVis, vbT, ite_true]
      · have vbF : vb = false := bool_false_eq hVisSpec vis
        left
        refine ⟨⟨sameG, vis⟩, ?_⟩
        simp only [policy.expand.Policy.any_group_member_unnameable_loop.body,
          IteratorSliceIter.next_cons, bind_ok, htrueG, hpol, hVis, vbF,
          Bool.false_eq_true, ite_false, ite_true]
    · have hfalseG : name.Text.Insts.CoreCmpPartialEqText.eq link.group group = .ok false := by
        rw [eqG]
        have hdec : decide (link.group = group) = false :=
          decide_eq_false_iff_not.mpr sameG
        simp [hdec]
      right
      refine ⟨fun h => sameG h.1, ?_⟩
      simp only [policy.expand.Policy.any_group_member_unnameable_loop.body,
        IteratorSliceIter.next_cons, bind_ok, hfalseG, Bool.false_eq_true, ite_false])
    p.memberships.val
  obtain ⟨b, run, found⟩ := spec
  have loopEq : policy.expand.Policy.any_group_member_unnameable_loop
      (⟨p.memberships.val⟩ : Iter store.Membership) p.roles p.bindings p.memberships
      p.boundaries p.visible_parents p.ceilings p.as_written_types c group scope =
      .ok b := by
    simpa [policy.expand.Policy.any_group_member_unnameable_loop] using run
  have full : policy.expand.Policy.any_group_member_unnameable p c group scope = .ok b := by
    simp only [policy.expand.Policy.any_group_member_unnameable, alloc.vec.Vec.deref_eq,
      iter_eq_ok, bind_ok]
    exact loopEq
  exact ⟨b, full, by simpa [GroupMemberUnnameable] using found⟩
def KeyConditional (a : store.Assignment) : Prop :=
  a.grant.predicate ≠ none ∨ a.grant.may_error = true

def KeyPrivate (p : store.Policy) (c : descriptor.Catalog) (a : store.Assignment)
    (key : name.Text) : Prop :=
  a.grant.private = true ∨ BelowBoundary p key a.grant.scope ∨
    ∃ group : name.Text, a.recipient = .Group group ∧
      GroupMemberUnnameable p c group a.grant.scope

def KeyExplicitPermitOK (p : store.Policy) (c : descriptor.Catalog)
    (a : store.Assignment) : Prop :=
  a.grant.private ≠ true ∨ a.grant.effect ≠ .Permit ∨
    match a.recipient with
    | .Subject id => Visible p c id a.grant.scope
    | .Group _ => True

def KeyPrivacyOK (p : store.Policy) (c : descriptor.Catalog) (a : store.Assignment)
    (key : name.Text) (direct : Bool) : Prop :=
  ¬ KeyPrivate p c a key ∨
    (direct = false ∧ ¬ KeyConditional a ∧
      PrivateCapable p key a.grant.scope ∧ KeyExplicitPermitOK p c a)

def KeyPrivacyMeaning (p : store.Policy) (c : descriptor.Catalog)
    (a : store.Assignment) (key : name.Text) (direct : Bool) :
    Checked Bool → Prop
  | .Ok b => b = false ∧ KeyPrivacyOK p c a key direct
  | .Err e => e = .InvalidPrivacy ∧ ¬ KeyPrivacyOK p c a key direct

private theorem key_conditional_value (a : store.Assignment) :
    (let b := core.option.Option.is_some a.grant.predicate
     if b then true else a.grant.may_error) =
      if KeyConditional a then true else false := by
  cases hpred : a.grant.predicate with
  | none =>
    simp [KeyConditional, core.option.Option.is_some, hpred]
  | some p =>
    simp [KeyConditional, core.option.Option.is_some, hpred]

private theorem key_conditional_condition (a : store.Assignment) :
    (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) =
      if KeyConditional a then true else false := by
  cases hpred : a.grant.predicate with
  | none => simp [KeyConditional, core.option.Option.is_some, hpred]
  | some p => simp [KeyConditional, core.option.Option.is_some, hpred]

private theorem key_conditional_false_parts (a : store.Assignment)
    (h : ¬ KeyConditional a) :
    core.option.Option.is_some a.grant.predicate = false ∧ a.grant.may_error = false := by
  unfold KeyConditional at h
  constructor
  · cases hp : a.grant.predicate with
    | none => rfl
    | some _ =>
      have hne : a.grant.predicate ≠ none := by
        rw [hp]; intro hh; cases hh
      exact (h (Or.inl hne)).elim
  · cases hm : a.grant.may_error with
    | false => rfl
    | true => exact (h (Or.inr hm)).elim

private theorem key_private_subject (p : store.Policy) (c : descriptor.Catalog)
    (a : store.Assignment) (key : name.Text) (id : name.Text)
    (hrec : a.recipient = .Subject id) :
    KeyPrivate p c a key ↔
      a.grant.private = true ∨ BelowBoundary p key a.grant.scope := by
  unfold KeyPrivate
  constructor
  · rintro (h | h | ⟨g, hgroup, _⟩)
    · exact .inl h
    · exact .inr h
    · rw [hrec] at hgroup; cases hgroup
  · rintro (h | h)
    · exact .inl h
    · exact .inr (.inl h)

private theorem key_explicit_subject (p : store.Policy) (c : descriptor.Catalog)
    (a : store.Assignment) (id : name.Text) (hrec : a.recipient = .Subject id) :
    KeyExplicitPermitOK p c a ↔
      a.grant.private ≠ true ∨ a.grant.effect ≠ .Permit ∨
        Visible p c id a.grant.scope := by
  unfold KeyExplicitPermitOK
  rw [hrec]

private theorem key_private_group (p : store.Policy) (c : descriptor.Catalog)
    (a : store.Assignment) (key : name.Text) (group : name.Text)
    (hrec : a.recipient = .Group group) :
    KeyPrivate p c a key ↔
      a.grant.private = true ∨ BelowBoundary p key a.grant.scope ∨
        GroupMemberUnnameable p c group a.grant.scope := by
  unfold KeyPrivate
  constructor
  · rintro (h | h | ⟨g, hgroup, hun⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · rw [hrec] at hgroup; injection hgroup with hg; subst g
      exact .inr (.inr hun)
  · rintro (h | h | hun)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨group, hrec, hun⟩)

private theorem key_explicit_group (p : store.Policy) (c : descriptor.Catalog)
    (a : store.Assignment) (group : name.Text) (hrec : a.recipient = .Group group) :
    KeyExplicitPermitOK p c a := by
  unfold KeyExplicitPermitOK
  rw [hrec]
  exact Or.inr (.inr trivial)

private theorem check_key_privacy_exact (p : store.Policy) (c : descriptor.Catalog)
    (a : store.Assignment) (key : name.Text) (direct : Bool)
    (room : ScopeRoom a.grant.scope) :
    ∃ r : Checked Bool,
      policy.expand.Policy.check_key_privacy p c a key direct = .ok r ∧
      KeyPrivacyMeaning p c a key direct r := by
  obtain ⟨crossB, hCross, hCrossSpec⟩ := below_boundary_exact p key a.grant.scope
  obtain ⟨permB, hPerm, hPermSpec⟩ := Selectors.effect_eq a.grant.effect .Permit
  obtain ⟨powB, hPow, hPowSpec⟩ := private_capable_exact p key a.grant.scope
  have hcondEq : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) =
      if KeyConditional a then true else false := key_conditional_condition a
  cases hrec : a.recipient with
  | Subject id =>
    obtain ⟨visB, hVis, hVisSpec⟩ := is_visible_exact p c id a.grant.scope room
    have hprivIff := key_private_subject p c a key id hrec
    have hexpIff := key_explicit_subject p c a id hrec
    by_cases priv : a.grant.private = true
    · by_cases cross : BelowBoundary p key a.grant.scope
      · -- private via priv/cross
        have crossT : crossB = true := hCrossSpec.mpr cross
        by_cases directT : direct = true
        · have nOK : ¬ KeyPrivacyOK p c a key direct := by
            intro h; rcases h with h1 | ⟨hd, _⟩
            · exact h1 (hprivIff.mpr (.inl priv))
            · rw [directT] at hd; cases hd
          refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
          simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
            hrec, hVis, priv, directT]
        · have directF : direct = false := by cases direct <;> simp_all
          by_cases cond : KeyConditional a
          · have condT : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = true := by
              rw [hcondEq]; simp [cond]
            have nOK : ¬ KeyPrivacyOK p c a key direct := by
              intro h; rcases h with h1 | ⟨hd, hc, _⟩
              · exact h1 (hprivIff.mpr (.inl priv))
              · rw [directF] at hd
                exact hc cond
            refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
            simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
              hrec, hVis, priv, directF]
            all_goals
              intro isF mayF
              rw [isF, mayF] at condT
              simp at condT
          · have condF : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = false := by
              rw [hcondEq]; simp [cond]
            have hcondParts := key_conditional_false_parts a cond
            have isSomeF : core.option.Option.is_some a.grant.predicate = false := hcondParts.1
            have mayF : a.grant.may_error = false := hcondParts.2
            by_cases capable : PrivateCapable p key a.grant.scope
            · have powT : powB = true := hPowSpec.mpr capable
              by_cases perm : a.grant.effect = .Permit
              · have permT : permB = true := hPermSpec.mpr perm
                by_cases vis : Visible p c id a.grant.scope
                · have visT : visB = true := hVisSpec.mpr vis
                  have okOK : KeyPrivacyOK p c a key direct := by
                    apply Or.inr
                    refine ⟨directF, cond, capable, ?_⟩
                    rw [hexpIff]; exact Or.inr (.inr vis)
                  have body : policy.expand.Policy.check_key_privacy p c a key direct =
                      .ok (.Ok false) := by
                    simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
                      permT, hPow, powT, hrec, hVis, visT, priv, directF, isSomeF, mayF]
                  exact ⟨.Ok false, body, by simp [KeyPrivacyMeaning, okOK]⟩
                · have visF : visB = false := bool_false_eq hVisSpec vis
                  have nOK : ¬ KeyPrivacyOK p c a key direct := by
                    intro h; rcases h with h1 | ⟨_, _, _, hexp⟩
                    · exact h1 (hprivIff.mpr (.inl priv))
                    · rw [hexpIff] at hexp
                      rcases hexp with hp | he | hv
                      · exact hp priv
                      · exact he perm
                      · exact vis hv
                  have body : policy.expand.Policy.check_key_privacy p c a key direct =
                      .ok (.Err .InvalidPrivacy) := by
                    simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
                      permT, hPow, powT, hrec, hVis, visF, priv, directF, isSomeF, mayF]
                  exact ⟨.Err .InvalidPrivacy, body, by simp [KeyPrivacyMeaning, nOK]⟩
              · have permF : permB = false := bool_false_eq hPermSpec perm
                have okOK : KeyPrivacyOK p c a key direct := by
                  apply Or.inr
                  refine ⟨directF, cond, capable, ?_⟩
                  rw [hexpIff]; exact Or.inr (.inl (by intro h; exact perm h))
                have body : policy.expand.Policy.check_key_privacy p c a key direct =
                    .ok (.Ok false) := by
                  simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
                    permF, hPow, powT, hrec, hVis, priv, directF, isSomeF, mayF]
                exact ⟨.Ok false, body, by simp [KeyPrivacyMeaning, okOK]⟩
            · have powF : powB = false := bool_false_eq hPowSpec capable
              have nOK : ¬ KeyPrivacyOK p c a key direct := by
                intro h; rcases h with h1 | ⟨_, _, hcap, _⟩
                · exact h1 (hprivIff.mpr (.inl priv))
                · exact capable hcap
              refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
              simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
                hPow, powF, hrec, hVis, priv, directF, isSomeF, mayF]
      · have crossF : crossB = false := bool_false_eq hCrossSpec cross
        by_cases directT : direct = true
        · have nOK : ¬ KeyPrivacyOK p c a key direct := by
            intro h; rcases h with h1 | ⟨hd, _⟩
            · exact h1 (hprivIff.mpr (.inl priv))
            · rw [directT] at hd; cases hd
          refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
          simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
            hrec, hVis, priv, directT]
        · have directF : direct = false := by cases direct <;> simp_all
          by_cases cond : KeyConditional a
          · have condT : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = true := by
              rw [hcondEq]; simp [cond]
            have nOK : ¬ KeyPrivacyOK p c a key direct := by
              intro h; rcases h with h1 | ⟨hd, hc, _⟩
              · exact h1 (hprivIff.mpr (.inl priv))
              · rw [directF] at hd; exact hc cond
            refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
            simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
              hrec, hVis, priv, directF]
            all_goals
              intro isF mayF
              rw [isF, mayF] at condT
              simp at condT
          · have condF : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = false := by
              rw [hcondEq]; simp [cond]
            have hcondParts := key_conditional_false_parts a cond
            have isSomeF : core.option.Option.is_some a.grant.predicate = false := hcondParts.1
            have mayF : a.grant.may_error = false := hcondParts.2
            by_cases capable : PrivateCapable p key a.grant.scope
            · have powT : powB = true := hPowSpec.mpr capable
              by_cases perm : a.grant.effect = .Permit
              · have permT : permB = true := hPermSpec.mpr perm
                by_cases vis : Visible p c id a.grant.scope
                · have visT : visB = true := hVisSpec.mpr vis
                  have okOK : KeyPrivacyOK p c a key direct := by
                    apply Or.inr; refine ⟨directF, cond, capable, ?_⟩
                    rw [hexpIff]; exact Or.inr (.inr vis)
                  have body : policy.expand.Policy.check_key_privacy p c a key direct =
                      .ok (.Ok false) := by
                    simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
                      permT, hPow, powT, hrec, hVis, visT, priv, directF, isSomeF, mayF]
                  exact ⟨.Ok false, body, by simp [KeyPrivacyMeaning, okOK]⟩
                · have visF : visB = false := bool_false_eq hVisSpec vis
                  have nOK : ¬ KeyPrivacyOK p c a key direct := by
                    intro h; rcases h with h1 | ⟨_, _, _, hexp⟩
                    · exact h1 (hprivIff.mpr (.inl priv))
                    · rw [hexpIff] at hexp
                      rcases hexp with hp | he | hv
                      · exact hp priv
                      · exact he perm
                      · exact vis hv
                  have body : policy.expand.Policy.check_key_privacy p c a key direct =
                      .ok (.Err .InvalidPrivacy) := by
                    simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
                      permT, hPow, powT, hrec, hVis, visF, priv, directF, isSomeF, mayF]
                  exact ⟨.Err .InvalidPrivacy, body, by simp [KeyPrivacyMeaning, nOK]⟩
              · have permF : permB = false := bool_false_eq hPermSpec perm
                have okOK : KeyPrivacyOK p c a key direct := by
                  apply Or.inr; refine ⟨directF, cond, capable, ?_⟩
                  rw [hexpIff]; exact Or.inr (.inl (by intro h; exact perm h))
                have body : policy.expand.Policy.check_key_privacy p c a key direct =
                    .ok (.Ok false) := by
                  simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
                    permF, hPow, powT, hrec, hVis, priv, directF, isSomeF, mayF]
                exact ⟨.Ok false, body, by simp [KeyPrivacyMeaning, okOK]⟩
            · have powF : powB = false := bool_false_eq hPowSpec capable
              have nOK : ¬ KeyPrivacyOK p c a key direct := by
                intro h; rcases h with h1 | ⟨_, _, hcap, _⟩
                · exact h1 (hprivIff.mpr (.inl priv))
                · exact capable hcap
              refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
              simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
                hPow, powF, hrec, hVis, priv, directF, isSomeF, mayF]
    · have privF : a.grant.private = false := by
        cases h : a.grant.private with
        | true => exact (priv h).elim
        | false => rfl
      by_cases cross : BelowBoundary p key a.grant.scope
      · have crossT : crossB = true := hCrossSpec.mpr cross
        by_cases directT : direct = true
        · have nOK : ¬ KeyPrivacyOK p c a key direct := by
            intro h; rcases h with h1 | ⟨hd, _⟩
            · exact h1 (hprivIff.mpr (.inr cross))
            · rw [directT] at hd; cases hd
          refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
          simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
            hrec, hVis, privF, directT]
        · have directF : direct = false := by cases direct <;> simp_all
          by_cases cond : KeyConditional a
          · have condT : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = true := by
              rw [hcondEq]; simp [cond]
            have nOK : ¬ KeyPrivacyOK p c a key direct := by
              intro h; rcases h with h1 | ⟨hd, hc, _⟩
              · exact h1 (hprivIff.mpr (.inr cross))
              · rw [directF] at hd; exact hc cond
            refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
            simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
              hrec, hVis, privF, directF]
            all_goals
              intro isF mayF
              rw [isF, mayF] at condT
              simp at condT
          · have condF : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = false := by
              rw [hcondEq]; simp [cond]
            have hcondParts := key_conditional_false_parts a cond
            have isSomeF : core.option.Option.is_some a.grant.predicate = false := hcondParts.1
            have mayF : a.grant.may_error = false := hcondParts.2
            by_cases capable : PrivateCapable p key a.grant.scope
            · have powT : powB = true := hPowSpec.mpr capable
              have okOK : KeyPrivacyOK p c a key direct := by
                apply Or.inr; refine ⟨directF, cond, capable, ?_⟩
                rw [hexpIff]; refine Or.inl ?_; intro h; rw [privF] at h; cases h
              have body : policy.expand.Policy.check_key_privacy p c a key direct =
                  .ok (.Ok false) := by
                simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
                  hPow, powT, hrec, hVis, privF, directF, isSomeF, mayF]
              exact ⟨.Ok false, body, by simp [KeyPrivacyMeaning, okOK]⟩
            · have powF : powB = false := bool_false_eq hPowSpec capable
              have nOK : ¬ KeyPrivacyOK p c a key direct := by
                intro h; rcases h with h1 | ⟨_, _, hcap, _⟩
                · exact h1 (hprivIff.mpr (.inr cross))
                · exact capable hcap
              refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
              simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
                hPow, powF, hrec, hVis, privF, directF, isSomeF, mayF]
      · have crossF : crossB = false := bool_false_eq hCrossSpec cross
        have nprivate : ¬ KeyPrivate p c a key := by
          rw [hprivIff]; rintro (h | h)
          · exact priv h
          · exact cross h
        have okOK : KeyPrivacyOK p c a key direct := .inl nprivate
        have body : policy.expand.Policy.check_key_privacy p c a key direct =
            .ok (.Ok false) := by
          simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
            hrec, hVis, privF]
        exact ⟨.Ok false, body, by simp [KeyPrivacyMeaning, okOK]⟩
  | Group group =>
    obtain ⟨unB, hUn, hUnSpec⟩ := any_group_member_unnameable_exact p c group a.grant.scope room
    have hprivIff := key_private_group p c a key group hrec
    have hexpGroup := key_explicit_group p c a group hrec
    by_cases priv : a.grant.private = true
    · by_cases cross : BelowBoundary p key a.grant.scope
      · have crossT : crossB = true := hCrossSpec.mpr cross
        by_cases directT : direct = true
        · have nOK : ¬ KeyPrivacyOK p c a key direct := by
            intro h; rcases h with h1 | ⟨hd, _⟩
            · exact h1 (hprivIff.mpr (.inl priv))
            · rw [directT] at hd; cases hd
          refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
          simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
            hrec, hUn, priv, directT]
        · have directF : direct = false := by cases direct <;> simp_all
          by_cases cond : KeyConditional a
          · have condT : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = true := by
              rw [hcondEq]; simp [cond]
            have nOK : ¬ KeyPrivacyOK p c a key direct := by
              intro h; rcases h with h1 | ⟨hd, hc, _⟩
              · exact h1 (hprivIff.mpr (.inl priv))
              · rw [directF] at hd; exact hc cond
            refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
            simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
              hrec, hUn, priv, directF]
            all_goals
              intro isF mayF
              rw [isF, mayF] at condT
              simp at condT
          · have condF : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = false := by
              rw [hcondEq]; simp [cond]
            have hcondParts := key_conditional_false_parts a cond
            have isSomeF : core.option.Option.is_some a.grant.predicate = false := hcondParts.1
            have mayF : a.grant.may_error = false := hcondParts.2
            by_cases capable : PrivateCapable p key a.grant.scope
            · have powT : powB = true := hPowSpec.mpr capable
              have okOK : KeyPrivacyOK p c a key direct := by
                apply Or.inr; exact ⟨directF, cond, capable, hexpGroup⟩
              have body : policy.expand.Policy.check_key_privacy p c a key direct =
                  .ok (.Ok false) := by
                simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
                  hPow, powT, hrec, hUn, priv, directF, isSomeF, mayF]
              exact ⟨.Ok false, body, by simp [KeyPrivacyMeaning, okOK]⟩
            · have powF : powB = false := bool_false_eq hPowSpec capable
              have nOK : ¬ KeyPrivacyOK p c a key direct := by
                intro h; rcases h with h1 | ⟨_, _, hcap, _⟩
                · exact h1 (hprivIff.mpr (.inl priv))
                · exact capable hcap
              refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
              simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
                hPow, powF, hrec, hUn, priv, directF, isSomeF, mayF]
      · have crossF : crossB = false := bool_false_eq hCrossSpec cross
        by_cases directT : direct = true
        · have nOK : ¬ KeyPrivacyOK p c a key direct := by
            intro h; rcases h with h1 | ⟨hd, _⟩
            · exact h1 (hprivIff.mpr (.inl priv))
            · rw [directT] at hd; cases hd
          refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
          simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
            hrec, hUn, priv, directT]
        · have directF : direct = false := by cases direct <;> simp_all
          by_cases cond : KeyConditional a
          · have condT : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = true := by
              rw [hcondEq]; simp [cond]
            have nOK : ¬ KeyPrivacyOK p c a key direct := by
              intro h; rcases h with h1 | ⟨hd, hc, _⟩
              · exact h1 (hprivIff.mpr (.inl priv))
              · rw [directF] at hd; exact hc cond
            refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
            simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
              hrec, hUn, priv, directF]
            all_goals
              intro isF mayF
              rw [isF, mayF] at condT
              simp at condT
          · have condF : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = false := by
              rw [hcondEq]; simp [cond]
            have hcondParts := key_conditional_false_parts a cond
            have isSomeF : core.option.Option.is_some a.grant.predicate = false := hcondParts.1
            have mayF : a.grant.may_error = false := hcondParts.2
            by_cases capable : PrivateCapable p key a.grant.scope
            · have powT : powB = true := hPowSpec.mpr capable
              have okOK : KeyPrivacyOK p c a key direct := by
                apply Or.inr; exact ⟨directF, cond, capable, hexpGroup⟩
              have body : policy.expand.Policy.check_key_privacy p c a key direct =
                  .ok (.Ok false) := by
                simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
                  hPow, powT, hrec, hUn, priv, directF, isSomeF, mayF]
              exact ⟨.Ok false, body, by simp [KeyPrivacyMeaning, okOK]⟩
            · have powF : powB = false := bool_false_eq hPowSpec capable
              have nOK : ¬ KeyPrivacyOK p c a key direct := by
                intro h; rcases h with h1 | ⟨_, _, hcap, _⟩
                · exact h1 (hprivIff.mpr (.inl priv))
                · exact capable hcap
              refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
              simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
                hPow, powF, hrec, hUn, priv, directF, isSomeF, mayF]
    · have privF : a.grant.private = false := by
        cases h : a.grant.private with
        | true => exact (priv h).elim
        | false => rfl
      by_cases cross : BelowBoundary p key a.grant.scope
      · have crossT : crossB = true := hCrossSpec.mpr cross
        by_cases directT : direct = true
        · have nOK : ¬ KeyPrivacyOK p c a key direct := by
            intro h; rcases h with h1 | ⟨hd, _⟩
            · exact h1 (hprivIff.mpr (.inr (.inl cross)))
            · rw [directT] at hd; cases hd
          refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
          simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
            hrec, hUn, privF, directT]
        · have directF : direct = false := by cases direct <;> simp_all
          by_cases cond : KeyConditional a
          · have condT : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = true := by
              rw [hcondEq]; simp [cond]
            have nOK : ¬ KeyPrivacyOK p c a key direct := by
              intro h; rcases h with h1 | ⟨hd, hc, _⟩
              · exact h1 (hprivIff.mpr (.inr (.inl cross)))
              · rw [directF] at hd; exact hc cond
            refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
            simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
              hrec, hUn, privF, directF]
            all_goals
              intro isF mayF
              rw [isF, mayF] at condT
              simp at condT
          · have condF : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = false := by
              rw [hcondEq]; simp [cond]
            have hcondParts := key_conditional_false_parts a cond
            have isSomeF : core.option.Option.is_some a.grant.predicate = false := hcondParts.1
            have mayF : a.grant.may_error = false := hcondParts.2
            by_cases capable : PrivateCapable p key a.grant.scope
            · have powT : powB = true := hPowSpec.mpr capable
              have okOK : KeyPrivacyOK p c a key direct := by
                apply Or.inr; exact ⟨directF, cond, capable, hexpGroup⟩
              have body : policy.expand.Policy.check_key_privacy p c a key direct =
                  .ok (.Ok false) := by
                simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
                  hPow, powT, hrec, hUn, privF, directF, isSomeF, mayF]
              exact ⟨.Ok false, body, by simp [KeyPrivacyMeaning, okOK]⟩
            · have powF : powB = false := bool_false_eq hPowSpec capable
              have nOK : ¬ KeyPrivacyOK p c a key direct := by
                intro h; rcases h with h1 | ⟨_, _, hcap, _⟩
                · exact h1 (hprivIff.mpr (.inr (.inl cross)))
                · exact capable hcap
              refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
              simp [policy.expand.Policy.check_key_privacy, hCross, crossT, hPerm,
                hPow, powF, hrec, hUn, privF, directF, isSomeF, mayF]
      · have crossF : crossB = false := bool_false_eq hCrossSpec cross
        by_cases unnameable : GroupMemberUnnameable p c group a.grant.scope
        · have unT : unB = true := hUnSpec.mpr unnameable
          by_cases directT : direct = true
          · have nOK : ¬ KeyPrivacyOK p c a key direct := by
              intro h; rcases h with h1 | ⟨hd, _⟩
              · exact h1 (hprivIff.mpr (.inr (.inr unnameable)))
              · rw [directT] at hd; cases hd
            refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
            simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
              hrec, hUn, unT, privF, directT]
          · have directF : direct = false := by cases direct <;> simp_all
            by_cases cond : KeyConditional a
            · have condT : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = true := by
                rw [hcondEq]; simp [cond]
              have nOK : ¬ KeyPrivacyOK p c a key direct := by
                intro h; rcases h with h1 | ⟨hd, hc, _⟩
                · exact h1 (hprivIff.mpr (.inr (.inr unnameable)))
                · rw [directF] at hd; exact hc cond
              refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
              simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
                hrec, hUn, unT, privF, directF]
              all_goals
                intro isF mayF
                rw [isF, mayF] at condT
                simp at condT
            · have condF : (if core.option.Option.is_some a.grant.predicate = true then true else a.grant.may_error) = false := by
                rw [hcondEq]; simp [cond]
              have hcondParts := key_conditional_false_parts a cond
              have isSomeF : core.option.Option.is_some a.grant.predicate = false := hcondParts.1
              have mayF : a.grant.may_error = false := hcondParts.2
              by_cases capable : PrivateCapable p key a.grant.scope
              · have powT : powB = true := hPowSpec.mpr capable
                have okOK : KeyPrivacyOK p c a key direct := by
                  apply Or.inr; exact ⟨directF, cond, capable, hexpGroup⟩
                have body : policy.expand.Policy.check_key_privacy p c a key direct =
                    .ok (.Ok false) := by
                  simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
                    hPow, powT, hrec, hUn, unT, privF, directF, isSomeF, mayF]
                exact ⟨.Ok false, body, by simp [KeyPrivacyMeaning, okOK]⟩
              · have powF : powB = false := bool_false_eq hPowSpec capable
                have nOK : ¬ KeyPrivacyOK p c a key direct := by
                  intro h; rcases h with h1 | ⟨_, _, hcap, _⟩
                  · exact h1 (hprivIff.mpr (.inr (.inr unnameable)))
                  · exact capable hcap
                refine ⟨.Err .InvalidPrivacy, ?_, by simp [KeyPrivacyMeaning, nOK]⟩
                simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
                  hPow, powF, hrec, hUn, unT, privF, directF, isSomeF, mayF]
        · have unF : unB = false := bool_false_eq hUnSpec unnameable
          have nprivate : ¬ KeyPrivate p c a key := by
            rw [hprivIff]; rintro (h | h | h)
            · exact priv h
            · exact cross h
            · exact unnameable h
          have okOK : KeyPrivacyOK p c a key direct := .inl nprivate
          have body : policy.expand.Policy.check_key_privacy p c a key direct =
              .ok (.Ok false) := by
            simp [policy.expand.Policy.check_key_privacy, hCross, crossF, hPerm,
              hrec, hUn, unF, privF]
          exact ⟨.Ok false, body, by simp [KeyPrivacyMeaning, okOK]⟩




/-! ## Assignment privacy and assignment validation -/

def KeyPrivacyCheck (p : store.Policy) (c : descriptor.Catalog) (a : store.Assignment)
    (direct : Bool) (key : name.Text) : Checked Unit → Prop :=
  Check (KeyPrivacyOK p c a key direct) .InvalidPrivacy

def CheckAssignmentPrivacyMeaning (p : store.Policy) (c : descriptor.Catalog)
    (a : store.Assignment) (direct : Bool) : Checked Unit → Prop
  | .Err .InvalidScope => ¬ KeysValidForScope c p a.grant a.grant.scope
  | .Err .InvalidPrivacy =>
      KeysValidForScope c p a.grant a.grant.scope ∧
        ∃ out, SelectedKeys p c a.grant out ∧
          ∃ key, Scan.First (fun k => ¬ KeyPrivacyOK p c a k direct) out key
  | .Err _ => False
  | .Ok _ =>
      KeysValidForScope c p a.grant a.grant.scope ∧
        ∀ out, SelectedKeys p c a.grant out →
          ∀ key ∈ out, KeyPrivacyOK p c a key direct

private theorem assignment_privacy_step (p : store.Policy) (c : descriptor.Catalog)
    (a : store.Assignment) (direct : Bool) (room : ScopeRoom a.grant.scope)
    (key : name.Text) (xs : List name.Text) :
    ∃ reply, KeyPrivacyCheck p c a direct key reply ∧
      policy.expand.Policy.check_assignment_privacy_loop.body p c a.recipient
        a.grant.scope a.grant.selection a.grant.effect a.grant.ceiling
        a.grant.predicate a.grant.may_error a.grant.final_rule a.grant.private
        direct ⟨key :: xs⟩ = .ok
          (match reply with | .Ok _ => .cont ⟨xs⟩ | .Err _ => .done reply) := by
  obtain ⟨r, call, meaning⟩ := check_key_privacy_exact p c a key direct room
  cases r with
  | Ok b =>
    obtain ⟨hb, ok⟩ := meaning
    subst b
    have step : policy.expand.Policy.check_assignment_privacy_loop.body p c
        a.recipient a.grant.scope a.grant.selection a.grant.effect a.grant.ceiling
        a.grant.predicate a.grant.may_error a.grant.final_rule a.grant.private
        direct ⟨key :: xs⟩ = .ok (.cont ⟨xs⟩) := by
      simp only [policy.expand.Policy.check_assignment_privacy_loop.body,
        IteratorSliceIter.next_cons, bind_ok]
      rw [call]
      simp [core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨.Ok (), ok, step⟩
  | Err e =>
    obtain ⟨he, nok⟩ := meaning
    subst e
    have step : policy.expand.Policy.check_assignment_privacy_loop.body p c
        a.recipient a.grant.scope a.grant.selection a.grant.effect a.grant.ceiling
        a.grant.predicate a.grant.may_error a.grant.final_rule a.grant.private
        direct ⟨key :: xs⟩ = .ok (.done (.Err .InvalidPrivacy)) := by
      simp only [policy.expand.Policy.check_assignment_privacy_loop.body,
        IteratorSliceIter.next_cons, bind_ok]
      rw [call]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
    exact ⟨.Err .InvalidPrivacy, ⟨nok, rfl⟩, step⟩

private theorem check_assignment_privacy_exact (p : store.Policy) (c : descriptor.Catalog)
    (a : store.Assignment) (direct : Bool) (room : ScopeRoom a.grant.scope) :
    Exact (policy.expand.Policy.check_assignment_privacy p c a direct)
      (CheckAssignmentPrivacyMeaning p c a direct) := by
  obtain ⟨validB, hvalid, hvalidSpec⟩ :=
    keys_valid_for_scope_exact c p a.grant a.grant.scope
  by_cases validOK : KeysValidForScope c p a.grant a.grant.scope
  · have validTrue : validB = true := hvalidSpec.mpr validOK
    obtain ⟨out, hsel, hselSpec⟩ := selected_keys_exact p c a.grant
    let body := fun iter : Iter name.Text =>
      policy.expand.Policy.check_assignment_privacy_loop.body p c a.recipient
        a.grant.scope a.grant.selection a.grant.effect a.grant.ceiling
        a.grant.predicate a.grant.may_error a.grant.final_rule a.grant.private
        direct iter
    have loopExact : Exact (loop body ⟨out.val⟩)
        (ListCheckEntries (KeyPrivacyCheck p c a direct) out.val) := by
      apply list_check_exact (KeyPrivacyCheck p c a direct) body
        (by simp [body, policy.expand.Policy.check_assignment_privacy_loop.body,
          IteratorSliceIter.next_nil])
      · intro key x y hx hy
        cases x <;> cases y <;> simp_all [KeyPrivacyCheck, Check]
      · intro key xs
        exact assignment_privacy_step p c a direct room key xs
    have callEq : policy.expand.Policy.check_assignment_privacy p c a direct =
        loop body ⟨out.val⟩ := by
      simp [policy.expand.Policy.check_assignment_privacy,
        policy.expand.Policy.check_assignment_privacy_loop,
        hvalid, validTrue, hsel, alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok]
      rfl
    rw [callEq]
    refine ⟨loopExact.total, fun reply => ?_⟩
    rw [loopExact.iff]
    cases reply with
    | Ok u =>
      cases u
      simp only [CheckAssignmentPrivacyMeaning, ListCheckEntries]
      constructor
      · intro all
        refine ⟨validOK, fun out' sel key mem => ?_⟩
        have same := selected_from_unique sel hselSpec
        subst out'
        simpa [KeyPrivacyCheck, Check] using all key mem
      · rintro ⟨_, all⟩ key mem
        simpa [KeyPrivacyCheck, Check] using all out.val hselSpec key mem
    | Err e =>
      by_cases scope : e = .InvalidScope
      · subst scope
        simp only [CheckAssignmentPrivacyMeaning]
        constructor
        · rintro ⟨key, first, bad⟩
          have heq := bad.2
          cases heq
        · intro nvalid
          exact (nvalid validOK).elim
      · by_cases privacy : e = .InvalidPrivacy
        · subst privacy
          simp only [CheckAssignmentPrivacyMeaning]
          constructor
          · rintro ⟨key, first, bad⟩
            exact ⟨validOK, out.val, hselSpec, key, first⟩
          · rintro ⟨_, out', sel, key, first⟩
            have same := selected_from_unique sel hselSpec
            subst out'
            exact ⟨key, first, by simpa [KeyPrivacyCheck, Check] using first.1⟩
        · constructor
          · intro hlist
            rcases hlist with ⟨key, first, bad⟩
            exact (privacy bad.2).elim
          · intro hfalse
            simp [CheckAssignmentPrivacyMeaning] at hfalse
  · have validFalse : validB = false := bool_false_eq hvalidSpec validOK
    have callEq : policy.expand.Policy.check_assignment_privacy p c a direct =
        .ok (.Err .InvalidScope) := by
      simp [policy.expand.Policy.check_assignment_privacy, hvalid, validFalse]
    refine .of_result callEq ?_
    intro reply
    cases reply with
    | Ok u =>
      cases u
      simp [CheckAssignmentPrivacyMeaning, validOK]
    | Err e =>
      by_cases scope : e = .InvalidScope
      · subst scope
        simp [CheckAssignmentPrivacyMeaning, validOK]
      · by_cases privacy : e = .InvalidPrivacy
        · subst privacy
          simp [CheckAssignmentPrivacyMeaning, validOK]
        · simp [CheckAssignmentPrivacyMeaning, scope]


/-! ## Assignment checks and full validation -/

def RecipientNonempty : store.Recipient → Prop
  | .Subject id | .Group id => id.val ≠ []

def CheckAssignmentMeaning (valid : policy.Ceiling → Prop) (c : descriptor.Catalog)
    (p : store.Policy) (mode : context.Projection) (a : store.Assignment) :
    Checked Unit → Prop :=
  FollowedBy (Check (RecipientNonempty a.recipient) .InvalidSubject) fun _ =>
  FollowedBy (Check (DirectMode mode = true → a.grant.private = false) .InvalidPrivacy) fun _ =>
  FollowedBy (Admission.Grant valid c p a.grant (DirectMode mode) true) fun _ =>
  FollowedBy (Expansion.Meaning p a.grant .Unrestricted c (⟨0, by decide⟩ : Std.Usize)) fun _ =>
  FollowedBy (Check (¬ AsWrittenForbidsScope p c a.grant.scope) .InvalidScope) fun _ =>
    CheckAssignmentPrivacyMeaning p c a (DirectMode mode)

private theorem expansion_exact (reach : Expansion.Reachability) (p : store.Policy)
    (g : policy.Grant) (cred : policy.Ceiling) (c : descriptor.Catalog)
    (id : Std.Usize) :
    Exact (policy.expand.Policy.expand p c g cred id)
      (Expansion.Meaning p g cred c id) := by
  obtain ⟨r, hr, _⟩ := Expansion.total_of_reach reach p g cred c id
  exact ⟨⟨r, hr⟩, Expansion.exact_of_reach reach p g cred c id⟩

private theorem as_written_cont_exact (p : store.Policy) (c : descriptor.Catalog)
    (a : store.Assignment) (direct : Bool) (room : ScopeRoom a.grant.scope) :
    Exact
      (do
        let b1 ← policy.expand.Policy.as_written_forbids_scope p c a.grant.scope
        if b1 then Result.ok (core.result.Result.Err policy.expand.PolicyError.InvalidScope)
        else policy.expand.Policy.check_assignment_privacy p c a direct)
      (FollowedBy (Check (¬ AsWrittenForbidsScope p c a.grant.scope) .InvalidScope)
        fun _ => CheckAssignmentPrivacyMeaning p c a direct) := by
  obtain ⟨b0, hb0, hspec⟩ := as_written_forbids_scope_exact p c a.grant.scope
  have privExact := check_assignment_privacy_exact p c a direct room
  cases b0 with
  | true =>
    have asw : AsWrittenForbidsScope p c a.grant.scope := hspec.mp rfl
    have call : (do
        let b1 ← policy.expand.Policy.as_written_forbids_scope p c a.grant.scope
        if b1 then Result.ok (core.result.Result.Err policy.expand.PolicyError.InvalidScope)
        else policy.expand.Policy.check_assignment_privacy p c a direct) =
        .ok (.Err .InvalidScope) := by
      simp [hb0]
    refine .of_result call ?_
    intro reply
    constructor
    · intro h
      rcases h with ⟨e, he, hout⟩ | ⟨u, hpass, hnext⟩
      · have hEq : e = policy.expand.PolicyError.InvalidScope := he.2
        rw [hout, hEq]
      · exact (hpass asw).elim
    · intro h; subst h
      exact .inl ⟨policy.expand.PolicyError.InvalidScope, ⟨fun h => h asw, rfl⟩, rfl⟩
  | false =>
    have nasw : ¬ AsWrittenForbidsScope p c a.grant.scope := fun h =>
      Bool.noConfusion (hspec.mpr h)
    have call : (do
        let b1 ← policy.expand.Policy.as_written_forbids_scope p c a.grant.scope
        if b1 then Result.ok (core.result.Result.Err policy.expand.PolicyError.InvalidScope)
        else policy.expand.Policy.check_assignment_privacy p c a direct) =
        policy.expand.Policy.check_assignment_privacy p c a direct := by
      simp [hb0]
    refine ⟨?_, ?_⟩
    · rw [call]; exact privExact.total
    · intro reply
      rw [call, privExact.iff]
      constructor
      · intro h; exact .inr ⟨(), nasw, h⟩
      · intro h
        rcases h with ⟨e, he, hout⟩ | ⟨u, hpass, hnext⟩
        · exact (he.1 nasw).elim
        · cases u; exact hnext

private def AssignmentTail (c : descriptor.Catalog) (p : store.Policy)
    (a : store.Assignment) (direct : Bool) : Result (Checked Unit) :=
  do
    let r ← policy.expand.check_grant c p a.grant direct true
    match r with
    | .Ok _ =>
      let r1 ← policy.expand.Policy.expand p c a.grant .Unrestricted
        (⟨0, by decide⟩ : Std.Usize)
      match r1 with
      | .Ok _ =>
        let b1 ← policy.expand.Policy.as_written_forbids_scope p c a.grant.scope
        if b1 then Result.ok (core.result.Result.Err policy.expand.PolicyError.InvalidScope)
        else policy.expand.Policy.check_assignment_privacy p c a direct
      | .Err e => Result.ok (core.result.Result.Err e)
    | .Err e => Result.ok (core.result.Result.Err e)

private theorem check_assignment_tail_exact (c : descriptor.Catalog)
    (valid : policy.Ceiling → Prop) (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (a : store.Assignment)
    (direct : Bool) (room : ScopeRoom a.grant.scope) :
    Exact (AssignmentTail c p a direct)
      (FollowedBy (Admission.Grant valid c p a.grant direct true) fun _ =>
        FollowedBy (Expansion.Meaning p a.grant .Unrestricted c (⟨0, by decide⟩ : Std.Usize))
          fun _ =>
          FollowedBy (Check (¬ AsWrittenForbidsScope p c a.grant.scope) .InvalidScope)
            fun _ => CheckAssignmentPrivacyMeaning p c a direct) := by
  unfold AssignmentTail
  have grantExact := Admission.check_grant limit resource bound p a.grant direct true
  have expandExact := expansion_exact reach p a.grant .Unrestricted c
    (⟨0, by decide⟩ : Std.Usize)
  have aswExact := as_written_cont_exact p c a direct room
  let kExpand : Checked policy.Rule → Result (Checked Unit) := fun r1 =>
    match r1 with
    | .Ok _ =>
      (do
        let b1 ← policy.expand.Policy.as_written_forbids_scope p c a.grant.scope
        if b1 then Result.ok (core.result.Result.Err policy.expand.PolicyError.InvalidScope)
        else policy.expand.Policy.check_assignment_privacy p c a direct)
    | .Err e => Result.ok (core.result.Result.Err e)
  have expandCont : Exact
      (policy.expand.Policy.expand p c a.grant .Unrestricted
        (⟨0, by decide⟩ : Std.Usize) >>= kExpand)
      (FollowedBy (Expansion.Meaning p a.grant .Unrestricted c (⟨0, by decide⟩ : Std.Usize))
        fun _ =>
        FollowedBy (Check (¬ AsWrittenForbidsScope p c a.grant.scope) .InvalidScope)
          fun _ => CheckAssignmentPrivacyMeaning p c a direct) := by
    refine Exact.chain expandExact (fun _ _ => rfl) ?_
    intro rule hrule
    change Exact
      (do
        let b1 ← policy.expand.Policy.as_written_forbids_scope p c a.grant.scope
        if b1 then Result.ok (core.result.Result.Err policy.expand.PolicyError.InvalidScope)
        else policy.expand.Policy.check_assignment_privacy p c a direct)
      (FollowedBy (Check (¬ AsWrittenForbidsScope p c a.grant.scope) .InvalidScope)
        fun _ => CheckAssignmentPrivacyMeaning p c a direct)
    exact aswExact
  let kGrant : Checked Unit → Result (Checked Unit) := fun r =>
    match r with
    | .Ok _ =>
      policy.expand.Policy.expand p c a.grant .Unrestricted
        (⟨0, by decide⟩ : Std.Usize) >>= kExpand
    | .Err e => Result.ok (core.result.Result.Err e)
  change Exact
    (policy.expand.check_grant c p a.grant direct true >>= fun r =>
      match r with
      | .Ok _ =>
        policy.expand.Policy.expand p c a.grant .Unrestricted
          (⟨0, by decide⟩ : Std.Usize) >>= fun r1 =>
        match r1 with
        | .Ok _ =>
          (do
            let b1 ← policy.expand.Policy.as_written_forbids_scope p c a.grant.scope
            if b1 then Result.ok (core.result.Result.Err policy.expand.PolicyError.InvalidScope)
            else policy.expand.Policy.check_assignment_privacy p c a direct)
        | .Err e => Result.ok (core.result.Result.Err e)
      | .Err e => Result.ok (core.result.Result.Err e))
    (FollowedBy (Admission.Grant valid c p a.grant direct true) fun _ =>
      FollowedBy (Expansion.Meaning p a.grant .Unrestricted c (⟨0, by decide⟩ : Std.Usize))
        fun _ =>
        FollowedBy (Check (¬ AsWrittenForbidsScope p c a.grant.scope) .InvalidScope)
          fun _ => CheckAssignmentPrivacyMeaning p c a direct)
  refine Exact.chain grantExact (fun _ _ => rfl) ?_
  intro u hu
  change Exact
    (policy.expand.Policy.expand p c a.grant .Unrestricted
      (⟨0, by decide⟩ : Std.Usize) >>= kExpand)
    (FollowedBy (Expansion.Meaning p a.grant .Unrestricted c (⟨0, by decide⟩ : Std.Usize))
      fun _ =>
      FollowedBy (Check (¬ AsWrittenForbidsScope p c a.grant.scope) .InvalidScope)
        fun _ => CheckAssignmentPrivacyMeaning p c a direct)
  exact expandCont

private theorem pure_err_eq (e : policy.expand.PolicyError) :
    (pure (core.result.Result.Err e) : Result (Checked Unit)) =
      Result.ok (core.result.Result.Err e) := rfl

private theorem check_assignment_norm (c : descriptor.Catalog)
    (valid : policy.Ceiling → Prop) (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (a : store.Assignment)
    (mode : context.Projection) (hrec : RecipientNonempty a.recipient)
    (hpriv : DirectMode mode = true → a.grant.private = false) :
    policy.expand.check_assignment c p a (DirectMode mode) =
      AssignmentTail c p a (DirectMode mode) := by
  rcases a with ⟨recipient, grant⟩
  obtain ⟨g, hg, _⟩ := (Admission.check_grant limit resource bound p grant
    (DirectMode mode) true).out
  obtain ⟨r, hr, _⟩ := Expansion.total_of_reach reach p grant .Unrestricted c
    (⟨0, by decide⟩ : Std.Usize)
  obtain ⟨b, hb, _⟩ := as_written_forbids_scope_exact p c grant.scope
  cases recipient with
  | Subject id =>
    have hne : id.val ≠ [] := hrec
    have hempty : name.Text.is_empty id = .ok false := by
      rw [AuthzProof.textIsEmpty]; simp [hne]
    cases hdir : DirectMode mode with
    | false =>
      rw [hdir] at hg
      simp [policy.expand.check_assignment, hempty, AssignmentTail,
        hg, hr, hb, bind_ok, pure_err_eq,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
      cases g <;> cases r <;> cases b <;> simp [bind_ok]
    | true =>
      have hp : grant.private = false := hpriv hdir
      rw [hdir] at hg
      simp [policy.expand.check_assignment, hempty, AssignmentTail,
        hp, hg, hr, hb, bind_ok, pure_err_eq,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
      cases g <;> cases r <;> cases b <;> simp [bind_ok]
  | Group id =>
    have hne : id.val ≠ [] := hrec
    have hempty : name.Text.is_empty id = .ok false := by
      rw [AuthzProof.textIsEmpty]; simp [hne]
    cases hdir : DirectMode mode with
    | false =>
      rw [hdir] at hg
      simp [policy.expand.check_assignment, hempty, AssignmentTail,
        hg, hr, hb, bind_ok, pure_err_eq,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
      cases g <;> cases r <;> cases b <;> simp [bind_ok]
    | true =>
      have hp : grant.private = false := hpriv hdir
      rw [hdir] at hg
      simp [policy.expand.check_assignment, hempty, AssignmentTail,
        hp, hg, hr, hb, bind_ok, pure_err_eq,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
      cases g <;> cases r <;> cases b <;> simp [bind_ok]

private theorem check_assignment_meaning_pass (valid : policy.Ceiling → Prop)
    (c : descriptor.Catalog) (p : store.Policy) (mode : context.Projection)
    (a : store.Assignment) (hrec : RecipientNonempty a.recipient)
    (hpriv : DirectMode mode = true → a.grant.private = false) :
    ∀ reply : Checked Unit,
      CheckAssignmentMeaning valid c p mode a reply ↔
      (FollowedBy (Admission.Grant valid c p a.grant (DirectMode mode) true) fun _ =>
        FollowedBy (Expansion.Meaning p a.grant .Unrestricted c (⟨0, by decide⟩ : Std.Usize))
          fun _ =>
          FollowedBy (Check (¬ AsWrittenForbidsScope p c a.grant.scope) .InvalidScope)
            fun _ => CheckAssignmentPrivacyMeaning p c a (DirectMode mode)) reply := by
  intro reply
  unfold CheckAssignmentMeaning
  constructor
  · intro h
    rcases h with ⟨e, hfirst, hout⟩ | ⟨u, hfirst, rest⟩
    · exact (hfirst.1 hrec).elim
    · cases u
      rcases rest with ⟨e, hsecond, hout⟩ | ⟨v, hsecond, next⟩
      · exact (hsecond.1 hpriv).elim
      · cases v
        exact next
  · intro h
    exact .inr ⟨(), hrec, .inr ⟨(), hpriv, h⟩⟩

private theorem check_assignment_nonempty_exact (c : descriptor.Catalog)
    (valid : policy.Ceiling → Prop) (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (a : store.Assignment)
    (mode : context.Projection) (room : ScopeRoom a.grant.scope)
    (hrec : RecipientNonempty a.recipient) :
    Exact (policy.expand.check_assignment c p a (DirectMode mode))
      (CheckAssignmentMeaning valid c p mode a) := by
  cases hdir : DirectMode mode with
  | false =>
    have hpriv : DirectMode mode = true → a.grant.private = false := by
      intro h; rw [hdir] at h; cases h
    have norm := check_assignment_norm c valid limit resource bound reach p a mode hrec hpriv
    have normF : policy.expand.check_assignment c p a false =
        AssignmentTail c p a false := by simpa [hdir] using norm
    have tail := check_assignment_tail_exact c valid limit resource bound reach p a false room
    have mIff := check_assignment_meaning_pass valid c p mode a hrec hpriv
    have mIffF : ∀ reply, CheckAssignmentMeaning valid c p mode a reply ↔
        (FollowedBy (Admission.Grant valid c p a.grant false true) fun _ =>
          FollowedBy (Expansion.Meaning p a.grant .Unrestricted c (⟨0, by decide⟩ : Std.Usize))
            fun _ =>
            FollowedBy (Check (¬ AsWrittenForbidsScope p c a.grant.scope) .InvalidScope)
              fun _ => CheckAssignmentPrivacyMeaning p c a false) reply := by
      intro reply; simpa [hdir] using mIff reply
    refine ⟨?_, ?_⟩
    · rw [normF]; exact tail.total
    · intro reply
      rw [normF, tail.iff]
      exact (mIffF reply).symm
  | true =>
    by_cases hp : a.grant.private = true
    · have call : policy.expand.check_assignment c p a true =
          .ok (.Err .InvalidPrivacy) := by
        rcases a with ⟨recipient, grant⟩
        have hp' : grant.private = true := hp
        cases recipient with
        | Subject id =>
          have hne : id.val ≠ [] := hrec
          have hempty : name.Text.is_empty id = .ok false := by
            rw [AuthzProof.textIsEmpty]; simp [hne]
          simp [policy.expand.check_assignment, hp', hempty]
        | Group id =>
          have hne : id.val ≠ [] := hrec
          have hempty : name.Text.is_empty id = .ok false := by
            rw [AuthzProof.textIsEmpty]; simp [hne]
          simp [policy.expand.check_assignment, hp', hempty]
      refine .of_result call ?_
      intro reply
      cases reply <;>
        simp [CheckAssignmentMeaning, FollowedBy, Check, hrec, hdir, hp]
    · have hpF : a.grant.private = false := by
        cases h : a.grant.private with
        | true => exact (hp h).elim
        | false => rfl
      have hpriv : DirectMode mode = true → a.grant.private = false := fun _ => hpF
      have norm := check_assignment_norm c valid limit resource bound reach p a mode hrec hpriv
      have normT : policy.expand.check_assignment c p a true =
          AssignmentTail c p a true := by simpa [hdir] using norm
      have tail := check_assignment_tail_exact c valid limit resource bound reach p a true room
      have mIff := check_assignment_meaning_pass valid c p mode a hrec hpriv
      have mIffT : ∀ reply, CheckAssignmentMeaning valid c p mode a reply ↔
          (FollowedBy (Admission.Grant valid c p a.grant true true) fun _ =>
            FollowedBy (Expansion.Meaning p a.grant .Unrestricted c (⟨0, by decide⟩ : Std.Usize))
              fun _ =>
              FollowedBy (Check (¬ AsWrittenForbidsScope p c a.grant.scope) .InvalidScope)
                fun _ => CheckAssignmentPrivacyMeaning p c a true) reply := by
        intro reply; simpa [hdir] using mIff reply
      refine ⟨?_, ?_⟩
      · rw [normT]; exact tail.total
      · intro reply
        rw [normT, tail.iff]
        exact (mIffT reply).symm

private theorem check_assignment_exact (c : descriptor.Catalog)
    (valid : policy.Ceiling → Prop) (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (a : store.Assignment)
    (mode : context.Projection) (room : ScopeRoom a.grant.scope) :
    Exact (policy.expand.check_assignment c p a (DirectMode mode))
      (CheckAssignmentMeaning valid c p mode a) := by
  cases hrecip : a.recipient with
  | Subject id =>
    by_cases empty : id.val = []
    · have call : policy.expand.check_assignment c p a (DirectMode mode) =
          .ok (.Err .InvalidSubject) := by
        rw [show a = ⟨a.recipient, a.grant⟩ from rfl, hrecip]
        simp [policy.expand.check_assignment, textIsEmpty, empty]
      refine .of_result call ?_
      intro reply
      cases reply <;>
        simp [CheckAssignmentMeaning, FollowedBy, Check, RecipientNonempty, hrecip, empty]
    · have nonempty : RecipientNonempty a.recipient := by rw [hrecip]; exact empty
      exact check_assignment_nonempty_exact c valid limit resource bound reach p a mode room nonempty
  | Group id =>
    by_cases empty : id.val = []
    · have call : policy.expand.check_assignment c p a (DirectMode mode) =
          .ok (.Err .InvalidSubject) := by
        rw [show a = ⟨a.recipient, a.grant⟩ from rfl, hrecip]
        simp [policy.expand.check_assignment, textIsEmpty, empty]
      refine .of_result call ?_
      intro reply
      cases reply <;>
        simp [CheckAssignmentMeaning, FollowedBy, Check, RecipientNonempty, hrecip, empty]
    · have nonempty : RecipientNonempty a.recipient := by rw [hrecip]; exact empty
      exact check_assignment_nonempty_exact c valid limit resource bound reach p a mode room nonempty


private theorem check_assignment_privacy_meaning_unique
    (p : store.Policy) (c : descriptor.Catalog) (a : store.Assignment) (direct : Bool)
    {x y : Checked Unit}
    (hx : CheckAssignmentPrivacyMeaning p c a direct x)
    (hy : CheckAssignmentPrivacyMeaning p c a direct y) : x = y := by
  cases x with
  | Ok u =>
    cases y with
    | Ok v => cases u; cases v; rfl
    | Err e =>
      cases e <;> simp_all [CheckAssignmentPrivacyMeaning] <;>
        first
        | (rcases hy with ⟨out, sel, key, first⟩;
            exact (first.1 (hx.2 out sel key first.mem)).elim)
        | (rcases hx with ⟨out, sel, key, first⟩;
            exact (first.1 (hy.2 out sel key first.mem)).elim)
  | Err e =>
    cases y with
    | Ok u =>
      cases e <;> simp_all [CheckAssignmentPrivacyMeaning] <;>
        first
        | (rcases hy with ⟨out, sel, key, first⟩;
            exact (first.1 (hx.2 out sel key first.mem)).elim)
        | (rcases hx with ⟨out, sel, key, first⟩;
            exact (first.1 (hy.2 out sel key first.mem)).elim)
    | Err e' =>
      cases e <;> cases e' <;> simp_all [CheckAssignmentPrivacyMeaning]

private theorem followed_unique_gen {α β ε : Type}
    {first : core.result.Result α ε → Prop}
    {next : α → core.result.Result β ε → Prop}
    (firstUnique : ∀ ⦃a b⦄, first a → first b → a = b)
    (nextUnique : ∀ x, first (.Ok x) → ∀ ⦃a b⦄, next x a → next x b → a = b)
    {a b : core.result.Result β ε}
    (left : FollowedBy first next a) (right : FollowedBy first next b) : a = b := by
  rcases left with ⟨e, h, rfl⟩ | ⟨x, h, later⟩ <;>
    rcases right with ⟨e', h', rfl⟩ | ⟨x', h', later'⟩
  · cases firstUnique h h'
    rfl
  · cases firstUnique h h'
  · cases firstUnique h h'
  · have hv := firstUnique h h'
    injection hv with hx'
    subst x'
    exact nextUnique x h later later'

private theorem check_assignment_meaning_unique (c : descriptor.Catalog)
    (valid : policy.Ceiling → Prop) (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (a : store.Assignment)
    (mode : context.Projection) {x y : Checked Unit}
    (hx : CheckAssignmentMeaning valid c p mode a x)
    (hy : CheckAssignmentMeaning valid c p mode a y) : x = y := by
  unfold CheckAssignmentMeaning at hx hy
  refine followed_unique_gen (fun {_ _} => check_unique_reg) ?_ hx hy
  intro u hu a1 b1 ha hb
  refine followed_unique_gen (fun {_ _} => check_unique_reg) ?_ ha hb
  intro v hv a2 b2 ha2 hb2
  refine followed_unique_gen (fun {_ _} => (Admission.check_grant limit resource bound p a.grant
    (DirectMode mode) true).unique) ?_ ha2 hb2
  intro w hw a3 b3 ha3 hb3
  refine followed_unique_gen (fun {_ _} => (expansion_exact reach p a.grant .Unrestricted c
    (⟨0, by decide⟩ : Std.Usize)).unique) ?_ ha3 hb3
  intro rule hrule a4 b4 ha4 hb4
  refine followed_unique_gen (fun {_ _} => check_unique_reg) ?_ ha4 hb4
  intro z hz a5 b5 ha5 hb5
  exact check_assignment_privacy_meaning_unique p c a (DirectMode mode) ha5 hb5

universe u

private theorem entry_scan_mem {α : Type u}
    (invalid : α → policy.expand.PolicyError → Prop)
    (body : Iter α → Result (ControlFlow (Iter α) (Checked Unit)))
    (empty : body ⟨[]⟩ = .ok (.done (.Ok ())))
    (entries : List α)
    (step : ∀ x ∈ entries, ∀ xs,
      (¬ (∃ e, invalid x e) ∧ body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) ∨
      (∃ e, invalid x e ∧ body ⟨x :: xs⟩ = .ok (.done (.Err e)))) :
    ∃ n r, n ≤ entries.length + 1 ∧ Runs body ⟨entries⟩ n (.ok r) ∧
      Authoring.EntryListMeaning invalid entries r := by
  induction entries with
  | nil => exact ⟨1, .Ok (), Nat.le_refl _, .done empty, by simp [Authoring.EntryListMeaning]⟩
  | cons x xs ih =>
    rcases step x List.mem_cons_self xs with ⟨valid, more⟩ | ⟨e, bad, stop⟩
    · obtain ⟨n, r, fit, run, spec⟩ :=
        ih (fun y hy => step y (List.mem_cons_of_mem x hy))
      refine ⟨n + 1, r, Nat.succ_le_succ fit, .cont more run, ?_⟩
      cases r with
      | Ok _ =>
        intro entry member
        rcases List.mem_cons.mp member with rfl | tail
        · exact valid
        · exact spec _ tail
      | Err _ => simpa [Authoring.EntryListMeaning, Scan.First.cons, valid] using spec
    · exact ⟨1, .Err e, by simp, .done stop, x,
        Scan.First.cons.mpr (.inl ⟨rfl, e, bad⟩), bad⟩

private theorem scan_first_congr {α : Type u} {P Q : α → Prop} {xs : List α}
    (h : ∀ x ∈ xs, P x ↔ Q x) {x : α} :
    Scan.First P xs x ↔ Scan.First Q xs x := by
  constructor
  · rintro ⟨px, before, after, split, earlier⟩
    have memx : x ∈ xs := by rw [split]; simp
    exact ⟨(h x memx).mp px, before, after, split, fun y hy qy => by
      have memy : y ∈ xs := by rw [split]; simp [hy]
      exact earlier y hy ((h y memy).mpr qy)⟩
  · rintro ⟨qx, before, after, split, earlier⟩
    have memx : x ∈ xs := by rw [split]; simp
    exact ⟨(h x memx).mpr qx, before, after, split, fun y hy py => by
      have memy : y ∈ xs := by rw [split]; simp [hy]
      exact earlier y hy ((h y memy).mp py)⟩

private theorem list_check_exact_mem {α : Type u} (check : α → Checked Unit → Prop)
    (body : Iter α → Result (ControlFlow (Iter α) (Checked Unit)))
    (empty : body ⟨[]⟩ = .ok (.done (.Ok ())))
    (unique : ∀ x ⦃a b⦄, check x a → check x b → a = b)
    (entries : List α)
    (step : ∀ x ∈ entries, ∀ xs, ∃ r, check x r ∧
      body ⟨x :: xs⟩ = .ok (match r with | .Ok _ => .cont ⟨xs⟩ | .Err _ => .done r)) :
    Exact (loop body ⟨entries⟩) (ListCheckEntries check entries) := by
  have passes (x : α) (hx : x ∈ entries) :
      (¬ ∃ e, check x (.Err e)) ↔ check x (.Ok ()) := by
    constructor
    · intro noError
      obtain ⟨r, spec, _⟩ := step x hx []
      cases r with
      | Ok u => cases u; exact spec
      | Err e => exact (noError ⟨e, spec⟩).elim
    · intro good
      rintro ⟨_, bad⟩
      cases unique x good bad
  obtain ⟨_, reply, budget, run, meaning⟩ := entry_scan_mem
    (fun x e => check x (.Err e)) body empty entries (by
      intro x hx xs
      obtain ⟨r, spec, effect⟩ := step x hx xs
      cases r with
      | Ok u => cases u; exact .inl ⟨(passes x hx).mpr spec, effect⟩
      | Err e => exact .inr ⟨e, spec, effect⟩)
  have point (x : α) (hx : x ∈ entries) :
      (∃ e, check x (.Err e)) ↔ ¬ check x (.Ok ()) := by
    constructor
    · rintro ⟨e, bad⟩ good; cases unique x good bad
    · intro ngood
      have nno : ¬ ¬ ∃ e, check x (.Err e) := by
        intro no; exact ngood ((passes x hx).mp no)
      exact Classical.not_not.mp nno
  have meaning_iff (r : Checked Unit) :
      Authoring.EntryListMeaning (fun x e => check x (.Err e)) entries r ↔
        ListCheckEntries check entries r := by
    cases r with
    | Ok _ =>
      simp only [Authoring.EntryListMeaning, ListCheckEntries]
      constructor
      · intro no x hx; exact (passes x hx).mp (no x hx)
      · intro all x hx; exact (passes x hx).mpr (all x hx)
    | Err e =>
      simp only [Authoring.EntryListMeaning, ListCheckEntries]
      constructor
      · rintro ⟨x, first, bad⟩
        have hEq := scan_first_congr (P := fun y => ∃ e, check y (.Err e))
          (Q := fun y => ¬ check y (.Ok ())) (xs := entries) (x := x)
          (fun y hy => point y hy)
        exact ⟨x, hEq.mp first, bad⟩
      · rintro ⟨x, first, bad⟩
        have hEq := scan_first_congr (P := fun y => ∃ e, check y (.Err e))
          (Q := fun y => ¬ check y (.Ok ())) (xs := entries) (x := x)
          (fun y hy => point y hy)
        exact ⟨x, hEq.mpr first, bad⟩
  exact .of_total ⟨reply, run.iterate_eq budget, (meaning_iff _).mp meaning⟩
    (fun _ _ a b => Authoring.list_unique
      (invalid := fun x e => check x (.Err e))
      (fun a b => core.result.Result.Err.inj (unique _ a b))
      ((meaning_iff _).mpr a) ((meaning_iff _).mpr b))


/-! ## Full policy validation -/

def Capacity (p : store.Policy) : Prop :=
  p.bindings.val.length ≤ 262144

def ValidateMeaning (valid : policy.Ceiling → Prop) (c : descriptor.Catalog)
    (p : store.Policy) (mode : context.Projection) (reply : Checked Unit) : Prop :=
  letI : Decidable (Capacity p) := inferInstanceAs (Decidable (p.bindings.val.length ≤ 262144))
  if Capacity p then
    (FollowedBy (Roles.RolesMeaning c p) fun _ =>
      FollowedBy (Registration.SitesMeaning valid c p) fun _ =>
      FollowedBy (ListCheckEntries (BoundaryCheck c) p.boundaries.val) fun _ =>
      FollowedBy (ListCheckEntries (VisibleParentCheck c) p.visible_parents.val) fun _ =>
      FollowedBy (ListCheckEntries MembershipCheck p.memberships.val) fun _ =>
      FollowedBy (ListCheckEntries (AsWrittenCheck c) p.as_written_types.val) fun _ =>
        ListCheckEntries (CheckAssignmentMeaning valid c p mode) p.bindings.val) reply
  else reply = .Err .Capacity

private theorem bindings_exact (c : descriptor.Catalog)
    (valid : policy.Ceiling → Prop) (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy)
    (mode : context.Projection) (validationRoom : ValidationRoom p) :
    Exact
      (policy.expand.validate_loop ⟨p.bindings.val⟩ c p.roles p.bindings p.memberships
        p.boundaries p.visible_parents p.ceilings p.as_written_types (DirectMode mode))
      (ListCheckEntries (CheckAssignmentMeaning valid c p mode) p.bindings.val) := by
  let body := fun iter : Iter store.Assignment =>
    policy.expand.validate_loop.body c p.roles p.bindings p.memberships p.boundaries
      p.visible_parents p.ceilings p.as_written_types (DirectMode mode) iter
  apply list_check_exact_mem (CheckAssignmentMeaning valid c p mode) body
  · simp [body, policy.expand.validate_loop.body, IteratorSliceIter.next_nil]
  · intro a x y hx hy
    exact check_assignment_meaning_unique c valid limit resource bound reach p a mode hx hy
  · intro a ha xs
    have roomA : ScopeRoom a.grant.scope := validationRoom a ha
    obtain ⟨reply, hcall, hmeaning⟩ :=
      (check_assignment_exact c valid limit resource bound reach p a mode roomA).out
    refine ⟨reply, hmeaning, ?_⟩
    have hp : (⟨p.roles, p.bindings, p.memberships, p.boundaries,
        p.visible_parents, p.ceilings, p.as_written_types⟩ : store.Policy) = p := rfl
    cases reply with
    | Ok u =>
      cases u
      simp [body, policy.expand.validate_loop.body, IteratorSliceIter.next_cons, bind_ok,
        hp, hcall, core.result.Result.Insts.CoreOpsTry.branch]
    | Err e =>
      simp [body, policy.expand.validate_loop.body, IteratorSliceIter.next_cons, bind_ok,
        hp, hcall, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]

theorem validate_exact (c : descriptor.Catalog)
    (valid : policy.Ceiling → Prop) (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (boundaries : BoundaryGrammarRoom)
    (p : store.Policy) (mode : context.Projection) (validationRoom : ValidationRoom p) :
    Exact (policy.expand.validate c p mode) (ValidateMeaning valid c p mode) := by
  unfold ValidateMeaning
  have within : ¬ (⟨262144, by decide⟩ : Std.Usize) < alloc.vec.Vec.len p.bindings ↔
      Capacity p := Nat.not_lt
  by_cases capacity : Capacity p
  · simp only [ite_eq_left capacity, policy.expand.validate,
      ite_eq_right (within.mpr capacity)]
    obtain ⟨roleReply, hrole, roleSpec⟩ := Roles.roles c bound p
    have rolesExact : Exact (policy.expand.Policy.validate_roles p c)
        (Roles.RolesMeaning c p) :=
      ⟨⟨roleReply, hrole⟩, Roles.roles_iff c bound p⟩
    refine Exact.chain rolesExact (by intros; rfl) ?_
    intro u _
    simp only [bind_ok]
    refine Exact.chain (Registration.validate_sites limit resource p) (by intros; rfl) ?_
    intro u1 _
    refine Exact.chain (validate_boundaries_exact c p boundaries) (by intros; rfl) ?_
    intro u2 _
    refine Exact.chain (validate_visible_parents_exact c p) (by intros; rfl) ?_
    intro u3 _
    refine Exact.chain (validate_memberships_exact p) (by intros; rfl) ?_
    intro u4 _
    refine Exact.chain (validate_as_written_exact c p) (by intros; rfl) ?_
    intro u5 _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, alloc.vec.Vec.deref_eq,
      core.slice.Slice.iter]
    cases mode with
    | Direct =>
      simpa [DirectMode, alloc.vec.Vec.deref_eq, core.slice.Slice.iter] using
        bindings_exact c valid limit resource bound reach p .Direct validationRoom
    | Indexed profile budget =>
      simpa [DirectMode, alloc.vec.Vec.deref_eq, core.slice.Slice.iter] using
        bindings_exact c valid limit resource bound reach p (.Indexed profile budget) validationRoom
  · have overflow : (⟨262144, by decide⟩ : Std.Usize) < alloc.vec.Vec.len p.bindings :=
      Nat.lt_of_not_ge capacity
    have computed : policy.expand.validate c p mode = .ok (.Err .Capacity) := by
      simp only [policy.expand.validate, ite_eq_left overflow]
    refine .of_result computed ?_
    intro reply
    simp [capacity]


/-! ## Registration handlers and constructors -/

private theorem contains_handler_exact (values : Slice name.Text) (id : name.Text) :
    ∃ b, server.contains values id = .ok b ∧ (b = true ↔ id ∈ values.val) := by
  obtain ⟨b, hb, hs⟩ := ServerHelpers.contains_exact values id
  refine ⟨b, hb, ?_⟩
  rw [hs]
  simp

private theorem handler_step (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) (h : server.Handlers) (errors : policy.ErrorPolicy)
    (m : descriptor.Method) (xs : List descriptor.Method) :
    let run := server.Server.register_loop.body c p mode h errors ⟨m :: xs⟩
    (Registration.HandlerReady h m ∧ run = .ok (.cont ⟨xs⟩)) ∨
    (¬ Registration.HandlerReady h m ∧ run = .ok (.done (.Err .MissingHandler))) := by
  dsimp only
  cases disposition : m.disposition with
  | HandlerPolicy id =>
    obtain ⟨b, found, which⟩ := contains_handler_exact h.policies id
    have ready : Registration.HandlerReady h m ↔ b = true := by
      simp [Registration.HandlerReady, disposition, which]
    simp only [server.Server.register_loop.body, IteratorSliceIter.next_cons, bind_ok,
      disposition, alloc.vec.Vec.deref_eq, found, ready]
    cases b <;> simp
  | Requirements | Unimplemented | Undeclared =>
    exact .inl ⟨by simp [Registration.HandlerReady, disposition], by
      simp [server.Server.register_loop.body, disposition]⟩

private theorem handler_loop_exact (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) (h : server.Handlers) (errors : policy.ErrorPolicy) :
    Exact (server.Server.register_loop ⟨c.methods.val⟩ c p mode h errors)
      (Registration.HandlerMeaning c p mode h errors c.methods.val) := by
  let body := server.Server.register_loop.body c p mode h errors
  have scan (methods : List descriptor.Method) :
      ∃ n r, n ≤ methods.length + 1 ∧ Runs body ⟨methods⟩ n (.ok r) ∧
        Registration.HandlerMeaning c p mode h errors methods r := by
    induction methods with
    | nil =>
      exact ⟨1, .Ok ⟨c, p, mode, h, errors⟩, Nat.le_refl _, .done rfl, rfl, by simp⟩
    | cons m xs ih =>
      rcases handler_step c p mode h errors m xs with ⟨ready, next⟩ | ⟨missing, stop⟩
      · obtain ⟨n, reply, budget, run, meaning⟩ := ih
        refine ⟨n + 1, reply, Nat.succ_le_succ budget, .cont next run, ?_⟩
        cases reply <;> simpa [Registration.HandlerMeaning, Scan.First.cons, ready] using meaning
      · exact ⟨1, .Err .MissingHandler, by simp, .done stop,
          rfl, m, Scan.First.cons.mpr (.inl ⟨rfl, missing⟩)⟩
  obtain ⟨_, reply, budget, run, spec⟩ := scan c.methods.val
  refine .of_total ⟨reply, run.iterate_eq budget, spec⟩ ?_
  intro a b ha hb
  cases a <;> cases b <;> simp only [Registration.HandlerMeaning] at ha hb
  · exact congrArg core.result.Result.Ok (ha.1.trans hb.1.symm)
  · obtain ⟨m, missing⟩ := hb.2
    exact (missing.1 (ha.2 m missing.mem)).elim
  · obtain ⟨m, missing⟩ := ha.2
    exact (missing.1 (hb.2 m missing.mem)).elim
  · exact congrArg core.result.Result.Err (ha.1.trans hb.1.symm)

def RegisterMeaning (valid : policy.Ceiling → Prop) (c : descriptor.Catalog)
    (p : store.Policy) (mode : context.Projection) (h : server.Handlers)
    (errors : policy.ErrorPolicy) : Checked server.Server → Prop :=
  FollowedBy (ValidateMeaning valid c p mode) fun _ =>
    Registration.HandlerMeaning c p mode h errors c.methods.val

theorem register_exact (c : descriptor.Catalog)
    (valid : policy.Ceiling → Prop) (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (boundaries : BoundaryGrammarRoom)
    (p : store.Policy) (mode : context.Projection) (handlers : server.Handlers)
    (errors : policy.ErrorPolicy) (validationRoom : ValidationRoom p) :
    Exact (server.Server.register c p mode handlers errors)
      (RegisterMeaning valid c p mode handlers errors) := by
  unfold server.Server.register RegisterMeaning
  refine Exact.chain
    (validate_exact c valid limit resource bound reach boundaries p mode validationRoom)
    (by intros; rfl) ?_
  intro u _
  have hloop := handler_loop_exact c p mode handlers errors
  have methods : descriptor.Catalog.impl.methods c = .ok c.methods := rfl
  simpa [methods, into_iter_eq_ok] using hloop

def NewMeaning (valid : policy.Ceiling → Prop) (c : descriptor.Catalog)
    (p : store.Policy) : Checked server.Server → Prop :=
  RegisterMeaning valid c p .Direct Registration.NoHandlers .FailClosed

theorem new_exact (c : descriptor.Catalog)
    (valid : policy.Ceiling → Prop) (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (boundaries : BoundaryGrammarRoom)
    (p : store.Policy) (validationRoom : ValidationRoom p) :
    Exact (server.Server.new c p) (NewMeaning valid c p) := by
  rewrite [Construction.direct]
  exact register_exact c valid limit resource bound reach boundaries p .Direct
    Registration.NoHandlers .FailClosed validationRoom


/-! ## Deployment handler readiness -/

def RpcListed (method : descriptor.Method) (values : Slice name.Text) : Prop :=
  method.rpc ∈ values.val ∨
    ∃ t, server.rpc_short method.rpc = .ok t ∧ t ∈ values.val

private theorem contains_rpc_listed_exact (method : descriptor.Method)
    (values : Slice name.Text) :
    ∃ b, server.contains_rpc method values = .ok b ∧
      (b = true ↔ RpcListed method values) :=
  Rpc.contains_rpc_exact method values

private theorem contains_rpc_update_disposition (m : descriptor.Method)
    (d : descriptor.Disposition) (values : Slice name.Text) :
    server.contains_rpc { m with disposition := d } values =
      server.contains_rpc m values := rfl

private theorem wildcard_get_update_disposition (m : descriptor.Method)
    (d : descriptor.Disposition) :
    server.wildcard_get { m with disposition := d } =
      server.wildcard_get m := rfl

private theorem contains_rpc_update_batch (m : descriptor.Method)
    (d : descriptor.Disposition) (batch : descriptor.Batch)
    (ps : descriptor.PartialSuccess) (values : Slice name.Text) :
    server.contains_rpc
      { m with disposition := d, batch := some { batch with «partial» := ps } } values =
      server.contains_rpc m values := rfl

private theorem wildcard_get_update_batch (m : descriptor.Method)
    (d : descriptor.Disposition) (batch : descriptor.Batch)
    (ps : descriptor.PartialSuccess) :
    server.wildcard_get
      { m with disposition := d, batch := some { batch with «partial» := ps } } =
      server.wildcard_get m := rfl

def DeployableMethodOK (h : server.Handlers) (method : descriptor.Method) : Prop :=
  method.disposition ≠ .Undeclared ∧
  (core.option.Option.is_some method.item_filter = true →
    RpcListed method h.item_filters) ∧
  (∀ batch, method.batch = some batch → batch.partial ≠ .Never →
    RpcListed method h.partial_batches) ∧
  ((∃ req ∈ method.requirements.val, ServerScans.WildcardGetRule req) →
    RpcListed method h.wildcard_gets)

def DeployableMeaning (h : server.Handlers) (methods : List descriptor.Method) :
    Checked Unit → Prop :=
  ListCheckEntries (fun m => Check (DeployableMethodOK h m) .MissingHandler) methods

end AuthzProof.RegistrationGeneral
