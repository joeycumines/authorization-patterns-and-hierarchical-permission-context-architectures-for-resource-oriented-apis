module
public import AuthzProof.GrantRules

/-! §3.6. Evidence from a stored read. A direct permit does not require
    prior visibility of the grant site. A group permit requires an already
    visible strict ancestor. An applicable forbid defeats either one. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Hierarchy Selection Assignments

structure ScopeNames (p : Policy) : Prop where
  assignments : ∀ a ∈ p.bindings.val, Canonical a.grant.scope
  parents : ∀ e ∈ p.visible_parents.val, Canonical e.scope

def Known (ns : Slice name.Name) := ∀ n ∈ ns.val, Canonical n

theorem same_name {a b : name.Name} (ha : Canonical a) (hb : Canonical b) :
    Tests (name.Name.Insts.CoreCmpPartialEqName.eq a b) (a = b) := by
  refine ⟨_,nameEquality a b,?_⟩
  rw [← nameEqualityTrue ha hb,nameEquality,Result.ok.injEq]

theorem contains_name {xs} (known : Known xs) {n} (valid : Canonical n) :
    Tests (core.slice.Slice.contains name.Name.Insts.CoreCmpPartialEqName xs n) (n ∈ xs.val) := by
  obtain ⟨b,run,iff⟩ := Membership.total name.Name.Insts.CoreCmpPartialEqName xs n (· = n)
    (fun x hx => same_name (known x hx) valid)
  exact ⟨b,run,by simpa using iff⟩

theorem strict {a b : name.Name} (ha : Canonical a) (hb : Canonical b) :
    Tests (policy.expand.strict_descendant a b) (Covers a b ∧ a ≠ b) := by
  obtain ⟨p,run,iff⟩ := prefixTest a b
  obtain ⟨e,eq,same⟩ := same_name ha hb
  have ne : core.cmp.impls.PartialEqShared.ne name.Name.Insts.CoreCmpPartialEqName a b = .ok (!e) := by
    change (name.Name.Insts.CoreCmpPartialEqName.eq a b >>= _) = _
    rw [eq];rfl
  cases p <;> cases e <;> simp [Tests,policy.expand.strict_descendant,run,ne,← iff,Ne,← same]

private theorem allowed (p : Policy) (g : policy.Grant) (k : descriptor.Key) :
    ∃ answer, policy.expand.Policy.permitted p g k .Unrestricted = .ok answer ∧
      (answer = .Ok true ↔ Kept p g .Unrestricted k ∧ ¬ Conflict p g .Unrestricted k) := by
  rcases Expansion.attenuation reach p g k .Unrestricted with ⟨conflict,run⟩ | ⟨lost,run⟩ | ⟨yes,no,run⟩
  · exact ⟨_,run,by simp [conflict]⟩
  · exact ⟨_,run,by simp [lost]⟩
  exact ⟨_,run,by simp [yes,no]⟩

theorem attests (p : Policy) (a : Assignment) (ha : Canonical a.grant.scope)
    (k : descriptor.Key) {n} (hn : Canonical n) {xs} (known : Known xs) :
    Tests (policy.expand.Policy.proves_read p a k n xs) (Attests p (· ∈ xs.val) n k a) := by
  obtain ⟨cross,atBoundary,boundary⟩ := crosses p k.permission.key a.grant.scope
  obtain ⟨ans,run,pass⟩ := allowed p a.grant k
  have tail : Tests (match a.recipient with
    | .Subject _ => Result.ok true
    | .Group _ => do
      let below ← policy.expand.strict_descendant a.grant.scope n
      if below then core.slice.Slice.contains name.Name.Insts.CoreCmpPartialEqName xs a.grant.scope
      else Result.ok false)
    (∀ g, a.recipient = .Group g → Covers a.grant.scope n ∧ a.grant.scope ≠ n ∧ a.grant.scope ∈ xs.val) := by
    obtain ⟨b,exec,spec⟩ := strict ha hn
    obtain ⟨m,mem,iff⟩ := contains_name known ha
    cases a.recipient with
    | Subject _ => exact ⟨true,rfl,by simp⟩
    | Group _ =>
      simp only [Tests,exec,bind_ok,mem,← and_assoc,← spec,← iff]
      cases b <;> cases m <;> simp
  unfold Tests policy.expand.Policy.proves_read Attests
  by_cases hidden : a.grant.private = true
  · exact ⟨false,by simp [hidden],by simp [hidden]⟩
  cases cond : a.grant.predicate with
  | some _ => exact ⟨false,by simp [hidden,core.option.Option.is_some],by simp⟩
  | none =>
    cases fallible : a.grant.may_error
    case true => exact ⟨false,by simp [hidden,core.option.Option.is_some],by simp⟩
    simp only [Bool.eq_false_iff.mpr hidden,core.option.Option.is_some,atBoundary,run,bind_ok,
      Bool.false_eq_true,ite_false,← boundary,true_and,← and_assoc]
    cases cross with
    | true => exact ⟨_,rfl,by simp⟩
    | false =>
      rw [show ¬ false = true ↔ True by simp]
      simp only [true_and]
      rw [← pass]
      rcases ans with (_ | _) | _
      · exact ⟨false,rfl,by simp⟩
      · rw [and_iff_right rfl]
        exact tail.same (by simp [and_assoc])
      · exact ⟨false,rfl,by simp⟩

private abbrev readBody (p : Policy) (subject : Str) (candidate target : name.Name) (k : descriptor.Key)
    (xs : Slice name.Name) (state : core.slice.iter.Iter Assignment × Bool) :=
  policy.expand.Policy.requirement_readable_loop.body p.roles p.bindings p.memberships p.boundaries
    p.visible_parents p.ceilings p.as_written_types subject candidate target k xs state.1 state.2

private theorem read_turn {p : Policy} (subject : Str) {candidate} (hn : Canonical candidate)
    (target : name.Name) (k : descriptor.Key) {xs} (known : Known xs)
    (a : Assignment) (ha : Canonical a.grant.scope) (rest : List Assignment) (prior : Bool) :
    let checked := readBody p subject candidate target k xs (⟨a::rest⟩,prior)
    let applies := Applies p subject k target a
    (applies ∧ a.grant.effect = .Forbid ∧ checked = .ok (.done false)) ∨
    (∃ next, checked = .ok (.cont (⟨rest⟩,next)) ∧ (applies → a.grant.effect = .Permit) ∧
      (next = true ↔ prior = true ∨ applies ∧ Attests p (· ∈ xs.val) candidate k a)) := by
  obtain ⟨m,memberCall,memberSpec⟩ := member p subject a.recipient
  obtain ⟨c,coverCall,coverSpec⟩ := prefixTest a.grant.scope target
  obtain ⟨s,selectCall,selectSpec⟩ := Selection.grant p a.grant k.permission
  obtain ⟨e,proofCall,proofSpec⟩ := attests p a ha k hn known
  have forbid : policy.Effect.Insts.CoreCmpPartialEqEffect.eq a.grant.effect .Forbid =
      .ok (match a.grant.effect with | .Permit => false | .Forbid => true) := by
    cases a.grant.effect <;> rfl
  cases p
  simp only [readBody,policy.expand.Policy.requirement_readable_loop.body,
    core.slice.iter.IteratorSliceIter.next_cons,bind_ok,memberCall,coverCall,selectCall,proofCall,forbid,
    Applies,← memberSpec,← coverSpec,← selectSpec,← proofSpec]
  cases m <;> cases c <;> cases s <;> simp
  cases a.grant.effect <;> cases e <;> simp

theorem holds {p : Policy} (names : ScopeNames p) (subject : Str) {candidate} (hn : Canonical candidate)
    (target : name.Name) (k : descriptor.Key) {xs} (known : Known xs) :
    Tests (policy.expand.Policy.requirement_readable p subject candidate target k xs)
      (Holds p subject (· ∈ xs.val) candidate k target) := by
  let body := readBody p subject candidate target k xs
  let applies := Applies p subject k target
  let good := Attests p (· ∈ xs.val) candidate k
  suffices aux : ∀ (bindings : List Assignment) (prior : Bool),
      (∀ a ∈ bindings, Canonical a.grant.scope) →
      Tests (loop body (⟨bindings⟩,prior))
        ((prior = true ∨ ∃ a ∈ bindings, applies a ∧ good a) ∧
          ∀ a ∈ bindings, applies a → a.grant.effect = .Permit) by
    exact (aux p.bindings.val false names.assignments).same (by simp [applies,good,Holds])
  intro bindings
  induction bindings with
  | nil => exact fun prior _ => ⟨prior,rfl,by simp⟩
  | cons a rest ih =>
    intro prior valid
    change Tests (iterate body (rest.length+1+1) (⟨a::rest⟩,prior)) _
    rcases read_turn (p := p) subject hn target k known a (valid _ List.mem_cons_self) rest prior with
      ⟨yes,no,stop⟩ | ⟨next,go,allowed,kept⟩
    · exact ⟨false,SchemaRules.iterate_done stop,iff_of_false Bool.false_ne_true (fun h => by
        have := h.2 a List.mem_cons_self yes;rw [no] at this;cases this)⟩
    rw [SchemaRules.iterate_step go]
    refine (ih next (fun _ h => valid _ (List.mem_cons_of_mem _ h))).same ?_
    simp [kept,applies,good,or_assoc]
    exact fun _ _ => allowed

#print axioms holds
end AuthzProof.Grants
