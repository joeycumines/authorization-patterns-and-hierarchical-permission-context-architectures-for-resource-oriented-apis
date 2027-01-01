module
public import AuthzProof.Proposition

/-!
Stored bindings at one snapshot. Group membership is tested on the same
subject as direct assignments. Two physical bindings that happen to expand
to identical keys still occupy distinct positions in the roster.
-/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.Proposition AuthzProof.Expansion
namespace AuthzProof.Assignments

def Member (p : policy.document.Policy) (principal : Str) : policy.document.Recipient → Prop
  | .Subject id => id = principal
  | .Group group => ∃ link ∈ p.memberships.val, link.group = group ∧ link.subject = principal

theorem member (p : policy.document.Policy) (principal : Str) (who : policy.document.Recipient) :
    ∃ b, policy.expand.Policy.subject_member p principal who = .ok b ∧ (b = true ↔ Member p principal who) := by
  cases who with
  | Subject id =>
    refine ⟨decide (id = principal), ?_, by simp [Member]⟩
    exact Lookup.equal id principal
  | Group group =>
    apply Scan.any (policy.expand.Policy.group_contains_loop.body group principal)
      (fun link => link.group = group ∧ link.subject = principal) rfl _ p.memberships.val
    intro link rest
    by_cases g : link.group = group <;> by_cases s : link.subject = principal <;>
      simp [policy.expand.Policy.group_contains_loop.body, Lookup.equal, g, s]

inductive Roster (p : policy.document.Policy) (principal : Str) :
    Nat → List policy.document.Assignment → List Source → Prop
  | nil : Roster p principal i [] []
  | includeBinding {origin : Std.Usize} (number : origin.val = i)
      (hit : Member p principal a.recipient) (later : Roster p principal (i+1) rest sources) :
      Roster p principal i (a :: rest) ((origin, a.grant) :: sources)
  | skipBinding (miss : ¬ Member p principal a.recipient) (later : Roster p principal i rest sources) :
      Roster p principal i (a :: rest) sources

theorem Roster.unique {p principal i xs ss ts} (h : Roster p principal i xs ss)
    (h' : Roster p principal i xs ts) : ss = ts := by
  induction h generalizing ts with
  | nil => cases h'; rfl
  | includeBinding n m _ ih =>
    cases h' with
    | skipBinding => contradiction
    | includeBinding n' _ rest => rw [UScalar.val_inj (n.trans n'.symm), ih rest]
  | skipBinding _ _ ih => cases h' <;> first | contradiction | apply ih; assumption

theorem Roster.bound {p principal i xs ss} (h : Roster p principal i xs ss) :
    ss.length ≤ xs.length := by
  induction h <;> simp_all <;> omega

theorem Compilation_length {p sites cat cred sources rules}
    (h : Compilation p sites cat cred sources rules) : rules.length = sources.length := by
  induction h <;> simp_all

theorem Compilation_unique {p sites cat cred sources rules other}
    (h : Compilation p sites cat cred sources rules) (h' : Compilation p sites cat cred sources other) :
    rules = other := by
  induction h generalizing other with
  | nil => cases h'; rfl
  | cons expanded _ ih =>
    cases h' with
    | cons expanded' rest => rw [expanded.unique expanded', ih rest]

end AuthzProof.Assignments
