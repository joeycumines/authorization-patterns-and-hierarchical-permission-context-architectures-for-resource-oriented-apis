module
public import AuthzProof.GrantCheck

/-! §3.6. Policy writes check every affected subject. A hidden rule
    must be unconditional, infallible and covered by a declared boundary
    for each of its keys. The test applies to the expanded domain. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Gives Expansion

theorem all_checked {α : Type}
    (body : core.slice.iter.Iter α → Result (ControlFlow (core.slice.iter.Iter α) (Checked Unit)))
    (P : α → Prop) (err : Fault) (xs : List α)
    (stop : body ⟨[]⟩ = .ok (.done (.Ok ())))
    (step : ∀ x ∈ xs, ∀ ys, (P x ∧ body ⟨x::ys⟩ = .ok (.cont ⟨ys⟩)) ∨
      (¬ P x ∧ body ⟨x::ys⟩ = .ok (.done (.Err err)))) :
    Gives Eq (loop body ⟨xs⟩) (Check (∀ x ∈ xs, P x) err) := by
  unfold Check
  induction xs with
  | nil =>
    rw [pick_true (by simp)]
    exact ⟨_,_,SchemaRules.iterate_done (n := 0) stop,rfl,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    change Gives Eq (iterate body (xs.length+1+1) ⟨x::xs⟩) _
    rcases step x List.mem_cons_self xs with ⟨ok,next⟩ | ⟨bad,fail⟩
    · rw [SchemaRules.iterate_step next,List.forall_mem_cons,and_iff_right ok]
      exact ih (fun _ h => step _ (List.mem_cons_of_mem _ h))
    rw [SchemaRules.iterate_done fail,pick_false (fun h => bad (h _ List.mem_cons_self))]
    exact ret rfl

def Disclosable (p : Policy) (g : policy.Grant) (unnameable : Prop) (direct : Bool) (key : Str) :=
  (g.private = true ∨ unnameable) →
  direct = false ∧ (g.predicate = none ∧ g.may_error = false) ∧ MayBePrivate p key g.scope

def Privacy (p : Policy) (keys : Keys) (g : policy.Grant) (unnameable : Prop) (direct : Bool) :=
  Check (∀ key ∈ keys.val, Disclosable p g unnameable direct key) .InvalidPrivacy

private theorem privacy_loop (p : Policy) (keys : Keys) (g : policy.Grant) (u direct flag : Bool)
    (conditional : flag = false ↔ g.predicate = none ∧ g.may_error = false)
    (secret : g.private = true ∨ u = true) :
    Gives Eq (policy.expand.Policy.check_grant_privacy_loop ⟨keys.val⟩ p g.scope direct flag)
      (Privacy p keys g (u = true) direct) := by
  refine all_checked (policy.expand.Policy.check_grant_privacy_loop.body p g.scope direct flag)
    (Disclosable p g (u = true) direct) _ keys.val rfl ?_
  intro key _ rest
  obtain ⟨b,test,scope⟩ := capable p key g.scope
  simp only [Disclosable,policy.expand.Policy.check_grant_privacy_loop.body,
    core.slice.iter.IteratorSliceIter.next_cons,bind_ok,test,← scope,← conditional,secret,true_implies]
  cases direct <;> cases flag <;> cases b <;> simp

theorem grant_privacy (p : Policy) (keys : Keys) (g : policy.Grant) (u direct : Bool)
    {claim : Prop} (iff : u = true ↔ claim) :
    Gives Eq (policy.expand.Policy.check_grant_privacy p keys g u direct)
      (Privacy p keys g claim direct) := by
  rw [← iff]
  by_cases secret : g.private = true ∨ u = true
  case neg =>
    have all : ∀ key ∈ keys.val, Disclosable p g (u = true) direct key := fun _ _ yes => absurd yes secret
    have run : policy.expand.Policy.check_grant_privacy p keys g u direct = .ok (.Ok ()) := by
      rw [not_or,Bool.not_eq_true,Bool.not_eq_true] at secret
      simp [policy.expand.Policy.check_grant_privacy,secret.1,secret.2]
    rw [run,Privacy,Check,pick_true all]
    exact ret rfl
  let flag := core.option.Option.is_some g.predicate || g.may_error
  have conditional : flag = false ↔ g.predicate = none ∧ g.may_error = false := by
    unfold flag;cases g.predicate <;> simp [core.option.Option.is_some]
  have scan := privacy_loop p keys g u direct flag conditional secret
  unfold policy.expand.Policy.check_grant_privacy
  cases mark : g.private <;> cases u <;> cases pred : g.predicate <;>
    simp only [mark,flag,pred,core.option.Option.is_some,Option.isSome_none,Option.isSome_some,Bool.false_or,
      Bool.true_or,Bool.false_eq_true,or_false] at secret scan ⊢ <;> exact scan

def Unseen (p : Policy) (c : descriptor.Catalog) (group : Str) (n : name.Name) :=
  ∃ l ∈ p.memberships.val, l.group = group ∧ ¬ Nameable p c l.subject n

theorem unseen {p} (valid : ScopeNames p) (c : descriptor.Catalog) (group : Str)
    {n} (hn : Canonical n) :
    Tests (policy.expand.Policy.any_group_member_unnameable p c group n) (Unseen p c group n) := by
  refine Scan.any (policy.expand.Policy.any_group_member_unnameable_loop.body p.roles p.bindings
    p.memberships p.boundaries p.visible_parents p.ceilings p.as_written_types c group n) _
    rfl ?_ p.memberships.val
  intro l rest
  obtain ⟨b,call,law⟩ := nameable valid c l.subject hn
  by_cases eq : l.group = group <;> cases p <;> cases b <;>
    simp [policy.expand.Policy.any_group_member_unnameable_loop.body,Lookup.equal,eq,call,← law]

def VisibleTo (p : Policy) (c : descriptor.Catalog) (a : Assignment) :=
  match a.recipient with
  | .Subject id => Nameable p c id a.grant.scope
  | .Group group => ¬ Unseen p c group a.grant.scope

def AssignmentPrivacy (p : Policy) (c : descriptor.Catalog) (a : Assignment) (direct : Bool) (keys : Keys) :=
  let owns := Direct a.recipient = true ∧ a.grant.effect = .Permit
  Pick (a.grant.private = true ∧ owns ∧ ¬ VisibleTo p c a)
    (Reject .InvalidPrivacy)
    (Privacy p keys a.grant (¬ VisibleTo p c a ∧ ¬ owns) direct)

private theorem assignment_visible {p} (valid : ScopeNames p) (c : descriptor.Catalog)
    (a : Assignment) (scope : Canonical a.grant.scope) :
    ∃ visible, (match a.recipient with
      | .Subject id => do
        let b ← policy.expand.Policy.is_visible p c id a.grant.scope
        Result.ok (b,true)
      | .Group group => do
        let b ← policy.expand.Policy.any_group_member_unnameable p c group a.grant.scope
        Result.ok (!b,false)) = .ok (visible,Direct a.recipient) ∧
      (visible = true ↔ VisibleTo p c a) := by
  unfold VisibleTo
  cases a.recipient with
  | Subject id =>
    obtain ⟨b,call,spec⟩ := nameable valid c id scope
    exact ⟨b,by simp [call,Direct],spec⟩
  | Group group =>
    obtain ⟨b,call,spec⟩ := unseen valid c group scope
    exact ⟨!b,by simp [call,Direct],by simp [← spec]⟩

set_option maxHeartbeats 1000000 in
theorem assignment_privacy {p} (valid : ScopeNames p) (c : descriptor.Catalog)
    (a : Assignment) (scope : Canonical a.grant.scope) (direct : Bool) (keys : Keys) :
    Gives Eq (policy.expand.Policy.check_assignment_privacy p c a direct keys)
      (AssignmentPrivacy p c a direct keys) := by
  obtain ⟨b,run,spec⟩ := assignment_visible valid c a scope
  obtain ⟨permit,test,permission⟩ := permit_test a.grant
  obtain ⟨owned,own,yes⟩ := owns_scope a.grant (Direct a.recipient)
  let u := !b && !owned
  have privateCheck := grant_privacy p keys a.grant u direct
    (claim := ¬ VisibleTo p c a ∧ ¬ (Direct a.recipient = true ∧ a.grant.effect = .Permit))
    (by simp [u,← spec,← yes])
  unfold policy.expand.Policy.check_assignment_privacy AssignmentPrivacy
  open_join finish
  refine SchemaRules.becomes (y := finish (b,Direct a.recipient)) ?_ ?_
  · clear_value finish
    cases recp : a.recipient <;> rw [recp] at run
    · rename_i id
      obtain ⟨v,testV,_⟩ := nameable valid c id scope
      simp only [testV,bind_ok] at run ⊢;cases run;rfl
    · rename_i group
      obtain ⟨v,testV,_⟩ := unseen valid c group scope
      simp only [testV,bind_ok] at run ⊢;cases run;rfl
  unfold finish
  have same : (Direct a.recipient = true ∧ a.grant.effect = .Permit) ↔
      (Direct a.recipient = true ∧ permit = true) := by rw [permission]
  by_cases fail : a.grant.private = true ∧ (Direct a.recipient = true ∧ a.grant.effect = .Permit) ∧
      ¬ VisibleTo p c a
  · rw [pick_true fail]
    obtain ⟨mark,applied,hidden⟩ := fail
    obtain ⟨isSubject,perm⟩ := same.mp applied
    have vis := Bool.eq_false_iff.mpr (mt spec.mp hidden)
    rw [yes.mpr applied] at own
    simp [mark,vis,test,perm,isSubject]
    exact ret rfl
  rw [pick_false fail]
  rw [same,← spec] at fail
  refine SchemaRules.becomes ?_ privateCheck
  unfold u
  generalize Direct a.recipient = isDirect at own fail ⊢
  cases b <;> cases isDirect <;> cases permit <;> cases mark : a.grant.private <;>
    simp [mark,own,test] at fail ⊢

def Receiver : Recipient → Str
  | .Subject id | .Group id => id

def CheckAssignment (p : Policy) (c : descriptor.Catalog) (a : Assignment) (direct : Bool) :=
  Pick ((Receiver a.recipient).bytes.val = []) (Reject .InvalidSubject) <|
  Pick (direct = true ∧ a.grant.private = true) (Reject .InvalidPrivacy) <|
  Then (GrantCheck c p a.grant direct true) fun _ =>
  Then (Expansion.Meaning p p.ceilings.val a.grant .Unrestricted c ⟨0,by decide⟩) fun rule =>
    AssignmentPrivacy p c a direct rule.keys

theorem assignment_check {p} (valid : ScopeNames p) {c} (fit : Authoring.ServiceBound c)
    (a : Assignment) (scope : Canonical a.grant.scope) (strings : Ceiling.Strings a.grant.ceiling)
    (direct : Bool) :
    Gives Eq (policy.expand.check_assignment c p a direct) (CheckAssignment p c a direct) := by
  unfold policy.expand.check_assignment CheckAssignment
  cases recp : a.recipient <;>
    refine known rfl (known (textIsEmpty _) (SchemaRules.pick_known (fun _ => ret rfl) (fun _ => ?_)))
  all_goals
    cases direct
    case' true =>
      rw [and_iff_right rfl]
      refine SchemaRules.becomes (ite_eq_left rfl) (pick (fun _ => ret rfl) (fun _ => ?_))
    case' false =>
      rw [pick_false (by simp)]
      refine SchemaRules.becomes (ite_eq_right Bool.false_ne_true) ?_
  all_goals
    exact tries (check_grant fit p a.grant strings _ true) (fun _ _ =>
      tries (expand_gives p p.ceilings c a.grant _ _) (fun _ _ =>
        assignment_privacy valid c a scope _ _) (fun _ => ⟨_,rfl,rfl⟩)) (fun _ => ⟨_,rfl,rfl⟩)

#print axioms assignment_check
end AuthzProof.Grants
