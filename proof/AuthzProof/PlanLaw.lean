module
public import AuthzProof.PlanUnique
public import AuthzProof.CatalogReady

/-! Binding a request of an interpreted method returns what the contract's rules say of its body, and nothing else. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false
set_option linter.deprecated false

namespace AuthzProof.PlanLaw
open Triple
open Answer (Decodes BodyPlan Unique)
open BindingParts (Ready)

theorem patterned {d : descriptor.Method} (ready : Ready d) : PlanExact.Patterned d :=
  ⟨fun r h => (ready.requirements r h).regular, fun w h => (ready.writer w h).regular, ready.regular,
    fun b p h k => (ready.batch b h).regular p k⟩

/-- Binding follows the rules. -/
theorem binds {s : descriptor.schema.Schema} {d : descriptor.Method} {body : request.Body} {aliases : Slice alias.Alias} {r}
    (ready : Ready d) (run : request.bind_with_aliases s d body aliases = .ok r) : BodyPlan s d body aliases.val r := by
  have plans := fun {m p} (h : request.bind_message_with_aliases d m aliases = .ok p) =>
    of_ok (PlanExact.bind_message_any m d aliases (patterned ready)) trivial h
  unfold request.bind_with_aliases at run
  cases body with
  | Protobuf b =>
    obtain ⟨o, decoded, run⟩ := Follow.passed run
    refine ⟨o, decoded, ?_⟩
    cases o with
    | Err e => obtain ⟨_, f, run⟩ := Follow.passed run; cases f; cases run; rfl
    | Ok m =>
      obtain ⟨_, f, run⟩ := Follow.passed run; cases f
      obtain ⟨p, planned, run⟩ := Follow.passed run
      cases run; exact ⟨p, rfl, plans planned⟩
  | ProtoJson b =>
    obtain ⟨o, decoded, run⟩ := Follow.passed run
    refine ⟨o, decoded, ?_⟩
    cases o with
    | Err e => obtain ⟨_, f, run⟩ := Follow.passed run; cases f; cases run; rfl
    | Ok m =>
      obtain ⟨_, f, run⟩ := Follow.passed run; cases f
      obtain ⟨p, planned, run⟩ := Follow.passed run
      cases run; exact ⟨p, rfl, plans planned⟩

/-- The rules allow a body one outcome. -/
theorem BodyPlan.unique {s d body aliases} : Unique (BodyPlan s d body aliases) := by
  rintro x y ⟨o, ho, hx⟩ ⟨q, hq, hy⟩
  have same : o = q := by cases body <;> (simp only [Decodes] at ho hq; rw [ho] at hq; cases hq; rfl)
  subst same
  cases o with
  | Err e => exact hx.trans hy.symm
  | Ok m =>
    obtain ⟨p, rfl, hp⟩ := hx; obtain ⟨p', rfl, hp'⟩ := hy
    rw [PlanUnique.Plans.unique hp hp']

/-- **Binding is exact.** It returns on every body, and returns `r` exactly when the rules give `r`. -/
theorem bind_exact {s : descriptor.schema.Schema} {d : descriptor.Method} {body : request.Body} {aliases : Slice alias.Alias}
    (ready : Ready d) (names : RequestAddress.Aliases aliases.val) (r) :
    request.bind_with_aliases s d body aliases = .ok r ↔ BodyPlan s d body aliases.val r := by
  obtain ⟨q, run, _⟩ := total_iff.mp (BindingTotal.bind_with_aliases_spec s d body aliases) ⟨ready, names⟩
  exact ⟨binds ready, fun h => by rw [run, BodyPlan.unique _ _ h (binds ready run)]⟩

end AuthzProof.PlanLaw
