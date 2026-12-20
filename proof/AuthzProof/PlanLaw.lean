module
public import AuthzProof.PlanUnique
public import AuthzProof.CatalogReady
public import AuthzProof.BinaryExact

/-! Binding a request of an interpreted method returns what the contract's rules say of its body, and nothing else. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false
set_option linter.deprecated false

namespace AuthzProof.PlanLaw
open Triple
open Answer (Means BodyPlan Unique bound)
open BindingParts (Ready)

theorem patterned {d : descriptor.Method} (ready : Ready d) : PlanExact.Patterned d :=
  ⟨fun r h => (ready.requirements r h).regular, fun w h => (ready.writer w h).regular, ready.regular,
    fun b p h k => (ready.batch b h).regular p k⟩

/-- A body means at most one message. -/
theorem means_unique {s d body m m'} (h : Means s d body m) (k : Means s d body m') : m = m' := by
  cases body with
  | Protobuf b =>
    have a := (BinaryRules.decode_exact s d (alloc.vec.Vec.deref b) m).mpr h
    have b := (BinaryRules.decode_exact s d (alloc.vec.Vec.deref b) m').mpr k
    rw [a] at b; cases b; rfl
  | ProtoJson => simp only [Means] at h k; rw [h] at k; cases k; rfl

/-- Binding follows the rules. -/
theorem binds {s : descriptor.schema.Schema} {d : descriptor.Method} {body : request.Body} {aliases : Slice alias.Alias} {r}
    (ready : Ready d) (run : request.bind_with_aliases s d body aliases = .ok r) : BodyPlan s d body aliases.val (bound r) := by
  have plans := fun {m p} (h : request.bind_message_with_aliases d m aliases = .ok p) =>
    of_ok (PlanExact.bind_message_any m d aliases (patterned ready)) trivial h
  unfold request.bind_with_aliases at run
  cases body with
  | Protobuf b =>
    obtain ⟨o, decoded, run⟩ := Follow.passed run
    cases o with
    | Err e =>
      obtain ⟨_, f, run⟩ := Follow.passed run; cases f; cases run
      exact (BinaryRules.refuse_exact _ _ _).mp ⟨e, decoded⟩
    | Ok m =>
      obtain ⟨_, f, run⟩ := Follow.passed run; cases f
      obtain ⟨p, planned, run⟩ := Follow.passed run
      cases run; exact ⟨m, (BinaryRules.decode_exact _ _ _ _).mp decoded, plans planned⟩
  | ProtoJson b =>
    obtain ⟨o, decoded, run⟩ := Follow.passed run
    cases o with
    | Err e =>
      obtain ⟨_, f, run⟩ := Follow.passed run; cases f; cases run
      intro m h; simp only [Means] at h; rw [decoded] at h; cases h
    | Ok m =>
      obtain ⟨_, f, run⟩ := Follow.passed run; cases f
      obtain ⟨p, planned, run⟩ := Follow.passed run
      cases run; exact ⟨m, decoded, plans planned⟩

/-- The rules allow a body one outcome. -/
theorem BodyPlan.unique {s d body aliases} : Unique (BodyPlan s d body aliases) := by
  rintro (_ | p) (_ | q) h k
  · rfl
  · obtain ⟨m, hm, _⟩ := k; exact (h m hm).elim
  · obtain ⟨m, hm, _⟩ := h; exact (k m hm).elim
  · obtain ⟨m, hm, hp⟩ := h; obtain ⟨m', hm', hq⟩ := k
    cases means_unique hm hm'
    rw [PlanUnique.Plans.unique hp hq]

/-- **Binding is exact.** On every body it returns a result, and that result holds `o` exactly when the rules give `o`. -/
theorem bind_exact {s : descriptor.schema.Schema} {d : descriptor.Method} {body : request.Body} {aliases : Slice alias.Alias}
    (ready : Ready d) (names : RequestAddress.Aliases aliases.val) (o) :
    (∃ r, request.bind_with_aliases s d body aliases = .ok r ∧ bound r = o) ↔ BodyPlan s d body aliases.val o := by
  obtain ⟨q, run, _⟩ := total_iff.mp (BindingTotal.bind_with_aliases_spec s d body aliases) ⟨ready, names⟩
  constructor
  · rintro ⟨r, run, rfl⟩; exact binds ready run
  · exact fun h => ⟨q, run, BodyPlan.unique _ _ (binds ready run) h⟩

end AuthzProof.PlanLaw
