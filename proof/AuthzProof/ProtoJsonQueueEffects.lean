module
public import AuthzProof.ProtoJsonObjectRules

/-! Visiting items and members only appends new tasks; previously scheduled
    siblings keep their positions. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.ProtoJson

def Enqueues (before after : alloc.vec.Vec request.json.Task) : Prop :=
  ∃ added, after.val = before.val ++ added

theorem Enqueues.refl (work : alloc.vec.Vec request.json.Task) : Enqueues work work :=
  ⟨[], by simp⟩

theorem Enqueues.trans {a b c} (h : Enqueues a b) (h' : Enqueues b c) : Enqueues a c := by
  obtain ⟨first, h₁⟩ := h
  obtain ⟨rest, h₂⟩ := h'
  exact ⟨first ++ rest, by rw [h₂, h₁, List.append_assoc]⟩

theorem Walk.enqueues {α σ ε : Type} {visit : α → σ → Answer σ ε → Prop}
    (work : σ → alloc.vec.Vec request.json.Task)
    (step : ∀ item s next, visit item s (.Ok next) → Enqueues (work s) (work next))
    {items s result} (walk : Walk visit items s result) :
    ∀ next, result = .Ok next → Enqueues (work s) (work next) := by
  induction walk with
  | finished => intro next same; cases same; exact Enqueues.refl _
  | refused _ => intro _ impossible; cases impossible
  | continued here _ ih =>
    intro next accepted
    exact (step _ _ _ here).trans (ih next accepted)

theorem ArrayField.enqueues {scalar doc row c child items limit s out}
    (read : ArrayField scalar doc row c child items limit s (.Ok out)) : Enqueues s.2 out.2 := by
  cases read with
  | elements _ walk =>
    refine walk.enqueues Prod.snd (fun _ _ _ there => ?_) _ rfl
    cases there with
    | scalarValue _ _ _ _ _ => exact Enqueues.refl _
    | message _ _ _ linked => exact ⟨_, linked.2⟩

def MapEnqueues (map : MapReading) : Prop :=
  ∀ row c child entries limit s out, map row c child entries limit s (.Ok out) → Enqueues s.2 out.2

theorem AppliesRoute.enqueues {scalar map doc method row c idx s kind value out}
    (mapAdds : MapEnqueues map)
    (read : AppliesRoute scalar map doc method row c idx s kind value (.Ok out)) : Enqueues s.2 out.2 := by
  cases read with
  | scalarRead _ _ => exact Enqueues.refl _
  | message scheduled => exact ⟨_, scheduled.2⟩
  | array _ reads => exact reads.enqueues
  | map _ reads => exact mapAdds _ _ _ _ _ _ _ reads

theorem ObjectFields.enqueues {scalar map schema doc method row msg entries s out}
    (mapAdds : MapEnqueues map)
    (read : ObjectFields scalar map schema doc method row msg entries s (.Ok out)) :
    Enqueues s.storage.2 out.2 := by
  obtain ⟨seen, walk⟩ := read
  refine walk.enqueues (·.storage.2) (fun _ _ _ there => ?_) ⟨out, seen⟩ rfl
  cases there with
  | unset _ _ => exact Enqueues.refl _
  | value _ _ read =>
    cases read with
    | typed _ payload => exact payload.enqueues mapAdds

end AuthzProof.ProtoJson
