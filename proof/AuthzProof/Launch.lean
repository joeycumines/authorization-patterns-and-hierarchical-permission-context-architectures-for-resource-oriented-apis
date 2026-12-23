module
public import AuthzProof.Batch
public import AuthzProof.Advance
public import AuthzProof.AuthorityBounds

/-! §4.3. A read-free decision need not retain grants or a revision.
    Every nonempty work list requires a revision, including policy-only
    or validate-only work. The handler receives all remaining checks,
    not a provisional grant. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

def Launch (s : server.Server) (a : server.Authority) (plan : request.Plan) (p : Pending) :=
  Pick (p.tasks.val = [])
    (Advances {p with plan := some plan})
    (Pick (p.revision.bytes.val = [])
      (· = .Err ⟨.Single .FailedPrecondition,p.domain,alloc.vec.Vec.new _⟩)
      (Advances {p with rules := a.rules,predicates := s.handlers.predicates,plan := some plan}))

theorem launch (s : server.Server) (a : server.Authority) (plan : request.Plan) (p : Pending)
    (h : Framed p) :
    Gives Eq (do
      let idle ← alloc.vec.Vec.is_empty p.tasks
      if idle then Pending.advance {p with plan := some plan}
      else
        let missing ← alloc.string.String.is_empty p.revision
        if missing then
          let domain ← alloc.string.String.deref p.domain
          let status ← server.Status.failed_precondition domain
          Result.ok (core.result.Result.Err status)
        else
          let rules ← alloc.vec.CloneVec.clone policy.Rule.Insts.CoreCloneClone a.rules
          let predicates ← alloc.vec.CloneVec.clone alloc.string.CloneString s.handlers.predicates
          Pending.advance {p with rules,predicates,plan := some plan})
      (Launch s a plan p) := by
  unfold Launch
  refine known (empty _) (pick_iff decide_eq_true_iff (fun _ => advance ?_) (fun _ => ?_))
  · exact ⟨h.aligned.order,h.aligned.effects,h.aligned.tasks⟩
  refine known (textIsEmpty _) (pick_iff decide_eq_true_iff (fun _ => ret rfl) (fun _ => ?_))
  rw [PointCheck.rules_copy,strings_copy,bind_ok,bind_ok]
  exact advance ⟨h.aligned.order,h.aligned.effects,h.aligned.tasks⟩

theorem Advances.resumable {p next} (h : Advances p (.Ok (.Pending next))) (frame : Framed p) :
    Resumable next := by
  obtain ⟨i,_,_,live,rfl⟩ := h
  have safe : Framed {p with cursor := i} :=
    ⟨⟨frame.aligned.order,frame.aligned.effects,frame.aligned.tasks⟩,frame.slots,frame.alerts,frame.parents⟩
  exact safe.resume live

theorem Launch.resumable {s a plan p next} (h : Launch s a plan p (.Ok (.Pending next)))
    (f : Framed p) : Resumable next := by
  rcases h with ⟨_,step⟩ | ⟨_,⟨_,bad⟩ | ⟨_,step⟩⟩
  · exact step.resumable ⟨⟨f.aligned.order,f.aligned.effects,f.aligned.tasks⟩,f.slots,f.alerts,f.parents⟩
  · cases bad
  exact step.resumable ⟨⟨f.aligned.order,f.aligned.effects,f.aligned.tasks⟩,f.slots,f.alerts,f.parents⟩

def MissingTarget (plan : request.Plan) := ∃ ps, plan.target = some (.Missing ps)

def Absent (s : server.Server) (a : server.Authority) (plan : request.Plan) (p : Pending) :=
  Pick (p.allow_missing = true ∧ p.kind = .Delete ∧ MissingTarget plan)
    (Launch s a plan {Sole p .NoChange with missing := false})
    (Launch s a plan {Sole p .NoChange with missing := true})

theorem BeforeEffects.miss {a cost p} (base : BeforeEffects a cost p) (missing : Bool) :
    Framed {Sole p .NoChange with missing} := by
  have f := base.sole .NoChange
  exact ⟨⟨f.aligned.order,f.aligned.effects,f.aligned.tasks⟩,f.slots,f.alerts,f.parents⟩

theorem Absent.resumable {s a plan p next cost}
    (h : Absent s a plan p (.Ok (.Pending next))) (base : BeforeEffects a cost p) :
    Resumable next := by
  rcases h with ⟨_,step⟩ | ⟨_,step⟩ <;> exact step.resumable (base.miss _)

theorem delete_kind (k : server.ReadKind) :
    Tests (server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq k .Delete) (k = .Delete) := by
  cases k <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

theorem missing_target (plan : request.Plan) :
    ∃ b, (match plan.target with
      | none => Result.ok false
      | some addr =>
        match addr with
        | .Unbound => Result.ok false
        | .Concrete _ => Result.ok false
        | .Wildcard _ => Result.ok false
        | .Missing _ => Result.ok true
        | .Unknown => Result.ok false) = .ok b ∧ (b = true ↔ MissingTarget plan) := by
  cases h : plan.target with
  | none => simp [MissingTarget,h]
  | some a => cases a <;> simp [MissingTarget,h]

#print axioms launch
#print axioms Launch.resumable
end AuthzProof.Enforcement
