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

/-- Without a revision there is nothing to check reads against. A refusal already found needs none. -/
def Launch (s : server.Server) (a : server.Authority) (p : Pending) :=
  Pick (p.tasks.val = []) (Advances p)
    (Pick (p.revision.bytes.val = [])
      (· = .Err (p.verdict.said.getD ⟨.Single .FailedPrecondition,p.domain,alloc.vec.Vec.new _⟩))
      (Advances {p with rules := a.rules,predicates := s.handlers.predicates}))

theorem launch (s : server.Server) (a : server.Authority) (p : Pending) (h : Framed p) :
    Gives Eq (Pending.launch p s a) (Launch s a p) := by
  unfold Pending.launch Launch
  refine known (empty _) (pick_iff decide_eq_true_iff (fun _ => advance h.aligned) (fun _ => ?_))
  refine known (textIsEmpty _) (pick_iff decide_eq_true_iff (fun _ => ?_) (fun _ => ?_))
  · rw [verdict_refusal,bind_ok]
    cases p.verdict.said with
    | none => exact ret rfl
    | some _ => exact known (Handler.statusClone _) (ret rfl)
  rw [PointCheck.rules_copy,strings_copy,bind_ok,bind_ok]
  exact advance ⟨h.aligned.order,h.aligned.effects,h.aligned.tasks⟩

theorem Advances.resumable {p next} (h : Advances p (.Ok (.Pending next))) (frame : Framed p) :
    Resumable next := by
  obtain ⟨i,_,_,live,rfl⟩ := h
  have safe : Framed {p with cursor := i} :=
    ⟨⟨frame.aligned.order,frame.aligned.effects,frame.aligned.tasks⟩,frame.slots,frame.alerts,frame.parents⟩
  exact safe.resume live

theorem Framed.with_plan {p : Pending} (f : Framed p) (plan : request.Plan) : Framed {p with plan := some plan} :=
  ⟨⟨f.aligned.order,f.aligned.effects,f.aligned.tasks⟩,f.slots,f.alerts,f.parents⟩

theorem Launch.resumable {s a p next} (h : Launch s a p (.Ok (.Pending next))) (f : Framed p) : Resumable next := by
  rcases h with ⟨_,step⟩ | ⟨_,⟨_,bad⟩ | ⟨_,step⟩⟩
  · exact step.resumable f
  · cases bad
  exact step.resumable ⟨⟨f.aligned.order,f.aligned.effects,f.aligned.tasks⟩,f.slots,f.alerts,f.parents⟩

/-- One of the names that the call supplies led nowhere, in a field other than the addressed one. -/
def MissesAnother (m : descriptor.Method) (cs : List request.Check) : Prop := ∃ c ∈ cs, c.missing = true ∧ ¬ Addressed m c

theorem misses_another (m : descriptor.Method) (cs : Slice request.Check) :
    Tests (server.flow.misses_another m cs) (MissesAnother m cs.val) := by
  unfold server.flow.misses_another server.flow.misses_another_loop MissesAnother
  rw [core.slice.iter.into_iter_eq_ok, bind_ok]
  refine Scan.any (server.flow.misses_another_loop.body m) (fun c => c.missing = true ∧ ¬ Addressed m c) rfl ?_ cs.val
  intro c rest
  obtain ⟨b,run,means⟩ := addressed m c
  cases missing : c.missing <;> cases b <;>
    simp [server.flow.misses_another_loop.body, missing, run, ← means]

/-- An absence that the call reports. A delete that allows its own resource to be missing still reports that of another. -/
def Unspared (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop :=
  p.missing = true ∨ ¬ (p.allow_missing = true ∧ p.kind = .Delete) ∨ MissesAnother m plan.operation.val

/-- What the call is about, once the operation's own checks are scheduled. A batch still schedules its items if a row that
    the operation names is missing. -/
def Aim (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending)
    (out : Update Pending) : Prop :=
  Pick (IsBatch m plan) (fun out => ∃ q, Batch {p with missing := p.verdict.absent} s a m plan q ∧ out = (.Ok (),q))
    (Pick (p.verdict.absent = true)
      (fun out => ∃ missing : Bool, (missing = true ↔ Unspared m plan p) ∧ out = (.Ok (),{Sole p .NoChange with missing}))
      (Singular p s.store.catalog m plan)) out

theorem BeforeEffects.told {a cost p} (base : BeforeEffects a cost p) (missing : Bool) :
    BeforeEffects a cost {p with missing} := { base with }

theorem BeforeEffects.miss {a cost p} (base : BeforeEffects a cost p) (small : cost ≤ TaskMax) (missing : Bool) :
    Framed {Sole p .NoChange with missing} := by
  have f := base.sole small .NoChange
  exact ⟨⟨f.aligned.order,f.aligned.effects,f.aligned.tasks⟩,f.slots,f.alerts,f.parents⟩

theorem delete_kind (k : server.ReadKind) :
    Tests (server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq k .Delete) (k = .Delete) := delete_test k

#print axioms launch
#print axioms Launch.resumable
end AuthzProof.Enforcement
