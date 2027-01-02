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

/-- An absence that the call reports. A delete that allows its own resource to be missing still reports that of another. -/
def Unspared (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop :=
  p.missing = true ∨ ¬ Spares p ∨ MissesAnother m plan.operation.val

/-- A batch may also fail for the row that one of its items names, and then it still asks about the others. -/
def FoundMissing (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop :=
  p.missing = true ∨ p.verdict.absent = true ∧ Unspared m plan p

/-- The library itself ends the call, or may: a name of it is hidden or leads nowhere, or the request is malformed. A batch
    says that it is malformed only after its items are screened. -/
def EndsCall (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop :=
  p.verdict.absent = true ∨ (p.invalid = true ∧ ¬ IsBatch m plan) ∨ Hides plan.operation.val

/-- What is known of the rows that the operation names, once its own checks are scheduled. One that is missing for certain
    makes the others irrelevant. Otherwise every row that has to be there is asked for, if the library ends the call. -/
def Survey (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (p q : Pending) : Prop :=
  ∃ missing : Bool, (missing = true ↔ FoundMissing m plan p) ∧
    Pick (missing = false ∧ EndsCall m plan p) (RequestsByOperation cat m plan {p with missing}) (· = {p with missing}) q

/-- What the call is about, once the operation's own checks are scheduled. A batch still schedules its items if a row that
    the operation names is missing. -/
def Aim (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending)
    (out : Update Pending) : Prop :=
  ∃ r, Survey s.store.catalog m plan p r ∧
    Pick (IsBatch m plan) (fun out => ∃ q, Batch r s a m plan q ∧ out = (.Ok (),q))
      (Pick (p.verdict.absent = true) (· = (.Ok (),Sole r .NoChange)) (Singular r s.store.catalog m plan)) out

theorem BeforeEffects.told {a cost p} (base : BeforeEffects a cost p) (missing : Bool) :
    BeforeEffects a cost {p with missing} := { base with }

theorem BeforeEffects.asked {a cost p cat m plan q} (base : BeforeEffects a cost p) (h : RequestsByOperation cat m plan p q) :
    BeforeEffects a (cost + (plan.operation.val.length+1)) q := by
  have added := h.keeps base.queue
  have outer := h.checks_only base.outer
  have opened := added.opened base.opened
  obtain ⟨queue,same,_⟩ := added
  rw [same] at outer opened ⊢
  exact ⟨queue,outer,base.effects,base.statuses,base.order,base.alerts,base.parents,opened⟩

theorem BeforeEffects.more {a v w p} (base : BeforeEffects a v p) (le : v ≤ w) : BeforeEffects a w p :=
  { base with queue := base.queue.more (Nat.le_refl _) le }

/-- A survey adds reads and learns whether a row is missing. It changes nothing else. -/
theorem Survey.same {cat m plan p q} (h : Survey cat m plan p q) : q = {p with tasks := q.tasks,missing := q.missing} := by
  obtain ⟨missing,_,⟨_,h⟩ | ⟨_,rfl⟩⟩ := h
  · rw [h.only_tasks]
  · rfl

theorem Survey.before {a cost cat m plan p q} (h : Survey cat m plan p q) (base : BeforeEffects a cost p) :
    BeforeEffects a (cost + (plan.operation.val.length+1)) q := by
  obtain ⟨missing,_,⟨_,h⟩ | ⟨_,rfl⟩⟩ := h
  · exact (base.told missing).asked h
  · exact (base.told missing).more (Nat.le_add_right ..)

theorem delete_kind (k : server.ReadKind) :
    Tests (server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq k .Delete) (k = .Delete) := delete_test k

#print axioms launch
#print axioms Launch.resumable
end AuthzProof.Enforcement
