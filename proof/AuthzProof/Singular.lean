module
public import AuthzProof.Destination
public import AuthzProof.Provisional
public import AuthzProof.TaskFrame

/-! §4.3. A singular call proposes at most one effect. Reads of an
    addressed row establish membership even if its grants were static.
    Search still needs its item filter after a concrete parent check.
    A stream opens whatever its request names, and what it creates needs a
    free name as elsewhere. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

structure BeforeEffects (a : server.Authority) (cost : Nat) (p : Pending) : Prop where
  queue : Queue a 0 cost p.tasks
  outer : ChecksOnly p.tasks
  effects : p.effects.val = []
  statuses : p.statuses.val = []
  order : p.verdicts.val = []
  alerts : p.alerts.val.length ≤ AlertMax
  parents : KnownParents p.parents
  opened : Opened p

theorem BeforeEffects.fits {a cost p} (h : BeforeEffects a cost p) (small : cost ≤ TaskMax) :
    p.alerts.val.length + p.tasks.val.length < UScalarTy.Usize.size := by
  have := h.queue.size; have := h.alerts; have := call_room; omega

def Sole (p : Pending) (e : server.Effect) : Pending := {p with effects := singleton e}

theorem BeforeEffects.push {a cost p} (h : BeforeEffects a cost p) (e : server.Effect) :
    alloc.vec.Vec.push p.effects e = .ok (singleton e) := by
  apply alloc.vec.Vec.push_eq_ok_iff.mpr
  rw [h.effects];rfl

theorem BeforeEffects.sole {a cost p} (h : BeforeEffects a cost p) (small : cost ≤ TaskMax) (e : server.Effect) :
    Framed (Sole p e) :=
  ⟨⟨by simp [Sole,h.statuses,h.order],.inl h.statuses,by
    simp only [Sole,h.statuses,List.length_nil]
    exact fun t mem => (h.queue.all t mem).valid⟩,by simp [Sole,singleton],h.fits small,h.parents⟩

/-- One target has one slot, however many checks it takes. -/
structure OneSlot (a : server.Authority) (cost : Nat) (p : Pending) : Prop where
  queue : Queue a 0 cost p.tasks
  effects : p.effects.val.length = 1
  statuses : p.statuses.val = []
  order : p.verdicts.val = []
  alerts : p.alerts.val.length ≤ AlertMax
  parents : KnownParents p.parents

theorem BeforeEffects.slot {a cost p} (h : BeforeEffects a cost p) (e : server.Effect) : OneSlot a cost (Sole p e) :=
  ⟨h.queue,rfl,h.statuses,h.order,h.alerts,h.parents⟩

theorem OneSlot.held {a v w p q} (h : OneSlot a v p) (add : Held a 0 w p q) : OneSlot a w q := by
  obtain ⟨queue,count,_,same⟩ := add
  have effects := count.trans h.effects
  rw [same]
  exact ⟨queue,effects,h.statuses,h.order,h.alerts,h.parents⟩

theorem OneSlot.framed {a cost p} (h : OneSlot a cost p) (small : cost ≤ TaskMax) : Framed p := by
  refine ⟨⟨by simp [h.statuses,h.order],.inl h.statuses,?_⟩,fun e => by simp [h.effects] at e,?_,h.parents⟩
  · exact fun t mem => ((h.queue.all t mem).more (Nat.zero_le _) (Nat.le_refl _)).valid
  · have := h.queue.size; have := h.alerts; have := call_room; omega

/-- §4.2 rule 7: an item is a resource of the filter's type. Its key can also
    be checked on parents, which are not items. -/
def Filter (p : Pending) (cat : descriptor.Catalog) (stream : Bool)
    (first : request.Check) (diag : server.Status) (filter : descriptor.Permission)
    (out : Update Pending) :=
  ∃ found, Resources filter.resource_type cat.resources.val found ∧
  match found with
  | none => out = (.Err (Handler.unavailable p.domain),p)
  | some ps => ∃ tasks : Tasks,
      tasks.val = p.tasks.val ++ [TaskFor (.FilterItems filter.key ps) diag] ∧
      out = (.Ok (),{Sole p (if stream then .OpenStream else .NoChange) with
        tasks, parents := ConcreteParents first})

theorem concrete_known {c : request.Check} (h : CheckInput c) : KnownParents (ConcreteParents c) := by
  intro names eq n mem
  unfold ConcreteParents at eq
  split at eq
  · cases eq
  · rename_i m _ addr _
    cases eq; cases List.mem_singleton.mp mem; exact h.name _ addr
  · cases eq

def Concrete (p : Pending) (cat : descriptor.Catalog) (m : descriptor.Method)
    (plan : request.Plan) (lead : request.Check) (diag : server.Status) (n : name.Name) :=
  Pick (p.kind = .List) (· = (core.result.Result.Ok (),Sole p (.List n)))
    (fun out => ∃ state, Membership (Sole p (Proposed n p.kind)) m n lead diag state ∧
      Destination state cat m (.Concrete n) plan.operation plan.chosen_id none out)

def AtTarget (p : Pending) (cat : descriptor.Catalog) (m : descriptor.Method)
    (plan : request.Plan) (first lead : request.Check) (diag : server.Status)
    (target : request.Address) : Update Pending → Prop :=
  match m.item_filter with
  | some filter => Filter p cat m.server_streaming first diag filter
  | none =>
    Pick (m.server_streaming = true) (Destination (Sole p .OpenStream) cat m target plan.operation plan.chosen_id none) <|
    match target with
    | .Concrete n => Concrete p cat m plan lead diag n
    | .Wildcard pat =>
      Pick (p.kind = .List ∨ ¬ ResourceTarget lead.target)
        (· = (.Ok (),Sole p (.ListRange pat))) (· = (.Ok (),Sole p .NoChange))
    | _ => (· = (.Ok (),{p with invalid := true}))

def Singular (p : Pending) (cat : descriptor.Catalog) (m : descriptor.Method)
    (plan : request.Plan) (out : Update Pending) :=
  ∃ first, plan.operation.val[0]? = some first ∧ ∃ lead, Action plan.operation lead ∧
    ∃ diag, PrimaryDenial p.domain m plan.operation.val diag ∧
      AtTarget p cat m plan first lead diag (plan.target.getD lead.address) out

private theorem list_kind (k : server.ReadKind) :
    Tests (server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq k .List) (k = .List) := by
  cases k <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

set_option maxHeartbeats 1800000 in
theorem singular {a cost p} (base : BeforeEffects a cost p)
    (s : server.Server) (m : descriptor.Method) (plan : request.Plan)
    (ne : plan.operation.val ≠ []) (size : KeyFits m)
    (inputs : ∀ c ∈ plan.operation.val, CheckInput c)
    (room : cost+2 < UScalarTy.Usize.size) :
    Gives Eq (Pending.singular p s m plan) (Singular p s.store.catalog m plan) := by
  obtain ⟨i,lead,choose,read,unique⟩ := action ne
  have positive := List.length_pos_iff.mpr ne
  let first := plan.operation.val[0]
  have firstAt : plan.operation.val[0]? = some first := List.getElem?_eq_getElem positive
  have head : Slice.index_usize plan.operation (⟨0,by decide⟩ : Std.Usize) = .ok first :=
    Slice.index_usize_of_lt _ _ positive
  have space : p.tasks.val.length + 1 < UScalarTy.Usize.size := by have := base.queue.size;omega
  unfold Pending.singular Singular
  simp -zeta only [alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,head,bind_ok,
    firstAt,Option.some.injEq,exists_eq_left',unique,exists_eq_left]
  refine known choose (known read ?_)
  refine bind_fact (primary_denial p.domain m ne inputs) (fun diag _ => ?_)
  open_join atSite
  suffices site : ∀ target, Gives Eq (atSite (lead,target))
      (AtTarget p s.store.catalog m plan first lead diag target) by
    cases plan.target <;> exact site _
  intro target
  dsimp only [atSite,AtTarget]
  cases m.item_filter with
  | some f =>
    unfold Filter
    refine known rfl (bind_fact (resource_patterns s.store.catalog f.resource_type) (fun found _ => ?_))
    cases found with
    | none => exact ret rfl
    | some ps =>
      simp only [concrete_parents,textClone,server.flow.Task.new,bind_ok,TaskFor]
      refine known (patterns_copy ps) ?_
      refine bind_fact (append_result _ _ space) (fun tasks _ => ?_)
      cases m.server_streaming <;> simp only [base.push,bind_ok] <;> exact ret rfl
  | none =>
    refine pick (fun _ => known (base.push _) (known rfl (destination (Sole p .OpenStream) s.store.catalog m target _ _ none size inputs
      (Nat.zero_lt_succ _) space))) (fun _ => ?_)
    obtain ⟨_,test,iff⟩ := list_kind p.kind
    cases target
    case Concrete n =>
      refine known test (pick_iff iff (fun _ => known (nameClone _) (known (base.push _) (ret rfl)))
        (fun _ => ?_))
      refine known (proposed _ _) (known (base.push _) ?_)
      refine bind_fact (membership (p := Sole p (Proposed n p.kind)) m n lead diag base.queue (by omega) base.opened) (fun state placed => ?_)
      have kept := placed.keeps (a := a) (slots := 0) (cost := cost) base.queue
      have count := kept.1.size
      exact known rfl (destination state s.store.catalog m (.Concrete n) _ _ none size inputs
        (by rw [kept.2.1];exact Nat.zero_lt_succ _) (by omega))
    case Wildcard pat =>
      dsimp only
      rw [pick_or]
      refine known test (pick_iff iff (fun _ =>
        known (CatalogReady.copyPattern _) (known (base.push _) (ret rfl))) (fun _ => ?_))
      obtain ⟨_,testR,iffR⟩ := resource_target lead.target
      exact known testR (pick_not (iffR.trans ⟨fun yes no => no yes,Classical.byContradiction⟩)
        (fun _ => known (CatalogReady.copyPattern _) (known (base.push _) (ret rfl)))
        (fun _ => known (base.push _) (ret rfl)))
    all_goals exact ret rfl

theorem Singular.framed {a cost p cat m plan q} (h : Singular p cat m plan (.Ok (),q))
    (base : BeforeEffects a cost p) (small : cost+2 ≤ TaskMax) (inputs : ∀ c ∈ plan.operation.val, CheckInput c)
    (named : ∀ n, plan.target = some (.Concrete n) → Canonical n) : Framed q := by
  obtain ⟨first,first_,lead,lead_,diag,_,step⟩ := h
  unfold AtTarget at step
  cases filter : m.item_filter <;> rw [filter] at step <;> dsimp only at step
  case some =>
    obtain ⟨_ | k,_,h⟩ := step
    · cases h
    obtain ⟨ts,append,same⟩ := h
    cases same
    have queue := base.queue.add (ys := ts)
      ⟨⟨by simp [TaskFor],by simp [TaskFor],by simp [TaskFor]⟩,Nat.zero_le _,by simp [TaskFor]⟩ append
    refine ⟨⟨?_,.inl base.statuses,?_⟩,by simp [Sole,singleton],?_,concrete_known (inputs _ (List.mem_of_getElem? first_))⟩
    · simp [Sole,base.order,base.statuses]
    · intro t mem
      exact ((queue.all t mem).more (Nat.zero_le _) (Nat.le_refl _)).valid
    · have := queue.size; have := base.alerts; have := call_room
      change p.alerts.val.length + ts.val.length < _
      omega
  have canonical (n) (addr : plan.target.getD lead.address = .Concrete n) : Canonical n := by
    cases t : plan.target with
    | none => rw [t] at addr; exact (inputs _ (List.mem_of_getElem? lead_.choose_spec.2.1)).name _ addr
    | some _ => rw [t] at addr; exact named _ (t.trans (congrArg some addr))
  rcases step with ⟨_,opens⟩ | ⟨_,step⟩
  · exact ((base.slot _).held (opens.keeps base.queue (by simp [InSlot]) inputs canonical)).framed (by omega)
  cases addr : plan.target.getD lead.address <;> rw [addr] at step <;> dsimp only at step
  case Concrete n =>
    rcases step with ⟨_,eq⟩ | ⟨_,state,placed,collision⟩
    · cases eq;exact base.sole (by omega) _
    have row := placed.keeps (a := a) (slots := 0) (cost := cost) base.queue
    have rest := collision.keeps row.1 (by simp [InSlot]) inputs (fun _ e => by cases e; exact canonical _ addr)
    exact (((base.slot _).held row.held).held rest).framed small
  case Wildcard =>
    rcases step with ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq <;> exact base.sole (by omega) _
  all_goals
    cases step
    refine ⟨⟨by simp [base.order,base.statuses],.inl base.statuses,?_⟩,fun _ => base.outer,base.fits (by omega),base.parents⟩
    exact fun t mem => ((base.queue.all t mem).more (Nat.zero_le _) (Nat.le_refl _)).valid

#print axioms singular
#print axioms Singular.framed
end AuthzProof.Enforcement
