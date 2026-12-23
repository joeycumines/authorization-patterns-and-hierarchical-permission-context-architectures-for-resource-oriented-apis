module
public import AuthzProof.Collision

/-! Collision duties follow a Create shape even for a custom permission.
    Without a shape take the first concrete Create site, excluding
    ParentOf (the upsert permission). An active Update or Delete at the
    source of the same type turns that destination into a relocation. -/
@[expose] public section
open Aeneas.Bounded authz server.flow core.slice.iter
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

def KeyFits (m : descriptor.Method) :=
  ∀ k, Primary m k → k.bytes.val.length ≤ Storage.userEnd

def FirstOr {α β : Type} (P : α → Prop) (xs : List α)
    (hit : α → β → Prop) (miss : β → Prop) (out : β) :=
  (∃ x, Scan.First P xs x ∧ hit x out) ∨ ((∀ x ∈ xs, ¬ P x) ∧ miss out)

private theorem first_or {α β : Type} (P : α → Prop) (xs : List α)
    (hit : α → β → Prop) (miss : β → Prop)
    (body : Iter α → Result (ControlFlow (Iter α) β))
    (empty : ∃ v, body ⟨[]⟩ = .ok (.done v) ∧ ∀ y, miss y ↔ y = v)
    (skip : ∀ x rest, ¬ P x → body ⟨x::rest⟩ = .ok (.cont ⟨rest⟩))
    (take : ∀ x ∈ xs, ∀ rest, P x →
      ∃ v, body ⟨x::rest⟩ = .ok (.done v) ∧ ∀ y, hit x y ↔ y = v) :
    Gives Eq (loop body ⟨xs⟩) (FirstOr P xs hit miss) := by
  induction xs with
  | nil =>
    obtain ⟨v,last,spec⟩ := empty
    exact ⟨v,v,iterate_done last,rfl,fun y => by simp [FirstOr,Scan.First,spec]⟩
  | cons x xs ih =>
    change Gives Eq (iterate body (xs.length+1+1) ⟨x::xs⟩) _
    by_cases test : P x
    · obtain ⟨v,last,spec⟩ := take x List.mem_cons_self xs test
      exact ⟨v,v,iterate_done last,rfl,fun y => by simp [FirstOr,Scan.First.cons,test,spec]⟩
    rw [iterate_step (skip _ _ test)]
    exact (ih (fun x mem => take x (List.mem_cons_of_mem _ mem))).same
      (by intro; simp [FirstOr,Scan.First.cons,test])

def CreationDiagnostic (domain : Str) (m : descriptor.Method) (cs : Checks) (out : server.Status) :=
  ∃ k, Primary m k ∧ FirstOr (fun c => c.permission.key = k) cs.val
    (Denial.ForCheck domain) (Denial.Issued domain k pb%"") out

theorem creation_diagnostic (domain : Str) {m : descriptor.Method} (size : KeyFits m)
    (cs : Checks) (inputs : ∀ c ∈ cs.val, CheckInput c) :
    Gives Eq (server.flow.creation_denial domain m cs) (CreationDiagnostic domain m cs) := by
  unfold server.flow.creation_denial CreationDiagnostic
  refine bind_fact (primary m) (fun k key => ?_)
  refine first_or _ _ _ _ (server.flow.creation_denial_loop.body domain k) ?_ ?_ ?_
  · obtain ⟨s,_,run,rfl,unique⟩ := Denial.denied domain k pb%"" .nil (size _ key) (by decide)
    exact ⟨s,by simp [server.flow.creation_denial_loop.body,alloc.string.String.deref,
      alloc.string.String.as_str,run],unique⟩
  · intro c rest skip
    simp [server.flow.creation_denial_loop.body,Lookup.equal,skip]
  intro c mem rest hit
  obtain ⟨s,_,run,rfl,unique⟩ := (inputs c mem).denial domain
  exact ⟨s,by simp [server.flow.creation_denial_loop.body,Lookup.equal,hit,run],unique⟩

def Relocates (src dst : request.Check) :=
  ResourceTarget src.target ∧ (src.permission.class = .Update ∨ src.permission.class = .Delete) ∧
    src.permission.resource_type = dst.permission.resource_type

theorem relocates (src dst : request.Check) :
    Tests (server.flow.is_move src dst) (Relocates src dst) := by
  obtain ⟨b,run,iff⟩ := resource_target src.target
  cases b <;> cases cls : src.permission.class <;>
    simp [Tests,server.flow.is_move,Relocates,run,← iff,cls,Lookup.equal]

def CreationSite (c : request.Check) :=
  c.permission.class = .Create ∧ (¬ ∃ path, c.target = .ParentOf path) ∧
    ∃ n, c.address = .Concrete n

def CustomDestination (p : Pending) (catalog : descriptor.Catalog) (cs : Checks)
    (id : Str) (item : Option Std.Usize) (c : request.Check) (out : Update Pending) :=
  ∃ n, c.address = .Concrete n ∧ ∃ source, Action cs source ∧
    ∃ move : Bool, (move = true ↔ Relocates source c) ∧
    ∃ diag, Denial.ForCheck p.domain c diag ∧
      Collision p catalog c.permission.resource_type n id item diag move out

private theorem not_create (x : descriptor.AccessClass) :
    Tests (core.cmp.PartialEq.ne.trait_default
      descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass x .Create) (x ≠ .Create) := by
  cases x <;> first | exact ⟨false,rfl,by simp⟩ | exact ⟨true,rfl,by simp⟩

private theorem custom_skip (p : Pending) (catalog : descriptor.Catalog) (cs : Checks)
    (id : Str) (item : Option Std.Usize) (c : request.Check) (xs) (no : ¬ CreationSite c) :
    Pending.destination_loop.body p catalog cs id item ⟨c::xs⟩ = .ok (.cont ⟨xs⟩) := by
  obtain ⟨b,run,iff⟩ := not_create c.permission.class
  simp only [Pending.destination_loop.body,IteratorSliceIter.next_cons,bind_ok,run]
  cases b
  · have cls := Classical.byContradiction (mt iff.mpr Bool.false_ne_true)
    unfold CreationSite at no
    cases t : c.target <;> cases a : c.address <;> simp [cls,t,a] at no ⊢
  rfl

private theorem custom_hit (p : Pending) (catalog : descriptor.Catalog) (cs : Checks)
    (id : Str) (item : Option Std.Usize) (c : request.Check) (xs)
    (ne : cs.val ≠ []) (input : CheckInput c) (yes : CreationSite c)
    (room : p.tasks.val.length+1 < UScalarTy.Usize.size) :
    ∃ out, Pending.destination_loop.body p catalog cs id item ⟨c::xs⟩ = .ok (.done out) ∧
      ∀ r, CustomDestination p catalog cs id item c r ↔ r = out := by
  obtain ⟨cls,notParent,n,addr⟩ := yes
  obtain ⟨b,run,iff⟩ := not_create c.permission.class
  have off : b = false := Bool.eq_false_iff.mpr (fun h => iff.mp h cls)
  obtain ⟨i,source,choose,read,actionSpec⟩ := action ne
  obtain ⟨moving,_,moves,rfl,moveSpec⟩ := test_result (relocates source c)
  obtain ⟨diag,_,report,rfl,diagSpec⟩ := input.denial p.domain
  obtain ⟨⟨result,state⟩,_,call,rfl,spec⟩ :=
    collision p catalog c.permission.resource_type n id item diag moving room
  refine ⟨(result,state),?_,by intro; simp only [CustomDestination,addr,request.Address.Concrete.injEq,
    exists_eq_left',actionSpec,exists_eq_left,moveSpec,diagSpec,spec]⟩
  have reset (target) (eq : c.target = target) :
      request.Check.mk c.permission target c.reported c.supplied c.indirect (.Concrete n) = c := by
    rw [← eq,← addr]
  cases t : c.target
  case ParentOf => exact (notParent ⟨_,t⟩).elim
  all_goals
    simp only [Pending.destination_loop.body,IteratorSliceIter.next_cons,bind_ok,run,off,
      Bool.false_eq_true,ite_false,t,addr,choose,read,reset _ t,moves,alloc.string.String.deref,
      alloc.string.String.as_str,report,call]
    cases result <;> rfl

def Destination (p : Pending) (catalog : descriptor.Catalog) (m : descriptor.Method)
    (target : request.Address) (cs : Checks) (id : Str) (item : Option Std.Usize) :
    Update Pending → Prop :=
  match m.address with
  | none => FirstOr CreationSite cs.val (CustomDestination p catalog cs id item) (· = (.Ok (),p))
  | some addr =>
    Pick (addr.operation = .Create ∨ addr.operation = .BatchCreate)
      (match target with
      | .Concrete n => fun out => ∃ diag, CreationDiagnostic p.domain m cs diag ∧
          Collision p catalog addr.resource_type n id item diag false out
      | _ => fun out => ∃ k, Primary m k ∧ ∃ status, Denial.Issued p.domain k pb%"" status ∧
          out = (.Err status,p))
      (· = (.Ok (),p))

theorem destination (p : Pending) (catalog : descriptor.Catalog) (m : descriptor.Method)
    (target : request.Address) (cs : Checks) (id : Str) (item : Option Std.Usize)
    (size : KeyFits m) (inputs : ∀ c ∈ cs.val, CheckInput c)
    (room : p.tasks.val.length+1 < UScalarTy.Usize.size) :
    Gives Eq (Pending.destination p catalog m target cs id item)
      (Destination p catalog m target cs id item) := by
  unfold Pending.destination Destination
  cases m.address with
  | none =>
    refine first_or _ _ _ _ (Pending.destination_loop.body p catalog cs id item)
      ⟨_,rfl,fun _ => Iff.rfl⟩ (custom_skip p catalog cs id item) ?_
    exact fun c mem xs yes => custom_hit p catalog cs id item c xs
      (List.ne_nil_of_mem mem) (inputs c mem) yes room
  | some addr =>
    dsimp -zeta only
    open_join check
    suffices active : Gives Eq (check true)
        (match target with
        | .Concrete n => fun out => ∃ diag, CreationDiagnostic p.domain m cs diag ∧
            Collision p catalog addr.resource_type n id item diag false out
        | _ => fun out => ∃ k, Primary m k ∧ ∃ status, Denial.Issued p.domain k pb%"" status ∧
            out = (.Err status,p)) by
      cases addr.operation <;>
        simp only [reduceCtorEq,true_or,or_true,or_self,pick_true trivial,pick_false (not_false : ¬ False),
          bind_ok] <;> first | exact active | exact ret rfl
    dsimp only [check,ite_true]
    cases target
    case Concrete n =>
      refine bind_fact (creation_diagnostic _ size _ inputs) (fun diag _ => ?_)
      obtain ⟨⟨v,q⟩,_,call,rfl,spec⟩ := collision p catalog addr.resource_type n id item diag false room
      refine known rfl (known call ?_)
      cases v <;> exact ⟨_,_,rfl,rfl,spec⟩
    all_goals
      exact known rfl (bind_fact (primary m) (fun k key => known rfl
        (bind_fact (Denial.denied p.domain k pb%"" .nil (size k key) (by decide)) (fun _ _ => ret rfl))))

theorem Destination.keeps {a slots cost p catalog m target cs id item out}
    (h : Destination p catalog m target cs id item out)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item)
    (inputs : ∀ c ∈ cs.val, CheckInput c) (named : ∀ n, target = .Concrete n → Canonical n) :
    Enqueued a slots (cost+1) p out.2 := by
  have skip : Enqueued a slots (cost+1) p p := ⟨queue.more (Nat.le_refl _) (Nat.le_succ _),rfl⟩
  unfold Destination at h
  cases addr : m.address <;> rw [addr] at h <;> dsimp only at h
  case none =>
    rcases h with ⟨_,first,_,at_,_,_,_,_,_,_,check⟩ | ⟨_,rfl⟩
    · exact check.keeps queue slot ((inputs _ first.mem).name _ at_)
    exact skip
  rcases h with ⟨_,step⟩ | ⟨_,rfl⟩
  · cases target <;> dsimp only at step
    case Concrete =>
      obtain ⟨_,_,check⟩ := step
      exact check.keeps queue slot (named _ rfl)
    all_goals obtain ⟨_,_,_,_,rfl⟩ := step;exact skip
  exact skip

#print axioms destination
#print axioms Destination.keeps
end AuthzProof.Enforcement
