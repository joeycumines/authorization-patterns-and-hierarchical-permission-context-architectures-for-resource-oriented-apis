module
public import AuthzProof.HandlerScan
public import AuthzProof.Screen

/-! §4.3. Ordered logical checks, shared physical reads. An operation
    wildcard and a wildcard addressing a singular read have different
    release rights. The proof keeps the original item and declaration
    indices even when a later check uses an earlier read. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

def WildcardRelease (m : descriptor.Method) (item : Option Std.Usize) (c : request.Check)
    (cs : Checks) : Release → Prop :=
  Pick (item = none ∧ m.batch = none ∧ m.item_filter = none ∧ m.server_streaming = false ∧
    Addressed m c cs) (· = .ResolveRead) (· = .CheckOnly)

theorem release (m : descriptor.Method) (item : Option Std.Usize) (c : request.Check)
    {cs : Checks} (ne : cs.val ≠ []) :
    Gives Eq (server.flow.wildcard_release m item c cs) (WildcardRelease m item c cs) := by
  obtain ⟨b,run,iff⟩ := addressed m c ne
  unfold server.flow.wildcard_release WildcardRelease
  cases item <;> cases m.batch <;> cases m.item_filter <;> cases m.server_streaming <;>
    simp only [core.option.Option.is_none,Option.isNone_none,Option.isNone_some,ite_true,
      Bool.false_eq_true,ite_false,run,bind_ok,reduceCtorEq,Bool.true_eq_false,true_and,
      false_and,← iff] <;>
    first | exact (ret rfl).same (by intro; simp [Pick]) | cases b <;> exact (ret rfl).same (by intro; simp [Pick])

def singleton (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size;decide⟩

def AddTask (p : Pending) (task : server.flow.Task) (out : Update Pending) :=
  ∃ ts : Tasks, ts.val = p.tasks.val ++ [task] ∧ out = (.Ok (),{p with tasks := ts})

def ReadAt (s : server.Server) (a : server.Authority) (m : descriptor.Method) (cs : Checks)
    (item : Option Std.Usize) (i : Std.Usize) (c : request.Check)
    (p : Pending) (diagnostic : server.Status) (n : name.Name) (out : Update Pending) :=
  ∃ placed, Placement p n diagnostic placed ∧
    ∃ addressed : Bool, (addressed = true ↔ Addressed m c cs) ∧
    ∃ t, placed.2.tasks.val[placed.1.val]? = some t ∧
    ∃ d, t.work = .Read d ∧
    ∃ demand, Demands.Requires a.subject a.revision c.permission.key d a.rules.val demand ∧
    ∃ visible : Bool, (visible = true ↔ ReportsMissing s a.rules.val c n) ∧
    ∃ needs : Slice Need,
      needs.val = t.needs.val ++ [⟨c.permission.key,diagnostic,item,i,visible,addressed⟩] ∧
      out = (.Ok (),{placed.2 with
        tasks := placed.2.tasks.set placed.1 {t with work := .Read demand,needs}})

def ObligationFor (s : server.Server) (a : server.Authority) (m : descriptor.Method) (cs : Checks)
    (item : Option Std.Usize) (i : Std.Usize) (c : request.Check)
    (p : Pending) (diagnostic : server.Status) : Update Pending → Prop :=
  match c.address with
  | .Concrete n => ReadAt s a m cs item i c p diagnostic n
  | .Wildcard pat =>
    Pick (ResourceTarget c.target)
      (fun out => ∃ mode, WildcardRelease m item c cs mode ∧ ∃ zero : Bool,
        (zero = true ↔ DisclosesZero s.store.catalog a.rules.val (Boundaries s)
          p.errors c.permission.key (singleton pat)) ∧
        AddTask p {TaskFor (.Resolve c.permission.key pat) diagnostic with
          release := mode,disclose_zero := zero} out)
      (Pick (SearchCheck m c) (AddTask p (TaskFor (.FilterParents c.permission.key pat) diagnostic))
        (· = (.Err diagnostic,p)))
  | _ => (· = (.Err diagnostic,p))

def ScheduleOne (s : server.Server) (a : server.Authority) (m : descriptor.Method) (cs : Checks)
    (item : Option Std.Usize) (i : Std.Usize) (c : request.Check) (p : Pending) :=
  Pick (MethodPreview m c a.rules.val p.errors .Pending)
    (fun out => ∃ diagnostic, Denial.ForCheck p.domain c diagnostic ∧
      ObligationFor s a m cs item i c p diagnostic out)
    (· = (core.result.Result.Ok (),p))

def Scheduled (s : server.Server) (a : server.Authority) (m : descriptor.Method) (cs : Checks)
    (item : Option Std.Usize) (p : Pending) :=
  Walk (ScheduleOne s a m cs item) 0 cs.val p

private theorem add_task {p : Pending} {task : server.flow.Task} {j : Std.Usize}
    (space : p.tasks.val.length+1 < UScalarTy.Usize.size) :
    Gives (Updated j) (do
      let ts ← alloc.vec.Vec.push p.tasks task
      Result.ok (ControlFlow.cont ({p with tasks := ts},j))) (AddTask p task) := by
  unfold AddTask
  exact bind_fact (append_result _ _ space) (fun _ _ => ret .more)

set_option maxHeartbeats 1600000 in
theorem schedule_one (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    {cs : Checks} {c} (input : CheckInput c) (item : Option Std.Usize)
    {i j : Std.Usize} (atC : cs.val[i.val]? = some c) (inc : j.val = i.val+1)
    {p : Pending} {slots cost} (queue : Queue a slots cost p.tasks)
    (room : cost+1 < UScalarTy.Usize.size) (rules : a.rules.val.length ≤ Storage.userEnd) :
    Gives (Updated j) (Pending.schedule_checks_loop.body s a m cs item p i)
      (ScheduleOne s a m cs item i c p) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atC
  have ne := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  have test : i < cs.len := ShapeBound.below.mpr lt
  have space : p.tasks.val.length+1 < UScalarTy.Usize.size := by have := queue.size;omega
  obtain ⟨v,_,preview,rfl,unique⟩ := method_check_preview m c a.rules p.errors
  have wait := unique .Pending
  unfold Pending.schedule_checks_loop.body ScheduleOne
  simp only [test,ite_true,Slice.index_usize_of_lt _ _ lt,eq,advance_known i j inc,bind_ok,
    alloc.vec.Vec.deref_eq,preview]
  cases v
  all_goals try solve | rw [pick_false (mt wait.mp (by simp))]; exact ret .more
  rw [pick_true (wait.mpr rfl)]
  refine bind_fact (input.denial p.domain) (fun status _ => ?_)
  unfold ObligationFor
  cases addr : c.address
  case Unbound | Unknown | Missing => exact ret .stop
  case Concrete n =>
    unfold ReadAt
    refine bind_fact (row_index p n status space) (fun placed chosen => ?_)
    refine bind_fact (test_result (addressed m c ne)) (fun b _ => ?_)
    obtain ⟨t,d,atT,read,_⟩ := chosen.read
    obtain ⟨within,element⟩ := List.getElem?_eq_some_iff.mp atT
    have borrow : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice server.flow.Task)
        placed.2.tasks placed.1 = .ok (t,placed.2.tasks.set placed.1) := by
      rw [alloc.vec.Vec.index_mut_usize_eq,alloc.vec.Vec.deref_eq,Slice.index_mut_usize_of_lt _ _ within,element]
    refine known borrow ?_
    dsimp only
    rw [read]
    dsimp only
    conv => arg 3;ext;simp only [atT,Option.some.injEq,exists_eq_left',read,
      server.Obligation.Read.injEq]
    obtain ⟨placedOk,counts,_⟩ := queue.row chosen
    have mem := List.mem_of_getElem? atT
    obtain ⟨ps,es⟩ := ((placedOk.all t mem).demand d read).space rules
    refine bind_fact (Demands.demands a d _ ps es) (fun demand _ => ?_)
    refine known (textClone _) (bind_fact (test_result
      (may_report_missing s a.rules c (input.name n addr))) (fun disclose _ => ?_))
    have size := counts t mem
    exact bind_fact (append_result _ _ (by omega)) (fun _ _ => ret .more)
  case Wildcard pat =>
    obtain ⟨_,resource,spec⟩ := resource_target c.target
    refine known resource (pick_iff spec (fun _ => ?_) (fun _ => ?_))
    · refine bind_fact (release m item c ne) (fun selected _ => ?_)
      have push : alloc.vec.Vec.push (alloc.vec.Vec.new _) pat = .ok (singleton pat) :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      refine known (textClone _) (known (CatalogReady.copyPattern pat) (known rfl
        (known push (known (boundaries_for s) ?_))))
      exact bind_fact (test_result (may_disclose_zero _ _ _ _ _ _)) (fun _ _ => add_task space)
    obtain ⟨_,filter,law⟩ := search_check m c
    exact known filter (pick_iff law (fun _ => known (textClone _)
      (known (CatalogReady.copyPattern pat) (known rfl (add_task space)))) (fun _ => ret .stop))

def Enqueued (a : server.Authority) (slots cost : Nat) (p r : Pending) :=
  Queue a slots cost r.tasks ∧ r = {p with tasks := r.tasks}

theorem Enqueued.trans {a n v w p r t} (first : Enqueued a n v p r) (last : Enqueued a n w r t) :
    Enqueued a n w p t :=
  ⟨last.1,last.2.trans (congrArg (fun u : Pending => {u with tasks := t.tasks}) first.2)⟩

theorem Enqueued.more {a n v w p r} (h : Enqueued a n v p r) (le : v ≤ w) : Enqueued a n w p r :=
  ⟨h.1.more (Nat.le_refl _) le,h.2⟩

theorem AddTask.keeps {a slots cost p out t} (add : AddTask p t out)
    (queue : Queue a slots cost p.tasks) (valid : Queued a slots (cost+1) t) :
    Enqueued a slots (cost+1) p out.2 := by
  obtain ⟨_,append,rfl⟩ := add
  exact ⟨queue.add valid append,rfl⟩

theorem ScheduleOne.keeps {s a m cs item i c p out slots cost}
    (step : ScheduleOne s a m cs item i c p out)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) :
    Enqueued a slots (cost+1) p out.2 := by
  have skip : Enqueued a slots (cost+1) p p := ⟨queue.more (Nat.le_refl _) (Nat.le_succ _),rfl⟩
  rcases step with ⟨_,diag,_,work⟩ | ⟨_,rfl⟩
  · unfold ObligationFor at work
    cases addr : c.address <;> rw [addr] at work <;> dsimp only at work
    case Concrete =>
      obtain ⟨placed,place,b,_,t,atT,d,read,next,req,vis,_,needs,add,rfl⟩ := work
      let need : Need := ⟨c.permission.key,diag,item,i,vis,b⟩
      refine ⟨queue.attach (need := need) place atT read req slot add,?_⟩
      exact congrArg (fun u : Pending => {u with
        tasks := placed.2.tasks.set placed.1 {t with work := .Read next,needs}}) (queue.row place).2.2
    case Wildcard =>
      rcases work with ⟨_,_,_,_,_,add⟩ | ⟨_,⟨_,add⟩ | ⟨_,rfl⟩⟩
      · exact add.keeps queue ⟨⟨by simp [TaskFor],by simp [TaskFor],by simp [TaskFor]⟩,Nat.zero_le _,by simp [TaskFor]⟩
      · exact add.keeps queue ⟨⟨by simp [TaskFor],by simp [TaskFor],by simp [TaskFor]⟩,Nat.zero_le _,by simp [TaskFor]⟩
      exact skip
    all_goals subst out;exact skip
  exact skip

/-- Even a failed item may have added tasks before its failing check. -/
theorem Scheduled.keeps {s a m cs item p out slots cost}
    (done : Scheduled s a m cs item p out)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) :
    Enqueued a slots (cost+cs.val.length) p out.2 := by
  suffices aux : ∀ {n xs p out}, Walk (ScheduleOne s a m cs item) n xs p out →
      ∀ {cost}, Queue a slots cost p.tasks → Enqueued a slots (cost+xs.length) p out.2 from
    aux done queue
  intro n xs p out h
  induction h with
  | nil => exact fun q => ⟨q,rfl⟩
  | more _ head _ ih =>
    intro cost q
    have step := head.keeps q slot
    exact (step.trans (ih step.1)).more (by simp;omega)
  | stop _ head =>
    intro cost q
    exact (head.keeps q slot).more (by simp)

theorem schedule_checks (s : server.Server) (a : server.Authority) (m : descriptor.Method)
    (cs : Checks) (item : Option Std.Usize) (p : Pending)
    (inputs : ∀ c ∈ cs.val, CheckInput c)
    {slots cost} (queue : Queue a slots cost p.tasks) (slot : InSlot slots item)
    (room : cost + cs.val.length < UScalarTy.Usize.size) (rules : a.rules.val.length ≤ Storage.userEnd) :
    Gives Eq (Pending.schedule_checks p s a m cs item) (Scheduled s a m cs item p) := by
  refine walk cs (fun x => Pending.schedule_checks_loop.body s a m cs item x.1 x.2)
    (ScheduleOne s a m cs item) (fun i w => Queue a slots (cost+i) w.tasks) ?_ ?_ p queue
  · intro w i last _
    have stop : ¬ i < cs.len := mt ShapeBound.below.mp (Nat.not_lt.mpr (Nat.le_of_eq last.symm))
    simp [Pending.schedule_checks_loop.body,stop]
  · intro w i j c atC inc prior
    have lt := (List.getElem?_eq_some_iff.mp atC).1
    refine ⟨schedule_one s a m (inputs _ (List.mem_of_getElem? atC)) item atC inc prior
      (by omega) rules,?_⟩
    intro t h
    rw [inc,← Nat.add_assoc]
    exact (h.keeps prior slot).1

#print axioms schedule_checks
#print axioms Scheduled.keeps
end AuthzProof.Enforcement
