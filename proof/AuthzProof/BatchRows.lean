module
public import AuthzProof.AdvancePreflight
public import AuthzProof.ItemSchedule
public import AuthzProof.PolicyGeometry
public import AuthzProof.ScreenBatch
public import AuthzProof.ScreenBatchPrivacy

/-! §4.3. A missing resource is reported before anything that is wrong with the
    request, and no answer shows that a name led to what the caller may not see.
    So a unit that the library itself ends, because something is wrong with it
    or one of its names is hidden, reads every row that has to be there, also
    where no check waits for it. A single call and an atomic batch are one unit.
    In a partial batch the operation is one, and so is each item. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

/-! ### What the library ends -/

/-- A malformed item. -/
def Faulty (o : Option server.Status) : Prop := ∃ s, o = some s ∧ Handler.reason s.failure = .InvalidArgument

theorem is_invalid (o : Option server.Status) : Tests (server.flow.is_invalid o) (Faulty o) := by
  unfold server.flow.is_invalid Faulty
  cases o with
  | none => exact ⟨false,rfl,by simp⟩
  | some s =>
    cases code : Handler.reason s.failure <;>
      simp [Tests,server.Status.code,Handler.status_reason,code,server.Code.Insts.CoreCmpPartialEqCode.eq,server.Code.read_discriminant]

/-- The request is malformed, or one of its items is. -/
def Wrong (p : Pending) : Prop := p.invalid = true ∨ ∃ o ∈ p.statuses.val, Faulty o

theorem is_wrong (p : Pending) : Tests (Pending.is_wrong p) (Wrong p) := by
  unfold Pending.is_wrong Wrong
  cases p.invalid with
  | true => exact ⟨true,rfl,by simp⟩
  | false =>
    have scan : Tests (Pending.is_wrong_loop ⟨p.statuses.val⟩) (∃ o ∈ p.statuses.val, Faulty o) := by
      refine Scan.any Pending.is_wrong_loop.body Faulty rfl (fun o rest => ?_) p.statuses.val
      obtain ⟨b,run,means⟩ := is_invalid o
      cases b <;> simp [Pending.is_wrong_loop.body,core.slice.iter.IteratorSliceIter.next_cons,run,← means]
    obtain ⟨b,run,means⟩ := scan
    exact ⟨b,run,by simpa using means⟩

/-- A name of these requirements led to what the caller may not see. -/
def Hides (cs : List request.Check) : Prop := ∃ c ∈ cs, c.hidden ≠ none

theorem hides (cs : Checks) : Tests (server.flow.hides cs) (Hides cs.val) := by
  refine Scan.any server.flow.hides_loop.body (fun c : request.Check => c.hidden ≠ none) rfl (fun c rest => ?_) cs.val
  cases seen : c.hidden <;>
    simp [server.flow.hides_loop.body,core.slice.iter.IteratorSliceIter.next_cons,seen,core.option.Option.is_some]

/-- The item names what the caller may not see, or what does not exist and need not. Its answer may not show which. -/
def Veiled (it : request.Item) : Prop := it.hidden = true ∨ Hides it.checks.val ∨ it.allow_missing = true ∧ NamesNothing it.address it.checks.val

theorem is_veiled (it : request.Item) : Tests (server.flow.is_veiled it) (Veiled it) := by
  obtain ⟨b,run,means⟩ := hides it.checks
  obtain ⟨n,nothing,says⟩ := names_nothing it.address it.checks
  unfold server.flow.is_veiled Veiled
  cases hid : it.hidden <;> cases b <;> cases spares : it.allow_missing <;>
    simp [Tests,alloc.vec.Vec.deref_eq,run,nothing,← means,← says]

def VeilsAny (plan : request.Plan) : Prop := (∃ it ∈ plan.items.val, Veiled it) ∨ plan.hidden = true ∨ Hides plan.operation.val

/-- The caller holds every key that the items need throughout the region of the batch. -/
def HoldsThroughout (s : server.Server) (a : server.Authority) (plan : request.Plan) (region : Option domain.Pattern) : Prop :=
  ∀ it ∈ plan.items.val, ReportsUnbindable region it a.rules.val (Boundaries s)

private theorem veils_any (plan : request.Plan) : Tests (server.flow.veils_any plan) (VeilsAny plan) := by
  obtain ⟨b,last,outer⟩ := hides plan.operation
  unfold server.flow.veils_any VeilsAny
  simp only [core.slice.Slice.iter,alloc.vec.Vec.deref_eq,bind_ok]
  change Tests (iterate (fun it => server.flow.veils_any_loop.body plan.operation plan.hidden it) (plan.items.val.length + 1) ⟨plan.items.val⟩) _
  induction plan.items.val with
  | nil =>
    cases hid : plan.hidden with
    | true =>
      exact ⟨true,iterate_done (by simp [server.flow.veils_any_loop.body,core.slice.iter.IteratorSliceIter.next_nil]),by simp⟩
    | false =>
      exact ⟨b,iterate_done (by simp [server.flow.veils_any_loop.body,core.slice.iter.IteratorSliceIter.next_nil,
        alloc.vec.Vec.deref_eq,last]),by simpa using outer⟩
  | cons it rest ih =>
    obtain ⟨v,run,means⟩ := is_veiled it
    cases v with
    | true =>
      exact ⟨true,iterate_done (by simp [server.flow.veils_any_loop.body,core.slice.iter.IteratorSliceIter.next_cons,run]),
        by simp [means.mp rfl]⟩
    | false =>
      rw [List.length_cons,iterate_step (x' := ⟨rest⟩) (by
        simp [server.flow.veils_any_loop.body,core.slice.iter.IteratorSliceIter.next_cons,run])]
      exact ih.same (by simp [← means])

private theorem holds_throughout (s : server.Server) (a : server.Authority) (plan : request.Plan) (region : Option domain.Pattern) :
    Tests (server.flow.holds_throughout s a plan region) (HoldsThroughout s a plan region) := by
  refine Scan.all (fun it => server.flow.holds_throughout_loop.body s a region it)
    (fun it => ReportsUnbindable region it a.rules.val (Boundaries s)) rfl (fun it rest => ?_) plan.items.val
  obtain ⟨b,run,means⟩ := may_report_unbindable region it a.rules (Boundaries s)
  cases b <;> simp [server.flow.holds_throughout_loop.body,core.slice.iter.IteratorSliceIter.next_cons,boundaries_for,
    alloc.vec.Vec.deref_eq,run,← means]

/-! ### The rows that have to be there -/

/-- The name is one of the API's resources. Another parent is only a prefix, and has no row. -/
def Represented (cat : descriptor.Catalog) (n : name.Name) : Prop :=
  ∃ r ∈ cat.resources.val, ∃ pat ∈ r.patterns.val, Hierarchy.Binds pat n

theorem is_represented (cat : descriptor.Catalog) (n : name.Name) : Tests (server.flow.is_represented cat n) (Represented cat n) := by
  refine Scan.any (fun it => server.flow.is_represented_loop.body n it)
    (fun r : descriptor.Resource => ∃ pat ∈ r.patterns.val, Hierarchy.Binds pat n) rfl (fun r rest => ?_) cat.resources.val
  obtain ⟨b,run,means⟩ := in_domain r.patterns n
  cases b <;> simp only [server.flow.is_represented_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,
    descriptor.Resource.impl.patterns,alloc.vec.Vec.deref_eq,run,← means] <;> simp

/-- What the operation reports as a whole. One without requirements has no name to repeat. -/
def OperationDenial (domain : Str) (m : descriptor.Method) (cs : List request.Check) (s : server.Status) : Prop :=
  PrimaryDenial domain m cs s ∨ cs = [] ∧ ∃ k, Primary m k ∧ Denial.Issued domain k pb%"" s

theorem operation_denial (domain : Str) (m : descriptor.Method) (cs : Checks) (inputs : ∀ c ∈ cs.val, CheckInput c) (size : KeyFits m) :
    Gives Eq (server.flow.primary_denial domain m cs) (OperationDenial domain m cs.val) := by
  by_cases ne : cs.val = []
  · unfold server.flow.primary_denial OperationDenial PrimaryDenial
    refine (bind_fact (primary m) (fun k chosen => ?_)).same (Q := fun s => ∃ k, Primary m k ∧ Denial.Issued domain k pb%"" s)
      (fun s => by simp [ne, Scan.First])
    obtain ⟨s, _, run, rfl, only⟩ := Denial.denied domain k pb%"" .nil (size k chosen)
    simp only [core.slice.iter.into_iter_eq_ok,bind_ok,ne]
    exact ⟨s, s, iterate_done (by simp [server.flow.primary_denial_loop.body, core.slice.Slice.is_empty, ne,
      alloc.string.String.deref, alloc.string.String.as_str, run]), rfl, only⟩
  · exact (primary_denial domain m ne inputs).same fun s => by simp [OperationDenial, ne]

/-- The check is on the resource itself, through the field that the request or the item addresses. -/
def OnAddressed (m : descriptor.Method) (c : request.Check) : Prop := Addressed m c ∧ ResourceTarget c.target

section
variable (cat : descriptor.Catalog) (m : descriptor.Method) (upserts : Prop) (item : Option Std.Usize)

/-- What the unit acts on has to be there, unless the unit may create it. -/
def AsksAddress (address : Option request.Address) (diag : server.Status) (p : Pending) : Pending → Prop :=
  match address with
  | some (.Concrete n) => Pick (¬ upserts ∧ Represented cat n) (RequestsPresence p n diag item true) (· = p)
  | _ => (· = p)

/-- A check can be on another name than the one that the unit acts on. What it creates need not exist. -/
def AsksCheck (c : request.Check) (p : Pending) : Pending → Prop :=
  match c.address with
  | .Concrete n => Pick (¬ CreatesTarget c ∧ ¬ (upserts ∧ OnAddressed m c) ∧ Represented cat n)
      (fun q => ∃ d, Denial.ForCheck p.domain c d ∧ ∃ addressed : Bool, (addressed = true ↔ OnAddressed m c) ∧
        RequestsPresence p n d item addressed q) (· = p)
  | _ => (· = p)

/-- Every row that has to be there for the unit. -/
def RequestsNamed (address : Option request.Address) (cs : List request.Check) (diag : server.Status) (p q : Pending) : Prop :=
  ∃ r, AsksAddress cat upserts item address diag p r ∧ Threads (AsksCheck cat m upserts item) cs r q
end

def RequestsByOperation (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (p q : Pending) : Prop :=
  ∃ diag, OperationDenial p.domain m plan.operation.val diag ∧
    RequestsNamed cat m (Upserts p none) none plan.target plan.operation.val diag p q

def RequestsByItem (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (diag : server.Status) (i : Std.Usize)
    (it : request.Item) : Pending → Pending → Prop :=
  RequestsNamed cat m (ItemUpserts plan i) (some i) it.address it.checks.val diag

def RequestsParent (p : Pending) (cat : descriptor.Catalog) (plan : request.Plan) (diag : server.Status) (q : Pending) : Prop :=
  match plan.parent with
  | none => q = p
  | some c =>
    match c.hidden, c.address with
    | none, .Concrete n => Pick (Represented cat n) (RequestsPresence p n diag none true) (· = p) q
    | _, _ => q = p

/-- The rows of one item, if they belong to the answer of the batch or to an answer of its own. -/
def ItemRowTurn (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (whole concealed : Bool) (diag : server.Status)
    (i : Std.Usize) (it : request.Item) (p : Pending) (out : Sum Pending Pending) : Prop :=
  ∃ q, Pick (whole = true ∨ concealed = true ∨ Veiled it ∨ ∃ o, p.statuses.val[i.val]? = some o ∧ Faulty o)
    (RequestsByItem cat m plan diag i it p) (· = p) q ∧ out = .inl q

/-- The library ends the batch as a whole. -/
def EndsWhole (plan : request.Plan) (p : Pending) : Prop := p.partial = false ∧ (Wrong p ∨ VeilsAny plan)

/-- What a batch still reads before its destinations. -/
def RequestsResources (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan)
    (region : Option domain.Pattern) (diag : server.Status) (p : Pending) : Pending → Prop :=
  Pick (Missed p) (· = p) fun q =>
    ∃ whole : Bool, (whole = true ↔ EndsWhole plan p) ∧
    ∃ r, Pick (p.partial = true ∨ whole = true) (RequestsByOperation s.store.catalog m plan p) (· = p) r ∧
    ∃ t, Pass (ItemRowTurn s.store.catalog m plan whole (OperationFallback p).isSome diag) (fun x y => y = x) 0 plan.items.val r t ∧
      Pick (whole = true ∧ HoldsThroughout s a plan region) (RequestsParent t s.store.catalog plan diag) (· = t) q

/-! ### What the rows leave alone -/

section
variable {a : server.Authority} {slots cost v w : Nat} {p q r : Pending}

theorem Added.more (h : Added a slots v p q) (le : v ≤ w) : Added a slots w p q := ⟨h.1.more (Nat.le_refl _) le,h.2⟩

theorem Added.trans (first : Added a slots v p q) (last : Added a slots w q r) : Added a slots w p r := by
  obtain ⟨_,same,less⟩ := first
  obtain ⟨queue,also,more⟩ := last
  exact ⟨queue,by rw [also,same],Nat.le_trans less more⟩

theorem Added.opened (h : Added a slots cost p q) (opened : Opened p) : Opened q := by
  have same : q.«open» = p.«open» := by rw [h.2.1]
  exact Nat.le_trans (Nat.le_of_eq (congrArg _ same)) (Nat.le_trans opened h.2.2)

section
variable {cat : descriptor.Catalog} {m : descriptor.Method} {upserts : Prop} {item : Option Std.Usize}

theorem AsksAddress.keeps {address diag} (h : AsksAddress cat upserts item address diag p q)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) : Added a slots (cost+1) p q := by
  have still : Added a slots (cost+1) p p := .refl (queue.more (Nat.le_refl _) (Nat.le_succ _))
  unfold AsksAddress at h
  split at h
  · rcases h with ⟨_,h⟩ | ⟨_,rfl⟩
    · exact h.keeps queue slot
    · exact still
  · subst h; exact still

theorem AsksCheck.keeps {c} (h : AsksCheck cat m upserts item c p q)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) : Added a slots (cost+1) p q := by
  have still : Added a slots (cost+1) p p := .refl (queue.more (Nat.le_refl _) (Nat.le_succ _))
  unfold AsksCheck at h
  cases at_ : c.address <;> rw [at_] at h <;> dsimp only at h
  case Concrete =>
    rcases h with ⟨_,_,_,_,_,h⟩ | ⟨_,rfl⟩
    · exact h.keeps queue slot
    · exact still
  all_goals subst h; exact still

theorem RequestsNamed.keeps {address cs diag} (h : RequestsNamed cat m upserts item address cs diag p q)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) : Added a slots (cost + (cs.length+1)) p q := by
  obtain ⟨r,first,rest⟩ := h
  have start := first.keeps queue slot
  suffices all : ∀ {k cs r q}, Threads (AsksCheck cat m upserts item) cs r q → Queue a slots k r.tasks → Added a slots (k + cs.length) r q from
    (start.trans (all rest start.1)).more (by omega)
  intro k cs r q h
  induction h generalizing k with
  | nil => exact .refl
  | cons step _ ih =>
    intro queue
    have here := step.keeps queue slot
    exact (here.trans (ih here.1)).more (by simp; omega)
end

theorem RequestsPresence.only_tasks {n diag item addressed} (h : RequestsPresence p n diag item addressed q) : q = {p with tasks := q.tasks} := by
  obtain ⟨⟨i,r⟩,place,t,_,needs,_,rfl⟩ := h
  rcases place.2 with ⟨_,same⟩ | ⟨_,ts,_,same⟩ <;> dsimp only at same <;> subst same <;> rfl

theorem RequestsPresence.checks_only {n diag item addressed} (h : RequestsPresence p n diag item addressed q) (old : ChecksOnly p.tasks) :
    ChecksOnly q.tasks := by
  obtain ⟨⟨i,r⟩,place,t,at_,needs,_,rfl⟩ := h
  have placed : ChecksOnly r.tasks := by
    rcases place.2 with ⟨_,same⟩ | ⟨_,ts,eq,same⟩ <;> dsimp only at same <;> subst same
    · exact old
    · intro t mem
      change t ∈ ts.val at mem
      rw [eq] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact old t mem
      · cases List.mem_singleton.mp mem; exact nofun
  intro u mem
  change u ∈ (r.tasks.set i _).val at mem
  rw [Slice.set_val] at mem
  exact (List.mem_or_eq_of_mem_set mem).elim (placed u) (fun e => e ▸ placed t (List.mem_of_getElem? at_))

section
variable {cat : descriptor.Catalog} {m : descriptor.Method} {upserts : Prop} {item : Option Std.Usize}

/-- Whatever a request for a row preserves, all of them do. -/
theorem RequestsNamed.rel {R : Pending → Pending → Prop} (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c)
    {address cs diag} (one : ∀ {p q n d addressed}, (d = diag ∨ ∃ c, Denial.ForCheck p.domain c d) → RequestsPresence p n d item addressed q → R p q)
    (h : RequestsNamed cat m upserts item address cs diag p q) : R p q := by
  obtain ⟨r,first,rest⟩ := h
  refine trans ?_ (rest.rel refl trans fun {c s t} step => ?_)
  · unfold AsksAddress at first
    split at first
    · rcases first with ⟨_,h⟩ | ⟨_,rfl⟩
      · exact one (.inl rfl) h
      · exact refl _
    · subst first; exact refl _
  · unfold AsksCheck at step
    cases at_ : c.address <;> rw [at_] at step <;> dsimp only at step
    case Concrete =>
      rcases step with ⟨_,_,denial,_,_,h⟩ | ⟨_,rfl⟩
      · exact one (.inr ⟨_,denial⟩) h
      · exact refl _
    all_goals subst step; exact refl _

theorem RequestsNamed.only_tasks {address cs diag} (h : RequestsNamed cat m upserts item address cs diag p q) :
    q = {p with tasks := q.tasks} :=
  h.rel (R := fun p q => q = {p with tasks := q.tasks}) (fun _ => rfl) (fun f g => by rw [g,f]) (fun _ => (·.only_tasks))

theorem RequestsNamed.checks_only {address cs diag} (h : RequestsNamed cat m upserts item address cs diag p q)
    (old : ChecksOnly p.tasks) : ChecksOnly q.tasks :=
  h.rel (R := fun p q => ChecksOnly p.tasks → ChecksOnly q.tasks) (fun _ => id) (fun f g h => g (f h)) (fun _ => (·.checks_only)) old
end

theorem RequestsParent.keeps {cat plan diag} (h : RequestsParent p cat plan diag q) (queue : Queue a slots cost p.tasks) :
    Added a slots (cost+1) p q := by
  have still : Added a slots (cost+1) p p := .refl (queue.more (Nat.le_refl _) (Nat.le_succ _))
  unfold RequestsParent at h
  repeat' split at h
  all_goals first | exact h.elim (fun h => h.2.keeps queue nofun) (fun h => h.2 ▸ still) | (subst h; exact still)

theorem RequestsParent.only_tasks {cat plan diag} (h : RequestsParent p cat plan diag q) : q = {p with tasks := q.tasks} := by
  unfold RequestsParent at h
  repeat' split at h
  all_goals first
    | (subst h; rfl)
    | exact h.elim (fun h => h.2.only_tasks) (fun h => by rw [h.2])

theorem RequestsParent.checks_only {cat plan diag} (h : RequestsParent p cat plan diag q) (old : ChecksOnly p.tasks) : ChecksOnly q.tasks := by
  unfold RequestsParent at h
  repeat' split at h
  all_goals first
    | (subst h; exact old)
    | exact h.elim (fun h => h.2.checks_only old) (fun h => h.2 ▸ old)
end

/-! ### The calls -/

section
variable {a : server.Authority} {slots cost : Nat} {p : Pending}

theorem request_named (cat : descriptor.Catalog) (m : descriptor.Method) (address : Option request.Address) (cs : Checks) {upserts : Bool} {U : Prop}
    (means : upserts = true ↔ U) (diag : server.Status) (item : Option Std.Usize) (queue : Queue a slots cost p.tasks)
    (slot : InSlot slots item) (opened : Opened p) (inputs : ∀ c ∈ cs.val, CheckInput c)
    (room : cost + (cs.val.length+1) < UScalarTy.Usize.size) :
    Gives Eq (Pending.request_named p cat m address cs upserts diag item) (RequestsNamed cat m U item address cs.val diag p) := by
  unfold Pending.request_named RequestsNamed
  have first : Gives Eq (if upserts then Result.ok p else match address with
      | none => Result.ok p
      | some a => match a with
        | .Unbound => Result.ok p
        | .Concrete n => do
          let b ← server.flow.is_represented cat n
          if b then Pending.request_presence p n diag item true else Result.ok p
        | .Wildcard _ => Result.ok p
        | .Missing _ => Result.ok p
        | .Unknown => Result.ok p) (AsksAddress cat U item address diag p) := by
    unfold AsksAddress
    cases upserts with
    | true =>
      have may : U := means.mp rfl
      refine (ret rfl).same fun q => ?_
      split
      · simp [Pick,may]
      · exact Iff.rfl
    | false =>
      have no : ¬ U := fun h => Bool.noConfusion (means.mpr h)
      simp only [Bool.false_eq_true,ite_false]
      cases address with
      | none => exact ret rfl
      | some at_ =>
        cases at_ <;> first
          | exact ret rfl
          | (obtain ⟨_,run,represented⟩ := is_represented cat _
             exact known run (pick_iff (by simp [no,represented]) (fun _ => request_presence _ _ _ _ queue (by omega) opened) (fun _ => ret rfl)))
  open_join next
  refine via (y := _ >>= next) ?joined (bind_fact first (fun r asked => ?_))
  case joined =>
    cases upserts with
    | true => rfl
    | false =>
      cases address with
      | none => rfl
      | some at_ =>
        cases at_ with
        | Concrete n =>
          obtain ⟨b,run,_⟩ := is_represented cat n
          simp only [run,bind_ok]
          cases b <;> rfl
        | _ => rfl
  dsimp only [next]
  have start := asked.keeps queue slot
  simp only [core.slice.iter.into_iter_eq_ok,bind_ok]
  refine threads (fun x => Pending.request_named_loop.body cat m upserts item x.1 x.2) (AsksCheck cat m U item)
    (fun rest q => (∃ k, k + rest.length ≤ cost + (cs.val.length+1) ∧ Queue a slots k q.tasks) ∧ Opened q ∧ ∀ c ∈ rest, CheckInput c)
    (fun _ => rfl) ?_ cs.val r ⟨⟨cost+1,by omega,start.1⟩,start.opened opened,inputs⟩
  intro q c rest ⟨⟨k,le,held⟩,ready,good⟩
  rw [List.length_cons] at le
  constructor
  · obtain ⟨b,field,addressed⟩ := addressed m c
    obtain ⟨t,target,resource⟩ := resource_target c.target
    simp only [Pending.request_named_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,field,target]
    unfold AsksCheck
    have stay : Gives (fun flow t => flow = ControlFlow.cont (⟨rest⟩,t)) (Result.ok (ControlFlow.cont (⟨rest⟩,q) :
        ControlFlow (core.slice.iter.Iter request.Check × Pending) Pending)) (· = q) := ret rfl
    cases at_ : c.address <;> dsimp only <;> first | exact stay | (cases b <;> exact stay) | skip
    rename_i n
    let ask (x : Bool) : Result (ControlFlow (core.slice.iter.Iter request.Check × Pending) Pending) := do
      let z ← server.flow.is_represented cat n
      if z then do
        let d ← server.check_denial q.domain c
        let r ← Pending.request_presence q n d item x
        Result.ok (ControlFlow.cont (⟨rest⟩,r))
      else Result.ok (ControlFlow.cont (⟨rest⟩,q))
    suffices either : ∀ x : Bool, (x = true ↔ OnAddressed m c) → Gives (fun flow t => flow = ControlFlow.cont (⟨rest⟩,t))
        (do
          let y ← server.flow.creates_target c
          if y then Result.ok (ControlFlow.cont (⟨rest⟩,q))
          else if upserts then if x then Result.ok (ControlFlow.cont (⟨rest⟩,q)) else ask x else ask x) _ by
      cases b with
      | true => exact either t (by simp [OnAddressed,← addressed,← resource])
      | false => exact either false (by simp [OnAddressed,← addressed])
    intro x on
    dsimp only [ask]
    clear ask
    obtain ⟨y,creating,creates⟩ := creates_target c
    obtain ⟨z,represents,represented⟩ := is_represented cat n
    simp only [creating,represents,bind_ok]
    have ask : Gives (fun flow t => flow = ControlFlow.cont (⟨rest⟩,t)) (do
        let d ← server.check_denial q.domain c
        let r ← Pending.request_presence q n d item x
        Result.ok (ControlFlow.cont (⟨rest⟩,r) : ControlFlow (core.slice.iter.Iter request.Check × Pending) Pending))
        (fun r => ∃ d, Denial.ForCheck q.domain c d ∧ ∃ addressed : Bool, (addressed = true ↔ OnAddressed m c) ∧
          RequestsPresence q n d item addressed r) := by
      refine bind_fact ((good c List.mem_cons_self).denial q.domain) (fun d _ => ?_)
      have read : Gives (fun flow t => flow = ControlFlow.cont (⟨rest⟩,t)) (do
          let r ← Pending.request_presence q n d item x
          Result.ok (ControlFlow.cont (⟨rest⟩,r) : ControlFlow (core.slice.iter.Iter request.Check × Pending) Pending))
          (fun t => ∃ r, RequestsPresence q n d item x r ∧ t = r) :=
        bind_fact (request_presence n d item x held (by omega) ready) (fun r _ => ret rfl)
      refine read.same fun r => ?_
      simp only [exists_eq_right']
      refine ⟨fun ⟨y,is,h⟩ => ?_,fun h => ⟨x,on,h⟩⟩
      rwa [show x = y from Bool.eq_iff_iff.mpr (on.trans is.symm)]
    have picks : (¬ CreatesTarget c ∧ ¬ (U ∧ OnAddressed m c) ∧ Represented cat n) =
        ((!y && !(upserts && x) && z) = true) := by
      simp only [← creates,← means,← on,← represented,eq_iff_iff]
      cases y <;> cases upserts <;> cases x <;> cases z <;> decide
    rw [picks]
    cases y <;> cases upserts <;> cases x <;> cases z <;>
      simp only [Bool.not_true,Bool.not_false,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_true,ite_false] <;>
      first
        | (rw [pick_true (by decide)]; exact ask)
        | (rw [pick_false (by decide)]; exact stay)
  · intro t step
    have next := step.keeps held slot
    exact ⟨⟨k+1,by omega,next.1⟩,next.opened ready,fun c mem => good c (List.mem_cons_of_mem _ mem)⟩

theorem request_by_operation (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (size : KeyFits m)
    (inputs : ∀ c ∈ plan.operation.val, CheckInput c) (queue : Queue a slots cost p.tasks) (opened : Opened p)
    (room : cost + (plan.operation.val.length+1) < UScalarTy.Usize.size) :
    Gives Eq (Pending.request_named_by_operation p cat m plan) (RequestsByOperation cat m plan p) := by
  unfold Pending.request_named_by_operation RequestsByOperation
  refine bind_fact (operation_denial p.domain m plan.operation inputs size) (fun diag _ => ?_)
  obtain ⟨_,run,means⟩ := upserts p none
  exact known run (request_named cat m _ plan.operation means diag none queue nofun opened inputs room)

theorem RequestsByOperation.keeps {cat m plan q} (h : RequestsByOperation cat m plan p q) (queue : Queue a slots cost p.tasks) :
    Added a slots (cost + (plan.operation.val.length+1)) p q := by
  obtain ⟨_,_,h⟩ := h; exact h.keeps queue nofun

theorem RequestsByOperation.only_tasks {cat m plan q} (h : RequestsByOperation cat m plan p q) : q = {p with tasks := q.tasks} := by
  obtain ⟨_,_,h⟩ := h; exact h.only_tasks

theorem RequestsByOperation.checks_only {cat m plan q} (h : RequestsByOperation cat m plan p q) (old : ChecksOnly p.tasks) :
    ChecksOnly q.tasks := by
  obtain ⟨_,_,h⟩ := h; exact h.checks_only old

theorem request_by_item (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (diag : server.Status) {i : Std.Usize} {it : request.Item}
    (at_ : plan.items.val[i.val]? = some it) (inputs : ∀ c ∈ it.checks.val, CheckInput c) (queue : Queue a slots cost p.tasks)
    (slot : i.val < slots) (opened : Opened p) (room : cost + (it.checks.val.length+1) < UScalarTy.Usize.size) :
    Gives Eq (Pending.request_named_by_item p cat m plan i diag) (RequestsByItem cat m plan diag i it p) := by
  unfold Pending.request_named_by_item RequestsByItem
  refine known (index_known at_) ?_
  obtain ⟨_,run,means⟩ := item_upserts plan i
  exact known run (request_named cat m _ it.checks means diag (some i) queue (by simpa [InSlot] using slot) opened inputs room)

theorem request_parent (s : server.Server) (plan : request.Plan) (diag : server.Status) (queue : Queue a slots cost p.tasks)
    (room : cost+1 < UScalarTy.Usize.size) (opened : Opened p) :
    Gives Eq (Pending.request_parent p s plan diag) (RequestsParent p s.store.catalog plan diag) := by
  unfold Pending.request_parent RequestsParent
  cases plan.parent with
  | none => exact ret rfl
  | some c =>
    dsimp only
    cases c.hidden with
    | some _ => cases c.address <;> exact ret rfl
    | none =>
      cases c.address <;> first
        | exact ret rfl
        | (obtain ⟨_,run,means⟩ := is_represented s.store.catalog _
           exact known rfl (known run (pick_iff means (fun _ => request_presence _ diag none true queue room opened) (fun _ => ret rfl))))
end

abbrev RowCursor := Pending × Std.Usize

def rowPack (plan : request.Plan) (x : Pending) :=
  (x,plan.operation,plan.items,plan.chosen_id,plan.writes,plan.batch_mask,plan.blank,plan.target,plan.hidden,plan.parent,
    plan.partial,plan.allow_missing,plan.validate_only,plan.invalid)

abbrev rowBody (m : descriptor.Method) (plan : request.Plan) (diag : server.Status) (cat : descriptor.Catalog) (whole concealed : Bool) (x : RowCursor) :=
  Pending.request_resources_loop.body m plan diag cat whole concealed x.1 x.2

theorem request_items (a : server.Authority) (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (whole concealed : Bool)
    (diag : server.Status) {p cost} (start : Slotted a plan.items.val.length cost p)
    (inputs : ∀ it ∈ plan.items.val, ∀ c ∈ it.checks.val, CheckInput c)
    (room : cost + (CheckCount plan.items.val + plan.items.val.length) < UScalarTy.Usize.size) :
    Gives (fun result value => result = rowPack plan value) (Pending.request_resources_loop p m plan diag cat whole concealed ⟨0,by decide⟩)
        (Pass (ItemRowTurn cat m plan whole concealed diag) (fun x y => y = x) 0 plan.items.val p) ∧
      ∀ q, Pass (ItemRowTurn cat m plan whole concealed diag) (fun x y => y = x) 0 plan.items.val p q →
        Slotted a plan.items.val.length (cost + (CheckCount plan.items.val + plan.items.val.length)) q := by
  let n := plan.items.val.length
  let total := cost + (CheckCount plan.items.val + n)
  let inv := fun (_ : Nat) (rest : List request.Item) (x : Pending) => ∃ k, k + (CheckCount rest + rest.length) ≤ total ∧ Slotted a n k x
  have law : PassLaw plan.items Prod.mk (rowPack plan) (rowBody m plan diag cat whole concealed) (ItemRowTurn cat m plan whole concealed diag)
      (fun x y => y = x) inv (Slotted a n total) := by
    constructor
    · rintro x i last ⟨k,le,prior⟩
      have stop : ¬ i < alloc.vec.Vec.len plan.items :=
        mt ShapeBound.below.mp (Nat.not_lt.mpr (Nat.le_of_eq last.symm))
      constructor
      · simp only [rowBody,Pending.request_resources_loop.body,stop,ite_false]
        exact ret rfl
      rintro _ rfl;exact prior.more (by omega)
    rintro x i j it xs atX inc ⟨k,le,prior⟩
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atX
    rw [count_cons,List.length_cons] at le
    have test : i < alloc.vec.Vec.len plan.items := ShapeBound.below.mpr lt
    have known_ : i.val < x.statuses.val.length := by rw [prior.statuses];exact lt
    have here := List.getElem?_eq_getElem known_
    change total < _ at room
    refine ⟨?_,?_,?_⟩
    · have asked := request_by_item cat m plan diag atX (inputs it (List.mem_of_getElem? atX)) prior.queue lt prior.opened (by omega)
      obtain ⟨v,veil,veiled⟩ := is_veiled it
      obtain ⟨w,wrong,faulty⟩ := is_invalid x.statuses.val[i.val]
      have chosen : Gives Eq (if whole then Pending.request_named_by_item x cat m plan i diag else
            if concealed then Pending.request_named_by_item x cat m plan i diag else do
            let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Item) plan.items i
            let b ← server.flow.is_veiled i1
            if b then Pending.request_named_by_item x cat m plan i diag else do
              let o ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option server.Status)) x.statuses i
              let b1 ← server.flow.is_invalid o
              if b1 then Pending.request_named_by_item x cat m plan i diag else Result.ok x)
          (Pick (whole = true ∨ concealed = true ∨ Veiled it ∨ ∃ o, x.statuses.val[i.val]? = some o ∧ Faulty o) (RequestsByItem cat m plan diag i it x) (· = x)) := by
        rw [pick_or]
        refine pick (fun _ => asked) (fun _ => ?_)
        rw [pick_or]
        refine pick (fun _ => asked) (fun _ => ?_)
        rw [pick_or]
        refine known (index_known atX) (known veil (pick_iff veiled (fun _ => asked) (fun _ => ?_)))
        refine known (index_known here) (known wrong (pick_iff (by simp [here,faulty]) (fun _ => asked) (fun _ => ret rfl)))
      unfold ItemRowTurn
      simp only [rowBody,Pending.request_resources_loop.body,test,ite_true]
      refine via ?joined (bind_fact (g := fun q => do
        let index1 ← i + (⟨1,by decide⟩ : Std.Usize)
        Result.ok (ControlFlow.cont (q,index1))) chosen (fun q _ => known (advance_known i j inc) (ret .more)))
      simp only [index_known atX,index_known here,veil,wrong,bind_ok]
      cases whole <;> cases concealed <;> cases v <;> cases w <;> rfl
    · rintro t ⟨q,row,same⟩
      cases same
      refine ⟨k + (it.checks.val.length+1),by omega,?_⟩
      rcases row with ⟨_,h⟩ | ⟨_,rfl⟩
      · exact prior.held (h.keeps prior.queue (by simpa [InSlot] using lt)).held
      · exact prior.more (Nat.le_add_right ..)
    · rintro r ⟨_,_,bad⟩; cases bad
  exact law.exact p ⟨cost,Nat.le_refl _,start⟩ plan.items.bound

/-- What a batch can still ask for before its destinations. -/
def RowWork (plan : request.Plan) := plan.operation.val.length + CheckCount plan.items.val + plan.items.val.length + 2

theorem request_resources (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan)
    (region : Option domain.Pattern) (diag : server.Status) {p cost} (start : Slotted a plan.items.val.length cost p) (size : KeyFits m)
    (inputs : ∀ c ∈ plan.operation.val, CheckInput c) (items : ∀ it ∈ plan.items.val, ∀ c ∈ it.checks.val, CheckInput c)
    (room : cost + RowWork plan < UScalarTy.Usize.size) :
    Gives Eq (Pending.request_resources p s a m plan region diag) (RequestsResources s a m plan region diag p) ∧
      ∀ q, RequestsResources s a m plan region diag p q → Slotted a plan.items.val.length (cost + RowWork plan) q := by
  unfold RowWork at room ⊢
  have operation := request_by_operation s.store.catalog m plan size inputs start.queue start.opened (by omega)
  have after {whole : Bool} {r} (h : Pick (p.partial = true ∨ whole = true) (RequestsByOperation s.store.catalog m plan p) (· = p) r) :
      Slotted a plan.items.val.length (cost + (plan.operation.val.length+1)) r := by
    rcases h with ⟨_,h⟩ | ⟨_,rfl⟩
    · exact start.held (h.keeps start.queue).held
    · exact start.more (Nat.le_add_right ..)
  have pass (whole concealed : Bool) {r} (h : Slotted a plan.items.val.length (cost + (plan.operation.val.length+1)) r) :=
    request_items a s.store.catalog m plan whole concealed diag h items (by omega)
  constructor
  · unfold Pending.request_resources RequestsResources
    obtain ⟨_,missing,missed⟩ := lacks_resource p
    refine known missing (pick_iff missed (fun _ => ret rfl) (fun _ => known rfl ?_))
    have ends : Gives Eq (if p.partial then Result.ok false else do
        let b ← Pending.is_wrong p
        if b then Result.ok true else server.flow.veils_any plan) (fun whole => whole = true ↔ EndsWhole plan p) := by
      refine test_result ?_
      unfold EndsWhole
      cases p.partial with
      | true => exact ⟨false,rfl,by simp⟩
      | false =>
        obtain ⟨b,run,means⟩ := is_wrong p
        obtain ⟨v,veils,veiled⟩ := veils_any plan
        cases b with
        | true => exact ⟨true,by simp [run],by simp [means.mp rfl]⟩
        | false => exact ⟨v,by simp [run,veils],by simp [← means,veiled]⟩
    open_join next
    refine via (y := _ >>= next) ?joined (bind_fact ends (fun whole _ => ?_))
    case joined =>
      cases p.partial with
      | true => rfl
      | false =>
        obtain ⟨b,run,_⟩ := is_wrong p
        simp only [run,bind_ok]
        cases b <;> rfl
    dsimp -zeta only [next]
    clear next
    refine known (operation_fallback p) ?_
    have fbSome : core.option.Option.is_some (OperationFallback p) = (OperationFallback p).isSome := by
      cases OperationFallback p <;> rfl
    have rest (r : Pending) (asked : Pick (p.partial = true ∨ whole = true) (RequestsByOperation s.store.catalog m plan p) (· = p) r) :
        Gives Eq (do
          let (self2, v, v1, s0, v2, o1, o2, o3, b1, o4, b2, b3, b4, b5) ←
            Pending.request_resources_loop r m plan diag s.store.catalog whole (core.option.Option.is_some (OperationFallback p)) (⟨0,by decide⟩ : Std.Usize)
          if whole then
            let b6 ← server.flow.holds_throughout s a ⟨v,v1,s0,v2,o1,o2,o3,b1,o4,b2,b3,b4,b5⟩ region
            if b6 then Pending.request_parent self2 s ⟨v,v1,s0,v2,o1,o2,o3,b1,o4,b2,b3,b4,b5⟩ diag else Result.ok self2
          else Result.ok self2)
          (fun q => ∃ t, Pass (ItemRowTurn s.store.catalog m plan whole (OperationFallback p).isSome diag) (fun x y => y = x) 0 plan.items.val r t ∧
            Pick (whole = true ∧ HoldsThroughout s a plan region) (RequestsParent t s.store.catalog plan diag) (· = t) q) := by
      rw [fbSome]
      obtain ⟨⟨_,t,run,rfl,only⟩,safe⟩ := pass whole (OperationFallback p).isSome (after asked)
      have staged := safe t ((only _).mpr rfl)
      have loop : Pending.request_resources_loop r m plan diag s.store.catalog whole (OperationFallback p).isSome (⟨0,by decide⟩ : Std.Usize) = .ok (rowPack plan t) := run
      simp only [only,exists_eq_left]
      refine known loop ?_
      dsimp only [rowPack]
      obtain ⟨_,holds,held⟩ := holds_throughout s a plan region
      cases whole with
      | false => exact (ret rfl).same fun q => by simp [Pick]
      | true =>
        simp only [ite_true,true_and]
        exact known holds (pick_iff held (fun _ => request_parent s plan diag staged.queue (by omega) staged.opened) (fun _ => ret rfl))
    have asks : Gives Eq (if p.partial then Pending.request_named_by_operation p s.store.catalog m plan
        else if whole then Pending.request_named_by_operation p s.store.catalog m plan else Result.ok p)
        (Pick (p.partial = true ∨ whole = true) (RequestsByOperation s.store.catalog m plan p) (· = p)) := by
      rw [pick_or]
      exact pick (fun _ => operation) (fun _ => pick (fun _ => operation) (fun _ => ret rfl))
    refine via (y := (if p.partial then Pending.request_named_by_operation p s.store.catalog m plan
        else if whole then Pending.request_named_by_operation p s.store.catalog m plan else Result.ok p) >>= fun r => do
          let (self2, v, v1, s0, v2, o1, o2, o3, b1, o4, b2, b3, b4, b5) ←
            Pending.request_resources_loop r m plan diag s.store.catalog whole (core.option.Option.is_some (OperationFallback p)) (⟨0,by decide⟩ : Std.Usize)
          if whole then
            let b6 ← server.flow.holds_throughout s a ⟨v,v1,s0,v2,o1,o2,o3,b1,o4,b2,b3,b4,b5⟩ region
            if b6 then Pending.request_parent self2 s ⟨v,v1,s0,v2,o1,o2,o3,b1,o4,b2,b3,b4,b5⟩ diag else Result.ok self2
          else Result.ok self2) ?joined (bind_fact asks rest)
    case joined => cases p.partial <;> cases whole <;> rfl
  · intro q h
    rcases h with ⟨_,rfl⟩ | ⟨_,whole,_,r,asked,t,items,last⟩
    · exact start.more (Nat.le_add_right ..)
    have staged := (pass whole (OperationFallback p).isSome (after asked)).2 t items
    rcases last with ⟨_,h⟩ | ⟨_,rfl⟩
    · exact (staged.held (h.keeps staged.queue).held).more (by omega)
    · exact staged.more (by omega)

#print axioms request_resources
end AuthzProof.Enforcement
