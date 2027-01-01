module
public import AuthzProof.HandlerScan
public import AuthzProof.Screen
public import AuthzProof.Explain
public import AuthzProof.ScreenBatchFlags

/-! §4.3. The checks that wait for the store. Each reads a row or asks for the rows of a range, and all that read one
    row share that read. A check also says, before any lookup, what a refusal would name if its row were absent.

    A name can lead to a target that the caller may not see. A requirement that fails there counts as one on an unknown
    name, so neither the answer nor what it names shows that the name led somewhere. -/
@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

/-! ## Which field a denial is about -/

instance : DecidableEq Role := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse nofun

private theorem open_role (role : Role) :
    core.cmp.PartialEq.ne.trait_default Role.Insts.CoreCmpPartialEqRole role .Hidden = .ok (decide (role ≠ .Hidden)) := by
  cases role <;> rfl

/-- How the caller named the target of a check. -/
def RoleOf (c : request.Check) : Role := if c.hidden = none then .Known else .Hidden

theorem named_role (c : request.Check) : server.flow.named_role c = .ok (RoleOf c) := by
  unfold server.flow.named_role RoleOf
  cases c.hidden <;> rfl

theorem RoleOf.not_witness (c : request.Check) : RoleOf c ≠ .Witness := by
  unfold RoleOf; split <;> nofun

theorem RoleOf.known {c : request.Check} (h : c.hidden = none) : RoleOf c = .Known := ite_eq_left h
theorem RoleOf.hidden {c : request.Check} (h : c.hidden ≠ none) : RoleOf c = .Hidden := ite_eq_right h

open Classical in
/-- A requirement on another field than the addressed one is independent of it. A derived parent is not the addressed
    row, so its failure says nothing about that row. -/
noncomputable def Group (c : request.Check) (addressed : Bool) (role : Role) : Std.U8 :=
  if addressed = false then INDEPENDENT
  else if role ≠ .Hidden ∧ ∃ path, c.target = .ParentOf path then UNDISCLOSED else MATCHED

theorem denied_group (c : request.Check) (addressed : Bool) (role : Role) :
    server.flow.denied_group c addressed role = .ok (Group c addressed role) := by
  unfold server.flow.denied_group Group
  cases addressed with
  | false => simp
  | true => cases role <;> cases c.target <;> simp [open_role]

/-- The check names the row itself through the addressed field, not the parent that is derived from it. -/
def AddressesRow (m : descriptor.Method) (c : request.Check) : Prop := Addressed m c ∧ ∀ path, c.target ≠ .ParentOf path

/-- The row that the call addresses, if it names one openly: that of its own target, or else of the first check on the
    addressed field. -/
def AddressedRow (target : Option request.Address) (m : descriptor.Method) (cs : Checks) : Option name.Name → Prop :=
  match target with
  | some (.Concrete n) => (· = some n)
  | some _ => (· = none)
  | none => fun place => ∃ found, Scan.Lookup (AddressesRow m) cs.val found ∧ place = match found with
      | some c => if c.hidden = none then match c.address with
          | .Concrete n => some n
          | _ => none
        else none
      | none => none

theorem addressed_row (target : Option request.Address) (m : descriptor.Method) (cs : Checks) :
    Gives Eq (server.flow.addressed_row target m cs) (AddressedRow target m cs) := by
  unfold server.flow.addressed_row AddressedRow
  cases target with
  | some a => cases a <;> first | exact ret rfl | exact known (nameClone _) (ret rfl)
  | none =>
    simp only [core.slice.iter.into_iter_eq_ok, bind_ok]
    generalize cs.val = xs
    induction xs with
    | nil =>
      change Gives Eq (iterate (server.flow.addressed_row_loop.body m) (0 + 1) ⟨[]⟩) _
      have bare : Scan.Lookup (AddressesRow m) [] none := by simp [Scan.Lookup]
      have only : ∀ found, Scan.Lookup (AddressesRow m) [] found ↔ found = none := fun found => ⟨fun h => h.unique bare, fun e => e ▸ bare⟩
      simp only [only, exists_eq_left]
      exact ⟨none, none, iterate_done rfl, rfl, fun _ => Iff.rfl⟩
    | cons c xs ih =>
      change Gives Eq (iterate (server.flow.addressed_row_loop.body m) (xs.length + 1 + 1) ⟨c :: xs⟩) _
      obtain ⟨b, run, own⟩ := addressed m c
      by_cases hit : AddressesRow m c
      · have yes : b = true := own.mpr hit.1
        have here : ∀ found, Scan.Lookup (AddressesRow m) (c :: xs) found ↔ found = some c := fun found =>
          ⟨fun h => h.unique (y := some c) (Scan.First.cons.mpr (.inl ⟨rfl, hit⟩)), fun e => e ▸ Scan.First.cons.mpr (.inl ⟨rfl, hit⟩)⟩
        simp only [here, exists_eq_left]
        refine ⟨_, _, iterate_done (y := if c.hidden = none then match c.address with | .Concrete n => some n | _ => none else none) ?_, rfl, fun _ => Iff.rfl⟩
        cases t : c.target <;> cases at_ : c.address <;> cases seen : c.hidden <;> first
          | exact (hit.2 _ t).elim
          | simp [server.flow.addressed_row_loop.body, run, yes, t, at_, seen, nameClone, core.option.Option.is_none]
      · have miss : ∀ found, Scan.Lookup (AddressesRow m) (c :: xs) found ↔ Scan.Lookup (AddressesRow m) xs found := by
          rintro (_ | found)
          · simp [Scan.Lookup, hit]
          · exact Scan.First.cons.trans ⟨fun h => (h.resolve_left fun h => hit h.2).2, fun h => .inr ⟨hit, h⟩⟩
        simp only [miss]
        have step : server.flow.addressed_row_loop.body m ⟨c :: xs⟩ = .ok (.cont ⟨xs⟩) := by
          cases b with
          | false => simp [server.flow.addressed_row_loop.body, run]
          | true =>
            cases t : c.target with
            | ParentOf path => simp [server.flow.addressed_row_loop.body, run, t]
            | _ => exact (hit ⟨own.mp rfl, fun path e => by rw [t] at e; cases e⟩).elim
        rw [iterate_step step]
        exact ih

def Placing (place : Option name.Name) (n : name.Name) : Prop := ∃ row, place = some row ∧ row.path = n.path

theorem is_place (place : Option name.Name) (n : name.Name) : Tests (server.flow.is_place place n) (Placing place n) := by
  unfold server.flow.is_place Placing
  cases place with
  | none => exact ⟨false, rfl, by simp⟩
  | some row => exact ⟨_, nameEquality _ _, by simp⟩

/-- What the call as a whole reports: the denial of its primary permission. -/
def PrimaryDenial (domain : Str) (m : descriptor.Method) (cs : List request.Check) (s : server.Status) : Prop :=
  ∃ k, Primary m k ∧ ∃ c, Denial.ForCheck domain c s ∧
    (Scan.First (fun c => c.permission.key = k) cs c ∨ (∀ c ∈ cs, c.permission.key ≠ k) ∧ cs[0]? = some c)

theorem primary_denial (domain : Str) (m : descriptor.Method) {cs : Checks} (ne : cs.val ≠ [])
    (inputs : ∀ c ∈ cs.val, CheckInput c) :
    Gives Eq (server.flow.primary_denial domain m cs) (PrimaryDenial domain m cs.val) := by
  unfold server.flow.primary_denial PrimaryDenial
  refine bind_fact (primary m) (fun k _ => ?_)
  simp only [core.slice.iter.into_iter_eq_ok, bind_ok]
  have pos := List.length_pos_iff.mpr ne
  have first : cs.val[0]? = some cs.val[0] := List.getElem?_eq_getElem pos
  have head : Slice.index_usize cs (⟨0, by decide⟩ : Std.Usize) = .ok cs.val[0] := Slice.index_usize_of_lt cs _ pos
  suffices scan : ∀ xs, (∀ c ∈ xs, CheckInput c) →
      Gives Eq (loop (server.flow.primary_denial_loop.body domain cs k) ⟨xs⟩) (fun s => ∃ c, Denial.ForCheck domain c s ∧
        (Scan.First (fun c => c.permission.key = k) xs c ∨ (∀ c ∈ xs, c.permission.key ≠ k) ∧ cs.val[0]? = some c)) from
    scan cs.val inputs
  intro xs
  induction xs with
  | nil =>
    intro _
    obtain ⟨s, _, run, rfl, spec⟩ := (inputs _ (List.mem_of_getElem? first)).denial domain
    refine ⟨s, s, iterate_done ?_, rfl, fun b => ?_⟩
    · simp [server.flow.primary_denial_loop.body, Primitives.slice_is_empty_exact, ne, head, run]
    · simp [Scan.First, first, spec]
  | cons c xs ih =>
    intro good
    change Gives Eq (iterate (server.flow.primary_denial_loop.body domain cs k) (xs.length + 1 + 1) ⟨c :: xs⟩) _
    by_cases hit : c.permission.key = k
    · obtain ⟨s, _, run, rfl, spec⟩ := (good c List.mem_cons_self).denial domain
      refine ⟨s, s, iterate_done ?_, rfl, fun b => ?_⟩
      · simp [server.flow.primary_denial_loop.body, Lookup.equal, hit, run]
      · simp [Scan.First.cons, hit, spec]
    · rw [iterate_step (x' := ⟨xs⟩) (by simp [server.flow.primary_denial_loop.body, Lookup.equal, hit])]
      exact (ih fun d h => good d (List.mem_cons_of_mem _ h)).same fun b => by simp [Scan.First.cons, hit]

/-! ## Reading a row -/

def singleton (x : α) : Slice α := ⟨[x],by change 1 < UScalarTy.Usize.size;decide⟩

/-- The requirement waits for the row beside the others that read it. -/
def ReadRow (a : server.Authority) (n : name.Name) (need : Need) (p q : Pending) : Prop :=
  ∃ placed, Placement p n need.denial placed ∧
    ∃ t, placed.2.tasks.val[placed.1.val]? = some t ∧
    ∃ d, t.work = .Read d ∧
    ∃ demand, Demands.Requires a.subject a.revision need.key d a.rules.val demand ∧
    ∃ needs : Slice Need, needs.val = t.needs.val ++ [need] ∧
      q = {placed.2 with tasks := placed.2.tasks.set placed.1 {t with work := .Read demand,needs}}

/-- The step adds work and changes nothing else. -/
def Added (a : server.Authority) (slots cost : Nat) (p r : Pending) :=
  Queue a slots cost r.tasks ∧ r = {p with tasks := r.tasks} ∧ p.tasks.val.length ≤ r.tasks.val.length

theorem Added.refl {a slots cost p} (queue : Queue a slots cost p.tasks) : Added a slots cost p p :=
  ⟨queue,rfl,Nat.le_refl _⟩

/-- Scheduling adds tasks and needs, and may explain or refuse, or find that a row is missing. -/
def Enqueued (a : server.Authority) (slots cost : Nat) (p r : Pending) :=
  Queue a slots cost r.tasks ∧ Reported {p with tasks := r.tasks} r ∧ p.tasks.val.length ≤ r.tasks.val.length

section
variable {a : server.Authority} {slots cost n v w : Nat} {p q r t : Pending}

theorem Added.enqueued (h : Added a slots cost p r) : Enqueued a slots cost p r := by
  obtain ⟨queue,same,grows⟩ := h
  exact ⟨queue,by rw [← same];exact .refl r,grows⟩

theorem Enqueued.trans (first : Enqueued a n v p r) (last : Enqueued a n w r t) : Enqueued a n w p t := by
  obtain ⟨_, before, less⟩ := first
  obtain ⟨queue, after, more⟩ := last
  refine ⟨queue, ⟨?_, after.verdicts.trans before.verdicts, after.statuses.trans before.statuses,
    after.effects.trans before.effects⟩, Nat.le_trans less more⟩
  rw [after.same, before.same]

theorem Enqueued.more (h : Enqueued a n v p r) (le : v ≤ w) : Enqueued a n w p r :=
  ⟨h.1.more (Nat.le_refl _) le,h.2⟩

theorem Enqueued.of_reported (queue : Queue a slots cost p.tasks) (h : Reported p q) : Enqueued a slots cost p q := by
  have same : q.tasks = p.tasks := by rw [h.same]
  exact ⟨same ▸ queue, by rw [same]; exact h, Nat.le_of_eq (by rw [same])⟩

theorem Enqueued.of_judged (queue : Queue a slots cost p.tasks) (h : Judged p q) : Enqueued a slots cost p q :=
  .of_reported queue h.reported

theorem Enqueued.refl (queue : Queue a slots cost p.tasks) : Enqueued a slots cost p p := .of_judged queue (.refl p)

theorem Enqueued.placed {item} (h : Enqueued a n w p q) (at_ : Placed p item) : Placed q item :=
  h.2.1.placed ⟨at_.verdict, at_.status⟩

/-- No task finishes while others are added. -/
theorem Enqueued.opened (h : Enqueued a n w p q) (opened : Opened p) : Opened q := by
  have same : q.«open» = p.«open» := by rw [h.2.1.same]
  exact Nat.le_trans (Nat.le_of_eq (congrArg _ same)) (Nat.le_trans opened h.2.2)

theorem read_row {need : Need} (queue : Queue a slots cost p.tasks) (row : name.Name)
    (room : cost+1 < UScalarTy.Usize.size) (rules : a.rules.val.length ≤ Storage.userEnd) (opened : Opened p) :
    Gives Eq (Pending.read_row p a row need) (ReadRow a row need p) := by
  have space : p.tasks.val.length+1 < UScalarTy.Usize.size := by have := queue.size; omega
  unfold Pending.read_row ReadRow
  refine bind_fact (row_index p row need.denial space opened) (fun placed chosen => ?_)
  obtain ⟨t,d,atT,read,_⟩ := chosen.read
  obtain ⟨within,element⟩ := List.getElem?_eq_some_iff.mp atT
  have borrow : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice server.flow.Task)
      placed.2.tasks placed.1 = .ok (t,placed.2.tasks.set placed.1) := by
    rw [alloc.vec.Vec.index_mut_usize_eq,alloc.vec.Vec.deref_eq,Slice.index_mut_usize_of_lt _ _ within,element]
  refine known borrow ?_
  simp only [read, atT, Option.some.injEq, exists_eq_left', server.Obligation.Read.injEq]
  obtain ⟨placedOk,counts,_⟩ := queue.row chosen
  have mem := List.mem_of_getElem? atT
  obtain ⟨ps,es⟩ := ((placedOk.all t mem).demand d read).space rules
  refine bind_fact (Demands.demands a d _ ps es) (fun demand _ => ?_)
  have size := counts t mem
  exact known rfl (bind_fact (append_result _ _ (by omega)) (fun _ _ => ret rfl))

theorem ReadRow.keeps {need : Need} {row} (h : ReadRow a row need p q) (queue : Queue a slots cost p.tasks)
    (slot : InSlot slots need.item) : Enqueued a slots (cost+1) p q := by
  obtain ⟨placed,place,t,atT,d,read,next,req,needs,add,rfl⟩ := h
  refine ⟨queue.attach (need := need) place atT read req slot add, ?_, by simpa using place.grows⟩
  have base := (queue.row place).2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [base]
end

/-! ## One check -/

theorem disclose_zero (s : server.Server) (a : server.Authority) (c : request.Check) (rs : Slice domain.Pattern) :
    Tests (server.Server.may_disclose_zero s a c rs)
      (DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key rs) := by
  unfold server.Server.may_disclose_zero
  simp only [boundaries_for, bind_ok]
  exact may_disclose_zero _ _ _ _ _ _

section
variable (s : server.Server) (a : server.Authority) (m : descriptor.Method) (c : request.Check)
  (item : Option Std.Usize) (i : Std.Usize)

open Classical in
/-- One row holds the evidence. Its absence is a cause already, unless the caller may learn of it. A second check on
    the addressed row through another field explains a refusal at once. A row found under a hidden name explains
    nothing. -/
def ReadsConcrete (n : name.Name) (addressed : Bool) (place : Option name.Name) (role : Role) (p q : Pending) : Prop :=
  let group := Group c addressed role
  ∃ d, Denial.ForCheck p.domain c d ∧
    ∃ disclose : Bool, (disclose = true ↔ ReportsMissing s a.rules.val n) ∧
      ∃ shared : Bool, (shared = true ↔ group = INDEPENDENT ∧ Placing place n) ∧
        let p1 := if role ≠ .Hidden ∧ group = MATCHED ∧ disclose = false then Explained p item UNDISCLOSED i d else p
        let p2 := if role ≠ .Hidden ∧ shared = true then Explained p1 item INDEPENDENT i d else p1
        ReadRow a n ⟨c.permission.key,d,item,group,i,disclose,decide (group = MATCHED) || shared,role⟩ p2 q

/-- What the call would say if the name led nowhere. An absence that the caller may not learn of refuses the call. If
    the name does lead somewhere, that is a cause, and that it led there may not show: the row found decides. A parent
    that the name was written under can be known without that. Its row then says what a refusal names, but refuses
    nothing. -/
def ExplainsAbsence (addressed : Bool) (place : Option name.Name) (p q : Pending) : Prop :=
  ∃ d, Denial.ForCheck p.domain c d ∧
    let group := if addressed then UNDISCLOSED else INDEPENDENT
    match Absent c with
    | .Missing rs =>
      Pick (DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key rs)
        (· = if addressed = false then Explained p item group i d else p)
        (· = if c.hidden = none then RefuseNow (Explained p item group i d) item else ConcealNow (Explained p item group i d) item) q
    | .Concrete parent => Pick (c.hidden ≠ none ∧ PointPreview a.rules.val c.permission.key parent p.errors .Pending)
        (ReadsConcrete s a c item i parent addressed place .Witness p) (· = p) q
    | _ => q = p

/-- A search of the resources that the call acts on can release the one it finds. -/
def WildcardRelease (acts : Bool) : Release :=
  if item = none ∧ m.batch = none ∧ m.item_filter = none ∧ m.server_streaming = false ∧ acts = true
  then .ResolveRead else .CheckOnly

def AddTask (p : Pending) (task : server.flow.Task) (q : Pending) :=
  ∃ ts : Tasks, ts.val = p.tasks.val ++ [task] ∧ q = {p with tasks := ts}

/-- One row must stand for the range. -/
def AddRange (range : domain.Pattern) (need : Need) (primary : server.Status) (release : Release) (p : Pending) :
    Pending → Prop :=
  AddTask (if need.addressed = true ∧ need.disclose = false ∧ need.role = .Known then
      Explained p need.item UNDISCLOSED need.order need.denial else p)
    {TaskFor (.Resolve need.key range) primary with needs := singleton need, release}

/-- The evidence that a requirement waits for. A hidden target has none if no handler can evaluate its grants. -/
def ObligationFor (cs : Checks) (place : Option name.Name) (p : Pending) (out : Update Pending) : Prop :=
  ∃ addressed : Bool, (addressed = true ↔ Addressed m c) ∧ ∃ d, Denial.ForCheck p.domain c d ∧
    match c.address with
    | .Concrete n =>
      Pick (c.hidden ≠ none ∧ ¬ Demands.Supported a.rules.val c.permission.key n s.handlers.predicates.val)
        (· = (.Err d,p)) (fun out => ∃ q, ReadsConcrete s a c item i n addressed place (RoleOf c) p q ∧ out = (.Ok (),q)) out
    | .Wildcard range =>
      Pick (ResourceTarget c.target)
        (fun out => ∃ disclose : Bool, (disclose = true ↔ DisclosesZero s.store.catalog a.rules.val (Boundaries s)
            s.errors c.permission.key (singleton range)) ∧
          ∃ primary, PrimaryDenial p.domain m cs.val primary ∧ ∃ acts : Bool, (acts = true ↔ ActedOn m c cs) ∧
          ∃ q, AddRange range ⟨c.permission.key,d,item,if addressed then MATCHED else INDEPENDENT,i,disclose,addressed,RoleOf c⟩
            primary (WildcardRelease m item acts) p q ∧ out = (.Ok (),q))
        (Pick (SearchCheck m c)
          (fun out => ∃ q, AddTask p (TaskFor (.FilterParents c.permission.key range) d) q ∧ out = (.Ok (),q))
          (· = (.Err d,p))) out
    | _ => out = (.Err d,p)

/-- Whether a requirement on a hidden target can still hold, once it was asked what it waits for. -/
def Pursues (cs : Checks) (view : policy.Preview) (p : Pending) : Bool × Pending → Prop :=
  Pick (Withheld m c c.address (Boundaries s)) (· = (false,p))
    (fun out => match view with
      | .Allowed => out = (true,p)
      | .Refuse => out = (false,p)
      | .Pending => ∃ r, ObligationFor s a m c item i cs none p r ∧ out = ((match r.1 with | .Ok _ => true | .Err _ => false),r.2))

/-- **One check.** What the rules settle needs no lookup. A refusal of a target that is not hidden was found before
    any check was scheduled. If a requirement on a hidden target cannot hold, the name counts as unknown. -/
def ScheduleOne (cs : Checks) (place : Option name.Name) (p : Pending) (out : Update Pending) : Prop :=
  ∃ addressed : Bool, (addressed = true ↔ Addressed m c) ∧ ∃ q, ExplainsAbsence s a c item i addressed place p q ∧
    ∃ view, MethodPreview m c a.rules.val q.errors view ∧
      Pick (c.hidden = none)
        (fun out => match view with
          | .Pending => ObligationFor s a m c item i cs place q out
          | _ => out = (.Ok (),q))
        (fun out => ∃ u, Pursues s a m c item i cs view q u ∧
          ∃ r, Pick (u.1 = true) (· = u.2) (Loses u.2 item addressed) r ∧ out = (.Ok (),r)) out
end

/-- A row that the call or the item names is missing. A name that leads somewhere the caller may not see is not. -/
def NamesNothing (target : Option request.Address) (cs : List request.Check) : Prop :=
  (∃ ranges, target = some (.Missing ranges)) ∨ HasMissing cs

theorem is_missing (target : Option request.Address) : Tests (server.flow.is_missing target) (∃ ranges, target = some (.Missing ranges)) := by
  unfold server.flow.is_missing
  cases target with
  | none => exact ⟨false, rfl, by simp⟩
  | some a => cases a <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

def Scheduled (s : server.Server) (a : server.Authority) (m : descriptor.Method) (target : Option request.Address)
    (hidden : Bool) (cs : Checks) (item : Option Std.Usize) (p : Pending) (out : Update Pending) : Prop :=
  ∃ place, Pick (hidden = true) (· = none) (AddressedRow target m cs) place ∧ ∃ q, Pick (NamesNothing target cs.val) (· = MissNow p item) (· = p) q ∧
    Walk (fun i c => ScheduleOne s a m c item i cs place) 0 cs.val q out

section
variable {s : server.Server} {a : server.Authority} {m : descriptor.Method} {c : request.Check}
  {item : Option Std.Usize} {i : Std.Usize} {p : Pending} {slots cost : Nat}

private theorem hidden_none (c : request.Check) : core.option.Option.is_none c.hidden = decide (c.hidden = none) := by
  cases c.hidden <;> rfl

private theorem hidden_some (c : request.Check) : core.option.Option.is_some c.hidden = decide (c.hidden ≠ none) := by
  cases c.hidden <;> rfl

private theorem is_unsupported (n : name.Name) : Tests (server.flow.is_unsupported s a c n)
    (c.hidden ≠ none ∧ ¬ Demands.Supported a.rules.val c.permission.key n s.handlers.predicates.val) := by
  unfold server.flow.is_unsupported
  obtain ⟨b, run, means⟩ := Demands.supported a.rules c.permission.key n s.handlers.predicates
  cases c.hidden with
  | none => exact ⟨false, rfl, by simp⟩
  | some _ => exact ⟨!b, by simp [core.option.Option.is_some, alloc.vec.Vec.deref_eq, run], by simp [← means]⟩

theorem schedule_row (input : CheckInput c) {n : name.Name} (canon : Canonical n) (at_ : Placed p item)
    (addressed : Bool) (place : Option name.Name) (role : Role) (queue : Queue a slots cost p.tasks)
    (room : cost+1 < UScalarTy.Usize.size) (rules : a.rules.val.length ≤ Storage.userEnd) (opened : Opened p) :
    Gives Eq (Pending.schedule_row p s a c n addressed place item i role)
      (ReadsConcrete s a c item i n addressed place role p) := by
  unfold Pending.schedule_row ReadsConcrete
  refine bind_fact (input.denial p.domain) (fun d _ => ?_)
  refine bind_fact (test_result (may_report_missing s a.rules canon)) (fun disclose _ => ?_)
  simp only [denied_group, bind_ok]
  generalize Group c addressed role = group
  obtain ⟨b, near, spot⟩ := is_place place n
  let shared := decide (group = INDEPENDENT) && b
  have shares : shared = true ↔ group = INDEPENDENT ∧ Placing place n := by simp [shared, spot]
  let p1 := if role ≠ .Hidden ∧ group = MATCHED ∧ disclose = false then Explained p item UNDISCLOSED i d else p
  let p2 := if role ≠ .Hidden ∧ shared = true then Explained p1 item INDEPENDENT i d else p1
  have j1 : Judged p p1 := by simp only [p1]; split <;> first | exact explained_judged .. | exact .refl _
  have j2 : Judged p1 p2 := by simp only [p2]; split <;> first | exact explained_judged .. | exact .refl _
  have s1 (kept : Bool) := explain_if at_ kept UNDISCLOSED i d
  have s2 (doubled : Bool) := explain_if (j1.placed at_) doubled INDEPENDENT i d
  have row := read_row (need := ⟨c.permission.key,d,item,group,i,disclose,decide (group = MATCHED) || shared,role⟩)
    (show Queue a slots cost p2.tasks by rw [j2.same, j1.same]; exact queue) n room rules
    (show Opened p2 by unfold Opened; rw [j2.same, j1.same]; exact opened)
  refine (via ?_ row).same fun q => ⟨fun ⟨x, is, h⟩ => ?_, fun h => ⟨shared, shares, h⟩⟩
  · simp only [p1] at s2
    simp only [open_role, near, s1, bind_ok, textClone, p2, p1, shared]
    by_cases x : role = .Hidden <;> by_cases y : group = INDEPENDENT <;> by_cases z : group = MATCHED <;>
      cases disclose <;> cases b <;> simp_all
  · have : x = shared := Bool.eq_iff_iff.mpr (is.trans shares.symm)
    subst this; exact h

theorem ReadsConcrete.keeps {n addressed place role q} (h : ReadsConcrete s a c item i n addressed place role p q)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) : Enqueued a slots (cost+1) p q := by
  obtain ⟨d, _, disclose, _, shared, _, row⟩ := h
  dsimp only at row
  have first : Judged p (if role ≠ .Hidden ∧ Group c addressed role = MATCHED ∧ disclose = false
      then Explained p item UNDISCLOSED i d else p) := by split <;> first | exact explained_judged .. | exact .refl _
  generalize (if role ≠ .Hidden ∧ Group c addressed role = MATCHED ∧ disclose = false
    then Explained p item UNDISCLOSED i d else p) = p1 at first row
  have second : Judged p1 (if role ≠ .Hidden ∧ shared = true then Explained p1 item INDEPENDENT i d else p1) := by
    split <;> first | exact explained_judged .. | exact .refl _
  have held := Enqueued.of_judged queue (first.trans second)
  exact held.trans (row.keeps held.1 slot)

theorem explain_absence (input : CheckInput c) (at_ : Placed p item) (addressed : Bool) (place : Option name.Name)
    (queue : Queue a slots cost p.tasks) (room : cost+1 < UScalarTy.Usize.size)
    (rules : a.rules.val.length ≤ Storage.userEnd) (opened : Opened p) :
    Gives Eq (Pending.explain_absence p s a c addressed place item i) (ExplainsAbsence s a c item i addressed place p) := by
  unfold Pending.explain_absence ExplainsAbsence
  have choose (f : Std.U8 → Result Pending) : (if addressed = true then (do let g ← Result.ok UNDISCLOSED; f g)
      else do let g ← Result.ok INDEPENDENT; f g) = f (if addressed = true then UNDISCLOSED else INDEPENDENT) := by
    cases addressed <;> rfl
  extract_lets -underBinder +onlyGivenNames jp
  rw [choose jp]
  dsimp only [jp]
  refine bind_fact (input.denial p.domain) (fun d _ => ?_)
  generalize (if addressed then UNDISCLOSED else INDEPENDENT : Std.U8) = group
  refine known (absent c) ?_
  cases away : Absent c with
  | Unbound | Wildcard _ | Unknown => exact ret rfl
  | Concrete parent =>
    dsimp only
    rw [hidden_some]
    by_cases seen : c.hidden = none
    · simp only [seen, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      exact (ret rfl).same fun q => by simp [Pick]
    have hides : c.hidden = some (.Concrete parent) := by
      obtain ⟨v, eq⟩ := Option.ne_none_iff_exists'.mp seen
      rw [eq, ← away]; simp [Absent, eq]
    obtain ⟨v, _, preview, rfl, only⟩ := point_preview a.rules c.permission.key parent p.errors
    simp only [ne_eq, seen, not_false_eq_true, decide_true, ite_true, true_and, only, alloc.vec.Vec.deref_eq,
      alloc.string.String.deref, alloc.string.String.as_str, preview, bind_ok]
    cases v with
    | Refuse | Allowed => exact (ret rfl).same fun q => by simp [Pick]
    | Pending =>
      exact (schedule_row input (input.absent parent hides) at_ addressed place .Witness queue room rules opened).same
        fun q => by simp [Pick]
  | Missing rs =>
    obtain ⟨b, run, means⟩ := disclose_zero s a c rs
    simp only [alloc.vec.Vec.deref_eq, run, bind_ok, hidden_none, explain_if at_]
    have later : Placed (Explained p item group i d) item := (explained_judged ..).placed at_
    cases b
    · have no : ¬ DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key rs :=
        fun h => Bool.false_ne_true (means.mpr h)
      by_cases plain : c.hidden = none <;> simp only [plain, decide_true, decide_false, Bool.false_eq_true, ite_true,
        ite_false, refuse later, conceal later] <;> exact (ret rfl).same fun q => by simp [Pick, no]
    · have yes := means.mp rfl
      cases addressed <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true] <;>
        exact (ret rfl).same fun q => by simp [Pick, yes]

theorem ExplainsAbsence.keeps {addressed place q} (h : ExplainsAbsence s a c item i addressed place p q)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) : Enqueued a slots (cost+1) p q := by
  have stay {r} (h : Judged p r) : Enqueued a slots (cost+1) p r :=
    .of_judged (queue.more (Nat.le_refl _) (Nat.le_succ _)) h
  obtain ⟨d, _, h⟩ := h
  dsimp only at h
  cases away : Absent c <;> rw [away] at h <;> dsimp only at h
  case Concrete =>
    rcases h with ⟨_, row⟩ | ⟨_, rfl⟩
    · exact row.keeps queue slot
    · exact stay (.refl _)
  case Missing =>
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> split
    · exact stay (explained_judged ..)
    · exact stay (.refl _)
    · exact stay ((explained_judged ..).trans (refused_judged ..))
    · exact stay ((explained_judged ..).trans (decided_judged ..))
  all_goals exact h ▸ stay (.refl _)

private theorem release (m : descriptor.Method) (item : Option Std.Usize) (acts : Bool) :
    server.flow.wildcard_release m item acts = .ok (WildcardRelease m item acts) := by
  unfold server.flow.wildcard_release WildcardRelease
  cases item <;> cases m.batch <;> cases m.item_filter <;> cases m.server_streaming <;> cases acts <;>
    simp [core.option.Option.is_none]

private theorem add_task {task : server.flow.Task} (space : p.tasks.val.length+1 < UScalarTy.Usize.size) :
    Gives Eq (do
      let ts ← alloc.vec.Vec.push p.tasks task
      Result.ok {p with tasks := ts}) (AddTask p task) := by
  unfold AddTask
  exact bind_fact (append_result _ _ space) (fun _ _ => ret rfl)

theorem resolve_range {need : Need} (at_ : Placed p need.item) (range : domain.Pattern) (primary : server.Status)
    (rel : Release) (space : p.tasks.val.length+1 < UScalarTy.Usize.size) :
    Gives Eq (Pending.resolve_range p range need primary rel) (AddRange range need primary rel p) := by
  unfold Pending.resolve_range AddRange
  let p1 := if need.addressed = true ∧ need.disclose = false ∧ need.role = .Known then
    Explained p need.item UNDISCLOSED need.order need.denial else p
  have judged : Judged p p1 := by simp only [p1]; split <;> first | exact explained_judged .. | exact .refl _
  let keeps := need.addressed && !need.disclose && decide (need.role = .Known)
  have kept : (if keeps = true then Explained p need.item UNDISCLOSED need.order need.denial else p) = p1 := by
    simp only [p1, keeps, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc]
  have push : alloc.vec.Vec.push (alloc.vec.Vec.new _) need = .ok (singleton need) := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
  extract_lets -underBinder +onlyGivenNames jp
  have role : Role.Insts.CoreCmpPartialEqRole.eq need.role .Known = .ok (decide (need.role = .Known)) := by
    generalize need.role = r; cases r <;> rfl
  refine via (y := jp keeps) (by simp only [keeps, role]; cases need.addressed <;> cases need.disclose <;> rfl) ?_
  dsimp only [jp]
  rw [explain_if at_, kept, bind_ok, textClone, bind_ok, CatalogReady.copyPattern, bind_ok]
  exact known rfl (known push (add_task (by rw [judged.same]; exact space)))

theorem AddTask.added {t q} (add : AddTask p t q) (queue : Queue a slots cost p.tasks)
    (valid : Queued a slots (cost+1) t) : Added a slots (cost+1) p q := by
  obtain ⟨_,append,rfl⟩ := add
  exact ⟨queue.add valid append,rfl,by simp [append]⟩

theorem AddTask.keeps {t q} (add : AddTask p t q) (queue : Queue a slots cost p.tasks)
    (valid : Queued a slots (cost+1) t) : Enqueued a slots (cost+1) p q := (add.added queue valid).enqueued

theorem AddRange.keeps {need : Need} {range primary rel q} (h : AddRange range need primary rel p q)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots need.item) : Enqueued a slots (cost+1) p q := by
  unfold AddRange at h
  have judged : Judged p (if need.addressed = true ∧ need.disclose = false ∧ need.role = .Known then
    Explained p need.item UNDISCLOSED need.order need.denial else p) := by split <;> first | exact explained_judged .. | exact .refl _
  have held := Enqueued.of_judged queue judged
  refine held.trans (h.keeps held.1 ⟨⟨?_, by simp [TaskFor], by simp [TaskFor]⟩, by simp [singleton], by simp [TaskFor]⟩)
  intro x mem
  cases List.mem_singleton.mp (show x ∈ [need] from mem); exact slot

theorem schedule_check {cs : Checks} (inputs : ∀ c ∈ cs.val, CheckInput c) (atC : cs.val[i.val]? = some c)
    (place : Option name.Name) (at_ : Placed p item) (queue : Queue a slots cost p.tasks)
    (room : cost+1 < UScalarTy.Usize.size) (rules : a.rules.val.length ≤ Storage.userEnd) (opened : Opened p) :
    Gives Eq (Pending.schedule_check p s a m cs place item i) (ObligationFor s a m c item i cs place p) := by
  have input := inputs c (List.mem_of_getElem? atC)
  have ne : cs.val ≠ [] := fun h => by simp [h] at atC
  have space : p.tasks.val.length+1 < UScalarTy.Usize.size := by have := queue.size; omega
  have at_i : Slice.index_usize cs i = .ok c := by
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atC
    rw [Slice.index_usize_of_lt _ _ lt, eq]
  unfold Pending.schedule_check ObligationFor
  refine known at_i (bind_fact (test_result (addressed m c)) (fun addressed _ => ?_))
  refine bind_fact (input.denial p.domain) (fun d _ => ?_)
  cases addr : c.address
  case Concrete n =>
    obtain ⟨b, lacks, means⟩ := is_unsupported (s := s) (a := a) (c := c) n
    refine known lacks (pick_iff means (fun _ => ret rfl) (fun _ => ?_))
    refine known (named_role c) ?_
    exact bind_fact (schedule_row input (input.name n addr) at_ addressed place _ queue room rules opened) (fun _ _ => ret rfl)
  case Wildcard range =>
    obtain ⟨_,resource,spec⟩ := resource_target c.target
    refine known resource (pick_iff spec (fun _ => ?_) (fun _ => ?_))
    · have push : alloc.vec.Vec.push (alloc.vec.Vec.new _) range = .ok (singleton range) :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      have group : server.flow.matched_group addressed = .ok (if addressed then MATCHED else INDEPENDENT) := by
        cases addressed <;> rfl
      refine known (CatalogReady.copyPattern range) (known push (known (textClone _) (known group ?_)))
      refine bind_fact (test_result (disclose_zero s a c _)) (fun disclose _ => known (named_role c) ?_)
      refine bind_fact (primary_denial p.domain m ne inputs) (fun primary _ => ?_)
      refine bind_fact (test_result (acted_on m c ne)) (fun acts _ => known (release m item acts) ?_)
      exact bind_fact (resolve_range (need := ⟨_,_,_,_,_,_,_,_⟩) at_ range primary _ space) (fun _ _ => ret rfl)
    obtain ⟨_,filter,law⟩ := search_check m c
    refine known filter (pick_iff law (fun _ => known (textClone _)
      (known (CatalogReady.copyPattern range) (known rfl ?_))) (fun _ => ret rfl))
    unfold AddTask
    refine (bind_fact (append_result _ _ space) (fun _ _ => ret rfl)).same fun out => ?_
    exact ⟨fun ⟨_, ⟨ts, all, is⟩, h⟩ => ⟨ts, all, is ▸ h⟩, fun ⟨ts, all, h⟩ => ⟨_, ⟨ts, all, rfl⟩, h⟩⟩
  all_goals exact ret rfl

theorem ObligationFor.keeps {cs place out} (h : ObligationFor s a m c item i cs place p out)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) : Enqueued a slots (cost+1) p out.2 := by
  have skip : Enqueued a slots (cost+1) p p := .refl (queue.more (Nat.le_refl _) (Nat.le_succ _))
  obtain ⟨_, _, d, _, h⟩ := h
  cases addr : c.address <;> rw [addr] at h <;> dsimp only at h
  case Concrete =>
    rcases h with ⟨_, rfl⟩ | ⟨_, _, h, rfl⟩
    · exact skip
    · exact h.keeps queue slot
  case Wildcard =>
    rcases h with ⟨_, _, _, _, _, _, _, _, h, rfl⟩ | ⟨_, ⟨_, _, h, rfl⟩ | ⟨_, rfl⟩⟩
    · exact h.keeps queue slot
    · exact h.keeps queue ⟨⟨by simp [TaskFor],by simp [TaskFor],by simp [TaskFor]⟩,Nat.zero_le _,by simp [TaskFor]⟩
    · exact skip
  all_goals subst h; exact skip

theorem Pursues.keeps {cs view out} (h : Pursues s a m c item i cs view p out)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) : Enqueued a slots (cost+1) p out.2 := by
  have skip : Enqueued a slots (cost+1) p p := .refl (queue.more (Nat.le_refl _) (Nat.le_succ _))
  rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact skip
  cases view with
  | Pending => obtain ⟨_, h, rfl⟩ := h; exact h.keeps queue slot
  | _ => subst h; exact skip

theorem pursue {cs : Checks} (inputs : ∀ c ∈ cs.val, CheckInput c) (atC : cs.val[i.val]? = some c)
    (view : policy.Preview) (at_ : Placed p item) (queue : Queue a slots cost p.tasks)
    (room : cost+1 < UScalarTy.Usize.size) (rules : a.rules.val.length ≤ Storage.userEnd) (opened : Opened p) :
    Gives Eq (Pending.pursue p s a m cs view item i) (Pursues s a m c item i cs view p) := by
  have at_i : Slice.index_usize cs i = .ok c := by
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atC
    rw [Slice.index_usize_of_lt _ _ lt, eq]
  unfold Pending.pursue Pursues
  obtain ⟨b, run, means⟩ := withheld m c c.address (Boundaries s)
  refine known at_i (known (boundaries_for s) (known run (pick_iff means (fun _ => ret rfl) (fun _ => ?_))))
  cases view with
  | Allowed | Refuse => exact ret rfl
  | Pending =>
    refine bind_fact (schedule_check inputs atC none at_ queue room rules opened) ?_
    rintro ⟨_ | _, q⟩ _ <;> exact ret rfl

theorem consider {cs : Checks} (inputs : ∀ c ∈ cs.val, CheckInput c) (atC : cs.val[i.val]? = some c)
    (place : Option name.Name) (at_ : Placed p item) (slot : InSlot slots item) (queue : Queue a slots cost p.tasks)
    (room : cost+2 < UScalarTy.Usize.size) (rules : a.rules.val.length ≤ Storage.userEnd) (opened : Opened p) :
    Gives Eq (Pending.consider p s a m cs place item i) (ScheduleOne s a m c item i cs place p) := by
  have input := inputs c (List.mem_of_getElem? atC)
  have at_i : Slice.index_usize cs i = .ok c := by
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atC
    rw [Slice.index_usize_of_lt _ _ lt, eq]
  unfold Pending.consider ScheduleOne
  refine known at_i (bind_fact (test_result (addressed m c)) (fun addressed _ => ?_))
  refine bind_fact (explain_absence input at_ addressed place queue (by omega) rules opened) (fun q h => ?_)
  have held := h.keeps queue slot
  refine bind_fact (method_check_preview m c c.address a.rules q.errors) (fun view _ => ?_)
  rw [hidden_some]
  by_cases seen : c.hidden = none
  · simp only [seen, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, pick_true]
    cases view with
    | Allowed | Refuse => exact ret rfl
    | Pending => exact schedule_check inputs atC place (held.placed at_) held.1 (by omega) rules (held.opened opened)
  simp only [seen, ne_eq, not_false_eq_true, decide_true, ite_true, pick_false]
  refine bind_fact (pursue inputs atC view (held.placed at_) held.1 (by omega) rules (held.opened opened)) ?_
  rintro ⟨passed, r⟩ h
  have there := (h.keeps held.1 slot).placed (held.placed at_)
  cases passed with
  | true => exact (ret rfl).same fun out => by simp [Pick]
  | false => exact (bind_fact (lose there addressed) (fun _ _ => ret rfl)).same fun out => by simp [Pick]

theorem ScheduleOne.keeps {cs place out} (step : ScheduleOne s a m c item i cs place p out)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) : Enqueued a slots (cost+2) p out.2 := by
  obtain ⟨_, _, q, first, view, _, h⟩ := step
  have held := first.keeps queue slot
  have stay : Enqueued a slots (cost+2) p q := held.more (Nat.le_succ _)
  rcases h with ⟨_, h⟩ | ⟨_, u, h, r, last, rfl⟩
  · cases view with
    | Pending => exact held.trans (h.keeps held.1 slot)
    | _ => subst h; exact stay
  have next := held.trans (h.keeps held.1 slot)
  rcases last with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact next
  · exact next.trans (.of_reported next.1 h.reported)

/-- Even a failed item may have added tasks before its failing check. -/
theorem Scheduled.keeps {target hidden cs out} (done : Scheduled s a m target hidden cs item p out)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) :
    Enqueued a slots (cost+2*cs.val.length) p out.2 := by
  obtain ⟨place, _, q, marks, done⟩ := done
  have first : Judged p q := by
    rcases marks with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact decided_judged ..
    · exact .refl _
  have held := Enqueued.of_judged queue first
  refine held.trans ?_
  suffices aux : ∀ {n xs p out}, Walk (fun i c => ScheduleOne s a m c item i cs place) n xs p out →
      ∀ {cost}, Queue a slots cost p.tasks → Enqueued a slots (cost+2*xs.length) p out.2 from
    aux done held.1
  intro n xs p out h
  induction h with
  | nil => exact fun q => .refl q
  | more _ head _ ih =>
    intro cost q
    have step := head.keeps q slot
    exact (step.trans (ih step.1)).more (by simp;omega)
  | stop _ head =>
    intro cost q
    exact (head.keeps q slot).more (by simp;omega)

theorem schedule_checks (s : server.Server) (a : server.Authority) (m : descriptor.Method) (target : Option request.Address)
    (hidden : Bool) (cs : Checks) (item : Option Std.Usize) (p : Pending)
    (inputs : ∀ c ∈ cs.val, CheckInput c) (at_ : Placed p item)
    {slots cost} (queue : Queue a slots cost p.tasks) (slot : InSlot slots item)
    (room : cost + 2*cs.val.length < UScalarTy.Usize.size) (rules : a.rules.val.length ≤ Storage.userEnd) (opened : Opened p) :
    Gives Eq (Pending.schedule_checks p s a m target hidden cs item) (Scheduled s a m target hidden cs item p) := by
  unfold Pending.schedule_checks Scheduled
  have choose : Gives Eq (if hidden = true then Result.ok none else server.flow.addressed_row target m cs)
      (Pick (hidden = true) (· = none) (AddressedRow target m cs)) := by
    cases hidden with
    | true => exact (ret rfl).same fun _ => by simp [Pick]
    | false => exact (addressed_row target m cs).same fun _ => by simp [Pick]
  extract_lets -underBinder +onlyGivenNames jp
  refine via (y := _ >>= jp) (by cases hidden <;> rfl) (bind_fact choose (fun place _ => ?_))
  dsimp only [jp]
  obtain ⟨b, run, missing⟩ := is_missing target
  obtain ⟨b', run', row⟩ := has_missing cs
  suffices rest : ∀ q, Judged p q → Gives Eq (Pending.schedule_checks_loop q s a m cs item place ⟨0, by decide⟩)
      (Walk (fun i c => ScheduleOne s a m c item i cs place) 0 cs.val q) by
    simp only [run, run', bind_ok, mark_absent at_]
    have marked := rest _ (decided_judged p (VerdictOf p item).missed item)
    cases b with
    | true => exact marked.same fun out => by simp [pick_true (show NamesNothing target cs.val from .inl (missing.mp rfl)), MissNow]
    | false =>
      cases b' with
      | true => exact marked.same fun out => by simp [pick_true (show NamesNothing target cs.val from .inr (row.mp rfl)), MissNow]
      | false =>
        have no : ¬ NamesNothing target cs.val := fun h => h.elim (fun h => Bool.noConfusion (missing.mpr h)) fun h => Bool.noConfusion (row.mpr h)
        exact (rest p (.refl p)).same fun out => by simp [pick_false no]
  intro q first
  have held := Enqueued.of_judged queue first
  have queue := held.1
  have opened := held.opened opened
  have at_ := first.placed at_
  refine walk cs (fun x => Pending.schedule_checks_loop.body s a m cs item place x.1 x.2)
    (fun i c => ScheduleOne s a m c item i cs place)
    (fun i w => Queue a slots (cost+2*i) w.tasks ∧ Placed w item ∧ Opened w) ?_ ?_ q ⟨queue,at_,opened⟩
  · intro w i last _
    have stop : ¬ i < cs.len := mt ShapeBound.below.mp (Nat.not_lt.mpr (Nat.le_of_eq last.symm))
    simp [Pending.schedule_checks_loop.body,stop]
  · intro w i j c atC inc ⟨prior,there,open_⟩
    have lt := (List.getElem?_eq_some_iff.mp atC).1
    have more : i < cs.len := ShapeBound.below.mpr lt
    constructor
    · obtain ⟨⟨r,q⟩,_,run,rfl,spec⟩ := consider (s := s) (m := m) inputs atC place there slot prior (by omega) rules open_
      refine ⟨match r with | .Ok _ => .cont (q,j) | .Err e => .done (.Err e,q),(r,q),?_,?_,spec⟩
      · simp only [Pending.schedule_checks_loop.body,more,ite_true,run,bind_ok]
        cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,advance_known i j inc,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
      · cases r with
        | Ok u => cases u; exact .more
        | Err e => exact .stop
    · intro t h
      have held := h.keeps prior slot
      exact ⟨by rw [inc]; exact held.1.more (Nat.le_refl _) (by omega),held.placed there,held.opened open_⟩
end

#print axioms schedule_checks
#print axioms Scheduled.keeps
end AuthzProof.Enforcement
