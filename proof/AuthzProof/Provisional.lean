module
public import AuthzProof.Schedule
public import AuthzProof.Upsert

/-! A proposed effect is not permission. An explicit shaped address
    takes precedence over the active permission with highest priority.
    The latter supplies the fallback address for a custom batch item. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Grants Gives SchemaRules

def Shaped (m : descriptor.Method) (op : descriptor.Standard) :=
  ∃ a, m.address = some a ∧ a.operation = op

theorem shaped (m : descriptor.Method) (op : descriptor.Standard) :
    Tests (descriptor.Method.is_standard m op) (Shaped m op) := by
  unfold descriptor.Method.is_standard Shaped
  cases m.address with
  | none => exact ⟨_,rfl,by simp⟩
  | some a =>
    simp only [Option.some.injEq,exists_eq_left']
    cases a.operation <;> cases op <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

def Proposed (n : name.Name) : server.ReadKind → server.Effect
  | .Read => .Read n
  | .Write => .Write n
  | .Delete => .Delete n
  | .OpenStream => .OpenStream
  | .List => .List n

theorem proposed (k : server.ReadKind) (n : name.Name) :
    server.flow.effect k n = .ok (Proposed n k) := by
  cases k <;> simp [server.flow.effect,nameClone,Proposed]

def FromAction (cs : Checks) : Option name.Name → Prop :=
  Pick (cs.val = []) (· = none) fun out =>
    ∃ c, Action cs c ∧ out = match c.address with
      | .Concrete n => some n
      | _ => none

def ItemTarget (it : request.Item) : Option name.Name → Prop :=
  match it.address with
  | some (.Concrete n) => (· = some n)
  | _ => FromAction it.checks

theorem item_target (it : request.Item) : Gives Eq (server.item_target it) (ItemTarget it) := by
  have fallback : Gives Eq (do
      let b ← alloc.vec.Vec.is_empty it.checks
      if b then Result.ok none else
        let i ← server.action_check it.checks
        let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check) it.checks i
        match c.address with
        | .Unbound => Result.ok none
        | .Concrete n => do
          let copy ← name.Name.Insts.CoreCloneClone.clone n
          Result.ok (some copy)
        | .Wildcard _ => Result.ok none
        | .Missing _ => Result.ok none
        | .Unknown => Result.ok none) (FromAction it.checks) := by
    unfold FromAction
    refine known (empty _) (pick_iff decide_eq_true_iff (fun _ => ret rfl) (fun ne => ?_))
    obtain ⟨i,x,call,get,only⟩ := action ne
    simp only [call,alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,get,bind_ok,only,exists_eq_left]
    cases x.address <;> first | exact ret rfl | exact known (nameClone _) (ret rfl)
  unfold server.item_target ItemTarget
  cases it.address with
  | none => exact fallback
  | some addr =>
    cases addr <;> first | exact fallback | exact known (nameClone _) (ret rfl)

/-- An item with a name that leads nowhere changes nothing, if it does not fail. -/
def ItemEffect (m : descriptor.Method) (it : request.Item) : server.Effect → Prop :=
  Pick (NamesNothing it.address it.checks.val) (· = .NoChange) fun e =>
    ∃ target, ItemTarget it target ∧
    match target with
    | none => e = .NoChange
    | some n => ∃ k, ItemKind m it.checks k ∧ e = Proposed n k

theorem item_effect (m : descriptor.Method) (it : request.Item) :
    Gives Eq (server.flow.item_effect m it) (ItemEffect m it) := by
  unfold server.flow.item_effect ItemEffect
  obtain ⟨_,nothing,means⟩ := names_nothing it.address it.checks
  refine known nothing (pick_iff means (fun _ => ret rfl) (fun _ => ?_))
  refine bind_fact (item_target it) (fun target _ => ?_)
  cases target with
  | none => exact ret rfl
  | some n =>
    refine bind_fact (item_kind m it.checks) (fun k _ => ?_)
    rw [proposed];exact ret rfl

/-- The check is for creating what it is on. -/
def CreatesTarget (c : request.Check) : Prop :=
  c.permission.class = descriptor.AccessClass.Create ∧ ResourceTarget c.target

theorem creates_target (c : request.Check) : Tests (server.flow.creates_target c) (CreatesTarget c) := by
  obtain ⟨b,cls,isCls⟩ := is_class c.permission.class .Create
  obtain ⟨r,res,isRes⟩ := resource_target c.target
  unfold server.flow.creates_target CreatesTarget
  simp only [cls,bind_ok]
  cases b
  · exact ⟨false,rfl,by simp [← isCls]⟩
  · exact ⟨r,res,by simp [← isCls,isRes]⟩

/-- The call's own target is a resource that need not exist yet. A shape
    settles this; otherwise the action does (§4.2 rule 9). -/
def CreatesNamed (m : descriptor.Method) (act : request.Check) :=
  match m.address with
  | some a => a.operation = descriptor.Standard.Create
  | none => CreatesTarget act

theorem creates_named (m : descriptor.Method) (act : request.Check) :
    Tests (server.flow.creates_named m act) (CreatesNamed m act) := by
  unfold server.flow.creates_named CreatesNamed
  cases addr : m.address with
  | some a =>
    obtain ⟨b,run,iff⟩ := shaped m .Create
    exact ⟨b,by simpa [core.option.Option.is_some] using run,by simp [iff,Shaped,addr]⟩
  | none => simpa only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false] using creates_target act

/-- The call fails without the row that task `i` reads. -/
def Needed (p : Pending) (i : Std.Usize) (q : Pending) : Prop :=
  ∃ t, p.tasks.val[i.val]? = some t ∧ q = {p with tasks := p.tasks.set i {t with required := true}}

/-- The row is read, if it is not already. -/
def RequestsRow (p : Pending) (n : name.Name) (diag : server.Status) (needed : Prop) (q : Pending) : Prop :=
  ∃ out, Placement p n diag out ∧ Pick needed (Needed out.2 out.1) (· = out.2) q

theorem request_row (p : Pending) (n : name.Name) (diag : server.Status) {required : Bool} {needed : Prop} (means : required = true ↔ needed)
    (room : p.tasks.val.length+1 < UScalarTy.Usize.size) (opened : Opened p) :
    Gives Eq (Pending.request_row p n diag required) (RequestsRow p n diag needed) := by
  unfold Pending.request_row RequestsRow
  refine bind_fact (row_index p n diag room opened) ?_
  rintro ⟨i,q⟩ place
  refine pick_iff means (fun _ => ?_) (fun _ => ret rfl)
  obtain ⟨t,_,at_,_⟩ := place.read
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have here : t = q.tasks.val[i.val] := (Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans at_)).symm
  simp only [alloc.vec.Vec.index_mut_usize_eq,alloc.vec.Vec.deref_eq,Slice.index_mut_usize_of_lt _ _ lt,bind_ok,← here]
  exact (ret rfl).same fun out => by simp [Needed,at_]

/-- What the call acts on has to exist, unless the call creates it. If the call only may create it, the row still decides between
    a refusal and a missing resource. -/
def Membership (p : Pending) (m : descriptor.Method) (n : name.Name) (act : request.Check)
    (diag : server.Status) :=
  Pick (n.segments.val = [] ∨ CreatesNamed m act) (· = p) (RequestsRow p n diag (¬ Upserts p none))

theorem membership (p : Pending) (m : descriptor.Method) (n : name.Name) (act : request.Check)
    (diag : server.Status)
    (room : p.tasks.val.length+1 < UScalarTy.Usize.size) (opened : Opened p) :
    Gives Eq (Pending.request_membership p m n act diag) (Membership p m n act diag) := by
  obtain ⟨b,run,iff⟩ := creates_named m act
  unfold Pending.request_membership Membership
  rw [pick_or]
  refine known (empty n.segments) (pick_iff decide_eq_true_iff (fun _ => ret rfl) (fun _ => ?_))
  refine known run (pick_iff iff (fun _ => ret rfl) (fun _ => ?_))
  obtain ⟨u,upsert,means⟩ := upserts p none
  exact known upsert (request_row p n diag (by simp [← means]) room opened)

theorem Needed.queue {a slots cost p i q} (h : Needed p i q) (all : Queue a slots cost p.tasks) : Queue a slots cost q.tasks := by
  obtain ⟨t,at_,rfl⟩ := h
  refine ⟨by simpa using all.size,fun u mem => ?_⟩
  change u ∈ (p.tasks.set i _).val at mem
  rw [Slice.set_val] at mem
  rcases List.mem_or_eq_of_mem_set mem with old | rfl
  · exact all.all u old
  · obtain ⟨⟨needs,places,named⟩,count,demand⟩ := all.all t (List.mem_of_getElem? at_)
    exact ⟨⟨needs,places,named⟩,count,demand⟩

theorem RequestsRow.keeps {a slots cost p n diag needed state} (h : RequestsRow p n diag needed state)
    (q : Queue a slots cost p.tasks) : Added a slots (cost+1) p state := by
  obtain ⟨⟨i,next⟩,place,h⟩ := h
  obtain ⟨queue,_,same⟩ := q.row place
  have more := place.grows
  dsimp only at queue same h more
  rcases h with ⟨_,h⟩ | ⟨_,rfl⟩
  · refine ⟨h.queue queue,?_,?_⟩ <;> obtain ⟨t,_,rfl⟩ := h
    · exact congrArg (fun r : Pending => {r with tasks := next.tasks.set i {t with required := true}}) same
    · simpa using more
  · exact ⟨queue,same,more⟩

theorem Membership.keeps {a slots cost p m n act diag state} (h : Membership p m n act diag state)
    (q : Queue a slots cost p.tasks) : Added a slots (cost+1) p state := by
  rcases h with ⟨_,rfl⟩ | ⟨_,h⟩
  · exact .refl (q.more (Nat.le_refl _) (Nat.le_succ _))
  · exact h.keeps q

def ConcreteParents (c : request.Check) : Option (Slice name.Name) :=
  match c.target, c.address with
  | .Root, _ => none
  | _, .Concrete n => some (singleton n)
  | _, _ => none

theorem concrete_parents (c : request.Check) :
    server.flow.concrete_parents c = .ok (ConcreteParents c) := by
  have push (n : name.Name) : alloc.vec.Vec.push (alloc.vec.Vec.new _) n = .ok (singleton n) :=
    alloc.vec.Vec.push_eq_ok_iff.mpr rfl
  cases t : c.target <;> cases eq : c.address <;>
    simp [ConcreteParents,server.flow.concrete_parents,t,eq,descriptor.Target.is_root,nameClone,push]

#print axioms item_effect
#print axioms membership
end AuthzProof.Enforcement
