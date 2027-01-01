module
public import AuthzProof.AdvancePreflight
public import AuthzProof.ItemSchedule
public import AuthzProof.PolicyGeometry
public import AuthzProof.ScreenBatch
public import AuthzProof.ScreenBatchPrivacy

/-! §4.3. A missing resource is reported before anything that is wrong with the
    request. So a batch that is wrong still reads the rows of what it names, also
    where no check waits for them. In a partial batch each item answers for
    itself, and only the operation's own resource counts for the whole call. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

/-- The request is malformed, or one of its items is. -/
def Wrong (p : Pending) : Prop :=
  p.invalid = true ∨ ∃ o ∈ p.statuses.val, ∃ s, o = some s ∧ Handler.reason s.failure = .InvalidArgument

theorem is_wrong (p : Pending) : Tests (Pending.is_wrong p) (Wrong p) := by
  unfold Pending.is_wrong Wrong
  cases p.invalid with
  | true => exact ⟨true,rfl,by simp⟩
  | false =>
    have scan : Tests (Pending.is_wrong_loop ⟨p.statuses.val⟩)
        (∃ o ∈ p.statuses.val, ∃ s, o = some s ∧ Handler.reason s.failure = .InvalidArgument) := by
      refine Scan.any Pending.is_wrong_loop.body
        (fun o : Option server.Status => ∃ s, o = some s ∧ Handler.reason s.failure = .InvalidArgument) rfl (fun o rest => ?_) p.statuses.val
      cases o with
      | none => simp [Pending.is_wrong_loop.body,core.slice.iter.IteratorSliceIter.next_cons]
      | some s =>
        cases code : Handler.reason s.failure <;>
          simp [Pending.is_wrong_loop.body,core.slice.iter.IteratorSliceIter.next_cons,server.Status.code,
            Handler.status_reason,code,server.Code.Insts.CoreCmpPartialEqCode.eq,server.Code.read_discriminant]
    obtain ⟨b,run,means⟩ := scan
    exact ⟨b,run,by simpa using means⟩

/-- The name is one of the API's resources. Another parent is only a prefix, and has no row. -/
def Represented (cat : descriptor.Catalog) (n : name.Name) : Prop :=
  ∃ r ∈ cat.resources.val, ∃ pat ∈ r.patterns.val, Hierarchy.Binds pat n

def RequestsResource (p : Pending) (cat : descriptor.Catalog) (n : name.Name) (diag : server.Status) : Pending → Prop :=
  Pick (Represented cat n) (RequestsRow p n diag True) (· = p)

theorem request_resource (p : Pending) (cat : descriptor.Catalog) (n : name.Name) (diag : server.Status)
    (room : p.tasks.val.length+1 < UScalarTy.Usize.size) (opened : Opened p) :
    Gives Eq (Pending.request_resource p cat n diag) (RequestsResource p cat n diag) := by
  have walk (rs : List descriptor.Resource) : Gives Eq (loop (Pending.request_resource_loop.body p n diag) ⟨rs⟩)
      (Pick (∃ r ∈ rs, ∃ pat ∈ r.patterns.val, Hierarchy.Binds pat n) (RequestsRow p n diag True) (· = p)) := by
    change Gives Eq (iterate _ (rs.length+1) _) _
    induction rs with
    | nil => rw [iterate_done (y := p) rfl, pick_false (by simp)]; exact ret rfl
    | cons r rs ih =>
      obtain ⟨b,run,means⟩ := in_domain r.patterns n
      have turn : Pending.request_resource_loop.body p n diag ⟨r::rs⟩ = (if b then do
          let q ← Pending.request_row p n diag true
          Result.ok (.done q) else Result.ok (.cont ⟨rs⟩)) := by
        simp only [Pending.request_resource_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,
          descriptor.Resource.impl.patterns,alloc.vec.Vec.deref_eq,run]
      cases b with
      | true =>
        obtain ⟨q,_,call,rfl,only⟩ := request_row p n diag (required := true) (needed := True) (by simp) room opened
        rw [List.length_cons,iterate_done (y := q) (by rw [turn,ite_eq_left rfl,call]; rfl),
          pick_true ⟨r,List.mem_cons_self,means.mp rfl⟩]
        exact ⟨q,q,rfl,rfl,only⟩
      | false =>
        rw [List.length_cons,iterate_step (by rw [turn]; rfl)]
        refine ih.same fun q => ?_
        have no : ¬ ∃ pat ∈ r.patterns.val, Hierarchy.Binds pat n := fun h => Bool.noConfusion (means.mpr h)
        simp only [List.mem_cons,exists_eq_or_imp,no,false_or]
  exact walk cat.resources.val

/-- The resource that the operation itself acts on. -/
def RequestsOperation (p : Pending) (m : descriptor.Method) (plan : request.Plan) : Pending → Prop :=
  Pick (plan.operation.val = []) (· = p) <| Pick (p.kind = .List) (· = p) <| Pick (Shaped m .BatchCreate) (· = p) fun q =>
    ∃ act, Action plan.operation act ∧
      match act.address with
      | .Concrete n => ∃ diag, PrimaryDenial p.domain m plan.operation.val diag ∧ Membership p m n act diag q
      | _ => q = p

theorem request_operation (p : Pending) (m : descriptor.Method) (plan : request.Plan)
    (inputs : ∀ c ∈ plan.operation.val, CheckInput c)
    (room : p.tasks.val.length+1 < UScalarTy.Usize.size) (opened : Opened p) :
    Gives Eq (Pending.request_operation p m plan) (RequestsOperation p m plan) := by
  have list (k : server.ReadKind) : Tests (server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq k .List) (k = .List) := by
    cases k <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩
  obtain ⟨_,listing,isList⟩ := list p.kind
  obtain ⟨_,creating,creates⟩ := shaped m .BatchCreate
  unfold Pending.request_operation RequestsOperation
  refine known (empty _) (pick_iff decide_eq_true_iff (fun _ => ret rfl) (fun ne => ?_))
  refine known listing (pick_iff isList (fun _ => ret rfl) (fun _ => ?_))
  refine known creating (pick_iff creates (fun _ => ret rfl) (fun _ => ?_))
  obtain ⟨i,act,call,get,only⟩ := action ne
  simp only [alloc.vec.Vec.deref_eq,alloc.vec.Vec.index_usize_eq,call,get,bind_ok,only,exists_eq_left]
  cases act.address
  case Concrete n =>
    exact bind_fact (primary_denial p.domain m ne inputs) (fun diag _ => membership p m n act diag room opened)
  all_goals exact ret rfl

/-- The item's own target is made by the call, so nothing has to be there. -/
def ItemCreates (m : descriptor.Method) (it : request.Item) : Prop :=
  (¬ ∃ op, ItemOperation m op) ∧ ∃ c, Action it.checks c ∧ CreatesTarget c

theorem item_creates (m : descriptor.Method) (it : request.Item) :
    Tests (server.flow.item_creates m it) (ItemCreates m it) := by
  unfold server.flow.item_creates ItemCreates
  obtain ⟨o,shape,meaning⟩ := item_operation m
  simp only [shape,bind_ok,← meaning]
  cases o with
  | some _ => exact ⟨false,rfl,by simp⟩
  | none =>
    simp only [core.option.Option.is_none,Option.isNone_none,ite_true,empty,bind_ok,reduceCtorEq,exists_false,not_false_eq_true,true_and]
    by_cases ne : it.checks.val = []
    · refine ⟨false,by simp [ne],by simp; intro c h; have := h.mem; rw [ne] at this; cases this⟩
    obtain ⟨i,c,call,get,only⟩ := action ne
    obtain ⟨b,run,means⟩ := creates_target c
    exact ⟨b,by simp [ne,alloc.vec.Vec.deref_eq,alloc.vec.Vec.index_usize_eq,call,get,run],by simp [only,means]⟩

/-- An item's row is read, unless the item says that it need not be there. -/
def TargetRow (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (diag : server.Status)
    (i : Std.Usize) (it : request.Item) (p : Pending) : Option name.Name → Pending → Prop
  | none => (· = p)
  | some n => Pick (ItemCreates m it ∨ ItemUpserts plan i ∨ it.allow_missing = true) (· = p) (RequestsResource p cat n diag)

def ItemRow (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (diag : server.Status)
    (i : Std.Usize) (it : request.Item) (p q : Pending) : Prop :=
  ∃ target, ItemTarget it target ∧ TargetRow cat m plan diag i it p target q

/-- The caller may learn so far that an item names nothing. -/
abbrev RowState := Pending × Bool

def ItemRowTurn (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan)
    (region : Option domain.Pattern) (diag : server.Status) (i : Std.Usize) (it : request.Item) (x : RowState)
    (out : Sum RowState RowState) : Prop :=
  ∃ told : Bool, (told = true ↔ x.2 = true ∧ ReportsUnbindable region it a.rules.val (Boundaries s)) ∧
  ∃ q, ItemRow s.store.catalog m plan diag i it x.1 q ∧ out = .inl (q,told)

def RequestsParent (p : Pending) (cat : descriptor.Catalog) (plan : request.Plan) (diag : server.Status) (q : Pending) : Prop :=
  match plan.parent with
  | none => q = p
  | some c =>
    match c.hidden, c.address with
    | none, .Concrete n => RequestsResource p cat n diag q
    | _, _ => q = p

theorem request_parent (p : Pending) (s : server.Server) (plan : request.Plan) (diag : server.Status)
    (room : p.tasks.val.length+1 < UScalarTy.Usize.size) (opened : Opened p) :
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
        | exact request_resource p s.store.catalog _ diag room opened
        | exact ret rfl

/-- The rows of the items, and the parent's if the caller may learn of each item that it names nothing. -/
def RequestsItems (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan)
    (region : Option domain.Pattern) (diag : server.Status) (p q : Pending) : Prop :=
  ∃ x : RowState, Pass (ItemRowTurn s a m plan region diag) (fun x y => y = x) 0 plan.items.val (p,true) x ∧
    Pick (x.2 = true) (RequestsParent x.1 s.store.catalog plan diag) (· = x.1) q

/-- What a batch still reads before its destinations. -/
def RequestsResources (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan)
    (region : Option domain.Pattern) (diag : server.Status) (p : Pending) : Pending → Prop :=
  Pick (Missed p) (· = p) <| Pick (p.partial = true) (RequestsOperation p m plan) <|
    Pick (Wrong p) (fun q => ∃ r, RequestsOperation p m plan r ∧ RequestsItems s a m plan region diag r q) (· = p)

/-! ### What the rows leave alone -/

theorem RequestsResource.keeps {a slots cost p cat n diag q} (h : RequestsResource p cat n diag q)
    (queue : Queue a slots cost p.tasks) : Added a slots (cost+1) p q := by
  rcases h with ⟨_,h⟩ | ⟨_,rfl⟩
  · exact h.keeps queue
  · exact .refl (queue.more (Nat.le_refl _) (Nat.le_succ _))

theorem RequestsOperation.keeps {a slots cost p m plan q} (h : RequestsOperation p m plan q)
    (queue : Queue a slots cost p.tasks) : Added a slots (cost+1) p q := by
  have still : Added a slots (cost+1) p p := .refl (queue.more (Nat.le_refl _) (Nat.le_succ _))
  rcases h with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,act,_,h⟩⟩⟩
  · exact still
  · exact still
  · exact still
  cases at_ : act.address <;> rw [at_] at h <;> dsimp only at h
  case Concrete => obtain ⟨_,_,h⟩ := h; exact h.keeps queue
  all_goals subst h; exact still

theorem ItemRow.keeps {a slots cost p cat m plan diag i it q} (h : ItemRow cat m plan diag i it p q)
    (queue : Queue a slots cost p.tasks) : Added a slots (cost+1) p q := by
  have still : Added a slots (cost+1) p p := .refl (queue.more (Nat.le_refl _) (Nat.le_succ _))
  obtain ⟨target,_,h⟩ := h
  cases target
  · cases h; exact still
  rcases h with ⟨_,rfl⟩ | ⟨_,h⟩
  · exact still
  · exact h.keeps queue

theorem RequestsParent.keeps {a slots cost p cat plan diag q} (h : RequestsParent p cat plan diag q)
    (queue : Queue a slots cost p.tasks) : Added a slots (cost+1) p q := by
  have still : Added a slots (cost+1) p p := .refl (queue.more (Nat.le_refl _) (Nat.le_succ _))
  unfold RequestsParent at h
  repeat' split at h
  all_goals first | exact h.keeps queue | (subst h; exact still)

theorem RequestsRow.only_tasks {p n diag needed q} (h : RequestsRow p n diag needed q) : q = {p with tasks := q.tasks} := by
  obtain ⟨⟨i,r⟩,place,last⟩ := h
  have placed : r = {p with tasks := r.tasks} := by
    rcases place.2 with ⟨_,same⟩ | ⟨_,ts,_,same⟩ <;> dsimp only at same <;> subst same <;> rfl
  rcases last with ⟨_,_,_,same⟩ | ⟨_,rfl⟩
  · dsimp only at same; rw [same,placed]
  · exact placed

theorem RequestsOperation.only_tasks {p m plan q} (h : RequestsOperation p m plan q) : q = {p with tasks := q.tasks} := by
  rcases h with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,act,_,h⟩⟩⟩
  · rfl
  · rfl
  · rfl
  cases at_ : act.address <;> rw [at_] at h <;> dsimp only at h
  case Concrete => obtain ⟨_,_,⟨_,rfl⟩ | ⟨_,h⟩⟩ := h <;> first | rfl | exact h.only_tasks
  all_goals subst h; rfl

theorem RequestsParent.only_tasks {p cat plan diag q} (h : RequestsParent p cat plan diag q) : q = {p with tasks := q.tasks} := by
  unfold RequestsParent at h
  repeat' split at h
  all_goals first
    | (subst h; rfl)
    | exact h.elim (fun h => h.2.only_tasks) (fun h => by rw [h.2])

theorem RequestsRow.checks_only {p n diag needed q} (h : RequestsRow p n diag needed q) (old : ChecksOnly p.tasks) : ChecksOnly q.tasks := by
  obtain ⟨⟨i,r⟩,place,last⟩ := h
  have placed : ChecksOnly r.tasks := by
    rcases place.2 with ⟨_,same⟩ | ⟨_,ts,eq,same⟩ <;> dsimp only at same <;> subst same
    · exact old
    · intro t mem
      change t ∈ ts.val at mem
      rw [eq] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact old t mem
      · cases List.mem_singleton.mp mem; exact nofun
  rcases last with ⟨_,t,at_,same⟩ | ⟨_,rfl⟩
  · dsimp only at same at_
    subst same
    intro u mem
    change u ∈ (r.tasks.set i _).val at mem
    rw [Slice.set_val] at mem
    exact (List.mem_or_eq_of_mem_set mem).elim (placed u) (fun e => e ▸ placed t (List.mem_of_getElem? at_))
  · exact placed

theorem RequestsOperation.checks_only {p m plan q} (h : RequestsOperation p m plan q) (old : ChecksOnly p.tasks) : ChecksOnly q.tasks := by
  rcases h with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,act,_,h⟩⟩⟩
  · exact old
  · exact old
  · exact old
  cases at_ : act.address <;> rw [at_] at h <;> dsimp only at h
  case Concrete =>
    obtain ⟨_,_,⟨_,rfl⟩ | ⟨_,h⟩⟩ := h
    · exact old
    · exact h.checks_only old
  all_goals subst h; exact old

theorem RequestsParent.checks_only {p cat plan diag q} (h : RequestsParent p cat plan diag q) (old : ChecksOnly p.tasks) : ChecksOnly q.tasks := by
  unfold RequestsParent at h
  repeat' split at h
  all_goals first
    | (subst h; exact old)
    | exact h.elim (fun h => h.2.checks_only old) (fun h => h.2 ▸ old)

/-- The generated pass continues from a pending call in four places. Here they are one. -/
private abbrev rowCall (p : Pending) (s : server.Server) (m : descriptor.Method) (plan : request.Plan) (diag : server.Status)
    (i : Std.Usize) (it : request.Item) (target : Option name.Name) : Result Pending :=
  match target with
  | none => .ok p
  | some n => do
    let b ← server.flow.item_creates m it
    if b then Result.ok p else
      let b1 ← server.flow.item_upserts plan i
      if b1 then Result.ok p else if it.allow_missing then Result.ok p
        else Pending.request_resource p s.store.catalog n diag

private theorem row_call (p : Pending) (s : server.Server) (m : descriptor.Method) (plan : request.Plan) (diag : server.Status)
    (i : Std.Usize) (it : request.Item) (target : Option name.Name) (room : p.tasks.val.length+1 < UScalarTy.Usize.size) (opened : Opened p) :
    Gives Eq (rowCall p s m plan diag i it target) (TargetRow s.store.catalog m plan diag i it p target) := by
  cases target with
  | none => exact ret rfl
  | some n =>
    obtain ⟨_,creating,creates⟩ := item_creates m it
    obtain ⟨_,upserting,upsert⟩ := item_upserts plan i
    unfold TargetRow
    dsimp only
    rw [pick_or]
    refine known creating (pick_iff creates (fun _ => ret rfl) (fun _ => ?_))
    rw [pick_or]
    refine known upserting (pick_iff upsert (fun _ => ret rfl) (fun _ => ?_))
    exact pick (fun _ => ret rfl) (fun _ => request_resource p s.store.catalog n diag room opened)

private theorem row_joined {γ : Type} (p : Pending) (s : server.Server) (m : descriptor.Method) (plan : request.Plan) (diag : server.Status)
    (i : Std.Usize) (it : request.Item) (target : Option name.Name) (rest : Pending → Result γ) :
    (match target with
      | none => rest p
      | some n => do
        let b ← server.flow.item_creates m it
        if b then rest p else
          let b1 ← server.flow.item_upserts plan i
          if b1 then rest p else if it.allow_missing then rest p
            else do
              let q ← Pending.request_resource p s.store.catalog n diag
              rest q) = rowCall p s m plan diag i it target >>= rest := by
  cases target with
  | none => rfl
  | some n =>
    obtain ⟨b,creating,_⟩ := item_creates m it
    obtain ⟨u,upserting,_⟩ := item_upserts plan i
    simp only [rowCall,creating,upserting,bind_ok]
    cases b <;> cases u <;> cases it.allow_missing <;> rfl

abbrev RowCursor := Pending × server.Authority × Bool × Std.Usize

def rowCursor (a : server.Authority) (x : RowState) (i : Std.Usize) : RowCursor := (x.1,a,x.2,i)

def rowPack (plan : request.Plan) (x : RowState) :=
  (x.1,plan.operation,plan.items,plan.chosen_id,plan.writes,plan.batch_mask,plan.blank,plan.target,plan.hidden,plan.parent,
    plan.partial,plan.allow_missing,plan.validate_only,plan.invalid,x.2)

abbrev rowBody (s : server.Server) (m : descriptor.Method) (plan : request.Plan) (region : Option domain.Pattern)
    (diag : server.Status) (x : RowCursor) :=
  Pending.request_items_loop.body s.descriptor_etag s.domain s.store s.handlers s.errors m plan region diag s.store.catalog
    x.1 x.2.1 x.2.2.1 x.2.2.2

theorem request_items (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan)
    (region : Option domain.Pattern) (diag : server.Status) {p cost} (start : Slotted a plan.items.val.length cost p)
    (room : cost + plan.items.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (Pending.request_items p s a m plan region diag) (RequestsItems s a m plan region diag p) ∧
      ∀ q, RequestsItems s a m plan region diag p q → Slotted a plan.items.val.length (cost + plan.items.val.length + 1) q := by
  let n := plan.items.val.length
  let inv := fun i (_ : List request.Item) (x : RowState) => Slotted a n (cost+i) x.1
  have law : PassLaw plan.items (rowCursor a) (rowPack plan) (rowBody s m plan region diag) (ItemRowTurn s a m plan region diag)
      (fun x y => y = x) inv (fun x => Slotted a n (cost+n) x.1) := by
    constructor
    · intro x i last prior
      have stop : ¬ i < alloc.vec.Vec.len plan.items :=
        mt ShapeBound.below.mp (Nat.not_lt.mpr (Nat.le_of_eq last.symm))
      constructor
      · simp only [rowBody,rowCursor,Pending.request_items_loop.body,stop,ite_false]
        exact ret rfl
      rintro _ rfl
      unfold inv at prior;rw [last] at prior;exact prior
    intro x i j it xs atX inc prior
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atX
    have test : i < alloc.vec.Vec.len plan.items := ShapeBound.below.mpr lt
    have space : x.1.tasks.val.length + 1 < UScalarTy.Usize.size := by
      have := prior.queue.size; change cost + n + 1 < _ at room; change i.val < n at lt; omega
    refine ⟨?_,?_,?_⟩
    · obtain ⟨told,tell,means⟩ := may_report_unbindable region it a.rules (Boundaries s)
      dsimp only [rowBody,rowCursor]
      unfold Pending.request_items_loop.body
      open_join itemCount
      rw [ite_eq_left (show i < itemCount from test)]
      refine known (ShapeBound.index_eq _ _ lt) ?_
      rw [eq]
      open_join turn
      have onward (flag : Bool) : Gives (PassView (rowCursor a) (rowPack plan) j) (turn (a,flag))
          (fun out => ∃ q, ItemRow s.store.catalog m plan diag i it x.1 q ∧ out = .inl (q,flag)) := by
        dsimp only [turn]
        refine .same (Q := fun out => ∃ target, ItemTarget it target ∧ ∃ q, TargetRow s.store.catalog m plan diag i it x.1 target q ∧ out = .inl (q,flag)) ?_
          (fun _ => ⟨fun ⟨q,⟨t,at_,h⟩,e⟩ => ⟨t,at_,q,h,e⟩,fun ⟨t,at_,q,h,e⟩ => ⟨q,⟨t,at_,h⟩,e⟩⟩)
        refine bind_fact (item_target it) (fun target _ => ?_)
        refine via (row_joined x.1 s m plan diag i it target (fun q => do
          let k ← i + (⟨1,by decide⟩ : Std.Usize)
          Result.ok (ControlFlow.cont (q,a,flag,k)))) ?_
        refine bind_fact (row_call x.1 s m plan diag i it target space prior.opened) (fun q _ => ?_)
        exact known (advance_known i j inc) (ret (PassView.more (cursor := rowCursor a) (t := (q,flag))))
      suffices flagged : Gives (PassView (rowCursor a) (rowPack plan) j) (turn (a,x.2 && told))
          (ItemRowTurn s a m plan region diag i it x) by
        cases seen : x.2 with
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          refine known rfl ?_
          simpa only [seen,Bool.false_and] using flagged
        | true =>
          simp only [ite_true]
          exact known (boundaries_for s) (known tell (known rfl (by simpa only [seen,Bool.true_and] using flagged)))
      refine (onward _).same ?_
      · intro out
        unfold ItemRowTurn
        constructor
        · rintro ⟨b,is,q,row,rfl⟩
          exact ⟨q,row,by rw [show b = (x.2 && told) from Bool.eq_iff_iff.mpr (by rw [is,Bool.and_eq_true,means])]⟩
        · rintro ⟨q,row,rfl⟩
          exact ⟨_,by rw [Bool.and_eq_true,means],q,row,rfl⟩
    · rintro t ⟨_,_,q,row,same⟩
      cases same
      unfold inv
      rw [inc,← Nat.add_assoc]
      exact prior.held (row.keeps prior.queue).held
    · rintro r ⟨_,_,_,_,bad⟩; cases bad
  obtain ⟨⟨_,x,run,rfl,only⟩,safe⟩ := law.exact (p,true) start plan.items.bound
  have after := safe x ((only _).mpr rfl)
  have space : x.1.tasks.val.length + 1 < UScalarTy.Usize.size := by have := after.queue.size; omega
  constructor
  · unfold Pending.request_items RequestsItems
    refine known rfl (known run ?_)
    have last : Gives Eq (if x.2 then Pending.request_parent x.1 s plan diag else Result.ok x.1)
        (Pick (x.2 = true) (RequestsParent x.1 s.store.catalog plan diag) (· = x.1)) :=
      pick (fun _ => request_parent x.1 s plan diag space after.opened) (fun _ => ret rfl)
    exact last.same (fun q => by simp only [only,exists_eq_left])
  · rintro q ⟨y,pass,last⟩
    cases (only _).mp pass
    rcases last with ⟨_,h⟩ | ⟨_,rfl⟩
    · exact after.held (h.keeps after.queue).held
    · exact after.more (Nat.le_succ _)

theorem request_resources (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan)
    (region : Option domain.Pattern) (diag : server.Status) {p cost} (start : Slotted a plan.items.val.length cost p)
    (inputs : ∀ c ∈ plan.operation.val, CheckInput c)
    (room : cost + plan.items.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (Pending.request_resources p s a m plan region diag) (RequestsResources s a m plan region diag p) ∧
      ∀ q, RequestsResources s a m plan region diag p q → Slotted a plan.items.val.length (cost + plan.items.val.length + 2) q := by
  have space : p.tasks.val.length + 1 < UScalarTy.Usize.size := by have := start.queue.size; omega
  have operation := request_operation p m plan inputs space start.opened
  have next {r} (h : RequestsOperation p m plan r) : Slotted a plan.items.val.length (cost+1) r := start.held (h.keeps start.queue).held
  constructor
  · unfold Pending.request_resources RequestsResources
    obtain ⟨_,missing,missed⟩ := lacks_resource p
    obtain ⟨_,wronging,wrong⟩ := is_wrong p
    refine known missing (pick_iff missed (fun _ => ret rfl) (fun _ => pick (fun _ => operation) (fun _ => ?_)))
    refine known wronging (pick_iff wrong (fun _ => ?_) (fun _ => ret rfl))
    exact bind_fact operation (fun r h => (request_items s a m plan region diag (next h) (by omega)).1)
  · intro q h
    rcases h with ⟨_,rfl⟩ | ⟨_,⟨_,h⟩ | ⟨_,⟨_,r,first,h⟩ | ⟨_,rfl⟩⟩⟩
    · exact start.more (by omega)
    · exact (next h).more (by omega)
    · exact ((request_items s a m plan region diag (next first) (by omega)).2 q h).more (by omega)
    · exact start.more (by omega)

#print axioms request_resources
end AuthzProof.Enforcement
