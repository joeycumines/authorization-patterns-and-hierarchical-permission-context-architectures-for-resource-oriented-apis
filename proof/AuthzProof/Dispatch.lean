module
public import AuthzProof.FromDescriptors

/-! §4.3. Dispatch first identifies the actual served RPC. A missing
    method is not a deployment-policy method. Only declarative methods
    consult the request body; policy handlers receive no permission to
    change state merely because their name was registered. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives Grants

abbrev Reply := core.result.Result Step server.Status
abbrev Roster := Slice descriptor.Requirement
abbrev Mappings := Slice alias.Alias

/-- The target that a method addresses and the type it is checked for: those of its standard shape, or else of its first declared
    requirement. No access class outranks another (§3.2). -/
def AddressOf (m : descriptor.Method) : Option (descriptor.Target × Str) :=
  match m.address with
  | some a => some (a.binding.target,a.resource_type)
  | none => match m.requirements.val with
    | [] => none
    | r::_ => some (r.binding.target,r.permission.resource_type)

/-- A requirement that always applies, on the addressed target and of its type. -/
def DirectRequirement (a : descriptor.Target × Str) (r : descriptor.Requirement) :=
  r.condition = none ∧ r.permission.resource_type = a.2 ∧ r.binding.target = a.1

def Fallback (rs : Roster) : Str :=
  match rs.val with
  | [] => pb%""
  | r::_ => r.permission.key

def SelectedKey (a : descriptor.Target × Str) (rs : Roster) (xs : List descriptor.Requirement)
    (k : Str) :=
  (∃ r, Scan.First (DirectRequirement a) xs r ∧ k = r.permission.key) ∨
  ((∀ r ∈ xs, ¬ DirectRequirement a r) ∧ k = Fallback rs)

/-- The primary permission: that of the first direct requirement, or else of the first one declared. -/
def Primary (m : descriptor.Method) : Str → Prop :=
  match AddressOf m with
  | some a => SelectedKey a m.requirements m.requirements.val
  | none => (· = Fallback m.requirements)

theorem empty (v : alloc.vec.Vec α) :
    alloc.vec.Vec.is_empty v = .ok (decide (v.val = [])) := by
  rw [alloc.vec.Vec.is_empty,alloc.vec.Vec.len_val]
  cases v.val <;> rfl

private theorem selected (a : descriptor.Target × Str) (rs : Roster) (xs : List descriptor.Requirement) :
    Gives Eq (descriptor.Method.primary_key_loop ⟨xs⟩ rs a.1 a.2) (SelectedKey a rs xs) := by
  let body := descriptor.Method.primary_key_loop.body rs a.1 a.2
  induction xs with
  | nil =>
    have call : descriptor.Method.primary_key_loop ⟨[]⟩ rs a.1 a.2 = .ok (Fallback rs) := by
      change iterate body 1 ⟨[]⟩ = _
      rw [iterate]
      simp only [body,descriptor.Method.primary_key_loop.body,core.slice.iter.IteratorSliceIter.next_nil,
        bind_ok,empty,Fallback]
      cases eq : rs.val with
      | nil => rfl
      | cons r rest =>
        have first : rs.val[(⟨0,by decide⟩ : Std.Usize).val]? = some r := by rw [eq];rfl
        simp [SchemaRules.index_known first,textClone]
    rw [call]
    exact (ret rfl).same (fun k => by simp [SelectedKey,Scan.First])
  | cons r rest ih =>
    change Gives Eq (iterate body (rest.length + 1 + 1) ⟨r::rest⟩) _
    obtain ⟨hit,test,same⟩ := SchemaRules.target_same r.binding.target a.1
    by_cases direct : DirectRequirement a r
    · have stop : body ⟨r::rest⟩ = .ok (.done r.permission.key) := by
        simp [body,descriptor.Method.primary_key_loop.body,core.option.Option.is_none,
          direct.1,direct.2.1,Lookup.equal,test,same.mpr direct.2.2,textClone]
      rw [SchemaRules.iterate_done stop]
      exact (ret rfl).same (fun k => by simp [SelectedKey,Scan.First.cons,direct])
    have go : body ⟨r::rest⟩ = .ok (.cont ⟨rest⟩) := by
      cases cond : r.condition with
      | some _ => simp [body,descriptor.Method.primary_key_loop.body,cond,core.option.Option.is_none]
      | none =>
        by_cases eq : r.permission.resource_type = a.2
        · have no := Bool.eq_false_iff.mpr (fun ok => direct ⟨cond,eq,same.mp ok⟩)
          simp [body,descriptor.Method.primary_key_loop.body,cond,core.option.Option.is_none,
            Lookup.equal,eq,test,no]
        simp [body,descriptor.Method.primary_key_loop.body,cond,core.option.Option.is_none,Lookup.equal,eq]
    rw [SchemaRules.iterate_step go]
    exact ih.same (fun k => by simp [SelectedKey,Scan.First.cons,direct])

theorem address_of (m : descriptor.Method) : descriptor.Method.addressed m = .ok (AddressOf m) := by
  unfold descriptor.Method.addressed AddressOf
  cases m.address with
  | some a => rfl
  | none =>
    rw [empty,bind_ok]
    cases eq : m.requirements.val with
    | nil => rfl
    | cons r rest =>
      have first : m.requirements.val[(⟨0,by decide⟩ : Std.Usize).val]? = some r := by rw [eq];rfl
      simp only [List.cons_ne_nil,decide_false,Bool.false_eq_true,ite_false,SchemaRules.index_known first,bind_ok]

theorem primary (m : descriptor.Method) :
    Gives Eq (descriptor.Method.primary_key m) (Primary m) := by
  unfold descriptor.Method.primary_key Primary
  rw [address_of,bind_ok]
  cases AddressOf m with
  | some a => exact selected a m.requirements _
  | none =>
    rw [empty,bind_ok,Fallback]
    cases eq : m.requirements.val with
    | nil => exact ret rfl
    | cons r rest =>
      have first : m.requirements.val[(⟨0,by decide⟩ : Std.Usize).val]? = some r := by rw [eq];rfl
      simp only [List.cons_ne_nil,decide_false,Bool.false_eq_true,ite_false,
        SchemaRules.index_known first,bind_ok,textClone]
      exact ret rfl

theorem primary_live {c m k} (live : Resident c) (mem : m ∈ c.methods.val)
    (key : Primary m k) : k.bytes.val.length ≤ Storage.userEnd := by
  have lower := Etag.item_le mem Etag.StorageCost.method
  have upper : Etag.StorageCost.items Etag.StorageCost.method c.methods.val ≤ Storage.userEnd :=
    Nat.le_trans (Nat.le_add_left ..) live
  have req (r : descriptor.Requirement) (hr : r ∈ m.requirements.val) :
      r.permission.key.bytes.val.length ≤ Storage.userEnd := by
    have cost := Etag.item_le hr Etag.StorageCost.req
    rw [Etag.StorageCost.req,Etag.StorageCost.perm,Etag.StorageCost.text] at cost
    rw [Etag.StorageCost.method] at lower
    omega
  have first : (Fallback m.requirements).bytes.val.length ≤ Storage.userEnd := by
    unfold Fallback
    cases eq : m.requirements.val with
    | nil => exact Nat.zero_le _
    | cons r rest => exact req r (by rw [eq];simp)
  unfold Primary at key
  cases eq : AddressOf m <;> rw [eq] at key
  · cases key;exact first
  rcases key with ⟨r,h,rfl⟩ | ⟨_,rfl⟩
  · exact req r h.mem
  exact first

def Initial (a : server.Authority) (domain : Str) (kind : server.ReadKind)
    (errors : policy.ErrorPolicy) : Pending :=
  ⟨a.revision,a.subject,domain,a.alerts,alloc.vec.Vec.new _,alloc.vec.Vec.new _,errors,
    none,alloc.vec.Vec.new _,⟨0,by decide⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,
    ⟨false,false,false,false,none⟩,alloc.vec.Vec.new _,none,⟨0,by decide⟩,none,false,false,false,false,false,pb%"",false,false,kind,none,alloc.vec.Vec.new _,⟨0,by decide⟩,none⟩

theorem start (a : server.Authority) (domain : Str) (kind) (errors) :
    Pending.start a domain kind errors = .ok (Initial a domain kind errors) := by
  simp only [Pending.start,textClone,alloc.string.String.from_str,alloc.string.String.new,Handler.alerts_clone,bind_ok]
  rfl

theorem alias_copy (x : alias.Alias) : alias.Alias.Insts.CoreCloneClone.clone x = .ok x := by
  cases x <;> simp [alias.Alias.Insts.CoreCloneClone.clone,alias.Visibility.Insts.CoreCloneClone.clone,nameClone]

def Boundaries (s : server.Server) : Slice policy.document.Boundary :=
  match s.store.projection with
  | .Direct => ⟨[], by decide⟩
  | _ => s.store.policy.boundaries

theorem boundaries_for (s : server.Server) :
    server.Server.boundaries s = .ok (Boundaries s) := by
  unfold Boundaries server.Server.boundaries
  cases s.store.projection <;> rfl

/-- What a call keeps when the names of its items are to be looked up only once its operation is authorized: the call, and
    what it was authorized with, so that it cannot go on under anything else. -/
def Deferral (phased : Bool) (plan : request.Plan) (s : server.Server) (a : server.Authority) (call : request.Call)
    (aliases : Mappings) : Option server.flow.Deferred :=
  if phased && !decide (plan.items.val = []) then
    some ⟨⟨call.rpc,call.encoding,call.body⟩,aliases,s.descriptor_etag,Boundaries s,a.principal,a.session⟩
  else none

theorem deferred (phased : Bool) (plan : request.Plan) (s : server.Server) (a : server.Authority) (call : request.Call)
    (aliases : Mappings) :
    server.flow.Deferred.of phased plan s a call aliases = .ok (Deferral phased plan s a call aliases) := by
  cases phased with
  | false => rfl
  | true =>
    have limits : alloc.slice.Slice.to_vec policy.document.Boundary.Insts.CoreCloneClone (Boundaries s) = .ok (Boundaries s) := by
      refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun b _ => ?_
      change policy.document.Boundary.Insts.CoreCloneClone.clone b = _
      simp only [policy.document.Boundary.Insts.CoreCloneClone.clone,bind_ok,textClone,CatalogReady.copyPattern]
    have body : alloc.slice.Slice.to_vec core.clone.CloneU8 call.body = .ok call.body :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr fun _ _ => rfl
    have names : alloc.slice.Slice.to_vec alias.Alias.Insts.CoreCloneClone aliases = .ok aliases :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr fun x _ => alias_copy x
    simp [server.flow.Deferred.of,Deferral,request.Call.to_encoded,alloc.string.String.from_str,body,names,limits,
      boundaries_for,textClone,empty]
    cases plan.items.val <;> rfl

def TaskFor (work : server.Obligation) (diagnostic : server.Status) : server.flow.Task :=
  ⟨work,diagnostic,alloc.vec.Vec.new _,.CheckOnly,alloc.vec.Vec.new _⟩

def PolicyWork (a : server.Authority) (domain : Str) (work : server.Obligation) (s : server.Status) : Step :=
  .Pending { Initial a domain .Read .FailClosed with
    tasks := ⟨[TaskFor work s],by change 1 < UScalarTy.Usize.size; decide⟩,
    effects := ⟨[.NoChange],by decide⟩ }

def Named (a : server.Authority) (domain : Str) (work : server.Obligation) (o : Reply) :=
  ∃ refusal, Denial.Issued domain pb%"" pb%"" refusal ∧ o = .Ok (PolicyWork a domain work refusal)

theorem named (a : server.Authority) (domain : Str) (work : server.Obligation)
    (kind : ∃ id, work = .HandlerPolicy id ∨ work = .DeploymentPolicy id) :
    Gives Eq (Pending.policy a domain work) (Named a domain work) := by
  unfold Pending.policy Named
  refine known (start _ _ _ _) (SchemaRules.bind_fact
    (Denial.denied _ _ _ .nil (by decide)) (fun status _ => ?_))
  obtain ⟨id,rfl | rfl⟩ := kind <;> exact ret rfl

def Refused (domain key : Str) (o : Reply) :=
  ∃ s, Denial.Issued domain key pb%"" s ∧ o = .Err s

theorem refused (domain key : Str) (size : key.bytes.val.length ≤ Storage.userEnd) :
    Gives Eq (do
      let s ← server.Status.denied domain key (Str.ofBytes [])
      Result.ok (core.result.Result.Err s : Reply)) (Refused domain key) := by
  unfold Refused
  exact SchemaRules.bind_fact (Denial.denied domain key _ .nil size) (fun _ _ => ret rfl)

def Route (a : server.Authority) (d : Str) (declared : descriptor.Method → Str → Reply → Prop)
    (m : descriptor.Method) : Reply → Prop :=
  match m.disposition with
  | .Unimplemented => (· = .Err ⟨.Single .Unimplemented,d,alloc.vec.Vec.new _⟩)
  | .Undeclared => Named a d (.DeploymentPolicy m.rpc)
  | .HandlerPolicy name => Named a d (.HandlerPolicy name)
  | .Requirements => fun o => ∃ k, Primary m k ∧
      Pick (m.requirements.val = []) (Refused d k) (declared m k) o

def Dispatch (s : server.Server) (a : server.Authority) (call : request.Call)
    (valid : Prop) (declared : descriptor.Method → Str → Reply → Prop) (o : Reply) :=
  Pick valid (fun out => ∃ method, Scan.Lookup (fun m => m.rpc = call.rpc)
    s.store.catalog.methods.val method ∧
    match method with
    | none => Refused (Domain s) pb%"" out
    | some m => Route a (Domain s) declared m out)
    (· = .Err (Handler.unavailable (Domain s))) o

def Enforced (a : server.Authority) (status : Reply → Prop) (out : Reply) :=
  ∃ r, status r ∧ out = match r with
    | .Ok _ => r
    | .Err e => .Err {e with alerts := a.alerts}

theorem enforce {s a call aliases phased status}
    (law : Gives Eq (server.Server.dispatch s a call aliases phased) status) :
    Gives Eq (server.Server.enforce s a call aliases phased) (Enforced a status) := by
  unfold server.Server.enforce Enforced
  refine SchemaRules.bind_fact law (fun r _ => ?_)
  cases r with
  | Ok _ => exact ret rfl
  | Err _ => exact known (Handler.alerts_clone _) (ret rfl)

/-- The interceptor deliberately collapses every decode error. No
    decoder-specific error or partially bound value goes to the caller. -/
inductive Decoded : core.result.Result α wire.DecodeError → Option α → Prop
  | yes {x} : Decoded (.Ok x) (some x)
  | no {e} : Decoded (.Err e) none

def Body (domain k : Str) (bind : Option request.Plan → Prop)
    (prepare : request.Plan → Reply → Prop) (reply : Reply) :=
  ∃ result, bind result ∧ match result with
    | none => Refused domain k reply
    | some plan => prepare plan reply

theorem dispatch (s : server.Server) (live : Resident s.store.catalog) (a : server.Authority)
    (call : request.Call) (aliases : Mappings) (phased : Bool) {valid : Prop}
    (admissible : Tests (alias.Aliases.valid_for_catalog (.Verified aliases) s.store.catalog) valid)
    (bind : descriptor.Method → Option request.Plan → Prop)
    (prepare : descriptor.Method → request.Plan → Reply → Prop)
    (body : valid → ∀ m ∈ s.store.catalog.methods.val, m.rpc = call.rpc →
      m.disposition = .Requirements → m.requirements.val ≠ [] →
      Gives Decoded (request.bind_with_aliases s.store.catalog m call (.Verified aliases)) (bind m))
    (schedule : valid → ∀ m ∈ s.store.catalog.methods.val, m.rpc = call.rpc →
      m.disposition = .Requirements → m.requirements.val ≠ [] → ∀ plan, bind m (some plan) →
      Gives Eq (Pending.prepare s a m plan (Deferral phased plan s a call aliases)) (prepare m plan)) :
    Gives Eq (server.Server.dispatch s a call aliases phased)
      (Dispatch s a call valid (fun m k => Body (Domain s) k (bind m) (prepare m))) := by
  unfold server.Server.dispatch Dispatch
  obtain ⟨_,check,allowed⟩ := admissible
  refine known (server_domain s) (known rfl (known check (pick_iff allowed ?_ (fun _ => ret rfl))))
  intro ok
  obtain ⟨found,run,spec⟩ := Lookup.rpc s.store.catalog call.rpc
  have only (w) : Scan.Lookup (fun m => m.rpc = call.rpc) s.store.catalog.methods.val w ↔ w = found :=
    ⟨fun h => h.unique spec,fun h => h.symm ▸ spec⟩
  conv => arg 3;ext;simp only [only,exists_eq_left]
  refine known rfl (known run ?_)
  cases found with
  | none => exact refused _ pb%"" (by decide)
  | some m =>
    rw [Scan.Lookup] at spec
    unfold Route
    dsimp only
    cases disposition : m.disposition with
    | Unimplemented => exact ret rfl
    | Undeclared => exact known rfl (known (textClone _) (named _ _ _ ⟨_,.inr rfl⟩))
    | HandlerPolicy id => exact known rfl (known (textClone _) (named _ _ _ ⟨id,.inl rfl⟩))
    | Requirements =>
      refine SchemaRules.bind_fact (primary m) (fun key hk => ?_)
      have denied := refused (Domain s) key (primary_live live spec.mem hk)
      refine known (empty _) (pick_iff decide_eq_true_iff (fun _ => denied) (fun ne => ?_))
      unfold Body
      obtain ⟨r,v,call,view,unique⟩ := body ok m spec.mem spec.1 disposition ne
      refine known call ?_
      conv => arg 3;ext;simp only [unique,exists_eq_left]
      cases view with
      | yes => exact known (deferred ..) <| schedule ok m spec.mem spec.1 disposition ne _ ((unique _).mpr rfl)
      | no => exact denied

#print axioms primary
#print axioms named
#print axioms dispatch
end AuthzProof.Enforcement
