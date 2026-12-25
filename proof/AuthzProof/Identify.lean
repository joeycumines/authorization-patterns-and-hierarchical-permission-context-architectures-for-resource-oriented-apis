module
public import AuthzProof.ImportResources
public import AuthzProof.StandardAddress
public import AuthzProof.StandardOutput

/-! §§4.2, 4.5. Which resource an RPC is a standard method of. Its name and response have to fit the resource, and its request has to
    say what it addresses. The first such resource is the match. Two resources of a package can share a type name, and
    `google.longrunning.Operation` names no resource at all, so another one may fit as well. An RPC that may write a resource with a
    guard but is not matched to it is refused, because nothing would check that guard. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

/-- Its name and response make the RPC a standard method of the resource. -/
def Fits (package : Str) (rpc : Rpc) (output : Message) (r : Resource) (op : descriptor.Standard) : Prop :=
  First r rpc.name.bytes.val op ∧ StandardOutput op package rpc r.message output

theorem Fits.one {package rpc output r a b} (h : Fits package rpc output r a) (k : Fits package rpc output r b) : a = b := first_unique h.1 k.1

/-- A resource's place in the list and what the RPC addresses in it, or why there is none. -/
abbrev Match := Ans (Std.Usize × descriptor.Address)

/-- The resource fits and is not the match, so the RPC must not be able to write a guarded field of it. -/
def PassedOver (s : Schema) (r : Resource) (op : descriptor.Standard) (kept : Match) : Ans Match → Prop :=
  Pick (WritesFields op)
    (Then (HasGuard s r) fun b => Pick (b = true) (Refuse (match kept with | .Ok _ => .InvalidMethodShape | .Err e => e)) (Ok kept))
    (Ok kept)

def Consider (s : Schema) (input : Message) (r : Resource) (i : Std.Usize) (op : descriptor.Standard) : Match → Ans Match → Prop
  | .Ok found, o => PassedOver s r op (.Ok found) o
  | .Err _, o => ∃ a, AddressRule s input r op a ∧ match a with
    | .Ok address => Ok (.Ok (i,address)) o
    | .Err e => PassedOver s r op (.Err e) o

def MatchFrom (s : Schema) (package : Str) (rpc : Rpc) (input output : Message) : List Resource → Nat → Match → Ans Match → Prop
  | [], _, found, o => Ok found o
  | r :: rs, k, found, o =>
    (∃ (i : Std.Usize) (op : descriptor.Standard), i.val = k ∧ Fits package rpc output r op ∧
      Then (Consider s input r i op found) (MatchFrom s package rpc input output rs (k+1)) o) ∨
    ((∀ op, ¬ Fits package rpc output r op) ∧ MatchFrom s package rpc input output rs (k+1) found o)

/-- The outer refusal is final. The inner answer is the match, or why the RPC is not a standard method. -/
def Identified (s : Schema) (svc : Service) (rpc : Rpc) (input output : Message) (rs : Vec Resource) : Ans Match → Prop :=
  Within s svc.file fun f => MatchFrom s f.package rpc input output rs.val 0 (.Err .InvalidMethodShape)

/-! ## The generated scan computes it -/

private theorem passed_over_gives {s : Schema} {r} (valid : ShapeInput s r) (fields : SchemaTotalBound.schemaFields s ≤ 16777216)
    (op : descriptor.Standard) (kept : Match) {e} (reason : e = match kept with | .Ok _ => .InvalidMethodShape | .Err e => e) :
    Gives Eq (do
      let b ← descriptor.Standard.writes_fields op
      if b
      then
        let r ← descriptor.field_guards.guarded s r
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => if val then .ok (core.result.Result.Err e) else .ok (core.result.Result.Ok kept)
        | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (core.result.Result (Std.Usize × descriptor.Address)
            descriptor.RegistrationError) (core.convert.FromSame descriptor.RegistrationError) residual
      else .ok (core.result.Result.Ok kept)) (PassedOver s r op kept) := by
  subst e
  refine pick_test (writes_fields op) (fun _ => ?_) (fun _ => ret rfl)
  exact tries (guarded_gives valid fields) (fun _ _ => pick (fun _ => ret rfl) fun _ => ret rfl) (by passes)

theorem consider_gives {s : Schema} {input r} (valid : ShapeInput s r) (fields : SchemaTotalBound.schemaFields s ≤ 16777216)
    (address : ∀ op, Gives Eq (descriptor.register.Schema.shape_address s input r op) (AddressRule s input r op))
    (i : Std.Usize) (op : descriptor.Standard) (found : Match) :
    Gives Eq (descriptor.register.Schema.consider s found input r i op) (Consider s input r i op found) := by
  unfold descriptor.register.Schema.consider
  cases found with
  | Ok => exact passed_over_gives valid fields op _ rfl
  | Err e =>
    refine bind_fact (address op) fun a _ => ?_
    cases a with
    | Ok => exact ret rfl
    | Err e => exact passed_over_gives valid fields op (.Err e) rfl

set_option maxHeartbeats 1000000 in
theorem identify_gives {s : Schema} (linked : Ready s) (names : FieldsKnown s) (fields : SchemaTotalBound.schemaFields s ≤ 16777216)
    {svc : Service} {f} (here : s.files.val[svc.file.val]? = some f) {rpc : Rpc}
    (room : f.package.bytes.val.length + rpc.name.bytes.val.length + 9 < UScalarTy.Usize.size)
    {input} (hi : input ∈ s.messages.val) (output : Message) {rs : Vec Resource} (sizes : ∀ r ∈ rs.val, SizedResource r ∧ ShapeInput s r) :
    Gives Eq (descriptor.register.Schema.identify s svc rpc input output rs) (Identified s svc rpc input output rs) := by
  classical
  refine within_gives here (known (index_known here) ?_)
  let body := fun x : Match × Std.Usize => descriptor.register.Schema.identify_loop.body s.extension_package s.tags s.core_client s.files s.messages
    s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators rpc input output rs f.package x.1 x.2
  suffices scan : ∀ (xs : List Resource) (i : Std.Usize) (n : Nat) (found : Match),
      i.val + xs.length = rs.val.length → rs.val.drop i.val = xs → xs.length < n →
      Gives Eq (iterate body n (found,i)) (MatchFrom s f.package rpc input output xs i.val found) from
    scan rs.val ⟨0,by decide⟩ _ _ (Nat.zero_add _) rfl rs.bound
  intro xs
  induction xs with
  | nil =>
    intro i n found len _ budget
    cases n with
    | zero => omega
    | succ n =>
      have stop : ¬ i < Slice.len rs := mt ShapeBound.below.mp (by simp at len; omega)
      exact ⟨_,_,iterate_done (by simp only [body,descriptor.register.Schema.identify_loop.body]; rw [ite_eq_right stop]),rfl,fun _ => Iff.rfl⟩
  | cons r xs ih =>
    intro i n found len state budget
    rw [List.length_cons] at len budget
    have lt : i.val < rs.val.length := by omega
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at state
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt rs.bound⟩
    have at_ : rs.val[i.val]? = some r := by rw [List.getElem?_eq_getElem lt,state.1]
    obtain ⟨size,valid⟩ := sizes r (List.mem_of_getElem? at_)
    have more : i < Slice.len rs := ShapeBound.below.mpr lt
    cases n with
    | zero => omega
    | succ n =>
      have next (found : Match) := ih j n found (by dsimp [j]; omega) state.2 (by omega)
      obtain ⟨o,named,performs⟩ := named_operation_exact rpc.name (sized_name size)
      -- A resource the RPC does not fit changes nothing.
      have pass (unfit : ∀ op, ¬ Fits f.package rpc output r op) (turn : body (found,i) = .ok (.cont (found,j))) :
          Gives Eq (iterate body (n+1) (found,i)) (MatchFrom s f.package rpc input output (r::xs) i.val found) := by
        rw [iterate_step turn]
        exact (next found).same fun o => ⟨fun h => h.elim (fun ⟨_,op,_,fit,_⟩ => (unfit op fit).elim) (·.2),fun h => .inr ⟨unfit,h⟩⟩
      cases o with
      | none =>
        refine pass (fun op fit => performs op fit.1.1) ?_
        simp only [body,descriptor.register.Schema.identify_loop.body]
        rw [ite_eq_left more,slice_at at_]
        simp [alloc.string.String.deref,alloc.string.String.as_str,named,advance_known i j rfl]
      | some op =>
        have response := standard_output_eq s op rpc r output f.package room
        have opened : body (found,i) = (if decide (StandardOutput op f.package rpc r.message output) = true then
            descriptor.register.Schema.consider s found input r i op >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= fun
              | .Continue val => .ok (.cont (val,j))
              | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (core.result.Result (Std.Usize × descriptor.Address)
                  descriptor.RegistrationError) (core.convert.FromSame descriptor.RegistrationError) residual >>= fun r => .ok (.done r)
            else .ok (.cont (found,j))) := by
          simp only [body,descriptor.register.Schema.identify_loop.body]
          rw [ite_eq_left more,slice_at at_]
          simp only [alloc.string.String.deref,alloc.string.String.as_str,bind_ok,named,advance_known i j rfl]
          erw [response]; rfl
        by_cases fits : StandardOutput op f.package rpc r.message output
        · have fit : Fits f.package rpc output r op := ⟨performs,fits⟩
          rw [decide_eq_true fits,ite_eq_left rfl] at opened
          have only (o) : MatchFrom s f.package rpc input output (r::xs) i.val found o ↔
              Then (Consider s input r i op found) (MatchFrom s f.package rpc input output xs j.val) o := by
            constructor
            · rintro (⟨i',op',at',fit',h⟩ | ⟨none_,_⟩)
              · cases UScalar.val_inj at'; cases Fits.one fit fit'; exact h
              · exact (none_ op fit).elim
            · exact fun h => .inl ⟨i,op,rfl,fit,h⟩
          refine Gives.same ?_ only
          obtain ⟨answer,_,run,rfl,unique⟩ := consider_gives valid fields (address_gives linked names hi size) i op found
          have meaning : Consider s input r i op found = (· = answer) := funext fun o => propext (unique o)
          rw [run,bind_ok] at opened
          rw [meaning]
          cases answer with
          | Ok found' =>
            rw [then_ok,iterate_step (show body (found,i) = .ok (.cont (found',j)) from opened)]
            exact next found'
          | Err e =>
            rw [then_err,iterate_done (show body (found,i) = .ok (.done (.Err e)) from opened)]
            exact ret rfl
        · refine pass (fun op' fit => fits (first_unique fit.1 performs ▸ fit.2)) ?_
          rw [opened,ite_eq_right (by simp [fits])]

/-! ## What a match says -/

private theorem PassedOver.ok {s r op kept o} (h : PassedOver s r op kept (.Ok o)) : o = kept ∧ (WritesFields op → HasGuard s r (.Ok false)) := by
  rcases h with ⟨_,h⟩ | ⟨no,h⟩
  · obtain ⟨b,shape,⟨_,bad⟩ | ⟨off,h⟩⟩ := Then.ok h
    · cases bad
    · cases h; cases b
      · exact ⟨rfl,fun _ => shape⟩
      · exact (off rfl).elim
  · cases h; exact ⟨rfl,fun w => (no w).elim⟩

/-- A resource of the list which the RPC fits, and the address its request gives there. -/
def Reached (s : Schema) (package : Str) (rpc : Rpc) (input output : Message) (rs : List Resource) (k : Nat) (i : Std.Usize) (a : descriptor.Address) : Prop :=
  ∃ n r op, i.val = k + n ∧ rs[n]? = some r ∧ Fits package rpc output r op ∧ AddressRule s input r op (.Ok a)

private theorem Consider.ok {s input r i op found o} (h : Consider s input r i op found (.Ok o)) :
    (o = found ∧ ∃ m, found = .Ok m) ∧ (WritesFields op → HasGuard s r (.Ok false)) ∨
    (∃ e, found = .Err e) ∧ ((∃ a, o = .Ok (i,a) ∧ AddressRule s input r op (.Ok a)) ∨
      (∃ e, o = .Err e) ∧ (WritesFields op → HasGuard s r (.Ok false))) := by
  cases found with
  | Ok m => obtain ⟨rfl,free⟩ := PassedOver.ok (show PassedOver s r op (.Ok m) (.Ok o) from h); exact .inl ⟨⟨rfl,m,rfl⟩,free⟩
  | Err e =>
    obtain ⟨a,addr,h⟩ := h
    cases a with
    | Ok a => cases h; exact .inr ⟨⟨e,rfl⟩,.inl ⟨a,rfl,addr⟩⟩
    | Err e' => obtain ⟨rfl,free⟩ := PassedOver.ok h; exact .inr ⟨⟨e,rfl⟩,.inr ⟨⟨e',rfl⟩,free⟩⟩

/-- An answer that is a match was there before the scan or is one of the list's. Every other resource the RPC may write is free of
    guards. -/
theorem MatchFrom.ok {s package rpc input output rs k found o} (h : MatchFrom s package rpc input output rs k found (.Ok o)) :
    (∀ i a, o = .Ok (i,a) → found = .Ok (i,a) ∨ (∃ e, found = .Err e) ∧ Reached s package rpc input output rs k i a) ∧
    (∀ m, found = .Ok m → o = found) ∧
    ∀ (n : Nat) r op, rs[n]? = some r → Fits package rpc output r op → WritesFields op →
      HasGuard s r (.Ok false) ∨ ∃ i a, o = .Ok (i,a) ∧ i.val = k + n ∧ AddressRule s input r op (.Ok a) := by
  induction rs generalizing k found with
  | nil => cases h; exact ⟨fun _ _ h => .inl h,fun _ _ => rfl,fun _ _ _ h => by simp at h⟩
  | cons x xs ih =>
    rcases h with ⟨i,op,at_,fit,h⟩ | ⟨none_,h⟩
    · obtain ⟨mid,step,h⟩ := Then.ok h
      obtain ⟨where_,same,free⟩ := ih h
      have rest : ∀ (n : Nat) r op, xs[n]? = some r → Fits package rpc output r op → WritesFields op →
          HasGuard s r (.Ok false) ∨ ∃ i a, o = .Ok (i,a) ∧ i.val = k + (n+1) ∧ AddressRule s input r op (.Ok a) := by
        intro n r op h fit w
        rcases free n r op h fit w with g | ⟨i,a,e,v,addr⟩
        · exact .inl g
        · exact .inr ⟨i,a,e,by omega,addr⟩
      have later {i a} (h : Reached s package rpc input output xs (k+1) i a) : Reached s package rpc input output (x::xs) k i a := by
        obtain ⟨n,r,op,v,h,f,addr⟩ := h; exact ⟨n+1,r,op,by omega,by simpa using h,f,addr⟩
      rcases Consider.ok step with ⟨⟨rfl,m,rfl⟩,spared⟩ | ⟨⟨e,rfl⟩,⟨a,rfl,addr⟩ | ⟨⟨e',rfl⟩,spared⟩⟩
      · refine ⟨fun i a h => ?_,same,fun n r op' h f w => ?_⟩
        · rcases where_ i a h with h | ⟨⟨_,bad⟩,_⟩
          · exact .inl h
          · cases bad
        · cases n with
          | zero => cases h; exact .inl (spared (Fits.one fit f ▸ w))
          | succ n => exact rest n r op' h f w
      · have eq := same _ rfl
        refine ⟨fun i' a' h => ?_,fun _ bad => (by cases bad),fun n r op' h f w => ?_⟩
        · rw [eq] at h; cases h
          exact .inr ⟨⟨e,rfl⟩,0,x,op,by omega,rfl,fit,addr⟩
        · cases n with
          | zero => cases h; exact .inr ⟨i,a,eq,by omega,Fits.one fit f ▸ addr⟩
          | succ n => exact rest n r op' h f w
      · refine ⟨fun i a h => ?_,fun _ bad => (by cases bad),fun n r op' h f w => ?_⟩
        · rcases where_ i a h with bad | ⟨_,h⟩
          · cases bad
          · exact .inr ⟨⟨e,rfl⟩,later h⟩
        · cases n with
          | zero => cases h; exact .inl (spared (Fits.one fit f ▸ w))
          | succ n => exact rest n r op' h f w
    · obtain ⟨where_,same,free⟩ := ih h
      refine ⟨fun i a h => ?_,same,fun n r op h f w => ?_⟩
      · rcases where_ i a h with h | ⟨e,n,r,op,v,h,f,addr⟩
        · exact .inl h
        · exact .inr ⟨e,n+1,r,op,by omega,by simpa using h,f,addr⟩
      · cases n with
        | zero => cases h; exact (none_ op f).elim
        | succ n =>
          rcases free n r op h f w with g | ⟨i,a,e,v,addr⟩
          · exact .inl g
          · exact .inr ⟨i,a,e,by omega,addr⟩

theorem Identified.at {s svc rpc input output rs i a} (h : Identified s svc rpc input output rs (.Ok (.Ok (i,a)))) :
    ∃ f r op, s.files.val[svc.file.val]? = some f ∧ rs.val[i.val]? = some r ∧ Fits f.package rpc output r op ∧ AddressRule s input r op (.Ok a) := by
  obtain ⟨f,here,h⟩ := h
  rcases h.ok.1 i a rfl with bad | ⟨_,n,r,op,v,at_,fit,addr⟩
  · cases bad
  · exact ⟨f,r,op,here,by rw [v,Nat.zero_add]; exact at_,fit,addr⟩

/-- §4.5. Any resource the RPC may write is its match or has no writable guard. -/
theorem Identified.guards {s svc rpc input output rs o f} (here : s.files.val[svc.file.val]? = some f)
    (h : Identified s svc rpc input output rs (.Ok o)) {r op} (mem : r ∈ rs.val) (fit : Fits f.package rpc output r op) (writes : WritesFields op) :
    HasGuard s r (.Ok false) ∨ ∃ i a, o = .Ok (i,a) ∧ rs.val[i.val]? = some r ∧ AddressRule s input r op (.Ok a) := by
  obtain ⟨f',here',h⟩ := h
  cases here.symm.trans here'
  obtain ⟨n,at_⟩ := List.getElem?_of_mem mem
  rcases h.ok.2.2 n r op at_ fit writes with g | ⟨i,a,e,v,addr⟩
  · exact .inl g
  · exact .inr ⟨i,a,e,by rw [v,Nat.zero_add]; exact at_,addr⟩

#print axioms identify_gives
#print axioms Identified.at
#print axioms Identified.guards
end AuthzProof.SchemaRules
