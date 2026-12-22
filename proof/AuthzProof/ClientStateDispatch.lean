module
public import AuthzProof.ClientReceiveProjection

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
namespace AuthzProof.Client
open Gives Grants ClientLaws

abbrev AnchorReply := core.result.Result Unit client.ClientError

def NoEarlier (bad : Nat → client.ClientError → Prop) (endBefore : Nat) :=
  ∀ j, j < endBefore → ∀ e, ¬ bad j e

def FirstAnchorError (bad : Nat → client.ClientError → Prop) (count : Nat) : AnchorReply → Prop
  | .Ok _ => NoEarlier bad count
  | .Err e => ∃ j, j < count ∧ NoEarlier bad j ∧ bad j e

private theorem anchor_scan (body : Std.Usize → Result (ControlFlow Std.Usize AnchorReply))
    (bad : Nat → client.ClientError → Prop) (count : Nat) (fit : count < UScalarTy.Usize.size)
    (stop : ∀ i : Std.Usize, i.val = count → body i = .ok (.done (.Ok ())))
    (step : ∀ i : Std.Usize, i.val < count →
      ((∀ e, ¬ bad i.val e) ∧ ∃ j : Std.Usize, j.val = i.val + 1 ∧ body i = .ok (.cont j)) ∨
      ∃ e, bad i.val e ∧ body i = .ok (.done (.Err e))) :
    ∃ r, loop body ZeroIndex = .ok r ∧ FirstAnchorError bad count r := by
  have go (k : Nat) (i : Std.Usize) (len : i.val+k=count) (clean : NoEarlier bad i.val) :
      ∃ r m, Runs body i m (.ok r) ∧ m ≤ k+1 ∧ FirstAnchorError bad count r := by
    induction k generalizing i with
    | zero =>
      simp only [Nat.add_zero] at len
      exact ⟨_,_,.done (stop i len),by omega,len ▸ clean⟩
    | succ k ih =>
      rcases step i (by omega) with ⟨good,j,jump,cont⟩ | ⟨e,err,done⟩
      · have next : NoEarlier bad j.val := by
          intro x lt
          by_cases eq : x = i.val
          · exact eq ▸ good
          · exact clean x (by omega)
        obtain ⟨r,m,run,bound,post⟩ := ih j (by omega) next
        exact ⟨_,_,.cont cont run,by omega,post⟩
      · exact ⟨_,_,.done done,by omega,i.val,by omega,clean,err⟩
  obtain ⟨r,m,run,bound,post⟩ := go count ZeroIndex (Nat.zero_add _) (fun _ h => False.elim (Nat.not_lt_zero _ h))
  exact ⟨r,run.iterate_eq (k := UScalarTy.Usize.size-0) (by omega),post⟩

def DuplicateOf (as : Slice name.Name) (a : name.Name) (j : Nat) (e : client.ClientError) : Prop :=
  e = .DuplicateAnchor ∧ ∃ prior, as.val[j]? = some prior ∧ prior.path = a.path

def AnchorProblem (c : client.Client) (as : Slice name.Name) (i : Nat) (e : client.ClientError) : Prop :=
  ∃ a, as.val[i]? = some a ∧
    ((¬ LocalAnchor c.catalog a ∧ e = .InvalidAnchor) ∨
     (LocalAnchor c.catalog a ∧ ∃ j, j < i ∧ DuplicateOf as a j e))

private theorem duplicates (as : Slice name.Name) (i : Std.Usize) (hi : i.val < as.val.length) :
    ∃ r, client.Client.validate_anchor_at_loop as i ZeroIndex = .ok r ∧
      FirstAnchorError (DuplicateOf as as.val[i.val]) i.val r := by
  apply anchor_scan (client.Client.validate_anchor_at_loop.body as i) _ _ i.bound
  · intro j hj
    simp [client.Client.validate_anchor_at_loop.body,
      show ¬ j < i from (show ¬ j.val < i.val by omega)]
  · intro j hj
    have hj' := Nat.lt_trans hj hi
    simp only [client.Client.validate_anchor_at_loop.body,show j < i from hj,ite_true,
      Slice.index_usize_of_lt as j hj',Slice.index_usize_of_lt as i hi,bind_ok,nameEquality]
    by_cases same : as.val[j.val].path = as.val[i.val].path
    · exact .inr ⟨.DuplicateAnchor,⟨rfl,_,List.getElem?_eq_getElem hj',same⟩,by simp [same]⟩
    · have add := UScalar.add_of_lt j (⟨1,by decide⟩ : Std.Usize)
        (Nat.lt_of_le_of_lt hj i.bound)
      exact .inl ⟨by simp [DuplicateOf,List.getElem?_eq_getElem hj',same],
        ⟨j.val+1,Nat.lt_of_le_of_lt hj i.bound⟩,rfl,by simp [same,add]⟩

private theorem anchor_validation (c : client.Client) (as : Slice name.Name) :
    ∃ r, client.Client.validate_anchors c as = .ok r ∧ FirstAnchorError (AnchorProblem c as) as.val.length r := by
  apply anchor_scan (client.Client.validate_anchors_loop.body c as) _ _ as.bound
  · intro i hi
    have stop : ¬ i < as.len := by change ¬ i.val < as.len.val; simp [hi]
    simp [client.Client.validate_anchors_loop.body,stop]
  · intro i hi
    let a := as.val[i.val]
    have atI : as.val[i.val]? = some a := List.getElem?_eq_getElem hi
    obtain ⟨b,eq,iff⟩ := valid_anchor c a
    have read : Slice.index_usize as i = .ok a := Slice.index_usize_of_lt as i hi
    have more : i < as.len := by change i.val < as.len.val; simpa using hi
    simp only [client.Client.validate_anchors_loop.body,more,ite_true,
      client.Client.validate_anchor_at,read,bind_ok,eq]
    cases b with
    | false => exact .inr ⟨.InvalidAnchor,⟨a,atI,.inl ⟨by simp [← iff],rfl⟩⟩,by simp⟩
    | true =>
      obtain ⟨r,check,post⟩ := duplicates as i hi
      simp only [ite_true,check,bind_ok]
      cases r with
      | Err e =>
        obtain ⟨j,lt,_,rep⟩ := post
        exact .inr ⟨e,⟨a,atI,.inr ⟨iff.mp rfl,j,lt,rep⟩⟩,rfl⟩
      | Ok _ =>
        have add := UScalar.add_of_lt i (⟨1,by decide⟩ : Std.Usize) (Nat.lt_of_le_of_lt hi as.bound)
        refine .inl ⟨?_,⟨i.val+1,Nat.lt_of_le_of_lt hi as.bound⟩,rfl,by rw [add,bind_ok]⟩
        rintro e ⟨x,hx,bad⟩
        rw [atI] at hx
        cases hx
        rcases bad with ⟨no,_⟩ | ⟨_,j,lt,rep⟩
        · exact no (iff.mp rfl)
        · exact post j lt e rep

private theorem anchor_validation_unique {c as r t} (a : FirstAnchorError (AnchorProblem c as) as.val.length r)
    (b : FirstAnchorError (AnchorProblem c as) as.val.length t) : r = t := by
  cases r <;> cases t
  · rfl
  · obtain ⟨i,lt,_,p⟩ := b; exact (a i lt _ p).elim
  · obtain ⟨i,lt,_,p⟩ := a; exact (b i lt _ p).elim
  · obtain ⟨i,_,ci,p⟩ := a
    obtain ⟨j,_,cj,q⟩ := b
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact (cj i lt _ p).elim
    · subst j
      obtain ⟨x,hx,u⟩ := p
      obtain ⟨y,hy,v⟩ := q
      rw [hx] at hy; cases hy
      rcases u with ⟨_,rfl⟩ | ⟨_,_,_,rfl,_⟩ <;>
        rcases v with ⟨_,rfl⟩ | ⟨_,_,_,rfl,_⟩ <;> first | rfl | contradiction
    · exact (ci j gt _ q).elim

theorem validate_anchors (c : client.Client) (as : Slice name.Name) :
    Gives Eq (client.Client.validate_anchors c as) (FirstAnchorError (AnchorProblem c as) as.val.length) :=
  Gives.of_total (anchor_validation c as) (fun _ _ x y => anchor_validation_unique x y)

def SingleRoot (as : Vec name.Name) (p : context.Profile) : Prop :=
  p = .GrantShaped ∧ ∃ root, as.val = [root] ∧ root.segments.val = []

def IssuedState (c : client.Client) (generation : Std.U64) : client.Client :=
  {c with issued := generation,invalid_through := match c.retention with
    | .Single => c.issued | .Multi => c.invalid_through}

def SentQuery (service : Str) (c : client.Client) (as : Vec name.Name) (p : context.Profile) : context.Query :=
  ⟨service,as,p,c.floor⟩

def IssuedTicket (service : Str) (c : client.Client) (generation : Std.U64) (p : context.Profile) : client.Ticket :=
  ⟨service,c.session,generation,p,c.floor,c.retention⟩

def DispatchAfterValidation (c : client.Client) (service : Str) (as : Vec name.Name) (p : context.Profile)
    (validation : AnchorReply) : SendResult → Prop :=
  match validation with
  | .Err e => (· = (.Err e,c))
  | .Ok _ => Pick (c.issued = core.num.U64.MAX) (· = (.Err .GenerationExhausted,c))
      (fun out => ∃ g : Std.U64, g.val = c.issued.val + 1 ∧
        out = (.Ok (SentQuery service c as p,IssuedTicket service c g p),IssuedState c g))

def DispatchForService (c : client.Client) (service : Str) (as : Vec name.Name) (p : context.Profile) :
    SendResult → Prop :=
  Pick (as.val = []) (· = (.Err .EmptyAnchors,c))
    (Pick (1024 < as.val.length) (· = (.Err .TooManyAnchors,c))
      (Pick (c.retention = .Single ∧ ¬ SingleRoot as p) (· = (.Err .SingleRequiresRoot,c))
        (fun out => ∃ verdict, FirstAnchorError (AnchorProblem c as) as.val.length verdict ∧
          DispatchAfterValidation c service as p verdict out)))

def Dispatches (c : client.Client) (as : Vec name.Name) (p : context.Profile) : SendResult → Prop :=
  match c.catalog.service with
  | none => (· = (.Err .NoService,c))
  | some service => DispatchForService c service as p

set_option linter.unusedSimpArgs false in
theorem dispatch (c : client.Client) (as : Vec name.Name) (p : context.Profile) :
    Gives Eq (client.Client.dispatch c as p) (Dispatches c as p) := by
  simp only [client.Client.dispatch,api_service,bind_ok,Dispatches]
  cases service : c.catalog.service
  case' none => exact ret rfl
  rename_i s
  by_cases nil : as.val = []
  case' pos =>
    simp only [is_empty,nil,decide_true,bind_ok,ite_true]
    exact (ret rfl).same (fun _ => by simp [DispatchForService,Pick,nil])
  simp only [is_empty,nil,decide_false,bind_ok,Bool.false_eq_true,ite_false,client.max_anchors]
  have bigIff : Vec.len as > (⟨1024,by decide⟩ : Std.Usize) ↔ as.val.length > 1024 := by
    change 1024 < (Vec.len as).val ↔ _
    rw [Vec.len_val]
  by_cases big : as.val.length > 1024
  case' pos =>
    rw [ite_eq_left (bigIff.mpr big)]
    exact (ret rfl).same (fun _ => by simp [DispatchForService,Pick,nil,big])
  rw [ite_eq_right (fun h => big (bigIff.mp h))]
  obtain ⟨r,_,compiled,rfl,validated⟩ := validate_anchors c as
  let checkProfile := core.cmp.PartialEq.ne.trait_default context.Profile.Insts.CoreCmpPartialEqProfile p .GrantShaped
  have profileTest : checkProfile = .ok (match p with | .GrantShaped => false | .ScopedClaims => true) := by
    cases p <;> rfl
  cases mode : c.retention
  case' Single =>
    simp only [single_test,mode,ite_true,bind_ok]
    by_cases profile : p = .GrantShaped
    case' neg =>
      have bad : checkProfile = .ok true := by
        rw [profileTest]; cases p <;> simp_all
      have run : core.cmp.PartialEq.ne.trait_default context.Profile.Insts.CoreCmpPartialEqProfile p .GrantShaped = .ok true := bad
      simp only [run,bind_ok,ite_true]
      exact (ret rfl).same (fun _ => by simp [DispatchForService,Pick,nil,big,mode,SingleRoot,profile])
    have good : core.cmp.PartialEq.ne.trait_default context.Profile.Insts.CoreCmpPartialEqProfile p .GrantShaped = .ok false := by
      rw [profile]; rfl
    simp only [good,bind_ok,Bool.false_eq_true,ite_false]
    by_cases length : as.val.length = 1
    case' neg =>
      have ne : Vec.len as ≠ (⟨1,by decide⟩ : Std.Usize) :=
        fun e => length (by simpa using congrArg UScalar.val e)
      simp only [bne_iff_ne.mpr ne,ite_true]
      have notRoot : ¬ SingleRoot as p :=
        fun ⟨_,_,shape,_⟩ => length (by simp [shape])
      exact (ret rfl).same (fun _ => by simp [DispatchForService,Pick,nil,big,mode,notRoot])
    have one : Vec.len as = (⟨1,by decide⟩ : Std.Usize) := UScalar.val_inj (by simpa)
    obtain ⟨root,shape⟩ := List.length_eq_one_iff.mp length
    have slot : as.val[ZeroIndex.val]? = some root := by rw [shape]; rfl
    have read := SchemaRules.index_known slot
    by_cases rootCheck : root.segments.val = [] <;>
      simp [one,read,nameIsRoot,rootCheck]
    case' neg =>
      have notRoot : ¬ SingleRoot as p := by simp [SingleRoot,shape,rootCheck]
      exact (ret rfl).same (fun _ => by simp [DispatchForService,Pick,nil,big,mode,notRoot])
    have allowed : SingleRoot as p := ⟨profile,root,shape,rootCheck⟩
    have gate : ¬ (c.retention = .Single ∧ ¬ SingleRoot as p) := by simp [allowed]
  case' Multi =>
    simp only [single_test,mode,bind_ok,Bool.false_eq_true,ite_false]
    have gate : ¬ (c.retention = .Single ∧ ¬ SingleRoot as p) := by simp [mode]
  all_goals
    have nextSpec (out : SendResult) : DispatchForService c s as p out ↔
        DispatchAfterValidation c s as p r out := by simp [DispatchForService,Pick,nil,big,gate,validated]
    simp only [Vec.deref_eq,compiled,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases r
  all_goals first
    | exact (ret rfl).same (fun out => by rw [nextSpec]; rfl)
    | skip
  all_goals
    by_cases full : c.issued = core.num.U64.MAX
    case' pos =>
      simp only [full,ite_true]
      exact (ret rfl).same (fun out => by rw [nextSpec]; simp [DispatchAfterValidation,Pick,full])
    have incrementFits : c.issued.val + 1 < UScalarTy.U64.size := by
      have bound := c.issued.bound
      have top : core.num.U64.MAX.val = UScalarTy.U64.size - 1 := rfl
      have diff : c.issued.val ≠ core.num.U64.MAX.val := fun h => full (UScalar.val_inj h)
      omega
    let g : Std.U64 := ⟨c.issued.val+1,incrementFits⟩
    have inc : (c.issued + (⟨1,by decide⟩ : Std.U64)) = Result.ok g := UScalar.add_of_lt _ _ incrementFits
    have gSpec (j : Std.U64) : j.val = c.issued.val+1 ↔ j = g :=
      ⟨fun h => UScalar.val_inj (show j.val = g.val from h), fun h => congrArg UScalar.val h⟩
    simp [full,inc,clone_optional_text,textClone,alloc.string.String.from_str]
    exact (ret rfl).same (fun out => by
      rw [nextSpec]
      simp [DispatchAfterValidation,Pick,full,gSpec,SentQuery,IssuedTicket,IssuedState,mode])

theorem dispatch_root (c : client.Client) :
    Gives Eq (client.Client.dispatch_root c)
      (Dispatches c (⟨[RootName],by decide⟩ : Vec name.Name) .GrantShaped) := by
  let root : Vec name.Name := ⟨[RootName],by decide⟩
  have push : Vec.push (Vec.new _) RootName = .ok root := Vec.push_eq_ok_iff.mpr rfl
  unfold client.Client.dispatch_root
  exact known nameRoot (known push (dispatch c root .GrantShaped))

#print axioms dispatch
end AuthzProof.Client
