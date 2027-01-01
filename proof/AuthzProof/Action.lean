module
public import AuthzProof.FlowState
public import AuthzProof.ScreenPreview

/-! §§4.2–4.3. A shape names the object that a standard operation acts
    on. For a custom call every change to an existing resource outranks
    the creation, independent of declaration order. Among equal ranks
    the first declaration wins. Conditional keys absent from this call
    cannot turn its effect into a delete.

    §4.5: a custom method lists the operation of a field guard among its
    requirements. Beside a creation of the same type at the same place it
    only adds a permission to that creation, so it ranks below it. An
    update of a named resource is a change of its own: with its creation
    it makes an upsert. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Enforcement
open Gives Grants SchemaRules

abbrev Checks := Slice request.Check

def SamePlace (a b : request.Address) :=
  ∃ n m, a = .Concrete n ∧ b = .Concrete m ∧ n.path = m.path

theorem same_place (a b : request.Address) : Tests (server.same_place a b) (SamePlace a b) := by
  cases a <;> cases b <;>
    first
    | exact ⟨_,nameEquality _ _,by simp [SamePlace]⟩
    | exact ⟨false,rfl,by simp [SamePlace]⟩

/-- A creation of this type is checked at this place. That a name led somewhere the caller may not see must not
    decide what kind of call this is, so such a name counts as unknown (§4.3). -/
def CreatedAt (ty : Str) (place : request.Address) (d : request.Check) :=
  d.permission.class = .Create ∧ d.permission.resource_type = ty ∧ SamePlace (Absent d) place

def GuardsCreation (cs : Checks) (c : request.Check) :=
  ¬ (c.permission.class = .Update ∧ ResourceTarget c.target) ∧
    ∃ d ∈ cs.val, CreatedAt c.permission.resource_type (Absent c) d

theorem is_class (x y : descriptor.AccessClass) :
    Tests (descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq x y) (x = y) := by
  cases x <;> cases y <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

private theorem created_at (cs : Checks) (c : request.Check) :
    Tests (server.guards_creation_loop ⟨cs.val⟩ c)
      (∃ d ∈ cs.val, CreatedAt c.permission.resource_type (Absent c) d) := by
  unfold server.guards_creation_loop
  refine Scan.any (server.guards_creation_loop.body c) (CreatedAt c.permission.resource_type (Absent c)) rfl
    (fun d _ => ?_) cs.val
  obtain ⟨b,cls,isCls⟩ := is_class d.permission.class .Create
  obtain ⟨q,at_,isAt⟩ := same_place (Absent d) (Absent c)
  by_cases same : d.permission.resource_type = c.permission.resource_type <;> cases b <;> cases q <;>
    simp_all [server.guards_creation_loop.body,CreatedAt,Lookup.equal,absent]

theorem updates_named (c : request.Check) :
    Tests (server.updates_named c) (c.permission.class = .Update ∧ ResourceTarget c.target) := by
  obtain ⟨b,cls,isCls⟩ := is_class c.permission.class .Update
  obtain ⟨r,res,isRes⟩ := resource_target c.target
  unfold server.updates_named
  cases b <;> simp only [cls,bind_ok,res,ite_true,Bool.false_eq_true,ite_false]
  · exact ⟨false,rfl,by simp [← isCls]⟩
  exact ⟨r,rfl,by simp [← isCls,← isRes]⟩

theorem guards_creation (cs : Checks) (c : request.Check) :
    Tests (server.guards_creation c cs) (GuardsCreation cs c) := by
  obtain ⟨b,named,iff⟩ := updates_named c
  unfold server.guards_creation GuardsCreation
  simp only [named,bind_ok]
  cases b
  · exact (created_at cs c).same (by simp [← iff])
  exact ⟨false,rfl,by simp [← iff]⟩

open Classical in
noncomputable def rank (cs : Checks) (c : request.Check) : Nat :=
  match c.permission.class with
  | .Read => 0
  | .Create => 2
  | .Admin | .Execute => if GuardsCreation cs c then 1 else 3
  | .Update => if GuardsCreation cs c then 1 else 4
  | .Delete => 5

def Leads (cs : Checks) (n i : Nat) (x : request.Check) :=
  i < n ∧ cs.val[i]? = some x ∧
    ∀ j < n, ∀ y, cs.val[j]? = some y → rank cs y ≤ rank cs x ∧ (rank cs y = rank cs x → i ≤ j)

def Action (cs : Checks) (x : request.Check) :=
  ∃ i, Leads cs cs.val.length i x

theorem Leads.unique {cs n i j x y} (a : Leads cs n i x) (b : Leads cs n j y) :
    i = j ∧ x = y := by
  obtain ⟨u,f⟩ := a.2.2 _ b.1 _ b.2.1
  obtain ⟨v,g⟩ := b.2.2 _ a.1 _ a.2.1
  have eq : i = j := by omega
  subst j
  exact ⟨rfl,Option.some.inj (a.2.1.symm.trans b.2.1)⟩

theorem Action.mem {cs x} (h : Action cs x) : x ∈ cs.val := List.mem_of_getElem? h.choose_spec.2.1

theorem Action.unique {cs x y} (a : Action cs x) (b : Action cs y) : x = y := by
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := b
  exact (a.unique b).2

private theorem ranking (cs : Checks) (c : request.Check) :
    ∃ p, server.action_priority c cs = .ok p ∧ p.val = rank cs c := by
  obtain ⟨b,call,iff⟩ := guards_creation cs c
  unfold rank server.action_priority
  cases c.permission.class <;> first
    | exact ⟨_,rfl,rfl⟩
    | (simp only [call,bind_ok]
       cases b
       · exact ⟨_,rfl,by simp [show ¬ GuardsCreation cs c from fun h => Bool.false_ne_true (iff.mpr h)]⟩
       · exact ⟨_,rfl,by simp [iff.mp rfl]⟩)

private abbrev choose (cs : Checks) (state : Std.Usize × Std.U8 × Std.Usize) :=
  server.action_check_loop.body cs state.1 state.2.1 state.2.2

private theorem best (cs : Checks) (fuel : Nat) (i w : Std.Usize) (p : Std.U8)
    (x : request.Check) (lead : Leads cs i.val w.val x) (score : p.val = rank cs x)
    (le : i.val ≤ cs.val.length) (budget : cs.val.length - i.val < fuel) :
    ∃ j y, iterate (choose cs) fuel (w,p,i) = .ok j ∧ Leads cs cs.val.length j.val y := by
  induction fuel generalizing i w p x with
  | zero => omega
  | succ fuel ih =>
    by_cases lt : i.val < cs.val.length
    case neg =>
      have stop : ¬ i < cs.len := mt ShapeBound.below.mp lt
      refine ⟨w,x,iterate_done (by simp [choose,server.action_check_loop.body,stop]),
        (show i.val = cs.val.length by omega) ▸ lead⟩
    let y := cs.val[i.val]
    have atY : cs.val[i.val]? = some y := List.getElem?_eq_getElem lt
    let next : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt cs.bound⟩
    have inc : i + (⟨1,by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    obtain ⟨q,call,points⟩ := ranking cs y
    have test : i < cs.len := ShapeBound.below.mpr lt
    have read : Slice.index_usize cs i = .ok y := Slice.index_usize_of_lt cs i lt
    by_cases higher : q > p
    · have go : choose cs (w,p,i) = .ok (.cont (i,q,next)) := by
        simp only [choose,server.action_check_loop.body,test,ite_true,read,bind_ok,call,higher,inc]
      rw [iterate_step go]
      refine ih next i q y ⟨Nat.lt_succ_self _,atY,?_⟩ points lt (by dsimp [next];omega)
      intro j hj z hz
      change j < i.val+1 at hj
      by_cases eq : j = i.val
      · subst j;cases atY.symm.trans hz;exact ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩
      have old := (lead.2.2 j (by omega) z hz).1
      change p.val < q.val at higher
      omega
    have go : choose cs (w,p,i) = .ok (.cont (w,p,next)) := by
      simp only [choose,server.action_check_loop.body,test,ite_true,read,bind_ok,call,
        ite_eq_right higher,inc]
    rw [iterate_step go]
    refine ih next w p x ⟨Nat.lt_succ_of_lt lead.1,lead.2.1,?_⟩ score lt (by dsimp [next];omega)
    intro j hj z hz
    change j < i.val+1 at hj
    by_cases eq : j = i.val
    · subst j;cases atY.symm.trans hz
      change ¬ p.val < q.val at higher
      have := lead.1
      omega
    exact lead.2.2 j (by omega) z hz

theorem action {cs : Checks} (ne : cs.val ≠ []) :
    ∃ i x, server.action_check cs = .ok i ∧ Slice.index_usize cs i = .ok x ∧
      ∀ c, Action cs c ↔ c = x := by
  have pos := List.length_pos_iff.mpr ne
  let x := cs.val[0]
  have start : Leads cs 1 0 x := by
    have atX : cs.val[0]? = some x := List.getElem?_eq_getElem pos
    refine ⟨by decide,atX,fun j hj y hy => ?_⟩
    rw [show j = 0 by omega] at hy
    cases atX.symm.trans hy;exact ⟨Nat.le_refl _,fun _ => Nat.zero_le _⟩
  obtain ⟨p,call,points⟩ := ranking cs x
  let z : Std.Usize := ⟨0,by decide⟩
  let one : Std.Usize := ⟨1,by decide⟩
  have budget : cs.val.length - one.val < LoopBound.steps (z,p,one) := by
    have := cs.bound
    simp only [LoopBound.steps,z];omega
  obtain ⟨i,y,run,lead⟩ := best cs _ one z p x start points pos budget
  have first : Slice.index_usize cs z = .ok x := Slice.index_usize_of_lt cs z pos
  have index : Slice.index_usize cs i = .ok y := by
    rw [Slice.index_usize_of_lt _ _ lead.1]
    exact congrArg Result.ok (Option.some.inj ((List.getElem?_eq_getElem lead.1).symm.trans lead.2.1))
  refine ⟨i,y,?_,index,fun c => ⟨fun h => h.unique ⟨_,lead⟩,fun e => e.symm ▸ ⟨_,lead⟩⟩⟩
  rw [server.action_check,first,bind_ok,call,bind_ok];exact run

/-- §4.2. A custom method declares an upsert when its action updates a named resource and it also asks for the
    creation of that resource, on the same field. -/
def DeclaresUpsert (cs : Checks) :=
  ∃ x, Action cs x ∧ x.permission.class = .Update ∧ ResourceTarget x.target ∧
    ∃ c ∈ cs.val, c.permission.class = .Create ∧ c.permission.resource_type = x.permission.resource_type ∧
      TargetPath c.target = TargetPath x.target

private theorem creates_field (cs : Checks) (ty : Str) (t : descriptor.Target) :
    Tests (server.declares_upsert_loop ⟨cs.val⟩ ty t)
      (∃ c ∈ cs.val, c.permission.class = .Create ∧ c.permission.resource_type = ty ∧
        TargetPath c.target = TargetPath t) := by
  unfold server.declares_upsert_loop
  refine Scan.any (server.declares_upsert_loop.body ty t) (fun c => c.permission.class = .Create ∧
    c.permission.resource_type = ty ∧ TargetPath c.target = TargetPath t) rfl (fun c _ => ?_) cs.val
  obtain ⟨b,cls,isCls⟩ := is_class c.permission.class .Create
  obtain ⟨q,field,isField⟩ := same_field c.target t
  by_cases same : c.permission.resource_type = ty <;> cases b <;> cases q <;>
    simp_all [server.declares_upsert_loop.body,Lookup.equal]

theorem declares_upsert (cs : Checks) : Tests (server.declares_upsert cs) (DeclaresUpsert cs) := by
  unfold server.declares_upsert
  by_cases ne : cs.val = []
  · refine ⟨false,by simp [Primitives.slice_is_empty_exact,ne],by simp,?_⟩
    rintro ⟨_,⟨i,lead⟩,_⟩
    have := lead.1
    simp [ne] at this
  obtain ⟨i,x,call,get,only⟩ := action ne
  obtain ⟨b,cls,isCls⟩ := is_class x.permission.class .Update
  obtain ⟨r,res,isRes⟩ := resource_target x.target
  obtain ⟨q,loop,isLoop⟩ := creates_field cs x.permission.resource_type x.target
  simp only [Primitives.slice_is_empty_exact,ne,decide_false,bind_ok,Bool.false_eq_true,ite_false,call,get,
    core.cmp.PartialEq.ne.trait_default,cls]
  have means : DeclaresUpsert cs ↔ b = true ∧ r = true ∧ q = true := by
    simp only [DeclaresUpsert,only,exists_eq_left,isCls,isRes,isLoop]
  cases b
  · exact ⟨false,rfl,by simp [means]⟩
  simp only [Bool.not_true,res,bind_ok]
  cases r
  · exact ⟨false,rfl,by simp [means]⟩
  exact ⟨q,loop,by simp [means]⟩

/-- §4.3. The check is on the field that the method addresses. -/
def Addressed (m : descriptor.Method) (c : request.Check) : Prop :=
  ∃ a, AddressOf m = some a ∧ TargetPath c.target = TargetPath a.1

theorem addressed (m : descriptor.Method) (c : request.Check) :
    Tests (server.flow.addressed_field m c) (Addressed m c) := by
  rw [server.flow.addressed_field,address_of,bind_ok]
  unfold Addressed
  cases AddressOf m with
  | none => exact ⟨false,rfl,by simp⟩
  | some a => exact (same_field c.target a.1).same (by simp)

/-- One of the names that the call supplies led nowhere, in a field other than the addressed one. -/
def MissesAnother (m : descriptor.Method) (cs : List request.Check) : Prop := ∃ c ∈ cs, c.missing = true ∧ ¬ Addressed m c

theorem misses_another (m : descriptor.Method) (cs : Slice request.Check) :
    Tests (server.flow.misses_another m cs) (MissesAnother m cs.val) := by
  unfold server.flow.misses_another server.flow.misses_another_loop MissesAnother
  rw [core.slice.iter.into_iter_eq_ok, bind_ok]
  refine Scan.any (server.flow.misses_another_loop.body m) (fun c => c.missing = true ∧ ¬ Addressed m c) rfl ?_ cs.val
  intro c rest
  obtain ⟨b,run,means⟩ := addressed m c
  cases missing : c.missing <;> cases b <;>
    simp [server.flow.misses_another_loop.body, missing, run, ← means]

/-- The call's effect is on the target of this check. A custom method can address one resource and change another. -/
def ActedOn (m : descriptor.Method) (c : request.Check) (cs : Checks) : Prop :=
  match m.address with
  | some a => TargetPath c.target = TargetPath a.binding.target
  | none => ∃ x, Action cs x ∧ TargetPath c.target = TargetPath x.target

theorem acted_on (m : descriptor.Method) (c : request.Check) {cs : Checks} (ne : cs.val ≠ []) :
    Tests (server.flow.is_acted_on m c cs) (ActedOn m c cs) := by
  rw [server.flow.is_acted_on,ActedOn]
  cases m.address with
  | some a => exact same_field _ _
  | none =>
    obtain ⟨i,x,call,get,only⟩ := action ne
    simp only [call,get,only,bind_ok,exists_eq_left]
    exact same_field _ _

def Operation : descriptor.Standard → server.ReadKind
  | .Get | .BatchGet => .Read
  | .List => .List
  | .Delete | .BatchDelete => .Delete
  | .Create | .Update | .BatchCreate | .BatchUpdate => .Write

def Mutation : descriptor.AccessClass → server.ReadKind
  | .Delete => .Delete
  | .Read => .Read
  | _ => .Write

def DeclaredKind (m : descriptor.Method) (cs : Checks) : server.ReadKind → Prop :=
  Pick (m.server_streaming = true) (· = .OpenStream)
    (Pick (cs.val = [] ∨ m.effect = .ReadOnly) (· = .Read)
      (fun k => ∃ c, Action cs c ∧ k = Mutation c.permission.class))

def Kind (m : descriptor.Method) (cs : Checks) : server.ReadKind → Prop :=
  match m.address with
  | some address => (· = Operation address.operation)
  | none => DeclaredKind m cs

theorem declared_kind (m : descriptor.Method) (cs : Checks) :
    Gives Eq (server.declared_kind m cs) (DeclaredKind m cs) := by
  unfold server.declared_kind DeclaredKind
  refine pick (fun _ => ret rfl) (fun _ => ?_)
  conv => arg 3;rw [pick_or]
  refine known (Primitives.slice_is_empty_exact _) (pick_iff decide_eq_true_iff
    (fun _ => ret rfl) (fun ne => ?_))
  obtain ⟨i,x,call,get,only⟩ := action ne
  have effect : descriptor.Method.impl.effect m = .ok m.effect := rfl
  simp only [effect,bind_ok,only,exists_eq_left,call,get]
  cases m.effect <;> first
    | (rw [pick_true rfl]; exact ret rfl)
    | (rw [pick_false (by simp)]; cases x.permission.class <;> exact ret rfl)

theorem operation_kind (op : descriptor.Standard) : server.read_kind_for op = .ok (Operation op) := by cases op <;> rfl

theorem kind (m : descriptor.Method) (cs : Checks) :
    Gives Eq (server.read_kind m cs) (Kind m cs) := by
  unfold server.read_kind Kind
  cases m.address with
  | some a => dsimp only; rw [operation_kind]; exact ret rfl
  | none => exact declared_kind m cs

/-! ## What a call does to one item -/

/-- A batch method has the shape of what it does to each item. -/
def ItemOperation (m : descriptor.Method) (op : descriptor.Standard) : Prop :=
  ∃ a, m.address = some a ∧ a.binding.per_item = true ∧ op = a.operation

theorem item_operation (m : descriptor.Method) :
    ∃ o, server.item_operation m = .ok o ∧ ∀ op, o = some op ↔ ItemOperation m op := by
  unfold server.item_operation ItemOperation
  cases m.address with
  | none => exact ⟨none,rfl,by simp⟩
  | some a =>
    cases per : a.binding.per_item with
    | false => exact ⟨none,by simp [per],by simp [per]⟩
    | true =>
      refine ⟨some a.operation,by simp [per],fun op => ⟨fun h => ⟨a,rfl,per,(Option.some.inj h).symm⟩,?_⟩⟩
      rintro ⟨b,same,_,rfl⟩
      cases Option.some.inj same
      rfl

/-- Beside any other method, the item's own permission says what is done. -/
def ItemKind (m : descriptor.Method) (cs : Checks) : server.ReadKind → Prop :=
  Pick (∃ op, ItemOperation m op) (fun k => ∃ op, ItemOperation m op ∧ k = Operation op) (DeclaredKind m cs)

theorem item_kind (m : descriptor.Method) (cs : Checks) :
    Gives Eq (server.item_kind m cs) (ItemKind m cs) := by
  obtain ⟨o,run,means⟩ := item_operation m
  unfold server.item_kind ItemKind
  refine known run ?_
  cases o with
  | none => rw [pick_false fun ⟨op,h⟩ => by cases (means op).mpr h]; exact declared_kind m cs
  | some op =>
    have own := (means op).mp rfl
    rw [pick_true ⟨op,own⟩]
    dsimp only
    rw [operation_kind]
    exact (ret rfl).same fun k => ⟨fun ⟨op',h,e⟩ => by cases (means op').mpr h; exact e,fun e => ⟨op,own,e⟩⟩

#print axioms action
#print axioms kind
end AuthzProof.Enforcement
