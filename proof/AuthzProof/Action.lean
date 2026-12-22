module
public import AuthzProof.FlowState

/-! §§4.2–4.3. A shape names the object that a standard operation acts
    on. For a custom call a source mutation outranks the destination
    permission, independent of declaration order. Among equal classes
    the first declaration wins. Conditional keys absent from this call
    cannot turn its effect into a delete. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Enforcement
open Gives Grants SchemaRules

abbrev Checks := Slice request.Check

def priority : descriptor.AccessClass → Nat
  | .Read => 0
  | .Admin | .Execute => 1
  | .Create => 2
  | .Update => 3
  | .Delete => 4

def rank (c : request.Check) := priority c.permission.class

def Leads (cs : Checks) (n i : Nat) (x : request.Check) :=
  i < n ∧ cs.val[i]? = some x ∧
    ∀ j < n, ∀ y, cs.val[j]? = some y → rank y ≤ rank x ∧ (rank y = rank x → i ≤ j)

def Action (cs : Checks) (x : request.Check) :=
  ∃ i, Leads cs cs.val.length i x

theorem Leads.unique {cs n i j x y} (a : Leads cs n i x) (b : Leads cs n j y) :
    i = j ∧ x = y := by
  obtain ⟨u,f⟩ := a.2.2 _ b.1 _ b.2.1
  obtain ⟨v,g⟩ := b.2.2 _ a.1 _ a.2.1
  have eq : i = j := by omega
  subst j
  exact ⟨rfl,Option.some.inj (a.2.1.symm.trans b.2.1)⟩

theorem Action.unique {cs x y} (a : Action cs x) (b : Action cs y) : x = y := by
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := b
  exact (a.unique b).2

private theorem ranking (c : request.Check) :
    ∃ p, server.action_priority c.permission.class = .ok p ∧ p.val = rank c := by
  unfold rank
  cases c.permission.class <;> exact ⟨_,rfl,rfl⟩

private abbrev choose (cs : Checks) (state : Std.Usize × Std.U8 × Std.Usize) :=
  server.action_check_loop.body cs state.1 state.2.1 state.2.2

private theorem best (cs : Checks) (fuel : Nat) (i w : Std.Usize) (p : Std.U8)
    (x : request.Check) (lead : Leads cs i.val w.val x) (score : p.val = rank x)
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
    obtain ⟨q,call,points⟩ := ranking y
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
  obtain ⟨p,call,points⟩ := ranking x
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

def Addressed (m : descriptor.Method) (c : request.Check) (cs : Checks) :=
  match m.address with
  | some a => TargetPath c.target = TargetPath a.binding.target
  | none => ∃ x, Action cs x ∧ TargetPath c.target = TargetPath x.target

theorem addressed (m : descriptor.Method) (c : request.Check) {cs : Checks} (ne : cs.val ≠ []) :
    Tests (server.flow.addressed_field m c cs) (Addressed m c cs) := by
  rw [server.flow.addressed_field,Addressed]
  cases m.address with
  | some a => exact same_field _ _
  | none =>
    obtain ⟨i,x,call,get,only⟩ := action ne
    simp only [Primitives.slice_is_empty_exact,ne,decide_false,bind_ok,Bool.false_eq_true,
      ite_false,call,get,only,exists_eq_left]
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

def Kind (m : descriptor.Method) (cs : Checks) : server.ReadKind → Prop :=
  match m.address with
  | some address => (· = Operation address.operation)
  | none => Pick (m.server_streaming = true) (· = .OpenStream)
    (Pick (cs.val = [] ∨ m.effect = .ReadOnly) (· = .Read)
      (fun k => ∃ c, Action cs c ∧ k = Mutation c.permission.class))

theorem kind (m : descriptor.Method) (cs : Checks) :
    Gives Eq (server.read_kind m cs) (Kind m cs) := by
  unfold server.read_kind Kind
  cases m.address with
  | some a =>
    dsimp only
    cases a.operation <;> exact ret rfl
  | none =>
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

#print axioms action
#print axioms kind
end AuthzProof.Enforcement
