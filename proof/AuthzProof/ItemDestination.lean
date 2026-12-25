module
public import AuthzProof.ItemSchedule
public import AuthzProof.ScreenBatch

/-! BatchCreate proposes collision checks only for live items. Keep a
    refusal at its original slot; never shift a later proposed effect. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

def Settle (i : Std.Usize) (u : Update Pending) : Pending :=
  match u.1 with
  | .Ok _ => u.2
  | .Err e => MarkItem u.2 i e

/-- A standard item without a parent is malformed. A custom item's creation is in its checks. -/
def ItemDestination (p : Pending) (c : descriptor.Catalog) (m : descriptor.Method)
    (it : request.Item) (i : Std.Usize) (out : Pending) : Prop :=
  match it.address with
  | some addr => ∃ u, Destination p c m addr it.checks it.chosen_id (some i) u ∧ out = Settle i u
  | none => Pick (m.address ≠ none) (· = MarkItem p i (ItemInvalidStatus p.domain))
      (Pick (it.checks.val = []) (· = p) (fun out => ∃ x, Action it.checks x ∧
        ∃ u, Destination p c m x.address it.checks it.chosen_id (some i) u ∧ out = Settle i u)) out

private theorem settled {a n cost p q r} {i : Std.Usize} (prior : Slotted a n cost p) (held : Held a n (cost+1) p q) :
    Slotted a n (cost+1) (Settle i (r,q)) := by
  have next := prior.held held
  cases r with
  | Ok _ => exact next
  | Err _ => exact next.mark _ _

theorem ItemDestination.keeps {a n cost p c m it i out}
    (h : ItemDestination p c m it i out) (prior : Slotted a n cost p) (lt : i.val < n)
    (inputs : ∀ x ∈ it.checks.val, CheckInput x) (named : ∀ n, it.address = some (.Concrete n) → Canonical n) :
    Slotted a n (cost+1) out := by
  have slot : InSlot n (some i) := by simpa [InSlot] using lt
  unfold ItemDestination at h
  cases addr : it.address <;> rw [addr] at h <;> dsimp only at h
  · rcases h with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,x,act,_,dest,rfl⟩⟩
    · exact (prior.mark _ _).more (Nat.le_succ _)
    · exact prior.more (Nat.le_succ _)
    · exact settled prior (dest.keeps prior.queue slot inputs (inputs x act.mem).name)
  obtain ⟨_,dest,rfl⟩ := h
  exact settled prior (dest.keeps prior.queue slot inputs (fun n e => named n (addr.trans (congrArg some e))))

private theorem settle {p : Pending} {i : Std.Usize} {a n cost} (prior : Slotted a n cost p) (lt : i.val < n)
    {x : Result (Update Pending)} {P} (law : Gives Eq x P) (keeps : ∀ u, P u → Held a n (cost+1) p u.2) :
    Gives Eq (do
      let (r,q) ← x
      match r with
      | .Ok _ => Result.ok q
      | .Err error => do
        let (_,back) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice (Option server.Status)) q.statuses i
        Result.ok {q with statuses := back (some error)}) (fun out => ∃ u, P u ∧ out = Settle i u) := by
  refine bind_fact law ?_
  rintro ⟨r,q⟩ step
  cases r with
  | Ok _ => exact ret rfl
  | Err e =>
    have next := prior.held (keeps _ step)
    have inside : i.val < q.statuses.val.length := by rw [next.statuses];exact lt
    simp only [alloc.vec.Vec.index_mut_usize_eq,alloc.vec.Vec.deref_eq,
      Slice.index_mut_usize_of_lt _ _ inside,bind_ok]
    exact ret rfl

theorem item_destination (p : Pending) (c : descriptor.Catalog) (m : descriptor.Method)
    (it : request.Item) (i : Std.Usize) {a n cost} (prior : Slotted a n cost p)
    (lt : i.val < n) (size : KeyFits m) (inputs : ∀ x ∈ it.checks.val, CheckInput x)
    (named : ∀ n, it.address = some (.Concrete n) → Canonical n) (room : cost + 1 < UScalarTy.Usize.size) :
    Gives Eq (Pending.batch_destination p c m it i) (ItemDestination p c m it i) := by
  have slot : InSlot n (some i) := by simpa [InSlot] using lt
  have space := prior.queue.size
  have effect : ((some i : Option Std.Usize).getD FirstSlot).val < p.effects.val.length := by
    rw [prior.effects];exact lt
  unfold Pending.batch_destination ItemDestination
  cases address : it.address with
  | none =>
    dsimp only
    refine pick_iff (p := m.address ≠ none) (by cases m.address <;> simp [core.option.Option.is_some])
      (fun _ => ?_) (fun _ => ?_)
    · have inside : i.val < p.statuses.val.length := by rw [prior.statuses];exact lt
      simp only [alloc.string.String.deref,alloc.string.String.as_str,server.Status.invalid_argument,
        bind_ok,alloc.vec.Vec.index_mut_usize_eq,
        alloc.vec.Vec.deref_eq,Slice.index_mut_usize_of_lt _ _ inside]
      exact ret rfl
    refine known (empty _) (pick_iff decide_eq_true_iff (fun _ => ret rfl) (fun ne => ?_))
    obtain ⟨k,x,call,get,only⟩ := action ne
    simp only [alloc.vec.Vec.deref_eq,alloc.vec.Vec.index_usize_eq,call,get,bind_ok,only,exists_eq_left]
    have mem : x ∈ it.checks.val := ((only x).mpr rfl).mem
    exact known rfl (settle prior lt (destination p c m x.address _ _ _ size inputs effect (by omega))
      (fun _ h => h.keeps prior.queue slot inputs (inputs x mem).name))
  | some addr =>
    exact known rfl (settle prior lt (destination p c m addr _ _ _ size inputs effect (by omega))
      (fun _ h => h.keeps prior.queue slot inputs (fun n e => named n (address.trans (congrArg some e)))))

def DestinationTurn (c : descriptor.Catalog) (m : descriptor.Method) (i : Std.Usize)
    (it : request.Item) (p : Pending) :=
  Pick (p.statuses.val[i.val]? = some none)
    (fun out : Sum Pending Pending => ∃ q, ItemDestination p c m it i q ∧ out = .inl q)
    (· = .inl p)

def Destinations (c : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan)
    (p : Pending) :=
  Pass (DestinationTurn c m) (fun q => (· = q)) 0 plan.items.val p

theorem batch_destinations (c : descriptor.Catalog) (m : descriptor.Method)
    (plan : request.Plan) {a p cost} (start : Slotted a plan.items.val.length cost p)
    (size : KeyFits m) (inputs : ∀ it ∈ plan.items.val, ∀ x ∈ it.checks.val, CheckInput x)
    (named : ∀ it ∈ plan.items.val, ∀ n, it.address = some (.Concrete n) → Canonical n)
    (room : cost + plan.items.val.length < UScalarTy.Usize.size) :
    Gives Eq (Pending.batch_destinations p c m plan) (Destinations c m plan p) ∧
      ∀ q, Destinations c m plan p q → Slotted a plan.items.val.length (cost + plan.items.val.length) q := by
  let n := plan.items.val.length
  let inv := fun i (_ : List request.Item) w => Slotted a n (cost+i) w
  let body := fun x : Pending × Std.Usize => Pending.batch_destinations_loop.body c m plan x.1 x.2
  suffices law : PassLaw plan.items Prod.mk id body (DestinationTurn c m) (fun q => (· = q))
      inv (Slotted a n (cost+n)) by
    exact law.exact p start plan.items.bound
  constructor
  · intro w i last prior
    have stop : ¬ i < alloc.vec.Vec.len plan.items :=
      mt ShapeBound.below.mp (Nat.not_lt.mpr (Nat.le_of_eq last.symm))
    constructor
    · simp only [body,Pending.batch_destinations_loop.body,stop,ite_false]
      exact ret rfl
    rintro _ rfl
    unfold inv at prior;rw [last] at prior;exact prior
  intro w i j x xs atX inc prior
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atX
  have test : i < alloc.vec.Vec.len plan.items := ShapeBound.below.mpr lt
  have inside : i.val < w.statuses.val.length := by rw [prior.statuses];exact lt
  refine ⟨?_,?_,?_⟩
  · simp only [body,Pending.batch_destinations_loop.body,test,ite_true,
      ShapeBound.index_eq _ _ inside,ShapeBound.index_eq _ _ lt,eq,bind_ok,advance_known i j inc,
      DestinationTurn,List.getElem?_eq_getElem inside,Option.some.injEq,core.option.Option.is_none]
    refine pick_iff Option.isNone_iff_eq_none (fun _ => ?_) (fun _ => ret .more)
    exact bind_fact (item_destination w c m x i prior lt size (inputs x (List.mem_of_getElem? atX))
      (named x (List.mem_of_getElem? atX))       (by omega)) (fun _ _ => ret .more)
  · intro t step
    unfold inv
    rw [inc,← Nat.add_assoc]
    rcases step with ⟨_,q,h,same⟩ | ⟨_,same⟩
    · cases same;exact h.keeps prior lt (inputs x (List.mem_of_getElem? atX)) (named x (List.mem_of_getElem? atX))
    cases same;exact prior.more (Nat.le_succ _)
  · intro r step
    rcases step with ⟨_,_,_,bad⟩ | ⟨_,bad⟩ <;> cases bad

#print axioms batch_destinations
end AuthzProof.Enforcement
