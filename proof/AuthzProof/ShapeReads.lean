module
public import AuthzProof.StandardReadsShape
public import AuthzProof.CombineReads
public import AuthzProof.GuardReads

/-! The shape of an RPC name: which resource it acts on, and how.

    `read_shape` scans the resources in order. For each one it tries nine spellings in a fixed
    order. The first spelling the RPC name matches decides the answer. If no resource is matched,
    the answer is `InvalidMethodShape`. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

/-- The operations, in the order `read_shape` tries them for each resource. -/
def rank : descriptor.Standard → Nat
  | .Get => 0
  | .List => 1
  | .Create => 2
  | .Update => 3
  | .Delete => 4
  | .BatchGet => 5
  | .BatchCreate => 6
  | .BatchUpdate => 7
  | .BatchDelete => 8

/-- The RPC name matches a noun for singular verbs, a plural for List
    and batch verbs. Neither an empty noun nor partial spelling is a match. -/
def Spells (r : descriptor.Resource) : descriptor.Standard → List Std.U8 → Prop
  | .Get, n => Spelling n pb%"Get" r.noun
  | .List, n => Spelling n pb%"List" r.plural
  | .Create, n => Spelling n pb%"Create" r.noun
  | .Update, n => Spelling n pb%"Update" r.noun
  | .Delete, n => Spelling n pb%"Delete" r.noun
  | .BatchGet, n => Spelling n pb%"BatchGet" r.plural
  | .BatchCreate, n => Spelling n pb%"BatchCreate" r.plural
  | .BatchUpdate, n => Spelling n pb%"BatchUpdate" r.plural
  | .BatchDelete, n => Spelling n pb%"BatchDelete" r.plural

/-- The operation `n` takes on `r` when `r` is the first resource it names: the earliest
    operation in reading order that it spells. -/
def First (r : descriptor.Resource) (n : List Std.U8) (op : descriptor.Standard) : Prop :=
  Spells r op n ∧ ∀ op', rank op' < rank op → ¬ Spells r op' n

/-- `n` spells none of the operations on `r`. -/
def Silent (r : descriptor.Resource) (n : List Std.U8) : Prop := ∀ op, ¬ Spells r op n

/-- The answer of a scan that starts at index `k` over `rs`. A resource that `n` spells ends the
    scan with its index and operation. A resource that `n` does not spell moves the scan on.
    Running out of resources is `InvalidMethodShape`. -/
def ShapeFrom (n : List Std.U8) : List descriptor.Resource → Nat →
    Ans (Std.Usize × descriptor.Standard) → Prop
  | [], _, o => o = .Err .InvalidMethodShape
  | r :: rs, k, o =>
      (∃ (i : Std.Usize) (op : descriptor.Standard), i.val = k ∧ First r n op ∧ o = .Ok (i, op)) ∨
        (Silent r n ∧ ShapeFrom n rs (k + 1) o)

open scoped Classical

theorem body_chain (rpc : descriptor.schema.Rpc) (rs : Slice descriptor.Resource) (i : Std.Usize)
    (r : descriptor.Resource) (hat : rs.val[i.val]? = some r)
    (room : r.noun.bytes.val.length + 11 < UScalarTy.Usize.size ∧
      r.plural.bytes.val.length + 11 < UScalarTy.Usize.size) :
    ∃ j : Std.Usize, j.val = i.val + 1 ∧
      descriptor.register.read_shape_loop.body rpc rs i = .ok
        (if Spells r .Get rpc.name.bytes.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Get)) else
         if Spells r .List rpc.name.bytes.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.List)) else
         if Spells r .Create rpc.name.bytes.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Create)) else
         if Spells r .Update rpc.name.bytes.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Update)) else
         if Spells r .Delete rpc.name.bytes.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Delete)) else
         if Spells r .BatchGet rpc.name.bytes.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchGet)) else
         if Spells r .BatchCreate rpc.name.bytes.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchCreate)) else
         if Spells r .BatchUpdate rpc.name.bytes.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchUpdate)) else
         if Spells r .BatchDelete rpc.name.bytes.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchDelete)) else
         ControlFlow.cont j) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hat
  let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt rs.bound⟩
  refine ⟨j,rfl,?_⟩
  have idx : Slice.index_usize rs i = .ok r := by rw [Slice.index_usize_of_lt rs i lt,eq]
  have test0 := spells_exact rpc.name pb%"Get" r.noun
    (by change 3 + _ < _; omega)
  have test1 := spells_exact rpc.name pb%"List" r.plural
    (by change 4 + _ < _; omega)
  have test2 := spells_exact rpc.name pb%"Create" r.noun
    (by change 6 + _ < _; omega)
  have test3 := spells_exact rpc.name pb%"Update" r.noun
    (by change 6 + _ < _; omega)
  have test4 := spells_exact rpc.name pb%"Delete" r.noun
    (by change 6 + _ < _; omega)
  have test5 := spells_exact rpc.name pb%"BatchGet" r.plural
    (by change 8 + _ < _; omega)
  have test6 := spells_exact rpc.name pb%"BatchCreate" r.plural
    (by change 11 + _ < _; omega)
  have test7 := spells_exact rpc.name pb%"BatchUpdate" r.plural
    (by change 11 + _ < _; omega)
  have test8 := spells_exact rpc.name pb%"BatchDelete" r.plural
    (by change 11 + _ < _; omega)
  simp only [descriptor.register.read_shape_loop.body,ite_eq_left (show i < Slice.len rs from ShapeBound.below.mpr lt),
    idx,bind_ok,alloc.string.String.deref,alloc.string.String.as_str,advance_known i j rfl,
    test0,test1,test2,test3,test4,test5,test6,test7,test8,Spells]
  repeat' first | rfl | split
  all_goals grind

/-! ## Facts about the scan -/

/-- Equal ranks are the same operation. -/
theorem rank_injective {a b : descriptor.Standard} (h : rank a = rank b) : a = b := by
  cases a <;> cases b <;> first | rfl | simp_all [rank]

/-- A name spells at most one operation on a resource, so `First` is the spelling itself. -/
theorem first_unique {r : descriptor.Resource} {n : List Std.U8} {a b : descriptor.Standard}
    (ha : First r n a) (hb : First r n b) : a = b := by
  rcases Nat.lt_trichotomy (rank a) (rank b) with h | h | h
  · exact absurd ha.1 (hb.2 a h)
  · exact rank_injective h
  · exact absurd hb.1 (ha.2 b h)

/-- A scan that reaches a resource the name spells ends there with that operation. -/
theorem shape_hit {r : descriptor.Resource} {n : List Std.U8} {op : descriptor.Standard}
    {xs : List descriptor.Resource} {i : Std.Usize} (fst : First r n op)
    (b : Ans (Std.Usize × descriptor.Standard)) :
    ShapeFrom n (r :: xs) i.val b ↔ b = .Ok (i, op) := by
  unfold ShapeFrom
  constructor
  · rintro (⟨i', op', hv, hf, rfl⟩ | ⟨sil, _⟩)
    · have hi : i' = i := UScalar.val_inj hv
      have ho : op' = op := first_unique hf fst
      rw [hi, ho]
    · exact absurd fst.1 (sil op)
  · rintro rfl
    exact Or.inl ⟨i, op, rfl, fst, rfl⟩

/-- A scan past a resource that the name spells nothing about moves on by one index. -/
theorem shape_silent {r : descriptor.Resource} {n : List Std.U8} {xs : List descriptor.Resource}
    {i : Std.Usize} (sil : Silent r n) (b : Ans (Std.Usize × descriptor.Standard)) :
    ShapeFrom n (r :: xs) i.val b ↔ ShapeFrom n xs (i.val + 1) b := by
  have cons : ShapeFrom n (r :: xs) i.val b ↔
      (∃ (i' : Std.Usize) (op : descriptor.Standard), i'.val = i.val ∧ First r n op ∧ b = .Ok (i', op)) ∨
        (Silent r n ∧ ShapeFrom n xs (i.val + 1) b) := Iff.rfl
  rw [cons]
  constructor
  · rintro (⟨i', op', _, hf, _⟩ | ⟨_, h⟩)
    · exact absurd hf.1 (sil op')
    · exact h
  · intro h
    exact Or.inr ⟨sil, h⟩

/-- The scan from index `i` over the suffix `xs` of `rs`, with enough fuel, gives exactly
    `ShapeFrom`. The room hypotheses bound every resource's text so each verb plus suffix length fits. -/
theorem shape_from (rpc : descriptor.schema.Rpc) (rs : Slice descriptor.Resource)
    (room : ∀ r ∈ rs.val, r.noun.bytes.val.length + 11 < UScalarTy.Usize.size ∧
      r.plural.bytes.val.length + 11 < UScalarTy.Usize.size) :
    ∀ (xs : List descriptor.Resource) (i : Std.Usize) (fuel : Nat),
      i.val + xs.length = rs.val.length → rs.val.drop i.val = xs → xs.length < fuel →
      Gives Eq (iterate (descriptor.register.read_shape_loop.body rpc rs) fuel i)
        (ShapeFrom rpc.name.bytes.val xs i.val) := by
  intro xs
  induction xs with
  | nil =>
    intro i fuel len _ bound
    cases fuel with
    | zero => exact absurd bound (Nat.not_lt_zero _)
    | succ fuel =>
      have eq : i.val = rs.val.length := by simpa using len
      have no : ¬ (i < Slice.len rs) := fun h => by
        have h' : i.val < rs.val.length := ShapeBound.below.mp h
        omega
      have out : descriptor.register.read_shape_loop.body rpc rs i =
          .ok (ControlFlow.done (core.result.Result.Err descriptor.RegistrationError.InvalidMethodShape)) := by
        unfold descriptor.register.read_shape_loop.body
        rw [ite_eq_right no]
      exact ⟨_, _, iterate_done out, rfl, fun b => Iff.rfl⟩
  | cons r xs ih =>
    intro i fuel len hdrop bound
    simp only [List.length_cons] at len bound
    cases fuel with
    | zero => exact absurd bound (Nat.not_lt_zero _)
    | succ fuel =>
      have lt : i.val < rs.val.length := by omega
      have hat : rs.val[i.val]? = some r := by
        have h := List.drop_eq_getElem_cons lt
        rw [hdrop] at h
        rw [List.getElem?_eq_getElem lt, ← (List.cons.inj h).1]
      have mem : r ∈ rs.val := List.mem_of_getElem? hat
      obtain ⟨j,hj,hbody⟩ := body_chain rpc rs i r hat (room r mem)
      by_cases h0 : Spells r .Get rpc.name.bytes.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (.done (.Ok (i,.Get))) := by
          rw [hbody,ite_eq_left h0]
        have hit : First r rpc.name.bytes.val .Get := by
          refine ⟨h0,fun op less => ?_⟩
          cases op <;> first | assumption | exact absurd less (by decide)
        exact ⟨_,_,iterate_done hv,rfl,fun b => shape_hit hit b⟩
      by_cases h1 : Spells r .List rpc.name.bytes.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (.done (.Ok (i,.List))) := by
          rw [hbody,ite_eq_right h0,ite_eq_left h1]
        have hit : First r rpc.name.bytes.val .List := by
          refine ⟨h1,fun op less => ?_⟩
          cases op <;> first | assumption | exact absurd less (by decide)
        exact ⟨_,_,iterate_done hv,rfl,fun b => shape_hit hit b⟩
      by_cases h2 : Spells r .Create rpc.name.bytes.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (.done (.Ok (i,.Create))) := by
          rw [hbody,ite_eq_right h0,ite_eq_right h1,ite_eq_left h2]
        have hit : First r rpc.name.bytes.val .Create := by
          refine ⟨h2,fun op less => ?_⟩
          cases op <;> first | assumption | exact absurd less (by decide)
        exact ⟨_,_,iterate_done hv,rfl,fun b => shape_hit hit b⟩
      by_cases h3 : Spells r .Update rpc.name.bytes.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (.done (.Ok (i,.Update))) := by
          rw [hbody,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_left h3]
        have hit : First r rpc.name.bytes.val .Update := by
          refine ⟨h3,fun op less => ?_⟩
          cases op <;> first | assumption | exact absurd less (by decide)
        exact ⟨_,_,iterate_done hv,rfl,fun b => shape_hit hit b⟩
      by_cases h4 : Spells r .Delete rpc.name.bytes.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (.done (.Ok (i,.Delete))) := by
          rw [hbody,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_left h4]
        have hit : First r rpc.name.bytes.val .Delete := by
          refine ⟨h4,fun op less => ?_⟩
          cases op <;> first | assumption | exact absurd less (by decide)
        exact ⟨_,_,iterate_done hv,rfl,fun b => shape_hit hit b⟩
      by_cases h5 : Spells r .BatchGet rpc.name.bytes.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (.done (.Ok (i,.BatchGet))) := by
          rw [hbody,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_left h5]
        have hit : First r rpc.name.bytes.val .BatchGet := by
          refine ⟨h5,fun op less => ?_⟩
          cases op <;> first | assumption | exact absurd less (by decide)
        exact ⟨_,_,iterate_done hv,rfl,fun b => shape_hit hit b⟩
      by_cases h6 : Spells r .BatchCreate rpc.name.bytes.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (.done (.Ok (i,.BatchCreate))) := by
          rw [hbody,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_left h6]
        have hit : First r rpc.name.bytes.val .BatchCreate := by
          refine ⟨h6,fun op less => ?_⟩
          cases op <;> first | assumption | exact absurd less (by decide)
        exact ⟨_,_,iterate_done hv,rfl,fun b => shape_hit hit b⟩
      by_cases h7 : Spells r .BatchUpdate rpc.name.bytes.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (.done (.Ok (i,.BatchUpdate))) := by
          rw [hbody,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6,ite_eq_left h7]
        have hit : First r rpc.name.bytes.val .BatchUpdate := by
          refine ⟨h7,fun op less => ?_⟩
          cases op <;> first | assumption | exact absurd less (by decide)
        exact ⟨_,_,iterate_done hv,rfl,fun b => shape_hit hit b⟩
      by_cases h8 : Spells r .BatchDelete rpc.name.bytes.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (.done (.Ok (i,.BatchDelete))) := by
          rw [hbody,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6,ite_eq_right h7,ite_eq_left h8]
        have hit : First r rpc.name.bytes.val .BatchDelete := by
          refine ⟨h8,fun op less => ?_⟩
          cases op <;> first | assumption | exact absurd less (by decide)
        exact ⟨_,_,iterate_done hv,rfl,fun b => shape_hit hit b⟩
      have sil : Silent r rpc.name.bytes.val := by intro op; cases op <;> assumption
      have hc : descriptor.register.read_shape_loop.body rpc rs i = .ok (ControlFlow.cont j) := by
        rw [hbody,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,
            ite_eq_right h5,ite_eq_right h6,ite_eq_right h7,ite_eq_right h8]
      rw [iterate_step hc]
      have dd : rs.val.drop j.val = xs := by
        have h := List.drop_eq_getElem_cons lt
        rw [hdrop] at h
        rw [hj]
        exact (List.cons.inj h).2.symm
      obtain ⟨c, b, e, v, q⟩ := ih j fuel (by omega) dd (by omega)
      have hq : ∀ b', ShapeFrom rpc.name.bytes.val xs j.val b' ↔ ShapeFrom rpc.name.bytes.val xs (i.val + 1) b' :=
        fun b' => by rw [hj]
      exact ⟨c, b, e, v, fun b' => (shape_silent sil b').trans ((hq b').symm.trans (q b'))⟩

/-- The shape of an RPC name over the whole resource list, as `read_shape` returns it. The driver
    starts at index zero with `Usize.size - 0` fuel, which is more than the list length. -/
theorem read_shape_gives (rpc : descriptor.schema.Rpc) (rs : Slice descriptor.Resource)
    (room : ∀ r ∈ rs.val, r.noun.bytes.val.length + 11 < UScalarTy.Usize.size ∧
      r.plural.bytes.val.length + 11 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.register.read_shape rpc rs) (ShapeFrom rpc.name.bytes.val rs.val 0) := by
  have bound := rs.bound
  have drop0 : rs.val.drop (⟨0, by decide⟩ : Std.Usize).val = rs.val := by simp
  have len0 : (⟨0, by decide⟩ : Std.Usize).val + rs.val.length = rs.val.length := by simp
  exact shape_from rpc rs room rs.val (⟨0, by decide⟩ : Std.Usize) (UScalarTy.Usize.size - 0)
    len0 drop0 (by simp; omega)

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.shape_from
#print axioms AuthzProof.SchemaRules.first_unique
#print axioms AuthzProof.SchemaRules.body_chain
#print axioms AuthzProof.SchemaRules.read_shape_gives
