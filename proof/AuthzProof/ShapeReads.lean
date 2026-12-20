module
public import AuthzProof.StandardReadsShape
public import AuthzProof.CombineReads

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

/-- The RPC name `n` spells operation `op` on resource `r`. The singular forms spell the noun.
    The list and batch forms spell the plural with its first letter capitalized (`Text::title`). -/
def Spells (r : descriptor.Resource) : descriptor.Standard → List Std.U8 → Prop
  | .Get, n => n = ascii "Get" ++ r.noun.val
  | .List, n => ∃ t, Titled r.plural.val t ∧ n = ascii "List" ++ t
  | .Create, n => n = ascii "Create" ++ r.noun.val
  | .Update, n => n = ascii "Update" ++ r.noun.val
  | .Delete, n => n = ascii "Delete" ++ r.noun.val
  | .BatchGet, n => ∃ t, Titled r.plural.val t ∧ n = ascii "BatchGet" ++ t
  | .BatchCreate, n => ∃ t, Titled r.plural.val t ∧ n = ascii "BatchCreate" ++ t
  | .BatchUpdate, n => ∃ t, Titled r.plural.val t ∧ n = ascii "BatchUpdate" ++ t
  | .BatchDelete, n => ∃ t, Titled r.plural.val t ∧ n = ascii "BatchDelete" ++ t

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

/-! ## Two names that the rules agree on -/

/-- The plural's title is unique, so a spelling through any title of it is the spelling through
    `Text::title`. -/
theorem titled_unique {raw a b : List Std.U8} (ha : Titled raw a) (hb : Titled raw b) : a = b := by
  cases raw with
  | nil => exact ha.trans hb.symm
  | cons x xs =>
    obtain ⟨y, rfl, cy⟩ := ha
    obtain ⟨z, hz, cz⟩ := hb
    have hyz : y = z := by
      by_cases h : 97 ≤ x.val ∧ x.val ≤ 122
      · rw [ite_eq_left h] at cy cz
        exact UScalar.val_inj (by omega)
      · rw [ite_eq_right h] at cy cz
        exact cy.trans cz.symm
    subst hyz
    rw [hz]

theorem spells_list_iff (r : descriptor.Resource) (t : name.Text)
    (tit : Titled r.plural.val t.val) (n : List Std.U8) :
    Spells r .List n ↔ n = ascii "List" ++ t.val := by
  constructor
  · rintro ⟨u, tu, rfl⟩
    rw [titled_unique tu tit]
  · intro h; exact ⟨t.val, tit, h⟩

theorem spells_batch_get_iff (r : descriptor.Resource) (t : name.Text)
    (tit : Titled r.plural.val t.val) (n : List Std.U8) :
    Spells r .BatchGet n ↔ n = ascii "BatchGet" ++ t.val := by
  constructor
  · rintro ⟨u, tu, rfl⟩
    rw [titled_unique tu tit]
  · intro h; exact ⟨t.val, tit, h⟩

theorem spells_batch_create_iff (r : descriptor.Resource) (t : name.Text)
    (tit : Titled r.plural.val t.val) (n : List Std.U8) :
    Spells r .BatchCreate n ↔ n = ascii "BatchCreate" ++ t.val := by
  constructor
  · rintro ⟨u, tu, rfl⟩
    rw [titled_unique tu tit]
  · intro h; exact ⟨t.val, tit, h⟩

theorem spells_batch_update_iff (r : descriptor.Resource) (t : name.Text)
    (tit : Titled r.plural.val t.val) (n : List Std.U8) :
    Spells r .BatchUpdate n ↔ n = ascii "BatchUpdate" ++ t.val := by
  constructor
  · rintro ⟨u, tu, rfl⟩
    rw [titled_unique tu tit]
  · intro h; exact ⟨t.val, tit, h⟩

theorem spells_batch_delete_iff (r : descriptor.Resource) (t : name.Text)
    (tit : Titled r.plural.val t.val) (n : List Std.U8) :
    Spells r .BatchDelete n ↔ n = ascii "BatchDelete" ++ t.val := by
  constructor
  · rintro ⟨u, tu, rfl⟩
    rw [titled_unique tu tit]
  · intro h; exact ⟨t.val, tit, h⟩

/-! ## One step of the scan: a name check, then the next -/

/-- A text built from a literal prefix and a noun, compared with the RPC name. The check
    continues with `K` on the answer. -/
theorem name_check {α : Type} (pre : Str) (noun rpc : name.Text) (K : Bool → Result α)
    (room : pre.bytes.val.length + noun.val.length < UScalarTy.Usize.size) :
    (name.Text.Insts.CoreConvertFromShared0Str.from pre >>= fun t =>
      name.Text.join t (Str.ofBytes []) noun >>= fun t1 =>
      name.Text.Insts.CoreCmpPartialEqText.eq rpc t1 >>= K) =
    K (decide (rpc.val = pre.bytes.val ++ noun.val)) := by
  have sep : (Str.ofBytes []).bytes.val = [] := rfl
  obtain ⟨out, run, val⟩ := AuthzProof.Text.join pre.bytes (Str.ofBytes []) noun
    (by rw [sep]; simpa using room)
  rw [textFrom]
  simp only [bind_ok]
  rw [run]
  simp only [bind_ok]
  rw [AuthzProof.textEquality]
  simp only [bind_ok]
  have hv : out.val = pre.bytes.val ++ noun.val := by rw [val, sep]; simp
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro rfl; exact hv
  · intro h; exact Slice.val_inj (h.trans hv.symm)

/-- One resource's turn: the if-chain of the nine checks, then the next index. -/
theorem body_chain (rpc : descriptor.schema.Rpc) (rs : Slice descriptor.Resource) (i : Std.Usize)
    (r : descriptor.Resource) (hat : rs.val[i.val]? = some r)
    (room : r.noun.val.length + 11 < UScalarTy.Usize.size ∧
      r.plural.val.length + 11 < UScalarTy.Usize.size) :
    ∃ (t3 : name.Text) (j : Std.Usize), Titled r.plural.val t3.val ∧ j.val = i.val + 1 ∧
      descriptor.register.read_shape_loop.body rpc rs i = .ok
        (if rpc.name.val = ascii "Get" ++ r.noun.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Get)) else
         if rpc.name.val = ascii "List" ++ t3.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.List)) else
         if rpc.name.val = ascii "Create" ++ r.noun.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Create)) else
         if rpc.name.val = ascii "Update" ++ r.noun.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Update)) else
         if rpc.name.val = ascii "Delete" ++ r.noun.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Delete)) else
         if rpc.name.val = ascii "BatchGet" ++ t3.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchGet)) else
         if rpc.name.val = ascii "BatchCreate" ++ t3.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchCreate)) else
         if rpc.name.val = ascii "BatchUpdate" ++ t3.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchUpdate)) else
         if rpc.name.val = ascii "BatchDelete" ++ t3.val then
            ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchDelete)) else
         ControlFlow.cont j) := by
  obtain ⟨t3, ht3, tit, tlen⟩ := title_exact r.plural
  have lt : i.val < rs.val.length := (List.getElem?_eq_some_iff.mp hat).1
  have bound := rs.bound
  have jroom : i.val + 1 < UScalarTy.Usize.size := by omega
  refine ⟨t3, ⟨i.val + 1, jroom⟩, tit, rfl, ?_⟩
  have idx : Slice.index_usize rs i = .ok r := index_known hat
  have adv : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok (⟨i.val + 1, jroom⟩ : Std.Usize) :=
    advance_known i ⟨i.val + 1, jroom⟩ rfl
  have pg : (Str.ofBytes [71, 101, 116]).bytes.val = ascii "Get" := rfl
  have pl : (Str.ofBytes [76, 105, 115, 116]).bytes.val = ascii "List" := rfl
  have pc : (Str.ofBytes [67, 114, 101, 97, 116, 101]).bytes.val = ascii "Create" := rfl
  have pu : (Str.ofBytes [85, 112, 100, 97, 116, 101]).bytes.val = ascii "Update" := rfl
  have pd : (Str.ofBytes [68, 101, 108, 101, 116, 101]).bytes.val = ascii "Delete" := rfl
  have pbg : (Str.ofBytes [66, 97, 116, 99, 104, 71, 101, 116]).bytes.val = ascii "BatchGet" := rfl
  have pbc : (Str.ofBytes [66, 97, 116, 99, 104, 67, 114, 101, 97, 116, 101]).bytes.val
      = ascii "BatchCreate" := rfl
  have pbu : (Str.ofBytes [66, 97, 116, 99, 104, 85, 112, 100, 97, 116, 101]).bytes.val
      = ascii "BatchUpdate" := rfl
  have pbd : (Str.ofBytes [66, 97, 116, 99, 104, 68, 101, 108, 101, 116, 101]).bytes.val
      = ascii "BatchDelete" := rfl
  unfold descriptor.register.read_shape_loop.body
  rw [ite_eq_left (show i < Slice.len rs from lt)]
  rw [idx]
  simp only [bind_ok]
  rw [name_check _ _ _ _ (by have : (Str.ofBytes [71, 101, 116]).bytes.val.length = 3 := rfl; omega)]
  simp only [decide_eq_true_eq, pg]
  rw [ht3]
  simp only [bind_ok]
  rw [name_check _ _ _ _ (by have : (Str.ofBytes [76, 105, 115, 116]).bytes.val.length = 4 := rfl; omega)]
  simp only [decide_eq_true_eq, pl]
  rw [name_check _ _ _ _ (by have : (Str.ofBytes [67, 114, 101, 97, 116, 101]).bytes.val.length = 6 := rfl; omega)]
  simp only [decide_eq_true_eq, pc]
  rw [name_check _ _ _ _ (by have : (Str.ofBytes [85, 112, 100, 97, 116, 101]).bytes.val.length = 6 := rfl; omega)]
  simp only [decide_eq_true_eq, pu]
  rw [name_check _ _ _ _ (by have : (Str.ofBytes [68, 101, 108, 101, 116, 101]).bytes.val.length = 6 := rfl; omega)]
  simp only [decide_eq_true_eq, pd]
  rw [name_check _ _ _ _ (by have : (Str.ofBytes [66, 97, 116, 99, 104, 71, 101, 116]).bytes.val.length = 8 := rfl; omega)]
  simp only [decide_eq_true_eq, pbg]
  rw [name_check _ _ _ _ (by have : (Str.ofBytes [66, 97, 116, 99, 104, 67, 114, 101, 97, 116, 101]).bytes.val.length = 11 := rfl; omega)]
  simp only [decide_eq_true_eq, pbc]
  rw [name_check _ _ _ _ (by have : (Str.ofBytes [66, 97, 116, 99, 104, 85, 112, 100, 97, 116, 101]).bytes.val.length = 11 := rfl; omega)]
  simp only [decide_eq_true_eq, pbu]
  rw [name_check _ _ _ _ (by have : (Str.ofBytes [66, 97, 116, 99, 104, 68, 101, 108, 101, 116, 101]).bytes.val.length = 11 := rfl; omega)]
  simp only [decide_eq_true_eq, pbd]
  rw [adv]
  simp only [bind_ok]
  repeat' (first | rfl | split)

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
    `ShapeFrom`. The room hypotheses bound every resource's text so each title and join fits. -/
theorem shape_from (rpc : descriptor.schema.Rpc) (rs : Slice descriptor.Resource)
    (room : ∀ r ∈ rs.val, r.noun.val.length + 11 < UScalarTy.Usize.size ∧
      r.plural.val.length + 11 < UScalarTy.Usize.size) :
    ∀ (xs : List descriptor.Resource) (i : Std.Usize) (fuel : Nat),
      i.val + xs.length = rs.val.length → rs.val.drop i.val = xs → xs.length < fuel →
      Gives Eq (iterate (descriptor.register.read_shape_loop.body rpc rs) fuel i)
        (ShapeFrom rpc.name.val xs i.val) := by
  intro xs
  induction xs with
  | nil =>
    intro i fuel len _ bound
    cases fuel with
    | zero => exact absurd bound (Nat.not_lt_zero _)
    | succ fuel =>
      have eq : i.val = rs.val.length := by simpa using len
      have no : ¬ (i < Slice.len rs) := fun h => by
        have h' : i.val < rs.val.length := h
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
      obtain ⟨t3, j, tit, hj, hbody⟩ := body_chain rpc rs i r hat (room r mem)
      have sp1 : Spells r .Get rpc.name.val ↔ rpc.name.val = ascii "Get" ++ r.noun.val := Iff.rfl
      have sp2 : Spells r .List rpc.name.val ↔ rpc.name.val = ascii "List" ++ t3.val :=
        spells_list_iff r t3 tit rpc.name.val
      have sp3 : Spells r .Create rpc.name.val ↔ rpc.name.val = ascii "Create" ++ r.noun.val := Iff.rfl
      have sp4 : Spells r .Update rpc.name.val ↔ rpc.name.val = ascii "Update" ++ r.noun.val := Iff.rfl
      have sp5 : Spells r .Delete rpc.name.val ↔ rpc.name.val = ascii "Delete" ++ r.noun.val := Iff.rfl
      have sp6 : Spells r .BatchGet rpc.name.val ↔ rpc.name.val = ascii "BatchGet" ++ t3.val :=
        spells_batch_get_iff r t3 tit rpc.name.val
      have sp7 : Spells r .BatchCreate rpc.name.val ↔ rpc.name.val = ascii "BatchCreate" ++ t3.val :=
        spells_batch_create_iff r t3 tit rpc.name.val
      have sp8 : Spells r .BatchUpdate rpc.name.val ↔ rpc.name.val = ascii "BatchUpdate" ++ t3.val :=
        spells_batch_update_iff r t3 tit rpc.name.val
      have sp9 : Spells r .BatchDelete rpc.name.val ↔ rpc.name.val = ascii "BatchDelete" ++ t3.val :=
        spells_batch_delete_iff r t3 tit rpc.name.val
      by_cases h1 : rpc.name.val = ascii "Get" ++ r.noun.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Get))) := by
          rw [hbody, ite_eq_left h1]
        have fst : First r rpc.name.val descriptor.Standard.Get :=
          ⟨(sp1).mpr h1, fun op' => match op' with | descriptor.Standard.Get => fun hr => absurd hr (by decide) | descriptor.Standard.List => fun hr => absurd hr (by decide) | descriptor.Standard.Create => fun hr => absurd hr (by decide) | descriptor.Standard.Update => fun hr => absurd hr (by decide) | descriptor.Standard.Delete => fun hr => absurd hr (by decide) | descriptor.Standard.BatchGet => fun hr => absurd hr (by decide) | descriptor.Standard.BatchCreate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchUpdate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchDelete => fun hr => absurd hr (by decide)⟩
        exact ⟨_, _, iterate_done hv, rfl, fun b => shape_hit fst b⟩
      by_cases h2 : rpc.name.val = ascii "List" ++ t3.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.List))) := by
          rw [hbody, ite_eq_right h1, ite_eq_left h2]
        have fst : First r rpc.name.val descriptor.Standard.List :=
          ⟨(sp2).mpr h2, fun op' => match op' with | descriptor.Standard.Get => fun _ s => h1 (sp1.mp s) | descriptor.Standard.List => fun hr => absurd hr (by decide) | descriptor.Standard.Create => fun hr => absurd hr (by decide) | descriptor.Standard.Update => fun hr => absurd hr (by decide) | descriptor.Standard.Delete => fun hr => absurd hr (by decide) | descriptor.Standard.BatchGet => fun hr => absurd hr (by decide) | descriptor.Standard.BatchCreate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchUpdate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchDelete => fun hr => absurd hr (by decide)⟩
        exact ⟨_, _, iterate_done hv, rfl, fun b => shape_hit fst b⟩
      by_cases h3 : rpc.name.val = ascii "Create" ++ r.noun.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Create))) := by
          rw [hbody, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        have fst : First r rpc.name.val descriptor.Standard.Create :=
          ⟨(sp3).mpr h3, fun op' => match op' with | descriptor.Standard.Get => fun _ s => h1 (sp1.mp s) | descriptor.Standard.List => fun _ s => h2 (sp2.mp s) | descriptor.Standard.Create => fun hr => absurd hr (by decide) | descriptor.Standard.Update => fun hr => absurd hr (by decide) | descriptor.Standard.Delete => fun hr => absurd hr (by decide) | descriptor.Standard.BatchGet => fun hr => absurd hr (by decide) | descriptor.Standard.BatchCreate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchUpdate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchDelete => fun hr => absurd hr (by decide)⟩
        exact ⟨_, _, iterate_done hv, rfl, fun b => shape_hit fst b⟩
      by_cases h4 : rpc.name.val = ascii "Update" ++ r.noun.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Update))) := by
          rw [hbody, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
        have fst : First r rpc.name.val descriptor.Standard.Update :=
          ⟨(sp4).mpr h4, fun op' => match op' with | descriptor.Standard.Get => fun _ s => h1 (sp1.mp s) | descriptor.Standard.List => fun _ s => h2 (sp2.mp s) | descriptor.Standard.Create => fun _ s => h3 (sp3.mp s) | descriptor.Standard.Update => fun hr => absurd hr (by decide) | descriptor.Standard.Delete => fun hr => absurd hr (by decide) | descriptor.Standard.BatchGet => fun hr => absurd hr (by decide) | descriptor.Standard.BatchCreate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchUpdate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchDelete => fun hr => absurd hr (by decide)⟩
        exact ⟨_, _, iterate_done hv, rfl, fun b => shape_hit fst b⟩
      by_cases h5 : rpc.name.val = ascii "Delete" ++ r.noun.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.Delete))) := by
          rw [hbody, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
        have fst : First r rpc.name.val descriptor.Standard.Delete :=
          ⟨(sp5).mpr h5, fun op' => match op' with | descriptor.Standard.Get => fun _ s => h1 (sp1.mp s) | descriptor.Standard.List => fun _ s => h2 (sp2.mp s) | descriptor.Standard.Create => fun _ s => h3 (sp3.mp s) | descriptor.Standard.Update => fun _ s => h4 (sp4.mp s) | descriptor.Standard.Delete => fun hr => absurd hr (by decide) | descriptor.Standard.BatchGet => fun hr => absurd hr (by decide) | descriptor.Standard.BatchCreate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchUpdate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchDelete => fun hr => absurd hr (by decide)⟩
        exact ⟨_, _, iterate_done hv, rfl, fun b => shape_hit fst b⟩
      by_cases h6 : rpc.name.val = ascii "BatchGet" ++ t3.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchGet))) := by
          rw [hbody, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]
        have fst : First r rpc.name.val descriptor.Standard.BatchGet :=
          ⟨(sp6).mpr h6, fun op' => match op' with | descriptor.Standard.Get => fun _ s => h1 (sp1.mp s) | descriptor.Standard.List => fun _ s => h2 (sp2.mp s) | descriptor.Standard.Create => fun _ s => h3 (sp3.mp s) | descriptor.Standard.Update => fun _ s => h4 (sp4.mp s) | descriptor.Standard.Delete => fun _ s => h5 (sp5.mp s) | descriptor.Standard.BatchGet => fun hr => absurd hr (by decide) | descriptor.Standard.BatchCreate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchUpdate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchDelete => fun hr => absurd hr (by decide)⟩
        exact ⟨_, _, iterate_done hv, rfl, fun b => shape_hit fst b⟩
      by_cases h7 : rpc.name.val = ascii "BatchCreate" ++ t3.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchCreate))) := by
          rw [hbody, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left h7]
        have fst : First r rpc.name.val descriptor.Standard.BatchCreate :=
          ⟨(sp7).mpr h7, fun op' => match op' with | descriptor.Standard.Get => fun _ s => h1 (sp1.mp s) | descriptor.Standard.List => fun _ s => h2 (sp2.mp s) | descriptor.Standard.Create => fun _ s => h3 (sp3.mp s) | descriptor.Standard.Update => fun _ s => h4 (sp4.mp s) | descriptor.Standard.Delete => fun _ s => h5 (sp5.mp s) | descriptor.Standard.BatchGet => fun _ s => h6 (sp6.mp s) | descriptor.Standard.BatchCreate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchUpdate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchDelete => fun hr => absurd hr (by decide)⟩
        exact ⟨_, _, iterate_done hv, rfl, fun b => shape_hit fst b⟩
      by_cases h8 : rpc.name.val = ascii "BatchUpdate" ++ t3.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchUpdate))) := by
          rw [hbody, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_left h8]
        have fst : First r rpc.name.val descriptor.Standard.BatchUpdate :=
          ⟨(sp8).mpr h8, fun op' => match op' with | descriptor.Standard.Get => fun _ s => h1 (sp1.mp s) | descriptor.Standard.List => fun _ s => h2 (sp2.mp s) | descriptor.Standard.Create => fun _ s => h3 (sp3.mp s) | descriptor.Standard.Update => fun _ s => h4 (sp4.mp s) | descriptor.Standard.Delete => fun _ s => h5 (sp5.mp s) | descriptor.Standard.BatchGet => fun _ s => h6 (sp6.mp s) | descriptor.Standard.BatchCreate => fun _ s => h7 (sp7.mp s) | descriptor.Standard.BatchUpdate => fun hr => absurd hr (by decide) | descriptor.Standard.BatchDelete => fun hr => absurd hr (by decide)⟩
        exact ⟨_, _, iterate_done hv, rfl, fun b => shape_hit fst b⟩
      by_cases h9 : rpc.name.val = ascii "BatchDelete" ++ t3.val
      · have hv : descriptor.register.read_shape_loop.body rpc rs i = .ok (ControlFlow.done (core.result.Result.Ok (i, descriptor.Standard.BatchDelete))) := by
          rw [hbody, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_left h9]
        have fst : First r rpc.name.val descriptor.Standard.BatchDelete :=
          ⟨(sp9).mpr h9, fun op' => match op' with | descriptor.Standard.Get => fun _ s => h1 (sp1.mp s) | descriptor.Standard.List => fun _ s => h2 (sp2.mp s) | descriptor.Standard.Create => fun _ s => h3 (sp3.mp s) | descriptor.Standard.Update => fun _ s => h4 (sp4.mp s) | descriptor.Standard.Delete => fun _ s => h5 (sp5.mp s) | descriptor.Standard.BatchGet => fun _ s => h6 (sp6.mp s) | descriptor.Standard.BatchCreate => fun _ s => h7 (sp7.mp s) | descriptor.Standard.BatchUpdate => fun _ s => h8 (sp8.mp s) | descriptor.Standard.BatchDelete => fun hr => absurd hr (by decide)⟩
        exact ⟨_, _, iterate_done hv, rfl, fun b => shape_hit fst b⟩
      have sil : Silent r rpc.name.val := fun op => match op with | descriptor.Standard.Get => fun s => h1 (sp1.mp s) | descriptor.Standard.List => fun s => h2 (sp2.mp s) | descriptor.Standard.Create => fun s => h3 (sp3.mp s) | descriptor.Standard.Update => fun s => h4 (sp4.mp s) | descriptor.Standard.Delete => fun s => h5 (sp5.mp s) | descriptor.Standard.BatchGet => fun s => h6 (sp6.mp s) | descriptor.Standard.BatchCreate => fun s => h7 (sp7.mp s) | descriptor.Standard.BatchUpdate => fun s => h8 (sp8.mp s) | descriptor.Standard.BatchDelete => fun s => h9 (sp9.mp s)
      have hc : descriptor.register.read_shape_loop.body rpc rs i = .ok (ControlFlow.cont j) := by
        rw [hbody, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9]
      rw [iterate_step hc]
      have dd : rs.val.drop j.val = xs := by
        have h := List.drop_eq_getElem_cons lt
        rw [hdrop] at h
        rw [hj]
        exact (List.cons.inj h).2.symm
      obtain ⟨c, b, e, v, q⟩ := ih j fuel (by omega) dd (by omega)
      have hq : ∀ b', ShapeFrom rpc.name.val xs j.val b' ↔ ShapeFrom rpc.name.val xs (i.val + 1) b' :=
        fun b' => by rw [hj]
      exact ⟨c, b, e, v, fun b' => (shape_silent sil b').trans ((hq b').symm.trans (q b'))⟩

/-- The shape of an RPC name over the whole resource list, as `read_shape` returns it. The driver
    starts at index zero with `Usize.size - 0` fuel, which is more than the list length. -/
theorem read_shape_gives (rpc : descriptor.schema.Rpc) (rs : Slice descriptor.Resource)
    (room : ∀ r ∈ rs.val, r.noun.val.length + 11 < UScalarTy.Usize.size ∧
      r.plural.val.length + 11 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.register.read_shape rpc rs) (ShapeFrom rpc.name.val rs.val 0) := by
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
