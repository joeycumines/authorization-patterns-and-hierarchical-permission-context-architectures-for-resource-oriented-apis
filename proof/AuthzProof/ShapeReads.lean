module
public import AuthzProof.StandardReadsShape
public import AuthzProof.CombineReads
public import AuthzProof.GuardReads

/-! §4.2. The standard operation an RPC's name says it performs on a resource. Nine spellings are tried in a fixed order and the
    first match decides. Two resources of one package can answer to the same name, so a name alone does not pick the resource. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

/-- The operations, in the order `named_operation` tries them. -/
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

/-- The operation `n` takes on `r`: the earliest in reading order that it spells. -/
def First (r : descriptor.Resource) (n : List Std.U8) (op : descriptor.Standard) : Prop :=
  Spells r op n ∧ ∀ op', rank op' < rank op → ¬ Spells r op' n

/-- `n` spells none of the operations on `r`. -/
def Silent (r : descriptor.Resource) (n : List Std.U8) : Prop := ∀ op, ¬ Spells r op n

/-- Equal ranks are the same operation. -/
theorem rank_injective {a b : descriptor.Standard} (h : rank a = rank b) : a = b := by
  cases a <;> cases b <;> first | rfl | simp_all [rank]

/-- A name takes at most one operation on a resource. -/
theorem first_unique {r : descriptor.Resource} {n : List Std.U8} {a b : descriptor.Standard}
    (ha : First r n a) (hb : First r n b) : a = b := by
  rcases Nat.lt_trichotomy (rank a) (rank b) with h | h | h
  · exact absurd ha.1 (hb.2 a h)
  · exact rank_injective h
  · exact absurd hb.1 (ha.2 b h)

/-- What a name does to a resource, if anything. -/
def Performs (r : descriptor.Resource) (n : List Std.U8) : Option descriptor.Standard → Prop
  | some op => First r n op
  | none => Silent r n

/-- Room to spell every verb before the resource's nouns. -/
def NameRoom (r : descriptor.Resource) : Prop :=
  r.noun.bytes.val.length + 11 < UScalarTy.Usize.size ∧ r.plural.bytes.val.length + 11 < UScalarTy.Usize.size

theorem silent_or_first (r : descriptor.Resource) (n : List Std.U8) : Silent r n ∨ ∃ op, First r n op := by
  classical
  by_cases quiet : Silent r n
  · exact .inl quiet
  suffices least : ∀ k op, rank op = k → Spells r op n → ∃ op, First r n op by
    obtain ⟨op,h⟩ := Classical.not_forall.mp quiet
    exact .inr (least _ op rfl (Classical.not_not.mp h))
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro op at_ spelled
    by_cases first : ∀ op', rank op' < rank op → ¬ Spells r op' n
    · exact ⟨op,spelled,first⟩
    obtain ⟨op',h⟩ := Classical.not_forall.mp first
    obtain ⟨less,h⟩ := Classical.not_imp.mp h
    exact ih _ (at_ ▸ less) op' rfl (Classical.not_not.mp h)

theorem spells_some {r n} : (∃ op, Spells r op n) ↔ ∃ op, First r n op :=
  ⟨fun ⟨op,h⟩ => (silent_or_first r n).resolve_left fun quiet => quiet op h,fun ⟨op,h⟩ => ⟨op,h.1⟩⟩

theorem named_operation_exact (name : Str) {r : descriptor.Resource} (room : NameRoom r) :
    ∃ o, descriptor.register.named_operation name r = .ok o ∧ Performs r name.bytes.val o := by
  classical
  obtain ⟨noun,plural⟩ := room
  have test0 := spells_exact name pb%"Get" r.noun (by change 3 + _ < _; omega)
  have test1 := spells_exact name pb%"List" r.plural (by change 4 + _ < _; omega)
  have test2 := spells_exact name pb%"Create" r.noun (by change 6 + _ < _; omega)
  have test3 := spells_exact name pb%"Update" r.noun (by change 6 + _ < _; omega)
  have test4 := spells_exact name pb%"Delete" r.noun (by change 6 + _ < _; omega)
  have test5 := spells_exact name pb%"BatchGet" r.plural (by change 8 + _ < _; omega)
  have test6 := spells_exact name pb%"BatchCreate" r.plural (by change 11 + _ < _; omega)
  have test7 := spells_exact name pb%"BatchUpdate" r.plural (by change 11 + _ < _; omega)
  have test8 := spells_exact name pb%"BatchDelete" r.plural (by change 11 + _ < _; omega)
  unfold descriptor.register.named_operation
  simp only [alloc.string.String.deref,alloc.string.String.as_str,bind_ok,test0,test1,test2,test3,test4,test5,test6,test7,test8]
  by_cases h0 : Spells r .Get name.bytes.val
  · refine ⟨some .Get,?_,h0,fun op less => ?_⟩
    · simp_all [Spells]
    · cases op <;> first | assumption | exact absurd less (by decide)
  by_cases h1 : Spells r .List name.bytes.val
  · refine ⟨some .List,?_,h1,fun op less => ?_⟩
    · simp_all [Spells]
    · cases op <;> first | assumption | exact absurd less (by decide)
  by_cases h2 : Spells r .Create name.bytes.val
  · refine ⟨some .Create,?_,h2,fun op less => ?_⟩
    · simp_all [Spells]
    · cases op <;> first | assumption | exact absurd less (by decide)
  by_cases h3 : Spells r .Update name.bytes.val
  · refine ⟨some .Update,?_,h3,fun op less => ?_⟩
    · simp_all [Spells]
    · cases op <;> first | assumption | exact absurd less (by decide)
  by_cases h4 : Spells r .Delete name.bytes.val
  · refine ⟨some .Delete,?_,h4,fun op less => ?_⟩
    · simp_all [Spells]
    · cases op <;> first | assumption | exact absurd less (by decide)
  by_cases h5 : Spells r .BatchGet name.bytes.val
  · refine ⟨some .BatchGet,?_,h5,fun op less => ?_⟩
    · simp_all [Spells]
    · cases op <;> first | assumption | exact absurd less (by decide)
  by_cases h6 : Spells r .BatchCreate name.bytes.val
  · refine ⟨some .BatchCreate,?_,h6,fun op less => ?_⟩
    · simp_all [Spells]
    · cases op <;> first | assumption | exact absurd less (by decide)
  by_cases h7 : Spells r .BatchUpdate name.bytes.val
  · refine ⟨some .BatchUpdate,?_,h7,fun op less => ?_⟩
    · simp_all [Spells]
    · cases op <;> first | assumption | exact absurd less (by decide)
  by_cases h8 : Spells r .BatchDelete name.bytes.val
  · refine ⟨some .BatchDelete,?_,h8,fun op less => ?_⟩
    · simp_all [Spells]
    · cases op <;> first | assumption | exact absurd less (by decide)
  refine ⟨none,?_,fun op => by cases op <;> assumption⟩
  simp_all [Spells]

/-- §4.5. The operations that write a resource's fields. -/
def WritesFields (op : descriptor.Standard) : Prop :=
  op = .Create ∨ op = .Update ∨ op = .BatchCreate ∨ op = .BatchUpdate

theorem writes_fields (op : descriptor.Standard) :
    ∃ b, descriptor.Standard.writes_fields op = .ok b ∧ (b = true ↔ WritesFields op) := by
  cases op <;> exact ⟨_,rfl,by simp [WritesFields]⟩

/-- The name creates or updates the resource. -/
def NamesWriter (r : descriptor.Resource) (n : List Std.U8) : Prop := ∃ op, First r n op ∧ WritesFields op

theorem names_writer_exact (name : Str) {r : descriptor.Resource} (room : NameRoom r) :
    ∃ b, descriptor.register.names_writer name r = .ok b ∧ (b = true ↔ NamesWriter r name.bytes.val) := by
  obtain ⟨o,run,spec⟩ := named_operation_exact name room
  unfold descriptor.register.names_writer
  rw [run,bind_ok]
  cases o with
  | none => exact ⟨false,rfl,by simp only [Bool.false_eq_true,false_iff]; exact fun ⟨op,h,_⟩ => spec op h.1⟩
  | some op =>
    obtain ⟨b,run,eq⟩ := writes_fields op
    exact ⟨b,run,eq.trans ⟨fun h => ⟨op,spec,h⟩,fun ⟨_,h,w⟩ => first_unique h spec ▸ w⟩⟩

/-- The name is a standard method's of one of these resources. -/
def NamesStandard (n : List Std.U8) (rs : List descriptor.Resource) : Prop := ∃ r ∈ rs, ∃ op, First r n op

theorem names_standard_exact (name : Str) (rs : Slice descriptor.Resource) (room : ∀ r ∈ rs.val, NameRoom r) :
    ∃ b, descriptor.register.names_standard name rs = .ok b ∧ (b = true ↔ NamesStandard name.bytes.val rs.val) := by
  suffices scan : ∀ xs : List descriptor.Resource, (∀ r ∈ xs, NameRoom r) →
      ∃ b, descriptor.register.names_standard_loop ⟨xs⟩ name = .ok b ∧ (b = true ↔ ∃ r ∈ xs, ∃ op, First r name.bytes.val op) from
    scan rs.val room
  intro xs
  induction xs with
  | nil => exact fun _ => ⟨false,rfl,by simp⟩
  | cons r xs ih =>
    intro room
    obtain ⟨o,run,spec⟩ := named_operation_exact name (room r (by simp))
    let body := descriptor.register.names_standard_loop.body name
    change ∃ b, iterate body (xs.length+1+1) ⟨r::xs⟩ = .ok b ∧ _
    cases o with
    | some op =>
      exact ⟨true,iterate_done (by simp [body,descriptor.register.names_standard_loop.body,run]),by simp only [true_iff]; exact ⟨r,by simp,op,spec⟩⟩
    | none =>
      obtain ⟨b,rest,eq⟩ := ih fun x h => room x (by simp [h])
      have next : body ⟨r::xs⟩ = .ok (.cont ⟨xs⟩) := by simp [body,descriptor.register.names_standard_loop.body,run]
      refine ⟨b,(iterate_step next).trans rest,eq.trans ⟨fun ⟨x,h,k⟩ => ⟨x,by simp [h],k⟩,?_⟩⟩
      rintro ⟨x,h,op,k⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact (spec op k.1).elim
      · exact ⟨x,h,op,k⟩

#print axioms named_operation_exact
#print axioms names_standard_exact
end AuthzProof.SchemaRules
