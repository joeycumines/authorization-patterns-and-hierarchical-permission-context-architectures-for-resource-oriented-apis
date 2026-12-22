module
public import AuthzProof.BinderChosen
public import AuthzProof.BinderVerified
public import AuthzProof.BinderFlags
public import AuthzProof.BinderItems

/-! The batch parent is checked independently of the item addresses. The
    empty spelling names a batch parent only for a root-only declaration. -/

@[expose] public section
open Aeneas.Bounded authz
open scoped Classical
namespace AuthzProof.Binder
open Gives

def OnlyRoot (patterns : List domain.Pattern) : Prop :=
  patterns ≠ [] ∧ ∀ p ∈ patterns, p.atoms.val = []

theorem only_root (patterns : Slice domain.Pattern) :
    Gives Eq (descriptor.only_root patterns) (fun b => b = true ↔ OnlyRoot patterns.val) := by
  let body := descriptor.only_root_loop.body patterns
  let rule := fun (xs : List domain.Pattern) (b : Bool) =>
    b = true ↔ patterns.val ≠ [] ∧ ∀ p ∈ xs, p.atoms.val = []
  have scan (xs : List domain.Pattern) :
      Gives Eq (descriptor.only_root_loop ⟨xs⟩ patterns) (rule xs) := by
    induction xs with
    | nil =>
      change Gives Eq (iterate body 1 ⟨[]⟩) (rule [])
      rw [iterate]
      simp only [body, descriptor.only_root_loop.body, core.slice.iter.IteratorSliceIter.next_nil,
        Primitives.slice_is_empty_exact, bind_ok]
      exact (ret rfl).same fun b => by
        unfold rule
        cases b <;> simp
    | cons p ps ih =>
      change Gives Eq (iterate body (ps.length + 1 + 1) ⟨p :: ps⟩) (rule (p :: ps))
      by_cases empty : p.atoms.val = []
      · have step : body ⟨p :: ps⟩ = .ok (.cont ⟨ps⟩) := by
          simp [body, descriptor.only_root_loop.body, core.slice.iter.IteratorSliceIter.next_cons, Enforcement.empty, empty]
        rw [SchemaRules.iterate_step step]
        exact ih.same fun b => by simp [rule, empty]
      · have step : body ⟨p :: ps⟩ = .ok (.done false) := by
          simp [body, descriptor.only_root_loop.body, core.slice.iter.IteratorSliceIter.next_cons, Enforcement.empty, empty]
        rw [SchemaRules.iterate_done step]
        exact (ret rfl).same fun b => by cases b <;> simp [rule, empty]
  exact scan patterns.val

def IsPartial (d : descriptor.Method) (m : request.Message) : Prop :=
  match d.batch with
  | none => False
  | some batch =>
    match batch.partial with
    | .Never => False
    | .Always => True
    | .RequestSelected => Flag m (pb%"return_partial_success").bytes.val

theorem partial_batch (d : descriptor.Method) (m : request.Message) (sound : Readable m) :
    Gives Eq (request.batch_partial d m) (fun b => b = true ↔ IsPartial d m) := by
  unfold request.batch_partial IsPartial
  cases batch : d.batch with
  | none => exact (ret rfl).same fun b => by cases b <;> simp
  | some cfg =>
    cases mode : cfg.partial
    · simp only [mode]
      exact (ret (V := Eq) (b := false) rfl).same fun b => by cases b <;> simp
    · simp only [mode]
      exact (ret (V := Eq) (b := true) rfl).same fun b => by cases b <;> simp
    · simp only [mode, lift, bind_ok]
      exact flag m sound.tree (pb%"return_partial_success").bytes

def RetainedParent (b : descriptor.Binding) (c : request.Check) (o : Option request.Check) : Prop :=
  Pick (c.supplied.bytes.val = [] ∧ ¬ OnlyRoot b.patterns.val) (· = none) (· = some c) o

def BatchParent (resolve : NameRead) (m : request.Message) (d : descriptor.Method)
    (aliases : alias.Aliases) (o : Option request.Check) : Prop :=
  match d.batch.bind (·.parent), d.requirements.val.head? with
  | some b, some r =>
    ∃ c, DirectCheck resolve m b r.permission aliases c ∧ RetainedParent b c o
  | _, _ => o = none

theorem batch_parent (resolve : NameRead) (m : request.Message) (d : descriptor.Method) (aliases : alias.Aliases)
    (check : ∀ cfg b, d.batch = some cfg → cfg.parent = some b →
      ∀ r, d.requirements.val.head? = some r →
        Gives Eq (request.collect_permission m b r.permission aliases)
          (DirectCheck resolve m b r.permission aliases)) :
    Gives Eq (request.batch_parent m d aliases) (BatchParent resolve m d aliases) := by
  unfold request.batch_parent BatchParent
  cases batch : d.batch with
  | none => exact ret rfl
  | some cfg =>
    cases own : cfg.parent with
    | none => simp only [Option.bind_some, own]; exact ret rfl
    | some b =>
      have reqEmpty := Enforcement.empty d.requirements
      cases reqs : d.requirements.val with
      | nil =>
        simp only [reqs, decide_true] at reqEmpty
        simp only [reqEmpty, bind_ok, ite_true, Option.bind_some, own, List.head?_nil]
        exact ret rfl
      | cons r rs =>
        have at0 : d.requirements.val[(⟨0, by decide⟩ : Std.Usize).val]? = some r := by rw [reqs]; rfl
        simp only [reqs, List.cons_ne_nil, decide_false] at reqEmpty
        simp only [reqEmpty, bind_ok, Bool.false_eq_true, ite_false, SchemaRules.index_known at0,
          Option.bind_some, own, List.head?_cons]
        refine SchemaRules.bind_fact (check cfg b batch own r (by rw [reqs]; rfl)) (fun c _ => ?_)
        simp only [textIsEmpty, bind_ok]
        by_cases supplied : c.supplied.bytes.val = []
        · simp only [supplied, decide_true, ite_true]
          obtain ⟨only, _, tested, rfl, law⟩ := only_root b.patterns
          refine known tested ?_
          have same := (law only).mpr rfl
          cases only
          · have no : ¬ OnlyRoot b.patterns.val := mt same.mpr Bool.false_ne_true
            simp only [Bool.false_eq_true, ite_false]
            exact (ret rfl).same fun o => by simp [RetainedParent, supplied, no, Pick]
          · have yes := same.mp rfl
            simp only [ite_true]
            exact (ret rfl).same fun o => by simp [RetainedParent, supplied, yes, Pick]
        · simp only [supplied, decide_false, Bool.false_eq_true, ite_false]
          exact (ret rfl).same fun o => by simp [RetainedParent, supplied, Pick]

theorem batch_parent_input {resolve : NameRead} {m : request.Message} {d : descriptor.Method} {aliases c}
    (out : BatchParent resolve m d aliases (some c)) (sound : Readable m)
    (rooms : ∀ r ∈ d.requirements.val, r.permission.key.bytes.val.length ≤ Storage.userEnd)
    (canonical : ∀ b t loc, resolve b t aliases loc → PlanAddress.Real loc.address) : Enforcement.CheckInput c := by
  unfold BatchParent at out
  split at out
  · rename_i binding r _ atHead
    obtain ⟨check, made, ⟨_, impossible⟩ | ⟨_, agree⟩⟩ := out
    · cases impossible
    · cases Option.some.inj agree
      exact direct_check_input sound made (rooms r (List.mem_of_head? atHead)) (canonical _)
  · cases out

def BatchPositions (m : request.Message) (cfg : descriptor.Batch) (out : Std.Usize) : Prop :=
  ∃ count, ItemCount m cfg.items count ∧ out.val = max 1 count.val

theorem batch_positions (d : descriptor.Method) (m : request.Message) (tree : RequestPaths.Tree m)
    (cfg : descriptor.Batch) (batch : d.batch = some cfg)
    (valid : Utf8Valid cfg.items.bytes.val) (room : cfg.items.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.items_to_bind m d cfg.items) (BatchPositions m cfg) := by
  obtain ⟨count, _, counted, rfl, countedOnly⟩ := item_count m tree cfg.items valid room
  have same : alloc.string.String.eq cfg.items cfg.items = .ok true := by
    rw [textEquality]; simp
  have run : request.items_to_bind m d cfg.items = .ok
      (if count = (⟨0, by decide⟩ : Std.Usize) then ⟨1, by decide⟩ else count) := by
    simp only [request.items_to_bind, batch, same, bind_ok, ite_true, request.is_empty_batch, counted,
      decide_eq_true_eq]
    split <;> rfl
  refine ⟨_, _, run, rfl, fun out => ?_⟩
  unfold BatchPositions
  have n : (if count = (⟨0, by decide⟩ : Std.Usize) then (⟨1, by decide⟩ : Std.Usize) else count).val =
      max 1 count.val := by
    split
    · subst count; rfl
    · have positive : 0 < count.val := Nat.pos_of_ne_zero (fun h => ‹count ≠ _› (UScalar.val_inj h))
      exact (Nat.max_eq_right positive).symm
  constructor
  · rintro ⟨stored, checked, eq⟩
    cases (countedOnly stored).mp checked
    exact UScalar.val_inj (eq.trans n.symm)
  · intro h
    exact ⟨count, (countedOnly count).mpr rfl, (congrArg UScalar.val h).trans n⟩

def BatchReserved (m : request.Message) (d : descriptor.Method) (xs : List request.Item)
    (out : alloc.vec.Vec request.Item) : Prop :=
  match d.batch with
  | none => out.val = xs
  | some cfg => ∃ count, BatchPositions m cfg count ∧
    out.val = xs ++ List.replicate (count.val - xs.length) EmptyItem

theorem reserve_batch (d : descriptor.Method) (m : request.Message) (tree : RequestPaths.Tree m)
    (items : alloc.vec.Vec request.Item)
    (fits : ∀ cfg, d.batch = some cfg →
      Utf8Valid cfg.items.bytes.val ∧ cfg.items.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.reserve_items m d items) (BatchReserved m d items.val) := by
  unfold request.reserve_items BatchReserved
  cases batch : d.batch with
  | none => exact (ret rfl).same fun _ => ⟨Slice.val_inj, congrArg Slice.val⟩
  | some cfg =>
    obtain ⟨valid, room⟩ := fits cfg batch
    refine SchemaRules.bind_fact (batch_positions d m tree cfg batch valid room) (fun count pos => ?_)
    obtain ⟨_, _, countIs⟩ := pos
    have positive : 0 < count.val := by rw [countIs]; omega
    have test : count > (⟨0, by decide⟩ : Std.Usize) := positive
    simp only [ite_eq_left test]
    let index : Std.Usize := ⟨count.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) count.bound⟩
    have last : (count - (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok index :=
      UScalar.sub_eq_ok_iff.mpr (by change count.val - 1 + 1 = count.val; omega)
    obtain ⟨⟨flag, padded⟩, _, grown, rfl, result⟩ := reserve items index (by change count.val - 1 + 1 < _; have := count.bound; omega)
    obtain ⟨rfl, shape⟩ := (result _).mpr rfl
    simp only [last, bind_ok, grown]
    refine (ret rfl).same fun out => ?_
    have eq : index.val + 1 = count.val := by change count.val - 1 + 1 = count.val; omega
    rw [eq] at shape
    exact ⟨fun h => Slice.val_inj (h.trans shape.symm), fun h => h.symm ▸ shape⟩

#print axioms partial_batch
#print axioms batch_parent
#print axioms batch_parent_input
#print axioms batch_positions
#print axioms reserve_batch

end AuthzProof.Binder
