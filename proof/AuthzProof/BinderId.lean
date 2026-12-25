module
public import AuthzProof.Dispatch
public import AuthzProof.IdField
public import AuthzProof.BinderPossible

/-! §4.3, AIP-133. Only singular Create fills the plan's chosen ID from the
    resource declaration. Its field is read from the root request row. A batch
    has the ID of each item already. Neither can choose an impossible one. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.Binder
open Gives

abbrev TextRead := request.Message → Str → Str → Prop

def ChosenFrom (text : TextRead) (m : request.Message) (r : descriptor.Resource) (id : Str) : Prop :=
  ∃ path, IdField.NameOf r.noun path ∧ text m path id

def Choice (text : TextRead) (m : request.Message) (ty : Str) (rs : List descriptor.Resource) (id : Str) : Prop :=
  ∃ found, Scan.Lookup (fun r => r.resource_type = ty) rs found ∧
    match found with
    | none => id = Str.ofBytes []
    | some r => ChosenFrom text m r id

def Finalized (text : TextRead) (c : descriptor.Catalog) (d : descriptor.Method)
    (m : request.Message) (base plan : request.Plan) : Prop :=
  match d.address with
  | none => plan = base
  | some a => Pick (a.operation = .BatchCreate) (IdsChecked c a.resource_type base)
      (Pick (a.operation = .Create)
        (fun p => ∃ id, Choice text m a.resource_type c.resources.val id ∧
          Pick (Possible c a.resource_type base.target id) (· = { base with chosen_id := id })
            (· = { base with chosen_id := id, invalid := true }) p)
        (· = base)) plan

/-- Every name the plan already has is a real one. -/
structure RealPlan (p : request.Plan) : Prop where
  target : RealTarget p.target
  items : ∀ i ∈ p.items.val, RealTarget i.address

theorem noun_live {c : descriptor.Catalog} (live : Resident c)
    {r : descriptor.Resource} (mem : r ∈ c.resources.val) :
    r.noun.bytes.val.length ≤ Storage.userEnd := by
  open Etag.StorageCost in
  have lower : r.noun.bytes.val.length ≤ items resource c.resources.val :=
    Nat.le_trans (by unfold resource text; omega) (Etag.item_le mem resource)
  have upper : items resource c.resources.val ≤ Etag.StorageCost.live c := by
    unfold Etag.StorageCost.live
    omega
  unfold Resident at live
  omega

private theorem choice_nil (text : TextRead) (m : request.Message) (ty : Str) (id : Str) :
    Choice text m ty [] id ↔ id = Str.ofBytes [] := by
  constructor
  · rintro ⟨_ | r, seen, chosen⟩
    · exact chosen
    · change Scan.First (fun x : descriptor.Resource => x.resource_type = ty) [] r at seen
      exact (List.not_mem_nil seen.mem).elim
  · exact fun eq => ⟨none, by simp [Scan.Lookup], eq⟩

private theorem choice_cons {text : TextRead} {m : request.Message} {ty : Str}
    {r : descriptor.Resource} {rs : List descriptor.Resource} {id : Str} :
    Choice text m ty (r :: rs) id ↔
      Pick (r.resource_type = ty) (ChosenFrom text m r) (Choice text m ty rs) id := by
  constructor
  · rintro ⟨found, seen, chosen⟩
    cases found with
    | none =>
      exact .inr ⟨seen _ List.mem_cons_self, none,
        fun x hx => seen x (List.mem_cons_of_mem _ hx), chosen⟩
    | some g =>
      change Scan.First (fun x : descriptor.Resource => x.resource_type = ty) (r :: rs) g at seen
      rcases Scan.First.cons.mp seen with ⟨rfl, yes⟩ | ⟨no, seen⟩
      · exact .inl ⟨yes, chosen⟩
      · exact .inr ⟨no, some g, seen, chosen⟩
  · rintro (⟨yes, chosen⟩ | ⟨no, found, seen, chosen⟩)
    · refine ⟨some r, ?_, chosen⟩
      change Scan.First (fun x : descriptor.Resource => x.resource_type = ty) (r :: rs) r
      exact Scan.First.cons.mpr (.inl ⟨rfl, yes⟩)
    cases found with
    | none =>
      refine ⟨none, fun x hx => ?_, chosen⟩
      rcases List.mem_cons.mp hx with rfl | h
      · exact no
      · exact seen x h
    | some g =>
      refine ⟨some g, ?_, chosen⟩
      change Scan.First (fun x : descriptor.Resource => x.resource_type = ty) (r :: rs) g
      exact Scan.First.cons.mpr (.inr ⟨no, seen⟩)

private theorem choose (c : descriptor.Catalog) (live : Resident c)
    (m : request.Message) (ty : Str) (text : TextRead)
    (read : ∀ r ∈ c.resources.val, r.resource_type = ty →
      ∀ path, IdField.NameOf r.noun path →
        Gives Eq (request.row_string_or_empty m ⟨0, by decide⟩ path) (text m path))
    (rs : List descriptor.Resource) (members : ∀ r ∈ rs, r ∈ c.resources.val) :
    Gives Eq (request.create_id_loop ⟨rs⟩ ty m) (Choice text m ty rs) := by
  induction rs with
  | nil =>
    change Gives Eq (iterate (request.create_id_loop.body ty m) 1 ⟨[]⟩) _
    have stop : request.create_id_loop.body ty m ⟨[]⟩ = .ok (.done (Str.ofBytes [])) := rfl
    rw [SchemaRules.iterate_done stop]
    exact (ret rfl).same (choice_nil text m ty)
  | cons r rs ih =>
    have mem := members r List.mem_cons_self
    change Gives Eq (iterate (request.create_id_loop.body ty m) (rs.length + 1 + 1) ⟨r :: rs⟩) _
    have test : alloc.string.String.eq_str r.resource_type ty = .ok (decide (r.resource_type = ty)) :=
      textEquality _ _
    by_cases yes : r.resource_type = ty
    · have room : 2 * r.noun.bytes.val.length + 3 < UScalarTy.Usize.size :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (noun_live live mem)) 3) (by decide)
      obtain ⟨path, _, field, rfl, onlyPath⟩ := IdField.id_field_name_gives r.noun room
      obtain ⟨id, _, row, rfl, onlyText⟩ := read r mem yes path ((onlyPath _).mpr rfl)
      have stop : request.create_id_loop.body ty m ⟨r :: rs⟩ = .ok (.done id) := by
        simp only [request.create_id_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
          test, decide_eq_true yes, ite_true, field, row]
      rw [SchemaRules.iterate_done stop]
      refine (ret rfl).same fun s => ?_
      rw [choice_cons, pick_true yes, ChosenFrom]
      simpa [onlyPath] using onlyText s
    · have step : request.create_id_loop.body ty m ⟨r :: rs⟩ = .ok (.cont ⟨rs⟩) := by
        simp [request.create_id_loop.body, core.slice.iter.IteratorSliceIter.next_cons, test, yes]
      rw [SchemaRules.iterate_step step]
      exact (ih (fun g h => members g (List.mem_cons_of_mem _ h))).same
        fun s => by rw [choice_cons, pick_false yes]

theorem chosen_id (c : descriptor.Catalog) (live : Resident c)
    (m : request.Message) (ty : Str) (text : TextRead)
    (read : ∀ r ∈ c.resources.val, r.resource_type = ty →
      ∀ path, IdField.NameOf r.noun path →
        Gives Eq (request.row_string_or_empty m ⟨0, by decide⟩ path) (text m path)) :
    Gives Eq (request.create_id c ty m) (Choice text m ty c.resources.val) := by
  exact choose c live m ty text read _ (fun _ h => h)

theorem finalize (text : TextRead) (c : descriptor.Catalog) (live : Resident c) (d : descriptor.Method)
    (m : request.Message) (base : request.Plan) (real : RealPlan base)
    (read : ∀ a, d.address = some a → a.operation = .Create →
      ∀ r ∈ c.resources.val, r.resource_type = a.resource_type →
      ∀ path, IdField.NameOf r.noun path →
        Gives Eq (request.row_string_or_empty m ⟨0, by decide⟩ path) (text m path)) :
    Gives Eq (match d.address with
      | none => .ok base
      | some a => do
        let isBatch ← descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a.operation .BatchCreate
        if isBatch then
          let ty ← alloc.string.String.deref a.resource_type
          request.check_chosen_ids c ty base
        else
        let isCreate ← descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a.operation .Create
        if isCreate then
          let ty ← alloc.string.String.deref a.resource_type
          let id ← request.create_id c ty m
          let s ← alloc.string.String.deref id
          let possible ← request.can_create c ty base.target s
          if possible then .ok { base with chosen_id := id }
          else .ok { base with chosen_id := id, invalid := true }
        else .ok base)
      (Finalized text c d m base) := by
  unfold Finalized
  cases h : d.address with
  | none => exact ret rfl
  | some a =>
    have check (op : descriptor.Standard) :
        ∃ b, descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a.operation op = .ok b ∧
          (b = true ↔ a.operation = op) := by
      cases a.operation <;> cases op <;> exact ⟨_, rfl, by simp [descriptor.Standard.read_discriminant]⟩
    obtain ⟨_, eqBatch, isBatch⟩ := check .BatchCreate
    obtain ⟨_, eq, isCreate⟩ := check .Create
    refine known eqBatch (pick_iff isBatch (fun _ => ?_) fun _ => ?_)
    · obtain ⟨out, run, checked⟩ := check_chosen_ids c a.resource_type base real.items
      exact known rfl ⟨out, out, run, rfl, fun _ => ⟨fun h => h.unique checked, fun e => e ▸ checked⟩⟩
    refine known eq (pick_iff isCreate (fun yes => ?_) fun _ => ret rfl)
    refine known rfl (SchemaRules.bind_fact (chosen_id c live m a.resource_type text (read a h yes))
      (fun id _ => known rfl ?_))
    obtain ⟨_, run, possible⟩ := can_create c a.resource_type base.target id real.target
    exact known run (pick_iff possible (fun _ => ret rfl) (fun _ => ret rfl))

#print axioms chosen_id
#print axioms finalize

end AuthzProof.Binder
