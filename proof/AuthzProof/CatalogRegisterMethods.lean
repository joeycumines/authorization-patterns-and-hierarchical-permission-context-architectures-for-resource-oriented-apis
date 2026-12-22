module
public import AuthzProof.KeyReads
public import AuthzProof.ImportCompleteness

/-! §4.2. Every Search filter must name a declared read on that resource
    type. §4.5. A guard must agree with **each** occurrence of its key.
    Neither check can infer a permission from the spelling alone. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives CatalogRegisterMethodsKeys

def ReadFilter (keys : Keys) (filter : descriptor.Permission) : Prop :=
  ∃ k ∈ keys.val, k.permission.resource_type = filter.resource_type ∧
    k.permission.operation = filter.operation ∧ k.permission.class = .Read

theorem slice_at {v : Slice α} {i : Std.Usize} {x : α} (here : v.val[i.val]? = some x) :
    Slice.index_usize v i = .ok x := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp here
  rw [Slice.index_usize_of_lt _ _ lt,eq]

theorem filter_declared (keys : Keys) (filter : descriptor.Permission) :
    ∃ b, descriptor.register.filter_declared keys filter = .ok b ∧ (b = true ↔ ReadFilter keys filter) := by
  unfold ReadFilter
  refine indexed_any keys (descriptor.register.filter_declared_loop.body keys filter) _
    (fun i eq => ?_) (fun i j x lt here next => ?_)
  · have stop : ¬ i < Slice.len keys := mt ShapeBound.below.mp (by omega)
    simp [descriptor.register.filter_declared_loop.body,stop]
  obtain ⟨b,test,iff⟩ := Primitives.access_class_eq_iff x.permission.class .Read
  have more : i < Slice.len keys := ShapeBound.below.mpr lt
  by_cases ty : x.permission.resource_type = filter.resource_type <;>
    by_cases op : x.permission.operation = filter.operation <;> cases b <;>
    simp [descriptor.register.filter_declared_loop.body,more,slice_at here,Lookup.equal,
      advance_known i j next,ty,op,test,← iff]

def Checked (P : Prop) (error : descriptor.RegistrationError) : Ans Unit → Prop :=
  Pick P (Ok ()) (Refuse error)

private theorem checked {α : Type} {P : α → Prop} {error : descriptor.RegistrationError}
    {body : Std.Usize → Result (ControlFlow Std.Usize (Ans Unit))}
    (xs : Slice α)
    (last : ∀ i : Std.Usize, i.val = xs.val.length → body i = .ok (.done (.Ok ())))
    (turn : ∀ (i j : Std.Usize) (x : α), i.val < xs.val.length → xs.val[i.val]? = some x →
      j.val = i.val + 1 →
      (P x ∧ body i = .ok (.cont j)) ∨ (¬ P x ∧ body i = .ok (.done (.Err error)))) :
    Gives Eq (iterate body UScalarTy.Usize.size ⟨0,by decide⟩) (Checked (∀ x ∈ xs.val,P x) error) := by
  have run : Gives Eq (iterate body UScalarTy.Usize.size ⟨0,by decide⟩)
      (Goes (fun _ x => Checked (P x) error) Ok () xs.val) := by
    refine indexed (body := body) (V := Eq) (step := fun _ x => Checked (P x) error)
      (stop := Ok) xs (fun _ i => i) (fun _ _ => True) (fun i eq _ _ => ?_)
      (fun i j x rest _ lt here inc _ => ⟨?_,fun _ _ => trivial⟩) () trivial
    · rw [last i eq]; exact ret (.done rfl)
    rcases turn i j x lt here inc with ⟨h,test⟩ | ⟨h,test⟩
    · rw [test,Checked,pick_true h];exact ret .on
    · rw [test,Checked,pick_false h];exact ret (.err rfl)
  apply run.same
  intro out
  generalize xs.val = l
  induction l with
  | nil =>
    rw [Checked,pick_true (by simp)]
    exact ⟨fun h => .nil h,fun h => by cases h with | nil eq => exact eq⟩
  | cons x l ih =>
    rw [Checked,List.forall_mem_cons]
    by_cases good : P x
    · simp only [good,true_and,← show Checked (∀ a ∈ l,P a) error =
          Pick (∀ a ∈ l,P a) (Ok ()) (Refuse error) from rfl,ih]
      constructor
      · exact fun h => .on (s' := ()) (.inl ⟨good,rfl⟩) h
      · intro h
        cases h with
        | err fail => rcases fail with ⟨_,bad⟩ | ⟨bad,_⟩ <;> contradiction
        | on _ rest => exact rest
    rw [pick_false (fun h => good h.1)]
    constructor
    · intro h; cases h; exact .err (.inr ⟨good,rfl⟩)
    · intro h
      cases h with
      | on first _ => rcases first with ⟨bad,_⟩ | ⟨_,bad⟩ <;> contradiction
      | err first => rcases first with ⟨bad,_⟩ | ⟨_,eq⟩
                     · contradiction
                     · cases eq; rfl

def FiltersValid (ms : MethodList) (keys : Keys) : Prop :=
  ∀ m ∈ ms.val, ∀ f, m.item_filter = some f → ReadFilter keys f

theorem filters_give (ms : MethodList) (keys : Keys) :
    Gives Eq (descriptor.register.validate_item_filters ms keys)
      (Checked (FiltersValid ms keys) .InvalidReference) := by
  unfold FiltersValid
  refine checked (body := descriptor.register.validate_item_filters_loop.body ms keys)
    ms (fun i eq => ?_) (fun i j m lt here inc => ?_)
  · have stop : ¬ i < Slice.len ms := mt ShapeBound.below.mp (by omega)
    simp [descriptor.register.validate_item_filters_loop.body,stop]
  have more : i < Slice.len ms := ShapeBound.below.mpr lt
  simp only [descriptor.register.validate_item_filters_loop.body,more,ite_true,
    slice_at here,bind_ok,advance_known i j inc]
  cases m.item_filter with
  | none => simp
  | some f =>
    obtain ⟨b,run,test⟩ := filter_declared keys f
    cases b <;> simp [run,← test]

def AgreesWith (guard p : descriptor.Permission) : Prop :=
  p.key = guard.key → KeyFieldsAgree p guard

theorem same_permission (a b : descriptor.Permission) :
    ∃ v, descriptor.field_guards.same_permission a b = .ok v ∧
      (v = true ↔ a.key = b.key ∧ KeyFieldsAgree a b) := by
  obtain ⟨c,run,h⟩ := Primitives.access_class_eq_iff a.class b.class
  by_cases key : a.key = b.key <;> by_cases ty : a.resource_type = b.resource_type <;> cases c <;>
    simp [descriptor.field_guards.same_permission,Lookup.equal,key,ty,run,KeyFieldsAgree,← h]

theorem guard_agreement (keys : Keys) (guard : descriptor.Permission) :
    Gives Eq (descriptor.field_guards.check_guard_against_keys guard keys)
      (Checked (∀ k ∈ keys.val, AgreesWith guard k.permission) .ConflictingPermission) := by
  refine checked (body := descriptor.field_guards.check_guard_against_keys_loop.body guard keys)
    keys (fun i eq => ?_) (fun i j k lt here inc => ?_)
  · have stop : ¬ i < Slice.len keys := mt ShapeBound.below.mp (by omega)
    simp [descriptor.field_guards.check_guard_against_keys_loop.body,stop]
  have more : i < Slice.len keys := ShapeBound.below.mpr lt
  obtain ⟨v,run,test⟩ := same_permission k.permission guard
  by_cases key : k.permission.key = guard.key
  · simp only [key,true_and] at test
    cases v <;> simp [descriptor.field_guards.check_guard_against_keys_loop.body,more,slice_at here,
      AgreesWith,Lookup.equal,key,advance_known i j inc,run,← test]
  · simp [descriptor.field_guards.check_guard_against_keys_loop.body,more,slice_at here,
      AgreesWith,Lookup.equal,key,advance_known i j inc]

def GuardsAgree (defs : GuardList) (keys : Keys) : Prop :=
  ∀ g ∈ defs.val, ∀ k ∈ keys.val, AgreesWith g k.permission

theorem guards_agree (defs : GuardList) (keys : Keys) :
    Gives Eq (descriptor.field_guards.check_against_keys defs keys)
      (Checked (GuardsAgree defs keys) .ConflictingPermission) := by
  unfold GuardsAgree
  refine checked (body := descriptor.field_guards.check_against_keys_loop.body defs keys)
    defs (fun i eq => ?_) (fun i j g lt here inc => ?_)
  · have stop : ¬ i < Slice.len defs := mt ShapeBound.below.mp (by omega)
    simp [descriptor.field_guards.check_against_keys_loop.body,stop]
  have more : i < Slice.len defs := ShapeBound.below.mpr lt
  simp only [descriptor.field_guards.check_against_keys_loop.body,more,ite_true,slice_at here,
    bind_ok,advance_known i j inc]
  by_cases ok : ∀ k ∈ keys.val, AgreesWith g k.permission
  · have e := ((guard_agreement keys g).iff (.Ok ())).mpr (.inl ⟨ok,rfl⟩)
    exact .inl ⟨ok,by rw [e];rfl⟩
  · have e := ((guard_agreement keys g).iff (.Err .ConflictingPermission)).mpr (.inr ⟨ok,rfl⟩)
    exact .inr ⟨ok,by rw [e];rfl⟩

#print axioms filters_give
#print axioms guards_agree
end AuthzProof.SchemaRules
