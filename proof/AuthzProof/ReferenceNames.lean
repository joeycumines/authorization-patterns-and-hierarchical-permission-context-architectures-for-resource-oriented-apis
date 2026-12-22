module
public import AuthzProof.CatalogRegisterMethods

/-! References retained by a catalog. A filter or addressed shape may add
    a type which does not appear in any request requirement. Keep the first
    mention in declaration order and include each type only once. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives descriptor.register

def Mentioned (m : descriptor.Method) (start : Vec Str) :=
  Goes (fun v req => InsertName v req.permission.resource_type) Ok start m.requirements.val

def FilterType (m : descriptor.Method) (v : Vec Str) :=
  match m.item_filter with
  | none => Ok v
  | some f => InsertName v f.resource_type

def AddressType (m : descriptor.Method) (v : Vec Str) :=
  match m.address with
  | none => Ok v
  | some a => InsertName v a.resource_type

def Mentions (v : Vec Str) (m : descriptor.Method) :=
  Then (Mentioned m v) fun w => Then (FilterType m w) (AddressType m)

def ReferenceCost (m : descriptor.Method) := m.requirements.val.length + 2

def ReferenceNames (ms : MethodList) := Goes Mentions Ok (alloc.vec.Vec.new _) ms.val

private theorem mentioned_size {m v w} (h : Mentioned m v (.Ok w)) :
    w.val.length ≤ v.val.length + m.requirements.val.length := by
  have le := traversal_bound h (fun out => out.val.length) 1 w.val.length
    (fun _ eq => by cases eq; exact Nat.le_refl _) (fun _ _ _ _ st => insert_size st)
  simpa using le

private theorem filter_size {m v w} (h : FilterType m v (.Ok w)) :
    w.val.length ≤ v.val.length + 1 := by
  unfold FilterType at h
  cases e : m.item_filter <;> rw [e] at h
  · cases h;omega
  · exact insert_size h

theorem mentions_size {m v w} (h : Mentions v m (.Ok w)) :
    w.val.length ≤ v.val.length + ReferenceCost m := by
  obtain ⟨v',reqs,more⟩ := Then.ok h
  obtain ⟨u,filter,addr⟩ := Then.ok more
  have := mentioned_size reqs
  have := filter_size filter
  unfold ReferenceCost
  unfold AddressType at addr
  cases e : m.address <;> rw [e] at addr
  · cases addr;omega
  · have := insert_size addr;omega

private theorem mentioned (m : descriptor.Method) (names : Vec Str)
    (room : names.val.length + m.requirements.val.length < UScalarTy.Usize.size) :
    ∃ w, referenced_resources_loop0_loop0 names m ⟨0,by decide⟩ = .ok (w,m.address,m.item_filter) ∧
      ∀ o, Mentioned m names o ↔ o = .Ok w := by
  let view := fun (x : Vec Str × Option descriptor.Address × Option descriptor.Permission)
      (o : Ans (Vec Str)) => o = .Ok x.1 ∧ x.2 = (m.address,m.item_filter)
  have outcome : Gives view (referenced_resources_loop0_loop0 names m ⟨0,by decide⟩) (Mentioned m names) := by
    refine indexed (body := fun p => referenced_resources_loop0_loop0.body m p.1 p.2)
      (V := view) (step := fun v req => InsertName v req.permission.resource_type) (stop := Ok)
      m.requirements Prod.mk (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size)
      (fun i eq v _ => ?_) (fun i j x xs v lt here inc cap => ⟨?_,?_⟩) names room
    · have stop : ¬ i < alloc.vec.Vec.len m.requirements := mt ShapeBound.below.mp (by omega)
      unfold referenced_resources_loop0_loop0.body
      rw [ite_eq_right stop]; exact ret (.done ⟨rfl,rfl⟩)
    · rw [List.length_cons] at cap
      obtain ⟨_,_,run,spec⟩ := insert_exact v x.permission.resource_type (by omega)
      simp only [referenced_resources_loop0_loop0.body,
        ite_eq_left (show i < alloc.vec.Vec.len m.requirements from ShapeBound.below.mpr lt),
        index_known here,bind_ok,run,advance_known i j inc]
      exact ⟨_,_,rfl,.on,spec⟩
    · intro w step; have := insert_size step;rw [List.length_cons] at cap;omega
  obtain ⟨⟨v,tail⟩,_,run,⟨rfl,eq⟩,spec⟩ := outcome
  change tail = _ at eq
  cases eq
  exact ⟨v,run,spec⟩

private theorem add_filter (m : descriptor.Method) (names : Vec Str)
    (cap : names.val.length + 1 < UScalarTy.Usize.size) :
    ∃ w, (match m.item_filter with
      | none => Result.ok names
      | some filter => do
        let (_,v) ← descriptor.push_unique_text names filter.resource_type
        Result.ok v) = .ok w ∧ ∀ o, FilterType m names o ↔ o = .Ok w := by
  unfold FilterType
  cases m.item_filter with
  | none => exact ⟨_,rfl,fun _ => Iff.rfl⟩
  | some f =>
    obtain ⟨_,w,call,unique⟩ := insert_exact names f.resource_type cap
    exact ⟨w,by simp [call],unique⟩

private theorem add_address (m : descriptor.Method) (names : Vec Str)
    (cap : names.val.length + 1 < UScalarTy.Usize.size) :
    ∃ w, (match m.address with
      | none => Result.ok names
      | some addr => do
        let (_,v) ← descriptor.push_unique_text names addr.resource_type
        Result.ok v) = .ok w ∧ ∀ o, AddressType m names o ↔ o = .Ok w := by
  unfold AddressType
  cases m.address with
  | none => exact ⟨_,rfl,fun _ => Iff.rfl⟩
  | some a =>
    obtain ⟨_,w,call,unique⟩ := insert_exact names a.resource_type cap
    exact ⟨w,by simp [call],unique⟩

theorem reference_names (ms : MethodList)
    (room : (ms.val.map ReferenceCost).sum < UScalarTy.Usize.size) :
    ∃ names, referenced_resources_loop0 ms (alloc.vec.Vec.new _) ⟨0,by decide⟩ = .ok names ∧
      names.val.length ≤ (ms.val.map ReferenceCost).sum ∧
      ∀ o, ReferenceNames ms o ↔ o = .Ok names := by
  have outcome : Gives (fun c o => o = .Ok c)
      (referenced_resources_loop0 ms (alloc.vec.Vec.new _) ⟨0,by decide⟩) (ReferenceNames ms) := by
    refine indexed (body := fun p => referenced_resources_loop0.body ms p.1 p.2)
      (V := fun c o => o = .Ok c) (step := Mentions) (stop := Ok) ms Prod.mk
      (fun xs v => v.val.length + (xs.map ReferenceCost).sum < UScalarTy.Usize.size)
      (fun i eq v _ => ?_) (fun i j m xs v lt here inc cap => ⟨?_,?_⟩) _ (by simpa using room)
    · have stop : ¬ i < Slice.len ms := mt ShapeBound.below.mp (by omega)
      unfold referenced_resources_loop0.body
      rw [ite_eq_right stop];exact ret (.done rfl)
    · rw [List.map_cons,List.sum_cons,ReferenceCost] at cap
      obtain ⟨w,run,spec⟩ := mentioned m v (by omega)
      have := mentioned_size ((spec _).mpr rfl)
      obtain ⟨u,filter,fspec⟩ := add_filter m w (by omega)
      have := filter_size ((fspec _).mpr rfl)
      obtain ⟨z,addr,aspec⟩ := add_address m u (by omega)
      unfold referenced_resources_loop0.body Mentions
      rw [ite_eq_left (show i < Slice.len ms from ShapeBound.below.mpr lt),
        then_of_unique spec,then_of_unique fspec]
      refine known (slice_at here) (known run ?_)
      conv => arg 2; dsimp (config := { zeta := false, zetaHave := false }) only
      open_join afterFilter
      refine becomes (y := afterFilter u) ?_ ?_
      · clear_value afterFilter
        cases f : m.item_filter <;> rw [f] at filter
        · cases filter; rfl
        · rename_i fval
          dsimp only at filter ⊢
          cases h : descriptor.push_unique_text w fval.resource_type with
          | ok result => obtain ⟨b,out⟩ := result; rw [h] at filter; cases filter; rfl
          | _ => rw [h] at filter; cases filter
      unfold afterFilter
      open_join afterAddress
      refine becomes (y := afterAddress z) ?_ ?_
      · clear_value afterAddress
        cases a : m.address <;> rw [a] at addr
        · cases addr; rfl
        · rename_i aval
          dsimp only at addr ⊢
          cases h : descriptor.push_unique_text u aval.resource_type with
          | ok result => obtain ⟨b,out⟩ := result; rw [h] at addr; cases addr; rfl
          | _ => rw [h] at addr; cases addr
      unfold afterAddress
      rw [advance_known i j inc]
      exact ⟨_,_,rfl,.on,aspec⟩
    · intro w step
      have := mentions_size step
      rw [List.map_cons,List.sum_cons] at cap;omega
  obtain ⟨names,_,run,rfl,spec⟩ := outcome
  refine ⟨names,run,?_,spec⟩
  have inv := Goes.keeps
    (fun xs v => v.val.length + (xs.map ReferenceCost).sum ≤ (ms.val.map ReferenceCost).sum)
    (fun x xs v w h step => by
      have := mentions_size step;rw [List.map_cons,List.sum_cons] at h;omega)
    (by simp) ((spec _).mpr rfl)
  simpa using inv

#print axioms reference_names
end AuthzProof.SchemaRules
