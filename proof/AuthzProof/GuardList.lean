module
public import AuthzProof.KeyContributions

/-! The descriptor's guard list contains every guarded field in breadth-first
    message order and then declaration order. Guard *selection* for a
    particular write is a separate obligation. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

abbrev GuardList := Vec descriptor.Permission

def AllGuards (ms : List (Vec descriptor.WriteField)) :=
  ms.flatMap fun m => m.val.filterMap (·.guard)

theorem permission_copy (p : descriptor.Permission) :
    descriptor.Permission.Insts.CoreCloneClone.clone p = .ok p := by
  have cls (x : descriptor.AccessClass) : descriptor.AccessClass.Insts.CoreCloneClone.clone x = .ok x := by
    cases x <;> rfl
  simp only [descriptor.Permission.Insts.CoreCloneClone.clone,textClone,cls,bind_ok]
  rfl

private theorem field_guards (xs : List descriptor.WriteField) (v : GuardList)
    (room : v.val.length + (xs.filterMap (·.guard)).length < UScalarTy.Usize.size) :
    ∃ w, descriptor.Shape.guards_loop0_loop0 ⟨xs⟩ v = .ok w ∧ w.val = v.val ++ xs.filterMap (·.guard) := by
  induction xs generalizing v with
  | nil => exact ⟨v,rfl,by simp⟩
  | cons x xs ih =>
    let body := fun z : core.slice.iter.Iter descriptor.WriteField × GuardList =>
      descriptor.Shape.guards_loop0_loop0.body z.1 z.2
    change ∃ w, iterate body (xs.length+1+1) (⟨x::xs⟩,v) = .ok w ∧ _
    cases gx : x.guard with
    | none =>
      have next : body (⟨x::xs⟩,v) = .ok (.cont (⟨xs⟩,v)) := by
        simp [body,descriptor.Shape.guards_loop0_loop0.body,gx]
      rw [iterate_step next]
      obtain ⟨w,run,h⟩ := ih v (by simpa [gx] using room)
      exact ⟨w,run,by simp [gx,h]⟩
    | some permission =>
      simp [gx] at room
      let more : GuardList := ⟨v.val ++ [permission],by simp;omega⟩
      have add : alloc.vec.Vec.push v permission = .ok more := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      have next : body (⟨x::xs⟩,v) = .ok (.cont (⟨xs⟩,more)) := by
        simp [body,descriptor.Shape.guards_loop0_loop0.body,gx,permission_copy,add]
      rw [iterate_step next]
      obtain ⟨w,run,eq⟩ := ih more (by simp [more];omega)
      exact ⟨w,run,by simp [eq,more,gx]⟩

private theorem scan_guards (ms : List (Vec descriptor.WriteField)) (v : GuardList)
    (room : v.val.length + (AllGuards ms).length < UScalarTy.Usize.size) :
    ∃ w, descriptor.Shape.guards_loop0 ⟨ms⟩ v = .ok w ∧ w.val = v.val ++ AllGuards ms := by
  induction ms generalizing v with
  | nil => exact ⟨v,rfl,by simp [AllGuards]⟩
  | cons m ms ih =>
    have fields : AllGuards (m::ms) = m.val.filterMap (·.guard) ++ AllGuards ms := rfl
    rw [fields,List.length_append] at room
    obtain ⟨more,step,eq⟩ := field_guards m.val v (by omega)
    obtain ⟨w,run,h⟩ := ih more (by rw [eq,List.length_append];omega)
    let body := fun z : core.slice.iter.Iter (Vec descriptor.WriteField) × GuardList =>
      descriptor.Shape.guards_loop0.body z.1 z.2
    have next : body (⟨m::ms⟩,v) = .ok (.cont (⟨ms⟩,more)) := by
      simp only [body,descriptor.Shape.guards_loop0.body,core.slice.iter.IteratorSliceIter.next_cons,
        core.slice.iter.iter_eq_ok,alloc.vec.Vec.deref_eq,bind_ok,step]
    refine ⟨w,?_,by simp [fields,h,eq]⟩
    exact (iterate_step (n := ms.length+1) next).trans run

theorem guard_list (sh : descriptor.Shape)
    (room : (AllGuards sh.messages.val).length < UScalarTy.Usize.size) :
    ∃ v, descriptor.Shape.guards sh = .ok v ∧ v.val = AllGuards sh.messages.val := by
  obtain ⟨v,run,spec⟩ := scan_guards sh.messages.val (alloc.vec.Vec.new _) (by simpa using room)
  exact ⟨v,run,spec⟩

theorem guard_count (ms : List (Vec descriptor.WriteField)) :
    (AllGuards ms).length ≤ (ms.map (fun fs => fs.val.length)).sum := by
  induction ms with
  | nil => exact Nat.le_refl _
  | cons fs ms ih =>
    rw [List.map_cons,List.sum_cons]
    unfold AllGuards
    rw [List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (List.length_filterMap_le _ _) ih

#print axioms guard_list
end AuthzProof.SchemaRules
