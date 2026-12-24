module
public import AuthzProof.AvailableBound
public import AuthzProof.CatalogRegisterMethods

/-! §4.5. The same key can be guarded on multiple fields. Register its
    first definition and require every later one to agree, including on
    resource messages for which this service has no writer. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives CatalogRegisterMethodsKeys descriptor.field_guards

def IncludeGuard (v : GuardList) (g : descriptor.Permission) (xs : List descriptor.Permission) :
    Ans GuardList → Prop :=
  match xs.find? (fun q => decide (q.key = g.key)) with
  | none => Adds v g Ok
  | some prior => Pick (KeyFieldsAgree prior g) (Ok v) (Refuse .ConflictingPermission)

private theorem add_definition (v : GuardList) (g : descriptor.Permission)
    (room : v.val.length + 1 < UScalarTy.Usize.size) :
    Gives Settled (add_guard_definition v g) (IncludeGuard v g v.val) := by
  suffices aux : ∀ (xs : List descriptor.Permission) (i : Std.Usize) (fuel : Nat),
      i.val + xs.length = v.val.length → v.val.drop i.val = xs → xs.length < fuel →
      Gives Settled (iterate (add_guard_definition_loop.body v g) fuel i) (IncludeGuard v g xs) from
    aux _ ⟨0,by decide⟩ _ (Nat.zero_add _) rfl v.bound
  intro xs
  induction xs with
  | nil =>
    intro i fuel len _ _
    cases fuel with
    | zero => omega
    | succ n =>
      have stop : ¬ i < alloc.vec.Vec.len v := mt ShapeBound.below.mp (by simp at len;omega)
      have push := alloc.vec.Vec.push_of_lt v g room
      have eq := alloc.vec.Vec.push_eq_ok_iff.mp push
      rw [iterate]
      simp only [add_guard_definition_loop.body,stop,ite_false,permission_copy,bind_ok,push]
      refine ⟨_,_,rfl,.ok,fun o => ⟨?_,fun same => ⟨_,eq,same⟩⟩⟩
      rintro ⟨w,hw,ok⟩
      cases Result.ok.inj ((alloc.vec.Vec.push_eq_ok_iff.mpr hw).symm.trans push)
      exact ok
  | cons x xs ih =>
    intro i fuel len state budget
    rw [List.length_cons] at len budget
    have lt : i.val < v.val.length := by omega
    have more : i < alloc.vec.Vec.len v := ShapeBound.below.mpr lt
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at state
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt v.bound⟩
    have at_x : v.val[i.val]? = some x := by rw [List.getElem?_eq_getElem lt,state.1]
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨b,run,iff⟩ := same_permission x g
      by_cases same : x.key = g.key
      · simp only [same,true_and] at iff
        rw [iterate]
        simp only [add_guard_definition_loop.body,more,ite_true,index_known at_x,
          bind_ok,run,Lookup.equal,IncludeGuard,List.find?_cons,same,decide_true]
        cases b with
        | true => rw [pick_true (iff.mp rfl)]; exact ret .ok
        | false => rw [pick_false (mt iff.mpr Bool.false_ne_true)]; exact ret .err
      · have next : add_guard_definition_loop.body v g i = .ok (.cont j) := by
          simp [add_guard_definition_loop.body,more,index_known at_x,Lookup.equal,same,advance_known i j rfl]
        rw [iterate_step next]
        have tail := ih j n (by dsimp [j];omega) state.2 (by omega)
        simpa [IncludeGuard,List.find?_cons,same] using tail

def GuardStep (v : GuardList) (g : descriptor.Permission) := IncludeGuard v g v.val

private theorem definition_growth {v g w} (h : GuardStep v g (.Ok w)) :
    w.val.length ≤ v.val.length + 1 := by
  unfold GuardStep IncludeGuard at h
  cases e : v.val.find? (fun q => decide (q.key = g.key)) <;> rw [e] at h
  · obtain ⟨_,eq,same⟩ := h; cases same; simp [eq]
  · rcases h with ⟨_,same⟩ | ⟨_,bad⟩
    · cases same;omega
    · cases bad

def ShapeDefinitions (v : GuardList) (sh : descriptor.Shape) :=
  Goes GuardStep Ok v (AllGuards sh.messages.val)

theorem add_definitions (v : GuardList) (sh : descriptor.Shape)
    (space : v.val.length + (AllGuards sh.messages.val).length < UScalarTy.Usize.size) :
    Gives Settled (add_guard_definitions v sh) (ShapeDefinitions v sh) := by
  obtain ⟨gs,run,val⟩ := guard_list sh (by omega)
  rw [add_guard_definitions,run,bind_ok,ShapeDefinitions,← val]
  rw [← val] at space
  refine each (body := fun p => add_guard_definitions_loop.body p.1 p.2)
    (V := Settled) (step := GuardStep) (stop := Ok)
    (fun xs out => out.val.length + xs.length < UScalarTy.Usize.size)
    (fun _ _ => ret (.done .ok)) (fun g xs out cap => ⟨?_,?_⟩) gs.val v space
  · rw [List.length_cons] at cap
    obtain ⟨_,_,call,h,spec⟩ := add_definition out g (by omega)
    simp only [add_guard_definitions_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,call]
    cases h with
    | ok => exact ⟨_,_,rfl,.on,spec⟩
    | err => exact ⟨_,_,rfl,.err .err,spec⟩
  · intro w step
    have := definition_growth step
    rw [List.length_cons] at cap;omega

abbrev ShapeRule := Resource → Ans descriptor.Shape → Prop

def Definitions (rule : ShapeRule) (rs : Slice Resource) :=
  Goes (fun v r => Then (rule r) (ShapeDefinitions v)) Ok (alloc.vec.Vec.new _) rs.val

theorem definitions_give_all (s : Schema) [NameTables.Indexed s] (rs : Slice Resource)
    (size : rs.val.length ≤ 2050 * 16777216)
    (fields : SchemaTotalBound.schemaFields s ≤ 16777216)
    (rule : ShapeRule) (read : ∀ r ∈ rs.val, Gives Eq (shape s r) (rule r)) :
    Gives Eq (definitions s rs) (Definitions rule rs) := by
  have small : ∀ r ∈ rs.val, ∀ sh, rule r (.Ok sh) → (AllGuards sh.messages.val).length ≤ 16777216 := by
    intro r mem sh h
    have exec := ((read r mem).iff _).mpr h
    exact Nat.le_trans (guard_count _) (Nat.le_trans (ShapeBound.shape_members exec) fields)
  have plenty : (2050 * 16777216 : Nat) * 16777216 < UScalarTy.Usize.size := by decide
  refine indexed (body := fun x => definitions_loop.body s rs x.1 x.2)
    (V := Eq) (step := fun v r => Then (rule r) (ShapeDefinitions v)) (stop := Ok) rs Prod.mk
    (fun xs v => v.val.length + xs.length * 16777216 < UScalarTy.Usize.size)
    (fun i eq v _ => ?_) (fun i j r xs v lt here next cap => ⟨?_,?_⟩) (alloc.vec.Vec.new _)
    (by simpa using Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16777216 size) plenty)
  · have stop : ¬ i < Slice.len rs := mt ShapeBound.below.mp (by omega)
    unfold definitions_loop.body
    simp only [ite_eq_right stop]
    exact ret (.done rfl)
  · have mem := List.mem_of_getElem? here
    unfold definitions_loop.body
    simp only [ite_eq_left (show i < Slice.len rs from ShapeBound.below.mpr lt)]
    refine known (slice_at here) (tries (read r mem) (fun sh h => ?_) (by passes))
    have := small r mem sh h
    rw [List.length_cons,Nat.succ_mul] at cap
    obtain ⟨_,_,run,view,spec⟩ := add_definitions v sh (by omega)
    simp only [run,bind_ok,advance_known i j next]
    cases view with
    | ok => exact ⟨_,_,rfl,.on,spec⟩
    | err => exact ⟨_,_,rfl,.err rfl,spec⟩
  · intro out success
    obtain ⟨sh,h,added⟩ := Then.ok success
    have limit := small r (List.mem_of_getElem? here) sh h
    have grew := traversal_bound added (fun w => w.val.length) 1 out.val.length
      (fun _ e => by cases e;exact Nat.le_refl _) (fun _ _ _ _ step => definition_growth step)
    rw [List.length_cons,Nat.succ_mul] at cap
    simp at grew;omega

#print axioms definitions_give_all
end AuthzProof.SchemaRules
