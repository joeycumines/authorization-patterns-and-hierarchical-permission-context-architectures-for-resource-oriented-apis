module
public import AuthzProof.AttachShape

/-! §4.2. Infer the effect from *all* declared checks, including guards
    that need not fire on this call. ADMIN alone is not evidence of a
    read-only operation, but unlike EXECUTE it permits NO_SIDE_EFFECTS. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def GuardPermissions : Option descriptor.Writer → List descriptor.Permission
  | none => []
  | some w => AllGuards w.shape.messages.val

abbrev ChecksOf (m : descriptor.Method) :=
  m.requirements.val.map (·.permission) ++ GuardPermissions m.writer

def MutatingClass (c : descriptor.AccessClass) : Prop :=
  c = .Create ∨ c = .Update ∨ c = .Delete ∨ c = .Execute

def HasMutation (ps : List descriptor.Permission) := ∃ p ∈ ps, MutatingClass p.class
def HasDelete (ps : List descriptor.Permission) := ∃ p ∈ ps, p.class = .Delete
def OnlyReads (ps : List descriptor.Permission) := ∀ p ∈ ps, p.class = .Read

def Mutates (m : descriptor.Method) (b : Bool) := b = true ↔ HasMutation (ChecksOf m)

def DeclaredEffect (m : descriptor.Method) (free : Bool) : descriptor.MethodEffect → Prop :=
  Pick (OnlyReads (ChecksOf m) ∨ free = true ∧ ¬ HasMutation (ChecksOf m))
    (· = .ReadOnly) (Pick (HasDelete (ChecksOf m)) (· = .Destructive) (· = .Mutating))

theorem class_mutates (c : descriptor.AccessClass) :
    ∃ b, descriptor.register.class_mutates c = .ok b ∧ (b = true ↔ MutatingClass c) := by
  cases c <;> first | exact ⟨false,rfl,by simp [MutatingClass]⟩ | exact ⟨true,rfl,by simp [MutatingClass]⟩

private theorem required_mutation (rs : Vec descriptor.Requirement) :
    ∃ b, descriptor.register.requirements_mutate rs = .ok b ∧
      (b = true ↔ HasMutation (rs.val.map (·.permission))) := by
  have meaning : HasMutation (rs.val.map (·.permission)) ↔
      ∃ r ∈ rs.val, MutatingClass r.permission.class := by
    constructor
    · rintro ⟨p,mem,ok⟩
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      exact ⟨r,hr,ok⟩
    · exact fun ⟨r,hr,ok⟩ => ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,ok⟩
  rw [meaning]
  refine indexed_any rs (descriptor.register.requirements_mutate_loop.body rs)
    (fun r => MutatingClass r.permission.class) ?_ ?_
  · intro i eq
    have stop : ¬ i < Slice.len rs := mt ShapeBound.below.mp (by omega)
    simp [descriptor.register.requirements_mutate_loop.body,stop]
  intro i j x _ here next
  have more : i < Slice.len rs := ShapeBound.below.mpr (List.getElem?_eq_some_iff.mp here).1
  obtain ⟨b,run,test⟩ := class_mutates x.permission.class
  simp only [descriptor.register.requirements_mutate_loop.body,more,ite_true,slice_at here,bind_ok,run,
    advance_known i j next]
  cases b
  · exact .inr ⟨mt test.mpr Bool.false_ne_true,rfl⟩
  exact .inl ⟨test.mp rfl,rfl⟩

private theorem guard_mutation (writer : Option descriptor.Writer)
    (fits : ∀ w, writer = some w → SmallWriter w) :
    ∃ b, descriptor.register.writer_guards_mutate writer = .ok b ∧
      (b = true ↔ HasMutation (GuardPermissions writer)) := by
  cases writer with
  | none => exact ⟨false,rfl,by simp [HasMutation,GuardPermissions]⟩
  | some w =>
    obtain ⟨gs,run,eq⟩ := guard_list w.shape (Nat.lt_of_le_of_lt (fits w rfl).2.1 (by decide))
    simp only [descriptor.register.writer_guards_mutate,run,bind_ok,GuardPermissions,← eq]
    refine Scan.any descriptor.register.writer_guards_mutate_loop.body
      (fun p => MutatingClass p.class) rfl ?_ gs.val
    intro p ps
    obtain ⟨b,test,truth⟩ := class_mutates p.class
    simp only [descriptor.register.writer_guards_mutate_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
      bind_ok,test]
    cases b
    · exact .inr ⟨mt truth.mpr Bool.false_ne_true,rfl⟩
    exact .inl ⟨truth.mp rfl,rfl⟩

theorem mutates_gives {m} (fit : SmallMethod m) :
    Gives Eq (descriptor.register.has_mutating_requirement m.requirements m.writer) (Mutates m) := by
  obtain ⟨a,req,first⟩ := required_mutation m.requirements
  obtain ⟨b,guards,last⟩ := guard_mutation m.writer fit.2.2.1
  have combined : HasMutation (ChecksOf m) ↔ a = true ∨ b = true := by
    rw [first,last]
    simp [HasMutation,ChecksOf,List.mem_append,or_and_right,exists_or]
  have run : descriptor.register.has_mutating_requirement m.requirements m.writer = .ok (a || b) := by
    cases a <;> simp [descriptor.register.has_mutating_requirement,req,guards]
  exact ⟨_,_,run,rfl,fun x => by rw [Mutates,combined,← Bool.or_eq_true];cases x <;> simp⟩

private abbrev Flags := Bool × Bool × Bool

private def Summary (ps : List descriptor.Permission) (f : Flags) :=
  (f.1 = true ↔ OnlyReads ps) ∧ (f.2.1 = true ↔ HasDelete ps) ∧ (f.2.2 = true ↔ HasMutation ps)

private theorem summaries {α : Type} (permit : α → descriptor.Permission)
    (body : core.slice.iter.Iter α × Flags → Result (ControlFlow (core.slice.iter.Iter α × Flags) Flags))
    (stop : ∀ f, body (⟨[]⟩,f) = .ok (.done f))
    (turn : ∀ x xs f, ∃ g, body (⟨x::xs⟩,f) = .ok (.cont (⟨xs⟩,g)) ∧
      (g.1 = true ↔ f.1 = true ∧ (permit x).class = .Read) ∧
      (g.2.1 = true ↔ f.2.1 = true ∨ (permit x).class = .Delete) ∧
      (g.2.2 = true ↔ f.2.2 = true ∨ MutatingClass (permit x).class))
    (xs : List α) (prior : List descriptor.Permission) (f : Flags) (start : Summary prior f) :
    ∃ out, loop body (⟨xs⟩,f) = .ok out ∧ Summary (prior ++ xs.map permit) out := by
  induction xs generalizing prior f with
  | nil =>
    exact ⟨f,iterate_done (n := 0) (stop f),by simpa using start⟩
  | cons x xs ih =>
    obtain ⟨g,go,read,del,mutation⟩ := turn x xs f
    have added : Summary (prior ++ [permit x]) g := by
      unfold Summary
      rw [read,del,mutation,start.1,start.2.1,start.2.2]
      simp [OnlyReads,HasDelete,HasMutation,List.mem_append,or_and_right,exists_or]
      grind
    obtain ⟨out,run,post⟩ := ih _ g added
    exact ⟨out,(iterate_step go).trans run,by simpa using post⟩

private theorem req_flags (rs : Vec descriptor.Requirement) :
    ∃ f, descriptor.register.derive_effect_loop0 ⟨rs.val⟩ true false false = .ok f ∧
      Summary (rs.val.map (·.permission)) f := by
  refine summaries (fun r : descriptor.Requirement => r.permission)
    (fun t => descriptor.register.derive_effect_loop0.body t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun _ => rfl) ?_ rs.val [] (true,false,false)
    (by simp [Summary,OnlyReads,HasMutation,HasDelete])
  rintro ⟨⟨key,id,op,cls,ex⟩,b,c⟩ xs ⟨r,d,u⟩
  cases cls <;> refine ⟨_,rfl,?_⟩ <;> simp [MutatingClass]

private theorem guard_flags (gs : GuardList) (prior : List descriptor.Permission) (f : Flags)
    (start : Summary prior f) :
    ∃ out, descriptor.register.derive_effect_loop1 ⟨gs.val⟩ f.1 f.2.1 f.2.2 = .ok out ∧
      Summary (prior ++ gs.val) out := by
  have step := summaries id
    (fun t => descriptor.register.derive_effect_loop1.body t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun _ => rfl) (fun p xs flags => ?_) gs.val prior f start
  · rw [List.map_id] at step;exact step
  obtain ⟨key,ty,op,cls,ex⟩ := p
  obtain ⟨r,d,u⟩ := flags
  cases cls <;> refine ⟨_,rfl,?_⟩ <;> simp [MutatingClass]

private theorem effect_finish (m : descriptor.Method) (free r d u : Bool)
    (flags : Summary (ChecksOf m) (r,d,u)) :
    Gives Eq (if r then Result.ok .ReadOnly else if free then
        if u then if d then Result.ok .Destructive else Result.ok .Mutating else Result.ok .ReadOnly
      else if d then Result.ok .Destructive else Result.ok .Mutating) (DeclaredEffect m free) := by
  unfold DeclaredEffect
  rw [← flags.1,← flags.2.1,← flags.2.2]
  cases r <;> cases d <;> cases u <;> cases free <;>
    simp [pick_true trivial,pick_false (not_false : ¬ False)] <;> exact ret rfl

theorem effect_gives {m} (fit : SmallMethod m) (free : Bool) :
    Gives Eq (descriptor.register.derive_effect m.requirements m.writer free) (DeclaredEffect m free) := by
  obtain ⟨⟨r,d,u⟩,first,init⟩ := req_flags m.requirements
  unfold descriptor.register.derive_effect
  simp only [core.slice.iter.iter_eq_ok,bind_ok,first]
  cases writer : m.writer with
  | none => exact effect_finish m free r d u (by simpa [ChecksOf,GuardPermissions,writer] using init)
  | some w =>
    obtain ⟨gs,call,eq⟩ := guard_list w.shape (Nat.lt_of_le_of_lt (fit.2.2.1 w writer).2.1 (by decide))
    obtain ⟨⟨r,d,u⟩,run,post⟩ := guard_flags gs _ _ init
    exact known call (known run (effect_finish m free r d u (by simpa [ChecksOf,GuardPermissions,writer,eq] using post)))

#print axioms mutates_gives
#print axioms effect_gives
end AuthzProof.SchemaRules
