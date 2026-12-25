module
public import AuthzProof.RequirementBinding

/-! §4.2. **A requirement that names no field still targets one.** It targets `name`, then `parent`, then the name of the first resource
    that the request carries. Which field that is depends on the request message alone: what a reference on it says is read afterwards, as
    for a field that the requirement names. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def ResolveType (rs : Vec Resource) (stated : Str) (ref : Option Str) (k : Str → Ans α → Prop) :=
  let checked := Then (RequiredType rs stated) k
  Pick (stated.bytes.val = [])
    (match ref with
    | none => Refuse .InvalidReference
    | some name => k name)
    (match ref with
    | none => checked
    | some name => Pick (name ≠ stated) (Refuse .InvalidReference) checked)

/-- A field holds one message, and that message is this resource. -/
def CarriesResource (rs : Vec Resource) (c : Column) (r : Resource) : Prop :=
  c.kind = ⟨11,by decide⟩ ∧ c.repeated = false ∧ ∃ message, c.type_name = some message ∧ ResourceMessage rs message (some r)

/-- The name of the first resource among these fields. -/
def Carried (rs : Vec Resource) (cs : List Column) : Option Str → Prop
  | none => ∀ c ∈ cs, ¬ ∃ r, CarriesResource rs c r
  | some path => ∃ c, Scan.First (fun c => ∃ r, CarriesResource rs c r) cs c ∧ ∃ r, CarriesResource rs c r ∧ SchemaDecodeExact.Qualified c.name r.name_field path

def DefaultTarget (m : Message) (rs : Vec Resource) : Option Str → Prop :=
  Pick (HasField m pb%"name") (· = some pb%"name") <|
  Pick (HasField m pb%"parent") (· = some pb%"parent") (Carried rs m.fields.val)

theorem CarriesResource.unique {rs c r r'} (h : CarriesResource rs c r) (h' : CarriesResource rs c r') : r = r' := by
  obtain ⟨_,_,_,ty,found⟩ := h
  obtain ⟨_,_,_,ty',found'⟩ := h'
  cases ty.symm.trans ty'
  exact Option.some.inj (Scan.Lookup.unique found found')

theorem Carried.unique {rs cs o o'} (h : Carried rs cs o) (h' : Carried rs cs o') : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some _ => obtain ⟨c,first,_⟩ := h'; exact (h c first.mem first.1).elim
  | some _ =>
    obtain ⟨c,first,r,one,path⟩ := h
    cases o' with
    | none => exact (h' c first.mem first.1).elim
    | some _ =>
      obtain ⟨_,first',_,one',path'⟩ := h'
      cases first.unique first'
      cases one.unique one'
      exact congrArg some (path.unique path')

private theorem carried_gives {rs : Vec Resource} (sizes : SizedList rs) (cs : List Column) (short : ∀ c ∈ cs, Short c.name) :
    ∃ o, loop (descriptor.register.default_target_loop.body rs) ⟨cs⟩ = .ok o ∧ Carried rs cs o := by
  suffices ∃ n o, n ≤ cs.length + 1 ∧ Runs (descriptor.register.default_target_loop.body rs) ⟨cs⟩ n (.ok o) ∧ Carried rs cs o by
    obtain ⟨_,o,bound,run,spec⟩ := this
    exact ⟨o,run.iterate_eq bound,spec⟩
  induction cs with
  | nil => exact ⟨1,none,Nat.le_refl _,.done rfl,nofun⟩
  | cons c cs ih =>
    have skip (go : descriptor.register.default_target_loop.body rs ⟨c :: cs⟩ = .ok (.cont ⟨cs⟩)) (no : ¬ ∃ r, CarriesResource rs c r) :
        ∃ n o, n ≤ (c :: cs).length + 1 ∧ Runs (descriptor.register.default_target_loop.body rs) ⟨c :: cs⟩ n (.ok o) ∧ Carried rs (c :: cs) o := by
      obtain ⟨n,o,bound,run,spec⟩ := ih fun x m => short x (List.mem_cons_of_mem _ m)
      refine ⟨n+1,o,Nat.succ_le_succ bound,.cont go run,?_⟩
      cases o with
      | none =>
        intro x m
        rcases List.mem_cons.mp m with rfl | m
        · exact no
        · exact spec x m
      | some path => obtain ⟨x,first,rest⟩ := spec; exact ⟨x,Scan.First.cons.mpr (.inr ⟨no,first⟩),rest⟩
    by_cases message : c.kind = ⟨11,by decide⟩ ∧ c.repeated = false
    case neg =>
      refine skip ?_ fun ⟨_,kind,one,_⟩ => message ⟨kind,one⟩
      by_cases kind : c.kind = ⟨11,by decide⟩
      · have rep : c.repeated = true := by
          cases e : c.repeated
          · exact (message ⟨kind,e⟩).elim
          rfl
        simp [descriptor.register.default_target_loop.body,core.slice.iter.IteratorSliceIter.next_cons,kind,rep]
      simp [descriptor.register.default_target_loop.body,core.slice.iter.IteratorSliceIter.next_cons,kind]
    cases ty : c.type_name with
    | none =>
      refine skip ?_ fun ⟨_,_,_,_,some_,_⟩ => by rw [ty] at some_; cases some_
      simp [descriptor.register.default_target_loop.body,core.slice.iter.IteratorSliceIter.next_cons,message.1,message.2,ty]
    | some id =>
      obtain ⟨r,_,run,rfl,only⟩ := resource_message rs id
      have found := (only _).mpr rfl
      cases r with
      | none =>
        refine skip ?_ fun ⟨r,_,_,_,some_,hit⟩ => by
          rw [ty] at some_; cases some_
          exact nomatch Scan.Lookup.unique found hit
        simp [descriptor.register.default_target_loop.body,core.slice.iter.IteratorSliceIter.next_cons,message.1,message.2,ty,run]
      | some r =>
        have carries : CarriesResource rs c r := ⟨message.1,message.2,id,ty,found⟩
        have first := short c List.mem_cons_self
        have second := (sizes r (Scan.First.mem (show Scan.First (fun r => r.message = id) rs.val r from found))).2.2.2.1
        have max : limit + 1 + limit < UScalarTy.Usize.size := by decide
        obtain ⟨path,made,spec⟩ := SchemaDecodeExact.qualified_total c.name r.name_field (by unfold Short at *;omega)
        refine ⟨1,some path,by simp,.done ?_,c,Scan.First.cons.mpr (.inl ⟨rfl,_,carries⟩),r,carries,spec⟩
        simp [descriptor.register.default_target_loop.body,core.slice.iter.IteratorSliceIter.next_cons,message.1,message.2,ty,run,alloc.string.String.deref,alloc.string.String.as_str,made]

theorem default_gives {s : Schema} (names : FieldsKnown s) {m} (mem : m ∈ s.messages.val) {rs} (sizes : SizedList rs) :
    Gives Eq (descriptor.register.default_target m rs) (DefaultTarget m rs) := by
  unfold descriptor.register.default_target DefaultTarget
  obtain ⟨_,name,test⟩ := has_field m pb%"name"
  obtain ⟨_,parent,above⟩ := has_field m pb%"parent"
  refine known rfl (known name (pick_iff test (fun _ => ret rfl) (fun _ => ?_)))
  refine known rfl (known parent (pick_iff above (fun _ => ret rfl) (fun _ => ?_)))
  exact of_total (carried_gives sizes _ (names m mem)) fun _ _ => Carried.unique

#print axioms default_gives
end AuthzProof.SchemaRules
