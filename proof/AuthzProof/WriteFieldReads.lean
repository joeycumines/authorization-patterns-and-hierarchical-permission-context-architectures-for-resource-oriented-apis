module
public import AuthzProof.WrittenType

/-! §4.5. Index a member's child by its first occurrence in the queue of
    writable messages. Neither output-only edges nor resource identifiers
    can enter the queue. The latter can still bind an Update. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def Interned (v : Vec Str) (n : Str) (i : Std.Usize) (w : Vec Str) : Prop :=
  i.val = v.val.idxOf n ∧ InsertName v n (.Ok w)

theorem intern_exact (v : Vec Str) (n : Str) (room : v.val.length+1 < UScalarTy.Usize.size) :
    ∃ i w, descriptor.field_guards.intern v n = .ok (i,w) ∧
      ∀ j u, Interned v n j u ↔ j = i ∧ u = w := by
  let body := descriptor.field_guards.intern_loop.body v n
  suffices aux : ∀ (xs : List Str) (i : Std.Usize) (fuel : Nat),
      i.val + xs.length = v.val.length → v.val.drop i.val = xs → xs.length < fuel →
      ∃ j w, iterate body fuel i = .ok (j,w) ∧ j.val = i.val + xs.idxOf n ∧
        (if n ∈ xs then w = v else w.val = v.val ++ [n]) by
    obtain ⟨i,w,run,eq,post⟩ := aux v.val ⟨0,by decide⟩ _ (Nat.zero_add _) rfl v.bound
    have ix (j : Std.Usize) : j.val = v.val.idxOf n ↔ j = i :=
      ⟨fun h => UScalar.val_inj (by simpa using h.trans (by simpa using eq.symm)),
       fun h => by rw [h,eq];simp⟩
    refine ⟨i,w,run,fun j u => ?_⟩
    rw [Interned,ix,InsertName]
    by_cases hit : n ∈ v.val
    · rw [ite_eq_left hit] at post
      rw [pick_true hit,post];simp [Ok]
    rw [ite_eq_right hit] at post
    rw [pick_false hit]
    have unique (p : Vec Str) : p.val = v.val ++ [n] ↔ p = w :=
      ⟨fun h => Slice.val_inj (h.trans post.symm),fun e => e.symm ▸ post⟩
    simp only [Adds,unique,exists_eq_left,Ok,core.result.Result.Ok.injEq]
  intro xs
  induction xs with
  | nil =>
    intro i fuel len _ budget
    have stop : ¬ i < alloc.vec.Vec.len v := mt ShapeBound.below.mp (by simp at len;omega)
    let w : Vec Str := ⟨v.val ++ [n],by simpa using room⟩
    have push : alloc.vec.Vec.push v n = .ok w := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    cases fuel with
    | zero => omega
    | succ fuel =>
      refine ⟨i,w,iterate_done ?_,by simp,?_⟩
      · simp [body,descriptor.field_guards.intern_loop.body,stop,textClone,push]
      · simp;exact alloc.vec.Vec.push_eq_ok_iff.mp push
  | cons x xs ih =>
    intro i fuel len drop budget
    rw [List.length_cons] at len budget
    have lt : i.val < v.val.length := by omega
    have more : i < alloc.vec.Vec.len v := ShapeBound.below.mpr lt
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at drop
    have here : v.val[i.val]? = some x := by rw [List.getElem?_eq_getElem lt,drop.1]
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt v.bound⟩
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases same : x = n
      · refine ⟨i,v,iterate_done ?_,by simp [same],by simp [same]⟩
        simp [body,descriptor.field_guards.intern_loop.body,more,index_known here,Lookup.equal,same]
      have next : body i = .ok (.cont j) := by
        simp [body,descriptor.field_guards.intern_loop.body,more,index_known here,Lookup.equal,same,
          advance_known i j rfl]
      obtain ⟨k,w,run,pos,post⟩ := ih j fuel (by dsimp [j];omega) drop.2 (by omega)
      refine ⟨k,w,(iterate_step next).trans run,?_,by simpa [Ne.symm same] using post⟩
      rw [pos,List.idxOf_cons]
      simp [j,same,Nat.add_comm,Nat.add_left_comm]

abbrev FieldResult := Vec Str × descriptor.WriteField

def FinishField (v : Vec Str) (c : Column) (output : Bool) (guard : Option descriptor.Permission)
    (child : Option Str) : Ans FieldResult → Prop :=
  let field := fun idx => descriptor.WriteField.mk c.name idx c.repeated output c.real_oneof guard
  match child with
  | none => Ok (v,field none)
  | some name => Pick (output = true) (Ok (v,field none))
      (fun o => ∃ i w, Interned v name i w ∧ o = .Ok (w,field (some i)))

def MemberChild (s : Schema) (v : Vec Str) (c : Column) (output : Bool) (guard : Option descriptor.Permission) :=
  Then (WrittenType s c) (FinishField v c output guard)

/-- AIP-203's IDENTIFIER need not have OUTPUT_ONLY. Older declarations
    may instead carry only the name field of the resource descriptor. A
    nested field of the same spelling is not necessarily an identifier. -/
def Excluded (r : Resource) (m : Message) (c : Column) : Ans Bool → Prop :=
  Then (BehaviorFlag c ⟨3,by decide⟩) fun output =>
  Pick (output = true) (Ok true) <|
  Then (BehaviorFlag c ⟨8,by decide⟩) fun identifier =>
  Pick (identifier = true) (Ok true)
    (Ok (decide (m.name = r.message ∧ c.name = r.name_field)))

theorem excluded_gives (r : Resource) (m : Message) (c : Column) (fit : Fit c.options) :
    Gives Eq (descriptor.field_guards.excluded_from_writes r m c) (Excluded r m c) := by
  unfold descriptor.field_guards.excluded_from_writes Excluded
  refine tries (output_only_gives c fit) (fun _ _ => ?_) (by passes)
  refine pick (fun _ => ret rfl) (fun _ => ?_)
  refine tries (identifier_gives c fit) (fun _ _ => ?_) (by passes)
  refine pick (fun _ => ret rfl) (fun _ => ?_)
  by_cases same : m.name = r.message <;>
    simp only [Lookup.equal,bind_ok,same,decide_true,ite_true,decide_false,Bool.false_eq_true,
      ite_false,false_and,true_and] <;> exact ret rfl

def WriteMember (s : Schema) (r : Resource) (m : Message) (v : Vec Str) (c : Column) :
    Ans FieldResult → Prop :=
  Within s m.file fun f =>
  Then (Excluded r m c) fun output =>
  Then (FieldAuthzDecl s f c) fun
    | none => MemberChild s v c output none
    | some a =>
      Pick (output = true) (Refuse .InvalidField) <|
      Then (PermissionFor a r) fun permission => MemberChild s v c output (some permission)

private theorem oneof_copy (id : Option Str) :
    core.option.Option.clone alloc.string.CloneString id = .ok id := by
  cases id <;> rfl

set_option hygiene false in
macro "member_child" : tactic => `(tactic| (
  refine tries (written_type_gives linked fits c) (fun child _ => ?_) (by passes)
  cases child with
  | none =>
    simp only [bind_ok,textClone,oneof_copy]
    exact ret Paired.ok
  | some name =>
    obtain ⟨i,w,run,spec⟩ := intern_exact v name room
    cases output
    case true =>
      conv => arg 3; simp only [FinishField,pick_true trivial]
      simp only [ite_true,bind_ok,textClone,oneof_copy]
      exact ret Paired.ok
    case false =>
      conv => arg 3; ext; simp only [FinishField,Bool.false_eq_true,pick_false (not_false : ¬ False),
        spec,and_assoc,exists_and_left,exists_eq_left]
      simp only [Bool.false_eq_true,ite_false,bind_ok,run,textClone,oneof_copy]
      exact ret Paired.ok))

theorem write_member_gives {s : Schema} (linked : Linked s) (fits : FitsPackage s)
    (r : Resource) (plural : Short r.plural) (m : Message) (mem : m ∈ s.messages.val)
    (c : Column) (fit : Fit c.options) (v : Vec Str) (room : v.val.length+1 < UScalarTy.Usize.size) :
    Gives Paired (descriptor.field_guards.member s r m c v) (WriteMember s r m v c) := by
  have here := List.getElem?_eq_getElem (linked.placed.messages m mem)
  unfold descriptor.field_guards.member WriteMember
  refine within_gives here (tries (excluded_gives r m c fit) (fun output _ => ?_) (by passes))
  refine tries (field_authz_gives linked fits here c) (fun a guard => ?_) (by passes)
  cases a with
  | none => member_child
  | some a =>
    have short := guard_short guard
    refine pick (fun _ => ret .err) (fun _ => ?_)
    have cap : r.plural.bytes.val.length + 1 + a.operation.bytes.val.length < UScalarTy.Usize.size := by
      have big : limit + 1 + limit < UScalarTy.Usize.size := by decide
      unfold Short at *;omega
    refine tries (permission_for_gives a r cap) (fun _ _ => ?_) (by passes)
    member_child

theorem child_bound {s v c output guard w field}
    (step : MemberChild s v c output guard (.Ok (w,field)))
    {all : List Str} (cover : ∀ m ∈ s.messages.val, m.name ∈ all) (inv : QueueBound all v) :
    QueueBound all w := by
  obtain ⟨child,written,step⟩ := Then.ok step
  cases child with
  | none => cases step; exact inv
  | some name =>
    rcases step with ⟨_,eq⟩ | ⟨_,_,_,⟨_,insert⟩,eq⟩
    · cases eq; exact inv
    cases eq
    obtain ⟨target,mem,e⟩ := written_type_present written
    exact inv.insert (e ▸ cover target mem) insert

theorem member_bound {s r m v c w field}
    (step : WriteMember s r m v c (.Ok (w,field)))
    {all : List Str} (cover : ∀ m ∈ s.messages.val, m.name ∈ all) (inv : QueueBound all v) :
    QueueBound all w := by
  obtain ⟨_,_,step⟩ := step
  obtain ⟨_,_,step⟩ := Then.ok step
  obtain ⟨guard,_,step⟩ := Then.ok step
  cases guard with
  | none => exact child_bound step cover inv
  | some a =>
    rcases step with ⟨_,bad⟩ | ⟨_,step⟩
    · cases bad
    obtain ⟨_,_,step⟩ := Then.ok step
    exact child_bound step cover inv

#print axioms intern_exact
#print axioms write_member_gives
end AuthzProof.SchemaRules
