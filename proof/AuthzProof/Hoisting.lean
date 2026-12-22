module
public import AuthzProof.BatchFields

/-! §4.2. A shared path enters its child just after the first repeated
    component. Hoisting may not change the type, multiplicity, or either
    arm of a resource reference. Check both target and condition paths. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def Enters (xs : List PathPart) (out : Option Str) : Prop :=
  out = (xs[(xs.map (·.repeated)).idxOf true + 1]?).map (·.name)

private theorem enters_give (ps : Segments) :
    Gives Eq (descriptor.register.item_first_field_loop ps ⟨0,by decide⟩) (Enters ps.val) := by
  let body := descriptor.register.item_first_field_loop.body ps
  suffices aux : ∀ (xs : List PathPart) (i : Std.Usize) (fuel : Nat),
      i.val + xs.length = ps.val.length → ps.val.drop i.val = xs → xs.length < fuel →
      (xs ≠ [] ∨ i.val = 0) → Gives Eq (iterate body fuel i) (Enters xs) from
    aux _ ⟨0,by decide⟩ _ (Nat.zero_add _) rfl ps.bound (.inr rfl)
  intro xs
  induction xs with
  | nil =>
    intro i fuel _ _ budget initial
    have zero : i.val = 0 := initial.resolve_left (by simp)
    cases fuel with
    | zero => omega
    | succ n =>
      have stop : ¬ (⟨1,by decide⟩ : Std.Usize) < alloc.vec.Vec.len ps := by
        intro lt;have := ShapeBound.below.mp lt;simp_all;omega
      have run : body i = .ok (.done none) := by
        simp [body,descriptor.register.item_first_field_loop.body,
          advance_known i ⟨1,by decide⟩ (by simp [zero]),stop]
      rw [iterate_done run];exact ret rfl
  | cons x xs ih =>
    intro i fuel len drop budget _
    rw [List.length_cons] at len budget
    have lt : i.val < ps.val.length := by omega
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt ps.bound⟩
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at drop
    have top : ps.val[i.val]? = some x := by rw [List.getElem?_eq_getElem lt,drop.1]
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases xs with
      | nil =>
        have stop : ¬ j < alloc.vec.Vec.len ps := mt ShapeBound.below.mp (by dsimp [j];simp at len;omega)
        have run : body i = .ok (.done none) := by
          simp [body,descriptor.register.item_first_field_loop.body,advance_known i j rfl,stop]
        rw [iterate_done run]
        conv => arg 3;ext;simp [Enters]
        exact ret rfl
      | cons y ys =>
        rw [List.length_cons] at len
        have more : j < alloc.vec.Vec.len ps := ShapeBound.below.mpr (by dsimp [j];omega)
        have child : ps.val[j.val]? = some y := by simpa [j] using congrArg List.head? drop.2
        cases rep : x.repeated with
        | true =>
          have run : body i = .ok (.done (some y.name)) := by
            simp [body,descriptor.register.item_first_field_loop.body,advance_known i j rfl,
              more,index_known top,rep,slice_at child,textClone]
          rw [iterate_done run]
          conv => arg 3;ext;simp [Enters,rep]
          exact ret rfl
        | false =>
          have go : body i = .ok (.cont j) := by
            simp [body,descriptor.register.item_first_field_loop.body,advance_known i j rfl,more,index_known top,rep]
          rw [iterate_step go]
          refine (ih j fuel (by simp [j];omega) drop.2 (by omega) (.inl (by simp))).same ?_
          intro o; simp [Enters,rep,List.idxOf_cons]

def Entered (path : Str) (field : Option Str) : Prop :=
  ∃ parts, FieldPath path parts ∧
    match parts with | none => field = none | some ps => Enters ps.val field

theorem entered_gives (path : Str) :
    Gives Eq (descriptor.register.item_first_field path) (Entered path) := by
  unfold descriptor.register.item_first_field Entered
  refine bind_fact (path_gives path) (fun parts _ => ?_)
  cases parts with
  | none => exact ret rfl
  | some ps => exact enters_give ps

theorem reference_same (a b : Option (Str × Bool)) :
    ∃ yes, descriptor.register.same_reference a b = .ok yes ∧ (yes = true ↔ a = b) := by
  rcases a with _ | ⟨a,c⟩ <;> rcases b with _ | ⟨b,d⟩ <;>
    first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩ | skip
  by_cases eq : a = b <;> cases c <;> cases d <;>
    simp [descriptor.register.same_reference,Lookup.equal,eq]

theorem option_same (a b : Option Str) :
    ∃ yes, descriptor.register.same_type a b = .ok yes ∧ (yes = true ↔ a = b) := by
  cases a <;> cases b <;> simp [descriptor.register.same_type,Lookup.equal]

def HoistedPair (s : Schema) (input child : Message) (a b : Column) :=
  Pick (a.kind ≠ b.kind) (Refuse .InvalidMethodShape) <|
  Pick (a.repeated ≠ b.repeated) (Refuse .InvalidMethodShape) <|
  Pick (a.type_name = b.type_name)
    (Pick (a.kind = ⟨9,by decide⟩)
      (Then (ReferenceInfo s input.file a) fun top =>
        Then (ReferenceInfo s child.file b) fun down => Checked (top = down) .InvalidMethodShape)
      (Ok ()))
    (Refuse .InvalidMethodShape)

def HoistedPath (s : Schema) (input child : Message) (v : Vec Str) (path : Str) (o : Ans Unit) :=
  ∃ id, Entered path id ∧
    (match id with
    | none => Ok ()
    | some name => Pick (name ∈ v.val)
      (ColumnNamed input name fun top => ColumnNamed child name fun down =>
        match top,down with
        | some a,some b => HoistedPair s input child a b
        | _,_ => Ok ())
      (Ok ())) o

theorem hoisted_path_gives {s : Schema} (linked : Linked s) {input child}
    (outer : input ∈ s.messages.val) (inner : child ∈ s.messages.val) (v : Vec Str) (path : Str) :
    Gives Eq (descriptor.register.Schema.check_hoisted_path s input child path v)
      (HoistedPath s input child v path) := by
  unfold descriptor.register.Schema.check_hoisted_path HoistedPath
  refine bind_fact (entered_gives path) (fun id _ => ?_)
  cases id with
  | none => exact ret rfl
  | some name =>
    refine pick_test (field_contains v name) (fun _ => known rfl ?_) (fun _ => ret rfl)
    refine column_named (fun top _ => column_named (fun down _ => ?_))
    rcases top with _ | a <;> rcases down with _ | b <;> try exact ret rfl
    refine pick_iff bne_iff_ne (fun _ => ret rfl) (fun _ => ?_)
    refine pick_iff bne_iff_ne (fun _ => ret rfl) (fun _ => ?_)
    refine pick_test (option_same _ _) (fun _ => ?_) (fun _ => ret rfl)
    refine pick (fun _ => ?_) (fun _ => ret rfl)
    refine tries (reference_info_gives linked (linked.placed.messages input outer) a)
      (fun top _ => ?_) (by passes)
    exact tries (reference_info_gives linked (linked.placed.messages child inner) b)
      (fun down _ => pick_test (reference_same top down) (fun _ => ret rfl) (fun _ => ret rfl)) (by passes)

def IfHoisted (s : Schema) (input child : Message) (v : Vec Str) (path : Option Str)
    (next : Ans Unit → Prop) :=
  match path with | none => next | some p => Then (HoistedPath s input child v p) (fun _ => next)

def HoistedRequirement (s : Schema) (input child : Message) (v : Vec Str) (req : descriptor.Requirement) :=
  IfHoisted s input child v (TargetPath req.binding.target) <|
    IfHoisted s input child v req.condition (Ok ())

theorem hoisted_requirement_gives {s : Schema} (linked : Linked s) {input child}
    (outer : input ∈ s.messages.val) (inner : child ∈ s.messages.val) (v : Vec Str)
    (req : descriptor.Requirement) :
    Gives Eq (descriptor.register.Schema.check_hoisted_requirement s input child req v)
      (HoistedRequirement s input child v req) := by
  unfold descriptor.register.Schema.check_hoisted_requirement HoistedRequirement IfHoisted
  rw [target_path,bind_ok]
  cases TargetPath req.binding.target
  case' some path => refine tries (hoisted_path_gives linked outer inner v path) (fun _ _ => ?_) (by passes)
  all_goals
    cases req.condition with
    | none => exact ret rfl
    | some path => exact tries (hoisted_path_gives linked outer inner v path) (fun _ _ => ret rfl) (by passes)

#print axioms hoisted_requirement_gives
end AuthzProof.SchemaRules
