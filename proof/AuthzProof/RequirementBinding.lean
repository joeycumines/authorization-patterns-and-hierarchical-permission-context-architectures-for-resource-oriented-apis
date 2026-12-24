module
public import AuthzProof.RequirementKeys

/-! §4.2. A parent reference supplies the parent itself and uses the
    projected domain. `parent_target` derives the parent from a supplied
    resource and therefore retains the resource patterns for binding. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def Access (value : Nat) : Ans descriptor.AccessClass → Prop :=
  match value with
  | 1 => Ok .Read
  | 2 => Ok .Create
  | 3 => Ok .Update
  | 4 => Ok .Delete
  | 5 => Ok .Admin
  | 6 => Ok .Execute
  | _ => Refuse .InvalidMethodShape

theorem access_gives (n : Std.U64) :
    Gives Eq (descriptor.register.read_access_class n) (Access n.val) := by
  rcases n with ⟨_|_|_|_|_|_|_|n,h⟩ <;> exact ret rfl

def ConditionPath (s : Schema) (input : Message) (r : Record) : Ans (Option Str) → Prop :=
  Pick (Has r (tag 6))
    (Then (Record.StringMeaning r (tag 6)) fun path =>
      Pick (path.bytes.val = []) (Refuse .InvalidMethodShape) <|
      Then (ResolvePath s input path) fun (field,repeats) =>
      Pick (repeats.val > 1) (Refuse .InvalidMethodShape) <|
      Pick (field.field.kind ≠ ⟨8,by decide⟩) (Refuse .InvalidMethodShape) <|
      Pick (field.field.repeated = true) (Refuse .InvalidMethodShape) (Ok (some path)))
    (Ok none)

theorem condition_gives (s : Schema) [NameTables.Indexed s] (input : Message) (r : Record) :
    Gives Eq (descriptor.register.read_requirement_condition s input r) (ConditionPath s input r) := by
  unfold descriptor.register.read_requirement_condition ConditionPath
  refine pick_test (has_known _ _) (fun _ => ?_) (fun _ => ret rfl)
  refine tries (string_gives _ _) (fun path _ => known (textIsEmpty path)
    (pick_known (fun _ => ret rfl) (fun _ => ?_))) (by passes)
  refine tries (resolve_path_gives s input _) (fun f _ => ?_) (by passes)
  obtain ⟨field,n⟩ := f
  exact pick_iff (Iff.rfl : n > (⟨1,by decide⟩ : Std.Usize) ↔ n.val > 1) (fun _ => ret rfl)
    (fun _ => pick_iff bne_iff_ne (fun _ => ret rfl) fun _ => pick (fun _ => ret rfl) (fun _ => ret rfl))

theorem located_file {s : Schema} (linked : Ready s) {input path field count}
    (h : ResolvePath s input path (.Ok (field,count))) : field.file.val < s.files.val.length := by
  obtain ⟨m,mem,_,eq,_⟩ := resolved_origin h
  rw [eq];exact linked.message_file m mem

def IsParent (s : Schema) (input : Message) (path : Str) : Ans Bool → Prop :=
  Then (ResolvePath s input path) fun (f,_) =>
  Then (ReferenceInfo s f.file f.field) fun
    | none => Ok false
    | some (_,parent) => Ok parent

theorem parent_gives {s : Schema} (linked : Ready s) (input : Message) (path : Str) :
    Gives Eq (descriptor.register.is_parent_reference s input path) (IsParent s input path) := by
  unfold descriptor.register.is_parent_reference IsParent
  refine tries (resolve_path_gives s input path) (fun f read => ?_) (by passes)
  obtain ⟨f,n⟩ := f
  refine tries (reference_info_gives linked (located_file linked read) _) (fun ref _ => ?_) (by passes)
  rcases ref with _ | ⟨_,_|_⟩ <;> exact ret rfl

def TargetKind (s : Schema) (input : Message) (path : Str) (parent : Bool) : Ans descriptor.Target → Prop :=
  Pick (path.bytes.val = []) (Ok .Root) <|
  Pick (parent = true) (Ok (.ParentOf path)) <|
  Then (IsParent s input path) fun direct =>
  Pick (direct = true) (Ok (.Parent path)) (Ok (.Resource path))

theorem target_kind {s : Schema} (linked : Ready s) (input : Message) (path : Str) (parent : Bool) :
    Gives Eq (descriptor.register.Schema.resolve_requirement_target_kind s input path parent)
      (TargetKind s input path parent) := by
  unfold descriptor.register.Schema.resolve_requirement_target_kind TargetKind
  refine known (textIsEmpty path) (pick_known (fun _ => ret rfl) (fun _ => pick (fun _ => ret rfl) (fun _ => ?_)))
  exact tries (parent_gives linked input path) (fun _ _ => pick (fun _ => ret rfl) (fun _ => ret rfl)) (by passes)

def TypePatterns (rs : Vec Resource) (id : Str) := FromResource rs id fun r => Ok r.patterns

theorem type_patterns (rs : Vec Resource) (id : Str) :
    Gives Eq (descriptor.register.plural_patterns rs id) (TypePatterns rs id) := by
  unfold descriptor.register.plural_patterns TypePatterns
  exact from_resource (fun r _ => known (patterns_copy r.patterns) (ret rfl)) rfl

def RootPatterns : Vec Pattern :=
  ⟨[⟨alloc.vec.Vec.new _⟩],by change 1 < UScalarTy.Usize.size;decide⟩

def PatternsFor (s : Schema) (input : Message) (rs : Vec Resource) (id path : Str) (parent : Bool) :=
  Pick (path.bytes.val = []) (Ok RootPatterns) <|
  Pick (parent = true) (TypePatterns rs id) <|
  Then (IsParent s input path) fun direct =>
  Pick (direct = true)
    (Then (TypePatterns rs id) fun ps o => ∃ parents, Parents ps parents ∧ o = .Ok parents)
    (TypePatterns rs id)

theorem patterns_for {s : Schema} (linked : Ready s) (input : Message) (rs : Vec Resource)
    (id path : Str) (parent : Bool) :
    Gives Eq (descriptor.register.Schema.resolve_requirement_patterns s input rs id path parent)
      (PatternsFor s input rs id path parent) := by
  unfold descriptor.register.Schema.resolve_requirement_patterns PatternsFor
  refine known (textIsEmpty path) (pick_known (fun _ => ret rfl)
    (fun _ => pick (fun _ => type_patterns rs id) (fun _ => ?_)))
  refine tries (parent_gives linked input path) (fun _ _ => pick (fun _ => ?_) (fun _ => type_patterns rs id))
    (by passes)
  exact tries (type_patterns rs id) (fun ps _ => bind_fact (parents_give ps) (fun _ _ => ret rfl)) (by passes)

theorem patterns_small {s input rs id path parent ps} (sizes : SizedList rs)
    (read : PatternsFor s input rs id path parent (.Ok ps)) : Few ps.val := by
  have bound {v} (h : TypePatterns rs id (.Ok v)) : Few v.val := by
    obtain ⟨r,mem,eq⟩ := FromResource.ok h
    cases eq;exact (sizes r mem).2.2.2.2.1
  rcases read with ⟨_,eq⟩ | ⟨_,⟨_,h⟩ | ⟨_,read⟩⟩
  · cases eq;exact ⟨by change 1 ≤ 64;decide,fun p m => by cases List.mem_singleton.mp m; exact Regular.empty rfl⟩
  · exact bound h
  obtain ⟨_,_,⟨_,h⟩ | ⟨_,h⟩⟩ := Then.ok read
  · obtain ⟨_,types,_,parents,eq⟩ := Then.ok h
    cases eq;exact ⟨Nat.le_trans (by simpa using parents_length parents) (bound types).1,parents_regular parents (by simp) (bound types).2⟩
  exact bound h

def RequirementVars (rs : Vec Resource) (id path : Str) (parent : Bool)
    (access : descriptor.AccessClass) (per : Bool) (vars : Vec Str) : Ans Unit → Prop :=
  Pick (vars.val = []) (Ok ()) <|
  Pick (access = .Read)
    (Pick (path.bytes.val = []) (Refuse .InvalidWildcard) <|
     Pick (parent = true) (Refuse .InvalidWildcard) <|
     Pick (per = true) (Refuse .InvalidWildcard) fun o =>
       ∃ r, Scan.Lookup (fun r => r.resource_type = id) rs.val r ∧
         (match r with
          | none => Refuse .InvalidResource
          | some r => WildcardVariables r vars.val) o)
    (Refuse .InvalidWildcard)

theorem requirement_vars (rs : Vec Resource) (id path : Str) (parent : Bool)
    (access : descriptor.AccessClass) (per : Bool) (vars : Vec Str) :
    Gives Eq (descriptor.register.validate_requirement_wildcards rs id path parent access per vars)
      (RequirementVars rs id path parent access per vars) := by
  unfold descriptor.register.validate_requirement_wildcards RequirementVars
  have empty : core.slice.Slice.is_empty vars = .ok (decide (vars.val = [])) := by
    simp [core.slice.Slice.is_empty];cases vars.val <;> simp
  refine known empty (pick_known (fun _ => ret rfl) (fun _ => ?_))
  cases access <;> simp only [bind_ok,Bool.false_eq_true,ite_false,ite_true] <;>
    try solve | rw [pick_false (by intro h;cases h)];exact ret rfl
  rw [pick_true trivial]
  refine known (textIsEmpty path) (pick_known (fun _ => ret rfl) (fun _ => pick (fun _ => ret rfl)
    (fun _ => pick (fun _ => ret rfl) (fun _ => ?_))))
  obtain ⟨r,run,only⟩ := resource_choice rs id
  conv => arg 3;ext;simp only [only,exists_eq_left]
  refine known run ?_
  cases r with
  | none => exact ret rfl
  | some r => exact wildcard_gives r vars

#print axioms patterns_for
#print axioms requirement_vars
end AuthzProof.SchemaRules
