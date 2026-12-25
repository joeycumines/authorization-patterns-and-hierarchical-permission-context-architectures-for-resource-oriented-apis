module
public import AuthzProof.DefaultTarget

/-! §4.2. A named target must end in a string and may enter one
    collection. Its reference is authoritative; use the enclosing
    resource's name only in the absence of an annotation. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

abbrev ReqAddress := Str × Str × Std.Usize
abbrev RefInfo := Option (Str × Bool)

def Supplied (rs : Vec Resource) (stated path : Str) (parent : Bool) (n : Std.Usize) (ref : RefInfo) :=
  Pick (parent = true ∧ ∃ id, ref = some (id,true)) (Refuse .InvalidMethodShape)
    (ResolveType rs stated (ref.map Prod.fst) fun id => Ok (id,path,n))

def Referent (rs : Vec Resource) (field : ResolvedField) (ann : RefInfo) : RefInfo → Prop :=
  match ann with
  | none => OwnNameType rs field
  | some _ => (· = ann)

def ExplicitPath (s : Schema) (input : Message) (path stated : Str) (parent : Bool)
    (rs : Vec Resource) : Ans ReqAddress → Prop :=
  Then (ResolvePath s input path) fun (field,n) =>
  Pick (n.val > 1) (Refuse .InvalidMethodShape) <|
  Pick (field.field.kind ≠ ⟨9,by decide⟩) (Refuse .InvalidMethodShape) <|
  Then (ReferenceInfo s field.file field.field) fun ann o =>
    ∃ ref, Referent rs field ann ref ∧ Supplied rs stated path parent n ref o

/-- A default target is subject to the same rule as a stated one: with
    `parent_target` it is a resource's own name, not a parent already. -/
def DefaultPath (s : Schema) (input : Message) (stated : Str) (parent : Bool)
    (rs : Vec Resource) : Ans ReqAddress → Prop :=
  Then (DefaultTarget s input stated rs) fun (id,target) =>
  let answer := Ok (id,target,⟨0,by decide⟩)
  Pick (parent = true)
    (Then (IsParent s input target) fun direct => Pick (direct = true) (Refuse .InvalidMethodShape) answer)
    answer

def RequirementTarget (s : Schema) (input : Message) (root : Bool) (path stated : Str)
    (parent : Bool) (rs : Vec Resource) (api : Option Str) : Ans ReqAddress → Prop :=
  Pick (root = true)
    (Then (AtService api rs stated) fun id => Ok (id,Str.ofBytes [],⟨0,by decide⟩))
    (Pick (path.bytes.val = [])
      (DefaultPath s input stated parent rs)
      (ExplicitPath s input path stated parent rs))

private theorem referent_gives (rs : Vec Resource) (f : ResolvedField) (ann : RefInfo) :
    Gives Eq (match ann with
      | none => descriptor.register.own_name_type rs f
      | some _ => Result.ok ann) (Referent rs f ann) := by
  cases ann
  · exact own_name_gives rs f
  · exact ret rfl

set_option maxHeartbeats 1200000 in
theorem target_gives {s : Schema} (inputs : MethodInputs s) {m} (mem : m ∈ s.messages.val)
    (root : Bool) (path stated : Str) (parent : Bool) {rs} (sizes : SizedList rs) {api} (room : ApiRoom api) :
    Gives Eq (descriptor.register.Schema.resolve_requirement_target s m root path stated parent rs api)
      (RequirementTarget s m root path stated parent rs api) := by
  have := inputs.linked.indexed
  unfold descriptor.register.Schema.resolve_requirement_target RequirementTarget
  refine pick (fun _ => ?_) (fun _ => ?_)
  · exact tries (at_service room rs stated) (fun _ _ => ret rfl) (by passes)
  refine known (textIsEmpty path) (pick_known (fun _ => ?_) (fun _ => ?_))
  · exact tries (default_gives inputs.linked inputs.names mem stated sizes)
      (fun p _ => by
        obtain ⟨id,target⟩ := p
        refine pick (fun _ => ?_) (fun _ => ret rfl)
        exact tries (parent_gives inputs.linked m target)
          (fun _ _ => pick (fun _ => ret rfl) (fun _ => ret rfl)) (by passes)) (by passes)
  refine tries (resolve_path_gives s m path) (fun pair read => ?_) (by passes)
  obtain ⟨field,n⟩ := pair
  refine pick_iff (Iff.rfl : n > (⟨1,by decide⟩ : Std.Usize) ↔ n.val > 1)
    (fun _ => ret rfl) (fun _ => ?_)
  refine pick_iff bne_iff_ne (fun _ => ret rfl) (fun _ => ?_)
  refine tries (reference_info_gives inputs.linked (located_file inputs.linked read) _)
    (fun ann _ => ?_) (by passes)
  conv => arg 2;dsimp (config := { zeta := false, zetaHave := false }) only
  open_join checkRef
  refine becomes (y := (match ann with
    | none => descriptor.register.own_name_type rs field
    | some _ => Result.ok ann) >>= checkRef) ?_ (bind_fact (referent_gives rs field ann) (fun ref _ => ?_))
  · clear_value checkRef;cases ann <;> rfl
  unfold checkRef Supplied
  cases parent <;> rcases ref with _ | ⟨id,_|_⟩ <;>
    simp [pick_false (not_false : ¬ False),pick_true trivial,ResolveType] <;> try exact ret rfl
  all_goals
    refine known (textIsEmpty stated) (pick_known (fun _ => ret rfl) (fun _ => ?_))
    first
    | exact tries (required_type rs stated) (fun _ _ => ret rfl) (by passes)
    | exact known (ne_default _ _) (pick_known (fun _ => ret rfl) (fun _ =>
        tries (required_type rs stated) (fun _ _ => ret rfl) (by passes)))

#print axioms target_gives
end AuthzProof.SchemaRules
