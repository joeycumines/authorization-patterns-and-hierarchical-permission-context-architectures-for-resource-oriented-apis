module
public import AuthzProof.StandardLayout

/-! §4.2. A requirement names a resource type, not a protobuf message.
    At service root the reserved type has plural `service`; a stated
    non-reserved type still has to resolve in the available definitions. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def ApiRoom (api : Option Str) := ∀ t, api = some t → t.bytes.val.length + 8 < UScalarTy.Usize.size

def FromResource (rs : Vec Resource) (id : Str) (k : Resource → Ans α → Prop)
    (o : Ans α) : Prop :=
  ∃ r, Scan.Lookup (fun r => r.resource_type = id) rs.val r ∧
    (match r with | none => Refuse .InvalidReference | some r => k r) o

theorem from_resource {rs : Vec Resource} {id : Str} {k : Resource → Ans α → Prop}
    {g : Option Resource → Result (Ans α)}
    (on : ∀ r ∈ rs.val, Gives Eq (g (some r)) (k r)) (off : g none = .ok (.Err .InvalidReference)) :
    Gives Eq (descriptor.register.find_resource rs id >>= g) (FromResource rs id k) := by
  obtain ⟨r,run,unique⟩ := resource_choice rs id
  conv => arg 3;ext;simp only [FromResource,unique,exists_eq_left]
  rw [run,bind_ok]
  cases r with
  | none => rw [off];exact ret rfl
  | some r =>
    have hit := (unique _).mpr rfl
    rw [Scan.Lookup] at hit
    exact on r hit.mem

theorem FromResource.ok {rs id k} {x : α} (h : FromResource rs id k (.Ok x)) :
    ∃ r ∈ rs.val, k r (.Ok x) := by
  obtain ⟨_ | r,found,h⟩ := h
  · cases h
  rw [Scan.Lookup] at found
  exact ⟨r,found.mem,h⟩

def RequiredType (rs : Vec Resource) (id : Str) :=
  FromResource rs id fun r =>
  Pick (r.plural.bytes.val = []) (Refuse .ConflictingPlural)
    (Pick (Authoring.LowerCamel r.plural) (Ok r.resource_type) (Refuse .ConflictingPlural))

theorem required_type (rs : Vec Resource) (id : Str) :
    Gives Eq (descriptor.register.required_plural_type rs id) (RequiredType rs id) := by
  unfold descriptor.register.required_plural_type RequiredType
  exact from_resource (fun r _ => known (textIsEmpty _) (pick_known (fun _ => ret rfl)
    (fun _ => known rfl (pick_test (Authoring.lower_camel_total r.plural)
      (fun _ => ret rfl) (fun _ => ret rfl))))) rfl

def PluralFor (rs : Vec Resource) (id : Str) :=
  FromResource rs id fun r =>
  Pick (r.plural.bytes.val = []) (Refuse .ConflictingPlural) (Ok r.plural)

theorem plural_for (rs : Vec Resource) (id : Str) :
    Gives Eq (descriptor.register.plural_for rs id) (PluralFor rs id) := by
  unfold descriptor.register.plural_for PluralFor
  exact from_resource (fun _ _ => known (textIsEmpty _) (pick_known (fun _ => ret rfl) (fun _ => ret rfl))) rfl

theorem service_word {api : Str} (room : api.bytes.val.length + 8 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.service_member api pb%"service") (RpcPath api pb%"service") := by
  obtain ⟨id,run,path⟩ := member_path api pb%"service" (by change _ + 7 < _;omega)
  exact ⟨id,_,run,rfl,fun other =>
    ⟨fun h => NameParse.str_ext (h.trans path.symm),fun e => e.symm ▸ path⟩⟩

def AtService (api : Option Str) (rs : Vec Resource) (stated : Str) : Ans Str → Prop :=
  Pick (stated.bytes.val = [])
    (match api with
     | none => Refuse .InvalidServiceName
     | some name => fun o => ∃ reserved, RpcPath name pb%"service" reserved ∧ o = .Ok reserved)
    (match api with
     | none => RequiredType rs stated
     | some name => fun o => ∃ reserved, RpcPath name pb%"service" reserved ∧
         Pick (reserved = stated) (Ok reserved) (RequiredType rs stated) o)

theorem at_service {api} (room : ApiRoom api) (rs : Vec Resource) (stated : Str) :
    Gives Eq (descriptor.register.service_root_type api rs stated) (AtService api rs stated) := by
  unfold descriptor.register.service_root_type AtService
  refine known (textIsEmpty _) (pick_known (fun _ => ?_) (fun _ => ?_))
  · cases api with
    | none => exact ret rfl
    | some _ => exact known rfl (bind_fact (service_word (room _ rfl)) (fun _ _ => ret rfl))
  cases api with
  | none => exact required_type rs stated
  | some _ =>
    exact known rfl (bind_fact (service_word (room _ rfl)) fun reserved _ =>
      known (textEquality reserved stated) (pick_known (fun _ => ret rfl) (fun _ => required_type rs stated)))

def RequirementPlural (rs : Vec Resource) (id : Str) (api : Option Str) : Ans Str → Prop :=
  match api with
  | none => PluralFor rs id
  | some name => fun o => ∃ reserved, RpcPath name pb%"service" reserved ∧
      Pick (reserved = id) (Ok pb%"service") (PluralFor rs id) o

theorem requirement_plural {api} (room : ApiRoom api) (rs : Vec Resource) (id : Str) :
    Gives Eq (descriptor.register.plural_for_requirement rs id api) (RequirementPlural rs id api) := by
  unfold descriptor.register.plural_for_requirement RequirementPlural
  cases api with
  | none => exact plural_for rs id
  | some _ =>
    exact known rfl (bind_fact (service_word (room _ rfl)) fun reserved _ =>
      known (textEquality reserved id) (pick_known (fun _ => ret rfl) (fun _ => plural_for rs id)))

theorem plural_short {rs id api plural} (sizes : SizedList rs)
    (read : RequirementPlural rs id api (.Ok plural)) : Short plural := by
  have ordinary (h : PluralFor rs id (.Ok plural)) : Short plural := by
    obtain ⟨r,mem,⟨_,bad⟩ | ⟨_,eq⟩⟩ := FromResource.ok h
    · cases bad
    cases eq;exact (sizes r mem).2.2.1
  cases api with
  | none => exact ordinary read
  | some _ =>
    obtain ⟨_,_,⟨_,eq⟩ | ⟨_,h⟩⟩ := read
    · cases eq;unfold Short;decide
    exact ordinary h

theorem key_room {rs id api plural op} (sizes : SizedList rs)
    (read : RequirementPlural rs id api (.Ok plural)) (short : Short op) :
    plural.bytes.val.length + 1 + op.bytes.val.length < UScalarTy.Usize.size := by
  have one := plural_short sizes read
  have room : limit + 1 + limit < UScalarTy.Usize.size := by decide
  unfold Short at *;omega

/-- §4.2 rule 7: the items are found below the first requirement's target. -/
def ParentOrRoot : descriptor.Target → Prop
  | .Root | .Parent _ | .ParentOf _ => True
  | _ => False

theorem parent_or_root (t : descriptor.Target) :
    ∃ b, descriptor.register.target_is_parent_or_root t = .ok b ∧ (b = true ↔ ParentOrRoot t) := by
  cases t <;> first | exact ⟨true,rfl,by simp [ParentOrRoot]⟩ | exact ⟨false,rfl,by simp [ParentOrRoot]⟩

/-- The items are resources of a declared type. The service's own type has a
    plural for its permissions, but no resources to list. -/
def ItemFilter (rs : Vec Resource) (api : Option Str) (filter : Str) (first : descriptor.Requirement) :=
  let id := first.permission.resource_type
  Pick (Authoring.LowerCamel filter)
    (Pick (ParentOrRoot first.binding.target)
      (FromResource rs id fun _ => Then (RequirementPlural rs id api) fun plural =>
        Named plural filter fun key => Ok (descriptor.Permission.mk key id filter .Read false))
      (Refuse .InvalidMethodShape))
    (Refuse .InvalidMethodShape)

theorem item_filter_gives {rs api} (sizes : SizedList rs) (room : ApiRoom api)
    {filter} (short : Short filter) (first : descriptor.Requirement) :
    Gives Eq (descriptor.register.read_item_filter filter first rs api) (ItemFilter rs api filter first) := by
  unfold descriptor.register.read_item_filter ItemFilter
  refine known rfl (pick_test (Authoring.lower_camel_total filter) (fun _ => ?_) (fun _ => ret rfl))
  refine pick_test (parent_or_root _) (fun _ => ?_) (fun _ => ret rfl)
  exact from_resource (fun _ _ => tries (requirement_plural room rs _) (fun _ h => known rfl
    (named_gives (key_room sizes h short) (fun _ _ => ret rfl))) (by passes)) rfl

def ResourceMessage (rs : Vec Resource) (name : Str) :=
  Scan.Lookup (fun r => r.message = name) rs.val

theorem resource_message (rs : Vec Resource) (name : Str) :
    Gives Eq (descriptor.register.resource_for_message rs name) (ResourceMessage rs name) := by
  have search : ∃ r, descriptor.register.resource_for_message rs name = .ok r ∧ ResourceMessage rs name r := by
    refine Scan.lookup (descriptor.register.resource_for_message_loop.body name) _ rfl ?_ ?_ rs.val
    all_goals intro r xs test;simp [descriptor.register.resource_for_message_loop.body,Lookup.equal,test]
  exact Gives.of_total search fun _ _ a b => Scan.Lookup.unique a b

def OwnNameType (rs : Vec Resource) (field : ResolvedField) (o : Option (Str × Bool)) :=
  ∃ r, ResourceMessage rs field.message r ∧
    match r with
    | none => o = none
    | some r => Pick (r.name_field ≠ field.field.name) (· = none) (· = some (r.resource_type,false)) o

theorem own_name_gives (rs : Vec Resource) (field : ResolvedField) :
    Gives Eq (descriptor.register.own_name_type rs field) (OwnNameType rs field) := by
  unfold descriptor.register.own_name_type OwnNameType
  refine bind_fact (resource_message rs _) (fun r _ => ?_)
  cases r with
  | none => exact ret rfl
  | some _ => exact known (ne_default _ _) (pick_known (fun _ => ret rfl) (fun _ => ret rfl))

#print axioms item_filter_gives
#print axioms at_service
end AuthzProof.SchemaRules
