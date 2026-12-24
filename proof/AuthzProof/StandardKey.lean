module
public import AuthzProof.ShapeReads

/-! §4.2, standard permissions. Batch verbs do not create a second key.
    An upsert adds the singular create permission on the derived parent
    with a condition on the child request, not the batch header. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives descriptor.register

def Verb : descriptor.Standard → Str
  | .Get | .BatchGet => pb%"get"
  | .List => pb%"list"
  | .Create | .BatchCreate => pb%"create"
  | .Update | .BatchUpdate => pb%"update"
  | .Delete | .BatchDelete => pb%"delete"

def ClassOf : descriptor.Standard → descriptor.AccessClass
  | .Get | .List | .BatchGet => .Read
  | .Create | .BatchCreate => .Create
  | .Update | .BatchUpdate => .Update
  | .Delete | .BatchDelete => .Delete

def EffectOf : descriptor.Standard → descriptor.MethodEffect
  | .Get | .List | .BatchGet => .ReadOnly
  | .Delete | .BatchDelete => .Destructive
  | _ => .Mutating

theorem standard_effect_exact (op) : standard_effect op = .ok (EffectOf op) := by
  cases op <;> rfl

def StandardKey (r : Resource) (op : descriptor.Standard) (p : descriptor.Permission) : Prop :=
  ∃ key, SchemaDecodeExact.Qualified r.plural (Verb op) key ∧
    p = ⟨key,r.resource_type,Verb op,ClassOf op,false⟩

theorem standard_permission_gives (r : Resource) (op : descriptor.Standard)
    (room : r.plural.bytes.val.length + 7 < UScalarTy.Usize.size) :
    Gives Eq (standard_permission r op) (StandardKey r op) := by
  have len : (Verb op).bytes.val.length ≤ 6 := by cases op <;> decide
  obtain ⟨key,run,spec⟩ := SchemaDecodeExact.qualified_total r.plural (Verb op) (by omega)
  let p : descriptor.Permission := ⟨key,r.resource_type,Verb op,ClassOf op,false⟩
  refine ⟨p,p,?_,rfl,fun q => ⟨?_,fun e => ⟨key,spec,e⟩⟩⟩
  · cases op <;> simp only [Verb] at run <;>
      simp only [standard_permission,alloc.string.String.from_str,alloc.string.String.deref,
        alloc.string.String.as_str,bind_ok,run,textClone] <;> rfl
  · rintro ⟨k,h,rfl⟩
    rw [h.unique spec]

def ColumnNamed (m : Message) (n : Str) (k : Option descriptor.schema.Column → Ans α → Prop)
    (o : Ans α) : Prop :=
  ∃ c, Scan.Lookup (fun c => c.name.bytes.val = n.bytes.val) m.fields.val c ∧ k c o

theorem column_named {m : Message} {n : Str} {g : Option descriptor.schema.Column → Result (Ans α)}
    {k : Option descriptor.schema.Column → Ans α → Prop}
    (go : ∀ o, Scan.Lookup (fun c => c.name.bytes.val = n.bytes.val) m.fields.val o →
      Gives Eq (g o) (k o)) :
    Gives Eq (descriptor.schema.Message.named m n.bytes >>= g) (ColumnNamed m n k) := by
  obtain ⟨c,run,found⟩ := Lookup.named m n.bytes
  have only : ∀ x, Scan.Lookup (fun c => c.name.bytes.val = n.bytes.val) m.fields.val x ↔ x = c :=
    fun x => ⟨fun h => h.unique found,fun e => e.symm ▸ found⟩
  conv => arg 3; ext; simp only [ColumnNamed,only,exists_eq_left]
  exact known run (go c found)

def BoolField (m : Message) (n : Str) : Ans Bool → Prop :=
  ColumnNamed m n fun
    | none => Ok false
    | some c => Pick (c.kind = ⟨8,by decide⟩ ∧ c.repeated = false)
        (Ok true) (Refuse .InvalidMethodShape)

theorem bool_field_gives (m n) :
    Gives Eq (Message.bool_field m n) (BoolField m n) := by
  unfold Message.bool_field BoolField
  refine known rfl (column_named (fun c _ => ?_))
  cases c with
  | none => exact ret rfl
  | some c =>
    by_cases kind : c.kind = ⟨8,by decide⟩ <;> cases h : c.repeated <;>
      simp [kind,h,pick_true trivial,pick_false (not_false : ¬ False)] <;> exact ret rfl

def RepeatedMessageField (m : Message) (n : Str) : Ans Str → Prop :=
  ColumnNamed m n fun
    | none => Refuse .InvalidMethodShape
    | some c => Pick (c.kind = ⟨11,by decide⟩ ∧ c.repeated = true)
        (match c.type_name with | none => Refuse .InvalidMethodShape | some t => Ok t)
        (Refuse .InvalidMethodShape)

theorem repeated_message_gives (m n) :
    Gives Eq (Message.repeated_message_field m n) (RepeatedMessageField m n) := by
  unfold Message.repeated_message_field RepeatedMessageField
  refine known rfl (column_named (fun c _ => ?_))
  cases c with
  | none => exact ret rfl
  | some c =>
    by_cases kind : c.kind = ⟨11,by decide⟩ <;> cases h : c.repeated <;> cases tn : c.type_name <;>
      simp [kind,h,tn,pick_true trivial,pick_false (not_false : ¬ False),textClone] <;> exact ret rfl

def ChildRequest (s : Schema) (m : Message) : Ans Message → Prop :=
  Then (RepeatedMessageField m pb%"requests") fun t o =>
    ∃ r, Scan.Lookup (fun x => x.name = t) s.messages.val r ∧
      (match r with | some child => Ok child | none => Refuse .UnresolvedType) o

theorem child_gives (s m) [NameTables.Indexed s] : Gives Eq (Schema.request_message s m) (ChildRequest s m) := by
  unfold Schema.request_message ChildRequest
  refine known rfl (tries (repeated_message_gives _ _) (fun t _ => ?_) (by passes))
  obtain ⟨r,run,found⟩ := Lookup.message s t
  have only : ∀ x, Scan.Lookup (fun c => c.name = t) s.messages.val x ↔ x = r :=
    fun x => ⟨fun h => h.unique found,fun e => e.symm ▸ found⟩
  conv => arg 3; ext; simp only [only,exists_eq_left]
  simp only [alloc.string.String.deref,alloc.string.String.as_str,run,bind_ok]
  cases r <;> exact ret rfl

def OnParent (r : Resource) (a : descriptor.Address) (condition : Str) (enabled : Bool) :
    Ans (Option descriptor.Requirement) → Prop :=
  match a.binding.target with
  | .Resource path =>
    Pick (enabled = true) (fun o => ∃ key, StandardKey r .Create key ∧
      o = .Ok (some ⟨key,⟨.ParentOf path,r.patterns,a.binding.per_item,alloc.vec.Vec.new _⟩,some condition⟩))
      (Ok none)
  | _ => Ok none

def Upsert (s : Schema) (input : Message) (r : Resource) (a : descriptor.Address) :
    Ans (Option descriptor.Requirement) → Prop :=
  match a.operation with
  | .Update => Then (BoolField input pb%"allow_missing") (OnParent r a pb%"allow_missing")
  | .BatchUpdate => Then (ChildRequest s input) fun child =>
    Then (BoolField child pb%"allow_missing") (OnParent r a pb%"requests[].allow_missing")
  | _ => Ok none

theorem patterns_copy (ps : Slice domain.Pattern) :
    alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone ps = .ok ps :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun p _ => CatalogReady.copyPattern p)

theorem upsert_gives (s : Schema) [NameTables.Indexed s] (input : Message) (r : Resource) (a : descriptor.Address)
    (room : r.plural.bytes.val.length + 7 < UScalarTy.Usize.size) :
    Gives Eq (Schema.standard_upsert s input r a) (Upsert s input r a) := by
  obtain ⟨key,_,use,rfl,only⟩ := standard_permission_gives r .Create room
  have flag : item_request_path pb%"requests" pb%"allow_missing" = .ok pb%"requests[].allow_missing" := rfl
  unfold Schema.standard_upsert Upsert
  simp only [alloc.string.String.from_str,bind_ok]
  cases a.operation <;> first | exact ret rfl | skip
  case' BatchUpdate =>
    refine tries (child_gives _ _) (fun child _ => ?_) (by passes)
  all_goals
    refine tries (bool_field_gives _ _) (fun b _ => ?_) (by passes)
    unfold OnParent
    cases a.binding.target <;> cases b <;>
      simp only [alloc.string.String.deref,alloc.string.String.as_str,
        flag,use,textClone,patterns_copy,bind_ok,Bool.false_eq_true,ite_false,ite_true,
        pick_true,pick_false (not_false : ¬ False),only,exists_eq_left] <;> exact ret rfl

#print axioms standard_permission_gives
#print axioms upsert_gives
end AuthzProof.SchemaRules
