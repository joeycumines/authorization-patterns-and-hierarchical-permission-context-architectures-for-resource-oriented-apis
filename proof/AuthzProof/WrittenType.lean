module
public import AuthzProof.WritableReads
public import AuthzProof.MethodAssembly

/-! Writable child types (§4.5). A protobuf map entry is synthetic. The
    edge leads to its message-valued field 2, never to the entry itself.
    A guard on that synthetic field would name no writable request path. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

abbrev Column := descriptor.schema.Column

def MapValue (s : Schema) (m : Message) (out : Ans (Option Str)) : Prop :=
  ∃ value : Option Column, Scan.Lookup (fun c => c.number = tag 2) m.fields.val value ∧
    (match value with
    | none => Refuse .InvalidField
    | some c => Within s m.file fun f =>
      Then (FieldAuthzDecl s f c) fun guard =>
      Pick (guard.isSome = true) (Refuse .InvalidField) <|
      Pick (c.kind ≠ (⟨11,by decide⟩ : Std.U8)) (Ok none) <|
      match c.type_name with
      | none => Refuse .InvalidField
      | some name => Pick (∃ x ∈ s.messages.val, x.name = name)
          (Ok (some name)) (Refuse .UnresolvedType)) out

def WrittenType (s : Schema) (c : Column) : Ans (Option Str) → Prop :=
  Pick (c.kind ≠ ⟨11,by decide⟩) (Ok none) <|
  match c.type_name with
  | none => Refuse .InvalidField
  | some name => fun out => ∃ m, Scan.Lookup (fun x => x.name = name) s.messages.val m ∧
    (match m with
     | none => Refuse .UnresolvedType
     | some x => Pick (x.map_entry = true) (MapValue s x) (Ok (some name))) out

theorem written_type_gives {s : Schema} (linked : Ready s) (fits : FitsPackage s) (c : Column) :
    Gives Eq (descriptor.field_guards.written_type s c) (WrittenType s c) := by
  unfold descriptor.field_guards.written_type WrittenType
  refine pick_iff bne_iff_ne (fun _ => ret rfl) (fun _ => ?_)
  cases tn : c.type_name with
  | none => exact ret rfl
  | some name =>
    obtain ⟨target,read,found⟩ := Lookup.message s name
    have unique (w) : Scan.Lookup (fun x => x.name = name) s.messages.val w ↔ w = target :=
      ⟨fun h => h.unique found,fun h => h.symm ▸ found⟩
    conv => arg 3; ext; simp only [unique,exists_eq_left]
    refine known rfl (known read ?_)
    cases target with
    | none => exact ret rfl
    | some m =>
      rw [Scan.Lookup] at found
      refine pick (fun _ => ?_) (fun _ => ret rfl)
      obtain ⟨value,get,spec⟩ := Lookup.field m (tag 2)
      have only (w) : Scan.Lookup (fun c => c.number = tag 2) m.fields.val w ↔ w = value :=
        ⟨fun h => h.unique spec,fun h => h.symm ▸ spec⟩
      conv => arg 3; ext; simp only [MapValue,only,exists_eq_left]
      refine known get ?_
      cases value with
      | none => exact ret rfl
      | some column =>
        have here := List.getElem?_eq_getElem (linked.message_file m found.mem)
        refine within_gives here (tries (field_authz_gives linked fits here column)
          (fun guard _ => ?_) (by passes))
        cases guard with
        | some g => rw [pick_true (show (some g).isSome = true from rfl)]; exact ret rfl
        | none =>
          rw [pick_false (by simp)]
          refine becomes (ite_eq_right (by decide)) ?_
          refine pick_iff bne_iff_ne (fun _ => ret rfl) (fun _ => ?_)
          cases child : column.type_name with
          | none => exact ret rfl
          | some t =>
            conv => arg 3; dsimp only
            obtain ⟨target,call,spec⟩ := Lookup.message s t
            have seen := spec.found
            refine known rfl (known call ?_)
            cases target with
            | none => rw [pick_false (mt seen.mpr Bool.false_ne_true)]; exact ret rfl
            | some _ => rw [pick_true (seen.mp rfl)];exact ret rfl

theorem written_type_present {s c name} (h : WrittenType s c (.Ok (some name))) :
    ∃ m ∈ s.messages.val, m.name = name := by
  rcases h with ⟨_,bad⟩ | ⟨_,h⟩
  · cases bad
  cases e : c.type_name <;> rw [e] at h
  · cases h
  obtain ⟨_ | m,found,h⟩ := h
  · cases h
  rcases h with ⟨_,value,_,h⟩ | ⟨_,eq⟩
  · cases value with
    | none => cases h
    | some v =>
      obtain ⟨_,_,h⟩ := h
      obtain ⟨_,_,h⟩ := Then.ok h
      rcases h with ⟨_,bad⟩ | ⟨_,⟨_,bad⟩ | ⟨_,h⟩⟩
      · cases bad
      · cases bad
      cases e : v.type_name <;> rw [e] at h
      · cases h
      rcases h with ⟨present,eq⟩ | ⟨_,bad⟩
      · cases eq;exact present
      · cases bad
  · cases eq;rw [Scan.Lookup] at found; exact ⟨m,found.mem,found.1⟩

theorem guard_short {s f c a} (h : FieldAuthzDecl s f c (.Ok (some a))) : Short a.operation := by
  unfold FieldAuthzDecl at h
  split at h
  · cases h
  cases tag : s.tags.field <;> rw [tag] at h
  · rcases h with ⟨_,bad⟩ | ⟨_,bad⟩ <;> cases bad
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_ | record,ann,h⟩ := Then.ok h
  · cases h
  obtain ⟨_,_,h⟩ := Then.ok h
  have fit := annotation_fit ann
  obtain ⟨_,_,h⟩ := Then.ok h
  split at h
  case' isFalse =>
    split at h
    case isFalse => cases h
  all_goals
    obtain ⟨op,read,⟨_,eq⟩ | ⟨_,bad⟩⟩ := Then.ok h
    · cases eq
      exact string_fact (((string_gives _ _).iff _).mpr read) fit.small
    · cases bad

#print axioms written_type_gives
#print axioms written_type_present
#print axioms guard_short
end AuthzProof.SchemaRules
