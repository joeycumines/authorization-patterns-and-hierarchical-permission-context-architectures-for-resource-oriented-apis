module
public import AuthzProof.CatalogCapacity

/-! §4.2. The resource and child-type arms are not interchangeable.
    A standard reference has to be present and match the selected type.
    An explicit requirement may instead supply its own type. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def ResourceRef (s : Schema) (f : descriptor.schema.File) (c : Column) :=
  Annotation s f c.options (ascii "google.protobuf.FieldOptions") (tag 1055)
    (ascii "google.api.ResourceReference")

def ReferenceInfo (s : Schema) (file : Std.Usize) (c : Column) :
    Ans (Option (Str × Bool)) → Prop :=
  Within s file fun f =>
  Then (ResourceRef s f c) fun
    | none => Ok none
    | some ref =>
      Then (Record.StringMeaning ref (tag 1)) fun direct =>
      Then (Record.StringMeaning ref (tag 2)) fun child =>
      Pick (direct.bytes.val = []) (Ok (some (child,true))) <|
      Pick (child.bytes.val = []) (Ok (some (direct,false))) (Refuse .InvalidReference)

def ReferenceText (s : Schema) (file : Std.Usize) (c : Column) (parent : Bool) :
    Ans (Option Str) → Prop :=
  Then (ReferenceInfo s file c) fun
    | none => Ok none
    | some (id,child) => Pick (child ≠ parent) (Refuse .InvalidReference) (Ok (some id))

def ReferenceTo (s : Schema) (file : Std.Usize) (c : Column) (id : Str) (parent : Bool) :
    Ans Unit → Prop :=
  Within s file fun f =>
  Then (ResourceRef s f c) fun
    | none => Refuse .InvalidReference
    | some ref =>
      Then (Record.StringMeaning ref (tag 1)) fun direct =>
      Then (Record.StringMeaning ref (tag 2)) fun child =>
      Checked (if parent then child = id ∧ direct.bytes.val = [] else direct = id ∧ child.bytes.val = [])
        .InvalidReference

theorem reference_info_gives {s : Schema} (linked : Linked s) {i : Std.Usize}
    (placed : i.val < s.files.val.length) (c : Column) :
    Gives Eq (descriptor.register.Schema.reference_info s i c) (ReferenceInfo s i c) := by
  have here := List.getElem?_eq_getElem placed
  unfold descriptor.register.Schema.reference_info ReferenceInfo ResourceRef
  refine within_gives here (known rfl (known rfl
    (tries (annotation_gives linked here _ _ _ _) (fun ref _ => ?_) (by passes))))
  cases ref with
  | none => exact ret rfl
  | some r =>
    refine tries (string_gives _ _) (fun direct _ => ?_) (by passes)
    refine tries (string_gives _ _) (fun child _ => ?_) (by passes)
    refine known (textIsEmpty direct) ?_
    by_cases d : direct.bytes.val = []
    · rw [pick_true d];simp only [d,decide_true,ite_true];exact ret rfl
    rw [pick_false d]
    simp only [d,decide_false,Bool.false_eq_true,ite_false]
    exact known (textIsEmpty child) (pick_known (fun _ => ret rfl) (fun _ => ret rfl))

theorem reference_text_gives {s : Schema} (linked : Linked s) {i : Std.Usize}
    (placed : i.val < s.files.val.length) (c : Column) (parent : Bool) :
    Gives Eq (descriptor.register.Schema.reference_text s i c parent) (ReferenceText s i c parent) := by
  unfold descriptor.register.Schema.reference_text ReferenceText
  refine tries (reference_info_gives linked placed c) (fun ref _ => ?_) (by passes)
  cases ref with
  | none => exact ret rfl
  | some pair => obtain ⟨_,_⟩ := pair;exact pick_iff bne_iff_ne (fun _ => ret rfl) (fun _ => ret rfl)

theorem reference_gives {s : Schema} (linked : Linked s) {i : Std.Usize}
    (placed : i.val < s.files.val.length) (c : Column) (id : Str) (parent : Bool) :
    Gives Eq (descriptor.register.Schema.reference s i c id parent) (ReferenceTo s i c id parent) := by
  have here := List.getElem?_eq_getElem placed
  unfold descriptor.register.Schema.reference ReferenceTo ResourceRef
  refine within_gives here (known rfl (known rfl
    (tries (annotation_gives linked here _ _ _ _) (fun ref _ => ?_) (by passes))))
  cases ref with
  | none => exact ret rfl
  | some r =>
    refine tries (string_gives _ _) (fun direct _ => ?_) (by passes)
    refine tries (string_gives _ _) (fun child _ => ?_) (by passes)
    cases parent
    · by_cases d : direct = id <;> by_cases empty : child.bytes.val = [] <;>
        simp [Checked,Lookup.equal,textIsEmpty,d,empty,pick_true trivial,pick_false (not_false : ¬ False)] <;>
        exact ret rfl
    · by_cases d : child = id <;> by_cases empty : direct.bytes.val = [] <;>
        simp [Checked,Lookup.equal,textIsEmpty,d,empty,pick_true trivial,pick_false (not_false : ¬ False)] <;>
        exact ret rfl

def NameReference (s : Schema) (input : Message) (r : Resource) (path : Str) (parent : Bool) :=
  Then (StringFieldMeaning input path) fun field =>
    ReferenceTo s input.file field r.resource_type parent

def FieldsKnown (s : Schema) : Prop :=
  ∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, DescriptorSize.Short c.name

def MessageChoice (input : Message) (name : Str) (v : Option Column) :=
  Scan.Lookup (fun c => c.kind = ⟨11,by decide⟩ ∧ c.repeated = false ∧ c.type_name = some name)
    input.fields.val v

def MessageField (input : Message) (name : Str) (o : Ans Column) : Prop :=
  ∃ found, MessageChoice input name found ∧
    match found with
    | none => Refuse .InvalidMethodShape o
    | some c => Ok c o

private theorem field_scan (m : Message) (name : Str) (xs : List Column) (i : Std.Usize) (n : Nat)
    (len : i.val + xs.length = m.fields.val.length) (drop : m.fields.val.drop i.val = xs)
    (budget : xs.length < n) :
    ∃ found, iterate (descriptor.register.Message.message_field_loop.body m name) n i =
      .ok (match found with
        | none => .Err descriptor.RegistrationError.InvalidMethodShape
        | some c => .Ok c) ∧
    Scan.Lookup (fun c => c.kind = (⟨11,by decide⟩ : Std.U8) ∧ c.repeated = false ∧ c.type_name = some name) xs found := by
  induction xs generalizing i n with
  | nil =>
    have stop : ¬ i < alloc.vec.Vec.len m.fields := mt ShapeBound.below.mp (by simp at len;omega)
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨none,iterate_done (by simp [descriptor.register.Message.message_field_loop.body,stop]),by simp [Scan.Lookup]⟩
  | cons c xs ih =>
    rw [List.length_cons] at len budget
    have lt : i.val < m.fields.val.length := by omega
    have more : i < alloc.vec.Vec.len m.fields := ShapeBound.below.mpr lt
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at drop
    have here : m.fields.val[i.val]? = some c := by rw [List.getElem?_eq_getElem lt,drop.1]
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt m.fields.bound⟩
    cases n with
    | zero => omega
    | succ n =>
      by_cases hit : c.kind = (⟨11,by decide⟩ : Std.U8) ∧ c.repeated = false ∧ c.type_name = some name
      · refine ⟨some c,iterate_done ?_,?_⟩
        · simp [descriptor.register.Message.message_field_loop.body,more,index_known here,
            hit.1,hit.2.1,hit.2.2,Lookup.equal]
        simp [Scan.Lookup,Scan.First.cons,hit]
      have next : descriptor.register.Message.message_field_loop.body m name i = .ok (.cont j) := by
        cases tn : c.type_name <;> cases rep : c.repeated <;>
          simp [descriptor.register.Message.message_field_loop.body,more,index_known here,Lookup.equal,
            tn,rep,advance_known i j rfl] <;> grind
      obtain ⟨found,run,spec⟩ := ih j n (by dsimp [j];omega) drop.2 (by omega)
      refine ⟨found,(iterate_step next).trans run,?_⟩
      cases found with
      | none =>
        rw [Scan.Lookup] at spec ⊢
        intro x mem; rcases List.mem_cons.mp mem with eq | tail
        · exact eq.symm ▸ hit
        · exact spec x tail
      | some _ => simpa [Scan.Lookup,Scan.First.cons,hit] using spec

theorem message_field_gives (m : Message) (name : Str) :
    Gives Eq (descriptor.register.Message.message_field m name) (MessageField m name) := by
  obtain ⟨found,run,spec⟩ := field_scan m name m.fields.val ⟨0,by decide⟩ _ (Nat.zero_add _) rfl m.fields.bound
  have unique (w) : MessageChoice m name w ↔ w = found :=
    ⟨fun h => Scan.Lookup.unique h spec,fun e => e.symm ▸ spec⟩
  conv => arg 3;ext; simp only [MessageField,unique,exists_eq_left]
  cases found <;> exact ⟨_,_,run,rfl,fun _ => Iff.rfl⟩

theorem message_field_mem {m name c} (h : MessageField m name (.Ok c)) : c ∈ m.fields.val := by
  obtain ⟨_ | _,found,eq⟩ := h
  · cases eq
  cases eq
  simp only [MessageChoice,Scan.Lookup] at found
  exact found.mem

theorem child_mem {s m child} (h : ChildRequest s m (.Ok child)) : child ∈ s.messages.val := by
  obtain ⟨_,_,_ | _,found,eq⟩ := Then.ok h
  · cases eq
  cases eq;rw [Scan.Lookup] at found;exact found.mem

#print axioms message_field_gives
#print axioms reference_gives
end AuthzProof.SchemaRules
