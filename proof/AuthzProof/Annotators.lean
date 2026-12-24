module
public import AuthzProof.OptionReads
public import AuthzProof.OptionSchema
public import AuthzProof.Literals

/-! Which files can use an option is settled once for the whole descriptor set, before any declaration is read (§4.2). -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (Qualified)

namespace AuthzProof.SchemaRules
open Gives

/-- Each list of a schema tells exactly the files that can use its option. -/
class Ready (s : Schema) : Prop extends Linked s where
  service : ∀ m, Qualified s.extension_package pb%"ServiceAuthz" m →
    Marks s s.annotators.service.val fun f => Defined s f (ascii "google.protobuf.ServiceOptions") s.tags.service m.bytes.val
  method : ∀ m, Qualified s.extension_package pb%"MethodAuthz" m →
    Marks s s.annotators.method.val fun f => Defined s f (ascii "google.protobuf.MethodOptions") s.tags.method m.bytes.val
  field : ∀ n m, s.tags.field = some n → Qualified s.extension_package pb%"FieldAuthz" m →
    Marks s s.annotators.field.val fun f => Defined s f (ascii "google.protobuf.FieldOptions") n m.bytes.val
  unnumbered : s.tags.field = none → s.annotators.field.val = []
  resource : Marks s s.annotators.resource.val fun f =>
    Defined s f (ascii "google.protobuf.MessageOptions") (tag 1053) (ascii "google.api.ResourceDescriptor")
  definitions : Marks s s.annotators.definitions.val
    (Described s (tag 1053) pb%"google.protobuf.FileOptions" pb%"google.api.ResourceDescriptor" true)
  reference : Marks s s.annotators.reference.val fun f =>
    Defined s f (ascii "google.protobuf.FieldOptions") (tag 1055) (ascii "google.api.ResourceReference")
  operation : Marks s s.annotators.operation.val
    (Described s (tag 1049) pb%"google.protobuf.MethodOptions" pb%"google.longrunning.OperationInfo" false)

theorem find_annotators_known {s : Schema} (linked : Linked s) (fits : FitsPackage s) :
    ∃ a, descriptor.extensions.Schema.find_annotators s = .ok a ∧ Ready { s with annotators := a } := by
  have payload : ∀ short, DescriptorSize.Short short →
      ∃ m, descriptor.qualified s.extension_package short = .ok m ∧ ∀ m', Qualified s.extension_package short m' → m' = m := fun short small => by
    obtain ⟨m, run, h⟩ := SchemaDecodeExact.qualified_total _ _ (qualified_room fits small)
    exact ⟨m, run, fun _ h' => h'.unique h⟩
  obtain ⟨m1, q1, p1⟩ := payload pb%"ServiceAuthz" (by unfold DescriptorSize.Short; decide)
  obtain ⟨m2, q2, p2⟩ := payload pb%"MethodAuthz" (by unfold DescriptorSize.Short; decide)
  obtain ⟨m3, q3, p3⟩ := payload pb%"FieldAuthz" (by unfold DescriptorSize.Short; decide)
  obtain ⟨v1, r1, h1⟩ := annotators_known linked pb%"google.protobuf.ServiceOptions" s.tags.service m1
  obtain ⟨v2, r2, h2⟩ := annotators_known linked pb%"google.protobuf.MethodOptions" s.tags.method m2
  obtain ⟨v4, r4, h4⟩ := annotators_known linked pb%"google.protobuf.MessageOptions" (tag 1053) pb%"google.api.ResourceDescriptor"
  obtain ⟨v5, r5, h5⟩ := describers_known linked pb%"google.protobuf.FileOptions" (tag 1053) pb%"google.api.ResourceDescriptor" true
  obtain ⟨v6, r6, h6⟩ := annotators_known linked pb%"google.protobuf.FieldOptions" (tag 1055) pb%"google.api.ResourceReference"
  obtain ⟨v7, r7, h7⟩ := describers_known linked pb%"google.protobuf.MethodOptions" (tag 1049) pb%"google.longrunning.OperationInfo" false
  obtain ⟨v3, r3, h3, h3'⟩ : ∃ v : alloc.vec.Vec Bool, (match s.tags.field with
      | none => Result.ok ((none : Option Std.U32), alloc.vec.Vec.new Bool)
      | some n => do
        let s5 ← descriptor.qualified s.extension_package pb%"FieldAuthz"
        let s6 ← alloc.string.String.deref s5
        let v3 ← descriptor.schema.imports.Schema.annotators s pb%"google.protobuf.FieldOptions" n s6
        .ok (s.tags.field, v3) : Result (Option Std.U32 × alloc.vec.Vec Bool)) = .ok (s.tags.field, v) ∧
      (∀ n, s.tags.field = some n → Marks s v.val fun f => Defined s f (ascii "google.protobuf.FieldOptions") n m3.bytes.val) ∧
      (s.tags.field = none → v.val = []) := by
    generalize s.tags.field = t
    cases t with
    | none => exact ⟨_, rfl, by simp, fun _ => rfl⟩
    | some n =>
      obtain ⟨v, r, h⟩ := annotators_known linked pb%"google.protobuf.FieldOptions" n m3
      exact ⟨v, on_ok.mpr ⟨_, q3, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, r, rfl⟩⟩⟩, (fun _ e => by cases e; exact h), by simp⟩
  refine ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ?_, ?_⟩
  · unfold descriptor.extensions.Schema.find_annotators
    refine on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, q1, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, r1, on_ok.mpr ⟨_, q2, on_ok.mpr ⟨_, rfl, on_ok.mpr ⟨_, r2, ?_⟩⟩⟩⟩⟩⟩⟩
    extract_lets _ rest
    have done : rest (s.tags.field, v3) = .ok ⟨v1, v2, v3, v4, v5, v6, v7⟩ :=
      on_ok.mpr ⟨_, r4, on_ok.mpr ⟨_, r5, on_ok.mpr ⟨_, r6, on_ok.mpr ⟨_, r7, rfl⟩⟩⟩⟩
    refine Eq.trans ?_ ((congrArg (· >>= rest) r3).trans done)
    cases s.tags.field with
    | none => rfl
    | some n => simp only [bind_assoc]
  · exact {
      toLinked := configure_linked linked s.extension_package s.core_client _
      service := fun m q => by cases p1 m q; exact h1
      method := fun m q => by cases p2 m q; exact h2
      field := fun n m e q => by cases p3 m q; exact h3 n e
      unnumbered := h3'
      resource := h4, definitions := h5, reference := h6, operation := h7 }

theorem Marks.unique {s : Schema} {v w : alloc.vec.Vec Bool} {P} (h : Marks s v.val P) (h' : Marks s w.val P) : v = w := by
  refine Slice.val_inj (List.ext_getElem (h.1.trans h'.1.symm) fun i lt lt' => ?_)
  have here := List.getElem?_eq_getElem (h.1 ▸ lt : i < s.files.val.length)
  have := (h.2 i _ here).trans (h'.2 i _ here).symm
  simpa [Flagged, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt'] using this

/-- The schema with its lists settled. -/
def Annotated (s : Schema) (K : Schema → Ans β → Prop) (o : Ans β) : Prop :=
  ∃ a, Ready { s with annotators := a } ∧ K { s with annotators := a } o

theorem annotated_known {s : Schema} (linked : Linked s) (fits : FitsPackage s) :
    ∃ a, descriptor.extensions.Schema.find_annotators s = .ok a ∧ Ready { s with annotators := a } ∧
      ∀ {β} (K : Schema → Ans β → Prop), Annotated s K = K { s with annotators := a } := by
  obtain ⟨a, run, ready⟩ := find_annotators_known linked fits
  refine ⟨a, run, ready, fun K => funext fun o => propext ⟨fun ⟨b, other, k⟩ => ?_, fun k => ⟨a, ready, k⟩⟩⟩
  have qualified : ∀ short, DescriptorSize.Short short → ∃ m, Qualified s.extension_package short m := fun short small =>
    (SchemaDecodeExact.qualified_total _ _ (qualified_room fits small)).imp fun _ h => h.2
  obtain ⟨m1, q1⟩ := qualified pb%"ServiceAuthz" (by unfold DescriptorSize.Short; decide)
  obtain ⟨m2, q2⟩ := qualified pb%"MethodAuthz" (by unfold DescriptorSize.Short; decide)
  obtain ⟨m3, q3⟩ := qualified pb%"FieldAuthz" (by unfold DescriptorSize.Short; decide)
  have e1 := Marks.unique (s := s) (other.service m1 q1) (ready.service m1 q1)
  have e2 := Marks.unique (s := s) (other.method m2 q2) (ready.method m2 q2)
  have e3 : b.field = a.field := by
    cases tag : s.tags.field with
    | none => exact Slice.val_inj ((other.unnumbered tag).trans (ready.unnumbered tag).symm)
    | some n => exact Marks.unique (s := s) (other.field n m3 tag q3) (ready.field n m3 tag q3)
  have e4 := Marks.unique (s := s) other.resource ready.resource
  have e5 := Marks.unique (s := s) other.definitions ready.definitions
  have e6 := Marks.unique (s := s) other.reference ready.reference
  have e7 := Marks.unique (s := s) other.operation ready.operation
  have same : b = a := by
    cases a; cases b; simp only [descriptor.extensions.Annotators.mk.injEq]; exact ⟨e1, e2, e3, e4, e5, e6, e7⟩
  exact same ▸ k

#print axioms find_annotators_known
#print axioms annotated_known
end AuthzProof.SchemaRules
