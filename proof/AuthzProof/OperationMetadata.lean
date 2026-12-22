module
public import AuthzProof.ResolvePath

/-! §4.2. Partial success inferred from an operation requires a visible
    OperationInfo option, a named metadata message and a failed_requests
    field. Unreadable or missing metadata cannot imply support. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def MetadataExtension (s : Schema) (f : descriptor.schema.File) (e : descriptor.schema.Extension) : Prop :=
  Describes e (tag 1049) pb%"google.protobuf.MethodOptions" pb%"google.longrunning.OperationInfo" false ∧
  ∃ file, s.files.val[e.file.val]? = some file ∧ Visible s.files.val f true file.name

def FailedMetadata (s : Schema) (svc : Service) (rpc : descriptor.schema.Rpc) : Prop :=
  ∃ file, s.files.val[svc.file.val]? = some file ∧
    (∃ e ∈ s.extensions.val, MetadataExtension s file e) ∧
    ∃ r, DescriptorFrames.RecordOption.Meaning rpc.options (tag 1049) (.Ok (some r)) ∧
    ∃ name, Record.StringMeaning r (tag 2) (.Ok name) ∧ name.bytes.val ≠ [] ∧
    ∃ m, Scan.Lookup (fun m => m.name = name) s.messages.val (some m) ∧ HasField m pb%"failed_requests"

private theorem metadata_scan {s : Schema} (linked : Linked s) {f : descriptor.schema.File}
    {v : Vec Str} (visible : ∀ name, name ∈ v.val ↔ Visible s.files.val f true name)
    (xs : List descriptor.schema.Extension) (inside : xs ⊆ s.extensions.val) (seen : Bool) :
    ∃ b, descriptor.register.Schema.operation_metadata_has_failed_requests_loop ⟨xs⟩ s.files v seen = .ok b ∧
      (b = true ↔ seen = true ∨ ∃ x ∈ xs, MetadataExtension s f x) := by
  induction xs generalizing seen with
  | nil => exact ⟨seen,rfl,by simp⟩
  | cons x xs ih =>
    have at_x := List.getElem?_eq_getElem (linked.placed.extensions x (inside List.mem_cons_self))
    obtain ⟨described,run,law⟩ := describes_known x (tag 1049) pb%"google.protobuf.MethodOptions"
      pb%"google.longrunning.OperationInfo" false
    let file := s.files.val[x.file.val]'(linked.placed.extensions x (inside List.mem_cons_self))
    obtain ⟨member,test,iff⟩ := field_contains v file.name
    let next := (described && member) || seen
    have exact_next : next = true ↔ MetadataExtension s f x ∨ seen = true := by
      simp only [MetadataExtension,at_x,Option.some.injEq,exists_eq_left',next,Bool.or_eq_true,
        Bool.and_eq_true,law,iff,visible]
      rfl
    obtain ⟨b,rest,correct⟩ := ih (fun _ mem => inside (List.mem_cons_of_mem _ mem)) next
    refine ⟨b,?_,by rw [correct,exact_next];simp [or_assoc,or_comm]⟩
    let body := fun t : core.slice.iter.Iter descriptor.schema.Extension × Bool =>
      descriptor.register.Schema.operation_metadata_has_failed_requests_loop.body s.files v t.1 t.2
    have place : s.files.val[x.file.val]? = some file := at_x
    have go : body (⟨x::xs⟩,seen) = .ok (.cont (⟨xs⟩,next)) := by
      simp only [body,descriptor.register.Schema.operation_metadata_has_failed_requests_loop.body,
        core.slice.iter.IteratorSliceIter.next_cons,bind_ok]
      cases described <;> cases member <;>
        simp [run,index_known place,test,next]
    exact (iterate_step go).trans rest

set_option maxHeartbeats 1000000 in
theorem failed_metadata {s : Schema} (linked : Linked s) {svc : Service}
    (mem : svc ∈ s.services.val) (rpc : descriptor.schema.Rpc) :
    ∃ b, descriptor.register.Schema.operation_metadata_has_failed_requests s svc rpc = .ok b ∧
      (b = true ↔ FailedMetadata s svc rpc) := by
  have here := List.getElem?_eq_getElem (linked.placed.services svc mem)
  obtain ⟨v,vis,holds⟩ := visible_known true linked here
  obtain ⟨seen,run,existsExt⟩ := metadata_scan linked holds s.extensions.val (fun _ h => h) false
  simp only [Bool.false_eq_true,false_or] at existsExt
  simp only [descriptor.register.Schema.operation_metadata_has_failed_requests,vis,bind_ok,
    alloc.vec.Vec.deref_eq,core.slice.iter.iter_eq_ok,run,FailedMetadata,here,
    Option.some.injEq,exists_eq_left',← existsExt]
  cases seen with
  | false => exact ⟨false,rfl,by simp⟩
  | true =>
    obtain ⟨opt,_,get,rfl,meaning⟩ := option_gives rpc.options (tag 1049)
    simp only [meaning,get,bind_ok,true_and,ite_true]
    cases opt with
    | Err _ => exact ⟨false,rfl,by simp⟩
    | Ok opt =>
      cases opt with
      | none => exact ⟨false,rfl,by simp⟩
      | some r =>
        obtain ⟨name,_,read,rfl,text⟩ := string_gives r (tag 2)
        simp only [core.result.Result.Ok.injEq,Option.some.injEq,exists_eq_left,read,text,bind_ok]
        cases name with
        | Err _ => exact ⟨false,rfl,by simp⟩
        | Ok name =>
          obtain ⟨m,resolve,lookup⟩ := message_choice s name
          simp only [core.result.Result.Ok.injEq,exists_eq_left,lookup,textIsEmpty,bind_ok]
          by_cases empty : name.bytes.val = []
          · exact ⟨false,by simp [empty],by simp [empty]⟩
          simp only [empty,decide_false,Bool.false_eq_true,ite_false,resolve,bind_ok]
          cases m with
          | none => exact ⟨false,rfl,by simp⟩
          | some m =>
            obtain ⟨c,call,spec⟩ := has_field m pb%"failed_requests"
            refine ⟨core.option.Option.is_some c,?_,by simpa [empty] using spec⟩
            change (descriptor.schema.Message.named m (pb%"failed_requests").bytes >>= _) = _
            rw [call];rfl

def DeclaresBool (m : Message) (name : Str) :=
  ∃ c, Scan.Lookup (fun c => c.name.bytes.val = name.bytes.val) m.fields.val (some c) ∧
    c.kind = ⟨8,by decide⟩ ∧ c.repeated = false

theorem declares_bool (m : Message) (name : Str) :
    ∃ b, descriptor.register.declares_bool_field m name = .ok b ∧
      (b = true ↔ DeclaresBool m name) := by
  obtain ⟨c,run,law⟩ := field_choice m name
  simp only [descriptor.register.declares_bool_field,alloc.string.String.as_bytes,bind_ok,run,
    DeclaresBool,law]
  cases c with
  | none => exact ⟨false,rfl,by simp⟩
  | some c =>
    by_cases kind : c.kind = ⟨8,by decide⟩ <;> cases rep : c.repeated <;> simp [kind,rep]

def StandardIs (m : descriptor.Method) (op : descriptor.Standard) :=
  ∃ a, m.address = some a ∧ a.operation = op

theorem standard_is (m : descriptor.Method) (op : descriptor.Standard) :
    ∃ b, descriptor.Method.is_standard m op = .ok b ∧ (b = true ↔ StandardIs m op) := by
  unfold descriptor.Method.is_standard StandardIs
  cases m.address with
  | none => exact ⟨false,rfl,by simp⟩
  | some a =>
    simp only [Option.some.injEq,exists_eq_left']
    cases a.operation <;> cases op <;>
      first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

#print axioms failed_metadata
end AuthzProof.SchemaRules
