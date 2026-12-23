module
public import AuthzProof.ResolvePath

/-! §4.2. Partial success inferred from an operation requires a visible
    OperationInfo option, a named metadata message and a failed_requests
    field. The name is looked up in the service's package before it is read
    as a full name. Unreadable or missing metadata cannot imply support. The
    same name completes the error for a batch in which every item fails. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def MetadataExtension (s : Schema) (f : descriptor.schema.File) (e : descriptor.schema.Extension) : Prop :=
  Describes e (tag 1049) pb%"google.protobuf.MethodOptions" pb%"google.longrunning.OperationInfo" false ∧
  ∃ file, s.files.val[e.file.val]? = some file ∧ Visible s.files.val f true file.name

/-- The message `name` stands for: the one of that name in `package`, or
    else the one with exactly that name. -/
def Nearest (s : Schema) (package name : Str) (m : Message) : Prop :=
  ∃ full, SchemaDecodeExact.Qualified package name full ∧
    (Scan.Lookup (fun m => m.name = full) s.messages.val (some m) ∨
      Scan.Lookup (fun m => m.name = full) s.messages.val none ∧
      Scan.Lookup (fun m => m.name = name) s.messages.val (some m))

/-- `name` is the declared metadata type, and that message has `failed_requests`. -/
def FailedMetadata (s : Schema) (svc : Service) (rpc : descriptor.schema.Rpc) (name : Str) : Prop :=
  ∃ file, s.files.val[svc.file.val]? = some file ∧
    (∃ e ∈ s.extensions.val, MetadataExtension s file e) ∧
    ∃ r, DescriptorFrames.RecordOption.Meaning rpc.options (tag 1049) (.Ok (some r)) ∧
    Record.StringMeaning r (tag 2) (.Ok name) ∧ name.bytes.val ≠ [] ∧
    ∃ m, Nearest s file.package name m ∧ HasField m pb%"failed_requests"

private theorem metadata_scan {s : Schema} (linked : Linked s) {f : descriptor.schema.File}
    {v : Vec Str} (visible : ∀ name, name ∈ v.val ↔ Visible s.files.val f true name)
    (xs : List descriptor.schema.Extension) (inside : xs ⊆ s.extensions.val) (seen : Bool) :
    ∃ b, descriptor.register.Schema.failure_metadata_loop ⟨xs⟩ s.files v seen = .ok b ∧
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
      descriptor.register.Schema.failure_metadata_loop.body s.files v t.1 t.2
    have place : s.files.val[x.file.val]? = some file := at_x
    have go : body (⟨x::xs⟩,seen) = .ok (.cont (⟨xs⟩,next)) := by
      simp only [body,descriptor.register.Schema.failure_metadata_loop.body,
        core.slice.iter.IteratorSliceIter.next_cons,bind_ok]
      cases described <;> cases member <;>
        simp [run,index_known place,test,next]
    exact (iterate_step go).trans rest

private theorem nearest_message (s : Schema) (package name full : Str)
    (spelled : SchemaDecodeExact.Qualified package name full) :
    ∃ near, descriptor.schema.Schema.message s full = .ok near ∧
    ∃ found, (∀ {β} (k : Option Message → Result β), (if core.option.Option.is_some near = true then k near
        else descriptor.schema.Schema.message s name >>= k) = k found) ∧
      ∀ m, Nearest s package name m ↔ found = some m := by
  obtain ⟨near,run,first⟩ := message_choice s full
  obtain ⟨far,other,second⟩ := message_choice s name
  have only (m : Message) : Nearest s package name m ↔
      near = some m ∨ near = none ∧ far = some m := by
    constructor
    · rintro ⟨w,q,h⟩
      cases q.unique spelled
      exact h.imp (fun h => ((first _).mp h).symm) fun h => ⟨((first _).mp h.1).symm,((second _).mp h.2).symm⟩
    · intro h
      exact ⟨full,spelled,h.imp (fun h => (first _).mpr h.symm) fun h => ⟨(first _).mpr h.1.symm,(second _).mpr h.2.symm⟩⟩
  refine ⟨near,run,?_⟩
  cases near with
  | none => exact ⟨far,fun k => (congrArg (· >>= k) other),fun m => by simp [only m]⟩
  | some n => exact ⟨some n,fun _ => rfl,fun m => by simp [only m]⟩

private theorem swap {α : Type} {x y : Result α} {P : α → Prop} (same : x = y)
    (rest : ∃ o, y = .ok o ∧ P o) : ∃ o, x = .ok o ∧ P o := same ▸ rest

set_option maxHeartbeats 1000000 in
theorem failed_metadata {s : Schema} (linked : Linked s) {svc : Service}
    (mem : svc ∈ s.services.val) (rpc : descriptor.schema.Rpc) :
    ∃ o, descriptor.register.Schema.failure_metadata s svc rpc = .ok o ∧
      (∀ name, FailedMetadata s svc rpc name ↔ o = some name) ∧
      ∀ name, o = some name → DescriptorSize.Short name := by
  have here := List.getElem?_eq_getElem (linked.placed.services svc mem)
  have packed := (linked.sound _ (List.mem_of_getElem? here)).2.2.2
  obtain ⟨v,vis,holds⟩ := visible_known true linked here
  obtain ⟨seen,run,existsExt⟩ := metadata_scan linked holds s.extensions.val (fun _ h => h) false
  simp only [Bool.false_eq_true,false_or] at existsExt
  simp only [descriptor.register.Schema.failure_metadata,vis,bind_ok,
    alloc.vec.Vec.deref_eq,core.slice.iter.iter_eq_ok,run,FailedMetadata,here,
    Option.some.injEq,exists_eq_left',← existsExt]
  cases seen with
  | false => exact ⟨none,rfl,by simp,by simp⟩
  | true =>
    obtain ⟨opt,_,get,rfl,meaning⟩ := option_gives rpc.options (tag 1049)
    simp only [meaning,get,bind_ok,true_and,ite_true]
    cases opt with
    | Err _ => exact ⟨none,rfl,by simp,by simp⟩
    | Ok opt =>
      cases opt with
      | none => exact ⟨none,rfl,by simp,by simp⟩
      | some r =>
        obtain ⟨name,_,read,rfl,text⟩ := string_gives r (tag 2)
        simp only [core.result.Result.Ok.injEq,Option.some.injEq,exists_eq_left,read,text,bind_ok]
        cases name with
        | Err _ => exact ⟨none,rfl,by simp,by simp⟩
        | Ok name =>
          have short : DescriptorSize.Short name :=
            DescriptorSize.string_fact read (option_fit ((meaning _).mpr rfl)).small
          simp only [core.result.Result.Ok.injEq,textIsEmpty,bind_ok]
          by_cases empty : name.bytes.val = []
          · exact ⟨none,by simp [empty],by rintro _;simp only [reduceCtorEq,iff_false];rintro ⟨rfl,no,_⟩;exact no empty,by simp⟩
          have room : (s.files.val[svc.file.val]'(linked.placed.services svc mem)).package.bytes.val.length
              + 1 + name.bytes.val.length < UScalarTy.Usize.size := by
            have : 33554433 < UScalarTy.Usize.size := by decide
            have := short
            unfold DescriptorSize.Short DescriptorSize.limit at this
            omega
          obtain ⟨full,spell,spelled⟩ := SchemaDecodeExact.qualified_total _ _ room
          obtain ⟨near,first,found,second,nearest⟩ := nearest_message s _ _ _ spelled
          simp only [empty,decide_false,Bool.false_eq_true,ite_false,index_known here,bind_ok,
            alloc.string.String.deref,alloc.string.String.as_str,spell,first]
          refine swap (second _) ?_
          have pin (P : Prop) (other : Str) : name = other ∧ other.bytes.val ≠ [] ∧ P ↔ name = other ∧ P :=
            ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1 ▸ empty,h.2⟩⟩
          cases found with
          | none =>
            refine ⟨none,rfl,fun other => ?_,by simp⟩
            simp only [reduceCtorEq,iff_false]
            rintro ⟨rfl,_,m,at_m,_⟩
            cases (nearest m).mp at_m
          | some m =>
            obtain ⟨c,call,spec⟩ := has_field m pb%"failed_requests"
            have test : (Array.to_slice (Array.make (⟨15, by decide⟩ : Std.Usize) (pb%"failed_requests").bytes.val)) = (pb%"failed_requests").bytes := rfl
            cases c with
            | none =>
              refine ⟨none,?_,fun other => ?_,by simp⟩
              · change (descriptor.schema.Message.named m (pb%"failed_requests").bytes >>= _) = _
                rw [call];rfl
              simp only [reduceCtorEq,iff_false]
              rintro ⟨rfl,_,n,at_n,has⟩
              cases (nearest n).mp at_n
              cases spec.mpr has
            | some c =>
              refine ⟨some name,?_,fun other => ?_,fun _ h => Option.some.inj h ▸ short⟩
              · change (descriptor.schema.Message.named m (pb%"failed_requests").bytes >>= _) = _
                rw [call];rfl
              constructor
              · rintro ⟨rfl,_⟩;rfl
              rintro ⟨⟩
              exact ⟨rfl,empty,m,(nearest m).mpr rfl,spec.mp rfl⟩

/-- The error a batch gives when every item fails, as AIP-233 to AIP-235
    word it. Without a metadata message there is nowhere to refer to. -/
def FailureText (s : Schema) (svc : Service) (rpc : descriptor.schema.Rpc) (text : Str) : Prop :=
  (∃ name, FailedMetadata s svc rpc name ∧ text.bytes.val =
    (pb%"None of the requests succeeded, refer to the ").bytes.val ++ name.bytes.val ++
      (pb%".failed_requests for individual error details").bytes.val) ∨
  (¬ ∃ name, FailedMetadata s svc rpc name) ∧ text = pb%"None of the requests succeeded."

theorem failure_text {s : Schema} (linked : Linked s) {svc : Service}
    (mem : svc ∈ s.services.val) (rpc : descriptor.schema.Rpc) :
    Gives Eq (descriptor.register.Schema.failure_message s svc rpc) (FailureText s svc rpc) := by
  obtain ⟨o,run,only,short⟩ := failed_metadata linked mem rpc
  unfold descriptor.register.Schema.failure_message FailureText
  refine known run ?_
  simp only [only]
  cases o with
  | none =>
    refine ⟨_,_,rfl,rfl,fun text => ?_⟩
    simp
  | some name =>
    have cap := short name rfl
    have big : 16777400 < UScalarTy.Usize.size := by decide
    unfold DescriptorSize.Short DescriptorSize.limit at cap
    have before : (pb%"None of the requests succeeded, refer to the ").bytes.val.length = 45 := rfl
    have after : (pb%".failed_requests for individual error details").bytes.val.length = 45 := rfl
    obtain ⟨a,h1,b1⟩ := Text.append pb%"None of the requests succeeded, refer to the " name (by omega)
    obtain ⟨b,h2,b2⟩ := Text.append a pb%".failed_requests for individual error details"
      (by rw [b1,List.length_append];omega)
    refine ⟨b,b,?_,rfl,fun text => ?_⟩
    · change (alloc.string.String.push_str pb%"None of the requests succeeded, refer to the " name >>= _) = _
      rw [h1]
      exact h2
    simp only [Option.some.injEq,exists_eq_left',exists_eq',not_true_eq_false,false_and,or_false]
    exact ⟨fun h => NameParse.str_ext (show text.bytes.val = b.bytes.val from h.trans (by rw [b2,b1])),fun h => by rw [h,b2,b1]⟩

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
#print axioms failure_text
end AuthzProof.SchemaRules
