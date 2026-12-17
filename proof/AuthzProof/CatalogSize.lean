module
public import AuthzProof.ServerCapacity
public import AuthzProof.Service
public import AuthzProof.ClientGatewayLaws

/-! Structural size bounds for catalogs produced by
    `descriptor.register.Catalog.interpret`.

    `StructuralCatalogBound` covers the service-name bound, requirement
    permission-key byte lengths and writer field-guard permission-key byte
    lengths.  Operation-count arithmetic is deliberately separated into
    `CatalogOperationRoom` (runtime address-space room) and
    `CatalogOperationBudget` (the exact inequality currently hard-coded in
    `ServerCapacity.MethodBound`), because `field_guards::fields_for` expands
    acyclic message DAG paths exponentially.

    The lemmas below establish payload/record/merged bounds from
    `wire.decode`, schema-framing cap facts, resource text bounds and
    permission-key construction bounds.  The remaining schema/registration
    composition is not asserted here; see the theorem list for the current
    compiled frontier. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogSize
open AuthzProof

abbrev flowBound : Nat := ServerCapacity.flowBound

/-- `Catalog.service` is either absent or has the §4.2 DNS byte bound. -/
def ServiceBound (c : descriptor.Catalog) : Prop :=
  ∀ s, c.service = some s → s.val.length ≤ 253

theorem serviceBound_iff (c : descriptor.Catalog) :
    ServiceBound c ↔ Authoring.ServiceBound c := Iff.rfl

/-- Every requirement permission key fits the coarse flow budget. -/
def RequirementKeyBound (method : descriptor.Method) : Prop :=
  ∀ r ∈ method.requirements.val, r.permission.key.val.length ≤ flowBound

/-- Every guarded field in a writer's flattened field table carries a
    permission key fitting the flow budget. -/
def WriterGuardBound (w : guards.Writer) : Prop :=
  ∀ field ∈ w.fields.val, ∀ guard : descriptor.Permission,
    field.guard = some guard → guard.key.val.length ≤ flowBound

theorem writerGuardBound_of_fields {w : guards.Writer}
    (h : ∀ field ∈ w.fields.val,
      match field.guard with
      | none => True
      | some permission => permission.key.val.length ≤ flowBound) :
    WriterGuardBound w := by
  intro field hf guard hg
  have := h field hf
  rw [hg] at this
  exact this

theorem writerGuardBound_fields {w : guards.Writer}
    (h : WriterGuardBound w) :
    ∀ field ∈ w.fields.val,
      match field.guard with
      | none => True
      | some permission => permission.key.val.length ≤ flowBound := by
  intro field hf
  cases hg : field.guard with
  | none => trivial
  | some permission => exact h field hf permission hg

/-- Structural method facts that follow from descriptor provenance alone:
    requirement keys and writer field-guard keys fit the byte budget. -/
def MethodStructuralBound (method : descriptor.Method) : Prop :=
  RequirementKeyBound method ∧
  match method.writer with
  | none => True
  | some w => WriterGuardBound w

/-- Structural catalog predicate.  Its first conjunct is exactly
    `Authoring.ServiceBound`, the service premise of
    `ServerCapacity.CatalogBound`. -/
def StructuralCatalogBound (c : descriptor.Catalog) : Prop :=
  Authoring.ServiceBound c ∧
    ∀ method ∈ c.methods.val, MethodStructuralBound method

/-- The exact operation-count inequality currently required by
    `ServerCapacity.MethodBound`.  It is *not* proved from interpretation:
    `field_guards::fields_for` expands every path of an acyclic message DAG,
    so a binary `M0 → M1 → … → M_d` descriptor of a few kilobytes yields
    `2^(d+2)-1` writer fields, exceeding this bound at `d = 28`.  This is a
    runtime memory/address-space premise until the Rust path expansion is
    capped or deduplicated. -/
def MethodOperationBudget (method : descriptor.Method) : Prop :=
  method.requirements.val.length +
      (match method.writer with
       | some w => 2 * w.fields.val.length
       | none => 0) ≤ flowBound

/-- Runtime address-space room for the operation arithmetic, independent of
    the coarse `flowBound`.  The generated `Vec` bounds only require lengths
    below `UScalarTy.Usize.size`; this predicate leaves half the address
    space as headroom for downstream `prefix + key + resource + suffix`
    concatenations. -/
def MethodOperationRoom (method : descriptor.Method) : Prop :=
  method.requirements.val.length +
      (match method.writer with
       | some w => 2 * w.fields.val.length
       | none => 0) + 1 < UScalarTy.Usize.size / 2

def CatalogOperationBudget (c : descriptor.Catalog) : Prop :=
  ∀ method ∈ c.methods.val, MethodOperationBudget method

def CatalogOperationRoom (c : descriptor.Catalog) : Prop :=
  ∀ method ∈ c.methods.val, MethodOperationRoom method

theorem structuralCatalogBound_service {c : descriptor.Catalog}
    (h : StructuralCatalogBound c) : ServiceBound c := h.1

theorem structuralCatalogBound_requirements {c : descriptor.Catalog}
    (h : StructuralCatalogBound c) {method : descriptor.Method}
    (hm : method ∈ c.methods.val) :
    ∀ r ∈ method.requirements.val, r.permission.key.val.length ≤ flowBound :=
  (h.2 method hm).1

theorem structuralCatalogBound_writer {c : descriptor.Catalog}
    (h : StructuralCatalogBound c) {method : descriptor.Method}
    (hm : method ∈ c.methods.val) {w : guards.Writer}
    (hw : method.writer = some w) : WriterGuardBound w := by
  have hm' := (h.2 method hm).2
  rw [hw] at hm'
  exact hm'

theorem operationRoom_of_budget {method : descriptor.Method}
    (h : MethodOperationBudget method) : MethodOperationRoom method := by
  unfold MethodOperationBudget at h
  change method.requirements.val.length +
      (match method.writer with
       | some w => 2 * w.fields.val.length
       | none => 0) ≤ 1073741824 at h
  unfold MethodOperationRoom
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  have hhalf : 18446744073709551616 / 2 = 9223372036854775808 := rfl
  rw [hsize, hhalf]
  omega

/-- Conversion to the current `ServerCapacity.CatalogBound`.  The only
    premise beyond `StructuralCatalogBound` is the operation-count budget
    forced by the existing `ServerCapacity.MethodBound` shape (equivalently,
    a runtime-memory premise could be used if `ServerCapacity` changed its
    count bound to `MethodOperationRoom` / `UScalarTy.Usize.size`). -/
theorem catalogBound_of_structural {c : descriptor.Catalog}
    (hstruct : StructuralCatalogBound c) :
    ServerCapacity.CatalogBound c := by
  refine ⟨hstruct.1, ?_⟩
  intro method hm
  have hs := hstruct.2 method hm
  refine ⟨hs.1, ?_⟩
  cases hw : method.writer with
  | none => simp
  | some w =>
    exact writerGuardBound_fields (by
      have h := hs.2
      rw [hw] at h
      exact h)

theorem catalogBound_of_structural_and_budget {c : descriptor.Catalog}
    (hstruct : StructuralCatalogBound c)
    (_hbudget : CatalogOperationBudget c) :
    ServerCapacity.CatalogBound c :=
  catalogBound_of_structural hstruct

theorem catalogRoom_of_operationRoom {c : descriptor.Catalog}
    (hroom : CatalogOperationRoom c) :
    ServerCapacity.CatalogRoom c := by
  intro method hm
  have hM : MethodOperationRoom method := hroom method hm
  dsimp only [MethodOperationRoom] at hM
  unfold ServerCapacity.MethodRoom
  cases hw : method.writer <;> simp only [hw] at hM ⊢ <;> omega

/-- `geometry.service_name` returns `true` only for text at most 253 bytes:
    the generated function rejects longer input before entering its scan. -/
theorem service_name_true_length {value : name.Text}
    (h : descriptor.geometry.service_name value = .ok true) :
    value.val.length ≤ 253 := by
  by_cases bound : value.val.length ≤ 253
  · exact bound
  · have over : (⟨253, by decide⟩ : Std.Usize) < Slice.len value := by
      change 253 < value.val.length
      omega
    simp [descriptor.geometry.service_name, name.Text.as_bytes, over] at h

/-! ## Byte payload bounds from the wire grammar -/

/-- Every `Bytes` value carried by a field fits in the byte budget `L`. -/
def BytesBound (L : Nat) (field : wire.Field) : Prop :=
  ∀ data : Slice Std.U8, field.value = .Bytes data → data.val.length ≤ L

theorem payload_bytes_bound {xs : AuthzProof.Varint.Bytes} {tag : Nat}
    {value : wire.Value} {n : Nat}
    (h : AuthzProof.Field.Payload xs tag (.Ok (n, value))) :
    ∀ data, value = .Bytes data → data.val.length ≤ xs.length := by
  cases h with
  | word _ => intro data hd; cases hd
  | low64 _ _ => intro data hd; cases hd
  | @bytes v k m spelling fits content =>
    intro data hd
    injection hd with same
    subst same
    rw [content, List.length_take, List.length_drop]
    rw [Nat.min_eq_left (by omega)]
    omega
  | start => intro data hd; cases hd
  | stop => intro data hd; cases hd
  | low32 _ _ => intro data hd; cases hd


theorem payload_bytes_le_first {xs : AuthzProof.Varint.Bytes} {tag : Nat} {n : Nat}
    {data : Slice Std.U8}
    (h : AuthzProof.Field.Payload xs tag (.Ok (n, .Bytes data))) :
    data.val.length ≤ n := by
  cases h with
  | @bytes offset length value spelling fits content =>
    have hlen : data.val.length = length := by
      rw [content, List.length_take, List.length_drop]
      rw [Nat.min_eq_left (by omega)]
    omega

theorem field_meaning_payload_le_width {xs : AuthzProof.Varint.Bytes} {width : Std.Usize}
    {field : wire.Field}
    (h : AuthzProof.Field.Meaning xs (.Ok (width, field))) :
    (match field.value with
     | .Bytes data => data.val.length
     | _ => 0) ≤ width.val := by
  cases h with
  | success spelling valid body len numEq =>
    rename_i k tag n value number
    cases value with
    | Bytes data =>
      simp only
      have hb := payload_bytes_le_first (xs := List.drop k xs) (tag := tag % 8)
        (n := n) (data := data) body
      omega
    | Varint _ => exact Nat.zero_le _
    | Fixed64 _ => exact Nat.zero_le _
    | Start => exact Nat.zero_le _
    | End => exact Nat.zero_le _
    | Fixed32 _ => exact Nat.zero_le _

theorem field_meaning_bytes_bound {xs : AuthzProof.Varint.Bytes} {width : Std.Usize}
    {field : wire.Field}
    (h : AuthzProof.Field.Meaning xs (.Ok (width, field))) :
    BytesBound xs.length field := by
  cases h with
  | success spelling valid body len numEq =>
    rename_i k tag n value number
    intro data hd
    have hb := payload_bytes_bound body data hd
    have hdrop : (xs.drop k).length ≤ xs.length := by
      rw [List.length_drop]
      omega
    exact Nat.le_trans hb hdrop

theorem suffix_bytes_bound {frame : wire.Frame} {xs : AuthzProof.Varint.Bytes}
    {stack : List Std.U32} {answer : AuthzProof.Frame.Occurrences}
    (read : AuthzProof.Frame.Suffix frame xs stack answer) :
    match answer with
    | .Ok fields => ∀ f ∈ fields, BytesBound xs.length f
    | .Err _ => True := by
  induction read with
  | complete => intro f hf; cases hf
  | unterminated => trivial
  | malformed _ _ => trivial
  | rejected _ _ => trivial
  | @more xs width field stack after answer part marks rest ih =>
    cases answer with
    | Ok fields =>
      intro f hf
      simp only [List.mem_cons] at hf
      cases hf with
      | inl same =>
        subst same
        exact field_meaning_bytes_bound part
      | inr tail =>
        have hb := ih f tail
        intro data hd
        have hle := hb data hd
        have hdrop : (xs.drop width.val).length ≤ xs.length := by
          rw [List.length_drop]
          omega
        exact Nat.le_trans hle hdrop
    | Err reason => trivial

theorem frame_meaning_bytes_bound {frame : wire.Frame} {xs : AuthzProof.Varint.Bytes}
    {out : alloc.vec.Vec wire.Field}
    (h : AuthzProof.Frame.Meaning frame xs (.Ok out)) :
    ∀ f ∈ out.val, BytesBound xs.length f := by
  cases h with
  | decoded fits reads => exact suffix_bytes_bound reads


theorem suffix_allBytes_bound {frame : wire.Frame} {xs : AuthzProof.Varint.Bytes}
    {stack : List Std.U32} {answer : AuthzProof.Frame.Occurrences}
    (read : AuthzProof.Frame.Suffix frame xs stack answer) :
    match answer with
    | .Ok fields =>
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes fields ≤ xs.length
    | .Err _ => True := by
  induction read with
  | complete => simp [AuthzProof.ClientGatewayLaws.RecordMerged.allBytes]
  | unterminated => trivial
  | malformed _ _ => trivial
  | rejected _ _ => trivial
  | @more xs width field stack after answer part marks rest ih =>
    cases answer with
    | Ok fields =>
      have hhead := field_meaning_payload_le_width part
      have htail : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes fields ≤
          xs.length - width.val := by
        simpa [List.length_drop] using ih
      have hwidth : width.val ≤ xs.length := (AuthzProof.Field.Meaning.consumption part).2
      change AuthzProof.ClientGatewayLaws.RecordMerged.allBytes (field :: fields) ≤ xs.length
      calc
        AuthzProof.ClientGatewayLaws.RecordMerged.allBytes (field :: fields) =
            (match field.value with
             | .Bytes data => data.val.length
             | _ => 0) +
            AuthzProof.ClientGatewayLaws.RecordMerged.allBytes fields := rfl
        _ ≤ width.val + (xs.length - width.val) := Nat.add_le_add hhead htail
        _ = xs.length := Nat.add_sub_of_le hwidth
    | Err reason => trivial

theorem frame_meaning_allBytes_bound {frame : wire.Frame} {xs : AuthzProof.Varint.Bytes}
    {out : alloc.vec.Vec wire.Field}
    (h : AuthzProof.Frame.Meaning frame xs (.Ok out)) :
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes out.val ≤ xs.length := by
  cases h with
  | decoded fits reads => exact suffix_allBytes_bound reads

theorem wire_decode_allBytes_bound (input : Slice Std.U8) (frame : wire.Frame)
    (out : alloc.vec.Vec wire.Field)
    (h : wire.decode input frame = .ok (.Ok out)) :
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes out.val ≤ input.val.length := by
  have meaning := (AuthzProof.Frame.exact_result input frame (.Ok out)).mp h
  exact frame_meaning_allBytes_bound meaning

theorem wire_decode_bytes_bound (input : Slice Std.U8) (frame : wire.Frame)
    (out : alloc.vec.Vec wire.Field)
    (h : wire.decode input frame = .ok (.Ok out)) :
    ∀ f ∈ out.val, BytesBound input.val.length f := by
  have meaning := (AuthzProof.Frame.exact_result input frame (.Ok out)).mp h
  exact frame_meaning_bytes_bound meaning

/-- A descriptor record whose field count and every byte payload fit `L`. -/
def RecordBounded (L : Nat) (record : descriptor.record.Record) : Prop :=
  record.fields.val.length ≤ L ∧
    ∀ f ∈ record.fields.val, BytesBound L f

theorem recordBounded_of_parse {input : Slice Std.U8} {record : descriptor.record.Record}
    (h : descriptor.record.Record.parse input = .ok (.Ok record)) :
    RecordBounded input.val.length record := by
  have meaning :=
    (AuthzProof.ClientGatewayLaws.RecordParse.exact input (.Ok record)).mp h
  cases meaning with
  | parsed reads =>
    exact ⟨(AuthzProof.Frame.Meaning.success_bounds reads).1,
      AuthzProof.CatalogSize.frame_meaning_bytes_bound reads⟩


theorem recordBounded_of_parse_payloads {input : Slice Std.U8} {record : descriptor.record.Record}
    (h : descriptor.record.Record.parse input = .ok (.Ok record)) :
    RecordBounded input.val.length record ∧
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val ≤ input.val.length := by
  have meaning :=
    (AuthzProof.ClientGatewayLaws.RecordParse.exact input (.Ok record)).mp h
  cases meaning with
  | parsed reads =>
    exact ⟨⟨(AuthzProof.Frame.Meaning.success_bounds reads).1,
        AuthzProof.CatalogSize.frame_meaning_bytes_bound reads⟩,
      AuthzProof.CatalogSize.frame_meaning_allBytes_bound reads⟩

theorem occurrences_bytes_bound {record : descriptor.record.Record} {number : Std.U32}
    {L : Nat} (hb : RecordBounded L record) :
    ∀ f ∈ AuthzProof.Record.occurrences record.fields.val number,
      BytesBound L f := by
  intro f hf
  exact hb.2 f (List.mem_filter.mp hf).1

theorem readings_text_bound {fields : List wire.Field} {values : List name.Text}
    {L : Nat}
    (h : AuthzProof.Record.Readings AuthzProof.Record.TextReading fields (.Ok values))
    (hfields : ∀ f ∈ fields, BytesBound L f) :
    ∀ v ∈ values, v.val.length ≤ L := by
  induction fields generalizing values with
  | nil =>
    cases h with
    | nil => intro v hv; cases hv
  | cons field rest ih =>
    cases h with
    | keep head tail =>
      intro v hv
      rw [List.mem_cons] at hv
      cases hv with
      | inl same =>
        subst same
        exact hfields field List.mem_cons_self v head.1
      | inr mem =>
        exact ih tail (fun g hg => hfields g (List.mem_cons_of_mem field hg)) v mem

theorem getLast_getD_length_le {values : List name.Text} {empty : name.Text}
    {L : Nat} (hempty : empty.val.length = 0)
    (hall : ∀ v ∈ values, v.val.length ≤ L) :
    (values.getLast?.getD empty).val.length ≤ L := by
  induction values with
  | nil => simp [hempty]
  | cons first rest ih =>
    cases rest with
    | nil =>
      simpa using hall first List.mem_cons_self
    | cons second tail =>
      have htail : ∀ v ∈ second :: tail, v.val.length ≤ L := by
        intro v hv
        exact hall v (List.mem_cons_of_mem first hv)
      simpa [List.getLast?] using ih htail

theorem filter_allBytes_le (P : wire.Field → Bool) (fields : List wire.Field) :
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes (fields.filter P) ≤
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes fields := by
  induction fields with
  | nil => simp [AuthzProof.ClientGatewayLaws.RecordMerged.allBytes]
  | cons field rest ih =>
    cases hp : P field <;>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, ite_true,
        AuthzProof.ClientGatewayLaws.RecordMerged.allBytes] <;> omega

theorem readings_merged_bounds {fields : List wire.Field}
    {values : List descriptor.record.Record}
    (h : AuthzProof.Record.Readings
      AuthzProof.ClientGatewayLaws.RecordMessages.ParseReading fields (.Ok values)) :
    (∀ record ∈ values,
        RecordBounded (AuthzProof.ClientGatewayLaws.RecordMerged.allBytes fields) record) ∧
    (values.map (fun record => record.fields.val.length)).sum ≤
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes fields := by
  induction fields generalizing values with
  | nil =>
    cases h with
    | nil => simp [AuthzProof.ClientGatewayLaws.RecordMerged.allBytes]
  | cons field rest ih =>
    cases values with
    | nil => cases h
    | cons headValue tailValues =>
      cases h with
      | keep head tail =>
        obtain ⟨number, value⟩ := field
        cases value with
        | Bytes data =>
          simp only [AuthzProof.ClientGatewayLaws.RecordMessages.ParseReading] at head
          have hdata := recordBounded_of_parse_payloads head
          have hrest := ih tail
          let full := AuthzProof.ClientGatewayLaws.RecordMerged.allBytes
            (⟨number, .Bytes data⟩ :: rest)
          have hsplit : full = data.val.length +
              AuthzProof.ClientGatewayLaws.RecordMerged.allBytes rest := rfl
          have hdataLe : data.val.length ≤ full := by rw [hsplit]; omega
          have hrestLe : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes rest ≤ full := by
            rw [hsplit]; omega
          refine ⟨?_, ?_⟩
          · intro record mem
            rw [List.mem_cons] at mem
            cases mem with
            | inl same =>
              subst same
              refine ⟨Nat.le_trans hdata.1.1 hdataLe, ?_⟩
              intro f hf bytes hbytes
              exact Nat.le_trans (hdata.1.2 f hf bytes hbytes) hdataLe
            | inr mem =>
              have hb := hrest.1 record mem
              refine ⟨Nat.le_trans hb.1 hrestLe, ?_⟩
              intro f hf bytes hbytes
              exact Nat.le_trans (hb.2 f hf bytes hbytes) hrestLe
          · simp only [List.map_cons, List.sum_cons]
            change headValue.fields.val.length +
                (tailValues.map (fun record => record.fields.val.length)).sum ≤
              data.val.length + AuthzProof.ClientGatewayLaws.RecordMerged.allBytes rest
            exact Nat.add_le_add hdata.1.1 hrest.2
        | Varint _ | Fixed64 _ | Start | End | Fixed32 _ =>
          simp only [AuthzProof.ClientGatewayLaws.RecordMessages.ParseReading] at head
          cases head

theorem record_merged_bound {record merged : descriptor.record.Record}
    {number : Std.U32} {L : Nat}
    (h : descriptor.record.Record.merged record number = .ok (.Ok merged))
    (hall : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val ≤ L)
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val <
      UScalarTy.Usize.size) :
    RecordBounded L merged := by
  have meaning :=
    (AuthzProof.ClientGatewayLaws.RecordMerged.exact record number (.Ok merged) room).mp h
  unfold AuthzProof.ClientGatewayLaws.RecordMerged.Meaning at meaning
  unfold AuthzProof.Record.Meaning at meaning
  obtain ⟨values, readings, out⟩ := meaning
  have hbounds := readings_merged_bounds readings
  have hselected : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes
      (AuthzProof.Record.occurrences record.fields.val number) ≤
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val := by
    unfold AuthzProof.Record.occurrences
    exact filter_allBytes_le _ _
  have hLe : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes
      (AuthzProof.Record.occurrences record.fields.val number) ≤ L :=
    Nat.le_trans hselected hall
  have hsum : (values.map (fun r => r.fields.val.length)).sum ≤ L :=
    Nat.le_trans hbounds.2 hLe
  have hflatLen : (AuthzProof.ClientGatewayLaws.RecordMerged.flatten values).length =
      (values.map (fun r => r.fields.val.length)).sum := by
    unfold AuthzProof.ClientGatewayLaws.RecordMerged.flatten
    simp [List.map_map, Function.comp_def]
  refine ⟨?_, ?_⟩
  · rw [out, hflatLen]
    exact hsum
  · intro f hf
    rw [out] at hf
    unfold AuthzProof.ClientGatewayLaws.RecordMerged.flatten at hf
    obtain ⟨childFields, hchild, hf⟩ := List.mem_flatten.mp hf
    obtain ⟨record', hrecord, rfl⟩ := List.mem_map.mp hchild
    have hrb := hbounds.1 record' hrecord
    intro bytes hbytes
    exact Nat.le_trans (hrb.2 f hf bytes hbytes) hLe

theorem record_string_bound {record : descriptor.record.Record} {number : Std.U32}
    {value : name.Text} {L : Nat}
    (h : descriptor.record.Record.string record number = .ok (.Ok value))
    (hb : RecordBounded L record) : value.val.length ≤ L := by
  have meaning := (AuthzProof.Record.string_exact record number (.Ok value)).mp h
  unfold AuthzProof.Record.StringMeaning AuthzProof.Record.Meaning at meaning
  obtain ⟨values, readings, out⟩ := meaning
  have hall := readings_text_bound readings (occurrences_bytes_bound (L := L) hb)
  rw [out]
  exact getLast_getD_length_le (L := L) (by rfl) hall

theorem record_strings_bound {record : descriptor.record.Record} {number : Std.U32}
    {values : alloc.vec.Vec name.Text} {L : Nat}
    (h : descriptor.record.Record.strings record number = .ok (.Ok values))
    (hb : RecordBounded L record) :
    values.val.length ≤ L ∧ ∀ v ∈ values.val, v.val.length ≤ L := by
  refine ⟨Nat.le_trans (AuthzProof.Record.strings_bound h) hb.1, ?_⟩
  have meaning := (AuthzProof.Record.strings_exact record number (.Ok values)).mp h
  unfold AuthzProof.Record.StringsMeaning AuthzProof.Record.Meaning at meaning
  obtain ⟨readingsValues, readings, out⟩ := meaning
  have hall := readings_text_bound readings (occurrences_bytes_bound (L := L) hb)
  intro v hv
  rw [out] at hv
  exact hall v hv

theorem readings_parse_bound {fields : List wire.Field} {values : List descriptor.record.Record}
    {L : Nat}
    (h : AuthzProof.Record.Readings
      AuthzProof.ClientGatewayLaws.RecordMessages.ParseReading fields (.Ok values))
    (hfields : ∀ f ∈ fields, BytesBound L f) :
    ∀ record ∈ values, RecordBounded L record := by
  induction fields generalizing values with
  | nil =>
    cases h with
    | nil => intro record hr; cases hr
  | cons field rest ih =>
    cases h with
    | keep head tail =>
      intro record hr
      rw [List.mem_cons] at hr
      cases hr with
      | inl same =>
        subst same
        obtain ⟨number, value⟩ := field
        cases value with
        | Bytes data =>
          simp only [AuthzProof.ClientGatewayLaws.RecordMessages.ParseReading] at head
          have dataLen : data.val.length ≤ L :=
            hfields ⟨number, .Bytes data⟩ List.mem_cons_self data rfl
          have rb := recordBounded_of_parse head
          refine ⟨Nat.le_trans rb.1 dataLen, ?_⟩
          intro f hf
          exact fun bytes hbytes =>
            Nat.le_trans (rb.2 f hf bytes hbytes) dataLen
        | Varint _ | Fixed64 _ | Start | End | Fixed32 _ =>
          simp only [AuthzProof.ClientGatewayLaws.RecordMessages.ParseReading] at head
          cases head
      | inr mem =>
        exact ih tail (fun g hg => hfields g (List.mem_cons_of_mem field hg)) record mem


theorem readings_parse_payloads_bound {fields : List wire.Field}
    {values : List descriptor.record.Record} {L : Nat}
    (h : AuthzProof.Record.Readings
      AuthzProof.ClientGatewayLaws.RecordMessages.ParseReading fields (.Ok values))
    (hfields : ∀ f ∈ fields, BytesBound L f) :
    ∀ record ∈ values, RecordBounded L record ∧
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val ≤ L := by
  induction fields generalizing values with
  | nil =>
    cases h with
    | nil => intro record hr; cases hr
  | cons field rest ih =>
    cases h with
    | keep head tail =>
      intro record hr
      rw [List.mem_cons] at hr
      cases hr with
      | inl same =>
        subst same
        obtain ⟨number, value⟩ := field
        cases value with
        | Bytes data =>
          simp only [AuthzProof.ClientGatewayLaws.RecordMessages.ParseReading] at head
          have dataLen : data.val.length ≤ L :=
            hfields ⟨number, .Bytes data⟩ List.mem_cons_self data rfl
          have hdata := recordBounded_of_parse_payloads head
          refine ⟨⟨Nat.le_trans hdata.1.1 dataLen, ?_⟩,
            Nat.le_trans hdata.2 dataLen⟩
          intro f hf bytes hbytes
          exact Nat.le_trans (hdata.1.2 f hf bytes hbytes) dataLen
        | Varint _ | Fixed64 _ | Start | End | Fixed32 _ =>
          simp only [AuthzProof.ClientGatewayLaws.RecordMessages.ParseReading] at head
          cases head
      | inr mem =>
        exact ih tail (fun g hg => hfields g (List.mem_cons_of_mem field hg)) record mem

theorem record_messages_parsed_bound {record : descriptor.record.Record}
    {number : Std.U32} {records : alloc.vec.Vec descriptor.record.Record} {L : Nat}
    (h : descriptor.record.Record.messages record number = .ok (.Ok records))
    (hb : RecordBounded L record) :
    records.val.length ≤ L ∧
      ∀ child ∈ records.val, RecordBounded L child ∧
        AuthzProof.ClientGatewayLaws.RecordMerged.allBytes child.fields.val ≤ L := by
  have meaning :=
    (AuthzProof.ClientGatewayLaws.RecordMessages.exact record number (.Ok records)).mp h
  unfold AuthzProof.ClientGatewayLaws.RecordMessages.Meaning
    AuthzProof.Record.Meaning at meaning
  obtain ⟨values, readings, out⟩ := meaning
  refine ⟨?_, ?_⟩
  · rw [out]
    rw [AuthzProof.Record.Readings.length_eq readings]
    exact Nat.le_trans (List.length_filter_le ..) hb.1
  · intro child hchild
    rw [out] at hchild
    exact readings_parse_payloads_bound readings (occurrences_bytes_bound (L := L) hb)
      child hchild

theorem record_messages_bound {record : descriptor.record.Record} {number : Std.U32}
    {records : alloc.vec.Vec descriptor.record.Record} {L : Nat}
    (h : descriptor.record.Record.messages record number = .ok (.Ok records))
    (hb : RecordBounded L record) :
    records.val.length ≤ L ∧ ∀ child ∈ records.val, RecordBounded L child := by
  have meaning :=
    (AuthzProof.ClientGatewayLaws.RecordMessages.exact record number (.Ok records)).mp h
  unfold AuthzProof.ClientGatewayLaws.RecordMessages.Meaning
    AuthzProof.Record.Meaning at meaning
  obtain ⟨values, readings, out⟩ := meaning
  refine ⟨?_, ?_⟩
  · rw [out]
    rw [AuthzProof.Record.Readings.length_eq readings]
    exact Nat.le_trans (List.length_filter_le ..) hb.1
  · intro child hchild
    rw [out] at hchild
    exact readings_parse_bound readings (occurrences_bytes_bound (L := L) hb) child hchild

theorem record_option_bound {record : descriptor.record.Record} {number : Std.U32}
    {parsed : descriptor.record.Record} {L : Nat}
    (h : descriptor.record.Record.option record number = .ok (.Ok (some parsed)))
    (hb : RecordBounded L record) : RecordBounded L parsed := by
  have meaning :=
    (AuthzProof.ClientGatewayLaws.RecordOption.exact record number (.Ok (some parsed))).mp h
  unfold AuthzProof.ClientGatewayLaws.RecordOption.Meaning at meaning
  cases meaning with
  | @some field rest data parsed occ bytes only parseEq =>
    have memOcc : field ∈ AuthzProof.Record.occurrences record.fields.val number := by
      rw [occ]
      exact List.mem_cons_self
    have memField : field ∈ record.fields.val := (List.mem_filter.mp memOcc).1
    have dataLen : data.val.length ≤ L := hb.2 field memField data bytes
    have rb := recordBounded_of_parse parseEq
    refine ⟨Nat.le_trans rb.1 dataLen, ?_⟩
    intro f hf
    exact fun bytesValue hbytes =>
      Nat.le_trans (rb.2 f hf bytesValue hbytes) dataLen

theorem qualified_length_le {a b out : name.Text}
    (room : a.val.length + 1 + b.val.length < UScalarTy.Usize.size)
    (h : name.Text.qualified a b = .ok out) :
    out.val.length ≤ a.val.length + 1 + b.val.length := by
  obtain ⟨witness, hw, spec⟩ := AuthzProof.Text.qualified a b room
  have same : witness = out := Result.ok.inj (hw.symm.trans h)
  subst same
  rcases spec with ⟨empty, rfl⟩ | ⟨_, eq⟩
  · simp [empty]
  · rw [eq]; simp only [List.length_append, List.length_cons]; omega

theorem permission_for_key_bound {authz : descriptor.field_guards.FieldAuthz}
    {resource : descriptor.Resource} {permission : descriptor.Permission}
    (room : resource.plural.val.length + 1 + authz.operation.val.length <
      UScalarTy.Usize.size)
    (h : descriptor.field_guards.permission_for authz resource = .ok (.Ok permission)) :
    permission.key.val.length ≤
      resource.plural.val.length + 1 + authz.operation.val.length := by
  unfold descriptor.field_guards.permission_for at h
  simp only [AuthzProof.textIsEmpty, bind_ok] at h
  by_cases empty : resource.plural.val = []
  · simp [empty] at h
  · simp only [empty, decide_false, Bool.false_eq_true, ite_false] at h
    cases hq : name.Text.qualified resource.plural authz.operation with
    | fail e => simp [hq] at h
    | exhausted => simp [hq] at h
    | ok key =>
      simp only [hq, bind_ok, AuthzProof.textClone] at h
      injection h with inner
      injection inner with same
      have hkey : permission.key = key := congrArg descriptor.Permission.key same.symm
      rw [hkey]
      exact qualified_length_le room hq

theorem read_optional_body_ok_service
    (message resource_type : name.Text) (parts : alloc.vec.Vec name.Text)
    (plural name_field : name.Text) (iter : core.slice.iter.Iter name.Text)
    (patterns : alloc.vec.Vec domain.Pattern) (t : name.Text)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
      parts (⟨0, by decide⟩ : Std.Usize) = .ok t)
    (r : descriptor.Resource)
    (h : descriptor.geometry.Resource.read_optional_loop0.body message resource_type
      parts plural name_field iter patterns = .ok (.done (.Ok r))) :
    r.service = t ∧ r.plural = plural := by
  cases iter with
  | mk remaining =>
    cases remaining with
    | nil =>
      cases h1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
          parts (⟨1, by decide⟩ : Std.Usize) with
      | fail e => simp [descriptor.geometry.Resource.read_optional_loop0.body,
          core.slice.iter.IteratorSliceIter.next, bind_ok, AuthzProof.textClone,
          hindex, h1] at h
      | exhausted => simp [descriptor.geometry.Resource.read_optional_loop0.body,
          core.slice.iter.IteratorSliceIter.next, bind_ok, AuthzProof.textClone,
          hindex, h1] at h
      | ok noun =>
        simp only [descriptor.geometry.Resource.read_optional_loop0.body,
          core.slice.iter.IteratorSliceIter.next, bind_ok, AuthzProof.textClone,
          hindex, h1, AuthzProof.textIsEmpty] at h
        split at h
        · simp only [name.Text.Insts.CoreConvertFromShared0Str.from] at h
          injection h with inner
          injection inner with same
          injection same with recEq
          subst recEq
          simp
        · injection h with inner
          injection inner with same
          injection same with recEq
          subst recEq
          simp
    | cons text rest =>
      simp only [descriptor.geometry.Resource.read_optional_loop0.body,
        core.slice.iter.IteratorSliceIter.next, bind_ok] at h
      cases hp : descriptor.geometry.Pattern.parse text with
      | fail e => simp [hp] at h
      | exhausted => simp [hp] at h
      | ok parsed =>
        cases parsed with
        | Err e => simp [hp, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok pat =>
          simp only [hp, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
          cases hc : descriptor.geometry.check_pattern patterns pat with
          | fail e => simp [alloc.vec.Vec.deref, hc] at h
          | exhausted => simp [alloc.vec.Vec.deref, hc] at h
          | ok checked =>
            cases checked with
            | Err e => simp [alloc.vec.Vec.deref, hc,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
            | Ok _unit =>
              simp only [alloc.vec.Vec.deref, hc, bind_ok] at h
              cases hpats : alloc.vec.Vec.push patterns pat with
              | fail e => simp [hpats] at h
              | exhausted => simp [hpats] at h
              | ok next => simp [hpats] at h

private theorem iterate_ok_prop {State : Type}
    {body : State → Result (ControlFlow State
      (core.result.Result descriptor.Resource descriptor.RegistrationError))}
    (P : descriptor.Resource → Prop)
    (hdone : ∀ (s : State) (r : descriptor.Resource),
      body s = .ok (.done (.Ok r)) → P r) :
    ∀ (k : Nat) (s : State) (r : descriptor.Resource),
      iterate body k s = .ok (.Ok r) → P r := by
  intro k
  induction k with
  | zero =>
    intro s r h
    cases h
  | succ k ih =>
    intro s r h
    cases hb : body s with
    | fail e => simp [iterate, hb] at h
    | exhausted => simp [iterate, hb] at h
    | ok flow =>
      cases flow with
      | done answer =>
        cases answer with
        | Ok res =>
          simp only [iterate, hb, Result.ok.injEq] at h
          have same : res = r := core.result.Result.Ok.inj h
          subst same
          exact hdone s res hb
        | Err err => simp [iterate, hb] at h
      | cont next =>
        simp only [iterate, hb] at h
        exact ih next r h

private theorem loop_state_ok_prop
    (body : core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Pattern →
      Result (ControlFlow (core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Pattern)
        (core.result.Result descriptor.Resource descriptor.RegistrationError)))
    (P : descriptor.Resource → Prop)
    (hdone : ∀ (s : core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Pattern)
      (r : descriptor.Resource), body s = .ok (.done (.Ok r)) → P r)
    (steps : Nat) (start : core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Pattern)
    (r : descriptor.Resource)
    (h : iterate body steps start = .ok (.Ok r)) : P r :=
  iterate_ok_prop (body := body) P hdone steps start r h

private theorem read_optional_loop0_service
    (iter : core.slice.iter.Iter name.Text) (message resource_type : name.Text)
    (parts : alloc.vec.Vec name.Text) (plural name_field : name.Text)
    (patterns : alloc.vec.Vec domain.Pattern) (t : name.Text)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
      parts (⟨0, by decide⟩ : Std.Usize) = .ok t)
    (r : descriptor.Resource)
    (h : descriptor.geometry.Resource.read_optional_loop0 iter message resource_type
      parts plural name_field patterns = .ok (.Ok r)) :
    r.service = t ∧ r.plural = plural := by
  unfold descriptor.geometry.Resource.read_optional_loop0 at h
  unfold Aeneas.Bounded.loop at h
  refine loop_state_ok_prop _ (fun r => r.service = t ∧ r.plural = plural) ?_ _ _ _ h
  intro s res hs
  obtain ⟨it, pats⟩ := s
  exact read_optional_body_ok_service message resource_type parts plural name_field
    it pats t hindex res hs

private theorem read_optional_loop1_service
    (iter : core.slice.iter.Iter name.Text) (message resource_type : name.Text)
    (parts : alloc.vec.Vec name.Text) (plural name_field : name.Text)
    (patterns : alloc.vec.Vec domain.Pattern) (t : name.Text)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
      parts (⟨0, by decide⟩ : Std.Usize) = .ok t)
    (r : descriptor.Resource)
    (h : descriptor.geometry.Resource.read_optional_loop1 iter message resource_type
      parts plural name_field patterns = .ok (.Ok r)) :
    r.service = t ∧ r.plural = plural := by
  unfold descriptor.geometry.Resource.read_optional_loop1 at h
  unfold Aeneas.Bounded.loop at h
  refine loop_state_ok_prop _ (fun r => r.service = t ∧ r.plural = plural) ?_ _ _ _ h
  intro s res hs
  obtain ⟨it, pats⟩ := s
  exact read_optional_body_ok_service message resource_type parts plural name_field
    it pats t hindex res hs

private theorem read_optional_loop2_service
    (iter : core.slice.iter.Iter name.Text) (message resource_type : name.Text)
    (parts : alloc.vec.Vec name.Text) (plural name_field : name.Text)
    (patterns : alloc.vec.Vec domain.Pattern) (t : name.Text)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
      parts (⟨0, by decide⟩ : Std.Usize) = .ok t)
    (r : descriptor.Resource)
    (h : descriptor.geometry.Resource.read_optional_loop2 iter message resource_type
      parts plural name_field patterns = .ok (.Ok r)) :
    r.service = t ∧ r.plural = plural := by
  unfold descriptor.geometry.Resource.read_optional_loop2 at h
  unfold Aeneas.Bounded.loop at h
  refine loop_state_ok_prop _ (fun r => r.service = t ∧ r.plural = plural) ?_ _ _ _ h
  intro s res hs
  obtain ⟨it, pats⟩ := s
  exact read_optional_body_ok_service message resource_type parts plural name_field
    it pats t hindex res hs

private theorem read_optional_loop3_service
    (iter : core.slice.iter.Iter name.Text) (message resource_type : name.Text)
    (parts : alloc.vec.Vec name.Text) (plural name_field : name.Text)
    (patterns : alloc.vec.Vec domain.Pattern) (t : name.Text)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
      parts (⟨0, by decide⟩ : Std.Usize) = .ok t)
    (r : descriptor.Resource)
    (h : descriptor.geometry.Resource.read_optional_loop3 iter message resource_type
      parts plural name_field patterns = .ok (.Ok r)) :
    r.service = t ∧ r.plural = plural := by
  unfold descriptor.geometry.Resource.read_optional_loop3 at h
  unfold Aeneas.Bounded.loop at h
  refine loop_state_ok_prop _ (fun r => r.service = t ∧ r.plural = plural) ?_ _ _ _ h
  intro s res hs
  obtain ⟨it, pats⟩ := s
  exact read_optional_body_ok_service message resource_type parts plural name_field
    it pats t hindex res hs

private theorem read_optional_tail_ok
    (option : descriptor.record.Record)
    (runLoop : name.Text → alloc.vec.Vec name.Text →
      Result (core.result.Result descriptor.Resource descriptor.RegistrationError))
    (P : descriptor.Resource → Prop)
    (hloop : ∀ val2 val3 r,
      runLoop val2 val3 = .ok (.Ok r) → P r)
    (r : descriptor.Resource)
    (h : (do
      let r2 ← option.string (⟨3, by decide⟩ : Std.U32)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 => do
        let count ← option.count_bytes (⟨2, by decide⟩ : Std.U32)
        if count = (⟨0, by decide⟩ : Std.Usize) then
          Result.ok (core.result.Result.Err descriptor.RegistrationError.InvalidPattern)
        else
          if count > (⟨64, by decide⟩ : Std.Usize) then
            Result.ok (core.result.Result.Err descriptor.RegistrationError.TooManyPatterns)
          else do
            let r3 ← option.strings (⟨2, by decide⟩ : Std.U32)
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              runLoop val2 val3
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                descriptor.Resource (core.convert.FromSame descriptor.RegistrationError) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          descriptor.Resource (core.convert.FromSame descriptor.RegistrationError) residual) =
        .ok (.Ok r)) :
    P r := by
  cases hr2 : option.string (⟨3, by decide⟩ : Std.U32) with
  | fail e => simp [hr2] at h
  | exhausted => simp [hr2] at h
  | ok answer2 =>
    cases answer2 with
    | Err e =>
      simp [hr2, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val2 =>
      simp only [hr2, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      cases hcount : option.count_bytes (⟨2, by decide⟩ : Std.U32) with
      | fail e => simp [hcount] at h
      | exhausted => simp [hcount] at h
      | ok count =>
        simp only [hcount, bind_ok] at h
        by_cases zero : count = (⟨0, by decide⟩ : Std.Usize)
        · simp [zero] at h
        · simp only [zero, ite_false] at h
          by_cases many : count > (⟨64, by decide⟩ : Std.Usize)
          · simp [many] at h
          · simp only [many, ite_false] at h
            cases hr3 : option.strings (⟨2, by decide⟩ : Std.U32) with
            | fail e => simp [hr3] at h
            | exhausted => simp [hr3] at h
            | ok answer3 =>
              cases answer3 with
              | Err e =>
                simp [hr3,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok val3 =>
                simp only [hr3, bind_ok] at h
                exact hloop val2 val3 r h

theorem resource_service_bound {message : name.Text} {option : descriptor.record.Record}
    {require_plural : Bool} {resource : descriptor.Resource}
    (h : descriptor.geometry.Resource.read_optional message option require_plural =
      .ok (.Ok resource)) :
    resource.service.val.length ≤ 253 := by
  unfold descriptor.geometry.Resource.read_optional at h
  cases hstr : descriptor.record.Record.string option (⟨1, by decide⟩ : Std.U32) with
  | fail e => simp [hstr] at h
  | exhausted => simp [hstr] at h
  | ok answer =>
    cases answer with
    | Err e => simp [hstr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [hstr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      cases hparts : name.Text.parts val with
      | fail e => simp [hparts] at h
      | exhausted => simp [hparts] at h
      | ok parts =>
        simp only [hparts, bind_ok] at h
        by_cases hlen : (parts.len != (⟨2, by decide⟩ : Std.Usize)) = true
        · simp [hlen] at h
        · simp only [hlen, Bool.false_eq_true, ite_false] at h
          cases hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
              parts (⟨0, by decide⟩ : Std.Usize) with
          | fail e => simp [hidx0] at h
          | exhausted => simp [hidx0] at h
          | ok t =>
            simp only [hidx0, bind_ok] at h
            cases hsvc : descriptor.geometry.service_name t with
            | fail e => simp [hsvc] at h
            | exhausted => simp [hsvc] at h
            | ok b =>
              cases b with
              | false => simp [hsvc] at h
              | true =>
                simp only [hsvc, bind_ok] at h
                cases hidx1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
                    parts (⟨1, by decide⟩ : Std.Usize) with
                | fail e => simp [hidx1] at h
                | exhausted => simp [hidx1] at h
                | ok t1 =>
                  simp only [hidx1, bind_ok] at h
                  simp only [name.Text.as_bytes, alloc.vec.Vec.deref, bind_ok] at h
                  cases htn : descriptor.geometry.type_noun t1 with
                  | fail e => simp [htn] at h
                  | exhausted => simp [htn] at h
                  | ok b1 =>
                    cases b1 with
                    | false => simp [htn] at h
                    | true =>
                      simp only [htn, bind_ok] at h
                      cases hopt5 : option.string (⟨5, by decide⟩ : Std.U32) with
                      | fail e => simp [hopt5] at h
                      | exhausted => simp [hopt5] at h
                      | ok ans5 =>
                        cases ans5 with
                        | Err e => simp [hopt5,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at h
                        | Ok val1 =>
                          simp only [hopt5, bind_ok] at h
                          simp only [ite_true] at h
                          cases require_plural with
                          | false =>
                            simp only [Bool.false_eq_true, ite_false] at h
                            cases hb2 : name.Text.is_empty val1 with
                            | fail e => simp [hb2] at h
                            | exhausted => simp [hb2] at h
                            | ok b2 =>
                              cases b2 with
                              | true =>
                                simp only [hb2, bind_ok, ite_true] at h
                                have hs := read_optional_tail_ok
                                  (option := option)
                                  (runLoop := fun val2 val3 =>
                                    descriptor.geometry.Resource.read_optional_loop2
                                      ⟨val3.val⟩ message val parts val1 val2
                                      (alloc.vec.Vec.new domain.Pattern))
                                  (P := fun r => r.service = t) (by
                                    intro val2 val3 r hr
                                    exact (read_optional_loop2_service ⟨val3.val⟩ message val
                                      parts val1 val2 (alloc.vec.Vec.new domain.Pattern)
                                      t hidx0 r hr).1)
                                  resource h
                                rw [hs]
                                exact service_name_true_length hsvc
                              | false =>
                                simp only [hb2, bind_ok, Bool.false_eq_true, ite_false] at h
                                cases hlc : descriptor.geometry.lower_camel val1 with
                                | fail e => simp [hlc] at h
                                | exhausted => simp [hlc] at h
                                | ok b3 =>
                                  cases b3 with
                                  | false => simp [hlc] at h
                                  | true =>
                                    simp only [hlc, bind_ok, ite_true] at h
                                    cases hlift : Aeneas.Bounded.lift
                                        (Array.to_slice
                                          (Array.make (⟨7, by decide⟩ : Std.Usize) [
                                            (⟨115, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8),
                                            (⟨114, by decide⟩ : Std.U8),
                                            (⟨118, by decide⟩ : Std.U8),
                                            (⟨105, by decide⟩ : Std.U8),
                                            (⟨99, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8)])) with
                                    | fail e => simp [hlift] at h
                                    | exhausted => simp [hlift] at h
                                    | ok s1 =>
                                      simp only [hlift, bind_ok] at h
                                      cases his : name.Text.is val1 s1 with
                                      | fail e => simp [his] at h
                                      | exhausted => simp [his] at h
                                      | ok b4 =>
                                        cases b4 with
                                        | true => simp [his] at h
                                        | false =>
                                          simp only [his, bind_ok,
                                            Bool.false_eq_true, ite_false] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop3
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.service = t) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop3_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).1)
                                            resource h
                                          rw [hs]
                                          exact service_name_true_length hsvc
                          | true =>
                            simp only [ite_true] at h
                            cases hlc : descriptor.geometry.lower_camel val1 with
                            | fail e => simp [hlc] at h
                            | exhausted => simp [hlc] at h
                            | ok b2 =>
                              cases b2 with
                              | false => simp [hlc] at h
                              | true =>
                                simp only [hlc, bind_ok, ite_true] at h
                                cases hlift : Aeneas.Bounded.lift (Array.to_slice
                                          (Array.make (⟨7, by decide⟩ : Std.Usize) [
                                            (⟨115, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8),
                                            (⟨114, by decide⟩ : Std.U8),
                                            (⟨118, by decide⟩ : Std.U8),
                                            (⟨105, by decide⟩ : Std.U8),
                                            (⟨99, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8)])) with
                                | fail e => simp [hlift] at h
                                | exhausted => simp [hlift] at h
                                | ok s1 =>
                                  simp only [hlift, bind_ok] at h
                                  cases his : name.Text.is val1 s1 with
                                  | fail e => simp [his] at h
                                  | exhausted => simp [his] at h
                                  | ok b3 =>
                                    cases b3 with
                                    | true => simp [his] at h
                                    | false =>
                                      simp only [his, bind_ok,
                                        Bool.false_eq_true, ite_false] at h
                                      cases hb4 : name.Text.is_empty val1 with
                                      | fail e => simp [hb4] at h
                                      | exhausted => simp [hb4] at h
                                      | ok b4 =>
                                        cases b4 with
                                        | true =>
                                          simp only [hb4, bind_ok, ite_true] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop0
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.service = t) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop0_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).1)
                                            resource h
                                          rw [hs]
                                          exact service_name_true_length hsvc
                                        | false =>
                                          simp only [hb4, bind_ok,
                                            Bool.false_eq_true, ite_false] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop1
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.service = t) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop1_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).1)
                                            resource h
                                          rw [hs]
                                          exact service_name_true_length hsvc


theorem resource_plural_bound {message : name.Text} {option : descriptor.record.Record}
    {require_plural : Bool} {resource : descriptor.Resource} {L : Nat}
    (hb : RecordBounded L option)
    (h : descriptor.geometry.Resource.read_optional message option require_plural =
      .ok (.Ok resource)) :
    resource.plural.val.length ≤ L := by
  unfold descriptor.geometry.Resource.read_optional at h
  cases hstr : descriptor.record.Record.string option (⟨1, by decide⟩ : Std.U32) with
  | fail e => simp [hstr] at h
  | exhausted => simp [hstr] at h
  | ok answer =>
    cases answer with
    | Err e => simp [hstr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [hstr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      cases hparts : name.Text.parts val with
      | fail e => simp [hparts] at h
      | exhausted => simp [hparts] at h
      | ok parts =>
        simp only [hparts, bind_ok] at h
        by_cases hlen : (parts.len != (⟨2, by decide⟩ : Std.Usize)) = true
        · simp [hlen] at h
        · simp only [hlen, Bool.false_eq_true, ite_false] at h
          cases hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
              parts (⟨0, by decide⟩ : Std.Usize) with
          | fail e => simp [hidx0] at h
          | exhausted => simp [hidx0] at h
          | ok t =>
            simp only [hidx0, bind_ok] at h
            cases hsvc : descriptor.geometry.service_name t with
            | fail e => simp [hsvc] at h
            | exhausted => simp [hsvc] at h
            | ok b =>
              cases b with
              | false => simp [hsvc] at h
              | true =>
                simp only [hsvc, bind_ok] at h
                cases hidx1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
                    parts (⟨1, by decide⟩ : Std.Usize) with
                | fail e => simp [hidx1] at h
                | exhausted => simp [hidx1] at h
                | ok t1 =>
                  simp only [hidx1, bind_ok] at h
                  simp only [name.Text.as_bytes, alloc.vec.Vec.deref, bind_ok] at h
                  cases htn : descriptor.geometry.type_noun t1 with
                  | fail e => simp [htn] at h
                  | exhausted => simp [htn] at h
                  | ok b1 =>
                    cases b1 with
                    | false => simp [htn] at h
                    | true =>
                      simp only [htn, bind_ok] at h
                      cases hopt5 : option.string (⟨5, by decide⟩ : Std.U32) with
                      | fail e => simp [hopt5] at h
                      | exhausted => simp [hopt5] at h
                      | ok ans5 =>
                        cases ans5 with
                        | Err e => simp [hopt5,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at h
                        | Ok val1 =>
                          simp only [hopt5, bind_ok] at h
                          have hval1Bound : val1.val.length ≤ L :=
                            record_string_bound hopt5 hb
                          simp only [ite_true] at h
                          cases require_plural with
                          | false =>
                            simp only [Bool.false_eq_true, ite_false] at h
                            cases hb2 : name.Text.is_empty val1 with
                            | fail e => simp [hb2] at h
                            | exhausted => simp [hb2] at h
                            | ok b2 =>
                              cases b2 with
                              | true =>
                                simp only [hb2, bind_ok, ite_true] at h
                                have hs := read_optional_tail_ok
                                  (option := option)
                                  (runLoop := fun val2 val3 =>
                                    descriptor.geometry.Resource.read_optional_loop2
                                      ⟨val3.val⟩ message val parts val1 val2
                                      (alloc.vec.Vec.new domain.Pattern))
                                  (P := fun r => r.plural = val1) (by
                                    intro val2 val3 r hr
                                    exact (read_optional_loop2_service ⟨val3.val⟩ message val
                                      parts val1 val2 (alloc.vec.Vec.new domain.Pattern)
                                      t hidx0 r hr).2)
                                  resource h
                                rw [hs]
                                exact hval1Bound
                              | false =>
                                simp only [hb2, bind_ok, Bool.false_eq_true, ite_false] at h
                                cases hlc : descriptor.geometry.lower_camel val1 with
                                | fail e => simp [hlc] at h
                                | exhausted => simp [hlc] at h
                                | ok b3 =>
                                  cases b3 with
                                  | false => simp [hlc] at h
                                  | true =>
                                    simp only [hlc, bind_ok, ite_true] at h
                                    cases hlift : Aeneas.Bounded.lift
                                        (Array.to_slice
                                          (Array.make (⟨7, by decide⟩ : Std.Usize) [
                                            (⟨115, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8),
                                            (⟨114, by decide⟩ : Std.U8),
                                            (⟨118, by decide⟩ : Std.U8),
                                            (⟨105, by decide⟩ : Std.U8),
                                            (⟨99, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8)])) with
                                    | fail e => simp [hlift] at h
                                    | exhausted => simp [hlift] at h
                                    | ok s1 =>
                                      simp only [hlift, bind_ok] at h
                                      cases his : name.Text.is val1 s1 with
                                      | fail e => simp [his] at h
                                      | exhausted => simp [his] at h
                                      | ok b4 =>
                                        cases b4 with
                                        | true => simp [his] at h
                                        | false =>
                                          simp only [his, bind_ok,
                                            Bool.false_eq_true, ite_false] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop3
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.plural = val1) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop3_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).2)
                                            resource h
                                          rw [hs]
                                          exact hval1Bound
                          | true =>
                            simp only [ite_true] at h
                            cases hlc : descriptor.geometry.lower_camel val1 with
                            | fail e => simp [hlc] at h
                            | exhausted => simp [hlc] at h
                            | ok b2 =>
                              cases b2 with
                              | false => simp [hlc] at h
                              | true =>
                                simp only [hlc, bind_ok, ite_true] at h
                                cases hlift : Aeneas.Bounded.lift (Array.to_slice
                                          (Array.make (⟨7, by decide⟩ : Std.Usize) [
                                            (⟨115, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8),
                                            (⟨114, by decide⟩ : Std.U8),
                                            (⟨118, by decide⟩ : Std.U8),
                                            (⟨105, by decide⟩ : Std.U8),
                                            (⟨99, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8)])) with
                                | fail e => simp [hlift] at h
                                | exhausted => simp [hlift] at h
                                | ok s1 =>
                                  simp only [hlift, bind_ok] at h
                                  cases his : name.Text.is val1 s1 with
                                  | fail e => simp [his] at h
                                  | exhausted => simp [his] at h
                                  | ok b3 =>
                                    cases b3 with
                                    | true => simp [his] at h
                                    | false =>
                                      simp only [his, bind_ok,
                                        Bool.false_eq_true, ite_false] at h
                                      cases hb4 : name.Text.is_empty val1 with
                                      | fail e => simp [hb4] at h
                                      | exhausted => simp [hb4] at h
                                      | ok b4 =>
                                        cases b4 with
                                        | true =>
                                          simp only [hb4, bind_ok, ite_true] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop0
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.plural = val1) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop0_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).2)
                                            resource h
                                          rw [hs]
                                          exact hval1Bound
                                        | false =>
                                          simp only [hb4, bind_ok,
                                            Bool.false_eq_true, ite_false] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop1
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.plural = val1) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop1_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).2)
                                            resource h
                                          rw [hs]
                                          exact hval1Bound

theorem resource_read_service_bound {message : name.Text} {option : descriptor.record.Record}
    {resource : descriptor.Resource}
    (h : descriptor.geometry.Resource.read message option = .ok (.Ok resource)) :
    resource.service.val.length ≤ 253 := by
  exact resource_service_bound h

theorem resource_read_plural_bound {message : name.Text} {option : descriptor.record.Record}
    {resource : descriptor.Resource} {L : Nat} (hb : RecordBounded L option)
    (h : descriptor.geometry.Resource.read message option = .ok (.Ok resource)) :
    resource.plural.val.length ≤ L := by
  exact resource_plural_bound hb h

/-- Any successful descriptor-record parse respects the descriptor frame cap,
    because `Record.parse` delegates to `wire.decode _ .Descriptor`. -/
theorem resource_read_key_inputs_bound {message : name.Text}
    {option : descriptor.record.Record} {resource : descriptor.Resource} {L : Nat}
    (hb : RecordBounded L option)
    (h : descriptor.geometry.Resource.read message option = .ok (.Ok resource)) :
    resource.service.val.length ≤ 253 ∧ resource.plural.val.length ≤ L :=
  ⟨resource_read_service_bound h, resource_read_plural_bound hb h⟩

theorem qualified_length_le_flowBound {a b out : name.Text} {L : Nat}
    (ha : a.val.length ≤ L) (hb : b.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (h : name.Text.qualified a b = .ok out) :
    out.val.length ≤ flowBound := by
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  have room : a.val.length + 1 + b.val.length < UScalarTy.Usize.size := by
    rw [hsize]
    have hfb : flowBound = 1073741824 := rfl
    omega
  have hlen := qualified_length_le room h
  have hfb : flowBound = 1073741824 := rfl
  omega

theorem permission_for_key_bound_flowBound {authz : descriptor.field_guards.FieldAuthz}
    {resource : descriptor.Resource} {permission : descriptor.Permission} {L : Nat}
    (hplural : resource.plural.val.length ≤ L)
    (hoperation : authz.operation.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (h : descriptor.field_guards.permission_for authz resource = .ok (.Ok permission)) :
    permission.key.val.length ≤ flowBound := by
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  have hfb : flowBound = 1073741824 := rfl
  have room : resource.plural.val.length + 1 + authz.operation.val.length <
      UScalarTy.Usize.size := by
    rw [hsize]; omega
  have hlen := permission_for_key_bound room h
  omega

theorem record_parse_input_cap {input : Slice Std.U8}
    {record : descriptor.record.Record}
    (h : descriptor.record.Record.parse input = .ok (.Ok record)) :
    input.val.length ≤ 16777216 := by
  have meaning :=
    (AuthzProof.ClientGatewayLaws.RecordParse.exact input (.Ok record)).mp h
  cases meaning with
  | parsed reads =>
    have bounds := AuthzProof.Frame.Meaning.success_bounds reads
    exact bounds.2

theorem wire_decode_descriptor_cap (input : Slice Std.U8)
    (out : alloc.vec.Vec wire.Field)
    (h : wire.decode input .Descriptor = .ok (.Ok out)) :
    input.val.length ≤ 16777216 ∧
      out.val.length ≤ input.val.length ∧
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes out.val ≤ input.val.length ∧
      ∀ f ∈ out.val, ∀ data : Slice Std.U8,
        f.value = .Bytes data → data.val.length ≤ input.val.length := by
  have meaning := (AuthzProof.Frame.exact_result input .Descriptor (.Ok out)).mp h
  cases meaning with
  | decoded fits reads =>
    exact ⟨fits, (AuthzProof.Frame.Meaning.success_bounds (.decoded fits reads)).1,
      AuthzProof.CatalogSize.frame_meaning_allBytes_bound (.decoded fits reads),
      AuthzProof.CatalogSize.frame_meaning_bytes_bound (.decoded fits reads)⟩

/-- Successful `Schema.decode` implies the outer framing parse succeeded,
    honoured the 16 MiB descriptor cap, and yielded a bounded outer record
    (including total payload-byte budget for subsequent `merged` options). -/
theorem schema_decode_outer_record_bound {bytes : Slice Std.U8}
    {schema : descriptor.schema.Schema}
    (h : descriptor.schema.Schema.decode bytes = .ok (.Ok schema)) :
    ∃ record : descriptor.record.Record,
      descriptor.record.Record.parse bytes = .ok (.Ok record) ∧
      RecordBounded bytes.val.length record ∧
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val ≤
        bytes.val.length ∧
      bytes.val.length ≤ 16777216 := by
  cases hparse : descriptor.record.Record.parse bytes with
  | fail e => simp [descriptor.schema.Schema.decode, hparse] at h
  | exhausted => simp [descriptor.schema.Schema.decode, hparse] at h
  | ok answer =>
    cases answer with
    | Err error =>
      simp [descriptor.schema.Schema.decode, hparse,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok record =>
      have hb := recordBounded_of_parse_payloads hparse
      exact ⟨record, rfl, hb.1, hb.2, record_parse_input_cap hparse⟩

end AuthzProof.CatalogSize
