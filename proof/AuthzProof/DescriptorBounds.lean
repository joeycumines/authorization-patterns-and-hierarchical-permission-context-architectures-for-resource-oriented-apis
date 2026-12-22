module
public import AuthzProof.DescriptorFrames
public import AuthzProof.Text

/-! §4.2. Derive the available room for descriptor reads from the
16 MiB wire cap and consumption, including nested options. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogSize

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
      AuthzProof.DescriptorFrames.RecordMerged.allBytes fields ≤ xs.length
    | .Err _ => True := by
  induction read with
  | complete => simp [AuthzProof.DescriptorFrames.RecordMerged.allBytes]
  | unterminated => trivial
  | malformed _ _ => trivial
  | rejected _ _ => trivial
  | @more xs width field stack after answer part marks rest ih =>
    cases answer with
    | Ok fields =>
      have hhead := field_meaning_payload_le_width part
      have htail : AuthzProof.DescriptorFrames.RecordMerged.allBytes fields ≤
          xs.length - width.val := by
        simpa [List.length_drop] using ih
      have hwidth : width.val ≤ xs.length := (AuthzProof.Field.Meaning.consumption part).2
      change AuthzProof.DescriptorFrames.RecordMerged.allBytes (field :: fields) ≤ xs.length
      calc
        AuthzProof.DescriptorFrames.RecordMerged.allBytes (field :: fields) =
            (match field.value with
             | .Bytes data => data.val.length
             | _ => 0) +
            AuthzProof.DescriptorFrames.RecordMerged.allBytes fields := rfl
        _ ≤ width.val + (xs.length - width.val) := Nat.add_le_add hhead htail
        _ = xs.length := Nat.add_sub_of_le hwidth
    | Err reason => trivial

theorem frame_meaning_allBytes_bound {frame : wire.Frame} {xs : AuthzProof.Varint.Bytes}
    {out : alloc.vec.Vec wire.Field}
    (h : AuthzProof.Frame.Meaning frame xs (.Ok out)) :
    AuthzProof.DescriptorFrames.RecordMerged.allBytes out.val ≤ xs.length := by
  cases h with
  | decoded fits reads => exact suffix_allBytes_bound reads

theorem wire_decode_allBytes_bound (input : Slice Std.U8) (frame : wire.Frame)
    (out : alloc.vec.Vec wire.Field)
    (h : wire.decode input frame = .ok (.Ok out)) :
    AuthzProof.DescriptorFrames.RecordMerged.allBytes out.val ≤ input.val.length := by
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
    (AuthzProof.DescriptorFrames.RecordParse.exact input (.Ok record)).mp h
  cases meaning with
  | parsed reads =>
    exact ⟨(AuthzProof.Frame.Meaning.success_bounds reads).1,
      AuthzProof.CatalogSize.frame_meaning_bytes_bound reads⟩


theorem recordBounded_of_parse_payloads {input : Slice Std.U8} {record : descriptor.record.Record}
    (h : descriptor.record.Record.parse input = .ok (.Ok record)) :
    RecordBounded input.val.length record ∧
    AuthzProof.DescriptorFrames.RecordMerged.allBytes record.fields.val ≤ input.val.length := by
  have meaning :=
    (AuthzProof.DescriptorFrames.RecordParse.exact input (.Ok record)).mp h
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

theorem readings_text_bound {fields : List wire.Field} {values : List Str}
    {L : Nat}
    (h : AuthzProof.Record.Readings AuthzProof.Record.TextReading fields (.Ok values))
    (hfields : ∀ f ∈ fields, BytesBound L f) :
    ∀ v ∈ values, v.bytes.val.length ≤ L := by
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
        exact hfields field List.mem_cons_self v.bytes head.1
      | inr mem =>
        exact ih tail (fun g hg => hfields g (List.mem_cons_of_mem field hg)) v mem

theorem getLast_getD_length_le {values : List Str} {empty : Str}
    {L : Nat} (hempty : empty.bytes.val.length = 0)
    (hall : ∀ v ∈ values, v.bytes.val.length ≤ L) :
    (values.getLast?.getD empty).bytes.val.length ≤ L := by
  induction values with
  | nil => simp [hempty]
  | cons first rest ih =>
    cases rest with
    | nil =>
      simpa using hall first List.mem_cons_self
    | cons second tail =>
      have htail : ∀ v ∈ second :: tail, v.bytes.val.length ≤ L := by
        intro v hv
        exact hall v (List.mem_cons_of_mem first hv)
      simpa [List.getLast?] using ih htail

theorem filter_allBytes_le (P : wire.Field → Bool) (fields : List wire.Field) :
    AuthzProof.DescriptorFrames.RecordMerged.allBytes (fields.filter P) ≤
      AuthzProof.DescriptorFrames.RecordMerged.allBytes fields := by
  induction fields with
  | nil => simp [AuthzProof.DescriptorFrames.RecordMerged.allBytes]
  | cons field rest ih =>
    cases hp : P field <;>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, ite_true,
        AuthzProof.DescriptorFrames.RecordMerged.allBytes] <;> omega

theorem readings_merged_bounds {fields : List wire.Field}
    {values : List descriptor.record.Record}
    (h : AuthzProof.Record.Readings
      AuthzProof.DescriptorFrames.RecordMessages.ParseReading fields (.Ok values)) :
    (∀ record ∈ values,
        RecordBounded (AuthzProof.DescriptorFrames.RecordMerged.allBytes fields) record) ∧
    (values.map (fun record => record.fields.val.length)).sum ≤
      AuthzProof.DescriptorFrames.RecordMerged.allBytes fields := by
  induction fields generalizing values with
  | nil =>
    cases h with
    | nil => simp [AuthzProof.DescriptorFrames.RecordMerged.allBytes]
  | cons field rest ih =>
    cases values with
    | nil => cases h
    | cons headValue tailValues =>
      cases h with
      | keep head tail =>
        obtain ⟨number, value⟩ := field
        cases value with
        | Bytes data =>
          simp only [AuthzProof.DescriptorFrames.RecordMessages.ParseReading] at head
          have hdata := recordBounded_of_parse_payloads head
          have hrest := ih tail
          let full := AuthzProof.DescriptorFrames.RecordMerged.allBytes
            (⟨number, .Bytes data⟩ :: rest)
          have hsplit : full = data.val.length +
              AuthzProof.DescriptorFrames.RecordMerged.allBytes rest := rfl
          have hdataLe : data.val.length ≤ full := by rw [hsplit]; omega
          have hrestLe : AuthzProof.DescriptorFrames.RecordMerged.allBytes rest ≤ full := by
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
              data.val.length + AuthzProof.DescriptorFrames.RecordMerged.allBytes rest
            exact Nat.add_le_add hdata.1.1 hrest.2
        | Varint _ | Fixed64 _ | Start | End | Fixed32 _ =>
          simp only [AuthzProof.DescriptorFrames.RecordMessages.ParseReading] at head
          cases head

theorem record_merged_bound {record merged : descriptor.record.Record}
    {number : Std.U32} {L : Nat}
    (h : descriptor.record.Record.merged record number = .ok (.Ok merged))
    (hall : AuthzProof.DescriptorFrames.RecordMerged.allBytes record.fields.val ≤ L)
    (room : AuthzProof.DescriptorFrames.RecordMerged.allBytes record.fields.val <
      UScalarTy.Usize.size) :
    RecordBounded L merged := by
  have meaning :=
    (AuthzProof.DescriptorFrames.RecordMerged.exact record number (.Ok merged) room).mp h
  unfold AuthzProof.DescriptorFrames.RecordMerged.Meaning at meaning
  unfold AuthzProof.Record.Meaning at meaning
  obtain ⟨values, readings, out⟩ := meaning
  have hbounds := readings_merged_bounds readings
  have hselected : AuthzProof.DescriptorFrames.RecordMerged.allBytes
      (AuthzProof.Record.occurrences record.fields.val number) ≤
      AuthzProof.DescriptorFrames.RecordMerged.allBytes record.fields.val := by
    unfold AuthzProof.Record.occurrences
    exact filter_allBytes_le _ _
  have hLe : AuthzProof.DescriptorFrames.RecordMerged.allBytes
      (AuthzProof.Record.occurrences record.fields.val number) ≤ L :=
    Nat.le_trans hselected hall
  have hsum : (values.map (fun r => r.fields.val.length)).sum ≤ L :=
    Nat.le_trans hbounds.2 hLe
  have hflatLen : (AuthzProof.DescriptorFrames.RecordMerged.flatten values).length =
      (values.map (fun r => r.fields.val.length)).sum := by
    unfold AuthzProof.DescriptorFrames.RecordMerged.flatten
    simp [List.map_map, Function.comp_def]
  refine ⟨?_, ?_⟩
  · rw [out, hflatLen]
    exact hsum
  · intro f hf
    rw [out] at hf
    unfold AuthzProof.DescriptorFrames.RecordMerged.flatten at hf
    obtain ⟨childFields, hchild, hf⟩ := List.mem_flatten.mp hf
    obtain ⟨record', hrecord, rfl⟩ := List.mem_map.mp hchild
    have hrb := hbounds.1 record' hrecord
    intro bytes hbytes
    exact Nat.le_trans (hrb.2 f hf bytes hbytes) hLe

theorem record_string_bound {record : descriptor.record.Record} {number : Std.U32}
    {value : Str} {L : Nat}
    (h : descriptor.record.Record.string record number = .ok (.Ok value))
    (hb : RecordBounded L record) : value.bytes.val.length ≤ L := by
  have meaning := (AuthzProof.Record.string_exact record number (.Ok value)).mp h
  unfold AuthzProof.Record.StringMeaning AuthzProof.Record.Meaning at meaning
  obtain ⟨values, readings, out⟩ := meaning
  have hall := readings_text_bound readings (occurrences_bytes_bound (L := L) hb)
  rw [out]
  exact getLast_getD_length_le (L := L) (by rfl) hall

theorem record_strings_bound {record : descriptor.record.Record} {number : Std.U32}
    {values : alloc.vec.Vec Str} {L : Nat}
    (h : descriptor.record.Record.strings record number = .ok (.Ok values))
    (hb : RecordBounded L record) :
    values.val.length ≤ L ∧ ∀ v ∈ values.val, v.bytes.val.length ≤ L := by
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
      AuthzProof.DescriptorFrames.RecordMessages.ParseReading fields (.Ok values))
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
          simp only [AuthzProof.DescriptorFrames.RecordMessages.ParseReading] at head
          have dataLen : data.val.length ≤ L :=
            hfields ⟨number, .Bytes data⟩ List.mem_cons_self data rfl
          have rb := recordBounded_of_parse head
          refine ⟨Nat.le_trans rb.1 dataLen, ?_⟩
          intro f hf
          exact fun bytes hbytes =>
            Nat.le_trans (rb.2 f hf bytes hbytes) dataLen
        | Varint _ | Fixed64 _ | Start | End | Fixed32 _ =>
          simp only [AuthzProof.DescriptorFrames.RecordMessages.ParseReading] at head
          cases head
      | inr mem =>
        exact ih tail (fun g hg => hfields g (List.mem_cons_of_mem field hg)) record mem


theorem readings_parse_payloads_bound {fields : List wire.Field}
    {values : List descriptor.record.Record} {L : Nat}
    (h : AuthzProof.Record.Readings
      AuthzProof.DescriptorFrames.RecordMessages.ParseReading fields (.Ok values))
    (hfields : ∀ f ∈ fields, BytesBound L f) :
    ∀ record ∈ values, RecordBounded L record ∧
      AuthzProof.DescriptorFrames.RecordMerged.allBytes record.fields.val ≤ L := by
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
          simp only [AuthzProof.DescriptorFrames.RecordMessages.ParseReading] at head
          have dataLen : data.val.length ≤ L :=
            hfields ⟨number, .Bytes data⟩ List.mem_cons_self data rfl
          have hdata := recordBounded_of_parse_payloads head
          refine ⟨⟨Nat.le_trans hdata.1.1 dataLen, ?_⟩,
            Nat.le_trans hdata.2 dataLen⟩
          intro f hf bytes hbytes
          exact Nat.le_trans (hdata.1.2 f hf bytes hbytes) dataLen
        | Varint _ | Fixed64 _ | Start | End | Fixed32 _ =>
          simp only [AuthzProof.DescriptorFrames.RecordMessages.ParseReading] at head
          cases head
      | inr mem =>
        exact ih tail (fun g hg => hfields g (List.mem_cons_of_mem field hg)) record mem

theorem record_messages_parsed_bound {record : descriptor.record.Record}
    {number : Std.U32} {records : alloc.vec.Vec descriptor.record.Record} {L : Nat}
    (h : descriptor.record.Record.messages record number = .ok (.Ok records))
    (hb : RecordBounded L record) :
    records.val.length ≤ L ∧
      ∀ child ∈ records.val, RecordBounded L child ∧
        AuthzProof.DescriptorFrames.RecordMerged.allBytes child.fields.val ≤ L := by
  have meaning :=
    (AuthzProof.DescriptorFrames.RecordMessages.exact record number (.Ok records)).mp h
  unfold AuthzProof.DescriptorFrames.RecordMessages.Meaning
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
    (AuthzProof.DescriptorFrames.RecordMessages.exact record number (.Ok records)).mp h
  unfold AuthzProof.DescriptorFrames.RecordMessages.Meaning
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
    (AuthzProof.DescriptorFrames.RecordOption.exact record number (.Ok (some parsed))).mp h
  unfold AuthzProof.DescriptorFrames.RecordOption.Meaning at meaning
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

theorem qualified_length_le {a b out : Str}
    (room : a.bytes.val.length + 1 + b.bytes.val.length < UScalarTy.Usize.size)
    (h : descriptor.qualified a b = .ok out) :
    out.bytes.val.length ≤ a.bytes.val.length + 1 + b.bytes.val.length := by
  obtain ⟨witness, hw, spec⟩ := AuthzProof.Text.qualified a b room
  have same : witness = out := Result.ok.inj (hw.symm.trans h)
  subst same
  rcases spec with ⟨empty, rfl⟩ | ⟨_, eq⟩
  · simp [empty]
  · rw [eq]; simp only [List.length_append, List.length_cons]; omega

theorem record_parse_input_cap {input : Slice Std.U8}
    {record : descriptor.record.Record}
    (h : descriptor.record.Record.parse input = .ok (.Ok record)) :
    input.val.length ≤ 16777216 := by
  have meaning :=
    (AuthzProof.DescriptorFrames.RecordParse.exact input (.Ok record)).mp h
  cases meaning with
  | parsed reads =>
    have bounds := AuthzProof.Frame.Meaning.success_bounds reads
    exact bounds.2

theorem wire_decode_descriptor_cap (input : Slice Std.U8)
    (out : alloc.vec.Vec wire.Field)
    (h : wire.decode input .Descriptor = .ok (.Ok out)) :
    input.val.length ≤ 16777216 ∧
      out.val.length ≤ input.val.length ∧
      AuthzProof.DescriptorFrames.RecordMerged.allBytes out.val ≤ input.val.length ∧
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
theorem schema_decode_outer_record_bound {tags} {bytes : Slice Std.U8}
    {schema : descriptor.schema.Schema}
    (h : descriptor.schema.Schema.decode bytes tags = .ok (.Ok schema)) :
    ∃ record : descriptor.record.Record,
      descriptor.record.Record.parse bytes = .ok (.Ok record) ∧
      RecordBounded bytes.val.length record ∧
      AuthzProof.DescriptorFrames.RecordMerged.allBytes record.fields.val ≤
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
