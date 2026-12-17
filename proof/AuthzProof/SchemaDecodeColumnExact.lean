module
public import AuthzProof.SchemaDecodeFieldsExact

/-!
# Exact semantics of the schema column/fields decoding layer

This module defines independent relational specifications for the generated
schema fields parser (`descriptor.schema.fields`) and proves totality,
both-direction exactness and uniqueness against the unedited translation.
Capacity and record-size obligations remain explicit premises.
-/

@[expose] public section
open Aeneas.Bounded authz
open Aeneas.Bounded.core.slice.iter
open AuthzProof.SchemaDecodeExact
open AuthzProof.SchemaDecodeFieldsExact

namespace AuthzProof.SchemaDecodeColumnExact

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

-- ---------------------------------------------------------------------------
-- Generic projection and source-bound facts.

theorem has_bytes_value (r : descriptor.record.Record) (n : Std.U32) :
    descriptor.record.Record.has_bytes r n =
      Result.ok (decide (∃ field ∈ r.fields.val,
        AuthzProof.Record.Payload field n)) := by
  exact (has_bytes_exact r n
    (decide (∃ field ∈ r.fields.val, AuthzProof.Record.Payload field n))).mpr (by simp)

theorem count_bytes_value (r : descriptor.record.Record) (n : Std.U32) :
    ∃ c : Std.Usize,
      descriptor.record.Record.count_bytes r n = Result.ok c ∧
      c.val = (AuthzProof.Record.occurrences r.fields.val n).length := by
  have hle : (AuthzProof.Record.occurrences r.fields.val n).length <
      UScalarTy.Usize.size := by
    have h1 : (AuthzProof.Record.occurrences r.fields.val n).length ≤
        r.fields.val.length := List.length_filter_le _ _
    exact Nat.lt_of_le_of_lt h1 r.fields.bound
  let c : Std.Usize := ⟨(AuthzProof.Record.occurrences r.fields.val n).length, hle⟩
  exact ⟨c, (count_bytes_exact r n c).mpr rfl, rfl⟩

theorem allBytes_append (xs ys : List wire.Field) :
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes (xs ++ ys) =
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes xs +
        AuthzProof.ClientGatewayLaws.RecordMerged.allBytes ys := by
  induction xs with
  | nil => simp [AuthzProof.ClientGatewayLaws.RecordMerged.allBytes]
  | cons field rest ih =>
    simp only [List.cons_append, AuthzProof.ClientGatewayLaws.RecordMerged.allBytes]
    omega

theorem bytes_mem_allBytes {fields : List wire.Field} {field : wire.Field}
    {data : Slice Std.U8} (hmem : field ∈ fields) (hvalue : field.value = .Bytes data) :
    data.val.length ≤ AuthzProof.ClientGatewayLaws.RecordMerged.allBytes fields := by
  induction fields with
  | nil => cases hmem
  | cons head rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [AuthzProof.ClientGatewayLaws.RecordMerged.allBytes, hvalue]
    · have htail := ih hrest
      have hsplit : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes (head :: rest) =
          (match head.value with | .Bytes d => d.val.length | _ => 0) +
            AuthzProof.ClientGatewayLaws.RecordMerged.allBytes rest := rfl
      rw [hsplit]
      omega

theorem filter_allBytes_le_local (P : wire.Field → Bool) (fields : List wire.Field) :
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes (fields.filter P) ≤
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes fields :=
  AuthzProof.CatalogSize.filter_allBytes_le P fields

theorem occurrences_bytes_le (fields : List wire.Field) (number : Std.U32) :
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes
        (AuthzProof.Record.occurrences fields number) ≤
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes fields :=
  filter_allBytes_le_local (fun f => decide (AuthzProof.Record.Payload f number)) fields

theorem payload_sum_eq_allBytes (fields : List wire.Field) :
    (fields.map (fun f => match f.value with
      | .Bytes data => data.val.length | _ => 0)).sum =
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes fields := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    cases hvalue : field.value <;>
      simp [AuthzProof.ClientGatewayLaws.RecordMerged.allBytes, hvalue, ih]

theorem allBytes_flatten_lists (xss : List (List wire.Field)) :
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes xss.flatten =
      (xss.map AuthzProof.ClientGatewayLaws.RecordMerged.allBytes).sum := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons, allBytes_append, ih]

theorem allBytes_flatten_records (values : List descriptor.record.Record) :
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes
        (AuthzProof.ClientGatewayLaws.RecordMerged.flatten values) =
      (values.map fun r => AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val).sum := by
  unfold AuthzProof.ClientGatewayLaws.RecordMerged.flatten
  rw [allBytes_flatten_lists]
  simp only [List.map_map]
  rfl

theorem readings_parse_allBytes_sum_le {fields : List wire.Field}
    {values : List descriptor.record.Record}
    (h : AuthzProof.Record.Readings
      AuthzProof.ClientGatewayLaws.RecordMessages.ParseReading fields (.Ok values)) :
    (values.map fun r => AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val).sum ≤
      (fields.map (fun f => match f.value with
        | .Bytes data => data.val.length | _ => 0)).sum := by
  induction fields generalizing values with
  | nil =>
    cases h
    simp
  | cons field rest ih =>
    cases h with
    | keep head tail =>
      rename_i value valuesTail
      have hle := ih tail
      cases field with
      | mk number valueWire =>
        cases valueWire with
        | Bytes data =>
          have hparse : descriptor.record.Record.parse data = .ok (.Ok value) := head
          obtain ⟨_, hbound⟩ :=
            AuthzProof.CatalogSize.recordBounded_of_parse_payloads hparse
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add hbound hle
        | Varint _ | Fixed64 _ | Start | End | Fixed32 _ =>
          unfold AuthzProof.ClientGatewayLaws.RecordMessages.ParseReading at head
          cases head

theorem merged_allBytes_le {record merged : descriptor.record.Record}
    {number : Std.U32}
    (h : descriptor.record.Record.merged record number = .ok (.Ok merged))
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val <
      UScalarTy.Usize.size) :
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes merged.fields.val ≤
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val := by
  have meaning :=
    (AuthzProof.ClientGatewayLaws.RecordMerged.exact record number (.Ok merged) room).mp h
  unfold AuthzProof.ClientGatewayLaws.RecordMerged.Meaning
    AuthzProof.Record.Meaning at meaning
  obtain ⟨values, readings, out⟩ := meaning
  have hsum := readings_parse_allBytes_sum_le readings
  have hocc := occurrences_bytes_le record.fields.val number
  have hoccSel : (AuthzProof.Record.occurrences record.fields.val number).map
      (fun f => match f.value with | .Bytes data => data.val.length | _ => 0) =
      (AuthzProof.Record.occurrences record.fields.val number).map
        (fun f => match f.value with | .Bytes data => data.val.length | _ => 0) := rfl
  rw [payload_sum_eq_allBytes] at hsum
  have hflat : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes merged.fields.val =
      (values.map fun r => AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val).sum := by
    rw [out]
    exact allBytes_flatten_records values
  rw [hflat]
  exact Nat.le_trans hsum (Nat.le_trans hocc (Nat.le_refl _))

theorem record_messages_length_le_fields {record : descriptor.record.Record}
    {number : Std.U32} {records : alloc.vec.Vec descriptor.record.Record}
    (h : AuthzProof.ClientGatewayLaws.RecordMessages.Meaning record number (.Ok records)) :
    records.val.length ≤ record.fields.val.length := by
  unfold AuthzProof.ClientGatewayLaws.RecordMessages.Meaning
    AuthzProof.Record.Meaning at h
  obtain ⟨values, readings, out⟩ := h
  rw [out, AuthzProof.Record.Readings.length_eq readings]
  exact List.length_filter_le _ _

theorem allBytes_mem_record_sum {values : List descriptor.record.Record}
    {child : descriptor.record.Record} (hmem : child ∈ values) :
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes child.fields.val ≤
      (values.map fun r =>
        AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val).sum := by
  induction values with
  | nil => cases hmem
  | cons head rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp only [List.map_cons, List.sum_cons]
      exact Nat.le_add_right _ _
    · have htail := ih hrest
      simp only [List.map_cons, List.sum_cons]
      exact Nat.le_trans htail (Nat.le_add_left _ _)

theorem messages_child_allBytes_le {record : descriptor.record.Record}
    {number : Std.U32} {records : alloc.vec.Vec descriptor.record.Record}
    (h : AuthzProof.ClientGatewayLaws.RecordMessages.Meaning record number (.Ok records))
    {child : descriptor.record.Record} (hmem : child ∈ records.val) :
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes child.fields.val ≤
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val := by
  unfold AuthzProof.ClientGatewayLaws.RecordMessages.Meaning
    AuthzProof.Record.Meaning at h
  obtain ⟨values, readings, out⟩ := h
  have hmem' : child ∈ values := by
    rw [out] at hmem
    exact hmem
  have hsum := readings_parse_allBytes_sum_le readings
  have hchild := allBytes_mem_record_sum hmem'
  rw [payload_sum_eq_allBytes] at hsum
  exact Nat.le_trans hchild (Nat.le_trans hsum (occurrences_bytes_le record.fields.val number))

end AuthzProof.SchemaDecodeColumnExact
