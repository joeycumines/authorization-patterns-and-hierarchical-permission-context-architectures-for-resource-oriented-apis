module
public import AuthzProof.ContextJsonTrip

/-! §4.4. A response travels as protobuf bytes or as ProtoJSON text. Whatever
    holds of a delivered response holds under either. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextWire
open Triple

inductive Encoding where
  | binary
  | json

/-- The crate's encoder for a response. -/
def Encoding.write : Encoding → context.Response → Result (Vec Std.U8)
  | .binary => context.codec.Response.encode_protobuf
  | .json => context.codec.Response.encode_protojson

/-- The crate's decoder for a response. -/
def Encoding.read : Encoding → Slice Std.U8 → Result (Answer context.Response)
  | .binary => context.codec.Response.decode_protobuf
  | .json => context.codec.Response.decode_protojson

theorem read_total (e : Encoding) (input : Slice Std.U8) : ∃ answer, e.read input = .ok answer := by
  cases e with
  | binary => obtain ⟨r, run, _⟩ := response_total input; exact ⟨r, run⟩
  | json => obtain ⟨r, run, _⟩ := ContextJson.response_json_total input; exact ⟨r, run⟩

/-- What is written in an encoding is read back in it. -/
theorem written_read (e : Encoding) {r : context.Response} (ok : ResponseSendable r) {out : Vec Std.U8} (sent : e.write r = .ok out)
    (total : out.val.length ≤ 4194304) : e.read out = .ok (.Ok {r with discarded := ⟨0, by decide⟩}) := by
  cases e with
  | binary => exact response_trip ok sent total
  | json => exact ContextJson.response_json_trip ok sent total

open ContextProto in
theorem emitted_each {α : Type} (n : Nat) (tree : α → Tree) {xs : List α} {bs : Bytes} (h : Emits (each (within n tree) xs) bs) :
    xs.length ≤ bs.length := by
  induction xs generalizing bs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨a, b, rfl, first, rest⟩ := emits_append.mp h
    have := ih rest
    cases first with
    | message tag => cases tag <;> simp only [List.length_append, List.length_cons] <;> omega

open ContextJson in
theorem array_length (items : List Bytes) : items.length ≤ (array items).length := by
  cases items with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    have := behind_length xs
    simp only [array, commas, List.length_cons, List.length_append]; omega

/-- **An answer is at least as long as its table of key sets**, in either encoding. So one that fits a message has far too
    few sets for their numbers to run out. -/
theorem written_sets (e : Encoding) {r : context.Response} {out : Vec Std.U8} (sent : e.write r = .ok out) :
    r.key_sets.val.length ≤ out.val.length := by
  cases e with
  | binary =>
    have h := (ContextProto.response_encode_exact r out).mp sent
    unfold ContextProto.responseTree at h
    iterate 6
      obtain ⟨_, _, eq, _, rest⟩ := ContextProto.emits_append.mp h
      rw [eq, List.length_append]
      refine Nat.le_trans ?_ (Nat.le_add_left _ _)
      clear h eq
      have h := rest
      clear rest
    obtain ⟨_, _, rfl, sets, _⟩ := ContextProto.emits_append.mp h
    rw [List.length_append]
    exact Nat.le_trans (emitted_each _ _ sets) (Nat.le_add_right _ _)
  | json =>
    obtain ⟨t, _, text⟩ := (ContextJson.response_json_encode r out).mp sent
    have := array_length (r.key_sets.val.map ContextJson.keySetText)
    rw [List.length_map] at this
    rw [text]
    simp only [ContextJson.responseText, ContextJson.object, ContextJson.member, ContextJson.commas, ContextJson.behind, List.map_cons, List.map_nil,
      List.flatMap_cons, List.length_cons, List.length_append]
    omega

end AuthzProof.ContextWire
