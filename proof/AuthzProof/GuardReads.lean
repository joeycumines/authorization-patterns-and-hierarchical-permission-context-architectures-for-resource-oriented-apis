module
public import AuthzProof.AvailableReads

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

/-! ## Field-guard metadata (§4.5)

`field_guards` reads the `google.api.field_behavior` values and the optional
`authz.v1.field` option of every column, then rejects a guard on a field no
write can reach or on a recursive message. Each law below is about the
unedited translation. -/

theorem append_scan (values : Slice Std.U64) (out : Vec Std.U64) (i : Std.Usize) (fuel : Nat)
    (le : i.val ≤ values.val.length)
    (room : out.val.length + (values.val.length - i.val) < UScalarTy.Usize.size)
    (budget : values.val.length - i.val < fuel) :
    Gives Eq
      (iterate (fun x : Vec Std.U64 × Std.Usize =>
        descriptor.field_guards.append_values_loop.body values x.1 x.2) fuel (out, i))
      (fun w => w.val = out.val ++ values.val.drop i.val) := by
  induction fuel generalizing i out with
  | zero => omega
  | succ n ih =>
    rw [iterate]
    by_cases lt : i.val < values.val.length
    · have idx : values.index_usize i = .ok values.val[i.val] := Slice.index_usize_of_lt values i lt
      have room' : out.val.length + 1 < UScalarTy.Usize.size := by omega
      let next : Vec Std.U64 := ⟨out.val ++ [values.val[i.val]], by simpa using room'⟩
      have push : alloc.vec.Vec.push out values.val[i.val] = .ok next :=
        alloc.vec.Vec.push_of_lt out _ room'
      let j : Std.Usize := ⟨i.val + 1, by have := values.bound; omega⟩
      have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := advance_known i j rfl
      have body : descriptor.field_guards.append_values_loop.body values out i = .ok (.cont (next, j)) := by
        unfold descriptor.field_guards.append_values_loop.body
        dsimp only
        rw [ite_eq_left (show i < Slice.len values from lt), idx, bind_ok, push, add]
        simp only [bind_ok]
      have nv : next.val = out.val ++ [values.val[i.val]] := rfl
      have jv : j.val = i.val + 1 := rfl
      have rel : (fun (w : Vec Std.U64) => w.val = next.val ++ values.val.drop j.val) =
          (fun (w : Vec Std.U64) => w.val = out.val ++ values.val.drop i.val) := by
        rw [List.drop_eq_getElem_cons lt]
        simp only [nv, jv, List.append_assoc, List.singleton_append]
      rw [body]
      show Gives Eq (iterate (fun x : Vec Std.U64 × Std.Usize =>
        descriptor.field_guards.append_values_loop.body values x.1 x.2) n (next, j)) _
      exact rel ▸ ih next j (by dsimp [j]; omega) (by
        dsimp [next, j]
        simp only [List.length_append, List.length_singleton]
        omega) (by dsimp [j]; omega)
    · have drop : values.val.drop i.val = [] := by rw [List.drop_eq_nil_iff]; omega
      have body : descriptor.field_guards.append_values_loop.body values out i = .ok (.done out) := by
        unfold descriptor.field_guards.append_values_loop.body
        dsimp only
        rw [ite_eq_right (show ¬ (i < Slice.len values) from lt)]
      rw [body]
      refine ⟨out, out, rfl, rfl, fun b' => ⟨?_, fun h => ?_⟩⟩
      · intro h
        rw [drop, List.append_nil] at h
        exact Slice.val_inj h
      · rw [h, drop, List.append_nil]

theorem append_gives (out : Vec Std.U64) (values : Slice Std.U64)
    (room : out.val.length + values.val.length < UScalarTy.Usize.size) :
    Gives Eq (descriptor.field_guards.append_values out values)
      (fun w => w.val = out.val ++ values.val) := by
  unfold descriptor.field_guards.append_values
  have run := append_scan values out ⟨0, by decide⟩ UScalarTy.Usize.size (by simp)
    (by simpa using room) (by simpa using values.bound)
  show Gives Eq (iterate (fun x : Vec Std.U64 × Std.Usize =>
    descriptor.field_guards.append_values_loop.body values x.1 x.2)
    (UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val) (out, ⟨0, by decide⟩)) _
  simpa using run

/-! ## Packed behavior values

`unpack_behaviors` reads the packed varints of one `google.api.field_behavior`
option and stops at the first malformed one. `Parses` is that reading,
independent of the code: the values read and the bytes not yet read. -/

theorem Meaning.unique {bs} {a b : AuthzProof.Varint.Decoded}
    (ha : AuthzProof.Varint.Meaning bs a) (hb : AuthzProof.Varint.Meaning bs b) : a = b := by
  cases a with
  | Ok p =>
    cases b with
    | Ok q =>
      obtain ⟨w, v⟩ := p
      obtain ⟨w', v'⟩ := q
      simp only [AuthzProof.Varint.Meaning] at ha hb
      have same := AuthzProof.Varint.Spelling.unique ha hb
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at same
      rw [UScalar.val_inj same.1, UScalar.val_inj same.2]
    | Err e => simp only [AuthzProof.Varint.Meaning] at ha hb; cases AuthzProof.Varint.Spelling.unique ha hb
  | Err e =>
    cases b with
    | Ok q => simp only [AuthzProof.Varint.Meaning] at ha hb; cases AuthzProof.Varint.Spelling.unique ha hb
    | Err e' =>
      simp only [AuthzProof.Varint.Meaning] at ha hb
      exact congrArg core.result.Result.Err
        (core.result.Result.Err.inj (AuthzProof.Varint.Spelling.unique ha hb))

inductive Parses : List Std.U8 → List Std.U64 → List Std.U8 → Prop
  | stop {bs err} : AuthzProof.Varint.Meaning bs (.Err err) → Parses bs [] bs
  | ok {bs width value ws rest} : AuthzProof.Varint.Meaning bs (.Ok (width, value)) →
      Parses (bs.drop width.val) ws rest → Parses bs (value :: ws) rest

theorem Parses.unique {bs ws rest ws' rest'} (a : Parses bs ws rest) (b : Parses bs ws' rest') :
    ws = ws' ∧ rest = rest' := by
  induction a generalizing ws' rest' with
  | stop w =>
    cases b with
    | stop w' => exact ⟨rfl, rfl⟩
    | ok w' tail => exact nomatch Meaning.unique w w'
  | ok w tail ih =>
    cases b with
    | stop w' => exact nomatch Meaning.unique w w'
    | ok w' tail' =>
      have same := Meaning.unique w w'
      cases same
      obtain ⟨one, two⟩ := ih tail'
      exact ⟨by simp [one], two⟩

theorem Parses.length {bs ws rest} (h : Parses bs ws rest) : ws.length ≤ bs.length := by
  induction h with
  | stop => simp
  | ok w tail ih =>
    rename_i bs width value ws rest
    simp only [List.length_cons]
    have use := AuthzProof.Varint.Spelling.consumption w (by decide)
    have drop := List.length_drop (i := width.val) (l := bs)
    omega

theorem Parses.append {bs ws rest ws' rest'} (a : Parses bs ws rest) (b : Parses rest ws' rest') :
    Parses bs (ws ++ ws') rest' := by
  induction a generalizing ws' rest' with
  | stop w => exact b
  | ok w tail ih => exact .ok w (ih b)

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.append_gives
