module
public import AuthzProof.AvailableReads
public import AuthzProof.CatalogInterpret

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

theorem Parses.ok_iff {bs width value ws rest}
    (word : AuthzProof.Varint.Meaning bs (.Ok (width, value))) :
    Parses bs ws rest ↔ ∃ ws', ws = value :: ws' ∧ Parses (bs.drop width.val) ws' rest := by
  constructor
  · intro h
    cases h with
    | stop w => exact nomatch Meaning.unique w word
    | ok w tail =>
      cases Meaning.unique w word
      exact ⟨_, rfl, tail⟩
  · rintro ⟨ws', rfl, tail⟩
    exact .ok word tail

theorem Parses.not_err {bs ws err} (h : Parses bs ws []) (bad : AuthzProof.Varint.Meaning bs (.Err err))
    (ne : bs ≠ []) : False := by
  cases h with
  | stop w => exact ne rfl
  | ok w tail => exact nomatch Meaning.unique w bad

theorem Parses.nil {bs ws rest} (h : Parses bs ws rest) (empty : bs = []) : ws = [] ∧ rest = [] := by
  subst empty
  cases h with
  | stop _ => exact ⟨rfl, rfl⟩
  | ok w _ => exact nomatch w

/-- What the reader can still return from a state: the rest reads cleanly to
the end, or it starts with a malformed varint after a clean prefix. -/
def Finishes (bytes : Slice Std.U8) (out : Vec Std.U64) (offset : Std.Usize) :
    Ans (Vec Std.U64) → Prop :=
  fun o =>
    (∃ ws w, Parses (bytes.val.drop offset.val) ws [] ∧ o = .Ok w ∧ w.val = out.val ++ ws) ∨
    (∃ ws rest err, Parses (bytes.val.drop offset.val) ws rest ∧ rest ≠ [] ∧
      AuthzProof.Varint.Meaning rest (.Err err) ∧ o = .Err .MalformedDescriptor)

theorem Finishes.step {bytes : Slice Std.U8} {out : Vec Std.U64} {offset j : Std.Usize}
    {width : Std.Usize} {value : Std.U64} {next : Vec Std.U64}
    (word : AuthzProof.Varint.Meaning (bytes.val.drop offset.val) (.Ok (width, value)))
    (jv : j.val = offset.val + width.val) (nv : next.val = out.val ++ [value]) :
    Finishes bytes next j = Finishes bytes out offset := by
  have drop : bytes.val.drop j.val = (bytes.val.drop offset.val).drop width.val := by
    rw [jv, List.drop_drop]
  funext o
  apply propext
  constructor
  · rintro (⟨ws, w, parse, rfl, hw⟩ | ⟨ws, rest, err, parse, ne, mean, rfl⟩)
    · have parse' : Parses ((bytes.val.drop offset.val).drop width.val) ws [] := by
        rw [← drop]; exact parse
      refine .inl ⟨value :: ws, w, .ok word parse', rfl, ?_⟩
      rw [hw, nv]
      simp only [List.append_assoc, List.singleton_append]
    · have parse' : Parses ((bytes.val.drop offset.val).drop width.val) ws rest := by
        rw [← drop]; exact parse
      exact .inr ⟨value :: ws, rest, err, .ok word parse', ne, mean, rfl⟩
  · rintro (⟨ws, w, parse, rfl, hw⟩ | ⟨ws, rest, err, parse, ne, mean, rfl⟩)
    · obtain ⟨ws', rfl, tail⟩ := (Parses.ok_iff word).mp parse
      refine .inl ⟨ws', w, ?_, rfl, ?_⟩
      · rw [drop]; exact tail
      · rw [hw, nv]
        simp only [List.append_assoc, List.singleton_append]
    · obtain ⟨ws', rfl, tail⟩ := (Parses.ok_iff word).mp parse
      exact .inr ⟨ws', rest, err, by rw [drop]; exact tail, ne, mean, rfl⟩

theorem unpack_scan (bytes : Slice Std.U8) (fuel : Nat) (offset : Std.Usize) (out : Vec Std.U64)
    (le : offset.val ≤ bytes.val.length)
    (room : out.val.length + (bytes.val.length - offset.val) < UScalarTy.Usize.size)
    (budget : bytes.val.length - offset.val < fuel) :
    Gives Eq (iterate (fun x : Vec Std.U64 × Std.Usize =>
      descriptor.field_guards.unpack_behaviors_loop.body bytes x.1 x.2) fuel (out, offset))
      (Finishes bytes out offset) := by
  induction fuel generalizing offset out with
  | zero => omega
  | succ n ih =>
    rw [iterate]
    by_cases lt : offset.val < bytes.val.length
    · have le' : offset.val ≤ bytes.val.length := Nat.le_of_lt lt
      let rest : Slice Std.U8 := ⟨bytes.val.drop offset.val, by
        have := bytes.bound
        simp only [List.length_drop]
        omega⟩
      have rest_val : rest.val = bytes.val.drop offset.val := rfl
      obtain ⟨r, run, meaning⟩ := AuthzProof.Varint.total rest
      have split : ∃ left right : Slice Std.U8,
          core.slice.Slice.split_at bytes offset = .ok (left, right) :=
        ⟨_, _, by rw [core.slice.Slice.split_at, ite_eq_left le']⟩
      obtain ⟨left, right, splitrun⟩ := split
      have rightval : right.val = bytes.val.drop offset.val := by
        have pairE := splitrun
        rw [core.slice.Slice.split_at, ite_eq_left le'] at pairE
        have pair := Result.ok.inj pairE
        have same : suffix bytes.val offset.val = right.val := congrArg (fun p => p.2.val) pair
        rw [suffix_eq_drop] at same
        exact same.symm
      have right_eq : right = rest := Slice.val_inj (by rw [rightval, rest_val])
      unfold descriptor.field_guards.unpack_behaviors_loop.body
      rw [ite_eq_left (show offset < Slice.len bytes from lt), splitrun]
      simp only [bind_ok]
      rw [right_eq, run]
      simp only [bind_ok]
      cases r with
      | Ok pv =>
        obtain ⟨width, value⟩ := pv
        dsimp only
        have word : AuthzProof.Varint.Meaning (bytes.val.drop offset.val) (.Ok (width, value)) := by
          rwa [rest_val] at meaning
        have fit := AuthzProof.Varint.Spelling.consumption word (by decide)
        have room' : out.val.length + 1 < UScalarTy.Usize.size := by omega
        let next : Vec Std.U64 := ⟨out.val ++ [value], by simpa using room'⟩
        have push : alloc.vec.Vec.push out value = .ok next := alloc.vec.Vec.push_of_lt out _ room'
        have eqlen : (bytes.val.drop offset.val).length = bytes.val.length - offset.val :=
          List.length_drop
        have short : width.val ≤ bytes.val.length - offset.val := by rw [← eqlen]; exact fit.2.1
        have jbound : offset.val + width.val < UScalarTy.Usize.size := by
          have bound := bytes.bound
          omega
        let j : Std.Usize := ⟨offset.val + width.val, jbound⟩
        have add : offset + width = Result.ok j := UScalar.add_of_lt offset width jbound
        rw [push, add]
        simp only [bind_ok]
        show Gives Eq (iterate (fun x : Vec Std.U64 × Std.Usize =>
          descriptor.field_guards.unpack_behaviors_loop.body bytes x.1 x.2) n (next, j)) _
        rw [← Finishes.step (next := next) (j := j) (jv := rfl) (nv := rfl) word]
        exact ih j next (by dsimp [j]; omega) (by
          dsimp [next, j]
          simp only [List.length_append, List.length_singleton]
          omega) (by dsimp [j]; omega)
      | Err err =>
        have hne : bytes.val.drop offset.val ≠ [] := by
          intro h
          rw [List.drop_eq_nil_iff] at h
          omega
        have me : AuthzProof.Varint.Meaning (bytes.val.drop offset.val) (.Err err) := by
          rwa [rest_val] at meaning
        show Gives Eq (.ok (.Err (.MalformedDescriptor) : Ans (Vec Std.U64))) (Finishes bytes out offset)
        refine ⟨_, _, rfl, rfl, fun b' => ⟨?_, fun h => ?_⟩⟩
        · rintro (⟨ws, w, parse, rfl, hw⟩ | ⟨ws, rest', err', parse, ne, mean, rfl⟩)
          · exact (Parses.not_err parse me hne).elim
          · rfl
        · rw [h]
          exact .inr ⟨[], bytes.val.drop offset.val, err, .stop me, hne, me, rfl⟩
    · have drop : bytes.val.drop offset.val = [] := by rw [List.drop_eq_nil_iff]; omega
      unfold descriptor.field_guards.unpack_behaviors_loop.body
      rw [ite_eq_right (show ¬ offset < Slice.len bytes from lt)]
      show Gives Eq (.ok (.Ok out : Ans (Vec Std.U64))) (Finishes bytes out offset)
      have target : Finishes bytes out offset = (fun o => o = .Ok out) := by
        funext o; apply propext; constructor
        · rintro (⟨ws, w, parse, rfl, hw⟩ | ⟨ws, rest', err', parse, ne, mean, rfl⟩)
          · rw [drop] at parse
            obtain ⟨empty, _⟩ := Parses.nil parse rfl
            rw [empty, List.append_nil] at hw
            rw [Slice.val_inj hw]
          · rw [drop] at parse
            obtain ⟨empty, restEmpty⟩ := Parses.nil parse rfl
            exact absurd restEmpty ne
        · intro h
          cases h
          exact .inl ⟨[], out, (by rw [drop]; exact .stop .truncated), rfl, by rw [List.append_nil]⟩
      rw [target]
      exact ret rfl

theorem unpack_gives (bytes : Slice Std.U8) :
    Gives Eq (descriptor.field_guards.unpack_behaviors bytes)
      (Finishes bytes (alloc.vec.Vec.new Std.U64) (⟨0, by decide⟩ : Std.Usize)) := by
  unfold descriptor.field_guards.unpack_behaviors
  have run := unpack_scan bytes UScalarTy.Usize.size ⟨0, by decide⟩ (alloc.vec.Vec.new Std.U64)
    (by simp) (by simpa using bytes.bound) (by simpa using bytes.bound)
  show Gives Eq (iterate (fun x : Vec Std.U64 × Std.Usize =>
    descriptor.field_guards.unpack_behaviors_loop.body bytes x.1 x.2)
    (UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val)
    (alloc.vec.Vec.new Std.U64, ⟨0, by decide⟩))
    (Finishes bytes (alloc.vec.Vec.new Std.U64) ⟨0, by decide⟩)
  simpa using run

/-! ## Behavior values of one column -/

def FieldWeight (f: wire.Field) : Nat :=
  match f.value with
  | .Bytes b => b.val.length
  | .Varint _ => 1
  | _ => 0

def FieldsWeight (fs : List wire.Field) : Nat := (fs.map FieldWeight).sum

theorem field_weight_le (f : wire.Field) : FieldWeight f ≤ SchemaTotalBound.fieldCost f := by
  obtain ⟨number, value⟩ := f
  cases value <;> simp [FieldWeight, SchemaTotalBound.fieldCost]

theorem weight_le_cost (fs : List wire.Field) : FieldsWeight fs ≤ SchemaTotalBound.allCost fs := by
  induction fs with
  | nil => simp [FieldsWeight, SchemaTotalBound.allCost]
  | cons f fs ih =>
    rw [show FieldsWeight (f :: fs) = FieldWeight f + FieldsWeight fs from rfl,
      SchemaTotalBound.allCost_cons]
    exact Nat.add_le_add (field_weight_le f) ih

theorem weight_cons (f : wire.Field) (fs : List wire.Field) :
    FieldsWeight (f :: fs) = FieldWeight f + FieldsWeight fs := rfl

def Appends (s : Vec Std.U64) (vals : Vec Std.U64) : Ans (Vec Std.U64) → Prop :=
  fun o => ∃ w, o = .Ok w ∧ w.val = s.val ++ vals.val

def BehaviorStep (s : Vec Std.U64) (f : wire.Field) : Ans (Vec Std.U64) → Prop :=
  if f.number = tag 1052 then
    match f.value with
    | .Varint value => Adds s value Ok
    | .Bytes bytes => Then (Finishes bytes (alloc.vec.Vec.new _) ⟨0, by decide⟩) fun vals => Appends s vals
    | _ => Ok s
  else Ok s

theorem goes_cons {step : σ → α → Ans σ → Prop} {s s' : σ} {x xs o}
    (all : ∀ o, step s x o ↔ o = .Ok s') :
    Goes step Ok s (x :: xs) o ↔ Goes step Ok s' xs o := by
  constructor
  · intro h
    cases h with
    | err bad => have := (all _).mp bad; cases this
    | on good rest =>
      have same := (all _).mp good
      cases same
      exact rest
  · intro h
    exact .on ((all _).mpr rfl) h


theorem behavior_fixed64 (s : Vec Std.U64) (f : wire.Field) (x : Std.U64)
    (hv : f.value = .Fixed64 x) : BehaviorStep s f = Ok s := by
  by_cases hnum : f.number = tag 1052 <;> simp [BehaviorStep, hnum, hv]
theorem behavior_start (s : Vec Std.U64) (f : wire.Field)
    (hv : f.value = .Start) : BehaviorStep s f = Ok s := by
  by_cases hnum : f.number = tag 1052 <;> simp [BehaviorStep, hnum, hv]
theorem behavior_end (s : Vec Std.U64) (f : wire.Field)
    (hv : f.value = .End) : BehaviorStep s f = Ok s := by
  by_cases hnum : f.number = tag 1052 <;> simp [BehaviorStep, hnum, hv]
theorem behavior_fixed32 (s : Vec Std.U64) (f : wire.Field) (x : Std.U32)
    (hv : f.value = .Fixed32 x) : BehaviorStep s f = Ok s := by
  by_cases hnum : f.number = tag 1052 <;> simp [BehaviorStep, hnum, hv]

theorem behavior_skip (s : Vec Std.U64) (f : wire.Field) (v : wire.Value)
    (hv : f.value = v) (kvarint : ∀ r, v ≠ .Varint r) (kbytes : ∀ b, v ≠ .Bytes b) :
    BehaviorStep s f = Ok s := by
  by_cases hnum : f.number = tag 1052
  · rw [BehaviorStep, ite_eq_left hnum, hv]
    cases v with
    | Varint r => exact absurd rfl (kvarint r)
    | Bytes b => exact absurd rfl (kbytes b)
    | _ => rfl
  · rw [BehaviorStep, ite_eq_right hnum]

/-- More fuel than a run needs changes nothing, so a loop proved at a small
fuel holds at the translated loop bound too. -/
theorem iterate_same_of_le {body : σ → Result (ControlFlow σ γ)} {k x r}
    (h : iterate body k x = r) (notEx : r ≠ .exhausted) {m : Nat} :
    iterate body (k + m) x = r := by
  obtain ⟨n, hn, run⟩ := Aeneas.Bounded.iterate_sound h notEx
  exact run.iterate_eq (by omega)

theorem iterate_step {body : σ → Result (ControlFlow σ γ)} {x x' : σ} {n : Nat}
    (h : body x = .ok (.cont x')) : iterate body (n + 1) x = iterate body n x' := by
  rw [iterate, h]

theorem iterate_done {body : σ → Result (ControlFlow σ γ)} {x : σ} {y : γ} {n : Nat}
    (h : body x = .ok (.done y)) : iterate body (n + 1) x = .ok y := by
  rw [iterate, h]


/-- One varint field of `behaviors` that carries the behavior option: the
loop pushes its value and moves to the next field. -/
theorem Finishes.unique {bytes : Slice Std.U8} {out : Vec Std.U64} {offset : Std.Usize}
    {a b : Ans (Vec Std.U64)} (h : Finishes bytes out offset a) (k : Finishes bytes out offset b) :
    a = b := by
  rcases h with ⟨ws, w, p, rfl, hw⟩ | ⟨ws, rest, err, p, ne, mean, rfl⟩
  · rcases k with ⟨ws', w', p', rfl, hw'⟩ | ⟨ws', rest', err', p', ne', mean', rfl⟩
    · obtain ⟨same, _⟩ := Parses.unique p p'
      exact congrArg core.result.Result.Ok (Slice.val_inj (by rw [hw, hw', same]))
    · obtain ⟨_, empty⟩ := Parses.unique p p'
      exact absurd empty.symm ne'
  · rcases k with ⟨ws', w', p', rfl, hw'⟩ | ⟨ws', rest', err', p', ne', mean', rfl⟩
    · obtain ⟨_, empty⟩ := Parses.unique p p'
      exact absurd empty ne
    · rfl

theorem goes_skip {s : Vec Std.U64} {f : wire.Field} {tail : List wire.Field}
    (hstep : BehaviorStep s f = Ok s) :
    Goes BehaviorStep Ok s (f :: tail) = Goes BehaviorStep Ok s tail := by
  funext o
  apply propext
  exact goes_cons fun o => by rw [hstep]; exact ⟨id, id⟩

/-- The body of `behaviors` for a field whose value kind is neither a varint
nor bytes: it only advances the index. -/
theorem body_skip_other {column : descriptor.schema.Column} {out : Vec Std.U64} {i j : Std.Usize}
    {f : wire.Field} {v : wire.Value}
    (here : column.options.fields.val[i.val]? = some f)
    (lt : i.val < column.options.fields.val.length)
    (jv : j.val = i.val + 1) (hv : f.value = v)
    (kvarint : ∀ r, v ≠ .Varint r) (kbytes : ∀ b, v ≠ .Bytes b) :
    descriptor.field_guards.behaviors_loop.body column out i = .ok (.cont (out, j)) := by
  have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      column.options.fields i = .ok f := index_known (x := f) here
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_eq_ok_iff.mpr (by rw [jv])
  unfold descriptor.field_guards.behaviors_loop.body
  dsimp only
  rw [ite_eq_left (show i < column.options.fields.len from lt), idx]
  simp only [bind_ok]
  rw [hv]
  by_cases hnum : f.number = tag 1052
  · simp only [hnum, ite_true]
    cases v with
    | Varint r => exact absurd rfl (kvarint r)
    | Bytes b => exact absurd rfl (kbytes b)
    | Fixed64 x => simp only [bind_ok, add]
    | Start => simp only [bind_ok, add]
    | End => simp only [bind_ok, add]
    | Fixed32 x => simp only [bind_ok, add]
  · simp only [hnum, ite_false, bind_ok, add]

theorem skip_turn {column : descriptor.schema.Column} {out : Vec Std.U64} {i j : Std.Usize}
    {f : wire.Field} {v : wire.Value}
    (here : column.options.fields.val[i.val]? = some f)
    (lt : i.val < column.options.fields.val.length)
    (jv : j.val = i.val + 1) (hv : f.value = v)
    (kvarint : ∀ r, v ≠ .Varint r) (kbytes : ∀ b, v ≠ .Bytes b) :
    ∃ next : Vec Std.U64,
      descriptor.field_guards.behaviors_loop.body column out i = .ok (.cont (next, j)) ∧
      Goes BehaviorStep Ok out (f :: column.options.fields.val.drop j.val) =
        Goes BehaviorStep Ok next (column.options.fields.val.drop j.val) ∧
      next.val.length ≤ out.val.length + FieldWeight f :=
  ⟨out, body_skip_other here lt jv hv kvarint kbytes,
    goes_skip (behavior_skip out f v hv kvarint kbytes), Nat.le_add_right _ _⟩

/-- A field that does not carry the behavior option: the body only advances. -/
theorem number_skip {column : descriptor.schema.Column} {out : Vec Std.U64} {i j : Std.Usize}
    {f : wire.Field}
    (here : column.options.fields.val[i.val]? = some f)
    (lt : i.val < column.options.fields.val.length)
    (jv : j.val = i.val + 1) (hnum : f.number ≠ tag 1052) :
    ∃ next : Vec Std.U64,
      descriptor.field_guards.behaviors_loop.body column out i = .ok (.cont (next, j)) ∧
      Goes BehaviorStep Ok out (f :: column.options.fields.val.drop j.val) =
        Goes BehaviorStep Ok next (column.options.fields.val.drop j.val) ∧
      next.val.length ≤ out.val.length + FieldWeight f := by
  have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      column.options.fields i = .ok f := index_known (x := f) here
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_eq_ok_iff.mpr (by rw [jv])
  have hstep : BehaviorStep out f = Ok out := by rw [BehaviorStep, ite_eq_right hnum]
  refine ⟨out, ?_, goes_skip hstep, Nat.le_add_right _ _⟩
  unfold descriptor.field_guards.behaviors_loop.body
  dsimp only
  rw [ite_eq_left (show i < column.options.fields.len from lt), idx]
  simp only [bind_ok, hnum, ite_false, add]

theorem varint_turn {column : descriptor.schema.Column} {out : Vec Std.U64} {i j : Std.Usize}
    {f : wire.Field} {value : Std.U64}
    (here : column.options.fields.val[i.val]? = some f)
    (lt : i.val < column.options.fields.val.length)
    (hv : f.value = .Varint value) (jv : j.val = i.val + 1)
    (hnum : f.number = tag 1052)
    (room : out.val.length + FieldsWeight (f :: column.options.fields.val.drop j.val) <
      UScalarTy.Usize.size) :
    ∃ next : Vec Std.U64,
      descriptor.field_guards.behaviors_loop.body column out i = .ok (.cont (next, j)) ∧
      Goes BehaviorStep Ok out (f :: column.options.fields.val.drop j.val) =
        Goes BehaviorStep Ok next (column.options.fields.val.drop j.val) ∧
      next.val.length ≤ out.val.length + FieldWeight f := by
  have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      column.options.fields i = .ok f := index_known (x := f) here
  have fits : out.val.length + 1 < UScalarTy.Usize.size := by
    have h1 : 1 ≤ FieldsWeight (f :: column.options.fields.val.drop j.val) := by
      rw [weight_cons]; simp [FieldWeight, hv]
    omega
  let next : Vec Std.U64 := ⟨out.val ++ [value], by simpa using fits⟩
  have push : alloc.vec.Vec.push out value = .ok next := alloc.vec.Vec.push_of_lt out _ fits
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
    UScalar.add_eq_ok_iff.mpr (by rw [jv])
  have nlen : next.val.length = out.val.length + 1 := by simp [next]
  refine ⟨next, ?_, ?_, ?_⟩
  · unfold descriptor.field_guards.behaviors_loop.body
    dsimp only
    rw [ite_eq_left (show i < column.options.fields.len from lt), idx]
    simp only [bind_ok, hnum, ite_true, hv, push, add]
  · funext o
    apply propext
    apply goes_cons
    intro o
    rw [show BehaviorStep out f = Adds out value Ok from by simp [BehaviorStep, hnum, hv]]
    exact ⟨fun h => by
      rcases h with ⟨w, hw, e⟩
      rw [e, show w = next from Slice.val_inj hw], fun h => ⟨next, rfl, h⟩⟩
  · rw [nlen]; simp [FieldWeight, hv]

theorem bytes_turn_ok {column : descriptor.schema.Column} {out : Vec Std.U64} {i j : Std.Usize}
    {f : wire.Field} {bytes : Slice Std.U8} {vals : Vec Std.U64}
    (here : column.options.fields.val[i.val]? = some f)
    (lt : i.val < column.options.fields.val.length)
    (hv : f.value = .Bytes bytes) (jv : j.val = i.val + 1)
    (hnum : f.number = tag 1052)
    (room : out.val.length + FieldsWeight (f :: column.options.fields.val.drop j.val) <
      UScalarTy.Usize.size)
    (unpack : descriptor.field_guards.unpack_behaviors bytes = .ok (.Ok vals))
    (fin : Finishes bytes (alloc.vec.Vec.new Std.U64) ⟨0, by decide⟩ (.Ok vals)) :
    ∃ next : Vec Std.U64,
      descriptor.field_guards.behaviors_loop.body column out i = .ok (.cont (next, j)) ∧
      Goes BehaviorStep Ok out (f :: column.options.fields.val.drop j.val) =
        Goes BehaviorStep Ok next (column.options.fields.val.drop j.val) ∧
      next.val.length ≤ out.val.length + FieldWeight f := by
  have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      column.options.fields i = .ok f := index_known (x := f) here
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_eq_ok_iff.mpr (by rw [jv])
  have parsed : Parses bytes.val vals.val [] := by
    rcases fin with ⟨ws, w, parse, same, hw⟩ | ⟨ws, rest, err, parse, ne, mean, bad⟩
    · cases same
      have wsv : ws = vals.val := by rw [hw]; rfl
      rw [wsv] at parse
      exact parse
    · exact absurd bad (by simp)
  have room' : out.val.length + vals.val.length < UScalarTy.Usize.size := by
    have len := Parses.length parsed
    have bound : vals.val.length ≤ FieldsWeight (f :: column.options.fields.val.drop j.val) := by
      rw [weight_cons]; simp only [FieldWeight, hv]; omega
    omega
  obtain ⟨cw, bw, ew, vw, qw⟩ := append_gives out vals.deref room'
  have cval : cw.val = out.val ++ vals.val := (qw cw).mpr vw
  have clen : cw.val.length ≤ out.val.length + FieldWeight f := by
    have plen := Parses.length parsed
    rw [cval]
    simp only [List.length_append, FieldWeight, hv]
    omega
  refine ⟨cw, ?_, ?_, clen⟩
  · unfold descriptor.field_guards.behaviors_loop.body
    dsimp only
    rw [ite_eq_left (show i < column.options.fields.len from lt), idx]
    simp only [bind_ok, hnum, ite_true, hv]
    rw [alloc.vec.Vec.deref_eq, unpack]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [ew]
    simp only [bind_ok, add]
  · funext o
    apply propext
    apply goes_cons
    intro o
    have step : BehaviorStep out f =
        Then (Finishes bytes (alloc.vec.Vec.new Std.U64) ⟨0, by decide⟩) (fun vals => Appends out vals) := by
      simp [BehaviorStep, hnum, hv]
    rw [step]
    constructor
    · rintro (⟨a, p, qq⟩ | ⟨err, p, h⟩)
      · have same : a = vals := core.result.Result.Ok.inj (Finishes.unique p fin)
        subst same
        obtain ⟨x, xo, xv⟩ := qq
        rw [xo]
        exact congrArg core.result.Result.Ok (Slice.val_inj (by rw [xv, cval]))
      · exact absurd (Finishes.unique p fin) (by simp)
    · intro h
      subst h
      exact Or.inl ⟨vals, fin, ⟨cw, rfl, cval⟩⟩

theorem bytes_turn_err {column : descriptor.schema.Column} {out : Vec Std.U64} {i j : Std.Usize}
    {f : wire.Field} {bytes : Slice Std.U8} {err : descriptor.RegistrationError}
    (here : column.options.fields.val[i.val]? = some f)
    (lt : i.val < column.options.fields.val.length)
    (hv : f.value = .Bytes bytes) (_jv : j.val = i.val + 1)
    (hnum : f.number = tag 1052)
    (unpack : descriptor.field_guards.unpack_behaviors bytes = .ok (.Err err))
    (fin : Finishes bytes (alloc.vec.Vec.new Std.U64) ⟨0, by decide⟩ (.Err err)) :
    descriptor.field_guards.behaviors_loop.body column out i = .ok (.done (.Err err)) ∧
      Goes BehaviorStep Ok out (f :: column.options.fields.val.drop j.val) =
        (fun o => o = .Err err) := by
  have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      column.options.fields i = .ok f := index_known (x := f) here
  constructor
  · unfold descriptor.field_guards.behaviors_loop.body
    dsimp only
    rw [ite_eq_left (show i < column.options.fields.len from lt), idx]
    simp only [bind_ok, hnum, ite_true, hv]
    rw [alloc.vec.Vec.deref_eq, unpack]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok, Pure.pure]
  · funext o
    apply propext
    constructor
    · intro h
      cases h with
      | err hstep =>
        have hstep' := hstep
        rw [BehaviorStep, ite_eq_left hnum, hv] at hstep'
        have keep : Then (Finishes bytes (alloc.vec.Vec.new Std.U64) ⟨0, by decide⟩)
            (fun vals => Appends out vals) (.Err _) := hstep' 
        rcases keep with ⟨a, p, qq⟩ | ⟨err0, p, he⟩
        · exact absurd (Finishes.unique p fin) (by simp)
        · have same : err0 = err := by
            have := Finishes.unique p fin
            cases this
            rfl
          cases same
          exact he
      | on hstep hrest =>
        have hstep' := hstep
        rw [BehaviorStep, ite_eq_left hnum, hv] at hstep'
        have keep : Then (Finishes bytes (alloc.vec.Vec.new Std.U64) ⟨0, by decide⟩)
            (fun vals => Appends out vals) (.Ok _) := hstep' 
        rcases keep with ⟨a, p, qq⟩ | ⟨err0, p, he⟩
        · exact absurd (Finishes.unique p fin) (by simp)
        · cases he
    · intro h
      subst h
      exact Goes.err (show BehaviorStep out f (.Err err) from by
        rw [BehaviorStep, ite_eq_left hnum, hv]
        exact Or.inr ⟨err, fin, rfl⟩)

theorem behaviors_scan (column : descriptor.schema.Column) (fuel : Nat) (i : Std.Usize) (out : Vec Std.U64)
    (le : i.val ≤ column.options.fields.val.length)
    (room : out.val.length + FieldsWeight (column.options.fields.val.drop i.val) < UScalarTy.Usize.size)
    (budget : column.options.fields.val.length - i.val < fuel) :
    Gives Eq (iterate (fun x : Vec Std.U64 × Std.Usize =>
      descriptor.field_guards.behaviors_loop.body column x.1 x.2) fuel (out, i))
      (Goes BehaviorStep Ok out (column.options.fields.val.drop i.val)) := by
  induction fuel generalizing i out with
  | zero => omega
  | succ n ih =>
    by_cases lt : i.val < column.options.fields.val.length
    · generalize hf : column.options.fields.val[i.val] = f
      have here : column.options.fields.val[i.val]? = some f := by rw [← hf]; exact List.getElem?_eq_getElem lt
      let j : Std.Usize := ⟨i.val + 1, by have := column.options.fields.bound; omega⟩
      have jv : j.val = i.val + 1 := rfl
      have drop : column.options.fields.val.drop i.val =
          f :: column.options.fields.val.drop j.val := by
        rw [← hf, List.drop_eq_getElem_cons lt]
      have weight : FieldsWeight (f :: column.options.fields.val.drop j.val) =
          FieldWeight f + FieldsWeight (column.options.fields.val.drop j.val) := rfl
      have roomAt : out.val.length + FieldsWeight (f :: column.options.fields.val.drop j.val) <
          UScalarTy.Usize.size := by rw [← drop]; exact room
      have finish (next : Vec Std.U64)
          (body : descriptor.field_guards.behaviors_loop.body column out i = .ok (.cont (next, j)))
          (rel : Goes BehaviorStep Ok out (f :: column.options.fields.val.drop j.val) =
            Goes BehaviorStep Ok next (column.options.fields.val.drop j.val))
          (grow : next.val.length ≤ out.val.length + FieldWeight f) : Gives Eq
            (iterate (fun x : Vec Std.U64 × Std.Usize =>
              descriptor.field_guards.behaviors_loop.body column x.1 x.2) (n + 1) (out, i))
            (Goes BehaviorStep Ok out (column.options.fields.val.drop i.val)) := by
        rw [iterate_step (x := (out, i)) (x' := (next, j)) body, drop, rel]
        exact ih j next (by rw [jv]; omega) (by
          have keep := roomAt
          rw [weight] at keep
          omega) (by rw [jv]; omega)
      cases hv : f.value with
      | Varint value =>
        by_cases hnum : f.number = tag 1052
        · exact finish _ (varint_turn here lt hv jv hnum roomAt).choose_spec.1
            (varint_turn here lt hv jv hnum roomAt).choose_spec.2.1
            (varint_turn here lt hv jv hnum roomAt).choose_spec.2.2
        · obtain ⟨next, body, rel, grow⟩ := number_skip here lt jv hnum
          exact finish next body rel grow
      | Bytes bytes =>
        by_cases hnum : f.number = tag 1052
        · obtain ⟨c, b, e, v, q⟩ := unpack_gives bytes
          cases c with
          | Ok vals =>
            obtain ⟨next, body, rel, grow⟩ := bytes_turn_ok here lt hv jv hnum roomAt e ((q (.Ok vals)).mpr v)
            exact finish next body rel grow
          | Err err =>
            obtain ⟨body, rel⟩ := bytes_turn_err here lt hv jv hnum e ((q (.Err err)).mpr v)
            rw [iterate_done body, drop, rel]
            exact ret rfl
        · obtain ⟨next, body, rel, grow⟩ := number_skip here lt jv hnum
          exact finish next body rel grow
      | Fixed64 x =>
        obtain ⟨next, body, rel, grow⟩ := skip_turn here lt jv hv (by simp) (by simp)
        exact finish next body rel grow
      | Start =>
        obtain ⟨next, body, rel, grow⟩ := skip_turn here lt jv hv (by simp) (by simp)
        exact finish next body rel grow
      | End =>
        obtain ⟨next, body, rel, grow⟩ := skip_turn here lt jv hv (by simp) (by simp)
        exact finish next body rel grow
      | Fixed32 x =>
        obtain ⟨next, body, rel, grow⟩ := skip_turn here lt jv hv (by simp) (by simp)
        exact finish next body rel grow
    · have drop : column.options.fields.val.drop i.val = [] := by rw [List.drop_eq_nil_iff]; omega
      have body : descriptor.field_guards.behaviors_loop.body column out i = .ok (.done (.Ok out)) := by
        unfold descriptor.field_guards.behaviors_loop.body
        dsimp only
        rw [ite_eq_right (show ¬ i < column.options.fields.len from lt)]
      rw [iterate_done body, drop]
      exact (ret rfl).same fun o =>
        ⟨fun h => by cases h with | nil h => exact h, fun h => Goes.nil h⟩

theorem behaviors_gives (column : descriptor.schema.Column) (fit : Fit column.options) :
    Gives Eq (descriptor.field_guards.behaviors column)
      (Goes BehaviorStep Ok (alloc.vec.Vec.new Std.U64) column.options.fields.val) := by
  unfold descriptor.field_guards.behaviors
  have room : (alloc.vec.Vec.new Std.U64).val.length +
      FieldsWeight (column.options.fields.val.drop (⟨0, by decide⟩ : Std.Usize).val) < UScalarTy.Usize.size := by
    have small := weight_le_cost column.options.fields.val
    have fitted : SchemaTotalBound.allCost column.options.fields.val ≤ 16777216 := fit
    have bound := column.options.fields.bound
    simp only [alloc.vec.Vec.new, List.length_nil, Nat.zero_add, List.drop_zero]
    have big : 16777216 < UScalarTy.Usize.size := by decide
    omega
  have run := behaviors_scan column UScalarTy.Usize.size (⟨0, by decide⟩ : Std.Usize)
    (alloc.vec.Vec.new Std.U64) (by simp) room (by simpa using column.options.fields.bound)
  show Gives Eq (iterate (fun x : Vec Std.U64 × Std.Usize =>
    descriptor.field_guards.behaviors_loop.body column x.1 x.2)
    (UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val)
    (alloc.vec.Vec.new Std.U64, ⟨0, by decide⟩)) _
  simpa using run


theorem search_scan (wanted : Std.U64) (values : Vec Std.U64) (fuel : Nat) (i : Std.Usize)
    (le : i.val ≤ values.val.length) (budget : values.val.length - i.val < fuel) :
    Gives Eq (iterate (fun k => descriptor.field_guards.has_behavior_loop.body wanted values k) fuel i)
      (fun b => b = decide (wanted ∈ values.val.drop i.val)) := by
  induction fuel generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases lt : i.val < values.val.length
    · have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) values i =
          .ok values.val[i.val] := index_known (List.getElem?_eq_getElem lt)
      have drop : values.val.drop i.val = values.val[i.val] :: values.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons lt
      let j : Std.Usize := ⟨i.val + 1, by have := values.bound; omega⟩
      have jv : j.val = i.val + 1 := rfl
      have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := advance_known i j rfl
      by_cases found : values.val[i.val] = wanted
      · have body : descriptor.field_guards.has_behavior_loop.body wanted values i = .ok (.done true) := by
          unfold descriptor.field_guards.has_behavior_loop.body
          dsimp only
          rw [ite_eq_left (show i < alloc.vec.Vec.len values from lt), idx, found]
          simp only [ite_true, bind_ok]
        have mem : wanted ∈ values.val.drop i.val := by rw [drop, found]; simp
        rw [iterate_done body]
        refine ⟨true, true, rfl, rfl, fun b' => ⟨?_, fun h => ?_⟩⟩
        · intro h
          rw [h]
          exact decide_eq_true_eq.mpr mem
        · rw [h]
          exact (decide_eq_true_eq.mpr mem).symm
      · have body : descriptor.field_guards.has_behavior_loop.body wanted values i = .ok (.cont j) := by
          unfold descriptor.field_guards.has_behavior_loop.body
          dsimp only
          rw [ite_eq_left (show i < alloc.vec.Vec.len values from lt), idx]
          simp only [bind_ok]
          rw [ite_eq_right found]
          simp only [bind_ok, add]
        rw [iterate_step (x := i) (x' := j) body]
        have same : (fun b => b = decide (wanted ∈ values.val.drop i.val)) =
            (fun b => b = decide (wanted ∈ values.val.drop j.val)) := by
          rw [drop, jv]
          have mem : (wanted ∈ values.val[i.val] :: values.val.drop (i.val + 1)) ↔
              wanted ∈ values.val.drop (i.val + 1) := by
            rw [List.mem_cons]
            exact ⟨fun h => h.elim (fun e => absurd e.symm found) id, Or.inr⟩
          simp only [mem]
        rw [same]
        exact ih j (by omega) (by omega)
    · have drop : values.val.drop i.val = [] := by rw [List.drop_eq_nil_iff]; omega
      have body : descriptor.field_guards.has_behavior_loop.body wanted values i = .ok (.done false) := by
        unfold descriptor.field_guards.has_behavior_loop.body
        dsimp only
        rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len values from lt)]
      rw [iterate_done body, drop]
      exact ret rfl

theorem search_gives (wanted : Std.U64) (values : Vec Std.U64) :
    Gives Eq (descriptor.field_guards.has_behavior_loop wanted values ⟨0, by decide⟩)
      (fun b => b = decide (wanted ∈ values.val)) := by
  unfold descriptor.field_guards.has_behavior_loop
  have run := search_scan wanted values UScalarTy.Usize.size ⟨0, by decide⟩ (by simp)
    (by simpa using values.bound)
  show Gives Eq (iterate (fun k => descriptor.field_guards.has_behavior_loop.body wanted values k)
    (UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val) ⟨0, by decide⟩) _
  simpa using run

theorem has_behavior_gives (column : descriptor.schema.Column) (fit : Fit column.options)
    (wanted : Std.U64) :
    Gives Eq (descriptor.field_guards.has_behavior column wanted)
      (fun o =>
        (∃ values, Goes BehaviorStep Ok (alloc.vec.Vec.new Std.U64) column.options.fields.val (.Ok values) ∧
          o = .Ok (decide (wanted ∈ values.val))) ∨
        (∃ e, Goes BehaviorStep Ok (alloc.vec.Vec.new Std.U64) column.options.fields.val (.Err e) ∧
          o = .Err e)) := by
  unfold descriptor.field_guards.has_behavior
  obtain ⟨c, b, e, v, q⟩ := behaviors_gives column fit
  rw [e]
  cases c with
  | Ok values =>
    cases v
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨sb, tb, srun, sv, sspec⟩ := search_gives wanted values
    rw [srun]
    have mem : sb = decide (wanted ∈ values.val) := sv.trans ((sspec tb).mpr rfl)
    refine ⟨_, _, rfl, rfl, fun b' => ⟨?_, ?_⟩⟩
    · rintro (⟨vals, go, he⟩ | ⟨err, go, bad⟩)
      · have same : vals.val = values.val := congrArg Slice.val (core.result.Result.Ok.inj ((q _).mp go))
        rw [he]
        have decide : decide (wanted ∈ vals.val) = sb := by rw [same, ← mem]
        rw [decide]
      · have := (q _).mp go
        cases this
    · intro h
      refine Or.inl ⟨values, (q _).mpr rfl, ?_⟩
      rw [h, mem]
  | Err err =>
    cases v
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, Pure.pure]
    refine ⟨_, _, rfl, rfl, fun b' => ⟨?_, ?_⟩⟩
    · rintro (⟨vals, go, he⟩ | ⟨err', go, he⟩)
      · have := (q _).mp go
        cases this
      · have same := core.result.Result.Err.inj ((q _).mp go)
        rw [he]
        exact congrArg core.result.Result.Err same
    · intro h
      exact Or.inr ⟨err, (q _).mpr rfl, h⟩

theorem output_only_gives (column : descriptor.schema.Column) (fit : Fit column.options) :
    Gives Eq (descriptor.field_guards.output_only column)
      (fun o =>
        (∃ values, Goes BehaviorStep Ok (alloc.vec.Vec.new Std.U64) column.options.fields.val (.Ok values) ∧
          o = .Ok (decide ((⟨3, by decide⟩ : Std.U64) ∈ values.val))) ∨
        (∃ e, Goes BehaviorStep Ok (alloc.vec.Vec.new Std.U64) column.options.fields.val (.Err e) ∧
          o = .Err e)) := by
  unfold descriptor.field_guards.output_only
  exact has_behavior_gives column fit _

theorem identifier_gives (column : descriptor.schema.Column) (fit : Fit column.options) :
    Gives Eq (descriptor.field_guards.identifier column)
      (fun o =>
        (∃ values, Goes BehaviorStep Ok (alloc.vec.Vec.new Std.U64) column.options.fields.val (.Ok values) ∧
          o = .Ok (decide ((⟨8, by decide⟩ : Std.U64) ∈ values.val))) ∨
        (∃ e, Goes BehaviorStep Ok (alloc.vec.Vec.new Std.U64) column.options.fields.val (.Err e) ∧
          o = .Err e)) := by
  unfold descriptor.field_guards.identifier
  exact has_behavior_gives column fit _

/-! ## The optional guard option -/

def AuthzOf (record : Record) : Ans (Option descriptor.field_guards.FieldAuthz) → Prop :=
  Then (Ok (AuthzProof.SchemaDecodeFieldsExact.numberVal record (tag 1))) fun i =>
  if i.val = 1 then
    Then (Record.StringMeaning record (tag 2)) fun op =>
      Pick (AuthzProof.Authoring.LowerCamel op)
        (Ok (some { «class» := descriptor.AccessClass.Update, operation := op
                    explicit_only := decide (num record (tag 3) ≠ 0) }))
        (Refuse .InvalidField)
  else if i.val = 2 then
    Then (Record.StringMeaning record (tag 2)) fun op =>
      Pick (AuthzProof.Authoring.LowerCamel op)
        (Ok (some { «class» := descriptor.AccessClass.Admin, operation := op
                    explicit_only := decide (num record (tag 3) ≠ 0) }))
        (Refuse .InvalidField)
  else Refuse .InvalidField

def FieldAuthzDecl (s : Schema) (f : descriptor.schema.File) (column : descriptor.schema.Column) :
    Ans (Option descriptor.field_guards.FieldAuthz) → Prop :=
  Then (Annotation s f column.options (ascii "google.protobuf.FieldOptions") (tag 51003)
      (ascii "authz.v1.FieldAuthz")) fun o =>
  match o with
  | none => Ok none
  | some record => AuthzOf record

theorem then_ok_exact {Q : α → Ans β → Prop} {a : α} : Then (Ok a) Q = Q a := by
  funext o; apply propext; constructor
  · rintro (⟨a', p, q⟩ | ⟨e, p, h⟩)
    · rw [show a' = a from core.result.Result.Ok.inj p] at q
      exact q
    · cases p
  · intro q
    exact .inl ⟨a, rfl, q⟩

theorem field_authz_gives {s : Schema} (linked : Linked s) {file : Std.Usize} {f : descriptor.schema.File}
    (here : s.files.val[file.val]? = some f) (column : descriptor.schema.Column) :
    Gives Eq (descriptor.field_guards.field_authz s file column) (FieldAuthzDecl s f column) := by
  unfold descriptor.field_guards.field_authz FieldAuthzDecl
  simp only [Array.to_slice, Array.make, lift, bind_ok]
  obtain ⟨ann, bann, eann, vann, qann⟩ := annotation_gives linked here column.options _ (tag 51003) _
  rw [eann]
  cases ann with
  | Ok val =>
    have spec : ∀ r, Annotation s f column.options (ascii "google.protobuf.FieldOptions") (tag 51003)
        (ascii "authz.v1.FieldAuthz") r ↔ r = .Ok val := by
      intro r
      rw [← vann] at qann
      exact qann r
    rw [then_of_unique spec]
    cases val with
    | none =>
      simp only [bind_ok]
      rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok none) =
          Result.ok (core.ops.control_flow.ControlFlow.Continue none) from rfl]
      exact ret rfl
    | some record =>
      simp only [bind_ok]
      unfold AuthzOf
      rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (some record)) =
          Result.ok (core.ops.control_flow.ControlFlow.Continue (some record)) from rfl]
      simp only [bind_ok]
      refine known (number_known record (tag 1)) ?_
      rw [then_ok_exact]
      split
      · rename_i num
        have one : (AuthzProof.SchemaDecodeFieldsExact.numberVal record (tag 1)).val = 1 := by
          rw [num]
        rw [ite_eq_left one]
        obtain ⟨txt, btxt, etxt, vtxt, qtxt⟩ := string_gives record (tag 2)
        rw [etxt]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        cases txt with
        | Ok text =>
          dsimp only
          simp only [bind_ok]
          have tspec : ∀ r, AuthzProof.Record.StringMeaning record (tag 2) r ↔ r = .Ok text := by
            intro r
            rw [← vtxt] at qtxt
            exact qtxt r
          rw [then_of_unique tspec]
          obtain ⟨lb, elb, hlb⟩ := AuthzProof.Authoring.lower_camel_total text
          rw [elb]
          cases lb with
          | true =>
            simp only [bind_ok]
            rw [pick_true (hlb.mp rfl)]
            exact known (number_known record (tag 3)) (ret (by
              rw [AuthzProof.SchemaRules.flag]))
          | false =>
            simp only [bind_ok]
            rw [pick_false (fun h => by rw [← hlb] at h; cases h)]
            exact ret rfl
        | Err err =>
          refine ⟨_, _, rfl, rfl, fun o => ⟨?_, ?_⟩⟩
          · rintro (⟨a, p, qq⟩ | ⟨e, p, h⟩)
            · have := (qtxt _).mp p
              rw [← vtxt] at this
              cases this
            · have same := (qtxt _).mp p
              rw [← vtxt] at same
              cases same
              exact h
          · intro h
            rw [h]
            exact .inr ⟨err, (qtxt _).mpr vtxt, rfl⟩
      · rename_i num
        have two : (AuthzProof.SchemaDecodeFieldsExact.numberVal record (tag 1)).val = 2 := by
          rw [num]
        have none : (AuthzProof.SchemaDecodeFieldsExact.numberVal record (tag 1)).val ≠ 1 := by omega
        rw [ite_eq_right none, ite_eq_left two]
        obtain ⟨txt, btxt, etxt, vtxt, qtxt⟩ := string_gives record (tag 2)
        rw [etxt]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        cases txt with
        | Ok text =>
          dsimp only
          simp only [bind_ok]
          have tspec : ∀ r, AuthzProof.Record.StringMeaning record (tag 2) r ↔ r = .Ok text := by
            intro r
            rw [← vtxt] at qtxt
            exact qtxt r
          rw [then_of_unique tspec]
          obtain ⟨lb, elb, hlb⟩ := AuthzProof.Authoring.lower_camel_total text
          rw [elb]
          cases lb with
          | true =>
            simp only [bind_ok]
            rw [pick_true (hlb.mp rfl)]
            exact known (number_known record (tag 3)) (ret (by
              rw [AuthzProof.SchemaRules.flag]))
          | false =>
            simp only [bind_ok]
            rw [pick_false (fun h => by rw [← hlb] at h; cases h)]
            exact ret rfl
        | Err err =>
          refine ⟨_, _, rfl, rfl, fun o => ⟨?_, ?_⟩⟩
          · rintro (⟨a, p, qq⟩ | ⟨e, p, h⟩)
            · have := (qtxt _).mp p
              rw [← vtxt] at this
              cases this
            · have same := (qtxt _).mp p
              rw [← vtxt] at same
              cases same
              exact h
          · intro h
            rw [h]
            exact .inr ⟨err, (qtxt _).mpr vtxt, rfl⟩
      · rename_i num1 num2
        have n1 : (AuthzProof.SchemaDecodeFieldsExact.numberVal record (tag 1)).val ≠ 1 := by
          intro h
          have bnd : 1 < UScalarTy.U64.size := by rw [← h]; exact (AuthzProof.SchemaDecodeFieldsExact.numberVal record (tag 1)).bound
          exact num1 bnd (UScalar.val_inj (b := ⟨1, bnd⟩) h)
        have n2 : (AuthzProof.SchemaDecodeFieldsExact.numberVal record (tag 1)).val ≠ 2 := by
          intro h
          have bnd : 2 < UScalarTy.U64.size := by rw [← h]; exact (AuthzProof.SchemaDecodeFieldsExact.numberVal record (tag 1)).bound
          exact num2 bnd (UScalar.val_inj (b := ⟨2, bnd⟩) h)
        rw [ite_eq_right n1, ite_eq_right n2]
        exact ret rfl
  | Err err =>
    have errp : Annotation s f column.options (ascii "google.protobuf.FieldOptions") (tag 51003)
        (ascii "authz.v1.FieldAuthz") (.Err err) := (qann _).mpr vann
    refine ⟨_, _, rfl, rfl, fun o => ⟨?_, ?_⟩⟩
    · rintro (⟨a, p, qq⟩ | ⟨e, p, h⟩)
      · have := (qann _).mp p
        rw [← vann] at this
        cases this
      · have := (qann _).mp p
        rw [← vann] at this
        cases this
        exact h
    · intro h
      rw [h]
      exact .inr ⟨err, errp, rfl⟩

def Qualifies (a b : Text) : Ans Text → Prop :=
  fun o => ∃ out, o = .Ok out ∧ AuthzProof.SchemaDecodeExact.Qualified a b out

def PermissionFor (a : descriptor.field_guards.FieldAuthz) (r : Resource) : Ans descriptor.Permission → Prop :=
  Pick (r.plural.val = []) (Refuse .ConflictingPlural) <|
  Then (Qualifies r.plural a.operation) fun key =>
  Ok (⟨key, r.resource_type, a.operation, a.class, a.explicit_only⟩ : descriptor.Permission)

theorem permission_for_gives (a : descriptor.field_guards.FieldAuthz) (r : Resource)
    (room : r.plural.val.length + 1 + a.operation.val.length < UScalarTy.Usize.size) :
    Gives Eq (descriptor.field_guards.permission_for a r) (PermissionFor a r) := by
  unfold descriptor.field_guards.permission_for PermissionFor
  rw [textIsEmpty]
  cases hb : decide (r.plural.val = []) with
  | true =>
    rw [pick_true (of_decide_eq_true hb)]
    exact ret rfl
  | false =>
    have e : r.plural.val ≠ [] := of_decide_eq_false hb
    rw [pick_false e]
    obtain ⟨q, run, spec⟩ := AuthzProof.SchemaDecodeExact.qualified_total r.plural a.operation
      (by simpa using room)
    rw [run]
    simp only [bind_ok, textClone]
    let value : descriptor.Permission := ⟨q, r.resource_type, a.operation, a.class, a.explicit_only⟩
    have base : Gives Eq (.ok (.Ok value : Ans descriptor.Permission))
        (· = (.Ok value : Ans descriptor.Permission)) := ret rfl
    refine base.same ?_
    intro b'
    constructor
    · rintro (⟨key, p, qq⟩ | ⟨err, p, bad⟩)
      · obtain ⟨out, e, spec'⟩ := p
        cases e
        have keq : key = q := AuthzProof.SchemaDecodeExact.Qualified.unique spec' spec
        cases keq
        exact qq
      · obtain ⟨out, e, _⟩ := p
        cases e
    · intro h
      rw [h]
      exact Or.inl ⟨q, ⟨q, rfl, spec⟩, rfl⟩

/-! ## Writable message graph -/

def TargetField (s : Schema) (out : Vec Text) (column: descriptor.schema.Column) : Ans (Vec Text) → Prop :=
  if column.kind.val = 11 then
    match column.type_name with
    | none => Refuse .InvalidField
    | some name1 =>
      Pick (CatalogInterpret.FirstMatch (fun m : Message => m.name = name1) s.messages.val none)
        (Refuse .UnresolvedType) (Adds out name1 Ok)
  else Ok out

def DirectTargets (s : Schema) (name1 : Text) : Ans (Vec Text) → Prop :=
  fun o =>
    (∃ message, CatalogInterpret.FirstMatch (fun m : Message => m.name = name1) s.messages.val (some message) ∧
      Goes (TargetField s) Ok (alloc.vec.Vec.new Text) message.fields.val o) ∨
    (CatalogInterpret.FirstMatch (fun m : Message => m.name = name1) s.messages.val none ∧
      o = .Err .UnresolvedType)

theorem FirstMatch.mem {p : α → Prop} {xs : List α} {x : α}
    (h : CatalogInterpret.FirstMatch p xs (some x)) : x ∈ xs := by
  induction xs generalizing x with
  | nil => exact h.elim
  | cons y ys ih =>
    simp only [CatalogInterpret.FirstMatch] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem FirstMatch.some_name {p : α → Prop} {xs : List α} {x : α}
    (h : CatalogInterpret.FirstMatch p xs (some x)) : p x := by
  induction xs generalizing x with
  | nil => exact h.elim
  | cons y ys ih =>
    simp only [CatalogInterpret.FirstMatch] at h
    rcases h with ⟨py, rfl⟩ | ⟨_, h⟩
    · exact py
    · exact ih h

theorem DirectTargets.message {s : Schema} {name1 : Text} {ts : Vec Text}
    (h : DirectTargets s name1 (.Ok ts)) : ∃ m ∈ s.messages.val, m.name = name1 := by
  rcases h with ⟨message, first, _⟩ | ⟨noneFirst, same⟩
  · refine ⟨message, ?_, ?_⟩
    · exact FirstMatch.mem (p := fun m : Message => m.name = name1) first
    · exact FirstMatch.some_name (p := fun m : Message => m.name = name1) first
  · cases same


theorem FirstMatch.some_unique {p : α → Prop} {xs : List α} {x y : α}
    (h : CatalogInterpret.FirstMatch p xs (some x)) (k : CatalogInterpret.FirstMatch p xs (some y)) :
    x = y := by
  induction xs generalizing x y with
  | nil => simp [CatalogInterpret.FirstMatch] at h
  | cons z zs ih =>
    simp only [CatalogInterpret.FirstMatch] at h k
    rcases h with ⟨pz, rfl⟩ | ⟨npz, h⟩
    · rcases k with ⟨pz', rfl⟩ | ⟨npz', _⟩
      · rfl
      · exact absurd pz npz'
    · rcases k with ⟨pz', _⟩ | ⟨_, k⟩
      · exact absurd pz' npz
      · exact ih h k

theorem firstMatch_none_not_some {p : α → Prop} {xs : List α} {x : α}
    (h : CatalogInterpret.FirstMatch p xs none) (k : CatalogInterpret.FirstMatch p xs (some x)) : False := by
  induction xs generalizing x with
  | nil => exact k
  | cons y ys ih =>
    simp only [CatalogInterpret.FirstMatch] at h k
    rcases h with ⟨hy, h⟩
    rcases k with ⟨ky, rfl⟩ | ⟨ky, k⟩
    · exact hy ky
    · exact ih h k

theorem targets_scan {s : Schema} (ms : Message) (fuel : Nat) (i : Std.Usize) (out : Vec Text)
    (le : i.val ≤ ms.fields.val.length)
    (small : out.val.length ≤ i.val)
    (budget : ms.fields.val.length - i.val < fuel) :
    Gives Eq (iterate (fun x : Vec Text × Std.Usize =>
      descriptor.field_guards.direct_targets_loop.body s ms x.1 x.2) fuel (out, i))
      (Goes (TargetField s) Ok out (ms.fields.val.drop i.val)) := by
  induction fuel generalizing i out with
  | zero => omega
  | succ n ih =>
    by_cases lt : i.val < ms.fields.val.length
    · have here : ms.fields.val[i.val]? = some ms.fields.val[i.val] := List.getElem?_eq_getElem lt
      let j : Std.Usize := ⟨i.val + 1, by have := ms.fields.bound; omega⟩
      have jv : j.val = i.val + 1 := rfl
      have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := advance_known i j rfl
      have drop : ms.fields.val.drop i.val = ms.fields.val[i.val] :: ms.fields.val.drop j.val := by
        rw [List.drop_eq_getElem_cons lt]
      let column := ms.fields.val[i.val]
      have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Column)
          ms.fields i = .ok column := index_known (x := column) here
      by_cases kind : column.kind.val = 11
      · have hk : column.kind = (⟨11, by decide⟩ : Std.U8) := UScalar.val_inj kind
        cases tn : column.type_name with
        | none =>
          have body : descriptor.field_guards.direct_targets_loop.body s ms out i =
              .ok (.done (.Err .InvalidField)) := by
            unfold descriptor.field_guards.direct_targets_loop.body
            dsimp only
            rw [ite_eq_left (show i < alloc.vec.Vec.len ms.fields from lt), idx]
            simp only [bind_ok]
            rw [hk, tn]
            rfl
          rw [iterate_done body, drop]
          refine ⟨_, _, rfl, rfl, fun o => ⟨fun h => ?_, fun h => ?_⟩⟩
          · cases h with
            | err hstep =>
              have step : TargetField s out column = Refuse .InvalidField := by
                unfold TargetField
                rw [ite_eq_left (show column.kind.val = 11 from kind), tn]
              rw [step] at hstep
              exact hstep
            | on hstep hrest =>
              have step : TargetField s out column = Refuse .InvalidField := by
                unfold TargetField
                rw [ite_eq_left (show column.kind.val = 11 from kind), tn]
              rw [step] at hstep
              exact absurd hstep (by intro c; cases c)
          · rw [h]
            exact Goes.err (by
              unfold TargetField
              rw [ite_eq_left (show column.kind.val = 11 from kind), tn]
              dsimp only
              rfl)
        | some name1 =>
          obtain ⟨found, run, spec⟩ := CatalogInterpret.schema_message_exact s name1
          cases found with
          | none =>
            have body : descriptor.field_guards.direct_targets_loop.body s ms out i =
                .ok (.done (.Err .UnresolvedType)) := by
              unfold descriptor.field_guards.direct_targets_loop.body
              dsimp only
              rw [ite_eq_left (show i < alloc.vec.Vec.len ms.fields from lt), idx]
              simp only [bind_ok]
              rw [hk, tn]
              simp only [run, bind_ok]
              rw [show core.option.Option.is_none none = true from rfl]
              rfl
            rw [iterate_done body, drop]
            refine ⟨_, _, rfl, rfl, fun o => ⟨fun h => ?_, fun h => ?_⟩⟩
            · cases h with
              | err hstep =>
                have step : TargetField s out column =
                    Pick (CatalogInterpret.FirstMatch (fun m : Message => m.name = name1) s.messages.val none)
                      (Refuse .UnresolvedType) (Adds out name1 Ok) := by
                  unfold TargetField
                  rw [ite_eq_left (show column.kind.val = 11 from kind), tn]
                rw [step, pick_true spec] at hstep
                exact hstep
              | on hstep hrest =>
                have step : TargetField s out column =
                    Pick (CatalogInterpret.FirstMatch (fun m : Message => m.name = name1) s.messages.val none)
                      (Refuse .UnresolvedType) (Adds out name1 Ok) := by
                  unfold TargetField
                  rw [ite_eq_left (show column.kind.val = 11 from kind), tn]
                rw [step, pick_true spec] at hstep
                exact absurd hstep (by intro c; cases c)
            · rw [h]
              exact Goes.err (by
                unfold TargetField
                rw [ite_eq_left (show column.kind.val = 11 from kind), tn]
                dsimp only
                rw [pick_true spec]
                rfl)
          | some m =>
            have room : out.val.length + 1 < UScalarTy.Usize.size := by
              have one := ms.fields.bound
              have two := small
              omega
            let next : Vec Text := ⟨out.val ++ [name1], by
              simp only [List.length_append, List.length_singleton]; omega⟩
            have push : alloc.vec.Vec.push out name1 = .ok next := alloc.vec.Vec.push_of_lt out _ room
            have body : descriptor.field_guards.direct_targets_loop.body s ms out i =
                .ok (.cont (next, j)) := by
              unfold descriptor.field_guards.direct_targets_loop.body
              dsimp only
              rw [ite_eq_left (show i < alloc.vec.Vec.len ms.fields from lt), idx]
              simp only [bind_ok]
              rw [hk, tn]
              simp only [↓reduceIte]
              simp only [run, bind_ok]
              rw [show core.option.Option.is_none (some m) = false from rfl]
              simp only [Bool.false_eq_true, ite_false, textClone, bind_ok, push, add]
            rw [iterate_step (x := (out, i)) (x' := (next, j)) body, drop]
            rw [show Goes (TargetField s) Ok out (column :: ms.fields.val.drop j.val) =
                Goes (TargetField s) Ok next (ms.fields.val.drop j.val) from by
              funext o
              apply propext
              apply goes_cons
              intro o
              have step : TargetField s out column = Adds out name1 Ok := by
                unfold TargetField
                rw [ite_eq_left (show column.kind.val = 11 from kind), tn]
                dsimp only
                rw [pick_false (fun h => firstMatch_none_not_some h spec)]
              rw [step]
              exact ⟨fun h => by
                rcases h with ⟨w, hw, e⟩
                rw [e, show w = next from Slice.val_inj hw], fun h => ⟨next, rfl, h⟩⟩]
            exact ih j next (by omega) (by
              dsimp [next]
              simp only [List.length_append, List.length_singleton]
              omega) (by omega)
      · have hnk : ¬ column.kind = (⟨11, by decide⟩ : Std.U8) := fun h => kind (by rw [h])
        have body : descriptor.field_guards.direct_targets_loop.body s ms out i = .ok (.cont (out, j)) := by
          unfold descriptor.field_guards.direct_targets_loop.body
          dsimp only
          rw [ite_eq_left (show i < alloc.vec.Vec.len ms.fields from lt), idx]
          simp only [bind_ok]
          rw [ite_eq_right hnk, add]
          simp only [bind_ok]
        rw [iterate_step (x := (out, i)) (x' := (out, j)) body, drop]
        rw [show Goes (TargetField s) Ok out (column :: ms.fields.val.drop j.val) =
            Goes (TargetField s) Ok out (ms.fields.val.drop j.val) from by
          funext o
          apply propext
          exact goes_cons (s' := out) fun o => by
            unfold TargetField
            rw [ite_eq_right (show ¬ column.kind.val = 11 from fun h => kind h)]
            exact ⟨id, id⟩]
        exact ih j out (by omega) (by omega) (by omega)
    · have drop : ms.fields.val.drop i.val = [] := by rw [List.drop_eq_nil_iff]; omega
      have body : descriptor.field_guards.direct_targets_loop.body s ms out i =
          .ok (.done (.Ok out)) := by
        unfold descriptor.field_guards.direct_targets_loop.body
        dsimp only
        rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len ms.fields from lt)]
      rw [iterate_done body, drop]
      exact (ret rfl).same fun o =>
        ⟨fun h => by cases h with | nil h => exact h, fun h => Goes.nil h⟩


set_option maxRecDepth 4096 in
theorem direct_targets_gives (s : Schema) (name1 : Text) :
    Gives Eq (descriptor.field_guards.direct_targets s name1) (DirectTargets s name1) := by
  unfold descriptor.field_guards.direct_targets DirectTargets
  obtain ⟨found, run, spec⟩ := CatalogInterpret.schema_message_exact s name1
  rw [run]
  cases found with
  | none =>
    simp only [bind_ok]
    have same : ∀ o, ((∃ message, CatalogInterpret.FirstMatch (fun m : Message => m.name = name1)
        s.messages.val (some message) ∧ Goes (TargetField s) Ok (alloc.vec.Vec.new Text) message.fields.val o) ∨
        (CatalogInterpret.FirstMatch (fun m : Message => m.name = name1) s.messages.val none ∧
          o = .Err .UnresolvedType)) ↔ o = .Err .UnresolvedType := by
      intro o
      constructor
      · rintro (⟨message, first, _⟩ | ⟨_, h⟩)
        · exact (firstMatch_none_not_some spec first).elim
        · exact h
      · intro h
        exact Or.inr ⟨spec, h⟩
    exact (ret rfl).same same
  | some m =>
    simp only [bind_ok]
    have scan := targets_scan (s := s) m (m.fields.val.length + 1) ⟨0, by decide⟩
      (alloc.vec.Vec.new Text) (by simp) (by simp) (by have := m.fields.bound; omega)
    obtain ⟨c, e⟩ := Gives.total scan
    have notEx : Aeneas.Bounded.Result.ok c ≠ .exhausted := by simp
    have lift : iterate (fun x : Vec Text × Std.Usize =>
        descriptor.field_guards.direct_targets_loop.body s m x.1 x.2)
        (UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val)
        (alloc.vec.Vec.new Text, ⟨0, by decide⟩) = .ok c := by
      have same := iterate_same_of_le e notEx
        (m := UScalarTy.Usize.size - (m.fields.val.length + 1))
      rwa [Nat.add_sub_of_le (Nat.succ_le_of_lt m.fields.bound)] at same
    rw [e] at scan
    rw [← lift] at scan
    have rel : Goes (TargetField s) Ok (alloc.vec.Vec.new Text)
        (List.drop (⟨0, by decide⟩ : Std.Usize).val m.fields.val) =
        Goes (TargetField s) Ok (alloc.vec.Vec.new Text) m.fields.val := by
      simp
    rw [rel] at scan
    have same : ∀ o, ((∃ message, CatalogInterpret.FirstMatch (fun m : Message => m.name = name1)
        s.messages.val (some message) ∧ Goes (TargetField s) Ok (alloc.vec.Vec.new Text) message.fields.val o) ∨
        (CatalogInterpret.FirstMatch (fun m : Message => m.name = name1) s.messages.val none ∧
          o = .Err .UnresolvedType)) ↔
        Goes (TargetField s) Ok (alloc.vec.Vec.new Text) m.fields.val o := by
      intro o
      constructor
      · rintro (⟨message, first, go⟩ | ⟨first, _⟩)
        · have same : message = m := FirstMatch.some_unique first spec
          cases same
          exact go
        · exact (firstMatch_none_not_some first spec).elim
      · intro go
        exact Or.inl ⟨m, spec, go⟩
    exact scan.same same

/-- A message type one writable field leads into. -/
def Target (s : Schema) (a b : Text) : Prop :=
  ∃ m, CatalogInterpret.FirstMatch (fun m : Message => m.name = a) s.messages.val (some m) ∧
    ∃ column ∈ m.fields.val, column.kind.val = 11 ∧ column.type_name = some b ∧
      ∃ m', CatalogInterpret.FirstMatch (fun m : Message => m.name = b) s.messages.val (some m')

/-- Reachability through writable message fields. -/
inductive Reaches (s : Schema) : Text → Text → Prop
  | refl (n) : Reaches s n n
  | step {a b c} : Target s a b → Reaches s b c → Reaches s a c

theorem Reaches.trans {s : Schema} {a b c : Text} (h : Reaches s a b) (k : Reaches s b c) :
    Reaches s a c := by
  induction h with
  | refl => exact k
  | step one rest ih => exact .step one (ih k)

/-- A message type can reach itself through at least one field. -/
def Recursive (s : Schema) (name1 : Text) : Prop := ∃ b, Target s name1 b ∧ Reaches s b name1

/-- The recursion search, stated over lists: the message at the cursor decides,
a message already seen is skipped, a fresh one is recorded and its targets are
appended, and the search ends at the cursor bound, on the queried name, or on a
target read error. -/
inductive Walk (s : Schema) (name1 : Text) : List Text → List Text → Nat → Ans Bool → Prop
  | found {queue seen i} (lt : i < queue.length) (hit : List.get queue ⟨i, lt⟩ = name1) :
      Walk s name1 queue seen i (.Ok true)
  | skip {queue seen i out} (lt : i < queue.length) (notName : List.get queue ⟨i, lt⟩ ≠ name1)
      (mem : List.get queue ⟨i, lt⟩ ∈ seen) (rest : Walk s name1 queue seen (i + 1) out) :
      Walk s name1 queue seen i out
  | visit {queue seen i ts out} (lt : i < queue.length) (notName : List.get queue ⟨i, lt⟩ ≠ name1)
      (fresh : List.get queue ⟨i, lt⟩ ∉ seen) (targets : DirectTargets s (List.get queue ⟨i, lt⟩) (.Ok ts))
      (rest : Walk s name1 (queue ++ ts.val) (seen ++ [List.get queue ⟨i, lt⟩]) (i + 1) out) :
      Walk s name1 queue seen i out
  | fail {queue seen i e} (lt : i < queue.length) (notName : List.get queue ⟨i, lt⟩ ≠ name1)
      (fresh : List.get queue ⟨i, lt⟩ ∉ seen) (bad : DirectTargets s (List.get queue ⟨i, lt⟩) (.Err e)) :
      Walk s name1 queue seen i (.Err e)
  | finish {queue seen i} (over : queue.length ≤ i) (noSeen : name1 ∉ seen)
      (noQueue : name1 ∉ queue) : Walk s name1 queue seen i (.Ok false)


theorem Goes.unique {step : σ → α → Ans σ → Prop} {stop : σ → Ans τ → Prop}
    (hstep : ∀ s x o o', step s x o → step s x o' → o = o')
    (hstop : ∀ s o o', stop s o → stop s o' → o = o') :
    Goes step stop s xs o → Goes step stop s xs o' → o = o' := by
  intro h
  induction h with
  | nil one =>
    intro k
    cases k with
    | nil two => exact hstop _ _ _ one two
  | err bad =>
    intro k
    cases k with
    | err two =>
      have errEq := core.result.Result.Err.inj (hstep _ _ _ _ bad two)
      cases errEq
      rfl
    | on two rest =>
      have same := hstep _ _ _ _ bad two
      cases same
  | on good rest ih =>
    intro k
    cases k with
    | err two =>
      have same := hstep _ _ _ _ good two
      cases same
    | on two rest' =>
      have same := hstep _ _ _ _ good two
      cases same
      exact ih rest'

theorem TargetField.unique (s : Schema) (out : Vec Text) (column : descriptor.schema.Column) {a b}
    (h : TargetField s out column a) (k : TargetField s out column b) : a = b := by
  unfold TargetField at h k
  by_cases kind : column.kind.val = 11
  · rw [ite_eq_left kind] at h k
    cases tn : column.type_name with
    | none =>
      rw [tn] at h k
      exact h.trans k.symm
    | some name1 =>
      rw [tn] at h k
      rcases h with ⟨_, h⟩ | ⟨hn, h⟩ <;> rcases k with ⟨_, k⟩ | ⟨hn', k⟩
      · exact h.trans k.symm
      · exact absurd ‹_› hn'
      · exact absurd ‹_› hn
      · obtain ⟨w, hw, rfl⟩ := h
        obtain ⟨w', hw', hb⟩ := k
        rw [show w = w' from Slice.val_inj (by rw [hw, hw'])]
        exact hb.symm
  · rw [ite_eq_right kind] at h k
    exact h.trans k.symm

theorem DirectTargets.unique {s : Schema} {name1 : Text} {a b} (h : DirectTargets s name1 a)
    (k : DirectTargets s name1 b) : a = b := by
  rcases h with ⟨message, first, go⟩ | ⟨first, rfl⟩
  · rcases k with ⟨message', first', go'⟩ | ⟨noneFirst, bad⟩
    · have same := FirstMatch.some_unique first first'
      cases same
      exact Goes.unique (fun st x o o' h k => TargetField.unique s st x h k)
        (fun s o o' h k => h.trans k.symm) go go'
    · exact (firstMatch_none_not_some noneFirst first).elim
  · rcases k with ⟨message', first', go'⟩ | ⟨noneFirst, rfl⟩
    · exact (firstMatch_none_not_some first first').elim
    · rfl

theorem Walk.unique {s : Schema} {name1 : Text} {queue seen i} {a b : Ans Bool}
    (h : Walk s name1 queue seen i a) (k : Walk s name1 queue seen i b) : a = b := by
  induction h generalizing b with
  | found lt hit =>
    cases k with
    | found => rfl
    | skip _ n _ _ => exact absurd hit n
    | visit _ n _ _ _ => exact absurd hit n
    | fail _ n _ _ => exact absurd hit n
    | finish over => omega
  | skip lt notName mem rest ih =>
    cases k with
    | found _ hit => exact absurd hit notName
    | skip _ _ _ k => exact ih k
    | visit _ _ fresh _ _ => exact absurd mem fresh
    | fail _ _ fresh _ => exact absurd mem fresh
    | finish over => omega
  | visit lt notName fresh targets rest ih =>
    cases k with
    | found _ hit => exact absurd hit notName
    | skip _ _ mem _ => exact absurd mem fresh
    | visit _ _ _ targets' k =>
      have same := DirectTargets.unique targets targets'
      cases same
      exact ih k
    | fail _ _ _ bad =>
      have same := DirectTargets.unique targets bad
      cases same
    | finish over => omega
  | fail lt notName fresh bad =>
    cases k with
    | found _ hit => exact absurd hit notName
    | skip _ _ mem _ => exact absurd mem fresh
    | visit _ _ _ targets _ =>
      have same := DirectTargets.unique targets bad
      cases same
    | fail _ _ _ bad' =>
      have same := DirectTargets.unique bad bad'
      cases same
      rfl
    | finish over => omega
  | finish over noSeen noQueue =>
    cases k with
    | found lt _ => omega
    | skip lt _ _ _ => omega
    | visit lt _ _ _ _ => omega
    | fail lt _ _ _ => omega
    | finish => rfl

theorem extend_scan (values : Slice Text) (target : Vec Text) (i : Std.Usize) (fuel : Nat)
    (le : i.val ≤ values.val.length)
    (room : target.val.length + (values.val.length - i.val) < UScalarTy.Usize.size)
    (budget : values.val.length - i.val < fuel) :
    Gives Eq
      (iterate (fun x : Vec Text × Std.Usize =>
        descriptor.field_guards.extend_texts_loop.body values x.1 x.2) fuel (target, i))
      (fun w => w.val = target.val ++ values.val.drop i.val) := by
  induction fuel generalizing i target with
  | zero => omega
  | succ n ih =>
    by_cases lt : i.val < values.val.length
    · have idx : values.index_usize i = .ok values.val[i.val] := Slice.index_usize_of_lt values i lt
      have room' : target.val.length + 1 < UScalarTy.Usize.size := by omega
      let next : Vec Text := ⟨target.val ++ [values.val[i.val]], by simpa using room'⟩
      have push : alloc.vec.Vec.push target values.val[i.val] = .ok next :=
        alloc.vec.Vec.push_of_lt target _ room'
      let j : Std.Usize := ⟨i.val + 1, by have := values.bound; omega⟩
      have jv : j.val = i.val + 1 := rfl
      have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := advance_known i j rfl
      have body : descriptor.field_guards.extend_texts_loop.body values target i = .ok (.cont (next, j)) := by
        unfold descriptor.field_guards.extend_texts_loop.body
        dsimp only
        rw [ite_eq_left (show i < Slice.len values from lt), idx]
        simp only [bind_ok, textClone, push, add]
      rw [iterate_step (x := (target, i)) (x' := (next, j)) body]
      have rel : (fun (w : Vec Text) => w.val = next.val ++ values.val.drop j.val) =
          (fun (w : Vec Text) => w.val = target.val ++ values.val.drop i.val) := by
        rw [List.drop_eq_getElem_cons lt]
        simp only [next, jv, List.append_assoc, List.singleton_append]
      exact rel ▸ ih next j (by rw [jv]; omega) (by
        dsimp [next, j]
        simp only [List.length_append, List.length_singleton]
        omega) (by rw [jv]; omega)
    · have drop : values.val.drop i.val = [] := by rw [List.drop_eq_nil_iff]; omega
      have body : descriptor.field_guards.extend_texts_loop.body values target i = .ok (.done target) := by
        unfold descriptor.field_guards.extend_texts_loop.body
        dsimp only
        rw [ite_eq_right (show ¬ i < Slice.len values from lt)]
      rw [iterate_done body]
      refine ⟨target, target, rfl, rfl, fun b' => ⟨?_, fun h => ?_⟩⟩
      · intro h
        rw [drop, List.append_nil] at h
        exact Slice.val_inj h
      · rw [h, drop, List.append_nil]

theorem extends_gives (target : Vec Text) (values : Slice Text)
    (room : target.val.length + values.val.length < UScalarTy.Usize.size) :
    Gives Eq (descriptor.field_guards.extend_texts target values)
      (fun w => w.val = target.val ++ values.val) := by
  unfold descriptor.field_guards.extend_texts
  have run := extend_scan values target ⟨0, by decide⟩ UScalarTy.Usize.size (by simp)
    (by simpa using room) (by simpa using values.bound)
  show Gives Eq (iterate (fun x : Vec Text × Std.Usize =>
    descriptor.field_guards.extend_texts_loop.body values x.1 x.2)
    (UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val) (target, ⟨0, by decide⟩)) _
  simpa using run

theorem walk_found {s : Schema} {name1 : Text} {queue seen : List Text} {i : Nat}
    (lt : i < queue.length) (hit : queue.get ⟨i, lt⟩ = name1) :
    ∀ o, Walk s name1 queue seen i o ↔ o = .Ok true := by
  intro o
  constructor
  · intro h
    cases h with
    | found => rfl
    | skip _ notName => exact absurd hit notName
    | visit _ notName => exact absurd hit notName
    | fail _ notName => exact absurd hit notName
    | finish over => omega
  · intro h
    rw [h]
    exact .found lt hit

theorem walk_skip {s : Schema} {name1 : Text} {queue seen : List Text} {i : Nat}
    (lt : i < queue.length) (notName : queue.get ⟨i, lt⟩ ≠ name1)
    (mem : queue.get ⟨i, lt⟩ ∈ seen) :
    Walk s name1 queue seen i = Walk s name1 queue seen (i + 1) := by
  funext o
  apply propext
  constructor
  · intro h
    cases h with
    | found _ hit => exact absurd hit notName
    | skip _ _ _ rest => exact rest
    | visit _ _ fresh _ => exact absurd mem fresh
    | fail _ _ fresh _ => exact absurd mem fresh
    | finish over => omega
  · intro h
    exact .skip lt notName mem h

theorem walk_visit {s : Schema} {name1 : Text} {queue seen : List Text} {i : Nat} {ts : Vec Text}
    (lt : i < queue.length) (notName : queue.get ⟨i, lt⟩ ≠ name1)
    (fresh : queue.get ⟨i, lt⟩ ∉ seen) (targets : DirectTargets s (queue.get ⟨i, lt⟩) (.Ok ts)) :
    Walk s name1 queue seen i =
      Walk s name1 (queue ++ ts.val) (seen ++ [queue.get ⟨i, lt⟩]) (i + 1) := by
  funext o
  apply propext
  constructor
  · intro h
    cases h with
    | found _ hit => exact absurd hit notName
    | skip _ _ mem _ => exact absurd mem fresh
    | visit _ _ _ targets' rest =>
      have same := DirectTargets.unique targets targets'
      cases same
      exact rest
    | fail _ _ _ bad =>
      have same := DirectTargets.unique targets bad
      cases same
    | finish over => omega
  · intro h
    exact .visit lt notName fresh targets h

theorem walk_fail {s : Schema} {name1 : Text} {queue seen : List Text} {i : Nat} {e}
    (lt : i < queue.length) (notName : queue.get ⟨i, lt⟩ ≠ name1)
    (fresh : queue.get ⟨i, lt⟩ ∉ seen) (bad : DirectTargets s (queue.get ⟨i, lt⟩) (.Err e)) :
    ∀ o, Walk s name1 queue seen i o ↔ o = .Err e := by
  intro o
  constructor
  · intro h
    cases h with
    | found _ hit => exact absurd hit notName
    | skip _ _ mem _ => exact absurd mem fresh
    | visit _ _ _ targets _ =>
      have same := DirectTargets.unique targets bad
      cases same
    | fail _ _ _ bad' =>
      have same := DirectTargets.unique bad bad'
      cases same
      rfl
    | finish over => omega
  · intro h
    rw [h]
    exact .fail lt notName fresh bad

theorem walk_finish {s : Schema} {name1 : Text} {queue seen : List Text} {i : Nat}
    (over : queue.length ≤ i) (noSeen : name1 ∉ seen) (noQueue : name1 ∉ queue) :
    ∀ o, Walk s name1 queue seen i o ↔ o = .Ok false := by
  intro o
  constructor
  · intro h
    cases h with
    | found lt _ => omega
    | skip lt _ _ _ => omega
    | visit lt _ _ _ _ => omega
    | fail lt _ _ _ => omega
    | finish => rfl
  · intro h
    rw [h]
    exact .finish over noSeen noQueue

theorem List.take_succ_getElem {α : Type} {l : List α} {n : Nat} (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.get ⟨n, h⟩] := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => cases h
    | cons a as => simp
  | succ n ih =>
    cases l with
    | nil => cases h
    | cons a as =>
      rw [List.take_succ_cons, List.get_cons_succ]
      rw [ih (by simpa using h)]
      rfl

theorem nodup_length_le {l : List Text} {ms : List Message}
    (nodup : l.Nodup) (wit : ∀ x ∈ l, ∃ m ∈ ms, m.name = x) : l.length ≤ ms.length := by
  induction ms generalizing l with
  | nil =>
    cases l with
    | nil => simp
    | cons x xs =>
      obtain ⟨m, hm, _⟩ := wit x (by simp)
      cases hm
  | cons m ms ih =>
    by_cases h : m.name ∈ l
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem h
      have parts := List.nodup_append.mp nodup
      have nd : (p ++ q).Nodup := List.nodup_append.mpr
        ⟨parts.1, (List.nodup_cons.mp parts.2.1).2,
          fun a ha b hb => parts.2.2 a ha b (List.mem_cons_of_mem m.name hb)⟩
      have notM : m.name ∉ p ++ q := by
        rw [List.mem_append]
        rintro (hp | hq)
        · exact (parts.2.2 _ hp _ (by simp)) rfl
        · exact (List.nodup_cons.mp parts.2.1).1 hq
      have wit' : ∀ x ∈ p ++ q, ∃ m' ∈ ms, m'.name = x := by
        intro x hx
        rcases List.mem_append.mp hx with hp | hq
        · obtain ⟨m', hm', hmn⟩ := wit x (List.mem_append_left _ hp)
          refine ⟨m', ?_, hmn⟩
          cases List.mem_cons.mp hm' with
          | inl same =>
            exfalso
            have inside : m.name ∈ p := same ▸ (hmn.symm ▸ hp)
            exact notM (List.mem_append_left _ inside)
          | inr rest => exact rest
        · obtain ⟨m', hm', hmn⟩ := wit x (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
          refine ⟨m', ?_, hmn⟩
          cases List.mem_cons.mp hm' with
          | inl same =>
            exfalso
            have inside : m.name ∈ q := same ▸ (hmn.symm ▸ hq)
            exact (List.nodup_cons.mp parts.2.1).1 inside
          | inr rest => exact rest
      have len := ih nd wit'
      simp only [List.length_append, List.length_cons] at len ⊢
      omega
    · have wit' : ∀ x ∈ l, ∃ m' ∈ ms, m'.name = x := by
        intro x hx
        obtain ⟨m', hm', hmn⟩ := wit x hx
        refine ⟨m', ?_, hmn⟩
        cases List.mem_cons.mp hm' with
        | inl same => exact absurd (same ▸ hmn.symm ▸ hx) h
        | inr rest => exact rest
      have len := ih nodup wit'
      simp only [List.length_cons]
      omega

theorem target_length {s : Schema} {out : Vec Text} {column : descriptor.schema.Column} {w : Vec Text}
    (h : TargetField s out column (.Ok w)) : w.val.length ≤ out.val.length + 1 := by
  unfold TargetField at h
  by_cases kind : column.kind.val = 11
  · rw [ite_eq_left kind] at h
    cases tn : column.type_name with
    | none =>
      rw [tn] at h
      cases h
    | some name1 =>
      rw [tn] at h
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
      · obtain ⟨v, hv, same⟩ := h
        cases same
        rw [hv]; simp
  · rw [ite_eq_right kind] at h
    cases h
    simp

theorem targets_length {s : Schema} {out : Vec Text} {xs : List descriptor.schema.Column} :
    ∀ w, Goes (TargetField s) Ok out xs (.Ok w) → w.val.length ≤ out.val.length + xs.length := by
  induction xs generalizing out with
  | nil =>
    intro w h
    cases h with
    | nil h => cases h; simp
  | cons x xs ih =>
    intro w h
    cases h with
    | on step rest =>
      have one := target_length step
      have tail := ih _ rest
      simp only [List.length_cons]
      omega

theorem recursive_skip_body {s : Schema} {name1 : Text} {queue seen : Vec Text} {i j : Std.Usize}
    {f : Text}
    (here : queue.val[i.val]? = some f) (lt : i.val < queue.val.length)
    (jv : j.val = i.val + 1) (notName : f ≠ name1) (mem : f ∈ seen.val) :
    descriptor.field_guards.is_recursive_loop.body s name1 queue seen i =
      .ok (.cont (queue, seen, j)) := by
  have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Text) queue i = .ok f :=
    index_known here
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_eq_ok_iff.mpr (by rw [jv])
  have textEq : name.Text.Insts.CoreCmpPartialEqText.eq f name1 = .ok false := by
    rw [AuthzProof.textEquality]
    simp [notName]
  obtain ⟨found, srun, sspec⟩ :=
    CatalogRegisterMethodExact.field_text_contains_exact (alloc.vec.Vec.deref seen) f
  have hf : found = true := sspec.mpr mem
  unfold descriptor.field_guards.is_recursive_loop.body
  dsimp only
  rw [ite_eq_left (show i < alloc.vec.Vec.len queue from lt), idx]
  simp only [bind_ok, textClone]
  rw [textEq]
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  have srun' : descriptor.field_guards.text_contains seen f = .ok found := by
    rwa [alloc.vec.Vec.deref_eq] at srun
  rw [alloc.vec.Vec.deref_eq, srun', hf]
  simp only [bind_ok, ↓reduceIte, add]

theorem recursive_found_body {s : Schema} {name1 : Text} {queue seen : Vec Text} {i : Std.Usize}
    {f : Text}
    (here : queue.val[i.val]? = some f) (lt : i.val < queue.val.length) (hit : f = name1) :
    descriptor.field_guards.is_recursive_loop.body s name1 queue seen i = .ok (.done (.Ok true)) := by
  have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Text) queue i = .ok f :=
    index_known here
  have textEq : name.Text.Insts.CoreCmpPartialEqText.eq f name1 = .ok true := by
    rw [AuthzProof.textEquality]
    simp [hit]
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by have := queue.bound; omega⟩ :=
    UScalar.add_eq_ok_iff.mpr rfl
  unfold descriptor.field_guards.is_recursive_loop.body
  dsimp only
  rw [ite_eq_left (show i < alloc.vec.Vec.len queue from lt), idx]
  simp only [bind_ok, textClone]
  rw [textEq]
  simp [add]

theorem recursive_visit_ok_body {s : Schema} {name1 : Text} {queue seen : Vec Text} {i j : Std.Usize}
    {f : Text} {ts : Vec Text} {queue' seen' : Vec Text}
    (here : queue.val[i.val]? = some f) (lt : i.val < queue.val.length)
    (jv : j.val = i.val + 1) (notName : f ≠ name1) (fresh : f ∉ seen.val)
    (unpack : descriptor.field_guards.direct_targets s f = .ok (.Ok ts))
    (pushSeen : alloc.vec.Vec.push seen f = .ok seen')
    (extend : descriptor.field_guards.extend_texts queue (alloc.vec.Vec.deref ts) = .ok queue') :
    descriptor.field_guards.is_recursive_loop.body s name1 queue seen i =
      .ok (.cont (queue', seen', j)) := by
  have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Text) queue i = .ok f :=
    index_known here
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_eq_ok_iff.mpr (by rw [jv])
  have textEq : name.Text.Insts.CoreCmpPartialEqText.eq f name1 = .ok false := by
    rw [AuthzProof.textEquality]
    simp [notName]
  obtain ⟨found, srun, sspec⟩ :=
    CatalogRegisterMethodExact.field_text_contains_exact (alloc.vec.Vec.deref seen) f
  have hf : found = false := by
    cases found with
    | true => exact absurd (sspec.mp rfl) fresh
    | false => rfl
  unfold descriptor.field_guards.is_recursive_loop.body
  dsimp only
  rw [ite_eq_left (show i < alloc.vec.Vec.len queue from lt), idx]
  simp only [bind_ok, textClone]
  rw [textEq]
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  have srun' : descriptor.field_guards.text_contains seen f = .ok found := by
    rwa [alloc.vec.Vec.deref_eq] at srun
  rw [alloc.vec.Vec.deref_eq, srun', hf]
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  rw [pushSeen, unpack]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [extend, add]
  simp only [bind_ok]

theorem recursive_visit_err_body {s : Schema} {name1 : Text} {queue seen : Vec Text} {i : Std.Usize}
    {f : Text} {e : descriptor.RegistrationError} {seen' : Vec Text}
    (here : queue.val[i.val]? = some f) (lt : i.val < queue.val.length)
    (notName : f ≠ name1) (fresh : f ∉ seen.val)
    (unpack : descriptor.field_guards.direct_targets s f = .ok (.Err e))
    (pushSeen : alloc.vec.Vec.push seen f = .ok seen') :
    descriptor.field_guards.is_recursive_loop.body s name1 queue seen i = .ok (.done (.Err e)) := by
  have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Text) queue i = .ok f :=
    index_known here
  have textEq : name.Text.Insts.CoreCmpPartialEqText.eq f name1 = .ok false := by
    rw [AuthzProof.textEquality]
    simp [notName]
  obtain ⟨found, srun, sspec⟩ :=
    CatalogRegisterMethodExact.field_text_contains_exact (alloc.vec.Vec.deref seen) f
  have hf : found = false := by
    cases found with
    | true => exact absurd (sspec.mp rfl) fresh
    | false => rfl
  have srun' : descriptor.field_guards.text_contains seen f = .ok found := by
    rwa [alloc.vec.Vec.deref_eq] at srun
  unfold descriptor.field_guards.is_recursive_loop.body
  dsimp only
  rw [ite_eq_left (show i < alloc.vec.Vec.len queue from lt), idx]
  simp only [bind_ok, textClone]
  rw [textEq]
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  rw [alloc.vec.Vec.deref_eq, srun', hf]
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  rw [pushSeen, unpack]
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by have := queue.bound; omega⟩ :=
    UScalar.add_eq_ok_iff.mpr rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Pure.pure, add]

theorem recursive_finish_body {s : Schema} {name1 : Text} {queue seen : Vec Text} {i : Std.Usize}
    (over : queue.val.length ≤ i.val) :
    descriptor.field_guards.is_recursive_loop.body s name1 queue seen i =
      .ok (.done (.Ok false)) := by
  unfold descriptor.field_guards.is_recursive_loop.body
  dsimp only
  rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len queue from Nat.not_lt_of_le over)]

theorem List.take_append_of_le {α : Type} {l₁ l₂ : List α} {n : Nat} (h : n ≤ l₁.length) :
    (l₁ ++ l₂).take n = l₁.take n := by
  induction l₁ generalizing n with
  | nil => simp at h; simp [h]
  | cons a as ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [List.cons_append, List.take_succ_cons]
      rw [ih (by simpa using h)]

def SearchInv (s : Schema) (name1 : Text) (queue seen : Vec Text) (i : Std.Usize) : Prop :=
  i.val ≤ queue.val.length ∧
  name1 ∉ seen.val ∧
  name1 ∉ queue.val.take i.val ∧
  seen.val.Nodup ∧
  (∀ x ∈ seen.val, ∃ m ∈ s.messages.val, m.name = x) ∧
  queue.val.length + (s.messages.val.length - seen.val.length + 1) * 4096 < UScalarTy.Usize.size


set_option maxRecDepth 4096 in
theorem recursive_scan (s : Schema) (name1 : Text) (fuel : Nat) (queue seen : Vec Text) (i : Std.Usize)
    (few : s.messages.val.length ≤ 1099511627776)
    (small : ∀ m ∈ s.messages.val, m.fields.val.length ≤ 4096)
    (inv : SearchInv s name1 queue seen i)
    (budget : i.val + fuel = UScalarTy.Usize.size) :
    Gives Eq (iterate (fun x : Vec Text × Vec Text × Std.Usize =>
      descriptor.field_guards.is_recursive_loop.body s name1 x.1 x.2.1 x.2.2) fuel (queue, seen, i))
      (Walk s name1 queue.val seen.val i.val) := by
  induction fuel generalizing queue seen i with
  | zero =>
    obtain ⟨le, noSeen, noQueue, nodup, wit, room⟩ := inv
    have bound := queue.bound
    omega
  | succ n ih =>
    obtain ⟨le, noSeen, noQueue, nodup, wit, room⟩ := inv
    by_cases lt : i.val < queue.val.length
    · have here : queue.val[i.val]? = some queue.val[i.val] := List.getElem?_eq_getElem lt
      let j : Std.Usize := ⟨i.val + 1, by have := queue.bound; omega⟩
      have jv : j.val = i.val + 1 := rfl
      have takeSucc : queue.val.take j.val = queue.val.take i.val ++ [queue.val[i.val]] := by
        rw [jv]; exact List.take_succ_getElem lt
      by_cases eq : queue.val[i.val] = name1
      · rw [iterate_done (recursive_found_body here lt eq)]
        rw [show Walk s name1 queue.val seen.val i.val = (fun o => o = .Ok true) from by
          funext o; apply propext; exact walk_found lt eq o]
        exact ret rfl
      · by_cases mem : queue.val[i.val] ∈ seen.val
        · rw [iterate_step (x := (queue, seen, i)) (x' := (queue, seen, j))
            (recursive_skip_body here lt jv eq mem)]
          rw [show Walk s name1 queue.val seen.val i.val = Walk s name1 queue.val seen.val j.val from by
            rw [jv]; exact walk_skip lt eq mem]
          refine ih queue seen j ⟨by rw [jv]; omega, noSeen, ?_, nodup, wit, room⟩ (by omega)
          rw [takeSucc]
          intro h
          rcases List.mem_append.mp h with h | h
          · exact noQueue h
          · simp only [List.mem_singleton] at h
            exact eq h.symm
        · have pushRoom : seen.val.length + 1 < UScalarTy.Usize.size := by
            have count := nodup_length_le nodup wit
            have big : 1099511627777 < UScalarTy.Usize.size := by decide
            omega
          let seen' : Vec Text := ⟨seen.val ++ [queue.val[i.val]], by simpa using pushRoom⟩
          have pushSeen : alloc.vec.Vec.push seen queue.val[i.val] = .ok seen' :=
            alloc.vec.Vec.push_of_lt seen _ pushRoom
          obtain ⟨c, b, e, v, q⟩ := direct_targets_gives s (queue.val[i.val])
          cases c with
          | Ok ts =>
            cases v
            have declared : DirectTargets s queue.val[i.val] (.Ok ts) := (q _).mpr rfl
            have short : ts.val.length ≤ 4096 := by
              rcases declared with ⟨message, first, go⟩ | ⟨noneFirst, same⟩
              · have len := targets_length ts go
                have ms := FirstMatch.mem first
                have := small message ms
                have bound : ts.val.length ≤ message.fields.val.length := by simpa using len
                omega
              · cases same
            have extendRoom : queue.val.length + ts.val.length < UScalarTy.Usize.size := by
              have h1 : 4096 ≤ (s.messages.val.length - seen.val.length + 1) * 4096 := by
                have pos : 1 ≤ s.messages.val.length - seen.val.length + 1 := by omega
                calc 4096 = 1 * 4096 := by rw [Nat.one_mul]
                  _ ≤ (s.messages.val.length - seen.val.length + 1) * 4096 := Nat.mul_le_mul_right _ pos
              have h2 : queue.val.length + ts.val.length ≤
                  queue.val.length + (s.messages.val.length - seen.val.length + 1) * 4096 :=
                Nat.add_le_add_left (Nat.le_trans short h1) _
              exact Nat.lt_of_le_of_lt h2 room
            let queue' : Vec Text := ⟨queue.val ++ ts.val, by
              simp only [List.length_append]
              have := queue.bound
              omega⟩
            have extend : descriptor.field_guards.extend_texts queue (alloc.vec.Vec.deref ts) = .ok queue' := by
              obtain ⟨c1, b1, e1, v1, q1⟩ := extends_gives queue ts extendRoom
              have e1' : descriptor.field_guards.extend_texts queue (alloc.vec.Vec.deref ts) = Result.ok c1 := by
                simpa using e1
              rw [e1']
              have cv : c1.val = queue.val ++ ts.val := (q1 c1).mpr v1
              exact (show c1 = queue' from Slice.val_inj (by simpa [queue'] using cv)) ▸ rfl
            rw [iterate_step (x := (queue, seen, i)) (x' := (queue', seen', j))
              (recursive_visit_ok_body here lt jv eq mem e pushSeen extend)]
            rw [show Walk s name1 queue.val seen.val i.val =
                Walk s name1 (queue.val ++ ts.val) (seen.val ++ [queue.val[i.val]]) j.val from by
              rw [jv]
              exact walk_visit lt eq mem declared]
            refine ih queue' seen' j ⟨by dsimp [queue', j]; exact Nat.le_trans (Nat.succ_le_of_lt lt) (by rw [List.length_append]; exact Nat.le_add_right _ _), ?_, ?_, ?_, ?_, ?_⟩ (by dsimp [j]; omega)
            · simp only [seen', List.mem_append, List.mem_singleton, not_or]
              exact ⟨noSeen, fun h => eq h.symm⟩
            · rw [show queue'.val.take j.val = queue.val.take i.val ++ [queue.val[i.val]] from by
                dsimp [queue', j]
                rw [List.take_append_of_le (by omega)]
                rw [List.take_succ_getElem lt]
                simp]
              intro h
              rcases List.mem_append.mp h with h | h
              · exact noQueue h
              · simp only [List.mem_singleton] at h
                exact eq h.symm
            · exact List.nodup_append.mpr ⟨nodup, by simp, by
                intro a ha b hb
                simp only [List.mem_singleton] at hb
                subst hb
                exact fun same => mem (same ▸ ha)⟩
            · intro x hx
              rw [List.mem_append] at hx
              rcases hx with hx | hx
              · exact wit x hx
              · simp only [List.mem_singleton] at hx
                subst hx
                exact DirectTargets.message declared
            · have msgf := DirectTargets.message declared
              have count' : seen.val.length + 1 ≤ s.messages.val.length := by
                have nd : (seen.val ++ [queue.val[i.val]]).Nodup :=
                  List.nodup_append.mpr ⟨nodup, by simp, by
                    intro a ha b hb
                    simp only [List.mem_singleton] at hb
                    subst hb
                    exact fun same => mem (same ▸ ha)⟩
                have wt : ∀ x ∈ seen.val ++ [queue.val[i.val]],
                    ∃ m ∈ s.messages.val, m.name = x := by
                  intro x hx
                  rw [List.mem_append] at hx
                  rcases hx with hx | hx
                  · exact wit x hx
                  · simp only [List.mem_singleton] at hx
                    subst hx
                    exact msgf
                simpa using nodup_length_le nd wt
              have eqn : s.messages.val.length - (seen.val.length + 1) + 1 =
                  s.messages.val.length - seen.val.length := by omega
              rw [show (⟨seen.val ++ [queue.val[i.val]], _⟩ : Vec Text).val.length =
                  seen.val.length + 1 from by simp only [List.length_append, List.length_singleton]]
              rw [show (⟨queue.val ++ ts.val, _⟩ : Vec Text).val.length =
                  queue.val.length + ts.val.length from by simp only [List.length_append]]
              rw [eqn]
              have split : (s.messages.val.length - seen.val.length) * 4096 + 4096 =
                  (s.messages.val.length - seen.val.length + 1) * 4096 := by
                rw [show s.messages.val.length - seen.val.length + 1 =
                    (s.messages.val.length - seen.val.length) + 1 from by omega,
                  Nat.add_mul, Nat.one_mul]
              have step : queue.val.length + ts.val.length +
                    (s.messages.val.length - seen.val.length) * 4096 ≤
                  queue.val.length + ((s.messages.val.length - seen.val.length) * 4096 + 4096) := by
                have one := Nat.add_le_add_right short ((s.messages.val.length - seen.val.length) * 4096)
                omega
              rw [split] at step
              exact Nat.lt_of_le_of_lt step room
          | Err err =>
            cases v
            have bad : DirectTargets s queue.val[i.val] (.Err err) := (q _).mpr rfl
            rw [iterate_done (recursive_visit_err_body here lt eq mem e pushSeen)]
            exact (ret rfl).same (walk_fail lt eq mem bad)
    · have over : queue.val.length ≤ i.val := by omega
      have take : queue.val.take i.val = queue.val := List.take_of_length_le over
      rw [iterate_done (recursive_finish_body over)]
      rw [show Walk s name1 queue.val seen.val i.val = (fun o => o = .Ok false) from by
        funext o
        apply propext
        exact walk_finish over noSeen (by rw [← take]; exact noQueue) o]
      exact ret rfl

set_option maxRecDepth 4096 in
theorem is_recursive_gives (s : Schema) (name1 : Text)
    (few : s.messages.val.length ≤ 1099511627776)
    (small : ∀ m ∈ s.messages.val, m.fields.val.length ≤ 4096) :
    Gives Eq (descriptor.field_guards.is_recursive s name1)
      (fun o =>
        (∃ ts, DirectTargets s name1 (.Ok ts) ∧ Walk s name1 ts.val [] 0 o) ∨
        (∃ e, DirectTargets s name1 (.Err e) ∧ o = .Err e)) := by
  unfold descriptor.field_guards.is_recursive
  obtain ⟨c, b, e, v, q⟩ := direct_targets_gives s name1
  rw [e]
  cases c with
  | Ok ts =>
    cases v
    have declared : DirectTargets s name1 (.Ok ts) := (q _).mpr rfl
    have tsLen : ts.val.length ≤ 4096 := by
      rcases declared with ⟨message, first, go⟩ | ⟨noneFirst, same⟩
      · have len := targets_length ts go
        have ms := FirstMatch.mem first
        have := small message ms
        have bound : ts.val.length ≤ message.fields.val.length := by simpa using len
        omega
      · cases same
    have inv : SearchInv s name1 ts (alloc.vec.Vec.new Text) ⟨0, by decide⟩ := by
      unfold SearchInv
      refine ⟨by simp, by simp, by simp, by simp, by simp, ?_⟩
      have big : (4096 : Nat) + (1099511627776 + 1) * 4096 < UScalarTy.Usize.size := by decide
      omega
    have start : ∀ i : Std.Usize, SearchInv s name1 ts (alloc.vec.Vec.new Text) i →
        Gives Eq (descriptor.field_guards.is_recursive_loop s name1 ts (alloc.vec.Vec.new Text) i)
          (Walk s name1 ts.val [] i.val) := by
      intro i h
      exact recursive_scan s name1 (UScalarTy.Usize.size - i.val) ts _ i few small h
        (Nat.add_sub_of_le (Nat.le_of_lt i.bound))
    refine (start ⟨0, by decide⟩ inv).same fun o => ⟨?_, ?_⟩
    · rintro (⟨ts', first, walk⟩ | ⟨err, first, h⟩)
      · cases DirectTargets.unique first declared
        exact walk
      · cases DirectTargets.unique first declared
    · exact fun h => Or.inl ⟨ts, declared, h⟩
  | Err err =>
    cases v
    have bad : DirectTargets s name1 (.Err err) := (q _).mpr rfl
    refine ⟨_, _, rfl, rfl, fun o => ⟨?_, ?_⟩⟩
    · rintro (⟨ts', first, walk⟩ | ⟨e', first, h⟩)
      · have same := DirectTargets.unique first bad
        cases same
      · have same := DirectTargets.unique first bad
        cases same
        exact h
    · intro h
      rw [h]
      exact Or.inr ⟨err, bad, rfl⟩

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.append_gives
#print axioms AuthzProof.SchemaRules.varint_turn
#print axioms AuthzProof.SchemaRules.behaviors_gives
#print axioms AuthzProof.SchemaRules.has_behavior_gives
#print axioms AuthzProof.SchemaRules.output_only_gives
#print axioms AuthzProof.SchemaRules.identifier_gives
#print axioms AuthzProof.SchemaRules.field_authz_gives
#print axioms AuthzProof.SchemaRules.permission_for_gives
#print axioms AuthzProof.SchemaRules.unpack_gives
#print axioms AuthzProof.SchemaRules.direct_targets_gives
#print axioms AuthzProof.SchemaRules.is_recursive_gives
