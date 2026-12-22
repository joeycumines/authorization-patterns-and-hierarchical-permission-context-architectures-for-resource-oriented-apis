module
public import AuthzProof.ShapeBound
public import AuthzProof.DescriptorFrames

/-! Standalone schema size and options bounds derived directly from raw
    descriptor bytes on the fresh translation (`Generated.lean`).

    Key accounting identity:
    - Every decoded `wire.Field` consumes at least `1 + fieldBytes f` bytes
      of input (and every `.Bytes b` field consumes at least `2 + b.val.length`
      bytes: ≥1 tag byte + ≥1 length byte + payload).
    - Consequently, `Record.parse input = .ok (.Ok r)` implies
      `r.fields.val.length + allBytes r.fields.val ≤ input.val.length`
      and `input.val.length ≤ 16777216`.
    - Nesting consumes the payload budget of its enclosing message;
      `levelBudget` is the cost of all pending declarations. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaTotalBound
open AuthzProof.ShapeBound

def fieldBytes (f : wire.Field) : Nat :=
  match f.value with
  | .Bytes b => b.val.length
  | _ => 0

def allBytes (fields : List wire.Field) : Nat :=
  (fields.map fieldBytes).sum

/-- Tighter byte budget per field: every field costs ≥1 tag byte, and every
    `.Bytes b` field costs ≥2 bytes (tag + length) plus payload bytes. -/
def fieldCost (f : wire.Field) : Nat :=
  match f.value with
  | .Bytes b => 2 + b.val.length
  | _ => 1

def allCost (fields : List wire.Field) : Nat :=
  (fields.map fieldCost).sum

theorem allBytes_nil : allBytes [] = 0 := rfl
theorem allCost_nil : allCost [] = 0 := rfl

theorem allBytes_cons (f : wire.Field) (fs : List wire.Field) :
    allBytes (f :: fs) = fieldBytes f + allBytes fs := rfl

theorem allCost_cons (f : wire.Field) (fs : List wire.Field) :
    allCost (f :: fs) = fieldCost f + allCost fs := rfl

theorem allBytes_append (a b : List wire.Field) :
    allBytes (a ++ b) = allBytes a + allBytes b := by
  simp [allBytes, List.map_append, List.sum_append]

theorem allCost_append (a b : List wire.Field) :
    allCost (a ++ b) = allCost a + allCost b := by
  simp [allCost, List.map_append, List.sum_append]

theorem fieldCost_ge_one_plus_bytes (f : wire.Field) :
    1 + fieldBytes f ≤ fieldCost f := by
  cases f with
  | mk _ v =>
    cases v <;> simp [fieldBytes, fieldCost] <;> omega

theorem len_add_allBytes_le_allCost (fs : List wire.Field) :
    fs.length + allBytes fs ≤ allCost fs := by
  induction fs with
  | nil => simp [allBytes, allCost]
  | cons f fs ih =>
    have hf := fieldCost_ge_one_plus_bytes f
    simp only [List.length_cons, allBytes_cons, allCost_cons]
    omega

theorem fieldBytes_le_allBytes {f : wire.Field} {fs : List wire.Field}
    (hmem : f ∈ fs) : fieldBytes f ≤ allBytes fs := by
  induction fs with
  | nil => cases hmem
  | cons x xs ih =>
    rw [allBytes_cons]
    rcases List.mem_cons.mp hmem with rfl | h
    · omega
    · have := ih h; omega

theorem allBytes_le_allCost (fs : List wire.Field) :
    allBytes fs ≤ allCost fs := by
  have := len_add_allBytes_le_allCost fs; omega

theorem len_le_allCost (fs : List wire.Field) :
    fs.length ≤ allCost fs := by
  have := len_add_allBytes_le_allCost fs; omega

theorem fieldBytes_eq_bytes {f : wire.Field} {b : Slice Std.U8}
    (h : f.value = .Bytes b) : fieldBytes f = b.val.length := by
  simp [fieldBytes, h]

theorem fieldCost_eq_bytes {f : wire.Field} {b : Slice Std.U8}
    (h : f.value = .Bytes b) : fieldCost f = 2 + b.val.length := by
  simp [fieldCost, h]

/-! ### Wire-level byte accounting -/

/-- The length-delimited case pays for *two* nonempty varints, even
    for an empty child. This extra byte pays for a message declaration. -/
private theorem payload_cost {xs tag size value} (num : Std.U32)
    (p : Field.Payload xs tag (.Ok (size,value))) :
    fieldCost ⟨num,value⟩ ≤ size + 1 := by
  cases p with
  | bytes spelling _ eq =>
    have := (spelling.consumption (by decide)).1
    simp only [fieldCost,eq,List.length_take]
    omega
  | _ => simp [fieldCost]

theorem wire_field_cost_and_width {xs width f} (part : Field.Meaning xs (.Ok (width, f))) :
    fieldCost f ≤ width.val ∧ width.val ≤ xs.length := by
  refine ⟨?_,part.consumption.2⟩
  cases part with
  | success word _ p len _ =>
    apply Nat.le_trans (payload_cost _ p)
    have := (word.consumption (by decide)).1
    omega

private theorem suffix_cost {frame xs stack answer} (h : Frame.Suffix frame xs stack answer) :
    match answer with
    | .Ok fields => allCost fields ≤ xs.length
    | .Err _ => True := by
  induction h with
  | complete => exact Nat.le_refl _
  | unterminated | malformed | rejected => trivial
  | @more xs width field stack after answer part _ _ ih =>
    cases answer with
    | Err _ => trivial
    | Ok fields =>
      change allCost (field :: fields) ≤ xs.length
      have head := wire_field_cost_and_width part
      change allCost fields ≤ (xs.drop width.val).length at ih
      rw [List.length_drop] at ih
      rw [allCost_cons]
      omega

theorem wire_decode_bound {input : Slice Std.U8} {frame : wire.Frame}
    {fields : alloc.vec.Vec wire.Field}
    (h : wire.decode input frame = .ok (.Ok fields)) :
    input.val.length ≤ Frame.limit frame ∧ allCost fields.val ≤ input.val.length := by
  cases (Frame.exact_result ..).mp h with
  | decoded fits reads => exact ⟨fits,suffix_cost reads⟩


theorem record_parse_bound {input : Slice Std.U8} {r : descriptor.record.Record}
    (h : descriptor.record.Record.parse input = .ok (.Ok r)) :
    input.val.length ≤ 16777216 ∧ allCost r.fields.val ≤ input.val.length := by
  unfold descriptor.record.Record.parse at h
  obtain ⟨res, hres, h⟩ := bind_ok_iff.mp h
  cases res with
  | Err e => cases e <;> cases h
  | Ok fs =>
    cases h
    exact wire_decode_bound hres

#print axioms record_parse_bound

/-! ### Field-number partitioned cost and schema message/field count bounds -/

def fieldCostAt (num : Std.U32) (f : wire.Field) : Nat :=
  if f.number = num then fieldCost f else 0

def allCostAt (num : Std.U32) (fs : List wire.Field) : Nat :=
  (fs.map (fieldCostAt num)).sum

theorem allCostAt_nil (num : Std.U32) : allCostAt num [] = 0 := rfl

theorem allCostAt_cons (num : Std.U32) (f : wire.Field) (fs : List wire.Field) :
    allCostAt num (f :: fs) = fieldCostAt num f + allCostAt num fs := rfl

theorem allCostAt_le_allCost (num : Std.U32) (fs : List wire.Field) :
    allCostAt num fs ≤ allCost fs := by
  induction fs with
  | nil => simp [allCostAt, allCost]
  | cons f fs ih =>
    rw [allCostAt_cons, allCost_cons]
    unfold fieldCostAt
    split <;> omega

theorem allCostAt_disjoint_add {a b : Std.U32} (hne : a ≠ b) (fs : List wire.Field) :
    allCostAt a fs + allCostAt b fs ≤ allCost fs := by
  induction fs with
  | nil => simp [allCostAt, allCost]
  | cons f fs ih =>
    rw [allCostAt_cons, allCostAt_cons, allCost_cons]
    unfold fieldCostAt
    by_cases ha : f.number = a
    · have hb : f.number ≠ b := fun h => hne (ha.symm.trans h)
      rw [ite_eq_left ha, ite_eq_right hb]; omega
    · by_cases hb : f.number = b
      · rw [ite_eq_right ha, ite_eq_left hb]; omega
      · rw [ite_eq_right ha, ite_eq_right hb]; omega

theorem field_payload_true {field : wire.Field} {num : Std.U32}
    (h : descriptor.record.Field.payload field num = .ok true) :
    field.number = num ∧ ∃ b, field.value = .Bytes b := by
  unfold descriptor.record.Field.payload at h
  split at h
  · rename_i heq
    cases hv : field.value with
    | Bytes b => exact ⟨heq, b, rfl⟩
    | Varint _ | Fixed64 _ | Start | End | Fixed32 _ => simp [hv] at h
  · cases h

theorem record_bytes_eq {field : wire.Field} {b : Slice Std.U8}
    (h : descriptor.record.bytes field = .ok (.Ok b)) :
    ∃ v : alloc.vec.Vec Std.U8, field.value = .Bytes v ∧ v = b := by
  unfold descriptor.record.bytes at h
  cases hv : field.value with
  | Bytes v =>
    simp only [hv, alloc.vec.Vec.deref_eq] at h
    exact ⟨v, rfl, core.result.Result.Ok.inj (Result.ok.inj h)⟩
  | Varint _ | Fixed64 _ | Start | End | Fixed32 _ => simp [hv] at h

theorem record_messages_count {self : descriptor.record.Record} {num : Std.U32}
    {out : alloc.vec.Vec descriptor.record.Record}
    (h : descriptor.record.Record.messages self num = .ok (.Ok out)) :
    out.val.length ≤ allCostAt num self.fields.val := by
  unfold descriptor.record.Record.messages descriptor.record.Record.messages_loop at h
  simp only [alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok] at h
  have all : ∀ (r : core.result.Result (alloc.vec.Vec descriptor.record.Record) descriptor.RegistrationError),
      loop (fun (iter1, records1) => descriptor.record.Record.messages_loop.body num iter1 records1)
        (⟨self.fields.val⟩, alloc.vec.Vec.new descriptor.record.Record) = .ok r →
      ∀ ms, r = .Ok ms → ms.val.length ≤ allCostAt num self.fields.val := by
    intro r hr
    refine loop_invariant
      (body := fun (iter1, records1) => descriptor.record.Record.messages_loop.body num iter1 records1)
      (I := fun s => s.2.val.length + allCostAt num s.1.remaining ≤ allCostAt num self.fields.val)
      (Q := fun r => ∀ ms, r = .Ok ms → ms.val.length ≤ allCostAt num self.fields.val)
      ?_ ?_ (by simp [alloc.vec.Vec.new]) hr
    · rintro ⟨⟨xs⟩, recs⟩ ⟨⟨xs'⟩, recs'⟩ hinv hb
      unfold descriptor.record.Record.messages_loop.body at hb
      cases xs with
      | nil => simp [core.slice.iter.IteratorSliceIter.next_nil] at hb
      | cons f fs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨b, hb_pay, hb⟩ := bind_ok_iff.mp hb
        cases b with
        | false =>
          have htuple := ControlFlow.cont.inj (Result.ok.inj hb)
          have hx_eq : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
            congrArg Prod.fst htuple
          have hr_eq : recs = recs' := congrArg Prod.snd htuple
          cases hx_eq; subst hr_eq
          simp only [allCostAt_cons] at hinv
          change recs.val.length + allCostAt num xs' ≤ allCostAt num self.fields.val
          omega
        | true =>
          have ⟨hnum, _, _⟩ := field_payload_true hb_pay
          obtain ⟨rb, hrb, hb⟩ := bind_ok_iff.mp hb
          cases rb with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
          | Ok bs =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨rr, _, hb⟩ := bind_ok_iff.mp hb
            cases rr with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
            | Ok val =>
              simp only [bind_ok] at hb
              obtain ⟨recs1, hpush, hb⟩ := bind_ok_iff.mp hb
              have htuple := ControlFlow.cont.inj (Result.ok.inj hb)
              have hx_eq : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
                congrArg Prod.fst htuple
              have hr_eq : recs1 = recs' := congrArg Prod.snd htuple
              cases hx_eq; subst hr_eq
              have hp : recs1.val = recs.val ++ [val] := alloc.vec.Vec.push_eq_ok_iff.mp hpush
              have hfc : 1 ≤ fieldCostAt num f := by
                simp only [fieldCostAt, hnum, ite_true]
                have := fieldCost_ge_one_plus_bytes f; omega
              simp only [allCostAt_cons] at hinv
              change recs1.val.length + allCostAt num xs' ≤ allCostAt num self.fields.val
              rw [hp, List.length_append, List.length_singleton]
              omega
    · rintro ⟨⟨xs⟩, recs⟩ res hinv hb ms heq
      unfold descriptor.record.Record.messages_loop.body at hb
      cases xs with
      | nil =>
        simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
        have hdone := ControlFlow.done.inj (Result.ok.inj hb)
        have : recs = ms := core.result.Result.Ok.inj (hdone.trans heq)
        subst this
        simp only [allCostAt_nil, Nat.add_zero] at hinv
        exact hinv
      | cons f fs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨b, _, hb⟩ := bind_ok_iff.mp hb
        cases b with
        | false => cases hb
        | true =>
          obtain ⟨rb, _, hb⟩ := bind_ok_iff.mp hb
          cases rb with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
            cases hb; cases heq
          | Ok bs =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨rr, _, hb⟩ := bind_ok_iff.mp hb
            cases rr with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
              cases hb; cases heq
            | Ok val =>
              simp only [bind_ok] at hb
              obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
              cases hb
  exact all (.Ok out) h out rfl

theorem columns_length_le {record : descriptor.record.Record}
    {features : descriptor.schema.fields.Features} {proto3 : Bool}
    {cols : alloc.vec.Vec descriptor.schema.Column}
    (h : descriptor.schema.fields.columns record features proto3 = .ok (.Ok cols)) :
    cols.val.length ≤ allCostAt (⟨2, by decide⟩ : Std.U32) record.fields.val := by
  unfold descriptor.schema.fields.columns at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h
  · obtain ⟨ro, _, h⟩ := bind_ok_iff.mp h
    cases ro with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok oneofs =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨rm, hrm, h⟩ := bind_ok_iff.mp h
      cases rm with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok decls =>
        have hdecls : decls.val.length ≤ allCostAt (⟨2, by decide⟩ : Std.U32) record.fields.val :=
          record_messages_count hrm
        simp only [alloc.vec.Vec.deref_eq,
          core.slice.Slice.iter, bind_ok] at h
        unfold descriptor.schema.fields.columns_loop at h
        have hcols : cols.val.length ≤ decls.val.length := by
          refine loop_invariant
            (body := fun (iter1, cs) =>
              descriptor.schema.fields.columns_loop.body features proto3 oneofs decls iter1 cs)
            (I := fun s => s.2.val.length + s.1.remaining.length ≤ decls.val.length)
            (Q := fun r => ∀ cs, r = .Ok cs → cs.val.length ≤ decls.val.length)
            ?_ ?_ (by simp [alloc.vec.Vec.new]) h cols rfl
          · rintro ⟨⟨xs⟩, cs⟩ ⟨⟨xs'⟩, cs'⟩ hinv hb
            unfold descriptor.schema.fields.columns_loop.body at hb
            cases xs with
            | nil => simp [core.slice.iter.IteratorSliceIter.next_nil] at hb
            | cons r rs =>
              simp only [core.slice.iter.IteratorSliceIter.next_cons, alloc.vec.Vec.deref_eq,
                bind_ok] at hb
              obtain ⟨rc, _, hb⟩ := bind_ok_iff.mp hb
              cases rc with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hb
              | Ok val =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                split at hb
                · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  obtain ⟨rsyn, _, hb⟩ := bind_ok_iff.mp hb
                  cases rsyn with
                  | Err _ =>
                    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at hb
                  | Ok _ =>
                    simp only [bind_ok] at hb
                    obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                    split at hb
                    · cases hb
                    · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                      split at hb
                      · cases hb
                      · obtain ⟨cs1, hpush, hb⟩ := bind_ok_iff.mp hb
                        have ht := ControlFlow.cont.inj (Result.ok.inj hb)
                        have hx : ({ remaining := rs } : core.slice.iter.Iter descriptor.record.Record) = ⟨xs'⟩ :=
                          congrArg Prod.fst ht
                        have hc : cs1 = cs' := congrArg Prod.snd ht
                        cases hx; subst hc
                        have hp := alloc.vec.Vec.push_eq_ok_iff.mp hpush
                        simp only [List.length_cons] at hinv
                        change cs1.val.length + xs'.length ≤ decls.val.length
                        rw [hp, List.length_append, List.length_singleton]; omega
                · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  split at hb
                  · cases hb
                  · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                    split at hb
                    · cases hb
                    · obtain ⟨cs1, hpush, hb⟩ := bind_ok_iff.mp hb
                      have ht := ControlFlow.cont.inj (Result.ok.inj hb)
                      have hx : ({ remaining := rs } : core.slice.iter.Iter descriptor.record.Record) = ⟨xs'⟩ :=
                        congrArg Prod.fst ht
                      have hc : cs1 = cs' := congrArg Prod.snd ht
                      cases hx; subst hc
                      have hp := alloc.vec.Vec.push_eq_ok_iff.mp hpush
                      simp only [List.length_cons] at hinv
                      change cs1.val.length + xs'.length ≤ decls.val.length
                      rw [hp, List.length_append, List.length_singleton]; omega
          · rintro ⟨⟨xs⟩, cs⟩ res hinv hb out heq
            unfold descriptor.schema.fields.columns_loop.body at hb
            cases xs with
            | nil =>
              simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
              have hdone := ControlFlow.done.inj (Result.ok.inj hb)
              have : cs = out := core.result.Result.Ok.inj (hdone.trans heq)
              subst this; simpa using hinv
            | cons r rs =>
              simp only [core.slice.iter.IteratorSliceIter.next_cons, alloc.vec.Vec.deref_eq,
                bind_ok] at hb
              obtain ⟨rc, _, hb⟩ := bind_ok_iff.mp hb
              cases rc with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hb
                cases hb; cases heq
              | Ok _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
                obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                split at hb
                · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  obtain ⟨rsyn, _, hb⟩ := bind_ok_iff.mp hb
                  cases rsyn with
                  | Err _ =>
                    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at hb
                    cases hb; cases heq
                  | Ok _ =>
                    simp only [bind_ok] at hb
                    obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                    split at hb
                    · cases hb; cases heq
                    · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                      split at hb
                      · cases hb; cases heq
                      · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb; cases hb
                · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                  split at hb
                  · cases hb; cases heq
                  · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
                    split at hb
                    · cases hb; cases heq
                    · obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb; cases hb
        exact Nat.le_trans hcols hdecls

def declBudget (d : descriptor.schema.fields.Declaration) : Nat :=
  1 + allCost d.record.fields.val

def levelBudget (level : List descriptor.schema.fields.Declaration) : Nat :=
  (level.map declBudget).sum

theorem levelBudget_nil : levelBudget [] = 0 := rfl
theorem levelBudget_cons (d : descriptor.schema.fields.Declaration)
    (ds : List descriptor.schema.fields.Declaration) :
    levelBudget (d :: ds) = declBudget d + levelBudget ds := rfl
theorem levelBudget_append (a b : List descriptor.schema.fields.Declaration) :
    levelBudget (a ++ b) = levelBudget a + levelBudget b := by
  simp [levelBudget, List.map_append, List.sum_append]


end AuthzProof.SchemaTotalBound
