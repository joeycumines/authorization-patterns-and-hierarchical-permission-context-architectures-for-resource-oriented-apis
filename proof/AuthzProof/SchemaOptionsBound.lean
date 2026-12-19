module
public import AuthzProof.SchemaTotalBound

/-! Standalone options-record byte bounds over the fresh translation
    (`Generated.lean`), importing only `AuthzProof.SchemaTotalBound`.

    Every merged option record satisfies `allCost opts.fields.val ≤ allBytes parent.fields.val`,
    which strictly subsumes `RecordBounded L opts` and `allBytes opts.fields.val ≤ L`. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaOptionsBound
open AuthzProof.ShapeBound
open AuthzProof.SchemaTotalBound

theorem wire_value_clone_id (v : wire.Value) :
    wire.Value.Insts.CoreCloneClone.clone v = .ok v := by
  cases v with
  | Varint _ | Fixed64 _ | Start | End | Fixed32 _ => rfl
  | Bytes b =>
    unfold wire.Value.Insts.CoreCloneClone.clone
    have hc : alloc.vec.CloneVec.clone core.clone.CloneU8 b = .ok b :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun _ _ => rfl)
    simp only [hc, bind_ok]

theorem wire_field_clone_id (f : wire.Field) :
    wire.Field.Insts.CoreCloneClone.clone f = .ok f := by
  cases f with
  | mk num val =>
    unfold wire.Field.Insts.CoreCloneClone.clone
    simp only [wire_value_clone_id, bind_ok]
    rfl

theorem clonesTo_unique {α : Type} {inst : core.clone.Clone α}
    {xs ys zs : List α}
    (h1 : alloc.vec.ClonesTo inst xs ys) (h2 : alloc.vec.ClonesTo inst xs zs) :
    ys = zs := by
  induction h1 generalizing zs with
  | nil => cases h2; rfl
  | cons hx _ ih =>
    cases h2 with
    | cons hy hrest =>
      rw [hx] at hy
      cases hy
      rw [ih hrest]

theorem extend_wire_fields_eq {v out : alloc.vec.Vec wire.Field} {s : Slice wire.Field}
    (h : alloc.vec.Vec.extend_from_slice wire.Field.Insts.CoreCloneClone v s = .ok out) :
    out.val = v.val ++ s.val := by
  obtain ⟨_, ys, hclones, hout⟩ := alloc.vec.Vec.extend_from_slice_eq_ok_iff.mp h
  have hself : alloc.vec.ClonesTo wire.Field.Insts.CoreCloneClone s.val s.val :=
    alloc.vec.ClonesTo.self_iff.mpr (fun x _ => wire_field_clone_id x)
  have heq : ys = s.val := clonesTo_unique hclones hself
  rw [hout, heq]

/-- Every field in `Record.merged self num` is paid for by the payload bytes
    of `self`'s matching occurrences. -/
theorem record_merged_allCost_le {self out : descriptor.record.Record} {num : Std.U32}
    (h : descriptor.record.Record.merged self num = .ok (.Ok out)) :
    allCost out.fields.val ≤ allBytes self.fields.val := by
  unfold descriptor.record.Record.merged descriptor.record.Record.merged_loop at h
  simp only [alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok] at h
  have all : ∀ (r : core.result.Result descriptor.record.Record descriptor.RegistrationError),
      loop (fun (iter1, acc) => descriptor.record.Record.merged_loop.body num iter1 acc)
        (⟨self.fields.val⟩, alloc.vec.Vec.new wire.Field) = .ok r →
      ∀ m, r = .Ok m → allCost m.fields.val ≤ allBytes self.fields.val := by
    intro r hr
    refine loop_invariant
      (body := fun (iter1, acc) => descriptor.record.Record.merged_loop.body num iter1 acc)
      (I := fun s => allCost s.2.val + allBytes s.1.remaining ≤ allBytes self.fields.val)
      (Q := fun r => ∀ m, r = .Ok m → allCost m.fields.val ≤ allBytes self.fields.val)
      ?_ ?_ (by simp [allCost, alloc.vec.Vec.new]) hr
    · rintro ⟨⟨xs⟩, acc⟩ ⟨⟨xs'⟩, acc'⟩ hinv hb
      unfold descriptor.record.Record.merged_loop.body at hb
      cases xs with
      | nil => simp [core.slice.iter.IteratorSliceIter.next_nil] at hb
      | cons f fs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨b, _, hb⟩ := bind_ok_iff.mp hb
        cases b with
        | false =>
          have ht := ControlFlow.cont.inj (Result.ok.inj hb)
          have hx : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
            congrArg Prod.fst ht
          have ha : acc = acc' := congrArg Prod.snd ht
          cases hx; subst ha
          simp only [allBytes_cons] at hinv
          change allCost acc.val + allBytes xs' ≤ allBytes self.fields.val
          omega
        | true =>
          obtain ⟨rb, hrb, hb⟩ := bind_ok_iff.mp hb
          cases rb with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
          | Ok bs =>
            have ⟨v, hfv, hvb⟩ := record_bytes_eq hrb
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨rr, hrr, hb⟩ := bind_ok_iff.mp hb
            cases rr with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
            | Ok sub =>
              have hsub := (record_parse_bound hrr).2
              simp only [core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.deref_eq,
                bind_ok] at hb
              obtain ⟨acc1, hext, hb⟩ := bind_ok_iff.mp hb
              have ht := ControlFlow.cont.inj (Result.ok.inj hb)
              have hx : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
                congrArg Prod.fst ht
              have ha : acc1 = acc' := congrArg Prod.snd ht
              cases hx; subst ha
              have heq := extend_wire_fields_eq hext
              simp only [allBytes_cons, fieldBytes, hfv, hvb] at hinv
              change allCost acc1.val + allBytes xs' ≤ allBytes self.fields.val
              rw [heq, allCost_append]
              omega
    · rintro ⟨⟨xs⟩, acc⟩ res hinv hb m heq
      unfold descriptor.record.Record.merged_loop.body at hb
      cases xs with
      | nil =>
        simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
        have hdone := ControlFlow.done.inj (Result.ok.inj hb)
        have : ({ fields := acc } : descriptor.record.Record) = m :=
          core.result.Result.Ok.inj (hdone.trans heq)
        subst this
        simp only [allBytes_nil, Nat.add_zero] at hinv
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
            rw [← hb] at heq; cases heq
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨rr, _, hb⟩ := bind_ok_iff.mp hb
            cases rr with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
              rw [← hb] at heq; cases heq
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.deref_eq,
                bind_ok] at hb
              obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
              cases hb
  exact all (.Ok out) h out rfl

theorem record_messages_allCost_le {self : descriptor.record.Record} {num : Std.U32}
    {out : alloc.vec.Vec descriptor.record.Record}
    (h : descriptor.record.Record.messages self num = .ok (.Ok out)) :
    ∀ m ∈ out.val, allCost m.fields.val ≤ allBytes self.fields.val := by
  unfold descriptor.record.Record.messages descriptor.record.Record.messages_loop at h
  simp only [alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok] at h
  have all : ∀ (r : core.result.Result (alloc.vec.Vec descriptor.record.Record)
      descriptor.RegistrationError),
      loop (fun (iter1, records1) => descriptor.record.Record.messages_loop.body num iter1 records1)
        (⟨self.fields.val⟩, alloc.vec.Vec.new descriptor.record.Record) = .ok r →
      ∀ ms, r = .Ok ms → ∀ m ∈ ms.val, allCost m.fields.val ≤ allBytes self.fields.val := by
    intro r hr
    refine loop_invariant
      (body := fun (iter1, records1) => descriptor.record.Record.messages_loop.body num iter1 records1)
      (I := fun s => (∀ x ∈ s.1.remaining, x ∈ self.fields.val) ∧
        ∀ m ∈ s.2.val, allCost m.fields.val ≤ allBytes self.fields.val)
      (Q := fun r => ∀ ms, r = .Ok ms → ∀ m ∈ ms.val, allCost m.fields.val ≤ allBytes self.fields.val)
      ?_ ?_ ⟨fun _ hx => hx, by simp [alloc.vec.Vec.new]⟩ hr
    · rintro ⟨⟨xs⟩, recs⟩ ⟨⟨xs'⟩, recs'⟩ ⟨hsub_xs, hinv⟩ hb
      unfold descriptor.record.Record.messages_loop.body at hb
      cases xs with
      | nil => simp [core.slice.iter.IteratorSliceIter.next_nil] at hb
      | cons f fs =>
        simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at hb
        obtain ⟨b, _, hb⟩ := bind_ok_iff.mp hb
        cases b with
        | false =>
          have ht := ControlFlow.cont.inj (Result.ok.inj hb)
          have hx : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
            congrArg Prod.fst ht
          have hr' : recs = recs' := congrArg Prod.snd ht
          cases hx; subst hr'
          exact ⟨fun x hx => hsub_xs x (List.mem_cons_of_mem _ hx), hinv⟩
        | true =>
          obtain ⟨rb, hrb, hb⟩ := bind_ok_iff.mp hb
          cases rb with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hb
          | Ok bs =>
            have ⟨v, hfv, hvb⟩ := record_bytes_eq hrb
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨rr, hrr, hb⟩ := bind_ok_iff.mp hb
            cases rr with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
            | Ok val =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨recs1, hpush, hb⟩ := bind_ok_iff.mp hb
              have ht := ControlFlow.cont.inj (Result.ok.inj hb)
              have hx : ({ remaining := fs } : core.slice.iter.Iter wire.Field) = ⟨xs'⟩ :=
                congrArg Prod.fst ht
              have hr' : recs1 = recs' := congrArg Prod.snd ht
              cases hx; subst hr'
              refine ⟨fun x hx => hsub_xs x (List.mem_cons_of_mem _ hx), ?_⟩
              intro m hm
              rw [alloc.vec.Vec.push_eq_ok_iff.mp hpush, List.mem_append, List.mem_singleton] at hm
              rcases hm with old | rfl
              · exact hinv m old
              · have hsub := (record_parse_bound hrr).2
                have hmem_f : f ∈ self.fields.val := hsub_xs f List.mem_cons_self
                have hf_le := fieldBytes_le_allBytes hmem_f
                simp only [fieldBytes, hfv, hvb] at hf_le
                exact Nat.le_trans hsub hf_le
    · rintro ⟨⟨xs⟩, recs⟩ res ⟨_, hinv⟩ hb ms heq
      unfold descriptor.record.Record.messages_loop.body at hb
      cases xs with
      | nil =>
        simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at hb
        have hdone := ControlFlow.done.inj (Result.ok.inj hb)
        have : recs = ms := core.result.Result.Ok.inj (hdone.trans heq)
        subst this; exact hinv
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
            rw [← hb] at heq; cases heq
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
            obtain ⟨rr, _, hb⟩ := bind_ok_iff.mp hb
            cases rr with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hb
              rw [← hb] at heq; cases heq
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
              obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
              cases hb
  exact all (.Ok out) h out rfl

#print axioms wire_field_clone_id
#print axioms record_merged_allCost_le
#print axioms record_messages_allCost_le

end AuthzProof.SchemaOptionsBound
