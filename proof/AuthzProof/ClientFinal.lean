module
public import AuthzProof.ClientRemaining
public import AuthzProof.ContextExtraLaws
public import AuthzProof.ContextProjectComplete
public import AuthzProof.RequestTotalComplete

/-! Final universal client laws: complete offer branch matrix and
    totality, allowed-key step/totality/membership, receive classification
    and helper laws, usable-method loop totality, and representation
    invariants with exact next-state preservation. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof
open AuthzProof.RequestTotalLaws
namespace AuthzProof.ClientFinal

-- ---------------------------------------------------------------------------
-- Shared small helpers.

private theorem addOneOk (i : Std.Usize) (h : i.val + 1 < UScalarTy.Usize.size) :
    i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, h⟩ :=
  UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) h

private theorem textNe_eq (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      Result.ok (decide (a ≠ b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  have he := textEquality a b
  simp only [he, bind_ok]
  by_cases h : a = b <;> simp [h] <;> rfl

private theorem optTextClone (o : Option name.Text) :
    core.option.Option.clone name.Text.Insts.CoreCloneClone o = .ok o :=
  core.option.Option.clone_eq_self_iff.mpr (fun _ _ => textClone _)

private theorem bytesClone (v : alloc.vec.Vec Std.U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun _ _ => rfl)

private theorem sliceIsEmptyExact {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s = .ok (decide (s.val = [])) :=
  Primitives.slice_is_empty_exact s

private theorem nameIsRootExact (n : name.Name) :
    name.Name.is_root n = .ok (decide (n.segments.val = [])) :=
  nameIsRoot n

-- ---------------------------------------------------------------------------
-- Filled-item vectors: exact replication and totality.

private theorem filled_items_loop_runs
    (verdict : client.Verdict) (count : Std.Usize) :
    ∀ (remaining : Nat) (out : alloc.vec.Vec client.Verdict) (i : Std.Usize),
      i.val + remaining = count.val →
      out.val.length + remaining < UScalarTy.Usize.size →
      ∃ out' : alloc.vec.Vec client.Verdict,
        Runs (fun st : alloc.vec.Vec client.Verdict × Std.Usize =>
            client.filled_items_loop.body verdict count st.1 st.2)
          (out, i) (remaining + 1) (.ok out') ∧
        out'.val = out.val ++ List.replicate remaining verdict := by
  intro remaining
  induction remaining with
  | zero =>
    intro out i hsum hroom
    have hidx : ¬ (i < count) := by
      show ¬ i.val < count.val; omega
    have hstep : client.filled_items_loop.body verdict count out i = .ok (.done out) := by
      simp [client.filled_items_loop.body, hidx]
    refine ⟨out, .done hstep, ?_⟩
    simp
  | succ rem ih =>
    intro out i hsum hroom
    have hlt : i < count := by
      show i.val < count.val; omega
    have hiroom : i.val + 1 < UScalarTy.Usize.size := by
      have := count.bound; omega
    let i1 : Std.Usize := ⟨i.val + 1, hiroom⟩
    have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := addOneOk i hiroom
    have hpushroom : out.val.length + 1 < UScalarTy.Usize.size := by
      omega
    have hpush : alloc.vec.Vec.push out verdict =
        .ok ⟨out.val ++ [verdict], by simpa using hpushroom⟩ :=
      alloc.vec.Vec.push_of_lt out verdict hpushroom
    let out1 : alloc.vec.Vec client.Verdict :=
      ⟨out.val ++ [verdict], by simpa using hpushroom⟩
    have hpush' : alloc.vec.Vec.push out verdict = .ok out1 := hpush
    have hlenout1 : out1.val.length = out.val.length + 1 := by simp [out1]
    obtain ⟨out2, run2, hout2⟩ := ih out1 i1 (by simp [i1]; omega)
      (by omega)
    refine ⟨out2, ?_, ?_⟩
    · apply Runs.cont (x' := (out1, i1))
      · show client.filled_items_loop.body verdict count out i = .ok (.cont (out1, i1))
        have hi : i < count := hlt
        simp only [client.filled_items_loop.body, hi, ite_true, bind_ok, hpush', hadd]
      · exact run2
    · rw [hout2]
      simp [out1, List.append_assoc, List.replicate_succ]

theorem filled_items_exact (verdict : client.Verdict) (count : Std.Usize)
    (hbound : count.val < UScalarTy.Usize.size) :
    ∃ out, client.filled_items verdict count (⟨0, by decide⟩ : Std.Usize) = .ok out ∧
      out.val = List.replicate count.val verdict := by
  have hroom : (alloc.vec.Vec.new client.Verdict).val.length + count.val <
      UScalarTy.Usize.size := by
    simp [alloc.vec.Vec.new_val]
    exact hbound
  obtain ⟨out, run, hout⟩ := filled_items_loop_runs verdict count count.val
    (alloc.vec.Vec.new client.Verdict) (⟨0, by decide⟩ : Std.Usize)
    (by simp) hroom
  have hsteps : count.val + 1 ≤ LoopBound.steps
      ((alloc.vec.Vec.new client.Verdict, (⟨0, by decide⟩ : Std.Usize)) :
        alloc.vec.Vec client.Verdict × Std.Usize) := by
    change count.val + 1 ≤ UScalarTy.Usize.size - 0
    omega
  have hexec : client.filled_items_loop verdict count
      (alloc.vec.Vec.new client.Verdict) (⟨0, by decide⟩ : Std.Usize) = .ok out := by
    unfold client.filled_items_loop loop
    exact run.iterate_eq hsteps
  refine ⟨out, ?_, ?_⟩
  · exact hexec
  · simpa using hout

theorem filled_items_total (verdict : client.Verdict) (count : Std.Usize)
    (hbound : count.val < UScalarTy.Usize.size) :
    Total (client.filled_items verdict count (⟨0, by decide⟩ : Std.Usize)) := by
  obtain ⟨out, hout, _⟩ := filled_items_exact verdict count hbound
  exact ⟨out, hout⟩

-- ---------------------------------------------------------------------------
-- Method batch normalization and offer branch matrix.

private theorem batch_update_partial_self (batch : descriptor.Batch) :
    { batch with «partial» := batch.partial } = batch := by
  cases batch with
  | mk items parent hoisted p =>
    cases p <;> rfl

private theorem batch_update_partial_eq (batch : descriptor.Batch)
    (p : descriptor.PartialSuccess) (hp : batch.partial = p) :
    { batch with «partial» := p } = batch := by
  cases batch with
  | mk items parent hoisted q =>
    simp only at hp
    subst hp
    rfl

private theorem method_batch_none_self (m : descriptor.Method)
    (hd : m.disposition = .Requirements) (hb : m.batch = none) :
    { rpc := m.rpc, input := m.input, disposition := descriptor.Disposition.Requirements, effect := m.effect,
      requirements := m.requirements, address := m.address, batch := none,
      item_filter := m.item_filter, server_streaming := m.server_streaming,
      writer := m.writer } = m := by
  cases m with
  | mk rpc input disposition effect requirements address mbatch item_filter server_streaming writer =>
    simp only at hd hb
    subst hd
    subst hb
    rfl

private theorem method_batch_some_self (m : descriptor.Method)
    (batch : descriptor.Batch)
    (hd : m.disposition = .Requirements) (hb : m.batch = some batch) :
    { rpc := m.rpc, input := m.input, disposition := descriptor.Disposition.Requirements, effect := m.effect,
      requirements := m.requirements, address := m.address,
      batch := some { batch with «partial» := batch.partial },
      item_filter := m.item_filter, server_streaming := m.server_streaming,
      writer := m.writer } = m := by
  cases m with
  | mk rpc input disposition effect requirements address mbatch item_filter server_streaming writer =>
    simp only at hd hb
    subst hd
    subst hb
    rw [batch_update_partial_self batch]

/-- The batch match in `offer_with_aliases` produces the normalized batch and
    the `PartialSuccess::Always` flag. -/
theorem offer_batch_match_none (m : descriptor.Method) (hb : m.batch = none) :
    (match m.batch with
      | none => Result.ok ((none : Option descriptor.Batch), false)
      | some batch =>
          do
          let (ps, b1) ←
            match batch.partial with
            | descriptor.PartialSuccess.Never =>
                Result.ok (descriptor.PartialSuccess.Never, false)
            | descriptor.PartialSuccess.Always =>
                Result.ok (descriptor.PartialSuccess.Always, true)
            | descriptor.PartialSuccess.RequestSelected =>
                Result.ok (descriptor.PartialSuccess.RequestSelected, false)
          Result.ok (some { batch with «partial» := ps }, b1)) =
      Result.ok ((none : Option descriptor.Batch), false) := by
  simp [hb]

theorem offer_batch_match_some_never (m : descriptor.Method) (batch : descriptor.Batch)
    (hb : m.batch = some batch)
    (hp : batch.partial = descriptor.PartialSuccess.Never) :
    (match m.batch with
      | none => Result.ok ((none : Option descriptor.Batch), false)
      | some batch =>
          do
          let (ps, b1) ←
            match batch.partial with
            | descriptor.PartialSuccess.Never =>
                Result.ok (descriptor.PartialSuccess.Never, false)
            | descriptor.PartialSuccess.Always =>
                Result.ok (descriptor.PartialSuccess.Always, true)
            | descriptor.PartialSuccess.RequestSelected =>
                Result.ok (descriptor.PartialSuccess.RequestSelected, false)
          Result.ok (some { batch with «partial» := ps }, b1)) =
      Result.ok ((some { batch with «partial» := descriptor.PartialSuccess.Never }), false) := by
  simp [hb, hp]

theorem offer_batch_match_some_always (m : descriptor.Method) (batch : descriptor.Batch)
    (hb : m.batch = some batch)
    (hp : batch.partial = descriptor.PartialSuccess.Always) :
    (match m.batch with
      | none => Result.ok ((none : Option descriptor.Batch), false)
      | some batch =>
          do
          let (ps, b1) ←
            match batch.partial with
            | descriptor.PartialSuccess.Never =>
                Result.ok (descriptor.PartialSuccess.Never, false)
            | descriptor.PartialSuccess.Always =>
                Result.ok (descriptor.PartialSuccess.Always, true)
            | descriptor.PartialSuccess.RequestSelected =>
                Result.ok (descriptor.PartialSuccess.RequestSelected, false)
          Result.ok (some { batch with «partial» := ps }, b1)) =
      Result.ok ((some { batch with «partial» := descriptor.PartialSuccess.Always }), true) := by
  simp [hb, hp]

theorem offer_batch_match_some_request_selected (m : descriptor.Method)
    (batch : descriptor.Batch) (hb : m.batch = some batch)
    (hp : batch.partial = descriptor.PartialSuccess.RequestSelected) :
    (match m.batch with
      | none => Result.ok ((none : Option descriptor.Batch), false)
      | some batch =>
          do
          let (ps, b1) ←
            match batch.partial with
            | descriptor.PartialSuccess.Never =>
                Result.ok (descriptor.PartialSuccess.Never, false)
            | descriptor.PartialSuccess.Always =>
                Result.ok (descriptor.PartialSuccess.Always, true)
            | descriptor.PartialSuccess.RequestSelected =>
                Result.ok (descriptor.PartialSuccess.RequestSelected, false)
          Result.ok (some { batch with «partial» := ps }, b1)) =
      Result.ok ((some { batch with «partial» := descriptor.PartialSuccess.RequestSelected }), false) := by
  simp [hb, hp]

def BatchFlag (batchOpt : Option descriptor.Batch) (bp : Bool) : Prop :=
  match batchOpt with
  | none => bp = false
  | some batch =>
      match batch.partial with
      | descriptor.PartialSuccess.Never => bp = false
      | descriptor.PartialSuccess.Always => bp = true
      | descriptor.PartialSuccess.RequestSelected => bp = false

private theorem offer_prefix_requirements
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (_now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (_hinvalid : plan.invalid = false) :
    ∃ (o1 : Option descriptor.Batch) (bp : Bool),
      (match method.batch with
        | none => Result.ok ((none : Option descriptor.Batch), false)
        | some batch =>
            do
            let (ps, b1) ←
              match batch.partial with
              | descriptor.PartialSuccess.Never =>
                  Result.ok (descriptor.PartialSuccess.Never, false)
              | descriptor.PartialSuccess.Always =>
                  Result.ok (descriptor.PartialSuccess.Always, true)
              | descriptor.PartialSuccess.RequestSelected =>
                  Result.ok (descriptor.PartialSuccess.RequestSelected, false)
            Result.ok (some { batch with «partial» := ps }, b1)) = .ok (o1, bp) ∧
      { rpc := method.rpc, input := method.input, disposition := descriptor.Disposition.Requirements,
        effect := method.effect, requirements := method.requirements,
        address := method.address, batch := o1,
        item_filter := method.item_filter, server_streaming := method.server_streaming,
        writer := method.writer } = method := by
  cases method with
  | mk rpc input disposition effect requirements address mbatch item_filter server_streaming writer =>
    simp only at hdisp
    subst hdisp
    cases mbatch with
    | none =>
      refine ⟨none, false, ?_, ?_⟩
      · simp
      · rfl
    | some batch =>
      cases batch with
      | mk items parent hoisted p =>
        cases p with
        | Never =>
          refine ⟨some { items := items, parent := parent, hoisted := hoisted, «partial» := descriptor.PartialSuccess.Never }, false, ?_, ?_⟩
          · simp
          · rfl
        | Always =>
          refine ⟨some { items := items, parent := parent, hoisted := hoisted, «partial» := descriptor.PartialSuccess.Always }, true, ?_, ?_⟩
          · simp
          · rfl
        | RequestSelected =>
          refine ⟨some { items := items, parent := parent, hoisted := hoisted, «partial» := descriptor.PartialSuccess.RequestSelected }, false, ?_, ?_⟩
          · simp
          · rfl

private theorem offer_requirements_after_plan
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hdisp : method.disposition = .Requirements)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (batchOpt : Option descriptor.Batch) (bp : Bool)
    (hbatch : method.batch = batchOpt)
    (hbflag : BatchFlag batchOpt bp) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      (do
        let partial1 ← if plan.partial then Result.ok true else Result.ok bp
        if partial1 then
          let b1 ← alloc.vec.Vec.is_empty plan.operation
          let operation ←
            if b1 then Result.ok client.Verdict.Allow
            else
              let s1 := alloc.vec.Vec.deref plan.operation
              client.Client.evaluate_checks c method s1 ceiling now
          let b2 ← client.Verdict.Insts.CoreCmpPartialEqVerdict.eq
            operation client.Verdict.Defer
          if b2 then Result.ok (.Ok (.Atomic client.Verdict.Defer))
          else
            let b3 ← client.Verdict.Insts.CoreCmpPartialEqVerdict.eq
              operation client.Verdict.DenyPolicy
            if b3 then
              let i := alloc.vec.Vec.len plan.items
              let items ← client.filled_items operation i (⟨0, by decide⟩ : Std.Usize)
              Result.ok (.Ok (.Partial operation items))
            else
              let b4 ← client.Verdict.Insts.CoreCmpPartialEqVerdict.eq
                operation client.Verdict.DenyCeiling
              if b4 then
                let i := alloc.vec.Vec.len plan.items
                let items ← client.filled_items operation i (⟨0, by decide⟩ : Std.Usize)
                Result.ok (.Ok (.Partial operation items))
              else
                let b5 ← alloc.vec.Vec.is_empty plan.items
                if b5 then Result.ok (.Ok (.Atomic client.Verdict.Defer))
                else
                  let items ← client.Client.partial_item_verdicts c method plan operation ceiling now
                  Result.ok (.Ok (.Partial operation items))
        else
          let v ← client.Client.atomic_batch_verdict c method plan ceiling now
          Result.ok (.Ok (.Atomic v))) := by
  cases method with
  | mk rpc input disposition effect requirements address mbatch item_filter server_streaming writer =>
    simp only at hdisp hbatch
    subst hdisp
    unfold client.Client.offer_with_aliases
    simp only [AuthzProof.textAsBytes, bind_ok, alloc.vec.Vec.deref_eq, hlookup,
      havail, Primitives.branch_exact,
      hdeny, Bool.false_eq_true, ite_false, hbind, hinvalid]
    cases mbatch with
    | none =>
      subst batchOpt
      have hbp : bp = false := by simpa [BatchFlag] using hbflag
      simp only [hbp]
      simp only [Bool.false_eq_true, ite_false]
    | some batch =>
      subst batchOpt
      cases batch with
      | mk items parent hoisted p =>
        cases p with
        | Never =>
          have hbp : bp = false := by simpa [BatchFlag] using hbflag
          simp only [hbp]
          simp only [Bool.false_eq_true, ite_false]
        | Always =>
          have hbp : bp = true := by simpa [BatchFlag] using hbflag
          simp only [hbp]
        | RequestSelected =>
          have hbp : bp = false := by simpa [BatchFlag] using hbflag
          simp only [hbp]
          simp only [Bool.false_eq_true, ite_false]

private theorem partial_flag_true (b bp : Bool)
    (h : (if b then Result.ok true else Result.ok bp) = Result.ok true) :
    b = true ∨ (b = false ∧ bp = true) := by
  cases b with
  | true => exact Or.inl rfl
  | false =>
    right
    exact ⟨rfl, Result.ok.inj h⟩

private theorem partial_flag_false (b bp : Bool)
    (h : (if b then Result.ok true else Result.ok bp) = Result.ok false) :
    b = false ∧ bp = false := by
  cases b with
  | true => simp at h
  | false => exact ⟨rfl, Result.ok.inj h⟩

theorem offer_with_aliases_atomic_exact
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan) (v : client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hdisp : method.disposition = .Requirements)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (batchOpt : Option descriptor.Batch) (bp : Bool)
    (hbatch : method.batch = batchOpt)
    (hbflag : BatchFlag batchOpt bp)
    (hpartial : (if plan.partial then Result.ok true else Result.ok bp) = .ok false)
    (hv : client.Client.atomic_batch_verdict c method plan ceiling now = .ok v) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic v)) := by
  rw [offer_requirements_after_plan c call ceiling now aliases method plan
    hlookup havail hdeny hdisp hbind hinvalid batchOpt bp hbatch hbflag]
  obtain ⟨hpp, hbp⟩ := partial_flag_false plan.partial bp hpartial
  simp only [hpp]
  simp only [hbp]
  simp only [Bool.false_eq_true, ite_false, bind_ok, hv]

theorem offer_with_aliases_partial_operation_empty_items_exact
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hdisp : method.disposition = .Requirements)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (batchOpt : Option descriptor.Batch) (bp : Bool)
    (hbatch : method.batch = batchOpt)
    (hbflag : BatchFlag batchOpt bp)
    (hpartial : (if plan.partial then Result.ok true else Result.ok bp) = .ok true)
    (hempty : plan.operation.val = [])
    (hitems : alloc.vec.Vec.is_empty plan.items = .ok true) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  rw [offer_requirements_after_plan c call ceiling now aliases method plan
    hlookup havail hdeny hdisp hbind hinvalid batchOpt bp hbatch hbflag]
  have he : alloc.vec.Vec.is_empty plan.operation = .ok true := by
    simp [alloc.vec.Vec.is_empty, hempty]
  have h1 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .Defer = .ok false := rfl
  have h2 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .DenyPolicy = .ok false := rfl
  have h3 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .DenyCeiling = .ok false := rfl
  rcases partial_flag_true plan.partial bp hpartial with hpp | ⟨hpp, hbp⟩
  · simp only [hpp, ite_true, bind_ok, he, h1, h2, h3, Bool.false_eq_true, ite_false, hitems]
  · simp only [hpp, hbp, ite_false, bind_ok, ite_true, he, h1, h2, h3,
      Bool.false_eq_true, ite_false, hitems]

theorem offer_with_aliases_partial_operation_empty_success_exact
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (items : alloc.vec.Vec client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hdisp : method.disposition = .Requirements)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (batchOpt : Option descriptor.Batch) (bp : Bool)
    (hbatch : method.batch = batchOpt)
    (hbflag : BatchFlag batchOpt bp)
    (hpartial : (if plan.partial then Result.ok true else Result.ok bp) = .ok true)
    (hempty : plan.operation.val = [])
    (hni : alloc.vec.Vec.is_empty plan.items = .ok false)
    (hiv : client.Client.partial_item_verdicts c method plan client.Verdict.Allow ceiling now =
      .ok items) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Partial .Allow items)) := by
  rw [offer_requirements_after_plan c call ceiling now aliases method plan
    hlookup havail hdeny hdisp hbind hinvalid batchOpt bp hbatch hbflag]
  have he : alloc.vec.Vec.is_empty plan.operation = .ok true := by
    simp [alloc.vec.Vec.is_empty, hempty]
  have h1 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .Defer = .ok false := rfl
  have h2 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .DenyPolicy = .ok false := rfl
  have h3 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .DenyCeiling = .ok false := rfl
  rcases partial_flag_true plan.partial bp hpartial with hpp | ⟨hpp, hbp⟩
  · simp only [hpp, ite_true, bind_ok, he, h1, h2, h3, Bool.false_eq_true, ite_false, hni, hiv]
  · simp only [hpp, hbp, ite_false, bind_ok, ite_true, he, h1, h2, h3,
      Bool.false_eq_true, ite_false, hni, hiv]

theorem offer_with_aliases_partial_defer_exact
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan) (op : client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hdisp : method.disposition = .Requirements)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (batchOpt : Option descriptor.Batch) (bp : Bool)
    (hbatch : method.batch = batchOpt)
    (hbflag : BatchFlag batchOpt bp)
    (hpartial : (if plan.partial then Result.ok true else Result.ok bp) = .ok true)
    (hne : plan.operation.val ≠ [])
    (heval : client.Client.evaluate_checks c method
      (alloc.vec.Vec.deref plan.operation) ceiling now = .ok op)
    (hdefer : op = .Defer) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  rw [offer_requirements_after_plan c call ceiling now aliases method plan
    hlookup havail hdeny hdisp hbind hinvalid batchOpt bp hbatch hbflag]
  have hne' : alloc.vec.Vec.is_empty plan.operation = .ok false := by
    simp [alloc.vec.Vec.is_empty, hne]
  have hdeq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .Defer = .ok true := by
    subst hdefer; rfl
  rcases partial_flag_true plan.partial bp hpartial with hpp | ⟨hpp, hbp⟩
  · simp only [hpp]
    simp only [ite_true, bind_ok, hne', Bool.false_eq_true, ite_false, heval,
      hdeq, ite_true]
  · simp only [hpp]
    simp only [hbp]
    simp only [Bool.false_eq_true, ite_false, bind_ok, ite_true, hne',
      Bool.false_eq_true, ite_false, heval, hdeq, ite_true]

theorem offer_with_aliases_partial_deny_exact
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan) (op : client.Verdict)
    (items : alloc.vec.Vec client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hdisp : method.disposition = .Requirements)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (batchOpt : Option descriptor.Batch) (bp : Bool)
    (hbatch : method.batch = batchOpt)
    (hbflag : BatchFlag batchOpt bp)
    (hpartial : (if plan.partial then Result.ok true else Result.ok bp) = .ok true)
    (hne : plan.operation.val ≠ [])
    (heval : client.Client.evaluate_checks c method
      (alloc.vec.Vec.deref plan.operation) ceiling now = .ok op)
    (hop : op = .DenyPolicy ∨ op = .DenyCeiling)
    (hfilled : client.filled_items op (alloc.vec.Vec.len plan.items)
      (⟨0, by decide⟩ : Std.Usize) = .ok items) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Partial op items)) := by
  rw [offer_requirements_after_plan c call ceiling now aliases method plan
    hlookup havail hdeny hdisp hbind hinvalid batchOpt bp hbatch hbflag]
  have hne' : alloc.vec.Vec.is_empty plan.operation = .ok false := by
    simp [alloc.vec.Vec.is_empty, hne]
  rcases partial_flag_true plan.partial bp hpartial with hpp | ⟨hpp, hbp⟩
  · simp only [hpp]
    rcases hop with rfl | rfl
    · have h1 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyPolicy .Defer = .ok false := rfl
      have h2 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyPolicy .DenyPolicy = .ok true := rfl
      simp only [ite_true, bind_ok, hne', Bool.false_eq_true, ite_false, heval,
        h1, h2, ite_true, hfilled]
    · have h1 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyCeiling .Defer = .ok false := rfl
      have h2 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyCeiling .DenyPolicy = .ok false := rfl
      have h3 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyCeiling .DenyCeiling = .ok true := rfl
      simp only [ite_true, bind_ok, hne', Bool.false_eq_true, ite_false, heval,
        h1, h2, h3, ite_true, hfilled]
  · simp only [hpp]
    simp only [hbp]
    rcases hop with rfl | rfl
    · have h1 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyPolicy .Defer = .ok false := rfl
      have h2 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyPolicy .DenyPolicy = .ok true := rfl
      simp only [Bool.false_eq_true, ite_false, bind_ok, ite_true, hne',
        Bool.false_eq_true, ite_false, heval, h1, h2, ite_true, hfilled]
    · have h1 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyCeiling .Defer = .ok false := rfl
      have h2 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyCeiling .DenyPolicy = .ok false := rfl
      have h3 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyCeiling .DenyCeiling = .ok true := rfl
      simp only [Bool.false_eq_true, ite_false, bind_ok, ite_true, hne',
        Bool.false_eq_true, ite_false, heval, h1, h2, h3, ite_true, hfilled]

theorem offer_with_aliases_partial_items_defer_exact
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan) (op : client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hdisp : method.disposition = .Requirements)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (batchOpt : Option descriptor.Batch) (bp : Bool)
    (hbatch : method.batch = batchOpt)
    (hbflag : BatchFlag batchOpt bp)
    (hpartial : (if plan.partial then Result.ok true else Result.ok bp) = .ok true)
    (hne : plan.operation.val ≠ [])
    (heval : client.Client.evaluate_checks c method
      (alloc.vec.Vec.deref plan.operation) ceiling now = .ok op)
    (hnotdefer : op ≠ .Defer) (hnotdeny : op ≠ .DenyPolicy)
    (hnotceil : op ≠ .DenyCeiling)
    (hitems : plan.items.val = []) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  rw [offer_requirements_after_plan c call ceiling now aliases method plan
    hlookup havail hdeny hdisp hbind hinvalid batchOpt bp hbatch hbflag]
  have hne' : alloc.vec.Vec.is_empty plan.operation = .ok false := by
    simp [alloc.vec.Vec.is_empty, hne]
  have hi : alloc.vec.Vec.is_empty plan.items = .ok true := by
    simp [alloc.vec.Vec.is_empty, hitems]
  have hdeq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .Defer = .ok false := by
    cases op with
    | Defer => exact (hnotdefer rfl).elim
    | Allow => rfl
    | DenyPolicy => exact (hnotdeny rfl).elim
    | Conditional => rfl
    | Unloaded => rfl
    | DenyCeiling => exact (hnotceil rfl).elim
  have hpeq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .DenyPolicy = .ok false := by
    cases op with
    | Defer => exact (hnotdefer rfl).elim
    | Allow => rfl
    | DenyPolicy => exact (hnotdeny rfl).elim
    | Conditional => rfl
    | Unloaded => rfl
    | DenyCeiling => exact (hnotceil rfl).elim
  have hceq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .DenyCeiling = .ok false := by
    cases op with
    | Defer => exact (hnotdefer rfl).elim
    | Allow => rfl
    | DenyPolicy => exact (hnotdeny rfl).elim
    | Conditional => rfl
    | Unloaded => rfl
    | DenyCeiling => exact (hnotceil rfl).elim
  rcases partial_flag_true plan.partial bp hpartial with hpp | ⟨hpp, hbp⟩
  · simp only [hpp]
    simp only [ite_true, bind_ok, hne', Bool.false_eq_true, ite_false, heval,
      hdeq, hpeq, hceq, ite_false, hi, ite_true]
  · simp only [hpp]
    simp only [hbp]
    simp only [Bool.false_eq_true, ite_false, bind_ok, ite_true, hne',
      Bool.false_eq_true, ite_false, heval, hdeq, hpeq, hceq, ite_false, hi, ite_true]

theorem offer_with_aliases_partial_items_success_exact
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan) (op : client.Verdict)
    (items : alloc.vec.Vec client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hdisp : method.disposition = .Requirements)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (batchOpt : Option descriptor.Batch) (bp : Bool)
    (hbatch : method.batch = batchOpt)
    (hbflag : BatchFlag batchOpt bp)
    (hpartial : (if plan.partial then Result.ok true else Result.ok bp) = .ok true)
    (hne : plan.operation.val ≠ [])
    (heval : client.Client.evaluate_checks c method
      (alloc.vec.Vec.deref plan.operation) ceiling now = .ok op)
    (hnotdefer : op ≠ .Defer) (hnotdeny : op ≠ .DenyPolicy)
    (hnotceil : op ≠ .DenyCeiling)
    (hitems : plan.items.val ≠ [])
    (hitemVerdicts : client.Client.partial_item_verdicts c method plan op ceiling now =
      .ok items) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Partial op items)) := by
  rw [offer_requirements_after_plan c call ceiling now aliases method plan
    hlookup havail hdeny hdisp hbind hinvalid batchOpt bp hbatch hbflag]
  have hne' : alloc.vec.Vec.is_empty plan.operation = .ok false := by
    simp [alloc.vec.Vec.is_empty, hne]
  have hi : alloc.vec.Vec.is_empty plan.items = .ok false := by
    simp [alloc.vec.Vec.is_empty, hitems]
  have hdeq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .Defer = .ok false := by
    cases op with
    | Defer => exact (hnotdefer rfl).elim
    | Allow => rfl
    | DenyPolicy => exact (hnotdeny rfl).elim
    | Conditional => rfl
    | Unloaded => rfl
    | DenyCeiling => exact (hnotceil rfl).elim
  have hpeq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .DenyPolicy = .ok false := by
    cases op with
    | Defer => exact (hnotdefer rfl).elim
    | Allow => rfl
    | DenyPolicy => exact (hnotdeny rfl).elim
    | Conditional => rfl
    | Unloaded => rfl
    | DenyCeiling => exact (hnotceil rfl).elim
  have hceq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .DenyCeiling = .ok false := by
    cases op with
    | Defer => exact (hnotdefer rfl).elim
    | Allow => rfl
    | DenyPolicy => exact (hnotdeny rfl).elim
    | Conditional => rfl
    | Unloaded => rfl
    | DenyCeiling => exact (hnotceil rfl).elim
  rcases partial_flag_true plan.partial bp hpartial with hpp | ⟨hpp, hbp⟩
  · simp only [hpp]
    simp only [ite_true, bind_ok, hne', Bool.false_eq_true, ite_false, heval,
      hdeq, hpeq, hceq, ite_false, hi, hitemVerdicts]
  · simp only [hpp]
    simp only [hbp]
    simp only [Bool.false_eq_true, ite_false, bind_ok, ite_true, hne',
      Bool.false_eq_true, ite_false, heval, hdeq, hpeq, hceq, ite_false, hi, hitemVerdicts]

-- Specialized batch/plan cases: RequestSelected and Never are non-partial
-- unless the request itself selects partial handling; Always is partial.

theorem offer_with_aliases_none_atomic_exact
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan) (v : client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hdisp : method.disposition = .Requirements)
    (hbatch : method.batch = none)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (hplanpartial : plan.partial = false)
    (hv : client.Client.atomic_batch_verdict c method plan ceiling now = .ok v) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic v)) := by
  have hpartial : (if plan.partial then Result.ok true else Result.ok false) = .ok false := by
    rw [hplanpartial]; rfl
  exact offer_with_aliases_atomic_exact c call ceiling now aliases method plan v
    hlookup havail hdeny hdisp hbind hinvalid none false hbatch
    (by simp [BatchFlag]) hpartial hv

theorem offer_with_aliases_request_selected_atomic_exact
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (batch : descriptor.Batch)
    (plan : request.Plan) (v : client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hdisp : method.disposition = .Requirements)
    (hbatch : method.batch = some batch)
    (hbp : batch.partial = .RequestSelected)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (hplanpartial : plan.partial = false)
    (hv : client.Client.atomic_batch_verdict c method plan ceiling now = .ok v) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic v)) := by
  have hpartial : (if plan.partial then Result.ok true else Result.ok false) = .ok false := by
    rw [hplanpartial]; rfl
  exact offer_with_aliases_atomic_exact c call ceiling now aliases method plan v
    hlookup havail hdeny hdisp hbind hinvalid (some batch) false hbatch
    (by simp [BatchFlag, hbp]) hpartial hv

theorem offer_with_aliases_never_atomic_exact
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (batch : descriptor.Batch)
    (plan : request.Plan) (v : client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hdisp : method.disposition = .Requirements)
    (hbatch : method.batch = some batch)
    (hbp : batch.partial = .Never)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (hplanpartial : plan.partial = false)
    (hv : client.Client.atomic_batch_verdict c method plan ceiling now = .ok v) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic v)) := by
  have hpartial : (if plan.partial then Result.ok true else Result.ok false) = .ok false := by
    rw [hplanpartial]; rfl
  exact offer_with_aliases_atomic_exact c call ceiling now aliases method plan v
    hlookup havail hdeny hdisp hbind hinvalid (some batch) false hbatch
    (by simp [BatchFlag, hbp]) hpartial hv


-- ---------------------------------------------------------------------------
-- Allowed keys: helper loop totality, exact step characterization, membership,
-- order and no-extra laws.

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem slice_index_of_drop {α : Type} (s : Slice α) (i : Std.Usize)
    (x : α) (rest : List α) (hdrop : s.val.drop i.val = x :: rest) :
    Slice.index_usize s i = .ok x := by
  have hhead : s.val[i.val]? = some x := by
    rw [← List.head?_drop, hdrop]; rfl
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hhead
  exact Slice.index_usize_eq_ok_iff.mpr ⟨hlt, heq⟩

private theorem lookup_key_loop_runs (catalog : descriptor.Catalog) (key : name.Text) :
    ∀ (rest : List descriptor.Key) (i : Std.Usize),
      catalog.keys.val.drop i.val = rest →
      i.val + rest.length = catalog.keys.val.length →
      ∃ n o, n ≤ rest.length + 1 ∧
        Runs (fun j => client.lookup_key_loop.body catalog key j) i n (.ok o) := by
  intro rest
  induction rest with
  | nil =>
    intro i hdrop hlen
    have hnot : ¬ (i < Slice.len catalog.keys) := by
      have hle := List.drop_eq_nil_iff.mp hdrop
      show ¬ i.val < catalog.keys.val.length
      omega
    have hstep : client.lookup_key_loop.body catalog key i = .ok (.done none) := by
      simp only [client.lookup_key_loop.body, descriptor.Catalog.impl.keys,
        alloc.vec.Vec.deref_eq, hnot, ite_false, bind_ok]
    exact ⟨1, none, Nat.le_refl _, .done hstep⟩
  | cons k rest ih =>
    intro i hdrop hlen
    have hlt : i.val < catalog.keys.val.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hcond : i < Slice.len catalog.keys := hlt
    have hidx : Slice.index_usize catalog.keys i = .ok k :=
      slice_index_of_drop catalog.keys i k rest hdrop
    have hkey := textEquality k.permission.key key
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := catalog.keys.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hroom⟩
    have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := addOneOk i hroom
    have hdrop1 : catalog.keys.val.drop j.val = rest := by
      have := congrArg List.tail hdrop
      rw [List.tail_drop] at this
      simpa [j] using this
    have hlen1 : j.val + rest.length = catalog.keys.val.length := by
      simp only [List.length_cons] at hlen; simp [j]; omega
    by_cases same : k.permission.key = key
    · have hdec : decide (k.permission.key = key) = true := decide_eq_true same
      have hstep : client.lookup_key_loop.body catalog key i =
          .ok (.done (some k)) := by
        simp only [client.lookup_key_loop.body, descriptor.Catalog.impl.keys,
          alloc.vec.Vec.deref_eq, hcond, ite_true, hidx, hkey, hdec, bind_ok, ite_true]
      exact ⟨1, some k, Nat.succ_le_succ (Nat.zero_le _), .done hstep⟩
    · have hdec : decide (k.permission.key = key) = false := decide_eq_false same
      have hstep : client.lookup_key_loop.body catalog key i = .ok (.cont j) := by
        simp only [client.lookup_key_loop.body, descriptor.Catalog.impl.keys,
          alloc.vec.Vec.deref_eq, hcond, ite_true, hidx, hkey, hdec,
          Bool.false_eq_true, ite_false, bind_ok, hadd]
      obtain ⟨n, o, bound, run⟩ := ih j hdrop1 hlen1
      exact ⟨n + 1, o, Nat.succ_le_succ bound, .cont hstep run⟩

theorem lookup_key_total (catalog : descriptor.Catalog) (key : name.Text) :
    ∃ o, client.lookup_key catalog key = .ok o := by
  obtain ⟨n, o, bound, run⟩ := lookup_key_loop_runs catalog key
    catalog.keys.val (⟨0, by decide⟩ : Std.Usize) (by simp) (by simp)
  have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have hb : n ≤ catalog.keys.val.length + 1 := bound
    have := catalog.keys.bound
    omega
  have hexec : client.lookup_key_loop catalog key (⟨0, by decide⟩ : Std.Usize) =
      .ok o := by
    unfold client.lookup_key_loop loop
    exact run.iterate_eq hsteps
  exact ⟨o, by simpa [client.lookup_key] using hexec⟩

theorem target_patterns_total (catalog : descriptor.Catalog) (key : name.Text) :
    ∃ domain1, client.target_patterns catalog key = .ok domain1 := by
  obtain ⟨o, ho⟩ := lookup_key_total catalog key
  unfold client.target_patterns
  rw [ho]
  simp only [bind_ok]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some entry => exact ⟨_, rfl⟩

private theorem key_reaches_patterns_runs (domain1 : Slice domain.Pattern)
    (anchor : name.Name) :
    ∀ (rest : List domain.Pattern) (i : Std.Usize),
      domain1.val.drop i.val = rest →
      i.val + rest.length = domain1.val.length →
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (fun j => client.key_reaches_patterns_loop.body domain1 anchor j) i n (.ok b) ∧
        (b = true ↔ ∃ p ∈ rest, AuthzProof.Hierarchy.Reaches p anchor) := by
  intro rest
  induction rest with
  | nil =>
    intro i hdrop hlen
    have hnot : ¬ (i < Slice.len domain1) := by
      have hle := List.drop_eq_nil_iff.mp hdrop
      show ¬ i.val < domain1.val.length
      omega
    have hstep : client.key_reaches_patterns_loop.body domain1 anchor i = .ok (.done false) := by
      simp only [client.key_reaches_patterns_loop.body, hnot, ite_false]
    exact ⟨1, false, Nat.le_refl _, .done hstep, by simp⟩
  | cons p rest ih =>
    intro i hdrop hlen
    have hlt : i.val < domain1.val.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hcond : i < Slice.len domain1 := hlt
    have hidx : Slice.index_usize domain1 i = .ok p :=
      slice_index_of_drop domain1 i p rest hdrop
    obtain ⟨b, hb, hspec⟩ := AuthzProof.Hierarchy.pattern_reaches p anchor
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := domain1.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hroom⟩
    have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := addOneOk i hroom
    have hdrop1 : domain1.val.drop j.val = rest := by
      have := congrArg List.tail hdrop
      rw [List.tail_drop] at this
      simpa [j] using this
    have hlen1 : j.val + rest.length = domain1.val.length := by
      simp only [List.length_cons] at hlen; simp [j]; omega
    cases b with
    | true =>
      have hstep : client.key_reaches_patterns_loop.body domain1 anchor i = .ok (.done true) := by
        simp only [client.key_reaches_patterns_loop.body, hcond, ite_true, hidx, hb,
          bind_ok, ite_true]
      refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_⟩
      constructor
      · intro _; exact ⟨p, List.mem_cons_self, hspec.mp rfl⟩
      · intro _; rfl
    | false =>
      have hstep : client.key_reaches_patterns_loop.body domain1 anchor i = .ok (.cont j) := by
        simp only [client.key_reaches_patterns_loop.body, hcond, ite_true, hidx, hb,
          Bool.false_eq_true, ite_false, bind_ok, hadd]
      obtain ⟨n, b2, bound, run, spec⟩ := ih j hdrop1 hlen1
      refine ⟨n + 1, b2, Nat.succ_le_succ bound, .cont hstep run, ?_⟩
      constructor
      · intro hb2
        rcases spec.mp hb2 with ⟨q, hq, hqreach⟩
        exact ⟨q, List.mem_cons_of_mem _ hq, hqreach⟩
      · intro h
        rcases h with ⟨q, hq, hqreach⟩
        rcases List.mem_cons.mp hq with rfl | hqtail
        · have hbad : (false : Bool) = true := hspec.mpr hqreach
          cases hbad
        · exact spec.mpr ⟨q, hqtail, hqreach⟩

theorem key_reaches_patterns_exact (domain1 : Slice domain.Pattern)
    (anchor : name.Name) :
    ∃ b, client.key_reaches_patterns domain1 anchor = .ok b ∧
      (b = true ↔ ∃ p ∈ domain1.val, AuthzProof.Hierarchy.Reaches p anchor) := by
  obtain ⟨n, b, bound, run, spec⟩ :=
    key_reaches_patterns_runs domain1 anchor domain1.val (⟨0, by decide⟩ : Std.Usize)
      (by simp) (by simp)
  have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have hb : n ≤ domain1.val.length + 1 := bound
    have := domain1.bound
    omega
  have hexec : client.key_reaches_patterns_loop domain1 anchor (⟨0, by decide⟩ : Std.Usize) =
      .ok b := by
    unfold client.key_reaches_patterns_loop loop
    exact run.iterate_eq hsteps
  exact ⟨b, by simpa [client.key_reaches_patterns] using hexec, spec⟩

theorem key_reaches_patterns_total (domain1 : Slice domain.Pattern) (anchor : name.Name) :
    ∃ b, client.key_reaches_patterns domain1 anchor = .ok b := by
  obtain ⟨b, hb, _⟩ := key_reaches_patterns_exact domain1 anchor
  exact ⟨b, hb⟩

theorem name_occurred_total (names : Slice name.Name) (target : name.Name)
    (htarget : AuthzProof.ContextExtraLaws.NameSerializable target)
    (hser : ∀ x ∈ names.val, AuthzProof.ContextExtraLaws.NameSerializable x) :
    ∃ b, context.name_occurred names target = .ok b := by
  obtain ⟨b, hb, _⟩ := AuthzProof.ContextExtraLaws.name_occurred_exact names target htarget hser
  exact ⟨b, hb⟩

-- Exact membership predicates for the public key lists.

def RootKeyAdmitted (c : client.Client) (now : freshness.Timestamp)
    (k : descriptor.Key) : Prop :=
  ∃ domain1 : Slice domain.Pattern,
    client.target_patterns c.catalog k.permission.key = .ok domain1 ∧
    domain1.val ≠ [] ∧
    client.root_key_allowed c.history k.permission.key domain1 now = .ok true

def ResourceKeyAdmitted (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (k : descriptor.Key) : Prop :=
  ∃ domain1 : Slice domain.Pattern,
    client.target_patterns c.catalog k.permission.key = .ok domain1 ∧
    domain1.val ≠ [] ∧
    client.key_reaches_patterns domain1 target = .ok true ∧
    client.Client.scope_allowed c k.permission.key target domain1 now = .ok true

noncomputable def rootEntry (c : client.Client) (now : freshness.Timestamp)
    (k : descriptor.Key) : Option name.Text := by
  classical
  exact if RootKeyAdmitted c now k then some k.permission.key else none

noncomputable def resourceEntry (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (k : descriptor.Key) : Option name.Text := by
  classical
  exact if ResourceKeyAdmitted c target now k then some k.permission.key else none

private theorem rootEntry_some_iff (c : client.Client) (now : freshness.Timestamp)
    (k : descriptor.Key) (x : name.Text) :
    rootEntry c now k = some x ↔ RootKeyAdmitted c now k ∧ x = k.permission.key := by
  classical
  by_cases h : RootKeyAdmitted c now k
  · have hret : rootEntry c now k = some k.permission.key := by
      unfold rootEntry
      simp [h]
    constructor
    · intro hx
      rw [hret] at hx
      have hk : k.permission.key = x := by injection hx
      exact ⟨h, hk.symm⟩
    · rintro ⟨_, rfl⟩
      exact hret
  · have hret : rootEntry c now k = none := by
      unfold rootEntry
      simp [h]
    constructor
    · intro hx
      rw [hret] at hx
      cases hx
    · rintro ⟨hadm, _⟩
      exact (h hadm).elim

private theorem resourceEntry_some_iff (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (k : descriptor.Key) (x : name.Text) :
    resourceEntry c target now k = some x ↔
      ResourceKeyAdmitted c target now k ∧ x = k.permission.key := by
  classical
  by_cases h : ResourceKeyAdmitted c target now k
  · have hret : resourceEntry c target now k = some k.permission.key := by
      unfold resourceEntry
      simp [h]
    constructor
    · intro hx
      rw [hret] at hx
      have hk : k.permission.key = x := by injection hx
      exact ⟨h, hk.symm⟩
    · rintro ⟨_, rfl⟩
      exact hret
  · have hret : resourceEntry c target now k = none := by
      unfold resourceEntry
      simp [h]
    constructor
    · intro hx
      rw [hret] at hx
      cases hx
    · rintro ⟨hadm, _⟩
      exact (h hadm).elim

private theorem root_step_of_helpers (c : client.Client) (now : freshness.Timestamp)
    (k : descriptor.Key)
    (hhelp : ∃ domain1 : Slice domain.Pattern,
      client.target_patterns c.catalog k.permission.key = .ok domain1 ∧
      (domain1.val = [] ∨ (domain1.val ≠ [] ∧
        ∃ b, client.root_key_allowed c.history k.permission.key domain1 now = .ok b))) :
    AuthzProof.ClientRemaining.AllowedRootStep c now k (rootEntry c now k) := by
  obtain ⟨domain1, hdom, hcase⟩ := hhelp
  rcases hcase with hempty | ⟨hne, b, hb⟩
  · have hnot : ¬ RootKeyAdmitted c now k := by
      rintro ⟨d, hd, hne', _⟩
      have hdeq : domain1 = d := Result.ok.inj (hdom.symm.trans hd)
      exact hne' (hdeq.symm ▸ hempty)
    have hentry : rootEntry c now k = none := by
      classical
      unfold rootEntry
      simp [hnot]
    exact ⟨domain1, hdom, Or.inl ⟨hempty, hentry⟩⟩
  · cases b with
    | true =>
      have hadm : RootKeyAdmitted c now k := ⟨domain1, hdom, hne, hb⟩
      have hentry : rootEntry c now k = some k.permission.key := by
        classical
        unfold rootEntry
        simp [hadm]
      exact ⟨domain1, hdom, Or.inr (Or.inl ⟨hne, hb, hentry⟩)⟩
    | false =>
      have hnot : ¬ RootKeyAdmitted c now k := by
        rintro ⟨d, hd, _, htrue⟩
        have hdeq : domain1 = d := Result.ok.inj (hdom.symm.trans hd)
        have htrue' : client.root_key_allowed c.history k.permission.key domain1 now =
            Result.ok true := by
          rw [hdeq]
          exact htrue
        have : (false : Bool) = true := Result.ok.inj (hb.symm.trans htrue')
        cases this
      have hentry : rootEntry c now k = none := by
        classical
        unfold rootEntry
        simp [hnot]
      exact ⟨domain1, hdom, Or.inr (Or.inr ⟨hne, hb, hentry⟩)⟩

theorem allowed_keys_root_membership_exact (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp)
    (hroot : name.Name.is_root target = .ok true)
    (hhelpers : ∀ k ∈ c.catalog.keys.val,
      ∃ domain1 : Slice domain.Pattern,
        client.target_patterns c.catalog k.permission.key = .ok domain1 ∧
        (domain1.val = [] ∨ (domain1.val ≠ [] ∧
          ∃ b, client.root_key_allowed c.history k.permission.key domain1 now = .ok b))) :
    ∃ out, client.Client.allowed_keys c target now = .ok out ∧
      out.val = c.catalog.keys.val.filterMap (rootEntry c now) ∧
      (∀ x, x ∈ out.val ↔
        ∃ k ∈ c.catalog.keys.val, k.permission.key = x ∧ RootKeyAdmitted c now k) := by
  have hsteps : ∀ k ∈ c.catalog.keys.val,
      AuthzProof.ClientRemaining.AllowedRootStep c now k (rootEntry c now k) := by
    intro k hk
    exact root_step_of_helpers c now k (hhelpers k hk)
  obtain ⟨out, hout, hval⟩ :=
    AuthzProof.ClientRemaining.allowed_keys_root_exact c target now (rootEntry c now)
      hroot hsteps
  refine ⟨out, hout, hval, ?_⟩
  intro x
  rw [hval, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hentry⟩
    obtain ⟨hadm, rfl⟩ := (rootEntry_some_iff c now k x).mp hentry
    exact ⟨k, hk, rfl, hadm⟩
  · rintro ⟨k, hk, rfl, hadm⟩
    exact ⟨k, hk, (rootEntry_some_iff c now k k.permission.key).mpr ⟨hadm, rfl⟩⟩

private theorem resource_step_of_helpers (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp) (k : descriptor.Key)
    (hhelp : ∃ domain1 : Slice domain.Pattern,
      client.target_patterns c.catalog k.permission.key = .ok domain1 ∧
      (domain1.val = [] ∨
        (domain1.val ≠ [] ∧ ∃ br : Bool,
          client.key_reaches_patterns domain1 target = .ok br ∧
          (br = false ∨ ∃ ba : Bool,
            client.Client.scope_allowed c k.permission.key target domain1 now = .ok ba)))) :
    AuthzProof.ClientRemaining.AllowedResourceStep c target now k
      (resourceEntry c target now k) := by
  obtain ⟨domain1, hdom, hcase⟩ := hhelp
  rcases hcase with hempty | ⟨hne, br, hreach, hbr⟩
  · have hnot : ¬ ResourceKeyAdmitted c target now k := by
      rintro ⟨d, hd, hne', _, _⟩
      have hdeq : domain1 = d := Result.ok.inj (hdom.symm.trans hd)
      exact hne' (hdeq.symm ▸ hempty)
    have hentry : resourceEntry c target now k = none := by
      classical
      unfold resourceEntry
      simp [hnot]
    exact ⟨domain1, hdom, Or.inl ⟨hempty, hentry⟩⟩
  · cases br with
    | false =>
      have hnot : ¬ ResourceKeyAdmitted c target now k := by
        rintro ⟨d, hd, _, htrue, _⟩
        have hdeq : domain1 = d := Result.ok.inj (hdom.symm.trans hd)
        have htrue' : client.key_reaches_patterns domain1 target = Result.ok true := by
          rw [hdeq]; exact htrue
        have : (false : Bool) = true := Result.ok.inj (hreach.symm.trans htrue')
        cases this
      have hentry : resourceEntry c target now k = none := by
        classical
        unfold resourceEntry
        simp [hnot]
      exact ⟨domain1, hdom, Or.inr ⟨hne, Or.inl ⟨hreach, hentry⟩⟩⟩
    | true =>
      rcases hbr with hbr | ⟨ba, hscope⟩
      · cases hbr
      · cases ba with
        | true =>
          have hadm : ResourceKeyAdmitted c target now k :=
            ⟨domain1, hdom, hne, hreach, hscope⟩
          have hentry : resourceEntry c target now k = some k.permission.key := by
            classical
            unfold resourceEntry
            simp [hadm]
          exact ⟨domain1, hdom, Or.inr ⟨hne, Or.inr ⟨hreach, Or.inl ⟨hscope, hentry⟩⟩⟩⟩
        | false =>
          have hnot : ¬ ResourceKeyAdmitted c target now k := by
            rintro ⟨d, hd, _, _, htrue⟩
            have hdeq : domain1 = d := Result.ok.inj (hdom.symm.trans hd)
            have htrue' : client.Client.scope_allowed c k.permission.key target domain1 now =
                Result.ok true := by
              rw [hdeq]; exact htrue
            have : (false : Bool) = true := Result.ok.inj (hscope.symm.trans htrue')
            cases this
          have hentry : resourceEntry c target now k = none := by
            classical
            unfold resourceEntry
            simp [hnot]
          exact ⟨domain1, hdom, Or.inr ⟨hne, Or.inr ⟨hreach,
            Or.inr ⟨hscope, hentry⟩⟩⟩⟩

theorem allowed_keys_resource_membership_exact (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp)
    (hroot : name.Name.is_root target = .ok false)
    (hres : descriptor.Catalog.is_resource c.catalog target = .ok true)
    (hhelpers : ∀ k ∈ c.catalog.keys.val,
      ∃ domain1 : Slice domain.Pattern,
        client.target_patterns c.catalog k.permission.key = .ok domain1 ∧
        (domain1.val = [] ∨
          (domain1.val ≠ [] ∧ ∃ br : Bool,
            client.key_reaches_patterns domain1 target = .ok br ∧
            (br = false ∨ ∃ ba : Bool,
              client.Client.scope_allowed c k.permission.key target domain1 now = .ok ba)))) :
    ∃ out, client.Client.allowed_keys c target now = .ok out ∧
      out.val = c.catalog.keys.val.filterMap (resourceEntry c target now) ∧
      (∀ x, x ∈ out.val ↔
        ∃ k ∈ c.catalog.keys.val, k.permission.key = x ∧ ResourceKeyAdmitted c target now k) := by
  have hsteps : ∀ k ∈ c.catalog.keys.val,
      AuthzProof.ClientRemaining.AllowedResourceStep c target now k
        (resourceEntry c target now k) := by
    intro k hk
    exact resource_step_of_helpers c target now k (hhelpers k hk)
  obtain ⟨out, hout, hval⟩ :=
    AuthzProof.ClientRemaining.allowed_keys_resource_exact c target now
      (resourceEntry c target now) hroot hres hsteps
  refine ⟨out, hout, hval, ?_⟩
  intro x
  rw [hval, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hentry⟩
    obtain ⟨hadm, rfl⟩ := (resourceEntry_some_iff c target now k x).mp hentry
    exact ⟨k, hk, rfl, hadm⟩
  · rintro ⟨k, hk, rfl, hadm⟩
    exact ⟨k, hk, (resourceEntry_some_iff c target now k k.permission.key).mpr ⟨hadm, rfl⟩⟩

theorem allowed_keys_root_total (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp)
    (hroot : name.Name.is_root target = .ok true)
    (hhelpers : ∀ k ∈ c.catalog.keys.val,
      ∃ domain1 : Slice domain.Pattern,
        client.target_patterns c.catalog k.permission.key = .ok domain1 ∧
        (domain1.val = [] ∨ (domain1.val ≠ [] ∧
          ∃ b, client.root_key_allowed c.history k.permission.key domain1 now = .ok b))) :
    Total (client.Client.allowed_keys c target now) := by
  obtain ⟨out, hout, _⟩ := allowed_keys_root_membership_exact c target now hroot hhelpers
  exact ⟨out, hout⟩

theorem allowed_keys_resource_total (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp)
    (hroot : name.Name.is_root target = .ok false)
    (hres : descriptor.Catalog.is_resource c.catalog target = .ok true)
    (hhelpers : ∀ k ∈ c.catalog.keys.val,
      ∃ domain1 : Slice domain.Pattern,
        client.target_patterns c.catalog k.permission.key = .ok domain1 ∧
        (domain1.val = [] ∨
          (domain1.val ≠ [] ∧ ∃ br : Bool,
            client.key_reaches_patterns domain1 target = .ok br ∧
            (br = false ∨ ∃ ba : Bool,
              client.Client.scope_allowed c k.permission.key target domain1 now = .ok ba)))) :
    Total (client.Client.allowed_keys c target now) := by
  obtain ⟨out, hout, _⟩ :=
    allowed_keys_resource_membership_exact c target now hroot hres hhelpers
  exact ⟨out, hout⟩

theorem allowed_keys_invalid_membership_exact (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp)
    (hroot : name.Name.is_root target = .ok false)
    (hres : descriptor.Catalog.is_resource c.catalog target = .ok false) :
    client.Client.allowed_keys c target now = .ok (alloc.vec.Vec.new name.Text) ∧
      ∀ x, x ∉ (alloc.vec.Vec.new name.Text : alloc.vec.Vec name.Text).val := by
  have h := FlowSupport.allowed_keys_invalid_target c target now hroot hres
  exact ⟨h, by simp [alloc.vec.Vec.new_val]⟩


-- ---------------------------------------------------------------------------
-- Generation encoding length bound.

private theorem u64_mod_256_lt (n : Nat) : n % 256 < UScalarTy.U64.size := by
  have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
  have h := Nat.mod_lt n (by decide : 0 < 256)
  omega

private theorem usize_eq : UScalarTy.Usize.size = 18446744073709551616 := rfl

private theorem gen0_cont_step (rev : alloc.vec.Vec Std.U8) (n : Std.U64)
    (steps : Std.Usize) (rev1 : alloc.vec.Vec Std.U8) (n1 : Std.U64)
    (steps1 : Std.Usize)
    (hlen : rev.val.length = steps.val) (hle : steps.val ≤ 16)
    (h : client.generation_bytes_loop0.body rev n steps = .ok (.cont (rev1, n1, steps1))) :
    rev1.val.length = steps1.val ∧ steps1.val ≤ 16 := by
  by_cases hn : n > (⟨0, by decide⟩ : Std.U64)
  · by_cases hs : steps < (⟨16, by decide⟩ : Std.Usize)
    · let rem : Std.U64 := ⟨n.val % 256, u64_mod_256_lt n.val⟩
      let quo : Std.U64 := ⟨n.val / 256, by
        have h := Nat.div_le_self n.val 256
        have hb := n.bound
        have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
        omega⟩
      have hmod : n % (⟨256, by decide⟩ : Std.U64) = Result.ok rem := by
        simpa [rem] using UScalar.mod_of_ne_zero n (⟨256, by decide⟩ : Std.U64) (by decide)
      have hdiv : n / (⟨256, by decide⟩ : Std.U64) = Result.ok quo := by
        simpa [quo] using UScalar.div_of_ne_zero n (⟨256, by decide⟩ : Std.U64) (by decide)
      have hsteproom : steps.val + 1 < UScalarTy.Usize.size := by
        rw [usize_eq]; omega
      let st1 : Std.Usize := ⟨steps.val + 1, hsteproom⟩
      have hadd : steps + (⟨1, by decide⟩ : Std.Usize) = Result.ok st1 := addOneOk steps hsteproom
      cases hp : alloc.vec.Vec.push rev (UScalar.cast .U8 rem) with
      | fail e =>
        simp only [client.generation_bytes_loop0.body, hn, hs, ite_true, bind_ok, lift,
          hmod, hp, hdiv, hadd] at h
        cases h
      | exhausted =>
        simp only [client.generation_bytes_loop0.body, hn, hs, ite_true, bind_ok, lift,
          hmod, hp, hdiv, hadd] at h
        cases h
      | ok rev' =>
        have heq := h
        simp only [client.generation_bytes_loop0.body, hn, hs, ite_true, bind_ok, lift,
          hmod, hp, hdiv, hadd, Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at heq
        -- heq is component equalities; normalize their shape
        have hrev : rev' = rev1 := heq.1
        have hrest := heq.2
        have hn1 : quo = n1 := hrest.1
        have hst : st1 = steps1 := hrest.2
        subst rev1
        subst n1
        subst steps1
        have hpval : rev'.val = rev.val ++ [UScalar.cast .U8 rem] :=
          alloc.vec.Vec.push_eq_ok_iff.mp hp
        refine ⟨?_, ?_⟩
        · rw [hpval]
          rw [List.length_append, hlen]
          simp [st1]
        · have hsteps : steps.val < 16 := hs
          simp [st1]
          omega
    · have hnot : ¬ (steps < (⟨16, by decide⟩ : Std.Usize)) := hs
      simp only [client.generation_bytes_loop0.body, hn, hnot, ite_true, ite_false] at h
      cases h
  · have hnot : ¬ (n > (⟨0, by decide⟩ : Std.U64)) := hn
    simp only [client.generation_bytes_loop0.body, hnot, ite_false] at h
    cases h

private theorem gen0_done_step (rev : alloc.vec.Vec Std.U8) (n : Std.U64)
    (steps : Std.Usize) (out : alloc.vec.Vec Std.U8)
    (hlen : rev.val.length = steps.val) (hle : steps.val ≤ 16)
    (h : client.generation_bytes_loop0.body rev n steps = .ok (.done out)) :
    out.val.length ≤ 16 := by
  by_cases hn : n > (⟨0, by decide⟩ : Std.U64)
  · by_cases hs : steps < (⟨16, by decide⟩ : Std.Usize)
    · let rem : Std.U64 := ⟨n.val % 256, u64_mod_256_lt n.val⟩
      let quo : Std.U64 := ⟨n.val / 256, by
        have h := Nat.div_le_self n.val 256
        have hb := n.bound
        have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
        omega⟩
      have hmod : n % (⟨256, by decide⟩ : Std.U64) = Result.ok rem := by
        simpa [rem] using UScalar.mod_of_ne_zero n (⟨256, by decide⟩ : Std.U64) (by decide)
      have hdiv : n / (⟨256, by decide⟩ : Std.U64) = Result.ok quo := by
        simpa [quo] using UScalar.div_of_ne_zero n (⟨256, by decide⟩ : Std.U64) (by decide)
      have hsteproom : steps.val + 1 < UScalarTy.Usize.size := by
        rw [usize_eq]; omega
      let st1 : Std.Usize := ⟨steps.val + 1, hsteproom⟩
      have hadd : steps + (⟨1, by decide⟩ : Std.Usize) = Result.ok st1 := addOneOk steps hsteproom
      cases hp : alloc.vec.Vec.push rev (UScalar.cast .U8 rem) with
      | ok rev' =>
        simp only [client.generation_bytes_loop0.body, hn, hs, ite_true, bind_ok, lift,
          hmod, hp, hdiv, hadd] at h
        cases h
      | fail e =>
        simp only [client.generation_bytes_loop0.body, hn, hs, ite_true, bind_ok, lift,
          hmod, hp, hdiv, hadd] at h
        cases h
      | exhausted =>
        simp only [client.generation_bytes_loop0.body, hn, hs, ite_true, bind_ok, lift,
          hmod, hp, hdiv, hadd] at h
        cases h
    · have hnot : ¬ (steps < (⟨16, by decide⟩ : Std.Usize)) := hs
      simp only [client.generation_bytes_loop0.body, hn, hnot, ite_true, ite_false] at h
      injection h with hdone
      injection hdone with hout
      subst hout
      rw [hlen]
      exact hle
  · have hnot : ¬ (n > (⟨0, by decide⟩ : Std.U64)) := hn
    simp only [client.generation_bytes_loop0.body, hnot, ite_false] at h
    injection h with hdone
    injection hdone with hout
    subst hout
    rw [hlen]
    exact hle

private theorem gen0_iterate_bound :
    ∀ (k : Nat) (rev : alloc.vec.Vec Std.U8) (n : Std.U64)
      (steps : Std.Usize) (r : Result (alloc.vec.Vec Std.U8)),
      iterate (fun st : alloc.vec.Vec Std.U8 × (Std.U64 × Std.Usize) =>
          client.generation_bytes_loop0.body st.1 st.2.1 st.2.2)
        k (rev, n, steps) = r →
      rev.val.length = steps.val → steps.val ≤ 16 →
      ∀ out, r = .ok out → out.val.length ≤ 16 := by
  intro k
  induction k with
  | zero =>
    intro rev n steps r h _ _ out hout
    simp only [iterate] at h
    rw [← h] at hout
    cases hout
  | succ k ih =>
    intro rev n steps r h hlen hle out hout
    rw [iterate] at h
    cases hbody : client.generation_bytes_loop0.body rev n steps with
    | fail e =>
      simp only [hbody] at h
      rw [← h] at hout
      cases hout
    | exhausted =>
      simp only [hbody] at h
      rw [← h] at hout
      cases hout
    | ok flow =>
      simp only [hbody] at h
      cases flow with
      | done out0 =>
        simp only at h
        rw [← h] at hout
        injection hout with hEqout
        rw [← hEqout]
        exact gen0_done_step rev n steps out0 hlen hle hbody
      | cont next =>
        simp only at h
        rcases next with ⟨rev1, n1, steps1⟩
        have hstep := gen0_cont_step rev n steps rev1 n1 steps1 hlen hle hbody
        exact ih rev1 n1 steps1 r h hstep.1 hstep.2 out hout

private theorem gen1_cont_step (rev : alloc.vec.Vec Std.U8)
    (out : alloc.vec.Vec Std.U8) (i : Std.Usize)
    (out1 : alloc.vec.Vec Std.U8) (i1 : Std.Usize)
    (hlen : rev.val.length ≤ 16)
    (hsum : out.val.length + i.val = rev.val.length)
    (h : client.generation_bytes_loop1.body rev out i = .ok (.cont (out1, i1))) :
    out1.val.length + i1.val = rev.val.length := by
  by_cases hi : i > (⟨0, by decide⟩ : Std.Usize)
  · have hpos : 0 < i.val := hi
    have hile : i.val ≤ rev.val.length := by omega
    have hidxlt : i.val - 1 < rev.val.length := by omega
    let im1 : Std.Usize := ⟨i.val - 1, by have := i.bound; rw [usize_eq]; omega⟩
    have hsub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok im1 := by
      simpa [im1] using UScalar.sub_of_le i (⟨1, by decide⟩ : Std.Usize) (by show 1 ≤ i.val; omega)
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) rev im1 =
        Result.ok (rev.val[im1.val]'hidxlt) := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt _ _ hidxlt
    have hout_lt : out.val.length < 16 := by omega
    have houtlt : out.val.length + 1 < UScalarTy.Usize.size := by
      rw [usize_eq]; omega
    have hpush := alloc.vec.Vec.push_of_lt out (rev.val[im1.val]'hidxlt) houtlt
    have heq := h
    simp only [client.generation_bytes_loop1.body, hi, ite_true, bind_ok, hsub,
      hidx, hpush, Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at heq
    have hout1 : (⟨out.val ++ [rev.val[im1.val]'hidxlt], by simpa using houtlt⟩ :
        alloc.vec.Vec Std.U8) = out1 := heq.1
    have hi1 : im1 = i1 := heq.2
    subst out1
    subst i1
    simp only [im1, List.length_append, List.length_singleton]
    omega
  · have hnot : ¬ (i > (⟨0, by decide⟩ : Std.Usize)) := hi
    simp only [client.generation_bytes_loop1.body, hnot, ite_false] at h
    cases h

private theorem gen1_iterate_bound (rev : alloc.vec.Vec Std.U8) :
    ∀ (k : Nat) (out : alloc.vec.Vec Std.U8) (i : Std.Usize)
      (r : Result (alloc.vec.Vec Std.U8)),
      iterate (fun st : alloc.vec.Vec Std.U8 × Std.Usize =>
          client.generation_bytes_loop1.body rev st.1 st.2)
        k (out, i) = r →
      rev.val.length ≤ 16 →
      out.val.length + i.val = rev.val.length →
      ∀ final, r = .ok final → final.val.length ≤ 16 := by
  intro k
  induction k with
  | zero =>
    intro out i r h _ _ final hfinal
    simp only [iterate] at h
    rw [← h] at hfinal
    cases hfinal
  | succ k ih =>
    intro out i r h hlen hsum final hfinal
    rw [iterate] at h
    cases hbody : client.generation_bytes_loop1.body rev out i with
    | fail e =>
      simp only [hbody] at h
      rw [← h] at hfinal
      cases hfinal
    | exhausted =>
      simp only [hbody] at h
      rw [← h] at hfinal
      cases hfinal
    | ok flow =>
      simp only [hbody] at h
      cases flow with
      | done res =>
        simp only at h
        rw [← h] at hfinal
        injection hfinal with hEqout
        rw [← hEqout]
        by_cases hi : i > (⟨0, by decide⟩ : Std.Usize)
        · have hpos : 0 < i.val := hi
          have hile : i.val ≤ rev.val.length := by omega
          have hidxlt : i.val - 1 < rev.val.length := by omega
          let im1 : Std.Usize := ⟨i.val - 1, by have := i.bound; rw [usize_eq]; omega⟩
          have hsub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok im1 := by
            simpa [im1] using UScalar.sub_of_le i (⟨1, by decide⟩ : Std.Usize) (by show 1 ≤ i.val; omega)
          have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) rev im1 =
              Result.ok (rev.val[im1.val]'hidxlt) := by
            rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
            exact Slice.index_usize_of_lt _ _ hidxlt
          have houtlt : out.val.length + 1 < UScalarTy.Usize.size := by
            rw [usize_eq]; omega
          have hpush := alloc.vec.Vec.push_of_lt out (rev.val[im1.val]'hidxlt) houtlt
          have hc := hbody
          simp only [client.generation_bytes_loop1.body, hi, ite_true, bind_ok, hsub,
            hidx, hpush] at hc
          cases hc
        · have hnot : ¬ (i > (⟨0, by decide⟩ : Std.Usize)) := hi
          have hnotval : ¬ (i.val > 0) := hi
          have hieq : i.val = 0 := by omega
          have hc := hbody
          simp only [client.generation_bytes_loop1.body, hnot, ite_false] at hc
          injection hc with hdone'
          injection hdone' with hres
          subst hres
          rw [hieq, Nat.add_zero] at hsum
          rw [hsum]
          exact hlen
      | cont next =>
        simp only at h
        rcases next with ⟨out1, i1⟩
        have hsum1 := gen1_cont_step rev out i out1 i1 hlen hsum hbody
        exact ih out1 i1 r h hlen hsum1 final hfinal

theorem generation_bytes_len_le16 (value : Std.U64) (out : alloc.vec.Vec Std.U8)
    (h : client.generation_bytes value = .ok out) : out.val.length ≤ 16 := by
  unfold client.generation_bytes at h
  by_cases hsmall : value < (⟨256, by decide⟩ : Std.U64)
  · rw [ite_eq_left hsmall] at h
    by_cases hpos : value > (⟨0, by decide⟩ : Std.U64)
    · rw [ite_eq_left hpos] at h
      simp only [bind_ok, lift] at h
      have hroom : (alloc.vec.Vec.new Std.U8).val.length + 1 < UScalarTy.Usize.size := by
        show 1 < UScalarTy.Usize.size; decide
      have hpush := alloc.vec.Vec.push_of_lt (alloc.vec.Vec.new Std.U8)
        (UScalar.cast .U8 value) hroom
      rw [hpush] at h
      injection h with hout
      subst hout
      simp [alloc.vec.Vec.new_val]
    · rw [ite_eq_right hpos] at h
      injection h with hout
      subst hout
      simp [alloc.vec.Vec.new_val]
  · rw [ite_eq_right hsmall] at h
    cases hrev0 : client.generation_bytes_loop0 (alloc.vec.Vec.new Std.U8)
        value (⟨0, by decide⟩ : Std.Usize) with
    | fail e => simp only [hrev0] at h; cases h
    | exhausted => simp only [hrev0] at h; cases h
    | ok rev =>
      simp only [hrev0, bind_ok] at h
      have hrev0iter : iterate
          (fun st : alloc.vec.Vec Std.U8 × (Std.U64 × Std.Usize) =>
            client.generation_bytes_loop0.body st.1 st.2.1 st.2.2)
          (LoopBound.steps ((alloc.vec.Vec.new Std.U8, value,
            (⟨0, by decide⟩ : Std.Usize)) :
            alloc.vec.Vec Std.U8 × (Std.U64 × Std.Usize)))
          (alloc.vec.Vec.new Std.U8, value, (⟨0, by decide⟩ : Std.Usize)) = .ok rev := by
        simpa [client.generation_bytes_loop0, loop] using hrev0
      have hrevlen : rev.val.length ≤ 16 :=
        gen0_iterate_bound _ (alloc.vec.Vec.new Std.U8) value
          (⟨0, by decide⟩ : Std.Usize) (.ok rev) hrev0iter
          (by simp [alloc.vec.Vec.new_val]) (by simp) rev rfl
      cases hrev1 : client.generation_bytes_loop1 rev (alloc.vec.Vec.new Std.U8)
          (alloc.vec.Vec.len rev) with
      | fail e => simp only [hrev1] at h; cases h
      | exhausted => simp only [hrev1] at h; cases h
      | ok result =>
        simp only [hrev1] at h
        injection h with hout
        subst hout
        have hiter1 : iterate
            (fun st : alloc.vec.Vec Std.U8 × Std.Usize =>
              client.generation_bytes_loop1.body rev st.1 st.2)
            (LoopBound.steps ((alloc.vec.Vec.new Std.U8, alloc.vec.Vec.len rev) :
              alloc.vec.Vec Std.U8 × Std.Usize))
            (alloc.vec.Vec.new Std.U8, alloc.vec.Vec.len rev) = .ok result := by
          simpa [client.generation_bytes_loop1, loop] using hrev1
        exact gen1_iterate_bound rev _ (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.len rev)
          (.ok result) hiter1 hrevlen
          (by simp [alloc.vec.Vec.new_val, alloc.vec.Vec.len]) result rfl

end AuthzProof.ClientFinal
