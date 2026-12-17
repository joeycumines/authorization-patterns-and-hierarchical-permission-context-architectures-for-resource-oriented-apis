module
public import AuthzProof.ClientGatewayLaws
public import AuthzProof.Selectors
public import AuthzProof.RequestTotalLaws

/-! Complete client entry-point laws (§4.4).

This module is isolated from the existing law files. It proves universal
branch/state laws for every public `Client` entry point and the static
`Method.availability` matrix. Totality is parameterized by explicit helper
success, UTF-8 and capacity hypotheses where the generated bounded model
can otherwise return `.fail` on out-of-invariant inputs; exact branch laws
do not assume success of the branch they describe. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof
open AuthzProof.RequestTotalLaws
namespace AuthzProof.ClientComplete

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- ---------------------------------------------------------------------------
-- Shared Result, clone, option and loop helpers.

private theorem loop_done_pos {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (y : α)
    (h : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

private theorem optTextClone (o : Option name.Text) :
    core.option.Option.clone name.Text.Insts.CoreCloneClone o = .ok o :=
  core.option.Option.clone_eq_self_iff.mpr (fun _ _ => textClone _)

private theorem bytesClone (v : alloc.vec.Vec Std.U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun _ _ => rfl)

private theorem addOneOk (i : Std.Usize) (h : i.val + 1 < UScalarTy.Usize.size) :
    i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, h⟩ :=
  UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) h

private theorem textNe_ok (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      Result.ok (decide (a ≠ b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  have he := textEquality a b
  simp only [he, bind_ok]
  by_cases hab : a = b <;> simp [hab] <;> rfl

private theorem methodEffect_ne_readOnly (e : descriptor.MethodEffect) :
    core.cmp.PartialEq.ne.trait_default
      descriptor.MethodEffect.Insts.CoreCmpPartialEqMethodEffect e
      descriptor.MethodEffect.ReadOnly =
    .ok (match e with
      | .ReadOnly => false
      | .Mutating => true
      | .Destructive => true
      | .Unknown => true) := by
  cases e <;> rfl

-- ---------------------------------------------------------------------------
-- Static availability: exact branch matrix (reusing Selectors).

theorem availability_branches (method : descriptor.Method) (ceiling : policy.Ceiling) :
    (method.disposition = .Unimplemented →
      client.Method.availability method ceiling = .ok (.Err .Unimplemented)) ∧
    (method.disposition = .Requirements →
      client.unconditional_ceiling_denies method ceiling (⟨0, by decide⟩ : Std.Usize) = .ok true →
      client.Method.availability method ceiling = .ok (.Err .Ceiling)) ∧
    (method.disposition = .Requirements →
      client.unconditional_ceiling_denies method ceiling (⟨0, by decide⟩ : Std.Usize) = .ok false →
      policy.Ceiling.read_only ceiling = .ok true →
      method.effect ≠ .ReadOnly →
      client.Method.availability method ceiling = .ok (.Err .Effect)) ∧
    (method.disposition = .Requirements →
      client.unconditional_ceiling_denies method ceiling (⟨0, by decide⟩ : Std.Usize) = .ok false →
      policy.Ceiling.read_only ceiling = .ok false →
      client.Method.availability method ceiling = .ok (.Ok ())) ∧
    (method.disposition = .Requirements →
      client.unconditional_ceiling_denies method ceiling (⟨0, by decide⟩ : Std.Usize) = .ok false →
      policy.Ceiling.read_only ceiling = .ok true →
      method.effect = .ReadOnly →
      client.Method.availability method ceiling = .ok (.Ok ())) ∧
    (∀ p, method.disposition = .HandlerPolicy p →
      policy.Ceiling.read_only ceiling = .ok false →
      client.Method.availability method ceiling = .ok (.Ok ())) ∧
    (∀ p, method.disposition = .HandlerPolicy p →
      policy.Ceiling.read_only ceiling = .ok true →
      method.effect ≠ .ReadOnly →
      client.Method.availability method ceiling = .ok (.Err .Effect)) ∧
    (∀ p, method.disposition = .HandlerPolicy p →
      policy.Ceiling.read_only ceiling = .ok true →
      method.effect = .ReadOnly →
      client.Method.availability method ceiling = .ok (.Ok ())) ∧
    (method.disposition = .Undeclared →
      policy.Ceiling.read_only ceiling = .ok false →
      client.Method.availability method ceiling = .ok (.Ok ())) ∧
    (method.disposition = .Undeclared →
      policy.Ceiling.read_only ceiling = .ok true →
      client.Method.availability method ceiling = .ok (.Err .Effect)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact FlowSupport.availability_unimplemented method ceiling h
  · intro h hd; exact FlowSupport.availability_requirements_ceiling method ceiling h hd
  · intro h hd hr he; exact FlowSupport.availability_requirements_read_only_refuses method ceiling h hd hr he
  · intro h hd hr; exact FlowSupport.availability_requirements_allowed method ceiling h hd hr
  · intro h hd hr he
    have hne : core.cmp.PartialEq.ne.trait_default
        descriptor.MethodEffect.Insts.CoreCmpPartialEqMethodEffect method.effect
        descriptor.MethodEffect.ReadOnly = .ok false := by
      rw [he, methodEffect_ne_readOnly]
    simp [client.Method.availability, h, hd, hr, hne, bind_ok]
  · intro p h hr; exact FlowSupport.availability_handler_no_read_only method ceiling p h hr
  · intro p h hr he; exact FlowSupport.availability_handler_read_only_effect method ceiling p h hr he
  · intro p h hr he; exact FlowSupport.availability_handler_read_only_ok method ceiling p h hr he
  · intro h hr; exact FlowSupport.availability_undeclared_no_read_only method ceiling h hr
  · intro h hr; exact FlowSupport.availability_undeclared_read_only method ceiling h hr

theorem availability_total (method : descriptor.Method) (ceiling : policy.Ceiling) :
    ∃ outcome, client.Method.availability method ceiling = .ok outcome := by
  obtain ⟨outcome, result, _, _⟩ := Selectors.availability textEquality method ceiling
  exact ⟨outcome, result⟩

theorem availability_unavailable_iff (method : descriptor.Method) (ceiling : policy.Ceiling)
    (reason : client.Unavailable) :
    client.Method.availability method ceiling = .ok (.Err reason) ↔
      Selectors.ExclusionReason method ceiling reason :=
  Selectors.availability_reason textEquality method ceiling reason

theorem availability_ok_iff (method : descriptor.Method) (ceiling : policy.Ceiling) :
    client.Method.availability method ceiling = .ok (.Ok ()) ↔
      ¬ Selectors.Excluded method ceiling :=
  Selectors.availability_available textEquality method ceiling

-- ---------------------------------------------------------------------------
-- Construction, session switching, catalog refresh and denial eviction.

theorem new_exact (catalog : descriptor.Catalog) (session : name.Text)
    (retention : client.Retention) :
    client.Client.new catalog session retention =
      .ok { catalog := catalog
            session := session
            retention := retention
            generation := alloc.vec.Vec.new Std.U8
            pending := false
            subject := none
            floor := none
            loaded_etag := none
            history := alloc.vec.Vec.new client.Frame } := rfl

theorem new_retention_exact (catalog : descriptor.Catalog) (session : name.Text)
    (retention : client.Retention) :
    ∃ c, client.Client.new catalog session retention = .ok c ∧
      (c.retention = .Single ∨ c.retention = .Multi) ∧
      (retention = .Single → client.is_single_retention c.retention = .ok true ∧
        client.is_multi_retention c.retention = .ok false) ∧
      (retention = .Multi → client.is_single_retention c.retention = .ok false ∧
        client.is_multi_retention c.retention = .ok true) ∧
      c.session = session ∧ c.catalog = catalog ∧
      c.generation.val = [] ∧ c.pending = false ∧ c.subject = none ∧
      c.floor = none ∧ c.loaded_etag = none ∧ c.history.val = [] := by
  refine ⟨_, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases retention <;> simp
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · intro h; subst h; exact ⟨rfl, rfl⟩

private def generationQuotient (b : Std.U8) : Std.U64 :=
  ⟨(9007199254740991 - b.val) / 256, by
    have := b.bound
    have h8 : UScalarTy.U8.size = 256 := rfl
    have hd : (9007199254740991 - b.val) / 256 ≤ 9007199254740991 := by
      have := Nat.div_le_self (9007199254740991 - b.val) 256
      omega
    have hlt : (9007199254740991 : Nat) < UScalarTy.U64.size := by decide
    omega⟩

private theorem generation_value_step_lt (bytes : Slice Std.U8) (value : Std.U64)
    (i : Std.Usize) (hlt : i.val < bytes.val.length) :
    (if value > generationQuotient (bytes.val[i.val]'hlt) then
        client.generation_value_loop.body bytes value i = .ok (.done none)
      else
        ∃ (v1 : Std.U64) (i1 : Std.Usize),
          i1.val = i.val + 1 ∧
          client.generation_value_loop.body bytes value i = .ok (.cont (v1, i1))) := by
  let b : Std.U8 := bytes.val[i.val]'hlt
  let q : Std.U64 := generationQuotient b
  change (if value > q then _ else _)
  have hcond : i < Slice.len bytes := hlt
  have hidx : Slice.index_usize bytes i = .ok b :=
    Slice.index_usize_of_lt bytes i hlt
  let byte : Std.U64 := UScalar.cast .U64 b
  have hcast : byte.val = b.val :=
    UScalar.cast_val_of_bits_le b (by decide : UScalarTy.U8.bits ≤ UScalarTy.U64.bits)
  let M : Std.U64 := ⟨9007199254740991, by decide⟩
  have hmax : client.max_generation = Result.ok M := rfl
  have h8 : UScalarTy.U8.size = 256 := rfl
  have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
  have hsuble : byte.val ≤ M.val := by
    rw [hcast]; have hb := b.bound; show b.val ≤ 9007199254740991; omega
  let q0 : Std.U64 := ⟨M.val - byte.val, by have := M.bound; omega⟩
  have hq0val : q0.val = 9007199254740991 - b.val := by
    simp [q0, M, hcast]
  have hqval : q.val = q0.val / 256 := by
    simp [q, generationQuotient, q0, M, hcast]
  have hsub : M - byte = Result.ok q0 := by
    simpa [q0] using UScalar.sub_of_le M byte hsuble
  have hdiv : q0 / (⟨256, by decide⟩ : Std.U64) = Result.ok q := by
    have h := UScalar.div_of_ne_zero q0 (⟨256, by decide⟩ : Std.U64) (by decide)
    have hv : (⟨q0.val / 256, Nat.lt_of_le_of_lt (Nat.div_le_self ..) q0.bound⟩ : Std.U64) = q := by
      apply UScalar.val_inj; exact hqval.symm
    rw [h, hv]
  by_cases hgt : value > q
  · rw [ite_eq_left hgt]
    simp only [client.generation_value_loop.body, hcond, hidx, lift, bind_ok,
      hmax, hsub, hdiv, hgt, ite_true, byte, b]
  · rw [ite_eq_right hgt]
    have hlev : value.val ≤ q.val := by
      have : ¬ (value.val > q.val) := hgt
      omega
    have hleM : value.val * 256 ≤ M.val - b.val := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mp
      rw [← hq0val, ← hqval]
      exact hlev
    have hMval : M.val = 9007199254740991 := rfl
    have hbound : value.val * 256 + b.val < UScalarTy.U64.size := by
      have hb := b.bound
      omega
    let p : Std.U64 := ⟨value.val * 256, by omega⟩
    have hmul : value * (⟨256, by decide⟩ : Std.U64) = Result.ok p := by
      apply UScalar.mul_of_lt
    let v1 : Std.U64 := ⟨value.val * 256 + byte.val, by rw [hcast]; exact hbound⟩
    have haddV : p + byte = Result.ok v1 := by
      apply UScalar.add_of_lt
    let i1 : Std.Usize := ⟨i.val + 1, by have := bytes.bound; omega⟩
    have haddI : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
      addOneOk i (by have := bytes.bound; omega)
    refine ⟨v1, i1, rfl, ?_⟩
    simp only [client.generation_value_loop.body, hcond, hidx, lift, bind_ok,
      hmax, hsub, hdiv, hgt, ite_true, ite_false, byte, b, hmul, haddV, haddI]

theorem generation_value_total (bytes : Slice Std.U8) :
    Total (client.generation_value bytes) := by
  let body : Std.U64 × Std.Usize → Result (ControlFlow (Std.U64 × Std.Usize) (Option Std.U64)) :=
    fun x => client.generation_value_loop.body bytes x.1 x.2
  have hbody : ∀ x : Std.U64 × Std.Usize, x.2.val ≤ bytes.val.length →
      ∃ flow, body x = .ok flow := by
    rintro ⟨value, i⟩ _
    by_cases hlt : i.val < bytes.val.length
    · have hstep := generation_value_step_lt bytes value i hlt
      by_cases hgt : value > generationQuotient (bytes.val[i.val]'hlt)
      · rw [ite_eq_left hgt] at hstep
        exact ⟨_, hstep⟩
      · rw [ite_eq_right hgt] at hstep
        obtain ⟨v1, i1, _, hflow⟩ := hstep
        exact ⟨_, hflow⟩
    · have hcond : ¬ (i < Slice.len bytes) := by
        show ¬ i.val < bytes.val.length; exact hlt
      exact ⟨.done (some value), by simp [body, client.generation_value_loop.body, hcond]⟩
  have htot : ∀ x : Std.U64 × Std.Usize, x.2.val ≤ bytes.val.length →
      Total (loop body x) := by
    apply RequestTotalLaws.loop_total_index body (fun x : Std.U64 × Std.Usize => x.2)
      (Slice.len bytes)
    · intro x; rfl
    · exact bytes.bound
    · intro x hx; exact hbody x hx
    · intro x y hx hcont
      obtain ⟨value, i⟩ := x
      obtain ⟨value', i'⟩ := y
      have hlt : i.val < bytes.val.length := by
        apply Classical.byContradiction
        intro hge
        have hcond : ¬ (i < Slice.len bytes) := by
          show ¬ i.val < bytes.val.length; omega
        have hflow : body (value, i) = .ok (.done (some value)) := by
          simp [body, client.generation_value_loop.body, hcond]
        rw [hflow] at hcont
        simp at hcont
      have hstep := generation_value_step_lt bytes value i hlt
      change client.generation_value_loop.body bytes value i =
        Result.ok (ControlFlow.cont (value', i')) at hcont
      by_cases hgt : value > generationQuotient (bytes.val[i.val]'hlt)
      · rw [ite_eq_left hgt] at hstep
        rw [hstep] at hcont
        simp at hcont
      · rw [ite_eq_right hgt] at hstep
        obtain ⟨v1, i1, hi1, hflow⟩ := hstep
        rw [hflow] at hcont
        injection hcont with hpair
        injection hpair with htuple
        injection htuple with hv hi
        subst hv
        subst hi
        exact ⟨by show i1.val ≤ bytes.val.length; omega, hi1, hlt⟩
    · intro x hx
      change x.2.val ≤ bytes.val.length
      exact hx
  unfold client.generation_value
  exact htot ((⟨0, by decide⟩ : Std.U64), (⟨0, by decide⟩ : Std.Usize)) (by simp)

-- ---------------------------------------------------------------------------
-- Sign-in and refresh branch laws.

theorem sign_in_none_exact (c : client.Client) (session : name.Text)
    (gen : alloc.vec.Vec Std.U8)
    (hgen : client.generation_value c.generation = .ok none)
    (hbytes : client.generation_bytes (⟨1, by decide⟩ : Std.U64) = .ok gen) :
    client.Client.sign_in c session =
      Result.ok { c with session := session, generation := gen, pending := false, subject := none, floor := none, history := alloc.vec.Vec.new client.Frame } := by
  unfold client.Client.sign_in
  have hmg : client.max_generation = .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
  have hzero : (⟨0, by decide⟩ : Std.U64) < (⟨9007199254740991, by decide⟩ : Std.U64) := by
    show 0 < 9007199254740991; decide
  have hone : (⟨0, by decide⟩ : Std.U64) + (⟨1, by decide⟩ : Std.U64) =
      Result.ok (⟨1, by decide⟩ : Std.U64) := by
    apply UScalar.add_of_lt
  simp only [alloc.vec.Vec.deref_eq, hgen, bind_ok, hmg, hzero, ite_true, hone, hbytes]

theorem sign_in_exhausted_exact (c : client.Client) (session : name.Text)
    (value : Std.U64)
    (hgen : client.generation_value c.generation = .ok (some value))
    (hge : 9007199254740991 ≤ value.val) :
    client.Client.sign_in c session =
      Result.ok { c with session := session, pending := false, subject := none, floor := none, history := alloc.vec.Vec.new client.Frame } := by
  unfold client.Client.sign_in
  have hmg : client.max_generation = .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
  have hnot : ¬ (value < (⟨9007199254740991, by decide⟩ : Std.U64)) := by
    show ¬ value.val < 9007199254740991; omega
  simp only [alloc.vec.Vec.deref_eq, hgen, bind_ok, hmg, hnot, ite_false]

theorem sign_in_advance_exact (c : client.Client) (session : name.Text)
    (value inc : Std.U64) (gen : alloc.vec.Vec Std.U8)
    (hgen : client.generation_value c.generation = .ok (some value))
    (hlt : value.val < 9007199254740991)
    (hinc : value + (⟨1, by decide⟩ : Std.U64) = Result.ok inc)
    (hbytes : client.generation_bytes inc = .ok gen) :
    client.Client.sign_in c session =
      Result.ok { c with session := session, generation := gen, pending := false, subject := none, floor := none, history := alloc.vec.Vec.new client.Frame } := by
  unfold client.Client.sign_in
  have hmg : client.max_generation = .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
  have hlt' : value < (⟨9007199254740991, by decide⟩ : Std.U64) := hlt
  simp only [alloc.vec.Vec.deref_eq, hgen, bind_ok, hmg, hlt', ite_true, hinc, hbytes]

theorem refresh_catalog_exact_none (c : client.Client) (catalog : descriptor.Catalog)
    (etag : name.Text) (h : c.loaded_etag = none) :
    client.Client.refresh_catalog c catalog etag =
      .ok { c with catalog := catalog, loaded_etag := some etag } := by
  simp [client.Client.refresh_catalog, h]

theorem refresh_catalog_exact_same (c : client.Client) (catalog : descriptor.Catalog)
    (old etag : name.Text) (h : c.loaded_etag = some old) (heq : old = etag) :
    client.Client.refresh_catalog c catalog etag =
      .ok { c with catalog := catalog, loaded_etag := some etag } := by
  subst heq
  have hne : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText old old = .ok false := by
    rw [textNe_ok]; simp
  simp [client.Client.refresh_catalog, h, hne]

theorem refresh_catalog_exact_changed (c : client.Client) (catalog : descriptor.Catalog)
    (old etag : name.Text) (h : c.loaded_etag = some old) (hne : old ≠ etag) :
    client.Client.refresh_catalog c catalog etag =
      .ok { c with catalog := catalog, loaded_etag := some etag, history := alloc.vec.Vec.new client.Frame } := by
  have hn : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText old etag = .ok true := by
    rw [textNe_ok]; simp [hne]
  simp [client.Client.refresh_catalog, h, hn]

theorem refresh_catalog_total (c : client.Client) (catalog : descriptor.Catalog)
    (etag : name.Text) :
    Total (client.Client.refresh_catalog c catalog etag) := by
  cases h : c.loaded_etag with
  | none => exact ⟨_, refresh_catalog_exact_none c catalog etag h⟩
  | some old =>
    by_cases heq : old = etag
    · exact ⟨_, refresh_catalog_exact_same c catalog old etag h heq⟩
    · exact ⟨_, refresh_catalog_exact_changed c catalog old etag h heq⟩

theorem note_authoritative_denial_exact (c : client.Client) (scope : Option name.Name) :
    client.Client.note_authoritative_denial c scope =
      .ok { c with pending := false, history := alloc.vec.Vec.new client.Frame } := rfl

theorem note_authoritative_denial_effect (c : client.Client) (scope : Option name.Name) :
    ∃ c', client.Client.note_authoritative_denial c scope = .ok c' ∧
      c'.pending = false ∧ c'.history.val = [] ∧
      c'.floor = c.floor ∧ c'.subject = c.subject ∧ c'.session = c.session ∧
      c'.catalog = c.catalog ∧ c'.retention = c.retention ∧
      c'.generation = c.generation ∧ c'.loaded_etag = c.loaded_etag := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ---------------------------------------------------------------------------
-- Generation encoding totality and byte-length bound.

private theorem generation_bytes_loop0_total
    (rev : alloc.vec.Vec Std.U8) (n : Std.U64) (steps : Std.Usize)
    (hlen : rev.val.length = steps.val) (hle : steps.val ≤ 16) :
    ∃ out, client.generation_bytes_loop0 rev n steps = .ok out ∧ out.val.length ≤ 16 := by
  have hus : UScalarTy.Usize.size = 18446744073709551616 := rfl
  let body : (alloc.vec.Vec Std.U8 × (Std.U64 × Std.Usize)) →
      Result (ControlFlow (alloc.vec.Vec Std.U8 × (Std.U64 × Std.Usize))
        (alloc.vec.Vec Std.U8)) :=
    fun x => client.generation_bytes_loop0.body x.1 x.2.1 x.2.2
  let Inv : (alloc.vec.Vec Std.U8 × (Std.U64 × Std.Usize)) → Prop :=
    fun x => x.1.val.length = x.2.2.val ∧ x.2.2.val ≤ 16
  let Post : alloc.vec.Vec Std.U8 → Prop := fun out => out.val.length ≤ 16
  let rank : (alloc.vec.Vec Std.U8 × (Std.U64 × Std.Usize)) → Nat :=
    fun x => 16 - x.2.2.val
  have hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y := by
    rintro ⟨rv, nv, st⟩ ⟨hlen', hle'⟩ y hcont
    by_cases nz : nv > (⟨0, by decide⟩ : Std.U64)
    · by_cases s16 : st < (⟨16, by decide⟩ : Std.Usize)
      · have hst : st.val < 16 := s16
        have hmod : nv % (⟨256, by decide⟩ : Std.U64) =
            Result.ok (⟨nv.val % 256, by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64) := by
          simpa using UScalar.mod_of_ne_zero nv (⟨256, by decide⟩ : Std.U64) (by decide)
        have hdiv : nv / (⟨256, by decide⟩ : Std.U64) =
            Result.ok (⟨nv.val / 256, by
              have := nv.bound
              have hdivlt : nv.val / 256 < UScalarTy.U64.size := by
                have := Nat.div_le_self nv.val 256
                have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
                omega
              exact hdivlt⟩ : Std.U64) := by
          simpa using UScalar.div_of_ne_zero nv (⟨256, by decide⟩ : Std.U64) (by decide)
        have hroom : rv.val.length + 1 < UScalarTy.Usize.size := by
          rw [hlen']; omega
        have hpush : rv.push (UScalar.cast .U8 (⟨nv.val % 256,
            by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64)) =
            .ok ⟨rv.val ++ [UScalar.cast .U8 (⟨nv.val % 256,
              by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64)], by simpa using hroom⟩ :=
          alloc.vec.Vec.push_of_lt rv _ hroom
        have hroomst : st.val + 1 < UScalarTy.Usize.size := by omega
        let st1 : Std.Usize := ⟨st.val + 1, hroomst⟩
        have hadd : st + (⟨1, by decide⟩ : Std.Usize) = Result.ok st1 := addOneOk st hroomst
        have hstep : body (rv, nv, st) = .ok (.cont
            ((⟨rv.val ++ [UScalar.cast .U8 (⟨nv.val % 256,
                by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64)], by simpa using hroom⟩ :
                alloc.vec.Vec Std.U8),
              (⟨nv.val / 256, by
                have := nv.bound
                have hdivlt : nv.val / 256 < UScalarTy.U64.size := by
                  have := Nat.div_le_self nv.val 256
                  have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
                  omega
                exact hdivlt⟩ : Std.U64), st1)) := by
          simp only [body, client.generation_bytes_loop0.body, nz, s16, ite_true,
            bind_ok, lift, hmod, hdiv, hpush, hadd]
        rw [hstep] at hcont
        injection hcont with hpair
        injection hpair with htuple
        cases htuple
        refine ⟨?_, ?_⟩
        · simp only [st1, List.length_append, List.length_singleton]
          rw [hlen']
        · simp only [st1]; exact Nat.succ_le_of_lt hst
      · have hnot : ¬ (st < (⟨16, by decide⟩ : Std.Usize)) := s16
        have hstep : body (rv, nv, st) = .ok (.done rv) := by
          simp [body, client.generation_bytes_loop0.body, nz, hnot]
        rw [hstep] at hcont
        simp at hcont
    · have hnot : ¬ (nv > (⟨0, by decide⟩ : Std.U64)) := nz
      have hstep : body (rv, nv, st) = .ok (.done rv) := by
        simp [body, client.generation_bytes_loop0.body, hnot]
      rw [hstep] at hcont
      simp at hcont
  have hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x := by
    rintro ⟨rv, nv, st⟩ ⟨_, hle'⟩
    dsimp only [rank, Inv] at hle' ⊢
    change 16 - st.val + 1 ≤ UScalarTy.Usize.size - st.val
    omega
  have hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow := by
    rintro ⟨rv, nv, st⟩ ⟨hlen', hle'⟩
    by_cases nz : nv > (⟨0, by decide⟩ : Std.U64)
    · by_cases s16 : st < (⟨16, by decide⟩ : Std.Usize)
      · have hst : st.val < 16 := s16
        have hmod : nv % (⟨256, by decide⟩ : Std.U64) =
            Result.ok (⟨nv.val % 256, by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64) := by
          simpa using UScalar.mod_of_ne_zero nv (⟨256, by decide⟩ : Std.U64) (by decide)
        have hdiv : nv / (⟨256, by decide⟩ : Std.U64) =
            Result.ok (⟨nv.val / 256, by
              have := nv.bound
              have hdivlt : nv.val / 256 < UScalarTy.U64.size := by
                have := Nat.div_le_self nv.val 256
                have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
                omega
              exact hdivlt⟩ : Std.U64) := by
          simpa using UScalar.div_of_ne_zero nv (⟨256, by decide⟩ : Std.U64) (by decide)
        have hroom : rv.val.length + 1 < UScalarTy.Usize.size := by
          rw [hlen']; omega
        have hpush : rv.push (UScalar.cast .U8 (⟨nv.val % 256,
            by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64)) =
            .ok ⟨rv.val ++ [UScalar.cast .U8 (⟨nv.val % 256,
              by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64)], by simpa using hroom⟩ :=
          alloc.vec.Vec.push_of_lt rv _ hroom
        have hroomst : st.val + 1 < UScalarTy.Usize.size := by omega
        let st1 : Std.Usize := ⟨st.val + 1, hroomst⟩
        have hadd : st + (⟨1, by decide⟩ : Std.Usize) = Result.ok st1 := addOneOk st hroomst
        refine ⟨.cont ((⟨rv.val ++ [UScalar.cast .U8 (⟨nv.val % 256,
            by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64)], by simpa using hroom⟩ :
            alloc.vec.Vec Std.U8),
          (⟨nv.val / 256, by
            have := nv.bound
            have hdivlt : nv.val / 256 < UScalarTy.U64.size := by
              have := Nat.div_le_self nv.val 256
              have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
              omega
            exact hdivlt⟩ : Std.U64), st1), ?_⟩
        simp only [body, client.generation_bytes_loop0.body, nz, s16, ite_true,
          bind_ok, lift, hmod, hdiv, hpush, hadd]
      · have hnot : ¬ (st < (⟨16, by decide⟩ : Std.Usize)) := s16
        exact ⟨.done rv, by simp [body, client.generation_bytes_loop0.body, nz, hnot]⟩
    · have hnot : ¬ (nv > (⟨0, by decide⟩ : Std.U64)) := nz
      exact ⟨.done rv, by simp [body, client.generation_bytes_loop0.body, hnot]⟩
  have hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x := by
    rintro ⟨rv, nv, st⟩ y hx hcont
    have hlen' : rv.val.length = st.val := hx.1
    by_cases nz : nv > (⟨0, by decide⟩ : Std.U64)
    · by_cases s16 : st < (⟨16, by decide⟩ : Std.Usize)
      · have hst : st.val < 16 := s16
        have hmod : nv % (⟨256, by decide⟩ : Std.U64) =
            Result.ok (⟨nv.val % 256, by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64) := by
          simpa using UScalar.mod_of_ne_zero nv (⟨256, by decide⟩ : Std.U64) (by decide)
        have hdiv : nv / (⟨256, by decide⟩ : Std.U64) =
            Result.ok (⟨nv.val / 256, by
              have := nv.bound
              have hdivlt : nv.val / 256 < UScalarTy.U64.size := by
                have := Nat.div_le_self nv.val 256
                have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
                omega
              exact hdivlt⟩ : Std.U64) := by
          simpa using UScalar.div_of_ne_zero nv (⟨256, by decide⟩ : Std.U64) (by decide)
        have hroomst : st.val + 1 < UScalarTy.Usize.size := by omega
        let st1 : Std.Usize := ⟨st.val + 1, hroomst⟩
        have hadd : st + (⟨1, by decide⟩ : Std.Usize) = Result.ok st1 := addOneOk st hroomst
        have hstep := hcont
        simp only [body, client.generation_bytes_loop0.body, nz, s16, ite_true,
          bind_ok, lift, hmod, hdiv, hadd] at hstep
        -- inspect pushed result equality
        -- the pushed vector is determined; use injection through do result
        have hroom : rv.val.length + 1 < UScalarTy.Usize.size := by rw [hlen']; omega
        have hpush : rv.push (UScalar.cast .U8 (⟨nv.val % 256,
            by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64)) =
            .ok ⟨rv.val ++ [UScalar.cast .U8 (⟨nv.val % 256,
              by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64)], by simpa using hroom⟩ :=
          alloc.vec.Vec.push_of_lt rv _ hroom
        simp only [hpush] at hstep
        injection hstep with houter
        injection houter with hpair
        cases hpair
        dsimp [rank]
        simp only [st1]
        omega
      · have hnot : ¬ (st < (⟨16, by decide⟩ : Std.Usize)) := s16
        have hstep : body (rv, nv, st) = .ok (.done rv) := by
          simp [body, client.generation_bytes_loop0.body, nz, hnot]
        rw [hstep] at hcont
        simp at hcont
    · have hnot : ¬ (nv > (⟨0, by decide⟩ : Std.U64)) := nz
      have hstep : body (rv, nv, st) = .ok (.done rv) := by
        simp [body, client.generation_bytes_loop0.body, hnot]
      rw [hstep] at hcont
      simp at hcont
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post y := by
    rintro ⟨rv, nv, st⟩ y ⟨hlen', hle'⟩ hcont
    by_cases nz : nv > (⟨0, by decide⟩ : Std.U64)
    · by_cases s16 : st < (⟨16, by decide⟩ : Std.Usize)
      · have hst : st.val < 16 := s16
        -- cannot be done in this branch
        have hmod : nv % (⟨256, by decide⟩ : Std.U64) =
            Result.ok (⟨nv.val % 256, by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64) := by
          simpa using UScalar.mod_of_ne_zero nv (⟨256, by decide⟩ : Std.U64) (by decide)
        have hdiv : nv / (⟨256, by decide⟩ : Std.U64) =
            Result.ok (⟨nv.val / 256, by
              have := nv.bound
              have hdivlt : nv.val / 256 < UScalarTy.U64.size := by
                have := Nat.div_le_self nv.val 256
                have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
                omega
              exact hdivlt⟩ : Std.U64) := by
          simpa using UScalar.div_of_ne_zero nv (⟨256, by decide⟩ : Std.U64) (by decide)
        have hroom : rv.val.length + 1 < UScalarTy.Usize.size := by rw [hlen']; omega
        have hpush : rv.push (UScalar.cast .U8 (⟨nv.val % 256,
            by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64)) =
            .ok ⟨rv.val ++ [UScalar.cast .U8 (⟨nv.val % 256,
              by have := nv.bound; simp [hus] at *; omega⟩ : Std.U64)], by simpa using hroom⟩ :=
          alloc.vec.Vec.push_of_lt rv _ hroom
        have hroomst : st.val + 1 < UScalarTy.Usize.size := by omega
        let st1 : Std.Usize := ⟨st.val + 1, hroomst⟩
        have hadd : st + (⟨1, by decide⟩ : Std.Usize) = Result.ok st1 := addOneOk st hroomst
        have hbodyEq := hcont
        simp only [body, client.generation_bytes_loop0.body, nz, s16, ite_true,
          bind_ok, lift, hmod, hdiv, hpush, hadd] at hbodyEq
        simp at hbodyEq
      · have hnot : ¬ (st < (⟨16, by decide⟩ : Std.Usize)) := s16
        have hstep : body (rv, nv, st) = .ok (.done rv) := by
          simp [body, client.generation_bytes_loop0.body, nz, hnot]
        rw [hstep] at hcont
        injection hcont with hy
        injection hy with hy2
        subst hy2
        dsimp only [Post]
        dsimp only at hle'
        rw [hlen']
        exact hle'
    · have hnot : ¬ (nv > (⟨0, by decide⟩ : Std.U64)) := nz
      have hstep : body (rv, nv, st) = .ok (.done rv) := by
        simp [body, client.generation_bytes_loop0.body, hnot]
      rw [hstep] at hcont
      injection hcont with hy
      injection hy with hy2
      subst hy2
      dsimp only [Post]
      dsimp only at hle'
      rw [hlen']
      exact hle'
  have hrun := RequestTotalLaws.loop_total_of_invariant_post body Inv rank Post
    hInv hfit hbody hrank hdone
  obtain ⟨out, eq, post⟩ := hrun (rev, n, steps) ⟨hlen, hle⟩
  refine ⟨out, ?_, post⟩
  simpa [client.generation_bytes_loop0, body] using eq

private theorem generation_bytes_loop1_step
    (rev : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec Std.U8) (iv : Std.Usize)
    (hiv : iv.val ≤ rev.val.length) (hpos : 0 < iv.val)
    (hroomp : out.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out1 iv1, iv1.val + 1 = iv.val ∧ out1.val.length = out.val.length + 1 ∧
      client.generation_bytes_loop1.body rev out iv = .ok (.cont (out1, iv1)) := by
  have hivb := iv.bound
  let iv1 : Std.Usize := ⟨iv.val - 1, by omega⟩
  have hsub : iv - (⟨1, by decide⟩ : Std.Usize) = Result.ok iv1 := by
    simpa [iv1] using UScalar.sub_of_le iv (⟨1, by decide⟩ : Std.Usize) (by show 1 ≤ iv.val; omega)
  have hidxlt : iv1.val < rev.val.length := by simp [iv1]; omega
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) rev iv1 =
      Result.ok (rev.val[iv1.val]'hidxlt) := by
    rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
    exact Slice.index_usize_of_lt _ _ hidxlt
  have hpush : alloc.vec.Vec.push out (rev.val[iv1.val]'hidxlt) =
      Result.ok ⟨out.val ++ [rev.val[iv1.val]'hidxlt], by simpa using hroomp⟩ :=
    alloc.vec.Vec.push_of_lt out _ hroomp
  refine ⟨⟨out.val ++ [rev.val[iv1.val]'hidxlt], by simpa using hroomp⟩, iv1, ?_, ?_, ?_⟩
  · simp [iv1]; omega
  · simp only [List.length_append, List.length_singleton]
  · simp only [client.generation_bytes_loop1.body,
      show iv > (⟨0, by decide⟩ : Std.Usize) from hpos, ite_true, bind_ok, hidx, hsub, hpush]

private theorem generation_bytes_loop1_total
    (rev : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec Std.U8) (i : Std.Usize)
    (hlen : rev.val.length ≤ 16) (hi : i.val ≤ rev.val.length)
    (hout : out.val.length + i.val = rev.val.length) :
    ∃ result, client.generation_bytes_loop1 rev out i = .ok result ∧
      result.val.length = out.val.length + i.val := by
  have hus : UScalarTy.Usize.size = 18446744073709551616 := rfl
  let body : (alloc.vec.Vec Std.U8 × Std.Usize) →
      Result (ControlFlow (alloc.vec.Vec Std.U8 × Std.Usize) (alloc.vec.Vec Std.U8)) :=
    fun x => client.generation_bytes_loop1.body rev x.1 x.2
  let Inv : (alloc.vec.Vec Std.U8 × Std.Usize) → Prop :=
    fun x => x.2.val ≤ rev.val.length ∧ x.1.val.length + x.2.val = rev.val.length
  let Post : alloc.vec.Vec Std.U8 → Prop :=
    fun result => result.val.length = out.val.length + i.val
  let rank : (alloc.vec.Vec Std.U8 × Std.Usize) → Nat := fun x => x.2.val
  have hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y := by
    rintro ⟨ov, iv⟩ hx y hcont
    dsimp only [Inv] at hx ⊢
    obtain ⟨hiv, hsum⟩ := hx
    by_cases positive : iv > (⟨0, by decide⟩ : Std.Usize)
    · have hpos : 0 < iv.val := positive
      have hroomp : ov.val.length + 1 < UScalarTy.Usize.size := by omega
      obtain ⟨out1, iv1, hiv1, hout1, hstep⟩ :=
        generation_bytes_loop1_step rev ov iv hiv hpos hroomp
      change client.generation_bytes_loop1.body rev ov iv = .ok (.cont y) at hcont
      rw [hstep] at hcont
      injection hcont with hpair
      injection hpair with htuple
      cases htuple
      refine ⟨?_, ?_⟩
      · show iv1.val ≤ rev.val.length; omega
      · show out1.val.length + iv1.val = rev.val.length; omega
    · have hnot : ¬ (iv > (⟨0, by decide⟩ : Std.Usize)) := positive
      have hstep : body (ov, iv) = .ok (.done ov) := by
        simp [body, client.generation_bytes_loop1.body, hnot]
      rw [hstep] at hcont
      simp at hcont
  have hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x := by
    rintro ⟨ov, iv⟩ hx
    dsimp only [Inv] at hx
    change iv.val + 1 ≤ UScalarTy.Usize.size - iv.val
    omega
  have hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow := by
    rintro ⟨ov, iv⟩ hx
    dsimp only [Inv] at hx
    obtain ⟨hiv, hsum⟩ := hx
    by_cases positive : iv > (⟨0, by decide⟩ : Std.Usize)
    · have hpos : 0 < iv.val := positive
      have hroomp : ov.val.length + 1 < UScalarTy.Usize.size := by omega
      obtain ⟨out1, iv1, hiv1, hout1, hstep⟩ :=
        generation_bytes_loop1_step rev ov iv hiv hpos hroomp
      exact ⟨.cont (out1, iv1), by simpa [body] using hstep⟩
    · have hnot : ¬ (iv > (⟨0, by decide⟩ : Std.Usize)) := positive
      exact ⟨.done ov, by simp [body, client.generation_bytes_loop1.body, hnot]⟩
  have hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x := by
    rintro ⟨ov, iv⟩ y hx hcont
    dsimp only [Inv] at hx
    obtain ⟨hiv, hsum⟩ := hx
    by_cases positive : iv > (⟨0, by decide⟩ : Std.Usize)
    · have hpos : 0 < iv.val := positive
      have hroomp : ov.val.length + 1 < UScalarTy.Usize.size := by omega
      obtain ⟨out1, iv1, hiv1, hout1, hstep⟩ :=
        generation_bytes_loop1_step rev ov iv hiv hpos hroomp
      change client.generation_bytes_loop1.body rev ov iv = .ok (.cont y) at hcont
      rw [hstep] at hcont
      injection hcont with hpair
      injection hpair with htuple
      cases htuple
      dsimp only [rank]
      omega
    · have hnot : ¬ (iv > (⟨0, by decide⟩ : Std.Usize)) := positive
      have hstep : body (ov, iv) = .ok (.done ov) := by
        simp [body, client.generation_bytes_loop1.body, hnot]
      rw [hstep] at hcont
      simp at hcont
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post y := by
    rintro ⟨ov, iv⟩ y hx hcont
    dsimp only [Inv] at hx
    dsimp only [Post]
    obtain ⟨hiv, hsum⟩ := hx
    by_cases positive : iv > (⟨0, by decide⟩ : Std.Usize)
    · have hpos : 0 < iv.val := positive
      have hroomp : ov.val.length + 1 < UScalarTy.Usize.size := by omega
      obtain ⟨out1, iv1, hiv1, hout1, hstep⟩ :=
        generation_bytes_loop1_step rev ov iv hiv hpos hroomp
      change client.generation_bytes_loop1.body rev ov iv = .ok (.done y) at hcont
      rw [hstep] at hcont
      simp at hcont
    · have hnot : ¬ (iv > (⟨0, by decide⟩ : Std.Usize)) := positive
      have hzero : iv.val = 0 := by
        have hle : iv.val ≤ 0 := Nat.le_of_not_lt hnot
        omega
      have hstep : body (ov, iv) = .ok (.done ov) := by
        simp [body, client.generation_bytes_loop1.body, hnot]
      rw [hstep] at hcont
      injection hcont with hy
      injection hy with hy2
      cases hy2
      omega
  have hrun := RequestTotalLaws.loop_total_of_invariant_post body Inv rank Post
    hInv hfit hbody hrank hdone
  obtain ⟨result, eq, post⟩ := hrun (out, i) ⟨hi, hout⟩
  refine ⟨result, ?_, post⟩
  simpa [client.generation_bytes_loop1, body] using eq

theorem generation_bytes_total (value : Std.U64) :
    Total (client.generation_bytes value) := by
  unfold client.generation_bytes
  by_cases small : value < (⟨256, by decide⟩ : Std.U64)
  · rw [ite_eq_left small]
    by_cases positive : value > (⟨0, by decide⟩ : Std.U64)
    · rw [ite_eq_left positive]
      have room : (alloc.vec.Vec.new Std.U8).val.length + 1 < UScalarTy.Usize.size := by
        show 1 < UScalarTy.Usize.size; decide
      have hpush := alloc.vec.Vec.push_of_lt (alloc.vec.Vec.new Std.U8)
        (UScalar.cast .U8 value) room
      exact ⟨_, by simpa only [lift, bind_ok] using hpush⟩
    · rw [ite_eq_right positive]
      exact ⟨_, rfl⟩
  · rw [ite_eq_right small]
    have hlen0 : (alloc.vec.Vec.new Std.U8).val.length = (⟨0, by decide⟩ : Std.Usize).val := rfl
    have hle0 : (⟨0, by decide⟩ : Std.Usize).val ≤ 16 := by decide
    obtain ⟨rev, hrev, hrevlen⟩ :=
      generation_bytes_loop0_total (alloc.vec.Vec.new Std.U8) value (⟨0, by decide⟩) hlen0 hle0
    have hi : (alloc.vec.Vec.len rev).val ≤ rev.val.length := by
      show rev.val.length ≤ rev.val.length; exact Nat.le_refl _
    have hout : (alloc.vec.Vec.new Std.U8).val.length + (alloc.vec.Vec.len rev).val =
        rev.val.length := by
      show 0 + rev.val.length = rev.val.length; omega
    obtain ⟨result, hresult, _⟩ :=
      generation_bytes_loop1_total rev (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.len rev)
        hrevlen hi hout
    refine ⟨result, ?_⟩
    simp only [hrev, bind_ok, hresult]

-- ---------------------------------------------------------------------------
-- Anchor validation and dispatch.

private theorem validate_anchor_at_loop_total
    (anchors : Slice name.Name) (index : Std.Usize)
    (hidx : index.val < anchors.val.length) (i : Std.Usize) (hi : i.val ≤ index.val) :
    ∃ b, client.Client.validate_anchor_at_loop anchors index i = .ok b := by
  let body : Std.Usize → Result (ControlFlow Std.Usize
      (core.result.Result Unit client.ClientError)) :=
    fun j => client.Client.validate_anchor_at_loop.body anchors index j
  have hbody : ∀ j, j.val ≤ index.val → ∃ flow, body j = .ok flow := by
    intro j hj
    by_cases lt : j < index
    · have hjlt : j.val < index.val := lt
      have hjltA : j.val < anchors.val.length := by omega
      have hidxA : j.val < anchors.val.length := by omega
      have hidxj : Slice.index_usize anchors j = .ok (anchors.val[j.val]'hjltA) :=
        Slice.index_usize_of_lt anchors j hjltA
      have hidxi : Slice.index_usize anchors index = .ok (anchors.val[index.val]'hidx) :=
        Slice.index_usize_of_lt anchors index hidx
      have heq := nameEquality (anchors.val[j.val]'hjltA) (anchors.val[index.val]'hidx)
      cases hdec : decide ((anchors.val[j.val]'hjltA).segments.val =
          (anchors.val[index.val]'hidx).segments.val) with
      | true =>
        have hstep : body j = .ok (.done (.Err client.ClientError.DuplicateAnchor)) := by
          simp only [body, client.Client.validate_anchor_at_loop.body, lt, ite_true,
            hidxj, hidxi, heq, hdec, bind_ok, ite_true]
        exact ⟨_, hstep⟩
      | false =>
        have hroom : j.val + 1 < UScalarTy.Usize.size := by
          have := anchors.bound; omega
        let j1 : Std.Usize := ⟨j.val + 1, hroom⟩
        have hadd : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok j1 := addOneOk j hroom
        have hstep : body j = .ok (.cont j1) := by
          simp only [body, client.Client.validate_anchor_at_loop.body, lt, ite_true,
            hidxj, hidxi, heq, hdec, bind_ok, Bool.false_eq_true, ite_false, hadd]
        exact ⟨_, hstep⟩
    · have hnot : ¬ (j < index) := lt
      have hdone : body j = .ok (.done (.Ok ())) := by
        simp [body, client.Client.validate_anchor_at_loop.body, hnot]
      exact ⟨_, hdone⟩
  have hcont : ∀ x y, x.val ≤ index.val → body x = .ok (.cont y) →
      y.val ≤ index.val ∧ y.val = x.val + 1 ∧ x.val < index.val := by
    intro x y hx hc
    by_cases lt : x < index
    · have hxlt : x.val < index.val := lt
      have hxltA : x.val < anchors.val.length := by omega
      have hidxX : Slice.index_usize anchors x = .ok (anchors.val[x.val]'hxltA) :=
        Slice.index_usize_of_lt anchors x hxltA
      have hidxx : Slice.index_usize anchors index = .ok (anchors.val[index.val]'hidx) :=
        Slice.index_usize_of_lt anchors index hidx
      have heq := nameEquality (anchors.val[x.val]'hxltA) (anchors.val[index.val]'hidx)
      -- inspect the cont equality
      have hstep := hc
      simp only [body, client.Client.validate_anchor_at_loop.body, lt, ite_true,
        hidxX, hidxx, heq, bind_ok] at hstep
      by_cases hdec : decide ((anchors.val[x.val]'hxltA).segments.val =
          (anchors.val[index.val]'hidx).segments.val) = true
      · simp only [hdec, ite_true] at hstep
        simp at hstep
      · have hfalse : decide ((anchors.val[x.val]'hxltA).segments.val =
            (anchors.val[index.val]'hidx).segments.val) = false := by
          cases h : decide ((anchors.val[x.val]'hxltA).segments.val =
            (anchors.val[index.val]'hidx).segments.val) <;>
            simp_all
        simp only [hfalse, Bool.false_eq_true, ite_false] at hstep
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have := anchors.bound; omega
        let x1 : Std.Usize := ⟨x.val + 1, hroom⟩
        have hadd : x + (⟨1, by decide⟩ : Std.Usize) = Result.ok x1 := addOneOk x hroom
        simp only [hadd, bind_ok] at hstep
        injection hstep with hy
        injection hy with hy2
        subst y
        exact ⟨by show x1.val ≤ index.val; simp [x1]; omega, by simp [x1], hxlt⟩
    · have hcond : ¬ (x < index) := lt
      have hstep : body x = .ok (.done (.Ok ())) := by
        simp [body, client.Client.validate_anchor_at_loop.body, hcond]
      rw [hstep] at hc
      simp at hc
  have hrun : ∀ x : Std.Usize, x.val ≤ index.val → Total (loop body x) := by
    apply RequestTotalLaws.loop_total_index body (fun x : Std.Usize => x) index
    · intro x; rfl
    · show index.val < UScalarTy.Usize.size
      have := anchors.bound; omega
    · intro x hx; exact hbody x hx
    · intro x y hx hc; exact hcont x y hx hc
    · intro x hx; exact hx
  unfold client.Client.validate_anchor_at_loop
  exact hrun i hi

private theorem validate_anchor_at_total (c : client.Client) (anchors : Slice name.Name)
    (index : Std.Usize) (hidx : index.val < anchors.val.length) :
    ∃ r, client.Client.validate_anchor_at c anchors index = .ok r := by
  obtain ⟨b, hb, _⟩ := FlowSupport.client_valid_anchor_exact c (anchors.val[index.val]'hidx)
  have hidx_ok : Slice.index_usize anchors index = .ok (anchors.val[index.val]'hidx) :=
    Slice.index_usize_of_lt anchors index hidx
  unfold client.Client.validate_anchor_at
  rw [hidx_ok]
  simp only [bind_ok]
  cases b with
  | true =>
    obtain ⟨res, hloop⟩ := validate_anchor_at_loop_total anchors index hidx
      (⟨0, by decide⟩ : Std.Usize) (by simp)
    simp [hb, hloop]
  | false =>
    exact ⟨.Err client.ClientError.InvalidAnchor, by simp [hb]⟩

private theorem validate_anchors_total (c : client.Client) (anchors : Slice name.Name) :
    ∃ r, client.Client.validate_anchors c anchors = .ok r := by
  let body : Std.Usize → Result (ControlFlow Std.Usize
      (core.result.Result Unit client.ClientError)) :=
    fun i => client.Client.validate_anchors_loop.body c anchors i
  have hbody : ∀ i, i.val ≤ anchors.val.length → ∃ flow, body i = .ok flow := by
    intro i hi
    by_cases lt : i.val < anchors.val.length
    · have hlt : i.val < anchors.val.length := lt
      obtain ⟨r, hr⟩ := validate_anchor_at_total c anchors i hlt
      cases r with
      | Ok u =>
        cases u
        have hcond : i < Slice.len anchors := hlt
        have hroom : i.val + 1 < UScalarTy.Usize.size := by
          have := anchors.bound; omega
        let i1 : Std.Usize := ⟨i.val + 1, hroom⟩
        have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := addOneOk i hroom
        refine ⟨.cont i1, ?_⟩
        simp only [body, client.Client.validate_anchors_loop.body, hcond, ite_true,
          bind_ok, hr, hadd]
      | Err e =>
        have hcond : i < Slice.len anchors := hlt
        refine ⟨.done (.Err e), ?_⟩
        simp only [body, client.Client.validate_anchors_loop.body, hcond, ite_true,
          bind_ok, hr]
    · have hnot : ¬ (i < Slice.len anchors) := by
        show ¬ i.val < anchors.val.length; exact lt
      exact ⟨.done (.Ok ()), by simp [body, client.Client.validate_anchors_loop.body, hnot]⟩
  have hcont : ∀ x y, x.val ≤ anchors.val.length → body x = .ok (.cont y) →
      y.val ≤ anchors.val.length ∧ y.val = x.val + 1 ∧ x.val < anchors.val.length := by
    intro x y hx hc
    by_cases lt : x.val < anchors.val.length
    · have hxlt : x.val < anchors.val.length := lt
      obtain ⟨r, hr⟩ := validate_anchor_at_total c anchors x hxlt
      cases r with
      | Ok u =>
        cases u
        have hcond : x < Slice.len anchors := hxlt
        have hstep := hc
        simp only [body, client.Client.validate_anchors_loop.body, hcond, ite_true,
          bind_ok, hr] at hstep
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have := anchors.bound; omega
        let x1 : Std.Usize := ⟨x.val + 1, hroom⟩
        have hadd : x + (⟨1, by decide⟩ : Std.Usize) = Result.ok x1 := addOneOk x hroom
        simp only [hadd, bind_ok] at hstep
        injection hstep with hy
        injection hy with hy2
        subst y
        exact ⟨by show x1.val ≤ anchors.val.length; simp [x1]; omega, by simp [x1], hxlt⟩
      | Err e =>
        have hcond : x < Slice.len anchors := hxlt
        have hstep := hc
        simp only [body, client.Client.validate_anchors_loop.body, hcond, ite_true,
          bind_ok, hr] at hstep
        simp at hstep
    · have hcond : ¬ (x < Slice.len anchors) := by
        show ¬ x.val < anchors.val.length; exact lt
      have hstep : body x = .ok (.done (.Ok ())) := by
        simp [body, client.Client.validate_anchors_loop.body, hcond]
      rw [hstep] at hc
      simp at hc
  have hrun : ∀ x : Std.Usize, x.val ≤ anchors.val.length → Total (loop body x) := by
    apply RequestTotalLaws.loop_total_index body (fun x : Std.Usize => x)
      (Slice.len anchors)
    · intro x; rfl
    · exact anchors.bound
    · intro x hx; exact hbody x hx
    · intro x y hx hc; exact hcont x y hx hc
    · intro x hx; exact hx
  exact hrun (⟨0, by decide⟩ : Std.Usize) (by simp)

theorem validate_anchors_total' (c : client.Client) (anchors : alloc.vec.Vec name.Name) :
    ∃ r, client.Client.validate_anchors c anchors = .ok r :=
  validate_anchors_total c anchors

theorem dispatch_no_service_exact (c : client.Client) (anchors : alloc.vec.Vec name.Name)
    (maximum : context.Profile) (h : c.catalog.service = none) :
    client.Client.dispatch c anchors maximum =
      .ok (.Err client.ClientError.NoService, c) :=
  Client.dispatch_no_service c anchors maximum h

theorem dispatch_empty_exact (c : client.Client) (anchors : alloc.vec.Vec name.Name)
    (maximum : context.Profile) (service : name.Text)
    (hservice : c.catalog.service = some service) (hempty : anchors.val = []) :
    client.Client.dispatch c anchors maximum =
      .ok (.Err client.ClientError.EmptyAnchors, c) :=
  Client.dispatch_empty_anchors c anchors maximum service hservice hempty

theorem dispatch_too_many_exact (c : client.Client) (anchors : alloc.vec.Vec name.Name)
    (maximum : context.Profile) (service : name.Text)
    (hservice : c.catalog.service = some service)
    (hempty : anchors.val ≠ []) (hbig : 1024 < anchors.val.length) :
    client.Client.dispatch c anchors maximum =
      .ok (.Err client.ClientError.TooManyAnchors, c) := by
  have hnempty : alloc.vec.Vec.is_empty anchors = .ok false := by
    simp [alloc.vec.Vec.is_empty, hempty]
  exact FlowSupport.client_dispatch_too_many_anchors c anchors maximum service hservice
    hnempty hbig

theorem dispatch_validate_error_exact (c : client.Client) (anchors : alloc.vec.Vec name.Name)
    (maximum : context.Profile) (service : name.Text) (error : client.ClientError)
    (hservice : c.catalog.service = some service)
    (hnonempty : anchors.val ≠ []) (hmax : anchors.val.length ≤ 1024)
    (hvalidate : client.Client.validate_anchors c anchors = .ok (.Err error)) :
    client.Client.dispatch c anchors maximum = .ok (.Err error, c) :=
  AuthzProof.ClientGatewayLaws.ClientExtra.dispatch_invalid_anchor c anchors maximum service error
    hservice hnonempty hmax hvalidate

theorem advance_generation_none (c : client.Client)
    (hnone : client.generation_value c.generation = .ok none) :
    client.Client.advance_generation c =
      .ok (.Err client.ClientError.GenerationExhausted, c) := by
  unfold client.Client.advance_generation
  simp [alloc.vec.Vec.deref_eq, hnone]

theorem advance_generation_exhausted (c : client.Client) (value : Std.U64)
    (hsome : client.generation_value c.generation = .ok (some value))
    (hge : 9007199254740991 ≤ value.val) :
    client.Client.advance_generation c =
      .ok (.Err client.ClientError.GenerationExhausted, c) := by
  unfold client.Client.advance_generation
  have hmg : client.max_generation = .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
  have hle : (⟨9007199254740991, by decide⟩ : Std.U64) ≤ value := hge
  simp [alloc.vec.Vec.deref_eq, hsome, hmg, hle]

theorem advance_generation_success (c : client.Client) (value inc : Std.U64)
    (gen : alloc.vec.Vec Std.U8)
    (hsome : client.generation_value c.generation = .ok (some value))
    (hlt : value.val < 9007199254740991)
    (hinc : value + (⟨1, by decide⟩ : Std.U64) = Result.ok inc)
    (hbytes : client.generation_bytes inc = Result.ok gen) :
    client.Client.advance_generation c =
      .ok (.Ok (), { c with generation := gen }) := by
  unfold client.Client.advance_generation
  have hmg : client.max_generation = .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
  have hnotle : ¬ (⟨9007199254740991, by decide⟩ : Std.U64) ≤ value := by
    show ¬ 9007199254740991 ≤ value.val; omega
  simp [alloc.vec.Vec.deref_eq, hsome, hmg, hnotle, hinc, hbytes]

theorem advance_generation_total (c : client.Client) :
    Total (client.Client.advance_generation c) := by
  have hgen := generation_value_total c.generation
  obtain ⟨o, ho⟩ := hgen
  unfold client.Client.advance_generation
  simp only [alloc.vec.Vec.deref_eq, ho, bind_ok]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some value =>
    have hmg : client.max_generation = .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
    simp only [hmg, bind_ok]
    by_cases ge : 9007199254740991 ≤ value.val
    · have hle : (⟨9007199254740991, by decide⟩ : Std.U64) ≤ value := ge
      simp only [hle, ite_true]
      exact ⟨_, rfl⟩
    · have hnotle : ¬ (⟨9007199254740991, by decide⟩ : Std.U64) ≤ value := by
        show ¬ 9007199254740991 ≤ value.val; omega
      have hroom : value.val + 1 < UScalarTy.U64.size := by
        have := value.bound
        have h64 : UScalarTy.U64.size = 18446744073709551616 := rfl
        omega
      let inc : Std.U64 := ⟨value.val + 1, hroom⟩
      have hinc : value + (⟨1, by decide⟩ : Std.U64) = Result.ok inc := by
        simpa [inc] using UScalar.add_of_lt value (⟨1, by decide⟩ : Std.U64) hroom
      obtain ⟨v, hv⟩ := generation_bytes_total inc
      rw [ite_eq_right hnotle]
      simp only [hinc, bind_ok, hv]
      exact ⟨_, rfl⟩

theorem dispatch_advance_error_exact' (c c1 : client.Client)
    (anchors : alloc.vec.Vec name.Name) (maximum : context.Profile)
    (service : name.Text) (error : client.ClientError)
    (hservice : c.catalog.service = some service)
    (hnonempty : anchors.val ≠ []) (hmax : anchors.val.length ≤ 1024)
    (hvalidate : client.Client.validate_anchors c anchors = .ok (.Ok ()))
    (hadvance : client.Client.advance_generation c = .ok (.Err error, c1)) :
    client.Client.dispatch c anchors maximum = .ok (.Err error, c1) :=
  AuthzProof.ClientGatewayLaws.ClientExtra.dispatch_advance_error c c1 anchors maximum service error
    hservice hnonempty hmax hvalidate hadvance

theorem dispatch_success_exact (c c1 : client.Client)
    (anchors : alloc.vec.Vec name.Name) (maximum : context.Profile)
    (service : name.Text)
    (hservice : c.catalog.service = some service)
    (hnonempty : anchors.val ≠ [])
    (hmax : anchors.val.length ≤ 1024)
    (hvalidate : client.Client.validate_anchors c anchors = .ok (.Ok ()))
    (hadvance : client.Client.advance_generation c = .ok (.Ok (), c1)) :
    client.Client.dispatch c anchors maximum =
      .ok (.Ok (
        { service := service, anchors := anchors, maximum := maximum, floor := c1.floor },
        { service := service, session := c1.session, generation := c1.generation,
          maximum := maximum, floor := c1.floor, consumed := false }),
        { c1 with pending := true }) := by
  unfold client.Client.dispatch
  have hs : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have hemp : alloc.vec.Vec.is_empty anchors = .ok false := by
    simp [alloc.vec.Vec.is_empty, hnonempty]
  have hnotbig : ¬ (alloc.vec.Vec.len anchors > (⟨1024, by decide⟩ : Std.Usize)) := by
    show ¬ (1024 < anchors.val.length); omega
  have hmax : client.max_anchors = .ok (⟨1024, by decide⟩ : Std.Usize) := rfl
  have hva : alloc.vec.Vec.deref anchors = anchors := alloc.vec.Vec.deref_eq anchors
  simp only [hs, bind_ok, textClone service, hemp, Bool.false_eq_true, ite_false,
    hmax, bind_ok, hnotbig, hva, hvalidate, Primitives.branch_exact, bind_ok,
    hadvance, bind_ok, textClone c1.session, bytesClone c1.generation,
    optTextClone c1.floor, bind_ok]

theorem dispatch_total (c : client.Client) (anchors : alloc.vec.Vec name.Name)
    (maximum : context.Profile) :
    Total (client.Client.dispatch c anchors maximum) := by
  cases hservice : c.catalog.service with
  | none => exact ⟨_, dispatch_no_service_exact c anchors maximum hservice⟩
  | some service =>
    cases hempty : anchors.val with
    | nil =>
      have hlen : anchors.val = [] := hempty
      exact ⟨_, dispatch_empty_exact c anchors maximum service hservice hlen⟩
    | cons head tail =>
      have hnonempty : anchors.val ≠ [] := by simp [hempty]
      by_cases big : 1024 < anchors.val.length
      · exact ⟨_, dispatch_too_many_exact c anchors maximum service hservice hnonempty big⟩
      · have hmax : anchors.val.length ≤ 1024 := by omega
        obtain ⟨vr, hvr⟩ := validate_anchors_total c anchors
        cases vr with
        | Err e =>
          exact ⟨_, dispatch_validate_error_exact c anchors maximum service e
            hservice hnonempty hmax hvr⟩
        | Ok u =>
          cases u
          obtain ⟨pair, hpair⟩ := advance_generation_total c
          obtain ⟨r, c1⟩ := pair
          cases r with
          | Err e =>
            exact ⟨_, dispatch_advance_error_exact' c c1 anchors maximum service e
              hservice hnonempty hmax hvr hpair⟩
          | Ok u2 =>
            cases u2
            exact ⟨_, dispatch_success_exact c c1 anchors maximum service
              hservice hnonempty hmax hvr hpair⟩

-- ---------------------------------------------------------------------------
-- Receive: ticket, envelope and catalog checks; refresh advice; exact state.

theorem etag_refresh_none (c : client.Client) (stamp : context.Stamp)
    (h : c.loaded_etag = none) :
    client.Client.etag_refresh c stamp =
      .ok (client.RefreshAction.None,
        { c with loaded_etag := some stamp.descriptor_etag }) := by
  unfold client.Client.etag_refresh
  simp [h, textClone]

theorem etag_refresh_same (c : client.Client) (stamp : context.Stamp) (loaded : name.Text)
    (h : c.loaded_etag = some loaded) (heq : loaded = stamp.descriptor_etag) :
    client.Client.etag_refresh c stamp =
      .ok (client.RefreshAction.None, c) := by
  subst loaded
  unfold client.Client.etag_refresh
  have hn : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      stamp.descriptor_etag stamp.descriptor_etag = .ok false := by rw [textNe_ok]; simp
  simp [h, hn]

theorem etag_refresh_changed (c : client.Client) (stamp : context.Stamp) (loaded : name.Text)
    (h : c.loaded_etag = some loaded) (hne : loaded ≠ stamp.descriptor_etag) :
    client.Client.etag_refresh c stamp =
      .ok (client.RefreshAction.RefreshDescriptors, c) := by
  unfold client.Client.etag_refresh
  have hn : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText loaded
      stamp.descriptor_etag = .ok true := by rw [textNe_ok]; simp [hne]
  simp [h, hn]

theorem receive_missing_token_reject (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val = []) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now :=
  ClientGatewayLaws.ClientExtra.receive_empty_token c t resp now service
    hconsumed hcurrent hservice htoken

theorem receive_missing_subject_reject (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val = []) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok true := by
    rw [textIsEmpty]; simp [hsubject]
  simp [hconsumed, hcurrent, hsome, textClone, htok, hsub]

theorem receive_missing_etag_reject (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val ≠ [])
    (hetag : resp.stamp.descriptor_etag.val = []) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok false := by
    rw [textIsEmpty]; simp [hsubject]
  have htag : name.Text.is_empty resp.stamp.descriptor_etag = .ok true := by
    rw [textIsEmpty]; simp [hetag]
  simp [hconsumed, hcurrent, hsome, textClone, htok, hsub, htag]

theorem receive_service_mismatch_reject (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val ≠ [])
    (hetag : resp.stamp.descriptor_etag.val ≠ [])
    (hmismatch : resp.stamp.service ≠ service) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok false := by
    rw [textIsEmpty]; simp [hsubject]
  have htag : name.Text.is_empty resp.stamp.descriptor_etag = .ok false := by
    rw [textIsEmpty]; simp [hetag]
  have hne : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service service = .ok true := by
    rw [textNe_ok]; simp [hmismatch]
  simp [hconsumed, hcurrent, hsome, textClone, htok, hsub, htag, hne]

theorem receive_ticket_service_mismatch_reject (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val ≠ [])
    (hetag : resp.stamp.descriptor_etag.val ≠ [])
    (hsame : resp.stamp.service = service)
    (hmismatch : resp.stamp.service ≠ t.service) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok false := by
    rw [textIsEmpty]; simp [hsubject]
  have htag : name.Text.is_empty resp.stamp.descriptor_etag = .ok false := by
    rw [textIsEmpty]; simp [hetag]
  have hsameRes : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service service = .ok false := by
    rw [textNe_ok]; simp [hsame]
  have hne : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service t.service = .ok true := by
    rw [textNe_ok]; simp [hmismatch]
  simp [hconsumed, hcurrent, hsome, textClone, htok, hsub, htag, hsameRes, hne]

theorem receive_profile_reject (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val ≠ [])
    (hetag : resp.stamp.descriptor_etag.val ≠ [])
    (hsame : resp.stamp.service = service)
    (hticket : resp.stamp.service = t.service)
    (hprofile : client.profile_within resp.profile t.maximum = .ok false) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok false := by
    rw [textIsEmpty]; simp [hsubject]
  have htag : name.Text.is_empty resp.stamp.descriptor_etag = .ok false := by
    rw [textIsEmpty]; simp [hetag]
  have hsameRes : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service service = .ok false := by rw [textNe_ok]; simp [hsame]
  have hsameTicket : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service t.service = .ok false := by rw [textNe_ok]; simp [hticket]
  simp [hconsumed, hcurrent, hsome, textClone, htok, hsub, htag,
    hsameRes, hsameTicket, hprofile]

theorem receive_expired_reject (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val ≠ [])
    (hetag : resp.stamp.descriptor_etag.val ≠ [])
    (hsame : resp.stamp.service = service)
    (hticket : resp.stamp.service = t.service)
    (hprofile : client.profile_within resp.profile t.maximum = .ok true)
    (hexpired : client.timestamp_after resp.stamp.expires now = .ok false) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok false := by
    rw [textIsEmpty]; simp [hsubject]
  have htag : name.Text.is_empty resp.stamp.descriptor_etag = .ok false := by
    rw [textIsEmpty]; simp [hetag]
  have hsameRes : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service service = .ok false := by rw [textNe_ok]; simp [hsame]
  have hsameTicket : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service t.service = .ok false := by rw [textNe_ok]; simp [hticket]
  simp [hconsumed, hcurrent, hsome, textClone, htok, hsub, htag,
    hsameRes, hsameTicket, hprofile, hexpired]

theorem receive_too_many_contexts_reject (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val ≠ [])
    (hetag : resp.stamp.descriptor_etag.val ≠ [])
    (hsame : resp.stamp.service = service)
    (hticket : resp.stamp.service = t.service)
    (hprofile : client.profile_within resp.profile t.maximum = .ok true)
    (hlive : client.timestamp_after resp.stamp.expires now = .ok true)
    (hbig : 4096 < resp.contexts.val.length) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok false := by
    rw [textIsEmpty]; simp [hsubject]
  have htag : name.Text.is_empty resp.stamp.descriptor_etag = .ok false := by
    rw [textIsEmpty]; simp [hetag]
  have hsameRes : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service service = .ok false := by rw [textNe_ok]; simp [hsame]
  have hsameTicket : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service t.service = .ok false := by rw [textNe_ok]; simp [hticket]
  have hmax : client.max_contexts = .ok (⟨4096, by decide⟩ : Std.Usize) := rfl
  have hgt : alloc.vec.Vec.len resp.contexts > (⟨4096, by decide⟩ : Std.Usize) := hbig
  simp [hconsumed, hcurrent, hsome, textClone, htok, hsub, htag,
    hsameRes, hsameTicket, hprofile, hlive, hmax, hgt]

theorem receive_invalid_key_sets_reject (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val ≠ [])
    (hetag : resp.stamp.descriptor_etag.val ≠ [])
    (hsame : resp.stamp.service = service)
    (hticket : resp.stamp.service = t.service)
    (hprofile : client.profile_within resp.profile t.maximum = .ok true)
    (hlive : client.timestamp_after resp.stamp.expires now = .ok true)
    (hsmall : resp.contexts.val.length ≤ 4096)
    (hbadkeys : client.valid_key_sets (alloc.vec.Vec.deref resp.key_sets) = .ok false) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok false := by
    rw [textIsEmpty]; simp [hsubject]
  have htag : name.Text.is_empty resp.stamp.descriptor_etag = .ok false := by
    rw [textIsEmpty]; simp [hetag]
  have hsameRes : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service service = .ok false := by rw [textNe_ok]; simp [hsame]
  have hsameTicket : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service t.service = .ok false := by rw [textNe_ok]; simp [hticket]
  have hmax : client.max_contexts = .ok (⟨4096, by decide⟩ : Std.Usize) := rfl
  have hnotgt : ¬ (alloc.vec.Vec.len resp.contexts > (⟨4096, by decide⟩ : Std.Usize)) := by
    show ¬ 4096 < resp.contexts.val.length; omega
  have hbad : client.valid_key_sets resp.key_sets = .ok false := hbadkeys
  simp [hconsumed, hcurrent, hsome, textClone, htok, hsub, htag,
    hsameRes, hsameTicket, hprofile, hlive, hmax, hbad]

theorem receive_context_collision_reject (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val ≠ [])
    (hetag : resp.stamp.descriptor_etag.val ≠ [])
    (hsame : resp.stamp.service = service)
    (hticket : resp.stamp.service = t.service)
    (hprofile : client.profile_within resp.profile t.maximum = .ok true)
    (hlive : client.timestamp_after resp.stamp.expires now = .ok true)
    (hsmall : resp.contexts.val.length ≤ 4096)
    (hgoodkeys : client.valid_key_sets (alloc.vec.Vec.deref resp.key_sets) = .ok true)
    (hcollide : client.response_context_collision (alloc.vec.Vec.deref resp.contexts) = .ok true) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok false := by
    rw [textIsEmpty]; simp [hsubject]
  have htag : name.Text.is_empty resp.stamp.descriptor_etag = .ok false := by
    rw [textIsEmpty]; simp [hetag]
  have hsameRes : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service service = .ok false := by rw [textNe_ok]; simp [hsame]
  have hsameTicket : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service t.service = .ok false := by rw [textNe_ok]; simp [hticket]
  have hmax : client.max_contexts = .ok (⟨4096, by decide⟩ : Std.Usize) := rfl
  have hnotgt : ¬ (alloc.vec.Vec.len resp.contexts > (⟨4096, by decide⟩ : Std.Usize)) := by
    show ¬ 4096 < resp.contexts.val.length; omega
  have hgood : client.valid_key_sets resp.key_sets = .ok true := hgoodkeys
  have hcol : client.response_context_collision resp.contexts = .ok true := hcollide
  simp [hconsumed, hcurrent, hsome, textClone, htok, hsub, htag,
    hsameRes, hsameTicket, hprofile, hlive, hmax, hgood, hcol]

theorem receive_floor_reject (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val ≠ [])
    (hsubject : resp.stamp.subject.val ≠ [])
    (hetag : resp.stamp.descriptor_etag.val ≠ [])
    (hsame : resp.stamp.service = service)
    (hticket : resp.stamp.service = t.service)
    (hprofile : client.profile_within resp.profile t.maximum = .ok true)
    (hlive : client.timestamp_after resp.stamp.expires now = .ok true)
    (hsmall : resp.contexts.val.length ≤ 4096)
    (hgoodkeys : client.valid_key_sets (alloc.vec.Vec.deref resp.key_sets) = .ok true)
    (hnocollide : client.response_context_collision (alloc.vec.Vec.deref resp.contexts) = .ok false)
    (b : Bool)
    (hsubjectChange : client.subject_changed c.subject resp.stamp.subject = .ok b)
    (hfloor : client.multi_floor_ok b c.floor t.floor resp.stamp.token = .ok false)
    (hret : c.retention = .Multi) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have htok : name.Text.is_empty resp.stamp.token = .ok false := by
    rw [textIsEmpty]; simp [htoken]
  have hsub : name.Text.is_empty resp.stamp.subject = .ok false := by
    rw [textIsEmpty]; simp [hsubject]
  have htag : name.Text.is_empty resp.stamp.descriptor_etag = .ok false := by
    rw [textIsEmpty]; simp [hetag]
  have hsameRes : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service service = .ok false := by rw [textNe_ok]; simp [hsame]
  have hsameTicket : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      resp.stamp.service t.service = .ok false := by rw [textNe_ok]; simp [hticket]
  have hmax : client.max_contexts = .ok (⟨4096, by decide⟩ : Std.Usize) := rfl
  have hnotgt : ¬ (alloc.vec.Vec.len resp.contexts > (⟨4096, by decide⟩ : Std.Usize)) := by
    show ¬ 4096 < resp.contexts.val.length; omega
  have him : client.is_multi_retention c.retention = .ok true := by
    simp [client.is_multi_retention, hret]
  have hgood : client.valid_key_sets resp.key_sets = .ok true := hgoodkeys
  have hno : client.response_context_collision resp.contexts = .ok false := hnocollide
  simp [hconsumed, hcurrent, hsome, textClone, htok, hsub, htag,
    hsameRes, hsameTicket, hprofile, hlive, hmax, hgood, hno,
    optTextClone c.floor, hsubjectChange, client.is_multi_retention, hret, hfloor]

theorem receive_reject_single_state (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp)
    (hret : c.retention = .Single)
    (h : client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now) :
    client.Client.receive c t resp now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩,
        { c with pending := false, history := alloc.vec.Vec.new client.Frame }) := by
  rw [h]
  have h1 := ClientGatewayLaws.ClientExtra.reject_current_after_pending_single
    { c with pending := false } t.maximum resp now hret
  simpa using h1

theorem receive_reject_multi_state (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp)
    (hret : c.retention = .Multi)
    (h : client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now) :
    client.Client.receive c t resp now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩,
        { c with pending := false }) := by
  rw [h]
  have h1 := ClientGatewayLaws.ClientExtra.reject_current_after_pending_multi
    { c with pending := false } t.maximum resp now hret
  simpa using h1


-- ---------------------------------------------------------------------------
-- Offer: alias seam, full branch matrix, exact Offer/Verdict and Unavailable.

private theorem method_set_batch_self' (m : descriptor.Method)
    (d : descriptor.Disposition) (b : Option descriptor.Batch)
    (hd : m.disposition = d) (hb : m.batch = b) :
    { rpc := m.rpc, input := m.input, disposition := d, effect := m.effect,
      requirements := m.requirements, address := m.address, batch := b,
      item_filter := m.item_filter, server_streaming := m.server_streaming,
      writer := m.writer } = m := by
  cases m with
  | mk rpc input disposition effect requirements address batch item_filter server_streaming writer =>
    simp only at hd hb
    subst hd
    subst hb
    rfl

theorem offer_uses_empty_aliases (c : client.Client) (call : request.Call)
    (ceiling : policy.Ceiling) (now : freshness.Timestamp) :
    client.Client.offer c call ceiling now =
      client.Client.offer_with_aliases c call ceiling now ⟨[], by decide⟩ :=
  ClientLaws.offer_uses_empty_aliases c call ceiling now

theorem offer_unknown_read_only (c : client.Client) (call : request.Call)
    (ceiling : policy.Ceiling) (now : freshness.Timestamp)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok none)
    (hread : policy.Ceiling.read_only ceiling = .ok true) :
    client.Client.offer c call ceiling now = .ok (.Err client.Unavailable.Effect) := by
  rw [offer_uses_empty_aliases]
  exact ClientGatewayLaws.ClientExtra.offer_with_aliases_unknown_read_only
    c call ceiling now _ hlookup hread

theorem offer_unknown_unrestricted (c : client.Client) (call : request.Call)
    (ceiling : policy.Ceiling) (now : freshness.Timestamp)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok none)
    (hread : policy.Ceiling.read_only ceiling = .ok false) :
    client.Client.offer c call ceiling now = .ok (.Ok (.Atomic .Defer)) := by
  rw [offer_uses_empty_aliases]
  exact ClientGatewayLaws.ClientExtra.offer_with_aliases_unknown_unrestricted
    c call ceiling now _ hlookup hread

theorem offer_with_aliases_atomic_branch
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan) (v : client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (hpartial : plan.partial = false)
    (hbatch : method.batch = none)
    (hverdict : client.Client.atomic_batch_verdict c method plan ceiling now = .ok v) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic v)) := by
  have hupd := method_set_batch_self' method .Requirements none hdisp hbatch
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, Primitives.branch_exact,
    hdisp, hdeny, hbind, hinvalid, hpartial, hbatch, hupd, hverdict]

theorem offer_with_aliases_partial_defer_branch
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan) (op : client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (hpartial : plan.partial = true)
    (hbatch : method.batch = none)
    (hempty : plan.operation.val ≠ [])
    (heval : client.Client.evaluate_checks c method plan.operation ceiling now = .ok op)
    (hdefer : op = .Defer) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  have hupd := method_set_batch_self' method .Requirements none hdisp hbatch
  have hne : alloc.vec.Vec.is_empty plan.operation = .ok false := by
    simp [alloc.vec.Vec.is_empty, hempty]
  have hdeq : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq op .Defer = .ok true := by
    subst hdefer; rfl
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, Primitives.branch_exact,
    hdisp, hdeny, hbind, hinvalid, hpartial, hbatch, hupd, hne, heval, hdeq]

theorem offer_with_aliases_partial_item_defer_branch
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (hpartial : plan.partial = true)
    (hbatch : method.batch = none)
    (hempty : plan.operation.val = [])
    (hitems : plan.items.val = []) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  have hupd := method_set_batch_self' method .Requirements none hdisp hbatch
  have he : alloc.vec.Vec.is_empty plan.operation = .ok true := by
    simp [alloc.vec.Vec.is_empty, hempty]
  have hi : alloc.vec.Vec.is_empty plan.items = .ok true := by
    simp [alloc.vec.Vec.is_empty, hitems]
  have h1 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .Defer = .ok false := rfl
  have h2 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .DenyPolicy = .ok false := rfl
  have h3 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .DenyCeiling = .ok false := rfl
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, Primitives.branch_exact,
    hdisp, hdeny, hbind, hinvalid, hpartial, hbatch, hupd, he, hi, h1, h2, h3]

theorem offer_with_aliases_partial_deny_branch
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan) (op : client.Verdict)
    (items : alloc.vec.Vec client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (hpartial : plan.partial = true)
    (hbatch : method.batch = none)
    (hempty : plan.operation.val ≠ [])
    (heval : client.Client.evaluate_checks c method plan.operation ceiling now = .ok op)
    (hop : op = .DenyPolicy ∨ op = .DenyCeiling)
    (hfilled : client.filled_items op (alloc.vec.Vec.len plan.items) (⟨0, by decide⟩) = .ok items) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Partial op items)) := by
  have hupd := method_set_batch_self' method .Requirements none hdisp hbatch
  have hne : alloc.vec.Vec.is_empty plan.operation = .ok false := by
    simp [alloc.vec.Vec.is_empty, hempty]
  rcases hop with rfl | rfl
  · have h1 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyPolicy .Defer = .ok false := rfl
    have h2 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyPolicy .DenyPolicy = .ok true := rfl
    unfold client.Client.offer_with_aliases
    simp [AuthzProof.textAsBytes, hlookup, havail, Primitives.branch_exact,
      hdisp, hdeny, hbind, hinvalid, hpartial, hbatch, hupd, hne, heval, hfilled, h1, h2]
  · have h1 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyCeiling .Defer = .ok false := rfl
    have h2 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyCeiling .DenyPolicy = .ok false := rfl
    have h3 : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .DenyCeiling .DenyCeiling = .ok true := rfl
    unfold client.Client.offer_with_aliases
    simp [AuthzProof.textAsBytes, hlookup, havail, Primitives.branch_exact,
      hdisp, hdeny, hbind, hinvalid, hpartial, hbatch, hupd, hne, heval, hfilled, h1, h2, h3]

theorem offer_with_aliases_partial_success_branch
    (c : client.Client) (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan) (op : client.Verdict)
    (items : alloc.vec.Vec client.Verdict)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hinvalid : plan.invalid = false)
    (hpartial : plan.partial = true)
    (hbatch : method.batch = none)
    (hempty : plan.operation.val ≠ [])
    (heval : client.Client.evaluate_checks c method plan.operation ceiling now = .ok op)
    (hnotdefer : op ≠ .Defer)
    (hnotdeny : op ≠ .DenyPolicy)
    (hnotceil : op ≠ .DenyCeiling)
    (hitems : plan.items.val ≠ [])
    (hitemVerdicts : client.Client.partial_item_verdicts c method plan op ceiling now =
      .ok items) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Partial op items)) := by
  have hupd := method_set_batch_self' method .Requirements none hdisp hbatch
  have hne : alloc.vec.Vec.is_empty plan.operation = .ok false := by
    simp [alloc.vec.Vec.is_empty, hempty]
  have hni : alloc.vec.Vec.is_empty plan.items = .ok false := by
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
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, Primitives.branch_exact,
    hdisp, hdeny, hbind, hinvalid, hpartial, hbatch, hupd, hne, heval,
    hdeq, hpeq, hceq, hni, hitemVerdicts]


-- ---------------------------------------------------------------------------
-- Usable-method listing: exact order/membership/filtering for arbitrary catalogs.

private theorem drop_index {α : Type} (s : Slice α) (i : Std.Usize) (x : α)
    (rest : List α) (hdrop : s.val.drop i.val = x :: rest) :
    Slice.index_usize s i = .ok x := by
  have hhead : s.val[i.val]? = some x := by
    rw [← List.head?_drop, hdrop]; rfl
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hhead
  exact Slice.index_usize_eq_ok_iff.mpr ⟨hlt, heq⟩

private theorem drop_index_succ {α : Type} (s : Slice α) (i : Std.Usize) (x : α)
    (rest : List α) (hdrop : s.val.drop i.val = x :: rest)
    (hroom : i.val + 1 < UScalarTy.Usize.size) :
    ∃ i1 : Std.Usize, i1.val = i.val + 1 ∧
      i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 ∧
      s.val.drop i1.val = rest := by
  have hdrop1 : s.val.drop (i.val + 1) = rest := by
    have := congrArg List.tail hdrop
    rw [List.tail_drop] at this
    simpa using this
  refine ⟨⟨i.val + 1, hroom⟩, rfl, addOneOk i hroom, hdrop1⟩

def UsableStep (c : client.Client) (scope : Option name.Name)
    (ceiling : policy.Ceiling) (now : freshness.Timestamp)
    (m : descriptor.Method) (o : Option client.UsableMethod) : Prop :=
  (∃ e, client.Method.availability m ceiling = .ok (.Err e) ∧ o = none) ∨
  (client.Method.availability m ceiling = .ok (.Ok ()) ∧
    match m.disposition with
    | .Unimplemented => o = none
    | .Undeclared => o = none
    | .HandlerPolicy _ =>
        o = some { rpc := m.rpc, regions := alloc.vec.Vec.new domain.Region }
    | .Requirements =>
        match scope with
        | none =>
            (∃ regions, client.Client.method_usable_at_root c m now
                (alloc.vec.Vec.new domain.Region) = .ok (true, regions) ∧
              o = some { rpc := m.rpc, regions := regions }) ∨
            (∃ regions, client.Client.method_usable_at_root c m now
                (alloc.vec.Vec.new domain.Region) = .ok (false, regions) ∧
              o = none)
        | some chosen =>
            (client.Client.method_usable_at_scope c m chosen now = .ok true ∧
              o = some { rpc := m.rpc, regions := alloc.vec.Vec.new domain.Region }) ∨
            (client.Client.method_usable_at_scope c m chosen now = .ok false ∧ o = none))

private theorem usable_methods_loop_run
    (c : client.Client) (scope : Option name.Name) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp)
    (entry : descriptor.Method → Option client.UsableMethod) :
    ∀ (tail : List descriptor.Method) (i : Std.Usize)
      (out : alloc.vec.Vec client.UsableMethod),
      c.catalog.methods.val.drop i.val = tail →
      i.val + tail.length = c.catalog.methods.val.length →
      out.val.length + tail.length < UScalarTy.Usize.size →
      (∀ m ∈ tail, UsableStep c scope ceiling now m (entry m)) →
      ∃ out', Runs (fun st => client.Client.usable_methods_loop.body c ceiling now
          st.1 st.2.1 st.2.2) (scope, out, i) (tail.length + 1) (.ok out') ∧
        out'.val = out.val ++ tail.filterMap entry := by
  intro tail
  induction tail with
  | nil =>
    intro i out hdrop hlen hroom _
    have hnot : ¬ (i < Slice.len c.catalog.methods) := by
      have hle := List.drop_eq_nil_iff.mp hdrop
      show ¬ i.val < c.catalog.methods.val.length
      omega
    have hstep : client.Client.usable_methods_loop.body c ceiling now scope out i =
        .ok (.done out) := by
      simp [client.Client.usable_methods_loop.body, descriptor.Catalog.impl.methods, alloc.vec.Vec.deref_eq, hnot]
    refine ⟨out, Runs.done hstep, by simp⟩
  | cons m rest ih =>
    intro i out hdrop hlen hroom hsteps
    have hdropid := hdrop
    have hi_len : i.val < c.catalog.methods.val.length := by
      have := congrArg List.length hdrop
      simp at this
      omega
    have hi_cond : i < Slice.len c.catalog.methods := hi_len
    have hidx : Slice.index_usize c.catalog.methods i = .ok m :=
      drop_index c.catalog.methods i m rest hdrop
    have hi_room : i.val + 1 < UScalarTy.Usize.size := by
      have := c.catalog.methods.bound; omega
    obtain ⟨i1, hi1val, hadd, hdrop1⟩ := drop_index_succ c.catalog.methods i m rest hdrop hi_room
    have hstepm := hsteps m (List.mem_cons_self ..)
    have htail : ∀ x ∈ rest, UsableStep c scope ceiling now x (entry x) :=
      fun x hx => hsteps x (List.mem_cons_of_mem _ hx)
    have hroom' : (out.val.append (match entry m with
        | none => [] | some y => [y])).length + rest.length < UScalarTy.Usize.size := by
      have hle : (match entry m with | none => [] | some y => [y]).length ≤ 1 := by
        cases entry m <;> simp
      have hlenapp : (out.val.append (match entry m with
          | none => [] | some y => [y])).length =
          out.val.length + (match entry m with | none => [] | some y => [y]).length :=
        List.length_append
      simp only [List.length_cons] at hroom
      omega
    -- Build the exact one-step cont result for each UsableStep branch.
    have hbody : ∃ out1, out1.val = out.val ++ (match entry m with
        | none => [] | some y => [y]) ∧
        client.Client.usable_methods_loop.body c ceiling now scope out i =
          .ok (.cont (scope, out1, i1)) := by
      rcases hstepm with ⟨e, hav, ho⟩ | ⟨hav, hdispm⟩
      · rw [ho]
        refine ⟨out, by simp, ?_⟩
        simp only [client.Client.usable_methods_loop.body, descriptor.Catalog.impl.methods, alloc.vec.Vec.deref_eq,
          hi_cond, ite_true, hidx, bind_ok, hav, hadd]
      · have hd := hdispm
        cases hdisp : m.disposition with
        | Unimplemented =>
          have ho' : entry m = none := by simpa [hdisp] using hd
          rw [ho']
          refine ⟨out, by simp, ?_⟩
          simp only [client.Client.usable_methods_loop.body, descriptor.Catalog.impl.methods, alloc.vec.Vec.deref_eq,
            hi_cond, ite_true, hidx, bind_ok, hav, hdisp, hadd]
        | Undeclared =>
          have ho' : entry m = none := by simpa [hdisp] using hd
          rw [ho']
          refine ⟨out, by simp, ?_⟩
          simp only [client.Client.usable_methods_loop.body, descriptor.Catalog.impl.methods, alloc.vec.Vec.deref_eq,
            hi_cond, ite_true, hidx, bind_ok, hav, hdisp, hadd]
        | HandlerPolicy p =>
          have ho' : entry m = some { rpc := m.rpc, regions := alloc.vec.Vec.new domain.Region } := by simpa [hdisp] using hd
          rw [ho']
          have hroomp : out.val.length + 1 < UScalarTy.Usize.size := by
            simp only [List.length_cons] at hroom; omega
          have hpush := alloc.vec.Vec.push_of_lt out ({ rpc := m.rpc, regions := alloc.vec.Vec.new domain.Region } : client.UsableMethod) hroomp
          have hclone := textClone m.rpc
          refine ⟨⟨out.val ++ [{ rpc := m.rpc, regions := alloc.vec.Vec.new domain.Region }], by simpa using hroomp⟩, by simp, ?_⟩
          simp only [client.Client.usable_methods_loop.body, descriptor.Catalog.impl.methods, alloc.vec.Vec.deref_eq,
            hi_cond, ite_true, hidx, bind_ok, hav, hdisp, hclone, hpush, hadd]
        | Requirements =>
          cases scope with
          | none =>
            -- hd gives root true/false disjunction
            have hd' := hd
            simp only [hdisp] at hd'
            rcases hd' with ⟨regions, hroot, ho'⟩ | ⟨regions, hroot, ho'⟩
            · rw [ho']
              have hroomp : out.val.length + 1 < UScalarTy.Usize.size := by
                simp only [List.length_cons] at hroom; omega
              have hpush := alloc.vec.Vec.push_of_lt out ({ rpc := m.rpc, regions := regions } : client.UsableMethod) hroomp
              have hclone := textClone m.rpc
              refine ⟨⟨out.val ++ [{ rpc := m.rpc, regions := regions }], by simpa using hroomp⟩, by simp, ?_⟩
              simp only [client.Client.usable_methods_loop.body, descriptor.Catalog.impl.methods, alloc.vec.Vec.deref_eq,
                hi_cond, ite_true, hidx, bind_ok, hav, hdisp, hroot, hclone, hpush, hadd]
            · rw [ho']
              refine ⟨out, by simp, ?_⟩
              simp [client.Client.usable_methods_loop.body, descriptor.Catalog.impl.methods, alloc.vec.Vec.deref_eq,
                hi_cond, hidx, hav, hdisp, hroot, hadd]
          | some chosen =>
            have hd' := hd
            simp only [hdisp] at hd'
            rcases hd' with ⟨hscope, ho'⟩ | ⟨hscope, ho'⟩
            · rw [ho']
              have hroomp : out.val.length + 1 < UScalarTy.Usize.size := by
                simp only [List.length_cons] at hroom; omega
              have hpush := alloc.vec.Vec.push_of_lt out ({ rpc := m.rpc, regions := alloc.vec.Vec.new domain.Region } : client.UsableMethod) hroomp
              have hclone := textClone m.rpc
              refine ⟨⟨out.val ++ [{ rpc := m.rpc, regions := alloc.vec.Vec.new domain.Region }], by simpa using hroomp⟩, by simp, ?_⟩
              simp only [client.Client.usable_methods_loop.body, descriptor.Catalog.impl.methods, alloc.vec.Vec.deref_eq,
                hi_cond, ite_true, hidx, bind_ok, hav, hdisp, hscope, hclone, hpush, hadd]
            · rw [ho']
              refine ⟨out, by simp, ?_⟩
              simp [client.Client.usable_methods_loop.body, descriptor.Catalog.impl.methods, alloc.vec.Vec.deref_eq,
                hi_cond, hidx, hav, hdisp, hscope, hadd]
    obtain ⟨out1, hout1, hcont⟩ := hbody
    have hroom1 : out1.val.length + rest.length < UScalarTy.Usize.size := by
      rw [hout1]; exact hroom'
    have hlen1 : i1.val + rest.length = c.catalog.methods.val.length := by
      simp only [List.length_cons] at hlen; omega
    obtain ⟨out2, run2, hout2⟩ := ih i1 out1 hdrop1 hlen1 hroom1
      (by intro x hx; exact htail x hx)
    refine ⟨out2, ?_, ?_⟩
    · apply Runs.cont (x' := (scope, out1, i1))
      · exact hcont
      · simpa using run2
    · -- filterMap cons
      rw [hout2, hout1]
      cases h : entry m <;> simp [h, List.append_assoc]

theorem usable_methods_exact (c : client.Client) (scope : Option name.Name)
    (ceiling : policy.Ceiling) (now : freshness.Timestamp)
    (entry : descriptor.Method → Option client.UsableMethod)
    (hsteps : ∀ m ∈ c.catalog.methods.val, UsableStep c scope ceiling now m (entry m)) :
    ∃ out, client.Client.usable_methods c scope ceiling now = .ok out ∧
      out.val = c.catalog.methods.val.filterMap entry := by
  have hdrop : c.catalog.methods.val.drop (0 : Nat) = c.catalog.methods.val := by simp
  have hlen : (⟨0, by decide⟩ : Std.Usize).val + c.catalog.methods.val.length =
      c.catalog.methods.val.length := by simp
  have hroom : (alloc.vec.Vec.new client.UsableMethod).val.length +
      c.catalog.methods.val.length < UScalarTy.Usize.size := by
    simp only [alloc.vec.Vec.new_val, List.length_nil, Nat.zero_add]
    exact c.catalog.methods.bound
  obtain ⟨out, run, hout⟩ := usable_methods_loop_run c scope ceiling now entry
    c.catalog.methods.val (⟨0, by decide⟩ : Std.Usize)
    (alloc.vec.Vec.new client.UsableMethod) hdrop hlen hroom hsteps
  refine ⟨out, ?_, ?_⟩
  · unfold client.Client.usable_methods
    have hbound : c.catalog.methods.val.length + 1 ≤
        LoopBound.steps ((scope, alloc.vec.Vec.new client.UsableMethod, (⟨0, by decide⟩ : Std.Usize)) :
          Option name.Name × alloc.vec.Vec client.UsableMethod × Std.Usize) := by
      change c.catalog.methods.val.length + 1 ≤ UScalarTy.Usize.size - 0
      have := c.catalog.methods.bound; omega
    exact run.iterate_eq hbound
  · simpa using hout



end AuthzProof.ClientComplete
