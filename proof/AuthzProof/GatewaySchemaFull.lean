module
public import AuthzProof.ClientGatewayLaws
public import AuthzProof.Segments

/-! Further universal laws for gateway parsing/routing/normalization and
    descriptor schema decoding. All statements concern the unedited generated
    definitions; capacity assumptions are explicit. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.GatewaySchemaFull

open AuthzProof.ClientGatewayLaws

def Total {α : Type} (r : Result α) : Prop := ∃ a, r = .ok a

theorem total_bind {α β : Type} {r : Result α} {k : α → Result β}
    (hr : Total r) (hk : ∀ a, Total (k a)) : Total (r >>= k) := by
  rcases hr with ⟨a, rfl⟩
  exact hk a

theorem text_parse_total (bytes : Slice Std.U8) : Total (name.Text.parse bytes) := by
  rcases AuthzProof.Utf8.parse_total bytes with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

-- ---------------------------------------------------------------------------
-- Small generated search loops used by Gateway.parse/normalize.


private theorem loop_total_by_rank {σ β : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ β)) (Inv : σ → Prop) (rank : σ → Nat)
    (hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y)
    (hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x)
    (hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow)
    (hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x) :
    ∀ x, Inv x → Total (loop body x) := by
  have hrun : ∀ n, ∀ x, Inv x → rank x = n →
      ∃ m y, m ≤ rank x + 1 ∧ Runs body x m (.ok y) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hrankx
      obtain ⟨flow, hflow⟩ := hbody x hx
      cases flow with
      | done y => exact ⟨1, y, by omega, .done hflow⟩
      | cont y =>
        have hy : Inv y := hInv x hx y hflow
        have hlt : rank y < rank x := hrank x y hx hflow
        obtain ⟨m, z, hm, run⟩ := ih (rank y) (by omega) y hy rfl
        exact ⟨m + 1, z, by omega, .cont hflow run⟩
  intro x hx
  obtain ⟨m, y, hm, run⟩ := hrun (rank x) x hx rfl
  have hle : m ≤ LoopBound.steps x := Nat.le_trans hm (hfit x hx)
  exact ⟨y, by simpa [loop] using run.iterate_eq hle⟩

namespace GatewaySearch

private theorem find_byte_loop_runs_aux (slice : Slice Std.U8) (target : Std.U8)
    (remaining : Nat) :
    ∀ (j : Std.Usize), j.val ≤ slice.val.length →
      slice.val.length - j.val = remaining →
      ∃ steps out, steps ≤ slice.val.length - j.val + 1 ∧
        Runs (fun k => request.find_byte_loop.body slice target k) j steps (.ok out) ∧
        out.val ≤ slice.val.length := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro j hle hrem
    by_cases hlt : j.val < slice.val.length
    · have hlt' : j < Slice.len slice := hlt
      have hidx : Slice.index_usize slice j = .ok slice.val[j.val] :=
        Slice.index_usize_of_lt slice j hlt
      by_cases same : slice.val[j.val].val = target.val
      · refine ⟨1, j, by omega, ?_, hle⟩
        apply Runs.done
        unfold request.find_byte_loop.body
        rw [ite_eq_left hlt']
        simp only [hidx, bind_ok]
        split
        · rfl
        · rename_i h
          exact absurd ((AuthzProof.Primitives.uscalar_eq_iff _ _).mpr same) h
      · have hnext : j.val + 1 < UScalarTy.Usize.size := by
          have := slice.bound
          omega
        let next : Std.Usize := ⟨j.val + 1, hnext⟩
        have hadd : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
          UScalar.add_of_lt j (⟨1, by decide⟩ : Std.Usize) hnext
        have hnextLe : next.val ≤ slice.val.length := by
          dsimp [next]; omega
        have hrem' : slice.val.length - next.val < remaining := by
          rw [← hrem]; dsimp [next]; omega
        obtain ⟨steps, out, bound, run, outLe⟩ := ih _ hrem' next hnextLe rfl
        refine ⟨steps + 1, out, ?_, ?_, outLe⟩
        · dsimp [next] at bound; omega
        · apply Runs.cont (x' := next)
          · unfold request.find_byte_loop.body
            rw [ite_eq_left hlt']
            simp only [hidx, bind_ok]
            have hne : ¬ (slice.val[j.val] = target) := by
              intro h
              exact same (congrArg UScalar.val h)
            split
            · rename_i h; exact absurd h hne
            · simp [hadd]
          · exact run
    · refine ⟨1, Slice.len slice, by omega, ?_, by simp [Slice.len]⟩
      apply Runs.done
      have hnotlt : ¬ (j < Slice.len slice) := hlt
      unfold request.find_byte_loop.body
      rw [ite_eq_right hnotlt]

theorem find_byte_loop_ok (slice : Slice Std.U8) (target : Std.U8)
    (j : Std.Usize) (hle : j.val ≤ slice.val.length) :
    ∃ out, request.find_byte_loop slice target j = .ok out ∧
      out.val ≤ slice.val.length := by
  obtain ⟨steps, out, bound, run, outLe⟩ :=
    find_byte_loop_runs_aux slice target (slice.val.length - j.val) j hle rfl
  have ibound : steps ≤ UScalarTy.Usize.size - j.val := by
    have hb := slice.bound; omega
  exact ⟨out, run.iterate_eq ibound, outLe⟩

theorem find_byte_ok (slice : Slice Std.U8) (target : Std.U8) :
    ∃ out, request.find_byte slice target = .ok out ∧ out.val ≤ slice.val.length := by
  unfold request.find_byte
  exact find_byte_loop_ok slice target ⟨0, by decide⟩ (Nat.zero_le _)

private theorem find_query_loop_runs_aux (raw : Slice Std.U8) (remaining : Nat) :
    ∀ (i : Std.Usize), i.val ≤ raw.val.length →
      raw.val.length - i.val = remaining →
      ∃ steps out, steps ≤ raw.val.length - i.val + 1 ∧
        Runs (fun j => request.find_query_start_loop.body raw j) i steps (.ok out) ∧
        out.val ≤ raw.val.length := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro i hle hrem
    by_cases hlt : i.val < raw.val.length
    · have hlt' : i < Slice.len raw := hlt
      have hidx : Slice.index_usize raw i = .ok raw.val[i.val] :=
        Slice.index_usize_of_lt raw i hlt
      have hnext : i.val + 1 < UScalarTy.Usize.size := by
        have := raw.bound; omega
      let next : Std.Usize := ⟨i.val + 1, hnext⟩
      have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnext
      by_cases question : raw.val[i.val].val = 63
      · refine ⟨1, next, by omega, ?_, by dsimp [next]; omega⟩
        apply Runs.done
        unfold request.find_query_start_loop.body
        rw [ite_eq_left hlt']
        simp only [hidx, bind_ok]
        split
        · simp [hadd]
        · rename_i h
          exact absurd ((AuthzProof.Primitives.uscalar_eq_iff _ _).mpr question) h
      · have hnextLe : next.val ≤ raw.val.length := by dsimp [next]; omega
        have hrem' : raw.val.length - next.val < remaining := by
          rw [← hrem]; dsimp [next]; omega
        obtain ⟨steps, out, bound, run, outLe⟩ := ih _ hrem' next hnextLe rfl
        refine ⟨steps + 1, out, ?_, ?_, outLe⟩
        · dsimp [next] at bound; omega
        · apply Runs.cont (x' := next)
          · unfold request.find_query_start_loop.body
            rw [ite_eq_left hlt']
            simp only [hidx, bind_ok]
            have hne : ¬ (raw.val[i.val] = (⟨63, by decide⟩ : Std.U8)) := by
              intro h; exact question (congrArg UScalar.val h)
            split
            · rename_i h; exact absurd h hne
            · simp [hadd]
          · exact run
    · refine ⟨1, Slice.len raw, by omega, ?_, by simp [Slice.len]⟩
      apply Runs.done
      have hnotlt : ¬ (i < Slice.len raw) := hlt
      unfold request.find_query_start_loop.body
      rw [ite_eq_right hnotlt]

theorem find_query_start_ok (raw : Slice Std.U8) :
    ∃ index, request.find_query_start raw = .ok index ∧
      index.val ≤ raw.val.length := by
  unfold request.find_query_start
  by_cases empty : raw.val.length = 0
  · have hnot : ¬ ((⟨1, by decide⟩ : Std.Usize) < Slice.len raw) := by
      show ¬ ((1 : Nat) < raw.val.length)
      omega
    have hrun : Runs (fun j => request.find_query_start_loop.body raw j)
        (⟨1, by decide⟩ : Std.Usize) 1 (.ok (Slice.len raw)) := by
      apply Runs.done
      unfold request.find_query_start_loop.body
      rw [ite_eq_right hnot]
    have hstep : 1 ≤ UScalarTy.Usize.size - (⟨1, by decide⟩ : Std.Usize).val := by
      simp [UScalarTy.size, UScalarTy.bits]
    refine ⟨Slice.len raw, hrun.iterate_eq hstep, by simp [Slice.len, empty]⟩
  · have hpos : 0 < raw.val.length := Nat.pos_of_ne_zero empty
    have hle : (⟨1, by decide⟩ : Std.Usize).val ≤ raw.val.length := by
      show 1 ≤ raw.val.length; omega
    obtain ⟨steps, out, bound, run, outLe⟩ :=
      find_query_loop_runs_aux raw (raw.val.length - 1) (⟨1, by decide⟩) hle rfl
    have ibound : steps ≤ UScalarTy.Usize.size - (⟨1, by decide⟩ : Std.Usize).val := by
      have hb := raw.bound; omega
    exact ⟨out, run.iterate_eq ibound, outLe⟩

end GatewaySearch


-- ---------------------------------------------------------------------------
-- Schema.decode loop semantics.

namespace SchemaFull

open descriptor.schema (Schema)

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

private theorem loop_left_done {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (y : α)
    (h : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

theorem check_imports_empty :
    descriptor.schema.files.Schema.check_imports SchemaDecode.emptySchema =
      .ok (.Ok ()) := by
  unfold descriptor.schema.files.Schema.check_imports
  unfold descriptor.schema.files.Schema.check_imports_loop
  apply loop_left_done
  · have hlen : alloc.vec.Vec.len SchemaDecode.emptySchema.files =
        (⟨0, by decide⟩ : Std.Usize) := by
      apply UScalar.val_inj
      rfl
    have hnot : ¬ ((⟨0, by decide⟩ : Std.Usize) <
        alloc.vec.Vec.len SchemaDecode.emptySchema.files) := by
      rw [hlen]
      simp [AuthzProof.Primitives.uscalar_lt_iff]
    simp [descriptor.schema.files.Schema.check_imports_loop.body, hnot]
  · change 0 < UScalarTy.Usize.size - 0
    exact (by decide)

def finishResult (schema : Schema) : Result (Answer Schema) :=
  match descriptor.schema.files.Schema.check_imports schema with
  | .ok (.Ok ()) => .ok (.Ok schema)
  | .ok (.Err error) => .ok (.Err error)
  | .fail error => .fail error
  | .exhausted => .exhausted

theorem decode_body_nil (schema : Schema) :
    descriptor.schema.Schema.decode_loop.body ⟨[]⟩ schema =
      match descriptor.schema.files.Schema.check_imports schema with
      | .ok (.Ok ()) => .ok (.done (.Ok schema))
      | .ok (.Err error) => .ok (.done (.Err error))
      | .fail error => .fail error
      | .exhausted => .exhausted := by
  unfold descriptor.schema.Schema.decode_loop.body
  simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
  cases hcheck : descriptor.schema.files.Schema.check_imports schema with
  | ok result =>
    cases result with
    | Ok u =>
      cases u
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]
  | fail error => simp
  | exhausted => simp

theorem decode_body_skip (field : wire.Field) (rest : List wire.Field) (schema : Schema)
    (hnot : ¬ AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32)) :
    descriptor.schema.Schema.decode_loop.body ⟨field :: rest⟩ schema =
      .ok (.cont (⟨rest⟩, schema)) := by
  have hp := AuthzProof.Record.payload field (⟨1, by decide⟩ : Std.U32)
  have hfalse : decide (AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32)) = false :=
    decide_eq_false hnot
  unfold descriptor.schema.Schema.decode_loop.body
  simp [core.slice.iter.IteratorSliceIter.next_cons, hp, hfalse]

theorem decode_body_read_ok (field : wire.Field) (rest : List wire.Field) (schema schema1 : Schema)
    (data : Slice Std.U8) (error : Unit)
    (hpayload : AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32))
    (hbytes : field.value = .Bytes data)
    (hread : descriptor.schema.files.Schema.read_file schema data =
      .ok (.Ok error, schema1)) :
    descriptor.schema.Schema.decode_loop.body ⟨field :: rest⟩ schema =
      .ok (.cont (⟨rest⟩, schema1)) := by
  have hp := AuthzProof.Record.payload field (⟨1, by decide⟩ : Std.U32)
  have htrue : decide (AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32)) = true :=
    decide_eq_true hpayload
  have byteRead : descriptor.record.bytes field = .ok (.Ok data) :=
    (AuthzProof.Record.bytes_exact field (.Ok data)).mpr hbytes
  unfold descriptor.schema.Schema.decode_loop.body
  simp [core.slice.iter.IteratorSliceIter.next_cons, hp, htrue, byteRead,
    AuthzProof.Primitives.branch_exact, hread,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

theorem decode_body_read_err (field : wire.Field) (rest : List wire.Field) (schema schema1 : Schema)
    (data : Slice Std.U8) (error : descriptor.RegistrationError)
    (hpayload : AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32))
    (hbytes : field.value = .Bytes data)
    (hread : descriptor.schema.files.Schema.read_file schema data =
      .ok (.Err error, schema1)) :
    descriptor.schema.Schema.decode_loop.body ⟨field :: rest⟩ schema =
      .ok (.done (.Err error)) := by
  have hp := AuthzProof.Record.payload field (⟨1, by decide⟩ : Std.U32)
  have htrue : decide (AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32)) = true :=
    decide_eq_true hpayload
  have byteRead : descriptor.record.bytes field = .ok (.Ok data) :=
    (AuthzProof.Record.bytes_exact field (.Ok data)).mpr hbytes
  unfold descriptor.schema.Schema.decode_loop.body
  simp [core.slice.iter.IteratorSliceIter.next_cons, hp, htrue, byteRead,
    AuthzProof.Primitives.branch_exact, hread,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

theorem decode_body_read_fail (field : wire.Field) (rest : List wire.Field) (schema : Schema)
    (data : Slice Std.U8) (error : Error)
    (hpayload : AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32))
    (hbytes : field.value = .Bytes data)
    (hread : descriptor.schema.files.Schema.read_file schema data = .fail error) :
    descriptor.schema.Schema.decode_loop.body ⟨field :: rest⟩ schema = .fail error := by
  have hp := AuthzProof.Record.payload field (⟨1, by decide⟩ : Std.U32)
  have htrue : decide (AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32)) = true :=
    decide_eq_true hpayload
  have byteRead : descriptor.record.bytes field = .ok (.Ok data) :=
    (AuthzProof.Record.bytes_exact field (.Ok data)).mpr hbytes
  unfold descriptor.schema.Schema.decode_loop.body
  simp [core.slice.iter.IteratorSliceIter.next_cons, hp, htrue, byteRead,
    AuthzProof.Primitives.branch_exact, hread, bind_fail]

theorem decode_body_read_exhausted (field : wire.Field) (rest : List wire.Field) (schema : Schema)
    (data : Slice Std.U8)
    (hpayload : AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32))
    (hbytes : field.value = .Bytes data)
    (hread : descriptor.schema.files.Schema.read_file schema data = .exhausted) :
    descriptor.schema.Schema.decode_loop.body ⟨field :: rest⟩ schema = .exhausted := by
  have hp := AuthzProof.Record.payload field (⟨1, by decide⟩ : Std.U32)
  have htrue : decide (AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32)) = true :=
    decide_eq_true hpayload
  have byteRead : descriptor.record.bytes field = .ok (.Ok data) :=
    (AuthzProof.Record.bytes_exact field (.Ok data)).mpr hbytes
  unfold descriptor.schema.Schema.decode_loop.body
  simp [core.slice.iter.IteratorSliceIter.next_cons, hp, htrue, byteRead,
    AuthzProof.Primitives.branch_exact, hread, bind_exhausted]

inductive LoopMeaning : Schema → List wire.Field → Answer Schema → Prop
  | finish_ok {schema : Schema}
      (h : descriptor.schema.files.Schema.check_imports schema = .ok (.Ok ())) :
      LoopMeaning schema [] (.Ok schema)
  | finish_err {schema : Schema} {error : descriptor.RegistrationError}
      (h : descriptor.schema.files.Schema.check_imports schema = .ok (.Err error)) :
      LoopMeaning schema [] (.Err error)
  | skip {schema : Schema} {field : wire.Field} {rest : List wire.Field}
      {answer : Answer Schema}
      (notPayload : ¬ AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32))
      (tail : LoopMeaning schema rest answer) :
      LoopMeaning schema (field :: rest) answer
  | read_ok {schema : Schema} {field : wire.Field} {rest : List wire.Field}
      {schema1 : Schema} {answer : Answer Schema} {data : Slice Std.U8}
      (payload : AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32))
      (bytes : field.value = .Bytes data)
      (hread : descriptor.schema.files.Schema.read_file schema data =
        .ok (.Ok (), schema1))
      (tail : LoopMeaning schema1 rest answer) :
      LoopMeaning schema (field :: rest) answer
  | read_err {schema : Schema} {field : wire.Field} {rest : List wire.Field}
      {schema1 : Schema} {data : Slice Std.U8} {error : descriptor.RegistrationError}
      (payload : AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32))
      (bytes : field.value = .Bytes data)
      (hread : descriptor.schema.files.Schema.read_file schema data =
        .ok (.Err error, schema1)) :
      LoopMeaning schema (field :: rest) (.Err error)

theorem loopMeaning_unique {schema : Schema} {fields : List wire.Field}
    {a b : Answer Schema} (left : LoopMeaning schema fields a)
    (right : LoopMeaning schema fields b) : a = b := by
  induction fields generalizing schema a b with
  | nil =>
    cases left with
    | finish_ok hl =>
      cases right with
      | finish_ok hr => rfl
      | finish_err hr => rw [hl] at hr; cases hr
    | finish_err hl =>
      cases right with
      | finish_ok hr => rw [hl] at hr; cases hr
      | finish_err hr =>
        have hres := Result.ok.inj (hl.symm.trans hr)
        have hinner := core.result.Result.Err.inj hres
        subst hinner
        rfl
  | cons field rest ih =>
    cases left with
    | skip nl tl =>
      cases right with
      | skip nr tr => exact ih tl tr
      | read_ok hp _ _ _ => exact absurd hp nl
      | read_err hp _ _ => exact absurd hp nl
    | read_ok hp hb hr tl =>
      cases right with
      | skip nr _ => exact absurd hp nr
      | read_ok hp' hb' hr' tr =>
        have hbytesEq := hb.symm.trans hb'
        injection hbytesEq with hd
        cases hd
        have hpair := Result.ok.inj (hr.symm.trans hr')
        have hschema : _ = _ := congrArg Prod.snd hpair
        cases hschema
        exact ih tl tr
      | read_err hp' hb' hr' =>
        have hbytesEq := hb.symm.trans hb'
        injection hbytesEq with hd
        cases hd
        have hpair := Result.ok.inj (hr.symm.trans hr')
        have hinner : (core.result.Result.Ok () : Answer Unit) = .Err _ := congrArg Prod.fst hpair
        cases hinner
    | read_err hp hb hr =>
      cases right with
      | skip nr _ => exact absurd hp nr
      | read_ok hp' hb' hr' _ =>
        have hbytesEq := hb.symm.trans hb'
        injection hbytesEq with hd
        cases hd
        have hpair := Result.ok.inj (hr.symm.trans hr')
        have hinner : (core.result.Result.Err _ : Answer Unit) = .Ok () := congrArg Prod.fst hpair
        cases hinner
      | read_err hp' hb' hr' =>
        have hbytesEq := hb.symm.trans hb'
        injection hbytesEq with hd
        cases hd
        have hpair := Result.ok.inj (hr.symm.trans hr')
        have hinner : (core.result.Result.Err _ : Answer Unit) = .Err _ := congrArg Prod.fst hpair
        injection hinner with heq
        subst heq
        rfl

private def decodeBody :=
  fun (state : core.slice.iter.Iter wire.Field × Schema) =>
    descriptor.schema.Schema.decode_loop.body state.1 state.2

private theorem decode_loop_runs
    (hRead : ∀ (schema : Schema) (data : Slice Std.U8),
      ∃ result, descriptor.schema.files.Schema.read_file schema data = .ok result)
    (hCheck : ∀ (schema : Schema),
      ∃ result, descriptor.schema.files.Schema.check_imports schema = .ok result) :
    ∀ (fields : List wire.Field) (schema : Schema),
      ∃ steps answer, steps ≤ fields.length + 1 ∧
        Runs decodeBody (⟨fields⟩, schema) steps (.ok answer) ∧
        LoopMeaning schema fields answer := by
  intro fields
  induction fields with
  | nil =>
    intro schema
    obtain ⟨res, hres⟩ := hCheck schema
    cases res with
    | Ok u =>
      cases u
      have hdone : decodeBody (⟨[]⟩, schema) = .ok (.done (.Ok schema)) := by
        show descriptor.schema.Schema.decode_loop.body ⟨[]⟩ schema = _
        rw [decode_body_nil]
        simp [hres]
      exact ⟨1, .Ok schema, by simp, Runs.done hdone, .finish_ok hres⟩
    | Err error =>
      have hdone : decodeBody (⟨[]⟩, schema) = .ok (.done (.Err error)) := by
        show descriptor.schema.Schema.decode_loop.body ⟨[]⟩ schema = _
        rw [decode_body_nil]
        simp [hres]
      exact ⟨1, .Err error, by simp, Runs.done hdone, .finish_err hres⟩
  | cons field rest ih =>
    intro schema
    by_cases payload : AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32)
    · obtain ⟨data, dataEq⟩ := payload.2
      obtain ⟨result, hread⟩ := hRead schema data
      rcases result with ⟨r1, schema1⟩
      cases r1 with
      | Ok u =>
        cases u
        obtain ⟨steps, answer, bound, run, meaning⟩ := ih schema1
        refine ⟨steps + 1, answer, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
        · apply Runs.cont (x' := (⟨rest⟩, schema1))
          · show descriptor.schema.Schema.decode_loop.body ⟨field :: rest⟩ schema = _
            exact decode_body_read_ok field rest schema schema1 data () payload dataEq hread
          · exact run
        · exact .read_ok payload dataEq hread meaning
      | Err error =>
        refine ⟨1, .Err error, by simp, ?_, .read_err payload dataEq hread⟩
        apply Runs.done
        show descriptor.schema.Schema.decode_loop.body ⟨field :: rest⟩ schema = _
        exact decode_body_read_err field rest schema schema1 data error payload dataEq hread
    · obtain ⟨steps, answer, bound, run, meaning⟩ := ih schema
      refine ⟨steps + 1, answer, by simpa using Nat.succ_le_succ bound, ?_, .skip payload meaning⟩
      apply Runs.cont (x' := (⟨rest⟩, schema))
      · show descriptor.schema.Schema.decode_loop.body ⟨field :: rest⟩ schema = _
        exact decode_body_skip field rest schema payload
      · exact run

theorem decode_loop_exact (schema : Schema) (fields : List wire.Field)
    (hRead : ∀ (schema : Schema) (data : Slice Std.U8),
      ∃ result, descriptor.schema.files.Schema.read_file schema data = .ok result)
    (hCheck : ∀ (schema : Schema),
      ∃ result, descriptor.schema.files.Schema.check_imports schema = .ok result)
    (answer : Answer Schema) :
    descriptor.schema.Schema.decode_loop ⟨fields⟩ schema = .ok answer ↔
      LoopMeaning schema fields answer := by
  obtain ⟨steps, actual, bound, run, meaning⟩ :=
    decode_loop_runs hRead hCheck fields schema
  have eq : descriptor.schema.Schema.decode_loop ⟨fields⟩ schema = .ok actual := by
    unfold descriptor.schema.Schema.decode_loop
    exact run.iterate_eq bound
  rw [eq, Result.ok.injEq]
  constructor
  · intro same; exact same ▸ meaning
  · intro other
    exact loopMeaning_unique meaning other

private theorem decode_loop_no_file_runs (fields : List wire.Field)
    (h : AuthzProof.Record.occurrences fields (⟨1, by decide⟩ : Std.U32) = []) :
    ∃ steps, steps ≤ fields.length + 1 ∧
      Runs decodeBody (⟨fields⟩, SchemaDecode.emptySchema) steps
        (.ok (.Ok SchemaDecode.emptySchema)) := by
  induction fields with
  | nil =>
    have hdone : decodeBody (⟨[]⟩, SchemaDecode.emptySchema) =
        .ok (.done (.Ok SchemaDecode.emptySchema)) := by
      show descriptor.schema.Schema.decode_loop.body ⟨[]⟩ SchemaDecode.emptySchema = _
      rw [decode_body_nil]
      simp [check_imports_empty]
    exact ⟨1, by simp, Runs.done hdone⟩
  | cons field rest ih =>
    have notPayload : ¬ AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32) := by
      intro hp
      have : AuthzProof.Record.occurrences (field :: rest) (⟨1, by decide⟩ : Std.U32) ≠ [] := by
        unfold AuthzProof.Record.occurrences
        simp [hp]
      exact this h
    have occRest : AuthzProof.Record.occurrences rest (⟨1, by decide⟩ : Std.U32) = [] := by
      unfold AuthzProof.Record.occurrences at h ⊢
      simpa [AuthzProof.Record.occurrences, notPayload] using h
    obtain ⟨steps, bound, run⟩ := ih occRest
    refine ⟨steps + 1, by simpa using Nat.succ_le_succ bound, ?_⟩
    apply Runs.cont (x' := (⟨rest⟩, SchemaDecode.emptySchema))
    · show descriptor.schema.Schema.decode_loop.body ⟨field :: rest⟩ SchemaDecode.emptySchema = _
      exact decode_body_skip field rest SchemaDecode.emptySchema notPayload
    · exact run

theorem decode_loop_no_file_empty (fields : List wire.Field)
    (h : AuthzProof.Record.occurrences fields (⟨1, by decide⟩ : Std.U32) = []) :
    descriptor.schema.Schema.decode_loop ⟨fields⟩ SchemaDecode.emptySchema =
      .ok (.Ok SchemaDecode.emptySchema) := by
  obtain ⟨steps, bound, run⟩ := decode_loop_no_file_runs fields h
  unfold descriptor.schema.Schema.decode_loop
  exact run.iterate_eq bound

theorem schema_decode_no_file_fields (bytes : Slice Std.U8)
    (record : descriptor.record.Record)
    (hparse : descriptor.record.Record.parse bytes = .ok (.Ok record))
    (hno : AuthzProof.Record.occurrences record.fields.val (⟨1, by decide⟩ : Std.U32) = []) :
    descriptor.schema.Schema.decode bytes = .ok (.Ok SchemaDecode.emptySchema) := by
  rw [SchemaDecode.parse_ok bytes record hparse]
  exact decode_loop_no_file_empty record.fields.val hno


theorem read_file_parse_error (schema : Schema) (bytes : Slice Std.U8)
    (error : descriptor.RegistrationError)
    (hparse : descriptor.record.Record.parse bytes = .ok (.Err error)) :
    descriptor.schema.files.Schema.read_file schema bytes = .ok (.Err error, schema) := by
  unfold descriptor.schema.files.Schema.read_file
  simp [hparse, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, bind_ok]

theorem read_file_file_error (schema : Schema) (bytes : Slice Std.U8)
    (record : descriptor.record.Record) (error : descriptor.RegistrationError)
    (hparse : descriptor.record.Record.parse bytes = .ok (.Ok record))
    (hread : descriptor.schema.files.File.read record = .ok (.Err error)) :
    descriptor.schema.files.Schema.read_file schema bytes = .ok (.Err error, schema) := by
  unfold descriptor.schema.files.Schema.read_file
  simp [hparse, hread, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, bind_ok]

theorem decode_loop_first_read_error (schema schema1 : Schema)
    (field : wire.Field) (rest : List wire.Field) (data : Slice Std.U8)
    (error : descriptor.RegistrationError)
    (hpayload : AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32))
    (hbytes : field.value = .Bytes data)
    (hread : descriptor.schema.files.Schema.read_file schema data =
      .ok (.Err error, schema1)) :
    descriptor.schema.Schema.decode_loop ⟨field :: rest⟩ schema =
      .ok (.Err error) := by
  unfold descriptor.schema.Schema.decode_loop
  apply loop_left_done
  · exact decode_body_read_err field rest schema schema1 data error hpayload hbytes hread
  · change 0 < (field :: rest).length + 1
    omega

theorem decode_loop_first_skip (schema : Schema)
    (field : wire.Field) (rest : List wire.Field)
    (hnot : ¬ AuthzProof.Record.Payload field (⟨1, by decide⟩ : Std.U32)) :
    descriptor.schema.Schema.decode_loop (⟨field :: rest⟩ : core.slice.iter.Iter wire.Field) schema =
      descriptor.schema.Schema.decode_loop (⟨rest⟩ : core.slice.iter.Iter wire.Field) schema := by
  unfold descriptor.schema.Schema.decode_loop
  change loop decodeBody (⟨field :: rest⟩, schema) = loop decodeBody (⟨rest⟩, schema)
  have hbody : decodeBody (⟨field :: rest⟩, schema) = .ok (.cont (⟨rest⟩, schema)) :=
    decode_body_skip field rest schema hnot
  have hpos : 0 < LoopBound.steps
      ((⟨field :: rest⟩ : core.slice.iter.Iter wire.Field), schema) := by
    change 0 < (field :: rest).length + 1
    omega
  unfold loop
  have hpos' : LoopBound.steps
      ((⟨field :: rest⟩ : core.slice.iter.Iter wire.Field), schema) =
      (LoopBound.steps ((⟨field :: rest⟩ : core.slice.iter.Iter wire.Field), schema) - 1) + 1 := by
    omega
  rw [hpos']
  simp only [iterate, hbody]
  congr 1

end SchemaFull


-- ---------------------------------------------------------------------------
-- Complete failure/exhaustion propagation branches for Gateway.normalize.

namespace GatewayNormalizeFull

theorem normalize_route_fail (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (error : Error)
    (hroute : request.Gateway.route g method target = .fail error) :
    request.Gateway.normalize g method target body headers = .fail error := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textClone, hroute, bind_fail]

theorem normalize_route_exhausted (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .exhausted) :
    request.Gateway.normalize g method target body headers = .exhausted := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textClone, hroute, bind_exhausted]

theorem normalize_headers_fail (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text)) (error : Error)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .fail error) :
    request.Gateway.normalize g method target body headers = .fail error := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textClone, hroute, hheaders, bind_fail]

theorem normalize_headers_exhausted (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .exhausted) :
    request.Gateway.normalize g method target body headers = .exhausted := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textClone, hroute, hheaders, bind_exhausted]

theorem normalize_query_fail (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed normalized : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8) (error : Error)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .fail error) :
    request.Gateway.normalize g method target body headers = .fail error := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
    hquery, bind_fail]

theorem normalize_query_exhausted (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed normalized : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .exhausted) :
    request.Gateway.normalize g method target body headers = .exhausted := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
    hquery, bind_exhausted]

theorem normalize_body_fail (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed normalized queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8) (error : Error)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .fail error) :
    request.Gateway.normalize g method target body headers = .fail error := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
    hquery, hbody, bind_fail]

theorem normalize_body_exhausted (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed normalized queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .exhausted) :
    request.Gateway.normalize g method target body headers = .exhausted := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
    hquery, hbody, bind_exhausted]

theorem normalize_second_fail (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed normalized queryPairs afterBody : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8) (error : Error)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (true, afterBody))
    (hsecond : request.apply_body_fields queryPairs afterBody = .fail error) :
    request.Gateway.normalize g method target body headers = .fail error := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
    hquery, hbody, hsecond, bind_fail]

theorem normalize_second_exhausted (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed normalized queryPairs afterBody : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (true, afterBody))
    (hsecond : request.apply_body_fields queryPairs afterBody = .exhausted) :
    request.Gateway.normalize g method target body headers = .exhausted := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
    hquery, hbody, hsecond, bind_exhausted]

theorem normalize_allowed_fail (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed normalized queryPairs afterBody afterQuery : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8) (error : Error)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (true, afterBody))
    (hsecond : request.apply_body_fields queryPairs afterBody = .ok (true, afterQuery))
    (hallowed : request.all_fields_allowed g.fields afterQuery = .fail error) :
    request.Gateway.normalize g method target body headers = .fail error := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
    hquery, hbody, hsecond, hallowed, bind_fail]

theorem normalize_allowed_exhausted (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed normalized queryPairs afterBody afterQuery : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (true, afterBody))
    (hsecond : request.apply_body_fields queryPairs afterBody = .ok (true, afterQuery))
    (hallowed : request.all_fields_allowed g.fields afterQuery = .exhausted) :
    request.Gateway.normalize g method target body headers = .exhausted := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
    hquery, hbody, hsecond, hallowed, bind_exhausted]

end GatewayNormalizeFull


-- ---------------------------------------------------------------------------
-- Gateway path splitting and routing helpers.

namespace GatewayRouteFull

theorem is_dash_bytes_ok (part : Slice Std.U8) :
    ∃ b, request.is_dash_bytes part = .ok b := by
  unfold request.is_dash_bytes
  have hlen : Slice.len part = ⟨part.val.length, part.bound⟩ := rfl
  by_cases one : part.val.length = 1
  · have hlenEq : Slice.len part = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj one
    simp only [hlenEq, bne_self_eq_false, Bool.false_eq_true, ite_false]
    have hpos : 0 < part.val.length := by omega
    have hidx : Slice.index_usize part (⟨0, by decide⟩ : Std.Usize) =
        .ok part.val[0] :=
      Slice.index_usize_of_lt part (⟨0, by decide⟩ : Std.Usize) hpos
    simp [hidx]
  · have hne : Slice.len part ≠ (⟨1, by decide⟩ : Std.Usize) := by
      intro h; apply one; simpa using congrArg UScalar.val h
    have hb : (Slice.len part != (⟨1, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr hne
    simp [hb]

theorem push_gateway_segment_shape (path : Slice Std.U8) (start finish : Std.Usize)
    (segments : alloc.vec.Vec name.Text)
    (hstart : start.val ≤ finish.val)
    (hend : finish.val ≤ path.val.length)
    (hcap : segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b out, request.push_gateway_segment path start finish segments = .ok (b, out) ∧
      ((b = true ∧ out.val.length = segments.val.length + 1) ∨
       (b = false ∧ out = segments)) := by
  obtain ⟨left, tail, hsplit, happend, hleftLen⟩ :=
    Aeneas.Bounded.split_at_spec path start (Nat.le_trans hstart hend)
  have htailLen : tail.val.length = path.val.length - start.val := by
    have lengths := congrArg List.length happend
    simp only [List.length_append] at lengths
    omega
  have hsubVal : finish.val - start.val < UScalarTy.Usize.size := by
    have hb := path.bound; omega
  let width : Std.Usize := ⟨finish.val - start.val, hsubVal⟩
  have hsub : finish - start = Result.ok width :=
    UScalar.sub_of_le finish start hstart
  have hwidthLe : width.val ≤ tail.val.length := by
    dsimp [width]; omega
  obtain ⟨part, discarded, hsplitPart, _, _⟩ :=
    Aeneas.Bounded.split_at_spec tail width hwidthLe
  obtain ⟨bEmpty, hbEmpty⟩ : ∃ b, core.slice.Slice.is_empty part = .ok b :=
    ⟨decide (part.val = []), AuthzProof.Primitives.slice_is_empty_exact part⟩
  unfold request.push_gateway_segment
  simp only [hsplit, hsub, hsplitPart, bind_ok, hbEmpty]
  cases bEmpty with
  | true => exact ⟨false, segments, by simp, Or.inr ⟨rfl, rfl⟩⟩
  | false =>
    obtain ⟨bValid, hbValidEq, hspec⟩ := segmentTest part
    simp only [hbValidEq, bind_ok]
    cases bValid with
    | true =>
      obtain ⟨parsed, hparsed⟩ := text_parse_total part
      cases parsed with
      | Ok text =>
        let pushed : alloc.vec.Vec name.Text :=
          ⟨segments.val ++ [text], by simpa using hcap⟩
        have hpushed : segments.push text = .ok pushed :=
          alloc.vec.Vec.push_eq_ok_iff.mpr rfl
        refine ⟨true, pushed, ?_, Or.inl ⟨rfl, ?_⟩⟩
        · simp [hparsed, hpushed]
        · simp [pushed]
      | Err error =>
        refine ⟨false, segments, ?_, Or.inr ⟨rfl, rfl⟩⟩
        simp [hparsed]
    | false =>
      obtain ⟨bDash, hbDash⟩ := is_dash_bytes_ok part
      simp only [hbDash, bind_ok]
      cases bDash with
      | true =>
        obtain ⟨parsed, hparsed⟩ := text_parse_total part
        cases parsed with
        | Ok text =>
          let pushed : alloc.vec.Vec name.Text :=
            ⟨segments.val ++ [text], by simpa using hcap⟩
          have hpushed : segments.push text = .ok pushed :=
            alloc.vec.Vec.push_eq_ok_iff.mpr rfl
          refine ⟨true, pushed, ?_, Or.inl ⟨rfl, ?_⟩⟩
          · simp [hparsed, hpushed]
          · simp [pushed]
        | Err error =>
          refine ⟨false, segments, ?_, Or.inr ⟨rfl, rfl⟩⟩
          simp [hparsed]
      | false =>
        exact ⟨false, segments, by simp, Or.inr ⟨rfl, rfl⟩⟩


private abbrev splitState := alloc.vec.Vec name.Text × Std.Usize × Std.Usize

private def splitInv (path : Slice Std.U8) (x : splitState) : Prop :=
  x.2.1.val ≤ x.2.2.val ∧ x.2.2.val ≤ path.val.length + 1 ∧
    x.1.val.length ≤ x.2.1.val

private def splitRank (path : Slice Std.U8) (x : splitState) : Nat :=
  path.val.length + 1 - x.2.2.val

private def splitBody (path : Slice Std.U8) : splitState →
    Result (ControlFlow splitState (Option (alloc.vec.Vec name.Text))) :=
  fun x => request.split_gateway_segments_loop.body path x.1 x.2.1 x.2.2

private theorem split_body_step (path : Slice Std.U8)
    (hfits : path.val.length + 1 < UScalarTy.Usize.size)
    (x : splitState) (hx : splitInv path x) :
    ∃ flow, splitBody path x = .ok flow ∧
      match flow with
      | .done _ => True
      | .cont y => splitInv path y ∧ splitRank path y < splitRank path x := by
  rcases x with ⟨segments, start, i⟩
  rcases hx with ⟨hstartLe, hiLe, hsegLe⟩
  dsimp only at hstartLe hiLe hsegLe
  have hbase : splitBody path (segments, start, i) =
      request.split_gateway_segments_loop.body path segments start i := rfl
  have hrankX : splitRank path (segments, start, i) =
      path.val.length + 1 - i.val := rfl
  rw [hbase]
  unfold request.split_gateway_segments_loop.body
  dsimp only
  by_cases hle : i.val ≤ path.val.length
  · have hle' : i ≤ Slice.len path := hle
    rw [ite_eq_left hle']
    by_cases heq : i.val = path.val.length
    · have hiEq : i = Slice.len path := UScalar.val_inj heq
      rw [ite_eq_left hiEq]
      have hcap : segments.val.length + 1 < UScalarTy.Usize.size := by omega
      obtain ⟨b, out, hpush, hshape⟩ :=
        push_gateway_segment_shape path start i segments hstartLe (by omega) hcap
      rw [hpush]
      cases b with
      | true =>
        have houtLen : out.val.length = segments.val.length + 1 := by
          rcases hshape with ⟨_, h⟩ | ⟨hbad, _⟩
          · exact h
          · cases hbad
        have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by omega
        let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
        have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
          UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextSafe
        refine ⟨.cont (out, next, next), ?_⟩
        refine And.intro ?_ ?_
        · simp only [bind_ok, hadd, ite_true]
        · refine And.intro ?_ ?_
          · refine And.intro ?_ ?_
            · show next.val ≤ next.val; omega
            · refine And.intro ?_ ?_
              · show next.val ≤ path.val.length + 1
                dsimp [next]; omega
              · show out.val.length ≤ next.val
                rw [houtLen]; dsimp [next]; omega
          · rw [hrankX]
            change path.val.length + 1 - next.val < path.val.length + 1 - i.val
            dsimp [next]
            have := heq; omega
      | false =>
        refine ⟨.done none, ?_⟩
        refine And.intro ?_ trivial
        simp only [bind_ok, Bool.false_eq_true, ite_false]
    · have hiNe : i ≠ Slice.len path := fun h => heq (congrArg UScalar.val h)
      rw [ite_eq_right hiNe]
      have hlt : i.val < path.val.length := by omega
      have hidx : Slice.index_usize path i = .ok path.val[i.val] :=
        Slice.index_usize_of_lt path i hlt
      rw [hidx]
      simp only [bind_ok]
      split
      · have hcap : segments.val.length + 1 < UScalarTy.Usize.size := by
          have hb := path.bound; omega
        obtain ⟨b, out, hpush, hshape⟩ :=
          push_gateway_segment_shape path start i segments hstartLe (by omega) hcap
        rw [hpush]
        cases b with
        | true =>
          have houtLen : out.val.length = segments.val.length + 1 := by
            rcases hshape with ⟨_, h⟩ | ⟨hbad, _⟩
            · exact h
            · cases hbad
          have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by
            have hb := path.bound; omega
          let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
          have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
            UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextSafe
          refine ⟨.cont (out, next, next), ?_⟩
          refine And.intro ?_ ?_
          · simp only [bind_ok, hadd, ite_true]
          · refine And.intro ?_ ?_
            · refine And.intro ?_ ?_
              · show next.val ≤ next.val; omega
              · refine And.intro ?_ ?_
                · show next.val ≤ path.val.length + 1
                  dsimp [next]; omega
                · show out.val.length ≤ next.val
                  rw [houtLen]; dsimp [next]; omega
            · rw [hrankX]
              change path.val.length + 1 - next.val < path.val.length + 1 - i.val
              dsimp [next]; omega
        | false =>
          refine ⟨.done none, ?_⟩
          refine And.intro ?_ trivial
          simp only [bind_ok, Bool.false_eq_true, ite_false]
      · have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by
          have hb := path.bound; omega
        let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
        have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
          UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextSafe
        refine ⟨.cont (segments, start, next), ?_⟩
        refine And.intro ?_ ?_
        · simp only [hadd, bind_ok]
        · refine And.intro ?_ ?_
          · refine And.intro ?_ ?_
            · show start.val ≤ next.val; dsimp [next]; omega
            · refine And.intro ?_ ?_
              · show next.val ≤ path.val.length + 1; dsimp [next]; omega
              · show segments.val.length ≤ start.val; exact hsegLe
          · rw [hrankX]
            change path.val.length + 1 - next.val < path.val.length + 1 - i.val
            dsimp [next]; omega
  · have hgt : ¬ i ≤ Slice.len path := hle
    rw [ite_eq_right hgt]
    refine ⟨.done (some segments), ?_⟩
    exact And.intro rfl trivial

theorem split_gateway_segments_loop_total (path : Slice Std.U8)
    (hfits : path.val.length + 1 < UScalarTy.Usize.size)
    (segments : alloc.vec.Vec name.Text) (start i : Std.Usize)
    (hstartLe : start.val ≤ i.val)
    (hiLe : i.val ≤ path.val.length + 1)
    (hsegLe : segments.val.length ≤ start.val) :
    Total (request.split_gateway_segments_loop path segments start i) := by
  let Inv : splitState → Prop := fun x => splitInv path x
  let rank : splitState → Nat := fun x => splitRank path x
  have hbody : ∀ x, Inv x → ∃ flow, splitBody path x = .ok flow := by
    intro x hx
    obtain ⟨flow, h, _⟩ := split_body_step path hfits x hx
    exact ⟨flow, h⟩
  have hInv : ∀ x, Inv x → ∀ y, splitBody path x = .ok (.cont y) → Inv y := by
    intro x hx y hc
    obtain ⟨flow, h, spec⟩ := split_body_step path hfits x hx
    rw [hc] at h
    cases h
    exact spec.1
  have hrank : ∀ x y, Inv x → splitBody path x = .ok (.cont y) → rank y < rank x := by
    intro x y hx hc
    obtain ⟨flow, h, spec⟩ := split_body_step path hfits x hx
    rw [hc] at h
    cases h
    exact spec.2
  have hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x := by
    rintro ⟨sg, st, ix⟩ hx
    rcases hx with ⟨hst, hix, hsg⟩
    dsimp only at hst hix hsg
    change (path.val.length + 1 - ix.val) + 1 ≤
      UScalarTy.Usize.size - st.val
    have hlen : path.val.length + 2 ≤ UScalarTy.Usize.size := by
      have := hfits
      omega
    calc
      (path.val.length + 1 - ix.val) + 1 ≤ path.val.length + 2 - ix.val := by omega
      _ ≤ UScalarTy.Usize.size - ix.val := Nat.sub_le_sub_right hlen ix.val
      _ ≤ UScalarTy.Usize.size - st.val := Nat.sub_le_sub_left hst _
  have hstartInv : Inv (segments, start, i) := ⟨hstartLe, hiLe, hsegLe⟩
  have htot := loop_total_by_rank (splitBody path) Inv rank hInv hfit hbody hrank
    (segments, start, i) hstartInv
  exact htot

theorem split_gateway_segments_total (path : Slice Std.U8)
    (hfits : path.val.length + 1 < UScalarTy.Usize.size) :
    Total (request.split_gateway_segments path) := by
  unfold request.split_gateway_segments
  exact split_gateway_segments_loop_total path hfits
    (alloc.vec.Vec.new name.Text) (⟨0, by decide⟩ : Std.Usize) (⟨0, by decide⟩ : Std.Usize)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)


theorem match_one_total_self (field : request.GatewayField)
    (segments : Slice name.Text) (cursor : Std.Usize)
    (out : alloc.vec.Vec (name.Text × name.Text)) :
    Total (request.match_one_gateway_field field segments cursor out) →
    Total (request.match_one_gateway_field field segments cursor out) := fun h => h

private abbrev matchLoopState :=
  alloc.vec.Vec (name.Text × name.Text) × Std.Usize × Std.Usize

private theorem match_path_loop_step (fields : Slice request.GatewayField)
    (segments : alloc.vec.Vec name.Text)
    (hOne : ∀ (field : request.GatewayField) (segments : Slice name.Text)
      (cursor : Std.Usize) (out : alloc.vec.Vec (name.Text × name.Text)),
      Total (request.match_one_gateway_field field segments cursor out))
    (x : matchLoopState) (hx : x.2.1.val ≤ fields.val.length) :
    ∃ flow, request.match_gateway_path_loop.body fields segments x.1 x.2.1 x.2.2 = .ok flow ∧
      match flow with
      | .done _ => True
      | .cont y => y.2.1.val ≤ fields.val.length ∧
          fields.val.length - y.2.1.val < fields.val.length - x.2.1.val := by
  rcases x with ⟨o, idx, cur⟩
  dsimp only at hx
  unfold request.match_gateway_path_loop.body
  dsimp only
  by_cases hlt : idx.val < fields.val.length
  · have hlt' : idx < Slice.len fields := hlt
    rw [ite_eq_left hlt']
    have hidxField : Slice.index_usize fields idx = .ok fields.val[idx.val] :=
      Slice.index_usize_of_lt fields idx hlt
    rw [hidxField]
    simp only [bind_ok]
    obtain ⟨one, hone⟩ := hOne fields.val[idx.val] (alloc.vec.Vec.deref segments) cur o
    rw [hone]
    rcases one with ⟨b, cursor1, out1⟩
    simp only [bind_ok]
    cases b with
    | true =>
      have hs : idx.val + 1 < UScalarTy.Usize.size := by
        have hb0 := fields.bound; omega
      let next : Std.Usize := ⟨idx.val + 1, hs⟩
      have hadd : idx + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt idx (⟨1, by decide⟩ : Std.Usize) hs
      refine ⟨.cont (out1, next, cursor1), ?_⟩
      refine And.intro ?_ ?_
      · simp only [hadd, bind_ok, ite_true]
      · refine And.intro ?_ ?_
        · show next.val ≤ fields.val.length; dsimp [next]; omega
        · show fields.val.length - next.val < fields.val.length - idx.val
          dsimp [next]; omega
    | false =>
      refine ⟨.done none, ?_⟩
      refine And.intro ?_ trivial
      simp only [Bool.false_eq_true, ite_false]
  · have hnot : ¬ (idx < Slice.len fields) := hlt
    rw [ite_eq_right hnot]
    by_cases hcur : (cur != alloc.vec.Vec.len segments) = true
    · refine ⟨.done none, ?_⟩
      refine And.intro ?_ trivial
      simp only [hcur, ite_true]
    · have hcurFalse : (cur != alloc.vec.Vec.len segments) = false := by
        cases h : (cur != alloc.vec.Vec.len segments) <;> simp_all
      refine ⟨.done (some o), ?_⟩
      refine And.intro ?_ trivial
      simp only [hcurFalse, Bool.false_eq_true, ite_false]

private theorem match_path_loop_total_of_one (fields : Slice request.GatewayField)
    (segments : alloc.vec.Vec name.Text) (out : alloc.vec.Vec (name.Text × name.Text))
    (fi cursor : Std.Usize)
    (hOne : ∀ (field : request.GatewayField) (segments : Slice name.Text)
      (cursor : Std.Usize) (out : alloc.vec.Vec (name.Text × name.Text)),
      Total (request.match_one_gateway_field field segments cursor out))
    (hfi : fi.val ≤ fields.val.length) :
    Total (request.match_gateway_path_loop fields segments out fi cursor) := by
  let body : matchLoopState →
      Result (ControlFlow matchLoopState
        (Option (alloc.vec.Vec (name.Text × name.Text)))) :=
    fun x => request.match_gateway_path_loop.body fields segments x.1 x.2.1 x.2.2
  let Inv : matchLoopState → Prop := fun x => x.2.1.val ≤ fields.val.length
  let rank : matchLoopState → Nat := fun x => fields.val.length - x.2.1.val
  have hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow := by
    intro x hx
    obtain ⟨flow, h, _⟩ := match_path_loop_step fields segments hOne x hx
    exact ⟨flow, h⟩
  have hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y := by
    intro x hx y hc
    obtain ⟨flow, h, spec⟩ := match_path_loop_step fields segments hOne x hx
    have hcRaw : request.match_gateway_path_loop.body fields segments x.1 x.2.1 x.2.2 =
        .ok (.cont y) := hc
    rw [h] at hcRaw
    cases hcRaw
    exact spec.1
  have hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x := by
    intro x y hx hc
    obtain ⟨flow, h, spec⟩ := match_path_loop_step fields segments hOne x hx
    have hcRaw : request.match_gateway_path_loop.body fields segments x.1 x.2.1 x.2.2 =
        .ok (.cont y) := hc
    rw [h] at hcRaw
    cases hcRaw
    exact spec.2
  have hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x := by
    rintro ⟨o, idx, cur⟩ hx
    change idx.val ≤ fields.val.length at hx
    change (fields.val.length - idx.val) + 1 ≤
      UScalarTy.Usize.size - idx.val
    have hb := fields.bound
    omega
  exact loop_total_by_rank body Inv rank hInv hfit hbody hrank
    (out, fi, cursor) hfi

theorem match_gateway_path_total_of_one (fields : Slice request.GatewayField)
    (path : Slice Std.U8)
    (hfits : path.val.length + 1 < UScalarTy.Usize.size)
    (hOne : ∀ (field : request.GatewayField) (segments : Slice name.Text)
      (cursor : Std.Usize) (out : alloc.vec.Vec (name.Text × name.Text)),
      Total (request.match_one_gateway_field field segments cursor out)) :
    Total (request.match_gateway_path fields path) := by
  unfold request.match_gateway_path
  obtain ⟨segments, hseg⟩ := split_gateway_segments_total path hfits
  simp only [hseg, bind_ok]
  cases segments with
  | none => exact ⟨none, rfl⟩
  | some segs =>
    obtain ⟨answer, hloop⟩ := match_path_loop_total_of_one fields segs
      (alloc.vec.Vec.new (name.Text × name.Text)) (⟨0, by decide⟩ : Std.Usize)
      (⟨0, by decide⟩ : Std.Usize) hOne (Nat.zero_le _)
    exact ⟨answer, by simpa using hloop⟩

end GatewayRouteFull


-- ---------------------------------------------------------------------------
-- Gateway template-field parser branch matrix.

namespace GatewayParseFull

private theorem loop_left_done {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (y : α)
    (h : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]


theorem template_part_end_eq_start (stem : Slice Std.U8) (pos : Std.Usize) :
    request.parse_gateway_template_part stem pos pos = .ok none := by
  unfold request.parse_gateway_template_part
  simp

theorem parse_fields_loop_end_complete (stem : Slice Std.U8)
    (fields : alloc.vec.Vec request.GatewayField) (depth part_start i : Std.Usize)
    (hgt : stem.val.length < i.val) (hdepth : depth.val = 0) :
    request.parse_gateway_fields_loop stem fields depth part_start i =
      .ok (some fields) := by
  unfold request.parse_gateway_fields_loop
  apply loop_left_done
  · unfold request.parse_gateway_fields_loop.body
    dsimp only
    have hgt' : ¬ i ≤ Slice.len stem := by
      show ¬ (i.val ≤ stem.val.length); omega
    rw [ite_eq_right hgt']
    have hbne : (depth != (⟨0, by decide⟩ : Std.Usize)) = false := by
      have heq : depth = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj hdepth
      simp [heq]
    simp [hbne]
  · change 0 < UScalarTy.Usize.size - depth.val
    have hb := depth.bound
    omega

theorem parse_fields_loop_end_unclosed (stem : Slice Std.U8)
    (fields : alloc.vec.Vec request.GatewayField) (depth part_start i : Std.Usize)
    (hgt : stem.val.length < i.val) (hdepth : depth.val ≠ 0) :
    request.parse_gateway_fields_loop stem fields depth part_start i =
      .ok none := by
  unfold request.parse_gateway_fields_loop
  apply loop_left_done
  · unfold request.parse_gateway_fields_loop.body
    dsimp only
    have hgt' : ¬ i ≤ Slice.len stem := by
      show ¬ (i.val ≤ stem.val.length); omega
    rw [ite_eq_right hgt']
    have hbne : (depth != (⟨0, by decide⟩ : Std.Usize)) = true := by
      apply bne_iff_ne.mpr
      intro heq
      exact hdepth (congrArg UScalar.val heq)
    simp [hbne]
  · change 0 < UScalarTy.Usize.size - depth.val
    have hb := depth.bound
    omega

theorem parse_fields_empty (stem : Slice Std.U8) (hstem : stem.val = []) :
    request.parse_gateway_fields stem = .ok none := by
  unfold request.parse_gateway_fields
  unfold request.parse_gateway_fields_loop
  apply loop_left_done
  · unfold request.parse_gateway_fields_loop.body
    dsimp only
    have hlen : Slice.len stem = (⟨0, by decide⟩ : Std.Usize) := by
      apply UScalar.val_inj
      show stem.val.length = 0
      simp [hstem]
    have hpart : request.parse_gateway_template_part stem (⟨0, by decide⟩ : Std.Usize)
        (⟨0, by decide⟩ : Std.Usize) = .ok none := template_part_end_eq_start stem _
    simp [hlen, hpart, AuthzProof.Primitives.uscalar_le_iff]
  · change 0 < UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val
    exact (by decide)


theorem gateway_parse_no_colon (method rpc template : name.Text)
    (first : Std.U8) (restList : List Std.U8) (head rest : Slice Std.U8)
    (colon : Std.Usize)
    (hfirst : first.val = 47)
    (htemplate : template.val = first :: restList)
    (hsplit1 : core.slice.Slice.split_at template (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, rest))
    (hfind : request.find_byte rest (⟨58, by decide⟩ : Std.U8) = .ok colon)
    (hcolon : ¬ (colon < Slice.len rest))
    (fieldsResult : Option (alloc.vec.Vec request.GatewayField))
    (hfields : request.parse_gateway_fields rest = .ok fieldsResult)
    (bodyResult : Option (Option name.Text))
    (hbody : request.match_raw_body template = .ok bodyResult) :
    request.Gateway.parse method rpc template =
      match fieldsResult, bodyResult with
      | some fields, some body =>
        .ok (some { rpc := rpc, path := template, method := method,
                    body := body, suffix := none, fields := fields })
      | _, _ => .ok none := by
  have hemp : core.slice.Slice.is_empty template = .ok false := by
    change Result.ok template.val.isEmpty = .ok false
    simp [htemplate]
  have hidx : Slice.index_usize template (⟨0, by decide⟩ : Std.Usize) = .ok first := by
    have h0 := Slice.index_usize_of_lt template (⟨0, by decide⟩ : Std.Usize)
      (by simp [htemplate])
    simpa [htemplate] using h0
  have hfirstEq : first = (⟨47, by decide⟩ : Std.U8) :=
    (AuthzProof.Primitives.uscalar_eq_iff _ _).mpr hfirst
  have hbneFalse : (first != (⟨47, by decide⟩ : Std.U8)) = false := by
    simp [hfirstEq]
  unfold request.Gateway.parse
  simp only [AuthzProof.textAsBytes, bind_ok, hemp, Bool.false_eq_true, ite_false,
    hidx, hbneFalse, hsplit1, hfind, hcolon, hfields, hbody,
    AuthzProof.textClone]
  cases fieldsResult <;> cases bodyResult <;> rfl

def colonParseOutcome (rpc template method : name.Text)
    (suffixResult : Option name.Text)
    (fieldsResult : Option (alloc.vec.Vec request.GatewayField))
    (bodyResult : Option (Option name.Text)) (camel : Bool) :
    Result (Option request.Gateway) :=
  if camel then
    match fieldsResult, bodyResult with
    | some fields, some body =>
      .ok (some { rpc := rpc, path := template, method := method,
                  body := body, suffix := suffixResult, fields := fields })
    | _, _ => .ok none
  else .ok none

theorem gateway_parse_colon (method rpc template : name.Text)
    (first : Std.U8) (restList : List Std.U8) (head rest : Slice Std.U8)
    (colon : Std.Usize) (parts : Slice Std.U8 × Slice Std.U8)
    (afterColon : Slice Std.U8 × Slice Std.U8)
    (camel : Bool) (suffixResult : Option name.Text)
    (fieldsResult : Option (alloc.vec.Vec request.GatewayField))
    (bodyResult : Option (Option name.Text))
    (hfirst : first.val = 47)
    (htemplate : template.val = first :: restList)
    (hsplit1 : core.slice.Slice.split_at template (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, rest))
    (hfind : request.find_byte rest (⟨58, by decide⟩ : Std.U8) = .ok colon)
    (hcolon : colon < Slice.len rest)
    (hsplitColon : core.slice.Slice.split_at rest colon = .ok parts)
    (hsplitTail : core.slice.Slice.split_at parts.2 (⟨1, by decide⟩ : Std.Usize) =
      .ok afterColon)
    (hcamel : request.camel_suffix afterColon.2 = .ok camel)
    (htext : request.parse_text_opt afterColon.2 = .ok suffixResult)
    (hfields : request.parse_gateway_fields parts.1 = .ok fieldsResult)
    (hbody : request.match_raw_body template = .ok bodyResult) :
    request.Gateway.parse method rpc template =
      colonParseOutcome rpc template method suffixResult fieldsResult bodyResult camel := by
  have hemp : core.slice.Slice.is_empty template = .ok false := by
    change Result.ok template.val.isEmpty = .ok false
    simp [htemplate]
  have hidx : Slice.index_usize template (⟨0, by decide⟩ : Std.Usize) = .ok first := by
    have h0 := Slice.index_usize_of_lt template (⟨0, by decide⟩ : Std.Usize)
      (by simp [htemplate])
    simpa [htemplate] using h0
  have hfirstEq : first = (⟨47, by decide⟩ : Std.U8) :=
    (AuthzProof.Primitives.uscalar_eq_iff _ _).mpr hfirst
  have hbneFalse : (first != (⟨47, by decide⟩ : Std.U8)) = false := by
    simp [hfirstEq]
  unfold request.Gateway.parse
  simp only [AuthzProof.textAsBytes, bind_ok, hemp, Bool.false_eq_true, ite_false,
    hidx, hbneFalse, ite_true, hsplit1, hfind, hcolon, hsplitColon, hsplitTail,
    hcamel, htext, hfields, hbody, AuthzProof.textClone]
  cases camel <;> cases fieldsResult <;> cases bodyResult <;> simp [colonParseOutcome]

end GatewayParseFull


theorem parse_text_opt_total (bytes : Slice Std.U8) :
    Total (request.parse_text_opt bytes) := by
  obtain ⟨parsed, hparsed⟩ := text_parse_total bytes
  unfold request.parse_text_opt
  rw [hparsed]
  simp only [bind_ok]
  cases parsed with
  | Ok value => exact ⟨some value, rfl⟩
  | Err error => exact ⟨none, rfl⟩

theorem schema_decode_empty_reduce :
    descriptor.schema.Schema.decode (⟨[], by decide⟩ : Slice Std.U8) =
      .ok (.Ok SchemaDecode.emptySchema) := rfl

end AuthzProof.GatewaySchemaFull
