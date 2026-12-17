module
public import AuthzProof.CatalogSizeSchema

/-! Schema transition bounds continuing from `CatalogSizeSchema`.
    Currently closes the `File.read` options-record transition; the remaining
    helpers are listed in the companion report. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogSizeSchemaBuild
open AuthzProof
open AuthzProof.CatalogSize
open AuthzProof.CatalogSizePipeline
open AuthzProof.CatalogSizeSchema

private theorem file_read_tail_options
    (r : descriptor.record.Record) (val val1 : name.Text)
    (file : descriptor.schema.File) {L : Nat}
    (hall : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val ≤ L)
    (hL : L < UScalarTy.Usize.size)
    (h : (do
      let r3 ← descriptor.record.Record.strings r (⟨3, by decide⟩ : Std.U32)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 => do
        let i := alloc.vec.Vec.len val2
        let r4 ← descriptor.schema.files.import_indices r (⟨10, by decide⟩ : Std.U32) i
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 => do
          let i1 := alloc.vec.Vec.len val2
          let r5 ← descriptor.schema.files.import_indices r (⟨11, by decide⟩ : Std.U32) i1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ => do
            let r6 ← descriptor.record.Record.strings r (⟨15, by decide⟩ : Std.U32)
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 => do
              let r7 ← descriptor.record.Record.merged r (⟨8, by decide⟩ : Std.U32)
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                .ok (core.result.Result.Ok
                  ({ «name» := val, package := val1, dependencies := val2,
                     public_dependencies := val3, option_dependencies := val4,
                     options := val5 } : descriptor.schema.File))
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  descriptor.schema.File (core.convert.FromSame
                    descriptor.RegistrationError) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                descriptor.schema.File (core.convert.FromSame
                  descriptor.RegistrationError) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              descriptor.schema.File (core.convert.FromSame
                descriptor.RegistrationError) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            descriptor.schema.File (core.convert.FromSame
              descriptor.RegistrationError) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          descriptor.schema.File (core.convert.FromSame
            descriptor.RegistrationError) residual) = .ok (.Ok file)) :
    RecordBounded L file.options := by
  cases h3 : descriptor.record.Record.strings r (⟨3, by decide⟩ : Std.U32) with
  | fail e => simp [h3] at h
  | exhausted => simp [h3] at h
  | ok a3 =>
    cases a3 with
    | Err e => simp [h3, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val2 =>
      simp only [h3, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      cases h4 : descriptor.schema.files.import_indices r (⟨10, by decide⟩ : Std.U32)
          (alloc.vec.Vec.len val2) with
      | fail e => simp [h4] at h
      | exhausted => simp [h4] at h
      | ok ans4 =>
        cases ans4 with
        | Err e => simp [h4, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok val3 =>
          simp only [h4, bind_ok] at h
          cases h5 : descriptor.schema.files.import_indices r (⟨11, by decide⟩ : Std.U32)
              (alloc.vec.Vec.len val2) with
          | fail e => simp [h5] at h
          | exhausted => simp [h5] at h
          | ok ans5 =>
            cases ans5 with
            | Err e => simp [h5, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
            | Ok val5 =>
              simp only [h5, bind_ok] at h
              cases h6 : descriptor.record.Record.strings r (⟨15, by decide⟩ : Std.U32) with
              | fail e => simp [h6] at h
              | exhausted => simp [h6] at h
              | ok a6 =>
                cases a6 with
                | Err e => simp [h6, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at h
                | Ok val4 =>
                  simp only [h6, bind_ok] at h
                  cases h7 : descriptor.record.Record.merged r (⟨8, by decide⟩ : Std.U32) with
                  | fail e => simp [h7] at h
                  | exhausted => simp [h7] at h
                  | ok a7 =>
                    cases a7 with
                    | Err e => simp [h7, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at h
                    | Ok val7 =>
                      simp only [h7, bind_ok] at h
                      injection h with inner
                      injection inner with recEq
                      cases recEq
                      exact record_merged_bound_of_payloads h7 hall hL

set_option maxHeartbeats 1000000 in
theorem file_read_options_bound {r : descriptor.record.Record}
    {file : descriptor.schema.File} {L : Nat}
    (hall : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val ≤ L)
    (hL : L < UScalarTy.Usize.size)
    (h : descriptor.schema.files.File.read r = .ok (.Ok file)) :
    RecordBounded L file.options := by
  unfold descriptor.schema.files.File.read at h
  cases h1 : descriptor.record.Record.string r (⟨1, by decide⟩ : Std.U32) with
  | fail e => simp [h1] at h
  | exhausted => simp [h1] at h
  | ok a1 =>
    cases a1 with
    | Err e => simp [h1, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [h1, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      cases h2 : descriptor.record.Record.string r (⟨2, by decide⟩ : Std.U32) with
      | fail e => simp [h2] at h
      | exhausted => simp [h2] at h
      | ok a2 =>
        cases a2 with
        | Err e => simp [h2,             core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok val1 =>
          simp only [h2, bind_ok,             AuthzProof.textIsEmpty] at h
          by_cases hempty : val.val = []
          · simp [hempty] at h
          · simp only [hempty, decide_false, Bool.false_eq_true, ite_false] at h
            by_cases hempty1 : val1.val = []
            · simp only [hempty1, decide_true, ite_true] at h
              exact file_read_tail_options r val val1 file hall hL h
            · simp only [hempty1, decide_false, Bool.false_eq_true, ite_false] at h
              cases hid : descriptor.schema.identifier val1 true with
              | fail e => simp [hid] at h
              | exhausted => simp [hid] at h
              | ok b =>
                cases b with
                | false => simp [hid] at h
                | true =>
                  simp only [hid, bind_ok] at h
                  exact file_read_tail_options r val val1 file hall hL h

end AuthzProof.CatalogSizeSchemaBuild
