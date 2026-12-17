module
public import AuthzProof.CatalogSizePipeline

/-! Schema decoding transition bounds towards
    `SchemaOptionsBounded input.length`.  This file collects reusable
    `Record` payload/merged facts and schema-helper preservation lemmas. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogSizeSchema
open AuthzProof
open AuthzProof.CatalogSize
open AuthzProof.CatalogSizePipeline

theorem record_merged_bound_of_payloads {record merged : descriptor.record.Record}
    {number : Std.U32} {L : Nat}
    (h : descriptor.record.Record.merged record number = .ok (.Ok merged))
    (hall : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val ≤ L)
    (hL : L < UScalarTy.Usize.size) :
    RecordBounded L merged := by
  have room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val <
      UScalarTy.Usize.size := Nat.lt_of_le_of_lt hall hL
  exact record_merged_bound h hall room

theorem record_option_payload_bound {record : descriptor.record.Record}
    {number : Std.U32} {parsed : descriptor.record.Record} {L : Nat}
    (h : descriptor.record.Record.option record number = .ok (.Ok (some parsed)))
    (hb : RecordBounded L record) : RecordBounded L parsed :=
  record_option_bound h hb

/-- Generic loop monotonicity for option-record results. -/
private theorem iterate_option_record_fixed {State : Type}
    {body : State → Result (ControlFlow State
      (core.result.Result (Option descriptor.record.Record)
        descriptor.RegistrationError))}
    {value : descriptor.record.Record}
    (hdone : ∀ s r, body s = .ok (.done (.Ok r)) → r = some value) :
    ∀ (k : Nat) (s : State) r,
      iterate body k s = .ok (.Ok r) → r = some value := by
  intro k
  induction k with
  | zero =>
    intro s r h
    cases h
  | succ k ih =>
    intro s r h
    cases hb : body s with
    | fail e => simp [iterate, hb] at h
    | exhausted => simp [iterate, hb] at h
    | ok flow =>
      cases flow with
      | done answer =>
        cases answer with
        | Ok res =>
          simp only [iterate, hb, Result.ok.injEq] at h
          have same : res = r := core.result.Result.Ok.inj h
          subst same
          exact hdone s res hb
        | Err err => simp [iterate, hb] at h
      | cont next =>
        simp only [iterate, hb] at h
        exact ih next r h

private theorem annotation_loop_body_done
    (files : alloc.vec.Vec descriptor.schema.File)
    (messages : alloc.vec.Vec descriptor.schema.Message)
    (enums : alloc.vec.Vec descriptor.schema.Enum)
    (services : alloc.vec.Vec descriptor.schema.Service)
    (extensions : alloc.vec.Vec descriptor.schema.Extension)
    (target : Slice Std.U8) (number : Std.U32) (message : Slice Std.U8)
    (value : descriptor.record.Record)
    (visible : alloc.vec.Vec name.Text)
    (iter : core.slice.iter.Iter descriptor.schema.Extension)
    (found : Bool) (r : Option descriptor.record.Record)
    (h : descriptor.schema.imports.Schema.annotation_loop.body files messages
      enums services extensions target number message value visible iter found =
        .ok (.done (.Ok r))) :
    r = some value := by
  cases iter with
  | mk remaining =>
    cases remaining with
    | nil =>
      simp only [descriptor.schema.imports.Schema.annotation_loop.body,
        core.slice.iter.IteratorSliceIter.next, bind_ok] at h
      cases found <;> simp_all
    | cons extension rest =>
      obtain ⟨file, extTarget, column⟩ := extension
      simp only [descriptor.schema.imports.Schema.annotation_loop.body,
        core.slice.iter.IteratorSliceIter.next, bind_ok,
        AuthzProof.textIs] at h
      by_cases hnum : column.number = number
      · simp only [hnum, ite_true] at h
        by_cases htarget : decide (extTarget.val = target.val) = true
        · simp only [htarget, ite_true] at h
          cases ht : column.type_name with
          | none => simp [ht] at h
          | some name1 =>
            simp only [ht] at h
            by_cases hfound : found = true
            · simp [hfound] at h
            · simp only [hfound, Bool.false_eq_true, ite_false] at h
              by_cases hrep : column.repeated = true
              · simp [hrep] at h
              · simp only [hrep, Bool.false_eq_true, ite_false] at h
                by_cases hkind : (column.kind != (⟨11, by decide⟩ : Std.U8)) = true
                · simp [hkind] at h
                · simp only [hkind, Bool.false_eq_true, ite_false] at h
                  by_cases hmatch : decide (name1.val = message.val) = true
                  · simp only [hmatch, ite_true] at h
                    cases hmsg : descriptor.schema.Schema.message
                        { files := files, messages := messages, enums := enums,
                          services := services, extensions := extensions } name1 with
                    | fail e => simp [hmsg] at h
                    | exhausted => simp [hmsg] at h
                    | ok o1 =>
                      simp only [hmsg, bind_ok] at h
                      by_cases hnone : core.option.Option.is_none o1 = true
                      · simp [hnone] at h
                      · simp only [hnone, Bool.false_eq_true, ite_false] at h
                        cases hfind : alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice descriptor.schema.File)
                            files file with
                        | fail e => simp [hfind] at h
                        | exhausted => simp [hfind] at h
                        | ok f =>
                          simp only [hfind, bind_ok] at h
                          cases hc : descriptor.schema.contains visible f.name with
                          | fail e => simp [hc] at h
                          | exhausted => simp [hc] at h
                          | ok b3 =>
                            cases b3 <;> simp_all
                  · simp only [hmatch, Bool.false_eq_true, ite_false] at h
                    simp at h
        · simp only [htarget, Bool.false_eq_true, ite_false] at h
          simp at h
      · simp [hnum] at h

private theorem annotation_loop_done
    (self : descriptor.schema.Schema)
    (target : Slice Std.U8) (number : Std.U32) (message : Slice Std.U8)
    (value : descriptor.record.Record) (visible : alloc.vec.Vec name.Text)
    (iter : core.slice.iter.Iter descriptor.schema.Extension)
    (found : Bool) (r : Option descriptor.record.Record)
    (h : descriptor.schema.imports.Schema.annotation_loop iter self.files
      self.messages self.enums self.services self.extensions target number
      message value visible found = .ok (.Ok r)) :
    r = some value := by
  unfold descriptor.schema.imports.Schema.annotation_loop at h
  unfold Aeneas.Bounded.loop at h
  refine iterate_option_record_fixed (body := fun s =>
    descriptor.schema.imports.Schema.annotation_loop.body self.files self.messages
      self.enums self.services self.extensions target number message value visible
      s.1 s.2) (value := value) ?_ _ _ _ h
  intro s res hs
  obtain ⟨it, fd⟩ := s
  exact annotation_loop_body_done self.files self.messages self.enums self.services
    self.extensions target number message value visible it fd res hs

theorem annotation_some_bound {schema : descriptor.schema.Schema}
    {file : Std.Usize} {options : descriptor.record.Record}
    {target : Slice Std.U8} {number : Std.U32} {message : Slice Std.U8}
    {value : descriptor.record.Record} {L : Nat}
    (hopt : RecordBounded L options)
    (h : descriptor.schema.imports.Schema.annotation schema file options target
      number message = .ok (.Ok (some value))) :
    RecordBounded L value := by
  unfold descriptor.schema.imports.Schema.annotation at h
  cases hread : descriptor.record.Record.option options number with
  | fail e => simp [hread] at h
  | exhausted => simp [hread] at h
  | ok answer =>
    cases answer with
    | Err e => simp [hread, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok selected =>
      cases selected with
      | none => simp [hread, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      | some rec =>
        simp only [hread, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
        cases hvis : descriptor.schema.imports.Schema.visible schema file true with
        | fail e => simp [hvis] at h
        | exhausted => simp [hvis] at h
        | ok ans =>
          cases ans with
          | Err e => simp [hvis,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at h
          | Ok vis =>
            simp only [hvis, bind_ok] at h
            have hloop : descriptor.schema.imports.Schema.annotation_loop
                (⟨schema.extensions.val⟩ : core.slice.iter.Iter descriptor.schema.Extension)
                schema.files schema.messages schema.enums schema.services
                schema.extensions target number message rec vis false =
                  .ok (.Ok (some value)) := by
              simpa only [core.slice.Slice.iter, alloc.vec.Vec.deref, bind_ok] using h
            have hsame : some value = some rec :=
              annotation_loop_done schema target number message rec vis
                ⟨schema.extensions.val⟩ false (some value) hloop
            injection hsame with sameRec
            subst sameRec
            exact record_option_bound hread hopt

end AuthzProof.CatalogSizeSchema
