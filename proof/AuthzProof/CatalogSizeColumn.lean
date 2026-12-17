module
public import AuthzProof.CatalogSizeSchemaFiles

/-! Column, columns, enum and extension decoding transitions preserving
    `SchemaOptionsBounded` and bounding decoded column options. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogSizeColumn
open AuthzProof
open AuthzProof.CatalogSize
open AuthzProof.CatalogSizePipeline
open AuthzProof.CatalogSizeSchema
open AuthzProof.CatalogSizeSchemaBuild
open AuthzProof.CatalogSizeSchemaFiles

def ColumnResultHasOptions (opts : descriptor.record.Record)
    (res : Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)) : Prop :=
  ∀ inner, res = .ok inner → ∀ column, inner = .Ok column → column.options = opts

def ColumnResultImpossible
    (res : Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)) : Prop :=
  ∀ inner, res = .ok inner → ∀ column, inner = .Ok column → False

theorem columnResultHasOptions_ok_err {opts : descriptor.record.Record}
    {e : descriptor.RegistrationError} :
    ColumnResultHasOptions opts (.ok (.Err e)) := by
  intro inner hi column hc
  cases hi
  cases hc

theorem columnResultHasOptions_ok_column {opts : descriptor.record.Record}
    {column : descriptor.schema.Column} (h : column.options = opts) :
    ColumnResultHasOptions opts (.ok (.Ok column)) := by
  intro inner hi column' hc
  cases hi
  cases hc
  exact h

theorem columnResultHasOptions_fail {opts : descriptor.record.Record}
    {e : Error} :
    ColumnResultHasOptions opts (.fail e) := by
  intro inner h
  cases h

theorem columnResultHasOptions_exhausted {opts : descriptor.record.Record} :
    ColumnResultHasOptions opts (.exhausted) := by
  intro inner h
  cases h

theorem columnResultHasOptions_bind {α : Type}
    {x : Result α}
    {k : α → Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    {opts : descriptor.record.Record}
    (hk : ∀ a, ColumnResultHasOptions opts (k a)) :
    ColumnResultHasOptions opts (x >>= k) := by
  intro inner hi column hc
  cases x with
  | ok a => exact hk a inner hi column hc
  | fail e => simp at hi
  | exhausted => simp at hi


theorem columnResultHasOptions_bind_ok {α : Type}
    {opts : descriptor.record.Record} {a : α}
    {k : α → Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hk : ColumnResultHasOptions opts (k a)) :
    ColumnResultHasOptions opts ((.ok a : Result α) >>= k) := by
  simpa only [Aeneas.Bounded.bind_ok] using hk

theorem columnResultHasOptions_bind_fail {α : Type} {e : Error}
    {opts : descriptor.record.Record}
    {k : α → Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)} :
    ColumnResultHasOptions opts ((.fail e : Result α) >>= k) := by
  simpa only [Aeneas.Bounded.bind_fail] using
    (columnResultHasOptions_fail (opts := opts) (e := e))

theorem columnResultHasOptions_bind_exhausted {α : Type}
    {opts : descriptor.record.Record}
    {k : α → Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)} :
    ColumnResultHasOptions opts ((.exhausted : Result α) >>= k) := by
  simpa only [Aeneas.Bounded.bind_exhausted] using
    (columnResultHasOptions_exhausted (opts := opts))

theorem columnResultHasOptions_ite {p : Prop} [Decidable p]
    {opts : descriptor.record.Record}
    {x y : Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hx : ColumnResultHasOptions opts x) (hy : ColumnResultHasOptions opts y) :
    ColumnResultHasOptions opts (if p then x else y) := by
  by_cases hp : p
  · simp [hp, hx]
  · simp [hp, hy]

theorem columnResultHasOptions_branch_ok {α ε : Type}
    {opts : descriptor.record.Record} {v : α}
    {k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α →
      Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hc : ColumnResultHasOptions opts (k (.Continue v))) :
    ColumnResultHasOptions opts
      ((core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result α ε)) >>= k) := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Bounded.bind_ok]
  exact hc

theorem columnResultHasOptions_branch_bind {α ε : Type}
    {opts : descriptor.record.Record}
    {r : core.result.Result α ε}
    {k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α →
      Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hc : ∀ v, ColumnResultHasOptions opts (k (.Continue v)))
    (hb : ∀ e, ColumnResultHasOptions opts (k (.Break (.Err e)))) :
    ColumnResultHasOptions opts
      ((core.result.Result.Insts.CoreOpsTry.branch r) >>= k) := by
  cases r with
  | Ok v => exact hc v
  | Err e => exact hb e

theorem columnResultHasOptions_fromResidual {opts : descriptor.record.Record}
    {res : core.result.Result Never descriptor.RegistrationError} :
    ColumnResultHasOptions opts
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        descriptor.schema.Column
        (core.convert.FromSame descriptor.RegistrationError) res) := by
  cases res with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, Aeneas.Bounded.bind_ok]
    exact columnResultHasOptions_ok_err

theorem columnResultHasOptions_merged_ok
    {r : descriptor.record.Record} {opts : descriptor.record.Record}
    {k : core.result.Result descriptor.record.Record descriptor.RegistrationError →
      Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hmerged : descriptor.record.Record.merged r (⟨8, by decide⟩ : Std.U32) =
      .ok (.Ok opts))
    (hk : ColumnResultHasOptions opts (k (.Ok opts))) :
    ColumnResultHasOptions opts
      (descriptor.record.Record.merged r (⟨8, by decide⟩ : Std.U32) >>= k) := by
  simp only [hmerged, Aeneas.Bounded.bind_ok]
  exact hk

theorem columnResultImpossible_ok_err
    {e : descriptor.RegistrationError} :
    ColumnResultImpossible (.ok (.Err e)) := by
  intro inner hi column hc
  cases hi
  cases hc

theorem columnResultImpossible_fail {e : Error} :
    ColumnResultImpossible (.fail e) := by
  intro inner h
  cases h

theorem columnResultImpossible_exhausted :
    ColumnResultImpossible (.exhausted) := by
  intro inner h
  cases h

theorem columnResultImpossible_bind {α : Type}
    {x : Result α}
    {k : α → Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hk : ∀ a, ColumnResultImpossible (k a)) :
    ColumnResultImpossible (x >>= k) := by
  intro inner hi column hc
  cases x with
  | ok a => exact hk a inner hi column hc
  | fail e => simp at hi
  | exhausted => simp at hi


theorem columnResultImpossible_bind_ok {α : Type} {a : α}
    {k : α → Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hk : ColumnResultImpossible (k a)) :
    ColumnResultImpossible ((.ok a : Result α) >>= k) := by
  simpa only [Aeneas.Bounded.bind_ok] using hk

theorem columnResultImpossible_bind_fail {α : Type} {e : Error}
    {k : α → Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)} :
    ColumnResultImpossible ((.fail e : Result α) >>= k) := by
  simpa only [Aeneas.Bounded.bind_fail] using
    (columnResultImpossible_fail (e := e))

theorem columnResultImpossible_bind_exhausted {α : Type}
    {k : α → Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)} :
    ColumnResultImpossible ((.exhausted : Result α) >>= k) := by
  simpa only [Aeneas.Bounded.bind_exhausted] using
    (columnResultImpossible_exhausted)

theorem columnResultImpossible_ite {p : Prop} [Decidable p]
    {x y : Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hx : ColumnResultImpossible x) (hy : ColumnResultImpossible y) :
    ColumnResultImpossible (if p then x else y) := by
  by_cases hp : p
  · simp [hp, hx]
  · simp [hp, hy]

theorem columnResultImpossible_branch_err {α ε : Type}
    {e : ε}
    {k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α →
      Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hb : ColumnResultImpossible (k (.Break (.Err e)))) :
    ColumnResultImpossible
      ((core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε)) >>= k) := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Bounded.bind_ok]
  exact hb

theorem columnResultImpossible_branch_bind {α ε : Type}
    {r : core.result.Result α ε}
    {k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α →
      Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hc : ∀ v, ColumnResultImpossible (k (.Continue v)))
    (hb : ∀ e, ColumnResultImpossible (k (.Break (.Err e)))) :
    ColumnResultImpossible
      ((core.result.Result.Insts.CoreOpsTry.branch r) >>= k) := by
  cases r with
  | Ok v => exact hc v
  | Err e => exact hb e

theorem columnResultImpossible_fromResidual
    {res : core.result.Result Never descriptor.RegistrationError} :
    ColumnResultImpossible
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        descriptor.schema.Column
        (core.convert.FromSame descriptor.RegistrationError) res) := by
  cases res with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, Aeneas.Bounded.bind_ok]
    exact columnResultImpossible_ok_err

theorem columnResultImpossible_merged_fail
    {r : descriptor.record.Record} {e : Error}
    {k : core.result.Result descriptor.record.Record descriptor.RegistrationError →
      Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hmerged : descriptor.record.Record.merged r (⟨8, by decide⟩ : Std.U32) =
      .fail e) :
    ColumnResultImpossible
      (descriptor.record.Record.merged r (⟨8, by decide⟩ : Std.U32) >>= k) := by
  simp only [hmerged, Aeneas.Bounded.bind_fail]
  exact columnResultImpossible_fail

theorem columnResultImpossible_merged_exhausted
    {r : descriptor.record.Record}
    {k : core.result.Result descriptor.record.Record descriptor.RegistrationError →
      Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hmerged : descriptor.record.Record.merged r (⟨8, by decide⟩ : Std.U32) =
      .exhausted) :
    ColumnResultImpossible
      (descriptor.record.Record.merged r (⟨8, by decide⟩ : Std.U32) >>= k) := by
  simp only [hmerged, Aeneas.Bounded.bind_exhausted]
  exact columnResultImpossible_exhausted

theorem columnResultImpossible_merged_err
    {r : descriptor.record.Record} {e : descriptor.RegistrationError}
    {k : core.result.Result descriptor.record.Record descriptor.RegistrationError →
      Result (core.result.Result descriptor.schema.Column descriptor.RegistrationError)}
    (hmerged : descriptor.record.Record.merged r (⟨8, by decide⟩ : Std.U32) =
      .ok (.Err e))
    (hk : ColumnResultImpossible (k (.Err e))) :
    ColumnResultImpossible
      (descriptor.record.Record.merged r (⟨8, by decide⟩ : Std.U32) >>= k) := by
  simp only [hmerged, Aeneas.Bounded.bind_ok]
  exact hk

end AuthzProof.CatalogSizeColumn
