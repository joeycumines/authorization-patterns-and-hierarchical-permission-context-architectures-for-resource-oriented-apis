module
public import AuthzProof.CatalogSizeSchemaFiles
public import AuthzProof.CatalogInterpret
public import AuthzProof.CatalogRegisterMethods
public import AuthzProof.Service

/-! Structural bounds for generated descriptor registration.

    This module proves direct resource-name facts and permission-key length
    bounds from the unedited generated registration definitions.  The
    top-level `catalog_interpret_structural_bound` keeps the remaining schema
    and method-phase obligations as explicit hypotheses. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogSizeRegistration
open AuthzProof
open AuthzProof.CatalogSize
open AuthzProof.CatalogSizePipeline
open AuthzProof.CatalogSizeSchema
open AuthzProof.CatalogSizeSchemaBuild
open AuthzProof.CatalogSizeSchemaFiles
open AuthzProof.CatalogInterpret

/-- Resource names relevant to permission-key construction: service names
    satisfy the DNS byte bound and plurals fit the schema record budget. -/
def ResourceShapeBound (L : Nat) (resource : descriptor.Resource) : Prop :=
  resource.service.val.length ≤ 253 ∧ resource.plural.val.length ≤ L

def ResourcesShapeBound (L : Nat) (resources : Slice descriptor.Resource) : Prop :=
  ∀ r ∈ resources.val, ResourceShapeBound L r

theorem resourceShapeBound_of_read {L : Nat} {message : name.Text}
    {option : descriptor.record.Record} {resource : descriptor.Resource}
    (hb : RecordBounded L option)
    (h : descriptor.geometry.Resource.read message option = .ok (.Ok resource)) :
    ResourceShapeBound L resource :=
  resource_read_key_inputs_bound hb h

theorem resourceShapeBound_of_read_optional {L : Nat} {message : name.Text}
    {option : descriptor.record.Record} {require_plural : Bool}
    {resource : descriptor.Resource}
    (hb : RecordBounded L option)
    (h : descriptor.geometry.Resource.read_optional message option require_plural =
      .ok (.Ok resource)) :
    ResourceShapeBound L resource :=
  ⟨resource_service_bound h, resource_plural_bound hb h⟩

-- ---------------------------------------------------------------------------
-- Local resources.

private def LocalResourcesStateBound (L : Nat) (schema : descriptor.schema.Schema)
    (s : core.slice.iter.Iter descriptor.schema.Message ×
      alloc.vec.Vec descriptor.Resource) : Prop :=
  (∀ m ∈ s.1.remaining, m ∈ schema.messages.val) ∧
  (∀ r ∈ s.2.val, ResourceShapeBound L r)

private theorem local_resources_loop_step {L : Nat}
    {schema : descriptor.schema.Schema} (hopt : SchemaOptionsBounded L schema)
    (package : name.Text)
    (s s' : core.slice.iter.Iter descriptor.schema.Message ×
      alloc.vec.Vec descriptor.Resource)
    (hs : LocalResourcesStateBound L schema s)
    (h : descriptor.register.Schema.local_resources_loop.body schema.files
      schema.messages schema.enums schema.services schema.extensions package
      s.1 s.2 = .ok (.cont s')) :
    LocalResourcesStateBound L schema s' := by
  rcases s with ⟨iter, resources⟩
  rcases s' with ⟨iter', resources'⟩
  rcases iter with ⟨remaining⟩
  cases remaining with
  | nil =>
    simp [descriptor.register.Schema.local_resources_loop.body,
      core.slice.iter.IteratorSliceIter.next] at h
  | cons message rest =>
    simp only [descriptor.register.Schema.local_resources_loop.body,
      core.slice.iter.IteratorSliceIter.next, bind_ok, Aeneas.Bounded.lift] at h
    have hmsgmem : message ∈ schema.messages.val :=
      hs.1 message List.mem_cons_self
    have hrest : ∀ m ∈ rest, m ∈ schema.messages.val :=
      fun m hm => hs.1 m (List.mem_cons_of_mem message hm)
    cases hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice descriptor.schema.File)
        schema.files message.file with
    | fail e => simp [hidx] at h
    | exhausted => simp [hidx] at h
    | ok f =>
      simp only [hidx, bind_ok] at h
      cases hne : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
          f.package package with
      | fail e => simp [hne] at h
      | exhausted => simp [hne] at h
      | ok b =>
        cases b with
        | true =>
          simp only [hne] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨hrest, hs.2⟩
        | false =>
          simp only [hne, Bool.false_eq_true, ite_false, bind_ok] at h
          cases hann : descriptor.schema.imports.Schema.annotation
              { files := schema.files, messages := schema.messages,
                enums := schema.enums, services := schema.services,
                extensions := schema.extensions } message.file message.options
              (Array.to_slice (Array.make (⟨30, by decide⟩ : Std.Usize) [
                (⟨103, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨103, by decide⟩ : Std.U8),
                (⟨108, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8),
                (⟨114, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
                (⟨98, by decide⟩ : Std.U8), (⟨117, by decide⟩ : Std.U8), (⟨102, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8),
                (⟨77, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8),
                (⟨97, by decide⟩ : Std.U8), (⟨103, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨79, by decide⟩ : Std.U8),
                (⟨112, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
                (⟨110, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8)]))
              (⟨1053, by decide⟩ : Std.U32)
              (Array.to_slice (Array.make (⟨29, by decide⟩ : Std.Usize) [
                (⟨103, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨103, by decide⟩ : Std.U8),
                (⟨108, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8),
                (⟨112, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8), (⟨82, by decide⟩ : Std.U8),
                (⟨101, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨117, by decide⟩ : Std.U8),
                (⟨114, by decide⟩ : Std.U8), (⟨99, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨68, by decide⟩ : Std.U8),
                (⟨101, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8), (⟨99, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8),
                (⟨105, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
                (⟨114, by decide⟩ : Std.U8)])) with
          | fail e => simp [hann] at h
          | exhausted => simp [hann] at h
          | ok ans =>
            cases ans with
            | Err e =>
              simp [hann, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
            | Ok opt =>
              cases opt with
              | none =>
                simp only [hann, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                  Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact ⟨hrest, hs.2⟩
              | some option =>
                simp only [hann, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
                by_cases full : alloc.vec.Vec.len resources = (⟨2048, by decide⟩ : Std.Usize)
                · simp [full] at h
                · simp only [full, ite_false] at h
                  have hmsgOpt : RecordBounded L message.options :=
                    schemaOptionsBounded_messages hopt hmsgmem
                  have hoptRec : RecordBounded L option :=
                    annotation_some_bound hmsgOpt hann
                  cases hread : descriptor.geometry.Resource.read message.name option with
                  | fail e => simp [hread] at h
                  | exhausted => simp [hread] at h
                  | ok ans1 =>
                    cases ans1 with
                    | Err e =>
                      simp [hread,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at h
                    | Ok resource =>
                      simp only [hread, bind_ok, alloc.vec.Vec.deref] at h
                      have hshape : ResourceShapeBound L resource :=
                        resourceShapeBound_of_read hoptRec hread
                      cases hstr : descriptor.register.Message.string_field message resource.name_field with
                      | fail e => simp [hstr] at h
                      | exhausted => simp [hstr] at h
                      | ok ans2 =>
                        cases ans2 with
                        | Err e =>
                          simp [hstr,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at h
                        | Ok _unit =>
                          simp only [hstr, bind_ok] at h
                          cases hcheck : descriptor.geometry.Resource.check_distinct resource resources with
                          | fail e => simp [hcheck] at h
                          | exhausted => simp [hcheck] at h
                          | ok ans3 =>
                            cases ans3 with
                            | Err e =>
                              simp [hcheck,
                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                core.convert.FromSame] at h
                            | Ok _unit =>
                              simp only [hcheck, bind_ok] at h
                              cases hpush : alloc.vec.Vec.push resources resource with
                              | fail e => simp [hpush] at h
                              | exhausted => simp [hpush] at h
                              | ok resources1 =>
                                simp only [hpush, bind_ok, Result.ok.injEq,
                                  ControlFlow.cont.injEq, Prod.mk.injEq] at h
                                rcases h with ⟨rfl, rfl⟩
                                refine ⟨hrest, ?_⟩
                                intro r hr
                                rw [vec_push_val hpush] at hr
                                rcases List.mem_append.mp hr with old | fresh
                                · exact hs.2 r old
                                · have same : r = resource := by simpa using fresh
                                  subst same
                                  exact hshape

private theorem local_resources_loop_done {L : Nat}
    (schema : descriptor.schema.Schema) (package : name.Text)
    (s : core.slice.iter.Iter descriptor.schema.Message ×
      alloc.vec.Vec descriptor.Resource)
    (resources : alloc.vec.Vec descriptor.Resource)
    (hs : LocalResourcesStateBound L schema s)
    (h : descriptor.register.Schema.local_resources_loop.body schema.files
      schema.messages schema.enums schema.services schema.extensions package
      s.1 s.2 = .ok (.done (.Ok resources))) :
    ∀ r ∈ resources.val, ResourceShapeBound L r := by
  rcases s with ⟨iter, resources0⟩
  rcases iter with ⟨remaining⟩
  cases remaining with
  | nil =>
    simp only [descriptor.register.Schema.local_resources_loop.body,
      core.slice.iter.IteratorSliceIter.next, bind_ok, Result.ok.injEq,
      ControlFlow.done.injEq] at h
    injection h with same
    subst same
    exact hs.2
  | cons message rest =>
    simp only [descriptor.register.Schema.local_resources_loop.body,
      core.slice.iter.IteratorSliceIter.next, bind_ok, Aeneas.Bounded.lift] at h
    cases hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice descriptor.schema.File)
        schema.files message.file with
    | fail e => simp [hidx] at h
    | exhausted => simp [hidx] at h
    | ok f =>
      simp only [hidx, bind_ok] at h
      cases hne : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
          f.package package with
      | fail e => simp [hne] at h
      | exhausted => simp [hne] at h
      | ok b =>
        cases b with
        | true => simp [hne] at h
        | false =>
          simp only [hne, Bool.false_eq_true, ite_false, bind_ok] at h
          cases hann : descriptor.schema.imports.Schema.annotation
              { files := schema.files, messages := schema.messages,
                enums := schema.enums, services := schema.services,
                extensions := schema.extensions } message.file message.options
              (Array.to_slice (Array.make (⟨30, by decide⟩ : Std.Usize) [
                (⟨103, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨103, by decide⟩ : Std.U8),
                (⟨108, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8),
                (⟨114, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
                (⟨98, by decide⟩ : Std.U8), (⟨117, by decide⟩ : Std.U8), (⟨102, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8),
                (⟨77, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8),
                (⟨97, by decide⟩ : Std.U8), (⟨103, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨79, by decide⟩ : Std.U8),
                (⟨112, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
                (⟨110, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8)]))
              (⟨1053, by decide⟩ : Std.U32)
              (Array.to_slice (Array.make (⟨29, by decide⟩ : Std.Usize) [
                (⟨103, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨103, by decide⟩ : Std.U8),
                (⟨108, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8), (⟨97, by decide⟩ : Std.U8),
                (⟨112, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8), (⟨82, by decide⟩ : Std.U8),
                (⟨101, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨117, by decide⟩ : Std.U8),
                (⟨114, by decide⟩ : Std.U8), (⟨99, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨68, by decide⟩ : Std.U8),
                (⟨101, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8), (⟨99, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8),
                (⟨105, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
                (⟨114, by decide⟩ : Std.U8)])) with
          | fail e => simp [hann] at h
          | exhausted => simp [hann] at h
          | ok ans =>
            cases ans with
            | Err e =>
              simp [hann, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
            | Ok opt =>
              cases opt with
              | none =>
                simp only [hann, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                  Result.ok.injEq] at h
                cases h
              | some option =>
                simp only [hann, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
                by_cases full : alloc.vec.Vec.len resources0 = (⟨2048, by decide⟩ : Std.Usize)
                · simp [full] at h
                · simp only [full, ite_false] at h
                  cases hread : descriptor.geometry.Resource.read message.name option with
                  | fail e => simp [hread] at h
                  | exhausted => simp [hread] at h
                  | ok ans1 =>
                    cases ans1 with
                    | Err e =>
                      simp [hread,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at h
                    | Ok resource =>
                      simp only [hread, bind_ok, alloc.vec.Vec.deref] at h
                      cases hstr : descriptor.register.Message.string_field message resource.name_field with
                      | fail e => simp [hstr] at h
                      | exhausted => simp [hstr] at h
                      | ok ans2 =>
                        cases ans2 with
                        | Err e =>
                          simp [hstr,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at h
                        | Ok _unit =>
                          simp only [hstr, bind_ok] at h
                          cases hcheck : descriptor.geometry.Resource.check_distinct resource resources0 with
                          | fail e => simp [hcheck] at h
                          | exhausted => simp [hcheck] at h
                          | ok ans3 =>
                            cases ans3 with
                            | Err e =>
                              simp [hcheck,
                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                core.convert.FromSame] at h
                            | Ok _unit =>
                              simp only [hcheck, bind_ok] at h
                              cases hpush : alloc.vec.Vec.push resources0 resource with
                              | fail e => simp [hpush] at h
                              | exhausted => simp [hpush] at h
                              | ok resources1 => simp [hpush] at h

theorem local_resources_shape_bound {L : Nat}
    {schema : descriptor.schema.Schema} (hopt : SchemaOptionsBounded L schema)
    (package : name.Text) {resources : alloc.vec.Vec descriptor.Resource}
    (h : descriptor.register.Schema.local_resources schema package =
      .ok (.Ok resources)) :
    ∀ r ∈ resources.val, ResourceShapeBound L r := by
  unfold descriptor.register.Schema.local_resources at h
  simp only [alloc.vec.Vec.deref, core.slice.Slice.iter, bind_ok] at h
  unfold descriptor.register.Schema.local_resources_loop at h
  unfold Aeneas.Bounded.loop at h
  let start : core.slice.iter.Iter descriptor.schema.Message ×
      alloc.vec.Vec descriptor.Resource :=
    (⟨schema.messages.val⟩, alloc.vec.Vec.new descriptor.Resource)
  change iterate
    (fun x : core.slice.iter.Iter descriptor.schema.Message ×
        alloc.vec.Vec descriptor.Resource =>
      descriptor.register.Schema.local_resources_loop.body schema.files
        schema.messages schema.enums schema.services schema.extensions package
        x.1 x.2)
    (LoopBound.steps start) start = .ok (.Ok resources) at h
  have hinit : LocalResourcesStateBound L schema start := by
    refine ⟨?_, ?_⟩
    · intro m hm
      simpa [start] using hm
    · intro r hr
      cases hr
  refine iterate_preserves
    (body := fun x : core.slice.iter.Iter descriptor.schema.Message ×
        alloc.vec.Vec descriptor.Resource =>
      descriptor.register.Schema.local_resources_loop.body schema.files
        schema.messages schema.enums schema.services schema.extensions package
        x.1 x.2)
    (Inv := LocalResourcesStateBound L schema)
    (P := fun ans : core.result.Result (alloc.vec.Vec descriptor.Resource)
        descriptor.RegistrationError =>
      ∀ resources0, ans = .Ok resources0 →
        ∀ r ∈ resources0.val, ResourceShapeBound L r)
    (by
      intro s hs s' hbody
      exact local_resources_loop_step hopt package s s' hs hbody)
    (by
      intro s ans hs hbody resources0 hEq
      rw [hEq] at hbody
      exact local_resources_loop_done schema package s resources0 hs hbody)
    (LoopBound.steps start) start hinit (.Ok resources) h resources rfl

-- ---------------------------------------------------------------------------
-- Field-authz operation text bounds.

private theorem annotation_record_bound {L : Nat}
    {schema : descriptor.schema.Schema} {file : Std.Usize}
    {options : descriptor.record.Record}
    {target : Slice Std.U8} {number : Std.U32} {message : Slice Std.U8}
    {record : descriptor.record.Record}
    (hb : RecordBounded L options)
    (h : descriptor.schema.imports.Schema.annotation schema file options target
      number message = .ok (.Ok (some record))) :
    RecordBounded L record :=
  annotation_some_bound hb h

theorem field_authz_operation_bound {L : Nat}
    {schema : descriptor.schema.Schema} {file : Std.Usize}
    {column : descriptor.schema.Column}
    {authz : descriptor.field_guards.FieldAuthz}
    (hb : RecordBounded L column.options)
    (h : descriptor.field_guards.field_authz schema file column =
      .ok (.Ok (some authz))) :
    authz.operation.val.length ≤ L := by
  unfold descriptor.field_guards.field_authz at h
  simp only [Aeneas.Bounded.lift, bind_ok] at h
  cases hann : descriptor.schema.imports.Schema.annotation schema file column.options
      (Array.to_slice (Array.make (⟨28, by decide⟩ : Std.Usize) [
        (⟨103, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨103, by decide⟩ : Std.U8),
        (⟨108, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8),
        (⟨114, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
        (⟨98, by decide⟩ : Std.U8), (⟨117, by decide⟩ : Std.U8), (⟨102, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8),
        (⟨70, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8),
        (⟨100, by decide⟩ : Std.U8), (⟨79, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8),
        (⟨105, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8)]))
      (⟨51003, by decide⟩ : Std.U32)
      (Array.to_slice (Array.make (⟨19, by decide⟩ : Std.Usize) [
        (⟨97, by decide⟩ : Std.U8), (⟨117, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨104, by decide⟩ : Std.U8),
        (⟨122, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8), (⟨118, by decide⟩ : Std.U8), (⟨49, by decide⟩ : Std.U8),
        (⟨46, by decide⟩ : Std.U8), (⟨70, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8),
        (⟨108, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8), (⟨65, by decide⟩ : Std.U8), (⟨117, by decide⟩ : Std.U8),
        (⟨116, by decide⟩ : Std.U8), (⟨104, by decide⟩ : Std.U8), (⟨122, by decide⟩ : Std.U8)])) with
  | fail e => simp [hann] at h
  | exhausted => simp [hann] at h
  | ok ans =>
    cases ans with
    | Err e =>
      simp [hann, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok opt =>
      cases opt with
      | none => simp [hann, core.result.Result.Insts.CoreOpsTry.branch] at h
      | some record =>
        simp only [hann, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        have hrec : RecordBounded L record := annotation_record_bound hb hann
        cases hnum : descriptor.record.Record.number record (⟨1, by decide⟩ : Std.U32) with
        | fail e => simp [hnum] at h
        | exhausted => simp [hnum] at h
        | ok i =>
          simp only [hnum, bind_ok] at h
          split at h
          all_goals
            try (simp at h)
          all_goals
            cases hstr : descriptor.record.Record.string record (⟨2, by decide⟩ : Std.U32) with
            | fail e => simp [hstr] at h
            | exhausted => simp [hstr] at h
            | ok ans1 =>
              cases ans1 with
              | Err e =>
                simp [hstr,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok val1 =>
                simp only [hstr, bind_ok] at h
                have hval1 : val1.val.length ≤ L := record_string_bound hstr hrec
                cases hlc : descriptor.geometry.lower_camel val1 with
                | fail e => simp [hlc] at h
                | exhausted => simp [hlc] at h
                | ok b =>
                  cases b with
                  | false => simp [hlc] at h
                  | true =>
                    simp only [hlc, ite_true, bind_ok] at h
                    cases hnum3 : descriptor.record.Record.number record (⟨3, by decide⟩ : Std.U32) with
                    | fail e => simp [hnum3] at h
                    | exhausted => simp [hnum3] at h
                    | ok i3 =>
                      simp only [hnum3, bind_ok] at h
                      injection h with hs1
                      injection hs1 with hs2
                      have hsame : authz = _ := (Option.some.inj hs2).symm
                      have hop := congrArg descriptor.field_guards.FieldAuthz.operation hsame
                      rw [hop]
                      exact hval1


-- ---------------------------------------------------------------------------
-- Field-guard construction bounds (`fields_for`).

private theorem option_text_clone (value : Option name.Text) :
    core.option.Option.clone name.Text.Insts.CoreCloneClone value = .ok value :=
  core.option.Option.clone_eq_self_iff.mpr (fun _ _ => AuthzProof.textClone _)

/-- Every writer-field guard produced so far fits the flow budget. -/
def FieldsGuardBound (fields : alloc.vec.Vec guards.Field) : Prop :=
  ∀ f ∈ fields.val, ∀ p : descriptor.Permission,
    f.guard = some p → p.key.val.length ≤ flowBound

private theorem field_authz_permission_bound {L : Nat}
    {schema : descriptor.schema.Schema} {file : Std.Usize}
    {column : descriptor.schema.Column}
    {authz : descriptor.field_guards.FieldAuthz}
    {resource : descriptor.Resource} {permission : descriptor.Permission}
    (hb : RecordBounded L column.options)
    (hplural : resource.plural.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (hauthz : descriptor.field_guards.field_authz schema file column =
      .ok (.Ok (some authz)))
    (hperm : descriptor.field_guards.permission_for authz resource =
      .ok (.Ok permission)) :
    permission.key.val.length ≤ flowBound :=
  permission_for_key_bound_flowBound hplural
    (field_authz_operation_bound hb hauthz) hL hperm

private theorem pushed_field_guard_bound
    {fields fields1 : alloc.vec.Vec guards.Field}
    {field : guards.Field}
    (hfields : FieldsGuardBound fields)
    (hpush : alloc.vec.Vec.push fields field = .ok fields1)
    (hnew : ∀ p : descriptor.Permission, field.guard = some p →
      p.key.val.length ≤ flowBound) :
    FieldsGuardBound fields1 := by
  intro f hf p hp
  rw [vec_push_val hpush] at hf
  rcases List.mem_append.mp hf with old | fresh
  · exact hfields f old p hp
  · have same : f = field := by simpa using fresh
    subst same
    exact hnew p hp

private theorem process_writer_field_guard_bound {L : Nat}
    {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    {message : descriptor.schema.Message} {column : descriptor.schema.Column}
    {pre : name.Text} {fields fields' : alloc.vec.Vec guards.Field}
    {work work' : alloc.vec.Vec (name.Text × name.Text)}
    (hcol : RecordBounded L column.options)
    (hres : resource.plural.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (hfields : FieldsGuardBound fields)
    (h : descriptor.field_guards.process_writer_field schema resource message
      column pre fields work = .ok (.Ok (), fields', work')) :
    FieldsGuardBound fields' := by
  unfold descriptor.field_guards.process_writer_field at h
  simp only [] at h
  cases hoo : descriptor.field_guards.output_only column with
  | fail e => simp [hoo] at h
  | exhausted => simp [hoo] at h
  | ok ans =>
    cases ans with
    | Err e =>
      simp [hoo, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [hoo, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      cases hid : descriptor.field_guards.identifier column with
      | fail e => simp [hid] at h
      | exhausted => simp [hid] at h
      | ok ans1 =>
        cases ans1 with
        | Err e =>
          simp [hid,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok val1 =>
          simp only [hid, bind_ok] at h
          cases hpath : descriptor.field_guards.push_path pre column.name with
          | fail e => simp [hpath] at h
          | exhausted => simp [hpath] at h
          | ok path =>
            simp only [hpath, bind_ok] at h
            cases hfa : descriptor.field_guards.field_authz schema message.file column with
            | fail e => simp [hfa] at h
            | exhausted => simp [hfa] at h
            | ok ans2 =>
              cases ans2 with
              | Err e =>
                simp [hfa,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok val2 =>
                cases val2 with
                | none =>
                  simp only [hfa,
                    bind_ok] at h
                  cases hmt : descriptor.field_guards.message_target_info schema column with
                  | fail e => simp [hmt] at h
                  | exhausted => simp [hmt] at h
                  | ok ans3 =>
                    cases ans3 with
                    | Err e =>
                      simp [hmt,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at h
                    | Ok info =>
                      rcases info with ⟨target_name_text, is_map⟩
                      simp only [hmt,
                        bind_ok, AuthzProof.textClone, option_text_clone] at h
                      cases hpush : alloc.vec.Vec.push fields
                          ({ path := path, message := (column.kind = (⟨11, by decide⟩ : Std.U8)),
                             collection := column.repeated, map := is_map,
                             output_only := val, oneof := column.real_oneof,
                             guard := (none : Option descriptor.Permission) } : guards.Field) with
                      | fail e => simp [hpush] at h
                      | exhausted => simp [hpush] at h
                      | ok fields1 =>
                        simp only [hpush, bind_ok] at h
                        have hfields1 : FieldsGuardBound fields1 :=
                          pushed_field_guard_bound hfields hpush (by simp)
                        by_cases hkind : column.kind = (⟨11, by decide⟩ : Std.U8)
                        · simp only [hkind, ite_true] at h
                          cases val with
                          | true =>
                            simp only [ite_true] at h
                            simp only [Result.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨_, rfl, rfl⟩
                            exact hfields1
                          | false =>
                            simp only [Bool.false_eq_true, ite_false] at h
                            cases hmsg : descriptor.schema.Schema.message schema
                                target_name_text with
                            | fail e => simp [hmsg] at h
                            | exhausted => simp [hmsg] at h
                            | ok o1 =>
                              cases o1 with
                              | none => simp [hmsg] at h
                              | some target =>
                                simp only [hmsg, bind_ok] at h
                                cases hchild : descriptor.field_guards.push_writer_child
                                    schema column target target_name_text path work with
                                | fail e => simp [hchild] at h
                                | exhausted => simp [hchild] at h
                                | ok pair =>
                                  rcases pair with ⟨r4, work1⟩
                                  simp only [hchild, bind_ok] at h
                                  cases r4 with
                                  | Err e =>
                                    simp [
                                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                      core.convert.FromSame] at h
                                  | Ok _unit =>
                                    simp only [
                                      bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
                                    rcases h with ⟨_, rfl, rfl⟩
                                    exact hfields1
                        · simp only [hkind, ite_false] at h
                          simp only [Result.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨_, rfl, rfl⟩
                          exact hfields1
                | some authz =>
                  simp only [hfa,
                    bind_ok] at h
                  cases val with
                  | true => simp at h
                  | false =>
                    simp only [Bool.false_eq_true, ite_false] at h
                    cases val1 with
                    | true => simp at h
                    | false =>
                      simp only [Bool.false_eq_true, ite_false] at h
                      cases hperm : descriptor.field_guards.permission_for authz resource with
                      | fail e => simp [hperm] at h
                      | exhausted => simp [hperm] at h
                      | ok ans3 =>
                        cases ans3 with
                        | Err e =>
                          simp [hperm,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at h
                        | Ok permission =>
                          simp only [hperm,
                            bind_ok] at h
                          have hkey : permission.key.val.length ≤ flowBound :=
                            field_authz_permission_bound hcol hres hL hfa hperm
                          cases hmt : descriptor.field_guards.message_target_info schema column with
                          | fail e => simp [hmt] at h
                          | exhausted => simp [hmt] at h
                          | ok ans4 =>
                            cases ans4 with
                            | Err e =>
                              simp [hmt,
                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                core.convert.FromSame] at h
                            | Ok info =>
                              rcases info with ⟨target_name_text, is_map⟩
                              simp only [hmt,
                                bind_ok, AuthzProof.textClone, option_text_clone] at h
                              cases hpush : alloc.vec.Vec.push fields
                                  ({ path := path,
                                     message := (column.kind = (⟨11, by decide⟩ : Std.U8)),
                                     collection := column.repeated, map := is_map,
                                     output_only := false, oneof := column.real_oneof,
                                     guard := (some permission) } : guards.Field) with
                              | fail e => simp [hpush] at h
                              | exhausted => simp [hpush] at h
                              | ok fields1 =>
                                simp only [hpush, bind_ok] at h
                                have hfields1 : FieldsGuardBound fields1 :=
                                  pushed_field_guard_bound hfields hpush (by
                                    intro p hp
                                    have : p = permission := by
                                      simp only [Option.some.injEq] at hp
                                      exact hp.symm
                                    subst this
                                    exact hkey)
                                by_cases hkind : column.kind = (⟨11, by decide⟩ : Std.U8)
                                · simp only [hkind, ite_true] at h
                                  cases hmsg : descriptor.schema.Schema.message schema
                                      target_name_text with
                                    | fail e => simp [hmsg] at h
                                    | exhausted => simp [hmsg] at h
                                    | ok o1 =>
                                      cases o1 with
                                      | none => simp [hmsg] at h
                                      | some target =>
                                        simp only [hmsg, bind_ok] at h
                                        cases hchild : descriptor.field_guards.push_writer_child
                                            schema column target target_name_text path work with
                                        | fail e => simp [hchild] at h
                                        | exhausted => simp [hchild] at h
                                        | ok pair =>
                                          rcases pair with ⟨r5, work1⟩
                                          simp only [hchild, bind_ok] at h
                                          cases r5 with
                                          | Err e =>
                                            simp [
                                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                              core.convert.FromSame] at h
                                          | Ok _unit =>
                                            simp only [
                                              bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
                                            rcases h with ⟨_, rfl, rfl⟩
                                            exact hfields1
                                · simp only [hkind, ite_false] at h
                                  simp only [Result.ok.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨_, rfl, rfl⟩
                                  exact hfields1

private theorem firstMatch_some_mem {α : Type} {p : α → Prop} {xs : List α} {x : α}
    (h : FirstMatch p xs (some x)) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    unfold FirstMatch at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rest⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih rest)

private theorem schema_message_mem {schema : descriptor.schema.Schema}
    {target : name.Text} {result : descriptor.schema.Message}
    (h : descriptor.schema.Schema.message schema target = .ok (some result)) :
    result ∈ schema.messages.val := by
  obtain ⟨out, hout, spec⟩ := schema_message_exact schema target
  have same : out = some result := Result.ok.inj (hout.symm.trans h)
  subst same
  exact firstMatch_some_mem spec

private theorem vec_index_mem {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    x ∈ v.val := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice Slice.index_usize at h
  by_cases hi : i.val < v.val.length
  · simp only [hi] at h
    have hmem : v.val[i.val] ∈ v.val := List.getElem_mem hi
    injection h with same
    rw [← same]
    exact hmem
  · simp [hi] at h

private theorem process_writer_message_loop_step {L : Nat}
    {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    {message : descriptor.schema.Message} {pre : name.Text}
    (hopt : SchemaOptionsBounded L schema)
    (hres : resource.plural.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (hmem : message ∈ schema.messages.val)
    (s s' : alloc.vec.Vec guards.Field ×
      alloc.vec.Vec (name.Text × name.Text) × Std.Usize)
    (hs : FieldsGuardBound s.1)
    (h : descriptor.field_guards.process_writer_message_loop.body schema resource
      message pre s.1 s.2.1 s.2.2 = .ok (.cont s')) :
    FieldsGuardBound s'.1 := by
  rcases s with ⟨fields, work, j⟩
  rcases s' with ⟨fields', work', j'⟩
  unfold descriptor.field_guards.process_writer_message_loop.body at h
  by_cases hlt : j.val < message.fields.val.length
  · have hjlt : j < alloc.vec.Vec.len message.fields := by
      change j.val < message.fields.val.length
      exact hlt
    simp only [hjlt, ite_true] at h
    cases hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Column)
        message.fields j with
    | fail e => simp [hidx] at h
    | exhausted => simp [hidx] at h
    | ok c =>
      simp only [hidx, bind_ok] at h
      have hcmem : c ∈ message.fields.val := vec_index_mem hidx
      have hcol : RecordBounded L c.options :=
        schemaOptionsBounded_columns hopt hmem hcmem
      cases hbody : descriptor.field_guards.process_writer_field schema resource
          message c pre fields work with
      | fail e => simp [hbody] at h
      | exhausted => simp [hbody] at h
      | ok pair =>
        rcases pair with ⟨r, fields1, work1⟩
        simp only [hbody, bind_ok] at h
        cases r with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok _unit =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          cases hinc : j + (⟨1, by decide⟩ : Std.Usize) with
          | fail e => simp [hinc] at h
          | exhausted => simp [hinc] at h
          | ok j1 =>
            simp only [hinc, bind_ok, Result.ok.injEq, ControlFlow.cont.injEq,
              Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact process_writer_field_guard_bound hcol hres hL hs hbody
  · have hnot : ¬ j < alloc.vec.Vec.len message.fields := by
      change ¬ j.val < message.fields.val.length
      exact hlt
    simp [hnot] at h

private theorem process_writer_message_loop_done {L : Nat}
    {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    {message : descriptor.schema.Message} {pre : name.Text}
    (_hopt : SchemaOptionsBounded L schema)
    (_hres : resource.plural.val.length ≤ L)
    (_hL : 2 * L + 1 ≤ flowBound)
    (_hmem : message ∈ schema.messages.val)
    (s : alloc.vec.Vec guards.Field ×
      alloc.vec.Vec (name.Text × name.Text) × Std.Usize)
    (ans : core.result.Result Unit descriptor.RegistrationError ×
      alloc.vec.Vec guards.Field × alloc.vec.Vec (name.Text × name.Text))
    (hs : FieldsGuardBound s.1)
    (h : descriptor.field_guards.process_writer_message_loop.body schema resource
      message pre s.1 s.2.1 s.2.2 = .ok (.done ans))
    (hok : ans.1 = .Ok ()) :
    FieldsGuardBound ans.2.1 := by
  rcases s with ⟨fields, work, j⟩
  rcases ans with ⟨inner, fields', work'⟩
  unfold descriptor.field_guards.process_writer_message_loop.body at h
  by_cases hlt : j.val < message.fields.val.length
  · have hjlt : j < alloc.vec.Vec.len message.fields := by
      change j.val < message.fields.val.length
      exact hlt
    simp only [hjlt, ite_true] at h
    cases hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Column)
        message.fields j with
    | fail e => simp [hidx] at h
    | exhausted => simp [hidx] at h
    | ok c =>
      simp only [hidx, bind_ok] at h
      cases hbody : descriptor.field_guards.process_writer_field schema resource
          message c pre fields work with
      | fail e => simp [hbody] at h
      | exhausted => simp [hbody] at h
      | ok pair =>
        rcases pair with ⟨r, fields1, work1⟩
        simp only [hbody, bind_ok] at h
        cases r with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
          have hin : inner = .Ok () := hok
          subst inner
          simp at h
        | Ok unitVal =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          cases hinc : j + (⟨1, by decide⟩ : Std.Usize) with
          | fail e => simp [hinc] at h
          | exhausted => simp [hinc] at h
          | ok j1 =>
            simp only [hinc, bind_ok] at h
            cases h
  · have hnot : ¬ j < alloc.vec.Vec.len message.fields := by
      change ¬ j.val < message.fields.val.length
      exact hlt
    simp only [hnot, ite_false, Result.ok.injEq,
      ControlFlow.done.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact hs

private theorem process_writer_message_guard_bound {L : Nat}
    {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    {message : descriptor.schema.Message} {pre : name.Text}
    (hopt : SchemaOptionsBounded L schema)
    (hres : resource.plural.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (hmem : message ∈ schema.messages.val)
    {fields fields' : alloc.vec.Vec guards.Field}
    {work work' : alloc.vec.Vec (name.Text × name.Text)}
    (hfields : FieldsGuardBound fields)
    (h : descriptor.field_guards.process_writer_message schema resource message
      pre fields work = .ok (.Ok (), fields', work')) :
    FieldsGuardBound fields' := by
  unfold descriptor.field_guards.process_writer_message at h
  unfold descriptor.field_guards.process_writer_message_loop at h
  unfold Aeneas.Bounded.loop at h
  let start : alloc.vec.Vec guards.Field ×
      alloc.vec.Vec (name.Text × name.Text) × Std.Usize :=
    (fields, work, (⟨0, by decide⟩ : Std.Usize))
  change iterate
    (fun x : alloc.vec.Vec guards.Field ×
        alloc.vec.Vec (name.Text × name.Text) × Std.Usize =>
      descriptor.field_guards.process_writer_message_loop.body schema resource
        message pre x.1 x.2.1 x.2.2)
    (LoopBound.steps start) start = .ok ((.Ok () : core.result.Result Unit
      descriptor.RegistrationError), fields', work') at h
  refine iterate_preserves
    (body := fun x : alloc.vec.Vec guards.Field ×
        alloc.vec.Vec (name.Text × name.Text) × Std.Usize =>
      descriptor.field_guards.process_writer_message_loop.body schema resource
        message pre x.1 x.2.1 x.2.2)
    (Inv := fun s => FieldsGuardBound s.1)
    (P := fun ans : core.result.Result Unit descriptor.RegistrationError ×
        alloc.vec.Vec guards.Field × alloc.vec.Vec (name.Text × name.Text) =>
      ans.1 = .Ok () → FieldsGuardBound ans.2.1)
    (by
      intro s hs s' hbody
      exact process_writer_message_loop_step hopt hres hL hmem s s' hs hbody)
    (by
      intro s ans hs hbody hok
      exact process_writer_message_loop_done hopt hres hL hmem s ans hs hbody hok)
    (LoopBound.steps start) start hfields
    ((.Ok () : core.result.Result Unit descriptor.RegistrationError), fields', work')
    h rfl

private theorem fields_for_loop_step {L : Nat}
    {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    (hopt : SchemaOptionsBounded L schema)
    (hres : resource.plural.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (s s' : alloc.vec.Vec guards.Field ×
      alloc.vec.Vec (name.Text × name.Text) × Std.Usize)
    (hs : FieldsGuardBound s.1)
    (h : descriptor.field_guards.fields_for_loop.body schema resource.message
      resource.service resource.noun resource.name_field resource.resource_type
      resource.plural resource.patterns s.1 s.2.1 s.2.2 = .ok (.cont s')) :
    FieldsGuardBound s'.1 := by
  rcases s with ⟨fields, work, idx⟩
  rcases s' with ⟨fields', work', idx'⟩
  unfold descriptor.field_guards.fields_for_loop.body at h
  by_cases hlt : idx.val < work.val.length
  · have hat : idx < alloc.vec.Vec.len work := by
      change idx.val < work.val.length
      exact hlt
    simp only [hat, ite_true] at h
    cases hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice (name.Text × name.Text)) work idx with
    | fail e => simp [hidx] at h
    | exhausted => simp [hidx] at h
    | ok pair =>
      rcases pair with ⟨t6, t7⟩
      simp only [hidx, bind_ok, AuthzProof.textClone] at h
      cases hidx1 : idx + (⟨1, by decide⟩ : Std.Usize) with
      | fail e => simp [hidx1] at h
      | exhausted => simp [hidx1] at h
      | ok idx1 =>
        simp only [hidx1, bind_ok] at h
        cases hmsg : descriptor.schema.Schema.message schema t6 with
        | fail e => simp [hmsg] at h
        | exhausted => simp [hmsg] at h
        | ok o =>
          cases o with
          | none => simp [hmsg] at h
          | some message =>
            simp only [hmsg, bind_ok] at h
            have hmem : message ∈ schema.messages.val := schema_message_mem hmsg
            cases hpm : descriptor.field_guards.process_writer_message schema
                resource message t7 fields work with
            | fail e => simp [hpm] at h
            | exhausted => simp [hpm] at h
            | ok triple =>
              rcases triple with ⟨r, fields1, work1⟩
              simp only [hpm, bind_ok] at h
              cases r with
              | Err e =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok _unit =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                  Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                exact process_writer_message_guard_bound hopt hres hL hmem hs hpm
  · have hnot : ¬ idx < alloc.vec.Vec.len work := by
      change ¬ idx.val < work.val.length
      exact hlt
    simp [hnot] at h

private theorem fields_for_loop_done {L : Nat}
    {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    (_hopt : SchemaOptionsBounded L schema)
    (_hres : resource.plural.val.length ≤ L)
    (_hL : 2 * L + 1 ≤ flowBound)
    (s : alloc.vec.Vec guards.Field ×
      alloc.vec.Vec (name.Text × name.Text) × Std.Usize)
    (ans : core.result.Result (alloc.vec.Vec guards.Field) descriptor.RegistrationError)
    (hs : FieldsGuardBound s.1)
    (h : descriptor.field_guards.fields_for_loop.body schema resource.message
      resource.service resource.noun resource.name_field resource.resource_type
      resource.plural resource.patterns s.1 s.2.1 s.2.2 = .ok (.done ans)) :
    ∀ fields0, ans = .Ok fields0 → FieldsGuardBound fields0 := by
  intro fields0 hf0
  rw [hf0] at h
  rcases s with ⟨fields, work, idx⟩
  unfold descriptor.field_guards.fields_for_loop.body at h
  by_cases hlt : idx.val < work.val.length
  · have hat : idx < alloc.vec.Vec.len work := by
      change idx.val < work.val.length
      exact hlt
    simp only [hat, ite_true] at h
    cases hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice (name.Text × name.Text)) work idx with
    | fail e => simp [hidx] at h
    | exhausted => simp [hidx] at h
    | ok pair =>
      rcases pair with ⟨t6, t7⟩
      simp only [hidx, bind_ok, AuthzProof.textClone] at h
      cases hidx1 : idx + (⟨1, by decide⟩ : Std.Usize) with
      | fail e => simp [hidx1] at h
      | exhausted => simp [hidx1] at h
      | ok idx1 =>
        simp only [hidx1, bind_ok] at h
        cases hmsg : descriptor.schema.Schema.message schema t6 with
        | fail e => simp [hmsg] at h
        | exhausted => simp [hmsg] at h
        | ok o =>
          cases o with
          | none => simp [hmsg] at h
          | some message =>
            simp only [hmsg, bind_ok] at h
            cases hpm : descriptor.field_guards.process_writer_message schema
                resource message t7 fields work with
            | fail e => simp [hpm] at h
            | exhausted => simp [hpm] at h
            | ok triple =>
              rcases triple with ⟨r, fields1, work1⟩
              simp only [hpm, bind_ok] at h
              cases r with
              | Err e =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok _unit =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
                cases h
  · have hnot : ¬ idx < alloc.vec.Vec.len work := by
      change ¬ idx.val < work.val.length
      exact hlt
    simp only [hnot, ite_false, Result.ok.injEq,
      ControlFlow.done.injEq] at h
    injection h with same
    have heq : fields = fields0 := same
    subst heq
    exact hs

theorem fields_for_guard_bound {L : Nat}
    {schema : descriptor.schema.Schema} {resource : descriptor.Resource}
    (hopt : SchemaOptionsBounded L schema)
    (hres : resource.plural.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    {fields : alloc.vec.Vec guards.Field}
    (h : descriptor.field_guards.fields_for schema resource = .ok (.Ok fields)) :
    FieldsGuardBound fields := by
  unfold descriptor.field_guards.fields_for at h
  cases hempty : name.Text.is_empty resource.message with
  | fail e => simp [hempty] at h
  | exhausted => simp [hempty] at h
  | ok b =>
    cases b with
    | true =>
      simp only [hempty, ite_true, bind_ok, Result.ok.injEq] at h
      have hs : fields = alloc.vec.Vec.new guards.Field := by
        injection h with same
        exact same.symm
      subst hs
      intro f hf p hp
      cases hf
    | false =>
      simp only [hempty, Bool.false_eq_true, ite_false, bind_ok,
        AuthzProof.textClone] at h
      cases hfrom : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []) with
      | fail e => simp [hfrom] at h
      | exhausted => simp [hfrom] at h
      | ok emptyText =>
        simp only [hfrom, bind_ok] at h
        cases hpush : alloc.vec.Vec.push (alloc.vec.Vec.new (name.Text × name.Text))
            (resource.message, emptyText) with
        | fail e => simp [hpush] at h
        | exhausted => simp [hpush] at h
        | ok work =>
          simp only [hpush, bind_ok] at h
          unfold descriptor.field_guards.fields_for_loop at h
          unfold Aeneas.Bounded.loop at h
          let start : alloc.vec.Vec guards.Field ×
              alloc.vec.Vec (name.Text × name.Text) × Std.Usize :=
            (alloc.vec.Vec.new guards.Field, work, (⟨0, by decide⟩ : Std.Usize))
          change iterate
            (fun x : alloc.vec.Vec guards.Field ×
                alloc.vec.Vec (name.Text × name.Text) × Std.Usize =>
              descriptor.field_guards.fields_for_loop.body schema resource.message
                resource.service resource.noun resource.name_field
                resource.resource_type resource.plural resource.patterns
                x.1 x.2.1 x.2.2)
            (LoopBound.steps start) start = .ok (.Ok fields) at h
          have hinit : FieldsGuardBound start.1 := by
            intro f hf
            cases hf
          refine (iterate_preserves
            (body := fun x : alloc.vec.Vec guards.Field ×
                alloc.vec.Vec (name.Text × name.Text) × Std.Usize =>
              descriptor.field_guards.fields_for_loop.body schema resource.message
                resource.service resource.noun resource.name_field
                resource.resource_type resource.plural resource.patterns
                x.1 x.2.1 x.2.2)
            (Inv := fun s => FieldsGuardBound s.1)
            (P := fun ans : core.result.Result (alloc.vec.Vec guards.Field)
                descriptor.RegistrationError =>
              ∀ fields0, ans = .Ok fields0 → FieldsGuardBound fields0)
            (by
              intro s hs s' hbody
              exact fields_for_loop_step hopt hres hL s s' hs hbody)
            (by
              intro s ans hs hbody
              exact fields_for_loop_done hopt hres hL s ans hs hbody)
            (LoopBound.steps start) start hinit (.Ok fields) h) fields rfl

-- ---------------------------------------------------------------------------
-- Method/requirement key construction helpers.

private theorem requirement_key_bound_of_qualified {L : Nat}
    {pre verb key : name.Text}
    (hp : pre.val.length ≤ L) (hv : verb.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (hq : name.Text.qualified pre verb = .ok key) :
    key.val.length ≤ flowBound :=
  qualified_length_le_flowBound hp hv hL hq

theorem standard_method_preserves {method method' : descriptor.Method}
    {resource : descriptor.Resource} {operation : descriptor.Standard}
    {verb : name.Text} {cls : descriptor.AccessClass}
    {target : descriptor.Target} {patterns : alloc.vec.Vec domain.Pattern}
    {per_item : Bool} {wildcards : alloc.vec.Vec name.Text}
    {condition : Option name.Text} {L : Nat}
    (hm : MethodStructuralBound method)
    (hplural : resource.plural.val.length ≤ L)
    (hverb : verb.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (h : descriptor.register.standard_method method resource operation verb cls
      target patterns per_item wildcards condition = .ok method') :
    MethodStructuralBound method' := by
  unfold descriptor.register.standard_method at h
  cases hkey : name.Text.qualified resource.plural verb with
  | fail e => simp [hkey] at h
  | exhausted => simp [hkey] at h
  | ok key =>
    simp only [hkey, bind_ok, AuthzProof.textClone] at h
    cases hbind : descriptor.Binding.Insts.CoreCloneClone.clone
        { target := target, patterns := patterns, per_item := per_item,
          wildcard_variables := wildcards } with
    | fail e => simp [hbind] at h
    | exhausted => simp [hbind] at h
    | ok binding =>
      simp only [hbind, bind_ok] at h
      cases hpush : alloc.vec.Vec.push method.requirements
          (descriptor.Requirement.mk
            (descriptor.Permission.mk key resource.resource_type verb cls false)
            binding condition) with
      | fail e => simp [hpush] at h
      | exhausted => simp [hpush] at h
      | ok requirements1 =>
        simp only [hpush, bind_ok, Result.ok.injEq] at h
        cases h
        constructor
        · intro r hr
          rw [vec_push_val hpush] at hr
          rcases List.mem_append.mp hr with old | fresh
          · exact hm.1 r old
          · have same : r = descriptor.Requirement.mk
                (descriptor.Permission.mk key resource.resource_type verb cls false)
                binding condition := by
              simpa using fresh
            subst same
            exact requirement_key_bound_of_qualified hplural hverb hL hkey
        · simpa using hm.2

theorem attach_writer_preserves {L : Nat}
    {schema : descriptor.schema.Schema} {method method' : descriptor.Method}
    {resource : descriptor.Resource} {operation : guards.Write}
    {body : name.Text} {upsert : Bool}
    (hm : MethodStructuralBound method)
    (hopt : SchemaOptionsBounded L schema)
    (hres : resource.plural.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (h : descriptor.register.Schema.attach_writer schema method resource
      operation body upsert = .ok (.Ok (), method')) :
    MethodStructuralBound method' := by
  unfold descriptor.register.Schema.attach_writer at h
  cases hempty : alloc.vec.Vec.is_empty method.requirements with
  | fail e => simp [hempty] at h
  | exhausted => simp [hempty] at h
  | ok b =>
    cases b with
    | true => simp [hempty] at h
    | false =>
      simp only [hempty, Bool.false_eq_true, ite_false, bind_ok] at h
      cases hfields : descriptor.field_guards.fields_for schema resource with
      | fail e => simp [hfields] at h
      | exhausted => simp [hfields] at h
      | ok fieldsResult =>
        simp only [hfields, bind_ok] at h
        cases hfres : fieldsResult with
        | Err e =>
          simp [hfres, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok fields =>
          simp only [hfres, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          cases hidx : alloc.vec.Vec.index
              (core.slice.index.SliceIndexUsizeSlice descriptor.Requirement)
              method.requirements (⟨0, by decide⟩ : Std.Usize) with
          | fail e => simp [hidx] at h
          | exhausted => simp [hidx] at h
          | ok req =>
            simp only [hidx, bind_ok] at h
            cases hclone : descriptor.Binding.Insts.CoreCloneClone.clone req.binding with
            | fail e => simp [hclone] at h
            | exhausted => simp [hclone] at h
            | ok binding =>
              simp only [hclone, bind_ok, Result.ok.injEq] at h
              cases h
              refine ⟨hm.1, ?_⟩
              have hff : descriptor.field_guards.fields_for schema resource =
                  .ok (.Ok fields) := by
                rw [hfields, hfres]
              have hguards := fields_for_guard_bound hopt hres hL hff
              intro f hf p hp
              exact hguards f hf p hp

private theorem option_text_clone_again (value : Option name.Text) :
    core.option.Option.clone name.Text.Insts.CoreCloneClone value = .ok value :=
  option_text_clone value

@[simp] private theorem from_residual_ok_ok_iff_false {α : Type}
    (r : core.result.Result Never descriptor.RegistrationError) (x : α) :
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
        (core.convert.FromSame descriptor.RegistrationError) r =
      .ok (.Ok x)) ↔ False := by
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  | Ok impossible => cases impossible

@[simp] private theorem branch_eq_continue_iff {α ε : Type}
    (r : core.result.Result α ε) (x : α) :
    (core.result.Result.Insts.CoreOpsTry.branch r =
      .ok (core.ops.control_flow.ControlFlow.Continue x)) ↔ r = .Ok x := by
  cases r with
  | Ok a => simp [core.result.Result.Insts.CoreOpsTry.branch]
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch]


theorem service_bound_of_phase_hyps
    (hfields : FieldsReadTypesOptionsBound)
    (descriptors : Slice Std.U8) (schema : descriptor.schema.Schema)
    (package : name.Text) (resources : alloc.vec.Vec descriptor.Resource)
    (explicit : name.Text) (out : name.Text)
    (hdecode : descriptor.schema.Schema.decode descriptors = .ok (.Ok schema))
    (hlr : descriptor.register.Schema.local_resources schema package = .ok (.Ok resources))
    (hapi : descriptor.register.api_name resources explicit = .ok (.Ok (some out))) :
    out.val.length ≤ 253 := by
  have hopt : SchemaOptionsBounded descriptors.val.length schema :=
    schema_decode_options_bound_of_fields hfields hdecode
  have hshape := local_resources_shape_bound hopt package hlr
  exact AuthzProof.Service.api_name_bound (fun r hr => (hshape r hr).1) hapi


end AuthzProof.CatalogSizeRegistration
