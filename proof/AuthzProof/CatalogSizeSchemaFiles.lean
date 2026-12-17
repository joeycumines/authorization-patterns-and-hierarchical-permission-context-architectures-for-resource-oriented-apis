module
public import AuthzProof.CatalogSizeSchemaBuild

/-! File, service, method, import and decode transitions preserving
    `SchemaOptionsBounded` from `CatalogSizePipeline`.

    This module proves the bounded-options transition for `files.methods`,
    `files.Schema.read_services`, `files.Schema.read_file` (using the
    `File.read` bound from `CatalogSizeSchemaBuild`) and the
    `Schema.decode_loop`/`Schema.decode` state walk.  The fields/messages
    `Schema.read_types` step is isolated as the explicit premise
    `FieldsReadTypesOptionsBound`; no placeholder or axiom is introduced. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogSizeSchemaFiles
open AuthzProof
open AuthzProof.CatalogSize
open AuthzProof.CatalogSizePipeline
open AuthzProof.CatalogSizeSchema
open AuthzProof.CatalogSizeSchemaBuild

/-! ## Small monotonicity and push helpers -/

theorem recordBounded_mono {L L' : Nat} (hle : L ≤ L')
    {record : descriptor.record.Record} (hb : RecordBounded L record) :
    RecordBounded L' record := by
  refine ⟨Nat.le_trans hb.1 hle, ?_⟩
  intro f hf data hdata
  exact Nat.le_trans (hb.2 f hf data hdata) hle

theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  split at h
  · cases h
    rfl
  · cases h

theorem schemaOptionsBounded_add_file {L : Nat} {schema : descriptor.schema.Schema}
    {file : descriptor.schema.File} {v : alloc.vec.Vec descriptor.schema.File}
    (hb : SchemaOptionsBounded L schema)
    (hf : RecordBounded L file.options)
    (hv : v.val = schema.files.val ++ [file]) :
    SchemaOptionsBounded L { schema with files := v } := by
  refine ⟨?_, hb.2⟩
  intro f hfmem
  rw [hv, List.mem_append, List.mem_singleton] at hfmem
  cases hfmem with
  | inl old => exact hb.1 f old
  | inr same => subst same; exact hf

theorem schemaOptionsBounded_add_service {L : Nat} {schema : descriptor.schema.Schema}
    {service : descriptor.schema.Service}
    {v : alloc.vec.Vec descriptor.schema.Service}
    (hb : SchemaOptionsBounded L schema)
    (hs : RecordBounded L service.options)
    (hm : ∀ rpc ∈ service.methods.val, RecordBounded L rpc.options)
    (hv : v.val = schema.services.val ++ [service]) :
    SchemaOptionsBounded L { schema with services := v } := by
  refine ⟨hb.1, hb.2.1, ?_, hb.2.2.2⟩
  intro s hs
  rw [hv, List.mem_append, List.mem_singleton] at hs
  cases hs with
  | inl old => exact hb.2.2.1 s old
  | inr same => subst same; exact ⟨hs, hm⟩

private def MethodsStateBound (L : Nat)
    (s : core.slice.iter.Iter descriptor.record.Record ×
      alloc.vec.Vec descriptor.schema.Rpc × alloc.vec.Vec name.Text) : Prop :=
  (∀ m ∈ s.1.remaining, RecordBounded L m ∧
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes m.fields.val ≤ L) ∧
  (∀ rpc ∈ s.2.1.val, RecordBounded L rpc.options)

private theorem methods_loop_step {L : Nat} (hL : L < UScalarTy.Usize.size)
    (s s' : core.slice.iter.Iter descriptor.record.Record ×
      alloc.vec.Vec descriptor.schema.Rpc × alloc.vec.Vec name.Text)
    (hs : MethodsStateBound L s)
    (h : descriptor.schema.files.methods_loop.body s.1 s.2.1 s.2.2 =
      .ok (.cont s')) :
    MethodsStateBound L s' := by
  rcases s with ⟨iter, methods, names⟩
  rcases s' with ⟨iter', methods', names'⟩
  rcases iter with ⟨remaining⟩
  cases remaining with
  | nil =>
    simp [descriptor.schema.files.methods_loop.body,
      core.slice.iter.IteratorSliceIter.next] at h
  | cons m rest =>
    simp only [descriptor.schema.files.methods_loop.body,
      core.slice.iter.IteratorSliceIter.next, alloc.vec.Vec.deref, bind_ok] at h
    have hm : RecordBounded L m ∧
        AuthzProof.ClientGatewayLaws.RecordMerged.allBytes m.fields.val ≤ L :=
      hs.1 m List.mem_cons_self
    have hrest : ∀ x ∈ rest, RecordBounded L x ∧
        AuthzProof.ClientGatewayLaws.RecordMerged.allBytes x.fields.val ≤ L :=
      fun x hx => hs.1 x (List.mem_cons_of_mem m hx)
    cases hlocal : descriptor.schema.local m with
    | fail e => simp [hlocal] at h
    | exhausted => simp [hlocal] at h
    | ok ans =>
      cases ans with
      | Err e =>
        simp [hlocal, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok val =>
        simp only [hlocal, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        cases hcontains : descriptor.schema.contains names val with
        | fail e => simp [hcontains] at h
        | exhausted => simp [hcontains] at h
        | ok b =>
          cases b with
          | true => simp [hcontains] at h
          | false =>
            simp only [hcontains, Bool.false_eq_true, ite_false, bind_ok] at h
            cases hclone : name.Text.Insts.CoreCloneClone.clone val with
            | fail e => simp [hclone] at h
            | exhausted => simp [hclone] at h
            | ok t =>
              simp only [hclone, bind_ok] at h
              cases hnames : alloc.vec.Vec.push names t with
              | fail e => simp [hnames] at h
              | exhausted => simp [hnames] at h
              | ok names1 =>
                simp only [hnames, bind_ok] at h
                cases htype1 : descriptor.schema.type_name m (⟨2, by decide⟩ : Std.U32) with
                | fail e => simp [htype1] at h
                | exhausted => simp [htype1] at h
                | ok ans1 =>
                  cases ans1 with
                  | Err e =>
                    simp [htype1,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at h
                  | Ok val1 =>
                    simp only [htype1, bind_ok] at h
                    cases htype2 : descriptor.schema.type_name m (⟨3, by decide⟩ : Std.U32) with
                    | fail e => simp [htype2] at h
                    | exhausted => simp [htype2] at h
                    | ok ans2 =>
                      cases ans2 with
                      | Err e =>
                        simp [htype2,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame] at h
                      | Ok val2 =>
                        simp only [htype2, bind_ok] at h
                        cases hnum1 : descriptor.record.Record.number m (⟨5, by decide⟩ : Std.U32) with
                        | fail e => simp [hnum1] at h
                        | exhausted => simp [hnum1] at h
                        | ok i =>
                          simp only [hnum1, bind_ok] at h
                          cases hnum2 : descriptor.record.Record.number m (⟨6, by decide⟩ : Std.U32) with
                          | fail e => simp [hnum2] at h
                          | exhausted => simp [hnum2] at h
                          | ok i1 =>
                            simp only [hnum2, bind_ok] at h
                            cases hmerged : descriptor.record.Record.merged m (⟨4, by decide⟩ : Std.U32) with
                            | fail e => simp [hmerged] at h
                            | exhausted => simp [hmerged] at h
                            | ok ans3 =>
                              cases ans3 with
                              | Err e =>
                                simp [hmerged,
                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                  core.convert.FromSame] at h
                              | Ok val3 =>
                                simp only [hmerged, bind_ok] at h
                                have hval3 : RecordBounded L val3 :=
                                  record_merged_bound_of_payloads hmerged hm.2 hL
                                cases hpush : methods.push
                                    ({ «name» := val, input := val1, output := val2,
                                       client_streaming := (i != (⟨0, by decide⟩ : Std.U64)),
                                       server_streaming := (i1 != (⟨0, by decide⟩ : Std.U64)),
                                       options := val3 } : descriptor.schema.Rpc) with
                                | fail e => simp [hpush] at h
                                | exhausted => simp [hpush] at h
                                | ok methods1 =>
                                  simp only [hpush, bind_ok, Result.ok.injEq,
                                    ControlFlow.cont.injEq] at h
                                  rcases h with ⟨rfl, rfl, rfl⟩
                                  refine ⟨?_, ?_⟩
                                  · intro x hx
                                    exact hrest x hx
                                  · intro rpc0 hrpc0
                                    have hmem : rpc0 ∈ methods.val ++
                                        [({ «name» := val, input := val1, output := val2,
                                            client_streaming := (i != (⟨0, by decide⟩ : Std.U64)),
                                            server_streaming := (i1 != (⟨0, by decide⟩ : Std.U64)),
                                            options := val3 } : descriptor.schema.Rpc)] := by
                                      rw [← vec_push_val hpush]
                                      exact hrpc0
                                    rw [List.mem_append, List.mem_singleton] at hmem
                                    cases hmem with
                                    | inl old => exact hs.2 rpc0 old
                                    | inr same => subst same; exact hval3

private theorem methods_loop_done_ok
    (s : core.slice.iter.Iter descriptor.record.Record ×
      alloc.vec.Vec descriptor.schema.Rpc × alloc.vec.Vec name.Text)
    (methods0 : alloc.vec.Vec descriptor.schema.Rpc)
    (h : descriptor.schema.files.methods_loop.body s.1 s.2.1 s.2.2 =
      .ok (.done (.Ok methods0))) :
    methods0 = s.2.1 := by
  rcases s with ⟨iter, methods, names⟩
  rcases iter with ⟨remaining⟩
  cases remaining with
  | nil =>
    simp [descriptor.schema.files.methods_loop.body,
      core.slice.iter.IteratorSliceIter.next] at h
    exact h.symm
  | cons m rest =>
    simp only [descriptor.schema.files.methods_loop.body,
      core.slice.iter.IteratorSliceIter.next, alloc.vec.Vec.deref, bind_ok] at h
    cases hlocal : descriptor.schema.local m with
    | fail e => simp [hlocal] at h
    | exhausted => simp [hlocal] at h
    | ok ans =>
      cases ans with
      | Err e =>
        simp [hlocal, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok val =>
        simp only [hlocal, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        cases hcontains : descriptor.schema.contains names val with
        | fail e => simp [hcontains] at h
        | exhausted => simp [hcontains] at h
        | ok b =>
          cases b with
          | true => simp [hcontains] at h
          | false =>
            simp only [hcontains, Bool.false_eq_true, ite_false, bind_ok] at h
            cases hclone : name.Text.Insts.CoreCloneClone.clone val with
            | fail e => simp [hclone] at h
            | exhausted => simp [hclone] at h
            | ok t =>
              simp only [hclone, bind_ok] at h
              cases hnames : alloc.vec.Vec.push names t with
              | fail e => simp [hnames] at h
              | exhausted => simp [hnames] at h
              | ok names1 =>
                simp only [hnames, bind_ok] at h
                cases htype1 : descriptor.schema.type_name m (⟨2, by decide⟩ : Std.U32) with
                | fail e => simp [htype1] at h
                | exhausted => simp [htype1] at h
                | ok ans1 =>
                  cases ans1 with
                  | Err e =>
                    simp [htype1,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame] at h
                  | Ok val1 =>
                    simp only [htype1, bind_ok] at h
                    cases htype2 : descriptor.schema.type_name m (⟨3, by decide⟩ : Std.U32) with
                    | fail e => simp [htype2] at h
                    | exhausted => simp [htype2] at h
                    | ok ans2 =>
                      cases ans2 with
                      | Err e =>
                        simp [htype2,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame] at h
                      | Ok val2 =>
                        simp only [htype2, bind_ok] at h
                        cases hnum1 : descriptor.record.Record.number m (⟨5, by decide⟩ : Std.U32) with
                        | fail e => simp [hnum1] at h
                        | exhausted => simp [hnum1] at h
                        | ok i =>
                          simp only [hnum1, bind_ok] at h
                          cases hnum2 : descriptor.record.Record.number m (⟨6, by decide⟩ : Std.U32) with
                          | fail e => simp [hnum2] at h
                          | exhausted => simp [hnum2] at h
                          | ok i1 =>
                            simp only [hnum2, bind_ok] at h
                            cases hmerged : descriptor.record.Record.merged m (⟨4, by decide⟩ : Std.U32) with
                            | fail e => simp [hmerged] at h
                            | exhausted => simp [hmerged] at h
                            | ok ans3 =>
                              cases ans3 with
                              | Err e =>
                                simp [hmerged,
                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                  core.convert.FromSame] at h
                              | Ok val3 =>
                                simp only [hmerged, bind_ok] at h
                                cases hpush : methods.push
                                    ({ «name» := val, input := val1, output := val2,
                                       client_streaming := (i != (⟨0, by decide⟩ : Std.U64)),
                                       server_streaming := (i1 != (⟨0, by decide⟩ : Std.U64)),
                                       options := val3 } : descriptor.schema.Rpc) with
                                | fail e => simp [hpush] at h
                                | exhausted => simp [hpush] at h
                                | ok methods1 => simp [hpush] at h

theorem iterate_preserves {State ResultTy : Type}
    {body : State → Result (ControlFlow State ResultTy)}
    (Inv : State → Prop) (P : ResultTy → Prop)
    (hstep : ∀ s, Inv s → ∀ s', body s = .ok (.cont s') → Inv s')
    (hdone : ∀ s r, Inv s → body s = .ok (.done r) → P r) :
    ∀ (k : Nat) (s : State), Inv s →
      ∀ r, iterate body k s = .ok r → P r := by
  intro k
  induction k with
  | zero =>
    intro s _ r h
    cases h
  | succ k ih =>
    intro s hs r h
    cases hb : body s with
    | fail e => simp [iterate, hb] at h
    | exhausted => simp [iterate, hb] at h
    | ok flow =>
      cases flow with
      | done y =>
        simp only [iterate, hb, Result.ok.injEq] at h
        subst h
        exact hdone s y hs hb
      | cont s' =>
        simp only [iterate, hb] at h
        exact ih s' (hstep s hs s' hb) r h

theorem files_methods_options_bound {L : Nat}
    {record : descriptor.record.Record}
    {methods : alloc.vec.Vec descriptor.schema.Rpc}
    (hL : L < UScalarTy.Usize.size) (hb : RecordBounded L record)
    (h : descriptor.schema.files.methods record = .ok (.Ok methods)) :
    ∀ rpc ∈ methods.val, RecordBounded L rpc.options := by
  unfold descriptor.schema.files.methods at h
  cases hmessages : descriptor.record.Record.messages record (⟨2, by decide⟩ : Std.U32) with
  | fail e => simp [hmessages] at h
  | exhausted => simp [hmessages] at h
  | ok ans =>
    cases ans with
    | Err e =>
      simp [hmessages, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [hmessages, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        alloc.vec.Vec.deref, core.slice.Slice.iter, bind_ok] at h
      have hparsed := record_messages_parsed_bound hmessages hb
      unfold descriptor.schema.files.methods_loop at h
      unfold Aeneas.Bounded.loop at h
      have hinv0 : MethodsStateBound L
          ({ remaining := val.val }, alloc.vec.Vec.new descriptor.schema.Rpc,
            alloc.vec.Vec.new name.Text) := by
        refine ⟨?_, ?_⟩
        · intro x hx
          exact hparsed.2 x hx
        · intro rpc hrpc
          cases hrpc
      exact iterate_preserves
        (body := fun s : core.slice.iter.Iter descriptor.record.Record ×
            alloc.vec.Vec descriptor.schema.Rpc × alloc.vec.Vec name.Text =>
          descriptor.schema.files.methods_loop.body s.1 s.2.1 s.2.2)
        (Inv := MethodsStateBound L)
        (P := fun ans => ∀ methods0,
          ans = .Ok methods0 →
            ∀ rpc ∈ methods0.val, RecordBounded L rpc.options)
        (by
          intro s hs s' hbody
          exact methods_loop_step hL s s' hs hbody)
        (by
          intro s r hs hbody methods0 hEq
          rw [hEq] at hbody
          have hmeth := methods_loop_done_ok s methods0 hbody
          rw [hmeth]
          exact hs.2)
        (LoopBound.steps
          (({ remaining := val.val } : core.slice.iter.Iter descriptor.record.Record),
            alloc.vec.Vec.new descriptor.schema.Rpc,
            alloc.vec.Vec.new name.Text))
        (({ remaining := val.val } : core.slice.iter.Iter descriptor.record.Record),
          alloc.vec.Vec.new descriptor.schema.Rpc,
          alloc.vec.Vec.new name.Text)
        hinv0 (.Ok methods) h methods rfl

private def ServiceIteratorBound (L : Nat)
    (iter : core.slice.iter.Iter descriptor.record.Record) : Prop :=
  ∀ m ∈ iter.remaining, RecordBounded L m ∧
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes m.fields.val ≤ L

private def ReadServicesStateBound (L : Nat)
    (s : core.slice.iter.Iter descriptor.record.Record × descriptor.schema.Schema) : Prop :=
  ServiceIteratorBound L s.1 ∧ SchemaOptionsBounded L s.2

private theorem read_services_loop_step {L : Nat} (hL : L < UScalarTy.Usize.size)
    (file : Std.Usize) (package : name.Text)
    (s s' : core.slice.iter.Iter descriptor.record.Record × descriptor.schema.Schema)
    (hs : ReadServicesStateBound L s)
    (h : descriptor.schema.files.Schema.read_services_loop.body file package s.1 s.2 =
      .ok (.cont s')) :
    ReadServicesStateBound L s' := by
  rcases s with ⟨iter, self⟩
  rcases s' with ⟨iter', self'⟩
  rcases iter with ⟨remaining⟩
  cases remaining with
  | nil =>
    simp [descriptor.schema.files.Schema.read_services_loop.body,
      core.slice.iter.IteratorSliceIter.next] at h
  | cons service rest =>
    simp only [descriptor.schema.files.Schema.read_services_loop.body,
      core.slice.iter.IteratorSliceIter.next, bind_ok] at h
    have hsrv : RecordBounded L service ∧
        AuthzProof.ClientGatewayLaws.RecordMerged.allBytes service.fields.val ≤ L :=
      hs.1 service List.mem_cons_self
    have hrest : ∀ m ∈ rest, RecordBounded L m ∧
        AuthzProof.ClientGatewayLaws.RecordMerged.allBytes m.fields.val ≤ L :=
      fun m hm => hs.1 m (List.mem_cons_of_mem service hm)
    cases hlocal : descriptor.schema.local service with
    | fail e => simp [hlocal] at h
    | exhausted => simp [hlocal] at h
    | ok ans =>
      cases ans with
      | Err e =>
        simp [hlocal, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok val =>
        simp only [hlocal, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        cases hqualified : name.Text.qualified package val with
        | fail e => simp [hqualified] at h
        | exhausted => simp [hqualified] at h
        | ok name1 =>
          simp only [hqualified, bind_ok] at h
          cases hcheck : descriptor.schema.Schema.check_symbol self name1 with
          | fail e => simp [hcheck] at h
          | exhausted => simp [hcheck] at h
          | ok ans1 =>
            cases ans1 with
            | Err e =>
              simp [hcheck,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
            | Ok u =>
              cases u
              simp only [hcheck, bind_ok] at h
              cases hmethods : descriptor.schema.files.methods service with
              | fail e => simp [hmethods] at h
              | exhausted => simp [hmethods] at h
              | ok ans2 =>
                cases ans2 with
                | Err e =>
                  simp [hmethods,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at h
                | Ok methods =>
                  simp only [hmethods, bind_ok] at h
                  have hmethodBound : ∀ rpc ∈ methods.val,
                      RecordBounded L rpc.options :=
                    files_methods_options_bound hL hsrv.1 hmethods
                  cases hmerged : descriptor.record.Record.merged service
                      (⟨3, by decide⟩ : Std.U32) with
                  | fail e => simp [hmerged] at h
                  | exhausted => simp [hmerged] at h
                  | ok ans3 =>
                    cases ans3 with
                    | Err e =>
                      simp [hmerged,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at h
                    | Ok options =>
                      simp only [hmerged, bind_ok] at h
                      have hoptions : RecordBounded L options :=
                        record_merged_bound_of_payloads hmerged hsrv.2 hL
                      cases hpush : self.services.push
                          ({ file := file, «name» := name1, methods := methods,
                             options := options } : descriptor.schema.Service) with
                      | fail e => simp [hpush] at h
                      | exhausted => simp [hpush] at h
                      | ok services =>
                        simp only [hpush, bind_ok] at h
                        simp only [Result.ok.injEq, ControlFlow.cont.injEq,
                          Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        refine ⟨?_, ?_⟩
                        · intro m hm
                          exact hrest m hm
                        · exact schemaOptionsBounded_add_service hs.2 hoptions hmethodBound
                            (vec_push_val hpush)

private theorem read_services_loop_done_schema
    (file : Std.Usize) (package : name.Text)
    (s : core.slice.iter.Iter descriptor.record.Record × descriptor.schema.Schema)
    (ans : core.result.Result Unit descriptor.RegistrationError × descriptor.schema.Schema)
    (h : descriptor.schema.files.Schema.read_services_loop.body file package s.1 s.2 =
      .ok (.done ans)) :
    ans.2 = s.2 := by
  rcases s with ⟨iter, self⟩
  rcases iter with ⟨remaining⟩
  rcases ans with ⟨result, finalSchema⟩
  cases remaining with
  | nil =>
    simp [descriptor.schema.files.Schema.read_services_loop.body,
      core.slice.iter.IteratorSliceIter.next] at h
    rcases h with ⟨_, hsch⟩
    simpa using hsch.symm
  | cons service rest =>
    simp only [descriptor.schema.files.Schema.read_services_loop.body,
      core.slice.iter.IteratorSliceIter.next, bind_ok] at h
    cases hlocal : descriptor.schema.local service with
    | fail e => simp [hlocal] at h
    | exhausted => simp [hlocal] at h
    | ok ans =>
      cases ans with
      | Err e =>
        simp [hlocal, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
        simpa using h.2.symm
      | Ok val =>
        simp only [hlocal, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        cases hqualified : name.Text.qualified package val with
        | fail e => simp [hqualified] at h
        | exhausted => simp [hqualified] at h
        | ok name1 =>
          simp only [hqualified, bind_ok] at h
          cases hcheck : descriptor.schema.Schema.check_symbol self name1 with
          | fail e => simp [hcheck] at h
          | exhausted => simp [hcheck] at h
          | ok ans1 =>
            cases ans1 with
            | Err e =>
              simp [hcheck,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
              simpa using h.2.symm
            | Ok u =>
              cases u
              simp only [hcheck, bind_ok] at h
              cases hmethods : descriptor.schema.files.methods service with
              | fail e => simp [hmethods] at h
              | exhausted => simp [hmethods] at h
              | ok ans2 =>
                cases ans2 with
                | Err e =>
                  simp [hmethods,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at h
                  simpa using h.2.symm
                | Ok methods =>
                  simp only [hmethods, bind_ok] at h
                  cases hmerged : descriptor.record.Record.merged service
                      (⟨3, by decide⟩ : Std.U32) with
                  | fail e => simp [hmerged] at h
                  | exhausted => simp [hmerged] at h
                  | ok ans3 =>
                    cases ans3 with
                    | Err e =>
                      simp [hmerged,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at h
                      simpa using h.2.symm
                    | Ok options =>
                      simp only [hmerged, bind_ok] at h
                      cases hpush : self.services.push
                          ({ file := file, «name» := name1, methods := methods,
                             options := options } : descriptor.schema.Service) with
                      | fail e => simp [hpush] at h
                      | exhausted => simp [hpush] at h
                      | ok services => simp [hpush] at h

theorem read_services_options_bound {L : Nat}
    {self self' : descriptor.schema.Schema} {file : Std.Usize} {package : name.Text}
    {r : descriptor.record.Record}
    (hL : L < UScalarTy.Usize.size) (hb : RecordBounded L r)
    (h : descriptor.schema.files.Schema.read_services self file package r =
      .ok (.Ok (), self'))
    (hself : SchemaOptionsBounded L self) :
    SchemaOptionsBounded L self' := by
  unfold descriptor.schema.files.Schema.read_services at h
  cases hmessages : descriptor.record.Record.messages r (⟨6, by decide⟩ : Std.U32) with
  | fail e => simp [hmessages] at h
  | exhausted => simp [hmessages] at h
  | ok ans =>
    cases ans with
    | Err e =>
      simp [hmessages, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [hmessages, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        alloc.vec.Vec.deref, core.slice.Slice.iter, bind_ok] at h
      have hparsed := record_messages_parsed_bound hmessages hb
      unfold descriptor.schema.files.Schema.read_services_loop at h
      unfold Aeneas.Bounded.loop at h
      have hinv0 : ReadServicesStateBound L
          ({ remaining := val.val }, self) := by
        refine ⟨?_, hself⟩
        intro m hm
        exact hparsed.2 m hm
      exact iterate_preserves
        (body := fun s : core.slice.iter.Iter descriptor.record.Record ×
            descriptor.schema.Schema =>
          descriptor.schema.files.Schema.read_services_loop.body file package s.1 s.2)
        (Inv := ReadServicesStateBound L)
        (P := fun ans : core.result.Result Unit descriptor.RegistrationError ×
            descriptor.schema.Schema =>
          ans.1 = .Ok () → SchemaOptionsBounded L ans.2)
        (by
          intro s hs s' hbody
          exact read_services_loop_step hL file package s s' hs hbody)
        (by
          intro s ans hs hbody _
          have hsch := read_services_loop_done_schema file package s ans hbody
          rw [hsch]
          exact hs.2)
        (LoopBound.steps
          ((({ remaining := val.val } : core.slice.iter.Iter descriptor.record.Record),
            self)))
        ((({ remaining := val.val } : core.slice.iter.Iter descriptor.record.Record),
          self))
        hinv0 ((.Ok () : core.result.Result Unit descriptor.RegistrationError), self') h rfl

/-- The exact interface required from the fields/columns worker:
    `Schema.read_types` preserves `SchemaOptionsBounded` for the parsed record. -/
def FieldsReadTypesOptionsBound : Prop :=
  ∀ {L : Nat} {schema schema' : descriptor.schema.Schema}
    {file : Std.Usize} {package : name.Text} {record : descriptor.record.Record}
    {base : descriptor.schema.fields.Features} {proto3 : Bool},
    SchemaOptionsBounded L schema →
    RecordBounded L record →
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes record.fields.val ≤ L →
    L < UScalarTy.Usize.size →
    descriptor.schema.fields.Schema.read_types schema file package record base proto3 =
      .ok (.Ok (), schema') →
    SchemaOptionsBounded L schema'

theorem read_file_options_bound_of_fields
    (hfields : FieldsReadTypesOptionsBound)
    {L : Nat} {schema schema' : descriptor.schema.Schema}
    {bytes : Slice Std.U8}
    (h : descriptor.schema.files.Schema.read_file schema bytes =
      .ok (.Ok (), schema'))
    (hbytes : bytes.val.length ≤ L)
    (hL : L < UScalarTy.Usize.size)
    (hself : SchemaOptionsBounded L schema) :
    SchemaOptionsBounded L schema' := by
  unfold descriptor.schema.files.Schema.read_file at h
  cases hparse : descriptor.record.Record.parse bytes with
  | fail e => simp [hparse] at h
  | exhausted => simp [hparse] at h
  | ok ans =>
    cases ans with
    | Err e =>
      simp [hparse, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok record =>
      simp only [hparse, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      have hrec := recordBounded_of_parse_payloads hparse
      cases hfileread : descriptor.schema.files.File.read record with
      | fail e => simp [hfileread] at h
      | exhausted => simp [hfileread] at h
      | ok ans1 =>
        cases ans1 with
        | Err e =>
          simp [hfileread,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok file =>
          simp only [hfileread, bind_ok] at h
          have hfile : RecordBounded L file.options :=
            file_read_options_bound (Nat.le_trans hrec.2 hbytes) hL hfileread
          cases hdupe : descriptor.schema.Schema.file schema file.name with
          | fail e => simp [hdupe] at h
          | exhausted => simp [hdupe] at h
          | ok o =>
            cases o with
            | some old =>
              simp [hdupe] at h
            | none =>
              simp only [hdupe, core.option.Option.is_some, Option.isSome_none,
                Bool.false_eq_true, ite_false, Aeneas.Bounded.lift, bind_ok] at h
              generalize hslice :
                (Array.to_slice (Array.make (⟨32, by decide⟩ : Std.Usize) [
                  (⟨103, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨103, by decide⟩ : Std.U8),
                  (⟨108, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨47, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8),
                  (⟨114, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8),
                  (⟨98, by decide⟩ : Std.U8), (⟨117, by decide⟩ : Std.U8), (⟨102, by decide⟩ : Std.U8), (⟨47, by decide⟩ : Std.U8),
                  (⟨100, by decide⟩ : Std.U8), (⟨101, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8), (⟨99, by decide⟩ : Std.U8),
                  (⟨114, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8),
                  (⟨111, by decide⟩ : Std.U8), (⟨114, by decide⟩ : Std.U8), (⟨46, by decide⟩ : Std.U8), (⟨112, by decide⟩ : Std.U8),
                  (⟨114, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8), (⟨116, by decide⟩ : Std.U8), (⟨111, by decide⟩ : Std.U8)
                ])) = sbytes at h
              cases hname : name.Text.is file.name sbytes with
              | fail e => simp [hname] at h
              | exhausted => simp [hname] at h
              | ok b1 =>
                cases b1 with
                | true =>
                  simp only [hname, bind_ok] at h
                  simp only [ite_true] at h
                  cases hmeta : descriptor.schema.files.File.check_metamodel file record with
                  | fail e => simp [hmeta] at h
                  | exhausted => simp [hmeta] at h
                  | ok mres =>
                    cases mres with
                    | Err e =>
                      simp [hmeta,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at h
                    | Ok u =>
                      cases u
                      simp only [hmeta, bind_ok] at h
                      cases hpush : schema.files.push file with
                      | fail e => simp [hpush] at h
                      | exhausted => simp [hpush] at h
                      | ok files =>
                        simp only [hpush, bind_ok] at h
                        have hp := Result.ok.inj h
                        have hsch : ({ files := files, messages := schema.messages, enums := schema.enums, services := schema.services, extensions := schema.extensions } : descriptor.schema.Schema) = schema' :=
                          congrArg Prod.snd hp
                        rw [← hsch]
                        exact schemaOptionsBounded_add_file hself hfile (vec_push_val hpush)
                | false =>
                  simp only [hname, bind_ok] at h
                  simp only [Bool.false_eq_true, ite_false] at h
                  cases hrev : descriptor.schema.files.revision record with
                  | fail e => simp [hrev] at h
                  | exhausted => simp [hrev] at h
                  | ok revres =>
                    cases revres with
                    | Err e =>
                      simp [hrev,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame] at h
                    | Ok proto3 =>
                      simp only [hrev, bind_ok] at h
                      cases hfeat : descriptor.schema.fields.Features.file file.options proto3 with
                      | fail e => simp [hfeat] at h
                      | exhausted => simp [hfeat] at h
                      | ok fres =>
                        cases fres with
                        | Err e =>
                          simp [hfeat,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at h
                        | Ok base =>
                          simp only [hfeat, bind_ok] at h
                          have hrecL : RecordBounded L record :=
                            recordBounded_mono hbytes hrec.1
                          have hallL : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes
                              record.fields.val ≤ L :=
                            Nat.le_trans hrec.2 hbytes
                          cases htypes : descriptor.schema.fields.Schema.read_types
                              schema schema.files.len file.package record base proto3 with
                          | fail e => simp [htypes] at h
                          | exhausted => simp [htypes] at h
                          | ok tp =>
                            rcases tp with ⟨tres, self1⟩
                            cases tres with
                            | Err e =>
                              simp [htypes, bind_ok,
                                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                core.convert.FromSame] at h
                            | Ok u =>
                              cases u
                              simp only [htypes, bind_ok] at h
                              have htypesOk :
                                  descriptor.schema.fields.Schema.read_types
                                    schema schema.files.len file.package record base proto3 =
                                    .ok (.Ok (), self1) := by
                                simpa using htypes
                              have hself1 : SchemaOptionsBounded L self1 :=
                                hfields hself hrecL hallL hL htypesOk
                              cases hservices : descriptor.schema.files.Schema.read_services
                                  self1 schema.files.len file.package record with
                              | fail e => simp [hservices] at h
                              | exhausted => simp [hservices] at h
                              | ok sp =>
                                rcases sp with ⟨sres, self2⟩
                                cases sres with
                                | Err e =>
                                  simp [hservices, bind_ok,
                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                    core.convert.FromSame] at h
                                | Ok u =>
                                  cases u
                                  simp only [hservices, bind_ok] at h
                                  have hservicesOk :
                                      descriptor.schema.files.Schema.read_services
                                        self1 schema.files.len file.package record =
                                        .ok (.Ok (), self2) := by
                                    simpa using hservices
                                  have hself2 : SchemaOptionsBounded L self2 :=
                                    read_services_options_bound hL hrecL hservicesOk hself1
                                  cases hpush : self2.files.push file with
                                  | fail e => simp [hpush] at h
                                  | exhausted => simp [hpush] at h
                                  | ok files =>
                                    simp only [hpush, bind_ok] at h
                                    have hp := Result.ok.inj h
                                    have hsch : ({ files := files, messages := self2.messages, enums := self2.enums, services := self2.services, extensions := self2.extensions } : descriptor.schema.Schema) = schema' :=
                                      congrArg Prod.snd hp
                                    rw [← hsch]
                                    exact schemaOptionsBounded_add_file hself2 hfile
                                      (vec_push_val hpush)

private def DecodeIteratorBound (L : Nat)
    (iter : core.slice.iter.Iter wire.Field) : Prop :=
  ∀ f ∈ iter.remaining, BytesBound L f

private def DecodeStateBound (L : Nat)
    (s : core.slice.iter.Iter wire.Field × descriptor.schema.Schema) : Prop :=
  DecodeIteratorBound L s.1 ∧ SchemaOptionsBounded L s.2

private theorem decode_loop_step (hfields : FieldsReadTypesOptionsBound) {L : Nat}
    (hL : L < UScalarTy.Usize.size)
    (s s' : core.slice.iter.Iter wire.Field × descriptor.schema.Schema)
    (hs : DecodeStateBound L s)
    (h : descriptor.schema.Schema.decode_loop.body s.1 s.2 = .ok (.cont s')) :
    DecodeStateBound L s' := by
  rcases s with ⟨iter, schema⟩
  rcases s' with ⟨iter', schema'⟩
  rcases iter with ⟨remaining⟩
  cases remaining with
  | nil =>
    simp only [descriptor.schema.Schema.decode_loop.body,
      core.slice.iter.IteratorSliceIter.next, bind_ok] at h
    cases hcheck : descriptor.schema.files.Schema.check_imports schema with
    | fail e => simp [hcheck] at h
    | exhausted => simp [hcheck] at h
    | ok ans =>
      cases ans with
      | Ok u =>
        cases u
        simp [hcheck, core.result.Result.Insts.CoreOpsTry.branch] at h
      | Err e =>
        simp [hcheck, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
  | cons field rest =>
    simp only [descriptor.schema.Schema.decode_loop.body,
      core.slice.iter.IteratorSliceIter.next, bind_ok] at h
    have hfield : BytesBound L field := hs.1 field List.mem_cons_self
    have hrest : DecodeIteratorBound L ⟨rest⟩ :=
      fun f hf => hs.1 f (List.mem_cons_of_mem field hf)
    cases hpayload : descriptor.record.Field.payload field
        (⟨1, by decide⟩ : Std.U32) with
    | fail e => simp [hpayload] at h
    | exhausted => simp [hpayload] at h
    | ok b =>
      cases b with
      | false =>
        simp only [hpayload, Bool.false_eq_true, ite_false, bind_ok] at h
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hrest, hs.2⟩
      | true =>
        simp only [hpayload, ite_true, bind_ok] at h
        cases hbytes : descriptor.record.bytes field with
        | fail e => simp [hbytes] at h
        | exhausted => simp [hbytes] at h
        | ok ans =>
          cases ans with
          | Err e =>
            simp [hbytes, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at h
          | Ok data =>
            simp only [hbytes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            have hvalue : field.value = .Bytes data :=
              (AuthzProof.Record.bytes_exact field (.Ok data)).mp hbytes
            have hdataLen : data.val.length ≤ L := hfield data hvalue
            cases hread : descriptor.schema.files.Schema.read_file schema data with
            | fail e => simp [hread] at h
            | exhausted => simp [hread] at h
            | ok pair =>
              rcases pair with ⟨r1, schema1⟩
              cases r1 with
              | Err e =>
                simp [hread,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok u =>
                cases u
                simp only [hread, bind_ok] at h
                simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hreadOk : descriptor.schema.files.Schema.read_file schema data =
                    .ok (.Ok (), schema1) := by
                  simpa using hread
                have hself1 : SchemaOptionsBounded L schema1 :=
                  read_file_options_bound_of_fields hfields hreadOk hdataLen hL hs.2
                exact ⟨hrest, hself1⟩

private theorem decode_loop_done_options {L : Nat}
    (s : core.slice.iter.Iter wire.Field × descriptor.schema.Schema)
    (schema' : descriptor.schema.Schema)
    (hs : DecodeStateBound L s)
    (h : descriptor.schema.Schema.decode_loop.body s.1 s.2 =
      .ok (.done (.Ok schema'))) :
    SchemaOptionsBounded L schema' := by
  rcases s with ⟨iter, schema⟩
  rcases iter with ⟨remaining⟩
  cases remaining with
  | nil =>
    simp only [descriptor.schema.Schema.decode_loop.body,
      core.slice.iter.IteratorSliceIter.next, bind_ok] at h
    cases hcheck : descriptor.schema.files.Schema.check_imports schema with
    | fail e => simp [hcheck] at h
    | exhausted => simp [hcheck] at h
    | ok ans =>
      cases ans with
      | Ok u =>
        cases u
        simp only [hcheck, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        have hsch : schema = schema' := by
          injection h with hdone
          injection hdone with hres
          exact core.result.Result.Ok.inj hres
        rw [← hsch]
        exact hs.2
      | Err e =>
        simp [hcheck, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
  | cons field rest =>
    simp only [descriptor.schema.Schema.decode_loop.body,
      core.slice.iter.IteratorSliceIter.next, bind_ok] at h
    cases hpayload : descriptor.record.Field.payload field
        (⟨1, by decide⟩ : Std.U32) with
    | fail e => simp [hpayload] at h
    | exhausted => simp [hpayload] at h
    | ok b =>
      cases b with
      | false =>
        simp [hpayload, Bool.false_eq_true, bind_ok] at h
      | true =>
        simp only [hpayload, ite_true, bind_ok] at h
        cases hbytes : descriptor.record.bytes field with
        | fail e => simp [hbytes] at h
        | exhausted => simp [hbytes] at h
        | ok ans =>
          cases ans with
          | Err e =>
            simp [hbytes, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at h
          | Ok data =>
            simp only [hbytes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            cases hread : descriptor.schema.files.Schema.read_file schema data with
            | fail e => simp [hread] at h
            | exhausted => simp [hread] at h
            | ok pair =>
              rcases pair with ⟨r1, schema1⟩
              cases r1 with
              | Err e =>
                simp [hread,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok u =>
                cases u
                simp only [hread, bind_ok] at h
                simp at h

theorem schema_decode_options_bound_of_fields
    (hfields : FieldsReadTypesOptionsBound)
    {bytes : Slice Std.U8} {schema : descriptor.schema.Schema}
    (h : descriptor.schema.Schema.decode bytes = .ok (.Ok schema)) :
    SchemaOptionsBounded bytes.val.length schema := by
  unfold descriptor.schema.Schema.decode at h
  cases hparse : descriptor.record.Record.parse bytes with
  | fail e => simp [hparse] at h
  | exhausted => simp [hparse] at h
  | ok ans =>
    cases ans with
    | Err e =>
      simp [hparse, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok record =>
      simp only [hparse, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        alloc.vec.Vec.deref, core.slice.Slice.iter, bind_ok] at h
      have hrec := recordBounded_of_parse_payloads hparse
      have hL : bytes.val.length < UScalarTy.Usize.size := bytes.bound
      unfold descriptor.schema.Schema.decode_loop at h
      unfold Aeneas.Bounded.loop at h
      let emptySchema : descriptor.schema.Schema :=
        { files := alloc.vec.Vec.new descriptor.schema.File,
          messages := alloc.vec.Vec.new descriptor.schema.Message,
          enums := alloc.vec.Vec.new descriptor.schema.Enum,
          services := alloc.vec.Vec.new descriptor.schema.Service,
          extensions := alloc.vec.Vec.new descriptor.schema.Extension }
      let start : core.slice.iter.Iter wire.Field × descriptor.schema.Schema :=
        (⟨record.fields.val⟩, emptySchema)
      change iterate
        (fun x : core.slice.iter.Iter wire.Field × descriptor.schema.Schema =>
          descriptor.schema.Schema.decode_loop.body x.1 x.2)
        (LoopBound.steps start) start = .ok (.Ok schema) at h
      have hinv0 : DecodeStateBound bytes.val.length start := by
        refine ⟨?_, ?_⟩
        · intro f hf
          exact hrec.1.2 f hf
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x hx <;> cases hx
      exact iterate_preserves
        (body := fun s : core.slice.iter.Iter wire.Field × descriptor.schema.Schema =>
          descriptor.schema.Schema.decode_loop.body s.1 s.2)
        (Inv := DecodeStateBound bytes.val.length)
        (P := fun ans => ∀ schema0,
          ans = .Ok schema0 →
            SchemaOptionsBounded bytes.val.length schema0)
        (by
          intro s hs s' hbody
          exact decode_loop_step hfields hL s s' hs hbody)
        (by
          intro s r hs hbody schema0 hEq
          rw [hEq] at hbody
          exact decode_loop_done_options s schema0 hs hbody)
        (LoopBound.steps start) start hinv0 (.Ok schema) h schema rfl

end AuthzProof.CatalogSizeSchemaFiles
