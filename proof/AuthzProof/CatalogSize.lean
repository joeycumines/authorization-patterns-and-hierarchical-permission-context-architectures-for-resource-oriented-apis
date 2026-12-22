module
public import AuthzProof.ServerCapacity
public import AuthzProof.Service
public import AuthzProof.DescriptorBounds

/-! Structural size bounds for catalogs produced by
    `descriptor.register.Catalog.interpret`.

    `StructuralCatalogBound` covers the service-name bound, requirement
    permission-key byte lengths and writer field-guard permission-key byte
    lengths.  Operation-count arithmetic is deliberately separated into
    `CatalogOperationRoom` (runtime address-space room) and
    `CatalogOperationBudget` (the exact inequality currently hard-coded in
    `ServerCapacity.MethodBound`), because `field_guards::fields_for` expands
    acyclic message DAG paths exponentially.

    The lemmas below establish payload/record/merged bounds from
    `wire.decode`, schema-framing cap facts, resource text bounds and
    permission-key construction bounds.  The remaining schema/registration
    composition is not asserted here; see the theorem list for the current
    compiled frontier. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogSize
open AuthzProof

abbrev flowBound : Nat := ServerCapacity.flowBound

/-- `Catalog.service` is either absent or has the §4.2 DNS byte bound. -/
def ServiceBound (c : descriptor.Catalog) : Prop :=
  ∀ s, c.service = some s → s.val.length ≤ 253

theorem serviceBound_iff (c : descriptor.Catalog) :
    ServiceBound c ↔ Authoring.ServiceBound c := Iff.rfl

/-- Every requirement permission key fits the coarse flow budget. -/
def RequirementKeyBound (method : descriptor.Method) : Prop :=
  ∀ r ∈ method.requirements.val, r.permission.key.val.length ≤ flowBound

/-- Every guarded member in a writer's message shape carries a
    permission key fitting the flow budget. -/
def WriterGuardBound (w : guards.Writer) : Prop :=
  ∀ ms ∈ w.shape.messages.val, ∀ member ∈ ms.val, ∀ guard : descriptor.Permission,
    member.guard = some guard → guard.key.val.length ≤ flowBound

theorem writerGuardBound_of_fields {w : guards.Writer}
    (h : ∀ ms ∈ w.shape.messages.val, ∀ member ∈ ms.val,
      match member.guard with
      | none => True
      | some permission => permission.key.val.length ≤ flowBound) :
    WriterGuardBound w := by
  intro ms hms member hf guard hg
  have := h ms hms member hf
  rw [hg] at this
  exact this

theorem writerGuardBound_fields {w : guards.Writer}
    (h : WriterGuardBound w) :
    ∀ ms ∈ w.shape.messages.val, ∀ member ∈ ms.val,
      match member.guard with
      | none => True
      | some permission => permission.key.val.length ≤ flowBound := by
  intro ms hms member hf
  cases hg : member.guard with
  | none => trivial
  | some permission => exact h ms hms member hf permission hg

/-- Structural method facts that follow from descriptor provenance alone:
    requirement keys and writer field-guard keys fit the byte budget. -/
def MethodStructuralBound (method : descriptor.Method) : Prop :=
  RequirementKeyBound method ∧
  match method.writer with
  | none => True
  | some w => WriterGuardBound w

/-- Structural catalog predicate.  Its first conjunct is exactly
    `Authoring.ServiceBound`, the service premise of
    `ServerCapacity.CatalogBound`. -/
def StructuralCatalogBound (c : descriptor.Catalog) : Prop :=
  Authoring.ServiceBound c ∧
    ∀ method ∈ c.methods.val, MethodStructuralBound method

/-- Operation-count inequality over the deduplicated writer shape (`ShapeBound`). -/
def MethodOperationBudget (method : descriptor.Method) : Prop :=
  method.requirements.val.length +
      (match method.writer with
       | some w => 2 * ServerCapacity.shapeMemberCount w.shape
       | none => 0) ≤ flowBound

/-- Runtime address-space room for the operation arithmetic, independent of
    the coarse `flowBound`. -/
def MethodOperationRoom (method : descriptor.Method) : Prop :=
  method.requirements.val.length +
      (match method.writer with
       | some w => 2 * ServerCapacity.shapeMemberCount w.shape
       | none => 0) + 1 < UScalarTy.Usize.size / 2

def CatalogOperationBudget (c : descriptor.Catalog) : Prop :=
  ∀ method ∈ c.methods.val, MethodOperationBudget method

def CatalogOperationRoom (c : descriptor.Catalog) : Prop :=
  ∀ method ∈ c.methods.val, MethodOperationRoom method

theorem structuralCatalogBound_service {c : descriptor.Catalog}
    (h : StructuralCatalogBound c) : ServiceBound c := h.1

theorem structuralCatalogBound_requirements {c : descriptor.Catalog}
    (h : StructuralCatalogBound c) {method : descriptor.Method}
    (hm : method ∈ c.methods.val) :
    ∀ r ∈ method.requirements.val, r.permission.key.val.length ≤ flowBound :=
  (h.2 method hm).1

theorem structuralCatalogBound_writer {c : descriptor.Catalog}
    (h : StructuralCatalogBound c) {method : descriptor.Method}
    (hm : method ∈ c.methods.val) {w : guards.Writer}
    (hw : method.writer = some w) : WriterGuardBound w := by
  have hm' := (h.2 method hm).2
  rw [hw] at hm'
  exact hm'

theorem operationRoom_of_budget {method : descriptor.Method}
    (h : MethodOperationBudget method) : MethodOperationRoom method := by
  unfold MethodOperationBudget at h
  change method.requirements.val.length +
      (match method.writer with
       | some w => 2 * ServerCapacity.shapeMemberCount w.shape
       | none => 0) ≤ 1073741824 at h
  unfold MethodOperationRoom
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  have hhalf : 18446744073709551616 / 2 = 9223372036854775808 := rfl
  rw [hsize, hhalf]
  omega

/-- Conversion to the current `ServerCapacity.CatalogBound`.  The only
    premise beyond `StructuralCatalogBound` is the operation-count budget
    forced by the existing `ServerCapacity.MethodBound` shape (equivalently,
    a runtime-memory premise could be used if `ServerCapacity` changed its
    count bound to `MethodOperationRoom` / `UScalarTy.Usize.size`). -/
theorem catalogBound_of_structural {c : descriptor.Catalog}
    (hstruct : StructuralCatalogBound c) :
    ServerCapacity.CatalogBound c := by
  refine ⟨hstruct.1, ?_⟩
  intro method hm
  have hs := hstruct.2 method hm
  refine ⟨hs.1, ?_⟩
  cases hw : method.writer with
  | none => simp
  | some w =>
    exact writerGuardBound_fields (by
      have h := hs.2
      rw [hw] at h
      exact h)

theorem catalogBound_of_structural_and_budget {c : descriptor.Catalog}
    (hstruct : StructuralCatalogBound c)
    (_hbudget : CatalogOperationBudget c) :
    ServerCapacity.CatalogBound c :=
  catalogBound_of_structural hstruct

theorem catalogRoom_of_operationRoom {c : descriptor.Catalog}
    (hroom : CatalogOperationRoom c) :
    ServerCapacity.CatalogRoom c := by
  intro method hm
  have hM : MethodOperationRoom method := hroom method hm
  dsimp only [MethodOperationRoom] at hM
  unfold ServerCapacity.MethodRoom
  cases hw : method.writer <;> simp only [hw] at hM ⊢ <;> omega

/-- `geometry.service_name` returns `true` only for text at most 253 bytes:
    the generated function rejects longer input before entering its scan. -/
theorem service_name_true_length {value : name.Text}
    (h : descriptor.geometry.service_name value = .ok true) :
    value.val.length ≤ 253 := by
  by_cases bound : value.val.length ≤ 253
  · exact bound
  · have over : (⟨253, by decide⟩ : Std.Usize) < Slice.len value := by
      change 253 < value.val.length
      omega
    simp [descriptor.geometry.service_name, name.Text.as_bytes, over] at h

theorem permission_for_key_bound {authz : descriptor.field_guards.FieldAuthz}
    {resource : descriptor.Resource} {permission : descriptor.Permission}
    (room : resource.plural.val.length + 1 + authz.operation.val.length <
      UScalarTy.Usize.size)
    (h : descriptor.field_guards.permission_for authz resource = .ok (.Ok permission)) :
    permission.key.val.length ≤
      resource.plural.val.length + 1 + authz.operation.val.length := by
  unfold descriptor.field_guards.permission_for at h
  simp only [AuthzProof.textIsEmpty, bind_ok] at h
  by_cases empty : resource.plural.val = []
  · simp [empty] at h
  · simp only [empty, decide_false, Bool.false_eq_true, ite_false] at h
    cases hq : name.Text.qualified resource.plural authz.operation with
    | fail e => simp [hq] at h
    | exhausted => simp [hq] at h
    | ok key =>
      simp only [hq, bind_ok, AuthzProof.textClone] at h
      injection h with inner
      injection inner with same
      have hkey : permission.key = key := congrArg descriptor.Permission.key same.symm
      rw [hkey]
      exact qualified_length_le room hq

theorem read_optional_body_ok_service
    (message resource_type : name.Text) (parts : alloc.vec.Vec name.Text)
    (plural name_field : name.Text) (iter : core.slice.iter.Iter name.Text)
    (patterns : alloc.vec.Vec domain.Pattern) (t : name.Text)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
      parts (⟨0, by decide⟩ : Std.Usize) = .ok t)
    (r : descriptor.Resource)
    (h : descriptor.geometry.Resource.read_optional_loop0.body message resource_type
      parts plural name_field iter patterns = .ok (.done (.Ok r))) :
    r.service = t ∧ r.plural = plural := by
  cases iter with
  | mk remaining =>
    cases remaining with
    | nil =>
      cases h1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
          parts (⟨1, by decide⟩ : Std.Usize) with
      | fail e => simp [descriptor.geometry.Resource.read_optional_loop0.body,
          core.slice.iter.IteratorSliceIter.next, bind_ok, AuthzProof.textClone,
          hindex, h1] at h
      | exhausted => simp [descriptor.geometry.Resource.read_optional_loop0.body,
          core.slice.iter.IteratorSliceIter.next, bind_ok, AuthzProof.textClone,
          hindex, h1] at h
      | ok noun =>
        simp only [descriptor.geometry.Resource.read_optional_loop0.body,
          core.slice.iter.IteratorSliceIter.next, bind_ok, AuthzProof.textClone,
          hindex, h1, AuthzProof.textIsEmpty] at h
        split at h
        · simp only [name.Text.Insts.CoreConvertFromShared0Str.from] at h
          injection h with inner
          injection inner with same
          injection same with recEq
          subst recEq
          simp
        · injection h with inner
          injection inner with same
          injection same with recEq
          subst recEq
          simp
    | cons text rest =>
      simp only [descriptor.geometry.Resource.read_optional_loop0.body,
        core.slice.iter.IteratorSliceIter.next, bind_ok] at h
      cases hp : descriptor.geometry.Pattern.parse text with
      | fail e => simp [hp] at h
      | exhausted => simp [hp] at h
      | ok parsed =>
        cases parsed with
        | Err e => simp [hp, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok pat =>
          simp only [hp, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
          cases hc : descriptor.geometry.check_pattern patterns pat with
          | fail e => simp [alloc.vec.Vec.deref, hc] at h
          | exhausted => simp [alloc.vec.Vec.deref, hc] at h
          | ok checked =>
            cases checked with
            | Err e => simp [alloc.vec.Vec.deref, hc,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
            | Ok _unit =>
              simp only [alloc.vec.Vec.deref, hc, bind_ok] at h
              cases hpats : alloc.vec.Vec.push patterns pat with
              | fail e => simp [hpats] at h
              | exhausted => simp [hpats] at h
              | ok next => simp [hpats] at h

private theorem iterate_ok_prop {State : Type}
    {body : State → Result (ControlFlow State
      (core.result.Result descriptor.Resource descriptor.RegistrationError))}
    (P : descriptor.Resource → Prop)
    (hdone : ∀ (s : State) (r : descriptor.Resource),
      body s = .ok (.done (.Ok r)) → P r) :
    ∀ (k : Nat) (s : State) (r : descriptor.Resource),
      iterate body k s = .ok (.Ok r) → P r := by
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

private theorem loop_state_ok_prop
    (body : core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Pattern →
      Result (ControlFlow (core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Pattern)
        (core.result.Result descriptor.Resource descriptor.RegistrationError)))
    (P : descriptor.Resource → Prop)
    (hdone : ∀ (s : core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Pattern)
      (r : descriptor.Resource), body s = .ok (.done (.Ok r)) → P r)
    (steps : Nat) (start : core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Pattern)
    (r : descriptor.Resource)
    (h : iterate body steps start = .ok (.Ok r)) : P r :=
  iterate_ok_prop (body := body) P hdone steps start r h

private theorem read_optional_loop0_service
    (iter : core.slice.iter.Iter name.Text) (message resource_type : name.Text)
    (parts : alloc.vec.Vec name.Text) (plural name_field : name.Text)
    (patterns : alloc.vec.Vec domain.Pattern) (t : name.Text)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
      parts (⟨0, by decide⟩ : Std.Usize) = .ok t)
    (r : descriptor.Resource)
    (h : descriptor.geometry.Resource.read_optional_loop0 iter message resource_type
      parts plural name_field patterns = .ok (.Ok r)) :
    r.service = t ∧ r.plural = plural := by
  unfold descriptor.geometry.Resource.read_optional_loop0 at h
  unfold Aeneas.Bounded.loop at h
  refine loop_state_ok_prop _ (fun r => r.service = t ∧ r.plural = plural) ?_ _ _ _ h
  intro s res hs
  obtain ⟨it, pats⟩ := s
  exact read_optional_body_ok_service message resource_type parts plural name_field
    it pats t hindex res hs

private theorem read_optional_loop1_service
    (iter : core.slice.iter.Iter name.Text) (message resource_type : name.Text)
    (parts : alloc.vec.Vec name.Text) (plural name_field : name.Text)
    (patterns : alloc.vec.Vec domain.Pattern) (t : name.Text)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
      parts (⟨0, by decide⟩ : Std.Usize) = .ok t)
    (r : descriptor.Resource)
    (h : descriptor.geometry.Resource.read_optional_loop1 iter message resource_type
      parts plural name_field patterns = .ok (.Ok r)) :
    r.service = t ∧ r.plural = plural := by
  unfold descriptor.geometry.Resource.read_optional_loop1 at h
  unfold Aeneas.Bounded.loop at h
  refine loop_state_ok_prop _ (fun r => r.service = t ∧ r.plural = plural) ?_ _ _ _ h
  intro s res hs
  obtain ⟨it, pats⟩ := s
  exact read_optional_body_ok_service message resource_type parts plural name_field
    it pats t hindex res hs

private theorem read_optional_loop2_service
    (iter : core.slice.iter.Iter name.Text) (message resource_type : name.Text)
    (parts : alloc.vec.Vec name.Text) (plural name_field : name.Text)
    (patterns : alloc.vec.Vec domain.Pattern) (t : name.Text)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
      parts (⟨0, by decide⟩ : Std.Usize) = .ok t)
    (r : descriptor.Resource)
    (h : descriptor.geometry.Resource.read_optional_loop2 iter message resource_type
      parts plural name_field patterns = .ok (.Ok r)) :
    r.service = t ∧ r.plural = plural := by
  unfold descriptor.geometry.Resource.read_optional_loop2 at h
  unfold Aeneas.Bounded.loop at h
  refine loop_state_ok_prop _ (fun r => r.service = t ∧ r.plural = plural) ?_ _ _ _ h
  intro s res hs
  obtain ⟨it, pats⟩ := s
  exact read_optional_body_ok_service message resource_type parts plural name_field
    it pats t hindex res hs

private theorem read_optional_loop3_service
    (iter : core.slice.iter.Iter name.Text) (message resource_type : name.Text)
    (parts : alloc.vec.Vec name.Text) (plural name_field : name.Text)
    (patterns : alloc.vec.Vec domain.Pattern) (t : name.Text)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
      parts (⟨0, by decide⟩ : Std.Usize) = .ok t)
    (r : descriptor.Resource)
    (h : descriptor.geometry.Resource.read_optional_loop3 iter message resource_type
      parts plural name_field patterns = .ok (.Ok r)) :
    r.service = t ∧ r.plural = plural := by
  unfold descriptor.geometry.Resource.read_optional_loop3 at h
  unfold Aeneas.Bounded.loop at h
  refine loop_state_ok_prop _ (fun r => r.service = t ∧ r.plural = plural) ?_ _ _ _ h
  intro s res hs
  obtain ⟨it, pats⟩ := s
  exact read_optional_body_ok_service message resource_type parts plural name_field
    it pats t hindex res hs

private theorem read_optional_tail_ok
    (option : descriptor.record.Record)
    (runLoop : name.Text → alloc.vec.Vec name.Text →
      Result (core.result.Result descriptor.Resource descriptor.RegistrationError))
    (P : descriptor.Resource → Prop)
    (hloop : ∀ val2 val3 r,
      runLoop val2 val3 = .ok (.Ok r) → P r)
    (r : descriptor.Resource)
    (h : (do
      let r2 ← option.string (⟨3, by decide⟩ : Std.U32)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 => do
        let count ← option.count_bytes (⟨2, by decide⟩ : Std.U32)
        if count = (⟨0, by decide⟩ : Std.Usize) then
          Result.ok (core.result.Result.Err descriptor.RegistrationError.InvalidPattern)
        else
          if count > (⟨64, by decide⟩ : Std.Usize) then
            Result.ok (core.result.Result.Err descriptor.RegistrationError.TooManyPatterns)
          else do
            let r3 ← option.strings (⟨2, by decide⟩ : Std.U32)
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              runLoop val2 val3
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                descriptor.Resource (core.convert.FromSame descriptor.RegistrationError) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          descriptor.Resource (core.convert.FromSame descriptor.RegistrationError) residual) =
        .ok (.Ok r)) :
    P r := by
  cases hr2 : option.string (⟨3, by decide⟩ : Std.U32) with
  | fail e => simp [hr2] at h
  | exhausted => simp [hr2] at h
  | ok answer2 =>
    cases answer2 with
    | Err e =>
      simp [hr2, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val2 =>
      simp only [hr2, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      cases hcount : option.count_bytes (⟨2, by decide⟩ : Std.U32) with
      | fail e => simp [hcount] at h
      | exhausted => simp [hcount] at h
      | ok count =>
        simp only [hcount, bind_ok] at h
        by_cases zero : count = (⟨0, by decide⟩ : Std.Usize)
        · simp [zero] at h
        · simp only [zero, ite_false] at h
          by_cases many : count > (⟨64, by decide⟩ : Std.Usize)
          · simp [many] at h
          · simp only [many, ite_false] at h
            cases hr3 : option.strings (⟨2, by decide⟩ : Std.U32) with
            | fail e => simp [hr3] at h
            | exhausted => simp [hr3] at h
            | ok answer3 =>
              cases answer3 with
              | Err e =>
                simp [hr3,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at h
              | Ok val3 =>
                simp only [hr3, bind_ok] at h
                exact hloop val2 val3 r h

theorem resource_service_bound {message : name.Text} {option : descriptor.record.Record}
    {require_plural : Bool} {resource : descriptor.Resource}
    (h : descriptor.geometry.Resource.read_optional message option require_plural =
      .ok (.Ok resource)) :
    resource.service.val.length ≤ 253 := by
  unfold descriptor.geometry.Resource.read_optional at h
  cases hstr : descriptor.record.Record.string option (⟨1, by decide⟩ : Std.U32) with
  | fail e => simp [hstr] at h
  | exhausted => simp [hstr] at h
  | ok answer =>
    cases answer with
    | Err e => simp [hstr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [hstr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      cases hparts : name.Text.parts val with
      | fail e => simp [hparts] at h
      | exhausted => simp [hparts] at h
      | ok parts =>
        simp only [hparts, bind_ok] at h
        by_cases hlen : (parts.len != (⟨2, by decide⟩ : Std.Usize)) = true
        · simp [hlen] at h
        · simp only [hlen, Bool.false_eq_true, ite_false] at h
          cases hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
              parts (⟨0, by decide⟩ : Std.Usize) with
          | fail e => simp [hidx0] at h
          | exhausted => simp [hidx0] at h
          | ok t =>
            simp only [hidx0, bind_ok] at h
            cases hsvc : descriptor.geometry.service_name t with
            | fail e => simp [hsvc] at h
            | exhausted => simp [hsvc] at h
            | ok b =>
              cases b with
              | false => simp [hsvc] at h
              | true =>
                simp only [hsvc, bind_ok] at h
                cases hidx1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
                    parts (⟨1, by decide⟩ : Std.Usize) with
                | fail e => simp [hidx1] at h
                | exhausted => simp [hidx1] at h
                | ok t1 =>
                  simp only [hidx1, bind_ok] at h
                  simp only [name.Text.as_bytes, alloc.vec.Vec.deref, bind_ok] at h
                  cases htn : descriptor.geometry.type_noun t1 with
                  | fail e => simp [htn] at h
                  | exhausted => simp [htn] at h
                  | ok b1 =>
                    cases b1 with
                    | false => simp [htn] at h
                    | true =>
                      simp only [htn, bind_ok] at h
                      cases hopt5 : option.string (⟨5, by decide⟩ : Std.U32) with
                      | fail e => simp [hopt5] at h
                      | exhausted => simp [hopt5] at h
                      | ok ans5 =>
                        cases ans5 with
                        | Err e => simp [hopt5,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at h
                        | Ok val1 =>
                          simp only [hopt5, bind_ok] at h
                          simp only [ite_true] at h
                          cases require_plural with
                          | false =>
                            simp only [Bool.false_eq_true, ite_false] at h
                            cases hb2 : name.Text.is_empty val1 with
                            | fail e => simp [hb2] at h
                            | exhausted => simp [hb2] at h
                            | ok b2 =>
                              cases b2 with
                              | true =>
                                simp only [hb2, bind_ok, ite_true] at h
                                have hs := read_optional_tail_ok
                                  (option := option)
                                  (runLoop := fun val2 val3 =>
                                    descriptor.geometry.Resource.read_optional_loop2
                                      ⟨val3.val⟩ message val parts val1 val2
                                      (alloc.vec.Vec.new domain.Pattern))
                                  (P := fun r => r.service = t) (by
                                    intro val2 val3 r hr
                                    exact (read_optional_loop2_service ⟨val3.val⟩ message val
                                      parts val1 val2 (alloc.vec.Vec.new domain.Pattern)
                                      t hidx0 r hr).1)
                                  resource h
                                rw [hs]
                                exact service_name_true_length hsvc
                              | false =>
                                simp only [hb2, bind_ok, Bool.false_eq_true, ite_false] at h
                                cases hlc : descriptor.geometry.lower_camel val1 with
                                | fail e => simp [hlc] at h
                                | exhausted => simp [hlc] at h
                                | ok b3 =>
                                  cases b3 with
                                  | false => simp [hlc] at h
                                  | true =>
                                    simp only [hlc, bind_ok, ite_true] at h
                                    cases hlift : Aeneas.Bounded.lift
                                        (Array.to_slice
                                          (Array.make (⟨7, by decide⟩ : Std.Usize) [
                                            (⟨115, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8),
                                            (⟨114, by decide⟩ : Std.U8),
                                            (⟨118, by decide⟩ : Std.U8),
                                            (⟨105, by decide⟩ : Std.U8),
                                            (⟨99, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8)])) with
                                    | fail e => simp [hlift] at h
                                    | exhausted => simp [hlift] at h
                                    | ok s1 =>
                                      simp only [hlift, bind_ok] at h
                                      cases his : name.Text.is val1 s1 with
                                      | fail e => simp [his] at h
                                      | exhausted => simp [his] at h
                                      | ok b4 =>
                                        cases b4 with
                                        | true => simp [his] at h
                                        | false =>
                                          simp only [his, bind_ok,
                                            Bool.false_eq_true, ite_false] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop3
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.service = t) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop3_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).1)
                                            resource h
                                          rw [hs]
                                          exact service_name_true_length hsvc
                          | true =>
                            simp only [ite_true] at h
                            cases hlc : descriptor.geometry.lower_camel val1 with
                            | fail e => simp [hlc] at h
                            | exhausted => simp [hlc] at h
                            | ok b2 =>
                              cases b2 with
                              | false => simp [hlc] at h
                              | true =>
                                simp only [hlc, bind_ok, ite_true] at h
                                cases hlift : Aeneas.Bounded.lift (Array.to_slice
                                          (Array.make (⟨7, by decide⟩ : Std.Usize) [
                                            (⟨115, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8),
                                            (⟨114, by decide⟩ : Std.U8),
                                            (⟨118, by decide⟩ : Std.U8),
                                            (⟨105, by decide⟩ : Std.U8),
                                            (⟨99, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8)])) with
                                | fail e => simp [hlift] at h
                                | exhausted => simp [hlift] at h
                                | ok s1 =>
                                  simp only [hlift, bind_ok] at h
                                  cases his : name.Text.is val1 s1 with
                                  | fail e => simp [his] at h
                                  | exhausted => simp [his] at h
                                  | ok b3 =>
                                    cases b3 with
                                    | true => simp [his] at h
                                    | false =>
                                      simp only [his, bind_ok,
                                        Bool.false_eq_true, ite_false] at h
                                      cases hb4 : name.Text.is_empty val1 with
                                      | fail e => simp [hb4] at h
                                      | exhausted => simp [hb4] at h
                                      | ok b4 =>
                                        cases b4 with
                                        | true =>
                                          simp only [hb4, bind_ok, ite_true] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop0
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.service = t) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop0_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).1)
                                            resource h
                                          rw [hs]
                                          exact service_name_true_length hsvc
                                        | false =>
                                          simp only [hb4, bind_ok,
                                            Bool.false_eq_true, ite_false] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop1
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.service = t) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop1_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).1)
                                            resource h
                                          rw [hs]
                                          exact service_name_true_length hsvc


theorem resource_plural_bound {message : name.Text} {option : descriptor.record.Record}
    {require_plural : Bool} {resource : descriptor.Resource} {L : Nat}
    (hb : RecordBounded L option)
    (h : descriptor.geometry.Resource.read_optional message option require_plural =
      .ok (.Ok resource)) :
    resource.plural.val.length ≤ L := by
  unfold descriptor.geometry.Resource.read_optional at h
  cases hstr : descriptor.record.Record.string option (⟨1, by decide⟩ : Std.U32) with
  | fail e => simp [hstr] at h
  | exhausted => simp [hstr] at h
  | ok answer =>
    cases answer with
    | Err e => simp [hstr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [hstr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      cases hparts : name.Text.parts val with
      | fail e => simp [hparts] at h
      | exhausted => simp [hparts] at h
      | ok parts =>
        simp only [hparts, bind_ok] at h
        by_cases hlen : (parts.len != (⟨2, by decide⟩ : Std.Usize)) = true
        · simp [hlen] at h
        · simp only [hlen, Bool.false_eq_true, ite_false] at h
          cases hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
              parts (⟨0, by decide⟩ : Std.Usize) with
          | fail e => simp [hidx0] at h
          | exhausted => simp [hidx0] at h
          | ok t =>
            simp only [hidx0, bind_ok] at h
            cases hsvc : descriptor.geometry.service_name t with
            | fail e => simp [hsvc] at h
            | exhausted => simp [hsvc] at h
            | ok b =>
              cases b with
              | false => simp [hsvc] at h
              | true =>
                simp only [hsvc, bind_ok] at h
                cases hidx1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name.Text)
                    parts (⟨1, by decide⟩ : Std.Usize) with
                | fail e => simp [hidx1] at h
                | exhausted => simp [hidx1] at h
                | ok t1 =>
                  simp only [hidx1, bind_ok] at h
                  simp only [name.Text.as_bytes, alloc.vec.Vec.deref, bind_ok] at h
                  cases htn : descriptor.geometry.type_noun t1 with
                  | fail e => simp [htn] at h
                  | exhausted => simp [htn] at h
                  | ok b1 =>
                    cases b1 with
                    | false => simp [htn] at h
                    | true =>
                      simp only [htn, bind_ok] at h
                      cases hopt5 : option.string (⟨5, by decide⟩ : Std.U32) with
                      | fail e => simp [hopt5] at h
                      | exhausted => simp [hopt5] at h
                      | ok ans5 =>
                        cases ans5 with
                        | Err e => simp [hopt5,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame] at h
                        | Ok val1 =>
                          simp only [hopt5, bind_ok] at h
                          have hval1Bound : val1.val.length ≤ L :=
                            record_string_bound hopt5 hb
                          simp only [ite_true] at h
                          cases require_plural with
                          | false =>
                            simp only [Bool.false_eq_true, ite_false] at h
                            cases hb2 : name.Text.is_empty val1 with
                            | fail e => simp [hb2] at h
                            | exhausted => simp [hb2] at h
                            | ok b2 =>
                              cases b2 with
                              | true =>
                                simp only [hb2, bind_ok, ite_true] at h
                                have hs := read_optional_tail_ok
                                  (option := option)
                                  (runLoop := fun val2 val3 =>
                                    descriptor.geometry.Resource.read_optional_loop2
                                      ⟨val3.val⟩ message val parts val1 val2
                                      (alloc.vec.Vec.new domain.Pattern))
                                  (P := fun r => r.plural = val1) (by
                                    intro val2 val3 r hr
                                    exact (read_optional_loop2_service ⟨val3.val⟩ message val
                                      parts val1 val2 (alloc.vec.Vec.new domain.Pattern)
                                      t hidx0 r hr).2)
                                  resource h
                                rw [hs]
                                exact hval1Bound
                              | false =>
                                simp only [hb2, bind_ok, Bool.false_eq_true, ite_false] at h
                                cases hlc : descriptor.geometry.lower_camel val1 with
                                | fail e => simp [hlc] at h
                                | exhausted => simp [hlc] at h
                                | ok b3 =>
                                  cases b3 with
                                  | false => simp [hlc] at h
                                  | true =>
                                    simp only [hlc, bind_ok, ite_true] at h
                                    cases hlift : Aeneas.Bounded.lift
                                        (Array.to_slice
                                          (Array.make (⟨7, by decide⟩ : Std.Usize) [
                                            (⟨115, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8),
                                            (⟨114, by decide⟩ : Std.U8),
                                            (⟨118, by decide⟩ : Std.U8),
                                            (⟨105, by decide⟩ : Std.U8),
                                            (⟨99, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8)])) with
                                    | fail e => simp [hlift] at h
                                    | exhausted => simp [hlift] at h
                                    | ok s1 =>
                                      simp only [hlift, bind_ok] at h
                                      cases his : name.Text.is val1 s1 with
                                      | fail e => simp [his] at h
                                      | exhausted => simp [his] at h
                                      | ok b4 =>
                                        cases b4 with
                                        | true => simp [his] at h
                                        | false =>
                                          simp only [his, bind_ok,
                                            Bool.false_eq_true, ite_false] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop3
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.plural = val1) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop3_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).2)
                                            resource h
                                          rw [hs]
                                          exact hval1Bound
                          | true =>
                            simp only [ite_true] at h
                            cases hlc : descriptor.geometry.lower_camel val1 with
                            | fail e => simp [hlc] at h
                            | exhausted => simp [hlc] at h
                            | ok b2 =>
                              cases b2 with
                              | false => simp [hlc] at h
                              | true =>
                                simp only [hlc, bind_ok, ite_true] at h
                                cases hlift : Aeneas.Bounded.lift (Array.to_slice
                                          (Array.make (⟨7, by decide⟩ : Std.Usize) [
                                            (⟨115, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8),
                                            (⟨114, by decide⟩ : Std.U8),
                                            (⟨118, by decide⟩ : Std.U8),
                                            (⟨105, by decide⟩ : Std.U8),
                                            (⟨99, by decide⟩ : Std.U8),
                                            (⟨101, by decide⟩ : Std.U8)])) with
                                | fail e => simp [hlift] at h
                                | exhausted => simp [hlift] at h
                                | ok s1 =>
                                  simp only [hlift, bind_ok] at h
                                  cases his : name.Text.is val1 s1 with
                                  | fail e => simp [his] at h
                                  | exhausted => simp [his] at h
                                  | ok b3 =>
                                    cases b3 with
                                    | true => simp [his] at h
                                    | false =>
                                      simp only [his, bind_ok,
                                        Bool.false_eq_true, ite_false] at h
                                      cases hb4 : name.Text.is_empty val1 with
                                      | fail e => simp [hb4] at h
                                      | exhausted => simp [hb4] at h
                                      | ok b4 =>
                                        cases b4 with
                                        | true =>
                                          simp only [hb4, bind_ok, ite_true] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop0
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.plural = val1) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop0_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).2)
                                            resource h
                                          rw [hs]
                                          exact hval1Bound
                                        | false =>
                                          simp only [hb4, bind_ok,
                                            Bool.false_eq_true, ite_false] at h
                                          have hs := read_optional_tail_ok
                                            (option := option)
                                            (runLoop := fun val2 val3 =>
                                              descriptor.geometry.Resource.read_optional_loop1
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern))
                                            (P := fun r => r.plural = val1) (by
                                              intro val2 val3 r hr
                                              exact (read_optional_loop1_service
                                                ⟨val3.val⟩ message val parts val1 val2
                                                (alloc.vec.Vec.new domain.Pattern)
                                                t hidx0 r hr).2)
                                            resource h
                                          rw [hs]
                                          exact hval1Bound

theorem resource_read_service_bound {message : name.Text} {option : descriptor.record.Record}
    {resource : descriptor.Resource}
    (h : descriptor.geometry.Resource.read message option = .ok (.Ok resource)) :
    resource.service.val.length ≤ 253 := by
  exact resource_service_bound h

theorem resource_read_plural_bound {message : name.Text} {option : descriptor.record.Record}
    {resource : descriptor.Resource} {L : Nat} (hb : RecordBounded L option)
    (h : descriptor.geometry.Resource.read message option = .ok (.Ok resource)) :
    resource.plural.val.length ≤ L := by
  exact resource_plural_bound hb h

/-- Any successful descriptor-record parse respects the descriptor frame cap,
    because `Record.parse` delegates to `wire.decode _ .Descriptor`. -/
theorem resource_read_key_inputs_bound {message : name.Text}
    {option : descriptor.record.Record} {resource : descriptor.Resource} {L : Nat}
    (hb : RecordBounded L option)
    (h : descriptor.geometry.Resource.read message option = .ok (.Ok resource)) :
    resource.service.val.length ≤ 253 ∧ resource.plural.val.length ≤ L :=
  ⟨resource_read_service_bound h, resource_read_plural_bound hb h⟩

theorem qualified_length_le_flowBound {a b out : name.Text} {L : Nat}
    (ha : a.val.length ≤ L) (hb : b.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (h : name.Text.qualified a b = .ok out) :
    out.val.length ≤ flowBound := by
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  have room : a.val.length + 1 + b.val.length < UScalarTy.Usize.size := by
    rw [hsize]
    have hfb : flowBound = 1073741824 := rfl
    omega
  have hlen := qualified_length_le room h
  have hfb : flowBound = 1073741824 := rfl
  omega

theorem permission_for_key_bound_flowBound {authz : descriptor.field_guards.FieldAuthz}
    {resource : descriptor.Resource} {permission : descriptor.Permission} {L : Nat}
    (hplural : resource.plural.val.length ≤ L)
    (hoperation : authz.operation.val.length ≤ L)
    (hL : 2 * L + 1 ≤ flowBound)
    (h : descriptor.field_guards.permission_for authz resource = .ok (.Ok permission)) :
    permission.key.val.length ≤ flowBound := by
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  have hfb : flowBound = 1073741824 := rfl
  have room : resource.plural.val.length + 1 + authz.operation.val.length <
      UScalarTy.Usize.size := by
    rw [hsize]; omega
  have hlen := permission_for_key_bound room h
  omega

end AuthzProof.CatalogSize
