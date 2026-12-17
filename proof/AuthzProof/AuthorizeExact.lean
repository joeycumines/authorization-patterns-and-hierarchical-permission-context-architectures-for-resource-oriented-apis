module
public import AuthzProof.ServerComposition
public import AuthzProof.Rpc

/-! Necessity and sufficiency of the generated server authorization branch
    matrix.  The predicates below describe authority, refusal fields, read
    demands and batch outcomes independently of the generated control flow;
    the proofs relate the unedited generated functions to those predicates
    using the exact helper laws established in the supporting modules. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace AuthzProof.AuthorizeExact

open AuthzProof
open AuthzProof.ServerHelpers
open AuthzProof.DescriptorHelpers
open AuthzProof.ServerScans
open AuthzProof.CheckPreview
open AuthzProof.Denial
open AuthzProof.ReadFinish
open AuthzProof.BatchGate
open AuthzProof.BatchEffects
open AuthzProof.ServerComposition
open AuthzProof.ServerFlow

-- Basic independent predicates.

def AliasesValid (catalog : descriptor.Catalog) (aliases : Slice alias.Alias) : Prop :=
  ∀ a ∈ aliases.val, AuthzProof.Alias.ValidAlias catalog a

theorem valid_for_catalog_true_iff (catalog : descriptor.Catalog)
    (aliases : Slice alias.Alias) :
    alias.valid_for_catalog catalog aliases = .ok true ↔
      AliasesValid catalog aliases := by
  obtain ⟨b, hb, hiff⟩ := AuthzProof.Alias.valid_for_catalog_iff catalog aliases
  constructor
  · intro h
    have heq : Result.ok b = Result.ok true := hb.symm.trans h
    injection heq with hbt
    exact hiff.mp hbt
  · intro h
    have hbt : b = true := hiff.mpr h
    rw [hb, hbt]

theorem valid_for_catalog_false_iff (catalog : descriptor.Catalog)
    (aliases : Slice alias.Alias) :
    alias.valid_for_catalog catalog aliases = .ok false ↔
      ¬ AliasesValid catalog aliases := by
  obtain ⟨b, hb, hiff⟩ := AuthzProof.Alias.valid_for_catalog_iff catalog aliases
  constructor
  · intro h hvalid
    have heq : Result.ok b = Result.ok false := hb.symm.trans h
    injection heq with hbf
    rw [hbf] at hiff
    exact Bool.noConfusion (hiff.mpr hvalid)
  · intro h
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true => exact False.elim (h (hiff.mp rfl))
    rw [hb, hbf]

def RpcMatches (rpc : name.Text) (method : descriptor.Method) : Prop :=
  method.rpc.val = rpc.val

def RpcAbsent (catalog : descriptor.Catalog) (rpc : name.Text) : Prop :=
  ∀ method ∈ catalog.methods.val, ¬ method.rpc.val = rpc.val

def RpcFirst (catalog : descriptor.Catalog) (rpc : name.Text)
    (method : descriptor.Method) : Prop :=
  Scan.First (fun m => m.rpc.val = rpc.val) catalog.methods.val method

theorem lookup_none_iff (catalog : descriptor.Catalog) (rpc : name.Text) :
    descriptor.Catalog.lookup catalog rpc = .ok none ↔
      RpcAbsent catalog rpc := by
  obtain ⟨result, hres, hspec⟩ := AuthzProof.Lookup.rpc catalog rpc
  constructor
  · intro h
    have hnone : result = none := by
      have heq : Result.ok result = Result.ok (none : Option descriptor.Method) :=
        hres.symm.trans h
      injection heq
    subst hnone
    exact hspec
  · intro h
    have hspecNone : Scan.Lookup (fun m => m.rpc.val = rpc.val) catalog.methods.val
        (none : Option descriptor.Method) := by
      intro method hm
      exact h method hm
    have hresult : result = none := hspec.unique hspecNone
    rw [hres, hresult]

theorem lookup_some_iff (catalog : descriptor.Catalog) (rpc : name.Text)
    (method : descriptor.Method) :
    descriptor.Catalog.lookup catalog rpc = .ok (some method) ↔
      RpcFirst catalog rpc method := by
  obtain ⟨result, hres, hspec⟩ := AuthzProof.Lookup.rpc catalog rpc
  constructor
  · intro h
    have hsome : result = some method := by
      have heq : Result.ok result = Result.ok (some method) := hres.symm.trans h
      injection heq
    subst hsome
    exact hspec
  · intro h
    have hspecSome : Scan.Lookup (fun m => m.rpc.val = rpc.val)
        catalog.methods.val (some method) := h
    have hresult : result = some method := hspec.unique hspecSome
    rw [hres, hresult]

def ContainsText (values : Slice name.Text) (key : name.Text) : Prop :=
  ∃ x ∈ values.val, x = key

theorem contains_text_iff (values : Slice name.Text) (key : name.Text) :
    ∃ b, server.contains values key = .ok b ∧ (b = true ↔ ContainsText values key) := by
  obtain ⟨b, hb, hiff⟩ := contains_exact values key
  exact ⟨b, hb, by simpa [ContainsText] using hiff⟩

def ContainsRpc (method : descriptor.Method) (values : Slice name.Text) : Prop :=
  method.rpc ∈ values.val ∨
    ∃ t, server.rpc_short method.rpc = .ok t ∧ t ∈ values.val

theorem contains_rpc_iff (method : descriptor.Method) (values : Slice name.Text) :
    ∃ b, server.contains_rpc method values = .ok b ∧
      (b = true ↔ ContainsRpc method values) :=
  AuthzProof.Rpc.contains_rpc_exact method values

-- Status field specifications.

def DeniedFields (domain key resource : name.Text) (st : server.Status) : Prop :=
  st.code = .PermissionDenied ∧ st.reason = reasonText ∧
    st.domain = domain ∧ st.permission = key ∧ st.resource = resource ∧
    ((resource.val = [] ∧
        st.message.val = permPrefix.val ++ key.val ++ deniedSuffix.val) ∨
      (resource.val ≠ [] ∧
        st.message.val = permPrefix.val ++ key.val ++
          resourceSep.bytes.val ++ resource.val ++ resourceTail.val))

def DeniedByText (domain key supplied : name.Text) (st : server.Status) : Prop :=
  ∃ resource, DeniedFields domain key resource st ∧
    name.Text.diagnostic supplied = .ok resource ∧
    resource.val.length ≤ supplied.val.length * 2

def FixedFields (code : server.Code) (reason message domain : name.Text)
    (st : server.Status) : Prop :=
  st.code = code ∧ st.message = message ∧ st.reason = reason ∧
    st.domain = domain ∧ st.permission = ServerFlow.emptyText ∧ st.resource = ServerFlow.emptyText

def InvalidArgumentFields (domain : name.Text) (st : server.Status) : Prop :=
  FixedFields .InvalidArgument
    (Str.ofBytes [73,78,86,65,76,73,68,95,65,82,71,85,77,69,78,84]).bytes
    (Str.ofBytes [73,110,118,97,108,105,100,32,97,114,103,117,109,101,110,116,46]).bytes
    domain st

def AbortedFields (domain : name.Text) (st : server.Status) : Prop :=
  FixedFields .Aborted
    (Str.ofBytes [65,66,79,82,84,69,68]).bytes
    (Str.ofBytes [79,112,101,114,97,116,105,111,110,32,97,98,111,114,116,101,100,46]).bytes
    domain st

def UnimplementedFields (domain : name.Text) (st : server.Status) : Prop :=
  FixedFields .Unimplemented
    (Str.ofBytes [85,78,73,77,80,76,69,77,69,78,84,69,68]).bytes
    (Str.ofBytes [77,101,116,104,111,100,32,110,111,116,32,105,109,112,108,101,109,101,110,116,101,100,46]).bytes
    domain st

def UnavailableFields (domain : name.Text) (st : server.Status) : Prop :=
  st = AuthzProof.Handler.unavailable domain

theorem unimplemented_eq_status (domain : name.Text) :
    server.Status.unimplemented domain =
      .ok ⟨.Unimplemented,
        (Str.ofBytes [77,101,116,104,111,100,32,110,111,116,32,105,109,112,108,101,109,101,110,116,101,100,46]).bytes,
        (Str.ofBytes [85,78,73,77,80,76,69,77,69,78,84,69,68]).bytes,
        domain, ServerFlow.emptyText, ServerFlow.emptyText⟩ := by
  rw [AuthzProof.ServerLaws.unimplemented_exact]
  rfl

theorem aborted_eq_status (domain : name.Text) :
    server.Status.aborted domain =
      .ok ⟨.Aborted,
        (Str.ofBytes [79,112,101,114,97,116,105,111,110,32,97,98,111,114,116,101,100,46]).bytes,
        (Str.ofBytes [65,66,79,82,84,69,68]).bytes,
        domain, ServerFlow.emptyText, ServerFlow.emptyText⟩ := by
  rw [AuthzProof.ServerLaws.aborted_exact]
  rfl

theorem fault_eq_status (domain : name.Text) :
    server.Status.fault domain = .ok (AuthzProof.Handler.unavailable domain) :=
  AuthzProof.Handler.fault domain

theorem denied_diagnostic_total_full (domain key resource : name.Text)
    (hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + resource.val.length +
      resourceTail.val.length < UScalarTy.Usize.size) :
    ∃ st, server.Status.denied_diagnostic domain key resource = .ok st ∧
      DeniedFields domain key resource st := by
  by_cases hemp : resource.val = []
  · have hlenD : deniedSuffix.val.length = 43 := rfl
    have hlenSep : resourceSep.bytes.val.length = 22 := rfl
    have hlenTail : resourceTail.val.length = 26 := rfl
    have roomE : permPrefix.val.length + key.val.length +
        deniedSuffix.val.length < UScalarTy.Usize.size := by
      omega
    have hden := denied_diagnostic_empty domain key resource hemp roomE
    let msg : name.Text := ⟨permPrefix.val ++ key.val ++ deniedSuffix.val, by
      simp only [List.length_append] at roomE ⊢; omega⟩
    let st : server.Status := ⟨.PermissionDenied, msg, reasonText, domain, key, resource⟩
    refine ⟨st, hden, ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, Or.inl ⟨hemp, rfl⟩⟩
  · have hden := denied_diagnostic_nonempty domain key resource hemp hroom
    let msg : name.Text :=
      ⟨permPrefix.val ++ key.val ++ resourceSep.bytes.val ++ resource.val ++
          resourceTail.val, by
        simp only [List.length_append] at hroom ⊢; omega⟩
    let st : server.Status := ⟨.PermissionDenied, msg, reasonText, domain, key, resource⟩
    refine ⟨st, hden, ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hemp, rfl⟩⟩

theorem denied_eq_iff_fields (domain key supplied : name.Text) (st : server.Status)
    (hdiag : supplied.val.length * 2 + 2 < UScalarTy.Usize.size)
    (hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + supplied.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size) :
    server.Status.denied domain key supplied = .ok st ↔
      DeniedByText domain key supplied st := by
  constructor
  · intro h
    obtain ⟨st0, resource, hden, hcode, hreason, hdomain, hperm, hres,
      hdiagEq, hlen⟩ := denied_total domain key supplied hdiag hroom
    obtain ⟨stD, hdiagDen, hfieldsD⟩ :=
      denied_diagnostic_total_full domain key resource (by
        have : resource.val.length ≤ supplied.val.length * 2 := hlen
        omega)
    have hdiagEq' : name.Text.diagnostic supplied = .ok resource := hdiagEq
    have hden' : server.Status.denied_diagnostic domain key resource = .ok st := by
      simp only [server.Status.denied, hdiagEq', bind_ok] at h
      exact h
    have heq : Result.ok st = Result.ok stD := hden'.symm.trans hdiagDen
    injection heq with hst
    subst hst
    exact ⟨resource, hfieldsD, hdiagEq, hlen⟩
  · rintro ⟨resource, hfields, hdiagEq, hlen⟩
    obtain ⟨stD, hdenD, hfieldsD⟩ :=
      denied_diagnostic_total_full domain key resource (by
        have : resource.val.length ≤ supplied.val.length * 2 := hlen
        omega)
    have hst : st = stD := by
      cases st with
      | mk code message reason domain' permission resource' =>
        cases stD with
        | mk code' message' reason' domain'' permission' resource'' =>
          simp only [DeniedFields] at hfields hfieldsD
          rcases hfields with ⟨hc, hr, hd, hp, hres, hmsg⟩
          rcases hfieldsD with ⟨hc', hr', hd', hp', hres'', hmsg'⟩
          have hce : code = code' := by rw [hc, hc']
          have hre : reason = reason' := by
            apply Slice.val_inj
            rw [hr, hr']
          have hde : domain' = domain'' := by
            apply Slice.val_inj
            rw [hd, hd']
          have hpe : permission = permission' := by
            apply Slice.val_inj
            rw [hp, hp']
          have hrese : resource' = resource'' := by
            apply Slice.val_inj
            rw [hres, hres'']
          have hmse : message = message' := by
            apply Slice.val_inj
            rcases hmsg with ⟨hemp, hm⟩ | ⟨hne, hm⟩
            · rcases hmsg' with ⟨hemp', hm'⟩ | ⟨hne', _⟩
              · exact hm.trans hm'.symm
              · exact False.elim (hne' hemp)
            · rcases hmsg' with ⟨hemp', _⟩ | ⟨hne', hm'⟩
              · exact False.elim (hne hemp')
              · exact hm.trans hm'.symm
          subst hce; subst hre; subst hde; subst hpe; subst hrese; subst hmse
          rfl
    rw [hst]
    simp only [server.Status.denied, hdiagEq, bind_ok]
    exact hdenD


-- Exact Boolean helper values as semantic propositions.

theorem contains_true_iff (values : Slice name.Text) (key : name.Text) :
    server.contains values key = .ok true ↔ ContainsText values key := by
  obtain ⟨b, hb, hiff⟩ := contains_exact values key
  constructor
  · intro h
    have heq : Result.ok b = Result.ok true := hb.symm.trans h
    injection heq with hbt
    exact hiff.mp hbt
  · intro h
    have hbt : b = true := hiff.mpr h
    rw [hb, hbt]

theorem contains_false_iff (values : Slice name.Text) (key : name.Text) :
    server.contains values key = .ok false ↔ ¬ ContainsText values key := by
  obtain ⟨b, hb, hiff⟩ := contains_exact values key
  constructor
  · intro h hc
    have heq : Result.ok b = Result.ok false := hb.symm.trans h
    injection heq with hbf
    rw [hbf] at hiff
    exact Bool.noConfusion (hiff.mpr hc)
  · intro h
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true => exact False.elim (h (hiff.mp rfl))
    rw [hb, hbf]

theorem search_filter_true_iff (method : descriptor.Method) (check : request.Check) :
    server.search_filter_check method check = .ok true ↔ SearchFilterP method check := by
  obtain ⟨b, hb, hiff⟩ := search_filter_check_exact method check
  constructor
  · intro h
    have heq : Result.ok b = Result.ok true := hb.symm.trans h
    injection heq with hbt
    exact hiff.mp hbt
  · intro h
    have hbt : b = true := hiff.mpr h
    rw [hb, hbt]

theorem search_filter_false_iff (method : descriptor.Method) (check : request.Check) :
    server.search_filter_check method check = .ok false ↔ ¬ SearchFilterP method check := by
  obtain ⟨b, hb, hiff⟩ := search_filter_check_exact method check
  constructor
  · intro h hsp
    have heq : Result.ok b = Result.ok false := hb.symm.trans h
    injection heq with hbf
    rw [hbf] at hiff
    exact Bool.noConfusion (hiff.mpr hsp)
  · intro h
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true => exact False.elim (h (hiff.mp rfl))
    rw [hb, hbf]

theorem contains_rpc_true_iff (method : descriptor.Method) (values : Slice name.Text) :
    server.contains_rpc method values = .ok true ↔ ContainsRpc method values := by
  obtain ⟨b, hb, hiff⟩ := AuthzProof.Rpc.contains_rpc_exact method values
  constructor
  · intro h
    have heq : Result.ok b = Result.ok true := hb.symm.trans h
    injection heq with hbt
    exact hiff.mp hbt
  · intro h
    have hbt : b = true := hiff.mpr h
    rw [hb, hbt]

theorem contains_rpc_false_iff (method : descriptor.Method) (values : Slice name.Text) :
    server.contains_rpc method values = .ok false ↔ ¬ ContainsRpc method values := by
  obtain ⟨b, hb, hiff⟩ := AuthzProof.Rpc.contains_rpc_exact method values
  constructor
  · intro h hc
    have heq : Result.ok b = Result.ok false := hb.symm.trans h
    injection heq with hbf
    rw [hbf] at hiff
    exact Bool.noConfusion (hiff.mpr hc)
  · intro h
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true => exact False.elim (h (hiff.mp rfl))
    rw [hb, hbf]

def IsBatchP (method : descriptor.Method) (plan : request.Plan) : Prop :=
  plan.items.val ≠ [] ∨ plan.partial = true ∨ ∃ batch, method.batch = some batch

theorem is_batch_true_iff (method : descriptor.Method) (plan : request.Plan) :
    server.is_batch method plan = .ok true ↔ IsBatchP method plan := by
  by_cases hemp : plan.items.val = []
  · have his : alloc.vec.Vec.is_empty plan.items = .ok true := by
      simp [alloc.vec.Vec.is_empty, hemp]
    by_cases hp : plan.partial = true
    · have hres : server.is_batch method plan = .ok true :=
        is_batch_empty_partial method plan his hp
      rw [hres]
      simp [IsBatchP, hemp, hp]
    · have hpf : plan.partial = false := by
        cases hpart : plan.partial with
        | false => rfl
        | true => exact False.elim (hp hpart)
      cases hb : method.batch with
      | none =>
        have hres : server.is_batch method plan = .ok false :=
          is_batch_empty_no_batch method plan his hpf hb
        rw [hres]
        simp [IsBatchP, hemp, hpf, hb]
      | some batch =>
        have hres : server.is_batch method plan = .ok true :=
          is_batch_empty_batch method plan his hpf batch hb
        rw [hres]
        simp [IsBatchP, hemp, hpf, hb]
  · have his : alloc.vec.Vec.is_empty plan.items = .ok false := by
      simp [alloc.vec.Vec.is_empty, hemp]
    have hres : server.is_batch method plan = .ok true :=
      is_batch_nonempty method plan his
    rw [hres]
    simp [IsBatchP, hemp]

theorem is_batch_false_iff (method : descriptor.Method) (plan : request.Plan) :
    server.is_batch method plan = .ok false ↔ ¬ IsBatchP method plan := by
  have htrue := is_batch_true_iff method plan
  by_cases hb : IsBatchP method plan
  · have hres : server.is_batch method plan = .ok true := htrue.mpr hb
    rw [hres]
    simp [hb]
  · have hne : server.is_batch method plan ≠ .ok true := fun h => hb (htrue.mp h)
    cases h : server.is_batch method plan with
    | ok b =>
      cases b with
      | true => exact (hne h).elim
      | false => simp [hb]
    | fail e =>
      exfalso
      obtain ⟨b, hbeq⟩ := is_batch_exists method plan
      rw [h] at hbeq
      cases hbeq
    | exhausted =>
      exfalso
      obtain ⟨b, hbeq⟩ := is_batch_exists method plan
      rw [h] at hbeq
      cases hbeq

def IsPartialP (method : descriptor.Method) (plan : request.Plan) : Prop :=
  plan.partial = true ∧ ∃ batch : descriptor.Batch, method.batch = some batch ∧
    (batch.partial = .Always ∨ batch.partial = .RequestSelected)

theorem is_partial_true_iff (method : descriptor.Method) (plan : request.Plan) :
    server.is_partial method plan = .ok true ↔ IsPartialP method plan := by
  by_cases hp : plan.partial = true
  · cases hb : method.batch with
    | none =>
      have hres : server.is_partial method plan = .ok false :=
        is_partial_no_batch method plan hp hb
      rw [hres]
      simp [IsPartialP, hp, hb]
    | some batch =>
      rcases batch with ⟨items, parent, hoisted, part⟩
      cases part <;>
        simp [server.is_partial, hp, hb, IsPartialP]
  · have hpf : plan.partial = false := by
      cases hpart : plan.partial with
      | false => rfl
      | true => exact False.elim (hp hpart)
    have hres : server.is_partial method plan = .ok false :=
      is_partial_false method plan hpf
    rw [hres]
    simp [IsPartialP, hpf]

theorem is_partial_false_iff (method : descriptor.Method) (plan : request.Plan) :
    server.is_partial method plan = .ok false ↔ ¬ IsPartialP method plan := by
  have htrue := is_partial_true_iff method plan
  by_cases hp : IsPartialP method plan
  · have hres : server.is_partial method plan = .ok true := htrue.mpr hp
    rw [hres]
    simp [hp]
  · have hne : server.is_partial method plan ≠ .ok true := fun h => hp (htrue.mp h)
    cases h : server.is_partial method plan with
    | ok b =>
      cases b with
      | true => exact (hne h).elim
      | false => simp [hp]
    | fail e =>
      exfalso
      obtain ⟨b, hbeq⟩ := is_partial_exists method plan
      rw [h] at hbeq
      cases hbeq
    | exhausted =>
      exfalso
      obtain ⟨b, hbeq⟩ := is_partial_exists method plan
      rw [h] at hbeq
      cases hbeq

-- Fixed-status exact characterizations.

theorem unimplemented_iff_fields (domain : name.Text) (st : server.Status) :
    server.Status.unimplemented domain = .ok st ↔ UnimplementedFields domain st := by
  rw [unimplemented_eq_status]
  constructor
  · intro h
    injection h with hst
    subst hst
    simp [UnimplementedFields, FixedFields]
  · intro h
    cases st with
    | mk code message reason domain' permission resource =>
      simp only [UnimplementedFields, FixedFields] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem aborted_iff_fields (domain : name.Text) (st : server.Status) :
    server.Status.aborted domain = .ok st ↔ AbortedFields domain st := by
  rw [aborted_eq_status]
  constructor
  · intro h
    injection h with hst
    subst hst
    simp [AbortedFields, FixedFields]
  · intro h
    cases st with
    | mk code message reason domain' permission resource =>
      simp only [AbortedFields, FixedFields] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem fault_iff_fields (domain : name.Text) (st : server.Status) :
    server.Status.fault domain = .ok st ↔ UnavailableFields domain st := by
  rw [fault_eq_status]
  constructor
  · intro h; injection h with hst; subst hst; rfl
  · intro h; rw [h]

theorem invalid_argument_iff_fields (domain : name.Text) (st : server.Status) :
    server.Status.invalid_argument domain = .ok st ↔ InvalidArgumentFields domain st := by
  rw [invalid_argument_exact]
  constructor
  · intro h
    injection h with hst
    subst hst
    simp [InvalidArgumentFields, FixedFields, invalidArgument]
    rfl
  · intro h
    cases st with
    | mk code message reason domain' permission resource =>
      simp only [InvalidArgumentFields, FixedFields, invalidArgument] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl

-- Check-denial helper result with its exact status-field specification.

def CheckDenialFields (domain : name.Text) (check : request.Check)
    (st : server.Status) : Prop :=
  server.check_denial domain check = .ok st ∧
    st.code = .PermissionDenied ∧ st.reason = reasonText ∧
    st.domain = domain ∧ st.permission = check.permission.key ∧
    CheckDenialResourceSpec check st.resource

theorem check_denial_fields_of_eq (domain : name.Text) (check : request.Check)
    (st : server.Status) (h : CheckDenialFields domain check st) :
    st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = check.permission.key ∧
      CheckDenialResourceSpec check st.resource :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩


-- Result equality utilities.

abbrev AuthResult := Result (core.result.Result server.Proceed server.Status)

theorem ok_ok_eq_iff (p q : server.Proceed) :
    (Result.ok (core.result.Result.Ok p) =
      (Result.ok (core.result.Result.Ok q) :
        Result (core.result.Result server.Proceed server.Status))) ↔ p = q := by
  constructor
  · intro h
    injection h with h1
    injection h1 with h2
  · intro h; rw [h]

theorem ok_err_eq_iff (st st' : server.Status) :
    (Result.ok (core.result.Result.Err st) =
      (Result.ok (core.result.Result.Err st') :
        Result (core.result.Result server.Proceed server.Status))) ↔ st = st' := by
  constructor
  · intro h
    injection h with h1
    injection h1 with h2
  · intro h; rw [h]

theorem ok_ok_ne_ok_err (p : server.Proceed) (st : server.Status) :
    Result.ok (core.result.Result.Ok p) ≠ Result.ok (core.result.Result.Err st) := by
  intro h
  injection h with h1
  cases h1

theorem ok_err_ne_ok_ok (st : server.Status) (p : server.Proceed) :
    Result.ok (core.result.Result.Err st) ≠ Result.ok (core.result.Result.Ok p) := by
  intro h
  injection h with h1
  cases h1

-- Check-denial field extraction under the explicit denial capacity bounds.

theorem check_denial_fields_of_eq_cap (domain : name.Text) (check : request.Check)
    (st : server.Status) (hcap : CheckCap check)
    (h : server.check_denial domain check = .ok st) :
    st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = check.permission.key ∧
      CheckDenialResourceSpec check st.resource := by
  obtain ⟨st0, resource, h0, hcode, hreason, hdomain, hperm, hres, hspec⟩ :=
    check_denial_total domain check hcap.1 hcap.2.1 hcap.2.2
  have hst : st = st0 := by
    have heq : Result.ok st = Result.ok st0 := h.symm.trans h0
    injection heq
  subst hst
  exact ⟨hcode, hreason, hdomain, hperm, by rw [hres]; exact hspec⟩

-- Canonical complete-proceed shapes (obligations and effects explicitly).

def proceedComplete0 (effect : server.Effect) : server.Proceed :=
  ⟨ServerFlow.vec0, .Complete ⟨ServerFlow.vec1 effect, ServerFlow.vec0⟩⟩

def proceedComplete1 (ob : server.Obligation) (effect : server.Effect) : server.Proceed :=
  ⟨ServerFlow.vec1 ob, .Complete ⟨ServerFlow.vec1 effect, ServerFlow.vec0⟩⟩

def proceedComplete2 (ob1 ob2 : server.Obligation) (effect : server.Effect) : server.Proceed :=
  ⟨ServerFlow.vec2 ob1 ob2, .Complete ⟨ServerFlow.vec1 effect, ServerFlow.vec0⟩⟩

def pendingWildcardZeroProceed (check : request.Check) (pattern : domain.Pattern)
    (filter : Option descriptor.Permission) : server.Proceed :=
  match filter with
  | none => proceedComplete1 (.FilterParents check.permission.key pattern)
      (.ListRange pattern)
  | some perm => proceedComplete2 (.FilterParents check.permission.key pattern)
      (.FilterItems perm.key) (.ListRange pattern)

def PendingWildcardSuccess (srv : server.Server) (method : descriptor.Method)
    (check : request.Check) (chosen : Std.Usize) (pattern : domain.Pattern)
    (p : server.Proceed) : Prop :=
  (server.search_filter_check method check = .ok true ∧ chosen = usizeZero ∧
    p = pendingWildcardZeroProceed check pattern method.item_filter) ∨
  (¬ (server.search_filter_check method check = .ok true ∧ chosen = usizeZero) ∧
    ∃ resource, check.target = .Resource resource ∧
      server.contains_rpc method srv.handlers.wildcard_gets = .ok true ∧
      p = proceedComplete1 (.Resolve check.permission.key pattern) .NoChange)

def PendingWildcardRefusal (srv : server.Server) (method : descriptor.Method)
    (check : request.Check) (chosen : Std.Usize) (domain : name.Text)
    (st : server.Status) : Prop :=
  CheckDenialFields domain check st ∧
    ¬ (server.search_filter_check method check = .ok true ∧ chosen = usizeZero) ∧
    (∀ resource, check.target = .Resource resource →
      server.contains_rpc method srv.handlers.wildcard_gets = .ok false)

-- Exact branch characterization of `Server.authorize_pending_wildcard`.

private theorem pending_wildcard_zero_leaf
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (hsearch : server.search_filter_check method check = .ok true)
    (hzero : chosen = usizeZero) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      .ok (.Ok (pendingWildcardZeroProceed check pattern method.item_filter)) := by
  cases hfilter : method.item_filter with
  | none =>
    have h := ServerFlow.authorize_pending_wildcard_zero_none srv method check chosen
      pattern domain1 hsearch hzero hfilter
    simpa [pendingWildcardZeroProceed, hfilter, proceedComplete1] using h
  | some filter =>
    have h := ServerFlow.authorize_pending_wildcard_zero_filter srv method check chosen
      pattern domain1 filter hsearch hzero hfilter
    simpa [pendingWildcardZeroProceed, hfilter, proceedComplete2] using h

private theorem pending_wildcard_resource_leaf
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (filterPassed : Bool) (resource : name.Text)
    (hsearch : server.search_filter_check method check = .ok filterPassed)
    (hnz : filterPassed = true → chosen ≠ usizeZero)
    (htarget : check.target = .Resource resource)
    (hcontains : server.contains_rpc method srv.handlers.wildcard_gets = .ok true) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      .ok (.Ok (proceedComplete1 (.Resolve check.permission.key pattern) .NoChange)) := by
  have h := ServerFlow.authorize_pending_wildcard_resource_ok srv method check chosen
    pattern domain1 resource filterPassed hsearch hnz htarget hcontains
  simpa [proceedComplete1] using h

private theorem pending_wildcard_resource_denied_leaf
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (filterPassed : Bool) (resource : name.Text) (st : server.Status)
    (hsearch : server.search_filter_check method check = .ok filterPassed)
    (hnz : filterPassed = true → chosen ≠ usizeZero)
    (htarget : check.target = .Resource resource)
    (hcontains : server.contains_rpc method srv.handlers.wildcard_gets = .ok false)
    (hdenial : server.check_denial domain1 check = .ok st) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      .ok (.Err st) :=
  ServerFlow.authorize_pending_wildcard_resource_denied srv method check chosen
    pattern domain1 resource filterPassed st hsearch hnz htarget hcontains hdenial

private theorem pending_wildcard_denied_leaf
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (filterPassed : Bool) (st : server.Status)
    (hsearch : server.search_filter_check method check = .ok filterPassed)
    (hnz : filterPassed = true → chosen ≠ usizeZero)
    (htarget : ¬ ServerFlow.targetIsResource check.target)
    (hdenial : server.check_denial domain1 check = .ok st) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      .ok (.Err st) :=
  ServerFlow.authorize_pending_wildcard_denied srv method check chosen pattern
    domain1 filterPassed st hsearch hnz htarget hdenial

private theorem pending_wildcard_error_branch_neq_ok
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (filterPassed : Bool) (resource : name.Text)
    (hsearch : server.search_filter_check method check = .ok filterPassed)
    (hnz : filterPassed = true → chosen ≠ usizeZero)
    (htarget : check.target = .Resource resource)
    (hcontains : server.contains_rpc method srv.handlers.wildcard_gets = .ok false)
    (r : server.Proceed) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 ≠
      .ok (.Ok r) := by
  have hupd : ({ check with target := descriptor.Target.Resource resource } : request.Check) = check := by
    cases check with
    | mk permission target supplied address => simp_all
  cases filterPassed with
  | true =>
    have hnz' : chosen ≠ usizeZero := hnz rfl
    have hnz'' : ¬ (chosen = (⟨0, by decide⟩ : Std.Usize)) := by
      intro hc; exact hnz' (by simpa [ServerFlow.usizeZero] using hc)
    cases h : server.check_denial domain1 check with
    | ok st =>
      rw [pending_wildcard_resource_denied_leaf srv method check chosen pattern domain1
        true resource st hsearch hnz htarget hcontains h]
      exact ok_err_ne_ok_ok st r
    | fail e =>
      have hfun : server.Server.authorize_pending_wildcard srv method check chosen pattern
          domain1 = Result.fail e := by
        simp [server.Server.authorize_pending_wildcard, hsearch, htarget, hcontains,
          hupd, h, hnz'', bind_ok]
      rw [hfun]
      intro heq; cases heq
    | exhausted =>
      have hfun : server.Server.authorize_pending_wildcard srv method check chosen pattern
          domain1 = Result.exhausted := by
        simp [server.Server.authorize_pending_wildcard, hsearch, htarget, hcontains,
          hupd, h, hnz'', bind_ok]
      rw [hfun]
      intro heq; cases heq
  | false =>
    cases h : server.check_denial domain1 check with
    | ok st =>
      rw [pending_wildcard_resource_denied_leaf srv method check chosen pattern domain1
        false resource st hsearch hnz htarget hcontains h]
      exact ok_err_ne_ok_ok st r
    | fail e =>
      have hfun : server.Server.authorize_pending_wildcard srv method check chosen pattern
          domain1 = Result.fail e := by
        simp [server.Server.authorize_pending_wildcard, hsearch, htarget, hcontains,
          hupd, h, bind_ok]
      rw [hfun]
      intro heq; cases heq
    | exhausted =>
      have hfun : server.Server.authorize_pending_wildcard srv method check chosen pattern
          domain1 = Result.exhausted := by
        simp [server.Server.authorize_pending_wildcard, hsearch, htarget, hcontains,
          hupd, h, bind_ok]
      rw [hfun]
      intro heq; cases heq

private theorem pending_wildcard_error_branch_neq_ok_nonres
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (filterPassed : Bool)
    (hsearch : server.search_filter_check method check = .ok filterPassed)
    (hnz : filterPassed = true → chosen ≠ usizeZero)
    (htarget : ¬ ServerFlow.targetIsResource check.target)
    (r : server.Proceed) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 ≠
      .ok (.Ok r) := by
  cases filterPassed with
  | true =>
    have hnz' : chosen ≠ usizeZero := hnz rfl
    have hnz'' : ¬ (chosen = (⟨0, by decide⟩ : Std.Usize)) := by
      intro hc; exact hnz' (by simpa [ServerFlow.usizeZero] using hc)
    rcases check with ⟨permission, target, supplied, address⟩
    cases target with
    | Resource resource => exact False.elim (htarget ⟨resource, rfl⟩)
    | Root =>
      cases h : server.check_denial domain1
          { permission := permission, target := .Root, supplied := supplied, address := address } with
      | ok st =>
        rw [pending_wildcard_denied_leaf srv method
          { permission := permission, target := .Root, supplied := supplied, address := address }
          chosen pattern domain1 true st hsearch hnz htarget h]
        exact ok_err_ne_ok_ok st r
      | fail e =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .Root, supplied := supplied, address := address }
            chosen pattern domain1 = Result.fail e := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h,
            hnz'', bind_ok]
        rw [hfun]; intro heq; cases heq
      | exhausted =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .Root, supplied := supplied, address := address }
            chosen pattern domain1 = Result.exhausted := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h,
            hnz'', bind_ok]
        rw [hfun]; intro heq; cases heq
    | Parent value =>
      cases h : server.check_denial domain1
          { permission := permission, target := .Parent value, supplied := supplied, address := address } with
      | ok st =>
        rw [pending_wildcard_denied_leaf srv method
          { permission := permission, target := .Parent value, supplied := supplied, address := address }
          chosen pattern domain1 true st hsearch hnz htarget h]
        exact ok_err_ne_ok_ok st r
      | fail e =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .Parent value, supplied := supplied, address := address }
            chosen pattern domain1 = Result.fail e := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h,
            hnz'', bind_ok]
        rw [hfun]; intro heq; cases heq
      | exhausted =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .Parent value, supplied := supplied, address := address }
            chosen pattern domain1 = Result.exhausted := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h,
            hnz'', bind_ok]
        rw [hfun]; intro heq; cases heq
    | ParentOf value =>
      cases h : server.check_denial domain1
          { permission := permission, target := .ParentOf value, supplied := supplied, address := address } with
      | ok st =>
        rw [pending_wildcard_denied_leaf srv method
          { permission := permission, target := .ParentOf value, supplied := supplied, address := address }
          chosen pattern domain1 true st hsearch hnz htarget h]
        exact ok_err_ne_ok_ok st r
      | fail e =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .ParentOf value, supplied := supplied, address := address }
            chosen pattern domain1 = Result.fail e := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h,
            hnz'', bind_ok]
        rw [hfun]; intro heq; cases heq
      | exhausted =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .ParentOf value, supplied := supplied, address := address }
            chosen pattern domain1 = Result.exhausted := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h,
            hnz'', bind_ok]
        rw [hfun]; intro heq; cases heq
  | false =>
    rcases check with ⟨permission, target, supplied, address⟩
    cases target with
    | Resource resource => exact False.elim (htarget ⟨resource, rfl⟩)
    | Root =>
      cases h : server.check_denial domain1
          { permission := permission, target := .Root, supplied := supplied, address := address } with
      | ok st =>
        rw [pending_wildcard_denied_leaf srv method
          { permission := permission, target := .Root, supplied := supplied, address := address }
          chosen pattern domain1 false st hsearch hnz htarget h]
        exact ok_err_ne_ok_ok st r
      | fail e =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .Root, supplied := supplied, address := address }
            chosen pattern domain1 = Result.fail e := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h, bind_ok]
        rw [hfun]; intro heq; cases heq
      | exhausted =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .Root, supplied := supplied, address := address }
            chosen pattern domain1 = Result.exhausted := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h, bind_ok]
        rw [hfun]; intro heq; cases heq
    | Parent value =>
      cases h : server.check_denial domain1
          { permission := permission, target := .Parent value, supplied := supplied, address := address } with
      | ok st =>
        rw [pending_wildcard_denied_leaf srv method
          { permission := permission, target := .Parent value, supplied := supplied, address := address }
          chosen pattern domain1 false st hsearch hnz htarget h]
        exact ok_err_ne_ok_ok st r
      | fail e =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .Parent value, supplied := supplied, address := address }
            chosen pattern domain1 = Result.fail e := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h, bind_ok]
        rw [hfun]; intro heq; cases heq
      | exhausted =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .Parent value, supplied := supplied, address := address }
            chosen pattern domain1 = Result.exhausted := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h, bind_ok]
        rw [hfun]; intro heq; cases heq
    | ParentOf value =>
      cases h : server.check_denial domain1
          { permission := permission, target := .ParentOf value, supplied := supplied, address := address } with
      | ok st =>
        rw [pending_wildcard_denied_leaf srv method
          { permission := permission, target := .ParentOf value, supplied := supplied, address := address }
          chosen pattern domain1 false st hsearch hnz htarget h]
        exact ok_err_ne_ok_ok st r
      | fail e =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .ParentOf value, supplied := supplied, address := address }
            chosen pattern domain1 = Result.fail e := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h, bind_ok]
        rw [hfun]; intro heq; cases heq
      | exhausted =>
        have hfun : server.Server.authorize_pending_wildcard srv method
            { permission := permission, target := .ParentOf value, supplied := supplied, address := address }
            chosen pattern domain1 = Result.exhausted := by
          simp [server.Server.authorize_pending_wildcard, hsearch, h, bind_ok]
        rw [hfun]; intro heq; cases heq


private theorem pending_wildcard_resource_branch_bind
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (filterPassed : Bool) (resource : name.Text)
    (hsearch : server.search_filter_check method check = .ok filterPassed)
    (hnz : filterPassed = true → chosen ≠ usizeZero)
    (htarget : check.target = .Resource resource)
    (hcontains : server.contains_rpc method srv.handlers.wildcard_gets = .ok false) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      (do
        let s1 ← server.check_denial domain1 check
        Result.ok (core.result.Result.Err s1)) := by
  have hupd : ({ check with target := descriptor.Target.Resource resource } : request.Check) = check := by
    cases check with
    | mk permission target supplied address => simp_all
  cases filterPassed with
  | true =>
    have hnz' : chosen ≠ usizeZero := hnz rfl
    have hnz'' : ¬ (chosen = (⟨0, by decide⟩ : Std.Usize)) := by
      intro hc; exact hnz' (by simpa [ServerFlow.usizeZero] using hc)
    simp [server.Server.authorize_pending_wildcard, hsearch, htarget, hcontains,
      hupd, hnz'', bind_ok]
  | false =>
    simp [server.Server.authorize_pending_wildcard, hsearch, htarget, hcontains,
      hupd, bind_ok]

private theorem pending_wildcard_nonres_branch_bind
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (filterPassed : Bool)
    (hsearch : server.search_filter_check method check = .ok filterPassed)
    (hnz : filterPassed = true → chosen ≠ usizeZero)
    (htarget : ¬ ServerFlow.targetIsResource check.target) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      (do
        let s1 ← server.check_denial domain1 check
        Result.ok (core.result.Result.Err s1)) := by
  rcases check with ⟨permission, target, supplied, address⟩
  cases filterPassed with
  | true =>
    have hnz' : chosen ≠ usizeZero := hnz rfl
    have hnz'' : ¬ (chosen = (⟨0, by decide⟩ : Std.Usize)) := by
      intro hc; exact hnz' (by simpa [ServerFlow.usizeZero] using hc)
    cases target with
    | Resource resource => exact False.elim (htarget ⟨resource, rfl⟩)
    | Root => simp [server.Server.authorize_pending_wildcard, hsearch, hnz'', bind_ok]
    | Parent value => simp [server.Server.authorize_pending_wildcard, hsearch, hnz'', bind_ok]
    | ParentOf value => simp [server.Server.authorize_pending_wildcard, hsearch, hnz'', bind_ok]
  | false =>
    cases target with
    | Resource resource => exact False.elim (htarget ⟨resource, rfl⟩)
    | Root => simp [server.Server.authorize_pending_wildcard, hsearch, bind_ok]
    | Parent value => simp [server.Server.authorize_pending_wildcard, hsearch, bind_ok]
    | ParentOf value => simp [server.Server.authorize_pending_wildcard, hsearch, bind_ok]

theorem pendingWildcardSuccess_false_of_denial
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (p : server.Proceed)
    (hns : ¬ (server.search_filter_check method check = .ok true ∧ chosen = usizeZero))
    (hc : ∀ resource, check.target = .Resource resource →
      server.contains_rpc method srv.handlers.wildcard_gets = .ok false) :
    ¬ PendingWildcardSuccess srv method check chosen pattern p := by
  intro hs
  rcases hs with ⟨hsf, hz, _⟩ | ⟨_, resource, htarget, hcontains, _⟩
  · exact hns ⟨hsf, hz⟩
  · have hf := hc resource htarget
    rw [hcontains] at hf
    cases hf

private theorem pendingWildcardRefusal_of_ok
    (domain : name.Text) (check : request.Check) (st0 st : server.Status)
    (hcap : CheckCap check)
    (hden : server.check_denial domain check = .ok st0)
    (hst : st0 = st) :
    CheckDenialFields domain check st := by
  subst hst
  obtain ⟨hcode, hreason, hdomain, hperm, hspec⟩ :=
    check_denial_fields_of_eq_cap domain check st0 hcap hden
  exact ⟨hden, hcode, hreason, hdomain, hperm, hspec⟩


private theorem checkDenialFields_iff_eq (domain : name.Text) (check : request.Check)
    (st0 st : server.Status) (hcap : CheckCap check)
    (hden : server.check_denial domain check = .ok st0) :
    CheckDenialFields domain check st ↔ st = st0 := by
  constructor
  · intro hf
    have heq : Result.ok st0 = Result.ok st := hden.symm.trans hf.1
    injection heq with h
    exact h.symm
  · intro hst
    rw [hst]
    obtain ⟨hcode, hreason, hdomain, hperm, hspec⟩ :=
      check_denial_fields_of_eq_cap domain check st0 hcap hden
    exact ⟨hden, hcode, hreason, hdomain, hperm, hspec⟩

private theorem pending_wildcard_bind_success_iff
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (hbind : server.Server.authorize_pending_wildcard srv method check chosen pattern
        domain1 =
      (do
        let s1 ← server.check_denial domain1 check
        Result.ok (core.result.Result.Err s1)))
    (hns : ¬ (server.search_filter_check method check = .ok true ∧
      chosen = usizeZero))
    (hc : ∀ resource, check.target = .Resource resource →
      server.contains_rpc method srv.handlers.wildcard_gets = .ok false) :
    ∀ p : server.Proceed,
      (server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
          .ok (.Ok p)) ↔
        PendingWildcardSuccess srv method check chosen pattern p := by
  intro p
  have hfalse := pendingWildcardSuccess_false_of_denial srv method check chosen
    pattern p hns hc
  cases hden : server.check_denial domain1 check with
  | ok st0 =>
    rw [hbind]
    simp only [hden, bind_ok]
    constructor
    · intro h
      exact False.elim (ok_err_ne_ok_ok st0 p h)
    · intro hs
      exact False.elim (hfalse hs)
  | fail e =>
    rw [hbind]
    simp [hden]
    exact hfalse
  | exhausted =>
    rw [hbind]
    simp [hden]
    exact hfalse

private theorem pending_wildcard_bind_refusal_iff
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (hcap : CheckCap check)
    (hbind : server.Server.authorize_pending_wildcard srv method check chosen pattern
        domain1 =
      (do
        let s1 ← server.check_denial domain1 check
        Result.ok (core.result.Result.Err s1)))
    (hns : ¬ (server.search_filter_check method check = .ok true ∧
      chosen = usizeZero))
    (hc : ∀ resource, check.target = .Resource resource →
      server.contains_rpc method srv.handlers.wildcard_gets = .ok false) :
    ∀ st : server.Status,
      (server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
          .ok (.Err st)) ↔
        PendingWildcardRefusal srv method check chosen domain1 st := by
  intro st
  cases hden : server.check_denial domain1 check with
  | ok st0 =>
    rw [hbind]
    simp only [hden, bind_ok]
    have hfields := checkDenialFields_iff_eq domain1 check st0 st hcap hden
    constructor
    · intro h
      have hst0st : st0 = st := (ok_err_eq_iff st0 st).mp h
      have hst : st = st0 := hst0st.symm
      exact ⟨hfields.mpr hst, hns, hc⟩
    · intro hr
      rcases hr with ⟨hf, _, _⟩
      have hst : st = st0 := hfields.mp hf
      rw [hst]
  | fail e =>
    rw [hbind]
    simp [hden]
    intro hr
    have heq : server.check_denial domain1 check = .ok st := hr.1.1
    rw [hden] at heq
    cases heq
  | exhausted =>
    rw [hbind]
    simp [hden]
    intro hr
    have heq : server.check_denial domain1 check = .ok st := hr.1.1
    rw [hden] at heq
    cases heq

private theorem pending_wildcard_zero_exact
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (hsearch : server.search_filter_check method check = .ok true)
    (hzero : chosen = usizeZero) :
    (∀ p : server.Proceed,
      (server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
          .ok (.Ok p)) ↔
        PendingWildcardSuccess srv method check chosen pattern p) ∧
    (∀ st : server.Status,
      (server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
          .ok (.Err st)) ↔
        PendingWildcardRefusal srv method check chosen domain1 st) := by
  have hfun := pending_wildcard_zero_leaf srv method check chosen pattern domain1
    hsearch hzero
  constructor
  · intro p
    rw [hfun, ok_ok_eq_iff]
    constructor
    · intro hp
      exact Or.inl ⟨hsearch, hzero, hp.symm⟩
    · intro hs
      rcases hs with ⟨_, _, hp⟩ | ⟨hnot, _⟩
      · exact hp.symm
      · exact False.elim (hnot ⟨hsearch, hzero⟩)
  · intro st
    rw [hfun]
    constructor
    · intro h
      exact False.elim (ok_ok_ne_ok_err _ st h)
    · intro hr
      exact False.elim (hr.2.1 ⟨hsearch, hzero⟩)

private theorem pending_wildcard_resource_exact
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (filterPassed : Bool) (resource : name.Text)
    (hsearch : server.search_filter_check method check = .ok filterPassed)
    (hns : ¬ (server.search_filter_check method check = .ok true ∧
      chosen = usizeZero))
    (htarget : check.target = .Resource resource)
    (hcontains : server.contains_rpc method srv.handlers.wildcard_gets = .ok true) :
    (∀ p : server.Proceed,
      (server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
          .ok (.Ok p)) ↔
        PendingWildcardSuccess srv method check chosen pattern p) ∧
    (∀ st : server.Status,
      (server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
          .ok (.Err st)) ↔
        PendingWildcardRefusal srv method check chosen domain1 st) := by
  have hnz : filterPassed = true → chosen ≠ usizeZero := by
    intro ht hc
    exact hns ⟨by rw [hsearch, ht], hc⟩
  have hfun := pending_wildcard_resource_leaf srv method check chosen pattern
    domain1 filterPassed resource hsearch hnz htarget hcontains
  constructor
  · intro p
    rw [hfun, ok_ok_eq_iff]
    constructor
    · intro hp
      subst p
      exact Or.inr ⟨hns, resource, htarget, hcontains, rfl⟩
    · intro hs
      rcases hs with ⟨hsf, hz, _⟩ | ⟨_, _, _, _, hp⟩
      · exact False.elim (hns ⟨hsf, hz⟩)
      · exact hp.symm
  · intro st
    rw [hfun]
    constructor
    · intro h
      exact False.elim (ok_ok_ne_ok_err _ st h)
    · intro hr
      have hc := hr.2.2
      have hf := hc resource htarget
      rw [hcontains] at hf
      cases hf

theorem authorize_pending_wildcard_exact
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (hcap : CheckCap check) :
    (∀ p : server.Proceed,
      (server.Server.authorize_pending_wildcard srv method check chosen pattern
          domain1 = .ok (.Ok p)) ↔
        PendingWildcardSuccess srv method check chosen pattern p) ∧
    (∀ st : server.Status,
      (server.Server.authorize_pending_wildcard srv method check chosen pattern
          domain1 = .ok (.Err st)) ↔
        PendingWildcardRefusal srv method check chosen domain1 st) := by
  obtain ⟨b, hb, _⟩ := search_filter_check_exact method check
  obtain ⟨b2, hb2, _⟩ := AuthzProof.Rpc.contains_rpc_exact method
    srv.handlers.wildcard_gets
  cases b with
  | true =>
    by_cases hz : chosen = usizeZero
    · exact pending_wildcard_zero_exact srv method check chosen pattern
        domain1 hb hz
    · have hns : ¬ (server.search_filter_check method check = .ok true ∧
          chosen = usizeZero) := fun h => hz h.2
      by_cases htr : ServerFlow.targetIsResource check.target
      · rcases htr with ⟨resource, htarget⟩
        cases b2 with
        | true =>
          exact pending_wildcard_resource_exact srv method check chosen pattern
            domain1 true resource hb hns htarget hb2
        | false =>
          have hbind := pending_wildcard_resource_branch_bind srv method check
            chosen pattern domain1 true resource hb (fun _ => hz) htarget hb2
          have hc : ∀ resource', check.target = .Resource resource' →
              server.contains_rpc method srv.handlers.wildcard_gets = .ok false :=
            fun _ _ => hb2
          exact ⟨pending_wildcard_bind_success_iff srv method check chosen
              pattern domain1 hbind hns hc,
            pending_wildcard_bind_refusal_iff srv method check chosen pattern
              domain1 hcap hbind hns hc⟩
      · have hbind := pending_wildcard_nonres_branch_bind srv method check
          chosen pattern domain1 true hb (fun _ => hz) htr
        have hc : ∀ resource', check.target = .Resource resource' →
            server.contains_rpc method srv.handlers.wildcard_gets = .ok false :=
          fun resource' ht => False.elim (htr ⟨resource', ht⟩)
        exact ⟨pending_wildcard_bind_success_iff srv method check chosen
            pattern domain1 hbind hns hc,
          pending_wildcard_bind_refusal_iff srv method check chosen pattern
            domain1 hcap hbind hns hc⟩
  | false =>
    have hns : ¬ (server.search_filter_check method check = .ok true ∧
        chosen = usizeZero) := by
      intro h
      rw [hb] at h
      cases h.1
    by_cases htr : ServerFlow.targetIsResource check.target
    · rcases htr with ⟨resource, htarget⟩
      cases b2 with
      | true =>
        exact pending_wildcard_resource_exact srv method check chosen pattern
          domain1 false resource hb hns htarget hb2
      | false =>
        have hbind := pending_wildcard_resource_branch_bind srv method check
          chosen pattern domain1 false resource hb (fun h => by cases h) htarget hb2
        have hc : ∀ resource', check.target = .Resource resource' →
            server.contains_rpc method srv.handlers.wildcard_gets = .ok false :=
          fun _ _ => hb2
        exact ⟨pending_wildcard_bind_success_iff srv method check chosen
            pattern domain1 hbind hns hc,
          pending_wildcard_bind_refusal_iff srv method check chosen pattern
            domain1 hcap hbind hns hc⟩
    · have hbind := pending_wildcard_nonres_branch_bind srv method check
        chosen pattern domain1 false hb (fun h => by cases h) htr
      have hc : ∀ resource', check.target = .Resource resource' →
          server.contains_rpc method srv.handlers.wildcard_gets = .ok false :=
        fun resource' ht => False.elim (htr ⟨resource', ht⟩)
      exact ⟨pending_wildcard_bind_success_iff srv method check chosen
          pattern domain1 hbind hns hc,
        pending_wildcard_bind_refusal_iff srv method check chosen pattern
          domain1 hcap hbind hns hc⟩


-- Exact branch characterization of `authorize_list_without_pending`.

def ListWithoutPendingSuccess (method : descriptor.Method) (source : request.Check)
    (p : server.Proceed) : Prop :=
  match source.address with
  | .Unbound => False
  | .Concrete parent =>
    match method.item_filter with
    | none => p = proceedComplete0 (.List parent)
    | some filter => p = proceedComplete1 (.FilterItems filter.key) (.List parent)
  | .Wildcard range =>
    match method.item_filter with
    | none => p = proceedComplete0 (.ListRange range)
    | some filter => p = proceedComplete2
        (.FilterParents source.permission.key range)
        (.FilterItems filter.key) (.ListRange range)

def ListWithoutPendingRefusal (domain : name.Text) (source : request.Check)
    (st : server.Status) : Prop :=
  source.address = .Unbound ∧ CheckDenialFields domain source st

theorem authorize_list_without_pending_exact
    (method : descriptor.Method) (source : request.Check) (domain1 : name.Text)
    (hcap : CheckCap source) :
    (∀ p : server.Proceed,
      (server.authorize_list_without_pending method source domain1 = .ok (.Ok p)) ↔
        ListWithoutPendingSuccess method source p) ∧
    (∀ st : server.Status,
      (server.authorize_list_without_pending method source domain1 = .ok (.Err st)) ↔
        ListWithoutPendingRefusal domain1 source st) := by
  cases haddr : source.address with
  | Unbound =>
    constructor
    · intro p
      have hsuccFalse : ¬ ListWithoutPendingSuccess method source p := by
        simp [ListWithoutPendingSuccess, haddr]
      cases hden : server.check_denial domain1 source with
      | ok st0 =>
        have hfun := ServerFlow.authorize_list_without_pending_unbound method source
          domain1 st0 haddr hden
        rw [hfun]
        constructor
        · intro h; exact False.elim (ok_err_ne_ok_ok st0 p h)
        · intro hs; exact False.elim (hsuccFalse hs)
      | fail e =>
        have hfun : server.authorize_list_without_pending method source domain1 =
            Result.fail e := by
          simp [server.authorize_list_without_pending, haddr, hden]
        rw [hfun]
        constructor
        · intro h; cases h
        · intro hs; exact False.elim (hsuccFalse hs)
      | exhausted =>
        have hfun : server.authorize_list_without_pending method source domain1 =
            Result.exhausted := by
          simp [server.authorize_list_without_pending, haddr, hden]
        rw [hfun]
        constructor
        · intro h; cases h
        · intro hs; exact False.elim (hsuccFalse hs)
    · intro st
      cases hden : server.check_denial domain1 source with
      | ok st0 =>
        have hfun := ServerFlow.authorize_list_without_pending_unbound method source
          domain1 st0 haddr hden
        rw [hfun]
        have hfields := checkDenialFields_iff_eq domain1 source st0 st hcap hden
        simp [ListWithoutPendingRefusal, haddr]
        constructor
        · intro h
          exact hfields.mpr h.symm
        · intro hst
          have hst0 : st = st0 := hfields.mp hst
          exact hst0.symm
      | fail e =>
        have hfun : server.authorize_list_without_pending method source domain1 =
            Result.fail e := by
          simp [server.authorize_list_without_pending, haddr, hden]
        rw [hfun]
        simp [ListWithoutPendingRefusal, haddr]
        intro hf
        have heq : server.check_denial domain1 source = .ok st := hf.1
        rw [hden] at heq
        cases heq
      | exhausted =>
        have hfun : server.authorize_list_without_pending method source domain1 =
            Result.exhausted := by
          simp [server.authorize_list_without_pending, haddr, hden]
        rw [hfun]
        simp [ListWithoutPendingRefusal, haddr]
        intro hf
        have heq : server.check_denial domain1 source = .ok st := hf.1
        rw [hden] at heq
        cases heq
  | Concrete parent =>
    cases hfilter : method.item_filter with
    | none =>
      have hfun := ServerFlow.authorize_list_without_pending_concrete_none method
        source domain1 parent haddr hfilter
      have hfun' : server.authorize_list_without_pending method source domain1 =
          .ok (.Ok (proceedComplete0 (.List parent))) := by
        simpa [proceedComplete0] using hfun
      constructor
      · intro p
        rw [hfun', ok_ok_eq_iff]
        simp [ListWithoutPendingSuccess, haddr, hfilter, eq_comm]
      · intro st
        rw [hfun']
        constructor
        · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
        · intro hr; simp [ListWithoutPendingRefusal, haddr] at hr
    | some filter =>
      have hfun := ServerFlow.authorize_list_without_pending_concrete_filter method
        source domain1 parent filter haddr hfilter
      have hfun' : server.authorize_list_without_pending method source domain1 =
          .ok (.Ok (proceedComplete1 (.FilterItems filter.key) (.List parent))) := by
        simpa [proceedComplete1] using hfun
      constructor
      · intro p
        rw [hfun', ok_ok_eq_iff]
        simp [ListWithoutPendingSuccess, haddr, hfilter, eq_comm]
      · intro st
        rw [hfun']
        constructor
        · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
        · intro hr; simp [ListWithoutPendingRefusal, haddr] at hr
  | Wildcard range =>
    cases hfilter : method.item_filter with
    | none =>
      have hfun := ServerFlow.authorize_list_without_pending_wildcard_none method
        source domain1 range haddr hfilter
      have hfun' : server.authorize_list_without_pending method source domain1 =
          .ok (.Ok (proceedComplete0 (.ListRange range))) := by
        simpa [proceedComplete0] using hfun
      constructor
      · intro p
        rw [hfun', ok_ok_eq_iff]
        simp [ListWithoutPendingSuccess, haddr, hfilter, eq_comm]
      · intro st
        rw [hfun']
        constructor
        · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
        · intro hr; simp [ListWithoutPendingRefusal, haddr] at hr
    | some filter =>
      have hfun := ServerFlow.authorize_list_without_pending_wildcard_filter method
        source domain1 range filter haddr hfilter
      have hfun' : server.authorize_list_without_pending method source domain1 =
          .ok (.Ok (proceedComplete2 (.FilterParents source.permission.key range)
            (.FilterItems filter.key) (.ListRange range))) := by
        simpa [proceedComplete2] using hfun
      constructor
      · intro p
        rw [hfun', ok_ok_eq_iff]
        simp [ListWithoutPendingSuccess, haddr, hfilter, eq_comm]
      · intro st
        rw [hfun']
        constructor
        · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
        · intro hr; simp [ListWithoutPendingRefusal, haddr] at hr


-- Exact branch characterization of `Server.authorize_wildcard_without_pending`.

def wildcardResolveProceed (source : request.Check) (pattern : domain.Pattern)
    (filter : Option descriptor.Permission) : server.Proceed :=
  match filter with
  | none => proceedComplete1 (.Resolve source.permission.key pattern) .NoChange
  | some perm => proceedComplete2 (.Resolve source.permission.key pattern)
      (.FilterItems perm.key) .NoChange

def WildcardWithoutPendingSuccess (srv : server.Server)
    (method : descriptor.Method) (source : request.Check) (pattern : domain.Pattern)
    (p : server.Proceed) : Prop :=
  ∃ resource, source.target = .Resource resource ∧
    server.contains_rpc method srv.handlers.wildcard_gets = .ok true ∧
    p = wildcardResolveProceed source pattern method.item_filter

def WildcardWithoutPendingRefusal (srv : server.Server)
    (method : descriptor.Method) (source : request.Check) (domain : name.Text)
    (st : server.Status) : Prop :=
  CheckDenialFields domain source st ∧
    (∀ resource, source.target = .Resource resource →
      server.contains_rpc method srv.handlers.wildcard_gets = .ok false)

private theorem wildcard_without_pending_resource_leaf
    (srv : server.Server) (method : descriptor.Method) (source : request.Check)
    (pattern : domain.Pattern) (domain1 : name.Text) (resource : name.Text)
    (htarget : source.target = .Resource resource)
    (hcontains : server.contains_rpc method srv.handlers.wildcard_gets = .ok true) :
    server.Server.authorize_wildcard_without_pending srv method source pattern domain1 =
      .ok (.Ok (wildcardResolveProceed source pattern method.item_filter)) := by
  cases hfilter : method.item_filter with
  | none =>
    have h := ServerFlow.authorize_wildcard_without_pending_resource_ok_none srv
      method source pattern domain1 resource htarget hcontains hfilter
    simpa [wildcardResolveProceed, hfilter, proceedComplete1] using h
  | some filter =>
    have h := ServerFlow.authorize_wildcard_without_pending_resource_ok_filter srv
      method source pattern domain1 resource filter htarget hcontains hfilter
    simpa [wildcardResolveProceed, hfilter, proceedComplete2] using h

private theorem wildcard_without_pending_bind
    (srv : server.Server) (method : descriptor.Method) (source : request.Check)
    (pattern : domain.Pattern) (domain1 : name.Text)
    (hdeny : ∀ resource, source.target = .Resource resource →
      server.contains_rpc method srv.handlers.wildcard_gets = .ok false) :
    server.Server.authorize_wildcard_without_pending srv method source pattern domain1 =
      (do
        let s1 ← server.check_denial domain1 source
        Result.ok (core.result.Result.Err s1)) := by
  rcases source with ⟨permission, target, supplied, address⟩
  cases target with
  | Resource resource =>
    have hfalse := hdeny resource rfl
    simp [server.Server.authorize_wildcard_without_pending, hfalse, bind_ok]
  | Root =>
    simp [server.Server.authorize_wildcard_without_pending, bind_ok]
  | Parent value =>
    simp [server.Server.authorize_wildcard_without_pending, bind_ok]
  | ParentOf value =>
    simp [server.Server.authorize_wildcard_without_pending, bind_ok]

private theorem wildcardWithoutPendingSuccess_false_of_deny
    (srv : server.Server) (method : descriptor.Method) (source : request.Check)
    (pattern : domain.Pattern) (p : server.Proceed)
    (hdeny : ∀ resource, source.target = .Resource resource →
      server.contains_rpc method srv.handlers.wildcard_gets = .ok false) :
    ¬ WildcardWithoutPendingSuccess srv method source pattern p := by
  rintro ⟨resource, htarget, hcontains, _⟩
  have hfalse := hdeny resource htarget
  rw [hcontains] at hfalse
  cases hfalse

private theorem wildcard_without_pending_denial_success_iff
    (srv : server.Server) (method : descriptor.Method) (source : request.Check)
    (pattern : domain.Pattern) (domain1 : name.Text)
    (hbind : server.Server.authorize_wildcard_without_pending srv method source
        pattern domain1 =
      (do
        let s1 ← server.check_denial domain1 source
        Result.ok (core.result.Result.Err s1)))
    (hdeny : ∀ resource, source.target = .Resource resource →
      server.contains_rpc method srv.handlers.wildcard_gets = .ok false) :
    ∀ p : server.Proceed,
      (server.Server.authorize_wildcard_without_pending srv method source
          pattern domain1 = .ok (.Ok p)) ↔
        WildcardWithoutPendingSuccess srv method source pattern p := by
  intro p
  have hfalse := wildcardWithoutPendingSuccess_false_of_deny srv method source
    pattern p hdeny
  cases hden : server.check_denial domain1 source with
  | ok st0 =>
    rw [hbind]
    simp only [hden, bind_ok]
    constructor
    · intro h; exact False.elim (ok_err_ne_ok_ok st0 p h)
    · intro hs; exact False.elim (hfalse hs)
  | fail e =>
    rw [hbind]
    simp [hden]
    exact hfalse
  | exhausted =>
    rw [hbind]
    simp [hden]
    exact hfalse

private theorem wildcard_without_pending_denial_refusal_iff
    (srv : server.Server) (method : descriptor.Method) (source : request.Check)
    (pattern : domain.Pattern) (domain1 : name.Text)
    (hcap : CheckCap source)
    (hbind : server.Server.authorize_wildcard_without_pending srv method source
        pattern domain1 =
      (do
        let s1 ← server.check_denial domain1 source
        Result.ok (core.result.Result.Err s1)))
    (hdeny : ∀ resource, source.target = .Resource resource →
      server.contains_rpc method srv.handlers.wildcard_gets = .ok false) :
    ∀ st : server.Status,
      (server.Server.authorize_wildcard_without_pending srv method source
          pattern domain1 = .ok (.Err st)) ↔
        WildcardWithoutPendingRefusal srv method source domain1 st := by
  intro st
  cases hden : server.check_denial domain1 source with
  | ok st0 =>
    rw [hbind]
    simp only [hden, bind_ok]
    have hfields := checkDenialFields_iff_eq domain1 source st0 st hcap hden
    constructor
    · intro h
      have hst0st : st0 = st := (ok_err_eq_iff st0 st).mp h
      exact ⟨hfields.mpr hst0st.symm, hdeny⟩
    · intro hr
      rcases hr with ⟨hf, _⟩
      have hst : st = st0 := hfields.mp hf
      rw [hst]
  | fail e =>
    rw [hbind]
    simp [hden]
    intro hr
    have heq : server.check_denial domain1 source = .ok st := hr.1.1
    rw [hden] at heq
    cases heq
  | exhausted =>
    rw [hbind]
    simp [hden]
    intro hr
    have heq : server.check_denial domain1 source = .ok st := hr.1.1
    rw [hden] at heq
    cases heq

theorem authorize_wildcard_without_pending_exact
    (srv : server.Server) (method : descriptor.Method) (source : request.Check)
    (pattern : domain.Pattern) (domain1 : name.Text)
    (hcap : CheckCap source) :
    (∀ p : server.Proceed,
      (server.Server.authorize_wildcard_without_pending srv method source
          pattern domain1 = .ok (.Ok p)) ↔
        WildcardWithoutPendingSuccess srv method source pattern p) ∧
    (∀ st : server.Status,
      (server.Server.authorize_wildcard_without_pending srv method source
          pattern domain1 = .ok (.Err st)) ↔
        WildcardWithoutPendingRefusal srv method source domain1 st) := by
  obtain ⟨b, hb, _⟩ := AuthzProof.Rpc.contains_rpc_exact method
    srv.handlers.wildcard_gets
  by_cases htr : ServerFlow.targetIsResource source.target
  · rcases htr with ⟨resource, htarget⟩
    cases b with
    | true =>
      have hfun := wildcard_without_pending_resource_leaf srv method source
        pattern domain1 resource htarget hb
      constructor
      · intro p
        rw [hfun, ok_ok_eq_iff]
        constructor
        · intro hp
          exact ⟨resource, htarget, hb, hp.symm⟩
        · intro hs
          rcases hs with ⟨resource', htarget', hcontains', hp⟩
          exact hp.symm
      · intro st
        rw [hfun]
        constructor
        · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
        · intro hr
          have hdeny := hr.2
          have hf := hdeny resource htarget
          rw [hb] at hf
          cases hf
    | false =>
      have hdeny : ∀ resource', source.target = .Resource resource' →
          server.contains_rpc method srv.handlers.wildcard_gets = .ok false :=
        fun _ _ => hb
      have hbind := wildcard_without_pending_bind srv method source pattern
        domain1 hdeny
      exact ⟨wildcard_without_pending_denial_success_iff srv method source
          pattern domain1 hbind hdeny,
        wildcard_without_pending_denial_refusal_iff srv method source pattern
          domain1 hcap hbind hdeny⟩
  · have hdeny : ∀ resource', source.target = .Resource resource' →
        server.contains_rpc method srv.handlers.wildcard_gets = .ok false :=
      fun resource' ht => False.elim (htr ⟨resource', ht⟩)
    have hbind := wildcard_without_pending_bind srv method source pattern
      domain1 hdeny
    exact ⟨wildcard_without_pending_denial_success_iff srv method source
        pattern domain1 hbind hdeny,
      wildcard_without_pending_denial_refusal_iff srv method source pattern
        domain1 hcap hbind hdeny⟩


-- Common read proceed shapes and first-operation indexing.

def proceedRead0 (read : server.Read) : server.Proceed :=
  ⟨ServerFlow.vec0, .Read read⟩

def proceedRead1 (ob : server.Obligation) (read : server.Read) : server.Proceed :=
  ⟨ServerFlow.vec1 ob, .Read read⟩

def FirstOperation (plan : request.Plan) (source : request.Check) : Prop :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
    plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source

private theorem first_index_exists (v : alloc.vec.Vec request.Check)
    (hne : alloc.vec.Vec.is_empty v = .ok false) :
    ∃ source, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      v (⟨0, by decide⟩ : Std.Usize) = .ok source := by
  have hnil : v.val ≠ [] := by
    intro he
    have : alloc.vec.Vec.is_empty v = .ok true := by
      simp [alloc.vec.Vec.is_empty, he]
    rw [hne] at this
    cases this
  have hpos : (⟨0, by decide⟩ : Std.Usize).val < v.val.length := by
    change 0 < v.val.length
    exact List.length_pos_iff.mpr hnil
  let source : request.Check := v.val[(⟨0, by decide⟩ : Std.Usize).val]'hpos
  refine ⟨source, ?_⟩
  apply Slice.index_usize_eq_ok_iff.mpr
  exact ⟨hpos, rfl⟩

theorem denied_empty_iff_fields (domain key : name.Text) (st : server.Status)
    (hkeyCap : KeyStatusCap key) :
    server.Status.denied domain key ServerFlow.emptyText = .ok st ↔
      DeniedByText domain key ServerFlow.emptyText st := by
  apply denied_eq_iff_fields
  · change (0 : Nat) * 2 + 2 < UScalarTy.Usize.size
    decide
  · have he : ServerFlow.emptyText.val.length = 0 := rfl
    have h := hkeyCap.1
    change permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      0 + resourceTail.val.length < UScalarTy.Usize.size at h
    simp only [he, Nat.mul_zero]
    exact h

theorem maybe_push_item_filter_empty_some (perm : descriptor.Permission) :
    server.maybe_push_item_filter (alloc.vec.Vec.new server.Obligation) (some perm) =
      .ok (ServerFlow.vec1 (.FilterItems perm.key)) := by
  unfold server.maybe_push_item_filter
  simp only [textClone, bind_ok]
  rw [alloc.vec.Vec.push_eq_ok_iff]
  simp [ServerFlow.vec1, alloc.vec.Vec.new]

-- Exact branch characterization of `Server.authorize_custom_without_pending`.

def customFilterCompleteP (target : descriptor.Target) : Prop :=
  target = .Root ∨ ∃ value, target = .Parent value

def CustomCoreSuccess (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain : name.Text)
    (source : request.Check) (p : server.Proceed) : Prop :=
  match source.address with
  | .Unbound => False
  | .Concrete target_name =>
    match method.item_filter with
    | none =>
      ∃ denial kind,
        server.check_denial domain source = .ok denial ∧
        server.custom_read_kind method = .ok kind ∧
        p = proceedRead0
          (ServerFlow.readInput rules srv.errors kind plan target_name denial false
            ServerFlow.vec0 revision.bytes caller.subject_context)
    | some filter =>
      (customFilterCompleteP source.target ∧
        p = proceedComplete1 (.FilterItems filter.key) .NoChange) ∨
      (¬ customFilterCompleteP source.target ∧
        ∃ denial kind,
          server.check_denial domain source = .ok denial ∧
          server.custom_read_kind method = .ok kind ∧
          p = proceedRead1 (.FilterItems filter.key)
            (ServerFlow.readInput rules srv.errors kind plan target_name denial false
              ServerFlow.vec0 revision.bytes caller.subject_context))
  | .Wildcard pattern =>
    match method.item_filter with
    | some filter =>
      p = proceedComplete2
        (.FilterParents source.permission.key pattern)
        (.FilterItems filter.key) (.ListRange pattern)
    | none =>
      ∃ resource, source.target = .Resource resource ∧
        p = proceedComplete1 (.Resolve source.permission.key pattern) .NoChange

def CustomWithoutPendingSuccess (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain : name.Text)
    (p : server.Proceed) : Prop :=
  (method.server_streaming = true ∧ p = proceedComplete0 .OpenStream) ∨
  (method.server_streaming = false ∧
    ∃ source, FirstOperation plan source ∧
      CustomCoreSuccess srv method plan rules caller revision domain source p)

def CustomCoreRefusal (domain : name.Text) (method : descriptor.Method)
    (source : request.Check) (st : server.Status) : Prop :=
  match source.address with
  | .Unbound => CheckDenialFields domain source st
  | .Concrete _ => False
  | .Wildcard pattern =>
    method.item_filter = none ∧
      (∀ resource, source.target ≠ .Resource resource) ∧
      CheckDenialFields domain source st

def CustomWithoutPendingRefusal (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain : name.Text)
    (st : server.Status) : Prop :=
  method.server_streaming = false ∧
    ((plan.operation.val = [] ∧
        DeniedByText domain (methodKeySpec method) ServerFlow.emptyText st) ∨
      ∃ source, FirstOperation plan source ∧
        CustomCoreRefusal domain method source st)


theorem customFilterCompleteTarget_true_iff (target : descriptor.Target) :
    customFilterCompleteTarget target = true ↔ customFilterCompleteP target := by
  cases target <;> simp [customFilterCompleteTarget, customFilterCompleteP]

theorem customFilterCompleteTarget_false_iff (target : descriptor.Target) :
    customFilterCompleteTarget target = false ↔ ¬ customFilterCompleteP target := by
  have htrue := customFilterCompleteTarget_true_iff target
  constructor
  · intro h hp
    have ht : customFilterCompleteTarget target = true := htrue.mpr hp
    rw [h] at ht
    cases ht
  · intro h
    cases hb : customFilterCompleteTarget target with
    | false => rfl
    | true => exact False.elim (h (htrue.mp hb))

theorem firstOperation_false_of_nil (plan : request.Plan) (source : request.Check)
    (h : plan.operation.val = []) : ¬ FirstOperation plan source := by
  intro hf
  rcases Slice.index_usize_eq_ok_iff.mp hf with ⟨hlt, _⟩
  simp [h] at hlt

-- Branch lemmas for `authorize_custom_without_pending`.

private theorem custom_unbound_bind
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain : name.Text) (source : request.Check)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hindex : FirstOperation plan source)
    (haddr : source.address = .Unbound) :
    server.Server.authorize_custom_without_pending srv method plan rules caller
        revision domain =
      (do
        let s1 ← server.check_denial domain source
        Result.ok (core.result.Result.Err s1)) := by
  unfold server.Server.authorize_custom_without_pending
  simp only [hstream, Bool.false_eq_true, ite_false, hempty, bind_ok]
  rw [hindex]
  simp [haddr, bind_ok]

private theorem custom_unbound_exact
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain : name.Text) (source : request.Check)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hindex : FirstOperation plan source)
    (haddr : source.address = .Unbound)
    (hcap : CheckCap source) :
    (∀ p : server.Proceed,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Ok p)) ↔
        CustomCoreSuccess srv method plan rules caller revision domain source p) ∧
    (∀ st : server.Status,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Err st)) ↔
        CustomCoreRefusal domain method source st) := by
  have hbind := custom_unbound_bind srv method plan rules caller revision
    domain source hstream hempty hindex haddr
  constructor
  · intro p
    have hfalse : ¬ CustomCoreSuccess srv method plan rules caller revision
        domain source p := by
      simp [CustomCoreSuccess, haddr]
    cases hden : server.check_denial domain source with
    | ok st0 =>
      rw [hbind]
      simp only [hden, bind_ok]
      constructor
      · intro h; exact False.elim (ok_err_ne_ok_ok st0 p h)
      · intro hs; exact False.elim (hfalse hs)
    | fail e =>
      rw [hbind]
      simp [hden]
      exact hfalse
    | exhausted =>
      rw [hbind]
      simp [hden]
      exact hfalse
  · intro st
    have href : CustomCoreRefusal domain method source st ↔
        CheckDenialFields domain source st := by
      simp [CustomCoreRefusal, haddr]
    rw [href]
    cases hden : server.check_denial domain source with
    | ok st0 =>
      rw [hbind]
      simp only [hden, bind_ok]
      have hfields := checkDenialFields_iff_eq domain source st0 st hcap hden
      constructor
      · intro h
        have hst0st : st0 = st := (ok_err_eq_iff st0 st).mp h
        exact hfields.mpr hst0st.symm
      · intro hf
        have hst : st = st0 := hfields.mp hf
        rw [hst]
    | fail e =>
      rw [hbind]
      simp [hden]
      intro hf
      have heq : server.check_denial domain source = .ok st := hf.1
      rw [hden] at heq
      cases heq
    | exhausted =>
      rw [hbind]
      simp [hden]
      intro hf
      have heq : server.check_denial domain source = .ok st := hf.1
      rw [hden] at heq
      cases heq

private theorem custom_streaming_exact
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain : name.Text)
    (hstream : method.server_streaming = true) :
    (∀ p : server.Proceed,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Ok p)) ↔
        CustomWithoutPendingSuccess srv method plan rules caller revision
          domain p) ∧
    (∀ st : server.Status,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Err st)) ↔
        CustomWithoutPendingRefusal srv method plan rules caller revision
          domain st) := by
  have hfun := ServerFlow.authorize_custom_streaming srv method plan rules caller
    revision domain hstream
  have hfun' : server.Server.authorize_custom_without_pending srv method plan
      rules caller revision domain = .ok (.Ok (proceedComplete0 .OpenStream)) := by
    simpa [proceedComplete0] using hfun
  constructor
  · intro p
    rw [hfun', ok_ok_eq_iff]
    constructor
    · intro hp
      exact Or.inl ⟨hstream, hp.symm⟩
    · intro hs
      rcases hs with ⟨_, hp⟩ | ⟨hfalse, _⟩
      · exact hp.symm
      · exact False.elim (by rw [hstream] at hfalse; cases hfalse)
  · intro st
    rw [hfun']
    constructor
    · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
    · intro hr
      have hfalse : method.server_streaming = false := hr.1
      rw [hstream] at hfalse
      cases hfalse


private theorem custom_concrete_exact
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain : name.Text) (source : request.Check)
    (target_name : name.Name)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hindex : FirstOperation plan source)
    (haddr : source.address = .Concrete target_name)
    (hcap : CheckCap source) :
    (∀ p : server.Proceed,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Ok p)) ↔
        CustomCoreSuccess srv method plan rules caller revision domain source p) ∧
    (∀ st : server.Status,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Err st)) ↔
        CustomCoreRefusal domain method source st) := by
  obtain ⟨bd, bw, kind, hd, hw, hkind, _, _, _⟩ := custom_read_kind_total method
  obtain ⟨st0, _, hdenTotal0, _, _, _, _, _, _⟩ :=
    check_denial_total domain source hcap.1 hcap.2.1 hcap.2.2
  have hdenTotal : ∃ st, server.check_denial domain source = .ok st := ⟨st0, hdenTotal0⟩
  have hfail : ∀ st, ¬ CustomCoreRefusal domain method source st := by
    intro st
    simp [CustomCoreRefusal, haddr]
  constructor
  · intro p
    cases hfilter : method.item_filter with
    | none =>
      cases hden : server.check_denial domain source with
      | ok denial =>
        have hfun := ServerFlow.authorize_custom_concrete_none srv method plan
          rules caller revision domain source target_name denial kind hstream
          hempty hindex haddr hfilter hkind hden
        have hfun' : server.Server.authorize_custom_without_pending srv method
            plan rules caller revision domain =
            .ok (.Ok (proceedRead0 (ServerFlow.readInput rules srv.errors kind
              plan target_name denial false ServerFlow.vec0 revision.bytes
              caller.subject_context))) := by
          simpa [proceedRead0] using hfun
        rw [hfun', ok_ok_eq_iff]
        simp only [CustomCoreSuccess, haddr, hfilter]
        constructor
        · intro hp
          exact ⟨denial, kind, hden, hkind, hp.symm⟩
        · intro hs
          rcases hs with ⟨denial', kind', hden', hkind', hp⟩
          have hdEq : denial' = denial := by
            have heq : Result.ok denial' = Result.ok denial := hden'.symm.trans hden
            injection heq
          have hkEq : kind' = kind := by
            have heq : Result.ok kind' = Result.ok kind := hkind'.symm.trans hkind
            injection heq
          subst hdEq
          subst hkEq
          exact hp.symm
      | fail e =>
        obtain ⟨st, hst⟩ := hdenTotal
        rw [hden] at hst
        cases hst
      | exhausted =>
        obtain ⟨st, hst⟩ := hdenTotal
        rw [hden] at hst
        cases hst
    | some filter =>
      by_cases hc : customFilterCompleteP source.target
      · have hcompT : customFilterCompleteTarget source.target = true :=
          (customFilterCompleteTarget_true_iff _).mpr hc
        have hfun := ServerFlow.authorize_custom_concrete_filter_complete srv
          method plan rules caller revision domain source target_name filter
          hstream hempty hindex haddr hfilter hcompT
        have hfun' : server.Server.authorize_custom_without_pending srv method
            plan rules caller revision domain =
            .ok (.Ok (proceedComplete1 (.FilterItems filter.key) .NoChange)) := by
          simpa [proceedComplete1] using hfun
        rw [hfun', ok_ok_eq_iff]
        simp only [CustomCoreSuccess, haddr, hfilter]
        constructor
        · intro hp
          exact Or.inl ⟨hc, hp.symm⟩
        · intro hs
          rcases hs with ⟨_, hp⟩ | ⟨hnot, _⟩
          · exact hp.symm
          · exact False.elim (hnot hc)
      · have hcompF : customFilterCompleteTarget source.target = false :=
          (customFilterCompleteTarget_false_iff _).mpr hc
        cases hden : server.check_denial domain source with
        | ok denial =>
          have hfun := ServerFlow.authorize_custom_concrete_filter_read srv
            method plan rules caller revision domain source target_name filter
            denial kind hstream hempty hindex haddr hfilter hcompF hkind hden
          have hfun' : server.Server.authorize_custom_without_pending srv method
              plan rules caller revision domain =
              .ok (.Ok (proceedRead1 (.FilterItems filter.key)
                (ServerFlow.readInput rules srv.errors kind plan target_name
                  denial false ServerFlow.vec0 revision.bytes caller.subject_context))) := by
            simpa [proceedRead1] using hfun
          rw [hfun', ok_ok_eq_iff]
          simp only [CustomCoreSuccess, haddr, hfilter]
          constructor
          · intro hp
            exact Or.inr ⟨hc, denial, kind, hden, hkind, hp.symm⟩
          · intro hs
            rcases hs with ⟨hcomp, _⟩ | ⟨_, denial', kind', hden', hkind', hp⟩
            · exact False.elim (hc hcomp)
            · have hdEq : denial' = denial := by
                have heq : Result.ok denial' = Result.ok denial := hden'.symm.trans hden
                injection heq
              have hkEq : kind' = kind := by
                have heq : Result.ok kind' = Result.ok kind := hkind'.symm.trans hkind
                injection heq
              subst hdEq
              subst hkEq
              exact hp.symm
        | fail e =>
          obtain ⟨st, hst⟩ := hdenTotal
          rw [hden] at hst
          cases hst
        | exhausted =>
          obtain ⟨st, hst⟩ := hdenTotal
          rw [hden] at hst
          cases hst
  · intro st
    cases hfilter : method.item_filter with
    | none =>
      cases hden : server.check_denial domain source with
      | ok denial =>
        have hfun := ServerFlow.authorize_custom_concrete_none srv method plan
          rules caller revision domain source target_name denial kind hstream
          hempty hindex haddr hfilter hkind hden
        have hfun' : server.Server.authorize_custom_without_pending srv method
            plan rules caller revision domain =
            .ok (.Ok (proceedRead0 (ServerFlow.readInput rules srv.errors kind
              plan target_name denial false ServerFlow.vec0 revision.bytes
              caller.subject_context))) := by
          simpa [proceedRead0] using hfun
        rw [hfun']
        constructor
        · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
        · intro hr; exact False.elim (hfail st hr)
      | fail e =>
        obtain ⟨st', hst'⟩ := hdenTotal
        rw [hden] at hst'
        cases hst'
      | exhausted =>
        obtain ⟨st', hst'⟩ := hdenTotal
        rw [hden] at hst'
        cases hst'
    | some filter =>
      by_cases hc : customFilterCompleteP source.target
      · have hcompT : customFilterCompleteTarget source.target = true :=
          (customFilterCompleteTarget_true_iff _).mpr hc
        have hfun := ServerFlow.authorize_custom_concrete_filter_complete srv
          method plan rules caller revision domain source target_name filter
          hstream hempty hindex haddr hfilter hcompT
        have hfun' : server.Server.authorize_custom_without_pending srv method
            plan rules caller revision domain =
            .ok (.Ok (proceedComplete1 (.FilterItems filter.key) .NoChange)) := by
          simpa [proceedComplete1] using hfun
        rw [hfun']
        constructor
        · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
        · intro hr; exact False.elim (hfail st hr)
      · have hcompF : customFilterCompleteTarget source.target = false :=
          (customFilterCompleteTarget_false_iff _).mpr hc
        cases hden : server.check_denial domain source with
        | ok denial =>
          have hfun := ServerFlow.authorize_custom_concrete_filter_read srv
            method plan rules caller revision domain source target_name filter
            denial kind hstream hempty hindex haddr hfilter hcompF hkind hden
          have hfun' : server.Server.authorize_custom_without_pending srv method
              plan rules caller revision domain =
              .ok (.Ok (proceedRead1 (.FilterItems filter.key)
                (ServerFlow.readInput rules srv.errors kind plan target_name
                  denial false ServerFlow.vec0 revision.bytes caller.subject_context))) := by
            simpa [proceedRead1] using hfun
          rw [hfun']
          constructor
          · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
          · intro hr; exact False.elim (hfail st hr)
        | fail e =>
          obtain ⟨st', hst'⟩ := hdenTotal
          rw [hden] at hst'
          cases hst'
        | exhausted =>
          obtain ⟨st', hst'⟩ := hdenTotal
          rw [hden] at hst'
          cases hst'


private theorem custom_wildcard_exact
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain : name.Text) (source : request.Check)
    (pattern : authz.domain.Pattern)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hindex : FirstOperation plan source)
    (haddr : source.address = .Wildcard pattern)
    (hcap : CheckCap source) :
    (∀ p : server.Proceed,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Ok p)) ↔
        CustomCoreSuccess srv method plan rules caller revision domain source p) ∧
    (∀ st : server.Status,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Err st)) ↔
        CustomCoreRefusal domain method source st) := by
  obtain ⟨st0, _, hdenTotal0, _, _, _, _, _, _⟩ :=
    check_denial_total domain source hcap.1 hcap.2.1 hcap.2.2
  have hdenTotal : ∃ st, server.check_denial domain source = .ok st := ⟨st0, hdenTotal0⟩
  by_cases htr : ServerFlow.targetIsResource source.target
  · rcases htr with ⟨resource, htarget⟩
    constructor
    · intro p
      cases hfilter : method.item_filter with
      | some filter =>
        have hfun := ServerFlow.authorize_custom_wildcard_filter srv method
          plan rules caller revision domain source pattern filter hstream
          hempty hindex haddr hfilter
        have hfun' : server.Server.authorize_custom_without_pending srv method
            plan rules caller revision domain =
            .ok (.Ok (proceedComplete2
              (.FilterParents source.permission.key pattern)
              (.FilterItems filter.key) (.ListRange pattern))) := by
          simpa [proceedComplete2] using hfun
        rw [hfun', ok_ok_eq_iff]
        simp [CustomCoreSuccess, haddr, hfilter, eq_comm]
      | none =>
        have hfun := ServerFlow.authorize_custom_wildcard_none_resolve srv
          method plan rules caller revision domain source pattern resource
          hstream hempty hindex haddr hfilter htarget
        have hfun' : server.Server.authorize_custom_without_pending srv method
            plan rules caller revision domain =
            .ok (.Ok (proceedComplete1
              (.Resolve source.permission.key pattern) .NoChange)) := by
          simpa [proceedComplete1] using hfun
        rw [hfun', ok_ok_eq_iff]
        simp only [CustomCoreSuccess, haddr, hfilter]
        constructor
        · intro hp
          exact ⟨resource, htarget, hp.symm⟩
        · intro hs
          rcases hs with ⟨resource', htarget', hp⟩
          exact hp.symm
    · intro st
      have hrefFalse : ¬ CustomCoreRefusal domain method source st := by
        simp only [CustomCoreRefusal, haddr]
        rintro ⟨_, hnone, _⟩
        exact hnone resource htarget
      cases hfilter : method.item_filter with
      | some filter =>
        have hfun := ServerFlow.authorize_custom_wildcard_filter srv method
          plan rules caller revision domain source pattern filter hstream
          hempty hindex haddr hfilter
        have hfun' : server.Server.authorize_custom_without_pending srv method
            plan rules caller revision domain =
            .ok (.Ok (proceedComplete2
              (.FilterParents source.permission.key pattern)
              (.FilterItems filter.key) (.ListRange pattern))) := by
          simpa [proceedComplete2] using hfun
        rw [hfun']
        constructor
        · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
        · intro hr; exact False.elim (hrefFalse hr)
      | none =>
        have hfun := ServerFlow.authorize_custom_wildcard_none_resolve srv
          method plan rules caller revision domain source pattern resource
          hstream hempty hindex haddr hfilter htarget
        have hfun' : server.Server.authorize_custom_without_pending srv method
            plan rules caller revision domain =
            .ok (.Ok (proceedComplete1
              (.Resolve source.permission.key pattern) .NoChange)) := by
          simpa [proceedComplete1] using hfun
        rw [hfun']
        constructor
        · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
        · intro hr; exact False.elim (hrefFalse hr)
  · have hnotres : ∀ resource, source.target ≠ .Resource resource := by
      intro resource ht
      exact htr ⟨resource, ht⟩
    constructor
    · intro p
      cases hfilter : method.item_filter with
      | some filter =>
        have hfun := ServerFlow.authorize_custom_wildcard_filter srv method
          plan rules caller revision domain source pattern filter hstream
          hempty hindex haddr hfilter
        have hfun' : server.Server.authorize_custom_without_pending srv method
            plan rules caller revision domain =
            .ok (.Ok (proceedComplete2
              (.FilterParents source.permission.key pattern)
              (.FilterItems filter.key) (.ListRange pattern))) := by
          simpa [proceedComplete2] using hfun
        rw [hfun', ok_ok_eq_iff]
        simp [CustomCoreSuccess, haddr, hfilter, eq_comm]
      | none =>
        -- denial branch, check_denial succeeds under hcap
        obtain ⟨denial, hden⟩ : ∃ denial, server.check_denial domain source =
            .ok denial := hdenTotal
        have hfun := ServerFlow.authorize_custom_wildcard_none_denied srv
          method plan rules caller revision domain source pattern denial
          hstream hempty hindex haddr hfilter htr hden
        have hfun' : server.Server.authorize_custom_without_pending srv method
            plan rules caller revision domain = .ok (.Err denial) := hfun
        rw [hfun']
        constructor
        · intro h; exact False.elim (ok_err_ne_ok_ok denial p h)
        · intro hs
          simp only [CustomCoreSuccess, haddr, hfilter] at hs
          rcases hs with ⟨resource, htarget, _⟩
          exact False.elim (hnotres resource htarget)
    · intro st
      cases hfilter : method.item_filter with
      | some filter =>
        have hfun := ServerFlow.authorize_custom_wildcard_filter srv method
          plan rules caller revision domain source pattern filter hstream
          hempty hindex haddr hfilter
        have hfun' : server.Server.authorize_custom_without_pending srv method
            plan rules caller revision domain =
            .ok (.Ok (proceedComplete2
              (.FilterParents source.permission.key pattern)
              (.FilterItems filter.key) (.ListRange pattern))) := by
          simpa [proceedComplete2] using hfun
        rw [hfun']
        simp only [CustomCoreRefusal, haddr, hfilter, reduceCtorEq]
        simp
      | none =>
        cases hden : server.check_denial domain source with
        | ok denial =>
          have hfun := ServerFlow.authorize_custom_wildcard_none_denied srv
            method plan rules caller revision domain source pattern denial
            hstream hempty hindex haddr hfilter htr hden
          have hfun' : server.Server.authorize_custom_without_pending srv method
              plan rules caller revision domain = .ok (.Err denial) := hfun
          rw [hfun']
          have hfields := checkDenialFields_iff_eq domain source denial st hcap hden
          simp only [CustomCoreRefusal, haddr, hfilter]
          constructor
          · intro h
            have hst : denial = st := (ok_err_eq_iff denial st).mp h
            exact ⟨trivial, hnotres, hfields.mpr hst.symm⟩
          · intro hr
            rcases hr with ⟨_, hrest⟩
            rcases hrest with ⟨_, hf⟩
            have hst : st = denial := hfields.mp hf
            rw [hst]
        | fail e =>
          obtain ⟨st', hst'⟩ := hdenTotal
          rw [hden] at hst'
          cases hst'
        | exhausted =>
          obtain ⟨st', hst'⟩ := hdenTotal
          rw [hden] at hst'
          cases hst'


theorem firstOperation_unique {plan : request.Plan} {source source' : request.Check}
    (h : FirstOperation plan source) (h' : FirstOperation plan source') :
    source = source' := by
  have heq : Result.ok source = Result.ok source' := h.symm.trans h'
  injection heq

theorem firstOperation_mem (plan : request.Plan) (source : request.Check)
    (h : FirstOperation plan source) : source ∈ plan.operation.val := by
  unfold FirstOperation alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice at h
  rcases Slice.index_usize_eq_ok_iff.mp h with ⟨hlt, hget⟩
  rw [← hget]
  exact List.getElem_mem hlt

private theorem custom_empty_exact
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain : name.Text)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok true)
    (hkeyCap : KeyStatusCap (methodKeySpec method)) :
    (∀ p : server.Proceed,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Ok p)) ↔
        CustomWithoutPendingSuccess srv method plan rules caller revision
          domain p) ∧
    (∀ st : server.Status,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Err st)) ↔
        CustomWithoutPendingRefusal srv method plan rules caller revision
          domain st) := by
  have hnil : plan.operation.val = [] := by
    cases hv : plan.operation.val with
    | nil => rfl
    | cons x xs =>
      have hfalse : alloc.vec.Vec.is_empty plan.operation = .ok false := by
        simp [alloc.vec.Vec.is_empty, hv]
      rw [hempty] at hfalse
      cases hfalse
  let key := methodKeySpec method
  have hkey : server.method_key method = .ok key := method_key_exact method
  have hdiag : ServerFlow.emptyText.val.length * 2 + 2 < UScalarTy.Usize.size := by
    change (0 : Nat) * 2 + 2 < UScalarTy.Usize.size
    decide
  have hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + ServerFlow.emptyText.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size := by
    have h := hkeyCap.1
    change permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      0 + resourceTail.val.length < UScalarTy.Usize.size at h
    change permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      0 + resourceTail.val.length < UScalarTy.Usize.size
    exact h
  obtain ⟨st0, resource, hden0, hcode0, hreason0, hdomain0, hperm0,
    hres0, hdiagEq0, hlen0⟩ :=
    denied_total domain key ServerFlow.emptyText hdiag hroom
  have hnoop : ¬ ∃ source, FirstOperation plan source := by
    rintro ⟨source, hf⟩
    exact firstOperation_false_of_nil plan source hnil hf
  have hsuccFalse : ∀ p, ¬ CustomWithoutPendingSuccess srv method plan rules
      caller revision domain p := by
    intro p hs
    rcases hs with ⟨hst, _⟩ | ⟨_, source, hf, _⟩
    · rw [hstream] at hst; cases hst
    · exact hnoop ⟨source, hf⟩
  have hrefIff : ∀ st, CustomWithoutPendingRefusal srv method plan rules caller
      revision domain st ↔
        DeniedByText domain key ServerFlow.emptyText st := by
    intro st
    constructor
    · intro hr
      rcases hr with ⟨_, hdisj⟩
      rcases hdisj with ⟨_, hd⟩ | ⟨source, hf, _⟩
      · exact hd
      · exact False.elim (hnoop ⟨source, hf⟩)
    · intro hd
      exact ⟨hstream, Or.inl ⟨hnil, hd⟩⟩
  constructor
  · intro p
    have hfunFalse : server.Server.authorize_custom_without_pending srv method
        plan rules caller revision domain ≠ .ok (.Ok p) := by
      -- the empty-operation branch constructs either an error, a failure or exhaustion
      cases hden : server.Status.denied domain key ServerFlow.emptyText with
      | ok st =>
        have hfun := ServerFlow.authorize_custom_empty_operation srv method plan
          rules caller revision domain key st hstream hempty hkey hden
        rw [hfun]
        exact ok_err_ne_ok_ok st p
      | fail e =>
        rw [hden] at hden0
        cases hden0
      | exhausted =>
        rw [hden] at hden0
        cases hden0
    constructor
    · intro h; exact False.elim (hfunFalse h)
    · intro hs; exact False.elim (hsuccFalse p hs)
  · intro st
    rw [hrefIff]
    cases hden : server.Status.denied domain key ServerFlow.emptyText with
    | ok stden =>
      have hfun := ServerFlow.authorize_custom_empty_operation srv method plan
        rules caller revision domain key stden hstream hempty hkey hden
      rw [hfun]
      have hspec0 := (denied_empty_iff_fields domain key stden hkeyCap).mp hden
      constructor
      · intro h
        have hst : stden = st := (ok_err_eq_iff stden st).mp h
        rw [← hst]
        exact hspec0
      · intro hd
        have hspecSt : server.Status.denied domain key ServerFlow.emptyText = .ok st :=
          (denied_empty_iff_fields domain key st hkeyCap).mpr hd
        have heq : Result.ok stden = Result.ok st := hden.symm.trans hspecSt
        injection heq with hst
        rw [hst]
    | fail e =>
      rw [hden] at hden0
      cases hden0
    | exhausted =>
      rw [hden] at hden0
      cases hden0

theorem authorize_custom_without_pending_exact
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain : name.Text)
    (hkeyCap : KeyStatusCap (methodKeySpec method))
    (hplanCap : ∀ c ∈ plan.operation.val, CheckCap c) :
    (∀ p : server.Proceed,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Ok p)) ↔
        CustomWithoutPendingSuccess srv method plan rules caller revision
          domain p) ∧
    (∀ st : server.Status,
      (server.Server.authorize_custom_without_pending srv method plan rules
          caller revision domain = .ok (.Err st)) ↔
        CustomWithoutPendingRefusal srv method plan rules caller revision
          domain st) := by
  cases hstream : method.server_streaming with
  | true =>
    exact custom_streaming_exact srv method plan rules caller revision domain hstream
  | false =>
    obtain ⟨b, hb⟩ := vec_is_empty_exists plan.operation
    cases b with
    | true =>
      exact custom_empty_exact srv method plan rules caller revision domain
        hstream hb hkeyCap
    | false =>
      obtain ⟨source, hindex⟩ := first_index_exists plan.operation hb
      have hmem := firstOperation_mem plan source hindex
      have hcap := hplanCap source hmem
      have hnil : plan.operation.val ≠ [] := by
        intro hv
        have htrue : alloc.vec.Vec.is_empty plan.operation = .ok true := by
          simp [alloc.vec.Vec.is_empty, hv]
        rw [hb] at htrue
        cases htrue
      have hsuccRel : ∀ p, CustomWithoutPendingSuccess srv method plan rules
          caller revision domain p ↔
            CustomCoreSuccess srv method plan rules caller revision domain
              source p := by
        intro p
        constructor
        · intro hs
          rcases hs with ⟨hst, _⟩ | ⟨_, source', hf, hcs⟩
          · rw [hstream] at hst; cases hst
          · have hsource : source' = source :=
              firstOperation_unique hf hindex
            subst hsource
            exact hcs
        · intro hcs
          exact Or.inr ⟨hstream, source, hindex, hcs⟩
      have hrefRel : ∀ st, CustomWithoutPendingRefusal srv method plan rules
          caller revision domain st ↔
            CustomCoreRefusal domain method source st := by
        intro st
        constructor
        · intro hr
          rcases hr with ⟨_, hdisj⟩
          rcases hdisj with ⟨hval, _⟩ | ⟨source', hf, hcr⟩
          · exact False.elim (hnil hval)
          · have hsource : source' = source :=
              firstOperation_unique hf hindex
            subst hsource
            exact hcr
        · intro hcr
          exact ⟨hstream, Or.inr ⟨source, hindex, hcr⟩⟩
      cases haddr : source.address with
      | Unbound =>
        have hcore := custom_unbound_exact srv method plan rules caller
          revision domain source hstream hb hindex haddr hcap
        constructor
        · intro p
          constructor
          · intro h; exact (hsuccRel p).mpr ((hcore.1 p).mp h)
          · intro hs; exact (hcore.1 p).mpr ((hsuccRel p).mp hs)
        · intro st
          constructor
          · intro h; exact (hrefRel st).mpr ((hcore.2 st).mp h)
          · intro hr; exact (hcore.2 st).mpr ((hrefRel st).mp hr)
      | Concrete target_name =>
        have hcore := custom_concrete_exact srv method plan rules caller
          revision domain source target_name hstream hb hindex haddr hcap
        constructor
        · intro p
          constructor
          · intro h; exact (hsuccRel p).mpr ((hcore.1 p).mp h)
          · intro hs; exact (hcore.1 p).mpr ((hsuccRel p).mp hs)
        · intro st
          constructor
          · intro h; exact (hrefRel st).mpr ((hcore.2 st).mp h)
          · intro hr; exact (hcore.2 st).mpr ((hrefRel st).mp hr)
      | Wildcard pattern =>
        have hcore := custom_wildcard_exact srv method plan rules caller
          revision domain source pattern hstream hb hindex haddr hcap
        constructor
        · intro p
          constructor
          · intro h; exact (hsuccRel p).mpr ((hcore.1 p).mp h)
          · intro hs; exact (hcore.1 p).mpr ((hsuccRel p).mp hs)
        · intro st
          constructor
          · intro h; exact (hrefRel st).mpr ((hcore.2 st).mp h)
          · intro hr; exact (hcore.2 st).mpr ((hrefRel st).mp hr)


-- Exact branch characterization of `Server.authorize_without_pending`.

theorem standard_eq_list_true_iff (op : descriptor.Standard) :
    descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq op .List = .ok true ↔
      op = .List := by
  cases op <;>
    simp [descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq,
      descriptor.Standard.read_discriminant]

theorem standard_eq_list_false_iff (op : descriptor.Standard) :
    descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq op .List = .ok false ↔
      op ≠ .List := by
  cases op <;>
    simp [descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq,
      descriptor.Standard.read_discriminant]

def StandardCoreSuccess (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain : name.Text)
    (address : descriptor.Address) (source : request.Check)
    (p : server.Proceed) : Prop :=
  (method.server_streaming = true ∧ p = proceedComplete0 .OpenStream) ∨
  (method.server_streaming = false ∧
    ((address.operation = .List ∧
        ListWithoutPendingSuccess method source p) ∨
      (address.operation ≠ .List ∧
        (match source.address with
         | .Unbound => False
         | .Concrete name1 =>
           ∃ denial,
             server.check_denial domain source = .ok denial ∧
             p = proceedRead0
               (ServerFlow.readInput rules srv.errors
                 (readKindForSpec address.operation) plan name1 denial true
                 ServerFlow.vec0 revision.bytes caller.subject_context)
         | .Wildcard pattern =>
           WildcardWithoutPendingSuccess srv method source pattern p))))

def StandardCoreRefusal (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain : name.Text)
    (address : descriptor.Address) (source : request.Check)
    (st : server.Status) : Prop :=
  method.server_streaming = false ∧
    ((address.operation = .List ∧
        ListWithoutPendingRefusal domain source st) ∨
      (address.operation ≠ .List ∧
        (match source.address with
         | .Unbound => CheckDenialFields domain source st
         | .Concrete _ => False
         | .Wildcard pattern =>
           WildcardWithoutPendingRefusal srv method source domain st)))

def WithoutPendingSuccess (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain : name.Text)
    (p : server.Proceed) : Prop :=
  match method.address with
  | none => CustomWithoutPendingSuccess srv method plan rules caller revision domain p
  | some address =>
    ∃ source, FirstOperation plan source ∧
      StandardCoreSuccess srv method plan rules caller revision domain address source p

def WithoutPendingRefusal (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain : name.Text)
    (st : server.Status) : Prop :=
  match method.address with
  | none => CustomWithoutPendingRefusal srv method plan rules caller revision domain st
  | some address =>
    ∃ source, FirstOperation plan source ∧
      StandardCoreRefusal srv method plan rules caller revision domain address source st


theorem authorize_without_pending_exact
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain : name.Text)
    (hkeyCap : KeyStatusCap (methodKeySpec method))
    (hplanCap : ∀ c ∈ plan.operation.val, CheckCap c)
    (hnonempty : alloc.vec.Vec.is_empty plan.operation = .ok false) :
    (∀ p : server.Proceed,
      (server.Server.authorize_without_pending srv method plan rules caller
          revision domain = .ok (.Ok p)) ↔
        WithoutPendingSuccess srv method plan rules caller revision domain p) ∧
    (∀ st : server.Status,
      (server.Server.authorize_without_pending srv method plan rules caller
          revision domain = .ok (.Err st)) ↔
        WithoutPendingRefusal srv method plan rules caller revision domain st) := by
  cases haddr : method.address with
  | none =>
    have hcustom := authorize_custom_without_pending_exact srv method plan
      rules caller revision domain hkeyCap hplanCap
    constructor
    · intro p
      rw [ServerFlow.authorize_without_pending_custom srv method plan rules
        caller revision domain haddr]
      simp only [WithoutPendingSuccess, haddr]
      exact hcustom.1 p
    · intro st
      rw [ServerFlow.authorize_without_pending_custom srv method plan rules
        caller revision domain haddr]
      simp only [WithoutPendingRefusal, haddr]
      exact hcustom.2 st
  | some address =>
    obtain ⟨source, hindex⟩ := first_index_exists plan.operation hnonempty
    have hmem := firstOperation_mem plan source hindex
    have hcap := hplanCap source hmem
    have hkind := read_kind_for_exact address.operation
    obtain ⟨st0, _, hdenTotal0, _, _, _, _, _, _⟩ :=
      check_denial_total domain source hcap.1 hcap.2.1 hcap.2.2
    have hdenTotal : ∃ st, server.check_denial domain source = .ok st :=
      ⟨st0, hdenTotal0⟩
    have hwrapSucc : ∀ p : server.Proceed,
        (∃ s, FirstOperation plan s ∧
          StandardCoreSuccess srv method plan rules caller revision domain
            address s p) ↔
          StandardCoreSuccess srv method plan rules caller revision domain
            address source p := by
      intro p
      constructor
      · rintro ⟨s, hf, hcs⟩
        have hs : s = source := firstOperation_unique hf hindex
        subst hs
        exact hcs
      · intro hcs; exact ⟨source, hindex, hcs⟩
    have hwrapRef : ∀ st : server.Status,
        (∃ s, FirstOperation plan s ∧
          StandardCoreRefusal srv method plan rules caller revision domain
            address s st) ↔
          StandardCoreRefusal srv method plan rules caller revision domain
            address source st := by
      intro st
      constructor
      · rintro ⟨s, hf, hcs⟩
        have hs : s = source := firstOperation_unique hf hindex
        subst hs
        exact hcs
      · intro hcs; exact ⟨source, hindex, hcs⟩
    cases hstream : method.server_streaming with
    | true =>
      have hfun := ServerFlow.authorize_without_pending_streaming srv method
        plan rules caller revision domain address source
        (readKindForSpec address.operation) haddr hindex hkind hstream
      have hfun' : server.Server.authorize_without_pending srv method plan
          rules caller revision domain =
          .ok (.Ok (proceedComplete0 .OpenStream)) := by
        simpa [proceedComplete0] using hfun
      constructor
      · intro p
        rw [hfun', ok_ok_eq_iff]
        simp only [WithoutPendingSuccess, haddr, hwrapSucc p]
        simp [StandardCoreSuccess, hstream, eq_comm]
      · intro st
        rw [hfun']
        simp only [WithoutPendingRefusal, haddr, hwrapRef st]
        constructor
        · intro h; exact False.elim (ok_ok_ne_ok_err _ st h)
        · intro hr
          have hfalse : method.server_streaming = false := hr.1
          rw [hstream] at hfalse
          cases hfalse
    | false =>
      have hstreamF : method.server_streaming = false := hstream
      by_cases hop : address.operation = .List
      · have hlist : descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq
            address.operation .List = .ok true :=
          (standard_eq_list_true_iff _).mpr hop
        have hfun := ServerFlow.authorize_without_pending_list srv method plan
          rules caller revision domain address source
          (readKindForSpec address.operation) haddr hindex hkind hstreamF hlist
        have hlistExact := authorize_list_without_pending_exact method source
          domain hcap
        have hrelSucc : ∀ p, StandardCoreSuccess srv method plan rules caller
            revision domain address source p ↔
              ListWithoutPendingSuccess method source p := by
          intro p
          simp [StandardCoreSuccess, hstreamF, hop]
        have hrelRef : ∀ st, StandardCoreRefusal srv method plan rules caller
            revision domain address source st ↔
              ListWithoutPendingRefusal domain source st := by
          intro st
          simp [StandardCoreRefusal, hstreamF, hop]
        constructor
        · intro p
          rw [hfun]
          simp only [WithoutPendingSuccess, haddr, hwrapSucc p]
          rw [hlistExact.1 p, hrelSucc p]
        · intro st
          rw [hfun]
          simp only [WithoutPendingRefusal, haddr, hwrapRef st]
          rw [hlistExact.2 st, hrelRef st]
      · have hlistF : descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq
            address.operation .List = .ok false :=
          (standard_eq_list_false_iff _).mpr hop
        cases hsourceAddr : source.address with
        | Unbound =>
          have hfun := ServerFlow.authorize_without_pending_unbound srv method
            plan rules caller revision domain address source
            (readKindForSpec address.operation) st0 haddr hindex hkind hstreamF
            hlistF hsourceAddr hdenTotal0
          -- the concrete status is the unique check-denial result
          have hsuccFalse : ∀ p, ¬ StandardCoreSuccess srv method plan rules
              caller revision domain address source p := by
            intro p hs
            simp [StandardCoreSuccess, hstreamF, hop, hsourceAddr] at hs
          constructor
          · intro p
            rw [hfun]
            simp only [WithoutPendingSuccess, haddr, hwrapSucc p]
            constructor
            · intro h; exact False.elim (ok_err_ne_ok_ok st0 p h)
            · intro hs; exact False.elim (hsuccFalse p hs)
          · intro st
            simp only [WithoutPendingRefusal, haddr, hwrapRef st]
            have hrel : StandardCoreRefusal srv method plan rules caller
                revision domain address source st ↔
                CheckDenialFields domain source st := by
              simp [StandardCoreRefusal, hstreamF, hop, hsourceAddr]
            rw [hrel]
            cases hden : server.check_denial domain source with
            | ok denial =>
              have hfunD := ServerFlow.authorize_without_pending_unbound srv
                method plan rules caller revision domain address source
                (readKindForSpec address.operation) denial haddr hindex hkind
                hstreamF hlistF hsourceAddr hden
              rw [hfunD]
              have hfields := checkDenialFields_iff_eq domain source denial st hcap hden
              constructor
              · intro h
                have hst : denial = st := (ok_err_eq_iff denial st).mp h
                exact hfields.mpr hst.symm
              · intro hf
                have hst : st = denial := hfields.mp hf
                rw [hst]
            | fail e =>
              obtain ⟨st', hst'⟩ := hdenTotal
              rw [hden] at hst'
              cases hst'
            | exhausted =>
              obtain ⟨st', hst'⟩ := hdenTotal
              rw [hden] at hst'
              cases hst'
        | Concrete name1 =>
          have hsuccRel : ∀ p, StandardCoreSuccess srv method plan rules
              caller revision domain address source p ↔
                ∃ denial,
                  server.check_denial domain source = .ok denial ∧
                  p = proceedRead0
                    (ServerFlow.readInput rules srv.errors
                      (readKindForSpec address.operation) plan name1 denial
                      true ServerFlow.vec0 revision.bytes
                      caller.subject_context) := by
            intro p
            simp [StandardCoreSuccess, hstreamF, hop, hsourceAddr]
          have hrefFalse : ∀ st, ¬ StandardCoreRefusal srv method plan rules
              caller revision domain address source st := by
            intro st hr
            simp [StandardCoreRefusal, hstreamF, hop, hsourceAddr] at hr
          constructor
          · intro p
            simp only [WithoutPendingSuccess, haddr, hwrapSucc p]
            rw [hsuccRel p]
            cases hden : server.check_denial domain source with
            | ok denial =>
              have hfunD := ServerFlow.authorize_without_pending_concrete srv
                method plan rules caller revision domain address source
                (readKindForSpec address.operation) name1 denial haddr
                hindex hkind hstreamF hlistF hsourceAddr hden
              have hfunD' : server.Server.authorize_without_pending srv method
                  plan rules caller revision domain =
                  .ok (.Ok (proceedRead0
                    (ServerFlow.readInput rules srv.errors
                      (readKindForSpec address.operation) plan name1 denial
                      true ServerFlow.vec0 revision.bytes
                      caller.subject_context))) := by
                simpa [proceedRead0] using hfunD
              rw [hfunD', ok_ok_eq_iff]
              constructor
              · intro hp
                exact ⟨denial, rfl, hp.symm⟩
              · intro hs
                rcases hs with ⟨denial', hden', hp⟩
                have hdEq : denial' = denial := by
                  have h : denial = denial' := by injection hden'
                  exact h.symm
                subst hdEq
                exact hp.symm
            | fail e =>
              obtain ⟨st', hst'⟩ := hdenTotal
              rw [hden] at hst'
              cases hst'
            | exhausted =>
              obtain ⟨st', hst'⟩ := hdenTotal
              rw [hden] at hst'
              cases hst'
          · intro st
            simp only [WithoutPendingRefusal, haddr, hwrapRef st]
            constructor
            · intro h
              -- generated result is always an Ok proceed, or fails before; no Err branch
              cases hden : server.check_denial domain source with
              | ok denial =>
                have hfunD := ServerFlow.authorize_without_pending_concrete srv
                  method plan rules caller revision domain address source
                  (readKindForSpec address.operation) name1 denial haddr
                  hindex hkind hstreamF hlistF hsourceAddr hden
                have hfunD' : server.Server.authorize_without_pending srv method
                    plan rules caller revision domain =
                    .ok (.Ok (proceedRead0
                      (ServerFlow.readInput rules srv.errors
                        (readKindForSpec address.operation) plan name1 denial
                        true ServerFlow.vec0 revision.bytes
                        caller.subject_context))) := by
                  simpa [proceedRead0] using hfunD
                rw [hfunD'] at h
                exact False.elim (ok_ok_ne_ok_err _ st h)
              | fail e =>
                obtain ⟨st', hst'⟩ := hdenTotal
                rw [hden] at hst'; cases hst'
              | exhausted =>
                obtain ⟨st', hst'⟩ := hdenTotal
                rw [hden] at hst'; cases hst'
            · intro hr; exact False.elim (hrefFalse st hr)
        | Wildcard pattern =>
          have hfun := ServerFlow.authorize_without_pending_wildcard srv method
            plan rules caller revision domain address source
            (readKindForSpec address.operation) pattern haddr hindex hkind
            hstreamF hlistF hsourceAddr
          have hwild := authorize_wildcard_without_pending_exact srv method source
            pattern domain hcap
          have hrelSucc : ∀ p, StandardCoreSuccess srv method plan rules caller
              revision domain address source p ↔
                WildcardWithoutPendingSuccess srv method source pattern p := by
            intro p
            simp [StandardCoreSuccess, hstreamF, hop, hsourceAddr]
          have hrelRef : ∀ st, StandardCoreRefusal srv method plan rules caller
              revision domain address source st ↔
                WildcardWithoutPendingRefusal srv method source domain st := by
            intro st
            simp [StandardCoreRefusal, hstreamF, hop, hsourceAddr]
          constructor
          · intro p
            rw [hfun]
            simp only [WithoutPendingSuccess, haddr, hwrapSucc p]
            rw [hwild.1 p, hrelSucc p]
          · intro st
            rw [hfun]
            simp only [WithoutPendingRefusal, haddr, hwrapRef st]
            rw [hwild.2 st, hrelRef st]


-- Top-level exact characterization of `Server.authorize_with_aliases`.

def DeniedEmpty (domain : name.Text) (st : server.Status) : Prop :=
  DeniedByText domain ServerFlow.emptyText ServerFlow.emptyText st

def DeniedKeyEmpty (domain key : name.Text) (st : server.Status) : Prop :=
  DeniedByText domain key ServerFlow.emptyText st

def FaultStatus (domain : name.Text) (st : server.Status) : Prop :=
  UnavailableFields domain st

def ItemFilterReady (srv : server.Server) (method : descriptor.Method) : Prop :=
  method.item_filter = none ∨
    ∃ filter, method.item_filter = some filter ∧
      ContainsRpc method srv.handlers.item_filters

def ItemFilterBlocked (srv : server.Server) (method : descriptor.Method) : Prop :=
  ∃ filter, method.item_filter = some filter ∧
    ¬ ContainsRpc method srv.handlers.item_filters

def FirstOperationCheck (plan : request.Plan) (check : request.Check) : Prop :=
  FirstOperation plan check

def PendingChosen (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (errors : policy.ErrorPolicy)
    (chosen : Std.Usize) (check : request.Check) : Prop :=
  server.pending_index method plan (alloc.vec.Vec.deref rules) errors =
      .ok (some chosen) ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok check

def ShareFalse (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (chosen : Std.Usize) : Prop :=
  server.all_pending_share_target method plan chosen
    (alloc.vec.Vec.deref rules) srv.errors = .ok false

def ShareTrue (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (chosen : Std.Usize) : Prop :=
  server.all_pending_share_target method plan chosen
    (alloc.vec.Vec.deref rules) srv.errors = .ok true

def NoCredentialDenial (plan : request.Plan) (caller : server.Caller)
    (domain : name.Text) : Prop :=
  server.first_bound_credential_denial plan caller domain = .ok none

def CredentialDenialAt (plan : request.Plan) (caller : server.Caller)
    (domain : name.Text) (st : server.Status) : Prop :=
  server.first_bound_credential_denial plan caller domain = .ok (some st)

def NoStaticDenial (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (domain : name.Text) : Prop :=
  server.first_static_denial method plan (alloc.vec.Vec.deref rules)
    srv.errors domain = .ok none

def StaticDenialAt (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (domain : name.Text) (st : server.Status) : Prop :=
  server.first_static_denial method plan (alloc.vec.Vec.deref rules)
    srv.errors domain = .ok (some st)

def NoPending (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (errors : policy.ErrorPolicy) : Prop :=
  server.pending_index method plan (alloc.vec.Vec.deref rules) errors = .ok none

def pendingReadProceed (check : request.Check) (name1 : name.Name)
    (filter : Option descriptor.Permission) (read : server.Read) : server.Proceed :=
  match filter with
  | none => proceedRead1 (.Predicate check.permission.key name1) read
  | some perm => ⟨ServerFlow.vec2 (.Predicate check.permission.key name1)
      (.FilterItems perm.key), .Read read⟩

def ExtraPendingSpec (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (errors : policy.ErrorPolicy)
    (chosen : Std.Usize) (check : request.Check)
    (extra : alloc.vec.Vec name.Text) : Prop :=
  server.extra_pending_keys method plan chosen (alloc.vec.Vec.deref rules)
      errors = .ok extra ∧
    ∃ exp, PendingKeyList
      (ExtraPendingAt method chosen (alloc.vec.Vec.deref rules) errors
        check.address) 0 plan.operation.val exp ∧
      extra.val = exp

def PendingConcreteReadBase (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (check : request.Check)
    (name1 : name.Name) (chosen : Std.Usize)
    (kind : server.ReadKind) (extra : alloc.vec.Vec name.Text)
    (disclose : Bool) : Prop :=
  server.read_kind_for_maybe_custom method = .ok kind ∧
    ExtraPendingSpec method plan rules srv.errors chosen check extra ∧
    server.Server.may_report_missing srv (alloc.vec.Vec.deref rules) check
      name1 = .ok disclose



def PendingConcreteReadSuccess (srv : server.Server)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (check : request.Check)
    (chosen : Std.Usize) (name1 : name.Name) (p : server.Proceed) : Prop :=
  ShareTrue srv method plan rules chosen ∧
    ∃ kind : server.ReadKind,
      ∃ extra : alloc.vec.Vec name.Text,
        ∃ disclose : Bool,
          ∃ denial : server.Status,
            ∃ read : server.Read,
              PendingConcreteReadBase srv method plan rules caller revision
                  check name1 chosen kind extra disclose ∧
                CheckDenialFields domain1 check denial ∧
                server.Read.require_facts
                    (ServerFlow.readInput rules srv.errors kind plan name1
                      denial disclose extra revision.bytes caller.subject_context)
                    srv.handlers = .ok (true, read) ∧
                p = pendingReadProceed check name1 method.item_filter read

def PendingConcreteReadRefusal (srv : server.Server)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (check : request.Check)
    (chosen : Std.Usize) (name1 : name.Name) (st : server.Status) : Prop :=
  (ShareFalse srv method plan rules chosen ∧
      CheckDenialFields domain1 check st) ∨
    (ShareTrue srv method plan rules chosen ∧
      ∃ kind : server.ReadKind,
        ∃ extra : alloc.vec.Vec name.Text,
          ∃ disclose : Bool,
            ∃ read : server.Read,
              PendingConcreteReadBase srv method plan rules caller revision
                  check name1 chosen kind extra disclose ∧
                CheckDenialFields domain1 check st ∧
                server.Read.require_facts
                    (ServerFlow.readInput rules srv.errors kind plan name1
                      st disclose extra revision.bytes caller.subject_context)
                    srv.handlers = .ok (false, read) ∧
                read.denial = st)

def PendingStageSuccess (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain1 : name.Text)
    (check : request.Check) (chosen : Std.Usize) (p : server.Proceed) : Prop :=
  match check.address with
  | .Wildcard pattern =>
      PendingWildcardSuccess srv method check chosen pattern p
  | .Unbound => False
  | .Concrete name1 =>
      PendingConcreteReadSuccess srv method plan rules caller revision
        domain1 check chosen name1 p

def PendingStageRefusal (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain1 : name.Text)
    (check : request.Check) (chosen : Std.Usize) (st : server.Status) : Prop :=
  match check.address with
  | .Wildcard pattern =>
      PendingWildcardRefusal srv method check chosen domain1 st
  | .Unbound => CheckDenialFields domain1 check st
  | .Concrete name1 =>
      PendingConcreteReadRefusal srv method plan rules caller revision
        domain1 check chosen name1 st

def PendingSomeSuccess (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain1 : name.Text)
    (p : server.Proceed) : Prop :=
  ∃ chosen : Std.Usize, ∃ check : request.Check,
    PendingChosen method plan rules srv.errors chosen check ∧
      PendingStageSuccess srv method plan rules caller revision domain1
        check chosen p

def PendingSomeRefusal (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain1 : name.Text)
    (st : server.Status) : Prop :=
  ∃ chosen : Std.Usize, ∃ check : request.Check,
    PendingChosen method plan rules srv.errors chosen check ∧
      PendingStageRefusal srv method plan rules caller revision domain1
        check chosen st

def AfterStaticSuccess (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain1 : name.Text)
    (p : server.Proceed) : Prop :=
  (NoPending method plan rules srv.errors ∧
      WithoutPendingSuccess srv method plan rules caller revision domain1 p) ∨
    PendingSomeSuccess srv method plan rules caller revision domain1 p

def AfterStaticRefusal (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain1 : name.Text)
    (st : server.Status) : Prop :=
  (NoPending method plan rules srv.errors ∧
      WithoutPendingRefusal srv method plan rules caller revision domain1 st) ∨
    PendingSomeRefusal srv method plan rules caller revision domain1 st

def AfterFilterSuccess (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain1 : name.Text)
    (p : server.Proceed) : Prop :=
  NoCredentialDenial plan caller domain1 ∧
    NoStaticDenial srv method plan rules domain1 ∧
    AfterStaticSuccess srv method plan rules caller revision domain1 p

def AfterFilterRefusal (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (caller : server.Caller) (revision : Str) (domain1 : name.Text)
    (st : server.Status) : Prop :=
  CredentialDenialAt plan caller domain1 st ∨
    (NoCredentialDenial plan caller domain1 ∧
      StaticDenialAt srv method plan rules domain1 st) ∨
    (NoCredentialDenial plan caller domain1 ∧
      NoStaticDenial srv method plan rules domain1 ∧
      AfterStaticRefusal srv method plan rules caller revision domain1 st)

def RequirementsNonBatchSuccess (srv : server.Server)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (p : server.Proceed) : Prop :=
  ¬ IsBatchP method plan ∧ ¬ IsPartialP method plan ∧
    alloc.vec.Vec.is_empty plan.operation = .ok false ∧
    ItemFilterReady srv method ∧
    AfterFilterSuccess srv method plan rules caller revision domain1 p

def RequirementsNonBatchRefusal (srv : server.Server)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (st : server.Status) : Prop :=
  ¬ IsBatchP method plan ∧ ¬ IsPartialP method plan ∧
    ((alloc.vec.Vec.is_empty plan.operation = .ok true ∧
        DeniedKeyEmpty domain1 (methodKeySpec method) st) ∨
      (alloc.vec.Vec.is_empty plan.operation = .ok false ∧
        ((ItemFilterBlocked srv method ∧
            ∃ check : request.Check,
              FirstOperation plan check ∧
                CheckDenialFields domain1 check st) ∨
          (ItemFilterReady srv method ∧
            AfterFilterRefusal srv method plan rules caller revision domain1 st))))

def BatchDispatchSuccess (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : alloc.vec.Vec policy.Rule) (domain1 : name.Text)
    (p : server.Proceed) : Prop :=
  (IsBatchP method plan ∨ IsPartialP method plan) ∧
    server.authorize_batch method plan caller (alloc.vec.Vec.deref rules)
      srv.errors srv.handlers domain1 = .ok (.Ok p)

def BatchDispatchRefusal (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (caller : server.Caller)
    (rules : alloc.vec.Vec policy.Rule) (domain1 : name.Text)
    (st : server.Status) : Prop :=
  (IsBatchP method plan ∨ IsPartialP method plan) ∧
    server.authorize_batch method plan caller (alloc.vec.Vec.deref rules)
      srv.errors srv.handlers domain1 = .ok (.Err st)

def AuthorizeSuccess (srv : server.Server) (caller : server.Caller)
    (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (p : server.Proceed) : Prop :=
  AliasesValid srv.catalog aliases ∧
    ∃ method : descriptor.Method,
      RpcFirst srv.catalog call.rpc method ∧
        match method.disposition with
        | .HandlerPolicy policyName =>
            ContainsText srv.handlers.policies policyName ∧
              p = proceedComplete1 (.HandlerPolicy policyName) .NoChange
        | .Requirements =>
            ∃ rules : alloc.vec.Vec policy.Rule,
              policy.expand.effective_grants srv.catalog srv.policy caller
                  srv.projection = .ok (.Ok rules) ∧
                ∃ plan : request.Plan,
                  request.bind_with_aliases srv.catalog.schema method call.body
                      aliases = .ok (.Ok plan) ∧
                    alloc.vec.Vec.is_empty method.requirements = .ok false ∧
                    core.slice.Slice.is_empty revision.bytes = .ok false ∧
                    (BatchDispatchSuccess srv method plan caller rules
                        (ServerFlow.domainOf srv) p ∨
                      RequirementsNonBatchSuccess srv method plan rules caller
                        revision (ServerFlow.domainOf srv) p)
        | .Undeclared => False
        | .Unimplemented => False

def RequirementsAfterBindRefusal (srv : server.Server)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (st : server.Status) : Prop :=
  BatchDispatchRefusal srv method plan caller rules domain1 st ∨
    RequirementsNonBatchRefusal srv method plan rules caller revision domain1 st

def RequirementsAfterGrantsRefusal (srv : server.Server)
    (method : descriptor.Method) (caller : server.Caller)
    (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (rules : alloc.vec.Vec policy.Rule) (domain1 : name.Text)
    (st : server.Status) : Prop :=
  ((∃ derr : request.DecodeError,
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Err derr)) ∧
    DeniedKeyEmpty domain1 (methodKeySpec method) st) ∨
    ∃ plan : request.Plan,
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) ∧
      RequirementsAfterBindRefusal srv method plan rules caller revision
        domain1 st

def RequirementsAfterRevisionRefusal (srv : server.Server)
    (method : descriptor.Method) (caller : server.Caller)
    (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (domain1 : name.Text) (st : server.Status) : Prop :=
  (∃ err : policy.expand.PolicyError,
      policy.expand.effective_grants srv.catalog srv.policy caller
          srv.projection = .ok (.Err err) ∧
        UnavailableFields domain1 st) ∨
    ∃ rules : alloc.vec.Vec policy.Rule,
      policy.expand.effective_grants srv.catalog srv.policy caller
          srv.projection = .ok (.Ok rules) ∧
        RequirementsAfterGrantsRefusal srv method caller call revision aliases
          rules domain1 st

def RequirementsDispositionRefusal (srv : server.Server)
    (method : descriptor.Method) (caller : server.Caller)
    (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (domain1 : name.Text) (st : server.Status) : Prop :=
  (alloc.vec.Vec.is_empty method.requirements = .ok true ∧
      DeniedKeyEmpty domain1 (methodKeySpec method) st) ∨
    (alloc.vec.Vec.is_empty method.requirements = .ok false ∧
      ((core.slice.Slice.is_empty revision.bytes = .ok true ∧
          UnavailableFields domain1 st) ∨
        (core.slice.Slice.is_empty revision.bytes = .ok false ∧
          RequirementsAfterRevisionRefusal srv method caller call revision
            aliases domain1 st)))

def AuthorizeRefusal (srv : server.Server) (caller : server.Caller)
    (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (domain1 : name.Text) (st : server.Status) : Prop :=
  (¬ AliasesValid srv.catalog aliases ∧ UnavailableFields domain1 st) ∨
    (AliasesValid srv.catalog aliases ∧
      ((RpcAbsent srv.catalog call.rpc ∧ DeniedEmpty domain1 st) ∨
        ∃ method : descriptor.Method,
          RpcFirst srv.catalog call.rpc method ∧
            match method.disposition with
            | .Undeclared => DeniedEmpty domain1 st
            | .Unimplemented => UnimplementedFields domain1 st
            | .HandlerPolicy policyName =>
                ¬ ContainsText srv.handlers.policies policyName ∧
                  DeniedEmpty domain1 st
            | .Requirements =>
                RequirementsDispositionRefusal srv method caller call revision
                  aliases domain1 st))


theorem keyStatusCap_empty : KeyStatusCap ServerFlow.emptyText := by
  constructor <;> decide

theorem denied_empty_eq (domain : name.Text) (st : server.Status)
    (h : DeniedEmpty domain st) :
    server.Status.denied domain ServerFlow.emptyText ServerFlow.emptyText = .ok st :=
  (denied_empty_iff_fields domain ServerFlow.emptyText st keyStatusCap_empty).mpr h

theorem denied_key_empty_eq (domain key : name.Text) (st : server.Status)
    (hkeyCap : KeyStatusCap key) (h : DeniedKeyEmpty domain key st) :
    server.Status.denied domain key ServerFlow.emptyText = .ok st :=
  (denied_empty_iff_fields domain key st hkeyCap).mpr h

theorem unavailable_eq (domain : name.Text) (st : server.Status)
    (h : UnavailableFields domain st) :
    server.Status.fault domain = .ok st :=
  (fault_iff_fields domain st).mpr h

theorem handler_unavailable_eq_of_fields (domain : name.Text) (st : server.Status)
    (h : UnavailableFields domain st) :
    AuthzProof.Handler.unavailable domain = st := by
  have heq : Result.ok (AuthzProof.Handler.unavailable domain) = Result.ok st :=
    (fault_eq_status domain).symm.trans (unavailable_eq domain st h)
  injection heq

theorem unimplemented_eq (domain : name.Text) (st : server.Status)
    (h : UnimplementedFields domain st) :
    server.Status.unimplemented domain = .ok st :=
  (unimplemented_iff_fields domain st).mpr h

theorem maybe_push_item_filter_vec1_some (ob : server.Obligation)
    (perm : descriptor.Permission) :
    server.maybe_push_item_filter (ServerFlow.vec1 ob) (some perm) =
      .ok (ServerFlow.vec2 ob (.FilterItems perm.key)) := by
  have hpush : alloc.vec.Vec.push (ServerFlow.vec1 ob) (.FilterItems perm.key) =
      .ok (ServerFlow.vec2 ob (.FilterItems perm.key)) := by
    rw [alloc.vec.Vec.push_eq_ok_iff]
    rfl
  simp only [server.maybe_push_item_filter, textClone, bind_ok, hpush]

theorem isPartialP_imp_isBatchP {method : descriptor.Method} {plan : request.Plan}
    (h : IsPartialP method plan) : IsBatchP method plan := by
  rcases h with ⟨hp, _⟩
  exact Or.inr (Or.inl hp)

theorem slicedIndexOf (plan : request.Plan) (i : Std.Usize) (c : request.Check)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation i = .ok c) :
    ∃ hlt : i.val < plan.operation.val.length,
      plan.operation.val[i.val]'hlt = c := by
  have h' : Slice.index_usize plan.operation i = .ok c := by
    unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice at h
    exact h
  exact Slice.index_usize_eq_ok_iff.mp h'

private theorem pendingChosen_mem (method : descriptor.Method)
    (plan : request.Plan) (rules : alloc.vec.Vec policy.Rule)
    (errors : policy.ErrorPolicy) (chosen : Std.Usize)
    (check : request.Check) (h : PendingChosen method plan rules errors chosen check) :
    check ∈ plan.operation.val := by
  rcases h with ⟨_, hindex⟩
  obtain ⟨hlt, hget⟩ := slicedIndexOf plan chosen check hindex
  rw [← hget]
  exact List.getElem_mem hlt

private theorem req_filter_success_none
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) 
    (p : server.Proceed)
    (hvalidEq : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdm : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok (methodKeySpec method))
    (hkeyCap : KeyStatusCap (methodKeySpec method))
    (hreqF : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrevF : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrant : policy.expand.effective_grants srv.catalog srv.policy caller
      srv.projection = .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hbatchF : server.is_batch method plan = .ok false)
    (hpartialF : server.is_partial method plan = .ok false)
    (hopF : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = none)
    (hplanCap : PlanCheckCap plan)
    (haf : AfterFilterSuccess srv method plan rules caller revision (ServerFlow.domainOf srv) p) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Ok p) := by
  rcases haf with ⟨hcred, hstatic, hafter⟩
  cases hafter with
  | inl hnone =>
    rcases hnone with ⟨hpending, hwithout⟩
    have hfun := ServerFlow.authorize_no_filter_pending_none srv caller call
      revision aliases method (methodKeySpec method) rules plan hvalidEq hlookup
      hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter
      hcred hstatic hpending
    rw [hfun]
    exact (authorize_without_pending_exact srv method plan rules caller revision
      (ServerFlow.domainOf srv) hkeyCap hplanCap hopF).1 p |>.mpr hwithout
  | inr hsome =>
    rcases hsome with ⟨chosen, check, hchosen, hstage⟩
    rcases hchosen with ⟨hpending, hcheck⟩
    cases haddr : check.address with
    | Wildcard pattern =>
      simp only [PendingStageSuccess, haddr] at hstage
      have hfun := ServerFlow.authorize_no_filter_pending_wildcard srv caller call
        revision aliases method (methodKeySpec method) rules plan chosen check
        pattern hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF
        hpartialF hopF hfilter hcred hstatic hpending hcheck haddr
      rw [hfun]
      have hmem := pendingChosen_mem method plan rules srv.errors chosen check
        ⟨hpending, hcheck⟩
      have hcap := hplanCap check hmem
      exact (authorize_pending_wildcard_exact srv method check chosen pattern
        (ServerFlow.domainOf srv) hcap).1 p |>.mpr hstage
    | Unbound =>
      simp only [PendingStageSuccess, haddr] at hstage
    | Concrete name1 =>
      simp only [PendingStageSuccess, haddr] at hstage
      rcases hstage with ⟨hshare, kind, extra, disclose, denial, read,
        hbase, hden, hrequire, hp⟩
      rcases hbase with ⟨hkind, hExtra, hdisclose⟩
      rcases hden with ⟨hdenEq, _, _, _, _, _⟩
      have hfun := ServerFlow.authorize_no_filter_pending_concrete_read srv
        caller call revision aliases method (methodKeySpec method) rules plan
        chosen check name1 kind extra denial disclose read hvalidEq hlookup
        hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter
        hcred hstatic hpending hcheck haddr hshare hkind hExtra.1 hdenEq
        hdisclose hrequire
      rw [hfun]
      have hsh : ShareTrue srv method plan rules chosen := hshare
      have hshEq : server.all_pending_share_target method plan chosen
          (alloc.vec.Vec.deref rules) srv.errors = .ok true := hsh
      -- same theorem with explicit equation already hshare; hshare is equality by def
      have hp' : pendingReadProceed check name1 method.item_filter read = p := hp.symm
      simp only [pendingReadProceed, hfilter] at hp'
      rw [← hp']
      rfl

private theorem req_filter_success_some
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) 
    (p : server.Proceed) (filter : descriptor.Permission)
    (hvalidEq : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdm : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok (methodKeySpec method))
    (hkeyCap : KeyStatusCap (methodKeySpec method))
    (hreqF : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrevF : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrant : policy.expand.effective_grants srv.catalog srv.policy caller
      srv.projection = .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hbatchF : server.is_batch method plan = .ok false)
    (hpartialF : server.is_partial method plan = .ok false)
    (hopF : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method
      (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true)
    (hplanCap : PlanCheckCap plan)
    (haf : AfterFilterSuccess srv method plan rules caller revision (ServerFlow.domainOf srv) p) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Ok p) := by
  rcases haf with ⟨hcred, hstatic, hafter⟩
  cases hafter with
  | inl hnone =>
    rcases hnone with ⟨hpending, hwithout⟩
    have hfun := ServerFlow.authorize_filtered_pending_none srv caller call
      revision aliases method (methodKeySpec method) rules plan hvalidEq
      hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF
      filter hfilter hcontains hcred hstatic hpending
    rw [hfun]
    exact (authorize_without_pending_exact srv method plan rules caller revision
      (ServerFlow.domainOf srv) hkeyCap hplanCap hopF).1 p |>.mpr hwithout
  | inr hsome =>
    rcases hsome with ⟨chosen, check, hchosen, hstage⟩
    rcases hchosen with ⟨hpending, hcheck⟩
    cases haddr : check.address with
    | Wildcard pattern =>
      simp only [PendingStageSuccess, haddr] at hstage
      have hfun := ServerFlow.authorize_filtered_pending_wildcard srv caller call
        revision aliases method (methodKeySpec method) rules plan chosen check
        pattern hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF
        hpartialF hopF filter hfilter hcontains hcred hstatic hpending hcheck
        haddr
      rw [hfun]
      have hmem := pendingChosen_mem method plan rules srv.errors chosen check
        ⟨hpending, hcheck⟩
      have hcap := hplanCap check hmem
      exact (authorize_pending_wildcard_exact srv method check chosen pattern
        (ServerFlow.domainOf srv) hcap).1 p |>.mpr hstage
    | Unbound =>
      simp only [PendingStageSuccess, haddr] at hstage
    | Concrete name1 =>
      simp only [PendingStageSuccess, haddr] at hstage
      rcases hstage with ⟨hshare, kind, extra, disclose, denial, read,
        hbase, hden, hrequire, hp⟩
      rcases hbase with ⟨hkind, hExtra, hdisclose⟩
      rcases hden with ⟨hdenEq, _, _, _, _, _⟩
      have hm : server.maybe_push_item_filter
          (ServerFlow.vec1 (.Predicate check.permission.key name1)) (some filter) =
          .ok (ServerFlow.vec2 (.Predicate check.permission.key name1)
            (.FilterItems filter.key)) :=
        maybe_push_item_filter_vec1_some _ _
      have hfun := ServerFlow.authorize_filtered_pending_concrete_read srv
        caller call revision aliases method (methodKeySpec method) rules plan
        chosen check name1 kind extra
        (ServerFlow.vec2 (.Predicate check.permission.key name1)
          (.FilterItems filter.key))
        denial disclose read hvalidEq hlookup hdm hkey hreqF hrevF hgrant
        hbind hbatchF hpartialF hopF filter hfilter hcontains hcred hstatic
        hpending hcheck haddr hshare hkind hExtra.1 hdenEq hdisclose hm hrequire
      rw [hfun]
      have hp' : pendingReadProceed check name1 method.item_filter read = p := hp.symm
      simp only [pendingReadProceed, hfilter] at hp'
      rw [← hp']


private theorem req_filter_refusal_none
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (st : server.Status)
    (hvalidEq : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdm : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok (methodKeySpec method))
    (hkeyCap : KeyStatusCap (methodKeySpec method))
    (hreqF : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrevF : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrant : policy.expand.effective_grants srv.catalog srv.policy caller
      srv.projection = .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hbatchF : server.is_batch method plan = .ok false)
    (hpartialF : server.is_partial method plan = .ok false)
    (hopF : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = none)
    (hplanCap : PlanCheckCap plan)
    (har : AfterFilterRefusal srv method plan rules caller revision
      (ServerFlow.domainOf srv) st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  rcases har with hcred | hrest
  · have hfun := ServerFlow.authorize_no_filter_credential_denial srv caller
      call revision aliases method (methodKeySpec method) rules plan st hvalidEq
      hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter
      hcred
    exact hfun
  · rcases hrest with ⟨hcred, hstatic⟩ | ⟨hcred, hstatic, hafter⟩
    · have hfun := ServerFlow.authorize_no_filter_static_denial srv caller call
        revision aliases method (methodKeySpec method) rules plan st hvalidEq
        hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter
        hcred hstatic
      exact hfun
    · cases hafter with
    | inl hnone =>
      rcases hnone with ⟨hpending, hwithout⟩
      have hfun := ServerFlow.authorize_no_filter_pending_none srv caller call
        revision aliases method (methodKeySpec method) rules plan hvalidEq
        hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF
        hfilter hcred hstatic hpending
      rw [hfun]
      exact (authorize_without_pending_exact srv method plan rules caller
        revision (ServerFlow.domainOf srv) hkeyCap hplanCap hopF).2 st |>.mpr hwithout
    | inr hsome =>
      rcases hsome with ⟨chosen, check, hchosen, hstage⟩
      rcases hchosen with ⟨hpending, hcheck⟩
      obtain ⟨hchosenLt, _⟩ := slicedIndexOf plan chosen check hcheck
      have hmem := pendingChosen_mem method plan rules srv.errors chosen check
        ⟨hpending, hcheck⟩
      have hcap := hplanCap check hmem
      cases haddr : check.address with
      | Wildcard pattern =>
        simp only [PendingStageRefusal, haddr] at hstage
        have hfun := ServerFlow.authorize_no_filter_pending_wildcard srv caller
          call revision aliases method (methodKeySpec method) rules plan chosen
          check pattern hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind
          hbatchF hpartialF hopF hfilter hcred hstatic hpending hcheck haddr
        rw [hfun]
        exact (authorize_pending_wildcard_exact srv method check chosen pattern
          (ServerFlow.domainOf srv) hcap).2 st |>.mpr hstage
      | Unbound =>
        simp only [PendingStageRefusal, haddr] at hstage
        rcases hstage with ⟨hdenEq, _, _, _, _, _⟩
        have hprev : ∀ c ∈ plan.operation.val, ∃ p,
            server.method_check_preview method c (alloc.vec.Vec.deref rules)
              srv.errors = .ok p := by
          intro c _
          obtain ⟨p, hp, _⟩ := CheckPreview.method_check_preview_exact method c
            (alloc.vec.Vec.deref rules) srv.errors
          exact ⟨p, hp⟩
        obtain ⟨shared, hshare, _⟩ := ServerHelpers.all_pending_share_target_exact
          method plan chosen (alloc.vec.Vec.deref rules) srv.errors hchosenLt hprev
        have hfun := ServerFlow.authorize_no_filter_pending_unbound srv caller call
          revision aliases method (methodKeySpec method) rules plan chosen check st
          shared hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF
          hpartialF hopF hfilter hcred hstatic hpending hcheck haddr hshare hdenEq
        exact hfun
      | Concrete name1 =>
        simp only [PendingStageRefusal, haddr] at hstage
        cases hstage with
        | inl hsf =>
          rcases hsf with ⟨hshare, hden⟩
          rcases hden with ⟨hdenEq, _, _, _, _, _⟩
          have hfun := ServerFlow.authorize_no_filter_pending_concrete_denial srv
            caller call revision aliases method (methodKeySpec method) rules plan
            chosen check name1 st hvalidEq hlookup hdm hkey hreqF hrevF hgrant
            hbind hbatchF hpartialF hopF hfilter hcred hstatic hpending hcheck
            haddr hshare hdenEq
          exact hfun
        | inr hst =>
          rcases hst with ⟨hshare, kind, extra, disclose, read, hbase, hden,
            hrequire, hreadDen⟩
          rcases hbase with ⟨hkind, hExtra, hdisclose⟩
          rcases hden with ⟨hdenEq, _, _, _, _, _⟩
          have hfun := ServerFlow.authorize_no_filter_pending_concrete_refuse srv
            caller call revision aliases method (methodKeySpec method) rules plan
            chosen check name1 kind extra st disclose read hvalidEq hlookup hdm
            hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter hcred
            hstatic hpending hcheck haddr hshare hkind hExtra.1 hdenEq hdisclose
            hrequire
          rw [hfun, hreadDen]

private theorem req_filter_refusal_some
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (st : server.Status)
    (filter : descriptor.Permission)
    (hvalidEq : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdm : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok (methodKeySpec method))
    (hkeyCap : KeyStatusCap (methodKeySpec method))
    (hreqF : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrevF : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrant : policy.expand.effective_grants srv.catalog srv.policy caller
      srv.projection = .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hbatchF : server.is_batch method plan = .ok false)
    (hpartialF : server.is_partial method plan = .ok false)
    (hopF : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method
      (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true)
    (hplanCap : PlanCheckCap plan)
    (har : AfterFilterRefusal srv method plan rules caller revision
      (ServerFlow.domainOf srv) st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  rcases har with hcred | hrest
  · have hfun := ServerFlow.authorize_filtered_credential_denial srv caller
      call revision aliases method (methodKeySpec method) rules plan st
      hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF
      hopF filter hfilter hcontains hcred
    exact hfun
  · rcases hrest with ⟨hcred, hstatic⟩ | ⟨hcred, hstatic, hafter⟩
    · have hfun := ServerFlow.authorize_filtered_static_denial srv caller call
        revision aliases method (methodKeySpec method) rules plan st
        hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF
        hopF filter hfilter hcontains hcred hstatic
      exact hfun
    · cases hafter with
    | inl hnone =>
      rcases hnone with ⟨hpending, hwithout⟩
      have hfun := ServerFlow.authorize_filtered_pending_none srv caller call
        revision aliases method (methodKeySpec method) rules plan hvalidEq
        hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF
        filter hfilter hcontains hcred hstatic hpending
      rw [hfun]
      exact (authorize_without_pending_exact srv method plan rules caller
        revision (ServerFlow.domainOf srv) hkeyCap hplanCap hopF).2 st |>.mpr hwithout
    | inr hsome =>
      rcases hsome with ⟨chosen, check, hchosen, hstage⟩
      rcases hchosen with ⟨hpending, hcheck⟩
      obtain ⟨hchosenLt, _⟩ := slicedIndexOf plan chosen check hcheck
      have hmem := pendingChosen_mem method plan rules srv.errors chosen check
        ⟨hpending, hcheck⟩
      have hcap := hplanCap check hmem
      cases haddr : check.address with
      | Wildcard pattern =>
        simp only [PendingStageRefusal, haddr] at hstage
        have hfun := ServerFlow.authorize_filtered_pending_wildcard srv caller
          call revision aliases method (methodKeySpec method) rules plan chosen
          check pattern hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind
          hbatchF hpartialF hopF filter hfilter hcontains hcred hstatic
          hpending hcheck haddr
        rw [hfun]
        exact (authorize_pending_wildcard_exact srv method check chosen pattern
          (ServerFlow.domainOf srv) hcap).2 st |>.mpr hstage
      | Unbound =>
        simp only [PendingStageRefusal, haddr] at hstage
        rcases hstage with ⟨hdenEq, _, _, _, _, _⟩
        have hprev : ∀ c ∈ plan.operation.val, ∃ p,
            server.method_check_preview method c (alloc.vec.Vec.deref rules)
              srv.errors = .ok p := by
          intro c _
          obtain ⟨p, hp, _⟩ := CheckPreview.method_check_preview_exact method c
            (alloc.vec.Vec.deref rules) srv.errors
          exact ⟨p, hp⟩
        obtain ⟨shared, hshare, _⟩ := ServerHelpers.all_pending_share_target_exact
          method plan chosen (alloc.vec.Vec.deref rules) srv.errors hchosenLt hprev
        have hfun := ServerFlow.authorize_filtered_pending_unbound srv caller call
          revision aliases method (methodKeySpec method) rules plan chosen check st
          shared hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF
          hpartialF hopF filter hfilter hcontains hcred hstatic hpending hcheck
          haddr hshare hdenEq
        exact hfun
      | Concrete name1 =>
        simp only [PendingStageRefusal, haddr] at hstage
        cases hstage with
        | inl hsf =>
          rcases hsf with ⟨hshare, hden⟩
          rcases hden with ⟨hdenEq, _, _, _, _, _⟩
          have hfun := ServerFlow.authorize_filtered_pending_concrete_denial srv
            caller call revision aliases method (methodKeySpec method) rules plan
            chosen check name1 st hvalidEq hlookup hdm hkey hreqF hrevF
            hgrant hbind hbatchF hpartialF hopF filter hfilter hcontains hcred
            hstatic hpending hcheck haddr hshare hdenEq
          exact hfun
        | inr hst =>
          rcases hst with ⟨hshare, kind, extra, disclose, read, hbase, hden,
            hrequire, hreadDen⟩
          rcases hbase with ⟨hkind, hExtra, hdisclose⟩
          rcases hden with ⟨hdenEq, _, _, _, _, _⟩
          have hfun := ServerFlow.authorize_filtered_pending_concrete_refuse srv
            caller call revision aliases method (methodKeySpec method) rules plan
            chosen check name1 kind extra st disclose read hvalidEq
            hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF
            filter hfilter hcontains hcred hstatic hpending hcheck haddr
            hshare hkind hExtra.1 hdenEq hdisclose hrequire
          rw [hfun, hreadDen]


private theorem authorize_requirements_success_forward
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (rules : alloc.vec.Vec policy.Rule)
    (plan : request.Plan) (p : server.Proceed)
    (hvalidEq : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdm : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok (methodKeySpec method))
    (hkeyCap : KeyStatusCap (methodKeySpec method))
    (hreqF : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrevF : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrant : policy.expand.effective_grants srv.catalog srv.policy caller
      srv.projection = .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hplanCap : PlanCheckCap plan)
    (hrest : BatchDispatchSuccess srv method plan caller rules
        (ServerFlow.domainOf srv) p ∨
      RequirementsNonBatchSuccess srv method plan rules caller revision
        (ServerFlow.domainOf srv) p) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Ok p) := by
  rcases hrest with hb | hnb
  · rcases hb with ⟨hbatchCond, hbatchRes⟩
    have hisbatchP : IsBatchP method plan := by
      rcases hbatchCond with h | h
      · exact h
      · exact isPartialP_imp_isBatchP h
    have hbatch : server.is_batch method plan = .ok true :=
      (is_batch_true_iff method plan).mpr hisbatchP
    rw [ServerFlow.authorize_batch_dispatch srv caller call revision aliases
      method (methodKeySpec method) rules plan hvalidEq hlookup hdm hkey hreqF
      hrevF hgrant hbind hbatch]
    exact hbatchRes
  · rcases hnb with ⟨hnb, hnpart, hopF, hfilterReady, haf⟩
    have hbatchF := (is_batch_false_iff method plan).mpr hnb
    have hpartialF := (is_partial_false_iff method plan).mpr hnpart
    cases hfilter : method.item_filter with
    | none =>
      exact req_filter_success_none srv caller call revision aliases method
        plan rules p hvalidEq hlookup hdm hkey hkeyCap hreqF hrevF hgrant
        hbind hbatchF hpartialF hopF hfilter hplanCap haf
    | some filter =>
      have hcontainsP : ContainsRpc method srv.handlers.item_filters := by
        rcases hfilterReady with hnone | ⟨f, hf, hc⟩
        · rw [hfilter] at hnone; cases hnone
        · exact hc
      have hcontains : server.contains_rpc method
          (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true :=
        (contains_rpc_true_iff method
          (alloc.vec.Vec.deref srv.handlers.item_filters)).mpr hcontainsP
      exact req_filter_success_some srv caller call revision aliases method
        plan rules p filter hvalidEq hlookup hdm hkey hkeyCap hreqF hrevF
        hgrant hbind hbatchF hpartialF hopF hfilter hcontains hplanCap haf

private theorem authorize_requirements_refusal_forward
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (st : server.Status)
    (hvalidEq : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdm : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok (methodKeySpec method))
    (hkeyCap : KeyStatusCap (methodKeySpec method))
    (hFlowCap : ∀ plan,
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → PlanCheckCap plan)
    (hrest : RequirementsDispositionRefusal srv method caller call revision
      aliases (ServerFlow.domainOf srv) st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  rcases hrest with ⟨hreqE, hden⟩ | ⟨hreqF, hrevCases⟩
  · have hstatus : server.Status.denied (ServerFlow.domainOf srv)
        (methodKeySpec method) ServerFlow.emptyText = .ok st :=
      (denied_empty_iff_fields (ServerFlow.domainOf srv) (methodKeySpec method)
        st hkeyCap).mpr hden
    exact ServerFlow.authorize_empty_requirements srv caller call revision aliases
      method (methodKeySpec method) st hvalidEq hlookup hdm hkey hreqE hstatus
  · rcases hrevCases with ⟨hrevE, hunavail⟩ | ⟨hrevF, hgrantsCases⟩
    · have hstatus : server.Status.fault (ServerFlow.domainOf srv) = .ok st :=
        unavailable_eq (ServerFlow.domainOf srv) st hunavail
      have hstEq := handler_unavailable_eq_of_fields (ServerFlow.domainOf srv) st hunavail
      rw [← hstEq]
      exact ServerFlow.authorize_empty_revision srv caller call revision aliases
        method (methodKeySpec method) hvalidEq hlookup hdm hkey hreqF hrevE
    · rcases hgrantsCases with ⟨err, hgrantErr, hunavail⟩ | ⟨rules, hgrantOk, hbindCases⟩
      · have hstatus : server.Status.fault (ServerFlow.domainOf srv) = .ok st :=
          unavailable_eq (ServerFlow.domainOf srv) st hunavail
        have hstEq := handler_unavailable_eq_of_fields (ServerFlow.domainOf srv) st hunavail
        rw [← hstEq]
        exact ServerFlow.authorize_effective_grants_error srv caller call revision
          aliases method (methodKeySpec method) err hvalidEq hlookup hdm hkey
          hreqF hrevF hgrantErr
      · rcases hbindCases with ⟨⟨derr, hbindErr⟩, hden⟩ | ⟨plan, hbindOk, hbatchCases⟩
        · have hstatus : server.Status.denied (ServerFlow.domainOf srv)
              (methodKeySpec method) ServerFlow.emptyText = .ok st :=
            (denied_empty_iff_fields (ServerFlow.domainOf srv)
              (methodKeySpec method) st hkeyCap).mpr hden
          exact ServerFlow.authorize_bind_error srv caller call revision aliases
            method (methodKeySpec method) rules derr st hvalidEq hlookup hdm
            hkey hreqF hrevF hgrantOk hbindErr hstatus
        · have hplanCap : PlanCheckCap plan := hFlowCap plan hbindOk
          rcases hbatchCases with ⟨hbatchCond, hbatchErr⟩ | ⟨hnb, hnpart, hopCases⟩
          · have hisbatchP : IsBatchP method plan := by
              rcases hbatchCond with h | h
              · exact h
              · exact isPartialP_imp_isBatchP h
            have hbatch : server.is_batch method plan = .ok true :=
              (is_batch_true_iff method plan).mpr hisbatchP
            rw [ServerFlow.authorize_batch_dispatch srv caller call revision
              aliases method (methodKeySpec method) rules plan hvalidEq hlookup
              hdm hkey hreqF hrevF hgrantOk hbindOk hbatch]
            exact hbatchErr
          · have hbatchF := (is_batch_false_iff method plan).mpr hnb
            have hpartialF := (is_partial_false_iff method plan).mpr hnpart
            rcases hopCases with ⟨hopE, hden⟩ | ⟨hopF, hfilterCases⟩
            · have hstatus : server.Status.denied (ServerFlow.domainOf srv)
                  (methodKeySpec method) ServerFlow.emptyText = .ok st :=
                (denied_empty_iff_fields (ServerFlow.domainOf srv)
                  (methodKeySpec method) st hkeyCap).mpr hden
              exact ServerFlow.authorize_empty_operation srv caller call revision
                aliases method (methodKeySpec method) rules plan st hvalidEq
                hlookup hdm hkey hreqF hrevF hgrantOk hbindOk hbatchF hpartialF
                hopE hstatus
            · rcases hfilterCases with ⟨hblocked, hcheckCases⟩ | ⟨hready, har⟩
              · rcases hblocked with ⟨filter, hfilter, hnotContains⟩
                have hcontains : server.contains_rpc method
                    (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok false :=
                  (contains_rpc_false_iff method
                    (alloc.vec.Vec.deref srv.handlers.item_filters)).mpr
                    hnotContains
                rcases hcheckCases with ⟨check, hfirst, hden⟩
                rcases hden with ⟨hdenEq, _, _, _, _, _⟩
                exact ServerFlow.authorize_filter_missing_handler srv caller call
                  revision aliases method (methodKeySpec method) rules plan filter
                  check st hvalidEq hlookup hdm hkey hreqF hrevF hgrantOk hbindOk
                  hbatchF hpartialF hopF hfilter hcontains hfirst hdenEq
              · cases hfilter : method.item_filter with
                | none =>
                  exact req_filter_refusal_none srv caller call revision aliases
                    method plan rules st hvalidEq hlookup hdm hkey hkeyCap hreqF
                    hrevF hgrantOk hbindOk hbatchF hpartialF hopF hfilter hplanCap har
                | some filter =>
                  have hcontainsP : ContainsRpc method srv.handlers.item_filters := by
                    rcases hready with hnone | ⟨f, hf, hc⟩
                    · rw [hfilter] at hnone; cases hnone
                    · exact hc
                  have hcontains : server.contains_rpc method
                      (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true :=
                    (contains_rpc_true_iff method
                      (alloc.vec.Vec.deref srv.handlers.item_filters)).mpr hcontainsP
                  exact req_filter_refusal_some srv caller call revision aliases
                    method plan rules st filter hvalidEq hlookup hdm hkey hkeyCap
                    hreqF hrevF hgrantOk hbindOk hbatchF hpartialF hopF hfilter
                    hcontains hplanCap har


theorem authorize_with_aliases_sound_success
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (p : server.Proceed) (hs : AuthorizeSuccess srv caller call revision aliases p) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Ok p) := by
  rcases hs with ⟨hvalid, method, hmeth, hdisp⟩
  have hvalidEq : alias.valid_for_catalog srv.catalog aliases = .ok true :=
    (valid_for_catalog_true_iff srv.catalog aliases).mpr hvalid
  have hlookup : descriptor.Catalog.lookup srv.catalog call.rpc =
      .ok (some method) :=
    (lookup_some_iff srv.catalog call.rpc method).mpr hmeth
  have hkey : server.method_key method = .ok (methodKeySpec method) :=
    method_key_exact method
  have hkeyCap : KeyStatusCap (methodKeySpec method) :=
    hKeyCap method (methodKeySpec method) hlookup hkey
  cases hdm : method.disposition with
  | Undeclared => simp [hdm] at hdisp
  | Unimplemented => simp [hdm] at hdisp
  | HandlerPolicy policyName =>
    simp only [hdm] at hdisp
    rcases hdisp with ⟨hcontainsP, hp⟩
    have hcontains : server.contains srv.handlers.policies policyName = .ok true :=
      (contains_true_iff srv.handlers.policies policyName).mpr hcontainsP
    have hres := ServerFlow.authorize_handler_policy_registered srv caller call
      revision aliases method policyName hvalidEq hlookup hdm hcontains
    rw [hp]
    simpa [proceedComplete1] using hres
  | Requirements =>
    simp only [hdm] at hdisp
    rcases hdisp with ⟨rules, hgrant, plan, hbind, hreqF, hrevF, hrest⟩
    have hplanCap : PlanCheckCap plan :=
      (hFlowCap method (methodKeySpec method) plan hlookup hkey hbind).1
    exact authorize_requirements_success_forward srv caller call revision
      aliases method rules plan p hvalidEq hlookup hdm hkey hkeyCap hreqF
      hrevF hgrant hbind hplanCap hrest

theorem authorize_with_aliases_sound_refusal
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (st : server.Status)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (hr : AuthorizeRefusal srv caller call revision aliases (ServerFlow.domainOf srv) st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  rcases hr with ⟨hnot, hunavail⟩ | ⟨hvalid, hrest⟩
  · have hvalidF : alias.valid_for_catalog srv.catalog aliases = .ok false :=
      (valid_for_catalog_false_iff srv.catalog aliases).mpr hnot
    have hstEq := handler_unavailable_eq_of_fields (ServerFlow.domainOf srv) st hunavail
    rw [← hstEq]
    exact ServerFlow.authorize_invalid_aliases srv caller call revision aliases
      hvalidF
  · have hvalidEq : alias.valid_for_catalog srv.catalog aliases = .ok true :=
      (valid_for_catalog_true_iff srv.catalog aliases).mpr hvalid
    rcases hrest with ⟨habsent, hden⟩ | ⟨method, hmeth, hdisp⟩
    · have hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok none :=
        (lookup_none_iff srv.catalog call.rpc).mpr habsent
      have hstatus : server.Status.denied (ServerFlow.domainOf srv) ServerFlow.emptyText
          ServerFlow.emptyText = .ok st :=
        denied_empty_eq (ServerFlow.domainOf srv) st hden
      exact ServerFlow.authorize_unknown_rpc srv caller call revision aliases
        st hvalidEq hlookup hstatus
    · have hlookup : descriptor.Catalog.lookup srv.catalog call.rpc =
          .ok (some method) :=
        (lookup_some_iff srv.catalog call.rpc method).mpr hmeth
      have hkey : server.method_key method = .ok (methodKeySpec method) :=
        method_key_exact method
      have hkeyCap : KeyStatusCap (methodKeySpec method) :=
        hKeyCap method (methodKeySpec method) hlookup hkey
      cases hdm : method.disposition with
      | Requirements =>
        simp only [hdm] at hdisp
        have hplanFlow : ∀ plan,
            request.bind_with_aliases srv.catalog.schema method call.body aliases =
              .ok (.Ok plan) → PlanCheckCap plan := by
          intro plan hbind
          exact (hFlowCap method (methodKeySpec method) plan hlookup hkey hbind).1
        exact authorize_requirements_refusal_forward srv caller call revision
          aliases method st hvalidEq hlookup hdm hkey hkeyCap hplanFlow hdisp
      | Undeclared =>
        simp only [hdm] at hdisp
        have hstatus : server.Status.denied (ServerFlow.domainOf srv) ServerFlow.emptyText
            ServerFlow.emptyText = .ok st :=
          denied_empty_eq (ServerFlow.domainOf srv) st hdisp
        exact ServerFlow.authorize_undeclared srv caller call revision aliases
          method st hvalidEq hlookup hdm hstatus
      | Unimplemented =>
        simp only [hdm] at hdisp
        have hstatus : server.Status.unimplemented (ServerFlow.domainOf srv) = .ok st :=
          unimplemented_eq (ServerFlow.domainOf srv) st hdisp
        exact ServerFlow.authorize_unimplemented srv caller call revision aliases
          method st hvalidEq hlookup hdm hstatus
      | HandlerPolicy policyName =>
        simp only [hdm] at hdisp
        rcases hdisp with ⟨hnotContains, hden⟩
        have hcontainsF : server.contains srv.handlers.policies policyName =
            .ok false :=
          (contains_false_iff srv.handlers.policies policyName).mpr hnotContains
        have hstatus : server.Status.denied (ServerFlow.domainOf srv) ServerFlow.emptyText
            ServerFlow.emptyText = .ok st :=
          denied_empty_eq (ServerFlow.domainOf srv) st hden
        exact ServerFlow.authorize_handler_policy_unregistered srv caller call
          revision aliases method policyName st hvalidEq hlookup hdm hcontainsF
          hstatus


theorem slice_is_empty_exists {α : Type} (s : Slice α) :
    ∃ b, core.slice.Slice.is_empty s = .ok b := ⟨s.val.isEmpty, rfl⟩

theorem denied_empty_exists (domain : name.Text) :
    ∃ st, server.Status.denied domain ServerFlow.emptyText
      ServerFlow.emptyText = .ok st := by
  have hdiag : ServerFlow.emptyText.val.length * 2 + 2 < UScalarTy.Usize.size := by
    change (0 : Nat) * 2 + 2 < UScalarTy.Usize.size; decide
  have hroom : permPrefix.val.length + ServerFlow.emptyText.val.length +
      resourceSep.bytes.val.length + ServerFlow.emptyText.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size := by
    change permPrefix.val.length + 0 + resourceSep.bytes.val.length +
      0 * 2 + resourceTail.val.length < UScalarTy.Usize.size; decide
  obtain ⟨st, _, hden, _, _, _, _, _, _, _⟩ :=
    denied_total domain ServerFlow.emptyText ServerFlow.emptyText hdiag hroom
  exact ⟨st, hden⟩

theorem denied_key_exists (domain key : name.Text) (hkeyCap : KeyStatusCap key) :
    ∃ st, server.Status.denied domain key ServerFlow.emptyText = .ok st := by
  have hdiag : ServerFlow.emptyText.val.length * 2 + 2 < UScalarTy.Usize.size := by
    change (0 : Nat) * 2 + 2 < UScalarTy.Usize.size; decide
  have hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + ServerFlow.emptyText.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size := by
    have h := hkeyCap.1
    change permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      0 + resourceTail.val.length < UScalarTy.Usize.size at h
    change permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      0 * 2 + resourceTail.val.length < UScalarTy.Usize.size
    simpa using h
  obtain ⟨st, _, hden, _, _, _, _, _, _, _⟩ :=
    denied_total domain key ServerFlow.emptyText hdiag hroom
  exact ⟨st, hden⟩

theorem denied_check_exists (domain : name.Text) (check : request.Check)
    (hcap : CheckCap check) :
    ∃ st, server.check_denial domain check = .ok st := by
  obtain ⟨st, _, hden, _, _, _, _, _, _⟩ :=
    check_denial_total domain check hcap.1 hcap.2.1 hcap.2.2
  exact ⟨st, hden⟩


def Classified (R : server.Status → Prop) (S : server.Proceed → Prop)
    (r : core.result.Result server.Proceed server.Status) : Prop :=
  (∃ st : server.Status, r = .Err st ∧ R st) ∨
    (∃ p : server.Proceed, r = .Ok p ∧ S p)

private theorem result_eq_err {f : AuthResult} {r : core.result.Result server.Proceed server.Status}
    {st : server.Status} (h : f = .ok r) (hres : f = .ok (.Err st)) :
    r = .Err st := by
  injection h.symm.trans hres

private theorem result_eq_ok {f : AuthResult} {r : core.result.Result server.Proceed server.Status}
    {p : server.Proceed} (h : f = .ok r) (hres : f = .ok (.Ok p)) :
    r = .Ok p := by
  injection h.symm.trans hres

private theorem classified_err {R : server.Status → Prop} {S : server.Proceed → Prop}
    {f : AuthResult} {r : core.result.Result server.Proceed server.Status}
    {st : server.Status} (h : f = .ok r) (hres : f = .ok (.Err st)) (hr : R st) :
    Classified R S r :=
  Or.inl ⟨st, result_eq_err h hres, hr⟩

private theorem classified_ok {R : server.Status → Prop} {S : server.Proceed → Prop}
    {f : AuthResult} {r : core.result.Result server.Proceed server.Status}
    {p : server.Proceed} (h : f = .ok r) (hres : f = .ok (.Ok p)) (hs : S p) :
    Classified R S r :=
  Or.inr ⟨p, result_eq_ok h hres, hs⟩


private theorem t_first_index_exists (v : alloc.vec.Vec request.Check)
    (hne : alloc.vec.Vec.is_empty v = .ok false) :
    ∃ source, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      v (⟨0, by decide⟩ : Std.Usize) = .ok source := by
  have hnil : v.val ≠ [] := by
    intro he
    have : alloc.vec.Vec.is_empty v = .ok true := by
      simp [alloc.vec.Vec.is_empty, he]
    rw [hne] at this
    cases this
  have hpos : (⟨0, by decide⟩ : Std.Usize).val < v.val.length := by
    change 0 < v.val.length
    exact List.length_pos_iff.mpr hnil
  let source : request.Check := v.val[(⟨0, by decide⟩ : Std.Usize).val]'hpos
  refine ⟨source, ?_⟩
  apply Slice.index_usize_eq_ok_iff.mpr
  exact ⟨hpos, rfl⟩

private theorem t_result_eq_err {f : AuthResult} {r : core.result.Result server.Proceed server.Status}
    {st : server.Status} (h : f = .ok r) (hres : f = .ok (.Err st)) :
    r = .Err st := by
  injection h.symm.trans hres

private theorem t_classified_err {R : server.Status → Prop} {S : server.Proceed → Prop}
    {f : AuthResult} {r : core.result.Result server.Proceed server.Status}
    {st : server.Status} (h : f = .ok r) (hres : f = .ok (.Err st)) (hr : R st) :
    Classified R S r :=
  Or.inl ⟨st, t_result_eq_err h hres, hr⟩

private theorem t_classified_ok {R : server.Status → Prop} {S : server.Proceed → Prop}
    {f : AuthResult} {r : core.result.Result server.Proceed server.Status}
    {p : server.Proceed} (h : f = .ok r) (hres : f = .ok (.Ok p)) (hs : S p) :
    Classified R S r :=
  Or.inr ⟨p, (by injection h.symm.trans hres), hs⟩

private theorem classify_after_filter_none
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (r : core.result.Result server.Proceed server.Status)
    (hvalidEq : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdm : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok (methodKeySpec method))
    (hreqF : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrevF : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrant : policy.expand.effective_grants srv.catalog srv.policy caller
      srv.projection = .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hbatchF : server.is_batch method plan = .ok false)
    (hpartialF : server.is_partial method plan = .ok false)
    (hopF : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hflow : FlowCap plan (methodKeySpec method))
    (h : server.Server.authorize_with_aliases srv caller call revision aliases = .ok r)
    (hfilter : method.item_filter = none) :
    Classified (AfterFilterRefusal srv method plan rules caller revision (ServerFlow.domainOf srv))
      (AfterFilterSuccess srv method plan rules caller revision (ServerFlow.domainOf srv)) r := by
  have hplanCap : PlanCheckCap plan := hflow.1
  have hopLen : plan.operation.val.length + 1 < UScalarTy.Usize.size := hflow.2.2.2.2.1
  have hkeyCap : KeyStatusCap (methodKeySpec method) := hflow.2.2.2.2.2
  have hdenAll : ∀ c ∈ plan.operation.val, ∃ st,
      server.check_denial (ServerFlow.domainOf srv) c = .ok st := by
    intro c hc
    exact denied_check_exists (ServerFlow.domainOf srv) c (hplanCap c hc)
  obtain ⟨credRes, hcredRes⟩ := first_bound_credential_denial_total plan caller
    (ServerFlow.domainOf srv) hdenAll
  cases credRes with
  | some st =>
    have hres := ServerFlow.authorize_no_filter_credential_denial srv caller call revision aliases method (methodKeySpec method) rules plan st hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter hcredRes
    exact t_classified_err h hres (Or.inl hcredRes)
  | none =>
    obtain ⟨staticRes, hstaticRes⟩ := first_static_denial_total method plan
      (alloc.vec.Vec.deref rules) srv.errors (ServerFlow.domainOf srv) hdenAll
    cases staticRes with
    | some st =>
      have hres := ServerFlow.authorize_no_filter_static_denial srv caller call revision aliases method (methodKeySpec method) rules plan st hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter hcredRes hstaticRes
      exact t_classified_err h hres (Or.inr (Or.inl ⟨hcredRes, hstaticRes⟩))
    | none =>
      obtain ⟨pendRes, hpendRes, hpendBound⟩ := pending_index_total method plan
        (alloc.vec.Vec.deref rules) srv.errors
      cases pendRes with
      | none =>
        have hres := ServerFlow.authorize_no_filter_pending_none srv caller call revision aliases method (methodKeySpec method) rules plan hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter hcredRes hstaticRes hpendRes
        have hwithout : server.Server.authorize_without_pending srv method plan
            rules caller revision (ServerFlow.domainOf srv) = .ok r := by
          have heq := h.symm.trans hres
          exact heq.symm
        cases r with
        | Err st =>
          have hw := (authorize_without_pending_exact srv method plan rules caller
            revision (ServerFlow.domainOf srv) hkeyCap hplanCap hopF).2 st |>.mp hwithout
          exact Or.inl ⟨st, rfl, Or.inr (Or.inr ⟨hcredRes, hstaticRes, Or.inl ⟨hpendRes, hw⟩⟩)⟩
        | Ok p =>
          have hw := (authorize_without_pending_exact srv method plan rules caller
            revision (ServerFlow.domainOf srv) hkeyCap hplanCap hopF).1 p |>.mp hwithout
          exact Or.inr ⟨p, rfl, ⟨hcredRes, hstaticRes, Or.inl ⟨hpendRes, hw⟩⟩⟩
      | some chosen =>
        have hchosenLt : chosen.val < plan.operation.val.length := hpendBound chosen rfl
        let check : request.Check := plan.operation.val[chosen.val]'hchosenLt
        have hcheck : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice request.Check)
            plan.operation chosen = .ok check := by
          apply Slice.index_usize_eq_ok_iff.mpr
          exact ⟨hchosenLt, rfl⟩
        have hcapCheck : CheckCap check :=
          hplanCap check (List.getElem_mem hchosenLt)
        have hprev : ∀ c ∈ plan.operation.val, ∃ p,
            server.method_check_preview method c (alloc.vec.Vec.deref rules)
              srv.errors = .ok p := by
          intro c _
          obtain ⟨p, hp, _⟩ := CheckPreview.method_check_preview_exact method c
            (alloc.vec.Vec.deref rules) srv.errors
          exact ⟨p, hp⟩
        cases haddr : check.address with
        | Wildcard pattern =>
          have hres := ServerFlow.authorize_no_filter_pending_wildcard srv caller call revision aliases method (methodKeySpec method) rules plan chosen check pattern hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter hcredRes hstaticRes hpendRes hcheck haddr
          have hpending : server.Server.authorize_pending_wildcard srv method check
              chosen pattern (ServerFlow.domainOf srv) = .ok r := hres.symm.trans h
          cases r with
          | Err st =>
            have wp := (authorize_pending_wildcard_exact srv method check chosen
              pattern (ServerFlow.domainOf srv) hcapCheck).2 st |>.mp hpending
            have hstage : PendingStageRefusal srv method plan rules caller revision
                (ServerFlow.domainOf srv) check chosen st := by
              simp only [PendingStageRefusal, haddr]; exact wp
            exact Or.inl ⟨st, rfl, Or.inr (Or.inr ⟨hcredRes, hstaticRes,
              Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩, hstage⟩⟩)⟩
          | Ok p =>
            have wp := (authorize_pending_wildcard_exact srv method check chosen
              pattern (ServerFlow.domainOf srv) hcapCheck).1 p |>.mp hpending
            have hstage : PendingStageSuccess srv method plan rules caller revision
                (ServerFlow.domainOf srv) check chosen p := by
              simp only [PendingStageSuccess, haddr]; exact wp
            exact Or.inr ⟨p, rfl, ⟨hcredRes, hstaticRes,
              Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩, hstage⟩⟩⟩
        | Unbound =>
          obtain ⟨shared, hshared, _⟩ :=
            ServerHelpers.all_pending_share_target_exact method plan chosen
              (alloc.vec.Vec.deref rules) srv.errors hchosenLt hprev
          obtain ⟨st, hden⟩ := denied_check_exists (ServerFlow.domainOf srv) check hcapCheck
          have hfields := check_denial_fields_of_eq_cap (ServerFlow.domainOf srv)
            check st hcapCheck hden
          have hcd : CheckDenialFields (ServerFlow.domainOf srv) check st :=
            ⟨hden, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
              hfields.2.2.2.2⟩
          have hres := ServerFlow.authorize_no_filter_pending_unbound srv caller call revision aliases method (methodKeySpec method) rules plan chosen check st shared hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter hcredRes hstaticRes hpendRes hcheck haddr hshared hden
          have hstage : PendingStageRefusal srv method plan rules caller revision
              (ServerFlow.domainOf srv) check chosen st := by
            simp only [PendingStageRefusal, haddr]; exact hcd
          exact t_classified_err h hres (Or.inr (Or.inr ⟨hcredRes, hstaticRes,
            Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩, hstage⟩⟩))
        | Concrete name1 =>
          obtain ⟨shared, hshared, _⟩ :=
            ServerHelpers.all_pending_share_target_exact method plan chosen
              (alloc.vec.Vec.deref rules) srv.errors hchosenLt hprev
          cases shared with
          | false =>
            obtain ⟨st, hden⟩ := denied_check_exists (ServerFlow.domainOf srv) check hcapCheck
            have hfields := check_denial_fields_of_eq_cap (ServerFlow.domainOf srv)
              check st hcapCheck hden
            have hcd : CheckDenialFields (ServerFlow.domainOf srv) check st :=
              ⟨hden, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
                hfields.2.2.2.2⟩
            have hres := ServerFlow.authorize_no_filter_pending_concrete_denial srv caller call revision aliases method (methodKeySpec method) rules plan chosen check name1 st hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter hcredRes hstaticRes hpendRes hcheck haddr hshared hden
            have hstage : PendingStageRefusal srv method plan rules caller revision
                (ServerFlow.domainOf srv) check chosen st := by
              simp only [PendingStageRefusal, haddr]
              exact Or.inl ⟨hshared, hcd⟩
            exact t_classified_err h hres (Or.inr (Or.inr ⟨hcredRes, hstaticRes,
              Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩, hstage⟩⟩))
          | true =>
            obtain ⟨kind, hkind, _⟩ := read_kind_for_maybe_custom_exact method
            obtain ⟨extra, exp, hExtra, pkl, hExtraVal⟩ :=
              extra_pending_keys_exact method plan chosen rules srv.errors hchosenLt hprev
            have hExtraSpec : ExtraPendingSpec method plan rules srv.errors chosen
                check extra := by
              refine ⟨hExtra, exp, ?_, hExtraVal⟩
              simpa [check, alloc.vec.Vec.deref] using pkl
            obtain ⟨stD, hdenD⟩ := denied_check_exists (ServerFlow.domainOf srv) check hcapCheck
            have hfieldsD := check_denial_fields_of_eq_cap (ServerFlow.domainOf srv)
              check stD hcapCheck hdenD
            have hcdD : CheckDenialFields (ServerFlow.domainOf srv) check stD :=
              ⟨hdenD, hfieldsD.1, hfieldsD.2.1, hfieldsD.2.2.1, hfieldsD.2.2.2.1,
                hfieldsD.2.2.2.2⟩
            obtain ⟨disclose, hdisclose, _⟩ :=
              may_report_missing_exact srv (alloc.vec.Vec.deref rules) check name1
            let read0 : server.Read := ServerFlow.readInput rules srv.errors kind plan
              name1 stD disclose extra revision.bytes caller.subject_context
            have hExtraLen : extra.val.length ≤ plan.operation.val.length := by
              rw [hExtraVal]; exact PendingKeyList.length_le pkl
            have hkeysCap : 1 + extra.val.length < UScalarTy.Usize.size := by omega
            have hpredCap : read0.predicates.val.length + rules.val.length <
                UScalarTy.Usize.size := by
              have hlen0 : read0.predicates.val.length = 0 := rfl
              have hbound := rules.bound; omega
            have hevCap : read0.evaluations.val.length + rules.val.length <
                UScalarTy.Usize.size := by
              have hlen0 : read0.evaluations.val.length = 0 := rfl
              have hbound := rules.bound; omega
            obtain ⟨b, outP, outE, hreqEq, hspec, _,_⟩ :=
              require_facts_exact read0 srv.handlers hkeysCap hpredCap hevCap
            let readOut : server.Read := { read0 with predicates := outP, evaluations := outE }
            have hreqEq' : server.Read.require_facts read0 srv.handlers =
                .ok (b, readOut) := by simpa [readOut] using hreqEq
            cases b with
            | true =>
              have hres := ServerFlow.authorize_no_filter_pending_concrete_read srv caller call revision aliases method (methodKeySpec method) rules plan chosen check name1 kind extra stD disclose readOut hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter hcredRes hstaticRes hpendRes hcheck haddr hshared hkind hExtra hdenD hdisclose hreqEq'
              have hs : AfterFilterSuccess srv method plan rules caller revision
                  (ServerFlow.domainOf srv) (pendingReadProceed check name1
                    method.item_filter readOut) :=
                ⟨hcredRes, hstaticRes, Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩,
                  by
                    simp only [PendingStageSuccess, haddr]
                    refine ⟨hshared, kind, extra, disclose, stD, readOut, ?_, hcdD,
                      ?_, rfl⟩
                    · exact ⟨hkind, hExtraSpec, hdisclose⟩
                    · simpa [read0] using hreqEq'⟩⟩
              exact t_classified_ok h hres
                (by simpa [pendingReadProceed, hfilter, proceedRead1] using hs)
            | false =>
              have hres := ServerFlow.authorize_no_filter_pending_concrete_refuse srv caller call revision aliases method (methodKeySpec method) rules plan chosen check name1 kind extra stD disclose readOut hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF hfilter hcredRes hstaticRes hpendRes hcheck haddr hshared hkind hExtra hdenD hdisclose hreqEq'
              have hstEq : readOut.denial = stD := rfl
              have hstage : PendingStageRefusal srv method plan rules caller revision
                  (ServerFlow.domainOf srv) check chosen readOut.denial := by
                simp only [PendingStageRefusal, haddr]
                refine Or.inr ⟨hshared, kind, extra, disclose, readOut, ?_, ?_, ?_, ?_⟩
                · exact ⟨hkind, hExtraSpec, hdisclose⟩
                · rw [hstEq]; exact hcdD
                · have hreqFalse : server.Read.require_facts read0 srv.handlers =
                      .ok (false, readOut) := by simpa using hreqEq'
                  rw [hstEq]
                  simpa [read0] using hreqFalse
                · rfl
              exact t_classified_err h hres (Or.inr (Or.inr ⟨hcredRes, hstaticRes,
                Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩, hstage⟩⟩))


private theorem classify_after_filter_some
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (r : core.result.Result server.Proceed server.Status)
    (hvalidEq : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdm : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok (methodKeySpec method))
    (hreqF : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrevF : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrant : policy.expand.effective_grants srv.catalog srv.policy caller
      srv.projection = .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hbatchF : server.is_batch method plan = .ok false)
    (hpartialF : server.is_partial method plan = .ok false)
    (hopF : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hflow : FlowCap plan (methodKeySpec method))
    (h : server.Server.authorize_with_aliases srv caller call revision aliases = .ok r)
    (filter : descriptor.Permission)
    (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method
      (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true)
    :
    Classified (AfterFilterRefusal srv method plan rules caller revision (ServerFlow.domainOf srv))
      (AfterFilterSuccess srv method plan rules caller revision (ServerFlow.domainOf srv)) r := by
  have hplanCap : PlanCheckCap plan := hflow.1
  have hopLen : plan.operation.val.length + 1 < UScalarTy.Usize.size := hflow.2.2.2.2.1
  have hkeyCap : KeyStatusCap (methodKeySpec method) := hflow.2.2.2.2.2
  have hdenAll : ∀ c ∈ plan.operation.val, ∃ st,
      server.check_denial (ServerFlow.domainOf srv) c = .ok st := by
    intro c hc
    exact denied_check_exists (ServerFlow.domainOf srv) c (hplanCap c hc)
  obtain ⟨credRes, hcredRes⟩ := first_bound_credential_denial_total plan caller
    (ServerFlow.domainOf srv) hdenAll
  cases credRes with
  | some st =>
    have hres := ServerFlow.authorize_filtered_credential_denial srv caller call revision aliases method (methodKeySpec method) rules plan st hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF filter hfilter hcontains hcredRes
    exact t_classified_err h hres (Or.inl hcredRes)
  | none =>
    obtain ⟨staticRes, hstaticRes⟩ := first_static_denial_total method plan
      (alloc.vec.Vec.deref rules) srv.errors (ServerFlow.domainOf srv) hdenAll
    cases staticRes with
    | some st =>
      have hres := ServerFlow.authorize_filtered_static_denial srv caller call revision aliases method (methodKeySpec method) rules plan st hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF filter hfilter hcontains hcredRes hstaticRes
      exact t_classified_err h hres (Or.inr (Or.inl ⟨hcredRes, hstaticRes⟩))
    | none =>
      obtain ⟨pendRes, hpendRes, hpendBound⟩ := pending_index_total method plan
        (alloc.vec.Vec.deref rules) srv.errors
      cases pendRes with
      | none =>
        have hres := ServerFlow.authorize_filtered_pending_none srv caller call revision aliases method (methodKeySpec method) rules plan hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF filter hfilter hcontains hcredRes hstaticRes hpendRes
        have hwithout : server.Server.authorize_without_pending srv method plan
            rules caller revision (ServerFlow.domainOf srv) = .ok r := by
          have heq := h.symm.trans hres
          exact heq.symm
        cases r with
        | Err st =>
          have hw := (authorize_without_pending_exact srv method plan rules caller
            revision (ServerFlow.domainOf srv) hkeyCap hplanCap hopF).2 st |>.mp hwithout
          exact Or.inl ⟨st, rfl, Or.inr (Or.inr ⟨hcredRes, hstaticRes, Or.inl ⟨hpendRes, hw⟩⟩)⟩
        | Ok p =>
          have hw := (authorize_without_pending_exact srv method plan rules caller
            revision (ServerFlow.domainOf srv) hkeyCap hplanCap hopF).1 p |>.mp hwithout
          exact Or.inr ⟨p, rfl, ⟨hcredRes, hstaticRes, Or.inl ⟨hpendRes, hw⟩⟩⟩
      | some chosen =>
        have hchosenLt : chosen.val < plan.operation.val.length := hpendBound chosen rfl
        let check : request.Check := plan.operation.val[chosen.val]'hchosenLt
        have hcheck : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice request.Check)
            plan.operation chosen = .ok check := by
          apply Slice.index_usize_eq_ok_iff.mpr
          exact ⟨hchosenLt, rfl⟩
        have hcapCheck : CheckCap check :=
          hplanCap check (List.getElem_mem hchosenLt)
        have hprev : ∀ c ∈ plan.operation.val, ∃ p,
            server.method_check_preview method c (alloc.vec.Vec.deref rules)
              srv.errors = .ok p := by
          intro c _
          obtain ⟨p, hp, _⟩ := CheckPreview.method_check_preview_exact method c
            (alloc.vec.Vec.deref rules) srv.errors
          exact ⟨p, hp⟩
        cases haddr : check.address with
        | Wildcard pattern =>
          have hres := ServerFlow.authorize_filtered_pending_wildcard srv caller call revision aliases method (methodKeySpec method) rules plan chosen check pattern hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF filter hfilter hcontains hcredRes hstaticRes hpendRes hcheck haddr
          have hpending : server.Server.authorize_pending_wildcard srv method check
              chosen pattern (ServerFlow.domainOf srv) = .ok r := hres.symm.trans h
          cases r with
          | Err st =>
            have wp := (authorize_pending_wildcard_exact srv method check chosen
              pattern (ServerFlow.domainOf srv) hcapCheck).2 st |>.mp hpending
            have hstage : PendingStageRefusal srv method plan rules caller revision
                (ServerFlow.domainOf srv) check chosen st := by
              simp only [PendingStageRefusal, haddr]; exact wp
            exact Or.inl ⟨st, rfl, Or.inr (Or.inr ⟨hcredRes, hstaticRes,
              Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩, hstage⟩⟩)⟩
          | Ok p =>
            have wp := (authorize_pending_wildcard_exact srv method check chosen
              pattern (ServerFlow.domainOf srv) hcapCheck).1 p |>.mp hpending
            have hstage : PendingStageSuccess srv method plan rules caller revision
                (ServerFlow.domainOf srv) check chosen p := by
              simp only [PendingStageSuccess, haddr]; exact wp
            exact Or.inr ⟨p, rfl, ⟨hcredRes, hstaticRes,
              Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩, hstage⟩⟩⟩
        | Unbound =>
          obtain ⟨shared, hshared, _⟩ :=
            ServerHelpers.all_pending_share_target_exact method plan chosen
              (alloc.vec.Vec.deref rules) srv.errors hchosenLt hprev
          obtain ⟨st, hden⟩ := denied_check_exists (ServerFlow.domainOf srv) check hcapCheck
          have hfields := check_denial_fields_of_eq_cap (ServerFlow.domainOf srv)
            check st hcapCheck hden
          have hcd : CheckDenialFields (ServerFlow.domainOf srv) check st :=
            ⟨hden, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
              hfields.2.2.2.2⟩
          have hres := ServerFlow.authorize_filtered_pending_unbound srv caller call revision aliases method (methodKeySpec method) rules plan chosen check st shared hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF filter hfilter hcontains hcredRes hstaticRes hpendRes hcheck haddr hshared hden
          have hstage : PendingStageRefusal srv method plan rules caller revision
              (ServerFlow.domainOf srv) check chosen st := by
            simp only [PendingStageRefusal, haddr]; exact hcd
          exact t_classified_err h hres (Or.inr (Or.inr ⟨hcredRes, hstaticRes,
            Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩, hstage⟩⟩))
        | Concrete name1 =>
          obtain ⟨shared, hshared, _⟩ :=
            ServerHelpers.all_pending_share_target_exact method plan chosen
              (alloc.vec.Vec.deref rules) srv.errors hchosenLt hprev
          cases shared with
          | false =>
            obtain ⟨st, hden⟩ := denied_check_exists (ServerFlow.domainOf srv) check hcapCheck
            have hfields := check_denial_fields_of_eq_cap (ServerFlow.domainOf srv)
              check st hcapCheck hden
            have hcd : CheckDenialFields (ServerFlow.domainOf srv) check st :=
              ⟨hden, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
                hfields.2.2.2.2⟩
            have hres := ServerFlow.authorize_filtered_pending_concrete_denial srv caller call revision aliases method (methodKeySpec method) rules plan chosen check name1 st hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF filter hfilter hcontains hcredRes hstaticRes hpendRes hcheck haddr hshared hden
            have hstage : PendingStageRefusal srv method plan rules caller revision
                (ServerFlow.domainOf srv) check chosen st := by
              simp only [PendingStageRefusal, haddr]
              exact Or.inl ⟨hshared, hcd⟩
            exact t_classified_err h hres (Or.inr (Or.inr ⟨hcredRes, hstaticRes,
              Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩, hstage⟩⟩))
          | true =>
            obtain ⟨kind, hkind, _⟩ := read_kind_for_maybe_custom_exact method
            obtain ⟨extra, exp, hExtra, pkl, hExtraVal⟩ :=
              extra_pending_keys_exact method plan chosen rules srv.errors hchosenLt hprev
            have hExtraSpec : ExtraPendingSpec method plan rules srv.errors chosen
                check extra := by
              refine ⟨hExtra, exp, ?_, hExtraVal⟩
              simpa [check, alloc.vec.Vec.deref] using pkl
            obtain ⟨stD, hdenD⟩ := denied_check_exists (ServerFlow.domainOf srv) check hcapCheck
            have hfieldsD := check_denial_fields_of_eq_cap (ServerFlow.domainOf srv)
              check stD hcapCheck hdenD
            have hcdD : CheckDenialFields (ServerFlow.domainOf srv) check stD :=
              ⟨hdenD, hfieldsD.1, hfieldsD.2.1, hfieldsD.2.2.1, hfieldsD.2.2.2.1,
                hfieldsD.2.2.2.2⟩
            obtain ⟨disclose, hdisclose, _⟩ :=
              may_report_missing_exact srv (alloc.vec.Vec.deref rules) check name1
            let read0 : server.Read := ServerFlow.readInput rules srv.errors kind plan
              name1 stD disclose extra revision.bytes caller.subject_context
            have hExtraLen : extra.val.length ≤ plan.operation.val.length := by
              rw [hExtraVal]; exact PendingKeyList.length_le pkl
            have hkeysCap : 1 + extra.val.length < UScalarTy.Usize.size := by omega
            have hpredCap : read0.predicates.val.length + rules.val.length <
                UScalarTy.Usize.size := by
              have hlen0 : read0.predicates.val.length = 0 := rfl
              have hbound := rules.bound; omega
            have hevCap : read0.evaluations.val.length + rules.val.length <
                UScalarTy.Usize.size := by
              have hlen0 : read0.evaluations.val.length = 0 := rfl
              have hbound := rules.bound; omega
            obtain ⟨b, outP, outE, hreqEq, hspec, _,_⟩ :=
              require_facts_exact read0 srv.handlers hkeysCap hpredCap hevCap
            let readOut : server.Read := { read0 with predicates := outP, evaluations := outE }
            have hreqEq' : server.Read.require_facts read0 srv.handlers =
                .ok (b, readOut) := by simpa [readOut] using hreqEq
            cases b with
            | true =>
              have hres := ServerFlow.authorize_filtered_pending_concrete_read srv caller call revision aliases method (methodKeySpec method) rules plan chosen check name1 kind extra (ServerFlow.vec2 (.Predicate check.permission.key name1) (.FilterItems filter.key)) stD disclose readOut hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF filter hfilter hcontains hcredRes hstaticRes hpendRes hcheck haddr hshared hkind hExtra hdenD hdisclose (maybe_push_item_filter_vec1_some _ _) hreqEq'
              have hs : AfterFilterSuccess srv method plan rules caller revision
                  (ServerFlow.domainOf srv) (pendingReadProceed check name1
                    method.item_filter readOut) :=
                ⟨hcredRes, hstaticRes, Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩,
                  by
                    simp only [PendingStageSuccess, haddr]
                    refine ⟨hshared, kind, extra, disclose, stD, readOut, ?_, hcdD,
                      ?_, rfl⟩
                    · exact ⟨hkind, hExtraSpec, hdisclose⟩
                    · simpa [read0] using hreqEq'⟩⟩
              exact t_classified_ok h hres
                (by simpa [pendingReadProceed, hfilter, proceedRead1] using hs)
            | false =>
              have hres := ServerFlow.authorize_filtered_pending_concrete_refuse srv caller call revision aliases method (methodKeySpec method) rules plan chosen check name1 kind extra stD disclose readOut hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF hopF filter hfilter hcontains hcredRes hstaticRes hpendRes hcheck haddr hshared hkind hExtra hdenD hdisclose hreqEq'
              have hstEq : readOut.denial = stD := rfl
              have hstage : PendingStageRefusal srv method plan rules caller revision
                  (ServerFlow.domainOf srv) check chosen readOut.denial := by
                simp only [PendingStageRefusal, haddr]
                refine Or.inr ⟨hshared, kind, extra, disclose, readOut, ?_, ?_, ?_, ?_⟩
                · exact ⟨hkind, hExtraSpec, hdisclose⟩
                · rw [hstEq]; exact hcdD
                · have hreqFalse : server.Read.require_facts read0 srv.handlers =
                      .ok (false, readOut) := by simpa using hreqEq'
                  rw [hstEq]
                  simpa [read0] using hreqFalse
                · rfl
              exact t_classified_err h hres (Or.inr (Or.inr ⟨hcredRes, hstaticRes,
                Or.inr ⟨chosen, check, ⟨hpendRes, hcheck⟩, hstage⟩⟩))


private theorem classify_nonbatch_requirements
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (r : core.result.Result server.Proceed server.Status)
    (hvalidEq : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdm : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok (methodKeySpec method))
    (hreqF : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrevF : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrant : policy.expand.effective_grants srv.catalog srv.policy caller
      srv.projection = .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hbatchF : server.is_batch method plan = .ok false)
    (hpartialF : server.is_partial method plan = .ok false)
    (hnb : ¬ IsBatchP method plan) (hnpart : ¬ IsPartialP method plan)
    (hflow : FlowCap plan (methodKeySpec method))
    (h : server.Server.authorize_with_aliases srv caller call revision aliases = .ok r) :
    Classified (RequirementsNonBatchRefusal srv method plan rules caller revision
        (ServerFlow.domainOf srv))
      (RequirementsNonBatchSuccess srv method plan rules caller revision
        (ServerFlow.domainOf srv)) r := by
  have hplanCap : PlanCheckCap plan := hflow.1
  obtain ⟨bop, hbop⟩ := vec_is_empty_exists plan.operation
  cases bop with
  | true =>
    obtain ⟨st, hden⟩ := denied_key_exists (ServerFlow.domainOf srv)
      (methodKeySpec method) hflow.2.2.2.2.2
    have hdenSpec : DeniedKeyEmpty (ServerFlow.domainOf srv)
        (methodKeySpec method) st :=
      (denied_empty_iff_fields (ServerFlow.domainOf srv)
        (methodKeySpec method) st hflow.2.2.2.2.2).mp hden
    have hres := ServerFlow.authorize_empty_operation srv caller call revision
      aliases method (methodKeySpec method) rules plan st hvalidEq hlookup hdm
      hkey hreqF hrevF hgrant hbind hbatchF hpartialF hbop hden
    exact t_classified_err h hres (⟨hnb, hnpart, Or.inl ⟨hbop, hdenSpec⟩⟩ : RequirementsNonBatchRefusal srv method plan rules caller revision (ServerFlow.domainOf srv) st)
  | false =>
    by_cases hnone : method.item_filter = none
    · have hready : ItemFilterReady srv method := Or.inl hnone
      have hclass := classify_after_filter_none srv caller call revision aliases
        method plan rules r hvalidEq hlookup hdm hkey hreqF hrevF hgrant
        hbind hbatchF hpartialF hbop hflow h hnone
      cases hclass with
      | inl he =>
        rcases he with ⟨st, hst, har⟩
        exact Or.inl ⟨st, hst, ⟨hnb, hnpart, Or.inr ⟨hbop, Or.inr ⟨hready, har⟩⟩⟩⟩
      | inr hs =>
        rcases hs with ⟨p, hp, hsuc⟩
        exact Or.inr ⟨p, hp, ⟨hnb, hnpart, hbop, hready, hsuc⟩⟩
    · obtain ⟨filter, hfilter⟩ : ∃ f, method.item_filter = some f := by
        cases hm : method.item_filter with
        | none => exact False.elim (hnone hm)
        | some f => exact ⟨f, rfl⟩
      by_cases hcont : ContainsRpc method srv.handlers.item_filters
      · have hcontains : server.contains_rpc method
            (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true :=
          (AuthorizeExact.contains_rpc_true_iff method
            (alloc.vec.Vec.deref srv.handlers.item_filters)).mpr hcont
        have hready : ItemFilterReady srv method :=
          Or.inr ⟨filter, hfilter, hcont⟩
        have hclass := classify_after_filter_some srv caller call revision aliases
          method plan rules r hvalidEq hlookup hdm hkey hreqF hrevF hgrant
          hbind hbatchF hpartialF hbop hflow h filter hfilter hcontains
        cases hclass with
        | inl he =>
          rcases he with ⟨st, hst, har⟩
          exact Or.inl ⟨st, hst, ⟨hnb, hnpart, Or.inr ⟨hbop, Or.inr ⟨hready, har⟩⟩⟩⟩
        | inr hs =>
          rcases hs with ⟨p, hp, hsuc⟩
          exact Or.inr ⟨p, hp, ⟨hnb, hnpart, hbop, hready, hsuc⟩⟩
      · have hblocked : ItemFilterBlocked srv method :=
          ⟨filter, hfilter, hcont⟩
        have hcontainsF : server.contains_rpc method
            (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok false :=
          (AuthorizeExact.contains_rpc_false_iff method
            (alloc.vec.Vec.deref srv.handlers.item_filters)).mpr hcont
        obtain ⟨check0, hzero⟩ := t_first_index_exists plan.operation hbop
        have hmem : check0 ∈ plan.operation.val := firstOperation_mem plan check0 hzero
        have hcap0 : CheckCap check0 := hplanCap check0 hmem
        obtain ⟨st, hst⟩ := denied_check_exists (ServerFlow.domainOf srv) check0 hcap0
        have hfields := check_denial_fields_of_eq_cap (ServerFlow.domainOf srv)
          check0 st hcap0 hst
        have hcd : CheckDenialFields (ServerFlow.domainOf srv) check0 st :=
          ⟨hst, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
            hfields.2.2.2.2⟩
        have hres := ServerFlow.authorize_filter_missing_handler srv caller call
          revision aliases method (methodKeySpec method) rules plan filter check0
          st hvalidEq hlookup hdm hkey hreqF hrevF hgrant hbind hbatchF hpartialF
          hbop hfilter hcontainsF hzero hst
        exact t_classified_err h hres (⟨hnb, hnpart, Or.inr ⟨hbop, Or.inl ⟨hblocked,
          check0, hzero, hcd⟩⟩⟩ : RequirementsNonBatchRefusal srv method plan rules caller revision (ServerFlow.domainOf srv) st)


private theorem wrap_req_refusal
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (rules : alloc.vec.Vec policy.Rule)
    (plan : request.Plan) (st : server.Status)
    (hvalidP : AliasesValid srv.catalog aliases)
    (hmeth : RpcFirst srv.catalog call.rpc method)
    (hdm : method.disposition = .Requirements)
    (hbreq : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hbrev : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrant : policy.expand.effective_grants srv.catalog srv.policy caller
      srv.projection = .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hrel : RequirementsAfterBindRefusal srv method plan rules caller revision
      (ServerFlow.domainOf srv) st) :
    AuthorizeRefusal srv caller call revision aliases (ServerFlow.domainOf srv) st := by
  refine Or.inr ⟨hvalidP, Or.inr ⟨method, hmeth, ?_⟩⟩
  simp only [hdm]
  exact Or.inr ⟨hbreq, Or.inr ⟨hbrev, Or.inr ⟨rules, hgrant,
    Or.inr ⟨plan, hbind, hrel⟩⟩⟩⟩

private theorem wrap_req_success
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (rules : alloc.vec.Vec policy.Rule)
    (plan : request.Plan) (p : server.Proceed)
    (hvalidP : AliasesValid srv.catalog aliases)
    (hmeth : RpcFirst srv.catalog call.rpc method)
    (hdm : method.disposition = .Requirements)
    (hbreq : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hbrev : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrant : policy.expand.effective_grants srv.catalog srv.policy caller
      srv.projection = .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hrel : BatchDispatchSuccess srv method plan caller rules
        (ServerFlow.domainOf srv) p ∨
      RequirementsNonBatchSuccess srv method plan rules caller revision
        (ServerFlow.domainOf srv) p) :
    AuthorizeSuccess srv caller call revision aliases p := by
  refine ⟨hvalidP, method, hmeth, ?_⟩
  simp only [hdm]
  exact ⟨rules, hgrant, plan, hbind, hbreq, hbrev, hrel⟩


private theorem reverse_main
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        aliases = .ok result)
    (r : core.result.Result server.Proceed server.Status)
    (h : server.Server.authorize_with_aliases srv caller call revision aliases = .ok r) :
    Classified (AuthorizeRefusal srv caller call revision aliases
        (ServerFlow.domainOf srv))
      (AuthorizeSuccess srv caller call revision aliases) r := by
  obtain ⟨bv, hbv, hbiff⟩ := AuthzProof.Alias.valid_for_catalog_iff srv.catalog aliases
  cases bv with
  | false =>
    have hnot : ¬ AliasesValid srv.catalog aliases := by
      intro hv
      have ht : false = true := hbiff.mpr hv
      cases ht
    have hres := ServerFlow.authorize_invalid_aliases srv caller call revision
      aliases hbv
    exact t_classified_err h hres (Or.inl ⟨hnot, rfl⟩)
  | true =>
    have hvalidP : AliasesValid srv.catalog aliases := hbiff.mp rfl
    obtain ⟨lookupRes, hlookupRes, _⟩ := AuthzProof.Lookup.rpc srv.catalog call.rpc
    cases lookupRes with
    | none =>
      have habsent : RpcAbsent srv.catalog call.rpc :=
        (lookup_none_iff srv.catalog call.rpc).mp hlookupRes
      obtain ⟨st, hst⟩ := denied_empty_exists (ServerFlow.domainOf srv)
      have hden : DeniedEmpty (ServerFlow.domainOf srv) st :=
        (denied_empty_iff_fields (ServerFlow.domainOf srv) ServerFlow.emptyText
          st keyStatusCap_empty).mp hst
      have hres := ServerFlow.authorize_unknown_rpc srv caller call revision
        aliases st hbv hlookupRes hst
      refine t_classified_err h hres ?_
      exact Or.inr ⟨hvalidP, Or.inl ⟨habsent, hden⟩⟩
    | some method =>
      have hmeth : RpcFirst srv.catalog call.rpc method :=
        (lookup_some_iff srv.catalog call.rpc method).mp hlookupRes
      have hkey : server.method_key method = .ok (methodKeySpec method) :=
        method_key_exact method
      have hkeyCap : KeyStatusCap (methodKeySpec method) :=
        hKeyCap method (methodKeySpec method) hlookupRes hkey
      cases hdm : method.disposition with
      | Undeclared =>
        obtain ⟨st, hst⟩ := denied_empty_exists (ServerFlow.domainOf srv)
        have hden : DeniedEmpty (ServerFlow.domainOf srv) st :=
          (denied_empty_iff_fields (ServerFlow.domainOf srv) ServerFlow.emptyText
            st keyStatusCap_empty).mp hst
        have hres := ServerFlow.authorize_undeclared srv caller call revision
          aliases method st hbv hlookupRes hdm hst
        refine t_classified_err h hres ?_
        refine Or.inr ⟨hvalidP, Or.inr ⟨method, hmeth, ?_⟩⟩
        simp only [hdm]; exact hden
      | Unimplemented =>
        obtain ⟨st, hst⟩ : ∃ st, server.Status.unimplemented
            (ServerFlow.domainOf srv) = .ok st :=
          ⟨_, unimplemented_eq_status (ServerFlow.domainOf srv)⟩
        have hfields : UnimplementedFields (ServerFlow.domainOf srv) st :=
          (unimplemented_iff_fields (ServerFlow.domainOf srv) st).mp hst
        have hres := ServerFlow.authorize_unimplemented srv caller call revision
          aliases method st hbv hlookupRes hdm hst
        refine t_classified_err h hres ?_
        refine Or.inr ⟨hvalidP, Or.inr ⟨method, hmeth, ?_⟩⟩
        simp only [hdm]; exact hfields
      | HandlerPolicy policyName =>
        obtain ⟨b, hb, hbiffC⟩ := contains_exact srv.handlers.policies policyName
        cases b with
        | true =>
          have hcontainsP : ContainsText srv.handlers.policies policyName :=
            hbiffC.mp rfl
          have hres := ServerFlow.authorize_handler_policy_registered srv caller
            call revision aliases method policyName hbv hlookupRes hdm hb
          have hres' : server.Server.authorize_with_aliases srv caller call
              revision aliases = .ok (.Ok (proceedComplete1
                (.HandlerPolicy policyName) .NoChange)) := by
            simpa [proceedComplete1] using hres
          refine t_classified_ok h hres' ?_
          refine ⟨hvalidP, method, hmeth, ?_⟩
          simp only [hdm]; exact ⟨hcontainsP, trivial⟩
        | false =>
          have hnotContains : ¬ ContainsText srv.handlers.policies policyName := by
            intro hc
            have ht : false = true := hbiffC.mpr hc
            cases ht
          obtain ⟨st, hst⟩ := denied_empty_exists (ServerFlow.domainOf srv)
          have hden : DeniedEmpty (ServerFlow.domainOf srv) st :=
            (denied_empty_iff_fields (ServerFlow.domainOf srv) ServerFlow.emptyText
              st keyStatusCap_empty).mp hst
          have hres := ServerFlow.authorize_handler_policy_unregistered srv
            caller call revision aliases method policyName st hbv hlookupRes hdm
            hb hst
          refine t_classified_err h hres ?_
          refine Or.inr ⟨hvalidP, Or.inr ⟨method, hmeth, ?_⟩⟩
          simp only [hdm]; exact ⟨hnotContains, hden⟩
      | Requirements =>
        obtain ⟨breq, hbreq⟩ := vec_is_empty_exists method.requirements
        cases breq with
        | true =>
          obtain ⟨st, hst⟩ := denied_key_exists (ServerFlow.domainOf srv)
            (methodKeySpec method) hkeyCap
          have hden : DeniedKeyEmpty (ServerFlow.domainOf srv)
              (methodKeySpec method) st :=
            (denied_empty_iff_fields (ServerFlow.domainOf srv)
              (methodKeySpec method) st hkeyCap).mp hst
          have hres := ServerFlow.authorize_empty_requirements srv caller call
            revision aliases method (methodKeySpec method) st hbv hlookupRes hdm
            hkey hbreq hst
          refine t_classified_err h hres ?_
          refine Or.inr ⟨hvalidP, Or.inr ⟨method, hmeth, ?_⟩⟩
          simp only [hdm]; exact Or.inl ⟨hbreq, hden⟩
        | false =>
          obtain ⟨brev, hbrev⟩ := slice_is_empty_exists revision.bytes
          cases brev with
          | true =>
            have hres := ServerFlow.authorize_empty_revision srv caller call
              revision aliases method (methodKeySpec method) hbv hlookupRes hdm
              hkey hbreq hbrev
            refine t_classified_err h hres ?_
            refine Or.inr ⟨hvalidP, Or.inr ⟨method, hmeth, ?_⟩⟩
            simp only [hdm]
            exact Or.inr ⟨hbreq, Or.inl ⟨hbrev, rfl⟩⟩
          | false =>
            obtain ⟨gRes, hgRes⟩ := hGrantsTotal method hlookupRes
            cases gRes with
            | Err err =>
              have hres := ServerFlow.authorize_effective_grants_error srv
                caller call revision aliases method (methodKeySpec method) err
                hbv hlookupRes hdm hkey hbreq hbrev hgRes
              refine t_classified_err h hres ?_
              refine Or.inr ⟨hvalidP, Or.inr ⟨method, hmeth, ?_⟩⟩
              simp only [hdm]
              exact Or.inr ⟨hbreq, Or.inr ⟨hbrev, Or.inl ⟨err, hgRes, rfl⟩⟩⟩
            | Ok rules =>
              obtain ⟨bRes, hbRes⟩ := hBindTotal method hlookupRes
              cases bRes with
              | Err derr =>
                obtain ⟨st, hst⟩ := denied_key_exists (ServerFlow.domainOf srv)
                  (methodKeySpec method) hkeyCap
                have hden : DeniedKeyEmpty (ServerFlow.domainOf srv)
                    (methodKeySpec method) st :=
                  (denied_empty_iff_fields (ServerFlow.domainOf srv)
                    (methodKeySpec method) st hkeyCap).mp hst
                have hres := ServerFlow.authorize_bind_error srv caller call
                  revision aliases method (methodKeySpec method) rules derr st
                  hbv hlookupRes hdm hkey hbreq hbrev hgRes hbRes hst
                refine t_classified_err h hres ?_
                refine Or.inr ⟨hvalidP, Or.inr ⟨method, hmeth, ?_⟩⟩
                simp only [hdm]
                exact Or.inr ⟨hbreq, Or.inr ⟨hbrev, Or.inr ⟨rules, hgRes,
                  Or.inl ⟨⟨derr, hbRes⟩, hden⟩⟩⟩⟩
              | Ok plan =>
                have hflow := hFlowCap method (methodKeySpec method) plan
                  hlookupRes hkey hbRes
                obtain ⟨bbatch, hbbatch⟩ := is_batch_exists method plan
                -- is_batch_exists is in ServerComposition namespace; use full
                cases bbatch with
                | true =>
                  have hisbatch : IsBatchP method plan :=
                    (is_batch_true_iff method plan).mp hbbatch
                  have hres := ServerFlow.authorize_batch_dispatch srv caller
                    call revision aliases method (methodKeySpec method) rules plan
                    hbv hlookupRes hdm hkey hbreq hbrev hgRes hbRes hbbatch
                  have hBatch : server.authorize_batch method plan caller
                      (alloc.vec.Vec.deref rules) srv.errors srv.handlers
                      (ServerFlow.domainOf srv) = .ok r := hres.symm.trans h
                  cases r with
                  | Err st =>
                    have hdisp : BatchDispatchRefusal srv method plan caller rules
                        (ServerFlow.domainOf srv) st :=
                      ⟨Or.inl hisbatch, hBatch⟩
                    have hrel := wrap_req_refusal srv caller call revision aliases
                      method rules plan st hvalidP hmeth hdm hbreq hbrev hgRes
                      hbRes (Or.inl hdisp)
                    exact Or.inl ⟨st, rfl, hrel⟩
                  | Ok p =>
                    have hdisp : BatchDispatchSuccess srv method plan caller rules
                        (ServerFlow.domainOf srv) p :=
                      ⟨Or.inl hisbatch, hBatch⟩
                    have hrel := wrap_req_success srv caller call revision aliases
                      method rules plan p hvalidP hmeth hdm hbreq hbrev hgRes
                      hbRes (Or.inl hdisp)
                    exact Or.inr ⟨p, rfl, hrel⟩
                | false =>
                  have hnb : ¬ IsBatchP method plan :=
                    (is_batch_false_iff method plan).mp hbbatch
                  obtain ⟨bpart, hbpart⟩ := is_partial_exists method plan
                  cases bpart with
                  | true =>
                    have hispart : IsPartialP method plan :=
                      (is_partial_true_iff method plan).mp hbpart
                    have hres := ServerFlow.authorize_partial_dispatch srv caller
                      call revision aliases method (methodKeySpec method) rules plan
                      hbv hlookupRes hdm hkey hbreq hbrev hgRes hbRes hbbatch hbpart
                    have hBatch : server.authorize_batch method plan caller
                        (alloc.vec.Vec.deref rules) srv.errors srv.handlers
                        (ServerFlow.domainOf srv) = .ok r := hres.symm.trans h
                    cases r with
                    | Err st =>
                      have hdisp : BatchDispatchRefusal srv method plan caller rules
                          (ServerFlow.domainOf srv) st :=
                        ⟨Or.inr hispart, hBatch⟩
                      have hrel := wrap_req_refusal srv caller call revision aliases
                        method rules plan st hvalidP hmeth hdm hbreq hbrev hgRes
                        hbRes (Or.inl hdisp)
                      exact Or.inl ⟨st, rfl, hrel⟩
                    | Ok p =>
                      have hdisp : BatchDispatchSuccess srv method plan caller rules
                          (ServerFlow.domainOf srv) p :=
                        ⟨Or.inr hispart, hBatch⟩
                      have hrel := wrap_req_success srv caller call revision aliases
                        method rules plan p hvalidP hmeth hdm hbreq hbrev hgRes
                        hbRes (Or.inl hdisp)
                      exact Or.inr ⟨p, rfl, hrel⟩
                  | false =>
                    have hnpart : ¬ IsPartialP method plan :=
                      (is_partial_false_iff method plan).mp hbpart
                    have hcl := classify_nonbatch_requirements srv caller call
                      revision aliases method plan rules r hbv hlookupRes hdm hkey
                      hbreq hbrev hgRes hbRes hbbatch hbpart hnb hnpart hflow h
                    cases hcl with
                    | inl he =>
                      rcases he with ⟨st, hst, hrelNB⟩
                      have hrel := wrap_req_refusal srv caller call revision aliases
                        method rules plan st hvalidP hmeth hdm hbreq hbrev hgRes
                        hbRes (Or.inr hrelNB)
                      exact Or.inl ⟨st, hst, hrel⟩
                    | inr hs =>
                      rcases hs with ⟨p, hp, hrelNB⟩
                      have hrel := wrap_req_success srv caller call revision aliases
                        method rules plan p hvalidP hmeth hdm hbreq hbrev hgRes
                        hbRes (Or.inr hrelNB)
                      exact Or.inr ⟨p, hp, hrel⟩


theorem authorize_with_aliases_refusal_iff
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (st : server.Status)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        aliases = .ok result) :
    (server.Server.authorize_with_aliases srv caller call revision aliases =
        .ok (.Err st)) ↔
      AuthorizeRefusal srv caller call revision aliases
        (ServerFlow.domainOf srv) st := by
  constructor
  · intro h
    have hc := reverse_main srv caller call revision aliases hKeyCap hFlowCap
      hGrantsTotal hBindTotal (.Err st) h
    rcases hc with ⟨st', hst', hr⟩ | ⟨p, hp, _⟩
    · have hst : st = st' := by injection hst'
      subst hst
      exact hr
    · cases hp
  · intro hr
    exact authorize_with_aliases_sound_refusal srv caller call revision
      aliases st hKeyCap hFlowCap hr

theorem authorize_with_aliases_success_iff
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (p : server.Proceed)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        aliases = .ok result) :
    (server.Server.authorize_with_aliases srv caller call revision aliases =
        .ok (.Ok p)) ↔
      AuthorizeSuccess srv caller call revision aliases p := by
  constructor
  · intro h
    have hc := reverse_main srv caller call revision aliases hKeyCap hFlowCap
      hGrantsTotal hBindTotal (.Ok p) h
    rcases hc with ⟨st, hst, _⟩ | ⟨p', hp', hs⟩
    · cases hst
    · have hpp : p = p' := by injection hp'
      subst hpp
      exact hs
  · intro hs
    exact authorize_with_aliases_sound_success srv caller call revision aliases
      hKeyCap hFlowCap p hs

theorem authorize_with_aliases_exact
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        aliases = .ok result)
    (r : core.result.Result server.Proceed server.Status) :
    (server.Server.authorize_with_aliases srv caller call revision aliases = .ok r) ↔
      match r with
      | .Err st =>
          AuthorizeRefusal srv caller call revision aliases
            (ServerFlow.domainOf srv) st
      | .Ok p => AuthorizeSuccess srv caller call revision aliases p := by
  cases r with
  | Err st =>
    exact authorize_with_aliases_refusal_iff srv caller call revision aliases
      st hKeyCap hFlowCap hGrantsTotal hBindTotal
  | Ok p =>
    exact authorize_with_aliases_success_iff srv caller call revision aliases
      p hKeyCap hFlowCap hGrantsTotal hBindTotal

theorem authorize_exact
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok (.Ok plan) →
      FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok result)
    (r : core.result.Result server.Proceed server.Status) :
    (server.Server.authorize srv caller call revision = .ok r) ↔
      match r with
      | .Err st =>
          AuthorizeRefusal srv caller call revision (⟨[], by decide⟩ : Slice alias.Alias)
            (ServerFlow.domainOf srv) st
      | .Ok p =>
          AuthorizeSuccess srv caller call revision (⟨[], by decide⟩ : Slice alias.Alias) p := by
  rw [AuthzProof.Server.authorize_uses_empty_aliases]
  exact authorize_with_aliases_exact srv caller call revision
    (⟨[], by decide⟩ : Slice alias.Alias) hKeyCap hFlowCap hGrantsTotal hBindTotal r

end AuthzProof.AuthorizeExact
