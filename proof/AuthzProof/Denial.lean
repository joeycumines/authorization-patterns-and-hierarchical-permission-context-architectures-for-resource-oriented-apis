module
public import AuthzProof.Diagnostic
public import AuthzProof.NameBytes
public import AuthzProof.NameParse
public import AuthzProof.Utf8

/-! Total denial-status construction for `Status.denied`, `batch_denial`,
    and `check_denial` on the fresh translation (`Generated.lean`), under
    explicit word-capacity room. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.Denial
open AuthzProof
open AuthzProof.ServerHelpers

theorem denied_diagnostic_total_fields (domain key resource : name.Text)
    (hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + resource.val.length +
      resourceTail.val.length < UScalarTy.Usize.size) :
    ∃ st, server.Status.denied_diagnostic domain key resource = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = key ∧ st.resource = resource := by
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
    exact ⟨st, hden, rfl, rfl, rfl, rfl, rfl⟩
  · have hden := denied_diagnostic_nonempty domain key resource hemp hroom
    let msg : name.Text :=
      ⟨permPrefix.val ++ key.val ++ resourceSep.bytes.val ++ resource.val ++
          resourceTail.val, by
        simp only [List.length_append] at hroom ⊢; omega⟩
    let st : server.Status := ⟨.PermissionDenied, msg, reasonText, domain, key, resource⟩
    exact ⟨st, hden, rfl, rfl, rfl, rfl, rfl⟩

theorem denied_bounded (domain key parent : name.Text) (bound : Nat)
    (hlen : parent.val.length ≤ bound)
    (hdiag : bound * 2 + 2 < UScalarTy.Usize.size)
    (hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + bound * 2 +
      resourceTail.val.length < UScalarTy.Usize.size) :
    ∃ st resource, server.Status.denied domain key parent = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = key ∧ st.resource = resource ∧
      name.Text.diagnostic parent = .ok resource ∧
      resource.val.length ≤ bound * 2 := by
  have diagRoom : parent.val.length * 2 + 2 < UScalarTy.Usize.size := by omega
  obtain ⟨resource, hdiagEq, hresLen⟩ := Diagnostic.diagnostic_total parent diagRoom
  have roomD : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + resource.val.length +
      resourceTail.val.length < UScalarTy.Usize.size := by omega
  obtain ⟨st, hden, hcode, hreason, hdomain, hperm, hres⟩ :=
    denied_diagnostic_total_fields domain key resource roomD
  refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres, hdiagEq, ?_⟩
  · simp only [server.Status.denied, hdiagEq, bind_ok]
    exact hden
  · omega

theorem denied_total (domain key supplied : name.Text)
    (hdiag : supplied.val.length * 2 + 2 < UScalarTy.Usize.size)
    (hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + supplied.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size) :
    ∃ st resource, server.Status.denied domain key supplied = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = key ∧ st.resource = resource ∧
      name.Text.diagnostic supplied = .ok resource ∧
      resource.val.length ≤ supplied.val.length * 2 :=
  denied_bounded domain key supplied supplied.val.length (Nat.le_refl _) hdiag hroom

theorem batch_denial_total (domain : name.Text) (plan : request.Plan) (key : name.Text)
    (hroomBase : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + resourceTail.val.length <
      UScalarTy.Usize.size)
    (hcheckRoom : ∀ (check : request.Check), plan.parent = some check →
      check.supplied.val.length * 2 + 2 < UScalarTy.Usize.size ∧
      permPrefix.val.length + key.val.length +
        resourceSep.bytes.val.length + check.supplied.val.length * 2 +
        resourceTail.val.length < UScalarTy.Usize.size) :
    ∃ st resource, server.batch_denial domain plan key = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = key ∧ st.resource = resource ∧
      resource.val.length < UScalarTy.Usize.size := by
  cases hp : plan.parent with
  | none =>
    let empty : name.Text := (Str.ofBytes []).bytes
    have hemptyLen : empty.val.length = 0 := rfl
    have hroom0 : permPrefix.val.length + key.val.length +
        resourceSep.bytes.val.length + 0 * 2 + resourceTail.val.length <
        UScalarTy.Usize.size := by simpa using hroomBase
    obtain ⟨st, resource, hden, hcode, hreason, hdomain, hperm, hres, _, hlen⟩ :=
      denied_bounded domain key empty 0 (by simp [hemptyLen]) (by decide) hroom0
    refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres, by omega⟩
    simp only [server.batch_denial, hp, bind_ok, textFrom]
    simpa [empty] using hden
  | some check =>
    obtain ⟨hdiag, hroom⟩ := hcheckRoom check hp
    obtain ⟨st, resource, hden, hcode, hreason, hdomain, hperm, hres, _, hlen⟩ :=
      denied_total domain key check.supplied hdiag hroom
    refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres, by omega⟩
    simp only [server.batch_denial, hp]
    exact hden

theorem canonicalParent (path : name.Name) (h : Canonical path) :
    ∃ parent : name.Name, name.Name.parent path = .ok parent ∧ Canonical parent := by
  let n := path.segments.val.length
  let keep := n - (if n % 2 = 0 then 2 else 1)
  let parent : name.Name :=
    ⟨⟨path.segments.val.take keep,
      Nat.lt_of_le_of_lt (by rw [List.length_take]; exact Nat.min_le_right ..)
        path.segments.bound⟩⟩
  refine ⟨parent, ?_, ?_⟩
  · exact nameParent path
  · apply NameBytes.canonicalPrefix h
    show path.segments.val.take keep <+: path.segments.val
    exact List.take_prefix keep path.segments.val

def CheckDenialResourceSpec (check : request.Check) (resource : name.Text) : Prop :=
  (name.Text.diagnostic check.supplied = .ok resource ∧
    resource.val.length ≤ check.supplied.val.length * 2) ∨
  ∃ value : name.Text, ∃ path parent : name.Name, ∃ bytes : name.Text,
    check.indirect = false ∧
    check.target = .ParentOf value ∧
    name.Name.parse check.supplied = .ok (.Ok path) ∧
    name.Name.parent path = .ok parent ∧
    name.Name.to_bytes parent = .ok bytes ∧
    resource = bytes

private theorem check_denial_fallback (domain : name.Text) (check : request.Check)
    (hdiag : check.supplied.val.length * 2 + 2 < UScalarTy.Usize.size)
    (hroom : permPrefix.val.length + check.reported.val.length +
      resourceSep.bytes.val.length + check.supplied.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size)
    (hnot : check.indirect = true ∨ ∀ value : name.Text, check.target ≠ .ParentOf value) :
    ∃ st resource, server.check_denial domain check = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = check.reported ∧
      st.resource = resource ∧ CheckDenialResourceSpec check resource := by
  obtain ⟨st, resource, hden, hcode, hreason, hdomain, hperm, hres, hdiagEq, hresLen⟩ :=
    denied_total domain check.reported check.supplied hdiag hroom
  refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres, Or.inl ⟨hdiagEq, hresLen⟩⟩
  unfold server.check_denial
  rcases hnot with hind | hnt
  · simp [hind, hden]
  · cases hind : check.indirect
    · cases ht : check.target with
      | ParentOf value => exact False.elim (hnt value ht)
      | Root | Resource _ | Parent _ =>
        simp [ht, hden]
    · simp [hden]

theorem check_denial_total (domain : name.Text) (check : request.Check)
    (hdiag : check.supplied.val.length * 2 + 2 < UScalarTy.Usize.size)
    (hroomSupplied : permPrefix.val.length + check.reported.val.length +
      resourceSep.bytes.val.length + check.supplied.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size)
    (hroomParent : permPrefix.val.length + check.reported.val.length +
      resourceSep.bytes.val.length + 65536 +
      resourceTail.val.length < UScalarTy.Usize.size) :
    ∃ st resource, server.check_denial domain check = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = check.reported ∧
      st.resource = resource ∧ CheckDenialResourceSpec check resource := by
  cases hind : check.indirect
  · cases ht : check.target with
    | Root =>
      exact check_denial_fallback domain check hdiag hroomSupplied
        (.inr fun value h => by rw [ht] at h; cases h)
    | Resource value =>
      exact check_denial_fallback domain check hdiag hroomSupplied
        (.inr fun value h => by rw [ht] at h; cases h)
    | Parent value =>
      exact check_denial_fallback domain check hdiag hroomSupplied
        (.inr fun value h => by rw [ht] at h; cases h)
    | ParentOf value =>
      obtain ⟨ans, hparseTotal, _⟩ := NameParse.total utf8Test check.supplied
      cases ans with
      | Err err =>
        obtain ⟨st, resource, hden, hcode, hreason, hdomain, hperm, hres, hdiagEq, hresLen⟩ :=
          denied_total domain check.reported check.supplied hdiag hroomSupplied
        refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres,
          Or.inl ⟨hdiagEq, hresLen⟩⟩
        simp only [server.check_denial, hind, Bool.false_eq_true, ite_false, ht,
          textAsBytes, bind_ok, hparseTotal]
        exact hden
      | Ok path =>
        have hspells : Spells check.supplied.val path :=
          (NameParse.success utf8Test check.supplied path).mp hparseTotal
        have hcanon : Canonical path := Or.inr ⟨check.supplied.val, hspells⟩
        obtain ⟨parent, hparent, hcanonP⟩ := canonicalParent path hcanon
        obtain ⟨bytes, hbytes, _⟩ := NameBytes.bytes parent hcanonP
        have hvalidBytes := NameBytes.validBytes parent hcanonP hbytes
        have hlenBytes := (NameBytes.length hcanonP hbytes).2.1
        have hparseBytes : name.Text.parse bytes = .ok (.Ok bytes) :=
          (Utf8.parse_ok_iff bytes bytes).mpr ⟨hvalidBytes, rfl⟩
        have roomBytes : permPrefix.val.length + check.reported.val.length +
            resourceSep.bytes.val.length + bytes.val.length +
            resourceTail.val.length < UScalarTy.Usize.size := by omega
        obtain ⟨st, hden, hcode, hreason, hdomain, hperm, hres⟩ :=
          denied_diagnostic_total_fields domain check.reported bytes roomBytes
        refine ⟨st, bytes, ?_, hcode, hreason, hdomain, hperm, hres, ?_⟩
        · simp only [server.check_denial, hind, Bool.false_eq_true, ite_false, ht,
            textAsBytes, bind_ok, hparseTotal, hparent, hbytes,
            alloc.vec.Vec.deref_eq, hparseBytes]
          exact hden
        · exact Or.inr ⟨value, path, parent, bytes, hind, ht, hparseTotal, hparent, hbytes, rfl⟩
  · exact check_denial_fallback domain check hdiag hroomSupplied (.inl hind)

end AuthzProof.Denial
