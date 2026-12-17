module
public import AuthzProof.Diagnostic
public import AuthzProof.NameBytes
public import AuthzProof.NameParse
public import AuthzProof.Utf8

/-! Total denial-status construction and batch denial for canonical parents
    and wildcard pattern diagnostics, under explicit word-capacity room. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.Denial
open AuthzProof
open AuthzProof.ServerHelpers

private theorem str_empty_bytes {len : [].length < UScalarTy.Usize.size}
    {valid : ∀ x ∈ ([] : List Nat), x < 256} :
    (Str.ofBytes [] len valid).bytes.val = [] := rfl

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
  have diagRoom : parent.val.length * 2 + 2 < UScalarTy.Usize.size := by
    omega
  obtain ⟨resource, hdiagEq, hresLen⟩ := Diagnostic.diagnostic_total parent diagRoom
  have roomD : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + resource.val.length +
      resourceTail.val.length < UScalarTy.Usize.size := by
    omega
  obtain ⟨st, hden, hcode, hreason, hdomain, hperm, hres⟩ :=
    denied_diagnostic_total_fields domain key resource roomD
  refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres, hdiagEq, ?_⟩
  · simp only [server.Status.denied, hdiagEq, bind_ok]
    exact hden
  · omega

private theorem batch_denial_empty_parent (domain : name.Text) (plan : request.Plan) (key : name.Text)
    (hparent : plan.parent = none ∨ plan.parent = some .Unbound)
    (hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + resourceTail.val.length <
      UScalarTy.Usize.size) :
    ∃ st resource, server.batch_denial domain plan key = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = key ∧ st.resource = resource ∧
      resource.val.length = 0 := by
  let empty : name.Text := (Str.ofBytes []).bytes
  have hemptyLen : empty.val.length = 0 := rfl
  have hroom0 : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + 0 * 2 + resourceTail.val.length <
      UScalarTy.Usize.size := by simpa using hroom
  obtain ⟨st, resource, hden, hcode, hreason, hdomain, hperm, hres, _, hlen⟩ :=
    denied_bounded domain key empty 0 (by simp [hemptyLen]) (by decide) hroom0
  refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres, ?_⟩
  · rcases hparent with hn | hu
    · simp only [server.batch_denial, hn, bind_ok, textFrom]
      simpa [empty] using hden
    · simp only [server.batch_denial, hu, bind_ok, textFrom]
      simpa [empty] using hden
  · omega

private theorem batch_denial_concrete_parent (domain : name.Text)
    (plan : request.Plan) (key : name.Text) (name1 : name.Name)
    (hparent : plan.parent = some (.Concrete name1))
    (hcanon : Canonical name1)
    (hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + 131072 + resourceTail.val.length <
      UScalarTy.Usize.size) :
    ∃ st resource, server.batch_denial domain plan key = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = key ∧ st.resource = resource ∧
      resource.val.length ≤ 131072 := by
  obtain ⟨out, hbytes, _⟩ := NameBytes.bytes name1 hcanon
  have hvalid := NameBytes.validBytes name1 hcanon hbytes
  have hlen := (NameBytes.length hcanon hbytes).2.1
  have hparse : name.Text.parse out = .ok (.Ok out) := by
    exact (Utf8.parse_ok_iff out out).mpr ⟨hvalid, rfl⟩
  have hdiag : 65536 * 2 + 2 < UScalarTy.Usize.size := by decide
  have hroom' : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + 65536 * 2 + resourceTail.val.length <
      UScalarTy.Usize.size := by
    have : 65536 * 2 = 131072 := by decide
    omega
  obtain ⟨st, resource, hden, hcode, hreason, hdomain, hperm, hres, hdiagEq, hresLen⟩ :=
    denied_bounded domain key out 65536 hlen hdiag hroom'
  refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres, ?_⟩
  · simp [server.batch_denial, hparent, hbytes, hparse, hden]
  · omega

private theorem batch_denial_wildcard_parent (domain : name.Text)
    (plan : request.Plan) (key : name.Text) (pattern : authz.domain.Pattern)
    (hparent : plan.parent = some (.Wildcard pattern))
    (hpatRoom : (pattern.atoms.val.map Diagnostic.atomTextLen).sum +
      pattern.atoms.val.length < UScalarTy.Usize.size)
    (hdiagRoom : ((pattern.atoms.val.map Diagnostic.atomTextLen).sum +
      pattern.atoms.val.length) * 2 + 2 < UScalarTy.Usize.size)
    (hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length +
      ((pattern.atoms.val.map Diagnostic.atomTextLen).sum +
        pattern.atoms.val.length) * 2 +
      resourceTail.val.length < UScalarTy.Usize.size) :
    ∃ st resource, server.batch_denial domain plan key = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = key ∧ st.resource = resource ∧
      resource.val.length ≤
        ((pattern.atoms.val.map Diagnostic.atomTextLen).sum +
          pattern.atoms.val.length) * 2 := by
  let bound := (pattern.atoms.val.map Diagnostic.atomTextLen).sum +
    pattern.atoms.val.length
  obtain ⟨parent, hpat, hlen⟩ := Diagnostic.pattern_diagnostic_total pattern hpatRoom
  obtain ⟨st, resource, hden, hcode, hreason, hdomain, hperm, hres, _, hresLen⟩ :=
    denied_bounded domain key parent bound hlen hdiagRoom hroom
  refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres, ?_⟩
  · simp only [server.batch_denial]
    rw [show plan.parent = some (.Wildcard pattern) from hparent]
    change (do
      let parent ← server.pattern_diagnostic pattern
      server.Status.denied domain key parent) = .ok st
    rw [hpat]
    exact hden
  · exact hresLen

theorem denied_total (domain key supplied : name.Text)
    (hdiag : supplied.val.length * 2 + 2 < UScalarTy.Usize.size)
    (hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + supplied.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size) :
    ∃ st resource, server.Status.denied domain key supplied = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = key ∧ st.resource = resource ∧
      name.Text.diagnostic supplied = .ok resource ∧
      resource.val.length ≤ supplied.val.length * 2 := by
  have hroom' : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + supplied.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size := hroom
  exact denied_bounded domain key supplied supplied.val.length (Nat.le_refl _) hdiag hroom'

theorem batch_item_denial_bounded (domain : name.Text) (item : request.Item)
    (key : name.Text)
    (hdiag : (ServerScans.firstSupplied item.checks.val).val.length * 2 + 2 <
      UScalarTy.Usize.size)
    (hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length +
      (ServerScans.firstSupplied item.checks.val).val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size) :
    ∃ st resource, server.batch_item_denial domain item key = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = key ∧ st.resource = resource ∧
      name.Text.diagnostic (ServerScans.firstSupplied item.checks.val) = .ok resource ∧
      resource.val.length ≤
        (ServerScans.firstSupplied item.checks.val).val.length * 2 := by
  obtain ⟨st, resource, hden, hcode, hreason, hdomain, hperm, hres, hdiagEq, hresLen⟩ :=
    denied_bounded domain key (ServerScans.firstSupplied item.checks.val)
      (ServerScans.firstSupplied item.checks.val).val.length
      (Nat.le_refl _) hdiag hroom
  have hsup := ServerScans.item_supplied_exact item
  refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres, hdiagEq, hresLen⟩
  simp only [server.batch_item_denial, hsup, bind_ok]
  exact hden

theorem batch_denial_total (domain : name.Text) (plan : request.Plan) (key : name.Text)
    (hroomBase : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + resourceTail.val.length <
      UScalarTy.Usize.size)
    (hroomConcrete : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + 131072 + resourceTail.val.length <
      UScalarTy.Usize.size)
    (hparentCases : ∀ (pattern : authz.domain.Pattern),
      plan.parent = some (.Wildcard pattern) →
        ((pattern.atoms.val.map Diagnostic.atomTextLen).sum +
            pattern.atoms.val.length < UScalarTy.Usize.size) ∧
        (((pattern.atoms.val.map Diagnostic.atomTextLen).sum +
            pattern.atoms.val.length) * 2 + 2 < UScalarTy.Usize.size) ∧
        (permPrefix.val.length + key.val.length +
            resourceSep.bytes.val.length +
            ((pattern.atoms.val.map Diagnostic.atomTextLen).sum +
              pattern.atoms.val.length) * 2 +
            resourceTail.val.length < UScalarTy.Usize.size))
    (hcanon : ∀ (name1 : name.Name),
      plan.parent = some (.Concrete name1) → Canonical name1) :
    ∃ st resource, server.batch_denial domain plan key = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = key ∧ st.resource = resource ∧
      resource.val.length < UScalarTy.Usize.size := by
  cases hp : plan.parent with
  | none =>
    obtain ⟨st, resource, hb, hc, hr, hd, hpe, hre, hlen⟩ :=
      batch_denial_empty_parent domain plan key (Or.inl hp) hroomBase
    refine ⟨st, resource, hb, hc, hr, hd, hpe, hre, ?_⟩
    omega
  | some address =>
    cases address with
    | Unbound =>
      obtain ⟨st, resource, hb, hc, hr, hd, hpe, hre, hlen⟩ :=
        batch_denial_empty_parent domain plan key (Or.inr hp) hroomBase
      refine ⟨st, resource, hb, hc, hr, hd, hpe, hre, ?_⟩
      omega
    | Concrete name1 =>
      obtain ⟨st, resource, hb, hc, hr, hd, hpe, hre, hlen⟩ :=
        batch_denial_concrete_parent domain plan key name1 hp (hcanon name1 hp)
          hroomConcrete
      refine ⟨st, resource, hb, hc, hr, hd, hpe, hre, ?_⟩
      omega
    | Wildcard pattern =>
      rcases hparentCases pattern hp with ⟨h1, h2, h3⟩
      obtain ⟨st, resource, hb, hc, hr, hd, hpe, hre, hlen⟩ :=
        batch_denial_wildcard_parent domain plan key pattern hp h1 h2 h3
      refine ⟨st, resource, hb, hc, hr, hd, hpe, hre, ?_⟩
      omega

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
    check.target = .ParentOf value ∧
    name.Name.parse check.supplied = .ok (.Ok path) ∧
    name.Name.parent path = .ok parent ∧
    name.Name.to_bytes parent = .ok bytes ∧
    ((bytes.val = [] ∧ resource.val = []) ∨
      (bytes.val ≠ [] ∧ resource = bytes))

private theorem check_denial_fallback (domain : name.Text) (check : request.Check)
    (hdiag : check.supplied.val.length * 2 + 2 < UScalarTy.Usize.size)
    (hroom : permPrefix.val.length + check.permission.key.val.length +
      resourceSep.bytes.val.length + check.supplied.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size)
    (hnot : ∀ value : name.Text, check.target ≠ .ParentOf value) :
    ∃ st resource, server.check_denial domain check = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = check.permission.key ∧
      st.resource = resource ∧ CheckDenialResourceSpec check resource := by
  cases ht : check.target with
  | ParentOf value => exact False.elim (hnot value ht)
  | Root | Resource _ | Parent _ =>
    obtain ⟨st, resource, hden, hcode, hreason, hdomain, hperm, hres, hdiagEq, hresLen⟩ :=
      denied_total domain check.permission.key check.supplied hdiag hroom
    refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres, ?_⟩
    · simp only [server.check_denial, ht, bind_ok]
      exact hden
    · exact Or.inl ⟨hdiagEq, hresLen⟩

theorem check_denial_total (domain : name.Text) (check : request.Check)
    (hdiag : check.supplied.val.length * 2 + 2 < UScalarTy.Usize.size)
    (hroomSupplied : permPrefix.val.length + check.permission.key.val.length +
      resourceSep.bytes.val.length + check.supplied.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size)
    (hroomParent : permPrefix.val.length + check.permission.key.val.length +
      resourceSep.bytes.val.length + 65536 +
      resourceTail.val.length < UScalarTy.Usize.size) :
    ∃ st resource, server.check_denial domain check = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain ∧ st.permission = check.permission.key ∧
      st.resource = resource ∧ CheckDenialResourceSpec check resource := by
  cases ht : check.target with
  | Root =>
    exact check_denial_fallback domain check hdiag hroomSupplied
      (fun value h => by rw [ht] at h; cases h)
  | Resource value =>
    exact check_denial_fallback domain check hdiag hroomSupplied
      (fun value h => by rw [ht] at h; cases h)
  | Parent value =>
    exact check_denial_fallback domain check hdiag hroomSupplied
      (fun value h => by rw [ht] at h; cases h)
  | ParentOf value =>
    obtain ⟨ans, hparseTotal, _⟩ := NameParse.total utf8Test check.supplied
    cases ans with
    | Err err =>
      obtain ⟨st, resource, hden, hcode, hreason, hdomain, hperm, hres, hdiagEq, hresLen⟩ :=
        denied_total domain check.permission.key check.supplied hdiag hroomSupplied
      refine ⟨st, resource, ?_, hcode, hreason, hdomain, hperm, hres, ?_⟩
      · simp only [server.check_denial, ht, textAsBytes, bind_ok]
        simp only [hparseTotal, bind_ok]
        exact hden
      · exact Or.inl ⟨hdiagEq, hresLen⟩
    | Ok path =>
      have hspells : Spells check.supplied.val path :=
        (NameParse.success utf8Test check.supplied path).mp hparseTotal
      have hcanon : Canonical path := Or.inr ⟨check.supplied.val, hspells⟩
      obtain ⟨parent, hparent, hcanonP⟩ := canonicalParent path hcanon
      obtain ⟨bytes, hbytes, _⟩ := NameBytes.bytes parent hcanonP
      have hvalidBytes := NameBytes.validBytes parent hcanonP hbytes
      have hlenBytes := (NameBytes.length hcanonP hbytes).2.1
      by_cases hemp : bytes.val = []
      · have hisEmpty : alloc.vec.Vec.is_empty bytes = .ok true := by
          simp [alloc.vec.Vec.is_empty, hemp]
        let t : name.Text := (Str.ofBytes []).bytes
        have roomT : permPrefix.val.length + check.permission.key.val.length +
            resourceSep.bytes.val.length + t.val.length +
            resourceTail.val.length < UScalarTy.Usize.size := by
          have htlen : t.val.length = 0 := rfl
          omega
        obtain ⟨st, hden, hcode, hreason, hdomain, hperm, hres⟩ :=
          denied_diagnostic_total_fields domain check.permission.key t roomT
        refine ⟨st, t, ?_, hcode, hreason, hdomain, hperm, hres, ?_⟩
        · simp only [server.check_denial, ht, textAsBytes, bind_ok]
          simp only [hparseTotal, hparent, hbytes, bind_ok]
          rw [hisEmpty]
          simp only [bind_ok]
          simpa [t, textFrom] using hden
        · refine Or.inr ⟨value, path, parent, bytes, ht, hparseTotal, hparent, hbytes,
            Or.inl ⟨hemp, ?_⟩⟩
          exact str_empty_bytes
      · have hisFalse : alloc.vec.Vec.is_empty bytes = .ok false :=
          alloc.vec.Vec.is_empty_eq_ok_false_iff.mpr
            (List.length_pos_iff.mpr hemp)
        have hparseBytes : name.Text.parse bytes = .ok (.Ok bytes) :=
          (Utf8.parse_ok_iff bytes bytes).mpr ⟨hvalidBytes, rfl⟩
        have roomBytes : permPrefix.val.length + check.permission.key.val.length +
            resourceSep.bytes.val.length + bytes.val.length +
            resourceTail.val.length < UScalarTy.Usize.size := by
          omega
        obtain ⟨st, hden, hcode, hreason, hdomain, hperm, hres⟩ :=
          denied_diagnostic_total_fields domain check.permission.key bytes roomBytes
        refine ⟨st, bytes, ?_, hcode, hreason, hdomain, hperm, hres, ?_⟩
        · simp only [server.check_denial, ht, textAsBytes, bind_ok]
          simp only [hparseTotal, hparent, hbytes, bind_ok]
          rw [hisFalse]
          simp only [bind_ok]
          simp only [alloc.vec.Vec.deref_eq, hparseBytes, bind_ok]
          exact hden
        · refine Or.inr ⟨value, path, parent, bytes, ht, hparseTotal, hparent, hbytes,
            Or.inr ⟨hemp, rfl⟩⟩

end AuthzProof.Denial
