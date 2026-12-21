module
public import AuthzProof.PathContainer
public import AuthzProof.Policy
public import AuthzProof.StandardOutput

/-! The item container that a binding names (register.rs `binding_container`).

A `Root` target names no container, so the binding names `requests`. A path target (`Resource`,
`Parent` or `ParentOf`) names the container that its path's `[]` expands (index.html line 2560:
"`[]` expands one repeated field"), and `requests` when its path gives none. The default
`requests` is the standard batch's item field (index.html §4.2: "the standard path inside
`requests[]`"). -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.BindingContainer
open AuthzProof.PathContainer

/-- The bytes `requests`, the default item container (as `lit` spells them). -/
abbrev requestsBytes : List Std.U8 := AuthzProof.SchemaRules.lit "requests"

/-- The literal `requests`, as the translation writes it. -/
theorem requests_bytes_val :
    (Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115]).bytes.val = requestsBytes := rfl

/-- Binding `b` names the container with bytes `c`. -/
def Names (b : descriptor.Binding) (c : List Std.U8) : Prop :=
  match b.target with
  | .Root => c = requestsBytes
  | .Resource p | .Parent p | .ParentOf p =>
      Scan p.val 0 (some c) ∨ (Scan p.val 0 none ∧ c = requestsBytes)

/-- The default item container is the text `requests`. -/
theorem requests_text :
    name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115]) =
      .ok (Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115]).bytes :=
  textFrom _

/-- The path target's container, as `binding_container` reads it: the container of the path's
`[]`, or the default `requests` when there is none. Exact over every outcome of the scan. -/
theorem of_path (p c : name.Text) :
    (do
        let o1 ← descriptor.register.repeated_path_container p
        match o1 with
          | none => name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115])
          | some container => Result.ok container) = Result.ok c ↔
      (Scan p.val 0 (some c.val) ∨ (Scan p.val 0 none ∧ c.val = requestsBytes)) := by
  obtain ⟨r, eq, scan⟩ := repeated_path_container_exact p
  rw [eq, bind_ok]
  rcases r with _ | t
  · rw [requests_text]
    dsimp only
    constructor
    · intro h
      exact Or.inr ⟨scan, (congrArg Slice.val (Result.ok.inj h)).symm.trans requests_bytes_val⟩
    · intro h
      rcases h with sc | ⟨_, hc⟩
      · exact absurd (scan_unique scan sc) (by simp)
      · exact congrArg Result.ok (Slice.val_inj (hc.trans requests_bytes_val.symm).symm)
  · simp only [Option.map_some] at scan
    constructor
    · intro h
      have ht : t = c := Result.ok.inj h
      subst ht
      exact Or.inl scan
    · intro h
      rcases h with sc | ⟨sn, _⟩
      · exact congrArg Result.ok (Slice.val_inj (Option.some.inj (scan_unique scan sc)))
      · exact absurd (scan_unique scan sn) (by simp)

/-- The result of `binding_container` is exact: it is the container `Names` gives, and only
that one. -/
theorem binding_container_iff (b : descriptor.Binding) (c : name.Text) :
    descriptor.register.binding_container b = .ok c ↔ Names b c.val := by
  unfold descriptor.register.binding_container
  cases hT : b.target with
  | Root =>
      simp only [Names, hT, descriptor.Target.path, bind_ok, requests_text]
      constructor
      · intro h
        exact (congrArg Slice.val (Result.ok.inj h)).symm.trans requests_bytes_val
      · intro h
        exact congrArg Result.ok (Slice.val_inj (h.trans requests_bytes_val.symm).symm)
  | Resource p =>
      simp only [Names, hT, descriptor.Target.path, bind_ok]
      exact of_path p c
  | Parent p =>
      simp only [Names, hT, descriptor.Target.path, bind_ok]
      exact of_path p c
  | ParentOf p =>
      simp only [Names, hT, descriptor.Target.path, bind_ok]
      exact of_path p c

/-- A path has at most one container: its scan gives one outcome. -/
private theorem names_path {p c c' : List Std.U8}
    (h : Scan p 0 (some c) ∨ (Scan p 0 none ∧ c = requestsBytes))
    (h' : Scan p 0 (some c') ∨ (Scan p 0 none ∧ c' = requestsBytes)) : c = c' := by
  rcases h with h | ⟨hn, rfl⟩ <;> rcases h' with h' | ⟨hn', rfl⟩
  · exact Option.some.inj (scan_unique h h')
  · exact absurd (scan_unique h hn') (by simp)
  · exact absurd (scan_unique hn h') (by simp)
  · rfl

/-- A binding names at most one container. -/
theorem names_unique {b : descriptor.Binding} {c c' : List Std.U8}
    (h : Names b c) (h' : Names b c') : c = c' := by
  cases hT : b.target with
  | Root =>
      simp only [Names, hT] at h h'
      exact h.trans h'.symm
  | Resource p =>
      simp only [Names, hT] at h h'
      exact names_path h h'
  | Parent p =>
      simp only [Names, hT] at h h'
      exact names_path h h'
  | ParentOf p =>
      simp only [Names, hT] at h h'
      exact names_path h h'

/-- A path target always yields a container. -/
theorem of_path_total (p : name.Text) :
    ∃ c : name.Text, (do
        let o1 ← descriptor.register.repeated_path_container p
        match o1 with
          | none => name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115])
          | some container => Result.ok container) = Result.ok c := by
  obtain ⟨r, eq, _⟩ := repeated_path_container_exact p
  rw [eq, bind_ok]
  rcases r with _ | t
  · rw [requests_text]
    dsimp only
    exact ⟨_, rfl⟩
  · exact ⟨t, rfl⟩

/-- Every binding yields a container: the binding names one, so `binding_container` succeeds. -/
theorem binding_container_total (b : descriptor.Binding) :
    ∃ c : name.Text, descriptor.register.binding_container b = Result.ok c := by
  unfold descriptor.register.binding_container
  cases b.target with
  | Root =>
      exact ⟨(Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115]).bytes,
        by simp only [descriptor.Target.path, bind_ok, requests_text]⟩
  | Resource p =>
      simp only [descriptor.Target.path, bind_ok]
      exact of_path_total p
  | Parent p =>
      simp only [descriptor.Target.path, bind_ok]
      exact of_path_total p
  | ParentOf p =>
      simp only [descriptor.Target.path, bind_ok]
      exact of_path_total p


#print axioms binding_container_iff

end AuthzProof.BindingContainer
