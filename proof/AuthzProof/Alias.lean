module
public import AuthzProof.Pattern

/-! Shared symbolic-alias resolution (§3.4). `valid_canonical` accepts
    exactly the service root or an interpreted local resource; malformed
    resolved names fail closed in projection, server enforcement and client
    advice. Concrete reductions exercise find, find_text and the validator. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Alias
open AuthzProof.Hierarchy

theorem valid_canonical_iff (catalog : descriptor.Catalog) (name1 : name.Name) :
    ∃ b, alias.valid_canonical catalog name1 = .ok b ∧
      (b = true ↔ name1.segments.val = [] ∨ IsResource catalog name1) := by
  by_cases root : name1.segments.val = []
  · refine ⟨true, ?_, by simp [root]⟩
    simp [alias.valid_canonical, nameIsRoot, root]
  · obtain ⟨b, exec, meaning⟩ := catalog_is_resource catalog name1
    refine ⟨b, ?_, by simp [root, meaning]⟩
    simp [alias.valid_canonical, nameIsRoot, root, exec]

def ValidAlias (catalog : descriptor.Catalog) (a : alias.Alias) : Prop :=
  match a.resolved with
  | none => True
  | some resolved => resolved.segments.val = [] ∨ IsResource catalog resolved

private theorem index_of_drop_cons {α : Type} (seen : Slice α) (i : Std.Usize)
    (x : α) (rest : List α) (hdrop : seen.val.drop i.val = x :: rest) :
    Slice.index_usize seen i = .ok x := by
  have hhead : seen.val[i.val]? = some x := by
    rw [← List.head?_drop, hdrop]
    rfl
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hhead
  unfold Slice.index_usize
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  exact congrArg (fun y => Result.ok y) heq

private theorem step_cont_of_valid (catalog : descriptor.Catalog)
    (aliases : Slice alias.Alias) (i : Std.Usize) (a : alias.Alias)
    (rest : List alias.Alias) (hdrop : aliases.val.drop i.val = a :: rest)
    (hvalid : ValidAlias catalog a) :
    ∃ j : Std.Usize, j.val = i.val + 1 ∧
      alias.valid_for_catalog_loop.body catalog aliases i = .ok (.cont j) := by
  have hlt : i.val < aliases.val.length := by
    have hl := congrArg List.length hdrop
    simp at hl
    omega
  have hcond : i < Slice.len aliases := hlt
  have hidx : Slice.index_usize aliases i = .ok a :=
    index_of_drop_cons aliases i a rest hdrop
  have hbound : i.val + 1 < UScalarTy.Usize.size := by
    have := aliases.bound; omega
  let j : Std.Usize := ⟨i.val + 1, hbound⟩
  have hsum : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
    UScalar.add_of_lt i _ hbound
  rcases a with ⟨supplied, resolved, own, readable⟩
  cases resolved with
  | none =>
    refine ⟨j, rfl, ?_⟩
    simp only [alias.valid_for_catalog_loop.body, hcond, ite_true, bind_ok, hidx, hsum]
  | some r =>
    obtain ⟨b, hb, hiff⟩ := valid_canonical_iff catalog r
    have hval : r.segments.val = [] ∨ IsResource catalog r := by
      simpa [ValidAlias] using hvalid
    have ht : b = true := hiff.mpr hval
    refine ⟨j, rfl, ?_⟩
    simp only [alias.valid_for_catalog_loop.body, hcond, ite_true, bind_ok, hidx, hb,
      ht, ite_true, hsum]

private theorem step_done_false_of_invalid (catalog : descriptor.Catalog)
    (aliases : Slice alias.Alias) (i : Std.Usize) (a : alias.Alias)
    (rest : List alias.Alias) (hdrop : aliases.val.drop i.val = a :: rest)
    (hinvalid : ¬ ValidAlias catalog a) :
    alias.valid_for_catalog_loop.body catalog aliases i = .ok (.done false) := by
  have hlt : i.val < aliases.val.length := by
    have hl := congrArg List.length hdrop
    simp at hl
    omega
  have hcond : i < Slice.len aliases := hlt
  have hidx : Slice.index_usize aliases i = .ok a :=
    index_of_drop_cons aliases i a rest hdrop
  rcases a with ⟨supplied, resolved, own, readable⟩
  cases resolved with
  | none =>
    exact (hinvalid (by simp [ValidAlias])).elim
  | some r =>
    obtain ⟨b, hb, hiff⟩ := valid_canonical_iff catalog r
    have hb0 : b = false := by
      cases b with
      | false => rfl
      | true =>
        exact absurd (hiff.mp rfl) (by
          intro hval; exact hinvalid (by simpa [ValidAlias] using hval))
    simp only [alias.valid_for_catalog_loop.body, hcond, ite_true, bind_ok, hidx, hb,
      hb0, Bool.false_eq_true, ite_false]

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem loop_aux (catalog : descriptor.Catalog)
    (aliases : Slice alias.Alias) :
    ∀ (rest : List alias.Alias) (i : Std.Usize),
      i.val ≤ aliases.val.length →
      aliases.val.drop i.val = rest →
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (fun j => alias.valid_for_catalog_loop.body catalog aliases j)
          i n (.ok b) ∧
        (b = true ↔ ∀ a ∈ rest, ValidAlias catalog a) := by
  intro rest
  induction rest with
  | nil =>
    intro i hi hdrop
    have hlen : i.val = aliases.val.length := by
      have h := List.drop_eq_nil_iff.mp hdrop
      omega
    have hnot : ¬ i < Slice.len aliases := by
      show ¬ i.val < aliases.val.length
      omega
    refine ⟨1, true, Nat.le_refl _, .done ?_, by simp⟩
    simp [alias.valid_for_catalog_loop.body, hnot]
  | cons a rest ih =>
    intro i hi hdrop
    have hlt : i.val < aliases.val.length := by
      have hl := congrArg List.length hdrop
      simp at hl
      omega
    have htail : aliases.val.drop (i.val + 1) = rest :=
      (drop_head_eq hlt hdrop).2
    by_cases hv : ValidAlias catalog a
    · obtain ⟨j, hj, step⟩ := step_cont_of_valid catalog aliases i a rest hdrop hv
      have htail' : aliases.val.drop j.val = rest := by rw [hj]; exact htail
      obtain ⟨n, b, bound, run, meaning⟩ := ih j (by
        rw [hj]; exact Nat.succ_le_of_lt hlt) htail'
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont step run, ?_⟩
      constructor
      · intro hb x hx
        cases List.mem_cons.mp hx with
        | inl hx => subst hx; exact hv
        | inr hx => exact (meaning.mp hb) x hx
      · intro all
        exact meaning.mpr (fun x hx => all x (List.mem_cons_of_mem _ hx))
    · have step := step_done_false_of_invalid catalog aliases i a rest hdrop hv
      refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done step, ?_⟩
      constructor
      · intro h; cases h
      · intro all; exact (hv (all a List.mem_cons_self)).elim

theorem valid_for_catalog_iff (catalog : descriptor.Catalog)
    (aliases : Slice alias.Alias) :
    ∃ b, alias.valid_for_catalog catalog aliases = .ok b ∧
      (b = true ↔ ∀ a ∈ aliases.val, ValidAlias catalog a) := by
  have hstart : aliases.val.drop (⟨0, by decide⟩ : Std.Usize).val = aliases.val := by
    simp
  obtain ⟨n, b, bound, run, meaning⟩ :=
    loop_aux catalog aliases aliases.val (⟨0, by decide⟩ : Std.Usize)
      (by simp) hstart
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := aliases.bound
    have hbound : n ≤ aliases.val.length + 1 := bound
    omega
  have exec : alias.valid_for_catalog_loop catalog aliases
      (⟨0, by decide⟩ : Std.Usize) = .ok b := by
    unfold alias.valid_for_catalog_loop loop
    exact run.iterate_eq steps
  refine ⟨b, ?_, meaning⟩
  simpa [alias.valid_for_catalog] using exec

section Closed

private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def rootName : name.Name :=
  ⟨⟨[], by decide⟩⟩

private def rawName : name.Name :=
  ⟨⟨[txt [97]], by decide⟩⟩

private def emptyCatalog : descriptor.Catalog :=
  ⟨none, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def firstAlias : alias.Alias :=
  ⟨rootName, none, false, false⟩

private def malformedAlias : alias.Alias :=
  ⟨rawName, some rawName, true, true⟩

private theorem valid_canonical_root_reduce :
    alias.valid_canonical emptyCatalog rootName = .ok true := rfl

private theorem valid_canonical_nonresource_reduce :
    alias.valid_canonical emptyCatalog rawName = .ok false := rfl

private theorem find_reduce :
    alias.find ⟨[firstAlias, malformedAlias], by decide⟩ rootName =
      .ok (some firstAlias) := rfl

private theorem find_text_malformed_reduce :
    alias.find_text ⟨[firstAlias], by decide⟩ ⟨[⟨128, by decide⟩], by decide⟩ = .ok none := rfl

private theorem valid_for_catalog_malformed_reduce :
    alias.valid_for_catalog emptyCatalog ⟨[malformedAlias], by decide⟩ = .ok false := rfl

private theorem valid_for_catalog_unresolved_reduce :
    alias.valid_for_catalog emptyCatalog ⟨[firstAlias], by decide⟩ = .ok true := rfl

#reduce alias.find ⟨[firstAlias, malformedAlias], by decide⟩ rootName
#reduce alias.valid_for_catalog emptyCatalog ⟨[malformedAlias], by decide⟩

#print axioms valid_canonical_iff
#print axioms valid_canonical_root_reduce
#print axioms valid_canonical_nonresource_reduce
#print axioms find_reduce
#print axioms find_text_malformed_reduce
#print axioms valid_for_catalog_malformed_reduce
#print axioms valid_for_catalog_unresolved_reduce
end Closed

end AuthzProof.Alias
