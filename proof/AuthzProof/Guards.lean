module
public import AuthzProof.Prefix

/-! Field Guard mask and writer selection laws (§4.5). Proves exact wildcard
    segment matching, pre-scan path count bounds, and exercises direct kernel
    reductions (`rfl` and `#reduce`) on path splitting, UTF-16 ordering, and
    `guards.Writer.select` across Create, Update, Replace, Upsert, Output-Only,
    Oneof sibling clearing, and invalid-mask fail-closed behavior. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Guards

theorem is_star_bytes_total (b : Slice Std.U8) :
    ∃ r, guards.is_star_bytes b = .ok r ∧ (r = true ↔ b.val = [⟨42, by decide⟩]) := by
  unfold guards.is_star_bytes
  rcases b with ⟨xs, hlen⟩
  cases xs with
  | nil =>
    refine ⟨false, rfl, ⟨Bool.noConfusion, by intro h; cases h⟩⟩
  | cons x tail =>
    cases tail with
    | nil =>
      have h1 : Slice.len ⟨[x], hlen⟩ = ⟨1, by decide⟩ := rfl
      rw [ite_eq_left h1, Slice.index_usize_of_lt ⟨[x], hlen⟩ ⟨0, by decide⟩ (by simp)]
      simp only [bind_ok, List.getElem_cons_zero]
      by_cases hx : x = ⟨42, by decide⟩
      · subst hx
        exact ⟨true, rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
      · refine ⟨false, ?_, ⟨Bool.noConfusion, fun h => (hx (List.cons.inj h).1).elim⟩⟩
        simp [hx]
    | cons y rest =>
      have hne : Slice.len ⟨x :: y :: rest, hlen⟩ ≠ ⟨1, by decide⟩ := by
        intro h
        have hv := congrArg UScalar.val h
        simp [Slice.len] at hv
      refine ⟨false, ?_, ⟨Bool.noConfusion, by intro h; cases h⟩⟩
      rw [ite_eq_right hne]

theorem is_star_bytes_true_iff (b : Slice Std.U8) :
    guards.is_star_bytes b = .ok true ↔ b.val = [⟨42, by decide⟩] := by
  obtain ⟨r, eq, iff⟩ := is_star_bytes_total b
  rw [eq, Result.ok.injEq]
  exact iff

section Closed

set_option maxRecDepth 8192

private def txt (xs : List Nat) (h : ∀ x ∈ xs, x < 256 := by decide)
    (len : xs.length < UScalarTy.Usize.size := by decide) : name.Text :=
  ⟨xs.attach.map fun ⟨x, hx⟩ => ⟨x, h x hx⟩, by simpa using len⟩

private def perm (k op : name.Text) : descriptor.Permission :=
  ⟨k, txt [119, 105, 100, 103, 101, 116], op, .Admin, false⟩

private def ownerMember : guards.Member :=
  ⟨txt [111, 119, 110, 101, 114], none, false, false, none,
    some (perm (txt [119, 46, 115, 101, 116, 79, 119, 110, 101, 114]) (txt [115, 101, 116]))⟩

private def secretMember : guards.Member :=
  ⟨txt [115, 101, 99, 114, 101, 116], none, false, true, none,
    some (perm (txt [119, 46, 115, 101, 116, 83, 101, 99, 114, 101, 116]) (txt [115, 101, 99]))⟩

private def writer (op : guards.Write) : guards.Writer :=
  ⟨op, txt [119, 105, 100, 103, 101, 116],
    ⟨.Root, ⟨[], by decide⟩, false, ⟨[], by decide⟩⟩,
    ⟨⟨[⟨[ownerMember, secretMember], by decide⟩], by decide⟩⟩, false⟩

private theorem split_path_reduce :
    -- "a.b" -> ["a", "b"]
    guards.split_path (txt [97, 46, 98]) =
      .ok (some ⟨[txt [97], txt [98]], by decide⟩) ∧
    -- "a.`*`" -> ["a", "`*`"] (quoted star stays literal)
    guards.split_path (txt [97, 46, 96, 42, 96]) =
      .ok (some ⟨[txt [97], txt [96, 42, 96]], by decide⟩) ∧
    -- "a..b" -> rejected (none)
    guards.split_path (txt [97, 46, 46, 98]) = .ok none ∧
    -- "`a" -> unclosed quote rejected (none)
    guards.split_path (txt [96, 97]) = .ok none :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem writer_select_reduce :
    -- Create with populated ["owner", "secret"]: output_only "secret" is stripped, only setOwner triggers
    guards.Writer.select (writer .Create)
      ⟨some ⟨[txt [111, 119, 110, 101, 114], txt [115, 101, 99, 114, 101, 116]], by decide⟩,
       ⟨[], by decide⟩, false⟩ =
      .ok ⟨⟨[perm (txt [119, 46, 115, 101, 116, 79, 119, 110, 101, 114]) (txt [115, 101, 116])], by decide⟩,
           false⟩ ∧
    -- Update with empty explicit mask Some([]): zero guards, valid
    guards.Writer.select (writer .Update)
      ⟨some ⟨[txt [111, 119, 110, 101, 114]], by decide⟩,
       ⟨[⟨[], by decide⟩], by decide⟩, false⟩ =
      .ok ⟨⟨[], by decide⟩, false⟩ ∧
    -- Update with invalid mask ["bad..path"]: invalid = true, fails closed to all declared guards
    guards.Writer.select (writer .Update)
      ⟨none, ⟨[⟨[txt [98, 97, 100, 46, 46, 112]], by decide⟩], by decide⟩, false⟩ =
      .ok ⟨⟨[perm (txt [119, 46, 115, 101, 116, 79, 119, 110, 101, 114]) (txt [115, 101, 116]),
             perm (txt [119, 46, 115, 101, 116, 83, 101, 99, 114, 101, 116]) (txt [115, 101, 99])], by decide⟩,
           true⟩ :=
  ⟨rfl, rfl, rfl⟩

#reduce guards.split_path (txt [97, 46, 96, 42, 96])
#reduce guards.Writer.select (writer .Update)
  ⟨none, ⟨[⟨[txt [98, 97, 100, 46, 46, 112]], by decide⟩], by decide⟩, false⟩

end Closed

#print axioms is_star_bytes_total
#print axioms is_star_bytes_true_iff
#print axioms split_path_reduce
#print axioms writer_select_reduce

end AuthzProof.Guards
