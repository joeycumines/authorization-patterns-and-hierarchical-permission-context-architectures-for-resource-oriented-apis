module
public import AuthzProof.GuardsSplit

/-! Field Guard mask and writer selection checks (§4.5), including direct kernel
    reduction of path splitting and of the complete selection result. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Guards

theorem is_star_bytes_total (b : Slice Std.U8) :
    ∃ r, guards.is_star_bytes b = .ok r ∧ (r = true ↔ b.val = [⟨42, by decide⟩]) := by
  obtain ⟨r, e, _⟩ := Triple.total (GuardsTotal.is_star_spec b) trivial
  have exact_star := Triple.partial_iff.mp (GuardsSplit.star_bytes_any b) trivial r e
  exact ⟨r, e, by rw [exact_star, decide_eq_true_eq]; rfl⟩

theorem is_star_bytes_true_iff (b : Slice Std.U8) :
    guards.is_star_bytes b = .ok true ↔ b.val = [⟨42, by decide⟩] := by
  obtain ⟨r, eq, iff⟩ := is_star_bytes_total b
  rw [eq, Result.ok.injEq]
  exact iff

section Closed

set_option maxRecDepth 8192

private def txt (xs : List Nat) (h : ∀ x ∈ xs, x < 256 := by decide)
    (len : xs.length < UScalarTy.Usize.size := by decide) : Str :=
  Str.ofBytes xs len h

private def perm (k op : Str) : descriptor.Permission :=
  ⟨k, txt [119, 105, 100, 103, 101, 116], op, .Admin, false⟩

private def ownerGuard : descriptor.Permission :=
  perm (txt [119, 46, 115, 101, 116, 79, 119, 110, 101, 114]) (txt [115, 101, 116])

private def ownerMember : descriptor.WriteField :=
  ⟨txt [111, 119, 110, 101, 114], none, false, false, none, some ownerGuard⟩

private def secretMember : descriptor.WriteField :=
  ⟨txt [115, 101, 99, 114, 101, 116], none, false, true, none, none⟩

private def writer (op : descriptor.Write) : descriptor.Writer :=
  ⟨op, txt [119, 105, 100, 103, 101, 116],
    ⟨.Root, ⟨[], by decide⟩, false, ⟨[], by decide⟩⟩,
    ⟨⟨[⟨[ownerMember, secretMember], by decide⟩], by decide⟩⟩, false⟩

private def allWritable (invalid : Bool) : guards.Writes :=
  ⟨⟨[ownerGuard], by decide⟩, ⟨[(⟨0, by decide⟩, ⟨0, by decide⟩)], by decide⟩, invalid⟩

private def masked (path : Str) : guards.Selection :=
  ⟨none, ⟨[⟨[path], by change 1 < UScalarTy.Usize.size; decide⟩],
    by change 1 < UScalarTy.Usize.size; decide⟩, false⟩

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
    guards.split_path (txt [96, 97]) = .ok none ∧
    -- A malformed UTF-8 component does not produce a path.
    guards.split_path (txt [128]) = .ok none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- No mask covers the whole batch. -/
private def alone : guards.BatchMask := ⟨false, true, ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private theorem writer_select_reduce :
    -- Create with populated ["owner", "secret"]: output_only "secret" is stripped, only setOwner triggers
    guards.Writer.select (writer .Create)
      ⟨some ⟨[txt [111, 119, 110, 101, 114], txt [115, 101, 99, 114, 101, 116]], by decide⟩,
       ⟨[], by decide⟩, false⟩ alone = .ok (allWritable false) ∧
    -- Update with empty explicit mask Some([]): zero guards, valid
    guards.Writer.select (writer .Update)
      ⟨some ⟨[txt [111, 119, 110, 101, 114]], by decide⟩,
       ⟨[⟨[], by decide⟩], by decide⟩, false⟩ alone =
      .ok ⟨⟨[], by decide⟩, ⟨[], by decide⟩, false⟩ ∧
    -- An invalid path escalates to all writable fields and reports the error.
    guards.Writer.select (writer .Update) (masked (txt [98, 97, 100, 46, 46, 112])) alone = .ok (allWritable true) ∧
    guards.Writer.select (writer .Update) (masked (txt [42])) alone = .ok (allWritable false) ∧
    guards.Writer.select (writer .Update) (masked (txt [96, 42, 96])) alone = .ok ⟨⟨[], by decide⟩, ⟨[], by decide⟩, false⟩ ∧
    guards.Writer.select (writer .Replace) ⟨some ⟨[], by decide⟩, ⟨[], by decide⟩, false⟩ alone =
      .ok (allWritable false) ∧
    guards.Writer.select (writer .Update) { masked (txt [115, 101, 99, 114, 101, 116]) with upsert := true } alone =
      .ok (allWritable false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def emptyWriter : descriptor.Writer :=
  { writer .Update with shape := ⟨⟨[], by decide⟩⟩ }

private theorem wildcard_depth_reduce :
    guards.Writer.select emptyWriter (masked (txt [42,46,42,46,42,46,42,46,42,46,42,46,42,46,42])) alone =
      .ok ⟨⟨[], by decide⟩, ⟨[], by decide⟩, false⟩ ∧
    guards.Writer.select emptyWriter (masked (txt [42,46,42,46,42,46,42,46,42,46,42,46,42,46,42,46,42])) alone =
      .ok ⟨⟨[], by decide⟩, ⟨[], by decide⟩, true⟩ :=
  ⟨rfl, rfl⟩

#reduce guards.split_path (txt [97, 46, 96, 42, 96])
#reduce guards.Writer.select (writer .Update)
  ⟨none, ⟨[⟨[txt [98, 97, 100, 46, 46, 112]], by decide⟩], by decide⟩, false⟩ alone

end Closed

#print axioms is_star_bytes_total
#print axioms is_star_bytes_true_iff
#print axioms split_path_reduce
#print axioms writer_select_reduce
#print axioms wildcard_depth_reduce

end AuthzProof.Guards
