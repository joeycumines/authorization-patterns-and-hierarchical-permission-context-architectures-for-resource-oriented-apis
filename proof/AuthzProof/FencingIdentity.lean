module
public import AuthzProof.Fencing

/-! A valid reference revision has a self-identifying encoding. Equality of
reference tokens therefore preserves authority, epoch and counter. This is
separate from the host's obligation to advance revisions on policy changes. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FreshnessComplete
open Gives
set_option linter.unusedSimpArgs false

private theorem digit_ascii (n : Nat) : IsAsciiDigit (digitByteFromMod n) := by
  have small := Nat.mod_lt n (by decide : 0 < 10)
  change 48 ≤ 48 + n % 10 ∧ 48 + n % 10 ≤ 57
  omega

private theorem digit_snoc (xs : List Std.U8) (b : Std.U8) :
    DigitValue (xs ++ [b]) = DigitValue xs * 10 + (b.val - 48) := by
  simp [DigitValue, DigitStep, List.foldl_append]

private theorem digits_mean (n : Nat) :
    DigitValue (DecDigits n) = n ∧
    (∀ b ∈ DecDigits n, IsAsciiDigit b) ∧
    (n ≠ 0 → ∃ b bs, DecDigits n = b :: bs ∧ b.val ≠ 48) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n; simp [decDigits_zero, DigitValue]
    have lower : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
    obtain ⟨value, ascii, leading⟩ := ih (n / 10) lower
    rw [decDigits_pos zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [digit_snoc, value]
      change n / 10 * 10 + (48 + n % 10 - 48) = n
      have := Nat.mod_add_div n 10
      omega
    · intro b h
      rcases List.mem_append.mp h with before | last
      · exact ascii b before
      cases List.mem_singleton.mp last
      exact digit_ascii n
    · intro _
      by_cases q : n / 10 = 0
      · rw [q, decDigits_zero]
        refine ⟨digitByteFromMod n, [], rfl, ?_⟩
        change 48 + n % 10 ≠ 48
        have := Nat.mod_add_div n 10
        omega
      · obtain ⟨b, bs, eq, nonzero⟩ := leading q
        exact ⟨b, bs ++ [digitByteFromMod n], by rw [eq]; rfl, nonzero⟩

theorem printed_decimal (v : Std.U64) (safe : v.val ≤ 9007199254740991) :
    DecimalField (DecimalBytesSpec v.val) v := by
  by_cases z : v.val = 0
  · rw [z, decimalBytesSpec_zero]
    refine ⟨⟨by simp, by decide, ?_, .inl (by decide), by decide⟩, by simpa [DigitValue, DigitStep] using z⟩
    intro b h
    cases List.mem_singleton.mp h
    exact ⟨Nat.le_refl _, by decide⟩
  obtain ⟨meaning, digits, head⟩ := digits_mean v.val
  obtain ⟨b, bs, eq, leading⟩ := head z
  unfold DecimalField
  rw [decimalBytesSpec_pos z]
  have width := decDigits_length_le v.val 16 (by omega)
  refine ⟨⟨by rw [eq]; simp, width, digits, .inr ?_, meaning.symm ▸ safe⟩, meaning.symm⟩
  rw [eq]
  unfold byteVal?
  simpa using leading

theorem decimal_ascii (v : Nat) : ∀ b ∈ DecimalBytesSpec v, IsAsciiDigit b := by
  by_cases z : v = 0
  · subst v; rw [decimalBytesSpec_zero]
    intro b h; cases List.mem_singleton.mp h; exact digit_ascii 0
  rw [decimalBytesSpec_pos z]
  exact (digits_mean v).2.1

theorem colons_append (start : Nat) (a b : List Std.U8) :
    Colons start (a ++ b) = Colons start a ++ Colons (start + a.length) b := by
  induction a generalizing start with
  | nil => simp [Colons]
  | cons x xs ih =>
    rw [List.cons_append, colons_cons, colons_cons, ih]
    by_cases colon : x = Colon <;> simp [colon, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem no_colons (xs : List Std.U8) (no : Colon ∉ xs) (start : Nat) : Colons start xs = [] := by
  induction xs generalizing start with
  | nil => simp [Colons]
  | cons b bs ih =>
    have distinct : b ≠ Colon := fun e => no (e ▸ List.mem_cons_self)
    rw [colons_cons, ite_eq_right distinct]
    exact ih (fun mem => no (List.mem_cons_of_mem _ mem)) _

theorem authority_no_colon {xs} (valid : AuthorityValid xs) : Colon ∉ xs := by
  intro mem
  obtain ⟨i, h, byte⟩ := List.mem_iff_getElem.mp mem
  have here : byteVal? xs i = some 58 := by
    rw [byteVal?, List.getElem?_eq_getElem h, byte]
    rfl
  exact valid.2 i h (by simp [ForbiddenAt, here, ForbiddenByte])

private theorem decimal_no_colon (n : Nat) : Colon ∉ DecimalBytesSpec n :=
  fun mem => by have h := (decimal_ascii n Colon mem).2; change 58 ≤ 57 at h; omega

private theorem field_at (pre middle post : List Std.U8) :
    Field (pre ++ middle ++ post) pre.length (pre.length + middle.length) = middle := by
  rw [Field, List.append_assoc, List.drop_append_length, Nat.add_sub_cancel_left, List.take_left]

theorem token_spells (r : freshness.Revision) (valid : RevisionValid r) :
    SpellsRevision (TokenBytes r) r := by
  let v : List Std.U8 := [⟨118, by decide⟩, ⟨49, by decide⟩]
  let a := r.authority.bytes.val
  let e := DecimalBytesSpec r.epoch.val
  let c := DecimalBytesSpec r.counter.val
  let p1 := v ++ [Colon]
  let p2 := p1 ++ a ++ [Colon]
  let p3 := p2 ++ e ++ [Colon]
  have token : TokenBytes r = v ++ [Colon] ++ a ++ [Colon] ++ e ++ [Colon] ++ c := by
    simp only [TokenBytes, List.append_assoc]
    rfl
  have loc : Colons 0 (TokenBytes r) = [v.length, p1.length + a.length, p2.length + e.length] := by
    rw [token]
    simp only [colons_append, colons_cons, ite_true, List.length_append, List.length_singleton]
    rw [no_colons a (authority_no_colon valid.1), no_colons e (decimal_no_colon _), no_colons c (decimal_no_colon _)]
    simp only [v, p1, p2, List.length_append, List.length_cons, List.length_nil]
    simp [Colons, Nat.add_assoc]
  have l1 : p1.length = v.length+1 := by simp [p1]
  have l2 : p2.length = p1.length + a.length + 1 := by simp [p2,Nat.add_assoc]
  have l3 : p3.length = p2.length + e.length + 1 := by simp [p3,Nat.add_assoc]
  have f0 : Field (TokenBytes r) 0 v.length = v := by
    have cut := field_at [] v ([Colon] ++ a ++ [Colon] ++ e ++ [Colon] ++ c)
    simpa [token, List.append_assoc] using cut
  have f1 : Field (TokenBytes r) p1.length (p1.length+a.length) = a := by
    simpa [token, p1, List.append_assoc] using field_at p1 a ([Colon] ++ e ++ [Colon] ++ c)
  have f2 : Field (TokenBytes r) p2.length (p2.length+e.length) = e := by
    simpa [token, p2, p1, List.append_assoc] using field_at p2 e ([Colon] ++ c)
  have f3 : Field (TokenBytes r) p3.length (TokenBytes r).length = c := by
    have form : TokenBytes r = p3 ++ c := by rw [token]
    rw [form]
    have length : (p3 ++ c).length = p3.length + c.length := List.length_append
    simpa only [List.append_nil,length] using field_at p3 c []
  refine ⟨_, _, _, loc, ?_⟩
  unfold RevisionFields
  rw [← l1, ← l2, ← l3, f0, f1, f2, f3]
  exact ⟨rfl, valid.1, rfl, printed_decimal _ valid.2.2.1, Nat.ne_of_gt valid.2.1,
    printed_decimal _ valid.2.2.2⟩

theorem token_utf8 (r : freshness.Revision) (valid : Utf8Valid r.authority.bytes.val) :
    Utf8Valid (TokenBytes r) := by
  have digits (n) : Utf8Valid (DecimalBytesSpec n) :=
    Utf8Valid.of_ascii fun b h => Nat.lt_of_le_of_lt (decimal_ascii n b h).2 (by decide)
  have version : Utf8Valid (Str.ofBytes [118,49,58]).bytes.val :=
    Utf8Valid.of_ascii (by decide)
  have colon : Utf8Valid (Str.ofBytes [58]).bytes.val := Utf8Valid.of_ascii (by decide)
  exact Text.concatenate (Text.concatenate (Text.concatenate (Text.concatenate
    (Text.concatenate version valid) colon) (digits _)) colon) (digits _)

theorem revision_roundtrip (r : freshness.Revision) (wellFormed : RevisionValid r)
    (authority : Utf8Valid r.authority.bytes.val) (room : (TokenBytes r).length < UScalarTy.Usize.size) :
    ∃ token, freshness.Revision.to_token r = .ok token ∧
      freshness.Revision.Insts.CoreStrTraitsFromStrSourceError.from_str token = .ok (.Ok r) := by
  obtain ⟨token, _, run, rfl, spec⟩ := revision_to_token r room
  have eq := (spec token).mpr rfl
  have utf : Utf8Valid (token : Str).bytes.val := eq.symm ▸ token_utf8 r authority
  exact ⟨token, run, ((revision_from_str token utf).iff _).mpr (eq.symm ▸ token_spells r wellFormed)⟩

theorem shared_reference_revision {r s : freshness.Revision}
    (vr : RevisionValid r) (vs : RevisionValid s)
    (authority : Utf8Valid r.authority.bytes.val) (room : (TokenBytes r).length < UScalarTy.Usize.size)
    (same : TokenBytes r = TokenBytes s) : r = s := by
  obtain ⟨token, _, run, rfl, spec⟩ := revision_to_token r room
  have bytes := (spec token).mpr rfl
  have utf : Utf8Valid (token : Str).bytes.val := bytes.symm ▸ token_utf8 r authority
  have unique := revision_from_str token utf
  have x := ((unique.iff (.Ok r)).mpr (bytes.symm ▸ token_spells r vr))
  have y := ((unique.iff (.Ok s)).mpr (bytes.symm ▸ same.symm ▸ token_spells s vs))
  exact core.result.Result.Ok.inj (Result.ok.inj (x.symm.trans y))

#print axioms revision_roundtrip
#print axioms shared_reference_revision
end AuthzProof.FreshnessComplete
