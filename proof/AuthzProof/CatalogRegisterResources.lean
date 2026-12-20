module
public import AuthzProof.CatalogRegisterMethods
public import AuthzProof.Authoring
public import AuthzProof.Ceiling
public import AuthzProof.ClientGatewayLaws
public import AuthzProof.Segments
public import AuthzProof.Utf8

/-! # Resource, geometry and member registration phase laws

Independent relational specifications and exactness proofs for the generated
descriptor-registration phases that parse pattern geometry, read resources,
validate resource domains, collect local/available resources and assemble API
members.  All statements concern the unedited translated definitions in
`Generated.lean`; the predicates below are specification-level relations, not
Lean replacements for the Rust algorithms.

Capacity premises are explicit wherever the bounded model can fail an
allocation or an unsigned increment.  Helper relations for schema visibility,
annotation and service options are included because the resource phases call
them; every theorem states its premises.
-/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.CatalogRegisterResources

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError
abbrev slashByte : Std.U8 := ⟨47, by decide⟩
abbrev openBrace : Std.U8 := ⟨123, by decide⟩
abbrev closeBrace : Std.U8 := ⟨125, by decide⟩
abbrev starByte : Std.U8 := ⟨42, by decide⟩

private theorem u8_le_iff (n : Nat) (h : n < UScalarTy.U8.size) (b : Std.U8) :
    ((⟨n, h⟩ : Std.U8) ≤ b) ↔ n ≤ b.val := by
  simpa using (AuthzProof.Primitives.uscalar_le_iff (⟨n, h⟩ : Std.U8) b)

private theorem byte_eq_slash_iff (b : Std.U8) : (b = slashByte) ↔ b.val = 47 := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact UScalar.val_inj h

private theorem byte_eq_open_iff (b : Std.U8) : (b = openBrace) ↔ b.val = 123 := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact UScalar.val_inj h

private theorem byte_eq_close_iff (b : Std.U8) : (b = closeBrace) ↔ b.val = 125 := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact UScalar.val_inj h

private theorem byte_eq_star_iff (b : Std.U8) : (b = starByte) ↔ b.val = 42 := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact UScalar.val_inj h

private theorem bne_eq_decide_ne {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (a b : α) : (a != b) = decide (a ≠ b) := by
  by_cases h : a = b
  · subst b; simp
  · have hne : (a != b) = true := bne_iff_ne.mpr h
    simp [hne, h]

-- ---------------------------------------------------------------------------
-- Pattern `declares` and lexical token/variable checks.

def Declares (self : domain.Pattern) (target : name.Text) : Prop :=
  ∃ atom ∈ self.atoms.val, atom = domain.Atom.Id target

theorem pattern_declares_exact (self : domain.Pattern) (target : name.Text) :
    ∃ b, descriptor.geometry.Pattern.declares self target = .ok b ∧
      (b = true ↔ Declares self target) := by
  have runs : ∀ (xs : List domain.Atom),
      ∃ n b, n ≤ xs.length + 1 ∧
        Runs (fun it => descriptor.geometry.Pattern.declares_loop.body target it)
          ⟨xs⟩ n (.ok b) ∧
        (b = true ↔ ∃ atom ∈ xs, atom = domain.Atom.Id target) := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨1, false, by simp, ?_, by simp⟩
        apply Runs.done
        simp [descriptor.geometry.Pattern.declares_loop.body, IteratorSliceIter.next_nil]
    | cons atom xs ih =>
        cases atom with
        | Literal value =>
            obtain ⟨n, b, bound, run, spec⟩ := ih
            refine ⟨n + 1, b, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
            · apply Runs.cont (x' := ⟨xs⟩)
              · simp [descriptor.geometry.Pattern.declares_loop.body,
                  IteratorSliceIter.next_cons]
              · exact run
            · simpa using spec
        | Id label =>
            by_cases same : label = target
            · refine ⟨1, true, by simp, ?_, ?_⟩
              · apply Runs.done
                have heq : name.Text.Insts.CoreCmpPartialEqText.eq label target = .ok true := by
                  rw [AuthzProof.textEquality]; simp [same]
                simp [descriptor.geometry.Pattern.declares_loop.body,
                  IteratorSliceIter.next_cons, heq]
              · simp [same]
            · obtain ⟨n, b, bound, run, spec⟩ := ih
              have hne : name.Text.Insts.CoreCmpPartialEqText.eq label target = .ok false := by
                rw [AuthzProof.textEquality]; simp [same]
              refine ⟨n + 1, b, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
              · apply Runs.cont (x' := ⟨xs⟩)
                · simp [descriptor.geometry.Pattern.declares_loop.body,
                    IteratorSliceIter.next_cons, hne]
                · exact run
              · constructor
                · intro hb
                  obtain ⟨a, ha, hatom⟩ := spec.mp hb
                  exact ⟨a, List.mem_cons_of_mem _ ha, hatom⟩
                · intro h
                  obtain ⟨a, ha, hatom⟩ := h
                  rcases List.mem_cons.mp ha with rfl | hmem
                  · exact absurd hatom (by simp [same])
                  · exact spec.mpr ⟨a, hmem, hatom⟩
  obtain ⟨n, b, bound, run, spec⟩ := runs self.atoms.val
  refine ⟨b, ?_, spec⟩
  unfold descriptor.geometry.Pattern.declares
  have hiter : core.slice.Slice.iter (alloc.vec.Vec.deref self.atoms) =
      .ok ⟨self.atoms.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

-- Token: a segment that also avoids the pattern metacharacters `{`, `}`, `*`.

def TokenBytes (bytes : List Std.U8) : Prop :=
  AuthzProof.Segment bytes ∧
    ∀ b ∈ bytes, b.val ≠ 123 ∧ b.val ≠ 125 ∧ b.val ≠ 42

theorem token_exact (bytes : Slice Std.U8) :
    ∃ b, descriptor.geometry.token bytes = .ok b ∧ (b = true ↔ TokenBytes bytes.val) := by
  obtain ⟨seg, hseg, segSpec⟩ := AuthzProof.segmentTest bytes
  cases seg with
  | false =>
      have nseg : ¬ AuthzProof.Segment bytes.val := fun h => Bool.noConfusion (segSpec.mpr h)
      refine ⟨false, ?_, ?_⟩
      · simp [descriptor.geometry.token, hseg]
      · simp [TokenBytes, nseg]
  | true =>
      have segOK : AuthzProof.Segment bytes.val := segSpec.mp rfl
      obtain ⟨b, scan, scanSpec⟩ :=
        AuthzProof.Scan.all descriptor.geometry.token_loop.body
          (fun byte : Std.U8 => byte.val ≠ 123 ∧ byte.val ≠ 125 ∧ byte.val ≠ 42)
          rfl (by
            intro byte rest
            by_cases bad : byte.val = 123 ∨ byte.val = 125 ∨ byte.val = 42
            · left
              refine ⟨?_, ?_⟩
              · intro h
                rcases bad with hb | hb | hb
                · exact h.1 hb
                · exact h.2.1 hb
                · exact h.2.2 hb
              · rcases bad with h | h | h
                · have hb : byte = openBrace := UScalar.val_inj h
                  subst hb; simp [descriptor.geometry.token_loop.body, IteratorSliceIter.next_cons]
                · have hb : byte = closeBrace := UScalar.val_inj h
                  subst hb; simp [descriptor.geometry.token_loop.body, IteratorSliceIter.next_cons]
                · have hb : byte = starByte := UScalar.val_inj h
                  subst hb; simp [descriptor.geometry.token_loop.body, IteratorSliceIter.next_cons]
            · right
              refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
              · intro h; exact bad (Or.inl h)
              · intro h; exact bad (Or.inr (Or.inl h))
              · intro h; exact bad (Or.inr (Or.inr h))
              · have h1 : byte ≠ openBrace := fun h => bad (Or.inl (by rw [h]))
                have h2 : byte ≠ closeBrace := fun h => bad (Or.inr (Or.inl (by rw [h])))
                have h3 : byte ≠ starByte := fun h => bad (Or.inr (Or.inr (by rw [h])))
                simp [descriptor.geometry.token_loop.body, IteratorSliceIter.next_cons,
                  h1, h2, h3])
          bytes.val
      have htoken : descriptor.geometry.token_loop ⟨bytes.val⟩ = .ok b := scan
      have full : descriptor.geometry.token bytes = .ok b := by
        simp only [descriptor.geometry.token, hseg, ite_true, bind_ok,
          core.slice.iter.into_iter_eq_ok, htoken]
      refine ⟨b, full, ?_⟩
      constructor
      · intro hb
        exact ⟨segOK, scanSpec.mp hb⟩
      · intro h
        exact scanSpec.mpr h.2


-- ---------------------------------------------------------------------------
-- Brace-delimited pattern variables.

private theorem dropLast_append_getLast_local {α : Type} {xs : List α} (h : xs ≠ []) :
    xs.dropLast ++ [xs.getLast h] = xs := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have htail : (y :: ys) ≠ [] := List.cons_ne_nil y ys
      have hih := ih htail
      rw [List.dropLast_cons_cons, List.getLast_cons_cons, List.cons_append, hih]

private theorem brace_decomp_of_checks {bytes : List Std.U8}
    (hlen : 3 ≤ bytes.length)
    (hfirst : bytes[0]'(by omega) = openBrace)
    (hlast : bytes[bytes.length - 1]'(by omega) = closeBrace) :
    ∃ inner, bytes = openBrace :: (inner ++ [closeBrace]) := by
  let rest := bytes.drop 1
  have hrestLen : rest.length = bytes.length - 1 := List.length_drop
  have hrestNe : rest ≠ [] := by
    intro h
    have hlen0 := congrArg List.length h
    dsimp [rest] at hlen0
    rw [List.length_drop] at hlen0
    omega
  have hbytes : bytes = bytes[0]'(by omega) :: rest := by
    have h := List.drop_eq_getElem_cons (l := bytes) (i := 0) (by omega : 0 < bytes.length)
    simpa [rest] using h
  have hlastRest : rest.getLast hrestNe = closeBrace := by
    rw [List.getLast_eq_getElem hrestNe]
    have hget : rest[rest.length - 1] = bytes[bytes.length - 1]'(by omega) := by
      dsimp [rest]
      rw [List.getElem_drop]
      have hidx : 1 + ((bytes.drop 1).length - 1) = bytes.length - 1 := by
        rw [List.length_drop]
        omega
      simp only [hidx]
    rw [hget, hlast]
  let inner := rest.dropLast
  refine ⟨inner, ?_⟩
  have hrestEq : rest = inner ++ [closeBrace] := by
    have hv := dropLast_append_getLast_local hrestNe
    rw [hlastRest] at hv
    exact hv.symm
  rw [hbytes, hfirst, hrestEq]

private theorem u8_bne_eq (a b : Std.U8) : (a != b) = decide (a ≠ b) := by
  by_cases h : a = b
  · subst b; simp
  · have hne : (a != b) = true := bne_iff_ne.mpr h
    simp [hne, h]

private theorem split_at_exact {α : Type} (xs : Slice α) (i : Std.Usize)
    (h : i.val ≤ xs.val.length) :
    ∃ left right, core.slice.Slice.split_at xs i = .ok (left, right) ∧
      left.val = xs.val.take i.val ∧ right.val = xs.val.drop i.val := by
  unfold core.slice.Slice.split_at
  rw [ite_eq_left h]
  exact ⟨_, _, rfl, rfl, suffix_eq_drop _ _⟩

def BraceInner (segment : name.Text) (inner : List Std.U8) : Prop :=
  segment.val = openBrace :: (inner ++ [closeBrace])

private theorem brace_first {segment : name.Text} {inner : List Std.U8}
    (h : BraceInner segment inner) (h0 : 0 < segment.val.length) :
    segment.val[0]'h0 = openBrace := by
  have hq : segment.val[0]? = some openBrace := by
    unfold BraceInner at h
    rw [h]
    rfl
  have he := List.getElem?_eq_getElem (l := segment.val) (i := 0) h0
  rw [hq] at he
  exact (Option.some.inj he).symm

private theorem brace_last {segment : name.Text} {inner : List Std.U8}
    (h : BraceInner segment inner) (idx : Nat) (hidx : idx = inner.length + 1)
    (hlt : idx < segment.val.length) :
    segment.val[idx]'hlt = closeBrace := by
  have hq : segment.val[idx]? = some closeBrace := by
    unfold BraceInner at h
    rw [h, hidx]
    simp
  have he := List.getElem?_eq_getElem (l := segment.val) (i := idx) hlt
  rw [hq] at he
  exact (Option.some.inj he).symm

def VariableMeaning (segment : name.Text) : Answer name.Text → Prop
  | .Ok value =>
      ∃ inner, BraceInner segment inner ∧ TokenBytes inner ∧ Utf8Valid inner ∧
        value.val = inner
  | .Err error =>
      (error = descriptor.RegistrationError.InvalidPattern ∧
        ¬ ∃ inner, BraceInner segment inner ∧ TokenBytes inner) ∨
      (error = descriptor.RegistrationError.InvalidUtf8 ∧
        ∃ inner, BraceInner segment inner ∧ TokenBytes inner ∧ ¬ Utf8Valid inner)

private theorem inner_ne_nil_of_token {inner : List Std.U8} (htok : TokenBytes inner) :
    inner ≠ [] := htok.1.1

private theorem variable_good_eval (segment : name.Text) {inner : List Std.U8}
    (hbrace : BraceInner segment inner) (htok : TokenBytes inner) :
    ∃ name1 : Slice Std.U8, name1.val = inner ∧
      descriptor.geometry.variable segment =
        (name.Text.parse name1 >>= fun r =>
          match r with
          | core.result.Result.Ok v => Result.ok (core.result.Result.Ok v)
          | core.result.Result.Err _ =>
              Result.ok (core.result.Result.Err descriptor.RegistrationError.InvalidUtf8)) := by
  have hne := inner_ne_nil_of_token htok
  have hposInner : 0 < inner.length := List.length_pos_iff.mpr hne
  have hlen : segment.val.length = inner.length + 2 := by
    have hlen' := congrArg List.length hbrace
    simp only [List.length_cons, List.length_append] at hlen'
    omega
  have hsegBound := segment.bound
  have hge3 : 3 ≤ segment.val.length := by omega
  have hnotSmall : ¬ (Slice.len segment < (⟨3, by decide⟩ : Std.Usize)) := by
    show ¬ (segment.val.length < 3); omega
  let idxLast : Std.Usize := ⟨segment.val.length - 1, by omega⟩
  have hidxLastVal : idxLast.val = segment.val.length - 1 := rfl
  have hidxLastLt : idxLast.val < segment.val.length := by omega
  have hidx0 : Slice.index_usize segment (⟨0, by decide⟩ : Std.Usize) =
      .ok (segment.val[0]'(by show 0 < segment.val.length; omega)) :=
        Slice.index_usize_of_lt segment (⟨0, by decide⟩ : Std.Usize)
          (by show 0 < segment.val.length; omega)
  have hfirst : segment.val[0]'(by show 0 < segment.val.length; omega) = openBrace :=
    brace_first hbrace (by show 0 < segment.val.length; omega)
  have hidxLast : Slice.index_usize segment idxLast =
      .ok (segment.val[idxLast.val]'hidxLastLt) :=
    Slice.index_usize_of_lt segment idxLast hidxLastLt
  have hlastVal : segment.val[idxLast.val]'hidxLastLt = closeBrace := by
    have hEq : idxLast.val = inner.length + 1 := by
      dsimp [idxLast]; rw [hlen]; omega
    exact brace_last hbrace idxLast.val hEq hidxLastLt
  have hfirstNe : (segment.val[0]'(by show 0 < segment.val.length; omega) != openBrace) = false := by
    rw [hfirst]; simp
  have hlastNe : (segment.val[idxLast.val]'hidxLastLt != closeBrace) = false := by
    rw [hlastVal]; simp
  have hsubLast : Slice.len segment - (⟨1, by decide⟩ : Std.Usize) = Result.ok idxLast := by
    apply UScalar.sub_eq_ok_iff.mpr
    dsimp [idxLast]
    show segment.val.length - 1 + 1 = segment.val.length
    omega
  obtain ⟨l1, rest, hsplit1, _, hrestVal⟩ :=
    split_at_exact segment (⟨1, by decide⟩ : Std.Usize)
      (by show 1 ≤ segment.val.length; omega)
  have hrest : rest.val = inner ++ [closeBrace] := by
    rw [hrestVal, hbrace]
    simp
  have hrestLen : rest.val.length = inner.length + 1 := by
    rw [hrest]; simp
  let i6 : Std.Usize := ⟨inner.length, by
    have := rest.bound
    have := hrestLen
    omega⟩
  have hsubRest : Slice.len rest - (⟨1, by decide⟩ : Std.Usize) = Result.ok i6 := by
    apply UScalar.sub_eq_ok_iff.mpr
    dsimp [i6]
    show inner.length + 1 = rest.val.length
    omega
  obtain ⟨name1, tail, hsplit2, hname1, _⟩ :=
    split_at_exact rest i6 (by dsimp [i6]; omega)
  have hnameVal : name1.val = inner := by
    rw [hname1, hrest]
    exact List.take_left
  obtain ⟨b, htokEq, htokSpec⟩ := token_exact name1
  have hb : b = true := htokSpec.mpr (by simpa [hnameVal] using htok)
  have htokenCall : descriptor.geometry.token name1 = .ok true := by
    rw [htokEq, hb]
  have hbody : descriptor.geometry.variable segment =
      (name.Text.parse name1 >>= fun r =>
        match r with
        | core.result.Result.Ok v => Result.ok (core.result.Result.Ok v)
        | core.result.Result.Err _ =>
            Result.ok (core.result.Result.Err descriptor.RegistrationError.InvalidUtf8)) := by
    unfold descriptor.geometry.variable
    simp only [AuthzProof.textAsBytes, bind_ok]
    rw [ite_eq_right hnotSmall]
    simp only [hidx0, bind_ok]
    rw [hfirstNe]
    simp only [Bool.false_eq_true, ite_false]
    rw [hsubLast]
    simp only [bind_ok, hidxLast]
    rw [hlastNe]
    simp only [Bool.false_eq_true, ite_false]
    rw [hsplit1]
    simp only [bind_ok]
    rw [hsubRest]
    simp only [bind_ok]
    simp only [hsplit2]
    simp only [bind_ok]
    simp only [htokenCall]
    simp only [bind_ok]
    cases name.Text.parse name1 <;> rfl
  exact ⟨name1, hnameVal, hbody⟩

private theorem variable_bad_eval (segment : name.Text)
    (hbad : ¬ ∃ inner, BraceInner segment inner ∧ TokenBytes inner) :
    descriptor.geometry.variable segment =
      .ok (.Err descriptor.RegistrationError.InvalidPattern) := by
  by_cases hsmall : segment.val.length < 3
  · have hcond : Slice.len segment < (⟨3, by decide⟩ : Std.Usize) := hsmall
    unfold descriptor.geometry.variable
    simp only [AuthzProof.textAsBytes, bind_ok]
    rw [ite_eq_left hcond]
  · have hlen : 3 ≤ segment.val.length := Nat.le_of_not_gt hsmall
    have hsegBound := segment.bound
    have hcond : ¬ (Slice.len segment < (⟨3, by decide⟩ : Std.Usize)) := by
      show ¬ (segment.val.length < 3); exact hsmall
    have hidx0 : Slice.index_usize segment (⟨0, by decide⟩ : Std.Usize) =
        .ok (segment.val[0]'(by show 0 < segment.val.length; omega)) :=
        Slice.index_usize_of_lt segment (⟨0, by decide⟩ : Std.Usize)
          (by show 0 < segment.val.length; omega)
    by_cases hfirst : segment.val[0]'(by show 0 < segment.val.length; omega) = openBrace
    · have hfirstNe : (segment.val[0]'(by show 0 < segment.val.length; omega) != openBrace) = false := by
        rw [hfirst]; simp
      let idxLast : Std.Usize := ⟨segment.val.length - 1, by omega⟩
      have hidxLastVal : idxLast.val = segment.val.length - 1 := rfl
      have hidxLastLt : idxLast.val < segment.val.length := by omega
      have hidxLast : Slice.index_usize segment idxLast =
          .ok (segment.val[idxLast.val]'hidxLastLt) :=
        Slice.index_usize_of_lt segment idxLast hidxLastLt
      have hsubLast : Slice.len segment - (⟨1, by decide⟩ : Std.Usize) = Result.ok idxLast := by
        apply UScalar.sub_eq_ok_iff.mpr
        dsimp [idxLast]
        show segment.val.length - 1 + 1 = segment.val.length
        omega
      by_cases hlast : segment.val[idxLast.val]'hidxLastLt = closeBrace
      · have hlastNe : (segment.val[idxLast.val]'hidxLastLt != closeBrace) = false := by
          rw [hlast]; simp
        obtain ⟨inner, hin⟩ := brace_decomp_of_checks hlen hfirst hlast
        have hnotTok : ¬ TokenBytes inner := by
          intro htok
          exact hbad ⟨inner, hin, htok⟩
        obtain ⟨l1, rest, hsplit1, _, hrestVal⟩ :=
          split_at_exact segment (⟨1, by decide⟩ : Std.Usize)
            (by show 1 ≤ segment.val.length; omega)
        have hrest : rest.val = inner ++ [closeBrace] := by
          rw [hrestVal, hin]; simp
        have hrestLen : rest.val.length = inner.length + 1 := by rw [hrest]; simp
        let i6 : Std.Usize := ⟨inner.length, by
          have := rest.bound; have := hrestLen; omega⟩
        have hsubRest : Slice.len rest - (⟨1, by decide⟩ : Std.Usize) = Result.ok i6 := by
          apply UScalar.sub_eq_ok_iff.mpr
          dsimp [i6]
          show inner.length + 1 = rest.val.length
          omega
        obtain ⟨name1, tail, hsplit2, hname1, _⟩ :=
          split_at_exact rest i6 (by dsimp [i6]; omega)
        have hnameVal : name1.val = inner := by
          rw [hname1, hrest]; exact List.take_left
        obtain ⟨b, htokEq, htokSpec⟩ := token_exact name1
        have hb : b = false := by
          cases b with
          | false => rfl
          | true =>
            exact absurd (by simpa [hnameVal] using htokSpec.mp rfl) hnotTok
        have htokenCall : descriptor.geometry.token name1 = .ok false := by
          rw [htokEq, hb]
        unfold descriptor.geometry.variable
        simp only [AuthzProof.textAsBytes, bind_ok]
        rw [ite_eq_right hcond]
        simp only [hidx0, bind_ok]
        rw [hfirstNe]
        simp only [Bool.false_eq_true, ite_false]
        rw [hsubLast]
        simp only [bind_ok, hidxLast]
        rw [hlastNe]
        simp only [Bool.false_eq_true, ite_false]
        rw [hsplit1]
        simp only [bind_ok]
        rw [hsubRest]
        simp only [bind_ok]
        simp only [hsplit2]
        simp only [bind_ok]
        simp only [htokenCall]
        simp only [bind_ok]
        rfl
      · have hlastNe : (segment.val[idxLast.val]'hidxLastLt != closeBrace) = true := by
          rw [u8_bne_eq]
          exact decide_eq_true hlast
        unfold descriptor.geometry.variable
        simp only [AuthzProof.textAsBytes, bind_ok]
        rw [ite_eq_right hcond]
        simp only [hidx0, bind_ok]
        rw [hfirstNe]
        simp only [Bool.false_eq_true, ite_false]
        rw [hsubLast]
        simp only [bind_ok, hidxLast, hlastNe]
        simp only [ite_true]
    · have hfirstNe : (segment.val[0]'(by show 0 < segment.val.length; omega) != openBrace) = true := by
        rw [u8_bne_eq]
        exact decide_eq_true hfirst
      unfold descriptor.geometry.variable
      simp only [AuthzProof.textAsBytes, bind_ok]
      rw [ite_eq_right hcond]
      simp only [hidx0, bind_ok, hfirstNe]
      simp only [ite_true]

private theorem brace_inner_unique {segment : name.Text} {a b : List Std.U8}
    (ha : BraceInner segment a) (hb : BraceInner segment b) : a = b := by
  unfold BraceInner at ha hb
  have hcons := ha.symm.trans hb
  injection hcons with _ htail
  exact List.append_cancel_right htail

private theorem variable_meaning_unique {segment : name.Text} {a b : Answer name.Text}
    (ha : VariableMeaning segment a) (hb : VariableMeaning segment b) : a = b := by
  cases a with
  | Ok va =>
    obtain ⟨ia, hba, hta, hua, hva⟩ := ha
    cases b with
    | Ok vb =>
      obtain ⟨ib, hbb, _, _, hvb⟩ := hb
      have hsame : ia = ib := brace_inner_unique hba hbb
      subst hsame
      have hvals : va.val = vb.val := hva.trans hvb.symm
      exact congrArg core.result.Result.Ok (Slice.val_inj hvals)
    | Err eb =>
      rcases hb with ⟨_, hno⟩ | ⟨_, inner, hbb, htb, hnb⟩
      · exact False.elim (hno ⟨ia, hba, hta⟩)
      · have hsame : ia = inner := brace_inner_unique hba hbb
        subst hsame
        exact False.elim (hnb hua)
  | Err ea =>
    cases b with
    | Ok vb =>
      obtain ⟨ib, hbb, htb, hub, _⟩ := hb
      rcases ha with ⟨_, hno⟩ | ⟨_, inner, hba, hta, hna⟩
      · exact False.elim (hno ⟨ib, hbb, htb⟩)
      · have hsame : inner = ib := brace_inner_unique hba hbb
        subst hsame
        exact False.elim (hna hub)
    | Err eb =>
      rcases ha with ⟨hae, hnoa⟩ | ⟨hae, innera, hba, hta, hna⟩
      · rcases hb with ⟨hbe, _⟩ | ⟨hbe, innerb, hbb, htb, _⟩
        · rw [hae, hbe]
        · exfalso
          exact hnoa ⟨innerb, hbb, htb⟩
      · rcases hb with ⟨hbe, hnob⟩ | ⟨hbe, innerb, hbb, htb, hnb⟩
        · exfalso
          exact hnob ⟨innera, hba, hta⟩
        · rw [hae, hbe]

theorem variable_exact (segment : name.Text) :
    ∃ answer, descriptor.geometry.variable segment = .ok answer ∧
      VariableMeaning segment answer := by
  by_cases good : ∃ inner, BraceInner segment inner ∧ TokenBytes inner
  · obtain ⟨inner, hbrace, htok⟩ := good
    obtain ⟨name1, hname1, heval⟩ := variable_good_eval segment hbrace htok
    rw [heval]
    by_cases utf : Utf8Valid inner
    · have hparse : name.Text.parse name1 = .ok (.Ok name1) := by
        apply (AuthzProof.Utf8.parse_ok_iff name1 name1).mpr
        exact ⟨by simpa [hname1] using utf, rfl⟩
      simp only [hparse, bind_ok]
      exact ⟨.Ok name1, rfl, inner, hbrace, htok, utf, hname1⟩
    · have hparse : name.Text.parse name1 = .ok (.Err name.NameError.InvalidUtf8) := by
        apply (AuthzProof.Utf8.parse_err_iff name1 name.NameError.InvalidUtf8).mpr
        exact ⟨by simpa [hname1] using utf, rfl⟩
      simp only [hparse, bind_ok]
      exact ⟨.Err .InvalidUtf8, rfl, Or.inr ⟨rfl, inner, hbrace, htok, utf⟩⟩
  · exact ⟨.Err .InvalidPattern, variable_bad_eval segment good, Or.inl ⟨rfl, good⟩⟩

theorem variable_iff (segment : name.Text) (answer : Answer name.Text) :
    descriptor.geometry.variable segment = .ok answer ↔ VariableMeaning segment answer := by
  obtain ⟨actual, heval, hspec⟩ := variable_exact segment
  rw [heval, Result.ok.injEq]
  constructor
  · intro h; subst h; exact hspec
  · intro h; exact (variable_meaning_unique h hspec).symm


-- ---------------------------------------------------------------------------
-- Splitting pattern text on `/` (`name.Text.parts`).

def Splits (bytes : List Std.U8) (parts : List (List Std.U8)) : Prop :=
  parts ≠ [] ∧ (∀ p ∈ parts, slashByte ∉ p) ∧
    List.intercalate [slashByte] parts = bytes

def NoSlashParts (parts : List (List Std.U8)) : Prop :=
  ∀ p ∈ parts, slashByte ∉ p

private def sumValue (parts : List name.Text) (part : name.Text) : List Std.U8 :=
  List.intercalate [slashByte] (parts.map Slice.val ++ [part.val])

private theorem intercalate_last_append (ls : List (List Std.U8)) (last extra : List Std.U8) :
    List.intercalate [slashByte] (ls ++ [last ++ extra]) =
      List.intercalate [slashByte] (ls ++ [last]) ++ extra := by
  induction ls with
  | nil => simp [List.intercalate]
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.intercalate, List.append_assoc]
    | cons y ys =>
      rw [show (x :: y :: ys) ++ [last ++ extra] = x :: (y :: (ys ++ [last ++ extra])) from rfl]
      rw [List.intercalate_cons_cons]
      rw [show (x :: y :: ys) ++ [last] = x :: (y :: (ys ++ [last])) from rfl]
      rw [List.intercalate_cons_cons]
      have hih : List.intercalate [slashByte] ((y :: ys) ++ [last ++ extra]) =
          List.intercalate [slashByte] ((y :: ys) ++ [last]) ++ extra := ih
      rw [show (y :: (ys ++ [last ++ extra])) = (y :: ys) ++ [last ++ extra] from rfl]
      rw [show (y :: (ys ++ [last])) = (y :: ys) ++ [last] from rfl]
      rw [hih]
      simp only [List.append_assoc]

private theorem intercalate_append_empty (ls : List (List Std.U8)) (hne : ls ≠ []) :
    List.intercalate [slashByte] (ls ++ [[]]) =
      List.intercalate [slashByte] ls ++ [slashByte] := by
  induction ls with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.intercalate]
    | cons y ys =>
      have htail : (y :: ys) ≠ [] := List.cons_ne_nil y ys
      have hih := ih htail
      rw [show (x :: y :: ys) ++ [[]] = x :: (y :: (ys ++ [[]])) from rfl]
      rw [List.intercalate_cons_cons]
      rw [show x :: y :: ys = x :: (y :: ys) from rfl]
      rw [List.intercalate_cons_cons]
      rw [show (y :: (ys ++ [[]])) = (y :: ys) ++ [[]] from rfl]
      rw [hih]
      simp only [List.append_assoc]

private theorem sumValue_nonempty (parts : List name.Text) (part : name.Text) :
    parts.map Slice.val ++ [part.val] ≠ [] := by
  simp

private theorem sumValue_byte (parts : List name.Text) (part : name.Text) (b : Std.U8)
    (room : part.val.length + 1 < UScalarTy.Usize.size) :
    sumValue parts ⟨part.val ++ [b], by simpa using room⟩ = sumValue parts part ++ [b] := by
  unfold sumValue
  rw [show parts.map Slice.val ++ [(⟨part.val ++ [b], by simpa using room⟩ : name.Text).val] =
      parts.map Slice.val ++ [part.val ++ [b]] from rfl]
  exact intercalate_last_append (parts.map Slice.val) part.val [b]

private theorem sumValue_slash (parts : List name.Text) (part : name.Text) :
    sumValue (parts ++ [part]) (alloc.vec.Vec.new Std.U8) = sumValue parts part ++ [slashByte] := by
  unfold sumValue
  have hval : (alloc.vec.Vec.new Std.U8).val = ([] : List Std.U8) := rfl
  rw [hval]
  have hmag : (parts ++ [part]).map Slice.val ++ [[]] =
      (parts.map Slice.val ++ [part.val]) ++ [[]] := by
    simp [List.append_assoc]
  rw [hmag]
  have hne : parts.map Slice.val ++ [part.val] ≠ [] := sumValue_nonempty parts part
  exact intercalate_append_empty _ hne

private theorem noSlash_byte {parts : List name.Text} {part : name.Text} (b : Std.U8)
    (h : NoSlashParts (parts.map Slice.val ++ [part.val])) (hb : b ≠ slashByte)
    (room : part.val.length + 1 < UScalarTy.Usize.size) :
    NoSlashParts (parts.map Slice.val ++
      [(⟨part.val ++ [b], by simpa using room⟩ : name.Text).val]) := by
  intro p hp
  have hp' : p ∈ parts.map Slice.val ∨ p = part.val ++ [b] := by
    simpa [List.mem_append, List.mem_singleton] using hp
  rcases hp' with hmem | heq
  · apply h
    simp [hmem]
  · subst heq
    intro hsl
    rcases List.mem_append.mp hsl with h1 | h2
    · have hpart : part.val ∈ parts.map Slice.val ++ [part.val] := by
        simp
      exact h part.val hpart h1
    · have hbSl : slashByte = b := List.mem_singleton.mp h2
      exact hb hbSl.symm

private theorem noSlash_slash {parts : List name.Text} {part : name.Text}
    (h : NoSlashParts (parts.map Slice.val ++ [part.val])) :
    NoSlashParts ((parts ++ [part]).map Slice.val ++ [[]]) := by
  intro p hp
  have hp' : p ∈ parts.map Slice.val ∨ p = part.val ∨ p = [] := by
    simpa [List.append_assoc] using hp
  rcases hp' with hmem | heq | hnil
  · apply h
    simp [hmem]
  · subst heq
    have hpart : part.val ∈ parts.map Slice.val ++ [part.val] := by simp
    exact h part.val hpart
  · subst hnil
    simp

private theorem parts_loop_runs (bytes : List Std.U8)
    (hcap : bytes.length + 1 < UScalarTy.Usize.size) :
    ∀ (remaining pre : List Std.U8) (parts : alloc.vec.Vec name.Text) (part : alloc.vec.Vec Std.U8),
      pre ++ remaining = bytes →
      sumValue parts.val part = pre →
      NoSlashParts (parts.val.map Slice.val ++ [part.val]) →
      parts.val.length + part.val.length ≤ pre.length →
      ∃ n finalParts finalPart, n ≤ remaining.length + 1 ∧
        Runs (fun (st : core.slice.iter.Iter Std.U8 × alloc.vec.Vec name.Text × alloc.vec.Vec Std.U8) =>
          name.Text.parts_loop.body st.1 st.2.1 st.2.2)
          (⟨remaining⟩, parts, part) n (.ok (finalParts, finalPart)) ∧
        sumValue finalParts.val finalPart = bytes ∧
        NoSlashParts (finalParts.val.map Slice.val ++ [finalPart.val]) ∧
        finalParts.val.length + finalPart.val.length ≤ bytes.length := by
  intro remaining
  induction remaining with
  | nil =>
    intro pre parts part hpre hinv hnoslash hlen
    have hpreEq : pre = bytes := by simpa using hpre
    refine ⟨1, parts, part, Nat.le_refl _, ?_, ?_, hnoslash, ?_⟩
    · apply Runs.done
      simp [name.Text.parts_loop.body, IteratorSliceIter.next_nil]
    · rw [hinv, hpreEq]
    · rw [hpreEq] at hlen; exact hlen
  | cons b rest ih =>
    intro pre parts part hpre hinv hnoslash hlen
    have hpreLen : pre.length + 1 + rest.length = bytes.length := by
      have := congrArg List.length hpre
      simp only [List.length_append, List.length_cons] at this
      omega
    have hpreLen' : pre.length ≤ bytes.length := by omega
    by_cases hb : b = slashByte
    · -- slash byte: complete the current part and start a new empty part.
      have hroom : parts.val.length + 1 < UScalarTy.Usize.size := by
        have hpartLen : part.val.length ≥ 0 := Nat.zero_le _
        omega
      let nextParts : alloc.vec.Vec name.Text :=
        ⟨parts.val ++ [part], by simpa using hroom⟩
      have hpush : alloc.vec.Vec.push parts part = .ok nextParts := by
        simpa [nextParts] using alloc.vec.Vec.push_of_lt parts part hroom
      have hbody : name.Text.parts_loop.body ⟨b :: rest⟩ parts part =
          .ok (.cont (⟨rest⟩, nextParts, alloc.vec.Vec.new Std.U8)) := by
        simp [name.Text.parts_loop.body, IteratorSliceIter.next_cons, hb, hpush]
      let pre' := pre ++ [slashByte]
      have hpre' : pre' ++ rest = bytes := by
        rw [show pre' ++ rest = pre ++ [b] ++ rest by simp [pre', hb]]
        simpa [List.append_assoc] using hpre
      have hsum : sumValue nextParts.val (alloc.vec.Vec.new Std.U8) = pre' := by
        rw [show nextParts.val = parts.val ++ [part] from rfl]
        rw [sumValue_slash parts.val part]
        rw [hinv]
      have hnoslash' : NoSlashParts (nextParts.val.map Slice.val ++
          [(alloc.vec.Vec.new Std.U8).val]) := by
        simpa [nextParts] using noSlash_slash (parts := parts.val) (part := part) hnoslash
      have hlen' : nextParts.val.length + (alloc.vec.Vec.new Std.U8).val.length ≤ pre'.length := by
        simp [nextParts, pre']
        omega
      obtain ⟨n, fp, fpart, bound, run, hsumOut, hnoOut, hlenOut⟩ :=
        ih pre' nextParts (alloc.vec.Vec.new Std.U8) hpre' hsum hnoslash' hlen'
      refine ⟨n + 1, fp, fpart, by simpa using Nat.succ_le_succ bound, ?_,
        hsumOut, hnoOut, hlenOut⟩
      apply Runs.cont (x' := (⟨rest⟩, nextParts, alloc.vec.Vec.new Std.U8))
      · exact hbody
      · exact run
    · -- ordinary byte: extend the current part.
      have hroom : part.val.length + 1 < UScalarTy.Usize.size := by
        have hpartLe : part.val.length ≤ pre.length := by omega
        omega
      let nextPart : alloc.vec.Vec Std.U8 :=
        ⟨part.val ++ [b], by simpa using hroom⟩
      have hpush : alloc.vec.Vec.push part b = .ok nextPart := by
        simpa [nextPart] using alloc.vec.Vec.push_of_lt part b hroom
      have hbody : name.Text.parts_loop.body ⟨b :: rest⟩ parts part =
          .ok (.cont (⟨rest⟩, parts, nextPart)) := by
        simp [name.Text.parts_loop.body, IteratorSliceIter.next_cons, hb, hpush]
      let pre' := pre ++ [b]
      have hpre' : pre' ++ rest = bytes := by
        rw [show pre' ++ rest = pre ++ (b :: rest) by simp [pre', List.append_assoc]]
        exact hpre
      have hsum : sumValue parts.val nextPart = pre' := by
        rw [show nextPart = (⟨part.val ++ [b], by simpa using hroom⟩ : alloc.vec.Vec Std.U8) from rfl]
        rw [sumValue_byte parts.val part b hroom]
        rw [hinv]
      have hnoslash' : NoSlashParts (parts.val.map Slice.val ++ [nextPart.val]) := by
        rw [show nextPart.val = (⟨part.val ++ [b], by simpa using hroom⟩ : name.Text).val from rfl]
        exact noSlash_byte b hnoslash hb hroom
      have hlen' : parts.val.length + nextPart.val.length ≤ pre'.length := by
        simp [nextPart, pre']
        omega
      obtain ⟨n, fp, fpart, bound, run, hsumOut, hnoOut, hlenOut⟩ :=
        ih pre' parts nextPart hpre' hsum hnoslash' hlen'
      refine ⟨n + 1, fp, fpart, by simpa using Nat.succ_le_succ bound, ?_,
        hsumOut, hnoOut, hlenOut⟩
      apply Runs.cont (x' := (⟨rest⟩, parts, nextPart))
      · exact hbody
      · exact run

def PartsMeaning (self : name.Text) (out : alloc.vec.Vec name.Text) : Prop :=
  Splits self.val (out.val.map Slice.val)

theorem text_parts_total_exact (self : name.Text)
    (hcap : self.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, name.Text.parts self = .ok out ∧ PartsMeaning self out := by
  have hinitSum : sumValue ([] : List name.Text) (alloc.vec.Vec.new Std.U8) = [] := by
    simp [sumValue, List.intercalate]
  have hinitNo : NoSlashParts (([] : List name.Text).map Slice.val ++
      [(alloc.vec.Vec.new Std.U8).val]) := by
    intro p hp
    simp only [List.map_nil, List.nil_append, List.mem_singleton] at hp
    subst hp
    simp
  obtain ⟨n, parts, part, bound, run, hsum, hno, hlen⟩ :=
    parts_loop_runs self.val hcap self.val [] (alloc.vec.Vec.new name.Text)
      (alloc.vec.Vec.new Std.U8) (by simp) (by simp [hinitSum]) hinitNo (by simp)
  have hsteps : n ≤ LoopBound.steps
      ((⟨self.val⟩ : core.slice.iter.Iter Std.U8),
        (alloc.vec.Vec.new name.Text), (alloc.vec.Vec.new Std.U8)) := by
    simpa using bound
  have hloop : name.Text.parts_loop ⟨self.val⟩ (alloc.vec.Vec.new name.Text)
      (alloc.vec.Vec.new Std.U8) = .ok (parts, part) :=
    run.iterate_eq hsteps
  have hroom : parts.val.length + 1 < UScalarTy.Usize.size := by
    have hp : part.val.length ≥ 0 := Nat.zero_le _
    omega
  let out : alloc.vec.Vec name.Text := ⟨parts.val ++ [part], by simpa using hroom⟩
  have hpush : alloc.vec.Vec.push parts part = .ok out := by
    simpa [out] using alloc.vec.Vec.push_of_lt parts part hroom
  refine ⟨out, ?_, ?_⟩
  · unfold name.Text.parts
    simp only [AuthzProof.textAsBytes, bind_ok, core.slice.iter.into_iter_eq_ok,
      hloop, hpush]
  · unfold PartsMeaning Splits
    refine ⟨by simp [out], ?_, ?_⟩
    · intro p hp
      have hp' : p ∈ parts.val.map Slice.val ∨ p = part.val := by
        simpa [out, List.map_append, List.map_singleton] using hp
      rcases hp' with hmem | heq
      · exact hno p (by simp [hmem])
      · subst heq
        exact hno part.val (by simp)
    · have hvals : out.val.map Slice.val = parts.val.map Slice.val ++ [part.val] := by
        simp [out]
      rw [hvals]
      exact hsum



-- ---------------------------------------------------------------------------
-- Pattern parsing semantics.

def atomWeight : domain.Atom → Nat
  | .Literal value => value.val.length
  | .Id _ => 1

def PatternWeight (atoms : List domain.Atom) : Nat :=
  (atoms.map atomWeight).sum + (atoms.length - 1)

def stepWeight (pre : List domain.Atom) (w : Nat) : Nat :=
  (pre.map atomWeight).sum + (if pre.length = 0 then 0 else pre.length) + w

def PatternWeightsOK (atoms : List domain.Atom) : Prop :=
  ∀ k, k ≤ atoms.length → PatternWeight (atoms.take k) ≤ 65536

private theorem patternWeight_append (pre : List domain.Atom) (a : domain.Atom) :
    PatternWeight (pre ++ [a]) = stepWeight pre (atomWeight a) := by
  unfold PatternWeight stepWeight
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil]
  by_cases h : pre.length = 0
  · have hnil : pre = [] := List.length_eq_zero_iff.mp h
    subst hnil
    simp
  · have hne : pre.length ≠ 0 := h
    have hsub : pre.length + 1 - 1 = pre.length := by omega
    have hif : (if pre.length = 0 then 0 else pre.length) = pre.length := by simp [hne]
    rw [hsub, hif]
    omega

private theorem weightsOK_append {pre : List domain.Atom} {a : domain.Atom}
    (hold : PatternWeightsOK pre)
    (hnew : stepWeight pre (atomWeight a) ≤ 65536) :
    PatternWeightsOK (pre ++ [a]) := by
  intro k hk
  by_cases hkle : k ≤ pre.length
  · have htake : (pre ++ [a]).take k = pre.take k := by
      rw [List.take_append_of_le_length hkle]
    rw [htake]
    exact hold k hkle
  · have hkeq : k = pre.length + 1 := by
      simp only [List.length_append, List.length_singleton] at hk
      omega
    subst hkeq
    have htake : (pre ++ [a]).take (pre.length + 1) = pre ++ [a] :=
      List.take_of_length_le (by simp)
    rw [htake, patternWeight_append]
    exact hnew

def BraceBytes (bytes inner : List Std.U8) : Prop :=
  bytes = openBrace :: (inner ++ [closeBrace])

def VariableBytesMeaning (bytes : List Std.U8) : Answer name.Text → Prop
  | .Ok value =>
      ∃ inner, BraceBytes bytes inner ∧ TokenBytes inner ∧ Utf8Valid inner ∧
        value.val = inner
  | .Err error =>
      (error = descriptor.RegistrationError.InvalidPattern ∧
        ¬ ∃ inner, BraceBytes bytes inner ∧ TokenBytes inner) ∨
      (error = descriptor.RegistrationError.InvalidUtf8 ∧
        ∃ inner, BraceBytes bytes inner ∧ TokenBytes inner ∧ ¬ Utf8Valid inner)

private theorem variableMeaning_iff_bytes (segment : name.Text) (answer : Answer name.Text) :
    VariableMeaning segment answer ↔ VariableBytesMeaning segment.val answer := by
  cases answer <;> rfl

def SegmentAtomStep (segs : List (List Std.U8)) (atoms : List domain.Atom) (i : Nat) : Prop :=
  i < atoms.length ∧ ∃ seg, segs[i]? = some seg ∧
    ((i % 2 = 0 ∧
        ∃ t, atoms[i]? = some (.Literal t) ∧ t.val = seg ∧ TokenBytes seg) ∨
     (i % 2 = 1 ∧
        ∃ v, atoms[i]? = some (.Id v) ∧ VariableBytesMeaning seg (.Ok v) ∧
          ∀ j, j < i → ∀ w, atoms[j]? = some (.Id w) → w ≠ v))

def DuplicateId (atoms : List domain.Atom) (v : name.Text) : Prop :=
  ∃ (j : Nat), ∃ (hj : j < atoms.length), atoms[j]'hj = .Id v

def PatternPrefixValid (segs : List (List Std.U8)) (atoms : List domain.Atom) : Prop :=
  atoms.length ≤ segs.length ∧ atoms.length ≤ 256 ∧
    (∀ i, i < atoms.length → SegmentAtomStep segs atoms i) ∧
    PatternWeightsOK atoms

def PatternOK (text : name.Text) (p : domain.Pattern) : Prop :=
  ∃ segs : List (List Std.U8), Splits text.val segs ∧
    p.atoms.val.length = segs.length ∧ p.atoms.val.length ≤ 256 ∧
    (∀ i, i < p.atoms.val.length → SegmentAtomStep segs p.atoms.val i) ∧
    PatternWeightsOK p.atoms.val

inductive PatternRefusal (text : name.Text) : descriptor.RegistrationError → Prop
  | tooMany (segs : List (List Std.U8)) (i : Nat) (pre : List domain.Atom)
      (splits : Splits text.val segs) (hpre : pre.length = i)
      (hi : i < segs.length) (h256 : i = 256)
      (preValid : PatternPrefixValid segs pre) :
      PatternRefusal text .InvalidPattern
  | literalToken (segs : List (List Std.U8)) (i : Nat) (pre : List domain.Atom)
      (seg : List Std.U8)
      (splits : Splits text.val segs) (hpre : pre.length = i)
      (hi : i < segs.length) (hlt : i < 256) (hseg : segs[i]? = some seg)
      (heven : i % 2 = 0) (bad : ¬ TokenBytes seg)
      (preValid : PatternPrefixValid segs pre) :
      PatternRefusal text .InvalidPattern
  | literalLarge (segs : List (List Std.U8)) (i : Nat) (pre : List domain.Atom)
      (seg : List Std.U8)
      (splits : Splits text.val segs) (hpre : pre.length = i)
      (hi : i < segs.length) (hlt : i < 256) (hseg : segs[i]? = some seg)
      (heven : i % 2 = 0) (tok : TokenBytes seg)
      (big : 65536 < stepWeight pre seg.length)
      (preValid : PatternPrefixValid segs pre) :
      PatternRefusal text .InvalidPattern
  | idShape (segs : List (List Std.U8)) (i : Nat) (pre : List domain.Atom)
      (seg : List Std.U8)
      (splits : Splits text.val segs) (hpre : pre.length = i)
      (hi : i < segs.length) (hlt : i < 256) (hseg : segs[i]? = some seg)
      (hodd : i % 2 = 1)
      (bad : ¬ ∃ inner, BraceBytes seg inner ∧ TokenBytes inner)
      (preValid : PatternPrefixValid segs pre) :
      PatternRefusal text .InvalidPattern
  | idUtf8 (segs : List (List Std.U8)) (i : Nat) (pre : List domain.Atom)
      (seg : List Std.U8)
      (splits : Splits text.val segs) (hpre : pre.length = i)
      (hi : i < segs.length) (hlt : i < 256) (hseg : segs[i]? = some seg)
      (hodd : i % 2 = 1)
      (bad : ∃ inner, BraceBytes seg inner ∧ TokenBytes inner ∧ ¬ Utf8Valid inner)
      (preValid : PatternPrefixValid segs pre) :
      PatternRefusal text .InvalidUtf8
  | idDuplicate (segs : List (List Std.U8)) (i : Nat) (pre : List domain.Atom)
      (seg : List Std.U8) (v : name.Text)
      (splits : Splits text.val segs) (hpre : pre.length = i)
      (hi : i < segs.length) (hlt : i < 256) (hseg : segs[i]? = some seg)
      (hodd : i % 2 = 1) (ok : VariableBytesMeaning seg (.Ok v))
      (dup : DuplicateId pre v)
      (preValid : PatternPrefixValid segs pre) :
      PatternRefusal text .InvalidPattern
  | idLarge (segs : List (List Std.U8)) (i : Nat) (pre : List domain.Atom)
      (seg : List Std.U8) (v : name.Text)
      (splits : Splits text.val segs) (hpre : pre.length = i)
      (hi : i < segs.length) (hlt : i < 256) (hseg : segs[i]? = some seg)
      (hodd : i % 2 = 1) (ok : VariableBytesMeaning seg (.Ok v))
      (nodup : ¬ DuplicateId pre v)
      (big : 65536 < stepWeight pre 1)
      (preValid : PatternPrefixValid segs pre) :
      PatternRefusal text .InvalidPattern



private theorem segmentStep_append_prefix {segs : List (List Std.U8)}
    {atoms : List domain.Atom} {a : domain.Atom} {i : Nat}
    (h : SegmentAtomStep segs atoms i) :
    SegmentAtomStep segs (atoms ++ [a]) i := by
  obtain ⟨hi, seg, hseg, hstep⟩ := h
  refine ⟨by simp; omega, seg, hseg, ?_⟩
  have hget : (atoms ++ [a])[i]? = atoms[i]? :=
    List.getElem?_append_left hi
  rcases hstep with ⟨heven, t, ht, hval, htok⟩ | ⟨hodd, v, hv, hres, hnodup⟩
  · left
    refine ⟨heven, t, ?_, hval, htok⟩
    rw [hget, ht]
  · right
    refine ⟨hodd, v, ?_, hres, ?_⟩
    · rw [hget, hv]
    · intro j hj w hw
      have hlt : j < atoms.length := by omega
      have hjeq : (atoms ++ [a])[j]? = atoms[j]? := List.getElem?_append_left hlt
      rw [hjeq] at hw
      exact hnodup j hj w hw


private theorem getElem?_append_singleton_last {α : Type} (xs : List α) (a : α) :
    (xs ++ [a])[xs.length]? = some a := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem segmentStep_new_literal {segs : List (List Std.U8)} {atoms : List domain.Atom}
    {segBytes : List Std.U8} {t : name.Text}
    (hseg : segs[atoms.length]? = some segBytes)
    (heven : atoms.length % 2 = 0)
    (hval : t.val = segBytes) (htok : TokenBytes segBytes) :
    SegmentAtomStep segs (atoms ++ [.Literal t]) atoms.length := by
  refine ⟨by simp, segBytes, hseg, Or.inl ⟨heven, t, ?_, hval, htok⟩⟩
  exact getElem?_append_singleton_last atoms (.Literal t)

private theorem segmentStep_new_id {segs : List (List Std.U8)} {atoms : List domain.Atom}
    {segBytes : List Std.U8} {v : name.Text}
    (hseg : segs[atoms.length]? = some segBytes)
    (hodd : atoms.length % 2 = 1)
    (hres : VariableBytesMeaning segBytes (.Ok v))
    (hnodup : ∀ j, j < atoms.length → ∀ w, atoms[j]? = some (.Id w) → w ≠ v) :
    SegmentAtomStep segs (atoms ++ [.Id v]) atoms.length := by
  refine ⟨by simp, segBytes, hseg, Or.inr ⟨hodd, v, ?_, hres, ?_⟩⟩
  · exact getElem?_append_singleton_last atoms (.Id v)
  · intro j hj w hw
    have hlt : j < atoms.length := by omega
    have hjeq : (atoms ++ [.Id v])[j]? = atoms[j]? := List.getElem?_append_left hlt
    rw [hjeq] at hw
    exact hnodup j hj w hw

private theorem duplicate_of_declares {p : domain.Pattern} {v : name.Text}
    (h : Declares p v) : DuplicateId p.atoms.val v := by
  obtain ⟨a, ha, hatom⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  exact ⟨j, hj, by simpa using hatom⟩

private theorem not_duplicate_of_not_declares {p : domain.Pattern} {v : name.Text}
    (h : ¬ Declares p v) : ¬ DuplicateId p.atoms.val v := by
  intro hd
  obtain ⟨j, hj, hatom⟩ := hd
  apply h
  exact ⟨p.atoms.val[j]'hj, List.getElem_mem hj, by simpa using hatom⟩

private theorem patternPrefixValid_of_state {segs : List (List Std.U8)}
    {atoms : List domain.Atom}
    (hlen : atoms.length ≤ segs.length) (hl256 : atoms.length ≤ 256)
    (hsteps : ∀ i, i < atoms.length → SegmentAtomStep segs atoms i)
    (hweights : PatternWeightsOK atoms) : PatternPrefixValid segs atoms :=
  ⟨hlen, hl256, hsteps, hweights⟩



private abbrev zeroUsize : Std.Usize := ⟨0, by decide⟩
private abbrev oneUsize : Std.Usize := ⟨1, by decide⟩
private abbrev twoUsize : Std.Usize := ⟨2, by decide⟩
private abbrev maxPatternsUsize : Std.Usize := ⟨256, by decide⟩
private abbrev patternLimitUsize : Std.Usize := ⟨65536, by decide⟩

private theorem usize_eq_zero_iff (a : Std.Usize) : (a = zeroUsize) ↔ a.val = 0 := by
  constructor
  · intro h; rw [h]
  · intro h; exact UScalar.val_inj (by simpa [zeroUsize] using h)

private theorem usize_bne_zero_eq (a : Std.Usize) :
    (a != zeroUsize) = decide (a.val ≠ 0) := by
  by_cases h : a.val = 0
  · have heq : a = zeroUsize := (usize_eq_zero_iff a).mpr h
    subst heq; simp [zeroUsize]
  · have hne : a ≠ zeroUsize := fun e => h ((usize_eq_zero_iff a).mp e)
    rw [bne_iff_ne.mpr hne]
    simp [h]

private theorem usize_mod_two_eq (i : Std.Usize) :
    i % twoUsize = Result.ok ⟨i.val % 2, Nat.lt_of_le_of_lt (Nat.mod_le i.val 2) i.bound⟩ :=
  UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩

private theorem usize_eq_256_iff (a : Std.Usize) : (a = maxPatternsUsize) ↔ a.val = 256 := by
  constructor
  · intro h; rw [h]
  · intro h; exact UScalar.val_inj (by simpa [maxPatternsUsize] using h)

private theorem usize_gt_65536_iff (a : Std.Usize) :
    (a > patternLimitUsize) ↔ a.val > 65536 := Iff.rfl

private def baseWeight (atoms : List domain.Atom) : Nat :=
  PatternWeight atoms + (if atoms.length = 0 then 0 else 1)

private theorem baseWeight_eq_stepWeight_zero (atoms : List domain.Atom) :
    baseWeight atoms = stepWeight atoms 0 := by
  unfold baseWeight stepWeight PatternWeight
  by_cases h : atoms.length = 0
  · have hnil : atoms = [] := List.length_eq_zero_iff.mp h
    subst hnil; simp
  · have hif1 : (if atoms.length = 0 then 0 else 1) = 1 := by simp [h]
    have hif2 : (if atoms.length = 0 then 0 else atoms.length) = atoms.length := by simp [h]
    rw [hif1, hif2]
    have hpos : 1 ≤ atoms.length := by omega
    omega

private theorem baseWeight_add_step (atoms : List domain.Atom) (w : Nat) :
    baseWeight atoms + w = stepWeight atoms w := by
  unfold baseWeight stepWeight PatternWeight
  by_cases h : atoms.length = 0
  · have hnil : atoms = [] := List.length_eq_zero_iff.mp h
    subst hnil; simp
  · have hif1 : (if atoms.length = 0 then 0 else 1) = 1 := by simp [h]
    have hif2 : (if atoms.length = 0 then 0 else atoms.length) = atoms.length := by simp [h]
    rw [hif1, hif2]
    have hpos : 1 ≤ atoms.length := by omega
    omega

private theorem baseWeight_add_one_step (atoms : List domain.Atom) :
    baseWeight atoms + 1 = stepWeight atoms 1 := by
  simpa using baseWeight_add_step atoms 1

private theorem baseWeight_le (atoms : List domain.Atom) (h : PatternWeightsOK atoms) :
    baseWeight atoms ≤ 65537 := by
  have hw := h atoms.length (Nat.le_refl _)
  rw [List.take_length] at hw
  unfold baseWeight
  by_cases hempty : atoms.length = 0
  · simp [hempty] at hw ⊢; omega
  · simp [hempty] at hw ⊢; omega

private theorem getElem?_map_of_drop_cons {α β : Type} (f : α → β) {xs : List α}
    {x : α} {rest : List α} {k : Nat} (hd : xs.drop k = x :: rest) :
    (xs.map f)[k]? = some (f x) := by
  have hlen : k < xs.length := by
    have h := congrArg List.length hd
    rw [List.length_drop] at h
    simp only [List.length_cons] at h
    omega
  have hget : xs[k]'hlen = x := by
    have h1 := List.drop_eq_getElem_cons (l := xs) (i := k) hlen
    rw [hd] at h1
    injection h1 with hx _
    exact hx.symm
  rw [List.getElem?_eq_getElem (by simpa using hlen)]
  simp [List.getElem_map, hget]

private theorem noDup_getElem? {atoms : List domain.Atom} {v : name.Text}
    (h : ¬ DuplicateId atoms v) :
    ∀ j, j < atoms.length → ∀ w, atoms[j]? = some (.Id w) → w ≠ v := by
  intro j hj w hw heq
  apply h
  have hget : atoms[j]'hj = domain.Atom.Id w := by
    have h := List.getElem?_eq_getElem hj
    rw [hw] at h
    exact (Option.some.inj h).symm
  exact ⟨j, hj, by rw [hget, heq]⟩

end AuthzProof.CatalogRegisterResources
