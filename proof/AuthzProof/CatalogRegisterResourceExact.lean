module
public import AuthzProof.CatalogRegisterResources
public import AuthzProof.CatalogRegisterPhases
public import AuthzProof.CatalogRegisterMethods
public import AuthzProof.Authoring
public import AuthzProof.Ceiling
public import AuthzProof.Service
public import AuthzProof.Pattern

/-! # Exact resource, geometry and member registration semantics

Independent relational specifications and exactness proofs for the generated
pattern-geometry, resource-reading, resource-collection and member-combining
phases.  Every statement concerns the unedited translated definitions in
`Generated.lean`; the predicates below are specification-level relations, not
Lean replacements for the Rust algorithms.

Capacity premises are explicit wherever the bounded model can fail an
allocation or an unsigned increment on an out-of-range live vector.
-/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.CatalogRegisterResourceExact

open AuthzProof.CatalogRegisterResources

private abbrev zeroU : Std.Usize := ⟨0, by decide⟩
private abbrev oneU : Std.Usize := ⟨1, by decide⟩
private abbrev twoU : Std.Usize := ⟨2, by decide⟩
private abbrev max256U : Std.Usize := ⟨256, by decide⟩
private abbrev limit65536U : Std.Usize := ⟨65536, by decide⟩

private theorem usize_eq_zero_iff (a : Std.Usize) : (a = zeroU) ↔ a.val = 0 := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact UScalar.val_inj (by simpa [zeroU] using h)

private theorem usize_bne_zero_eq (a : Std.Usize) :
    (a != zeroU) = decide (a.val ≠ 0) := by
  by_cases h : a.val = 0
  · have heq : a = zeroU := (usize_eq_zero_iff a).mpr h
    subst heq; simp [zeroU]
  · have hne : a ≠ zeroU := fun e => h ((usize_eq_zero_iff a).mp e)
    rw [bne_iff_ne.mpr hne]
    simp [h]

private theorem usize_eq_256_iff (a : Std.Usize) : (a = max256U) ↔ a.val = 256 := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact UScalar.val_inj (by simpa [max256U] using h)

private theorem usize_mod_two_eq (i : Std.Usize) :
    i % twoU = Result.ok ⟨i.val % 2, Nat.lt_of_le_of_lt (Nat.mod_le i.val 2) i.bound⟩ :=
  UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩

private theorem textEqExact (a b : name.Text) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok (decide (a = b)) :=
  AuthzProof.textEquality a b

private theorem textEqTrue {a b : name.Text} (h : a = b) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok true := by
  rw [textEqExact, decide_eq_true h]

private theorem textEqFalse {a b : name.Text} (h : a ≠ b) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok false := by
  rw [textEqExact, decide_eq_false h]

private theorem textNeExact (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (decide (a ≠ b)) := by
  rw [AuthzProof.Primitives.trait_ne_exact]
  simp only [textEqExact]
  by_cases h : a = b <;> simp [h]

private theorem textNeTrue {a b : name.Text} (h : a ≠ b) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b = .ok true := by
  rw [textNeExact, decide_eq_true h]

private theorem textNeFalse {a b : name.Text} (h : a = b) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b = .ok false := by
  rw [textNeExact, decide_eq_false (by simp [h])]

private theorem textIsEmptyExact (a : name.Text) :
    name.Text.is_empty a = .ok (decide (a.val = [])) :=
  AuthzProof.textIsEmpty a

private theorem textIsExact (a : name.Text) (bytes : Slice Std.U8) :
    name.Text.is a bytes = .ok (decide (a.val = bytes.val)) :=
  AuthzProof.textIs a bytes

private theorem textAsBytesExact (a : name.Text) : name.Text.as_bytes a = .ok a := rfl

-- ---------------------------------------------------------------------------
-- Splitting on `/`: uniqueness of the independent `Splits` relation.

private theorem intercalate_cons_nil (p : List Std.U8) :
    List.intercalate [slashByte] [p] = p := by simp [List.intercalate]

private theorem intercalate_cons_cons_eq (p q : List Std.U8) (rest : List (List Std.U8)) :
    List.intercalate [slashByte] (p :: q :: rest) =
      p ++ slashByte :: List.intercalate [slashByte] (q :: rest) := by
  simp [List.intercalate]

private theorem slash_mem_intercalate_of_tail {q : List Std.U8} {qs : List (List Std.U8)}
    (h : qs ≠ []) : slashByte ∈ List.intercalate [slashByte] (q :: qs) := by
  cases qs with
  | nil => exact False.elim (h rfl)
  | cons r rs =>
    rw [intercalate_cons_cons_eq]
    exact List.mem_append.mpr (Or.inr (List.mem_cons_self))

private theorem no_slash_of_splits_head {b : List Std.U8} {p : List Std.U8}
    {ps : List (List Std.U8)} (h : Splits b (p :: ps)) : slashByte ∉ p :=
  h.2.1 p List.mem_cons_self

-- Compare two slash-free prefixes of a list whose next byte after each is `/`.
private theorem eq_of_prefix_of_slash_at {b p q restP restQ : List Std.U8}
    (hbP : b = p ++ slashByte :: restP) (hbQ : b = q ++ slashByte :: restQ)
    (hp : slashByte ∉ p) (hq : slashByte ∉ q) : p = q := by
  have htakeP : b.take p.length = p := by rw [hbP]; simp
  have htakeQ : b.take q.length = q := by rw [hbQ]; simp
  have hslashP : b[p.length]? = some slashByte := by
    rw [hbP]
    have hlen : p.length < (p ++ slashByte :: restP).length := by simp
    rw [List.getElem?_eq_getElem hlen]
    have hidx : (p ++ slashByte :: restP)[p.length]'hlen = slashByte := by
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    exact congrArg some hidx
  have hslashQ : b[q.length]? = some slashByte := by
    rw [hbQ]
    have hlen : q.length < (q ++ slashByte :: restQ).length := by simp
    rw [List.getElem?_eq_getElem hlen]
    have hidx : (q ++ slashByte :: restQ)[q.length]'hlen = slashByte := by
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    exact congrArg some hidx
  by_cases hlen : p.length = q.length
  · rw [← htakeP, ← htakeQ, hlen]
  · rcases Nat.lt_or_gt_of_ne hlen with hlt | hgt
    · have hget : q[p.length]? = some slashByte := by
        rw [← htakeQ, List.getElem?_take_of_lt hlt, hslashP]
      have hmem : slashByte ∈ q := List.mem_of_getElem? hget
      exact False.elim (hq hmem)
    · have hget : p[q.length]? = some slashByte := by
        rw [← htakeP, List.getElem?_take_of_lt hgt, hslashQ]
      have hmem : slashByte ∈ p := List.mem_of_getElem? hget
      exact False.elim (hp hmem)

private theorem splits_tail_intercalate {p : List Std.U8} {ps : List (List Std.U8)}
    {b : List Std.U8} (h : Splits b (p :: ps)) :
    p <+: b ∧ (ps = [] ∨ ∃ q qs, ps = q :: qs ∧ b = p ++ slashByte :: List.intercalate [slashByte] ps) := by
  refine ⟨?_, ?_⟩
  · cases ps with
    | nil =>
      have hb : b = p := by
        have h' := h.2.2
        simp only [List.intercalate, List.singleton_append] at h'
        exact h'.symm
      rw [hb]; exact List.prefix_refl _
    | cons q qs =>
      have hb : b = p ++ slashByte :: List.intercalate [slashByte] (q :: qs) := by
        have h' := h.2.2
        simpa [intercalate_cons_cons_eq] using h'.symm
      rw [hb]; exact List.prefix_append _ _
  · cases ps with
    | nil => exact Or.inl rfl
    | cons q qs =>
      have h' := h.2.2
      exact Or.inr ⟨q, qs, rfl, by simpa [intercalate_cons_cons_eq] using h'.symm⟩

private theorem splits_unique {b : List Std.U8} {xs ys : List (List Std.U8)}
    (hx : Splits b xs) (hy : Splits b ys) : xs = ys := by
  induction xs generalizing b ys with
  | nil => exact False.elim (hx.1 rfl)
  | cons p ps ih =>
    cases ys with
    | nil => exact False.elim (hy.1 rfl)
    | cons q qs =>
      have hxhead : slashByte ∉ p := no_slash_of_splits_head hx
      have hyhead : slashByte ∉ q := no_slash_of_splits_head hy
      obtain ⟨hpreP, htailP⟩ := splits_tail_intercalate hx
      obtain ⟨hpreQ, htailQ⟩ := splits_tail_intercalate hy
      rcases htailP with hpsNil | ⟨r, rs, hpsEq, hbP⟩
      · rcases htailQ with hqsNil | ⟨s, ss, hqsEq, hbQ⟩
        · have hbP' : b = p := by
            have h' := hx.2.2
            simp only [List.intercalate, List.singleton_append] at h'
            exact h'.symm
          have hbQ' : b = q := by
            have h' := hy.2.2
            simp only [List.intercalate, List.singleton_append] at h'
            exact h'.symm
          have hpq : p = q := hbP'.symm.trans hbQ'
          subst p
          subst q
          rw [hpsNil, hqsNil]
        · have hmem : slashByte ∈ b := by
            rw [hbQ]
            exact List.mem_append.mpr (Or.inr (List.mem_cons_self))
          have hbP' : b = p := by
            have h' := hx.2.2
            simp only [List.intercalate, List.singleton_append] at h'
            exact h'.symm
          rw [hbP'] at hmem
          exact False.elim (hxhead hmem)
      · rcases htailQ with hqsNil | ⟨s, ss, hqsEq, hbQ⟩
        · have hmem : slashByte ∈ b := by
            rw [hbP]
            exact List.mem_append.mpr (Or.inr (List.mem_cons_self))
          have hbQ' : b = q := by
            have h' := hy.2.2
            simp only [List.intercalate, List.singleton_append] at h'
            exact h'.symm
          rw [hbQ'] at hmem
          exact False.elim (hyhead hmem)
        · have hpq : p = q := eq_of_prefix_of_slash_at hbP hbQ hxhead hyhead
          subst p
          subst hpsEq
          subst hqsEq
          have hcancel : slashByte :: List.intercalate [slashByte] (r :: rs) =
              slashByte :: List.intercalate [slashByte] (s :: ss) := by
            have h1 : q ++ slashByte :: List.intercalate [slashByte] (r :: rs) =
                q ++ slashByte :: List.intercalate [slashByte] (s :: ss) :=
              hbP.symm.trans hbQ
            exact List.append_cancel_left h1
          injection hcancel with _ hrest
          have hnoR : NoSlashParts (r :: rs) := by
            intro part hpart
            apply hx.2.1 part
            rw [List.mem_cons]; right
            exact hpart
          have hnoS : NoSlashParts (s :: ss) := by
            intro part hpart
            apply hy.2.1 part
            rw [List.mem_cons]; right
            exact hpart
          have hsplitR : Splits (List.intercalate [slashByte] (r :: rs)) (r :: rs) :=
            ⟨List.cons_ne_nil _ _, hnoR, rfl⟩
          have hsplitS : Splits (List.intercalate [slashByte] (r :: rs)) (s :: ss) := by
            refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
            · rw [hrest]; exact hnoS
            · rw [hrest]; rfl
          have htail := ih hsplitR hsplitS
          rw [htail]

-- ---------------------------------------------------------------------------
-- Pattern weight arithmetic, first-error uniqueness and `Pattern.parse`.

private theorem patternWeight_append' (pre : List domain.Atom) (a : domain.Atom) :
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

private theorem weightsOK_append' {pre : List domain.Atom} {a : domain.Atom}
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
    rw [htake, patternWeight_append']
    exact hnew

private theorem patternWeight_nil : PatternWeight [] = 0 := rfl

private theorem weightsOK_nil : PatternWeightsOK [] := by
  intro k hk
  simp at hk
  subst hk
  decide

private theorem variableMeaning_eq_bytes {segment : name.Text} {answer : Answer name.Text} :
    VariableMeaning segment answer ↔ VariableBytesMeaning segment.val answer := by
  cases answer <;> rfl

private theorem segmentStep_append' {segs : List (List Std.U8)}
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

private theorem getElem?_append_singleton_last' {α : Type} (xs : List α) (a : α) :
    (xs ++ [a])[xs.length]? = some a := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem segmentStep_new_literal' {segs : List (List Std.U8)} {atoms : List domain.Atom}
    {segBytes : List Std.U8} {t : name.Text}
    (hseg : segs[atoms.length]? = some segBytes)
    (heven : atoms.length % 2 = 0)
    (hval : t.val = segBytes) (htok : TokenBytes segBytes) :
    SegmentAtomStep segs (atoms ++ [.Literal t]) atoms.length := by
  refine ⟨by simp, segBytes, hseg, Or.inl ⟨heven, t, ?_, hval, htok⟩⟩
  exact getElem?_append_singleton_last' atoms (.Literal t)

private theorem segmentStep_new_id' {segs : List (List Std.U8)} {atoms : List domain.Atom}
    {segBytes : List Std.U8} {v : name.Text}
    (hseg : segs[atoms.length]? = some segBytes)
    (hodd : atoms.length % 2 = 1)
    (hres : VariableBytesMeaning segBytes (.Ok v))
    (hnodup : ∀ j, j < atoms.length → ∀ w, atoms[j]? = some (.Id w) → w ≠ v) :
    SegmentAtomStep segs (atoms ++ [.Id v]) atoms.length := by
  refine ⟨by simp, segBytes, hseg, Or.inr ⟨hodd, v, ?_, hres, ?_⟩⟩
  · exact getElem?_append_singleton_last' atoms (.Id v)
  · intro j hj w hw
    have hlt : j < atoms.length := by omega
    have hjeq : (atoms ++ [.Id v])[j]? = atoms[j]? := List.getElem?_append_left hlt
    rw [hjeq] at hw
    exact hnodup j hj w hw

private theorem duplicate_of_declares' {p : domain.Pattern} {v : name.Text}
    (h : Declares p v) : DuplicateId p.atoms.val v := by
  obtain ⟨a, ha, hatom⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  exact ⟨j, hj, by simpa using hatom⟩

private theorem not_duplicate_of_not_declares' {p : domain.Pattern} {v : name.Text}
    (h : ¬ Declares p v) : ¬ DuplicateId p.atoms.val v := by
  intro hd
  obtain ⟨j, hj, hatom⟩ := hd
  apply h
  exact ⟨p.atoms.val[j]'hj, List.getElem_mem hj, by simpa using hatom⟩

private theorem noDup_getElem?' {atoms : List domain.Atom} {v : name.Text}
    (h : ¬ DuplicateId atoms v) :
    ∀ j, j < atoms.length → ∀ w, atoms[j]? = some (.Id w) → w ≠ v := by
  intro j hj w hw heq
  apply h
  have hget : atoms[j]'hj = domain.Atom.Id w := by
    have h := List.getElem?_eq_getElem hj
    rw [hw] at h
    exact (Option.some.inj h).symm
  exact ⟨j, hj, by rw [hget, heq]⟩

private theorem brace_inner_unique' {segment : name.Text} {a b : List Std.U8}
    (ha : BraceInner segment a) (hb : BraceInner segment b) : a = b := by
  unfold BraceInner at ha hb
  have hcons := ha.symm.trans hb
  injection hcons with _ htail
  exact List.append_cancel_right htail

private theorem variable_bytes_unique {segment : List Std.U8} {a b : Answer name.Text}
    (ha : VariableBytesMeaning segment a) (hb : VariableBytesMeaning segment b) : a = b := by
  cases a with
  | Ok va =>
    obtain ⟨ia, hba, hta, hua, hva⟩ := ha
    cases b with
    | Ok vb =>
      obtain ⟨ib, hbb, _, _, hvb⟩ := hb
      have hsame : ia = ib := braceBytes_unique hba hbb
      subst hsame
      have hvals : va.val = vb.val := hva.trans hvb.symm
      exact congrArg core.result.Result.Ok (Slice.val_inj hvals)
    | Err eb =>
      rcases hb with ⟨_, hno⟩ | ⟨_, inner, hbb, htb, hnb⟩
      · exact False.elim (hno ⟨ia, hba, hta⟩)
      · have hsame : ia = inner := braceBytes_unique hba hbb
        subst hsame
        exact False.elim (hnb hua)
  | Err ea =>
    cases b with
    | Ok vb =>
      obtain ⟨ib, hbb, htb, hub, _⟩ := hb
      rcases ha with ⟨_, hno⟩ | ⟨_, inner, hba, hta, hna⟩
      · exact False.elim (hno ⟨ib, hbb, htb⟩)
      · have hsame : inner = ib := braceBytes_unique hba hbb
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

private theorem segmentAtomStep_injective {segs : List (List Std.U8)}
    {xs ys : List domain.Atom}
    (hx : ∀ i, i < xs.length → SegmentAtomStep segs xs i)
    (hy : ∀ i, i < ys.length → SegmentAtomStep segs ys i)
    {i : Nat} (hxi : i < xs.length) (hyi : i < ys.length) :
    xs[i]'hxi = ys[i]'hyi := by
  obtain ⟨_, segX, hsegX, stepX⟩ := hx i hxi
  obtain ⟨_, segY, hsegY, stepY⟩ := hy i hyi
  have hseg : segX = segY := by
    rw [hsegX] at hsegY
    exact Option.some.inj hsegY
  subst hseg
  have hxsEq : ∃ a, xs[i]? = some a ∧ xs[i]'hxi = a :=
    ⟨xs[i]'hxi, List.getElem?_eq_getElem hxi, rfl⟩
  rcases stepX with ⟨hevenX, tX, htX, hvalX, htokX⟩ | ⟨hoddX, vX, hvX, hresX, hnoX⟩
  · rcases stepY with ⟨hevenY, tY, htY, hvalY, htokY⟩ | ⟨hoddY, vY, hvY, hresY, hnoY⟩
    · have hxval : xs[i]'hxi = domain.Atom.Literal tX := by
        have h1 := List.getElem?_eq_getElem hxi
        rw [htX] at h1
        exact (Option.some.inj h1).symm
      have hyval : ys[i]'hyi = domain.Atom.Literal tY := by
        have h1 := List.getElem?_eq_getElem hyi
        rw [htY] at h1
        exact (Option.some.inj h1).symm
      have hv : domain.Atom.Literal tX = domain.Atom.Literal tY := by
        rw [← hxval, ← hyval]
      injection hv with htval
      subst tY
      rw [hxval, hyval]
    · exact False.elim (by omega)
  · rcases stepY with ⟨hevenY, tY, htY, hvalY, htokY⟩ | ⟨hoddY, vY, hvY, hresY, hnoY⟩
    · exact False.elim (by omega)
    · have hxval : xs[i]'hxi = domain.Atom.Id vX := by
        have h1 := List.getElem?_eq_getElem hxi
        rw [hvX] at h1
        exact (Option.some.inj h1).symm
      have hyval : ys[i]'hyi = domain.Atom.Id vY := by
        have h1 := List.getElem?_eq_getElem hyi
        rw [hvY] at h1
        exact (Option.some.inj h1).symm
      have hv : domain.Atom.Id vX = domain.Atom.Id vY := by
        rw [← hxval, ← hyval]
      injection hv with hvval
      subst vY
      rw [hxval, hyval]

private theorem prefix_valid_determined {segs : List (List Std.U8)}
    {xs ys : List domain.Atom}
    (hx : PatternPrefixValid segs xs) (hy : PatternPrefixValid segs ys)
    (hlen : xs.length = ys.length) : xs = ys := by
  apply List.ext_getElem
  · exact hlen
  · intro i hxi hyi
    exact segmentAtomStep_injective hx.2.2.1 hy.2.2.1 hxi (by omega)

private theorem patternOK_unique {text : name.Text} {p q : domain.Pattern}
    (hp : PatternOK text p) (hq : PatternOK text q) : p = q := by
  obtain ⟨segP, hsplitP, hlenP, _, hstepP, _⟩ := hp
  obtain ⟨segQ, hsplitQ, hlenQ, _, hstepQ, _⟩ := hq
  have hseg : segP = segQ := splits_unique hsplitP hsplitQ
  subst hseg
  have hlen : p.atoms.val.length = q.atoms.val.length := by omega
  have hatoms : p.atoms.val = q.atoms.val := by
    apply List.ext_getElem
    · exact hlen
    · intro i hpi hqi
      exact segmentAtomStep_injective hstepP hstepQ hpi (by omega)
  cases p
  cases q
  simp only [domain.Pattern.mk.injEq]
  exact hatoms

private theorem segmentStep_take {segs : List (List Std.U8)}
    {atoms : List domain.Atom} {k i : Nat}
    (hik : i < k) (h : SegmentAtomStep segs atoms i) :
    SegmentAtomStep segs (atoms.take k) i := by
  obtain ⟨hi, seg, hseg, hstep⟩ := h
  have hikLen : i < (atoms.take k).length := by rw [List.length_take]; omega
  refine ⟨hikLen, seg, ?_, ?_⟩
  · rw [List.getElem?_take_of_lt hik, hseg]
  · rcases hstep with ⟨heven, t, ht, hval, htok⟩ | ⟨hodd, v, hv, hres, hnodup⟩
    · left
      refine ⟨heven, t, ?_, hval, htok⟩
      rw [List.getElem?_take_of_lt hik, ht]
    · right
      refine ⟨hodd, v, ?_, hres, ?_⟩
      · rw [List.getElem?_take_of_lt hik, hv]
      · intro j hj w hw
        have hjk : j < k := by
          rw [List.length_take] at hj
          omega
        rw [List.getElem?_take_of_lt hjk] at hw
        exact hnodup j (by rw [List.length_take] at hj; omega) w hw

private theorem weightsOK_take {atoms : List domain.Atom} (h : PatternWeightsOK atoms)
    {k : Nat} : PatternWeightsOK (atoms.take k) := by
  intro j hj
  have hjLe : j ≤ atoms.length := by
    rw [List.length_take] at hj
    omega
  have htake : (atoms.take k).take j = atoms.take j := by
    rw [List.take_take]
    congr 1
    omega
  rw [htake]
  exact h j hjLe

private theorem prefixTakeValid {segs : List (List Std.U8)} {atoms : List domain.Atom}
    (hlen : atoms.length ≤ segs.length) (hl256 : atoms.length ≤ 256)
    (hsteps : ∀ i, i < atoms.length → SegmentAtomStep segs atoms i)
    (hweights : PatternWeightsOK atoms) {k : Nat} :
    PatternPrefixValid segs (atoms.take k) := by
  refine ⟨by rw [List.length_take]; omega, by rw [List.length_take]; omega, ?_, weightsOK_take hweights⟩
  intro i hi
  have hik : i < k := by
    rw [List.length_take] at hi
    omega
  exact segmentStep_take hik (hsteps i (by rw [List.length_take] at hi; omega))

private theorem take_succ_eq_append_getElem {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]'hi] := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons x xs => simp
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      simp only [List.take_succ_cons, List.getElem_cons_succ]
      rw [ih (by simp at hi; omega)]

private theorem braceBytes_unique {bytes a b : List Std.U8}
    (ha : BraceBytes bytes a) (hb : BraceBytes bytes b) : a = b := by
  unfold BraceBytes at ha hb
  have hcons := ha.symm.trans hb
  injection hcons with _ htail
  exact List.append_cancel_right htail

private theorem refusal_prefix_aligns {text : name.Text} {p : domain.Pattern} {e : descriptor.RegistrationError}
    (hp : PatternOK text p)
    {segs : List (List Std.U8)} {i : Nat} {pre : List domain.Atom}
    (hsplit : Splits text.val segs) (hpre : pre.length = i)
    (hi : i < segs.length) (hpreValid : PatternPrefixValid segs pre) :
    pre = p.atoms.val.take i ∧ i < p.atoms.val.length := by
  obtain ⟨segP, hsplitP, hlenP, hl256P, hstepP, hweightsP⟩ := hp
  have hs := splits_unique hsplitP hsplit
  subst hs
  have hsegLen : p.atoms.val.length = segs.length := by omega
  have hpreLenLe : pre.length ≤ p.atoms.val.length := by omega
  have htakeLen : (p.atoms.val.take i).length = pre.length := by
    rw [hpre, List.length_take]; omega
  have hprefixP : PatternPrefixValid segs (p.atoms.val.take i) :=
    prefixTakeValid hlenP hl256P hstepP hweightsP
  have hpreEq : pre = p.atoms.val.take i := by
    have h := prefix_valid_determined hpreValid hprefixP (by omega)
    exact h
  exact ⟨hpreEq, by omega⟩

private theorem patternOK_not_refusal {text : name.Text} {p : domain.Pattern} {e : descriptor.RegistrationError}
    (hp : PatternOK text p) (hr : PatternRefusal text e) : False := by
  obtain ⟨segP, hsplitP, hlenP, hl256P, hstepP, hweightsP⟩ := hp
  rcases hr with
    ⟨segs, hsplit, hpre, hi, h256, hpreValid⟩ |
    ⟨segs, hsplit, hpre, hi, hlt, hseg, heven, hbad, hpreValid⟩ |
    ⟨segs, hsplit, hpre, hi, hlt, hseg, heven, htok, hbig, hpreValid⟩ |
    ⟨segs, hsplit, hpre, hi, hlt, hseg, hodd, hbad, hpreValid⟩ |
    ⟨segs, hsplit, hpre, hi, hlt, hseg, hodd, hbad, hpreValid⟩ |
    ⟨segs, hsplit, hpre, hi, hlt, hseg, hodd, hok, hdup, hpreValid⟩ |
    ⟨segs, hsplit, hpre, hi, hlt, hseg, hodd, hok, hnodup, hbig, hpreValid⟩
  · -- tooMany
    obtain ⟨_, hiP⟩ := refusal_prefix_aligns hp hsplit hpre hi hpreValid
    omega
  · -- literalToken
    obtain ⟨hpreEq, hiP⟩ := refusal_prefix_aligns hp hsplit hpre hi hpreValid
    have hstepAt := hstepP pre.length hiP
    rw [← hpreEq] at hstepAt
    rcases hstepAt with ⟨heven', t, ht, hval, htok⟩ | ⟨hodd', _, _, _, _⟩
    · rw [heven] at heven'
      have hprev := hpreValid.2.2.1 pre.length (by omega)
      rcases hprev with ⟨heven2, t2, ht2, hval2, htok2⟩ | ⟨hodd2, _, _, _, _⟩
      · -- both literals; token bad contradicts token from hstepAt
        have htEq : t = t2 := by
          have h1 : p.atoms.val[pre.length]? = some (.Literal t) := ht
          have h2 : pre[pre.length]? = some (.Literal t2) := ht2
          rw [List.getElem?_eq_getElem hiP] at h1
          have hlenPre : pre.length < pre.length := by
            -- impossible: hpreValid has length pre.length = i, and pre[pre.length]? is none
            -- use hpre : pre.length = i and List.getElem?_eq_getElem requires < pre.length
            exact absurd hpre (by omega)
          exact False.elim (by omega)
        exact False.elim (by omega)
      · rw [heven] at hodd2; omega
    · rw [heven] at hodd'; omega
  · -- literalLarge
    obtain ⟨hpreEq, hiP⟩ := refusal_prefix_aligns hp hsplit hpre hi hpreValid
    have hstepAt := hstepP pre.length hiP
    rw [← hpreEq] at hstepAt
    rcases hstepAt with ⟨heven', t, ht, hval, htok⟩ | ⟨hodd', _, _, _, _⟩
    · have hget : p.atoms.val[pre.length]'hiP = domain.Atom.Literal t := by
        have hh := List.getElem?_eq_getElem hiP
        rw [ht] at hh
        exact (Option.some.inj hh).symm
      have hweight := hweightsP (pre.length + 1) (by omega)
      have htakeEq : p.atoms.val.take (pre.length + 1) =
          pre ++ [p.atoms.val[pre.length]'hiP] := by
        rw [take_succ_eq_append_getElem hiP, ← hpreEq]
      rw [htakeEq, patternWeight_append'] at hweight
      have hw : atomWeight p.atoms.val[pre.length]'hiP = seg.length := by
        simp [atomWeight, hget, hval]
      rw [hw] at hweight
      omega
    · rw [heven] at hodd'; omega
  · -- idShape
    obtain ⟨hpreEq, hiP⟩ := refusal_prefix_aligns hp hsplit hpre hi hpreValid
    have hstepAt := hstepP pre.length hiP
    rw [← hpreEq] at hstepAt
    rcases hstepAt with ⟨heven', _, _, _, _⟩ | ⟨hodd', v, hv, hres, _⟩
    · rw [hodd] at heven'; omega
    · rw [variableMeaning_eq_bytes] at hres
      rcases hres with ⟨inner, hbrace, htok, hutf, hval⟩
      exact hbad ⟨inner, hbrace, htok⟩
  · -- idUtf8
    obtain ⟨hpreEq, hiP⟩ := refusal_prefix_aligns hp hsplit hpre hi hpreValid
    have hstepAt := hstepP pre.length hiP
    rw [← hpreEq] at hstepAt
    rcases hstepAt with ⟨heven', _, _, _, _⟩ | ⟨hodd', v, hv, hres, _⟩
    · rw [hodd] at heven'; omega
    · rw [variableMeaning_eq_bytes] at hres
      rcases hres with ⟨inner, hbrace, htok, hutf, hval⟩
      obtain ⟨inner2, hbrace2, htok2, hnotUtf⟩ := hbad
      have hsame := braceBytes_unique hbrace2 hbrace
      subst hsame
      exact hnotUtf hutf
  · -- idDuplicate
    obtain ⟨hpreEq, hiP⟩ := refusal_prefix_aligns hp hsplit hpre hi hpreValid
    have hstepAt := hstepP pre.length hiP
    rw [← hpreEq] at hstepAt
    rcases hstepAt with ⟨heven', _, _, _, _⟩ | ⟨hodd', v', hv', hres, hnodup⟩
    · rw [hodd] at heven'; omega
    · rw [variableMeaning_eq_bytes] at hres
      have hres' : VariableBytesMeaning seg (.Ok v) := by simpa using hok
      have hsame := variable_bytes_unique hres hres'
      injection hsame with hvEq
      subst hvEq
      obtain ⟨j, hj, hjam⟩ := hdup
      have hj' : j < pre.length := hj
      rw [hpreEq] at hj'
      have hjTake : j < (p.atoms.val.take pre.length).length := by
        rw [List.length_take]; exact hj'
      have htakeGet : (p.atoms.val.take pre.length)[j]'hjTake = domain.Atom.Id v := by
        have h := hjam
        -- hjam is in terms of vector indexing on pre
        have hq : pre[j]? = some (domain.Atom.Id v) := by
          have := List.getElem?_eq_getElem hj
          rw [hjam] at this
          exact this
        rw [hpreEq, List.getElem?_take_of_lt (by rw [hpreEq] at hj'; exact hj')] at hq
        have hlen := List.length_take (l := p.atoms.val) (n := pre.length)
        have hjAtoms : j < p.atoms.val.length := by
          rw [← hpreEq] at hj'
          rw [List.length_take] at hj'
          omega
        rw [List.getElem?_eq_getElem hjTake] at hq
        exact Option.some.inj hq
      have hjAtoms : j < p.atoms.val.length := by
        rw [List.length_take] at hjTake; omega
      have htakeEq : p.atoms.val[j]'hjAtoms = domain.Atom.Id v := by
        have := htakeGet
        rw [List.getElem_take] at this
        exact this
      have hmemSome : p.atoms.val[j]? = some (domain.Atom.Id v) := by
        rw [List.getElem?_eq_getElem hjAtoms]
        exact congrArg some htakeEq
      exact hnodup j hjAtoms v hmemSome rfl
  · -- idLarge
    obtain ⟨hpreEq, hiP⟩ := refusal_prefix_aligns hp hsplit hpre hi hpreValid
    have hstepAt := hstepP pre.length hiP
    rw [← hpreEq] at hstepAt
    rcases hstepAt with ⟨heven', _, _, _, _⟩ | ⟨hodd', v, hv, hres, _⟩
    · rw [hodd] at heven'; omega
    · have hget : p.atoms.val[pre.length]'hiP = domain.Atom.Id v := by
        have hh := List.getElem?_eq_getElem hiP
        rw [hv] at hh
        exact (Option.some.inj hh).symm
      have hweight := hweightsP (pre.length + 1) (by omega)
      have htakeEq : p.atoms.val.take (pre.length + 1) =
          pre ++ [p.atoms.val[pre.length]'hiP] := by
        rw [take_succ_eq_append_getElem hiP, ← hpreEq]
      rw [htakeEq, patternWeight_append'] at hweight
      have hw : atomWeight p.atoms.val[pre.length]'hiP = 1 := by simp [atomWeight, hget]
      rw [hw] at hweight
      omega

end AuthzProof.CatalogRegisterResourceExact
