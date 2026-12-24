module
public import AuthzProof.Hierarchy
public import AuthzProof.Prefix

/-! Pattern geometry (§§3.3–3.6 and §4.2, rule 6). The structural laws
range over all translated values; open-domain laws distinguish valid
identifier spellings from arbitrary in-memory segment values. -/
@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter
namespace AuthzProof.Hierarchy

set_option maxRecDepth 8192

private theorem pathBytes_map_octets (xs : List Str) :
    PathBytes (xs.map NameFields.octets) =
      (xs.map (fun s => s.bytes.val.length)).sum +
        if xs.isEmpty then 0 else xs.length - 1 := by
  unfold PathBytes
  simp only [List.map_map, List.length_map, List.isEmpty_map, Function.comp_def, NameFields.octets]

private theorem pathBytes_concat (pref rest : List Str) :
    PathBytes ((pref ++ rest).map NameFields.octets) =
      PathBytes (pref.map NameFields.octets) + PathBytes (rest.map NameFields.octets) +
        (if pref.isEmpty ∨ rest.isEmpty then 0 else 1) := by
  rw [List.map_append, PathBytes_append]
  simp [List.isEmpty_map]

private theorem pathBytes_append_one (pref : List Str) (seg : Str) :
    PathBytes ((pref ++ [seg]).map NameFields.octets) =
      PathBytes (pref.map NameFields.octets) +
        (if pref.isEmpty then 0 else 1) + seg.bytes.val.length := by
  rw [List.map_append, List.map_singleton, PathBytes_append_singleton]
  simp [NameFields.octets, List.isEmpty_map]

private theorem pathBytes_head (seg : Str) (tail : List Str) :
    seg.bytes.val.length ≤ PathBytes ((seg :: tail).map NameFields.octets) := by
  unfold PathBytes
  rcases tail with _ | ⟨t, ts⟩ <;> simp [NameFields.octets] <;> omega

private theorem pathBytes_nonneg (xs : List Str) :
    0 ≤ PathBytes (xs.map NameFields.octets) := Nat.zero_le _

private theorem spelled_loop_runs (slice : Slice Str) (pref rest : List Str)
    (rep : slice.val = pref ++ rest)
    (i : Std.Usize) (ipref : i.val = pref.length)
    (length : Std.Usize) (inv : length.val = PathBytes (pref.map NameFields.octets))
    (small : length.val ≤ 65536) :
    ∃ n r, n ≤ rest.length + 1 ∧
      Runs (fun (l, j) => domain.spelled_length_loop.body slice l j)
        (length, i) n (.ok r) ∧
      r.val = if PathBytes (slice.val.map NameFields.octets) ≤ 65536
              then PathBytes (slice.val.map NameFields.octets) else 65537 := by
  induction rest generalizing pref i length with
  | nil =>
    have hslice : slice.val = pref := by simpa using rep
    have notlt : ¬ i < Slice.len slice := by
      change ¬ i.val < (Slice.len slice).val
      rw [Slice.len_val, hslice, ← ipref]
      exact Nat.lt_irrefl i.val
    have body : domain.spelled_length_loop.body slice length i = .ok (.done length) := by
      simp only [domain.spelled_length_loop.body, notlt, ite_false]
    have value : length.val = PathBytes (slice.val.map NameFields.octets) := by
      rw [hslice, inv]
    have cond : PathBytes (slice.val.map NameFields.octets) ≤ 65536 := by omega
    refine ⟨1, length, Nat.le_refl _, .done body, ?_⟩
    rw [ite_eq_left cond]
    exact value
  | cons seg tail ih =>
    have hi : i.val < slice.val.length := by
      rw [rep, ipref]
      simp
    have test : i < Slice.len slice := by
      change i.val < (Slice.len slice).val
      rw [Slice.len_val]
      exact hi
    have segval : slice.val[i.val] = seg := by
      simp [rep, ipref]
    have index : Slice.index_usize slice i = .ok seg := by
      rw [Slice.index_usize_of_lt slice i hi, segval]
    have partEq : alloc.string.String.len seg = .ok seg.bytes.len := rfl
    have partVal : seg.bytes.len.val = seg.bytes.val.length := Slice.len_val seg.bytes
    have ibound := i.bound
    have slicebound := slice.bound
    have segbound := seg.bytes.bound
    have sizeLarge : 65536 < UScalarTy.Usize.size := by decide
    by_cases iz : i.val = 0
    · have zero : i = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj iz
      have hpref : pref = [] := List.length_eq_zero_iff.mp (by omega)
      have len0 : length.val = 0 := by
        rw [inv, hpref]
        simp [PathBytes]
      have bne_false : (i != (⟨0, by decide⟩ : Std.Usize)) = false := by
        rw [bne_eq_false_iff_eq]
        exact zero
      let rem0 : Std.Usize := ⟨65536, by decide⟩
      have sub0 : (⟨65536, by decide⟩ : Std.Usize) - length = Result.ok rem0 := by
        apply UScalar.sub_eq_ok_iff.mpr
        dsimp [rem0]
        omega
      by_cases too : seg.bytes.val.length > 65536
      · have body : domain.spelled_length_loop.body slice length i =
            .ok (.done (⟨65537, by decide⟩ : Std.Usize)) := by
          simp only [domain.spelled_length_loop.body, test, ite_true, bne_false,
            Bool.false_eq_true, ite_false, bind_ok, index, partEq, sub0]
          have cmp : seg.bytes.len > rem0 := by
            change seg.bytes.len.val > rem0.val
            rw [partVal]
            simpa [rem0] using too
          simp [cmp]
        have over : ¬ PathBytes (slice.val.map NameFields.octets) ≤ 65536 := by
          have head := pathBytes_head seg tail
          have eq : PathBytes (slice.val.map NameFields.octets) =
              PathBytes ((seg :: tail).map NameFields.octets) := by
            rw [rep, hpref]; simp
          rw [eq]
          omega
        refine ⟨1, ⟨65537, by decide⟩, by simp, .done body, ?_⟩
        rw [ite_eq_right over]
      · have too' : seg.bytes.val.length ≤ 65536 := Nat.le_of_not_gt too
        let l1 : Std.Usize := ⟨seg.bytes.val.length, by omega⟩
        have add0 : length + seg.bytes.len = Result.ok l1 := by
          apply UScalar.add_eq_ok_iff.mpr
          dsimp [l1]
          omega
        let j : Std.Usize := ⟨i.val + 1, by omega⟩
        have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
          UScalar.add_eq_ok_iff.mpr rfl
        have body : domain.spelled_length_loop.body slice length i =
            .ok (.cont (l1, j)) := by
          simp only [domain.spelled_length_loop.body, test, ite_true, bne_false,
            Bool.false_eq_true, ite_false, bind_ok, index, partEq, sub0]
          have cmp : ¬ (seg.bytes.len > rem0) := by
            change ¬ seg.bytes.len.val > rem0.val
            rw [partVal]
            simpa [rem0] using too'
          simp only [cmp, ite_false, add0, inc]
          rfl
        have rep' : slice.val = ([] ++ [seg]) ++ tail := by
          rw [rep, hpref]; simp
        have ipref' : j.val = ([seg] : List Str).length := by
          simp [j, hpref, ipref]
        have inv' : l1.val = PathBytes (([seg] : List Str).map NameFields.octets) := by
          dsimp [l1]
          have hstep := pathBytes_append_one [] seg
          simp [PathBytes, NameFields.octets]
        have small' : l1.val ≤ 65536 := by
          dsimp [l1]
          omega
        obtain ⟨n, r, bound, run, result⟩ := ih (pref := [seg]) (i := j) (length := l1)
          rep' ipref' inv' small'
        refine ⟨n + 1, r, by simp at bound ⊢; omega, .cont body run, result⟩
    · have ine : i ≠ (⟨0, by decide⟩ : Std.Usize) := by
        intro eq
        exact iz (congrArg UScalar.val eq)
      have bne_true : (i != (⟨0, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr ine
      have prefNonempty : ¬ pref.isEmpty := by
        intro emp
        have : pref = [] := List.isEmpty_iff.mp emp
        have : pref.length = 0 := by simp [this]
        omega
      have le65536 : length.val ≤ 65536 := small
      by_cases big : length.val ≥ 65536
      · have eqlen : length.val = 65536 := by omega
        have body : domain.spelled_length_loop.body slice length i =
            .ok (.done (⟨65537, by decide⟩ : Std.Usize)) := by
          simp only [domain.spelled_length_loop.body, test, ite_true, bne_true, ite_true]
          have cmp : length ≥ (⟨65536, by decide⟩ : Std.Usize) := by
            change (⟨65536, by decide⟩ : Std.Usize).val ≤ length.val
            exact big
          simp [cmp]
        have expand := pathBytes_concat pref (seg :: tail)
        have over : ¬ PathBytes (slice.val.map NameFields.octets) ≤ 65536 := by
          have hslice : slice.val = pref ++ (seg :: tail) := by simpa using rep
          rw [hslice, expand]
          have pre : 0 < PathBytes (pref.map NameFields.octets) := by omega
          have sep : (if pref.isEmpty ∨ (seg :: tail).isEmpty then 0 else 1) = 1 := by simp [prefNonempty]
          rw [sep]
          omega
        refine ⟨1, ⟨65537, by decide⟩, by simp, .done body, ?_⟩
        rw [ite_eq_right over]
      · have below : length.val < 65536 := by omega
        let l1 : Std.Usize := ⟨length.val + 1, by omega⟩
        have add1 : length + (⟨1, by decide⟩ : Std.Usize) = Result.ok l1 :=
          UScalar.add_eq_ok_iff.mpr rfl
        let rem : Std.Usize := ⟨65536 - l1.val, by omega⟩
        have l1val : l1.val = length.val + 1 := rfl
        have sub1 : (⟨65536, by decide⟩ : Std.Usize) - l1 = Result.ok rem := by
          apply UScalar.sub_eq_ok_iff.mpr
          dsimp [rem]
          omega
        by_cases too : seg.bytes.val.length > 65536 - l1.val
        · have body : domain.spelled_length_loop.body slice length i =
              .ok (.done (⟨65537, by decide⟩ : Std.Usize)) := by
            simp only [domain.spelled_length_loop.body, test, ite_true, bne_true, ite_true]
            have cmp : ¬ (length ≥ (⟨65536, by decide⟩ : Std.Usize)) := by
              change ¬ (⟨65536, by decide⟩ : Std.Usize).val ≤ length.val
              omega
            simp only [cmp, ite_false, bind_ok, add1, index, partEq, sub1]
            have more : seg.bytes.len > rem := by
              change seg.bytes.len.val > rem.val
              rw [partVal]
              simpa [rem, l1val] using too
            simp [more]
          have expand := pathBytes_concat pref (seg :: tail)
          have over : ¬ PathBytes (slice.val.map NameFields.octets) ≤ 65536 := by
            have hslice : slice.val = pref ++ (seg :: tail) := by simpa using rep
            rw [hslice, expand]
            have sep : (if pref.isEmpty ∨ (seg :: tail).isEmpty then 0 else 1) = 1 := by
              simp [prefNonempty]
            have head := pathBytes_head seg tail
            rw [sep, ← inv]
            have l1value : l1.val = length.val + 1 := rfl
            omega
          refine ⟨1, ⟨65537, by decide⟩, by simp, .done body, ?_⟩
          rw [ite_eq_right over]
        · have too' : seg.bytes.val.length ≤ 65536 - l1.val := Nat.le_of_not_gt too
          let l2 : Std.Usize := ⟨l1.val + seg.bytes.val.length, by omega⟩
          have add2 : l1 + seg.bytes.len = Result.ok l2 := by
            apply UScalar.add_eq_ok_iff.mpr
            dsimp [l2]
            rw [partVal]
          let j : Std.Usize := ⟨i.val + 1, by omega⟩
          have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
            UScalar.add_eq_ok_iff.mpr rfl
          have body : domain.spelled_length_loop.body slice length i =
              .ok (.cont (l2, j)) := by
            have notBig : ¬ (length ≥ (⟨65536, by decide⟩ : Std.Usize)) := by
              change ¬ (⟨65536, by decide⟩ : Std.Usize).val ≤ length.val
              omega
            simp only [domain.spelled_length_loop.body, test, ite_true, bne_true, ite_true,
              notBig, ite_false, bind_ok, add1, index, partEq, sub1]
            have cmp : ¬ (seg.bytes.len > rem) := by
              change ¬ seg.bytes.len.val > rem.val
              rw [partVal]
              simpa [rem, l1val] using too
            simp only [cmp, ite_false, add2, inc]
            rfl
          have prefStep : pref ++ seg :: tail = (pref ++ [seg]) ++ tail := by simp
          have rep' : slice.val = (pref ++ [seg]) ++ tail := by
            rw [rep, prefStep]
          have ipref' : j.val = (pref ++ [seg]).length := by
            simp [j, ipref]
          have inv' : l2.val = PathBytes ((pref ++ [seg]).map NameFields.octets) := by
            dsimp [l2]
            have sep1 : (if pref.isEmpty then 0 else 1) = 1 := by simp [prefNonempty]
            have l1value : l1.val = length.val + 1 := rfl
            rw [pathBytes_append_one, sep1, l1value, inv]
          have small' : l2.val ≤ 65536 := by
            dsimp [l2]
            omega
          obtain ⟨n, r, bound, run, result⟩ := ih (pref := pref ++ [seg]) (i := j) (length := l2)
            rep' ipref' inv' small'
          refine ⟨n + 1, r, by simp at bound ⊢; omega, .cont body run, result⟩

/-- `spelled_length` returns the segment spelling length when it fits the
    65,536-byte limit, and 65,537 just above it. -/
theorem spelled_length_spec (scope : name.Name) :
    ∃ r : Std.Usize, domain.spelled_length scope = .ok r ∧
      r.val = if PathBytes (scope.segments.val.map NameFields.octets) ≤ 65536
              then PathBytes (scope.segments.val.map NameFields.octets) else 65537 := by
  obtain ⟨n, r, bound, run, result⟩ := spelled_loop_runs scope.segments [] scope.segments.val
    (by simp) (⟨0, by decide⟩) (by simp) (⟨0, by decide⟩) (by simp [PathBytes])
    (by decide)
  have steps : n ≤ LoopBound.steps ((⟨0, by decide⟩ : Std.Usize), (⟨0, by decide⟩ : Std.Usize)) := by
    have hb := scope.segments.bound
    simp only [LoopBound.steps]
    omega
  have exec : domain.spelled_length_loop scope.segments (⟨0, by decide⟩) (⟨0, by decide⟩) =
      .ok r := run.iterate_eq steps
  have h1 : domain.spelled_length scope = .ok r := by
    unfold domain.spelled_length
    rw [nameSegments, bind_ok]
    exact exec
  refine ⟨r, h1, ?_⟩
  exact result


/-- The prefix condition after index `start`: every fixed atom agrees with
    the scope segment at that position. -/
private def PrefixFrom (p : domain.Pattern) (scope : name.Name) (start : Nat) : Prop :=
  ∀ i (_ : start ≤ i) (_ : i < scope.segments.val.length) (value),
    scope.segments.val[i]? = some value →
    ∀ text, p.atoms.val[i]? = some (.Literal text) → text = value

private theorem prefixFrom_zero {p : domain.Pattern} {s : name.Name} :
    PrefixCompatible p s ↔ s.segments.val.length ≤ p.atoms.val.length ∧ PrefixFrom p s 0 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro i _ hiS value sat text pat
    obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp sat
    obtain ⟨_, hpat⟩ := List.getElem?_eq_some_iff.mp pat
    have hiP : i < p.atoms.val.length := Nat.lt_of_lt_of_le hiS h.1
    have got := h.2 i hiS hiP text hpat
    rw [hval] at got
    exact got
  · rintro ⟨le, pref⟩
    refine ⟨le, ?_⟩
    intro i hiS hiP text eq
    have sat : s.segments.val[i]? = some s.segments.val[i] := List.getElem?_eq_getElem hiS
    have pat : p.atoms.val[i]? = some (.Literal text) := by
      rw [List.getElem?_eq_getElem hiP, eq]
    exact pref i (Nat.zero_le _) hiS _ sat text pat

private theorem prefix_loop_runs (p : domain.Pattern) (scope : name.Name)
    (le : scope.segments.val.length ≤ p.atoms.val.length) :
    ∀ (remaining : Nat) (i : Std.Usize),
      i.val + remaining = scope.segments.val.length →
    ∃ n b, n ≤ remaining + 1 ∧
      Runs (fun j => domain.Pattern.prefix_compatible_loop.body p.atoms scope j)
        i n (.ok b) ∧
      (b = true ↔ PrefixFrom p scope i.val) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i hrem
    have stop : ¬ i < Slice.len scope.segments := by
      change ¬ i.val < (Slice.len scope.segments).val
      rw [Slice.len_val]
      omega
    have body : domain.Pattern.prefix_compatible_loop.body p.atoms scope i = .ok (.done true) := by
      unfold domain.Pattern.prefix_compatible_loop.body
      simp only [nameSegments, bind_ok, stop, ite_false]
    refine ⟨1, true, Nat.le_refl _, .done body, ?_⟩
    constructor
    · intro _ k ge lt value sat text pat
      omega
    · intro _; rfl
  | succ remaining ih =>
    intro i hrem
    have hiS : i.val < scope.segments.val.length := by omega
    have hiP : i.val < p.atoms.val.length := Nat.lt_of_lt_of_le hiS le
    have test : i < Slice.len scope.segments := by
      change i.val < (Slice.len scope.segments).val
      rw [Slice.len_val]
      exact hiS
    have jRoom : i.val + 1 < UScalarTy.Usize.size := by
      have := p.atoms.bound
      omega
    let j : Std.Usize := ⟨i.val + 1, jRoom⟩
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_eq_ok_iff.mpr rfl
    have idxP : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        p.atoms i = .ok p.atoms.val[i.val] := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
        Slice.index_usize_of_lt _ _ hiP]
    have idxScope : Slice.index_usize scope.segments i = .ok scope.segments.val[i.val] :=
      Slice.index_usize_of_lt _ _ hiS
    have hrem' : j.val + remaining = scope.segments.val.length := by dsimp [j]; omega
    cases atom : p.atoms.val[i.val] with
    | Id label =>
      have body : domain.Pattern.prefix_compatible_loop.body p.atoms scope i =
          .ok (.cont j) := by
        unfold domain.Pattern.prefix_compatible_loop.body
        simp only [nameSegments, bind_ok, test, ite_true, idxP, atom, inc]
      obtain ⟨n, b, bound, run, meaning⟩ := ih j hrem'
      refine ⟨n + 1, b, by simp at bound ⊢; omega, .cont body run, ?_⟩
      rw [meaning]
      constructor
      · intro rest k ge lt value sat text pat
        rcases Nat.eq_or_lt_of_le ge with rfl | more
        · rw [List.getElem?_eq_getElem hiP, atom] at pat
          cases pat
        · exact rest k (by dsimp [j] at rest; omega) lt value sat text pat
      · intro all k ge lt value sat text pat
        exact all k (by omega) lt value sat text pat
    | Literal text =>
      have ne := stringNe text scope.segments.val[i.val]
      by_cases same : text = scope.segments.val[i.val]
      · have neFalse : (core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString
            text scope.segments.val[i.val]) = .ok false := by
          rw [stringNe]
          simp [same]
        have body : domain.Pattern.prefix_compatible_loop.body p.atoms scope i =
            .ok (.cont j) := by
          unfold domain.Pattern.prefix_compatible_loop.body
          simp only [nameSegments, bind_ok, test, ite_true, idxP, idxScope, atom, neFalse,
            Bool.false_eq_true, ite_false, inc]
        obtain ⟨n, b, bound, run, meaning⟩ := ih j hrem'
        refine ⟨n + 1, b, by simp at bound ⊢; omega, .cont body run, ?_⟩
        rw [meaning]
        constructor
        · intro rest k ge lt value sat text' pat
          rcases Nat.eq_or_lt_of_le ge with eq | more
          · subst k
            obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp sat
            rw [List.getElem?_eq_getElem hiP, atom] at pat
            simp only [domain.Atom.Literal.injEq, Option.some.injEq] at pat
            exact pat.symm.trans (same.trans hval)
          · exact rest k (by dsimp [j] at rest; omega) lt value sat text' pat
        · intro all k ge lt value sat text' pat
          exact all k (by omega) lt value sat text' pat
      · have neTrue : (core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString
            text scope.segments.val[i.val]) = .ok true := by
          rw [stringNe]
          simp [same]
        have body : domain.Pattern.prefix_compatible_loop.body p.atoms scope i =
            .ok (.done false) := by
          unfold domain.Pattern.prefix_compatible_loop.body
          simp only [nameSegments, bind_ok, test, ite_true, idxP, idxScope, atom, neTrue, ite_true]
        refine ⟨1, false, by simp, .done body, ?_⟩
        constructor
        · intro impossible; cases impossible
        · intro all
          have textVal : scope.segments.val[i.val]? = some scope.segments.val[i.val] :=
            List.getElem?_eq_getElem hiS
          have patVal : p.atoms.val[i.val]? = some (.Literal text) := by
            rw [List.getElem?_eq_getElem hiP, atom]
          exact (same (all i.val (Nat.le_refl _) hiS _ textVal text patVal)).elim

theorem pattern_prefix_compatible (p : domain.Pattern) (scope : name.Name) :
    ∃ b, domain.Pattern.prefix_compatible p scope = .ok b ∧
      (b = true ↔ PrefixCompatible p scope) := by
  have cmp : Slice.len scope.segments > alloc.vec.Vec.len p.atoms ↔
      scope.segments.val.length > p.atoms.val.length := by
    change (Slice.len scope.segments).val > (alloc.vec.Vec.len p.atoms).val ↔ _
    rw [Slice.len_val, alloc.vec.Vec.len_val]
  by_cases long : scope.segments.val.length > p.atoms.val.length
  · have noCompat : ¬ PrefixCompatible p scope := fun h => Nat.not_le_of_gt long h.1
    refine ⟨false, ?_, iff_of_false Bool.noConfusion noCompat⟩
    unfold domain.Pattern.prefix_compatible
    simp only [nameSegments, bind_ok, cmp.mpr long, ite_true]
  · have le : scope.segments.val.length ≤ p.atoms.val.length := Nat.le_of_not_gt long
    obtain ⟨n, b, bound, run, meaning⟩ := prefix_loop_runs p scope le
      scope.segments.val.length (⟨0, by decide⟩) (by simp)
    have loopEq : domain.Pattern.prefix_compatible_loop p.atoms scope (⟨0, by decide⟩) =
        .ok b := by
      apply run.iterate_eq
      have zeroVal : (⟨0, by decide⟩ : Std.Usize).val = 0 := rfl
      change n ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val
      rw [zeroVal]
      have hlen := p.atoms.bound
      omega
    refine ⟨b, ?_, ?_⟩
    · unfold domain.Pattern.prefix_compatible
      have notLong : ¬ (Slice.len scope.segments > alloc.vec.Vec.len p.atoms) :=
        fun h => long (cmp.mp h)
      simp only [nameSegments, bind_ok, notLong, ite_false]
      exact loopEq
    · have at0 : (⟨0, by decide⟩ : Std.Usize).val = 0 := rfl
      rw [meaning, at0]
      constructor
      · intro h
        exact (prefixFrom_zero (p := p) (s := scope)).mpr ⟨le, h⟩
      · intro h
        exact ((prefixFrom_zero (p := p) (s := scope)).mp h).2

private theorem atom_need (a : domain.Atom) :
    ∃ n : Std.Usize,
      (match a with
       | .Literal value => alloc.string.String.len value
       | .Id _ => Result.ok (⟨1, by decide⟩ : Std.Usize)) = .ok n ∧
      n.val = AtomWidth a := by
  cases a with
  | Literal value =>
    refine ⟨value.bytes.len, rfl, ?_⟩
    exact Slice.len_val value.bytes
  | Id _ => exact ⟨⟨1, by decide⟩, rfl, rfl⟩

private theorem reaches_loop_runs (atoms : Slice domain.Atom) (rest : List domain.Atom)
    (i : Std.Usize) (remaining : Std.Usize)
    (drop : atoms.val.drop i.val = rest) :
    ∃ n b, n ≤ rest.length + 1 ∧
      Runs (fun (r, j) => domain.Pattern.reaches_loop.body atoms r j)
        (remaining, i) n (.ok b) ∧
      (b = true ↔ CompletionCost atoms.val i.val ≤ remaining.val) := by
  induction rest generalizing i remaining with
  | nil =>
    have hnot : ¬ i < alloc.vec.Vec.len atoms := by
      change ¬ i.val < (alloc.vec.Vec.len atoms).val
      rw [alloc.vec.Vec.len_val]
      intro lt
      have hlen := congrArg List.length drop
      rw [List.length_drop] at hlen
      simp at hlen
      omega
    have body : domain.Pattern.reaches_loop.body atoms remaining i = .ok (.done true) := by
      unfold domain.Pattern.reaches_loop.body
      simp only [hnot, ite_false]
    have cost0 : CompletionCost atoms.val i.val = 0 := by
      unfold CompletionCost
      rw [drop]
      simp only [List.map_nil, List.sum_nil, Nat.zero_add]
      have geLen : atoms.val.length ≤ i.val := List.drop_eq_nil_iff.mp drop
      by_cases z : i.val = 0
      · rw [ite_eq_left z]; omega
      · rw [ite_eq_right z]; omega
    refine ⟨1, true, Nat.le_refl _, .done body, ?_⟩
    constructor
    · intro _; rw [cost0]; omega
    · intro _; rfl
  | cons a tail ih =>
    have hi : i.val < atoms.val.length := by
      have hlen := congrArg List.length drop
      rw [List.length_drop] at hlen
      simp at hlen
      omega
    have rbound := remaining.bound
    have ibound := i.bound
    have abound := atoms.bound
    have consEq := List.drop_eq_getElem_cons hi
    rw [drop] at consEq
    obtain ⟨headEq, tailEq⟩ := List.cons.inj consEq
    have atomAt : atoms.val[i.val] = a := headEq.symm
    have tailDrop : atoms.val.drop (i.val + 1) = tail := tailEq.symm
    have test : i < alloc.vec.Vec.len atoms := by
      change i.val < (alloc.vec.Vec.len atoms).val
      rw [alloc.vec.Vec.len_val]
      exact hi
    have jRoom : i.val + 1 < UScalarTy.Usize.size := by
      have := atoms.bound
      omega
    let j : Std.Usize := ⟨i.val + 1, jRoom⟩
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_eq_ok_iff.mpr rfl
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        atoms i = .ok a := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
        Slice.index_usize_of_lt _ _ hi]
      exact congrArg Result.ok atomAt
    obtain ⟨needU, needEq, needVal⟩ := atom_need a
    have tailDrop' : atoms.val.drop j.val = tail := by simpa [j] using tailDrop
    have stepCost := CompletionCost_step (atoms := atoms.val) (i := i.val) hi
    rw [atomAt] at stepCost
    by_cases iz : i.val = 0
    · have zero : i = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj iz
      have bne_false : (i != (⟨0, by decide⟩ : Std.Usize)) = false := by
        rw [bne_eq_false_iff_eq]; exact zero
      by_cases too : needU > remaining
      · have body : domain.Pattern.reaches_loop.body atoms remaining i =
            .ok (.done false) := by
          unfold domain.Pattern.reaches_loop.body
          simp only [test, ite_true, bne_false, Bool.false_eq_true, ite_false, bind_ok, idx]
          cases a with
          | Literal value =>
              simp only [needEq, bind_ok, too, ite_true]
          | Id label =>
              have hn : (⟨1, by decide⟩ : Std.Usize) = needU := Result.ok.inj needEq
              have htoo : (⟨1, by decide⟩ : Std.Usize) > remaining := by rw [hn]; exact too
              simp only [htoo, ite_true]
        refine ⟨1, false, by simp, .done body, ?_⟩
        constructor
        · intro h; cases h
        · intro hcost
          have needBig : needU.val > remaining.val := too
          rw [stepCost] at hcost
          rw [ite_eq_left iz, Nat.zero_add] at hcost
          rw [← needVal] at hcost
          omega
      · have leNeed : needU.val ≤ remaining.val := Nat.le_of_not_gt too
        let r1 : Std.Usize := ⟨remaining.val - needU.val, by omega⟩
        have r1bound := r1.bound
        have sub : remaining - needU = Result.ok r1 := by
          apply UScalar.sub_eq_ok_iff.mpr
          dsimp [r1]
          omega
        have body : domain.Pattern.reaches_loop.body atoms remaining i =
            .ok (.cont (r1, j)) := by
          unfold domain.Pattern.reaches_loop.body
          simp only [test, ite_true, bne_false, Bool.false_eq_true, ite_false, bind_ok, idx]
          cases a with
          | Literal value =>
              simp only [needEq, bind_ok, too, ite_false, sub, inc]
          | Id label =>
              have hn : (⟨1, by decide⟩ : Std.Usize) = needU := Result.ok.inj needEq
              have htoo : ¬ (⟨1, by decide⟩ : Std.Usize) > remaining := by
                rw [hn]; exact too
              rw [ite_eq_right htoo]
              have subOne : remaining - (⟨1, by decide⟩ : Std.Usize) = Result.ok r1 := by
                rw [hn]; exact sub
              simp only [bind_ok, subOne, inc]
        obtain ⟨n, b, bound, run, meaning⟩ := ih j r1 tailDrop'
        refine ⟨n + 1, b, by simp at bound ⊢; omega, .cont body run, ?_⟩
        rw [meaning]
        have jVal : j.val = i.val + 1 := rfl
        rw [stepCost, ite_eq_left iz, Nat.zero_add, ← needVal]
        have r1Val : r1.val = remaining.val - needU.val := rfl
        rw [jVal, r1Val]
        omega
    · have bne_true : (i != (⟨0, by decide⟩ : Std.Usize)) = true := by
        rw [bne_iff_ne]
        intro eq
        exact iz (congrArg UScalar.val eq)
      by_cases rz : remaining.val = 0
      · have remEq : remaining = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj rz
        have body : domain.Pattern.reaches_loop.body atoms remaining i =
            .ok (.done false) := by
          unfold domain.Pattern.reaches_loop.body
          simp only [test, ite_true, bne_true, ite_true, remEq, ite_true]
        refine ⟨1, false, by simp, .done body, ?_⟩
        constructor
        · intro h; cases h
        · intro hcost
          rw [stepCost, ite_eq_right iz] at hcost
          omega
      · have pos : 1 ≤ remaining.val := by omega
        let r1 : Std.Usize := ⟨remaining.val - 1, by omega⟩
        have r1bound := r1.bound
        have sub1 : remaining - (⟨1, by decide⟩ : Std.Usize) = Result.ok r1 := by
          apply UScalar.sub_eq_ok_iff.mpr
          dsimp [r1]
          omega
        have remZero : remaining ≠ (⟨0, by decide⟩ : Std.Usize) := fun eq =>
          rz (congrArg UScalar.val eq)
        by_cases too : needU > r1
        · have body : domain.Pattern.reaches_loop.body atoms remaining i =
              .ok (.done false) := by
            unfold domain.Pattern.reaches_loop.body
            simp only [test, ite_true, bne_true, ite_true, remZero, ite_false, bind_ok,
              sub1, idx]
            cases a with
            | Literal value =>
                simp only [needEq, bind_ok, too, ite_true]
            | Id label =>
                have hn : (⟨1, by decide⟩ : Std.Usize) = needU := Result.ok.inj needEq
                have htoo : (⟨1, by decide⟩ : Std.Usize) > r1 := by rw [hn]; exact too
                simp only [htoo, ite_true]
          refine ⟨1, false, by simp, .done body, ?_⟩
          constructor
          · intro h; cases h
          · intro hcost
            have big : needU.val > r1.val := too
            rw [stepCost, ite_eq_right iz] at hcost
            have r1v : r1.val = remaining.val - 1 := rfl
            rw [← needVal] at hcost
            omega
        · have leNeed : needU.val ≤ r1.val := Nat.le_of_not_gt too
          let r2 : Std.Usize := ⟨r1.val - needU.val, by omega⟩
          have r2bound := r2.bound
          have sub2 : r1 - needU = Result.ok r2 := by
            apply UScalar.sub_eq_ok_iff.mpr
            dsimp [r2]
            omega
          have body : domain.Pattern.reaches_loop.body atoms remaining i =
              .ok (.cont (r2, j)) := by
            unfold domain.Pattern.reaches_loop.body
            simp only [test, ite_true, bne_true, ite_true, remZero, ite_false, bind_ok,
              sub1, idx]
            cases a with
            | Literal value =>
                simp only [needEq, bind_ok, too, ite_false, sub2, inc]
            | Id label =>
                have hn : (⟨1, by decide⟩ : Std.Usize) = needU := Result.ok.inj needEq
                have htoo : ¬ (⟨1, by decide⟩ : Std.Usize) > r1 := by
                  rw [hn]; exact too
                rw [ite_eq_right htoo]
                have subOne : r1 - (⟨1, by decide⟩ : Std.Usize) = Result.ok r2 := by
                  rw [hn]; exact sub2
                simp only [bind_ok, subOne, inc]
          obtain ⟨n, b, bound, run, meaning⟩ := ih j r2 tailDrop'
          refine ⟨n + 1, b, by simp at bound ⊢; omega, .cont body run, ?_⟩
          rw [meaning]
          rw [stepCost, ite_eq_right iz, ← needVal]
          have jv : j.val = i.val + 1 := rfl
          have r1v : r1.val = remaining.val - 1 := rfl
          have r2v : r2.val = r1.val - needU.val := rfl
          rw [jv, r2v, r1v]
          omega

private theorem usize_lt_vec_len {α : Type} (v : Slice α) (n : Nat)
    (hn : n < UScalarTy.Usize.size) :
    ((⟨n, hn⟩ : Std.Usize) < alloc.vec.Vec.len v) ↔ n < v.val.length := by
  change ((⟨n, hn⟩ : Std.Usize).val < (alloc.vec.Vec.len v).val) ↔ n < v.val.length
  rw [alloc.vec.Vec.len_val]

private theorem usize_lt_len {α : Type} (v : Slice α) (n : Nat)
    (hn : n < UScalarTy.Usize.size) :
    ((⟨n, hn⟩ : Std.Usize) < Slice.len v) ↔ n < v.val.length := by
  change ((⟨n, hn⟩ : Std.Usize).val < (Slice.len v).val) ↔ n < v.val.length
  rw [Slice.len_val]

set_option maxRecDepth 20000 in
theorem pattern_reaches (p : domain.Pattern) (s : name.Name) :
    ∃ b, domain.Pattern.reaches p s = .ok b ∧ (b = true ↔ Reaches p s) := by
  obtain ⟨pb, prefRun, prefSpec⟩ := pattern_prefix_compatible p s
  obtain ⟨len, lenRun, lenSpec⟩ := spelled_length_spec s
  have sizeLarge : 65536 < UScalarTy.Usize.size := by decide
  by_cases hatoms : p.atoms.val.length ≤ 256
  · by_cases hsegs : s.segments.val.length ≤ 256
    · by_cases hpref : pb = true
      · have compat : PrefixCompatible p s := prefSpec.mp hpref
        have prefEq : domain.Pattern.prefix_compatible p s = .ok true := by
          rw [prefRun, hpref]
        by_cases within : PathBytes (s.segments.val.map NameFields.octets) ≤ 65536
        · have lenVal : len.val = PathBytes (s.segments.val.map NameFields.octets) := by
            rw [lenSpec, ite_eq_left within]
          have lenSmall : len.val ≤ 65536 := by omega
          let remaining : Std.Usize := ⟨65536 - len.val, by omega⟩
          have remainingVal : remaining.val = 65536 - len.val := rfl
          have subEq : (⟨65536, by decide⟩ : Std.Usize) - len = Result.ok remaining := by
            apply UScalar.sub_eq_ok_iff.mpr
            dsimp [remaining]
            omega
          obtain ⟨n, b, bound, run, meaning⟩ := reaches_loop_runs p.atoms
            (p.atoms.val.drop s.segments.val.length) (Slice.len s.segments) remaining (by simp)
          have steps : n ≤ LoopBound.steps (remaining, (Slice.len s.segments)) := by
            have nBound : n ≤ 257 := by
              simp only [List.length_drop] at bound
              omega
            have remBound : remaining.val ≤ 65536 := by
              rw [remainingVal]
              omega
            have bigSize : 65793 < UScalarTy.Usize.size := by decide
            change n ≤ UScalarTy.Usize.size - remaining.val
            omega
          have loopEq : domain.Pattern.reaches_loop p.atoms remaining (Slice.len s.segments) =
              .ok b := run.iterate_eq steps
          have hAtomsNot : ¬ (alloc.vec.Vec.len p.atoms > (⟨256, by decide⟩ : Std.Usize)) := by
            rw [show alloc.vec.Vec.len p.atoms > (⟨256, by decide⟩ : Std.Usize) ↔
              256 < p.atoms.val.length from usize_lt_vec_len p.atoms 256 (by decide)]
            omega
          have hSegsNot : ¬ (Slice.len s.segments > (⟨256, by decide⟩ : Std.Usize)) := by
            rw [show Slice.len s.segments > (⟨256, by decide⟩ : Std.Usize) ↔
              256 < s.segments.val.length from usize_lt_len s.segments 256 (by decide)]
            omega
          have hLenNot : ¬ (len > (⟨65536, by decide⟩ : Std.Usize)) := by
            change ¬ (65536 < len.val)
            omega
          refine ⟨b, ?_, ?_⟩
          · unfold domain.Pattern.reaches
            simp only [nameSegments, bind_ok, hAtomsNot, hSegsNot, ite_false, prefEq,
              ite_true, lenRun, hLenNot, subEq, loopEq]
          · rw [meaning]
            unfold Reaches
            constructor
            · intro h
              refine ⟨hatoms, hsegs, compat, ?_⟩
              rw [Slice.len_val] at h
              rw [remainingVal, lenVal] at h
              omega
            · intro h
              obtain ⟨_, _, _, hbudget⟩ := h
              rw [Slice.len_val]
              rw [remainingVal, lenVal]
              omega
        · have lenLarge : len.val = 65537 := by
            rw [lenSpec, ite_eq_right within]
          have hAtomsNot : ¬ (alloc.vec.Vec.len p.atoms > (⟨256, by decide⟩ : Std.Usize)) := by
            rw [show alloc.vec.Vec.len p.atoms > (⟨256, by decide⟩ : Std.Usize) ↔
              256 < p.atoms.val.length from usize_lt_vec_len p.atoms 256 (by decide)]
            omega
          have hSegsNot : ¬ (Slice.len s.segments > (⟨256, by decide⟩ : Std.Usize)) := by
            rw [show Slice.len s.segments > (⟨256, by decide⟩ : Std.Usize) ↔
              256 < s.segments.val.length from usize_lt_len s.segments 256 (by decide)]
            omega
          have hLenLong : len > (⟨65536, by decide⟩ : Std.Usize) := by
            change 65536 < len.val
            omega
          refine ⟨false, ?_, ?_⟩
          · unfold domain.Pattern.reaches
            simp only [nameSegments, bind_ok, hAtomsNot, hSegsNot, ite_false, prefEq,
              ite_true, lenRun, hLenLong, ite_true]
          · constructor
            · intro h; cases h
            · intro h
              obtain ⟨_, _, _, hbudget⟩ := h
              have over : 65536 < PathBytes (s.segments.val.map NameFields.octets) :=
                Nat.lt_of_not_ge within
              omega
      · have notCompat : ¬ PrefixCompatible p s := fun h => hpref (prefSpec.mpr h)
        have prefEq : domain.Pattern.prefix_compatible p s = .ok false := by
          have hb : pb = false := by
            cases pb <;> simp_all
          rw [prefRun, hb]
        have hAtomsNot : ¬ (alloc.vec.Vec.len p.atoms > (⟨256, by decide⟩ : Std.Usize)) := by
          rw [show alloc.vec.Vec.len p.atoms > (⟨256, by decide⟩ : Std.Usize) ↔
            256 < p.atoms.val.length from usize_lt_vec_len p.atoms 256 (by decide)]
          omega
        have hSegsNot : ¬ (Slice.len s.segments > (⟨256, by decide⟩ : Std.Usize)) := by
          rw [show Slice.len s.segments > (⟨256, by decide⟩ : Std.Usize) ↔
            256 < s.segments.val.length from usize_lt_len s.segments 256 (by decide)]
          omega
        refine ⟨false, ?_, ?_⟩
        · unfold domain.Pattern.reaches
          simp only [nameSegments, bind_ok, hAtomsNot, hSegsNot, ite_false, prefEq,
            Bool.false_eq_true, ite_false]
        · constructor
          · intro h; cases h
          · intro h
            exact (notCompat h.2.2.1).elim
    · have hAtomsNot : ¬ (alloc.vec.Vec.len p.atoms > (⟨256, by decide⟩ : Std.Usize)) := by
        rw [show alloc.vec.Vec.len p.atoms > (⟨256, by decide⟩ : Std.Usize) ↔
          256 < p.atoms.val.length from usize_lt_vec_len p.atoms 256 (by decide)]
        omega
      have hSegsLong : Slice.len s.segments > (⟨256, by decide⟩ : Std.Usize) := by
        rw [show Slice.len s.segments > (⟨256, by decide⟩ : Std.Usize) ↔
          256 < s.segments.val.length from usize_lt_len s.segments 256 (by decide)]
        omega
      refine ⟨false, ?_, ?_⟩
      · unfold domain.Pattern.reaches
        simp only [nameSegments, bind_ok, hAtomsNot, ite_false, hSegsLong, ite_true]
      · constructor
        · intro h; cases h
        · intro h; exact (Nat.not_le_of_gt (by omega : 256 < s.segments.val.length) h.2.1).elim
  · have hAtomsLong : alloc.vec.Vec.len p.atoms > (⟨256, by decide⟩ : Std.Usize) := by
      rw [show alloc.vec.Vec.len p.atoms > (⟨256, by decide⟩ : Std.Usize) ↔
        256 < p.atoms.val.length from usize_lt_vec_len p.atoms 256 (by decide)]
      omega
    refine ⟨false, ?_, ?_⟩
    · unfold domain.Pattern.reaches
      simp only [hAtomsLong, ite_true]
    · constructor
      · intro h; cases h
      · intro h; exact (Nat.not_le_of_gt (by omega : 256 < p.atoms.val.length) h.1).elim

theorem pattern_matches (p : domain.Pattern) (s : name.Name) :
    ∃ b, domain.Pattern.matches p s = .ok b ∧ (b = true ↔ Binds p s) := by
  by_cases same : s.segments.val.length = p.atoms.val.length
  · obtain ⟨b, exec, meaning⟩ := pattern_reaches p s
    have lengths : p.atoms.len = Slice.len s.segments :=
      UScalar.val_inj (by simp only [Slice.len_val, alloc.vec.Vec.len_val]; omega)
    refine ⟨b, ?_, ?_⟩
    · unfold domain.Pattern.matches
      simp only [nameSegments, bind_ok, lengths, ite_true]
      exact exec
    · rw [meaning]
      unfold Binds
      exact ⟨fun r => ⟨r, same⟩, fun r => r.1⟩
  · have lengths : p.atoms.len ≠ Slice.len s.segments := by
      intro eq
      exact same (by simpa [Slice.len_val, alloc.vec.Vec.len_val] using congrArg UScalar.val eq.symm)
    refine ⟨false, ?_, ?_⟩
    · unfold domain.Pattern.matches
      simp only [nameSegments, bind_ok, lengths, ite_false]
    · constructor
      · intro h; cases h
      · intro h
        exact (same h.2).elim

/-- Every position belonging to the scope is fixed by the pattern and
    agrees with the scope. An ID after the scope is immaterial. -/
def CoveredBy (p : domain.Pattern) (s : name.Name) : Prop :=
  Reaches p s ∧
    ∀ i (_ : i < s.segments.val.length) (hi : i < p.atoms.val.length),
      ∃ v, p.atoms.val[i]'hi = .Literal v

private theorem covered_by_loop_runs (p : domain.Pattern) (scope : name.Name)
    (le : scope.segments.val.length ≤ p.atoms.val.length) :
    ∀ (remaining : Nat) (i : Std.Usize),
      i.val + remaining = scope.segments.val.length →
    ∃ n b, n ≤ remaining + 1 ∧
      Runs (fun j => domain.Pattern.covered_by_loop.body p scope j) i n (.ok b) ∧
      (b = true ↔ ∀ k, i.val ≤ k → k < scope.segments.val.length →
        ∀ (hk : k < p.atoms.val.length), ∃ v, p.atoms.val[k]'hk = .Literal v) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i hrem
    have stop : ¬ i < Slice.len scope.segments := by
      change ¬ i.val < (Slice.len scope.segments).val
      rw [Slice.len_val]
      omega
    have body : domain.Pattern.covered_by_loop.body p scope i = .ok (.done true) := by
      unfold domain.Pattern.covered_by_loop.body
      simp only [nameSegments, bind_ok, stop, ite_false]
    refine ⟨1, true, Nat.le_refl _, .done body, ?_⟩
    constructor
    · intro _ k ge lt hk; omega
    · intro _; rfl
  | succ remaining ih =>
    intro i hrem
    have hiS : i.val < scope.segments.val.length := by omega
    have hiP : i.val < p.atoms.val.length := Nat.lt_of_lt_of_le hiS le
    have test : i < Slice.len scope.segments := by
      change i.val < (Slice.len scope.segments).val
      rw [Slice.len_val]
      exact hiS
    have jRoom : i.val + 1 < UScalarTy.Usize.size := by
      have := p.atoms.bound
      omega
    let j : Std.Usize := ⟨i.val + 1, jRoom⟩
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_eq_ok_iff.mpr rfl
    have idxP : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        p.atoms i = .ok p.atoms.val[i.val] := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
        Slice.index_usize_of_lt _ _ hiP]
    have hrem' : j.val + remaining = scope.segments.val.length := by dsimp [j]; omega
    cases atom : p.atoms.val[i.val] with
    | Id label =>
      have body : domain.Pattern.covered_by_loop.body p scope i = .ok (.done false) := by
        unfold domain.Pattern.covered_by_loop.body
        simp only [nameSegments, bind_ok, test, ite_true, idxP, atom]
      refine ⟨1, false, by simp, .done body, ?_⟩
      constructor
      · intro h; cases h
      · intro all
        obtain ⟨v, hv⟩ := all i.val (Nat.le_refl _) hiS hiP
        rw [atom] at hv
        cases hv
    | Literal text =>
      have body : domain.Pattern.covered_by_loop.body p scope i = .ok (.cont j) := by
        unfold domain.Pattern.covered_by_loop.body
        simp only [nameSegments, bind_ok, test, ite_true, idxP, atom, inc]
      obtain ⟨n, b, bound, run, meaning⟩ := ih j hrem'
      refine ⟨n + 1, b, by simp at bound ⊢; omega, .cont body run, ?_⟩
      rw [meaning]
      constructor
      · intro rest k ge lt hk
        rcases Nat.eq_or_lt_of_le ge with rfl | more
        · exact ⟨text, atom⟩
        · exact rest k (by dsimp [j] at rest; omega) lt hk
      · intro all k ge lt hk
        exact all k (by omega) lt hk

theorem pattern_covered_by (p : domain.Pattern) (s : name.Name) :
    ∃ b, domain.Pattern.covered_by p s = .ok b ∧ (b = true ↔ CoveredBy p s) := by
  obtain ⟨rb, rRun, rSpec⟩ := pattern_reaches p s
  by_cases reach : rb = true
  · have R : Reaches p s := rSpec.mp reach
    have reachEq : domain.Pattern.reaches p s = .ok true := by rw [rRun, reach]
    have le : s.segments.val.length ≤ p.atoms.val.length := R.2.2.1.1
    obtain ⟨n, b, bound, run, meaning⟩ := covered_by_loop_runs p s le
      s.segments.val.length (⟨0, by decide⟩) (by simp)
    have loopEq : domain.Pattern.covered_by_loop p s (⟨0, by decide⟩) = .ok b := by
      apply run.iterate_eq
      change n ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val
      rw [show (⟨0, by decide⟩ : Std.Usize).val = 0 from rfl]
      have hsize : 65536 < UScalarTy.Usize.size := by decide
      have hlen : s.segments.val.length ≤ p.atoms.val.length := le
      have hbound := p.atoms.bound
      omega
    refine ⟨b, ?_, ?_⟩
    · simp only [domain.Pattern.covered_by, reachEq, bind_ok, ↓reduceIte, loopEq]
    · rw [meaning]
      constructor
      · intro rest
        refine ⟨R, ?_⟩
        intro i hi hk
        exact rest i (Nat.zero_le _) hi hk
      · rintro ⟨_, cover⟩
        intro k ge lt hk
        exact cover k lt hk
  · have notR : ¬ Reaches p s := fun h => reach (rSpec.mpr h)
    have rb' : rb = false := by cases rb <;> simp_all
    have reachEq : domain.Pattern.reaches p s = .ok false := by rw [rRun, rb']
    refine ⟨false, ?_, ?_⟩
    · simp only [domain.Pattern.covered_by, reachEq, bind_ok, Bool.false_eq_true, ↓reduceIte]
    · constructor
      · intro h; cases h
      · intro h; exact (notR h.1).elim

private def CompatibleAtoms (a b : domain.Atom) : Prop :=
  match a, b with
  | .Literal u, .Literal v => u = v
  | _, _ => True

/-- Equal depth and no unequal pair of fixed segments. Variable labels
    do not constrain the possible ID; in particular they need not agree. -/
def Overlaps (p q : domain.Pattern) : Prop :=
  p.atoms.val.length = q.atoms.val.length ∧
    ∀ i (hp : i < p.atoms.val.length) (hq : i < q.atoms.val.length) u v,
      p.atoms.val[i]'hp = .Literal u → q.atoms.val[i]'hq = .Literal v → u = v

private theorem overlaps_loop_runs (right : Slice domain.Atom) :
    ∀ (xs : List domain.Atom) (i : Std.Usize)
      (fits : i.val + xs.length ≤ right.val.length),
    ∃ n b, n ≤ xs.length + 1 ∧
      Runs (fun (state : core.slice.iter.Iter domain.Atom × Std.Usize) =>
          domain.Pattern.overlaps_loop.body right state.1 state.2)
        ((⟨xs⟩ : core.slice.iter.Iter domain.Atom), i) n (.ok b) ∧
      (b = true ↔ ∀ k (hk : k < xs.length),
        CompatibleAtoms xs[k] (right.val[i.val + k]'(by omega))) := by
  intro xs
  induction xs with
  | nil =>
    intro i fits
    have body : domain.Pattern.overlaps_loop.body right (⟨[]⟩ : core.slice.iter.Iter domain.Atom) i =
        .ok (.done true) := by
      unfold domain.Pattern.overlaps_loop.body
      simp only [IteratorSliceIter.next_nil, bind_ok]
    refine ⟨1, true, Nat.le_refl _, .done body, ?_⟩
    constructor
    · intro _ k hk
      simp at hk
    · intro _; rfl
  | cons a tail ih =>
    intro i fits
    have hi : i.val < right.val.length := by simp at fits; omega
    have jRoom : i.val + 1 < UScalarTy.Usize.size := by
      have := right.bound
      omega
    let j : Std.Usize := ⟨i.val + 1, jRoom⟩
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_eq_ok_iff.mpr rfl
    have jVal : j.val = i.val + 1 := rfl
    have idxR : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        right i = .ok right.val[i.val] := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
        Slice.index_usize_of_lt _ _ hi]
    have fits' : j.val + tail.length ≤ right.val.length := by simp at fits; omega
    have tailCompatIff :
        (∀ k (hk : k < (a :: tail).length),
          CompatibleAtoms (a :: tail)[k] (right.val[i.val + k]'(by omega))) ↔
          CompatibleAtoms a (right.val[i.val]'hi) ∧
            ∀ k (hk : k < tail.length),
              CompatibleAtoms tail[k] (right.val[j.val + k]'(by omega)) := by
      constructor
      · intro all
        refine ⟨?_, ?_⟩
        · have got := all 0 (by simp)
          simpa only [List.getElem_cons_zero, Nat.add_zero] using got
        · intro k hk
          have got := all (k + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at got
          have idxEq : i.val + (k + 1) = j.val + k := by rw [jVal]; omega
          simpa [idxEq] using got
      · rintro ⟨head, rest⟩ k hk
        by_cases z : k = 0
        · subst k
          simpa using head
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
          have hk' : k' < tail.length := by simp at hk; omega
          have got := rest k' hk'
          simp only [List.getElem_cons_succ]
          have idxEq : i.val + (k' + 1) = j.val + k' := by rw [jVal]; omega
          simpa [idxEq] using got
    cases a with
    | Id label =>
      obtain ⟨n, b, bound, run, meaning⟩ := ih j fits'
      have body : domain.Pattern.overlaps_loop.body right
          (⟨domain.Atom.Id label :: tail⟩ : core.slice.iter.Iter domain.Atom) i =
          .ok (.cont (⟨tail⟩, j)) := by
        unfold domain.Pattern.overlaps_loop.body
        simp only [IteratorSliceIter.next_cons, bind_ok, idxR, inc]
      refine ⟨n + 1, b, by simp at bound ⊢; omega, .cont body run, ?_⟩
      rw [meaning]
      constructor
      · intro rest
        rw [tailCompatIff]
        exact ⟨by simp [CompatibleAtoms], rest⟩
      · intro all
        rw [tailCompatIff] at all
        exact all.2
    | Literal u =>
      cases other : right.val[i.val] with
      | Id label =>
        obtain ⟨n, b, bound, run, meaning⟩ := ih j fits'
        have body : domain.Pattern.overlaps_loop.body right
            (⟨domain.Atom.Literal u :: tail⟩ : core.slice.iter.Iter domain.Atom) i =
            .ok (.cont (⟨tail⟩, j)) := by
          unfold domain.Pattern.overlaps_loop.body
          simp only [IteratorSliceIter.next_cons, bind_ok, idxR, other, inc]
        refine ⟨n + 1, b, by simp at bound ⊢; omega, .cont body run, ?_⟩
        rw [meaning]
        constructor
        · intro rest
          rw [tailCompatIff]
          refine ⟨?_, rest⟩
          simp [CompatibleAtoms, other]
        · intro all
          rw [tailCompatIff] at all
          exact all.2
      | Literal v =>
        by_cases eq : u = v
        · subst v
          have neFalse : (core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString
              u u) = .ok false := by
            rw [stringNe]
            simp
          obtain ⟨n, b, bound, run, meaning⟩ := ih j fits'
          have body : domain.Pattern.overlaps_loop.body right
              (⟨domain.Atom.Literal u :: tail⟩ : core.slice.iter.Iter domain.Atom) i =
              .ok (.cont (⟨tail⟩, j)) := by
            unfold domain.Pattern.overlaps_loop.body
            simp only [IteratorSliceIter.next_cons, bind_ok, idxR, other, neFalse,
              Bool.false_eq_true, ite_false, inc]
          refine ⟨n + 1, b, by simp at bound ⊢; omega, .cont body run, ?_⟩
          rw [meaning]
          constructor
          · intro rest
            rw [tailCompatIff]
            exact ⟨by simp [CompatibleAtoms, other], rest⟩
          · intro all
            rw [tailCompatIff] at all
            exact all.2
        · have neTrue : (core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString
              u v) = .ok true := by
            rw [stringNe]
            simp [eq]
          have body : domain.Pattern.overlaps_loop.body right
              (⟨domain.Atom.Literal u :: tail⟩ : core.slice.iter.Iter domain.Atom) i =
              .ok (.done false) := by
            unfold domain.Pattern.overlaps_loop.body
            simp only [IteratorSliceIter.next_cons, bind_ok, idxR, other, neTrue, ite_true]
          refine ⟨1, false, by simp, .done body, ?_⟩
          constructor
          · intro h; cases h
          · intro all
            have got := all 0 (by simp)
            simp [CompatibleAtoms, other, eq] at got

theorem pattern_overlaps (p q : domain.Pattern) :
    ∃ b, domain.Pattern.overlaps p q = .ok b ∧ (b = true ↔ Overlaps p q) := by
  by_cases same : p.atoms.val.length = q.atoms.val.length
  · obtain ⟨n, b, bound, run, meaning⟩ := overlaps_loop_runs q.atoms p.atoms.val
      (⟨0, by decide⟩) (by simp [same])
    have loopEq : domain.Pattern.overlaps_loop (⟨p.atoms.val⟩ : core.slice.iter.Iter domain.Atom)
        q.atoms (⟨0, by decide⟩) = .ok b := by
      apply run.iterate_eq
      change n ≤ p.atoms.val.length + 1
      exact bound
    have lengths : p.atoms.len = q.atoms.len :=
      UScalar.val_inj (by simp only [alloc.vec.Vec.len_val]; omega)
    refine ⟨b, ?_, ?_⟩
    · unfold domain.Pattern.overlaps
      have bneFalse : (alloc.vec.Vec.len p.atoms != alloc.vec.Vec.len q.atoms) = false := by
        rw [bne_eq_false_iff_eq]
        exact lengths
      simp only [bneFalse, Bool.false_eq_true, ite_false, alloc.vec.Vec.deref_eq,
        core.slice.iter.iter_eq_ok, bind_ok, loopEq]
    · have meaning' : b = true ↔ ∀ k (hk : k < p.atoms.val.length),
          CompatibleAtoms p.atoms.val[k] (q.atoms.val[k]'(by omega)) := by
        rw [meaning]
        simp only [Nat.zero_add]
      rw [meaning']
      unfold Overlaps
      constructor
      · intro h
        refine ⟨same, ?_⟩
        intro i hp hq u v hu hv
        have got := h i hp
        simpa [CompatibleAtoms, hu, hv] using got
      · rintro ⟨_, all⟩
        intro k hk
        cases h1 : p.atoms.val[k] with
        | Literal u =>
          cases h2 : q.atoms.val[k] with
          | Literal v =>
            have eq := all k hk (by omega) u v h1 h2
            simp only [CompatibleAtoms, eq]
          | Id label =>
            simp only [CompatibleAtoms]
        | Id label =>
          simp only [CompatibleAtoms]
  · have lengths : p.atoms.len ≠ q.atoms.len := by
      intro eq
      exact same (by simpa [Slice.len_val, alloc.vec.Vec.len_val] using congrArg UScalar.val eq)
    refine ⟨false, ?_, ?_⟩
    · unfold domain.Pattern.overlaps
      have bneTrue : (alloc.vec.Vec.len p.atoms != alloc.vec.Vec.len q.atoms) = true :=
        bne_iff_ne.mpr lengths
      simp only [bneTrue, ite_true]
    · constructor
      · intro h; cases h
      · intro h; exact (same h.1).elim

private theorem any_runs {α : Type} (P : α → Prop)
    (body : core.slice.iter.Iter α → Result (ControlFlow (core.slice.iter.Iter α) Bool))
    (empty : body ⟨[]⟩ = .ok (.done false))
    (step : ∀ a tail, ∃ b : Bool, body ⟨a :: tail⟩ =
      .ok (if b then .done true else .cont ⟨tail⟩) ∧ (b = true ↔ P a))
    (xs : List α) :
    ∃ n b, n ≤ xs.length + 1 ∧ Runs body ⟨xs⟩ n (.ok b) ∧
      (b = true ↔ ∃ a ∈ xs, P a) := by
  induction xs with
  | nil => exact ⟨1, false, Nat.le_refl _, .done empty, by simp⟩
  | cons a tail ih =>
    obtain ⟨b, frame, meaning⟩ := step a tail
    cases b with
    | false =>
      obtain ⟨n, b, bound, run, exact_tail⟩ := ih
      have not_head : ¬ P a := fun h => Bool.noConfusion (meaning.mpr h)
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont frame run, ?_⟩
      simpa [List.mem_cons, or_and_right, exists_or, not_head] using exact_tail
    | true =>
      have head := meaning.mp rfl
      exact ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done frame,
        ⟨fun _ => ⟨a, List.mem_cons_self, head⟩, fun _ => rfl⟩⟩

theorem key_reaches (k : descriptor.Key) (s : name.Name) :
    ∃ b, descriptor.Key.reaches k s = .ok b ∧ (b = true ↔ ReachKey k s) := by
  obtain ⟨n, b, bound, run, meaning⟩ := any_runs (fun p => Reaches p s)
    (descriptor.Key.reaches_loop.body s) rfl
    (by
      intro p tail
      obtain ⟨b, exec, meaning⟩ := pattern_reaches p s
      exact ⟨b, by cases b <;> simp [descriptor.Key.reaches_loop.body, exec], meaning⟩)
    k.patterns.val
  have exec : descriptor.Key.reaches_loop ⟨k.patterns.val⟩ s = .ok b :=
    run.iterate_eq bound
  exact ⟨b, by simpa only [descriptor.Key.reaches, Vec.deref_eq, iter_eq_ok, bind_ok]
    using exec, meaning⟩

/-- The name is an endpoint (including a singleton) or an intermediate
    even-depth resource. Root is excluded separately by the catalog. -/
def HasResourceAt (r : descriptor.Resource) (s : name.Name) : Prop :=
  ∃ p ∈ r.patterns.val, Reaches p s ∧
    (s.segments.val.length = p.atoms.val.length ∨ s.segments.val.length % 2 = 0)

def IsResource (c : descriptor.Catalog) (s : name.Name) : Prop :=
  s.segments.val ≠ [] ∧ ∃ r ∈ c.resources.val, HasResourceAt r s

set_option maxRecDepth 20000 in
private theorem has_resource_at_runs (r : descriptor.Resource) (s : name.Name) :
    ∃ n b, n ≤ r.patterns.val.length + 1 ∧
      Runs (descriptor.Resource.has_resource_at_loop.body s (Slice.len s.segments))
        ⟨r.patterns.val⟩ n (.ok b) ∧ (b = true ↔ HasResourceAt r s) := by
  let depth := Slice.len s.segments
  let rem : Std.Usize := ⟨depth.val % 2, Nat.lt_of_le_of_lt (Nat.mod_le ..) depth.bound⟩
  have modulo : depth % (⟨2, by decide⟩ : Std.Usize) = Result.ok rem :=
    UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
  refine any_runs _ (descriptor.Resource.has_resource_at_loop.body s depth) rfl ?_ r.patterns.val
  intro p tail
  obtain ⟨b, exec, meaning⟩ := pattern_reaches p s
  cases b with
  | false =>
    have outside : ¬ Reaches p s := fun h => Bool.noConfusion (meaning.mpr h)
    exact ⟨false, by simp [descriptor.Resource.has_resource_at_loop.body, exec], by simp [outside]⟩
  | true =>
    have reach := meaning.mp rfl
    by_cases full : s.segments.val.length = p.atoms.val.length
    · have depth_eq : depth = p.atoms.len := by
        apply UScalar.val_inj
        dsimp [depth]
        simp only [Slice.len_val, alloc.vec.Vec.len_val]
        exact full
      refine ⟨true, ?_, by simp [reach, full]⟩
      change (descriptor.Resource.has_resource_at_loop.body s depth ⟨p :: tail⟩) = _
      simp [descriptor.Resource.has_resource_at_loop.body, exec, depth_eq]
    · have short : depth ≠ p.atoms.len := by
        intro eq
        apply full
        have := congrArg UScalar.val eq
        simpa [depth, Slice.len_val, alloc.vec.Vec.len_val] using this
      by_cases even : s.segments.val.length % 2 = 0
      · have rem_eq : rem = ⟨0, by decide⟩ := by
          apply UScalar.val_inj
          simpa [rem, depth, Slice.len_val] using even
        refine ⟨true, ?_, by simp [reach, even]⟩
        change (descriptor.Resource.has_resource_at_loop.body s depth ⟨p :: tail⟩) = _
        simp only [descriptor.Resource.has_resource_at_loop.body, IteratorSliceIter.next_cons,
          bind_ok, exec, ite_true, ite_eq_right short, modulo, ite_eq_left rem_eq]
      · have rem_ne : rem ≠ ⟨0, by decide⟩ := by
          intro eq
          apply even
          have := congrArg UScalar.val eq
          simpa [rem, depth] using this
        refine ⟨false, ?_, by simp [reach, full, even]⟩
        change (descriptor.Resource.has_resource_at_loop.body s depth ⟨p :: tail⟩) = _
        simp only [descriptor.Resource.has_resource_at_loop.body, IteratorSliceIter.next_cons,
          bind_ok, exec, ite_true, ite_eq_right short, modulo, ite_eq_right rem_ne,
          Bool.false_eq_true, ite_false]

theorem resource_has_resource_at (r : descriptor.Resource) (s : name.Name) :
    ∃ b, descriptor.Resource.has_resource_at r s = .ok b ∧ (b = true ↔ HasResourceAt r s) := by
  obtain ⟨n, b, bound, run, meaning⟩ := has_resource_at_runs r s
  have exec : descriptor.Resource.has_resource_at_loop ⟨r.patterns.val⟩ s
      (Slice.len s.segments) = .ok b := run.iterate_eq bound
  exact ⟨b, by simpa only [descriptor.Resource.has_resource_at, nameSegments, bind_ok,
    Vec.deref_eq, iter_eq_ok] using exec, meaning⟩

theorem catalog_is_resource (c : descriptor.Catalog) (s : name.Name) :
    ∃ b, descriptor.Catalog.is_resource c s = .ok b ∧ (b = true ↔ IsResource c s) := by
  by_cases root : s.segments.val = []
  · exact ⟨false, by simp [descriptor.Catalog.is_resource, nameIsRoot, root],
      by simp [IsResource, root]⟩
  · obtain ⟨n, b, bound, run, meaning⟩ := any_runs (fun r => HasResourceAt r s)
      (descriptor.Catalog.is_resource_loop.body s) rfl
      (by
        intro r tail
        obtain ⟨b, exec, meaning⟩ := resource_has_resource_at r s
        exact ⟨b, by cases b <;> simp [descriptor.Catalog.is_resource_loop.body, exec], meaning⟩)
      c.resources.val
    have exec : descriptor.Catalog.is_resource_loop ⟨c.resources.val⟩ s = .ok b :=
      run.iterate_eq bound
    exact ⟨b, by simp [descriptor.Catalog.is_resource, nameIsRoot, root, exec,
        Vec.deref_eq, iter_eq_ok], by simpa [IsResource, root] using meaning⟩

private def minimalByte : Std.U8 := ⟨97, by decide⟩

private def minimalValue : domain.Atom → List Std.U8
  | .Literal text => text.bytes.val
  | .Id _ => [minimalByte]

private theorem minimalValue_length (a : domain.Atom) :
    (minimalValue a).length = AtomWidth a := by
  cases a <;> rfl

private theorem minimalByte_segment : Segment [minimalByte] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [minimalByte]
  · decide
  · decide
  · decide
  · intro b hb
    simp [minimalByte] at hb
    subst hb
    decide

private theorem minimal_open : OpenID [minimalByte] := by
  refine ⟨minimalByte_segment, ?_⟩
  apply Utf8Valid.of_ascii
  intro b hb
  simp [minimalByte] at hb
  subst hb
  decide

private theorem minimal_describes (a : domain.Atom) :
    Describes a (minimalValue a) := by
  cases a with
  | Literal text => rfl
  | Id label => exact minimal_open

private theorem describes_fits {a : domain.Atom} {bs : List Std.U8}
    (h : Describes a bs) : AtomFits a bs := by
  cases a with
  | Literal text => exact h
  | Id label =>
    exact fun empty => h.1.1 empty

private theorem sum_width_le_drop (atoms : List domain.Atom) :
    ∀ (p : Nat) (suf : Path) (hlen : p + suf.length = atoms.length),
      (∀ k (hk : k < suf.length),
        AtomWidth (atoms[p + k]'(by omega)) ≤ suf[k].length) →
      ((atoms.drop p).map AtomWidth).sum ≤ (suf.map List.length).sum := by
  intro p suf
  induction suf generalizing p with
  | nil =>
    intro hlen widths
    have dropNil : atoms.drop p = [] := by
      apply List.drop_eq_nil_iff.mpr
      simp only [List.length_nil] at hlen
      omega
    simp [dropNil]
  | cons bs tail ih =>
    intro hlen widths
    have hp : p < atoms.length := by simp at hlen; omega
    rw [List.drop_eq_getElem_cons hp]
    simp only [List.map_cons, List.sum_cons]
    have head := widths 0 (by simp)
    simp only [List.getElem_cons_zero] at head
    have headP : AtomWidth (atoms[p]'(by omega)) ≤ bs.length := by
      simpa using head
    have tailBound := ih (p := p + 1) (by simp at hlen; omega)
      (by
        intro k hk
        have got := widths (k + 1) (by simp; omega)
        have idx : p + (k + 1) = p + 1 + k := by omega
        simpa [idx] using got)
    omega

private theorem isEmpty_eq (xs : List α) :
    xs.isEmpty = decide (xs = []) := by
  cases xs <;> rfl

private def JoinCost (p sLen : Nat) : Nat :=
  if p = 0 then (if sLen = 0 then 0 else sLen - 1) else sLen

private theorem join_bytes_eq (pref : List Str) (suf : Path) :
    PathBytes (pref.map NameFields.octets ++ suf) =
      PathBytes (pref.map NameFields.octets) + (suf.map List.length).sum +
        JoinCost pref.length suf.length := by
  rw [PathBytes_append]
  unfold PathBytes JoinCost
  have hprefEmpty : (pref.map NameFields.octets).isEmpty = decide (pref = []) := by
    rw [List.isEmpty_map]
    exact isEmpty_eq pref
  have hprefLength : (pref.map NameFields.octets).length = pref.length := by simp
  have hsufEmpty : suf.isEmpty = decide (suf = []) := isEmpty_eq suf
  rw [hprefEmpty, hprefLength, hsufEmpty]
  by_cases hp : pref = []
  · subst pref
    rcases suf with _ | ⟨sh, st⟩ <;> simp
  · have hpLen : pref.length ≠ 0 := fun h => hp (List.length_eq_zero_iff.mp h)
    rcases suf with _ | ⟨sh, st⟩ <;> simp [hp, hpLen] <;> omega

private theorem completion_tail_eq (p n : Nat) (h : p ≤ n) :
    (if p = 0 then n - 1 else n - p) = JoinCost p (n - p) := by
  unfold JoinCost
  by_cases hp : p = 0
  · subst p
    by_cases hn : n = 0
    · subst n; simp
    · simp [hn]
  · simp [hp]

private theorem pathBytes_completion_le (pref : List Str) (suf : Path)
    (atoms : List domain.Atom)
    (hlen : pref.length + suf.length = atoms.length)
    (widths : ∀ k (hk : k < suf.length),
      AtomWidth (atoms[pref.length + k]'(by omega)) ≤ suf[k].length) :
    PathBytes (pref.map NameFields.octets) + CompletionCost atoms pref.length ≤
      PathBytes (pref.map NameFields.octets ++ suf) := by
  have hsum := sum_width_le_drop atoms pref.length suf hlen widths
  have htail : (if pref.length = 0 then atoms.length - 1 else atoms.length - pref.length) =
      JoinCost pref.length suf.length := by
    calc
      (if pref.length = 0 then atoms.length - 1 else atoms.length - pref.length)
          = JoinCost pref.length (atoms.length - pref.length) :=
            completion_tail_eq pref.length atoms.length (by omega)
      _ = JoinCost pref.length suf.length := by rw [show atoms.length - pref.length = suf.length by omega]
  rw [join_bytes_eq, CompletionCost, htail]
  omega

private theorem pathBytes_completion_eq (pref : List Str) (suf : Path)
    (atoms : List domain.Atom)
    (hlen : pref.length + suf.length = atoms.length)
    (hsumEq : ((atoms.drop pref.length).map AtomWidth).sum = (suf.map List.length).sum) :
    PathBytes (pref.map NameFields.octets ++ suf) =
      PathBytes (pref.map NameFields.octets) + CompletionCost atoms pref.length := by
  have htail : (if pref.length = 0 then atoms.length - 1 else atoms.length - pref.length) =
      JoinCost pref.length suf.length := by
    calc
      (if pref.length = 0 then atoms.length - 1 else atoms.length - pref.length)
          = JoinCost pref.length (atoms.length - pref.length) :=
            completion_tail_eq pref.length atoms.length (by omega)
      _ = JoinCost pref.length suf.length := by rw [show atoms.length - pref.length = suf.length by omega]
  rw [join_bytes_eq, CompletionCost, htail, hsumEq]
  omega

private theorem pathBytes_minimal_completion (pref : List Str) (atoms : List domain.Atom)
    (hlen : pref.length ≤ atoms.length) :
    PathBytes (pref.map NameFields.octets ++
        (atoms.drop pref.length).map minimalValue) =
      PathBytes (pref.map NameFields.octets) + CompletionCost atoms pref.length := by
  let suf := (atoms.drop pref.length).map minimalValue
  have hlen' : pref.length + suf.length = atoms.length := by
    simp [suf, List.length_drop]; omega
  have hsumEq : ((atoms.drop pref.length).map AtomWidth).sum =
      (suf.map List.length).sum := by
    simp only [suf, List.map_map, Function.comp_def, minimalValue_length]
  exact pathBytes_completion_eq pref suf atoms hlen' hsumEq

private theorem realizes_path_bound {p : domain.Pattern} {s : name.Name} {x : Path}
    (real : Realizes p x) (below : s.segments.val.map NameFields.octets <+: x) :
    PathBytes (s.segments.val.map NameFields.octets) +
      CompletionCost p.atoms.val s.segments.val.length ≤ PathBytes x := by
  obtain ⟨suf, rfl⟩ := below
  have hlen : s.segments.val.length + suf.length = p.atoms.val.length := by
    have hxlen : (s.segments.val.map NameFields.octets ++ suf).length =
        s.segments.val.length + suf.length := by
      simp only [List.length_append, List.length_map]
    have hreal := real.1
    rw [hxlen] at hreal
    exact hreal.symm
  have widths : ∀ k (hk : k < suf.length),
      AtomWidth (p.atoms.val[s.segments.val.length + k]'(by omega)) ≤ suf[k].length := by
    intro k hk
    have hkAt : s.segments.val.length + k < p.atoms.val.length := by omega
    have hkX : s.segments.val.length + k <
        (s.segments.val.map NameFields.octets ++ suf).length := by
      simp only [List.length_append, List.length_map]; omega
    have hxget : (s.segments.val.map NameFields.octets ++ suf)[s.segments.val.length + k]'hkX =
        suf[k] := by
      have hleft : (s.segments.val.map NameFields.octets).length = s.segments.val.length := by simp
      rw [List.getElem_append_right (by rw [hleft]; exact Nat.le_add_right _ _)]
      simp
    have d := real.2 (s.segments.val.length + k) hkAt hkX
    have d' : Describes (p.atoms.val[s.segments.val.length + k]'hkAt) suf[k] := by
      simpa [hxget] using d
    exact AtomWidth_le_of_fits (describes_fits d')
  exact pathBytes_completion_le s.segments.val suf p.atoms.val hlen widths

/-- Only segments in positions occupied by variables need segment validity to
    interpret a structural reach as an open-domain path realization. -/
def ValidPrefixIDs (p : domain.Pattern) (s : name.Name) : Prop :=
  ∀ i (hs : i < s.segments.val.length) (hp : i < p.atoms.val.length) label,
    p.atoms.val[i]'hp = .Id label → OpenID (s.segments.val[i]'hs).bytes.val

theorem reaches_with_valid_ids_iff_realizes (p : domain.Pattern) (s : name.Name) :
    Reaches p s ∧ ValidPrefixIDs p s ↔
      ∃ x : Path, Realizes p x ∧ s.segments.val.map NameFields.octets <+: x ∧
        BoundedPath x := by
  constructor
  · rintro ⟨reach, valid⟩
    obtain ⟨hatoms, hsegs, compat, hbudget⟩ := reach
    let pfx := s.segments.val.map NameFields.octets
    let suf := (p.atoms.val.drop s.segments.val.length).map minimalValue
    let x := pfx ++ suf
    have xlen : x.length = p.atoms.val.length := by
      have cle : s.segments.val.length ≤ p.atoms.val.length := compat.1
      dsimp [x, pfx, suf]
      simp only [List.length_append, List.length_map, List.length_drop]
      omega
    have real : Realizes p x := by
      refine ⟨xlen.symm, ?_⟩
      intro i hi hx
      by_cases inside : i < s.segments.val.length
      · have hxget : x[i] = (s.segments.val[i]'inside).bytes.val := by
          dsimp [x, pfx]
          have hleft : (s.segments.val.map NameFields.octets).length =
              s.segments.val.length := by simp
          rw [List.getElem_append_left (by rw [hleft]; exact inside)]
          simp [NameFields.octets]
        rw [hxget]
        cases atom : p.atoms.val[i]'hi with
        | Literal text =>
          have eq := compat.2 i inside hi text atom
          show text.bytes.val = (s.segments.val[i]'inside).bytes.val
          rw [eq]
        | Id label =>
          exact valid i inside hi label atom
      · have hle : s.segments.val.length ≤ i := Nat.le_of_not_gt inside
        have hdropLen : (p.atoms.val.drop s.segments.val.length).length =
            p.atoms.val.length - s.segments.val.length := by
          rw [List.length_drop]
        have hxget : x[i] = suf[i - s.segments.val.length]'(by
            dsimp [suf]; rw [List.length_map, hdropLen]; omega) := by
          dsimp [x, pfx]
          have hleft : (s.segments.val.map NameFields.octets).length =
              s.segments.val.length := by simp
          rw [List.getElem_append_right (by rw [hleft]; exact hle)]
          simp
        have dropGet : (p.atoms.val.drop s.segments.val.length)[i - s.segments.val.length]'(by
            rw [List.length_drop]; omega) = p.atoms.val[i]'hi := by
          rw [List.getElem_drop]
          congr 1
          omega
        have mapGet : suf[i - s.segments.val.length]'(by
            dsimp [suf]; rw [List.length_map, hdropLen]; omega) =
            minimalValue (p.atoms.val[i]'hi) := by
          dsimp [suf]
          rw [List.getElem_map]
          congr 2
        rw [hxget, mapGet]
        exact minimal_describes _
    have prefixBelow : pfx <+: x := ⟨suf, rfl⟩
    have bounded : BoundedPath x := by
      refine ⟨by rw [xlen]; exact hatoms, ?_⟩
      have eq := pathBytes_minimal_completion s.segments.val p.atoms.val compat.1
      have pathEq : PathBytes x = PathBytes (s.segments.val.map NameFields.octets) +
          CompletionCost p.atoms.val s.segments.val.length := by
        simpa [x, pfx, suf] using eq
      rw [pathEq]
      exact hbudget
    exact ⟨x, real, prefixBelow, bounded⟩
  · rintro ⟨x, real, below, bounded⟩
    obtain ⟨tx, rfl⟩ := below
    have hrealLen : p.atoms.val.length =
        (s.segments.val.map NameFields.octets ++ tx).length := real.1
    have boundedLen : (s.segments.val.map NameFields.octets ++ tx).length ≤ 256 := bounded.1
    have boundedBytes : PathBytes (s.segments.val.map NameFields.octets ++ tx) ≤ 65536 := bounded.2
    have lenBound : s.segments.val.length ≤ p.atoms.val.length := by
      have hconcat : (s.segments.val.map NameFields.octets ++ tx).length =
          s.segments.val.length + tx.length := by simp only [List.length_append, List.length_map]
      omega
    have budget := realizes_path_bound real ⟨tx, rfl⟩
    have pfxCompat : PrefixCompatible p s := by
      refine ⟨lenBound, ?_⟩
      intro i hiS hiP value atom
      have hxget : (s.segments.val.map NameFields.octets ++ tx)[i]'(by omega) =
          (s.segments.val[i]'hiS).bytes.val := by
        have hleft : (s.segments.val.map NameFields.octets).length =
            s.segments.val.length := by simp
        have hlt : i < (s.segments.val.map NameFields.octets).length := by
          rw [hleft]; exact hiS
        rw [List.getElem_append_left hlt]
        simp [NameFields.octets]
      have d := real.2 i hiP (by omega)
      have d' : Describes (p.atoms.val[i]'hiP) (s.segments.val[i]'hiS).bytes.val := by
        rw [← hxget]
        exact d
      rw [atom] at d'
      exact NameParse.str_ext d'
    have validIDs : ValidPrefixIDs p s := by
      intro i hs hp label atom
      have hxget : (s.segments.val.map NameFields.octets ++ tx)[i]'(by omega) =
          (s.segments.val[i]'hs).bytes.val := by
        have hleft : (s.segments.val.map NameFields.octets).length =
            s.segments.val.length := by simp
        have hlt : i < (s.segments.val.map NameFields.octets).length := by
          rw [hleft]; exact hs
        rw [List.getElem_append_left hlt]
        simp [NameFields.octets]
      have d := real.2 i hp (by omega)
      have d' : Describes (p.atoms.val[i]'hp) (s.segments.val[i]'hs).bytes.val := by
        rw [← hxget]
        exact d
      rw [atom] at d'
      exact d'
    refine ⟨?_, validIDs⟩
    refine ⟨by omega, by omega, pfxCompat, ?_⟩
    omega

theorem reaches_iff_realizes (p : domain.Pattern) (s : name.Name) (valid : ValidPrefixIDs p s) :
    Reaches p s ↔ ∃ x : Path, Realizes p x ∧
      s.segments.val.map NameFields.octets <+: x ∧ BoundedPath x :=
  ⟨fun reach => (reaches_with_valid_ids_iff_realizes p s).mp ⟨reach, valid⟩,
    fun exists_path => ((reaches_with_valid_ids_iff_realizes p s).mpr exists_path).1⟩

theorem pattern_reaches_iff_realizes (p : domain.Pattern) (s : name.Name)
    (valid : ValidPrefixIDs p s) :
    domain.Pattern.reaches p s = .ok true ↔
      ∃ x : Path, Realizes p x ∧
        s.segments.val.map NameFields.octets <+: x ∧ BoundedPath x := by
  obtain ⟨b, exec, meaning⟩ := pattern_reaches p s
  rw [exec, Result.ok.injEq, meaning, reaches_iff_realizes p s valid]

theorem pattern_matches_iff_realizes (p : domain.Pattern) (s : name.Name)
    (valid : ValidPrefixIDs p s) :
    domain.Pattern.matches p s = .ok true ↔
      Realizes p (s.segments.val.map NameFields.octets) ∧
        BoundedPath (s.segments.val.map NameFields.octets) := by
  obtain ⟨b, exec, meaning⟩ := pattern_matches p s
  rw [exec, Result.ok.injEq, meaning]
  constructor
  · rintro ⟨reach, lengthEq⟩
    obtain ⟨x, real, below, bounded⟩ := (reaches_iff_realizes p s valid).mp reach
    have lenEq : (s.segments.val.map NameFields.octets).length = x.length := by
      simp only [List.length_map]
      rw [← real.1]
      exact lengthEq
    have same : x = s.segments.val.map NameFields.octets := by
      have hp := List.prefix_iff_eq_take.mp below
      rw [lenEq, List.take_length] at hp
      exact hp.symm
    exact ⟨same ▸ real, same ▸ bounded⟩
  · rintro ⟨real, bounded⟩
    refine ⟨(reaches_iff_realizes p s valid).mpr
      ⟨s.segments.val.map NameFields.octets, real, List.prefix_rfl, bounded⟩, ?_⟩
    simpa only [List.length_map] using real.1.symm

theorem key_reaches_iff_realizes (k : descriptor.Key) (s : name.Name)
    (valid : ∀ p ∈ k.patterns.val, ValidPrefixIDs p s) :
    descriptor.Key.reaches k s = .ok true ↔
      ∃ x : Path, Domain k.patterns.val x ∧
        s.segments.val.map NameFields.octets <+: x ∧ BoundedPath x := by
  obtain ⟨b, exec, meaning⟩ := key_reaches k s
  rw [exec, Result.ok.injEq, meaning]
  constructor
  · rintro ⟨p, member, reach⟩
    obtain ⟨x, realizes, below, bounded⟩ :=
      (reaches_iff_realizes p s (valid p member)).mp reach
    exact ⟨x, ⟨p, member, realizes⟩, below, bounded⟩
  · rintro ⟨x, ⟨p, member, realizes⟩, below, bounded⟩
    exact ⟨p, member, (reaches_iff_realizes p s (valid p member)).mpr
      ⟨x, realizes, below, bounded⟩⟩

/-- A concrete match remains reachable at every segment prefix. -/
theorem pattern_reaches_of_match {p : domain.Pattern} {s t : name.Name}
    (matched : domain.Pattern.matches p t = .ok true) (ancestor : Covers s t)
    (nonempty : NonemptySegments t) : domain.Pattern.reaches p s = .ok true := by
  obtain ⟨b, exec, meaning⟩ := pattern_matches p t
  have bound := meaning.mp (Result.ok.inj (exec.symm.trans matched))
  obtain ⟨b, exec, meaning⟩ := pattern_reaches p s
  exact exec.trans (congrArg Result.ok (meaning.mpr (bound.1.above ancestor nonempty)))

/-- When a key contains the normalized binding domain from §4.2 rule 6,
    every ancestor of a bound target reaches the key (§3.3). -/
theorem key_reaches_of_binding {binding : descriptor.Binding} {k : descriptor.Key}
    {s t : name.Name} (included : ∀ p ∈ binding.patterns.val, p ∈ k.patterns.val)
    (bound : ∃ p ∈ binding.patterns.val, Binds p t) (ancestor : Covers s t)
    (nonempty : NonemptySegments t) : descriptor.Key.reaches k s = .ok true := by
  obtain ⟨p, member, binds⟩ := bound
  obtain ⟨b, exec, meaning⟩ := key_reaches k s
  exact exec.trans (congrArg Result.ok (meaning.mpr
    (reached_if_applicable ⟨p, included p member, binds⟩ ancestor nonempty)))

section

private def octets (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide) :
    Str :=
  ⟨⟨bytes.map (UScalar.wrap .U8), by simpa using fits⟩⟩

private def teams : Str := octets [116, 101, 97, 109, 115]
private def widgets : Str := octets [119, 105, 100, 103, 101, 116, 115]
private def settings : Str := octets [115, 101, 116, 116, 105, 110, 103, 115]
private def idB : Str := octets [66]
private def idB2 : Str := octets [66, 50]
private def idW : Str := octets [119, 49]
private def teamVar : Str := octets [116, 101, 97, 109]
private def parentVar : Str := octets [112, 97, 114, 101, 110, 116]
private def widgetVar : Str := octets [119, 105, 100, 103, 101, 116]

private def root : name.Name := ⟨Str.ofBytes [], Vec.new Str⟩
private def teamB : name.Name := ⟨Str.ofBytes [116, 101, 97, 109, 115, 47, 66], ⟨[teams, idB], by decide⟩⟩
private def teamB2 : name.Name := ⟨Str.ofBytes [116, 101, 97, 109, 115, 47, 66, 50], ⟨[teams, idB2], by decide⟩⟩
private def widgetCollection : name.Name := ⟨Str.ofBytes [116, 101, 97, 109, 115, 47, 66, 47, 119, 105, 100, 103, 101, 116, 115], ⟨[teams, idB, widgets], by decide⟩⟩
private def widgetB : name.Name := ⟨Str.ofBytes [116, 101, 97, 109, 115, 47, 66, 47, 119, 105, 100, 103, 101, 116, 115, 47, 119, 49], ⟨[teams, idB, widgets, idW], by decide⟩⟩
private def settingsB : name.Name := ⟨Str.ofBytes [116, 101, 97, 109, 115, 47, 66, 47, 115, 101, 116, 116, 105, 110, 103, 115], ⟨[teams, idB, settings], by decide⟩⟩
private def rootPattern : domain.Pattern := ⟨Vec.new domain.Atom⟩
private def widgetPattern : domain.Pattern :=
  ⟨⟨[.Literal teams, .Id teamVar, .Literal widgets, .Id widgetVar], by decide⟩⟩
private def renamedWidgetPattern : domain.Pattern :=
  ⟨⟨[.Literal teams, .Id parentVar, .Literal widgets, .Id widgetVar], by decide⟩⟩
private def restrictedWidgetPattern : domain.Pattern :=
  ⟨⟨[.Literal teams, .Literal idB, .Literal widgets, .Id widgetVar], by decide⟩⟩
private def otherWidgetPattern : domain.Pattern :=
  ⟨⟨[.Literal teams, .Literal idB2, .Literal widgets, .Id widgetVar], by decide⟩⟩
private def settingsPattern : domain.Pattern :=
  ⟨⟨[.Literal teams, .Id teamVar, .Literal settings], by decide⟩⟩

example : domain.Pattern.reaches rootPattern root = .ok true := rfl
example : domain.Pattern.reaches rootPattern teamB = .ok false := rfl
example : domain.Pattern.reaches widgetPattern teamB = .ok true := rfl
example : domain.Pattern.reaches widgetPattern teamB2 = .ok true := rfl
example : domain.Pattern.reaches restrictedWidgetPattern teamB2 = .ok false := rfl
example : domain.Pattern.reaches widgetPattern settingsB = .ok false := rfl
example : domain.Pattern.matches widgetPattern widgetB = .ok true := rfl
example : domain.Pattern.matches widgetPattern teamB = .ok false := rfl
example : domain.Pattern.matches rootPattern root = .ok true := rfl

example : domain.Pattern.covered_by widgetPattern root = .ok true := rfl
example : domain.Pattern.covered_by widgetPattern teamB = .ok false := rfl
example : domain.Pattern.covered_by restrictedWidgetPattern teamB = .ok true := rfl
example : domain.Pattern.covered_by restrictedWidgetPattern teamB2 = .ok false := rfl
example : domain.Pattern.covered_by settingsPattern widgetB = .ok false := rfl

example : domain.Pattern.overlaps widgetPattern renamedWidgetPattern = .ok true := rfl
example : domain.Pattern.overlaps widgetPattern restrictedWidgetPattern = .ok true := rfl
example : domain.Pattern.overlaps restrictedWidgetPattern otherWidgetPattern = .ok false := rfl
example : domain.Pattern.overlaps widgetPattern settingsPattern = .ok false := rfl
example : domain.Pattern.overlaps rootPattern rootPattern = .ok true := rfl

private def widgetKey (patterns : Vec domain.Pattern) : descriptor.Key :=
  ⟨⟨octets [119, 105, 100, 103, 101, 116, 115, 46, 103, 101, 116], widgets,
    octets [103, 101, 116], .Read, false⟩, patterns⟩

example : descriptor.Key.reaches (widgetKey ⟨[rootPattern], by decide⟩) teamB = .ok false := rfl
example : descriptor.Key.reaches (widgetKey ⟨[], by decide⟩) root = .ok false := rfl
example : descriptor.Key.reaches (widgetKey ⟨[rootPattern, widgetPattern], by decide⟩)
    teamB = .ok true := rfl

private def widgetResource (patterns : Vec domain.Pattern) : descriptor.Resource :=
  ⟨widgets, octets [], widgetVar, octets [110, 97, 109, 101], widgets, widgets, patterns⟩

private def widgetCatalog (resources : Vec descriptor.Resource) : descriptor.Catalog :=
  ⟨octets [], none, resources, Vec.new _, Vec.new _,
    ⟨octets [], descriptor.extensions.AuthzExtensions.REFERENCE, false,
      Vec.new _, Vec.new _, Vec.new _, Vec.new _, Vec.new _, ⟨Vec.new _, Vec.new _⟩, ⟨Vec.new _, Vec.new _⟩, ⟨Vec.new _, Vec.new _⟩,
      ⟨Vec.new _, Vec.new _, Vec.new _, Vec.new _, Vec.new _, Vec.new _, Vec.new _⟩⟩⟩

private def regularWidget := widgetResource ⟨[widgetPattern], by decide⟩
private def singletonSettings := widgetResource ⟨[settingsPattern], by decide⟩
private def catalog := widgetCatalog ⟨[singletonSettings, regularWidget], by decide⟩

example : descriptor.Resource.has_resource_at regularWidget root = .ok true := rfl
example : descriptor.Resource.has_resource_at regularWidget teamB = .ok true := rfl
example : descriptor.Resource.has_resource_at regularWidget widgetCollection = .ok false := rfl
example : descriptor.Resource.has_resource_at singletonSettings settingsB = .ok true := rfl
example : descriptor.Resource.has_resource_at singletonSettings widgetB = .ok false := rfl
example : descriptor.Resource.has_resource_at (widgetResource ⟨[], by decide⟩)
    teamB = .ok false := rfl
example : descriptor.Catalog.is_resource catalog root = .ok false := rfl
example : descriptor.Catalog.is_resource catalog widgetCollection = .ok false := rfl
example : descriptor.Catalog.is_resource catalog teamB = .ok true := rfl
example : descriptor.Catalog.is_resource catalog settingsB = .ok true := rfl
private theorem catalog_later_resource : descriptor.Catalog.is_resource catalog widgetB =
    .ok true := rfl
example : descriptor.Catalog.is_resource (widgetCatalog ⟨[], by decide⟩)
    widgetB = .ok false := rfl

#reduce descriptor.Catalog.is_resource catalog widgetB
#reduce descriptor.Catalog.is_resource catalog widgetCollection

#print axioms pattern_reaches
#print axioms pattern_matches
#print axioms pattern_covered_by
#print axioms pattern_overlaps
#print axioms key_reaches
#print axioms resource_has_resource_at
#print axioms catalog_is_resource
#print axioms pattern_reaches_of_match
#print axioms key_reaches_of_binding
#print axioms reaches_with_valid_ids_iff_realizes
#print axioms reaches_iff_realizes
#print axioms pattern_reaches_iff_realizes
#print axioms pattern_matches_iff_realizes
#print axioms key_reaches_iff_realizes
#print axioms catalog_later_resource

end

end AuthzProof.Hierarchy
