module
public import AuthzProof.Laws

/-! Exact spelling and segment-prefix geometry within one service (§3.4).
The laws quantify over the translated types, without requiring prior parsing,
a name-length limit, or catalog evidence. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter
namespace AuthzProof

-- Every continuation consumes one left element and advances the right index.
-- Testing the end of the iterator uses the final unit of the generated `length + 1` budget.
private theorem indexedPrefixRuns {α : Type} [DecidableEq α] (right : Slice α)
    (body : Iter α × Std.Usize → Result (ControlFlow (Iter α × Std.Usize) Bool))
    (empty : ∀ i, body (⟨[]⟩, i) = .ok (.done true))
    (different : ∀ x xs i (h : i.val < right.val.length), x ≠ right.val[i.val] →
      body (⟨x :: xs⟩, i) = .ok (.done false))
    (same : ∀ x xs i (h : i.val < right.val.length), x = right.val[i.val] →
      ∃ j : Std.Usize, j.val = i.val + 1 ∧ body (⟨x :: xs⟩, i) = .ok (.cont (⟨xs⟩, j)))
    (xs : List α) (i : Std.Usize) (fits : i.val + xs.length ≤ right.val.length) :
    ∃ n b, n ≤ xs.length + 1 ∧ Runs body (⟨xs⟩, i) n (.ok b) ∧
      (b = true ↔ xs <+: right.val.drop i.val) := by
  induction xs generalizing i with
  | nil => exact ⟨1, true, Nat.le_refl _, .done (empty i), by simp⟩
  | cons x xs ih =>
    have hi : i.val < right.val.length := by simp only [List.length_cons] at fits; omega
    by_cases head : x = right.val[i.val]
    · obtain ⟨j, hj, step⟩ := same x xs i hi head
      obtain ⟨n, b, bound, run, meaning⟩ := ih j (by simp only [List.length_cons] at fits; omega)
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont step run, ?_⟩
      rw [meaning, List.drop_eq_getElem_cons hi, List.cons_prefix_cons, head, hj, eq_self, true_and]
    · refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done (different x xs i hi head), ?_⟩
      rw [List.drop_eq_getElem_cons hi, List.cons_prefix_cons]
      simp [head]

private theorem equalLoop (xs : List Std.U8) (right : Slice Std.U8) (i : Std.Usize)
    (fits : i.val + xs.length ≤ right.val.length) :
    ∃ b, name.equal_loop ⟨xs⟩ right i = .ok b ∧
      (b = true ↔ xs <+: right.val.drop i.val) := by
  let body := fun (it, pos) => name.equal_loop.body right it pos
  obtain ⟨n, b, hn, run, meaning⟩ := indexedPrefixRuns right body (fun _ => rfl)
    (by
      intro x tail pos h different
      have cmp : (x != right.val[pos.val]) = true := bne_iff_ne.mpr different
      simp only [body, name.equal_loop.body, IteratorSliceIter.next_cons, bind_ok,
        Slice.index_usize_of_lt _ _ h, cmp, ite_true])
    (by
      intro x tail pos h same
      have cmp : (x != right.val[pos.val]) = false := bne_eq_false_iff_eq.mpr same
      have safe : pos.val + 1 < UScalarTy.Usize.size := by have := right.bound; omega
      have inc := UScalar.add_of_lt pos (⟨1, by decide⟩ : Std.Usize) safe
      refine ⟨⟨pos.val + 1, safe⟩, rfl, ?_⟩
      simp only [body, name.equal_loop.body, IteratorSliceIter.next_cons, bind_ok,
        Slice.index_usize_of_lt _ _ h, cmp, Bool.false_eq_true, ite_false, inc])
    xs i fits
  exact ⟨b, run.iterate_eq hn, meaning⟩

/-- Equal bytes in order, with a full result even on invalid UTF-8 bytes. -/
theorem equalBytes (left right : Slice Std.U8) :
    name.equal left right = .ok (decide (left.val = right.val)) := by
  by_cases lengths : left.val.length = right.val.length
  · have lengths' : left.len = right.len := UScalar.val_inj lengths
    obtain ⟨b, exec, meaning⟩ := equalLoop left.val right ⟨0, by decide⟩ (by simp [lengths])
    have eq : b = true ↔ left.val = right.val := by
      change b = true ↔ left.val <+: right.val.drop 0 at meaning
      rw [List.drop_zero] at meaning
      exact meaning.trans ⟨fun p => p.eq_of_length lengths, fun h => h ▸ List.prefix_rfl⟩
    have result : b = decide (left.val = right.val) := by cases b <;> simp_all
    simp only [name.equal, lengths', bne_self_eq_false, Bool.false_eq_true, ite_false,
      core.slice.iter.into_iter_eq_ok, bind_ok, exec, result]
  · have unequal : left.len ≠ right.len := fun h => lengths (congrArg UScalar.val h)
    have bytes : left.val ≠ right.val := fun h => lengths (congrArg List.length h)
    simp [name.equal, bne_iff_ne.mpr unequal, bytes]

theorem textAsBytes (value : name.Text) : name.Text.as_bytes value = .ok value := rfl

theorem textIsEmpty (value : name.Text) :
    name.Text.is_empty value = .ok (decide (value.val = [])) := by
  change Result.ok value.val.isEmpty = _
  cases value.val <;> simp

theorem textIs (value : name.Text) (bytes : Slice Std.U8) :
    name.Text.is value bytes = .ok (decide (value.val = bytes.val)) :=
  equalBytes value bytes

theorem textEquality : TextEquality := by
  intro a b
  change name.equal a b = _
  rw [equalBytes]
  by_cases h : a = b
  · subst b
    simp
  · have hb : a.val ≠ b.val := fun bytes => h (Slice.val_inj bytes)
    simp [h, hb]

theorem nameRoot : name.Name.root = .ok ⟨Vec.new name.Text⟩ := rfl

theorem nameSegments (value : name.Name) :
    name.Name.impl.segments value = .ok value.segments := rfl

theorem nameIsRoot (value : name.Name) :
    name.Name.is_root value = .ok (decide (value.segments.val = [])) := by
  change Result.ok value.segments.val.isEmpty = _
  cases value.segments.val <;> simp

private theorem coversLoop (xs : List name.Text) (right : Vec name.Text) (i : Std.Usize)
    (fits : i.val + xs.length ≤ right.val.length) :
    ∃ b, name.Name.covers_loop ⟨xs⟩ right i = .ok b ∧
      (b = true ↔ xs <+: right.val.drop i.val) := by
  let body := fun (it, pos) => name.Name.covers_loop.body right it pos
  obtain ⟨n, b, hn, run, meaning⟩ := indexedPrefixRuns right body (fun _ => rfl)
    (by
      intro x tail pos h different
      simp [body, name.Name.covers_loop.body, Vec.index_usize_eq,
        Slice.index_usize_of_lt right pos h, core.cmp.PartialEq.ne.trait_default,
        textEquality x right.val[pos.val], different])
    (by
      intro x tail pos h same
      have safe : pos.val + 1 < UScalarTy.Usize.size := by have := right.bound; omega
      have inc := UScalar.add_of_lt pos (⟨1, by decide⟩ : Std.Usize) safe
      refine ⟨⟨pos.val + 1, safe⟩, rfl, ?_⟩
      simp [body, name.Name.covers_loop.body, Vec.index_usize_eq,
        Slice.index_usize_of_lt right pos h, core.cmp.PartialEq.ne.trait_default,
        same, textEquality right.val[pos.val] right.val[pos.val], inc])
    xs i fits
  exact ⟨b, run.iterate_eq hn, meaning⟩

theorem prefixTest : PrefixTest := by
  intro scope target
  by_cases longer : target.segments.val.length < scope.segments.val.length
  · have noCover : ¬ Covers scope target :=
      fun h => Nat.not_le_of_gt longer h.length_le
    refine ⟨false, ?_, by simp [noCover]⟩
    exact ite_eq_left (show target.segments.len < scope.segments.len from longer)
  · obtain ⟨b, exec, meaning⟩ :=
      coversLoop scope.segments.val target.segments ⟨0, by decide⟩
        (by simpa using Nat.le_of_not_gt longer)
    refine ⟨b, ?_, ?_⟩
    · unfold name.Name.covers
      simp only [ite_eq_right (show ¬target.segments.len < scope.segments.len from longer)]
      simpa only [nameSegments, core.slice.iter.into_iter_eq_ok, bind_ok] using exec
    · simpa [Covers] using meaning

private theorem nameEqOfSegments {a b : name.Name} (h : a.segments.val = b.segments.val) :
    a = b := by
  cases a
  cases b
  exact congrArg name.Name.mk (Slice.val_inj h)

theorem nameEquality (a b : name.Name) :
    name.Name.Insts.CoreCmpPartialEqName.eq a b =
      .ok (decide (a.segments.val = b.segments.val)) := by
  by_cases lengths : a.segments.val.length = b.segments.val.length
  · have lengths' : a.segments.len = b.segments.len := UScalar.val_inj lengths
    obtain ⟨result, exec, meaning⟩ := prefixTest a b
    have eq : result = true ↔ a.segments.val = b.segments.val :=
      meaning.trans ⟨fun covers => covers.eq_of_length lengths,
        fun h => show a.segments.val <+: b.segments.val from h ▸ List.prefix_rfl⟩
    have computed : result = decide (a.segments.val = b.segments.val) := by cases result <;> simp_all
    simp [name.Name.Insts.CoreCmpPartialEqName.eq, lengths', exec, computed]
  · have unequal : a.segments.len ≠ b.segments.len := fun h => lengths (congrArg UScalar.val h)
    have ne : a.segments.val ≠ b.segments.val := fun h => lengths (congrArg List.length h)
    simp [name.Name.Insts.CoreCmpPartialEqName.eq, unequal, ne]

theorem nameEqualityTrue (a b : name.Name) :
    name.Name.Insts.CoreCmpPartialEqName.eq a b = .ok true ↔ a = b := by
  rw [nameEquality]
  simp only [Result.ok.injEq, decide_eq_true_eq]
  exact ⟨nameEqOfSegments, congrArg (fun n : name.Name => n.segments.val)⟩

/-- Each segment contributes its own byte sequence; segment boundaries are
preserved, even for arbitrary translated names outside the parsing domain. -/
theorem nameEqualityBytes (a b : name.Name) :
    name.Name.Insts.CoreCmpPartialEqName.eq a b =
      .ok (decide (a.segments.val.map Slice.val = b.segments.val.map Slice.val)) := by
  have eq : (a.segments.val.map Slice.val = b.segments.val.map Slice.val) ↔
      a.segments.val = b.segments.val :=
    List.map_inj_right (fun _ _ h => Slice.val_inj h)
  rw [nameEquality]
  simp only [eq]

theorem coversBytes (scope target : name.Name) :
    name.Name.covers scope target = .ok true ↔
      scope.segments.val.map Slice.val <+: target.segments.val.map Slice.val := by
  obtain ⟨b, exec, meaning⟩ := prefixTest scope target
  rw [exec, Result.ok.injEq, meaning]
  unfold Covers
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take, List.length_map, ← List.map_take]
  exact (List.map_inj_right (fun _ _ h => Slice.val_inj h)).symm

theorem textClone (value : name.Text) :
    name.Text.Insts.CoreCloneClone.clone value = .ok value := by
  have copy : alloc.vec.CloneVec.clone core.clone.CloneU8 value = .ok value :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (by intros; rfl)
  simp only [name.Text.Insts.CoreCloneClone.clone, copy, bind_ok]

theorem nameClone (value : name.Name) :
    name.Name.Insts.CoreCloneClone.clone value = .ok value := by
  have copy : alloc.vec.CloneVec.clone name.Text.Insts.CoreCloneClone value.segments =
      .ok value.segments :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun x _ => textClone x)
  cases value
  simp only [name.Name.Insts.CoreCloneClone.clone, copy, bind_ok]

private theorem prefixLoopRuns (limit : Std.Usize) (xs : List name.Text) (built : Vec name.Text)
    (fits : built.val.length + xs.length < UScalarTy.Usize.size)
    (notPast : built.val.length ≤ limit.val) :
    ∃ n out, n ≤ xs.length + 1 ∧
      Runs (fun (it, acc) => name.Name.prefix_loop.body limit it acc)
        (⟨xs⟩, built) n (.ok out) ∧
      out.val = built.val ++ xs.take (limit.val - built.val.length) := by
  induction xs generalizing built with
  | nil => exact ⟨1, built, Nat.le_refl _, .done rfl, by simp⟩
  | cons x xs ih =>
    by_cases atLimit : built.val.length = limit.val
    · have stop : built.len = limit := UScalar.val_inj atLimit
      refine ⟨1, built, Nat.succ_le_succ (Nat.zero_le _), .done ?_, by simp [atLimit]⟩
      simp [name.Name.prefix_loop.body, stop]
    · have more : built.val.length < limit.val := Nat.lt_of_le_of_ne notPast atLimit
      have keep : built.len ≠ limit := fun h => atLimit (congrArg UScalar.val h)
      have room : built.val.length + 1 < UScalarTy.Usize.size := by
        simp only [List.length_cons] at fits
        omega
      let next : Vec name.Text := ⟨built.val ++ [x], by simpa using room⟩
      have step : name.Name.prefix_loop.body limit ⟨x :: xs⟩ built =
          .ok (.cont (⟨xs⟩, next)) := by
        simp only [name.Name.prefix_loop.body, IteratorSliceIter.next_cons, bind_ok,
          ite_eq_right keep, textClone, Vec.push_eq_ok_iff.mpr (show next.val = _ from rfl)]
      have size : next.val.length = built.val.length + 1 := by simp [next]
      have restFits : next.val.length + xs.length < UScalarTy.Usize.size := by
        simp only [List.length_cons] at fits
        omega
      obtain ⟨n, out, bound, run, result⟩ := ih next restFits (by omega)
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont step run, ?_⟩
      have takeMore : limit.val - built.val.length = (limit.val - next.val.length) + 1 := by
        omega
      rw [result, takeMore, List.take_succ_cons]
      simp [next, List.append_assoc]

/-- The copy stops at the requested length or the end, whichever comes first. -/
theorem namePrefix (value : name.Name) (limit : Std.Usize) :
    name.Name.prefix value limit = .ok ⟨⟨value.segments.val.take limit.val,
      Nat.lt_of_le_of_lt (by rw [List.length_take]; exact Nat.min_le_right ..)
        value.segments.bound⟩⟩ := by
  obtain ⟨n, out, bound, run, result⟩ :=
    prefixLoopRuns limit value.segments.val (Vec.new name.Text) (by simp [value.segments.bound])
      (by simp)
  have exec : name.Name.prefix_loop ⟨value.segments.val⟩ limit (Vec.new name.Text) =
      .ok out := run.iterate_eq bound
  simp only [name.Name.prefix, nameSegments, into_iter_eq_ok, bind_ok, exec]
  congr 2
  exact Slice.val_inj (by simpa using result)

/-- Section 4.2 rule 6: on a matched pattern, remove the final collection
and ID pair, or the final singleton literal. A top-level parent is root. -/
theorem nameParent (value : name.Name) :
    let n := value.segments.val.length
    let keep := n - (if n % 2 = 0 then 2 else 1)
    name.Name.parent value = .ok ⟨⟨value.segments.val.take keep,
      Nat.lt_of_le_of_lt (by rw [List.length_take]; exact Nat.min_le_right ..)
        value.segments.bound⟩⟩ := by
  dsimp only
  let n := value.segments.len
  let zero : Std.Usize := ⟨0, by decide⟩
  let one : Std.Usize := ⟨1, by decide⟩
  let two : Std.Usize := ⟨2, by decide⟩
  change (if n = zero then name.Name.root else do
    let rem ← n % two
    let suffix ← if rem = zero then Result.ok two else Result.ok one
    let keep ← n - suffix
    name.Name.prefix value keep) = _
  by_cases empty : n.val = 0
  · have h : n = zero := UScalar.val_inj empty
    have size : value.segments.val.length = 0 := empty
    rw [ite_eq_left h, nameRoot]
    congr 2
    apply Slice.val_inj
    simp [size, Vec.new]
  · have nonzero : n ≠ zero := fun eq => empty (congrArg UScalar.val eq)
    let rem : Std.Usize := ⟨n.val % 2, Nat.lt_of_le_of_lt (Nat.mod_le ..) n.bound⟩
    have modulo : n % two = Result.ok rem := UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
    rw [ite_eq_right nonzero, modulo]
    simp only [bind_ok]
    by_cases even : n.val % 2 = 0
    · have remainder : rem = zero := UScalar.val_inj even
      have enough : two.val ≤ n.val := by
        apply Nat.le_of_not_gt
        intro small
        exact empty ((Nat.mod_eq_of_lt small).symm.trans even)
      have parity : value.segments.val.length % 2 = 0 := even
      simp only [ite_eq_left remainder, UScalar.sub_of_le n two enough, bind_ok, namePrefix,
        Result.ok.injEq, name.Name.mk.injEq, Slice.eq_iff_val_eq, ite_eq_left parity] <;> rfl
    · have remainder : rem ≠ zero := fun eq => even (congrArg UScalar.val eq)
      have enough : one.val ≤ n.val := Nat.pos_of_ne_zero empty
      have parity : value.segments.val.length % 2 ≠ 0 := even
      simp only [ite_eq_right remainder, UScalar.sub_of_le n one enough, bind_ok, namePrefix,
        Result.ok.injEq, name.Name.mk.injEq, Slice.eq_iff_val_eq, ite_eq_right parity] <;> rfl

/-- The same rule for a declared pattern, or for a range of names whose known
IDs are literals. -/
theorem pattern_parent (p : domain.Pattern) :
    descriptor.geometry.Pattern.parent p = .ok
      ⟨⟨p.atoms.val.take (p.atoms.val.length - if p.atoms.val.length % 2 = 0 then 2 else 1),
        Nat.lt_of_le_of_lt (List.length_take_le' ..) p.atoms.bound⟩⟩ := by
  have pop (v : Vec domain.Atom) : ∃ o w, Vec.pop v = .ok (o, w) ∧ w.val = v.val.take (v.val.length - 1) := by
    exact ⟨_, _, Vec.pop_eq v, List.dropLast_eq_take⟩
  have copy : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => by
      cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]
  obtain ⟨o, v, once, hv⟩ := pop p.atoms
  obtain ⟨o', w, twice, hw⟩ := pop v
  let one : Std.Usize := ⟨1, by decide⟩
  let two : Std.Usize := ⟨2, by decide⟩
  have rem : p.atoms.len % two =
      Result.ok ⟨p.atoms.val.length % 2, Nat.lt_of_le_of_lt (Nat.mod_le ..) p.atoms.bound⟩ :=
    UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
  unfold descriptor.geometry.Pattern.parent
  simp only [copy, bind_ok, once, twice]
  change (do
    let i ← p.atoms.len % two
    if i = one then Result.ok (domain.Pattern.mk v) else Result.ok (domain.Pattern.mk w)) = _
  rw [rem, bind_ok]
  by_cases even : p.atoms.val.length % 2 = 0
  · rw [ite_eq_right fun e => absurd (even.symm.trans (congrArg UScalar.val e)) (by decide)]
    refine congrArg (fun a => Result.ok (domain.Pattern.mk a)) (Slice.val_inj ?_)
    rw [hw, hv, List.take_take, List.length_take]; simp only [ite_eq_left even]; congr 1; omega
  · rw [ite_eq_left (UScalar.val_inj (show p.atoms.val.length % 2 = 1 by omega))]
    refine congrArg (fun a => Result.ok (domain.Pattern.mk a)) (Slice.val_inj ?_)
    simp only [ite_eq_right even]; exact hv

section

private def octets (values : List Nat) (fits : values.length < UScalarTy.Usize.size := by decide) :
    Slice Std.U8 := ⟨values.map (UScalar.wrap .U8), by simpa using fits⟩

private def companies : name.Text := octets [99, 111, 109, 112, 97, 110, 105, 101, 115]
private def teams : name.Text := octets [116, 101, 97, 109, 115]
private def widgets : name.Text := octets [119, 105, 100, 103, 101, 116, 115]
private def settings : name.Text := octets [115, 101, 116, 116, 105, 110, 103, 115]
private def idA : name.Text := octets [65]
private def idB : name.Text := octets [66]
private def idB2 : name.Text := octets [66, 50]
private def w1 : name.Text := octets [119, 49]

private def root : name.Name := ⟨⟨[], by decide⟩⟩
private def companyA : name.Name := ⟨⟨[companies, idA], by decide⟩⟩
private def teamB : name.Name := ⟨⟨[companies, idA, teams, idB], by decide⟩⟩
private def teamB2 : name.Name := ⟨⟨[companies, idA, teams, idB2], by decide⟩⟩
private def teamWidget : name.Name := ⟨⟨[companies, idA, teams, idB, widgets, w1], by decide⟩⟩
private def teamSettings : name.Name := ⟨⟨[companies, idA, teams, idB, settings], by decide⟩⟩

example : name.equal (octets [255]) (octets [255]) = .ok true := rfl
example : name.equal (octets [65, 66]) (octets [65, 67]) = .ok false := rfl
example : name.Text.is idB idB2 = .ok false := rfl
example : name.Text.is (octets [195, 169]) (octets [101, 204, 129]) = .ok false := rfl
example : name.Text.as_bytes idB2 = .ok (octets [66, 50]) := rfl
example : name.Text.is_empty ⟨[], by decide⟩ = .ok true := rfl
example : name.Text.is_empty idB = .ok false := rfl

example : name.Name.root = .ok root := rfl
example : name.Name.is_root root = .ok true := rfl
example : name.Name.is_root teamB = .ok false := rfl
example : name.Name.impl.segments root = .ok ⟨[], by decide⟩ := rfl
example : name.Name.impl.segments teamB = .ok ⟨[companies, idA, teams, idB], by decide⟩ := rfl
example : name.Name.parse ⟨[], by decide⟩ = .ok (.Err .InvalidSegment) := rfl
example : name.Name.parse (octets [237, 160, 128]) = .ok (.Err .InvalidUtf8) := rfl
example :
    name.Name.parse (octets [99, 111, 109, 112, 97, 110, 105, 101, 115, 47, 65, 47,
      116, 101, 97, 109, 115, 47, 66]) = .ok (.Ok teamB) := rfl

example : name.Name.covers teamB teamB2 = .ok false := rfl
example : name.Name.covers teamB teamWidget = .ok true := rfl
example : name.Name.covers teamWidget teamB = .ok false := rfl
example : name.Name.covers root teamB = .ok true := rfl
example : name.Name.covers teamB root = .ok false := rfl
example : name.Name.covers root root = .ok true := rfl
example : name.Name.Insts.CoreCmpPartialEqName.eq teamB teamB2 = .ok false := rfl
example : name.Name.Insts.CoreCmpPartialEqName.eq teamB teamWidget = .ok false := rfl
example : name.Name.Insts.CoreCmpPartialEqName.eq teamB teamB = .ok true := rfl
example : name.Name.Insts.CoreCmpPartialEqName.eq root root = .ok true := rfl

example : name.Name.prefix teamWidget ⟨4, by decide⟩ = .ok teamB := rfl
example : name.Name.prefix teamWidget ⟨0, by decide⟩ = .ok root := rfl
example : name.Name.prefix teamWidget ⟨18446744073709551615, by decide⟩ = .ok teamWidget := rfl
example : name.Name.parent teamWidget = .ok teamB := rfl
example : name.Name.parent teamSettings = .ok teamB := rfl
example : name.Name.parent companyA = .ok root := rfl
example : name.Name.parent root = .ok root := rfl

-- Flattened spelling is not injective on arbitrary translated constructors.
private def emptySegment : name.Name := ⟨⟨[⟨[], by decide⟩], by decide⟩⟩
example : name.Name.to_bytes emptySegment = .ok ⟨[], by decide⟩ := rfl
example : name.Name.to_bytes root = .ok ⟨[], by decide⟩ := rfl
example : name.Name.Insts.CoreCmpPartialEqName.eq emptySegment root = .ok false := rfl

end
end AuthzProof
