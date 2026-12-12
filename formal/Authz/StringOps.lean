import Authz.StringSplit

/-!
Structural `List Char` replacements for `String` primitives whose compiled
implementations the kernel cannot reduce, each intended to be connected to the
core definition by a proved equivalence.

`startsWithChars` is the prefix test; `String.startsWith` is bridged through the
core `startsWith_string_iff` characterization on slices.
-/

open String

namespace Authz

namespace StringOps

/-- Structural prefix test over `List Char`. -/
def startsWithChars (pat s : List Char) : Bool := pat.isPrefixOf s

theorem startsWith_eq (s p : String) :
    s.startsWith p = startsWithChars p.toList s.toList := by
  have h : s.startsWith p = true ↔ p.toList.isPrefixOf s.toList = true := by
    rw [String.startsWith_string_iff, List.isPrefixOf_iff_prefix]
  revert h
  cases s.startsWith p <;> cases hp : p.toList.isPrefixOf s.toList <;>
    simp_all [startsWithChars]

/-- Structural prefix removal over `List Char`, matching `String.dropPrefix`. -/
def dropPrefixChars (pat s : List Char) : List Char :=
  if pat.isPrefixOf s then s.drop pat.length else s

theorem dropPrefix_eq (s p : String) :
    (s.dropPrefix p).toString = String.ofList (dropPrefixChars p.toList s.toList) := by
  by_cases hpre : p.toList <+: s.toList
  · have hs : s.startsWith p = true := String.startsWith_string_iff.mpr hpre
    have hsome : (s.skipPrefix? p).isSome = true := by
      rw [String.skipPrefix?_eq_skipPrefix?_toSlice]
      simp only [Option.isSome_map, Slice.isSome_skipPrefix?]
      exact hs
    obtain ⟨pos, hpos⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨t, ht⟩ := String.skipPrefix?_string_eq_some_iff.mp hpos
    have hpos' : s.toSlice.skipPrefix? p = some pos.toSlice := by
      rw [String.skipPrefix?_toSlice]
      rw [hpos]
      rfl
    have hslice : s.toSlice.dropPrefix p = s.toSlice.sliceFrom pos.toSlice := by
      unfold Slice.dropPrefix
      rw [Slice.dropPrefix?_eq_map_skipPrefix?, hpos']
      rfl
    rw [String.dropPrefix, hslice, Slice.toString, dropPrefixChars,
      show p.toList.isPrefixOf s.toList = true from List.isPrefixOf_iff_prefix.mpr hpre]
    simp only [ite_true]
    have hres : (s.toSlice.sliceFrom pos.toSlice).copy = t :=
      Slice.copy_sliceFrom_eq_iff_exists_splits.mpr ⟨p, ht.toSlice⟩
    rw [hres]
    have h3 := congrArg String.toList ht.eq_append
    simp only [String.toList_append] at h3
    rw [show t = String.ofList t.toList from (String.ofList_toList).symm,
      show s.toList = p.toList ++ t.toList from h3, List.drop_left]
  · have hs : s.startsWith p = false := String.startsWith_string_eq_false_iff.mpr hpre
    have hnone : s.toSlice.skipPrefix? p = none :=
      Slice.skipPrefix?_eq_none_iff.mpr (by simpa using hs)
    rw [String.dropPrefix, Slice.dropPrefix, Slice.dropPrefix?_eq_map_skipPrefix?, hnone]
    simp only [Option.map_none, Option.getD_none]
    rw [Slice.toString, copy_toSlice]
    simp [dropPrefixChars, List.isPrefixOf_iff_prefix, hpre]

/-- Structural substring test over `List Char` (core's own reference implementation). -/
def containsStringChars (pat s : List Char) : Bool := List.isInfixOf_internal pat s

theorem containsString_eq (s p : String) :
    s.contains p = containsStringChars p.toList s.toList :=
  String.contains_string_eq_internal

/-- Structural character containment over `List Char`. -/
def containsCharChars (c : Char) (s : List Char) : Bool := s.any (· == c)

theorem containsChar_eq (s : String) (c : Char) :
    s.contains c = containsCharChars c s.toList := by
  rw [containsCharChars, String.contains_char_eq_contains_beq,
    String.contains_bool_eq]

/-- Structural intercalation over `List Char`. -/
def intercalateChars (sep : List Char) (parts : List (List Char)) : List Char :=
  List.intercalate sep parts

theorem intercalate_eq (sep : String) (parts : List String) :
    sep.intercalate parts
      = String.ofList (intercalateChars sep.toList (parts.map String.toList)) := by
  apply String.toList_injective
  rw [String.toList_intercalate, String.toList_ofList]
  rfl

/-- Structural first-character uppercasing over `List Char`. -/
def capitalizeChars : List Char → List Char
  | [] => []
  | c :: cs => c.toUpper :: cs

theorem offsetBy_add_char (i : String.Pos.Raw) (d : Char) (bo : String.Pos.Raw) :
    i.offsetBy (d + bo) = (i + d).offsetBy bo := by
  apply Pos.Raw.ext
  have h1 : (i.offsetBy (d + bo)).byteIdx = (d + bo).byteIdx + i.byteIdx := Pos.Raw.byteIdx_offsetBy
  have h2 : ((i + d).offsetBy bo).byteIdx = bo.byteIdx + (i + d).byteIdx := Pos.Raw.byteIdx_offsetBy
  have h3 : (d + bo).byteIdx = d.utf8Size + bo.byteIdx := Pos.Raw.byteIdx_char_add
  have h4 : (i + d).byteIdx = i.byteIdx + d.utf8Size := Pos.Raw.byteIdx_add_char
  omega

theorem utf8SetAux_charOffset : ∀ (cs : List Char) (i : String.Pos.Raw) (k : Nat),
    k ≤ cs.length →
      Pos.Raw.utf8SetAux c' cs i (i.offsetBy (charOffset cs k))
        = cs.take k ++ (match cs.drop k with
          | [] => []
          | _ :: rest => c' :: rest)
  | [], i, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [Pos.Raw.utf8SetAux]
  | d :: ds, i, k, hk => by
    cases k with
    | zero => simp [Pos.Raw.utf8SetAux, charOffset]
    | succ k =>
      have hk' : k ≤ ds.length := by simpa using hk
      rw [charOffset_cons, offsetBy_add_char]
      rw [Pos.Raw.utf8SetAux]
      have hlt : i < (i + d) := by
        rw [Pos.Raw.lt_iff]
        have h := Pos.Raw.byteIdx_add_char (p := i) (c := d)
        have := Char.utf8Size_pos d
        omega
      have hle : (i + d) ≤ (i + d).offsetBy (charOffset ds k) := by
        rw [Pos.Raw.le_iff]
        have h := le_foldl_offset (i + d) (ds.take k)
        rwa [← offset_charOffset_foldl] at h
      have hne : i ≠ (i + d).offsetBy (charOffset ds k) :=
        Pos.Raw.ne_of_lt (Pos.Raw.lt_of_lt_of_le hlt hle)
      rw [ite_eq_right hne, utf8SetAux_charOffset ds (i + d) k hk', List.take_succ_cons]
      simp

theorem get_zero_eq_headD (s : String) : (0 : String.Pos.Raw).get s = s.toList.headD default := by
  show Pos.Raw.utf8GetAux s.toList 0 0 = _
  have h := utf8GetAux_charOffset s.toList (0 : String.Pos.Raw) 0 (Nat.zero_le _)
  rw [charOffset_zero, Pos.Raw.offsetBy_zero_left, List.drop_zero] at h
  exact h

theorem capitalize_eq (s : String) :
    s.capitalize = String.ofList (capitalizeChars s.toList) := by
  unfold String.capitalize
  show String.ofList (Pos.Raw.utf8SetAux ((0 : Pos.Raw).get s).toUpper s.toList 0 0)
      = String.ofList (capitalizeChars s.toList)
  congr 1
  rw [get_zero_eq_headD]
  cases hl : s.toList with
  | nil => simp [Pos.Raw.utf8SetAux, capitalizeChars]
  | cons d ds =>
    have h := utf8SetAux_charOffset (c' := d.toUpper) (d :: ds) 0 0 (Nat.zero_le _)
    rw [charOffset_zero, Pos.Raw.offsetBy_zero_left, List.take_zero, List.drop_zero] at h
    simp only [List.headD_cons]
    rw [h]
    simp [capitalizeChars]

end StringOps

end Authz
