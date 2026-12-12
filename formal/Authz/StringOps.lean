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

def dropSuffixChars (pat s : List Char) : Option (List Char) :=
  if pat.isSuffixOf s then some (s.take (s.length - pat.length)) else none

theorem dropSuffix?_eq (s p : String) :
    (s.dropSuffix? p).map Slice.toString = (dropSuffixChars p.toList s.toList).map String.ofList := by
  rw [String.dropSuffix?_eq_dropSuffix?_toSlice]
  by_cases h : p.toList <:+ s.toList
  · have he : s.toSlice.endsWith p = true := by
      rw [Slice.endsWith_string_iff, copy_toSlice]; exact h
    have hne : s.toSlice.dropSuffix? p ≠ none := by
      intro hn
      have hf := Slice.dropSuffix?_eq_none_iff.mp hn
      rw [he] at hf
      exact Bool.noConfusion hf
    obtain ⟨res, hres⟩ := Option.ne_none_iff_exists'.mp hne
    have hcopy := Slice.eq_append_of_dropSuffix?_string_eq_some (s := s.toSlice) hres
    rw [copy_toSlice] at hcopy
    rw [hres]
    simp only [Option.map_some]
    have hreslen : res.copy.toList.length = s.toList.length - p.toList.length := by
      have := congrArg String.toList hcopy
      simp only [String.toList_append] at this
      rw [this, List.length_append]
      omega
    have hreseq : res.toString
        = String.ofList (s.toList.take (s.toList.length - p.toList.length)) := by
      apply String.toList_inj.mp
      rw [Slice.toString, String.toList_ofList]
      have hto := congrArg String.toList hcopy
      simp only [String.toList_append] at hto
      rw [hto]
      rw [show (res.copy.toList ++ p.toList).length - p.toList.length
          = res.copy.toList.length by
        rw [List.length_append]; omega]
      rw [List.take_left]
    rw [hreseq]
    simp only [dropSuffixChars, List.isSuffixOf_iff_suffix, h, ite_true]
    rfl
  · have he : s.toSlice.endsWith p = false := by
      rw [Slice.endsWith_string_eq_false_iff, copy_toSlice]; exact h
    have hnone : s.toSlice.dropSuffix? p = none := by
      rw [Slice.dropSuffix?_eq_none_iff]; exact he
    rw [hnone]
    simp [dropSuffixChars, List.isSuffixOf_iff_suffix, h]

/-- Structural `String.startsWith`. -/
def startsWithS (s p : String) : Bool := startsWithChars p.toList s.toList

theorem startsWithS_eq (s p : String) : startsWithS s p = s.startsWith p :=
  (startsWith_eq s p).symm

/-- Structural `String.dropPrefix` (as the copied string). -/
def dropPrefixS (s p : String) : String := String.ofList (dropPrefixChars p.toList s.toList)

theorem dropPrefixS_eq (s p : String) : dropPrefixS s p = (s.dropPrefix p).toString :=
  (dropPrefix_eq s p).symm

/-- Structural `String.dropSuffix?`. -/
def dropSuffixS? (s p : String) : Option String :=
  (dropSuffixChars p.toList s.toList).map String.ofList

theorem dropSuffixS?_eq (s p : String) :
    dropSuffixS? s p = (s.dropSuffix? p).map Slice.toString :=
  (dropSuffix?_eq s p).symm

/-- Structural `String.contains` for a string pattern. -/
def containsS (s p : String) : Bool := containsStringChars p.toList s.toList

theorem containsS_eq (s p : String) : containsS s p = s.contains p :=
  (containsString_eq s p).symm

/-- Structural `String.contains` for a character. -/
def containsCharS (s : String) (c : Char) : Bool := containsCharChars c s.toList

theorem containsCharS_eq (s : String) (c : Char) : containsCharS s c = s.contains c :=
  (containsChar_eq s c).symm

/-- Structural `String.capitalize`. -/
def capitalizeS (s : String) : String := String.ofList (capitalizeChars s.toList)

theorem capitalizeS_eq (s : String) : capitalizeS s = s.capitalize :=
  (capitalize_eq s).symm

/-- Structural `String.intercalate`. -/
def intercalateS (sep : String) (l : List String) : String :=
  String.ofList (intercalateChars sep.toList (l.map String.toList))

theorem intercalateS_eq (sep : String) (l : List String) : intercalateS sep l = sep.intercalate l :=
  (intercalate_eq sep l).symm

end StringOps

end Authz
