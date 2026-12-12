import Lean

open String

namespace Authz

set_option maxHeartbeats 8000000

private def splitOnGo (sep : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, _, acc => [acc.reverse]
  | _, [], acc => [acc.reverse]
  | fuel + 1, c :: rest, acc =>
    if (c :: rest).take sep.length == sep then
      acc.reverse :: splitOnGo sep fuel (rest.drop (sep.length - 1)) []
    else splitOnGo sep fuel rest (c :: acc)

/-- Kernel-reducible analogue of `String.splitOn` for a nonempty separator. -/
def splitOnString (sep s : String) : List String :=
  if sep.isEmpty then [s]
  else (splitOnGo sep.toList s.length s.toList []).map String.ofList

/-- `String.splitOn` always returns at least one part, so the partial accessors
on its result are total. -/
theorem splitOnAux_ne_nil (s sep : String) (b i j : String.Pos.Raw) (r : List String) :
    String.splitOnAux s sep b i j r ≠ [] := by
  fun_induction String.splitOnAux s sep b i j r
  all_goals simp [*]

theorem splitOn_ne_nil (s sep : String) : s.splitOn sep ≠ [] := by
  unfold String.splitOn
  split
  · simp
  · exact splitOnAux_ne_nil s sep 0 0 0 []

theorem getLastD_eq_getLast! (l : List String) (d : String) (h : l ≠ []) :
    l.getLastD d = l.getLast! := by
  cases l with
  | nil => contradiction
  | cons x xs => rfl



/-- Character-level specification of splitting on a nonempty separator. -/
def splitOnGoSpec (sep : List Char) (hsep : sep ≠ []) : List Char → List Char → List (List Char)
  | [], acc => [acc.reverse]
  | c :: rest, acc =>
    if sep.isPrefixOf (c :: rest) then acc.reverse :: splitOnGoSpec sep hsep ((c :: rest).drop sep.length) []
    else splitOnGoSpec sep hsep rest (c :: acc)
termination_by chars _ => chars.length
decreasing_by
  · simp only [List.length_drop, List.length_cons]
    have hpos : 0 < sep.length := by
      have : sep.length ≠ 0 := fun h => hsep (List.eq_nil_of_length_eq_zero h)
      omega
    omega
  · simp

def splitOnSpec (sep : List Char) (hsep : sep ≠ []) (cs : List Char) : List (List Char) :=
  splitOnGoSpec sep hsep cs []

theorem take_eq_iff_isPrefixOf {sep : List Char} {l : List Char} :
    (l.take sep.length == sep) = true ↔ sep.isPrefixOf l := by
  rw [beq_iff_eq, List.isPrefixOf_iff_prefix]
  constructor
  · intro h
    have := List.take_prefix sep.length l
    rwa [h] at this
  · rintro ⟨t, rfl⟩
    simp

theorem drop_length_cons {sep : List Char} {c : Char} {rest : List Char}
    (hsep : sep ≠ []) (h : sep.isPrefixOf (c :: rest)) :
    (c :: rest).drop sep.length = rest.drop (sep.length - 1) := by
  cases sep with
  | nil => contradiction
  | cons x xs =>
    have h' : x = c ∧ xs <+: rest := by simpa using h
    have hx : x = c := h'.1
    subst hx
    rw [List.length_cons, show xs.length + 1 - 1 = xs.length by omega]
    rfl

theorem splitOnGo_eq_spec (sep : List Char) (hsep : sep ≠ []) :
    ∀ (fuel : Nat) (chars acc : List Char), chars.length ≤ fuel →
      splitOnGo sep fuel chars acc = splitOnGoSpec sep hsep chars acc := by
  intro fuel
  induction fuel with
  | zero =>
    intro chars acc hlen
    match chars with
    | [] => simp [splitOnGo, splitOnGoSpec]
    | c :: rest => simp at hlen
  | succ f ih =>
    intro chars acc hlen
    match chars with
    | [] => simp [splitOnGo, splitOnGoSpec]
    | c :: rest =>
      simp only [splitOnGo, splitOnGoSpec]
      split
      · rename_i htake
        have hpre : sep.isPrefixOf (c :: rest) := take_eq_iff_isPrefixOf.mp htake
        simp only [hpre, ite_true]
        have hlen' : (rest.drop (sep.length - 1)).length ≤ f := by
          simp only [List.length_cons] at hlen
          simp only [List.length_drop]
          omega
        rw [drop_length_cons hsep hpre, ih _ _ hlen']
      · rename_i htake
        have hpre : ¬ sep.isPrefixOf (c :: rest) := fun h => htake (take_eq_iff_isPrefixOf.mpr h)
        simp only [hpre]
        exact ih _ _ (by simp only [List.length_cons] at hlen; omega)

theorem splitOnString_eq_spec (sep s : String) (hsep : sep.toList ≠ []) :
    splitOnString sep s = (splitOnSpec sep.toList hsep s.toList).map String.ofList := by
  have empty : sep.isEmpty = false := by
    cases eq : sep.isEmpty
    · rfl
    · exact absurd (String.isEmpty_iff.mp eq) fun h => hsep (by rw [h]; rfl)
  unfold splitOnString
  simp only [empty, Bool.false_eq_true, ite_false]
  rw [splitOnGo_eq_spec sep.toList hsep s.length s.toList [] (by simp [String.length_toList])]
  rfl

/-! Character-index correspondence for `String.Pos.Raw`.

`charOffset cs k` is the byte offset of the first `k` characters of `cs`, folded in
the same accumulator order the `Pos.Raw` operations use, so the `utf8GetAux` /
`next` / `atEnd` / `extract` reference implementations can be stated over plain
`List Char` suffixes. -/

/-- Byte offset of the first `k` characters of `cs`. -/
def charOffset (cs : List Char) (k : Nat) : String.Pos.Raw :=
  (cs.take k).foldl (· + ·) (0 : String.Pos.Raw)

theorem foldl_offset_byteIdx (i : String.Pos.Raw) (cs : List Char) :
    (cs.foldl (· + ·) i).byteIdx = i.byteIdx + (cs.map Char.utf8Size).sum := by
  induction cs generalizing i with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, Pos.Raw.byteIdx_add_char]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem charOffset_byteIdx (cs : List Char) (k : Nat) :
    (charOffset cs k).byteIdx = ((cs.take k).map Char.utf8Size).sum := by
  unfold charOffset
  rw [foldl_offset_byteIdx, Pos.Raw.byteIdx_zero, Nat.zero_add]

theorem charOffset_cons {c : Char} {cs : List Char} {k : Nat} :
    charOffset (c :: cs) (k + 1) = c + charOffset cs k := by
  apply Pos.Raw.ext
  rw [Pos.Raw.byteIdx_char_add, charOffset_byteIdx, charOffset_byteIdx]
  simp only [List.take_succ_cons, List.map_cons, List.sum_cons]

/-- Folding from `i` is offsetting by the fold from zero. -/
theorem offset_charOffset_foldl (i : String.Pos.Raw) (cs : List Char) (k : Nat) :
    i.offsetBy (charOffset cs k) = (cs.take k).foldl (· + ·) i := by
  induction cs generalizing i k with
  | nil => simp [charOffset]
  | cons c cs ih =>
    cases k with
    | zero => simp [charOffset]
    | succ k =>
      rw [charOffset_cons]
      have hassoc : i.offsetBy (c + charOffset cs k)
          = (i + c).offsetBy (charOffset cs k) := by
        apply Pos.Raw.ext
        have h1 : (i.offsetBy (c + charOffset cs k)).byteIdx
            = (c + charOffset cs k).byteIdx + i.byteIdx := Pos.Raw.byteIdx_offsetBy
        have h2 : ((i + c).offsetBy (charOffset cs k)).byteIdx
            = (charOffset cs k).byteIdx + (i + c).byteIdx := Pos.Raw.byteIdx_offsetBy
        have h3 : (c + charOffset cs k).byteIdx
            = c.utf8Size + (charOffset cs k).byteIdx := Pos.Raw.byteIdx_char_add
        have h4 : (i + c).byteIdx = i.byteIdx + c.utf8Size := Pos.Raw.byteIdx_add_char
        omega
      rw [hassoc, ih (i + c) k, List.take_succ_cons, List.foldl_cons]

theorem le_foldl_offset (i : String.Pos.Raw) (cs : List Char) :
    i ≤ cs.foldl (· + ·) i := by
  rw [Pos.Raw.le_iff, foldl_offset_byteIdx]
  omega

theorem charOffset_zero (cs : List Char) : charOffset cs 0 = 0 := rfl

theorem charOffset_succ {cs : List Char} {k : Nat} (h : k < cs.length) :
    charOffset cs (k + 1) = charOffset cs k + cs[k] := by
  have htake : cs.take (k + 1) = cs.take k ++ [cs[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]
    rfl
  unfold charOffset
  rw [htake, List.foldl_append]
  simp

theorem utf8ByteSize_ofList (cs : List Char) :
    (String.ofList cs).utf8ByteSize = (cs.map Char.utf8Size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hcons : String.ofList (c :: cs) = String.singleton c ++ String.ofList cs := by
      rw [String.singleton_eq_ofList, ← String.ofList_append]
      rfl
    rw [hcons, String.utf8ByteSize_append, String.utf8ByteSize_singleton, ih, List.map_cons,
      List.sum_cons]

theorem utf8ByteSize_eq_sum (s : String) :
    s.utf8ByteSize = (s.toList.map Char.utf8Size).sum := by
  obtain ⟨l, rfl⟩ := s.exists_eq_ofList
  rw [String.toList_ofList]
  exact utf8ByteSize_ofList l

theorem sum_take_le (cs : List Char) (k : Nat) :
    ((cs.take k).map Char.utf8Size).sum ≤ (cs.map Char.utf8Size).sum := by
  induction cs generalizing k with
  | nil => simp
  | cons c cs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      have := ih k
      have := Char.utf8Size_pos c
      omega

theorem sum_pos_of_ne_nil {l : List Char} (h : l ≠ []) :
    0 < (l.map Char.utf8Size).sum := by
  cases l with
  | nil => contradiction
  | cons c cs =>
    simp only [List.map_cons, List.sum_cons]
    have := Char.utf8Size_pos c
    omega

theorem sum_take_eq_iff (cs : List Char) {k : Nat} (hk : k ≤ cs.length) :
    ((cs.take k).map Char.utf8Size).sum = (cs.map Char.utf8Size).sum ↔ k = cs.length := by
  constructor
  · intro h
    by_cases hk' : k = cs.length
    · exact hk'
    · exfalso
      have hlt : k < cs.length := by omega
      have hpos : 0 < ((cs.drop k).map Char.utf8Size).sum := by
        apply sum_pos_of_ne_nil
        intro hd
        have : (cs.drop k).length = 0 := by rw [hd]; rfl
        rw [List.length_drop] at this
        omega
      have hsplit : ((cs.take k).map Char.utf8Size).sum + ((cs.drop k).map Char.utf8Size).sum
          = (cs.map Char.utf8Size).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      omega
  · intro h
    subst h
    simp

theorem take_eq_take_append_take_drop {k₁ k₂ : Nat} (h : k₁ ≤ k₂) (cs : List Char) :
    cs.take k₂ = cs.take k₁ ++ (cs.drop k₁).take (k₂ - k₁) := by
  induction k₁ generalizing k₂ cs with
  | zero => simp
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      cases cs with
      | nil => simp
      | cons c cs =>
        simp only [List.take_succ_cons, List.drop_succ_cons, Nat.succ_sub_succ]
        rw [ih (by omega)]
        simp

theorem charOffset_append {cs : List Char} {k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    charOffset cs k₂ = (charOffset cs k₁).offsetBy (charOffset (cs.drop k₁) (k₂ - k₁)) := by
  rw [show charOffset cs k₂ = (cs.take k₂).foldl (· + ·) 0 from rfl,
    take_eq_take_append_take_drop h, List.foldl_append, offset_charOffset_foldl]
  rfl

theorem sum_take_lt (cs : List Char) {k₁ k₂ : Nat} (h₁ : k₁ < k₂) (h₂ : k₂ ≤ cs.length) :
    ((cs.take k₁).map Char.utf8Size).sum < ((cs.take k₂).map Char.utf8Size).sum := by
  have hsplit : cs.take k₂ = cs.take k₁ ++ (cs.drop k₁).take (k₂ - k₁) :=
    take_eq_take_append_take_drop (Nat.le_of_lt h₁) cs
  rw [hsplit, List.map_append, List.sum_append]
  have hne : (cs.drop k₁).take (k₂ - k₁) ≠ [] := by
    intro h
    have : ((cs.drop k₁).take (k₂ - k₁)).length = 0 := by rw [h]; rfl
    rw [List.length_take, List.length_drop] at this
    omega
  have := sum_pos_of_ne_nil hne
  omega

theorem charOffset_atEnd (cs : List Char) (k : Nat) :
    (charOffset cs k).atEnd (String.ofList cs) ↔ cs.length ≤ k := by
  rw [Pos.Raw.atEnd, utf8ByteSize_ofList, charOffset_byteIdx]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    by_cases hk : cs.length ≤ k
    · exact hk
    · exfalso
      have hlt : k < cs.length := by omega
      have := sum_take_lt cs hlt (Nat.le_refl cs.length)
      simp only [List.take_length] at this
      omega
  · intro hk
    have := sum_take_le cs k
    have hlen : cs.take k = cs := List.take_of_length_le hk
    rw [hlen] at this ⊢
    omega

theorem utf8GetAux_charOffset : ∀ (cs : List Char) (i : String.Pos.Raw) (k : Nat),
    k ≤ cs.length →
      Pos.Raw.utf8GetAux cs i (i.offsetBy (charOffset cs k)) = (cs.drop k).headD default
  | [], i, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [Pos.Raw.utf8GetAux]
  | c :: cs, i, k, hk => by
    cases k with
    | zero => simp [Pos.Raw.utf8GetAux, charOffset]
    | succ k =>
      have hk' : k ≤ cs.length := by simpa using hk
      rw [offset_charOffset_foldl, List.take_succ_cons, List.foldl_cons]
      rw [Pos.Raw.utf8GetAux]
      have hne : i ≠ (cs.take k).foldl (· + ·) (i + c) := by
        refine Pos.Raw.ne_of_lt (Pos.Raw.lt_of_lt_of_le ?_ (le_foldl_offset _ _))
        rw [Pos.Raw.lt_iff, Pos.Raw.byteIdx_add_char]
        have := Char.utf8Size_pos c
        omega
      rw [ite_eq_right hne, ← offset_charOffset_foldl]
      exact utf8GetAux_charOffset cs (i + c) k hk'

theorem charOffset_get {cs : List Char} {k : Nat} (h : k < cs.length) :
    (charOffset cs k).get (String.ofList cs) = cs[k] := by
  unfold Pos.Raw.get
  rw [String.toList_ofList]
  have := utf8GetAux_charOffset cs 0 k (Nat.le_of_lt h)
  rw [Pos.Raw.offsetBy_zero_left] at this
  rw [this, List.drop_eq_getElem_cons h]
  rfl

theorem charOffset_next {cs : List Char} {k : Nat} (h : k < cs.length) :
    (charOffset cs k).next (String.ofList cs) = charOffset cs (k + 1) := by
  unfold Pos.Raw.next
  rw [charOffset_get h, charOffset_succ h]

theorem charOffset_atEnd' (s : String) (k : Nat) :
    (charOffset s.toList k).atEnd s ↔ s.toList.length ≤ k := by
  obtain ⟨cs, rfl⟩ := s.exists_eq_ofList
  have := charOffset_atEnd cs k
  simpa using this

theorem charOffset_get' {s : String} {k : Nat} (h : k < s.toList.length) :
    (charOffset s.toList k).get s = s.toList[k] := by
  obtain ⟨cs, rfl⟩ := s.exists_eq_ofList
  have h' : k < cs.length := by simpa using h
  simpa using charOffset_get (cs := cs) h'

theorem charOffset_next' {s : String} {k : Nat} (h : k < s.toList.length) :
    (charOffset s.toList k).next s = charOffset s.toList (k + 1) := by
  obtain ⟨cs, rfl⟩ := s.exists_eq_ofList
  have h' : k < cs.length := by simpa using h
  simpa using charOffset_next (cs := cs) h'

theorem go₂_charOffset : ∀ (cs : List Char) (i : String.Pos.Raw) (m : Nat),
    Pos.Raw.extract.go₂ cs i (i.offsetBy (charOffset cs m)) = cs.take m
  | [], i, m => by
    rw [Pos.Raw.extract.go₂.eq_1]
    simp
  | c :: cs, i, m => by
    cases m with
    | zero =>
      rw [charOffset_zero, Pos.Raw.offsetBy_zero]
      rw [Pos.Raw.extract.go₂.eq_2, ite_eq_left rfl]
      rfl
    | succ m =>
      rw [offset_charOffset_foldl, List.take_succ_cons, List.foldl_cons]
      simp only [Pos.Raw.extract.go₂.eq_2]
      have hne : i ≠ (cs.take m).foldl (· + ·) (i + c) := by
        refine Pos.Raw.ne_of_lt (Pos.Raw.lt_of_lt_of_le ?_ (le_foldl_offset _ _))
        rw [Pos.Raw.lt_iff, Pos.Raw.byteIdx_add_char]
        have := Char.utf8Size_pos c
        omega
      rw [ite_eq_right hne, ← offset_charOffset_foldl, go₂_charOffset cs (i + c) m]

theorem go₁_charOffset : ∀ (cs : List Char) (i : String.Pos.Raw) (k₁ k₂ : Nat),
    k₁ ≤ k₂ → k₂ ≤ cs.length →
      Pos.Raw.extract.go₁ cs i (i.offsetBy (charOffset cs k₁)) (i.offsetBy (charOffset cs k₂)) =
        Pos.Raw.extract.go₂ (cs.drop k₁) (i.offsetBy (charOffset cs k₁))
          (i.offsetBy (charOffset cs k₂))
  | [], i, k₁, k₂, h12, h2 => by
    have h2' : k₂ = 0 := by simpa using h2
    have h1' : k₁ = 0 := by omega
    subst h1'
    subst h2'
    rfl
  | c :: cs, i, k₁, k₂, h12, h2 => by
    cases k₁ with
    | zero =>
      rw [charOffset_zero, Pos.Raw.offsetBy_zero]
      rw [Pos.Raw.extract.go₁.eq_2, ite_eq_left rfl, List.drop_zero]
    | succ k₁ =>
      cases k₂ with
      | zero => omega
      | succ k₂ =>
        have hk' : k₁ ≤ k₂ := by omega
        have hk2' : k₂ ≤ cs.length := by simpa using h2
        rw [offset_charOffset_foldl, offset_charOffset_foldl, List.take_succ_cons,
          List.take_succ_cons, List.foldl_cons, List.foldl_cons]
        rw [Pos.Raw.extract.go₁.eq_2]
        have hne : i ≠ (cs.take k₁).foldl (· + ·) (i + c) := by
          refine Pos.Raw.ne_of_lt (Pos.Raw.lt_of_lt_of_le ?_ (le_foldl_offset _ _))
          rw [Pos.Raw.lt_iff, Pos.Raw.byteIdx_add_char]
          have := Char.utf8Size_pos c
          omega
        rw [ite_eq_right hne, ← offset_charOffset_foldl, ← offset_charOffset_foldl,
          go₁_charOffset cs (i + c) k₁ k₂ hk' hk2', List.drop_succ_cons]

theorem getElem?_drop : ∀ {l : List Char} {i j : Nat}, (l.drop i)[j]? = l[i + j]?
  | [], i, j => by simp
  | c :: cs, 0, j => by simp
  | c :: cs, i + 1, j => by
    rw [List.drop_succ_cons, getElem?_drop (l := cs) (i := i) (j := j)]
    rw [show i + 1 + j = (i + j) + 1 by omega, List.getElem?_cons_succ]

theorem drop_take_getElem {cs seps : List Char} {k_i k_j : Nat}
    (hkj : k_j ≤ k_i) (hki : k_i < cs.length) (hjk : k_j < seps.length)
    (_hmatch : seps.take k_j = (cs.drop (k_i - k_j)).take k_j)
    (hchar : cs[k_i] = seps[k_j]) :
    (cs.drop (k_i - k_j))[k_j]'(by rw [List.length_drop]; have hp := Nat.sub_add_cancel hkj; omega)
      = seps[k_j]'hjk := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem (by rw [List.length_drop]; have hp := Nat.sub_add_cancel hkj; omega),
    ← List.getElem?_eq_getElem hjk]
  rw [getElem?_drop, Nat.sub_add_cancel hkj, List.getElem?_eq_getElem hki,
    List.getElem?_eq_getElem hjk]
  exact congrArg some hchar

theorem extract_charOffset_ofList {cs : List Char} {k₁ k₂ : Nat} (h : k₁ ≤ k₂)
    (hk : k₂ ≤ cs.length) :
    Pos.Raw.extract (String.ofList cs) (charOffset cs k₁) (charOffset cs k₂) =
      String.ofList ((cs.drop k₁).take (k₂ - k₁)) := by
  rw [Pos.Raw.extract.eq_1, String.toList_ofList]
  by_cases hlt : k₁ < k₂
  · have hbidx : (charOffset cs k₁).byteIdx < (charOffset cs k₂).byteIdx := by
      rw [charOffset_byteIdx, charOffset_byteIdx]
      exact sum_take_lt cs hlt hk
    rw [ite_eq_right (by omega)]
    rw [← Pos.Raw.offsetBy_zero_left (p := charOffset cs k₁),
      ← Pos.Raw.offsetBy_zero_left (p := charOffset cs k₂)]
    rw [go₁_charOffset cs 0 k₁ k₂ h hk]
    rw [show (0 : String.Pos.Raw).offsetBy (charOffset cs k₂)
        = ((0 : String.Pos.Raw).offsetBy (charOffset cs k₁)).offsetBy
            (charOffset (cs.drop k₁) (k₂ - k₁)) by
      rw [Pos.Raw.offsetBy_zero_left, Pos.Raw.offsetBy_zero_left, charOffset_append h]]
    rw [go₂_charOffset]
  · have hk' : k₁ = k₂ := by omega
    subst hk'
    rw [ite_eq_left (by omega)]
    simp


/-! ### The `splitOnAux` simulation invariant -/

theorem take_succ_congr {l₁ l₂ : List Char} {n : Nat}
    (h : l₁.take n = l₂.take n) (hn₁ : n < l₁.length) (hn₂ : n < l₂.length)
    (hc : l₁[n]'hn₁ = l₂[n]'hn₂) :
    l₁.take (n + 1) = l₂.take (n + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn₁, List.take_add_one,
    List.getElem?_eq_getElem hn₂, h, hc]

theorem extract_charOffset {s : String} {k₁ k₂ : Nat} (h : k₁ ≤ k₂)
    (hk : k₂ ≤ s.toList.length) :
    Pos.Raw.extract s (charOffset s.toList k₁) (charOffset s.toList k₂) =
      String.ofList ((s.toList.drop k₁).take (k₂ - k₁)) := by
  obtain ⟨cs, rfl⟩ := s.exists_eq_ofList
  have hk' : k₂ ≤ cs.length := by simpa using hk
  simpa using extract_charOffset_ofList (cs := cs) h hk' 

theorem take_succ_eq_append {l : List Char} {k : Nat} (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  rfl

theorem splitOnGoSpec_noMatch {seps text acc : List Char} (hsep : seps ≠ [])
    (h : ∀ q, q ≤ text.length → ¬ seps <+: text.drop q) :
    splitOnGoSpec seps hsep text acc = [acc.reverse ++ text] := by
  induction text generalizing acc with
  | nil => simp [splitOnGoSpec]
  | cons c cs ih =>
    have hnot : ¬ seps.isPrefixOf (c :: cs) :=
      fun hp => h 0 (by omega) (List.isPrefixOf_iff_prefix.mp hp)
    rw [splitOnGoSpec, ite_eq_right hnot]
    rw [ih (acc := c :: acc) (fun q hq => by
      have := h (q + 1) (by simpa using hq)
      simpa using this)]
    simp

theorem splitOnGoSpec_match {seps l acc : List Char} (hsep : seps ≠ [])
    (hpre : seps <+: l) :
    splitOnGoSpec seps hsep l acc
      = acc.reverse :: splitOnGoSpec seps hsep (l.drop seps.length) [] := by
  cases l with
  | nil =>
    have hseps : seps = [] :=
      List.eq_nil_of_length_eq_zero (by simpa using List.IsPrefix.length_le hpre)
    exact absurd hseps hsep
  | cons c cs =>
    rw [splitOnGoSpec, ite_eq_left (List.isPrefixOf_iff_prefix.mpr hpre)]

theorem reverse_take_succ {l : List Char} {n : Nat} (h : n < l.length) :
    (l.take (n + 1)).reverse = l[n] :: (l.take n).reverse := by
  rw [take_succ_eq_append h, List.reverse_append, List.reverse_singleton,
    List.singleton_append]

theorem unoffset_charOffset {cs seps : List Char} {k_i k_j : Nat}
    (_hi : k_i ≤ cs.length) (hkj : k_j ≤ k_i)
    (hmatch : seps.take k_j = (cs.drop (k_i - k_j)).take k_j) :
    (charOffset cs k_i).unoffsetBy (charOffset seps k_j) = charOffset cs (k_i - k_j) := by
  apply Pos.Raw.ext
  rw [Pos.Raw.byteIdx_unoffsetBy, charOffset_byteIdx, charOffset_byteIdx, charOffset_byteIdx]
  have hsplit : ((cs.take k_i).map Char.utf8Size).sum
      = ((cs.take (k_i - k_j)).map Char.utf8Size).sum
        + (((cs.drop (k_i - k_j)).take k_j).map Char.utf8Size).sum := by
    have htake : cs.take k_i = cs.take (k_i - k_j) ++ (cs.drop (k_i - k_j)).take k_j := by
      have := take_eq_take_append_take_drop (show k_i - k_j ≤ k_i by omega) cs
      rwa [show k_i - (k_i - k_j) = k_j by omega] at this
    rw [htake, List.map_append, List.sum_append]
  have hm : ((cs.drop (k_i - k_j)).take k_j |> List.map Char.utf8Size).sum
      = ((seps.take k_j).map Char.utf8Size).sum := by rw [hmatch]
  omega

theorem splitOnAux_spec_aux (s sep : String) (hsep : sep.toList ≠ []) :
    ∀ (b i j : Pos.Raw) (r : List String) (k_b k_i k_j : Nat),
      b = charOffset s.toList k_b →
      i = charOffset s.toList k_i →
      j = charOffset sep.toList k_j →
      k_b ≤ k_i - k_j →
      k_j ≤ k_i →
      k_i ≤ s.toList.length →
      k_j < sep.toList.length →
      sep.toList.take k_j = (s.toList.drop (k_i - k_j)).take k_j →
      splitOnGoSpec sep.toList hsep s.toList [] =
        r.reverse.map String.toList ++
          splitOnGoSpec sep.toList hsep (s.toList.drop (k_i - k_j))
            ((s.toList.drop k_b).take (k_i - k_j - k_b)).reverse →
      splitOnAux s sep b i j r =
        (splitOnGoSpec sep.toList hsep s.toList []).map String.ofList := by
  intro b i j r
  fun_induction splitOnAux s sep b i j r with
  | case1 b' i' j' r' hend =>
    intro k_b k_i k_j hb hi hj hbk hkj hik hjklt hmatch hinv
    change (Pos.Raw.extract s b' i' :: r').reverse
      = (splitOnGoSpec sep.toList hsep s.toList []).map String.ofList
    have hki : k_i = s.toList.length := by
      have hend' : (charOffset s.toList k_i).atEnd s = true := by
        rw [← hi]
        exact hend
      have := (charOffset_atEnd' s k_i).mp hend'
      omega
    have hext : Pos.Raw.extract s b' i'
        = String.ofList ((s.toList.drop k_b).take (k_i - k_b)) := by
      rw [hb, hi]
      exact extract_charOffset (by omega) hik
    rw [hext, List.reverse_cons, hinv, List.map_append, List.map_map]
    simp only [Function.comp_def, String.ofList_toList]
    have hno : ∀ q, q ≤ (s.toList.drop (k_i - k_j)).length →
        ¬ sep.toList <+: (s.toList.drop (k_i - k_j)).drop q := by
      intro q hq hm
      have hlen := List.IsPrefix.length_le hm
      rw [List.drop_drop, List.length_drop] at hlen
      rw [List.length_drop] at hq
      omega
    rw [splitOnGoSpec_noMatch
      (seps := sep.toList) (text := s.toList.drop (k_i - k_j))
      (acc := ((s.toList.drop k_b).take (k_i - k_j - k_b)).reverse) hsep hno]
    congr 2
    · simp
    · rw [List.reverse_reverse]
      have htake : (s.toList.drop k_b).take (k_i - k_b)
          = (s.toList.drop k_b).take (k_i - k_j - k_b) ++ (s.toList.drop (k_i - k_j)) := by
        have hspec := take_eq_take_append_take_drop
          (k₁ := k_i - k_j - k_b) (k₂ := k_i - k_b)
          (Nat.sub_le_sub_right (Nat.sub_le k_i k_j) k_b) (s.toList.drop k_b)
        rw [hspec]
        congr 1
        rw [List.drop_drop, show k_b + (k_i - k_j - k_b) = k_i - k_j by omega]
        have hidx : k_i - k_b - (k_i - k_j - k_b) = k_j := by omega
        rw [hidx]
        have hlen : (s.toList.drop (k_i - k_j)).length = k_j := by
          rw [List.length_drop]; omega
        exact List.take_of_length_le (by rw [hlen]; exact Nat.le_refl _)
      rw [htake]
  | case2 b' i' j' r' hge hget i2 j2 hjend ih =>
    intro k_b k_i k_j hb hi hj hbk hkj hik hjklt hmatch hinv
    have hki_lt : k_i < s.toList.length := by
      have h1 : ¬ (charOffset s.toList k_i).atEnd s = true := by
        rw [← hi]
        exact hge
      have hnle : ¬ s.toList.length ≤ k_i := fun hle => h1 ((charOffset_atEnd' s k_i).mpr hle)
      omega
    have hchar : s.toList[k_i] = sep.toList[k_j] := by
      have hg := hget
      rw [beq_iff_eq] at hg
      rw [show s.toList[k_i] = (charOffset s.toList k_i).get s from
            (charOffset_get' hki_lt).symm,
          show sep.toList[k_j] = (charOffset sep.toList k_j).get sep from
            (charOffset_get' hjklt).symm,
          ← hi, ← hj]
      exact hg
    have hi2 : i2 = charOffset s.toList (k_i + 1) := by
      show Pos.Raw.next s i' = charOffset s.toList (k_i + 1)
      rw [hi]
      exact charOffset_next' hki_lt
    have hj2 : j2 = charOffset sep.toList (k_j + 1) := by
      show Pos.Raw.next sep j' = charOffset sep.toList (k_j + 1)
      rw [hj]
      exact charOffset_next' hjklt
    have hkj1 : k_j + 1 = sep.toList.length := by
      have h1 : (charOffset sep.toList (k_j + 1)).atEnd sep = true := by
        rw [← hj2]
        exact hjend
      have := (charOffset_atEnd' sep (k_j + 1)).mp h1
      omega
    have hki1 : k_i + 1 ≤ s.toList.length := by omega
    have hidx : k_j < (s.toList.drop (k_i - k_j)).length := by
      rw [List.length_drop]; have hp := Nat.sub_add_cancel hkj; omega
    have hmid : (s.toList.drop (k_i - k_j))[k_j]'hidx = s.toList[k_i] := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hidx, getElem?_drop, Nat.sub_add_cancel hkj,
        List.getElem?_eq_getElem hki_lt]
    have hmatch2 : sep.toList.take (k_j + 1) = (s.toList.drop (k_i - k_j)).take (k_j + 1) :=
      take_succ_congr hmatch hjklt hidx (hchar.symm.trans hmid.symm)
    have hpre : sep.toList <+: (s.toList.drop (k_i - k_j)) := by
      have htake : (s.toList.drop (k_i - k_j)).take (k_j + 1) = sep.toList := by
        rw [hmatch2.symm, hkj1, List.take_length]
      rw [← htake]
      exact List.take_prefix _ _
    have hpiece : Pos.Raw.extract s b' (i2.unoffsetBy j2)
        = String.ofList ((s.toList.drop k_b).take (k_i - k_j - k_b)) := by
      rw [hb, hi2, hj2,
        unoffset_charOffset (k_i := k_i + 1) (k_j := k_j + 1) hki1 (by omega) (by
          rw [show k_i + 1 - (k_j + 1) = k_i - k_j by omega]
          exact hmatch2)]
      rw [show k_i + 1 - (k_j + 1) = k_i - k_j by omega]
      exact extract_charOffset (by omega) (Nat.le_trans (Nat.sub_le _ _) hik)
    refine ih (k_i + 1) (k_i + 1) 0 hi2 hi2 (charOffset_zero _).symm (by omega) (by omega) hki1
      (by simpa using List.length_pos_iff.mpr hsep) (by simp) ?_
    rw [show (k_i : Nat) + 1 - 0 - (k_i + 1) = 0 by omega, List.take_zero,
      List.reverse_nil]
    rw [hpiece, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      String.toList_ofList]
    have hm : splitOnGoSpec sep.toList hsep (s.toList.drop (k_i - k_j))
          ((s.toList.drop k_b).take (k_i - k_j - k_b)).reverse
        = (s.toList.drop k_b).take (k_i - k_j - k_b)
          :: splitOnGoSpec sep.toList hsep (s.toList.drop (k_i + 1)) [] := by
      rw [splitOnGoSpec_match
        (acc := ((s.toList.drop k_b).take (k_i - k_j - k_b)).reverse) hsep hpre,
        List.reverse_reverse]
      rw [List.drop_drop, show k_i - k_j + sep.toList.length = k_i + 1 by omega]
    rw [List.append_assoc, List.singleton_append, Nat.sub_zero, ← hm]
    exact hinv
  | case3 b' i' j' r' hge hget i2 j2 hnotjend ih =>
    intro k_b k_i k_j hb hi hj hbk hkj hik hjklt hmatch hinv
    have hki_lt : k_i < s.toList.length := by
      have h1 : ¬ (charOffset s.toList k_i).atEnd s = true := by
        rw [← hi]
        exact hge
      have hnle : ¬ s.toList.length ≤ k_i := fun hle => h1 ((charOffset_atEnd' s k_i).mpr hle)
      omega
    have hchar : s.toList[k_i] = sep.toList[k_j] := by
      have hg := hget
      rw [beq_iff_eq] at hg
      rw [show s.toList[k_i] = (charOffset s.toList k_i).get s from
            (charOffset_get' hki_lt).symm,
          show sep.toList[k_j] = (charOffset sep.toList k_j).get sep from
            (charOffset_get' hjklt).symm,
          ← hi, ← hj]
      exact hg
    have hi2 : i2 = charOffset s.toList (k_i + 1) := by
      show Pos.Raw.next s i' = charOffset s.toList (k_i + 1)
      rw [hi]
      exact charOffset_next' hki_lt
    have hj2 : j2 = charOffset sep.toList (k_j + 1) := by
      show Pos.Raw.next sep j' = charOffset sep.toList (k_j + 1)
      rw [hj]
      exact charOffset_next' hjklt
    have hkj1 : k_j + 1 < sep.toList.length := by
      have hle : ¬ sep.toList.length ≤ k_j + 1 := by
        intro hle
        apply hnotjend
        rw [hj2]
        exact (charOffset_atEnd' sep (k_j + 1)).mpr hle
      omega
    have hki1 : k_i + 1 ≤ s.toList.length := by omega
    have hmatch' : sep.toList.take (k_j + 1) = (s.toList.drop (k_i - k_j)).take (k_j + 1) :=
      take_succ_congr hmatch hjklt
        (by rw [List.length_drop]; have hp := Nat.sub_add_cancel hkj; omega)
        (drop_take_getElem hkj hki_lt hjklt hmatch hchar).symm
    refine ih k_b (k_i + 1) (k_j + 1) hb hi2 hj2 (by omega) (by omega) hki1 hkj1 ?_ ?_
    · rw [show k_i + 1 - (k_j + 1) = k_i - k_j by omega]
      exact hmatch'
    · rw [show k_i + 1 - (k_j + 1) = k_i - k_j by omega]
      exact hinv
  | case4 b' i' j' r' hge hget ih =>
    intro k_b k_i k_j hb hi hj hbk hkj hik hjklt hmatch hinv
    have hki_lt : k_i < s.toList.length := by
      have h1 : ¬ (charOffset s.toList k_i).atEnd s = true := by
        rw [← hi]
        exact hge
      have hnle : ¬ s.toList.length ≤ k_i := fun hle => h1 ((charOffset_atEnd' s k_i).mpr hle)
      omega
    have hchar_ne : s.toList[k_i] ≠ sep.toList[k_j] := by
      intro heq
      apply hget
      rw [beq_iff_eq, hi, hj, charOffset_get' (s := s) (k := k_i) hki_lt,
        charOffset_get' (s := sep) (k := k_j) hjklt]
      exact heq
    have hp_lt : k_i - k_j < s.toList.length := by omega
    have hunoff : i'.unoffsetBy j' = charOffset s.toList (k_i - k_j) := by
      rw [hi, hj]
      exact unoffset_charOffset hik hkj hmatch
    have hi3 : Pos.Raw.next s (i'.unoffsetBy j')
        = charOffset s.toList (k_i - k_j + 1) := by
      rw [hunoff]
      exact charOffset_next' hp_lt
    have hnotpre : ¬ sep.toList.isPrefixOf (s.toList.drop (k_i - k_j)) := by
      intro hp
      have hpre := List.isPrefixOf_iff_prefix.mp hp
      have h2 : (s.toList.drop (k_i - k_j))[k_j]? = sep.toList[k_j]? := by
        obtain ⟨t, ht⟩ := hpre
        rw [← ht, List.getElem?_append_left (by simp [hjklt])]
      rw [getElem?_drop, Nat.sub_add_cancel hkj, List.getElem?_eq_getElem hki_lt,
        List.getElem?_eq_getElem hjklt] at h2
      exact hchar_ne (Option.some.inj h2)
    have hcons : s.toList.drop (k_i - k_j)
        = s.toList[k_i - k_j] :: s.toList.drop (k_i - k_j + 1) :=
      List.drop_eq_getElem_cons hp_lt
    have hstep : splitOnGoSpec sep.toList hsep (s.toList.drop (k_i - k_j))
          ((s.toList.drop k_b).take (k_i - k_j - k_b)).reverse
        = splitOnGoSpec sep.toList hsep (s.toList.drop (k_i - k_j + 1))
          (s.toList[k_i - k_j] :: ((s.toList.drop k_b).take (k_i - k_j - k_b)).reverse) := by
      have hnotpre' : ¬ sep.toList.isPrefixOf
          (s.toList[k_i - k_j] :: s.toList.drop (k_i - k_j + 1)) := by
        rw [← hcons]
        exact hnotpre
      rw [hcons, splitOnGoSpec, ite_eq_right hnotpre']
    refine ih k_b (k_i - k_j + 1) 0 hb hi3 (charOffset_zero _).symm (by omega) (by omega)
      (by omega) (by simpa using List.length_pos_iff.mpr hsep) (by simp) ?_
    have helem : (s.toList.drop k_b)[k_i - k_j - k_b]'(by rw [List.length_drop]; omega)
        = s.toList[k_i - k_j] := by
      have hidx : k_i - k_j - k_b < (s.toList.drop k_b).length := by
        rw [List.length_drop]; omega
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hidx, getElem?_drop,
        show k_b + (k_i - k_j - k_b) = k_i - k_j by omega,
        List.getElem?_eq_getElem hp_lt]
    rw [Nat.sub_zero,
      show k_i - k_j + 1 - k_b = (k_i - k_j - k_b) + 1 by omega,
      reverse_take_succ (by rw [List.length_drop]; omega), helem, ← hstep]
    exact hinv


theorem splitOnAux_eq (s sep : String) (hsep : sep.toList ≠ []) :
    String.splitOnAux s sep 0 0 0 []
      = (splitOnGoSpec sep.toList hsep s.toList []).map String.ofList :=
  splitOnAux_spec_aux s sep hsep 0 0 0 [] 0 0 0 rfl rfl rfl (by omega) (by omega) (by omega)
    (List.length_pos_iff.mpr hsep) (by simp) (by simp)

theorem splitOn_eq_splitOnString (sep s : String) :
    s.splitOn sep = splitOnString sep s := by
  by_cases h : sep = ""
  · subst h
    simp [String.splitOn, splitOnString]
  · have hsep : sep.toList ≠ [] := by
      intro hl
      exact h ((String.toList_inj).mp (by rw [hl]; rfl))
    rw [String.splitOn, ite_eq_right (by simpa [beq_iff_eq] using h),
      splitOnString, ite_eq_right (by simpa [String.isEmpty_iff] using h)]
    rw [splitOnAux_eq s sep hsep]
    congr 1
    exact (splitOnGo_eq_spec sep.toList hsep s.length s.toList []
      (by rw [String.length_toList]; exact Nat.le_refl _)).symm


end Authz
