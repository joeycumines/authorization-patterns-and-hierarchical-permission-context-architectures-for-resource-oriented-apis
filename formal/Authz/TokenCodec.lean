import Authz.SnapshotOrder
import Authz.StringSplit
/-!
# Snapshot-token codec round-trip

The v1 codec `v1:{authority}:{epoch}:{counter}` is minted by `Revision.token`
and decoded by `decodeSnapshotToken`. This module proves the general round-trip:
a minted token decodes back to its revision whenever the authority is nonempty,
colon-free and whitespace-free, and the epoch and counter are in range. The
supporting lemmas also prove that `digitsValue` parses `toString n` back to `n`,
and that splitting on `:` separates the four literal token components.
-/

open String
namespace Authz

theorem isNatAux_of_all_digit : ∀ (last : Bool) {cs : List Char},
    cs.all Char.isDigit = true → cs ≠ [] → isNatAux last cs = true
  | _, [], _, hne => absurd rfl hne
  | last, c :: cs, h, _ => by
    have hc : c.isDigit := (List.all_eq_true.mp h) c (by simp)
    have hcs : cs.all Char.isDigit = true :=
      List.all_eq_true.mpr fun x hx => (List.all_eq_true.mp h) x (by simp [hx])
    have hne : ¬ c = '_' := by
      intro h'; rw [h'] at hc; simp [Char.isDigit] at hc
    rw [isNatAux, ite_eq_right hne, ite_eq_left hc]
    cases cs with
    | nil => rfl
    | cons d ds => exact isNatAux_of_all_digit true hcs (by simp)

theorem toDigits_all_digit (n : Nat) : (Nat.toDigits 10 n).all Char.isDigit = true := by
  apply List.all_eq_true.mpr
  intro c hc
  exact Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide) hc

theorem foldl_no_underscore : ∀ (l : List Char) (init : Nat),
    (∀ c ∈ l, c ≠ '_') →
    l.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) init
      = l.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) init
  | [], init, _ => rfl
  | c :: cs, init, h => by
    rw [List.foldl_cons, List.foldl_cons, ite_eq_right (h c (by simp))]
    exact foldl_no_underscore cs _ (fun d hd => h d (by simp [hd]))

theorem foldl_toDigits (n : Nat) :
    (Nat.toDigits 10 n).foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rw [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      have h := Nat.toNat_digitChar_of_lt_ten ‹n < 10›
      rw [show '0'.toNat = 48 from rfl]
      omega
    · rw [List.foldl_append, ih (n / 10) (by omega), List.foldl_cons, List.foldl_nil]
      have h := Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt n (by decide))
      have hdm := Nat.div_add_mod n 10
      rw [show '0'.toNat = 48 from rfl]
      omega

theorem digitsValue_toString (n : Nat) : digitsValue (toString n) = some n := by
  rw [digitsValue, Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  have hd := toDigits_all_digit n
  have hne : Nat.toDigits 10 n ≠ [] := List.ne_nil_of_length_pos (Nat.length_toDigits_pos)
  rw [ite_eq_left (isNatAux_of_all_digit false hd hne)]
  rw [show (List.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) 0
      (Nat.toDigits 10 n)) = (Nat.toDigits 10 n).foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0
      from foldl_no_underscore _ 0 (fun c hc h' => by
        have hdig : c.isDigit := List.all_eq_true.mp hd c hc
        rw [h'] at hdig
        simp [Char.isDigit] at hdig)]
  rw [foldl_toDigits]

theorem splitOnGoSpec_append_noMatch {seps X Y acc : List Char} (hsep : seps ≠ [])
    (h : ∀ q, q < X.length → ¬ seps <+: X.drop q ++ Y) :
    splitOnGoSpec seps hsep (X ++ Y) acc = splitOnGoSpec seps hsep Y (X.reverse ++ acc) := by
  induction X generalizing acc with
  | nil => simp
  | cons c cs ihl =>
    have hnot : ¬ seps.isPrefixOf (c :: (cs ++ Y)) := by
      intro hp
      exact h 0 (by simp) (by simpa using List.isPrefixOf_iff_prefix.mp hp)
    rw [show (c :: cs) ++ Y = c :: (cs ++ Y) by rfl, splitOnGoSpec, ite_eq_right hnot]
    rw [ihl (acc := c :: acc) (fun q hq => by
      have := h (q + 1) (by simpa using hq)
      simpa using this)]
    simp

theorem not_cons_prefix {c d : Char} (h : c ≠ d) (Z : List Char) :
    ¬ ([c] : List Char) <+: d :: Z := by
  intro hp
  obtain ⟨t, ht⟩ := hp
  have := congrArg (fun l => l.head?) ht
  simp at this
  exact h this

theorem head?_ne_colon_of_mem {d : List Char} (hd : ∀ c ∈ d, c ≠ ':') {q : Nat} (hq : q < d.length) :
    (d.drop q).head? ≠ some ':' := by
  intro h
  cases hd' : d.drop q with
  | nil =>
    have hlen : (d.drop q).length = 0 := by rw [hd']; rfl
    rw [List.length_drop] at hlen
    omega
  | cons e es =>
    rw [hd'] at h
    have he : e = ':' := Option.some.inj h
    subst he
    exact hd ':' (List.mem_of_mem_drop (by rw [hd']; simp)) rfl

theorem noMatch_of_head_ne {X Y : List Char}
    (h : ∀ q, q < X.length → (X.drop q).head? ≠ some ':') :
    ∀ q, q < X.length → ¬ ([ ':'] : List Char) <+: X.drop q ++ Y := by
  intro q hq hp
  have h1 : (X.drop q ++ Y).head? = some ':' := by
    obtain ⟨t, ht⟩ := hp
    rw [← ht]
    rfl
  rw [List.head?_append] at h1
  cases hd : (X.drop q).head? with
  | none =>
    have hlen : (X.drop q).length = 0 := by rw [List.head?_eq_none_iff.mp hd]; rfl
    rw [List.length_drop] at hlen
    omega
  | some e =>
    rw [hd] at h1
    exact h q hq (by rw [hd]; exact h1)

theorem not_cons_prefix_append {c : Char} {X Y : List Char} {q : Nat}
    (hq : q < X.length) (h : (X.drop q).head? ≠ some c) : ¬ ([c] : List Char) <+: X.drop q ++ Y := by
  intro hp
  have h1 : (X.drop q ++ Y).head? = some c := by
    obtain ⟨t, ht⟩ := hp
    rw [← ht]
    rfl
  rw [List.head?_append] at h1
  cases hd : (X.drop q).head? with
  | none =>
    have hlen : (X.drop q).length = 0 := by rw [List.head?_eq_none_iff.mp hd]; rfl
    rw [List.length_drop] at hlen
    omega
  | some e =>
    rw [hd] at h1
    exact h (by rw [hd]; exact h1)

theorem noMatch_v1 {Y : List Char} :
    ∀ q, q < "v1".toList.length → ¬ ([ ':'] : List Char) <+: "v1".toList.drop q ++ Y := by
  have h : ∀ q, q < "v1".toList.length → ("v1".toList.drop q).head? ≠ some ':' := by
    intro q hq
    have hq2 : q < 2 := by simpa using hq
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> (intro hc; simp at hc)
  exact noMatch_of_head_ne h

theorem head?_ne_colon_of_mem' {d : List Char} (hd : ∀ c ∈ d, c ≠ ':') {q : Nat}
    (hq : q < d.length) : (d.drop q).head? ≠ some ':' := by
  intro h
  cases hd' : d.drop q with
  | nil =>
    have hlen : (d.drop q).length = 0 := by rw [hd']; rfl
    rw [List.length_drop] at hlen
    omega
  | cons e es =>
    rw [hd'] at h
    have he : e = ':' := Option.some.inj h
    subst he
    exact hd ':' (List.mem_of_mem_drop (by rw [hd']; simp)) rfl

theorem head?_ne_colon_of_contains {d : List Char} (hc : d.contains ':' = false) {q : Nat}
    (hq : q < d.length) : (d.drop q).head? ≠ some ':' :=
  head?_ne_colon_of_mem' (fun c hmem h' => by
    subst h'
    have := List.contains_iff_mem.mpr hmem
    rw [this] at hc
    cases hc) hq

theorem head?_ne_colon_of_all_digit {d : List Char} (hd : d.all Char.isDigit = true) {q : Nat}
    (hq : q < d.length) : (d.drop q).head? ≠ some ':' :=
  head?_ne_colon_of_mem' (fun c hmem h' => by
    subst h'
    have hdig : ':'.isDigit := List.all_eq_true.mp hd ':' hmem
    simp [Char.isDigit] at hdig) hq

theorem splitOnGoSpec_colon_cons {rest acc : List Char} (hsep : [':'] ≠ []) :
    splitOnGoSpec [':'] hsep (':' :: rest) acc
      = acc.reverse :: splitOnGoSpec [':'] hsep rest [] := by
  rw [splitOnGoSpec]
  rw [ite_eq_left (by simp : [':'].isPrefixOf (':' :: rest) = true)]
  simp

theorem noMatch_digits_le {d : List Char} (hd : d.all Char.isDigit = true) :
    ∀ q, q ≤ d.length → ¬ ([ ':'] : List Char) <+: d.drop q := by
  intro q hq hp
  rcases Nat.lt_or_ge q d.length with h | h
  · exact noMatch_of_head_ne (Y := []) (fun q hq => head?_ne_colon_of_all_digit hd hq) q h (by simpa using hp)
  · have hq' : q = d.length := by omega
    subst hq'
    have := List.IsPrefix.length_le hp
    simp at this

theorem toString_all_digit (n : Nat) : (toString n).toList.all Char.isDigit = true := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  exact toDigits_all_digit n

theorem splitOnString_eq_parts {a e n : String}
    (hc : a.toList.contains ':' = false)
    (he : e.toList.all Char.isDigit = true) (hn : n.toList.all Char.isDigit = true) :
    splitOnString ":" ("v1:" ++ a ++ ":" ++ e ++ ":" ++ n) = ["v1", a, e, n] := by
  have hcolon : (":".toList : List Char) = [':'] := rfl
  have hsep : [':'] ≠ [] := by simp
  rw [splitOnString_eq_spec ":" _ (by rw [hcolon]; exact hsep)]
  show (splitOnGoSpec [':'] hsep ("v1:" ++ a ++ ":" ++ e ++ ":" ++ n).toList []).map
      String.ofList = ["v1", a, e, n]
  have hnorm : ("v1:" ++ a ++ ":" ++ e ++ ":" ++ n).toList
      = "v1".toList ++ ([':'] ++ (a.toList ++ ([':'] ++ (e.toList ++ ([':'] ++ n.toList))))) := by
    simp [String.toList_append, List.append_assoc]
  rw [hnorm]
  repeat rw [List.cons_append, List.nil_append]
  have ha := noMatch_of_head_ne (Y := ':' :: (e.toList ++ (':' :: n.toList)))
    (fun q hq => head?_ne_colon_of_contains hc hq)
  have he' := noMatch_of_head_ne (Y := ':' :: n.toList) (fun q hq => head?_ne_colon_of_all_digit he hq)
  have hn' := noMatch_of_head_ne (Y := []) (fun q hq => head?_ne_colon_of_all_digit hn hq)
  rw [splitOnGoSpec_append_noMatch
    (Y := ':' :: (a.toList ++ (':' :: (e.toList ++ (':' :: n.toList))))) hsep noMatch_v1]
  rw [splitOnGoSpec_colon_cons hsep]
  simp
  rw [splitOnGoSpec_append_noMatch (Y := ':' :: (e.toList ++ (':' :: n.toList))) hsep ha]
  rw [splitOnGoSpec_colon_cons hsep]
  simp
  rw [splitOnGoSpec_append_noMatch (Y := ':' :: n.toList) hsep he']
  rw [splitOnGoSpec_colon_cons hsep]
  simp
  rw [splitOnGoSpec_noMatch hsep (noMatch_digits_le hn)]
  simp

theorem decodeSnapshotToken_token {r : Revision} (ha : r.authority ≠ "")
    (hc : r.authority.toList.contains ':' = false)
    (hw : r.authority.toList.any Char.isWhitespace = false)
    (he : 0 < r.epoch) (he2 : r.epoch ≤ 9007199254740991)
    (hn : r.counter ≤ 9007199254740991) :
    decodeSnapshotToken r.token = some r := by
  unfold Revision.token decodeSnapshotToken
  rw [splitOnString_eq_parts hc (toString_all_digit _) (toString_all_digit _)]
  simp only [digitsValue_toString]
  have hemp : r.authority.isEmpty = false := by
    cases h : r.authority.isEmpty
    · rfl
    · exact absurd (String.isEmpty_iff.mp h) ha
  have hws : (!r.authority.toList.any Char.isWhitespace) = true := by
    rw [hw]; rfl
  simp [hemp, hws, he, he2, hn]
  cases r
  rfl

end Authz
