module
public import AuthzProof.JsonGrammar

/-! Inversion of the JSON string grammar at the first character. -/

@[expose] public section
open Aeneas.Bounded

namespace AuthzProof.JsonRules

set_option maxRecDepth 2048

theorem Hex4.length {l n rest} (h : Hex4 l n rest) : l.length = rest.length + 4 := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl, _, _, _, _, _⟩ := h
  simp [Nat.add_assoc]

theorem Hex4.unique {l n m r s} (h : Hex4 l n r) (g : Hex4 l m s) : n = m ∧ r = s := by
  obtain ⟨a, b, c, d, pa, pb, pc, pd, rfl, ha, hb, hc, hd, rfl⟩ := h
  obtain ⟨a', b', c', d', qa, qb, qc, qd, eq, ga, gb, gc, gd, rfl⟩ := g
  simp only [List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
  grind [Hex]

theorem Hex4.remaining {l n r} (h : Hex4 l n r) : r = l.drop 4 := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl, _, _, _, _, _⟩ := h
  rfl

theorem Hex4.offset {l : Bytes} {n r i} (h : Hex4 (l.drop i) n r) : r = l.drop (i + 4) := by
  rw [h.remaining, List.drop_drop, Nat.add_comm]

def MoreChars (l : Bytes) (first : List Nat) (next : Bytes) : Prop :=
  ∀ out rest, Chars l out rest ↔ ∃ tail, Chars next tail rest ∧ out = first ++ tail

def NoChars (bytes : Bytes) : Prop := ∀ out rest, ¬ Chars bytes out rest

theorem no_chars_end : NoChars [] := fun _ _ h => by cases h

theorem no_chars_control {b : Std.U8} {l : Bytes} (control : b.val < 32) :
    NoChars (b :: l) := fun _ _ h => by cases h <;> omega

theorem no_chars_slash {b : Std.U8} (slash : b.val = 92) : NoChars [b] :=
  fun _ _ h => by cases h <;> omega

theorem chars_close {q : Std.U8} {l : Bytes} (quote : q.val = 34) {out rest} :
    Chars (q :: l) out rest ↔ out = [] ∧ rest = l := by
  constructor
  · intro h
    cases h with
    | close => exact ⟨rfl, rfl⟩
    | plain | escape | unicode | pair => omega
  · rintro ⟨rfl, rfl⟩
    exact .close quote

theorem chars_plain {b : Std.U8} {l : Bytes}
    (normal : 32 ≤ b.val) (quote : b.val ≠ 34) (slash : b.val ≠ 92) :
    MoreChars (b :: l) [b.val] l := fun out rest => by
  constructor
  · intro h
    cases h with
    | plain _ _ _ rest => exact ⟨_, rest, rfl⟩
    | close | escape | unicode | pair => contradiction
  · rintro ⟨tail, read, rfl⟩
    exact .plain normal quote slash read

theorem chars_escape {b e : Std.U8} {l : Bytes} {n : Nat}
    (slash : b.val = 92) (esc : Escape e n) :
    MoreChars (b :: e :: l) [n] l := fun out rest => by
  constructor
  · intro h
    cases h with
    | escape _ found chars =>
      rename_i n' _ _
      have eq : n' = n := by
        unfold Escape at esc found
        grind (splits := 30)
      exact ⟨_, chars, congrArg (fun a => a :: _) eq⟩
    | close | plain => omega
    | unicode | pair => unfold Escape at esc; grind
  · rintro ⟨tail, read, rfl⟩
    exact .escape slash esc read

theorem no_chars_escape {b e : Std.U8} {l : Bytes} (slash : b.val = 92)
    (notUnicode : e.val ≠ 117) (bad : ∀ n, ¬ Escape e n) :
    NoChars (b :: e :: l) := fun _ _ h => by
  cases h with
  | escape _ on _ => exact bad _ on
  | close | plain | unicode | pair => omega

/-- A Unicode escape can continue only through a code unit or a surrogate pair. -/
theorem unicode_cases {b u : Std.U8} {l : Bytes} {out rest}
    (slash : b.val = 92) (unicode : u.val = 117) (h : Chars (b :: u :: l) out rest) :
    (∃ n m tail, Hex4 l n m ∧ ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF) ∧
      Chars m tail rest ∧ out = utf8 n ++ tail) ∨
    (∃ hi m s v l' lo m' tail, Hex4 l hi m ∧ 0xD800 ≤ hi ∧ hi ≤ 0xDBFF ∧
      m = s :: v :: l' ∧ s.val = 92 ∧ v.val = 117 ∧ Hex4 l' lo m' ∧
      0xDC00 ≤ lo ∧ lo ≤ 0xDFFF ∧ Chars m' tail rest ∧
      out = utf8 (0x10000 + (hi - 0xD800) * 1024 + (lo - 0xDC00)) ++ tail) := by
  cases h with
  | unicode _ _ hex scalar read => exact .inl ⟨_, _, _, hex, scalar, read, rfl⟩
  | pair _ _ hex ge le suffix s v low ge' le' read =>
    exact .inr ⟨_, _, _, _, _, _, _, _, hex, ge, le, suffix, s, v, low, ge', le', read, rfl⟩
  | escape _ h _ => grind [Escape]
  | close | plain => omega

theorem chars_unicode {b u : Std.U8} {l m : Bytes} {n : Nat}
    (slash : b.val = 92) (unicode : u.val = 117) (hex : Hex4 l n m)
    (scalar : ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF)) :
    MoreChars (b :: u :: l) (utf8 n) m := fun out rest => by
  constructor
  · intro h
    rcases unicode_cases slash unicode h with
      ⟨_, _, _, found, _, read, rfl⟩ | ⟨_, _, _, _, _, _, _, _, found, ge, le, _⟩
    · obtain ⟨rfl, rfl⟩ := hex.unique found
      exact ⟨_, read, rfl⟩
    · have := (hex.unique found).1
      omega
  · rintro ⟨tail, read, rfl⟩
    exact .unicode slash unicode hex scalar read

theorem chars_pair {b u s v : Std.U8} {l m l' m' : Bytes} {hi lo : Nat}
    (slash : b.val = 92) (unicode : u.val = 117) (hex : Hex4 l hi m)
    (high : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (suffix : m = s :: v :: l') (slash' : s.val = 92) (unicode' : v.val = 117)
    (hex' : Hex4 l' lo m') (low : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF) :
    MoreChars (b :: u :: l) (utf8 (0x10000 + (hi - 0xD800) * 1024 + (lo - 0xDC00))) m' :=
  fun out rest => by
    constructor
    · intro h
      rcases unicode_cases slash unicode h with
        ⟨_, _, _, found, scalar, _, _⟩ |
        ⟨_, _, _, _, _, _, _, _, found, _, _, spelling, _, _, found', _, _, read, result⟩
      · have := (hex.unique found).1
        omega
      · obtain ⟨hiEq, suffixEq⟩ := hex.unique found
        have same := suffix.symm.trans (suffixEq.trans spelling)
        rw [List.cons.injEq, List.cons.injEq] at same
        rw [← same.2.2] at found'
        obtain ⟨loEq, restEq⟩ := hex'.unique found'
        refine ⟨_, restEq ▸ read, ?_⟩
        rw [result, hiEq, loEq]
    · rintro ⟨tail, read, eq⟩
      rw [eq]
      exact .pair slash unicode hex high.1 high.2 suffix slash' unicode' hex' low.1 low.2 read

theorem no_chars_hex {b u : Std.U8} {l : Bytes} (slash : b.val = 92) (unicode : u.val = 117)
    (bad : ∀ n r, ¬ Hex4 l n r) : NoChars (b :: u :: l) := fun _ _ h => by
  rcases unicode_cases slash unicode h with ⟨_, _, _, hex, _⟩ | ⟨_, _, _, _, _, _, _, _, hex, _⟩
  all_goals exact bad _ _ hex

theorem no_chars_low {b u : Std.U8} {l m : Bytes} {n : Nat} (slash : b.val = 92) (unicode : u.val = 117)
    (hex : Hex4 l n m) (low : 0xDC00 ≤ n ∧ n ≤ 0xDFFF) : NoChars (b :: u :: l) := fun _ _ h => by
  rcases unicode_cases slash unicode h with
    ⟨_, _, _, found, scalar, _, _⟩ | ⟨_, _, _, _, _, _, _, _, found, ge, le, _⟩
  all_goals have := (hex.unique found).1; omega

theorem no_chars_pair {b u : Std.U8} {l m : Bytes} {n : Nat} (slash : b.val = 92) (unicode : u.val = 117)
    (hex : Hex4 l n m) (high : 0xD800 ≤ n ∧ n ≤ 0xDBFF)
    (bad : ∀ s v l' lo m', m = s :: v :: l' → s.val = 92 → v.val = 117 →
      Hex4 l' lo m' → 0xDC00 ≤ lo → lo ≤ 0xDFFF → False) : NoChars (b :: u :: l) := fun _ _ h => by
  rcases unicode_cases slash unicode h with
    ⟨_, _, _, found, scalar, _, _⟩ | ⟨_, _, _, _, _, _, _, _, found, _, _, spelling, s, v, next, ge, le, _⟩
  · have := (hex.unique found).1
    omega
  · obtain ⟨rfl, rfl⟩ := hex.unique found
    exact bad _ _ _ _ _ spelling s v next ge le

end AuthzProof.JsonRules
