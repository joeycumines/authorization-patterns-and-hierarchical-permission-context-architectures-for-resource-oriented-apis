module
public import AuthzProof.RequestJsonParserComplete
public import AuthzProof.RawJsonGrammarSteps

/-! A leaf's first byte determines which lexical law applies. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.JsonRules

theorem word_prefix {word : List Nat} {lit l rest : Bytes} (spells : lit.map UScalar.val = word) :
    Word word l rest ↔ l = lit ++ rest := by
  constructor
  · rintro ⟨seen, spelling, e⟩
    have same : seen = lit := (List.map_inj_right (fun _ _ => UScalar.val_inj)).mp (spelling.trans spells.symm)
    rwa [same] at e
  · intro e
    exact ⟨lit, spells, e⟩

theorem word_at {word : List Nat} {lit l rest : Bytes} (spells : lit.map UScalar.val = word) :
    Word word l rest ↔ lit <+: l ∧ rest = l.drop lit.length := by
  rw [word_prefix spells]
  constructor
  · rintro rfl
    exact ⟨⟨rest, rfl⟩, by simp⟩
  · rintro ⟨⟨tail, eq⟩, rfl⟩
    rw [← eq, List.drop_left]

theorem string_leaf_at {b : Std.U8} {l rest : Bytes} {v : json.Value} (quote : b.val = 34) :
    Leaf (b :: l) v rest ↔ ∃ text, v = .String text ∧ Quoted (b :: l) text rest := by
  constructor
  · intro read
    cases read with
    | string q => exact ⟨_, rfl, q⟩
    | null w | yes w | no w => have := word_head w; omega
    | number n _ =>
      have := number_head n
      unfold Digit at this
      omega
  · rintro ⟨t, rfl, h⟩
    exact .string h

theorem null_leaf_at {b : Std.U8} {l rest : Bytes} {v : json.Value} (head : b.val = 110) :
    Leaf (b :: l) v rest ↔ v = .Null ∧ Word [110, 117, 108, 108] (b :: l) rest := by
  constructor
  · intro read
    cases read with
    | null w => exact ⟨rfl, w⟩
    | yes w | no w => have := word_head w; omega
    | string q => obtain ⟨_, _, eq, mark, _⟩ := q; have := (List.cons.inj eq).1 ▸ mark; omega
    | number n _ => have := number_head n; unfold Digit at this; omega
  · rintro ⟨rfl, h⟩
    exact .null h

theorem yes_leaf_at {b : Std.U8} {l rest : Bytes} {v : json.Value} (head : b.val = 116) :
    Leaf (b :: l) v rest ↔ v = .Bool true ∧ Word [116, 114, 117, 101] (b :: l) rest := by
  constructor
  · intro read
    cases read with
    | yes w => exact ⟨rfl, w⟩
    | null w | no w => have := word_head w; omega
    | string q => obtain ⟨_, _, eq, mark, _⟩ := q; have := (List.cons.inj eq).1 ▸ mark; omega
    | number n _ => have := number_head n; unfold Digit at this; omega
  · rintro ⟨rfl, h⟩
    exact .yes h

theorem no_leaf_at {b : Std.U8} {l rest : Bytes} {v : json.Value} (head : b.val = 102) :
    Leaf (b :: l) v rest ↔ v = .Bool false ∧ Word [102, 97, 108, 115, 101] (b :: l) rest := by
  constructor
  · intro read
    cases read with
    | no w => exact ⟨rfl, w⟩
    | null w | yes w => have := word_head w; omega
    | string q => obtain ⟨_, _, eq, mark, _⟩ := q; have := (List.cons.inj eq).1 ▸ mark; omega
    | number n _ => have := number_head n; unfold Digit at this; omega
  · rintro ⟨rfl, h⟩
    exact .no h

theorem none_leaf_at {l rest v}
    (quoted : ∀ t, ¬Quoted l t rest)
    (null : ¬Word [110, 117, 108, 108] l rest)
    (yes : ¬Word [116, 114, 117, 101] l rest)
    (no : ¬Word [102, 97, 108, 115, 101] l rest)
    (num : ¬Number l rest) : ¬ Leaf l v rest := fun h => by
  cases h with
  | string q => exact quoted _ q
  | null w => exact null w
  | yes w => exact yes w
  | no w => exact no w
  | number n _ => exact num n

theorem number_leaf_at {b : Std.U8} {l rest : Bytes} {v : json.Value}
    (quote : b.val ≠ 34) (null : b.val ≠ 110) (yes : b.val ≠ 116) (no : b.val ≠ 102) :
    Leaf (b :: l) v rest ↔
      ∃ raw : alloc.vec.Vec Std.U8, v = .Number raw ∧ Number (b :: l) rest ∧ b :: l = raw.val ++ rest := by
  constructor
  · intro read
    cases read with
    | string q =>
      obtain ⟨_, _, eq, mark, _⟩ := q
      exact (quote ((List.cons.inj eq).1 ▸ mark)).elim
    | null w => exact (null (word_head w)).elim
    | yes w => exact (yes (word_head w)).elim
    | no w => exact (no (word_head w)).elim
    | number n spell => exact ⟨_, rfl, n, spell⟩
  · rintro ⟨raw, rfl, h, spell⟩
    exact .number h spell

theorem number_leaf_unique {l rest tail : Bytes} {raw : alloc.vec.Vec Std.U8}
    (scan : ∀ r, Number l r ↔ r = tail) (spelling : l = raw.val ++ tail) {v : json.Value} :
    (∃ p : alloc.vec.Vec Std.U8, v = .Number p ∧ Number l rest ∧ l = p.val ++ rest) ↔
      v = .Number raw ∧ rest = tail := by
  constructor
  · rintro ⟨p, rfl, found, chars⟩
    have eq := (scan _).mp found
    subst rest
    have same : p = raw := Slice.val_inj ((List.append_left_inj _).mp (chars.symm.trans spelling))
    exact ⟨congrArg json.Value.Number same, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨raw, rfl, (scan _).mpr rfl, spelling⟩

theorem named_after {l cursor rest : Bytes} {key name : Str}
    (quote : ∀ t r, Quoted l t r ↔ t = key ∧ r = cursor) :
    Named l name rest ↔ name = key ∧ ∃ b m, trim cursor = b :: m ∧ b.val = 58 ∧ rest = trim m := by
  constructor
  · rintro ⟨r, b, m, quoted, trimmed, colon, final⟩
    obtain ⟨rfl, rfl⟩ := (quote _ _).mp quoted
    exact ⟨rfl, b, m, trimmed, colon, final⟩
  · rintro ⟨rfl, b, m, trimmed, colon, final⟩
    exact ⟨_, b, m, (quote _ _).mpr ⟨rfl, rfl⟩, trimmed, colon, final⟩

theorem named_colon {l cursor m rest : Bytes} {key name : Str} {b : Std.U8}
    (quote : ∀ t r, Quoted l t r ↔ t = key ∧ r = cursor)
    (trimmed : trim cursor = b :: m) (colon : b.val = 58) :
    Named l name rest ↔ name = key ∧ rest = trim m := by
  rw [named_after quote]
  constructor
  · rintro ⟨same, b', tail, next, _, eq⟩
    rw [trimmed] at next
    cases next
    exact ⟨same, eq⟩
  · rintro ⟨same, eq⟩
    exact ⟨same, b, m, trimmed, colon, eq⟩

theorem no_named_nonquote {b : Std.U8} {l : Bytes} (notQuote : b.val ≠ 34) (name : Str) (rest : Bytes) :
    ¬ Named (b :: l) name rest := by
  rintro ⟨_, _, _, ⟨_, _, eq, q, _⟩, _⟩
  exact notQuote ((List.cons.inj eq).1 ▸ q)

theorem no_named_empty (name : Str) (rest : Bytes) : ¬ Named [] name rest := by
  rintro ⟨_, _, _, ⟨_, _, eq, _⟩, _⟩
  cases eq

end AuthzProof.JsonRules
