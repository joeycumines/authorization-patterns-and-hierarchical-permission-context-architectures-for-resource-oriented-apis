module
public import AuthzProof.ContextJsonFields
public import Batteries.Data.List.Basic

/-! Bytes that spell a JSON value with a known meaning, wherever they stand in
    a document: strings, numbers, arrays and objects built from their parts.
    This is how a written message is read back (§4.4). -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextJson
open Triple
open JsonRules (Parse Part Digit Space Leaf Quoted Chars trim)

abbrev Bytes := List Std.U8
/-- What a node of a document is known to mean. -/
abbrev Means := json.Document → Std.Usize → Prop

/-- What may follow a value: nothing that could lengthen a number. -/
def Ends (rest : Bytes) : Prop := ∀ b t, rest = b :: t → ¬ Digit b ∧ b.val ≠ 46 ∧ b.val ≠ 101 ∧ b.val ≠ 69

def Shown (P : Means) (doc : json.Document) (i : Std.Usize) : Prop := isNull doc i = false ∧ P doc i

/-- These bytes are one value, `h` levels deep, whose node means `P`. -/
structure Spelled (h : Nat) (bs : Bytes) (P : Means) : Prop where
  solid : ∃ b t, bs = b :: t ∧ ¬ Space b ∧ b.val ≠ 93
  text : Utf8Valid bs
  reads : ∀ d ns rest, d + h ≤ 64 → ns.length + bs.length < UScalarTy.Usize.size → bs.length ≤ 4194304 → Ends rest →
    ∃ more, more.length ≤ bs.length ∧ more ≠ [] ∧ Parse 4194304 .value d (bs ++ rest) ns rest (ns ++ more) ∧
      ∀ doc i tail, doc.nodes.val = ns ++ more ++ tail → i.val + 1 = (ns ++ more).length → Shown P doc i

theorem Spelled.imp {h bs} {P Q : Means} (s : Spelled h bs P) (i : ∀ doc i, P doc i → Q doc i) : Spelled h bs Q :=
  ⟨s.solid, s.text, fun d ns rest a b c e => by
    obtain ⟨more, f, g, p, q⟩ := s.reads d ns rest a b c e
    exact ⟨more, f, g, p, fun doc j tail x y => ⟨(q doc j tail x y).1, i _ _ (q doc j tail x y).2⟩⟩⟩

theorem Spelled.deep {h k bs P} (s : Spelled h bs P) (le : h ≤ k) : Spelled k bs P :=
  ⟨s.solid, s.text, fun d ns rest a => s.reads d ns rest (by omega)⟩

theorem utf8_append {a b : Bytes} (x : Utf8Valid a) (y : Utf8Valid b) : Utf8Valid (a ++ b) := by
  induction x with
  | nil => exact y
  | cons head _ ih => rw [List.append_assoc]; exact .cons head ih

theorem trim_solid {bs : Bytes} (rest) (s : ∃ b t, bs = b :: t ∧ ¬ Space b ∧ b.val ≠ 93) : trim (bs ++ rest) = bs ++ rest := by
  obtain ⟨b, t, rfl, no, _⟩ := s
  simp [trim, no]

/-! ## Leaves -/

/-- A value that is a node of its own. -/
theorem leaf_spelled {bs : Bytes} {v : json.Value} (solid : ∃ b t, bs = b :: t ∧ ¬ Space b ∧ b.val ≠ 93) (text : Utf8Valid bs)
    (leaf : ∀ rest, Ends rest → Leaf (bs ++ rest) v rest) (real : v ≠ .Null) : Spelled 0 bs fun doc i => At doc i v := by
  refine ⟨solid, text, fun d ns rest _ _ _ ends => ⟨[v], ?_, by simp, .leaf (leaf rest ends), fun doc i tail same place => ?_⟩⟩
  · obtain ⟨b, t, rfl, _⟩ := solid; simp
  · have at_ : At doc i v := by
      have : i.val = ns.length := by simpa using place
      rw [At, same, this]; simp
    refine ⟨?_, at_⟩
    unfold isNull
    rw [show doc.nodes.val[i.val]? = some v from at_]
    cases v <;> first | rfl | exact (real rfl).elim

theorem flag_spelled (b : Bool) : Spelled 0 (if b then (bytes% "true").val else (bytes% "false").val) fun doc i => At doc i (.Bool b) := by
  cases b
  · refine leaf_spelled ⟨_, _, rfl, by decide, by decide⟩ (.of_ascii (by decide)) (fun rest _ => .no ?_) (by simp)
    exact ⟨_, rfl, rfl⟩
  · refine leaf_spelled ⟨_, _, rfl, by decide, by decide⟩ (.of_ascii (by decide)) (fun rest _ => .yes ?_) (by simp)
    exact ⟨_, rfl, rfl⟩

/-! ## Strings -/

def hexDigit (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n

/-- How one byte of a text is written inside quotes. -/
def quotedByte (b : Std.U8) : List Nat :=
  if b.val = 34 then [92, 34] else if b.val = 92 then [92, 92] else if b.val = 8 then [92, 98]
  else if b.val = 12 then [92, 102] else if b.val = 10 then [92, 110] else if b.val = 13 then [92, 114]
  else if b.val = 9 then [92, 116] else if b.val < 32 then [92, 117, 48, 48, hexDigit (b.val / 16), hexDigit (b.val % 16)]
  else [b.val]

/-- `out` is the quoted form of a text. -/
def Written (text : Bytes) (out : Bytes) : Prop := out.map UScalar.val = text.flatMap quotedByte

theorem Written.nil {out} (h : Written [] out) : out = [] := by simpa [Written] using h

theorem Written.cons {b text out} (h : Written (b :: text) out) :
    ∃ a c, out = a ++ c ∧ a.map UScalar.val = quotedByte b ∧ Written text c := by
  rw [Written, List.flatMap_cons] at h
  obtain ⟨a, c, rfl, x, y⟩ := List.map_eq_append_iff.mp h
  exact ⟨a, c, rfl, x, y⟩

private theorem hex_digit {b : Std.U8} {n : Nat} (small : n < 16) (h : b.val = hexDigit n) : JsonRules.Hex b n := by
  unfold hexDigit at h; unfold JsonRules.Hex
  split at h <;> omega

theorem quoted_chars {text : Bytes} {out : Bytes} (h : Written text out) (q : Std.U8) (quote : q.val = 34) (rest) :
    Chars (out ++ q :: rest) (text.map UScalar.val) rest := by
  induction text generalizing out with
  | nil => rw [h.nil]; exact .close quote
  | cons b text ih =>
    obtain ⟨a, c, rfl, x, y⟩ := h.cons
    have ih := ih y
    rw [List.append_assoc, List.map_cons]
    have two : ∀ e : Nat, a.map UScalar.val = [92, e] → ∃ s t, a = [s, t] ∧ s.val = 92 ∧ t.val = e := fun e h => by
      obtain ⟨s, l, rfl, p, h⟩ := List.map_eq_cons_iff.mp h
      obtain ⟨t, l, rfl, q, h⟩ := List.map_eq_cons_iff.mp h
      cases List.map_eq_nil_iff.mp h
      exact ⟨s, t, rfl, p, q⟩
    have esc : ∀ e : Nat, a.map UScalar.val = [92, e] → (∀ t : Std.U8, t.val = e → JsonRules.Escape t b.val) →
        Chars (a ++ (c ++ q :: rest)) (b.val :: text.map UScalar.val) rest := fun e h k => by
      obtain ⟨s, t, rfl, p, r⟩ := two e h
      exact .escape p (k t r) ih
    unfold quotedByte at x
    split at x
    · rename_i h; exact esc _ x fun t e => .inl ⟨e, h⟩
    split at x
    · rename_i h; exact esc _ x fun t e => .inr (.inl ⟨e, h⟩)
    split at x
    · rename_i h; exact esc _ x fun t e => by unfold JsonRules.Escape; omega
    split at x
    · rename_i h; exact esc _ x fun t e => by unfold JsonRules.Escape; omega
    split at x
    · rename_i h; exact esc _ x fun t e => by unfold JsonRules.Escape; omega
    split at x
    · rename_i h; exact esc _ x fun t e => by unfold JsonRules.Escape; omega
    split at x
    · rename_i h; exact esc _ x fun t e => by unfold JsonRules.Escape; omega
    split at x
    · rename_i small
      obtain ⟨s, l, rfl, p₁, x⟩ := List.map_eq_cons_iff.mp x
      obtain ⟨u, l, rfl, p₂, x⟩ := List.map_eq_cons_iff.mp x
      obtain ⟨d₁, l, rfl, p₃, x⟩ := List.map_eq_cons_iff.mp x
      obtain ⟨d₂, l, rfl, p₄, x⟩ := List.map_eq_cons_iff.mp x
      obtain ⟨d₃, l, rfl, p₅, x⟩ := List.map_eq_cons_iff.mp x
      obtain ⟨d₄, l, rfl, p₆, x⟩ := List.map_eq_cons_iff.mp x
      cases List.map_eq_nil_iff.mp x
      have code : JsonRules.utf8 b.val = [b.val] := by rw [JsonRules.utf8, ite_eq_left (by omega)]
      rw [show b.val :: text.map UScalar.val = JsonRules.utf8 b.val ++ text.map UScalar.val by rw [code]; rfl]
      refine .unicode p₁ p₂ (m := c ++ q :: rest) ⟨d₁, d₂, d₃, d₄, 0, 0, b.val / 16, b.val % 16, rfl, hex_digit (by decide) p₃, hex_digit (by decide) p₄,
        hex_digit (by omega) p₅, hex_digit (by omega) p₆, by omega⟩ (by omega) ih
    · obtain ⟨s, l, rfl, p, x⟩ := List.map_eq_cons_iff.mp x
      cases List.map_eq_nil_iff.mp x
      cases UScalar.val_inj p
      exact .plain (by omega) (by omega) (by omega) ih

private theorem written_length {text out : Bytes} (h : Written text out) : text.length ≤ out.length := by
  have : out.length = (text.flatMap quotedByte).length := by rw [← h, List.length_map]
  rw [this]; clear this h
  induction text with
  | nil => simp
  | cons b t ih =>
    have : 1 ≤ (quotedByte b).length := by unfold quotedByte; (repeat' split) <;> simp
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- Quoting keeps text text: only ASCII bytes are rewritten, and to ASCII. -/
theorem written_text {text out : Bytes} (valid : Utf8Valid text) (h : Written text out) : Utf8Valid out := by
  have high : ∀ b : Std.U8, 128 ≤ b.val → quotedByte b = [b.val] := fun b big => by
    unfold quotedByte
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have low : ∀ b : Std.U8, b.val < 128 → ∀ n ∈ quotedByte b, n < 128 := fun b small n m => by
    have dig : ∀ k, k < 16 → hexDigit k < 128 := fun k h => by unfold hexDigit; split <;> omega
    have := dig (b.val / 16) (by omega); have := dig (b.val % 16) (by omega)
    unfold quotedByte at m
    (repeat' split at m) <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m <;> omega
  have copy : ∀ {unit : Bytes} {rest o : Bytes}, (∀ b ∈ unit, 128 ≤ b.val) → Written (unit ++ rest) o → ∃ c, o = unit ++ c ∧ Written rest c := by
    intro unit
    induction unit with
    | nil => intro rest o _ h; exact ⟨o, rfl, h⟩
    | cons b unit ih =>
      intro rest o big h
      obtain ⟨a, c, rfl, x, y⟩ := Written.cons h
      rw [high b (big b (by simp))] at x
      obtain ⟨s, l, rfl, p, x⟩ := List.map_eq_cons_iff.mp x
      cases List.map_eq_nil_iff.mp x
      cases UScalar.val_inj p
      obtain ⟨d, rfl, z⟩ := ih (fun b m => big b (by simp [m])) y
      exact ⟨d, rfl, z⟩
  induction valid generalizing out with
  | nil => rw [h.nil]; exact .nil
  | @cons unit rest head _ ih =>
    have split : (∃ b, unit = [b] ∧ b.val < 128) ∨ ∀ b ∈ unit, 128 ≤ b.val := by
      cases head <;> first | (left; exact ⟨_, rfl, by assumption⟩) | (right; simp only [List.mem_cons, List.not_mem_nil, or_false]; unfold Utf8Continuation at *; rintro b (rfl | rfl | rfl | rfl) <;> omega) | (right; simp only [List.mem_cons, List.not_mem_nil, or_false]; unfold Utf8Continuation at *; rintro b (rfl | rfl | rfl) <;> omega) | (right; simp only [List.mem_cons, List.not_mem_nil, or_false]; unfold Utf8Continuation at *; rintro b (rfl | rfl) <;> omega)
    rcases split with ⟨b, rfl, small⟩ | big
    · obtain ⟨a, c, rfl, x, y⟩ := Written.cons h
      refine utf8_append (.of_ascii fun d m => ?_) (ih y)
      exact low b small _ (x ▸ List.mem_map_of_mem m)
    · obtain ⟨c, rfl, y⟩ := copy big h
      exact .cons head (ih y)

/-- A quoted text is a string node holding that text. -/
theorem string_spelled {t : Str} {out : Bytes} (valid : Utf8Valid t.bytes.val) (h : Written t.bytes.val out) :
    Spelled 0 ((⟨34, by decide⟩ : Std.U8) :: (out ++ [⟨34, by decide⟩])) fun doc i => At doc i (.String t) := by
  refine leaf_spelled ⟨_, _, rfl, by decide, by decide⟩ ?_ (fun rest _ => .string ⟨_, _, rfl, rfl, ?_, valid⟩) (by simp)
  · exact utf8_append (a := [_]) (.of_ascii (by decide)) (utf8_append (written_text valid h) (.of_ascii (by decide)))
  · change Chars ((out ++ [_]) ++ rest) _ rest
    rw [List.append_assoc]; exact quoted_chars h _ rfl _

/-! ## Arrays -/

def comma : Std.U8 := ⟨44, by decide⟩

/-- Every part after the first, each behind a comma. -/
def behind (parts : List Bytes) : Bytes := parts.flatMap (comma :: ·)

def commas : List Bytes → Bytes
  | [] => []
  | x :: xs => x ++ behind xs

theorem behind_length (parts : List Bytes) : parts.length ≤ (behind parts).length := by
  induction parts with
  | nil => simp [behind]
  | cons p ps ih => simp only [behind, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; omega

theorem behind_text {parts : List Bytes} (h : ∀ p ∈ parts, Utf8Valid p) : Utf8Valid (behind parts) := by
  induction parts with
  | nil => exact .nil
  | cons p ps ih =>
    exact utf8_append (a := comma :: p) (utf8_append (a := [comma]) (.of_ascii (by decide)) (h p (by simp))) (ih fun q m => h q (by simp [m]))

theorem commas_text {parts : List Bytes} (h : ∀ p ∈ parts, Utf8Valid p) : Utf8Valid (commas parts) := by
  cases parts with
  | nil => exact .nil
  | cons p ps => exact utf8_append (h p (by simp)) (behind_text fun q m => h q (by simp [m]))

private theorem ends_behind (parts : List Bytes) (z : Std.U8) (rest) (last : ¬ Digit z ∧ z.val ≠ 46 ∧ z.val ≠ 101 ∧ z.val ≠ 69) :
    Ends (behind parts ++ z :: rest) := by
  intro b t h
  cases parts with
  | nil => cases h; exact last
  | cons => cases h; exact ⟨by decide, by decide, by decide, by decide⟩

private theorem items_read {α : Type} {spell : α → Bytes} {P : α → Means} {h : Nat} {d : Nat} (depth : d + 1 + h ≤ 64) (z : Std.U8) (close : z.val = 93) (rest : Bytes) :
    ∀ (xs : List α), (∀ x ∈ xs, Spelled h (spell x) (P x)) → ∀ (acc : Vec Std.Usize) (ns : List json.Value),
      acc.val.length + xs.length ≤ 4194304 → (behind (xs.map spell)).length ≤ 4194304 →
      ns.length + (behind (xs.map spell)).length < UScalarTy.Usize.size →
      ∃ (more : List json.Value) (new : List Std.Usize) (all : Vec Std.Usize), more.length ≤ (behind (xs.map spell)).length ∧ all.val = acc.val ++ new ∧
        Parse 4194304 (.items acc) d (behind (xs.map spell) ++ z :: rest) ns rest (ns ++ more ++ [.Array all]) ∧
        ∀ doc tail, doc.nodes.val = ns ++ more ++ tail → List.Forall₂ (fun j x => Shown (P x) doc j) new xs := by
  intro xs
  induction xs with
  | nil =>
    intro _ acc ns _ _ _
    refine ⟨[], [], acc, Nat.zero_le _, by simp, ?_, fun _ _ _ => .nil⟩
    rw [List.append_nil]
    refine .lastItem (b := z) ?_ close
    have : ¬ Space z := by unfold Space; omega
    simp [behind, trim, this]
  | cons x xs ih =>
    intro each acc ns few small room
    have shape : behind ((x :: xs).map spell) = comma :: (spell x ++ behind (xs.map spell)) := by simp [behind]
    rw [shape] at small room ⊢
    simp only [List.length_cons, List.length_append] at few small room
    have sx := each x (by simp)
    obtain ⟨one, few₁, some_, p₁, q₁⟩ := sx.reads (d + 1) ns (behind (xs.map spell) ++ z :: rest) (by omega) (by omega) (by omega)
      (ends_behind _ _ _ (by unfold Digit; omega))
    have pos : 0 < one.length := List.length_pos_iff.mpr some_
    have size : (ns ++ one).length < UScalarTy.Usize.size := by rw [List.length_append]; omega
    have wide : 4194305 < UScalarTy.Usize.size := by decide
    let i : Std.Usize := ⟨(ns ++ one).length - 1, by omega⟩
    have last : i.val + 1 = (ns ++ one).length := by change (ns ++ one).length - 1 + 1 = _; rw [List.length_append]; omega
    let ys : Vec Std.Usize := ⟨acc.val ++ [i], by rw [List.length_append]; simp; omega⟩
    obtain ⟨more, new, all, few₂, grown, p₂, q₂⟩ := ih (fun y m => each y (by simp [m])) ys (ns ++ one)
      (by change (acc.val ++ [i]).length + _ ≤ _; rw [List.length_append]; simp; omega) (by omega) (by rw [List.length_append]; omega)
    refine ⟨one ++ more, i :: new, all, by simp only [List.length_cons, List.length_append]; omega,
      by rw [grown]; change acc.val ++ [i] ++ new = _; simp, ?_, fun doc tail same => ?_⟩
    · rw [← List.append_assoc ns]
      refine .nextItem (b := comma) (m := spell x ++ behind (xs.map spell) ++ z :: rest) (by simp [trim, Space, comma]) rfl (by omega) ?_ last rfl p₂
      rw [List.append_assoc, trim_solid _ sx.solid]
      exact p₁
    · exact .cons (q₁ doc i (more ++ tail) (by simpa using same) last) (q₂ doc tail (by simpa using same))

/-- An array whose parts are spelled is an array node of nodes with their meanings. -/
theorem array_spelled {α : Type} {spell : α → Bytes} {P : α → Means} {h : Nat} (xs : List α) (each : ∀ x ∈ xs, Spelled h (spell x) (P x)) :
    Spelled (h + 1) ((⟨91, by decide⟩ : Std.U8) :: (commas (xs.map spell) ++ [⟨93, by decide⟩])) fun doc i =>
      ∃ items, At doc i (.Array items) ∧ List.Forall₂ (fun j x => Shown (P x) doc j) items.val xs := by
  have final : ∀ {doc : json.Document} {i : Std.Usize} {ns : List json.Value} {v tail}, doc.nodes.val = ns ++ [v] ++ tail → i.val + 1 = (ns ++ [v]).length →
      At doc i v := by
    intro doc i ns v tail same place
    have : i.val = ns.length := by simpa using place
    rw [At, same, this]; simp
  refine ⟨⟨_, _, rfl, by decide, by decide⟩, utf8_append (a := [_]) (.of_ascii (by decide)) (utf8_append (commas_text fun p m => ?_) (.of_ascii (by decide))), ?_⟩
  · obtain ⟨x, inside, rfl⟩ := List.mem_map.mp m; exact (each x inside).text
  intro d ns rest depth room small ends
  cases xs with
  | nil =>
    refine ⟨[.Array (Vec.new _)], by simp, by simp, .noItems rfl (by omega) (e := ⟨93, by decide⟩) (by simp [commas, trim, Space]) rfl, fun doc i tail same place => ?_⟩
    have a := final (ns := ns) same place
    exact ⟨by rw [isNull, a], _, a, .nil⟩
  | cons x xs =>
    have shape : commas ((x :: xs).map spell) = spell x ++ behind (xs.map spell) := rfl
    rw [shape] at room small ⊢
    simp only [List.length_cons, List.length_append, List.length_nil] at room small
    have sx := each x (by simp)
    obtain ⟨one, few₁, some_, p₁, q₁⟩ := sx.reads (d + 1) ns (behind (xs.map spell) ++ (⟨93, by decide⟩ : Std.U8) :: rest) (by omega) (by omega) (by omega)
      (ends_behind _ _ _ (by decide))
    have pos : 0 < one.length := List.length_pos_iff.mpr some_
    have size : (ns ++ one).length < UScalarTy.Usize.size := by rw [List.length_append]; omega
    let i : Std.Usize := ⟨(ns ++ one).length - 1, by omega⟩
    have last : i.val + 1 = (ns ++ one).length := by change (ns ++ one).length - 1 + 1 = _; rw [List.length_append]; omega
    let first : Vec Std.Usize := ⟨[i], (by decide : 1 < UScalarTy.Usize.size)⟩
    have count := behind_length (xs.map spell)
    rw [List.length_map] at count
    obtain ⟨more, new, all, few₂, grown, p₂, q₂⟩ := items_read (d := d) (by omega) ⟨93, by decide⟩ rfl rest xs (fun y m => each y (by simp [m])) first (ns ++ one)
      (by change 1 + _ ≤ _; omega) (by omega) (by rw [List.length_append]; omega)
    refine ⟨one ++ more ++ [.Array all], by simp only [List.length_cons, List.length_append, List.length_nil]; omega, by simp, ?_, fun doc j tail same place => ?_⟩
    · obtain ⟨b, t, start, plain, open_⟩ := sx.solid
      have whole : ((⟨91, by decide⟩ : Std.U8) :: (spell x ++ behind (xs.map spell) ++ [⟨93, by decide⟩])) ++ rest =
          (⟨91, by decide⟩ : Std.U8) :: (spell x ++ (behind (xs.map spell) ++ (⟨93, by decide⟩ : Std.U8) :: rest)) := by simp
      rw [whole, show ns ++ (one ++ more ++ [json.Value.Array all]) = ns ++ one ++ more ++ [.Array all] by simp]
      refine .items rfl (by omega) (by decide) ?_ ?_ last rfl p₂
      · intro e t' eq; rw [trim_solid _ sx.solid, start] at eq; cases eq; exact open_
      · rw [trim_solid _ sx.solid]; exact p₁
    · have a : At doc j (.Array all) := final (ns := ns ++ one ++ more) (tail := tail) (by simpa using same) (by simpa using place)
      refine ⟨by rw [isNull, a], all, a, ?_⟩
      rw [grown]
      exact .cons (q₁ doc i (more ++ [.Array all] ++ tail) (by simpa using same) last) (q₂ doc ([.Array all] ++ tail) (by simpa using same))

/-! ## Objects -/

structure Entry where
  key : Bytes
  bytes : Bytes
  means : Means

/-- A key that needs no escapes. -/
def Bare (key : Bytes) : Prop := ∀ b ∈ key, 32 ≤ b.val ∧ b.val < 128 ∧ b.val ≠ 34 ∧ b.val ≠ 92
instance (key : Bytes) : Decidable (Bare key) := inferInstanceAs (Decidable (∀ b ∈ key, _))

def Entry.spell (m : Entry) : Bytes :=
  (⟨34, by decide⟩ : Std.U8) :: (m.key ++ (⟨34, by decide⟩ : Std.U8) :: (⟨58, by decide⟩ : Std.U8) :: m.bytes)

def Held (doc : json.Document) (p : Str × Std.Usize) (m : Entry) : Prop := p.1.bytes.val = m.key ∧ Shown m.means doc p.2

private theorem bare_chars {key : Bytes} (h : Bare key) (rest) : Chars (key ++ (⟨34, by decide⟩ : Std.U8) :: rest) (key.map UScalar.val) rest := by
  induction key with
  | nil => exact .close rfl
  | cons b key ih =>
    have := h b (by simp)
    exact .plain this.1 this.2.2.1 this.2.2.2 (ih fun c m => h c (by simp [m]))

private theorem member_named {m : Entry} (h : Bare m.key) (small : m.key.length < UScalarTy.Usize.size) (solid : ∃ b t, m.bytes = b :: t ∧ ¬ Space b ∧ b.val ≠ 93) (rest) :
    JsonRules.Named (trim (m.spell ++ rest)) ⟨⟨m.key, small⟩⟩ (m.bytes ++ rest) := by
  have same : trim (m.spell ++ rest) = (⟨34, by decide⟩ : Std.U8) :: (m.key ++ (⟨34, by decide⟩ : Std.U8) :: ((⟨58, by decide⟩ : Std.U8) :: (m.bytes ++ rest))) := by
    simp [trim, Entry.spell, Space]
  rw [same]
  refine ⟨_, ⟨58, by decide⟩, m.bytes ++ rest, ⟨_, _, rfl, rfl, bare_chars h _, ?_⟩, by simp [trim, Space], rfl, (trim_solid _ solid).symm⟩
  exact .of_ascii fun b m => (h b m).2.1

private theorem members_read {h : Nat} {d : Nat} (depth : d + 1 + h ≤ 64) (z : Std.U8) (close : z.val = 125) (rest : Bytes) :
    ∀ (ms : List Entry), (∀ m ∈ ms, Bare m.key ∧ Spelled h m.bytes m.means) → ∀ (acc : Vec (Str × Std.Usize)) (ns : List json.Value),
      acc.val.length + ms.length ≤ 4096 → (behind (ms.map Entry.spell)).length ≤ 4194304 →
      ns.length + (behind (ms.map Entry.spell)).length < UScalarTy.Usize.size →
      ∃ (more : List json.Value) (new : List (Str × Std.Usize)) (all : Vec (Str × Std.Usize)), more.length ≤ (behind (ms.map Entry.spell)).length ∧ all.val = acc.val ++ new ∧
        Parse 4194304 (.members acc) d (behind (ms.map Entry.spell) ++ z :: rest) ns rest (ns ++ more ++ [.Object all]) ∧
        ∀ doc tail, doc.nodes.val = ns ++ more ++ tail → List.Forall₂ (Held doc) new ms := by
  intro ms
  induction ms with
  | nil =>
    intro _ acc ns _ _ _
    refine ⟨[], [], acc, Nat.zero_le _, by simp, ?_, fun _ _ _ => .nil⟩
    rw [List.append_nil]
    refine .lastMember (b := z) ?_ close
    have : ¬ Space z := by unfold Space; omega
    simp [behind, trim, this]
  | cons x xs ih =>
    intro each acc ns few small room
    have shape : behind ((x :: xs).map Entry.spell) = comma :: (x.spell ++ behind (xs.map Entry.spell)) := by simp [behind]
    rw [shape] at small room ⊢
    have weight : x.spell.length = x.key.length + x.bytes.length + 3 := by simp [Entry.spell]; omega
    simp only [List.length_cons, List.length_append] at few small room
    obtain ⟨bare, sx⟩ := each x (by simp)
    obtain ⟨one, few₁, some_, p₁, q₁⟩ := sx.reads (d + 1) ns (behind (xs.map Entry.spell) ++ z :: rest) (by omega) (by omega) (by omega)
      (ends_behind _ _ _ (by unfold Digit; omega))
    have pos : 0 < one.length := List.length_pos_iff.mpr some_
    have size : (ns ++ one).length < UScalarTy.Usize.size := by rw [List.length_append]; omega
    have wide : 4194305 < UScalarTy.Usize.size := by decide
    let i : Std.Usize := ⟨(ns ++ one).length - 1, by omega⟩
    have last : i.val + 1 = (ns ++ one).length := by change (ns ++ one).length - 1 + 1 = _; rw [List.length_append]; omega
    let t : Str := ⟨⟨x.key, by omega⟩⟩
    let ys : Vec (Str × Std.Usize) := ⟨acc.val ++ [(t, i)], by rw [List.length_append]; simp; omega⟩
    obtain ⟨more, new, all, few₂, grown, p₂, q₂⟩ := ih (fun y m => each y (by simp [m])) ys (ns ++ one)
      (by change (acc.val ++ [(t, i)]).length + _ ≤ _; rw [List.length_append]; simp; omega) (by omega) (by rw [List.length_append]; omega)
    refine ⟨one ++ more, (t, i) :: new, all, by simp only [List.length_cons, List.length_append]; omega,
      by rw [grown]; change acc.val ++ [(t, i)] ++ new = _; simp, ?_, fun doc tail same => ?_⟩
    · rw [← List.append_assoc ns]
      refine .nextMember (b := comma) (m := x.spell ++ (behind (xs.map Entry.spell) ++ z :: rest)) (by simp [trim, Space, comma]) rfl (by omega)
        (member_named bare (by omega) sx.solid _) p₁ last rfl p₂
    · exact .cons ⟨rfl, q₁ doc i (more ++ tail) (by simpa using same) last⟩ (q₂ doc tail (by simpa using same))

/-- `{}` is an object with no pairs. -/
theorem empty_spelled : Spelled 1 (bytes% "{}").val fun doc i => ∃ pairs : Vec (Str × Std.Usize), At doc i (.Object pairs) ∧ pairs.val = [] := by
  refine ⟨⟨_, _, rfl, by decide, by decide⟩, .of_ascii (by decide), fun d ns rest depth _ _ _ => ?_⟩
  refine ⟨[.Object (Vec.new _)], by decide, by simp, .noMembers rfl (by omega) (e := ⟨125, by decide⟩) (l := (⟨125, by decide⟩ : Std.U8) :: rest) (by simp [trim, Space]) rfl, fun doc i tail same place => ?_⟩
  have a : At doc i (.Object (Vec.new _)) := by
    have : i.val = ns.length := by simpa using place
    rw [At, same, this]; simp
  exact ⟨by rw [isNull, a], _, a, rfl⟩

/-- An object whose members are spelled is an object node with those names and meanings, in order. -/
theorem object_spelled {h : Nat} (x : Entry) (xs : List Entry) (each : ∀ m ∈ x :: xs, Bare m.key ∧ Spelled h m.bytes m.means) (few : xs.length < 4096) :
    Spelled (h + 1) ((⟨123, by decide⟩ : Std.U8) :: (commas ((x :: xs).map Entry.spell) ++ [⟨125, by decide⟩])) fun doc i =>
      ∃ pairs, At doc i (.Object pairs) ∧ List.Forall₂ (Held doc) pairs.val (x :: xs) := by
  refine ⟨⟨_, _, rfl, by decide, by decide⟩, utf8_append (a := [_]) (.of_ascii (by decide)) (utf8_append (a := commas ((x :: xs).map Entry.spell)) (b := [⟨125, by decide⟩]) (commas_text fun p m => ?_) (.of_ascii (by decide))), ?_⟩
  · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp m
    obtain ⟨bare, s⟩ := each one inside
    change Utf8Valid ([⟨34, by decide⟩] ++ (one.key ++ ([⟨34, by decide⟩, ⟨58, by decide⟩] ++ one.bytes)))
    exact utf8_append (a := [_]) (.of_ascii (by decide)) (utf8_append (.of_ascii fun b k => (bare b k).2.1)
      (utf8_append (a := [⟨34, by decide⟩, ⟨58, by decide⟩]) (.of_ascii (by decide)) s.text))
  intro d ns rest depth room small ends
  have shape : commas ((x :: xs).map Entry.spell) = x.spell ++ behind (xs.map Entry.spell) := rfl
  rw [shape] at room small ⊢
  have weight : x.spell.length = x.key.length + x.bytes.length + 3 := by simp [Entry.spell]; omega
  simp only [List.length_cons, List.length_append, List.length_nil] at room small
  obtain ⟨bare, sx⟩ := each x (by simp)
  obtain ⟨one, few₁, some_, p₁, q₁⟩ := sx.reads (d + 1) ns (behind (xs.map Entry.spell) ++ (⟨125, by decide⟩ : Std.U8) :: rest) (by omega) (by omega) (by omega)
    (ends_behind _ _ _ (by decide))
  have pos : 0 < one.length := List.length_pos_iff.mpr some_
  have size : (ns ++ one).length < UScalarTy.Usize.size := by rw [List.length_append]; omega
  let i : Std.Usize := ⟨(ns ++ one).length - 1, by omega⟩
  have last : i.val + 1 = (ns ++ one).length := by change (ns ++ one).length - 1 + 1 = _; rw [List.length_append]; omega
  let t : Str := ⟨⟨x.key, by omega⟩⟩
  let first : Vec (Str × Std.Usize) := ⟨[(t, i)], (by decide : 1 < UScalarTy.Usize.size)⟩
  obtain ⟨more, new, all, few₂, grown, p₂, q₂⟩ := members_read (d := d) (by omega) ⟨125, by decide⟩ rfl rest xs (fun y m => each y (by simp [m])) first (ns ++ one)
    (by change 1 + _ ≤ _; omega) (by omega) (by rw [List.length_append]; omega)
  refine ⟨one ++ more ++ [.Object all], by simp only [List.length_cons, List.length_append, List.length_nil]; omega, by simp, ?_, fun doc j tail same place => ?_⟩
  · have whole : ((⟨123, by decide⟩ : Std.U8) :: (x.spell ++ behind (xs.map Entry.spell) ++ [⟨125, by decide⟩])) ++ rest =
        (⟨123, by decide⟩ : Std.U8) :: (x.spell ++ (behind (xs.map Entry.spell) ++ (⟨125, by decide⟩ : Std.U8) :: rest)) := by simp
    rw [whole, show ns ++ (one ++ more ++ [json.Value.Object all]) = ns ++ one ++ more ++ [.Object all] by simp]
    exact .members rfl (by omega) (member_named bare (by omega) sx.solid _) p₁ last rfl p₂
  · have a : At doc j (.Object all) := by
      have : j.val = (ns ++ one ++ more).length := by
        have := place; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
      rw [At, same, this, show ns ++ (one ++ more ++ [json.Value.Object all]) ++ tail = (ns ++ one ++ more) ++ (.Object all :: tail) by simp]
      simp
    refine ⟨by rw [isNull, a], all, a, ?_⟩
    rw [grown]
    exact .cons ⟨rfl, q₁ doc i (more ++ [.Object all] ++ tail) (by simpa using same) last⟩ (q₂ doc ([.Object all] ++ tail) (by simpa using same))

/-! ## A whole document -/

/-- Bytes that spell a value are one document, whose root has the meaning. -/
theorem Spelled.document {h bs P} (s : Spelled h bs P) (deep : h ≤ 64) (small : bs.length ≤ 4194304) :
    ∃ doc, JsonRules.Reads (JsonRules.arrayLimit true) bs doc ∧ P doc doc.root := by
  have wide : 4194305 < UScalarTy.Usize.size := by decide
  obtain ⟨more, few, some_, p, q⟩ := s.reads 0 [] [] (by omega) (by simp; omega) small (fun _ _ h => by cases h)
  have pos : 0 < more.length := List.length_pos_iff.mpr some_
  let doc : json.Document := ⟨⟨more, by omega⟩, ⟨more.length - 1, by omega⟩⟩
  have last : doc.root.val + 1 = more.length := by change more.length - 1 + 1 = _; omega
  have start := trim_solid [] s.solid
  rw [List.append_nil] at start p
  refine ⟨doc, ⟨small, s.text, [], ?_, rfl, last⟩, (q doc doc.root [] (by simp [doc]) (by simpa using last)).2⟩
  rw [start]; exact (List.nil_append more ▸ p : Parse 4194304 .value 0 bs [] [] more)

end AuthzProof.ContextJson
