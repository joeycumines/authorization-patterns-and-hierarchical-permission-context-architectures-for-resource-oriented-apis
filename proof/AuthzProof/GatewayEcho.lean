module
public import AuthzProof.GatewayBody
public import AuthzProof.RawJsonLeaf
public import AuthzProof.RawJsonChars

/-! What the gateway writes says what the gateway built: a reader of the text
    finds the same document, whatever limits the reader has. -/
@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open JsonRules (Parse Part Chars Quoted Number Escape trim digits Reads arrayLimit)
open ContextJson (commas behind comma quoted Ends)

/-! ## Texts and numbers are read in one way -/

theorem Chars.unique {l o r p q} (h : Chars l o r) (k : Chars l p q) : o = p ∧ r = q := by
  induction h generalizing p q with
  | close a =>
    cases k with
    | close => exact ⟨rfl, rfl⟩
    | plain | escape | unicode | pair => omega
  | plain a b c _ ih =>
    cases k with
    | plain _ _ _ k => obtain ⟨rfl, rfl⟩ := ih k; exact ⟨rfl, rfl⟩
    | close | escape | unicode | pair => omega
  | escape a e _ ih =>
    cases k with
    | escape _ e' k => obtain ⟨rfl, rfl⟩ := ih k; unfold Escape at e e'; exact ⟨by congr 1; omega, rfl⟩
    | close | plain => omega
    | unicode _ u => unfold Escape at e; omega
    | pair _ u => unfold Escape at e; omega
  | unicode a u hex s _ ih =>
    obtain ⟨tail, read, rfl⟩ := (JsonRules.chars_unicode a u hex s _ _).mp k
    obtain ⟨rfl, rfl⟩ := ih read; exact ⟨rfl, rfl⟩
  | pair a u hex x y e s v hex' z w _ ih =>
    obtain ⟨tail, read, same⟩ := (JsonRules.chars_pair a u hex ⟨x, y⟩ e s v hex' ⟨z, w⟩ _ _).mp k
    obtain ⟨rfl, rfl⟩ := ih read; exact ⟨same.symm, rfl⟩

theorem quoted_echo {k t : Str} {rest rest'} (h : Quoted (quoted k.bytes.val ++ rest) t rest') : t = k ∧ rest' = rest := by
  obtain ⟨q, m, e, _, c, _⟩ := h
  have own := ContextJson.quoted_chars (ContextJson.quoted_written k.bytes.val) ⟨34, by decide⟩ rfl rest
  simp only [quoted, List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq] at e
  rw [← e.2] at c
  obtain ⟨same, rfl⟩ := Chars.unique c own
  exact ⟨NameParse.str_ext ((List.map_inj_right (fun _ _ => UScalar.val_inj)).mp same), rfl⟩

private theorem digits_append (l : Text) {rest : Text} (ends : Ends rest) : digits (l ++ rest) = digits l ++ rest := by
  induction l with
  | nil =>
    cases rest with
    | nil => rfl
    | cons b t => simp [digits, (ends b t rfl).1]
  | cons b l ih =>
    by_cases d : JsonRules.Digit b
    · simp only [digits, List.cons_append, List.dropWhile_cons, decide_eq_true d, ite_true] at ih ⊢; exact ih
    · simp [digits, d]

/-- A whole number stays one before anything that cannot extend it. -/
theorem number_append {raw rest : Text} (h : Number raw []) (ends : Ends rest) : Number (raw ++ rest) rest := by
  obtain ⟨a, b, c, s, w, f, e⟩ := h
  have front {P : Std.U8 → Prop} {l : Text} (no : ∀ b t, l = b :: t → ¬ P b) (out : ∀ b t, rest = b :: t → ¬ P b) : ∀ b t, l ++ rest = b :: t → ¬ P b := fun b t e => by
    cases l with
    | nil => exact out b t e
    | cons => cases e; exact no _ _ rfl
  refine ⟨a ++ rest, b ++ rest, c ++ rest, ?_, ?_, ?_, ?_⟩
  · cases s with
    | some p => exact .some p
    | none no =>
      cases w with
      | zero z => exact .none fun x t e => by cases e; exact no _ _ rfl
      | more => exact .none fun x t e => by cases e; exact no _ _ rfl
  · cases w with
    | zero z no => exact .zero z (front no fun b t e => (ends b t e).1)
    | more d n => rw [← digits_append _ ends]; exact .more d n
  · cases f with
    | none no => exact .none (front (P := fun b => b.val = 46) no fun b t e => (ends b t e).2.1)
    | @some _ l d ne =>
      rw [← digits_append _ ends]
      exact .some (l := l ++ rest) d (by rw [digits_append _ ends]; exact fun h => ne (List.append_cancel_right h))
  · generalize nil : ([] : Text) = z at e
    cases e with
    | none no => subst nil; exact .none fun b t e => (ends b t e).2.2
    | @some _ l m d s ne =>
      have shape : rest = digits (m ++ rest) := by rw [digits_append _ ends, ← nil]; rfl
      have longer : digits (m ++ rest) ≠ m ++ rest := by rw [digits_append _ ends]; exact fun h => ne (List.append_cancel_right h)
      have sign : JsonRules.Sign (fun b => b.val = 43 ∨ b.val = 45) (l ++ rest) (m ++ rest) := by
        cases s with
        | some p => exact .some p
        | none no =>
          cases l with
          | nil => exact (ne rfl).elim
          | cons x l => exact .none fun b t e => by cases e; exact no _ _ rfl
      have all := JsonRules.Exponent.some (b := _) d sign longer
      rw [← shape] at all
      exact all

/-! ## Documents -/

/-- A document whose numbers are JSON numbers. -/
inductive Proper : Tree → Prop
  | null : Proper .null
  | flag {b} : Proper (.flag b)
  | number {raw} : Number raw.val [] → Proper (.number raw)
  | text {t} : Proper (.text t)
  | list {ts} : (∀ t ∈ ts, Proper t) → Proper (.list ts)
  | record {ms : List Named_} : (∀ m ∈ ms, Proper m.2) → Proper (.record ms)

theorem Proper.solid {t} (h : Proper t) : ∃ b l, write t = b :: l ∧ ¬ JsonRules.Space b ∧ b.val ≠ 93 := by
  cases h with
  | null => exact ⟨_, _, by rw [write], by decide, by decide⟩
  | @flag b => cases b <;> exact ⟨_, _, by rw [write], by decide, by decide⟩
  | text => exact ⟨_, _, by rw [write]; rfl, by decide, by decide⟩
  | list => exact ⟨_, _, by rw [write], by decide, by decide⟩
  | record => exact ⟨_, _, by rw [write], by decide, by decide⟩
  | @number raw n =>
    rw [write]
    cases e : raw.val with
    | nil => rw [e] at n; have := number_size n; simp at this
    | cons b l =>
      rw [e] at n
      have := JsonRules.number_head n
      unfold JsonRules.Digit at this
      exact ⟨b, l, rfl, by unfold JsonRules.Space; omega, by omega⟩

/-- What a reader finds: the rest untouched, and `t` in the last new node. -/
def Echoes (t : Tree) : Prop := ∀ {limit d rest ns rest' after}, Ends rest → Parse limit .value d (write t ++ rest) ns rest' after →
  rest' = rest ∧ ∃ own more, after = ns ++ more ∧ more ≠ [] ∧ Holds after (after.length - 1) t own

private theorem at_end {ns : Cells} {v : json.Value} : (ns ++ [v])[(ns ++ [v]).length - 1]? = some v := by simp

private theorem leaf_echo {t : Tree} {b l} (shape : write t = b :: l) (arr : b.val ≠ 91) (obj : b.val ≠ 123)
    (one : ∀ {rest v rest'}, Ends rest → JsonRules.Leaf (write t ++ rest) v rest' → rest' = rest ∧ v = cell t) (lone : Lone t) : Echoes t := fun {_ _ rest _ rest' _} ends h => by
  have h' := h
  rw [shape] at h'
  obtain ⟨v, leaf, rfl⟩ := (JsonRules.value_leaf_iff arr obj).mp h'
  have leaf : JsonRules.Leaf (write t ++ rest) v rest' := by rw [shape]; exact leaf
  obtain ⟨rfl, rfl⟩ := one ends leaf
  exact ⟨rfl, _, _, rfl, by simp, lone.holds at_end⟩

private theorem follows (parts : List Text) (z : Std.U8) (rest) (last : ¬ JsonRules.Digit z ∧ z.val ≠ 46 ∧ z.val ≠ 101 ∧ z.val ≠ 69) : Ends (behind parts ++ z :: rest) := by
  intro b t h
  cases parts with
  | nil => cases h; exact last
  | cons => cases h; exact ⟨by decide, by decide, by decide, by decide⟩

private theorem trimmed {b : Std.U8} {l : Text} (h : ¬ JsonRules.Space b) : trim (b :: l) = b :: l := by simp [trim, h]

private theorem stays {ns more : Cells} {xs ms own} (h : Kids ns xs ms own) : Kids (ns ++ more) xs ms own := h.frame fun j m => List.getElem?_append_left (h.inside j m)

private theorem items_echo {limit d rest} : ∀ (ts done : List Tree), (∀ t ∈ ts, Proper t ∧ Echoes t) → ∀ {xs : alloc.vec.Vec Std.Usize} {ns rest' after own},
    Kids ns (xs.val.map fun x => (noName, x)) (done.map fun t => (noName, t)) own →
    Parse limit (.items xs) d (behind (ts.map write) ++ (⟨93, by decide⟩ : Std.U8) :: rest) ns rest' after →
    rest' = rest ∧ ∃ own more v, after = ns ++ more ++ [.Array v] ∧ Kids (ns ++ more) (v.val.map fun x => (noName, x)) ((done ++ ts).map fun t => (noName, t)) own := by
  intro ts
  induction ts with
  | nil =>
    intro done _ xs ns rest' after own kids h
    have front : trim ((⟨93, by decide⟩ : Std.U8) :: rest) = ⟨93, by decide⟩ :: rest := trimmed (by decide)
    cases h with
    | lastItem e _ => cases front.symm.trans e; exact ⟨rfl, own, [], xs, by simp, by simpa using kids⟩
    | nextItem e c => cases front.symm.trans e; exact absurd c (by decide)
  | cons t ts ih =>
    intro done each xs ns rest' after own kids h
    obtain ⟨proper, echo⟩ := each t (by simp)
    have shape : behind ((t :: ts).map write) ++ (⟨93, by decide⟩ : Std.U8) :: rest = comma :: (write t ++ (behind (ts.map write) ++ (⟨93, by decide⟩ : Std.U8) :: rest)) := by simp [behind]
    rw [shape] at h
    have front : ∀ l : Text, trim (comma :: l) = comma :: l := fun l => trimmed (by decide)
    cases h with
    | lastItem e c => cases (front _).symm.trans e; exact absurd c (by decide)
    | @nextItem _ _ b m a rest _ ns₁ _ next _ ys e _ _ one last grown more =>
      cases (front _).symm.trans e
      have solid : trim (write t ++ (behind (ts.map write) ++ (⟨93, by decide⟩ : Std.U8) :: rest)) = write t ++ (behind (ts.map write) ++ (⟨93, by decide⟩ : Std.U8) :: rest) := by
        obtain ⟨b, l, e, s, _⟩ := proper.solid; rw [e]; exact trimmed s
      rw [solid] at one
      obtain ⟨rfl, s, new, rfl, _, holds⟩ := echo (follows _ _ _ (by decide)) one
      have place : next.val = (ns ++ new).length - 1 := by omega
      rw [← place] at holds
      have kids' : Kids (ns ++ new) (ys.val.map fun x => (noName, x)) ((done ++ [t]).map fun t => (noName, t)) (own ++ (s ++ [])) := by
        rw [grown, List.map_append, List.map_append]; exact (stays kids).append (.cons holds .nil)
      obtain ⟨rfl, o, more', v, e, k⟩ := ih (done ++ [t]) (fun t m => each t (by simp [m])) kids' more
      exact ⟨rfl, o, new ++ more', v, by simpa using e, by simpa using k⟩

private theorem named_echo {m : Named_} (proper : Proper m.2) {tail : Text} {k : Str} {a : Text} (h : JsonRules.Named (trim (writeMember m ++ tail)) k a) : k = m.1 ∧ a = write m.2 ++ tail := by
  obtain ⟨name, t⟩ := m
  have shape : writeMember (name, t) ++ tail = quoted name.bytes.val ++ ((⟨58, by decide⟩ : Std.U8) :: (write t ++ tail)) := by rw [writeMember]; simp
  have solid : trim (quoted name.bytes.val ++ ((⟨58, by decide⟩ : Std.U8) :: (write t ++ tail))) = quoted name.bytes.val ++ ((⟨58, by decide⟩ : Std.U8) :: (write t ++ tail)) := by
    simp only [quoted, List.cons_append]; exact trimmed (by decide)
  rw [shape, solid] at h
  obtain ⟨r, c, m, q, e, _, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := quoted_echo q
  rw [trimmed (by decide)] at e
  cases e
  refine ⟨rfl, ?_⟩
  obtain ⟨b, l, e, s, _⟩ := proper.solid
  change trim (write t ++ tail) = write t ++ tail
  rw [e]; exact trimmed s

private theorem members_echo {limit d rest} : ∀ (ms done : List Named_), (∀ m ∈ ms, Proper m.2 ∧ Echoes m.2) → ∀ {xs : alloc.vec.Vec (Str × Std.Usize)} {ns rest' after own},
    Kids ns xs.val done own → Parse limit (.members xs) d (behind (ms.map writeMember) ++ (⟨125, by decide⟩ : Std.U8) :: rest) ns rest' after →
    rest' = rest ∧ ∃ own more v, after = ns ++ more ++ [.Object v] ∧ Kids (ns ++ more) v.val (done ++ ms) own := by
  intro ms
  induction ms with
  | nil =>
    intro done _ xs ns rest' after own kids h
    have front : trim ((⟨125, by decide⟩ : Std.U8) :: rest) = ⟨125, by decide⟩ :: rest := trimmed (by decide)
    cases h with
    | lastMember e _ => cases front.symm.trans e; exact ⟨rfl, own, [], xs, by simp, by simpa using kids⟩
    | nextMember e c => cases front.symm.trans e; exact absurd c (by decide)
  | cons m ms ih =>
    intro done each xs ns rest' after own kids h
    obtain ⟨proper, echo⟩ := each m (by simp)
    have shape : behind ((m :: ms).map writeMember) ++ (⟨125, by decide⟩ : Std.U8) :: rest = comma :: (writeMember m ++ (behind (ms.map writeMember) ++ (⟨125, by decide⟩ : Std.U8) :: rest)) := by simp [behind]
    rw [shape] at h
    have front : ∀ l : Text, trim (comma :: l) = comma :: l := fun l => trimmed (by decide)
    cases h with
    | lastMember e c => cases (front _).symm.trans e; exact absurd c (by decide)
    | @nextMember _ _ b m' t k a rest _ ns₁ _ next _ ys e _ _ name one last grown more =>
      cases (front _).symm.trans e
      obtain ⟨rfl, rfl⟩ := named_echo proper name
      obtain ⟨rfl, s, new, rfl, _, holds⟩ := echo (follows _ _ _ (by decide)) one
      have place : next.val = (ns ++ new).length - 1 := by omega
      rw [← place] at holds
      have kids' : Kids (ns ++ new) ys.val (done ++ [m]) (own ++ (s ++ [])) := by
        rw [grown]; exact (stays kids).append (.cons holds .nil)
      obtain ⟨rfl, o, more', v, e, k⟩ := ih (done ++ [m]) (fun t i => each t (by simp [i])) kids' more
      exact ⟨rfl, o, new ++ more', v, by simpa using e, by simpa using k⟩

/-- **Reading what was written finds the same document.** -/
theorem Proper.echoes {t} (h : Proper t) : Echoes t := by
  induction h with
  | null =>
    refine leaf_echo (t := .null) (by rw [write]) (by decide) (by decide) (fun {rest v rest'} _ leaf => ?_) trivial
    rw [write] at leaf
    obtain ⟨rfl, w⟩ := (JsonRules.null_leaf_at rfl).mp leaf
    exact ⟨(List.append_cancel_left ((JsonRules.word_prefix (lit := [⟨110, by decide⟩, ⟨117, by decide⟩, ⟨108, by decide⟩, ⟨108, by decide⟩]) rfl).mp w)).symm, rfl⟩
  | @flag b =>
    cases b with
    | true =>
      refine leaf_echo (t := .flag true) (by rw [write]) (by decide) (by decide) (fun {rest v rest'} _ leaf => ?_) trivial
      rw [write] at leaf
      obtain ⟨rfl, w⟩ := (JsonRules.yes_leaf_at rfl).mp leaf
      exact ⟨(List.append_cancel_left ((JsonRules.word_prefix (lit := [⟨116, by decide⟩, ⟨114, by decide⟩, ⟨117, by decide⟩, ⟨101, by decide⟩]) rfl).mp w)).symm, rfl⟩
    | false =>
      refine leaf_echo (t := .flag false) (by rw [write]) (by decide) (by decide) (fun {rest v rest'} _ leaf => ?_) trivial
      rw [write] at leaf
      obtain ⟨rfl, w⟩ := (JsonRules.no_leaf_at rfl).mp leaf
      exact ⟨(List.append_cancel_left ((JsonRules.word_prefix (lit := [⟨102, by decide⟩, ⟨97, by decide⟩, ⟨108, by decide⟩, ⟨115, by decide⟩, ⟨101, by decide⟩]) rfl).mp w)).symm, rfl⟩
  | @text t =>
    refine leaf_echo (t := .text t) (by rw [write]; rfl) (by decide) (by decide) (fun {rest v rest'} _ leaf => ?_) trivial
    rw [write] at leaf
    obtain ⟨s, rfl, q⟩ := (JsonRules.string_leaf_at rfl).mp leaf
    obtain ⟨rfl, e⟩ := quoted_echo q
    exact ⟨e, rfl⟩
  | @number raw n =>
    cases e : raw.val with
    | nil => rw [e] at n; have := number_size n; simp at this
    | cons b l =>
    have head := by rw [e] at n; exact JsonRules.number_head n
    unfold JsonRules.Digit at head
    have only : ∀ {rest : Text} {v : json.Value} {rest' : Text}, Ends rest → JsonRules.Leaf (write (.number raw) ++ rest) v rest' → rest' = rest ∧ v = cell (.number raw) := by
     intro rest v rest' ends leaf
     have own := number_append n ends
     rw [write] at leaf
     rw [e, List.cons_append] at leaf
     obtain ⟨p, rfl, read, spell⟩ := (JsonRules.number_leaf_at (by omega) (by omega) (by omega) (by omega)).mp leaf
     rw [← List.cons_append, ← e] at read spell
     cases JsonDecimal.Number.unique read own
     refine ⟨rfl, congrArg json.Value.Number (Slice.val_inj (List.append_cancel_right spell).symm)⟩
    intro limit d rest ns rest' after ends h
    exact leaf_echo (t := .number raw) (by rw [write]; exact e) (by omega) (by omega) only trivial ends h
  | @list ts each ih =>
    intro limit d rest ns rest' after ends h
    rw [write, writeItems_map] at h
    simp only [List.cons_append, List.append_assoc, List.nil_append] at h
    cases ts with
    | nil =>
      have front : trim ((⟨93, by decide⟩ : Std.U8) :: rest) = ⟨93, by decide⟩ :: rest := trimmed (by decide)
      cases h with
      | leaf h => have := JsonRules.leaf_head h; unfold JsonRules.Digit at this; exact absurd this (by decide)
      | noItems _ _ e _ => cases front.symm.trans e; exact ⟨rfl, _, _, rfl, by simp, .list at_end .nil⟩
      | items _ _ _ no => exact (no _ _ front rfl).elim
      | noMembers b => exact absurd b (by decide)
      | members b => exact absurd b (by decide)
    | cons t ts =>
      obtain ⟨b, l, e, s, open_⟩ := (each t (by simp)).solid
      have shape : commas ((t :: ts).map write) ++ (⟨93, by decide⟩ : Std.U8) :: rest = write t ++ (behind (ts.map write) ++ (⟨93, by decide⟩ : Std.U8) :: rest) := by simp [commas]
      have front : trim (write t ++ (behind (ts.map write) ++ (⟨93, by decide⟩ : Std.U8) :: rest)) = write t ++ (behind (ts.map write) ++ (⟨93, by decide⟩ : Std.U8) :: rest) := by rw [e]; exact trimmed s
      rw [shape] at h
      cases h with
      | leaf h => have := JsonRules.leaf_head h; unfold JsonRules.Digit at this; exact absurd this (by decide)
      | noItems _ _ t' c => rw [front, e] at t'; cases t'; exact (open_ c).elim
      | noMembers b => exact absurd b (by decide)
      | members b => exact absurd b (by decide)
      | @items _ _ _ m _ _ ns₁ _ first one _ _ _ _ read last single more =>
        rw [front] at read
        obtain ⟨rfl, s, new, rfl, _, holds⟩ := ih t (by simp) (follows _ _ _ (by decide)) read
        have place : first.val = (ns ++ new).length - 1 := by omega
        rw [← place] at holds
        have kids : Kids (ns ++ new) (one.val.map fun x => (noName, x)) ([t].map fun t => (noName, t)) (s ++ []) := by rw [single]; exact .cons holds .nil
        obtain ⟨rfl, o, more', v, e, k⟩ := items_echo ts [t] (fun t m => ⟨each t (by simp [m]), ih t (by simp [m])⟩) kids more
        refine ⟨rfl, (after.length - 1) :: o, new ++ more' ++ [.Array v], by simpa using e, by simp, ?_⟩
        rw [e]; exact .list at_end (stays k)
  | @record ms each ih =>
    intro limit d rest ns rest' after ends h
    rw [write, writeMembers_map] at h
    simp only [List.cons_append, List.append_assoc, List.nil_append] at h
    cases ms with
    | nil =>
      have front : trim ((⟨125, by decide⟩ : Std.U8) :: rest) = ⟨125, by decide⟩ :: rest := trimmed (by decide)
      cases h with
      | leaf h => have := JsonRules.leaf_head h; unfold JsonRules.Digit at this; exact absurd this (by decide)
      | noItems b => exact absurd b (by decide)
      | items b => exact absurd b (by decide)
      | noMembers _ _ e _ => cases front.symm.trans e; exact ⟨rfl, _, _, rfl, by simp, .record at_end .nil⟩
      | members _ _ name =>
        obtain ⟨_, _, _, q, _⟩ := name
        obtain ⟨_, _, e, quote, _⟩ := q
        have e := front.symm.trans e; cases e; exact absurd quote (by decide)
    | cons m ms =>
      have shape : commas ((m :: ms).map writeMember) ++ (⟨125, by decide⟩ : Std.U8) :: rest = writeMember m ++ (behind (ms.map writeMember) ++ (⟨125, by decide⟩ : Std.U8) :: rest) := by simp [commas]
      rw [shape] at h
      cases h with
      | leaf h => have := JsonRules.leaf_head h; unfold JsonRules.Digit at this; exact absurd this (by decide)
      | noItems b => exact absurd b (by decide)
      | items b => exact absurd b (by decide)
      | noMembers _ _ e c =>
        obtain ⟨k, t⟩ := m
        rw [writeMember] at e
        simp only [quoted, List.cons_append] at e
        rw [trimmed (by decide)] at e
        cases e; exact absurd c (by decide)
      | @members _ _ _ k a m' _ _ ns₁ _ first one _ _ name read last single more =>
        obtain ⟨rfl, rfl⟩ := named_echo (each m (by simp)) name
        obtain ⟨rfl, s, new, rfl, _, holds⟩ := ih m (by simp) (follows _ _ _ (by decide)) read
        have place : first.val = (ns ++ new).length - 1 := by omega
        rw [← place] at holds
        have kids : Kids (ns ++ new) one.val [m] (s ++ []) := by rw [single]; exact .cons holds .nil
        obtain ⟨rfl, o, more', v, e, k⟩ := members_echo ms [m] (fun t i => ⟨each t (by simp [i]), ih t (by simp [i])⟩) kids more
        refine ⟨rfl, (after.length - 1) :: o, new ++ more' ++ [.Object v], by simpa using e, by simp, ?_⟩
        rw [e]; exact .record at_end (stays k)

/-- A document that reads the text of `t` is `t`. -/
theorem Proper.read {t limit doc} (h : Proper t) (r : Reads limit (write t) doc) : ∃ own, Holds doc.nodes.val doc.root.val t own := by
  obtain ⟨_, _, rest, p, _, last⟩ := r
  obtain ⟨b, l, e, s, _⟩ := h.solid
  have solid : trim (write t) = write t ++ [] := by rw [e, List.append_nil]; exact trimmed s
  rw [solid] at p
  obtain ⟨_, own, _, _, _, holds⟩ := h.echoes (fun _ _ e => (by cases e)) p
  exact ⟨own, by rw [show doc.root.val = doc.nodes.val.length - 1 by omega]; exact holds⟩

/-! ## Every document that a request builds has JSON numbers -/

private theorem digits_cut {x y rest : Text} (h : digits (x ++ rest) = y ++ rest) : digits x = y := by
  induction x with
  | nil =>
    have a := JsonRules.digits_le rest
    have : (digits rest).length = y.length + rest.length := by rw [show digits rest = _ from h, List.length_append]
    exact (List.length_eq_zero_iff.mp (by omega : y.length = 0)).symm
  | cons b l ih =>
    by_cases d : JsonRules.Digit b
    · simp only [digits, List.cons_append, List.dropWhile_cons, decide_eq_true d, ite_true] at ih h ⊢; exact ih h
    · simp only [digits, List.cons_append, List.dropWhile_cons, decide_eq_false d, Bool.false_eq_true, ite_false] at h ⊢
      exact List.append_cancel_right (by simpa using h)

private theorem split_end {l a : Text} {rest : Text} (suffix : rest <:+ a) (h : a <:+ l) : ∃ x y, l = x ++ rest ∧ a = y ++ rest := by
  obtain ⟨y, rfl⟩ := suffix; obtain ⟨z, rfl⟩ := h; exact ⟨z ++ y, y, by simp, rfl⟩

/-- The number that a reader takes from the front is a number by itself. -/
theorem number_alone {raw rest : Text} (h : Number (raw ++ rest) rest) : Number raw [] := by
  obtain ⟨a, b, c, s, w, f, e⟩ := h
  have below (l : Text) : digits l <:+ l := List.dropWhile_suffix _
  have h₁ : rest <:+ c := by
    cases e with
    | none => exact List.suffix_refl _
    | @some x l m _ sign _ =>
      have mid : m <:+ l := by
        cases sign with
        | none => exact List.suffix_refl _
        | some => exact List.suffix_cons _ _
      exact ((below _).trans mid).trans (List.suffix_cons _ _)
  have h₂ : c <:+ b := by cases f with | none => exact List.suffix_refl _ | some => exact (below _).trans (List.suffix_cons _ _)
  have h₃ : b <:+ a := by cases w with | zero => exact List.suffix_cons _ _ | more => exact (below _).trans (List.suffix_cons _ _)
  obtain ⟨c, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ : ∃ x, x ++ rest = b := (List.suffix_append c rest).trans h₂
  obtain ⟨a, rfl⟩ : ∃ x, x ++ rest = a := (List.suffix_append b rest).trans h₃
  have front {P : Std.U8 → Prop} {l : Text} (no : ∀ b t, l ++ rest = b :: t → ¬ P b) : ∀ b t, l = b :: t → ¬ P b := fun b t e => no b (t ++ rest) (by rw [e]; rfl)
  refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
  · generalize e₁ : raw ++ rest = l at s
    generalize e₂ : a ++ rest = m at s
    cases s with
    | none no => subst e₂; cases List.append_cancel_right e₁; exact .none (front no)
    | some p =>
      rw [← e₂, ← List.cons_append] at e₁
      cases List.append_cancel_right e₁; exact .some p
  · generalize e₁ : a ++ rest = l at w
    generalize e₂ : b ++ rest = m at w
    cases w with
    | zero z no =>
      rw [← e₂, ← List.cons_append] at e₁
      cases List.append_cancel_right e₁
      subst e₂; exact .zero z (front no)
    | @more x r d n =>
      cases a with
      | nil =>
        have := JsonRules.digits_le r
        rw [← e₂, List.length_append] at this
        have e₁ : rest = x :: r := e₁
        rw [e₁] at this; simp at this; omega
      | cons y a =>
        rw [List.cons_append, List.cons.injEq] at e₁
        obtain ⟨rfl, rfl⟩ := e₁
        rw [← digits_cut e₂.symm]; exact .more d n
  · generalize e₁ : b ++ rest = l at f
    generalize e₂ : c ++ rest = m at f
    cases f with
    | none no => subst e₂; cases List.append_cancel_right e₁; exact .none (front no)
    | @some x r d ne =>
      cases b with
      | nil =>
        have := JsonRules.digits_le r
        rw [← e₂, List.length_append] at this
        have e₁ : rest = x :: r := e₁
        rw [e₁] at this; simp at this; omega
      | cons y b =>
        rw [List.cons_append, List.cons.injEq] at e₁
        obtain ⟨rfl, rfl⟩ := e₁
        have same := digits_cut e₂.symm
        rw [← same]; exact .some d fun h => ne (by rw [← e₂, ← same, h])
  · generalize e₁ : c ++ rest = l at e
    generalize e₂ : rest = m at e
    cases e with
    | none no =>
      subst e₂
      have : c = [] := List.append_cancel_right (e₁.trans (List.nil_append _).symm)
      subst this; exact .none fun _ _ e => (by cases e)
    | @some x l r d s ne =>
      cases c with
      | nil =>
        have a₁ := JsonRules.digits_le r
        have a₂ : r.length ≤ l.length := by cases s <;> simp
        have e₁ : rest = x :: l := e₁
        rw [← e₂, e₁] at a₁; simp at a₁; omega
      | cons y c =>
        rw [List.cons_append, List.cons.injEq] at e₁
        obtain ⟨rfl, rfl⟩ := e₁
        generalize e₃ : c ++ rest = k at s
        cases s with
        | none no =>
          subst e₃
          have z : digits c = [] := digits_cut (by rw [← e₂]; rfl)
          rw [← z]
          exact .some d (.none (front no)) fun h => ne (by rw [← e₂, h.symm.trans z]; rfl)
        | @some q r p =>
          cases c with
          | nil =>
            have a₁ := JsonRules.digits_le r
            have e₃ : rest = q :: r := e₃
            rw [← e₂, e₃] at a₁; simp at a₁; omega
          | cons y c =>
            rw [List.cons_append, List.cons.injEq] at e₃
            obtain ⟨rfl, rfl⟩ := e₃
            have z : digits c = [] := digits_cut (by rw [← e₂]; rfl)
            rw [← z]
            exact .some d (.some p) fun h => ne (by rw [← e₂]; have h : c = [] := by rw [← h, z]
                                                    rw [h]; rfl)

def Sane : json.Value → Prop
  | .Number raw => Number raw.val []
  | _ => True

mutual
theorem Holds.proper {ns : Cells} (sane : ∀ v ∈ ns, Sane v) : ∀ {i t own}, Holds ns i t own → Proper t
  | _, _, _, .null _ => .null
  | _, _, _, .flag _ => .flag
  | _, _, _, .number h => .number (sane _ (List.mem_of_getElem? h))
  | _, _, _, .text _ => .text
  | _, _, _, .list _ kids => .list fun t m => Kids.proper sane kids (noName, t) (List.mem_map_of_mem m)
  | _, _, _, .record _ kids => .record (Kids.proper sane kids)
theorem Kids.proper {ns : Cells} (sane : ∀ v ∈ ns, Sane v) : ∀ {xs ms own}, Kids ns xs ms own → ∀ m ∈ ms, Proper m.2
  | _, _, _, .nil, m, i => by cases i
  | _, _, _, .cons h kids, m, i => by
    rcases List.mem_cons.mp i with rfl | i
    · exact h.proper sane
    · exact Kids.proper sane kids m i
end

theorem parse_sane {limit part d l ns rest after} (h : Parse limit part d l ns rest after) : (∀ v ∈ ns, Sane v) → ∀ v ∈ after, Sane v := by
  have add {ns : Cells} {v} (h : ∀ v ∈ ns, Sane v) (t : Sane v) : ∀ w ∈ ns ++ [v], Sane w := fun w m => by
    rcases List.mem_append.mp m with m | m
    · exact h w m
    · simp at m; subst m; exact t
  induction h with
  | leaf leaf =>
    intro h
    cases leaf with
    | number n e => exact add h (number_alone (by rw [← e]; exact n))
    | string | null | yes | no => exact add h trivial
  | noItems | lastItem | noMembers | lastMember => exact fun h => add h trivial
  | items _ _ _ _ _ _ _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)
  | nextItem _ _ _ _ _ _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)
  | members _ _ _ _ _ _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)
  | nextMember _ _ _ _ _ _ _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

theorem Document.proper {bytes t} (h : Document bytes t) : Proper t := by
  obtain ⟨_, ⟨_, _, _, p, _⟩, _, holds, _⟩ := h
  exact holds.proper (parse_sane p (by simp))

theorem Started.proper {mapping body t} (h : Started mapping body t) : Proper t := by
  cases h with
  | empty => exact .record (by simp)
  | message _ _ d => exact d.proper
  | field _ _ _ d => exact .record fun m i => by simp at i; subst i; exact d.proper

theorem Proper.members {ms} (h : Proper (.record ms)) : ∀ m ∈ ms, Proper m.2 := by cases h with | record h => exact h

theorem Slot.proper {c ms o f} (h : Slot c ms o f) (s : Proper (.record ms)) : (∀ t, o = some t → Proper t) ∧ ∀ v, Proper v → Proper (.record (f.members v)) := by
  cases h with
  | new =>
    refine ⟨fun _ e => (by cases e), fun v k => .record fun m i => ?_⟩
    rcases List.mem_append.mp i with i | i
    · exact s.members m i
    · simp at i; subst i; exact k
  | @old pre k t post e =>
    subst e
    refine ⟨fun _ e => (by cases e; exact s.members (k, t) (by simp)), fun v g => .record fun m i => ?_⟩
    rcases List.mem_append.mp i with i | i
    · exact s.members m (by simp [i])
    · rcases List.mem_cons.mp i with rfl | i
      · exact g
      · exact s.members m (by simp [i])

theorem Down.proper {cs t fs u} (h : Down cs t fs u) (s : Proper t) : Proper u ∧ ∀ v, Proper v → Proper (plug fs v) := by
  induction h with
  | here => exact ⟨s, fun _ h => h⟩
  | @next c cs ms o f fs t slot _ ih =>
    obtain ⟨inner, outer⟩ := slot.proper s
    obtain ⟨a, g⟩ := ih (by cases o with | none => exact .record (by simp) | some t => exact inner t rfl)
    exact ⟨a, fun v h => by rw [plug_append]; exact outer _ (g v h)⟩

theorem Scalar.proper {c text t} (h : Scalar c text t) : Proper t := by
  cases h with
  | yes => exact .flag
  | no => exact .flag
  | number _ _ n e => exact .number (by rw [e]; exact n)
  | text => exact .text

theorem Binds.proper {q path text s s'} (h : Binds q path text s s') (t : Proper s.1) : Proper s'.1 := by
  obtain ⟨cs, c, fs, ms, o, f, v, rfl, d, slot, leaf, rfl⟩ := h
  obtain ⟨a, g⟩ := d.proper t
  obtain ⟨inner, outer⟩ := slot.proper a
  refine g _ (outer _ ?_)
  cases leaf with
  | set _ _ s => exact s.proper
  | same => exact inner _ rfl
  | first _ _ s => exact .list fun t i => by simp at i; subst i; exact s.proper
  | more _ _ _ s =>
    refine .list fun t i => ?_
    rcases List.mem_append.mp i with i | i
    · have : Proper (.list _) := inner _ rfl
      cases this with | list h => exact h t i
    · simp at i; subst i; exact s.proper

theorem Merged.proper {s m q ps st t} (h : Merged s m q ps st t) (k : Proper st.1) : Proper t := by
  induction h with
  | done => exact k
  | next _ _ g _ ih => exact ih (g.proper k)

#print axioms Merged.proper
#print axioms Proper.read
end AuthzProof.Transcoding
