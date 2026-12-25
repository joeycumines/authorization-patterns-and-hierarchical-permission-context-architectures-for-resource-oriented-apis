module
public import AuthzProof.ContextWireMessages
public import Batteries.Data.List.Basic

/-! §4.4. Whatever the encoders write, the decoders read back. The bridge is
    the message tree: the one spelling the encoder emits frames as exactly the
    tree's fields. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple ContextProto

/-! ## Framing -/

theorem digits_spelling {v : Nat} {bs : Bytes} (h : Digits v bs) (rest : Bytes) (p : Nat)
    (fits : v * 128 ^ p < 2 ^ 64) : Varint.Spelling p (bs ++ rest) (.Ok (bs.length, v)) := by
  induction h generalizing p with
  | last small same =>
    refine same ▸ .last (same ▸ small) fun nine => ?_
    subst nine; rw [same]
    have : (128 : Nat) ^ 9 = 9223372036854775808 := by decide
    omega
  | @more v rest' b big low high ih =>
    have space : p < 9 := by
      refine Nat.lt_of_not_le fun nine => ?_
      have a : 128 ^ 9 ≤ 128 ^ p := Nat.pow_le_pow_right (by decide) nine
      have b := Nat.mul_le_mul big a
      have : (128 : Nat) * 128 ^ 9 = 1180591620717411303424 := by decide
      omega
    have step := ih (p + 1) (Nat.lt_of_le_of_lt (by
      rw [Nat.pow_succ, Nat.mul_comm (128 ^ p), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self v 128)) fits)
    have word := Varint.Spelling.digit (b := b) step space (by rw [low]; omega)
    have value : b.val - 128 + 128 * (v / 128) = v := by rw [low]; omega
    rw [value] at word
    exact word

/-- One field's content, before it is given a machine representation. -/
inductive Item where
  | word (value : Nat)
  | bytes (payload : Bytes)
  | message (inner : Tree)

def items : Tree → List (Nat × Item)
  | .nil => []
  | .word n v r => (n, .word v) :: items r
  | .bytes n b r => (n, .bytes b) :: items r
  | .message n i r => (n, .message i) :: items r

theorem items_append (a b : Tree) : items (a ++ b) = items a ++ items b := by
  change items (a.append b) = _
  induction a with
  | nil => rfl
  | word _ _ _ ih | bytes _ _ _ ih | message _ _ _ _ ih => simp [Tree.append, items, ih]

theorem items_each {α : Type} (tree : α → Tree) (xs : List α) :
    items (each tree xs) = xs.flatMap fun x => items (tree x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [each, items_append, ih, List.flatMap_cons]

inductive Carries : Item → wire.Value → Prop
  | word (same : w.val = v) : Carries (.word v) (.Varint w)
  | bytes {p : Bytes} (same : b.val = p) : Carries (.bytes p) (.Bytes b)
  | message (spelled : Emits inner b.val) (size : b.val.length ≤ 4194304) : Carries (.message inner) (.Bytes b)

def Carried (i : Nat × Item) (f : wire.Field) : Prop := f.number.val = i.1 ∧ Carries i.2 f.value

/-- Field numbers whose tag is one byte, and words that fit. -/
def Small (i : Nat × Item) : Prop := 1 ≤ i.1 ∧ i.1 < 16 ∧ ∀ v, i.2 = .word v → v < 2 ^ 64

private theorem one_byte {v : Nat} {bs : Bytes} (h : Digits v bs) (small : v < 128) : bs.length = 1 := by
  cases h with
  | last => rfl
  | more big => omega

private theorem field_reads {n k : Nat} {t body rest : Bytes} {value : wire.Value}
    (tag : Digits (n * 8 + k) t) (kind : k < 6) (low : 1 ≤ n) (high : n < 16)
    (payload : Field.Payload (body ++ rest) k (.Ok (body.length, value)))
    (total : (t ++ (body ++ rest)).length ≤ 4194304) :
    ∃ (width : Std.Usize) (number : Std.U32), number.val = n ∧ width.val = t.length + body.length ∧
      Field.Meaning (t ++ (body ++ rest)) (.Ok (width, ⟨number, value⟩)) := by
  have one := one_byte tag (by omega)
  have usize : 4194305 < UScalarTy.Usize.size := by decide
  have u32 : UScalarTy.U32.size = 4294967296 := by decide
  simp only [List.length_append] at total
  refine ⟨⟨t.length + body.length, by omega⟩, ⟨n, by omega⟩, rfl, rfl, ?_⟩
  refine .success (k := t.length) (tag := n * 8 + k) (n := body.length)
    (digits_spelling tag _ 0 (by omega)) ⟨by omega, by omega, by omega⟩ ?_ rfl
    (by change n = (n * 8 + k) / 8; omega)
  rw [List.drop_left, show (n * 8 + k) % 8 = k by omega]
  exact payload

private theorem bytes_payload {d payload rest : Bytes} (size : Digits payload.length d)
    (total : (d ++ (payload ++ rest)).length ≤ 4194304) (b : Vec Std.U8) (same : b.val = payload) :
    Field.Payload ((d ++ payload) ++ rest) 2 (.Ok ((d ++ payload).length, .Bytes b)) := by
  simp only [List.length_append] at total
  rw [List.append_assoc, List.length_append]
  refine .bytes (digits_spelling size _ 0 (by omega)) (by simp) ?_
  rw [List.drop_left, List.take_left]
  exact same

theorem frames_suffix {t : Tree} {bs : Bytes} (h : Emits t bs) (small : ∀ i ∈ items t, Small i)
    (total : bs.length ≤ 4194304) :
    ∃ fs, Frame.Suffix .Message bs [] (.Ok fs) ∧ List.Forall₂ Carried (items t) fs ∧
      fs.length ≤ bs.length := by
  have usize : 4194305 < UScalarTy.Usize.size := by decide
  induction h with
  | nil => exact ⟨[], .complete, .nil, Nat.le_refl _⟩
  | @word n t v d rest r tag value more ih =>
    obtain ⟨low, high, fits⟩ := small (n, .word v) (by simp [items])
    simp only [List.length_append] at total
    obtain ⟨fs, reads, carried, few⟩ := ih (fun i m => small i (by simp [items, m])) (by omega)
    have wide := fits v rfl
    have one := one_byte tag (by omega)
    let w : Std.U64 := ⟨v, wide⟩
    obtain ⟨width, number, num, size, field⟩ := field_reads (k := 0) (body := d) (rest := r) (value := .Varint w)
      (by simpa using tag) (by decide) low high (.word (v := w) (digits_spelling value r 0 (by simpa using wide)))
      (by simp; omega)
    refine ⟨⟨number, .Varint w⟩ :: fs, .more (answer := .Ok fs) field (.ordinary (by simp) (by simp)) ?_, .cons ⟨num, .word rfl⟩ carried, by simp; omega⟩
    rw [size, ← List.append_assoc, ← List.length_append, List.drop_left]
    exact reads
  | @bytes n t d rest r payload tag sized more ih =>
    obtain ⟨low, high, _⟩ := small (n, .bytes payload) (by simp [items])
    simp only [List.length_append] at total
    obtain ⟨fs, reads, carried, few⟩ := ih (fun i m => small i (by simp [items, m])) (by omega)
    let b : Vec Std.U8 := ⟨payload, by omega⟩
    have one := one_byte tag (by omega)
    obtain ⟨width, number, num, size, field⟩ := field_reads (k := 2) (body := d ++ payload) (rest := r) (value := .Bytes b)
      tag (by decide) low high (bytes_payload sized (by simp; omega) b rfl) (by simp; omega)
    rw [← List.append_assoc d]
    refine ⟨⟨number, .Bytes b⟩ :: fs, .more (answer := .Ok fs) field (.ordinary (by simp) (by simp)) ?_, .cons ⟨num, .bytes rfl⟩ carried, by simp; omega⟩
    rw [size, ← List.append_assoc, ← List.length_append, List.drop_left]
    exact reads
  | @message n t inner payload d rest r tag body sized more _ ih =>
    obtain ⟨low, high, _⟩ := small (n, .message inner) (by simp [items])
    simp only [List.length_append] at total
    obtain ⟨fs, reads, carried, few⟩ := ih (fun i m => small i (by simp [items, m])) (by omega)
    let b : Vec Std.U8 := ⟨payload, by omega⟩
    have one := one_byte tag (by omega)
    obtain ⟨width, number, num, size, field⟩ := field_reads (k := 2) (body := d ++ payload) (rest := r) (value := .Bytes b)
      tag (by decide) low high (bytes_payload sized (by simp; omega) b rfl) (by simp; omega)
    rw [← List.append_assoc d]
    refine ⟨⟨number, .Bytes b⟩ :: fs, .more (answer := .Ok fs) field (.ordinary (by simp) (by simp)) ?_, .cons ⟨num, .message body (by change payload.length ≤ _; omega)⟩ carried, by simp; omega⟩
    rw [size, ← List.append_assoc, ← List.length_append, List.drop_left]
    exact reads

/-- A tree's spelling frames as the tree's own fields, in order. -/
theorem emits_framed {t : Tree} {bs : Bytes} (h : Emits t bs) (small : ∀ i ∈ items t, Small i)
    (total : bs.length ≤ 4194304) : ∃ fs, Framed bs fs ∧ List.Forall₂ Carried (items t) fs.val := by
  obtain ⟨fs, reads, carried, count⟩ := frames_suffix h small total
  have usize : 4194305 < UScalarTy.Usize.size := by decide
  exact ⟨⟨fs, by omega⟩, .decoded total reads, carried⟩

/-! ## Picking one field number out of a tree -/

def pick (n : Nat) (t : Tree) : List Item := ((items t).filter (·.1 == n)).map (·.2)

theorem pick_append (n) (a b : Tree) : pick n (a ++ b) = pick n a ++ pick n b := by
  simp [pick, items_append]

theorem pick_nil (n) : pick n .nil = [] := rfl

theorem pick_word (n m v) : pick n (.word m v .nil) = if m = n then [.word v] else [] := by
  by_cases h : m = n <;> simp [pick, items, h]

theorem pick_text (n m) (b : Bytes) :
    pick n (text m b) = if m = n then (if b = [] then [] else [.bytes b]) else [] := by
  unfold text
  by_cases e : b = [] <;> by_cases h : m = n <;> simp [pick, items, h, e]

theorem pick_flag (n m v) : pick n (flag m v) = if m = n then (if v = 0 then [] else [.word v]) else [] := by
  unfold flag
  by_cases e : v = 0 <;> by_cases h : m = n <;> simp [pick, items, h, e]

theorem pick_message (n m) (i : Tree) : pick n (.message m i .nil) = if m = n then [.message i] else [] := by
  by_cases h : m = n <;> simp [pick, items, h]

theorem pick_within {α : Type} (n m) (tree : α → Tree) (x : α) :
    pick n (within m tree x) = if m = n then [.message (tree x)] else [] := pick_message n m _

theorem pick_each {α : Type} (n m) (tree : α → Tree) (xs : List α) :
    pick n (each (within m tree) xs) = if m = n then xs.map (fun x => .message (tree x)) else [] := by
  induction xs with
  | nil => simp [each, pick_nil]
  | cons x xs ih => rw [each, pick_append, ih, pick_within]; by_cases h : m = n <;> simp [h]

theorem pick_elements (n m) (keys : List Str) :
    pick n (each (fun k : Str => element m k.bytes.val) keys) = if m = n then keys.map (fun k => .bytes k.bytes.val) else [] := by
  induction keys with
  | nil => simp [each, pick_nil]
  | cons x xs ih =>
    rw [each, pick_append, ih]
    by_cases h : m = n <;> simp [h, element, pick, items]

/-! ## Every tree fits the wire -/

def Fit (t : Tree) : Prop := ∀ i ∈ items t, Small i

theorem fit_append {a b : Tree} (ha : Fit a) (hb : Fit b) : Fit (a ++ b) := by
  intro i m
  rw [items_append, List.mem_append] at m
  exact m.elim (ha i) (hb i)
theorem fit_nil : Fit .nil := fun _ m => by simp [items] at m
theorem fit_word {n v} (low : 1 ≤ n) (high : n < 16) (wide : v < 2 ^ 64) : Fit (.word n v .nil) := by
  intro i m; simp only [items, List.mem_singleton] at m; subst m
  exact ⟨low, high, fun w h => by cases h; exact wide⟩
theorem fit_text {n} (b : Bytes) (low : 1 ≤ n) (high : n < 16) : Fit (text n b) := by
  intro i m; unfold text at m
  split at m
  · simp [items] at m
  · simp only [items, List.mem_singleton] at m; subst m; exact ⟨low, high, fun w h => by cases h⟩
theorem fit_element {n} (b : Bytes) (low : 1 ≤ n) (high : n < 16) : Fit (element n b) := by
  intro i m; simp only [element, items, List.mem_singleton] at m; subst m
  exact ⟨low, high, fun w h => by cases h⟩
theorem fit_flag {n v} (low : 1 ≤ n) (high : n < 16) (wide : v < 2 ^ 64) : Fit (flag n v) := by
  unfold flag; split
  · exact fit_nil
  · exact fit_word low high wide
theorem fit_message {n} (t : Tree) (low : 1 ≤ n) (high : n < 16) : Fit (.message n t .nil) := by
  intro i m; simp only [items, List.mem_singleton] at m; subst m
  exact ⟨low, high, fun w h => by cases h⟩
theorem fit_each {α : Type} {tree : α → Tree} (one : ∀ x, Fit (tree x)) (xs : List α) : Fit (each tree xs) := by
  induction xs with
  | nil => exact fit_nil
  | cons x xs ih => exact fit_append (one x) ih

theorem twos_lt (z : Int) : twos z < 2 ^ 64 := by unfold twos; omega
theorem twos_pos {z : Int} (pos : 0 < z) (small : z < 2 ^ 63) : twos z = z.toNat := by unfold twos; omega

/-! ## Reading a tree's fields -/

def Sent (t : Tree) (fs : Fields) : Prop := List.Forall₂ Carried (items t) fs

/-- An encoder writes no groups, so every field it writes is a top-level one. -/
theorem carried_outside {is : List (Nat × Item)} {fs : Fields} (h : List.Forall₂ Carried is fs) : outside 0 fs = fs := by
  induction h with
  | nil => rfl
  | @cons i f is fs one _ ih =>
    obtain ⟨n, v⟩ := f
    obtain ⟨m, item⟩ := i
    obtain ⟨_, carries⟩ := one
    dsimp only at carries
    cases carries <;> (change _ :: outside 0 fs = _; rw [ih])

theorem read_flat {t : Tree} {bs : Bytes} (h : Emits t bs) (fit : Fit t) (total : bs.length ≤ 4194304) :
    ∃ fs, FlatRead bs (.Ok fs) ∧ Sent t fs := by
  obtain ⟨fs, framed, carried⟩ := emits_framed h fit total
  exact ⟨fs.val, ⟨fs, framed, (carried_outside carried).symm⟩, carried⟩

theorem read_back {α : Type} {law : FieldLaw α} {t : Tree} {bs : Bytes} {out : Answer α} (h : Emits t bs) (fit : Fit t)
    (total : bs.length ≤ 4194304) (inner : ∀ fs, Sent t fs → law fs out) : Message law bs out := by
  obtain ⟨fs, flat, sent⟩ := read_flat h fit total
  exact .ok flat (inner fs sent)

/-- What a length-delimited item looks like once decoded. -/
def Held : Item → Vec Std.U8 → Prop
  | .word _, _ => False
  | .bytes p, b => b.val = p
  | .message inner, b => Emits inner b.val ∧ b.val.length ≤ 4194304

theorem sent_many {t : Tree} {fs : Fields} (h : Sent t fs) (n : Nat) (fits : n < UScalarTy.U32.size)
    (plain : ∀ v, .word v ∉ pick n t) : List.Forall₂ Held (pick n t) (payloads (tag n fits) fs) := by
  unfold Sent at h
  unfold pick at plain ⊢
  generalize items t = is at h plain
  induction h with
  | nil => exact .nil
  | @cons i f is fs one _ ih =>
    obtain ⟨number, value⟩ := f
    obtain ⟨num, carries⟩ := one
    by_cases same : i.1 = n
    · have hit : number = tag n fits := UScalar.val_inj (num.trans same)
      rw [List.filter_cons_of_pos (by simpa using same), List.map_cons] at plain ⊢
      have rest := ih fun v m => plain v (by simp [m])
      cases carries' : i.2 with
      | word v => exact (plain v (by simp [carries'])).elim
      | bytes p =>
        rw [carries'] at carries
        cases carries with | bytes same =>
        rw [payloads, List.filterMap_cons_some (by simp [payload, hit]; rfl)]
        exact .cons same rest
      | message inner =>
        rw [carries'] at carries
        cases carries with | message spelled size =>
        rw [payloads, List.filterMap_cons_some (by simp [payload, hit]; rfl)]
        exact .cons ⟨spelled, size⟩ rest
    · have miss : number ≠ tag n fits := fun h => same (num.symm.trans (congrArg UScalar.val h))
      rw [List.filter_cons_of_neg (by simpa using same)] at plain ⊢
      rw [payloads, List.filterMap_cons_none (by simp [payload, miss])]
      exact ih plain

def wordOf : Item → Option Nat
  | .word v => some v
  | _ => none

theorem sent_words {t : Tree} {fs : Fields} (h : Sent t fs) (n : Nat) (fits : n < UScalarTy.U32.size) :
    (fs.filterMap (word (tag n fits))).map (·.val) = (pick n t).filterMap wordOf := by
  unfold Sent at h
  unfold pick
  generalize items t = is at h
  induction h with
  | nil => rfl
  | @cons i f is fs one _ ih =>
    obtain ⟨number, value⟩ := f
    obtain ⟨num, carries⟩ := one
    by_cases same : i.1 = n
    · have hit : number = tag n fits := UScalar.val_inj (num.trans same)
      rw [List.filter_cons_of_pos (by simpa using same), List.map_cons]
      cases carries' : i.2 with
      | word v =>
        rw [carries'] at carries
        cases carries with | word same =>
        rw [List.filterMap_cons_some (by simp [word, hit]; rfl), List.filterMap_cons_some (f := wordOf) (a := .word v) (b := v) rfl, List.map_cons, ih, same]
      | bytes | message =>
        rw [carries'] at carries
        cases carries
        all_goals rw [List.filterMap_cons_none (by simp [word]), List.filterMap_cons_none rfl, ih]
    · have miss : number ≠ tag n fits := fun h => same (num.symm.trans (congrArg UScalar.val h))
      rw [List.filter_cons_of_neg (by simpa using same), List.filterMap_cons_none (by simp [word, miss]), ih]

theorem sent_word {t : Tree} {fs : Fields} (h : Sent t fs) (n : Nat) (fits : n < UScalarTy.U32.size) {v : Nat}
    (one : pick n t = [.word v] ∨ (v = 0 ∧ pick n t = [])) : orZero (lastWord (tag n fits) fs) = v := by
  have words := sent_words h n fits
  unfold lastWord
  generalize fs.filterMap (word (tag n fits)) = ws at words
  rcases one with one | ⟨rfl, none⟩
  · rw [one] at words
    match ws, words with
    | [w], words => exact List.head_eq_of_cons_eq words
  · rw [none] at words
    cases List.map_eq_nil_iff.mp words; rfl

/-- One occurrence of an embedded message is read as that message. -/
theorem sent_message {t inner : Tree} {fs : Fields} (h : Sent t fs) (n : Nat) (fits : n < UScalarTy.U32.size) (missing)
    (one : pick n t = [.message inner]) (fit : Fit inner) :
    ∃ fs', Embedded missing (tag n fits) fs (.Ok fs') ∧ Sent inner fs' := by
  have held := sent_many h n fits (by simp [one])
  rw [one] at held
  unfold Embedded
  generalize payloads (tag n fits) fs = ps at held
  cases held with | cons a b =>
  cases b
  obtain ⟨fs', flat, sent⟩ := read_flat a.1 fit a.2
  exact ⟨fs', ⟨by simp, [fs'], .readOne flat .empty, by simp⟩, sent⟩

/-- An empty string is not written, so it reads back as absent. -/
def spoken (s : Str) : Option Str := if s.bytes.val = [] then none else some s

theorem sent_text {t : Tree} {fs : Fields} (h : Sent t fs) (n : Nat) (fits : n < UScalarTy.U32.size) {s : Str}
    (one : pick n t = if s.bytes.val = [] then [] else [.bytes s.bytes.val]) (valid : Utf8Valid s.bytes.val) :
    TextOf (tag n fits) fs (.Ok (spoken s)) := by
  have picked := sent_many h n fits (by rw [one]; split <;> simp)
  unfold TextOf spoken
  generalize payloads (tag n fits) fs = vs at picked
  rw [one] at picked
  split at picked
  · rename_i e; rw [ite_eq_left e]; cases picked; exact ⟨by simp, rfl⟩
  · rename_i e; rw [ite_eq_right e]
    cases picked with | cons same rest =>
    cases rest
    have same : _ = s.bytes := Slice.val_inj same
    subst same
    exact ⟨by simpa using valid, rfl⟩

theorem sent_blank {t : Tree} {fs : Fields} (h : Sent t fs) (n : Nat) (fits : n < UScalarTy.U32.size)
    (absent : pick n t = []) : TextOf (tag n fits) fs (.Ok none) := by
  have picked := sent_many h n fits (by simp [absent])
  unfold TextOf
  generalize payloads (tag n fits) fs = vs at picked
  rw [absent] at picked
  cases picked; exact ⟨by simp, rfl⟩

theorem string_ext {a b : Str} (h : a.bytes.val = b.bytes.val) : a = b := by
  cases a; cases b; exact congrArg Str.mk (Slice.val_inj h)

theorem spoken_empty (s : Str) : orEmpty (spoken s) = s := by
  unfold spoken; split
  · rename_i e; exact string_ext e.symm
  · rfl

theorem held_each {α : Type} {tree : α → Tree} {read : Bytes → Answer α → Prop} (xs : List α) {raw : List (Vec Std.U8)}
    (held : List.Forall₂ Held (xs.map fun x => .message (tree x)) raw)
    (one : ∀ x ∈ xs, ∀ bs, Emits (tree x) bs → bs.length ≤ 4194304 → read bs (.Ok x)) :
    ListReads (fun v : Vec Std.U8 => read v.val) raw (.Ok xs) := by
  induction xs generalizing raw with
  | nil => cases held; exact .empty
  | cons x xs ih =>
    cases held with | cons a b =>
    exact .readOne (one x (by simp) _ a.1 a.2) (ih b fun y m => one y (by simp [m]))

/-! ## What a sender may send -/

def Named (n : name.Name) : Prop := ∃ bytes, Spells bytes n

def ScopeSendable : context.Scope → Prop
  | .Root => True
  | .Resource n | .Collection n => Named n

structure ClaimSendable (g : context.Group) : Prop where
  scope : ScopeSendable g.scope
  key : 0 < g.key_set.val
  holes : ∀ h ∈ g.holes.val, ScopeSendable h

structure ContextSendable (c : context.Context) : Prop where
  anchor : Canonical c.anchor
  claims : ∀ g ∈ c.claims.val, ClaimSendable g
  requested : ∀ n ∈ c.requested_anchors.val, Canonical n

/-! ## Each message reads back -/

theorem named_text {n : name.Name} (h : Named n) : n.path.bytes.val ≠ [] ∧ Spells n.path.bytes.val n := by
  obtain ⟨bytes, h⟩ := h
  have same := h.2.2.2.2.2.1
  refine ⟨?_, by rw [same]; exact h⟩
  rw [same, h.2.2.2.2.2.2]
  intro none
  have parts := h.2.2.2.2.1
  cases segs : n.segments.val with
  | nil => exact h.2.2.1 segs
  | cons a rest =>
    have := (parts a (by simp [segs])).1
    rw [segs] at none
    cases rest <;> simp_all [List.intercalate]

theorem anchor_fit (n : name.Name) : Fit (anchorTree n) := by
  unfold anchorTree; split
  · exact fit_message _ (by decide) (by decide)
  · exact fit_text _ (by decide) (by decide)

theorem scope_fit (s : context.Scope) : Fit (scopeTree s) := by
  cases s
  · exact fit_message _ (by decide) (by decide)
  · exact fit_text _ (by decide) (by decide)
  · exact fit_text _ (by decide) (by decide)

private theorem sent_single {t : Tree} {fs : Fields} {i} (h : Sent t fs) (one : items t = [i]) : ∃ f, fs = [f] ∧ Carried i f := by
  unfold Sent at h
  rw [one] at h
  cases h with | cons a b => cases b; exact ⟨_, rfl, a⟩

/-- A name written in an arm is the name read. -/
private theorem arm_trip {collections : Bool} {n : name.Name} {number : Nat} {fs : Fields} (ok : Named n) (resource : Bool)
    (which : number = if resource then 2 else 3) (declared : number = 2 ∨ (number = 3 ∧ collections = true))
    (sent : Sent (text number n.path.bytes.val) fs) : TargetReads collections fs (.Ok (armScope resource n)) := by
  obtain ⟨full, spelled⟩ := named_text ok
  obtain ⟨⟨m, v⟩, rfl, num, carries⟩ := sent_single sent (i := (number, .bytes n.path.bytes.val)) (by unfold text; rw [ite_eq_right full]; rfl)
  dsimp only at num carries
  cases carries with | bytes same =>
  rename_i b
  have one : arm collections ⟨m, .Bytes b⟩ = some (number, b) := by
    simp only [arm, num]; exact ite_eq_left (.inr declared)
  have other : number ≠ 1 := by omega
  have last : Settled [Chosen.named resource ⟨b⟩].getLast? (.Ok (armScope resource n)) :=
    ⟨n, by rw [show (Str.mk b).bytes.val = _ from same]; exact spelled, rfl⟩
  refine .ok (a := [Chosen.named resource ⟨b⟩]) ?_ last
  rw [List.filterMap_cons_some one]
  refine .readOne ⟨other, ?_, rfl, by rw [same]; exact spelled.2.1⟩ .empty
  rw [which]; cases resource <;> rfl

theorem target_trip {collections : Bool} {s : context.Scope} (ok : ScopeSendable s) (declared : collections = true ∨ ∀ n, s ≠ .Collection n)
    {fs : Fields} (sent : Sent (scopeTree s) fs) : TargetReads collections fs (.Ok s) := by
  cases s with
  | Root =>
    obtain ⟨⟨m, v⟩, rfl, num, carries⟩ := sent_single sent (i := (1, .message .nil)) rfl
    dsimp only at num carries
    cases carries with | message spelled size =>
    rename_i b
    have one : arm collections ⟨m, .Bytes b⟩ = some (1, b) := by simp [arm, num]
    obtain ⟨raw, framed, _⟩ := emits_framed spelled fit_nil size
    have last : Settled [Chosen.root].getLast? (.Ok .Root) := rfl
    refine .ok (a := [Chosen.root]) ?_ last
    rw [List.filterMap_cons_some one]
    exact .readOne ⟨rfl, raw, framed⟩ .empty
  | Resource n => exact arm_trip ok true rfl (.inl rfl) sent
  | Collection n => exact arm_trip ok false rfl (.inr ⟨rfl, declared.resolve_right fun h => h n rfl⟩) sent

theorem scope_trip {s : context.Scope} (ok : ScopeSendable s) (bs : Bytes) (h : Emits (scopeTree s) bs)
    (total : bs.length ≤ 4194304) : ScopeReads bs (.Ok s) :=
  read_back h (scope_fit s) total fun _ sent => target_trip ok (.inl rfl) sent

theorem anchor_sent {n : name.Name} (ok : Canonical n) {fs : Fields} (sent : Sent (anchorTree n) fs) : AnchorLaw fs (.Ok n) := by
  by_cases root : n.segments.val = []
  · have empty : n.path.bytes.val = [] := by
      rcases ok with h | ⟨_, h⟩
      · exact h.2
      · exact (h.2.2.1 root).elim
    rw [show anchorTree n = scopeTree .Root by unfold anchorTree; rw [ite_eq_left root]; rfl] at sent
    refine .ok (target_trip (s := .Root) trivial (.inr (by simp)) sent) ?_
    obtain ⟨path, segments⟩ := n
    exact congrArg core.result.Result.Ok (show name.Name.mk path segments = rootName by
      rw [string_ext (a := path) (b := Str.ofBytes []) empty, Slice.val_inj (s := segments) (t := Vec.new Str) root]; rfl)
  · have named : Named n := ok.elim (fun h => (root h.1).elim) id
    rw [show anchorTree n = scopeTree (.Resource n) by unfold anchorTree; rw [ite_eq_right root]; rfl] at sent
    exact .ok (target_trip (s := .Resource n) named (.inr (by simp)) sent) rfl

theorem anchor_trip {n : name.Name} (ok : Canonical n) (bs : Bytes) (h : Emits (anchorTree n) bs) (total : bs.length ≤ 4194304) :
    AnchorReads bs (.Ok n) := read_back h (anchor_fit n) total fun _ sent => anchor_sent ok sent

theorem held_length {is : List Item} {raw : List (Vec Std.U8)} (h : List.Forall₂ Held is raw) : raw.length = is.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem sent_flag {t : Tree} {fs : Fields} (h : Sent t fs) (n : Nat) (fits : n < UScalarTy.U32.size) {v : Nat}
    (one : pick n t = if v = 0 then [] else [.word v]) : orZero (lastWord (tag n fits) fs) = v := by
  refine sent_word h n fits ?_
  by_cases z : v = 0
  · exact .inr ⟨z, by rw [one, ite_eq_left z]⟩
  · exact .inl (by rw [one, ite_eq_right z])

theorem key_trip {error} {id : Std.I32} (pos : 0 < id.val) {w} (same : orZero w = twos id.val) : KeyId error w (.Ok id) := by
  have small : id.val < 2 ^ 63 := by
    have := id.bound.2; have top : IScalarTy.I32.half = 2147483648 := by decide
    omega
  rw [twos_pos pos small] at same
  cases w with
  | none => simp only [orZero] at same; omega
  | some v => exact ⟨pos, v, rfl, by simp only [orZero] at same; omega⟩

theorem claim_fit (g : context.Group) : Fit (claimTree g) :=
  fit_append (fit_message _ (by decide) (by decide)) (fit_append (fit_flag (by decide) (by decide) (twos_lt _))
    (fit_append (fit_flag (by decide) (by decide) (by cases g.kind <;> decide))
      (fit_each (fun _ => fit_message _ (by decide) (by decide)) _)))

theorem claim_trip {g : context.Group} (ok : ClaimSendable g) (bs : Bytes) (h : Emits (claimTree g) bs)
    (total : bs.length ≤ 4194304) : ClaimReads bs (.Ok g) := by
  refine read_back h (claim_fit g) total fun fs sent => ?_
  have p1 : pick 1 (claimTree g) = [.message (scopeTree g.scope)] := by
    simp [claimTree, pick_append, pick_within, pick_flag, pick_each]
  have p2 : pick 2 (claimTree g) = if twos g.key_set.val = 0 then [] else [.word (twos g.key_set.val)] := by
    simp [claimTree, pick_append, pick_within, pick_flag, pick_each]
  have p3 : pick 3 (claimTree g) = if kindNumber g.kind = 0 then [] else [.word (kindNumber g.kind)] := by
    simp [claimTree, pick_append, pick_within, pick_flag, pick_each]
  have p4 : pick 4 (claimTree g) = g.holes.val.map fun x => .message (scopeTree x) := by
    simp [claimTree, pick_append, pick_within, pick_flag, pick_each]
  obtain ⟨inner, r1, scope⟩ := sent_message sent 1 (by decide) .InvalidContext p1 (scope_fit _)
  have h4 := sent_many sent 4 (by decide) (by simp [p4])
  rw [p4] at h4
  exact .ok r1 (.ok (target_trip ok.scope (.inl rfl) scope) (.ok (key_trip ok.key (sent_flag sent 2 (by decide) p2))
    (.ok (a := g.kind) (sent_flag sent 3 (by decide) p3).symm (.ok (a := g.holes)
      (held_each (read := ScopeReads) _ h4 fun x m => scope_trip (ok.holes x m)) rfl))))

/-! ### Key sets -/

structure KeySetSendable (s : context.KeySet) : Prop where
  id : 0 < s.id.val
  keys : ∀ k ∈ s.keys.val, Utf8Valid k.bytes.val

theorem key_set_fit (s : context.KeySet) : Fit (keySetTree s) :=
  fit_append (fit_flag (by decide) (by decide) (twos_lt _)) (fit_each (fun _ => fit_element _ (by decide) (by decide)) _)

theorem key_set_trip {s : context.KeySet} (ok : KeySetSendable s) (bs : Bytes) (h : Emits (keySetTree s) bs)
    (total : bs.length ≤ 4194304) : KeySetReads bs (.Ok s) := by
  refine read_back h (key_set_fit s) total fun fs sent => ?_
  have p1 : pick 1 (keySetTree s) = if twos s.id.val = 0 then [] else [.word (twos s.id.val)] := by
    rw [keySetTree, pick_append, pick_flag, pick_elements]; simp
  have p2 : pick 2 (keySetTree s) = s.keys.val.map fun k => .bytes k.bytes.val := by
    rw [keySetTree, pick_append, pick_flag, pick_elements]; simp
  have h2 := sent_many sent 2 (by decide) (by simp [p2])
  rw [p2] at h2
  refine .ok (key_trip ok.id (sent_flag sent 1 (by decide) p1)) (.ok (a := s.keys) ?_ rfl)
  change ListReads KeyText _ (.Ok s.keys.val)
  have valid := ok.keys
  generalize payloads _ fs = raw at h2 ⊢
  generalize s.keys.val = ks at h2 valid
  clear p1 p2
  induction ks generalizing raw with
  | nil => cases h2; exact .empty
  | cons k ks ih =>
    cases h2 with | cons a b =>
    have a : Slice.val _ = k.bytes.val := a
    exact .readOne ⟨Slice.val_inj a.symm, a ▸ valid k (by simp)⟩ (ih _ b fun y m => valid y (by simp [m]))

/-! ### Expiry -/

theorem timestamp_fit (t : freshness.Timestamp) : Fit (timestampTree t) :=
  fit_append (fit_word (by decide) (by decide) (twos_lt _)) (fit_flag (by decide) (by decide) (Nat.lt_trans t.nanos.bound (by decide)))

theorem expiry_trip {t : freshness.Timestamp} (ok : Time.Valid t) {out : Tree} {fs : Fields} (sent : Sent out fs)
    (picked : pick 5 out = [.message (timestampTree t)]) : ExpiryLaw fs (.Ok t) := by
  obtain ⟨inner, r1, sent⟩ := sent_message sent 5 (by decide) .MalformedWire picked (timestamp_fit t)
  have h2 := sent_word (v := twos t.seconds.val) sent 1 (by decide)
    (.inl (by simp [timestampTree, pick_append, pick_word, pick_flag]))
  have h3 := sent_flag (v := t.nanos.val) sent 2 (by decide)
    (by simp [timestampTree, pick_append, pick_word, pick_flag])
  refine .ok r1 ⟨ok, ?_, h3.symm⟩
  obtain ⟨low, high, _, _⟩ := ok
  rw [h2, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  unfold twos
  split <;> omega

/-! ### Contexts -/

theorem context_fit (c : context.Context) : Fit (contextTree c) :=
  fit_append (fit_message _ (by decide) (by decide)) (fit_append (fit_each (fun _ => fit_message _ (by decide) (by decide)) _)
    (fit_append (fit_flag (by decide) (by decide) (by split <;> decide))
      (fit_each (fun _ => fit_message _ (by decide) (by decide)) _)))

/-- Names no earlier context took are all claimed. -/
theorem claims_all {seen own names : Path} (free : ∀ n ∈ names, ¬ Seen seen n ∨ Seen own n) :
    ∃ out, Claimed seen own names (.Ok (), out) ∧ ∀ n ∈ out, n ∈ seen ∨ n ∈ names := by
  induction names generalizing seen own with
  | nil => exact ⟨_, .all, fun n m => .inl m⟩
  | cons n ns ih =>
    by_cases mine : Seen own n
    · obtain ⟨out, h, from_⟩ := ih fun m k => free m (by simp [k])
      exact ⟨out, .again mine h, fun m k => (from_ m k).imp id (by simp; exact .inr)⟩
    · have new : ¬ Seen seen n := (free n (by simp)).resolve_right mine
      obtain ⟨out, h, from_⟩ := ih (seen := seen ++ [n]) (own := own ++ [n]) fun m k => by
        rcases free m (by simp [k]) with h | h
        · by_cases same : m.path = n.path
          · exact .inr (by simp [Seen, same])
          · exact .inl (by simpa [Seen, same] using h)
        · exact .inr (by simp only [Seen, List.map_append, List.mem_append] at h ⊢; exact .inl h)
      refine ⟨out, .fresh mine new h, fun m k => ?_⟩
      have := from_ m k
      simp only [List.mem_append, List.mem_cons] at this ⊢
      grind

theorem context_trip {c : context.Context} (ok : ContextSendable c) (taken : Taken)
    (free : ¬ Seen taken.1 c.anchor) (free' : ∀ n ∈ c.requested_anchors.val, ¬ Seen taken.2 n) (bs : Bytes)
    (h : Emits (contextTree c) bs) (total : bs.length ≤ 4194304) :
    ∃ out, ContextReads bs taken (.Ok c, (taken.1 ++ [c.anchor], out)) ∧
      ∀ n ∈ out, n ∈ taken.2 ∨ n ∈ c.requested_anchors.val := by
  obtain ⟨fs, flat, sent⟩ := read_flat h (context_fit c) total
  have p1 : pick 1 (contextTree c) = [.message (anchorTree c.anchor)] := by
    simp [contextTree, pick_append, pick_within, pick_flag, pick_each]
  have p2 : pick 2 (contextTree c) = c.claims.val.map fun x => .message (claimTree x) := by
    simp [contextTree, pick_append, pick_within, pick_flag, pick_each]
  have p3 : pick 3 (contextTree c) = if (if c.descendants_omitted then 1 else 0) = 0 then []
      else [.word (if c.descendants_omitted then 1 else 0)] := by
    simp [contextTree, pick_append, pick_within, pick_flag, pick_each]
  have p4 : pick 4 (contextTree c) = c.requested_anchors.val.map fun x => .message (anchorTree x) := by
    simp [contextTree, pick_append, pick_within, pick_flag, pick_each]
  obtain ⟨inner, r1, anchor⟩ := sent_message sent 1 (by decide) .InvalidContext p1 (anchor_fit _)
  have h2 := sent_many sent 2 (by decide) (by simp [p2])
  have h3 := sent_flag sent 3 (by decide) p3
  have h4 := sent_many sent 4 (by decide) (by simp [p4])
  rw [p2] at h2; rw [p4] at h4
  obtain ⟨out, claimed, from_⟩ := claims_all (seen := taken.2) (own := []) fun n m => .inl (free' n m)
  refine ⟨out, .ok flat (.ok r1 (.ok (anchor_sent ok.anchor anchor) (.inr ⟨free, ?_⟩))), from_⟩
  refine .ok (a := c.requested_anchors) (held_each (read := AnchorReads) _ h4 fun x m => anchor_trip (ok.requested x m)) ?_
  refine ⟨.Ok (), out, claimed, ?_⟩
  refine .ok (a := c.claims) (held_each (read := ClaimReads) _ h2 fun x m => claim_trip (ok.claims x m)) ?_
  obtain ⟨anchor, requested, claims, omits⟩ := c
  dsimp only at h3 ⊢
  rw [h3]
  cases omits <;> rfl

/-- No name is claimed by two contexts. -/
def Apart (contexts : List context.Context) : Prop :=
  (contexts.map (·.anchor.path)).Nodup ∧
  contexts.Pairwise fun c d => ∀ n ∈ c.requested_anchors.val, ∀ m ∈ d.requested_anchors.val, n.path ≠ m.path

theorem contexts_trip (cs : List context.Context) (ok : ∀ c ∈ cs, ContextSendable c) (apart : Apart cs) (taken : Taken)
    (free : ∀ c ∈ cs, ¬ Seen taken.1 c.anchor) (free' : ∀ c ∈ cs, ∀ n ∈ c.requested_anchors.val, ¬ Seen taken.2 n)
    {raw : List (Vec Std.U8)} (held : List.Forall₂ Held (cs.map fun x => .message (contextTree x)) raw) :
    ContextsRead raw taken (.Ok (cs, 0)) := by
  induction cs generalizing raw taken with
  | nil => cases held; exact .done
  | cons c cs ih =>
    cases held with | cons a b =>
    obtain ⟨distinct, separate⟩ := apart
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.pairwise_cons] at separate
    obtain ⟨out, reads, from_⟩ := context_trip (ok c (by simp)) taken (free c (by simp)) (free' c (by simp)) _ a.1 a.2
    refine .next (one := .Ok c) reads (fun e h => by cases h) (ih (fun d m => ok d (by simp [m])) ⟨distinct.2, separate.2⟩ _ ?_ ?_ b)
    · intro d m seen
      simp only [Seen, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at seen
      rcases seen with h | h
      · exact free d (by simp [m]) h
      · exact distinct.1 (h ▸ List.mem_map_of_mem (f := fun c : context.Context => c.anchor.path) m)
    · intro d m n k seen
      obtain ⟨x, mx, same⟩ := List.mem_map.mp seen
      rcases from_ x mx with h | h
      · exact free' d (by simp [m]) n k (List.mem_map.mpr ⟨x, h, same⟩)
      · exact separate.1 d m x h n k same

/-! ### Query -/

structure QuerySendable (q : context.Query) : Prop where
  service : Utf8Valid q.service.bytes.val
  named : q.service.bytes.val ≠ []
  anchors : ∀ n ∈ q.anchors.val, Canonical n
  some_ : q.anchors.val ≠ []
  few : q.anchors.val.length ≤ 1024
  distinct : (q.anchors.val.map name.Name.path).Nodup
  floor : ∀ text, q.floor = some text → text.bytes.val ≠ [] ∧ Utf8Valid text.bytes.val

theorem query_fit (q : context.Query) : Fit (queryTree q) :=
  fit_append (fit_text _ (by decide) (by decide)) (fit_append (fit_each (fun _ => fit_message _ (by decide) (by decide)) _)
    (fit_append (fit_flag (by decide) (by decide) (by cases q.maximum <;> decide))
      (by
      split
      · exact fit_nil
      · exact fit_text _ (by decide) (by decide))))

/-- **A query written is the query read.** -/
theorem query_trip {q : context.Query} (ok : QuerySendable q) {out : Vec Std.U8}
    (sent : context.codec.Query.encode_protobuf q = .ok out) (total : out.val.length ≤ 4194304) :
    context.codec.Query.decode_protobuf out = .ok (.Ok q) := by
  refine (query_decode_exact out _).mpr (.inr ⟨total, ?_⟩)
  refine read_back ((query_encode_exact q out).mp sent) (query_fit q) total fun fs sent => ?_
  have p1 : pick 1 (queryTree q) = if q.service.bytes.val = [] then [] else [.bytes q.service.bytes.val] := by
    cases h : q.floor <;> simp [queryTree, h, pick_append, pick_text, pick_flag, pick_each, pick_nil]
  have p2 : pick 2 (queryTree q) = q.anchors.val.map fun x => .message (anchorTree x) := by
    cases h : q.floor <;> simp [queryTree, h, pick_append, pick_text, pick_flag, pick_each, pick_nil]
  have p3 : pick 3 (queryTree q) = if profileNumber q.maximum = 0 then [] else [.word (profileNumber q.maximum)] := by
    cases h : q.floor <;> simp [queryTree, h, pick_append, pick_text, pick_flag, pick_each, pick_nil]
  have r1 := sent_text sent 1 (by decide) p1 ok.service
  rw [spoken, ite_eq_right ok.named] at r1
  have h2 := sent_many sent 2 (by decide) (by simp [p2])
  have h3 := sent_flag sent 3 (by decide) p3
  rw [p2] at h2
  have r4 : TextOf (tag 4) fs (.Ok q.floor) := by
    cases h : q.floor with
    | none => exact sent_blank sent 4 (by decide) (by simp [queryTree, h, pick_append, pick_text, pick_flag, pick_each, pick_nil])
    | some f =>
      obtain ⟨full, valid⟩ := ok.floor f h
      have := sent_text (s := f) sent 4 (by decide)
        (by simp [queryTree, h, pick_append, pick_text, pick_flag, pick_each]) valid
      rwa [spoken, ite_eq_right full] at this
  have count : (payloads (tag 2) fs).length = q.anchors.val.length := by simpa using held_length h2
  refine .ok r1 (.ok (a := q.service) rfl (.ok (a := ()) (show _ ≤ 1024 by have := ok.few; omega)
    (.ok (a := q.anchors) (held_each (read := AnchorReads) _ h2 fun x m => anchor_trip (ok.anchors x m)) (.ok (a := q.maximum) ?_ (.ok r4 ?_)))))
  · unfold MaximumOf; rw [h3]
    cases q.maximum <;> decide
  · refine ⟨ok.named, ok.some_, ok.distinct, ?_⟩
    have same : Floor q.floor = q.floor := by
      cases h : q.floor with
      | none => rfl
      | some f => exact ite_eq_right (ok.floor f h).1
    rw [same]

/-! ### Response -/

structure ResponseSendable (r : context.Response) : Prop where
  service : Utf8Valid r.stamp.service.bytes.val
  etag : Utf8Valid r.stamp.descriptor_etag.bytes.val
  subject : Utf8Valid r.stamp.subject.bytes.val
  token : Utf8Valid r.stamp.token.bytes.val
  expires : Time.Valid r.stamp.expires
  sets : ∀ s ∈ r.key_sets.val, KeySetSendable s
  table : KeyTable r.key_sets.val
  contexts : ∀ c ∈ r.contexts.val, ContextSendable c
  apart : Apart r.contexts.val

theorem response_fit (r : context.Response) : Fit (responseTree r) :=
  fit_append (fit_text _ (by decide) (by decide)) (fit_append (fit_text _ (by decide) (by decide))
    (fit_append (fit_text _ (by decide) (by decide)) (fit_append (fit_text _ (by decide) (by decide))
      (fit_append (fit_message _ (by decide) (by decide))
        (fit_append (fit_flag (by decide) (by decide) (by cases r.profile <;> decide))
          (fit_append (fit_each (fun _ => fit_message _ (by decide) (by decide)) _)
            (fit_each (fun _ => fit_message _ (by decide) (by decide)) _)))))))

/-- **A response written is the response read**, with nothing dropped. The count
    of dropped contexts belongs to the reader, so it starts again at zero. -/
theorem response_trip {r : context.Response} (ok : ResponseSendable r) {out : Vec Std.U8}
    (sent : context.codec.Response.encode_protobuf r = .ok out) (total : out.val.length ≤ 4194304) :
    context.codec.Response.decode_protobuf out = .ok (.Ok {r with discarded := ⟨0, by decide⟩}) := by
  refine (response_decode_exact out _).mpr (.inr ⟨total, ?_⟩)
  refine read_back ((response_encode_exact r out).mp sent) (response_fit r) total fun fs sent => ?_
  have p1 : pick 1 (responseTree r) = if r.stamp.service.bytes.val = [] then [] else [.bytes r.stamp.service.bytes.val] := by
    simp [responseTree, pick_append, pick_text, pick_flag, pick_each, pick_within]
  have p2 : pick 2 (responseTree r) = if r.stamp.descriptor_etag.bytes.val = [] then [] else [.bytes r.stamp.descriptor_etag.bytes.val] := by
    simp [responseTree, pick_append, pick_text, pick_flag, pick_each, pick_within]
  have p3 : pick 3 (responseTree r) = if r.stamp.subject.bytes.val = [] then [] else [.bytes r.stamp.subject.bytes.val] := by
    simp [responseTree, pick_append, pick_text, pick_flag, pick_each, pick_within]
  have p4 : pick 4 (responseTree r) = if r.stamp.token.bytes.val = [] then [] else [.bytes r.stamp.token.bytes.val] := by
    simp [responseTree, pick_append, pick_text, pick_flag, pick_each, pick_within]
  have p5 : pick 5 (responseTree r) = [.message (timestampTree r.stamp.expires)] := by
    simp [responseTree, pick_append, pick_text, pick_flag, pick_each, pick_within]
  have p6 : pick 6 (responseTree r) = if profileNumber r.profile = 0 then [] else [.word (profileNumber r.profile)] := by
    simp [responseTree, pick_append, pick_text, pick_flag, pick_each, pick_within]
  have p7 : pick 7 (responseTree r) = r.key_sets.val.map fun x => .message (keySetTree x) := by
    simp [responseTree, pick_append, pick_text, pick_flag, pick_each, pick_within]
  have p8 : pick 8 (responseTree r) = r.contexts.val.map fun x => .message (contextTree x) := by
    simp [responseTree, pick_append, pick_text, pick_flag, pick_each, pick_within]
  have h6 := sent_flag sent 6 (by decide) p6
  have h7 := sent_many sent 7 (by decide) (by simp [p7])
  have h8 := sent_many sent 8 (by decide) (by simp [p8])
  rw [p7] at h7; rw [p8] at h8
  refine .ok (sent_text sent 1 _ p1 ok.service) (.ok (sent_text sent 2 _ p2 ok.etag) (.ok (sent_text sent 3 _ p3 ok.subject)
    (.ok (sent_text sent 4 _ p4 ok.token) (.ok (expiry_trip ok.expires sent p5) (.ok (a := r.profile) h6.symm
      (.ok (a := r.key_sets) (held_each (read := KeySetReads) _ h7 fun x m => key_set_trip (ok.sets x m)) (.ok (a := ()) ok.table
        (.ok (a := (r.contexts, (⟨0, by decide⟩ : Std.Usize))) (show ContextsRead _ _ (.Ok (r.contexts.val, 0)) from contexts_trip _ ok.contexts ok.apart ([], []) (by simp [Seen]) (by simp [Seen]) h8) ?_))))))))
  simp only [spoken_empty]

end AuthzProof.ContextWire

#print axioms AuthzProof.ContextWire.query_trip
#print axioms AuthzProof.ContextWire.response_trip
