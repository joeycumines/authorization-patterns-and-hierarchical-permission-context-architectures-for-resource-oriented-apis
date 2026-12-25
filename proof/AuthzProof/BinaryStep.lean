module
public import AuthzProof.BinaryRules

/-! The protobuf grammar, one record at a time.

    `Run` is recursive; the decoder keeps a stack of open messages instead. `Step` says what one record
    does to the innermost message, at most one thing, and `Unwinds` says what a whole stack goes on to
    mean. Taking the step a record allows does not change what the stack means. -/

@[expose] public section
open Aeneas.Bounded authz request.binary
open scoped Classical
namespace AuthzProof.BinaryRules

/-! ## Each rule reads one way -/

theorem Tagged.nonempty {bs n w rest} (h : Tagged bs n w rest) : bs ≠ [] := by
  obtain ⟨_, _, word, _⟩ := h
  have := word.consumption (by decide)
  rintro rfl
  simp at this; omega

theorem Tagged.positive {bs n w rest} (h : Tagged bs n w rest) : n ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, rfl, _⟩ := h; omega

theorem Tagged.unique {bs n w rest n' w' rest'} (a : Tagged bs n w rest) (b : Tagged bs n' w' rest') :
    n = n' ∧ w = w' ∧ rest = rest' := by
  obtain ⟨_, _, h, _, _, _, rfl, rfl, rfl⟩ := a
  obtain ⟨_, _, k, _, _, _, rfl, rfl, rfl⟩ := b
  cases h.unique k; exact ⟨rfl, rfl, rfl⟩

theorem Scalar.unique {w bs v rest v' rest'} (a : Scalar w bs v rest) (b : Scalar w bs v' rest') :
    v = v' ∧ rest = rest' := by
  cases a with
  | varint h => cases b with | varint k => cases h.unique k; exact ⟨rfl, rfl⟩
  | @fixed64 x _ h =>
    generalize e : x ++ rest = input at b
    cases b with
    | fixed64 k => obtain ⟨rfl, rfl⟩ := List.append_inj e (h.trans k.symm); exact ⟨rfl, rfl⟩
  | @fixed32 x _ h =>
    generalize e : x ++ rest = input at b
    cases b with
    | fixed32 k => obtain ⟨rfl, rfl⟩ := List.append_inj e (h.trans k.symm); exact ⟨rfl, rfl⟩

theorem Sized.unique {bs body rest body' rest'} (a : Sized bs body rest) (b : Sized bs body' rest') :
    body = body' ∧ rest = rest' := by
  obtain ⟨_, h, e⟩ := a; obtain ⟨_, k, f⟩ := b
  have same := h.unique k
  simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, len⟩ := same
  exact List.append_inj (e.symm.trans f) len

theorem Slot.unique {limit c r r₁ i f r₂ j g} (a : Slot limit c r r₁ i f) (b : Slot limit c r r₂ j g) :
    r₁ = r₂ ∧ i = j ∧ f = g := by
  obtain ⟨fs, f₀, place, at', count, n, v, p, o, e, u⟩ := a
  obtain ⟨gs, g₀, place', at₂, count', n', v', p', o', e', u'⟩ := b
  have same : i = j ∧ fs = gs := by
    rcases place with ⟨h, rfl⟩ | ⟨h, rfl, rfl⟩ <;> rcases place' with ⟨k, rfl⟩ | ⟨k, rfl, rfl⟩ <;>
      rw [h] at k <;> simp_all
  obtain ⟨rfl, rfl⟩ := same
  cases at'.symm.trans at₂
  have occ : f.occurrences = g.occurrences := by
    split at count
    · rw [ite_eq_left ‹_›] at count'; exact UScalar.val_inj (count.2.trans count'.2.symm)
    · rw [ite_eq_right ‹_›] at count'; exact count.trans count'.symm
  have field : f = g := by
    cases f; cases g; simp_all
  subst field
  refine ⟨?_, rfl, rfl⟩
  have fields := Slice.val_inj (e.trans e'.symm)
  cases r₁; cases r₂; simp_all

theorem Put.unique {c v i r r₁ r₂} (a : Put c v i r r₁) (b : Put c v i r r₂) : r₁ = r₂ := by
  obtain ⟨u, l, h⟩ := a; obtain ⟨u', l', k⟩ := b
  have fields : r₁.fields.val = r₂.fields.val := by
    refine List.ext_getElem? fun j => ?_
    cases e : r.fields.val[j]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp e
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    | some f =>
      obtain ⟨f₁, e₁, n, o, c', w⟩ := h j f e
      obtain ⟨f₂, e₂, n', o', c'', w'⟩ := k j f e
      rw [e₁, e₂]
      congr 1
      split at w
      · rw [ite_eq_left ‹_›] at w'
        have p : f₁.populated = f₂.populated := Bool.eq_iff_iff.mpr (w.2.trans w'.2.symm)
        have vs := Slice.val_inj (w.1.trans w'.1.symm)
        cases f₁; cases f₂; simp_all
      · rw [ite_eq_right ‹_›] at w'
        split at w
        · rw [ite_eq_left ‹_›] at w'
          have vs := Slice.val_inj (w.1.trans w'.1.symm)
          cases f₁; cases f₂; simp_all
        · rw [ite_eq_right ‹_›] at w'; exact w.trans w'.symm
  have := Slice.val_inj fields
  cases r₁; cases r₂; simp_all

theorem Marked.unique {r a b : request.Row} (h : Marked r a) (k : Marked r b) : a = b := by
  obtain ⟨h, u⟩ := h; obtain ⟨k, v⟩ := k
  cases a; cases b; simp_all

theorem Undeclared.unique {i} {r a b : request.Row} (h : Undeclared i r a) (k : Undeclared i r b) : a = b := by
  obtain ⟨f, at_, h, u⟩ := h; obtain ⟨g, at', k, v⟩ := k
  cases at_.symm.trans at'
  have := Slice.val_inj (h.trans k.symm)
  cases a; cases b; simp_all

theorem Recognized.unique {s c n p q} (h : Recognized s c n p) (k : Recognized s c n q) : p ↔ q := by
  unfold Recognized at h k
  split at h
  · rw [ite_eq_left ‹_›] at k
    obtain ⟨_, _, e, f, a⟩ := h; obtain ⟨_, _, e', f', b⟩ := k
    cases e.symm.trans e'; cases f.symm.trans f'; exact a.trans b.symm
  · rw [ite_eq_right ‹_›] at k; exact iff_of_true h k

theorem TypeAt.unique {s n i j} (h : TypeAt s n i) (k : TypeAt s n j) : i = j := Option.some.inj (h.symm.trans k)

theorem ChildType.unique {s m c i j p q} (h : ChildType s m c i p) (k : ChildType s m c j q) : i = j ∧ (p ↔ q) := by
  obtain ⟨_, _, e, t, f, a⟩ := h; obtain ⟨_, _, e', t', f', b⟩ := k
  cases e.symm.trans e'; cases t.unique t'; cases f.symm.trans f'; exact ⟨rfl, a.trans b.symm⟩

section
variable {s : descriptor.schema.Schema} {limit : Nat} {c : descriptor.schema.Column}

theorem Number.unique {raw r a b} (h : Number s limit c raw r a) (k : Number s limit c raw r b) : a = b := by
  obtain ⟨n, p, r₁, i, f, e, slot, rec', h⟩ := h
  obtain ⟨n', p', r₂, j, g, e', slot', rec₂, k⟩ := k
  cases UScalar.val_inj (e.trans e'.symm)
  obtain ⟨rfl, rfl, rfl⟩ := slot.unique slot'
  have same := rec'.unique rec₂
  rcases h with ⟨x, h⟩ | ⟨x, h⟩ <;> rcases k with ⟨y, k⟩ | ⟨y, k⟩
  · exact h.unique k
  · exact (y (same.mp x)).elim
  · exact (x (same.mpr y)).elim
  · exact h.unique k

theorem Packed.unique {w bs r a b} (h : Packed s limit c w bs r a) (k : Packed s limit c w bs r b) : a = b := by
  induction h with
  | none => cases k with | none => rfl | more ne => exact (ne rfl).elim
  | more ne sc num _ ih =>
    cases k with
    | none => exact (ne rfl).elim
    | more _ sc' num' rest =>
      obtain ⟨rfl, rfl⟩ := sc.unique sc'
      cases num.unique num'; exact ih rest

theorem own_unique {k : Nat} {a b : Std.U8} (h : Binary.WireEncoding k (.Ok a)) (g : Binary.WireEncoding k (.Ok b)) : a = b := by
  have := h.unique g; cases this; rfl

theorem Record.unique {w bs rest rest' r a b} (h : Record s limit c w bs rest r a) (k : Record s limit c w bs rest' r b) :
    rest = rest' ∧ a = b := by
  cases h with
  | bytes e w' sz slot _ put =>
    cases k with
    | bytes e₂ _ sz₂ slot₂ _ put₂ =>
      obtain ⟨x, rfl⟩ := sz.unique sz₂; cases Slice.val_inj x
      obtain ⟨rfl, rfl, rfl⟩ := slot.unique slot₂
      exact ⟨rfl, put.unique put₂⟩
    | packed e₂ ne => cases own_unique e e₂; exact (ne rfl).elim
    | number e₂ ne => cases own_unique e e₂; exact (ne rfl).elim
  | packed e ne _ w' sz p =>
    cases k with
    | bytes e₂ => cases own_unique e e₂; exact (ne rfl).elim
    | packed e₂ _ _ _ sz₂ p₂ =>
      cases own_unique e e₂
      obtain ⟨rfl, rfl⟩ := sz.unique sz₂; exact ⟨rfl, p.unique p₂⟩
    | number e₂ _ w₂ => cases own_unique e e₂; exact (ne (w₂.symm.trans w')).elim
  | number e ne w' sc n =>
    cases k with
    | bytes e₂ => cases own_unique e e₂; exact (ne rfl).elim
    | packed e₂ _ _ w₂ => cases own_unique e e₂; exact (ne (w'.symm.trans w₂)).elim
    | number e₂ _ _ sc₂ n₂ =>
      obtain ⟨rfl, rfl⟩ := sc.unique sc₂; exact ⟨rfl, n.unique n₂⟩
end

theorem Opens.unique {limit c row rs a b i j} (h : Opens limit c row rs a i) (k : Opens limit c row rs b j) :
    a = b ∧ i = j := by
  cases h with
  | merges e rep slot v =>
    cases k with
    | merges e₂ _ slot₂ v₂ =>
      cases e.symm.trans e₂
      obtain ⟨_, _, rfl⟩ := slot.unique slot₂
      cases v.symm.trans v₂; exact ⟨rfl, rfl⟩
    | fresh e₂ slot₂ no =>
      cases e.symm.trans e₂
      obtain ⟨_, _, rfl⟩ := slot.unique slot₂
      rcases no with y | no
      · rw [rep] at y; cases y
      · exact (no _ v).elim
  | fresh e slot no id put =>
    cases k with
    | merges e₂ rep slot₂ v₂ =>
      cases e.symm.trans e₂
      obtain ⟨_, _, rfl⟩ := slot.unique slot₂
      rcases no with y | no
      · rw [rep] at y; cases y
      · exact (no _ v₂).elim
    | fresh e₂ slot₂ _ id₂ put₂ =>
      cases e.symm.trans e₂
      obtain ⟨rfl, rfl, rfl⟩ := slot.unique slot₂
      cases UScalar.val_inj (id.trans id₂.symm)
      cases put.unique put₂; exact ⟨rfl, rfl⟩

theorem Skip.unique {w bs a b} (h : Skip w bs a) (k : Skip w bs b) : a = b := by
  cases h with
  | number h =>
    cases k with
    | number k => exact (h.unique k).2
    | bytes => cases h
  | bytes h =>
    cases k with
    | number k => cases k
    | bytes k => exact (h.unique k).2

/-! ## One record -/

/-- What a record does to the message being read. A sized child ends where its length says; a group ends at its
    own end tag, within the same bytes as its parent. -/
inductive Action where
  | close (rest : Bytes) (rows : Rows)
  | stay (rest : Bytes) (rows : Rows)
  | sized (child row : Nat) (body rest : Bytes) (rows : Rows)
  | group (child : Option Nat) (row number : Nat) (body : Bytes) (rows : Rows)

inductive Step (s : descriptor.schema.Schema) (d : descriptor.Method) :
    Option Nat → Nat → Nat → Bytes → Rows → Action → Prop
  | closes {t row n input rest rs} : Tagged input n 4 rest → Step s d t row n input rs (.close rest rs)
  | field {i m row n input number wire after rest c r r' rs} :
      s.messages.val[i]? = some m → Tagged input number wire after → wire ≠ 4 → Declares m number c →
      c.kind.val ≠ 11 → rs[row]? = some r → Record s (most d row c) c wire after rest r r' →
      Step s d (some i) row n input rs (.stay rest (rs.set row r'))
  | message {i m row n input number after body rest c j g k rs rs'} :
      s.messages.val[i]? = some m → Tagged input number 2 after → Declares m number c → c.kind.val = 11 →
      ChildType s m c j g → ¬ g → Sized after body rest → Opens (most d row c) c row rs rs' k →
      Step s d (some i) row n input rs (.sized j k body rest rs')
  | group {i m row n input number after c j g k rs rs'} :
      s.messages.val[i]? = some m → Tagged input number 3 after → Declares m number c → c.kind.val = 11 →
      ChildType s m c j g → g → Opens (most d row c) c row rs rs' k →
      Step s d (some i) row n input rs (.group (some j) k number after rs')
  | unknown {t row n input number wire after rest r r' rs} :
      Tagged input number wire after → wire ≠ 3 → wire ≠ 4 → Foreign s t number wire →
      Skip wire after rest → rs[row]? = some r → Marked r r' →
      Step s d t row n input rs (.stay rest (rs.set row r'))
  | unknownGroup {t row n input number after r r' rs} :
      Tagged input number 3 after → Foreign s t number 3 → rs[row]? = some r → Marked r r' →
      Step s d t row n input rs (.group none row number after (rs.set row r'))

variable {s : descriptor.schema.Schema} {d : descriptor.Method}

/-- A record of a field that its own message reads is not unknown. -/
theorem Foreign.not_record {i m number c limit wire bs rest r r'} (h : Foreign s (some i) number wire)
    (at' : s.messages.val[i]? = some m) (dec : Declares m number c) (k : c.kind.val ≠ 11)
    (record : Record s limit c wire bs rest r r') : False := by
  rcases h with h | ⟨_, _, e, f, h⟩
  · cases h
  cases e; cases at'.symm.trans f
  rcases h with none | ⟨c', dec', h⟩
  · exact none c dec
  cases dec.symm.trans dec'
  rcases h with ⟨h, _⟩ | ⟨_, own, e, ne, no⟩
  · exact k h
  cases record with
  | bytes e' w => cases own_unique e e'; exact ne w
  | packed _ _ rep w => exact no ⟨w, rep⟩
  | number e' _ w => cases own_unique e e'; exact ne w

theorem Foreign.not_child {i m number c j g wire} (h : Foreign s (some i) number wire)
    (at' : s.messages.val[i]? = some m) (dec : Declares m number c) (k : c.kind.val = 11)
    (child : ChildType s m c j g) : wire ≠ if g then 3 else 2 := by
  rcases h with h | ⟨_, _, e, f, h⟩
  · cases h
  cases e; cases at'.symm.trans f
  rcases h with none | ⟨c', dec', h⟩
  · exact (none c dec).elim
  cases dec.symm.trans dec'
  rcases h with ⟨_, _, g', child', ne⟩ | ⟨h, _⟩
  · have := propext (child.unique child').2; subst this; exact ne
  · exact (h k).elim

theorem Step.unique {t row n input rs a b} (h : Step s d t row n input rs a) (k : Step s d t row n input rs b) : a = b := by
  cases h with
  | closes a =>
    cases k with
    | closes b => obtain ⟨_, _, rfl⟩ := a.unique b; rfl
    | field _ b w => exact (w (a.unique b).2.1.symm).elim
    | message _ b => cases (a.unique b).2.1
    | group _ b => cases (a.unique b).2.1
    | unknown b _ w => exact (w (a.unique b).2.1.symm).elim
    | unknownGroup b => cases (a.unique b).2.1
  | field m a w dec ne r rec' =>
    cases k with
    | closes b => exact (w (a.unique b).2.1).elim
    | field m' b _ dec' _ r' rec₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := a.unique b
      cases m.symm.trans m'; cases dec.symm.trans dec'; cases r.symm.trans r'
      obtain ⟨rfl, rfl⟩ := rec'.unique rec₂; rfl
    | message m' b dec' e =>
      obtain ⟨rfl, _⟩ := a.unique b; cases m.symm.trans m'; cases dec.symm.trans dec'; exact (ne e).elim
    | group m' b dec' e =>
      obtain ⟨rfl, _⟩ := a.unique b; cases m.symm.trans m'; cases dec.symm.trans dec'; exact (ne e).elim
    | unknown b _ _ f => obtain ⟨rfl, rfl, rfl⟩ := a.unique b; exact (f.not_record m dec ne rec').elim
    | unknownGroup b f => obtain ⟨rfl, rfl, rfl⟩ := a.unique b; exact (f.not_record m dec ne rec').elim
  | message m a dec e child ng sz op =>
    cases k with
    | closes b => cases (a.unique b).2.1
    | field m' b _ dec' ne =>
      obtain ⟨rfl, _⟩ := a.unique b; cases m.symm.trans m'; cases dec.symm.trans dec'; exact (ne e).elim
    | message m' b dec' _ child' _ sz' op' =>
      obtain ⟨rfl, _, rfl⟩ := a.unique b
      cases m.symm.trans m'; cases dec.symm.trans dec'
      obtain ⟨rfl, _⟩ := child.unique child'; obtain ⟨rfl, rfl⟩ := sz.unique sz'; obtain ⟨rfl, rfl⟩ := op.unique op'; rfl
    | group _ b => cases (a.unique b).2.1
    | unknown b _ _ f =>
      obtain ⟨rfl, rfl, rfl⟩ := a.unique b; exact (f.not_child m dec e child (by rw [ite_eq_right ng])).elim
    | unknownGroup b => cases (a.unique b).2.1
  | group m a dec e child hg op =>
    cases k with
    | closes b => cases (a.unique b).2.1
    | field m' b _ dec' ne =>
      obtain ⟨rfl, _⟩ := a.unique b; cases m.symm.trans m'; cases dec.symm.trans dec'; exact (ne e).elim
    | message _ b => cases (a.unique b).2.1
    | group m' b dec' _ child' _ op' =>
      obtain ⟨rfl, _, rfl⟩ := a.unique b
      cases m.symm.trans m'; cases dec.symm.trans dec'
      obtain ⟨rfl, _⟩ := child.unique child'; obtain ⟨rfl, rfl⟩ := op.unique op'; rfl
    | unknown b w => exact (w (a.unique b).2.1.symm).elim
    | unknownGroup b f =>
      obtain ⟨rfl, _⟩ := a.unique b; exact (f.not_child m dec e child (by rw [ite_eq_left hg])).elim
  | unknown a w w' f sk r mark =>
    cases k with
    | closes b => exact (w' (a.unique b).2.1).elim
    | field m b _ dec ne _ rec' => obtain ⟨rfl, rfl, rfl⟩ := a.unique b; exact (f.not_record m dec ne rec').elim
    | message m b dec e child ng =>
      obtain ⟨rfl, rfl, rfl⟩ := a.unique b; exact (f.not_child m dec e child (by rw [ite_eq_right ng])).elim
    | group _ b => exact (w (a.unique b).2.1).elim
    | unknown b _ _ _ sk' r' mark' =>
      obtain ⟨rfl, rfl, rfl⟩ := a.unique b
      cases sk.unique sk'; cases r.symm.trans r'; cases mark.unique mark'; rfl
    | unknownGroup b => exact (w (a.unique b).2.1).elim
  | unknownGroup a f r mark =>
    cases k with
    | closes b => cases (a.unique b).2.1
    | field m b _ dec ne _ rec' => obtain ⟨rfl, rfl, rfl⟩ := a.unique b; exact (f.not_record m dec ne rec').elim
    | message _ b => cases (a.unique b).2.1
    | group m b dec e child hg =>
      obtain ⟨rfl, _⟩ := a.unique b; exact (f.not_child m dec e child (by rw [ite_eq_left hg])).elim
    | unknown b w => exact (w (a.unique b).2.1.symm).elim
    | unknownGroup b _ r' mark' =>
      obtain ⟨rfl, _, rfl⟩ := a.unique b
      cases r.symm.trans r'; cases mark.unique mark'; rfl

/-! ## A run is a step and what follows it -/

theorem Run.empty {t i n rest rs out} (h : Run s d t i n [] rest rs out) : n = 0 ∧ rest = [] ∧ out = rs := by
  cases h with
  | ends => exact ⟨rfl, rfl, rfl⟩
  | _ => exact absurd rfl (Tagged.nonempty (by assumption))

def Continues (s : descriptor.schema.Schema) (d : descriptor.Method) (t : Option Nat)
    (row n : Nat) (rest : Bytes) (out : Rows) : Action → Prop
  | .close tail rs => tail = rest ∧ out = rs
  | .stay input rs => Run s d t row n input rest rs out
  | .sized j k body tail rs => ∃ mid, Run s d (some j) k 0 body [] rs mid ∧ Run s d t row n tail rest mid out
  | .group j k num body rs => ∃ tail mid, Run s d j k num body tail rs mid ∧ Run s d t row n tail rest mid out

theorem run_step {t row n input rest rs out} (ne : input ≠ []) :
    Run s d t row n input rest rs out ↔
      ∃ a, Step s d t row n input rs a ∧ Continues s d t row n rest out a := by
  constructor
  · intro h
    cases h with
    | ends => contradiction
    | closes a => exact ⟨_, .closes a, rfl, rfl⟩
    | field a b c e f g h r => exact ⟨_, .field a b c e f g h, r⟩
    | message a b c e f g h i r u => exact ⟨_, .message a b c e f g h i, _, r, u⟩
    | group a b c e f g h r u => exact ⟨_, .group a b c e f g h, _, _, r, u⟩
    | unknown a b c e f g h r => exact ⟨_, .unknown a b c e f g h, r⟩
    | unknownGroup a b c e r u => exact ⟨_, .unknownGroup a b c e, _, _, r, u⟩
  · rintro ⟨a, step, cont⟩
    cases step with
    | closes a => obtain ⟨rfl, rfl⟩ := cont; exact .closes a
    | field a b c e f g h => exact .field a b c e f g h cont
    | message a b c e f g h i => obtain ⟨_, r, u⟩ := cont; exact .message a b c e f g h i r u
    | group a b c e f g h => obtain ⟨_, _, r, u⟩ := cont; exact .group a b c e f g h r u
    | unknown a b c e f g h => exact .unknown a b c e f g h cont
    | unknownGroup a b c e => obtain ⟨_, _, r, u⟩ := cont; exact .unknownGroup a b c e r u

theorem run_taken {t row n input rest rs out a} (step : Step s d t row n input rs a) (ne : input ≠ []) :
    Run s d t row n input rest rs out ↔ Continues s d t row n rest out a := by
  rw [run_step ne]
  exact ⟨fun ⟨_, h, c⟩ => step.unique h ▸ c, fun c => ⟨_, step, c⟩⟩

/-! ## What is left is always a suffix -/

theorem Tagged.suffix {bs n w rest} (h : Tagged bs n w rest) : rest <:+ bs := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact List.drop_suffix _ _

theorem Scalar.suffix {w bs v rest} (h : Scalar w bs v rest) : rest <:+ bs := by
  cases h with
  | varint => exact List.drop_suffix _ _
  | fixed64 => exact List.suffix_append _ _
  | fixed32 => exact List.suffix_append _ _

theorem Sized.suffix {bs body rest} (h : Sized bs body rest) : rest <:+ bs := by
  obtain ⟨_, _, e⟩ := h
  exact (e ▸ List.suffix_append _ _ : rest <:+ bs.drop _).trans (List.drop_suffix _ _)

theorem Skip.suffix {w bs rest} (h : Skip w bs rest) : rest <:+ bs := by
  cases h with
  | number h => exact h.suffix
  | bytes h => exact h.suffix

theorem Record.suffix {limit c w bs rest r r'} (h : Record s limit c w bs rest r r') : rest <:+ bs := by
  cases h with
  | bytes _ _ h => exact h.suffix
  | packed _ _ _ _ h => exact h.suffix
  | number _ _ _ h => exact h.suffix

theorem Run.suffix {t row n input rest rs out} (h : Run s d t row n input rest rs out) : rest <:+ input := by
  induction h with
  | ends => exact List.suffix_rfl
  | closes a => exact a.suffix
  | field _ a _ _ _ _ r _ ih => exact ih.trans (r.suffix.trans a.suffix)
  | message _ a _ _ _ _ z _ _ _ _ ih => exact ih.trans (z.suffix.trans a.suffix)
  | group _ a _ _ _ _ _ _ _ ih₁ ih₂ => exact ih₂.trans (ih₁.trans a.suffix)
  | unknown a _ _ _ k _ _ _ ih => exact ih.trans (k.suffix.trans a.suffix)
  | unknownGroup a _ _ _ _ _ ih₁ ih₂ => exact ih₂.trans (ih₁.trans a.suffix)

theorem Run.complete {t row n input rest rs out} (h : Run s d t row n input rest rs out) (zero : n = 0) : rest = [] := by
  induction h with
  | ends => rfl
  | closes a => exact (a.positive zero).elim
  | field _ _ _ _ _ _ _ _ ih => exact ih zero
  | message _ _ _ _ _ _ _ _ _ _ _ ih => exact ih zero
  | group _ _ _ _ _ _ _ _ _ _ ih => exact ih zero
  | unknown _ _ _ _ _ _ _ _ ih => exact ih zero
  | unknownGroup _ _ _ _ _ _ _ ih => exact ih zero

/-! ## The stack -/

/-- The bytes from `off` up to `stop`. -/
def win (bytes : Bytes) (off stop : Nat) : Bytes := (bytes.take stop).drop off

theorem win_length {bytes : Bytes} {off stop} (h : stop ≤ bytes.length) : (win bytes off stop).length = stop - off := by
  simp [win]; omega

theorem win_inj {bytes : Bytes} {a b stop} (h : stop ≤ bytes.length) (ha : a ≤ stop) (hb : b ≤ stop)
    (e : win bytes a stop = win bytes b stop) : a = b := by
  have := congrArg List.length e
  rw [win_length h, win_length h] at this; omega

theorem win_self (bytes : Bytes) (off) : win bytes off off = [] := by simp [win]

theorem win_suffix {bytes rest : Bytes} {off stop} (h : stop ≤ bytes.length) (_ : off ≤ stop)
    (suffix : rest <:+ win bytes off stop) : ∃ o, o ≤ stop ∧ rest = win bytes o stop := by
  have e := List.suffix_iff_eq_drop.mp suffix
  have len := suffix.length_le
  rw [win_length h] at e len
  refine ⟨off + (stop - off - rest.length), by omega, ?_⟩
  refine e.trans ?_
  simp only [win, List.drop_drop]

/-- What a stack of open messages, innermost first, goes on to mean from here. -/
def Unwinds (s : descriptor.schema.Schema) (d : descriptor.Method) (bytes : Bytes) (out : Rows) :
    List Frame → Nat → Rows → Prop
  | [], _, rs => rs = out
  | f :: fs, off, rs => ∃ o mid, o ≤ f.end.val ∧
      Run s d (f.message.map (·.val)) f.row.val f.delimiter.val (win bytes off f.end.val) (win bytes o f.end.val) rs mid ∧
      Unwinds s d bytes out fs o mid

/-- How the stack, the place and the rows follow an action. -/
def Lands (bytes : Bytes) (f : Frame) (fs : List Frame) (stack : List Frame) (off : Nat) (rs : Rows) : Action → Prop
  | .close rest rows => stack = fs ∧ off ≤ f.end.val ∧ win bytes off f.end.val = rest ∧ rs = rows
  | .stay rest rows => stack = f :: fs ∧ off ≤ f.end.val ∧ win bytes off f.end.val = rest ∧ rs = rows
  | .sized j k body rest rows => ∃ g : Frame, stack = g :: f :: fs ∧ g.message.map (·.val) = some j ∧ g.row.val = k ∧
      g.delimiter.val = 0 ∧ off ≤ g.end.val ∧ g.end.val ≤ f.end.val ∧ win bytes off g.end.val = body ∧
      win bytes g.end.val f.end.val = rest ∧ rs = rows
  | .group j k n body rows => ∃ g : Frame, stack = g :: f :: fs ∧ g.message.map (·.val) = j ∧ g.row.val = k ∧
      g.delimiter.val = n ∧ g.end = f.end ∧ off ≤ f.end.val ∧ win bytes off f.end.val = body ∧ rs = rows

theorem unwinds_step {bytes : Bytes} {out : Rows} {f : Frame} {fs stack : List Frame} {off off' : Nat} {rs rs' : Rows} {a}
    (fits : f.end.val ≤ bytes.length) (ne : win bytes off f.end.val ≠ [])
    (step : Step s d (f.message.map (·.val)) f.row.val f.delimiter.val (win bytes off f.end.val) rs a)
    (lands : Lands bytes f fs stack off' rs' a) :
    Unwinds s d bytes out (f :: fs) off rs ↔ Unwinds s d bytes out stack off' rs' := by
  rw [Unwinds]
  simp only [run_taken step ne]
  cases a with
  | close rest rows =>
    obtain ⟨rfl, le, rfl, rfl⟩ := lands
    constructor
    · rintro ⟨o, mid, ho, ⟨e, rfl⟩, u⟩
      cases win_inj fits le ho e; exact u
    · intro u; exact ⟨_, _, le, ⟨rfl, rfl⟩, u⟩
  | stay rest rows =>
    obtain ⟨rfl, le, rfl, rfl⟩ := lands; rw [Unwinds]; exact Iff.rfl
  | sized j k body rest rows =>
    obtain ⟨g, rfl, hj, rfl, hn, le, le', rfl, rfl, rfl⟩ := lands
    simp only [Unwinds, hj, hn, Continues]
    constructor
    · rintro ⟨o, mid, ho, ⟨m, r₁, r₂⟩, u⟩
      exact ⟨_, m, Nat.le_refl _, by rw [win_self]; exact r₁, o, mid, ho, r₂, u⟩
    · rintro ⟨o, m, ho, r₁, o₂, mid, ho₂, r₂, u⟩
      have e := r₁.complete rfl
      have : o = g.end.val := win_inj (by omega) ho (Nat.le_refl _) (e.trans (win_self _ _).symm)
      subst this; rw [win_self] at r₁
      exact ⟨o₂, mid, ho₂, ⟨m, r₁, r₂⟩, u⟩
  | group j k n body rows =>
    obtain ⟨g, rfl, rfl, rfl, rfl, he, le, rfl, rfl⟩ := lands
    simp only [Unwinds, he, Continues]
    constructor
    · rintro ⟨o, mid, ho, ⟨tail, m, r₁, r₂⟩, u⟩
      obtain ⟨o₁, ho₁, rfl⟩ := win_suffix fits le r₁.suffix
      exact ⟨o₁, m, ho₁, r₁, o, mid, ho, r₂, u⟩
    · rintro ⟨o₁, m, ho₁, r₁, o, mid, ho, r₂, u⟩
      exact ⟨o, mid, ho, ⟨_, m, r₁, r₂⟩, u⟩

theorem unwinds_refused {bytes : Bytes} {out : Rows} {f : Frame} {fs : List Frame} {off : Nat} {rs : Rows}
    (ne : win bytes off f.end.val ≠ [])
    (none : ∀ a, ¬ Step s d (f.message.map (·.val)) f.row.val f.delimiter.val (win bytes off f.end.val) rs a) :
    ¬ Unwinds s d bytes out (f :: fs) off rs := by
  rintro ⟨_, _, _, r, _⟩
  obtain ⟨_, h, _⟩ := (run_step ne).mp r
  exact none _ h

/-- At the end of its bytes a message closes, and a group is cut short. -/
theorem unwinds_end {bytes : Bytes} {out : Rows} {f : Frame} {fs : List Frame} {rs : Rows} (fits : f.end.val ≤ bytes.length) :
    Unwinds s d bytes out (f :: fs) f.end.val rs ↔ f.delimiter.val = 0 ∧ Unwinds s d bytes out fs f.end.val rs := by
  rw [Unwinds, win_self]
  constructor
  · rintro ⟨o, mid, ho, r, u⟩
    obtain ⟨z, e, rfl⟩ := r.empty
    cases win_inj fits ho (Nat.le_refl _) (e.trans (win_self _ _).symm)
    exact ⟨z, u⟩
  · rintro ⟨z, u⟩
    refine ⟨_, rs, Nat.le_refl _, ?_, u⟩
    rw [win_self, z]; exact .ends

end AuthzProof.BinaryRules
