module
public import AuthzProof.ContextWireAnchor

/-! What the protobuf encoders of §4.4 write. A `Tree` is a message as the
    schema sees it: numbered integers, bytes and nested messages in order.
    `Emits` is its one spelling with shortest base-128 words. Every encoder
    returns exactly that spelling, or nothing when it exceeds a byte vector. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter (Iter)

namespace AuthzProof.ContextProto

abbrev Bytes := List Std.U8
abbrev Out := Vec Std.U8

/-- The shortest little-endian base-128 spelling of a number. -/
inductive Digits : Nat → Bytes → Prop
  | last (small : v < 128) (same : b.val = v) : Digits v [b]
  | more (big : 128 ≤ v) (low : b.val = v % 128 + 128) (high : Digits (v / 128) rest) :
      Digits v (b :: rest)

inductive Tree where
  | nil
  | word (number value : Nat) (rest : Tree)
  | bytes (number : Nat) (payload : Bytes) (rest : Tree)
  | message (number : Nat) (inner rest : Tree)

def Tree.append : Tree → Tree → Tree
  | .nil, t => t
  | .word n v r, t => .word n v (r.append t)
  | .bytes n b r, t => .bytes n b (r.append t)
  | .message n i r, t => .message n i (r.append t)
instance : Append Tree := ⟨Tree.append⟩

inductive Emits : Tree → Bytes → Prop
  | nil : Emits .nil []
  | word (tag : Digits (n * 8) t) (value : Digits v d) (more : Emits rest r) :
      Emits (.word n v rest) (t ++ (d ++ r))
  | bytes (tag : Digits (n * 8 + 2) t) (size : Digits payload.length d) (more : Emits rest r) :
      Emits (.bytes n payload rest) (t ++ (d ++ (payload ++ r)))
  | message (tag : Digits (n * 8 + 2) t) (body : Emits inner payload)
      (size : Digits payload.length d) (more : Emits rest r) :
      Emits (.message n inner rest) (t ++ (d ++ (payload ++ r)))

theorem Digits.unique {v a b} (h : Digits v a) (g : Digits v b) : a = b := by
  induction h generalizing b with
  | last small same =>
    cases g with
    | last _ s => rw [UScalar.val_inj (same.trans s.symm)]
    | more big => omega
  | more big low _ ih =>
    cases g with
    | last small => omega
    | more _ l high => rw [UScalar.val_inj (low.trans l.symm), ih high]

theorem Digits.exists (v : Nat) : ∃ bs, Digits v bs := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    by_cases small : v < 128
    · exact ⟨[⟨v, Nat.lt_trans small (by decide)⟩], .last small rfl⟩
    · obtain ⟨rest, high⟩ := ih (v / 128) (by omega)
      exact ⟨⟨v % 128 + 128, by have : UScalarTy.U8.size = 256 := by decide
                                omega⟩ :: rest, .more (by omega) rfl high⟩

theorem Emits.unique {t a b} (h : Emits t a) (g : Emits t b) : a = b := by
  induction h generalizing b with
  | nil => cases g; rfl
  | word tag value _ ih => cases g with | word t v m => rw [tag.unique t, value.unique v, ih m]
  | bytes tag size _ ih => cases g with | bytes t s m => rw [tag.unique t, size.unique s, ih m]
  | message tag _ size _ inner ih =>
    cases g with
    | message t i s m => cases inner i; rw [tag.unique t, size.unique s, ih m]

theorem Emits.exists (t : Tree) : ∃ bs, Emits t bs := by
  induction t with
  | nil => exact ⟨_, .nil⟩
  | word n v _ ih =>
    obtain ⟨_, a⟩ := Digits.exists (n * 8); obtain ⟨_, b⟩ := Digits.exists v; obtain ⟨_, c⟩ := ih
    exact ⟨_, .word a b c⟩
  | bytes n p _ ih =>
    obtain ⟨_, a⟩ := Digits.exists (n * 8 + 2); obtain ⟨_, b⟩ := Digits.exists p.length; obtain ⟨_, c⟩ := ih
    exact ⟨_, .bytes a b c⟩
  | message n _ _ inner ih =>
    obtain ⟨p, i⟩ := inner
    obtain ⟨_, a⟩ := Digits.exists (n * 8 + 2); obtain ⟨_, b⟩ := Digits.exists p.length; obtain ⟨_, c⟩ := ih
    exact ⟨_, .message a i b c⟩

theorem emits_append {a b : Tree} {z : Bytes} :
    Emits (a ++ b) z ↔ ∃ x y, z = x ++ y ∧ Emits a x ∧ Emits b y := by
  change Emits (a.append b) z ↔ _
  induction a generalizing z with
  | nil =>
    refine ⟨fun h => ⟨[], z, rfl, .nil, h⟩, ?_⟩
    rintro ⟨x, y, rfl, h, g⟩; cases h; exact g
  | word n v r ih =>
    constructor
    · intro h
      cases h with
      | word t d m => obtain ⟨x, y, rfl, p, q⟩ := ih.mp m; exact ⟨_, y, by simp, .word t d p, q⟩
    · rintro ⟨x, y, rfl, h, g⟩
      cases h with
      | word t d m => simpa [Tree.append] using Emits.word t d (ih.mpr ⟨_, _, rfl, m, g⟩)
  | bytes n b r ih =>
    constructor
    · intro h
      cases h with
      | bytes t d m => obtain ⟨x, y, rfl, p, q⟩ := ih.mp m; exact ⟨_, y, by simp, .bytes t d p, q⟩
    · rintro ⟨x, y, rfl, h, g⟩
      cases h with
      | bytes t d m => simpa [Tree.append] using Emits.bytes t d (ih.mpr ⟨_, _, rfl, m, g⟩)
  | message n i r _ ih =>
    constructor
    · intro h
      cases h with
      | message t j d m => obtain ⟨x, y, rfl, p, q⟩ := ih.mp m; exact ⟨_, y, by simp, .message t j d p, q⟩
    · rintro ⟨x, y, rfl, h, g⟩
      cases h with
      | message t j d m => simpa [Tree.append] using Emits.message t j d (ih.mpr ⟨_, _, rfl, m, g⟩)

/-! ## Writers -/

/-- Appends exactly these bytes. When they do not fit, nothing is returned. -/
def Adds (f : Out → Result Out) (bs : Bytes) : Prop :=
  ∀ out r, f out = .ok r ↔ r.val = out.val ++ bs

def Puts (f : Out → Result Out) (t : Tree) : Prop := ∀ bs, Emits t bs → Adds f bs

theorem bind_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {r : β} :
    (do let a ← x; f a) = .ok r ↔ ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp

theorem Adds.seq {f g : Out → Result Out} {a b : Bytes} (hf : Adds f a) (hg : Adds g b) :
    Adds (fun out => do let o ← f out; g o) (a ++ b) := by
  intro out r
  rw [bind_ok_iff]
  constructor
  · rintro ⟨m, h, k⟩
    rw [(hg m r).mp k, (hf out m).mp h, List.append_assoc]
  · intro h
    have room : (out.val ++ a).length < UScalarTy.Usize.size := by
      have := r.bound; rw [h] at this; simp at this ⊢; omega
    exact ⟨⟨out.val ++ a, room⟩, (hf _ _).mpr rfl, (hg _ _).mpr (by simp [h])⟩

theorem Adds.none : Adds (fun out => .ok out) [] := fun out r => by
  simp only [Result.ok.injEq, List.append_nil]
  exact ⟨fun h => h ▸ rfl, fun h => (Slice.val_inj h).symm⟩

theorem Puts.seq {f g : Out → Result Out} {a b : Tree} (hf : Puts f a) (hg : Puts g b) :
    Puts (fun out => do let o ← f out; g o) (a ++ b) := by
  intro bs h
  obtain ⟨x, y, rfl, p, q⟩ := emits_append.mp h
  exact (hf _ p).seq (hg _ q)

theorem Puts.none : Puts (fun out => .ok out) .nil := fun _ h => by cases h; exact .none

theorem extend_adds (s : Slice Std.U8) :
    Adds (fun out => alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) s.val := by
  intro out r
  constructor
  · intro h
    obtain ⟨_, ys, c, e⟩ := alloc.vec.Vec.extend_from_slice_eq_ok_iff.mp h
    have self : alloc.vec.ClonesTo core.clone.CloneU8 s.val s.val :=
      alloc.vec.ClonesTo.self_iff.mpr fun _ _ => rfl
    have same : ys = s.val := by
      have a := alloc.vec.cloneElements_eq_ok_iff.mpr c
      have b := alloc.vec.cloneElements_eq_ok_iff.mpr self
      exact Result.ok.inj (a.symm.trans b)
    rw [e, same]
  · intro h
    refine alloc.vec.Vec.extend_from_slice_eq_ok_iff.mpr
      ⟨?_, s.val, alloc.vec.ClonesTo.self_iff.mpr fun _ _ => rfl, h⟩
    have := r.bound; rw [h] at this; simpa using this

/-! ## Words -/

private theorem digits_loop (v : Std.U64) (bs : Bytes) (h : Digits v.val bs) (out r : Out)
    (steps : Std.Usize) (k fuel : Nat) (reach : v.val < 128 ^ (k + 1)) (left : steps.val + k < 12) (fuelled : k < fuel) :
    (do let (o, w) ← iterate (fun (o, w, s) => context.codec.put_varint_loop.body o w s) fuel (out, v, steps)
        let i ← lift (UScalar.cast .U8 w)
        alloc.vec.Vec.push o i) = .ok r ↔ r.val = out.val ++ bs := by
  have u8 : UScalarTy.U8.size = 256 := by decide
  induction k generalizing v bs out steps fuel with
  | zero =>
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have small : v.val < 128 := by simpa using reach
    cases h with
    | more big => omega
    | @last _ b _ same =>
      have stop : ¬ v ≥ (⟨128, by decide⟩ : Std.U64) := by change ¬ 128 ≤ v.val; omega
      have byte : UScalar.cast .U8 v = b := UScalar.val_inj (by rw [UScalar.cast_val, same, u8]; omega)
      simp only [iterate, context.codec.put_varint_loop.body, stop, ↓reduceIte, bind_ok, lift, byte]
      exact alloc.vec.Vec.push_eq_ok_iff
  | succ k ih =>
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    cases h with
    | @last _ b small same =>
      have stop : ¬ v ≥ (⟨128, by decide⟩ : Std.U64) := by change ¬ 128 ≤ v.val; omega
      have byte : UScalar.cast .U8 v = b := UScalar.val_inj (by rw [UScalar.cast_val, same, u8]; omega)
      simp only [iterate, context.codec.put_varint_loop.body, stop, ↓reduceIte, bind_ok, lift, byte]
      exact alloc.vec.Vec.push_eq_ok_iff
    | @more _ rest b big low high =>
      have go : v ≥ (⟨128, by decide⟩ : Std.U64) := big
      have room : steps < (⟨12, by decide⟩ : Std.Usize) := by change steps.val < 12; omega
      have u64 := v.bound
      let q : Std.U64 := ⟨v.val / 128, by omega⟩
      let m : Std.U64 := ⟨v.val % 128, by omega⟩
      let l : Std.U8 := ⟨v.val % 128, by omega⟩
      have mod : v % (⟨128, by decide⟩ : Std.U64) = Result.ok m := UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
      have div : v / (⟨128, by decide⟩ : Std.U64) = Result.ok q := UScalar.div_eq_ok_iff.mpr ⟨by decide, rfl⟩
      have cast : UScalar.cast .U8 m = l := UScalar.val_inj (by rw [UScalar.cast_val, u8]; simp only [m, l]; omega)
      have add : l + (⟨128, by decide⟩ : Std.U8) = Result.ok b := UScalar.add_eq_ok_iff.mpr low
      have wide : steps.val + 1 < UScalarTy.Usize.size := by
        have : 100 < UScalarTy.Usize.size := by decide
        omega
      have step : steps + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨steps.val + 1, wide⟩ := UScalar.add_eq_ok_iff.mpr rfl
      have small : v.val / 128 < 128 ^ (k + 1) := by
        rw [Nat.pow_succ] at reach; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact reach)
      have next := fun o => ih q rest high o ⟨steps.val + 1, wide⟩ fuel small
        (by change steps.val + 1 + k < 12; omega) (by omega)
      by_cases fits : out.val.length + 1 < UScalarTy.Usize.size
      · have push := alloc.vec.Vec.push_of_lt out b fits
        simp only [iterate, context.codec.put_varint_loop.body, go, room, ↓reduceIte, bind_ok, lift, mod, cast, add, push, div, step]
        exact (next _).trans (by simp)
      · have push : alloc.vec.Vec.push out b = .fail .maximumSizeExceeded :=
          alloc.vec.Vec.push_eq_fail_iff.mpr ⟨by omega, rfl⟩
        simp only [iterate, context.codec.put_varint_loop.body, go, room, ↓reduceIte, bind_ok, lift, mod, cast, add, push]
        constructor
        · intro h; cases h
        · intro h
          have := r.bound; rw [h] at this; simp at this; omega

theorem varint_adds (v : Std.U64) {bs : Bytes} (h : Digits v.val bs) :
    Adds (fun out => context.codec.put_varint out v) bs := by
  intro out r
  exact digits_loop v bs h out r ⟨0, by decide⟩ 9 _
    (Nat.lt_of_lt_of_le v.bound (by decide)) (by decide) (by change 9 < UScalarTy.Usize.size - 0; decide)

theorem tag_adds (number : Std.U32) (wire : Std.U8) {bs : Bytes} (h : Digits (number.val * 8 + wire.val) bs) :
    Adds (fun out => context.codec.put_tag out number wire) bs := by
  have a := number.bound; have b := wire.bound
  have u8 : UScalarTy.U8.size = 256 := by decide
  have u32 : UScalarTy.U32.size = 4294967296 := by decide
  have u64 : UScalarTy.U64.size = 18446744073709551616 := by decide
  have mul : UScalar.cast .U64 number * (⟨8, by decide⟩ : Std.U64) = Result.ok ⟨number.val * 8, by omega⟩ :=
    UScalar.mul_eq_ok_iff.mpr (by rw [UScalar.cast_val_of_bits_le _ (show UScalarTy.U32.bits ≤ UScalarTy.U64.bits by decide)])
  have add : (⟨number.val * 8, by omega⟩ : Std.U64) + UScalar.cast .U64 wire =
      Result.ok ⟨number.val * 8 + wire.val, by omega⟩ :=
    UScalar.add_eq_ok_iff.mpr (by rw [UScalar.cast_val_of_bits_le _ (show UScalarTy.U8.bits ≤ UScalarTy.U64.bits by decide)])
  intro out r
  simp only [context.codec.put_tag, lift, bind_ok, mul, add]
  exact varint_adds _ h out r

/-! ## Fields -/

theorem always_adds (number : Std.U32) (payload : Slice Std.U8) {t d : Bytes}
    (tag : Digits (number.val * 8 + 2) t) (size : Digits payload.val.length d) :
    Adds (fun out => context.codec.put_bytes_field_always out number payload) (t ++ (d ++ payload.val)) := by
  have len : (UScalar.cast .U64 payload.len).val = payload.val.length :=
    (UScalar.cast_val_of_bits_le payload.len (show UScalarTy.Usize.bits ≤ UScalarTy.U64.bits by decide)).trans
      (by simp)
  exact (tag_adds number ⟨2, by decide⟩ tag).seq
    ((varint_adds (UScalar.cast .U64 payload.len) (len ▸ size)).seq (extend_adds payload))

/-- An empty string or byte field is absent (proto3 implicit presence). -/
def text (n : Nat) (payload : Bytes) : Tree := if payload = [] then .nil else .bytes n payload .nil
/-- A repeated string field states every element, an empty one too. -/
def element (n : Nat) (payload : Bytes) : Tree := .bytes n payload .nil
def flag (n v : Nat) : Tree := if v = 0 then .nil else .word n v .nil

theorem bytes_puts (number : Std.U32) (payload : Slice Std.U8) :
    Puts (fun out => context.codec.put_bytes_field out number payload) (text number.val payload.val) := by
  intro bs h
  unfold text at h
  split at h
  · rename_i none
    cases h
    have empty : core.slice.Slice.is_empty payload = .ok true := by simp [core.slice.Slice.is_empty, none]
    intro out r
    simp only [context.codec.put_bytes_field, empty, bind_ok, ↓reduceIte]
    exact Adds.none out r
  · rename_i some
    cases h with
    | bytes tag size rest =>
      cases rest
      have full : core.slice.Slice.is_empty payload = .ok false := by simp [core.slice.Slice.is_empty, some]
      intro out r
      simp only [context.codec.put_bytes_field, full, bind_ok, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact always_adds number payload tag size out r

theorem element_puts (number : Std.U32) (payload : Slice Std.U8) :
    Puts (fun out => context.codec.put_bytes_field_always out number payload) (element number.val payload.val) := by
  intro bs h out r
  cases h with
  | bytes tag size rest =>
    cases rest
    rw [List.append_nil]
    exact always_adds number payload tag size out r

theorem word_puts (number : Std.U32) (value : Std.U64) :
    Puts (fun out => context.codec.put_varint_field_always out number value) (.word number.val value.val .nil) := by
  intro bs h
  cases h with
  | word tag digits rest =>
    cases rest
    rw [List.append_nil]
    exact (tag_adds number ⟨0, by decide⟩ tag).seq (varint_adds value digits)

theorem flag_puts (number : Std.U32) (value : Std.U64) :
    Puts (fun out => context.codec.put_varint_field out number value) (flag number.val value.val) := by
  intro bs h out r
  unfold flag at h
  by_cases zero : value = (⟨0, by decide⟩ : Std.U64)
  · have z : value.val = 0 := by rw [zero]
    rw [ite_eq_left z] at h
    cases h
    simp only [context.codec.put_varint_field, zero, ↓reduceIte]
    exact Adds.none out r
  · have z : value.val ≠ 0 := fun z => zero (UScalar.val_inj z)
    rw [ite_eq_right z] at h
    simp only [context.codec.put_varint_field, zero, ↓reduceIte]
    exact word_puts number value bs h out r

/-- A nested message is written to its own buffer first. -/
theorem nested_puts (number : Std.U32) {f : Out → Result Out} {inner : Tree} (hf : Puts f inner) :
    Puts (fun out => do let e ← f (Vec.new Std.U8)
                        context.codec.put_bytes_field_always out number (Vec.deref e))
      (.message number.val inner .nil) := by
  intro bs h out r
  cases h with
  | message tag body size rest =>
    rename_i t payload d _
    cases rest
    have made := hf _ body (Vec.new Std.U8)
    rw [bind_ok_iff, List.append_nil]
    constructor
    · rintro ⟨e, run, put⟩
      have same : e.val = payload := by simpa using (made e).mp run
      subst same
      exact (always_adds number e tag size out r).mp put
    · intro whole
      have room : payload.length < UScalarTy.Usize.size := by
        have := r.bound; rw [whole] at this; simp at this; omega
      exact ⟨⟨payload, room⟩, (made _).mpr (by simp), (always_adds number ⟨payload, room⟩ tag size out r).mpr whole⟩

/-! ## Repeated fields -/

def each {α : Type} (tree : α → Tree) : List α → Tree
  | [] => .nil
  | x :: xs => tree x ++ each tree xs

theorem each_puts {α : Type} {body : Iter α × Out → Result (ControlFlow (Iter α × Out) Out)}
    {tree : α → Tree} (write : α → Out → Result Out) (writes : ∀ x, Puts (write x) (tree x))
    (stop : ∀ out, body (⟨[]⟩, out) = .ok (.done out))
    (turn : ∀ x xs out, body (⟨x :: xs⟩, out) = do let o ← write x out; .ok (.cont (⟨xs⟩, o)))
    (items : List α) : Puts (fun out => loop body (⟨items⟩, out)) (each tree items) := by
  induction items with
  | nil =>
    intro bs h out r
    cases h
    change iterate body 1 _ = _ ↔ _
    simp only [iterate, stop]
    exact Adds.none out r
  | cons x xs ih =>
    intro bs h out r
    have both := (writes x).seq ih bs h out r
    rw [← both]
    change iterate body (xs.length + 1 + 1) _ = _ ↔ _
    rw [iterate, turn]
    change _ ↔ (do let o ← write x out; loop body (⟨xs⟩, o)) = _
    cases wrote : write x out <;> simp only [bind_ok, bind_fail, bind_exhausted]
    rfl

/-! ## The messages of §4.4 -/

/-- An `Anchor` is the service root or a resource name. -/
def anchorTree (a : name.Name) : Tree :=
  if a.segments.val = [] then .message 1 .nil .nil else text 2 a.path.bytes.val

def scopeTree : context.Scope → Tree
  | .Root => .message 1 .nil .nil
  | .Resource n => text 2 n.path.bytes.val
  | .Collection n => text 3 n.path.bytes.val

def profileNumber : context.Profile → Nat
  | .GrantShaped => 1
  | .ScopedClaims => 2

def kindNumber : context.Kind → Nat
  | .Allow => 1
  | .Deny => 2
  | .Conditional => 3

/-- Signed integers travel as their two's complement in 64 bits. -/
def twos (z : Int) : Nat := (z % 2 ^ 64).toNat

def within {α : Type} (n : Nat) (tree : α → Tree) (x : α) : Tree := .message n (tree x) .nil

def keySetTree (s : context.KeySet) : Tree :=
  flag 1 (twos s.id.val) ++ each (fun k : Str => element 2 k.bytes.val) s.keys.val

def claimTree (g : context.Group) : Tree :=
  within 1 scopeTree g.scope ++ (flag 2 (twos g.key_set.val) ++
    (flag 3 (kindNumber g.kind) ++ each (within 4 scopeTree) g.holes.val))

def contextTree (c : context.Context) : Tree :=
  within 1 anchorTree c.anchor ++ (each (within 2 claimTree) c.claims.val ++
    (flag 3 (if c.descendants_omitted then 1 else 0) ++ each (within 4 anchorTree) c.requested_anchors.val))

def timestampTree (t : freshness.Timestamp) : Tree :=
  .word 1 (twos t.seconds.val) .nil ++ flag 2 t.nanos.val

def queryTree (q : context.Query) : Tree :=
  text 1 q.service.bytes.val ++ (each (within 2 anchorTree) q.anchors.val ++
    (flag 3 (profileNumber q.maximum) ++ (match q.floor with | none => .nil | some f => text 4 f.bytes.val)))

def responseTree (r : context.Response) : Tree :=
  text 1 r.stamp.service.bytes.val ++ (text 2 r.stamp.descriptor_etag.bytes.val ++
    (text 3 r.stamp.subject.bytes.val ++ (text 4 r.stamp.token.bytes.val ++
      (within 5 timestampTree r.stamp.expires ++ (flag 6 (profileNumber r.profile) ++
        (each (within 7 keySetTree) r.key_sets.val ++ each (within 8 contextTree) r.contexts.val))))))

theorem root_puts : Puts (fun out => do
    let o ← context.codec.put_tag out (⟨1, by decide⟩ : Std.U32) (⟨2, by decide⟩ : Std.U8)
    context.codec.put_varint o (⟨0, by decide⟩ : Std.U64)) (.message 1 .nil .nil) := by
  intro bs h
  cases h with
  | message tag body size rest =>
    cases rest; cases body
    rw [List.append_nil, List.append_nil]
    exact (tag_adds ⟨1, by decide⟩ ⟨2, by decide⟩ tag).seq (varint_adds ⟨0, by decide⟩ size)

theorem anchor_puts (a : name.Name) : Puts (fun out => context.codec.encode_anchor out a) (anchorTree a) := by
  intro bs h out r
  unfold anchorTree at h
  split at h
  · rename_i root
    have is : name.Name.is_root a = .ok true := by simp [name.Name.is_root, alloc.vec.Vec.is_empty, root]
    simp only [context.codec.encode_anchor, is, bind_ok, ↓reduceIte]
    exact root_puts bs h out r
  · rename_i named
    have is : name.Name.is_root a = .ok false := by simp [name.Name.is_root, alloc.vec.Vec.is_empty, named]
    simp only [context.codec.encode_anchor, is, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact bytes_puts ⟨2, by decide⟩ a.path.bytes bs h out r

theorem scope_puts (s : context.Scope) : Puts (fun out => context.codec.encode_scope out s) (scopeTree s) := by
  cases s with
  | Root => exact root_puts
  | Resource n => exact bytes_puts ⟨2, by decide⟩ n.path.bytes
  | Collection n => exact bytes_puts ⟨3, by decide⟩ n.path.bytes

theorem hcast_twos {t : IScalarTy} (z : IScalar t) : (IScalar.hcast .U64 z).val = twos z.val := by
  have same := IScalar.hcast_val z .U64
  rw [show ((UScalarTy.U64.size : Nat) : Int) = 2 ^ 64 by decide] at same
  exact congrArg Int.toNat same

theorem key_set_puts (s : context.KeySet) :
    Puts (fun out => context.codec.encode_key_set out s) (keySetTree s) := by
  have keys : Puts (fun out => context.codec.encode_key_set_loop ⟨s.keys.val⟩ out)
      (each (fun k : Str => element 2 k.bytes.val) s.keys.val) :=
    each_puts (fun (k : Str) out => context.codec.put_bytes_field_always out ⟨2, by decide⟩ k.bytes)
      (fun k => element_puts ⟨2, by decide⟩ k.bytes) (fun _ => rfl)
      (fun k xs out => by simp [context.codec.encode_key_set_loop.body, alloc.string.String.as_bytes]) _
  have whole := (hcast_twos s.id ▸ flag_puts ⟨1, by decide⟩ (IScalar.hcast .U64 s.id)).seq keys
  intro bs h out r
  rw [← whole bs h out r]
  simp [context.codec.encode_key_set, lift, core.slice.Slice.iter, alloc.vec.Vec.deref]

theorem kind_puts (k : context.Kind) :
    Puts (fun out => do
      let i ← (match k with
        | .Allow => .ok (⟨1, by decide⟩ : Std.U64)
        | .Deny => .ok (⟨2, by decide⟩ : Std.U64)
        | .Conditional => .ok (⟨3, by decide⟩ : Std.U64) : Result Std.U64)
      context.codec.put_varint_field out ⟨3, by decide⟩ i) (flag 3 (kindNumber k)) := by
  cases k
  · exact flag_puts ⟨3, by decide⟩ ⟨1, by decide⟩
  · exact flag_puts ⟨3, by decide⟩ ⟨2, by decide⟩
  · exact flag_puts ⟨3, by decide⟩ ⟨3, by decide⟩

theorem claim_puts (g : context.Group) :
    Puts (fun out => context.codec.encode_claim out g) (claimTree g) := by
  have holes : Puts (fun out => context.codec.encode_claim_loop ⟨g.holes.val⟩ out)
      (each (within 4 scopeTree) g.holes.val) :=
    each_puts _ (fun s => nested_puts ⟨4, by decide⟩ (scope_puts s)) (fun _ => rfl)
      (fun s xs out => by simp [context.codec.encode_claim_loop.body, bind_assoc]) _
  have whole := (nested_puts ⟨1, by decide⟩ (scope_puts g.scope)).seq
    ((hcast_twos g.key_set ▸ flag_puts ⟨2, by decide⟩ (IScalar.hcast .U64 g.key_set)).seq
      ((kind_puts g.kind).seq holes))
  intro bs h out r
  rw [← whole bs h out r]
  cases kind : g.kind <;>
    simp [context.codec.encode_claim, kind, lift, core.slice.Slice.iter, bind_assoc, alloc.vec.Vec.deref]

theorem context_puts (c : context.Context) :
    Puts (fun out => context.codec.encode_context out c) (contextTree c) := by
  have claims : Puts (fun out => context.codec.encode_context_loop0 ⟨c.claims.val⟩ out)
      (each (within 2 claimTree) c.claims.val) :=
    each_puts _ (fun s => nested_puts ⟨2, by decide⟩ (claim_puts s)) (fun _ => rfl)
      (fun s xs out => by simp [context.codec.encode_context_loop0.body, bind_assoc]) _
  have requested : Puts (fun out => context.codec.encode_context_loop1 ⟨c.requested_anchors.val⟩ out)
      (each (within 4 anchorTree) c.requested_anchors.val) :=
    each_puts _ (fun s => nested_puts ⟨4, by decide⟩ (anchor_puts s)) (fun _ => rfl)
      (fun s xs out => by simp [context.codec.encode_context_loop1.body, bind_assoc]) _
  have omitted : Puts (fun out => if c.descendants_omitted then
      context.codec.put_varint_field out ⟨3, by decide⟩ ⟨1, by decide⟩ else .ok out)
      (flag 3 (if c.descendants_omitted then 1 else 0)) := by
    cases c.descendants_omitted
    · exact Puts.none
    · exact flag_puts ⟨3, by decide⟩ ⟨1, by decide⟩
  have whole := (nested_puts ⟨1, by decide⟩ (anchor_puts c.anchor)).seq (claims.seq (omitted.seq requested))
  intro bs h out r
  rw [← whole bs h out r]
  cases om : c.descendants_omitted <;>
    simp [context.codec.encode_context, om, core.slice.Slice.iter, bind_assoc, alloc.vec.Vec.deref]

theorem timestamp_puts (t : freshness.Timestamp) :
    Puts (fun out => context.codec.encode_timestamp out t) (within 5 timestampTree t) := by
  have nanos : Puts (fun out => if t.nanos != (⟨0, by decide⟩ : Std.U32) then
      context.codec.put_varint_field_always out ⟨2, by decide⟩ (UScalar.cast .U64 t.nanos) else .ok out)
      (flag 2 t.nanos.val) := by
    have wide : (UScalar.cast .U64 t.nanos).val = t.nanos.val :=
      UScalar.cast_val_of_bits_le t.nanos (show UScalarTy.U32.bits ≤ UScalarTy.U64.bits by decide)
    by_cases zero : t.nanos = (⟨0, by decide⟩ : Std.U32)
    · simp only [zero, flag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact Puts.none
    · have z : t.nanos.val ≠ 0 := fun z => zero (UScalar.val_inj z)
      simp only [bne_iff_ne, ne_eq, zero, not_false_eq_true, flag, z, ↓reduceIte]
      exact wide ▸ word_puts ⟨2, by decide⟩ (UScalar.cast .U64 t.nanos)
  have whole := nested_puts ⟨5, by decide⟩
    ((hcast_twos t.seconds ▸ word_puts ⟨1, by decide⟩ (IScalar.hcast .U64 t.seconds)).seq nanos)
  intro bs h out r
  rw [← whole bs h out r]
  by_cases zero : t.nanos = (⟨0, by decide⟩ : Std.U32) <;>
    simp [context.codec.encode_timestamp, freshness.Timestamp.impl.seconds, freshness.Timestamp.impl.nanos,
      zero, lift, bind_assoc]

theorem profile_puts (n : Std.U32) (p : context.Profile) :
    Puts (fun out => do let i ← context.codec.profile_number p; context.codec.put_varint_field out n i)
      (flag n.val (profileNumber p)) := by
  cases p
  · exact flag_puts n ⟨1, by decide⟩
  · exact flag_puts n ⟨2, by decide⟩

/-- §4.4. `encode_protobuf` of a query returns exactly the one shortest wire
    spelling of its message, or nothing when that exceeds a byte vector. -/
theorem query_encode_exact (q : context.Query) (out : Out) :
    context.codec.Query.encode_protobuf q = .ok out ↔ Emits (queryTree q) out.val := by
  have anchors : Puts (fun out => context.codec.Query.encode_protobuf_loop ⟨q.anchors.val⟩ out)
      (each (within 2 anchorTree) q.anchors.val) :=
    each_puts _ (fun s => nested_puts ⟨2, by decide⟩ (anchor_puts s)) (fun _ => rfl)
      (fun s xs out => by simp [context.codec.Query.encode_protobuf_loop.body, bind_assoc]) _
  have floor : Puts (fun out => match q.floor with
      | none => .ok out
      | some f => context.codec.put_bytes_field out ⟨4, by decide⟩ f.bytes)
      (match q.floor with | none => .nil | some f => text 4 f.bytes.val) := by
    cases q.floor with
    | none => exact Puts.none
    | some f => exact bytes_puts ⟨4, by decide⟩ f.bytes
  have whole := (bytes_puts ⟨1, by decide⟩ q.service.bytes).seq
    (anchors.seq ((profile_puts ⟨3, by decide⟩ q.maximum).seq floor))
  have run : context.codec.Query.encode_protobuf q = _ := (show _ = (do
      let o ← context.codec.put_bytes_field (Vec.new Std.U8) ⟨1, by decide⟩ q.service.bytes
      let o ← context.codec.Query.encode_protobuf_loop ⟨q.anchors.val⟩ o
      let o ← (do let i ← context.codec.profile_number q.maximum
                  context.codec.put_varint_field o ⟨3, by decide⟩ i)
      match q.floor with
      | none => .ok o
      | some f => context.codec.put_bytes_field o ⟨4, by decide⟩ f.bytes) by
    cases fl : q.floor <;>
      simp [context.codec.Query.encode_protobuf, fl, core.slice.Slice.iter, bind_assoc,
        alloc.string.String.as_bytes, alloc.vec.Vec.deref])
  rw [run]
  obtain ⟨bs, spelled⟩ := Emits.exists (queryTree q)
  refine (whole bs spelled (Vec.new Std.U8) out).trans ?_
  simp only [alloc.vec.Vec.new_val, List.nil_append]
  exact ⟨fun h => h ▸ spelled, fun h => h.unique spelled⟩

/-- §4.4. The same for a response, including every nested context. -/
theorem response_encode_exact (m : context.Response) (out : Out) :
    context.codec.Response.encode_protobuf m = .ok out ↔ Emits (responseTree m) out.val := by
  have sets : Puts (fun out => context.codec.Response.encode_protobuf_loop0 ⟨m.key_sets.val⟩ out)
      (each (within 7 keySetTree) m.key_sets.val) :=
    each_puts _ (fun s => nested_puts ⟨7, by decide⟩ (key_set_puts s)) (fun _ => rfl)
      (fun s xs out => by simp [context.codec.Response.encode_protobuf_loop0.body, bind_assoc]) _
  have contexts : Puts (fun out => context.codec.Response.encode_protobuf_loop1 ⟨m.contexts.val⟩ out)
      (each (within 8 contextTree) m.contexts.val) :=
    each_puts _ (fun s => nested_puts ⟨8, by decide⟩ (context_puts s)) (fun _ => rfl)
      (fun s xs out => by simp [context.codec.Response.encode_protobuf_loop1.body, bind_assoc]) _
  have whole := (bytes_puts ⟨1, by decide⟩ m.stamp.service.bytes).seq
    ((bytes_puts ⟨2, by decide⟩ m.stamp.descriptor_etag.bytes).seq
      ((bytes_puts ⟨3, by decide⟩ m.stamp.subject.bytes).seq
        ((bytes_puts ⟨4, by decide⟩ m.stamp.token.bytes).seq
          ((timestamp_puts m.stamp.expires).seq
            ((profile_puts ⟨6, by decide⟩ m.profile).seq (sets.seq contexts))))))
  have run : context.codec.Response.encode_protobuf m = _ := (show _ = (do
      let o ← context.codec.put_bytes_field (Vec.new Std.U8) ⟨1, by decide⟩ m.stamp.service.bytes
      let o ← context.codec.put_bytes_field o ⟨2, by decide⟩ m.stamp.descriptor_etag.bytes
      let o ← context.codec.put_bytes_field o ⟨3, by decide⟩ m.stamp.subject.bytes
      let o ← context.codec.put_bytes_field o ⟨4, by decide⟩ m.stamp.token.bytes
      let o ← context.codec.encode_timestamp o m.stamp.expires
      let o ← (do let i ← context.codec.profile_number m.profile
                  context.codec.put_varint_field o ⟨6, by decide⟩ i)
      let o ← context.codec.Response.encode_protobuf_loop0 ⟨m.key_sets.val⟩ o
      context.codec.Response.encode_protobuf_loop1 ⟨m.contexts.val⟩ o) by
    simp [context.codec.Response.encode_protobuf, core.slice.Slice.iter, bind_assoc,
      alloc.string.String.as_bytes, alloc.vec.Vec.deref])
  rw [run]
  obtain ⟨bs, spelled⟩ := Emits.exists (responseTree m)
  refine (whole bs spelled (Vec.new Std.U8) out).trans ?_
  simp only [alloc.vec.Vec.new_val, List.nil_append]
  exact ⟨fun h => h ▸ spelled, fun h => h.unique spelled⟩

end AuthzProof.ContextProto

#print axioms AuthzProof.ContextProto.query_encode_exact
#print axioms AuthzProof.ContextProto.response_encode_exact
