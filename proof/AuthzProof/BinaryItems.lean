module
public import AuthzProof.BinaryRows
public import AuthzProof.Binary
public import AuthzProof.Field

/-! Where a record's tag and payload lie in the bytes, and which row a message field opens. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do request.binary
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.BinaryRules
open Triple RequestTree

/-! ## Windows -/

theorem win_drop (bytes : Bytes) (off stop n) : (win bytes off stop).drop n = win bytes (off + n) stop := by
  simp [win, List.drop_drop]

theorem win_split {bytes : Bytes} {a b stop} (h : a ≤ b) (k : b ≤ stop) :
    win bytes a stop = win bytes a b ++ win bytes b stop := by
  have e : win bytes a b = (win bytes a stop).take (b - a) := by
    simp only [win, List.take_drop, List.take_take]
    rw [show min (a + (b - a)) stop = b by omega]
  have d : win bytes b stop = (win bytes a stop).drop (b - a) := by
    rw [win_drop, show a + (b - a) = b by omega]
  rw [e, d, List.take_append_drop]

/-! ## Tag and payload -/

/-- The record at `off` in the bytes up to `stop`, located. -/
structure Located (bytes : Bytes) (off stop : Nat) (t : Occurrence) (after : Bytes) : Prop where
  tag : Tagged (win bytes off stop) t.number.val t.encoding.val after
  fits : stop ≤ bytes.length
  begins : win bytes t.start.val stop = after ∨ t.encoding.val = 2
  order : t.start.val ≤ t.end.val
  inside : t.end.val ≤ stop
  sized : t.encoding.val = 2 → Sized after (win bytes t.start.val t.end.val) (win bytes t.end.val stop)
  marker : t.encoding.val = 3 ∨ t.encoding.val = 4 → t.end.val = t.start.val ∧ win bytes t.start.val stop = after
  number : t.encoding.val ≠ 2 → t.encoding.val ≠ 3 → t.encoding.val ≠ 4 →
    Scalar t.encoding.val after t.word.val (win bytes t.end.val stop)

/-- No record can be read here, whatever its field. -/
def Unreadable (input : Bytes) : Prop :=
  ∀ n w after, Tagged input n w after → w ≠ 3 ∧ w ≠ 4 ∧ ∀ rest, ¬ Skip w after rest

theorem not_scalar {w : Nat} (h : w ≠ 0) (k : w ≠ 1) (l : w ≠ 5) {bs v rest} : ¬ Scalar w bs v rest := by
  intro s; cases s <;> contradiction

theorem Unreadable.of {input after : Bytes} {n w} (tag : Tagged input n w after) (h3 : w ≠ 3) (h4 : w ≠ 4)
    (no : ∀ rest, ¬ Skip w after rest) : Unreadable input := fun _ _ _ t => by
  obtain ⟨rfl, rfl, rfl⟩ := tag.unique t; exact ⟨h3, h4, no⟩

/-- What the cuts before a payload leave. -/
theorem window {bytes : Bytes} {off stop size : Nat} {tail contents : Bytes}
    (suffix : tail = bytes.drop off) (count : size + off = stop) (body : contents = tail.take size) :
    contents = win bytes off stop := by
  rw [body, suffix, List.take_drop, Nat.add_comm, count, win]

theorem header {bytes : Slice Std.U8} {off stop size st : Std.Usize} {A B C : Slice Std.U8 × Slice Std.U8} {v : Std.Usize × Std.U64}
    {m : Std.U64} (hA : off.val ≤ bytes.val.length ∧ A.1.val = bytes.val.take off.val ∧ A.2.val = bytes.val.drop off.val)
    (sizeEq : size.val + off.val = stop.val)
    (hB : size.val ≤ A.2.val.length ∧ B.1.val = A.2.val.take size.val ∧ B.2.val = A.2.val.drop size.val)
    (ht : Field.Tag B.1.val (.Ok v))
    (hC : v.1.val ≤ B.1.val.length ∧ C.1.val = B.1.val.take v.1.val ∧ C.2.val = B.1.val.drop v.1.val)
    (hm : m.val = v.2.val % 8) (hst : st.val = off.val + v.1.val) :
    stop.val ≤ bytes.val.length ∧ st.val ≤ stop.val ∧ C.2.val = win bytes.val st.val stop.val ∧
      ∀ k : Std.U64, k.val = v.2.val / 8 → Tagged (win bytes.val off.val stop.val) (UScalar.cast .U32 k).val
        (UScalar.cast .U8 m).val (win bytes.val st.val stop.val) := by
  have b := window hA.2.2 sizeEq hB.2.1
  have fits : stop.val ≤ bytes.val.length := by
    have inside := hB.1
    rw [hA.2.2, List.length_drop] at inside
    have := hA.1
    omega
  have len := win_length (off := off.val) fits
  have c : C.2.val = win bytes.val st.val stop.val := by rw [hC.2.2, b, win_drop, hst]
  have le := hC.1
  rw [b, len] at le
  refine ⟨fits, by omega, c, fun k hk => ?_⟩
  cases ht with
  | valid spelling header =>
    obtain ⟨w, lo, hi⟩ := header
    dsimp only at hk hm
    refine ⟨_, _, b ▸ spelling, w, lo, hi, ?_, ?_, by rw [← c, hC.2.2, b]⟩
    · have : (UScalar.cast .U32 k).val = k.val % 2 ^ 32 := rfl
      omega
    · have : (UScalar.cast .U8 m).val = m.val % 2 ^ 8 := rfl
      omega

theorem unsized {after : Bytes} {e} (h : Field.Length after (.Err e)) (rest) : ¬ Skip 2 after rest := by
  intro skip
  cases skip with
  | number s => cases s
  | bytes s =>
    obtain ⟨w, sp, eq⟩ := s
    cases h with
    | malformed bad => cases sp.unique bad
    | truncated t short =>
      cases sp.unique t
      have := congrArg List.length eq
      have := (sp.consumption (by decide)).2.1
      simp at *; omega

theorem occurrence_any (bytes : Slice Std.U8) (off stop : Std.Usize) :
    ⦃⌜True⌝⦄ request.binary.occurrence bytes off stop ⦃⇓? r => ⌜match r with
      | .Ok t => ∃ after, Located bytes.val off.val stop.val t after
      | .Err _ => Unreadable (win bytes.val off.val stop.val)⌝⦄ := by
  have tag : ∀ b, ⦃⌜True⌝⦄ wire.tag b ⦃⇓? r => ⌜Field.Tag b.val r⌝⦄ :=
    fun b => partial_iff.mpr fun _ r e => (Field.tag_iff b r).mp e
  have length : ∀ b, ⦃⌜True⌝⦄ wire.length b ⦃⇓? r => ⌜Field.Length b.val r⌝⦄ :=
    fun b => partial_iff.mpr fun _ r e => (Field.length_iff b r).mp e
  unfold request.binary.occurrence
  mvcgen [-Triple.add_spec, -Triple.sub_spec, -Triple.split_at_spec,
    add_any, minus_any, slice_split_any, tag, length, word_any]
  all_goals try exact trivial
  · rename_i A hA size count B hB q v eq ht C hC m hm st bd enc hst p pq ep hl s1 hs1 k hk e he
    obtain ⟨fits, le, c, tagged⟩ := header hA count hB ht hC hm hst
    have enc := congrArg UScalar.val enc
    cases hl with
    | @valid w' n' spelled room =>
      rw [c, win_length fits] at room
      rw [c] at spelled
      dsimp only at hs1 he
      refine ⟨_, tagged k hk, fits, .inr enc, by dsimp only; omega, by dsimp only; omega, fun _ => ?_, ?_, ?_⟩
      · refine ⟨w'.val, ?_, ?_⟩
        · rw [win_length (by dsimp only; omega)]
          simpa [he] using spelled
        · rw [win_drop, ← hs1]; exact win_split (by dsimp only; omega) (by dsimp only; omega)
      · dsimp only; intro h; rw [enc] at h; simp at h
      · intro h; exact (h enc).elim
  · rename_i A hA size count B hB q v eq ht C hC m hm st bd enc hst p err ep hl
    obtain ⟨fits, le, c, tagged⟩ := header hA count hB ht hC hm hst
    have enc : _ = 2 := congrArg UScalar.val enc
    rw [c] at hl
    have k : ∃ k : Std.U64, k.val = v.2.val / 8 := ⟨⟨v.2.val / 8, by have := v.2.bound; omega⟩, rfl⟩
    obtain ⟨k, hk⟩ := k
    have t := tagged k hk
    rw [enc] at t
    exact .of t (by decide) (by decide) (unsized hl)
  · rename_i A hA size count B hB q v eq ht C hC m hm st bd enc hst k hk e he
    obtain ⟨fits, le, c, tagged⟩ := header hA count hB ht hC hm hst
    have enc : _ = 3 := congrArg UScalar.val enc
    refine ⟨_, tagged k hk, fits, .inl rfl, by dsimp only; omega, by dsimp only; omega, fun h => ?_, fun _ => ⟨he, rfl⟩,
      fun _ h => (h enc).elim⟩
    rw [enc] at h; cases h
  · rename_i A hA size count B hB q v eq ht C hC m hm st bd enc hst k hk e he
    obtain ⟨fits, le, c, tagged⟩ := header hA count hB ht hC hm hst
    have enc : _ = 4 := congrArg UScalar.val enc
    refine ⟨_, tagged k hk, fits, .inl rfl, by dsimp only; omega, by dsimp only; omega, fun h => ?_, fun _ => ⟨he, rfl⟩,
      fun _ _ h => (h enc).elim⟩
    rw [enc] at h; cases h
  · rename_i A hA size count B hB q v eq ht C hC m hm st x n2 n3 n4 enc hst p hp vp ep k hk e he
    obtain ⟨fits, le, c, tagged⟩ := header hA count hB ht hC hm hst
    rcases p with ⟨w, n⟩ | _ <;> cases ep
    subst enc
    obtain ⟨_, room, sc⟩ := hp
    rw [c, win_length fits] at room
    rw [c, win_drop] at sc
    dsimp only at he
    have not : ∀ j (hj : j < 256), (∀ bound, UScalar.cast .U8 m ≠ ⟨j, bound⟩) → (UScalar.cast .U8 m).val ≠ j :=
      fun j hj no h => no hj (UScalar.val_inj h)
    have h2 := not 2 (by decide) n2
    refine ⟨_, tagged k hk, fits, .inl rfl, by dsimp only; omega, by dsimp only; omega, fun h => (h2 h).elim, ?_, fun _ _ _ => ?_⟩
    · rintro (h | h)
      · exact (not 3 (by decide) n3 h).elim
      · exact (not 4 (by decide) n4 h).elim
    · dsimp only; rw [he]; exact sc
  · rename_i A hA size count B hB q v eq ht C hC m hm st x n2 n3 n4 enc hst p hp res ep
    obtain ⟨fits, le, c, tagged⟩ := header hA count hB ht hC hm hst
    rcases p with _ | _ <;> cases ep
    subst enc
    rw [c] at hp
    have not : ∀ j (hj : j < 256), (∀ bound, UScalar.cast .U8 m ≠ ⟨j, bound⟩) → (UScalar.cast .U8 m).val ≠ j :=
      fun j hj no h => no hj (UScalar.val_inj h)
    refine .of (tagged ⟨v.2.val / 8, by have := v.2.bound; omega⟩ rfl) (not 3 (by decide) n3) (not 4 (by decide) n4) ?_
    intro rest skip
    generalize e : (UScalar.cast .U8 m).val = w at skip hp
    cases skip with
    | number s => exact hp _ _ s
    | bytes => exact not 2 (by decide) n2 e
  · rename_i A hA size count B hB q e eq ht
    have b := window hA.2.2 count hB.2.1
    rw [b] at ht
    rintro n w after ⟨_, _, sp, w1, w2, w3, _⟩
    cases ht with
    | malformed bad => cases bad.unique sp
    | invalid sp' bad => cases sp'.unique sp; exact (bad ⟨w1, w2, w3⟩).elim
end AuthzProof.BinaryRules
