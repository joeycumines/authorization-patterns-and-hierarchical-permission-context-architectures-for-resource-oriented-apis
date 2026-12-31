module
public import AuthzProof.Sha256

/-! The translated digest is SHA-256. Each block is hashed with its own
    schedule, and the last one or two hold the rest of the bytes with their
    padding. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Sha256

/-! ## Blocks -/

/-- The bytes as numbers. -/
abbrev nats (bs : Bytes) : List Nat := bs.map UScalar.val

theorem nats_at {bs : Bytes} {i : Nat} (h : i < bs.length) : (nats bs).getD i 0 = bs[i].val := by
  simp [List.getD, h]

private theorem usize : UScalarTy.Usize.size = 18446744073709551616 := by decide

private theorem usize_add {a b : Std.Usize} (h : a.val + b.val < UScalarTy.Usize.size) : a + b = Result.ok ⟨a.val + b.val, h⟩ := UScalar.add_of_lt _ _ h

private theorem byte_cast (b : Std.U8) : (UScalar.cast .U64 b).val = b.val := UScalar.cast_val_of_bits_le b (by decide)

private theorem taken {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_usize_eq]
  exact Slice.index_usize_of_lt v i h

private theorem plus {a b : Std.U64} (h : a.val + b.val < 18446744073709551616) : ∃ c : Std.U64, a + b = Result.ok c ∧ c.val = a.val + b.val :=
  ⟨⟨a.val + b.val, by rw [size64]; exact h⟩, UScalar.add_eq_ok_iff.mpr rfl, rfl⟩

private theorem scaled {a : Std.U64} (small : a.val < 256) (k : Std.U64) (hk : k.val ≤ 16777216) : ∃ c : Std.U64, a * k = Result.ok c ∧ c.val = a.val * k.val := by
  have h : a.val * k.val < UScalarTy.U64.size := by
    have := Nat.mul_le_mul (Nat.le_of_lt small) hk
    rw [size64]; omega
  exact ⟨⟨a.val * k.val, h⟩, UScalar.mul_eq_ok_iff.mpr rfl, rfl⟩

private theorem byte (bs : Slice Std.U8) (i : Std.Usize) (d : Nat) (h : i.val + d < bs.val.length) (D : Std.Usize) (eD : D.val = d) :
    ∃ (j : Std.Usize) (b : Std.U8), i + D = Result.ok j ∧ Slice.index_usize bs j = .ok b ∧ (nats bs.val).getD (i.val + d) 0 = b.val ∧ (UScalar.cast .U64 b).val = b.val ∧ b.val < 256 := by
  have cap := bs.bound
  exact ⟨⟨i.val + d, by omega⟩, bs.val[i.val + d], UScalar.add_eq_ok_iff.mpr (by rw [eD]), Slice.index_usize_of_lt bs ⟨i.val + d, _⟩ h, nats_at h, byte_cast _, bs.val[i.val + d].bound⟩

theorem word (bs : Slice Std.U8) (i : Std.Usize) (h : i.val + 4 ≤ bs.val.length) :
    ∃ x, server.digest.word bs i = .ok x ∧ Fits x (wordAt (nats bs.val) i.val) := by
  have r0 := Slice.index_usize_of_lt bs i (by omega)
  have v0 := nats_at (bs := bs.val) (i := i.val) (by omega)
  have l0 : bs.val[i.val].val < 256 := bs.val[i.val].bound
  have c0 := byte_cast bs.val[i.val]
  generalize bs.val[i.val] = b0 at r0 v0 l0 c0
  obtain ⟨j1, b1, s1, r1, v1, c1, l1⟩ := byte bs i 1 (by omega) ⟨1, by decide⟩ rfl
  obtain ⟨j2, b2, s2, r2, v2, c2, l2⟩ := byte bs i 2 (by omega) ⟨2, by decide⟩ rfl
  obtain ⟨j3, b3, s3, r3, v3, c3, l3⟩ := byte bs i 3 (by omega) ⟨3, by decide⟩ rfl
  obtain ⟨p0, m0, w0⟩ := scaled (a := UScalar.cast .U64 b0) (by omega) ⟨16777216, by decide⟩ (Nat.le_refl _)
  obtain ⟨p1, m1, w1⟩ := scaled (a := UScalar.cast .U64 b1) (by omega) ⟨65536, by decide⟩ (by decide)
  obtain ⟨p2, m2, w2⟩ := scaled (a := UScalar.cast .U64 b2) (by omega) ⟨256, by decide⟩ (by decide)
  rw [c0] at w0; rw [c1] at w1; rw [c2] at w2
  have w0 : p0.val = b0.val * 16777216 := w0
  have w1 : p1.val = b1.val * 65536 := w1
  have w2 : p2.val = b2.val * 256 := w2
  obtain ⟨q1, a1, e1⟩ := plus (a := p0) (b := p1) (by omega)
  obtain ⟨q2, a2, e2⟩ := plus (a := q1) (b := p2) (by omega)
  obtain ⟨q3, a3, e3⟩ := plus (a := q2) (b := UScalar.cast .U64 b3) (by omega)
  refine ⟨q3, by simp -implicitDefEqProofs only [server.digest.word, lift, bind_ok, r0, s1, r1, s2, r2, s3, r3, m0, m1, m2, a1, a2, a3], fits_of (by omega) ?_⟩
  rw [wordAt, v0, v1, v2, v3, e3, e2, e1, c3, w0, w1, w2, low]

private theorem modulus {x : Std.U64} {w : Word} (h : low x.val = w) : ∃ y, x % server.digest.WORD = Result.ok y ∧ Fits y w := by
  have e : server.digest.WORD.val = 4294967296 := rfl
  refine ⟨⟨x.val % server.digest.WORD.val, Nat.lt_of_le_of_lt (Nat.mod_le ..) x.bound⟩, UScalar.mod_of_ne_zero _ _ (by rw [e]; decide), fits_of ?_ ?_⟩
  · change x.val % _ < _; rw [e]; exact Nat.mod_lt _ (by decide)
  · change low (x.val % server.digest.WORD.val) = _; rw [e, low_mod, h]

/-- The words so far are those of the message schedule. -/
def Scheduled (M : Nat → Word) (words : alloc.vec.Vec Std.U64) (n : Nat) : Prop :=
  words.val.length = n ∧ ∀ (j : Nat) (h : j < words.val.length), Fits words.val[j] (W M j)

private theorem Scheduled.grow {M words n} (h : Scheduled M words n) (few : n < 64) {x : Std.U64} (fit : Fits x (W M n)) :
    ∃ more, alloc.vec.Vec.push words x = .ok more ∧ Scheduled M more (n + 1) := by
  have room : words.val.length + 1 < UScalarTy.Usize.size := by rw [usize, h.1]; omega
  refine ⟨⟨words.val ++ [x], by simpa using room⟩, alloc.vec.Vec.push_of_lt _ _ room, by simp [h.1], fun j hj => ?_⟩
  simp only [List.length_append, List.length_singleton] at hj
  by_cases old : j < words.val.length
  · simp only [List.getElem_append_left old]; exact h.2 j old
  · have : j = n := by have := h.1; omega
    subst this
    simp only [List.getElem_append_right (Nat.le_of_not_lt old), List.getElem_singleton]
    exact fit

theorem schedule (bs : Slice Std.U8) (start : Std.Usize) (M : Nat → Word) (inside : start.val + 64 ≤ bs.val.length)
    (reads : ∀ t < 16, wordAt (nats bs.val) (start.val + 4 * t) = M t) :
    ∃ words, server.digest.schedule bs start = .ok words ∧ Scheduled M words 64 := by
  have cap := bs.bound
  have big := usize
  let body := fun z : alloc.vec.Vec Std.U64 × Std.Usize × Std.Usize => server.digest.schedule_loop.body bs z.1 z.2.1 z.2.2
  suffices ∀ k (words : alloc.vec.Vec Std.U64) (from_ i : Std.Usize), i.val + k = 64 → Scheduled M words i.val →
      from_.val = start.val + 4 * min i.val 16 → ∃ steps out, steps ≤ k + 1 ∧ Runs body (words, from_, i) steps (.ok out) ∧ Scheduled M out 64 by
    obtain ⟨steps, out, le, run, done_⟩ := this 64 (alloc.vec.Vec.new _) start ⟨0, by decide⟩ rfl ⟨rfl, nofun⟩ (by simp)
    exact ⟨out, run.iterate_eq (Nat.le_trans le (by change 65 ≤ UScalarTy.Usize.size - start.val; omega)), done_⟩
  intro k
  induction k with
  | zero =>
    intro words from_ i last done_ _
    have stop : ¬ i < (⟨64, by decide⟩ : Std.Usize) := by change ¬ i.val < 64; omega
    exact ⟨1, words, Nat.le_refl _, .done (by simp only [body, server.digest.schedule_loop.body, stop, ite_false]),
      by rwa [show i.val = 64 by omega] at done_⟩
  | succ k ih =>
    intro words from_ i left sched here
    have go : i < (⟨64, by decide⟩ : Std.Usize) := by change i.val < 64; omega
    let next : Std.Usize := ⟨i.val + 1, by omega⟩
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    by_cases early : i.val < 16
    · have first : i < (⟨16, by decide⟩ : Std.Usize) := early
      obtain ⟨x, read, fit⟩ := word bs from_ (by omega)
      rw [here, Nat.min_eq_left (Nat.le_of_lt early), reads _ early] at fit
      obtain ⟨more, push, sched'⟩ := sched.grow (by omega) (show Fits x (W M i.val) by rw [W, ite_eq_left early]; exact fit)
      let ahead : Std.Usize := ⟨from_.val + 4, by omega⟩
      have on_ : from_ + (⟨4, by decide⟩ : Std.Usize) = Result.ok ahead := UScalar.add_eq_ok_iff.mpr rfl
      obtain ⟨steps, out, le, run, done_⟩ := ih more ahead next (by dsimp only [next]; omega) sched' (by dsimp only [ahead, next]; omega)
      refine ⟨steps + 1, out, by omega, .cont ?_ run, done_⟩
      simp -implicitDefEqProofs only [body, server.digest.schedule_loop.body, go, first, ite_true, read, push, on_, inc, bind_ok]
    · have first : ¬ i < (⟨16, by decide⟩ : Std.Usize) := early
      have back (d : Nat) (hd : d ≤ 16) (D : Std.Usize) (eD : D.val = d) (pos : 0 < d) : ∃ (j : Std.Usize) (h : j.val < words.val.length),
          i - D = Result.ok j ∧ alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) words j = .ok words.val[j.val] ∧
          Fits words.val[j.val] (W M (i.val - d)) := by
        have lt : i.val - d < words.val.length := by rw [sched.1]; omega
        let j : Std.Usize := ⟨i.val - d, by omega⟩
        exact ⟨j, lt, UScalar.sub_eq_ok_iff.mpr (by dsimp only [j]; omega), taken (i := j) lt, sched.2 _ lt⟩
      obtain ⟨j16, h16, s16, r16, f16⟩ := back 16 (by decide) ⟨16, by decide⟩ rfl (by decide)
      obtain ⟨j15, h15, s15, r15, f15⟩ := back 15 (by decide) ⟨15, by decide⟩ rfl (by decide)
      obtain ⟨j7, h7, s7, r7, f7⟩ := back 7 (by decide) ⟨7, by decide⟩ rfl (by decide)
      obtain ⟨j2, h2, s2, r2, f2⟩ := back 2 (by decide) ⟨2, by decide⟩ rfl (by decide)
      obtain ⟨m0, run0, lt0, eq0⟩ := small0 f15
      obtain ⟨m1, run1, lt1, eq1⟩ := small1 f2
      have l16 := f16.lt; have l7 := f7.lt
      obtain ⟨a, addA, valA⟩ := plus (a := words.val[j16.val]) (b := m0) (by omega)
      obtain ⟨b, addB, valB⟩ := plus (a := a) (b := words.val[j7.val]) (by omega)
      obtain ⟨c, addC, valC⟩ := plus (a := b) (b := m1) (by omega)
      obtain ⟨x, cut, fit⟩ := modulus (x := c) (w := W M i.val) (by
        rw [valC, valB, valA, low_add, low_add, low_add, eq0, eq1, f16.low, f7.low, show W M i.val = _ from (W.eq_1 M i.val).trans (ite_eq_right early)]
        ac_rfl)
      obtain ⟨more, push, sched'⟩ := sched.grow (by omega) fit
      obtain ⟨steps, out, le, run, done_⟩ := ih more from_ next (by dsimp only [next]; omega) sched' (by dsimp only [next]; omega)
      refine ⟨steps + 1, out, by omega, .cont ?_ run, done_⟩
      simp -implicitDefEqProofs only [body, server.digest.schedule_loop.body, go, first, ite_true, ite_false, s16, r16, s15, r15, s7, r7, s2, r2, run0, run1, addA, addB, addC,
        cut, push, inc, bind_ok]

/-! ## The state -/

/-- The state holds the eight words. -/
structure Stands (s : server.digest.State) (H : Hash) : Prop where
  a : Fits s.a H.a
  b : Fits s.b H.b
  c : Fits s.c H.c
  d : Fits s.d H.d
  e : Fits s.e H.e
  f : Fits s.f H.f
  g : Fits s.g H.g
  h : Fits s.h H.h

theorem start : Stands server.digest.START initial := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem logic {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : a ^^^ b < 4294967296 := Nat.xor_lt_two_pow (n := 32) ha hb

theorem round {s H k w} {kw ww : Word} (h : Stands s H) (fk : Fits k kw) (fw : Fits w ww) :
    ∃ out, server.digest.round s k w = .ok out ∧ Stands out (step kw ww H) := by
  obtain ⟨m1, run1, lt1, eq1⟩ := big1 h.e
  obtain ⟨m0, run0, lt0, eq0⟩ := big0 h.a
  have la := h.a.lt; have lb := h.b.lt; have lc := h.c.lt; have ld := h.d.lt; have lh := h.h.lt; have lg := h.g.lt; have lk := fk.lt; have lw := fw.lt
  let pick : Std.U64 := s.g ^^^ (s.e &&& (s.f ^^^ s.g))
  let most : Std.U64 := (s.a &&& s.b) ^^^ (s.c &&& (s.a ^^^ s.b))
  have lp : pick.val < 4294967296 := by
    simp only [pick, UScalar.xor_val, UScalar.and_val]
    exact logic lg (Nat.lt_of_le_of_lt Nat.and_le_left h.e.lt)
  have lm : most.val < 4294967296 := by
    simp only [most, UScalar.xor_val, UScalar.and_val]
    exact logic (Nat.lt_of_le_of_lt Nat.and_le_left la) (Nat.lt_of_le_of_lt Nat.and_le_left lc)
  have ep : low pick.val = ch H.e H.f H.g := by
    simp only [pick, UScalar.xor_val, UScalar.and_val, low_xor, low_and, h.e.low, h.f.low, h.g.low, choose]
  have em : low most.val = maj H.a H.b H.c := by
    simp only [most, UScalar.xor_val, UScalar.and_val, low_xor, low_and, h.a.low, h.b.low, h.c.low, majority]
  obtain ⟨t1, add1, val1⟩ := plus (a := s.h) (b := m1) (by omega)
  obtain ⟨t2, add2, val2⟩ := plus (a := t1) (b := pick) (by omega)
  obtain ⟨t3, add3, val3⟩ := plus (a := t2) (b := k) (by omega)
  obtain ⟨t, add4, val4⟩ := plus (a := t3) (b := w) (by omega)
  have et : low t.val = H.h + Big1 H.e + ch H.e H.f H.g + kw + ww := by
    rw [val4, val3, val2, val1, low_add, low_add, low_add, low_add, eq1, ep, h.h.low, fk.low, fw.low]
  obtain ⟨u1, add5, val5⟩ := plus (a := t) (b := m0) (by omega)
  obtain ⟨u2, add6, val6⟩ := plus (a := u1) (b := most) (by omega)
  obtain ⟨a, cutA, fitA⟩ := modulus (x := u2) (w := (step kw ww H).a) (by
    rw [val6, val5, low_add, low_add, et, eq0, em]; simp only [step]; ac_rfl)
  obtain ⟨u3, add7, val7⟩ := plus (a := s.d) (b := t) (by omega)
  obtain ⟨e, cutE, fitE⟩ := modulus (x := u3) (w := (step kw ww H).e) (by
    rw [val7, low_add, et, h.d.low]; rfl)
  refine ⟨⟨a, s.a, s.b, s.c, e, s.e, s.f, s.g⟩, ?_, fitA, h.a, h.b, h.c, fitE, h.e, h.f, h.g⟩
  simp -implicitDefEqProofs only [server.digest.round, lift, bind_ok]
  simp -implicitDefEqProofs only [run1, bind_ok, add1]
  simp -implicitDefEqProofs only [show t1 + (s.g ^^^ (s.e &&& (s.f ^^^ s.g))) = Result.ok t2 from add2, bind_ok, add3, add4, run0, add5]
  simp -implicitDefEqProofs only [show u1 + ((s.a &&& s.b) ^^^ (s.c &&& (s.a ^^^ s.b))) = Result.ok u2 from add6, bind_ok, cutA, add7, cutE]

private theorem constant {i : Std.Usize} (h : i.val < 64) : ∃ k, Slice.index_usize (Array.to_slice server.digest.ROUND) i = .ok k ∧ Fits k (K i.val) := by
  have len : (Array.to_slice server.digest.ROUND).val.length = 64 := rfl
  refine ⟨_, Slice.index_usize_of_lt _ i (by rw [len]; exact h), fits_of ?_ ?_⟩
  · have : ∀ k ∈ (Array.to_slice server.digest.ROUND).val, k.val < 4294967296 := by decide
    exact this _ (List.getElem_mem _)
  · refine (?_ : _ = low (constants.getD i.val 0))
    refine congrArg low ?_
    have : i.val < server.digest.ROUND.val.length := h
    simp only [constants, List.getD, List.getElem?_map, List.getElem?_eq_getElem this, Option.map_some, Option.getD_some]
    rfl

theorem compress_exact {s H} (h : Stands s H) (bs : Slice Std.U8) (start : Std.Usize) (M : Nat → Word) (inside : start.val + 64 ≤ bs.val.length)
    (reads : ∀ t < 16, wordAt (nats bs.val) (start.val + 4 * t) = M t) :
    ∃ out, server.digest.compress s bs start = .ok out ∧ Stands out (compress H M) := by
  obtain ⟨words, plan, sched⟩ := schedule bs start M inside reads
  have big := usize
  let consts := Array.to_slice server.digest.ROUND
  let body := fun z : server.digest.State × Std.Usize => server.digest.compress_loop.body words consts z.1 z.2
  have mixed : ∀ k (s' : server.digest.State) (i : Std.Usize), i.val + k = 64 → Stands s' (rounds M i.val H) →
      ∃ steps out, steps ≤ k + 1 ∧ Runs body (s', i) steps (.ok out) ∧ Stands out (rounds M 64 H) := by
    intro k
    induction k with
    | zero =>
      intro s' i last here
      have stop : ¬ i < (⟨64, by decide⟩ : Std.Usize) := by change ¬ i.val < 64; omega
      exact ⟨1, s', Nat.le_refl _, .done (by simp only [body, server.digest.compress_loop.body, stop, ite_false]),
        by rwa [show i.val = 64 by omega] at here⟩
    | succ k ih =>
      intro s' i left here
      have go : i < (⟨64, by decide⟩ : Std.Usize) := by change i.val < 64; omega
      have lt : i.val < words.val.length := by rw [sched.1]; omega
      let next : Std.Usize := ⟨i.val + 1, by omega⟩
      have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
      obtain ⟨c, read, fitC⟩ := constant (i := i) (by omega)
      obtain ⟨s'', turn, there⟩ := round here fitC (sched.2 _ lt)
      obtain ⟨steps, out, le, run, done_⟩ := ih s'' next (by dsimp only [next]; omega) there
      refine ⟨steps + 1, out, by omega, .cont ?_ run, done_⟩
      simp -implicitDefEqProofs only [body, consts, server.digest.compress_loop.body, go, ite_true, read, taken lt, turn, inc, bind_ok]
  obtain ⟨steps, t, le, run, ht⟩ := mixed 64 s ⟨0, by decide⟩ rfl h
  have mix : server.digest.compress_loop words consts s ⟨0, by decide⟩ = .ok t := run.iterate_eq (Nat.le_trans le (by change 65 ≤ UScalarTy.Usize.size - 0; omega))
  have sum {x y : Std.U64} {v w : Word} (hx : Fits x v) (hy : Fits y w) : ∃ m r, x + y = Result.ok m ∧ m % server.digest.WORD = Result.ok r ∧ Fits r (v + w) := by
    have := hx.lt; have := hy.lt
    obtain ⟨m, add, val⟩ := plus (a := x) (b := y) (by omega)
    obtain ⟨r, cut, fit⟩ := modulus (x := m) (w := v + w) (by rw [val, low_add, hx.low, hy.low])
    exact ⟨m, r, add, cut, fit⟩
  obtain ⟨_, a, a1, a2, fa⟩ := sum h.a ht.a
  obtain ⟨_, b, b1, b2, fb⟩ := sum h.b ht.b
  obtain ⟨_, c, c1, c2, fc⟩ := sum h.c ht.c
  obtain ⟨_, d, d1, d2, fd⟩ := sum h.d ht.d
  obtain ⟨_, e, e1, e2, fe⟩ := sum h.e ht.e
  obtain ⟨_, f, f1, f2, ff⟩ := sum h.f ht.f
  obtain ⟨_, g, g1, g2, fg⟩ := sum h.g ht.g
  obtain ⟨_, k, k1, k2, fk⟩ := sum h.h ht.h
  refine ⟨⟨a, b, c, d, e, f, g, k⟩, ?_, fa, fb, fc, fd, fe, ff, fg, fk⟩
  simp -implicitDefEqProofs only [server.digest.compress, lift, bind_ok, plan, show server.digest.compress_loop words (Array.to_slice server.digest.ROUND) s ⟨0, by decide⟩ = .ok t from mix,
    a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, f1, f2, g1, g2, k1, k2]

/-! ## Digits -/

theorem digits_succ (base count n : Nat) : digits base (count + 1) n = n / base ^ count % base :: digits base count n := by
  rw [digits, List.range_succ_eq_map, List.map_cons, List.map_map]
  have head : count + 1 - 1 - 0 = count := by omega
  rw [head, digits, List.cons.injEq]
  refine ⟨rfl, List.map_congr_left fun i hi => ?_⟩
  have := List.mem_range.mp hi
  simp only [Function.comp_apply]
  rw [show count + 1 - 1 - (i + 1) = count - 1 - i by omega]

theorem push_digits (out : alloc.vec.Vec Std.U8) (v : Std.U64) (count : Std.Usize) (base : Std.U64) (some_ : 1 ≤ count.val)
    (two : 2 ≤ base.val ∧ base.val ≤ 256) (fits : base.val ^ (count.val - 1) < UScalarTy.U64.size) (few : count.val ≤ 64)
    (room : out.val.length + count.val < UScalarTy.Usize.size) :
    ∃ more, server.digest.push_digits out v count base = .ok more ∧ nats more.val = nats out.val ++ digits base.val count.val v.val := by
  have big := usize
  have pos : 0 < base.val := by omega
  have grow {a b : Nat} (h : a ≤ b) : base.val ^ a ≤ base.val ^ b := Nat.pow_le_pow_right pos h
  let one := (⟨1, by decide⟩ : Std.Usize)
  have raise : ∀ k (scale : Std.U64) (i : Std.Usize), 1 ≤ i.val → i.val + k = count.val → scale.val = base.val ^ (i.val - 1) →
      ∃ (steps : Nat) (top : Std.U64), steps ≤ k + 1 ∧ Runs (fun z : Std.U64 × Std.Usize => server.digest.push_digits_loop0.body count base z.1 z.2) (scale, i) steps (.ok top) ∧
        top.val = base.val ^ (count.val - 1) := by
    intro k
    induction k with
    | zero =>
      intro scale i _ last here
      have stop : ¬ i < count := by change ¬ i.val < count.val; omega
      exact ⟨1, scale, Nat.le_refl _, .done (by simp only [server.digest.push_digits_loop0.body, stop, ite_false]),
        by rw [here, show i.val = count.val by omega]⟩
    | succ k ih =>
      intro scale i first left here
      have go : i < count := by change i.val < count.val; omega
      have value : scale.val * base.val = base.val ^ i.val := by rw [here, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel first]
      have small : scale.val * base.val < UScalarTy.U64.size := by rw [value]; exact Nat.lt_of_le_of_lt (grow (by omega)) fits
      let next : Std.Usize := ⟨i.val + 1, by omega⟩
      have inc : i + one = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
      obtain ⟨steps, top, le, run, eq⟩ := ih ⟨scale.val * base.val, small⟩ next (by dsimp only [next]; omega) (by dsimp only [next]; omega) value
      exact ⟨steps + 1, top, by omega, .cont (by simp -implicitDefEqProofs only [server.digest.push_digits_loop0.body, go, ite_true, UScalar.mul_of_lt _ _ small, show i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next from inc, bind_ok]) run, eq⟩
  have write : ∀ k (out : alloc.vec.Vec Std.U8) (scale : Std.U64) (left : Std.Usize), left.val = k → out.val.length + k < UScalarTy.Usize.size →
      scale.val = base.val ^ (k - 1) → ∃ steps more, steps ≤ k + 1 ∧
        Runs (fun z : alloc.vec.Vec Std.U8 × Std.U64 × Std.Usize => server.digest.push_digits_loop1.body v base z.1 z.2.1 z.2.2) (out, scale, left) steps (.ok more) ∧
        nats more.val = nats out.val ++ digits base.val k v.val := by
    intro k
    induction k with
    | zero =>
      intro out scale left last _ _
      have stop : ¬ left > (⟨0, by decide⟩ : Std.Usize) := by change ¬ 0 < left.val; omega
      exact ⟨1, out, Nat.le_refl _, .done (by simp only [server.digest.push_digits_loop1.body, stop, ite_false]), by simp [digits]⟩
    | succ k ih =>
      intro out scale left here room top
      have go : left > (⟨0, by decide⟩ : Std.Usize) := by change 0 < left.val; omega
      rw [Nat.add_sub_cancel] at top
      have nonzero : scale.val ≠ 0 := by rw [top]; exact Nat.ne_of_gt (Nat.pow_pos pos)
      let q : Std.U64 := ⟨v.val / scale.val, Nat.lt_of_le_of_lt (Nat.div_le_self ..) v.bound⟩
      let r : Std.U64 := ⟨q.val % base.val, Nat.lt_of_le_of_lt (Nat.mod_le ..) q.bound⟩
      have quot : v / scale = Result.ok q := UScalar.div_of_ne_zero _ _ nonzero
      have rem : q % base = Result.ok r := UScalar.mod_of_ne_zero _ _ (by omega)
      have small : r.val < 256 := Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) two.2
      have digit : (UScalar.cast .U8 r).val = v.val / base.val ^ k % base.val := by
        rw [UScalar.cast_val_of_lt r (by change r.val < 256; exact small)]; change v.val / scale.val % base.val = _; rw [top]
      let more : alloc.vec.Vec Std.U8 := ⟨out.val ++ [UScalar.cast .U8 r], by simp only [List.length_append, List.length_singleton]; omega⟩
      have push : alloc.vec.Vec.push out (UScalar.cast .U8 r) = .ok more := alloc.vec.Vec.push_of_lt _ _ (by omega)
      let rest : Std.Usize := ⟨k, by omega⟩
      have dec : left - (⟨1, by decide⟩ : Std.Usize) = Result.ok rest := UScalar.sub_eq_ok_iff.mpr (by dsimp only [rest]; omega)
      obtain ⟨scale', step_, value⟩ : ∃ scale' : Std.U64, ((¬ left > (⟨1, by decide⟩ : Std.Usize) ∧ scale' = scale) ∨
          (left > (⟨1, by decide⟩ : Std.Usize) ∧ scale / base = Result.ok scale')) ∧ scale'.val = base.val ^ (k - 1) := by
        by_cases last : k = 0
        · subst last
          exact ⟨scale, .inl ⟨by change ¬ 1 < left.val; omega, rfl⟩, top⟩
        · refine ⟨⟨scale.val / base.val, Nat.lt_of_le_of_lt (Nat.div_le_self ..) scale.bound⟩, .inr ⟨by change 1 < left.val; omega, UScalar.div_of_ne_zero _ _ (by omega)⟩, ?_⟩
          change scale.val / base.val = _
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero last
          rw [top, Nat.pow_succ, Nat.mul_div_cancel _ pos]; rfl
      obtain ⟨steps, final, le, run, eq⟩ := ih more scale' rest rfl (by simp only [more, List.length_append, List.length_singleton]; omega) value
      refine ⟨steps + 1, final, by omega, .cont ?_ run, ?_⟩
      · rcases step_ with ⟨no, rfl⟩ | ⟨yes, down⟩
        · simp -implicitDefEqProofs only [server.digest.push_digits_loop1.body, go, ite_true, quot, rem, lift, push, no, ite_false, dec, bind_ok]
        · simp -implicitDefEqProofs only [server.digest.push_digits_loop1.body, go, ite_true, quot, rem, lift, push, yes, down, dec, bind_ok]
      · rw [eq, digits_succ]; simp [nats, more, digit]
  obtain ⟨steps, top, le, run, value⟩ := raise (count.val - 1) ⟨1, by decide⟩ one (Nat.le_refl _) (by change 1 + _ = _; omega) rfl
  obtain ⟨steps', more, le', run', eq⟩ := write count.val out top count rfl room value
  refine ⟨more, ?_, eq⟩
  have first : server.digest.push_digits_loop0 count base ⟨1, by decide⟩ one = .ok top := run.iterate_eq (Nat.le_trans le (by change _ ≤ UScalarTy.Usize.size - 1; omega))
  have second : server.digest.push_digits_loop1 out v base top count = .ok more := run'.iterate_eq (Nat.le_trans le' (by change _ ≤ UScalarTy.Usize.size - count.val; omega))
  simp only [server.digest.push_digits, show server.digest.push_digits_loop0 count base ⟨1, by decide⟩ ⟨1, by decide⟩ = .ok top from first, bind_ok, second]

/-! ## Padding -/

private theorem push_nat (out : alloc.vec.Vec Std.U8) (b : Std.U8) (room : out.val.length + 1 < UScalarTy.Usize.size) :
    ∃ more, alloc.vec.Vec.push out b = .ok more ∧ more.val = out.val ++ [b] :=
  ⟨⟨out.val ++ [b], by simpa using room⟩, alloc.vec.Vec.push_of_lt _ _ room, rfl⟩

private theorem copy (bytes : Slice Std.U8) (at_ : Std.Usize) (inside : at_.val ≤ bytes.val.length) :
    ∃ last, server.digest.padded_loop0 bytes (alloc.vec.Vec.new _) at_ = .ok last ∧ last.val = bytes.val.drop at_.val := by
  have cap := bytes.bound
  let body := fun z : alloc.vec.Vec Std.U8 × Std.Usize => server.digest.padded_loop0.body bytes z.1 z.2
  suffices ∀ k (out : alloc.vec.Vec Std.U8) (i : Std.Usize), i.val + k = bytes.val.length → out.val.length ≤ i.val →
      ∃ steps last, steps ≤ k + 1 ∧ Runs body (out, i) steps (.ok last) ∧ last.val = out.val ++ bytes.val.drop i.val by
    obtain ⟨steps, last, le, run, eq⟩ := this (bytes.val.length - at_.val) (alloc.vec.Vec.new _) at_ (by omega) (Nat.zero_le _)
    exact ⟨last, run.iterate_eq (Nat.le_trans le (by change _ ≤ UScalarTy.Usize.size - at_.val; omega)), by simpa using eq⟩
  intro k
  induction k with
  | zero =>
    intro out i last _
    have stop : ¬ i < Slice.len bytes := by change ¬ i.val < (Slice.len bytes).val; rw [Slice.len_val]; omega
    exact ⟨1, out, Nat.le_refl _, .done (by simp only [body, server.digest.padded_loop0.body, stop, ite_false]),
      by rw [List.drop_of_length_le (by omega), List.append_nil]⟩
  | succ k ih =>
    intro out i left short
    have lt : i.val < bytes.val.length := by omega
    have go : i < Slice.len bytes := by change i.val < (Slice.len bytes).val; rw [Slice.len_val]; exact lt
    let next : Std.Usize := ⟨i.val + 1, by omega⟩
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    obtain ⟨more, push, grown⟩ := push_nat out bytes.val[i.val] (by omega)
    obtain ⟨steps, last, le, run, eq⟩ := ih more next (by dsimp only [next]; omega) (by rw [grown]; simp only [List.length_append, List.length_singleton, next]; omega)
    refine ⟨steps + 1, last, by omega, .cont ?_ run, ?_⟩
    · simp -implicitDefEqProofs only [body, server.digest.padded_loop0.body, go, ite_true, Slice.index_usize_of_lt _ _ lt, push, inc, bind_ok]
    · rw [eq, grown, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons lt]

private theorem zeros (last : alloc.vec.Vec Std.U8) (length : Std.Usize) (small : last.val.length ≤ length.val) (room : length.val + 64 < UScalarTy.Usize.size) :
    ∃ more, server.digest.padded_loop1 last length = .ok more ∧ nats more.val = nats last.val ++ List.replicate ((120 - length.val % 64) % 64) 0 := by
  let body := fun z : alloc.vec.Vec Std.U8 × Std.Usize => server.digest.padded_loop1.body z.1 z.2
  suffices ∀ k (last : alloc.vec.Vec Std.U8) (length : Std.Usize), (120 - length.val % 64) % 64 = k → last.val.length ≤ length.val → length.val + k < UScalarTy.Usize.size →
      ∃ steps more, steps ≤ k + 1 ∧ Runs body (last, length) steps (.ok more) ∧ nats more.val = nats last.val ++ List.replicate k 0 by
    obtain ⟨steps, more, le, run, eq⟩ := this _ last length rfl small (by omega)
    exact ⟨more, run.iterate_eq (Nat.le_trans le (by change _ ≤ UScalarTy.Usize.size - length.val; omega)), eq⟩
  intro k
  induction k with
  | zero =>
    intro last length here _ _
    have rem : length % (⟨64, by decide⟩ : Std.Usize) = Result.ok ⟨56, by decide⟩ := UScalar.mod_eq_ok_iff.mpr ⟨by decide, by change 56 = length.val % 64; omega⟩
    exact ⟨1, last, Nat.le_refl _, .done (by simp -implicitDefEqProofs only [body, server.digest.padded_loop1.body, rem, bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false]),
      by simp⟩
  | succ k ih =>
    intro last length left small room
    let r : Std.Usize := ⟨length.val % 64, Nat.lt_of_le_of_lt (Nat.mod_le ..) length.bound⟩
    have rem : length % (⟨64, by decide⟩ : Std.Usize) = Result.ok r := UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
    have go : (r != (⟨56, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr fun h => by
      have : length.val % 64 = 56 := congrArg UScalar.val h
      omega
    let next : Std.Usize := ⟨length.val + 1, by omega⟩
    have inc : length + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    obtain ⟨more, push, grown⟩ := push_nat last ⟨0, by decide⟩ (by omega)
    obtain ⟨steps, out, le, run, eq⟩ := ih more next (by dsimp only [next]; omega) (by rw [grown]; simp only [List.length_append, List.length_singleton, next]; omega) (by dsimp only [next]; omega)
    refine ⟨steps + 1, out, by omega, .cont ?_ run, ?_⟩
    · simp -implicitDefEqProofs only [body, server.digest.padded_loop1.body, rem, go, ite_true, push, inc, bind_ok]
    · rw [eq, grown, List.replicate_succ]; simp [nats]

theorem digits_length (base count n : Nat) : (digits base count n).length = count := by simp [digits]

theorem pad_length (m : List Nat) : (pad m).length = m.length + 1 + (119 - m.length % 64) % 64 + 8 := by
  simp only [pad, List.length_append, List.length_cons, List.length_replicate, digits_length]; omega

theorem padded (bytes : Slice Std.U8) (at_ : Std.Usize) (whole : at_.val = 64 * (bytes.val.length / 64)) (small : 8 * bytes.val.length < 18446744073709551616) :
    ∃ last, server.digest.padded bytes at_ = .ok last ∧ nats last.val = (pad (nats bytes.val)).drop at_.val := by
  have big := usize
  obtain ⟨l0, run0, eq0⟩ := copy bytes at_ (by omega)
  have len0 : l0.val.length = bytes.val.length - at_.val := by rw [eq0, List.length_drop]
  obtain ⟨l1, run1, eq1⟩ := push_nat l0 (⟨128, by decide⟩ : Std.U8) (by omega)
  have len1 : l1.val.length = l0.val.length + 1 := by rw [eq1]; simp
  have size : (alloc.vec.Vec.len l1).val = l1.val.length := alloc.vec.Vec.len_val l1
  obtain ⟨l2, run2, eq2⟩ := zeros l1 (alloc.vec.Vec.len l1) (by omega) (by omega)
  have len2 : l2.val.length = l1.val.length + (120 - (alloc.vec.Vec.len l1).val % 64) % 64 := by
    have := congrArg List.length eq2; simpa [nats] using this
  have count : (UScalar.cast .U64 (Slice.len bytes)).val = bytes.val.length := by
    rw [UScalar.cast_val_of_bits_le _ (by decide), Slice.len_val]
  obtain ⟨n, mul, bits⟩ : ∃ n : Std.U64, UScalar.cast .U64 (Slice.len bytes) * (⟨8, by decide⟩ : Std.U64) = Result.ok n ∧ n.val = 8 * bytes.val.length :=
    ⟨⟨8 * bytes.val.length, by rw [size64]; exact small⟩, UScalar.mul_eq_ok_iff.mpr (by rw [count]; exact Nat.mul_comm ..), rfl⟩
  obtain ⟨l3, run3, eq3⟩ := push_digits l2 n ⟨8, by decide⟩ ⟨256, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by change _ + 8 < _; omega)
  refine ⟨l3, by simp -implicitDefEqProofs only [server.digest.padded, run0, run1, run2, lift, mul, run3, bind_ok], ?_⟩
  have rest : (120 - (alloc.vec.Vec.len l1).val % 64) % 64 = (119 - (nats bytes.val).length % 64) % 64 := by
    rw [size, len1, len0, List.length_map]; omega
  have inside : at_.val ≤ (nats bytes.val).length := by rw [List.length_map]; omega
  rw [eq3, eq2, eq1, eq0, bits, rest, pad, List.append_assoc (nats bytes.val), List.drop_append_of_le_length inside]
  simp only [nats, List.map_append, List.map_drop, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.length_map]

/-! ## The whole message -/

theorem wordAt_drop (m : List Nat) (a i : Nat) : wordAt (m.drop a) i = wordAt m (a + i) := by
  simp only [wordAt, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

theorem wordAt_append (m tail : List Nat) (i : Nat) (h : i + 4 ≤ m.length) : wordAt (m ++ tail) i = wordAt m i := by
  simp only [wordAt, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < m.length by omega), List.getElem?_append_left (show i + 1 < m.length by omega),
    List.getElem?_append_left (show i + 2 < m.length by omega), List.getElem?_append_left (show i + 3 < m.length by omega)]

/-- The hash after `n` blocks. -/
def after (m : List Nat) (n : Nat) : Hash := (List.range n).foldl (fun H i => compress H (block (pad m) i)) initial

theorem after_succ (m : List Nat) (n : Nat) : after m (n + 1) = compress (after m n) (block (pad m) n) := by
  simp [after, List.range_succ]

private theorem whole (bytes : Slice Std.U8) : ∃ s at_, server.digest.quoted_loop bytes server.digest.START ⟨0, by decide⟩ = .ok (s, at_) ∧
    at_.val = 64 * (bytes.val.length / 64) ∧ Stands s (after (nats bytes.val) (bytes.val.length / 64)) := by
  have cap := bytes.bound
  let body := fun z : server.digest.State × Std.Usize => server.digest.quoted_loop.body bytes z.1 z.2
  suffices ∀ k (s : server.digest.State) (i : Std.Usize) n, i.val = 64 * n → n + k = bytes.val.length / 64 → Stands s (after (nats bytes.val) n) →
      ∃ steps t j, steps ≤ k + 1 ∧ Runs body (s, i) steps (.ok (t, j)) ∧ j.val = 64 * (bytes.val.length / 64) ∧ Stands t (after (nats bytes.val) (bytes.val.length / 64)) by
    obtain ⟨steps, t, j, le, run, eq, st⟩ := this (bytes.val.length / 64) _ ⟨0, by decide⟩ 0 rfl (by omega) start
    exact ⟨t, j, run.iterate_eq (Nat.le_trans le (by change _ ≤ UScalarTy.Usize.size - 0; omega)), eq, st⟩
  intro k
  induction k with
  | zero =>
    intro s i n at_ last st
    let d : Std.Usize := ⟨bytes.val.length - i.val, by omega⟩
    have sub : Slice.len bytes - i = Result.ok d := UScalar.sub_eq_ok_iff.mpr (by rw [Slice.len_val]; dsimp only [d]; omega)
    have stop : ¬ d ≥ (⟨64, by decide⟩ : Std.Usize) := by change ¬ 64 ≤ d.val; dsimp only [d]; omega
    exact ⟨1, s, i, Nat.le_refl _, .done (by simp -implicitDefEqProofs only [body, server.digest.quoted_loop.body, sub, bind_ok, stop, ite_false]), by omega,
      by rwa [show n = bytes.val.length / 64 by omega] at st⟩
  | succ k ih =>
    intro s i n at_ left st
    let d : Std.Usize := ⟨bytes.val.length - i.val, by omega⟩
    have sub : Slice.len bytes - i = Result.ok d := UScalar.sub_eq_ok_iff.mpr (by rw [Slice.len_val]; dsimp only [d]; omega)
    have go : d ≥ (⟨64, by decide⟩ : Std.Usize) := by change 64 ≤ d.val; dsimp only [d]; omega
    let next : Std.Usize := ⟨i.val + 64, by omega⟩
    have inc : i + (⟨64, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    obtain ⟨s', run1, st'⟩ := compress_exact st bytes i (block (pad (nats bytes.val)) n) (by omega) (by
      intro t ht
      rw [block, pad, List.append_assoc, wordAt_append _ _ _ (by rw [List.length_map]; omega), at_])
    rw [← after_succ] at st'
    obtain ⟨steps, t, j, le, run, eq, st''⟩ := ih s' next (n + 1) (by dsimp only [next]; omega) (by omega) st'
    refine ⟨steps + 1, t, j, by omega, .cont ?_ run, eq, st''⟩
    simp -implicitDefEqProofs only [body, server.digest.quoted_loop.body, sub, go, ite_true, run1, inc, bind_ok]

theorem push_hex {x : Std.U64} {w : Word} (h : Fits x w) (out : alloc.vec.Vec Std.U8) (room : out.val.length + 8 < UScalarTy.Usize.size) :
    ∃ more, server.digest.push_hex out x = .ok more ∧ nats more.val = nats out.val ++ hex w := by
  obtain ⟨ds, run, eq⟩ := push_digits (alloc.vec.Vec.new _) x ⟨8, by decide⟩ ⟨16, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  have eq : nats ds.val = digits 16 8 w.toNat := by rw [eq, h]; rfl
  have few : ds.val.length = 8 := by have := congrArg List.length eq; simpa [nats, digits_length] using this
  have small : ∀ d ∈ ds.val, d.val < 16 := by
    intro d hd
    have : d.val ∈ digits 16 8 w.toNat := eq ▸ List.mem_map_of_mem hd
    obtain ⟨i, _, e⟩ := List.mem_map.mp this
    rw [← e]; exact Nat.mod_lt _ (by decide)
  let body := fun z : core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8 => server.digest.push_hex_loop.body z.1 z.2
  suffices ∀ (ds : List Std.U8) (out : alloc.vec.Vec Std.U8), (∀ d ∈ ds, d.val < 16) → out.val.length + ds.length < UScalarTy.Usize.size →
      ∃ more, Runs body (⟨ds⟩, out) (ds.length + 1) (.ok more) ∧ nats more.val = nats out.val ++ (nats ds).map hexDigit by
    obtain ⟨more, run', eq'⟩ := this ds.val out small (by omega)
    refine ⟨more, ?_, by rw [eq', eq]; rfl⟩
    have second : server.digest.push_hex_loop ⟨ds.val⟩ out = .ok more := run'.iterate_eq (Nat.le_refl _)
    simp -implicitDefEqProofs only [server.digest.push_hex, run, bind_ok]
    exact second
  intro ds
  induction ds with
  | nil => intro out _ _; exact ⟨out, .done (by simp only [body, server.digest.push_hex_loop.body, core.slice.iter.IteratorSliceIter.next_nil, bind_ok]), by simp [nats]⟩
  | cons d ds ih =>
    intro out small room
    have lt := small d (List.mem_cons_self ..)
    simp only [List.length_cons] at room
    obtain ⟨c, more, value, step_, push, grown⟩ : ∃ (c : Std.U8) (more : alloc.vec.Vec Std.U8), c.val = hexDigit d.val ∧
        ((d < (⟨10, by decide⟩ : Std.U8) ∧ (⟨48, by decide⟩ : Std.U8) + d = Result.ok c) ∨
          ¬ d < (⟨10, by decide⟩ : Std.U8) ∧ ∃ e, d - (⟨10, by decide⟩ : Std.U8) = Result.ok e ∧ (⟨97, by decide⟩ : Std.U8) + e = Result.ok c) ∧
        alloc.vec.Vec.push out c = .ok more ∧ more.val = out.val ++ [c] := by
      by_cases digit : d.val < 10
      · let c : Std.U8 := ⟨48 + d.val, by change _ < 256; omega⟩
        obtain ⟨more, push, grown⟩ := push_nat out c (by omega)
        exact ⟨c, more, by simp only [hexDigit, digit, ite_true, c], .inl ⟨digit, UScalar.add_eq_ok_iff.mpr rfl⟩, push, grown⟩
      · let c : Std.U8 := ⟨87 + d.val, by change _ < 256; omega⟩
        obtain ⟨more, push, grown⟩ := push_nat out c (by omega)
        exact ⟨c, more, by simp only [hexDigit, digit, ite_false, c], .inr ⟨digit, ⟨d.val - 10, by change _ < 256; omega⟩, UScalar.sub_eq_ok_iff.mpr (by change d.val - 10 + 10 = d.val; omega),
          UScalar.add_eq_ok_iff.mpr (by change 87 + d.val = 97 + (d.val - 10); omega)⟩, push, grown⟩
    obtain ⟨final, run, eq⟩ := ih more (fun x hx => small x (List.mem_cons_of_mem _ hx)) (by rw [grown]; simp only [List.length_append, List.length_singleton]; omega)
    refine ⟨final, .cont ?_ run, by rw [eq, grown]; simp [nats, value]⟩
    rcases step_ with ⟨yes, add⟩ | ⟨no, e, sub, add⟩
    · simp -implicitDefEqProofs only [body, server.digest.push_hex_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, yes, ite_true, add, push]
    · simp -implicitDefEqProofs only [body, server.digest.push_hex_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, no, ite_false, sub, add, push]

private theorem digit (n i : Nat) : 48 ≤ hexDigit (n / 16 ^ i % 16) ∧ hexDigit (n / 16 ^ i % 16) < 58 ∨
    97 ≤ hexDigit (n / 16 ^ i % 16) ∧ hexDigit (n / 16 ^ i % 16) < 103 := by
  have := Nat.mod_lt (n / 16 ^ i) (show 0 < 16 by decide)
  unfold hexDigit; split <;> omega

theorem hex_length (w : Word) : (hex w).length = 8 := by simp [hex, digits]

/-- A digest is lower-case hexadecimal digits between double quotes. -/
theorem plain (m : List Nat) : ∀ x ∈ quoted m, x = 34 ∨ 48 ≤ x ∧ x < 58 ∨ 97 ≤ x ∧ x < 103 := by
  intro x hx
  simp only [quoted, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | ⟨w, _, h⟩ | rfl
  · exact .inl rfl
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    exact .inr (digit ..)
  · exact .inl rfl

theorem ascii (m : List Nat) : ∀ x ∈ quoted m, x < 128 := fun x hx => by have := plain m x hx; omega

theorem nats_inj {a b : Bytes} (h : nats a = nats b) : a = b :=
  (List.map_inj_right fun _ _ => UScalar.val_inj).mp h

private theorem digit_inj {a b : Nat} (ha : a < 16) (hb : b < 16) (h : hexDigit a = hexDigit b) : a = b := by
  unfold hexDigit at h; split at h <;> split at h <;> omega

private theorem hex_inj {u w : Word} (h : hex u = hex w) : u = w := by
  have each : ∀ i < 8, u.toNat / 16 ^ i % 16 = w.toNat / 16 ^ i % 16 := fun i lt => by
    have at_ := congrArg (·[7 - i]?) h
    simp only [hex, digits, List.getElem?_map, List.getElem?_range (show 7 - i < 8 by omega), Option.map_some, Option.some.injEq] at at_
    rw [show 8 - 1 - (7 - i) = i by omega] at at_
    exact digit_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) at_
  have a := each 0 (by decide); have b := each 1 (by decide); have c := each 2 (by decide); have d := each 3 (by decide)
  have e := each 4 (by decide); have f := each 5 (by decide); have g := each 6 (by decide); have i := each 7 (by decide)
  have := u.isLt; have := w.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [Nat.reducePow] at *
  omega

/-- The spelling keeps the whole digest. -/
theorem quoted_inj {m n : List Nat} (h : quoted m = quoted n) : hash m = hash n := by
  have h := (List.append_inj_left' (List.cons.inj h).2 rfl)
  simp only [Hash.words, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  have cut {u w : Word} {xs ys : List Nat} (h : hex u ++ xs = hex w ++ ys) : u = w ∧ xs = ys :=
    have ⟨a, b⟩ := List.append_inj h (by simp only [hex_length]); ⟨hex_inj a, b⟩
  obtain ⟨a, h⟩ := cut h; obtain ⟨b, h⟩ := cut h; obtain ⟨c, h⟩ := cut h; obtain ⟨d, h⟩ := cut h
  obtain ⟨e, h⟩ := cut h; obtain ⟨f, h⟩ := cut h; obtain ⟨g, h⟩ := cut h
  exact Hash.ext a b c d e f g (hex_inj h)

theorem quoted_length (m : List Nat) : (quoted m).length = 66 := by
  simp [quoted, Hash.words, hex_length]

/-- `quoted` gives the SHA-256 digest of its bytes, for every message that the standard defines one for. -/
theorem exact (bytes : Slice Std.U8) (small : 8 * bytes.val.length < 18446744073709551616) :
    ∃ out : Str, server.digest.quoted bytes = .ok out ∧ nats out.bytes.val = quoted (nats bytes.val) := by
  have big := usize
  let m := nats bytes.val
  have len : m.length = bytes.val.length := List.length_map _
  obtain ⟨s0, at_, run0, here, st0⟩ := whole bytes
  obtain ⟨last, run1, tail⟩ := padded bytes at_ here small
  have size : last.val.length = (pad m).length - at_.val := by
    have := congrArg List.length tail; simpa [nats] using this
  have total := pad_length m
  rw [len] at total
  have reads (n : Nat) (start : Nat) (e : at_.val + start = 64 * n) (t : Nat) : wordAt (nats last.val) (start + 4 * t) = block (pad m) n t := by
    rw [tail, wordAt_drop, block, ← Nat.add_assoc, e]
  obtain ⟨s1, run2, st1⟩ := compress_exact st0 last.deref ⟨0, by decide⟩ (block (pad m) (bytes.val.length / 64)) (by change 0 + 64 ≤ last.val.length; omega)
    (fun t _ => reads _ 0 (by omega) t)
  rw [← after_succ] at st1
  have length : (alloc.vec.Vec.len last).val = last.val.length := alloc.vec.Vec.len_val last
  obtain ⟨s2, run3, st2⟩ : ∃ s2, ((alloc.vec.Vec.len last > (⟨64, by decide⟩ : Std.Usize) ∧ server.digest.compress s1 last.deref ⟨64, by decide⟩ = Result.ok s2) ∨
      (¬ alloc.vec.Vec.len last > (⟨64, by decide⟩ : Std.Usize) ∧ s2 = s1)) ∧
      Stands s2 (hash m) := by
    by_cases two : 64 < last.val.length
    · obtain ⟨s2, run, st⟩ := compress_exact st1 last.deref ⟨64, by decide⟩ (block (pad m) (bytes.val.length / 64 + 1)) (by change 64 + 64 ≤ last.val.length; omega)
        (fun t _ => reads _ 64 (by omega) t)
      rw [← after_succ] at st
      refine ⟨s2, .inl ⟨by change 64 < (alloc.vec.Vec.len last).val; omega, run⟩, ?_⟩
      rwa [show bytes.val.length / 64 + 1 + 1 = (pad m).length / 64 by omega] at st
    · refine ⟨s1, .inr ⟨by change ¬ 64 < (alloc.vec.Vec.len last).val; omega, rfl⟩, ?_⟩
      rwa [show bytes.val.length / 64 + 1 = (pad m).length / 64 by omega] at st1
  obtain ⟨o0, p0, e0⟩ := push_nat (alloc.vec.Vec.new _) (⟨34, by decide⟩ : Std.U8) (by decide)
  have n0 : nats o0.val = [34] := by rw [e0]; rfl
  have measure {o : alloc.vec.Vec Std.U8} {l : List Nat} (h : nats o.val = l) : o.val.length = l.length := by rw [← h, List.length_map]
  obtain ⟨o1, p1, e1⟩ := push_hex st2.a o0 (by rw [measure n0]; decide)
  rw [n0] at e1
  obtain ⟨o2, p2, e2⟩ := push_hex st2.b o1 (by rw [measure e1]; simp only [List.length_append, hex_length, List.length_singleton]; decide)
  rw [e1] at e2
  obtain ⟨o3, p3, e3⟩ := push_hex st2.c o2 (by rw [measure e2]; simp only [List.length_append, hex_length, List.length_singleton]; decide)
  rw [e2] at e3
  obtain ⟨o4, p4, e4⟩ := push_hex st2.d o3 (by rw [measure e3]; simp only [List.length_append, hex_length, List.length_singleton]; decide)
  rw [e3] at e4
  obtain ⟨o5, p5, e5⟩ := push_hex st2.e o4 (by rw [measure e4]; simp only [List.length_append, hex_length, List.length_singleton]; decide)
  rw [e4] at e5
  obtain ⟨o6, p6, e6⟩ := push_hex st2.f o5 (by rw [measure e5]; simp only [List.length_append, hex_length, List.length_singleton]; decide)
  rw [e5] at e6
  obtain ⟨o7, p7, e7⟩ := push_hex st2.g o6 (by rw [measure e6]; simp only [List.length_append, hex_length, List.length_singleton]; decide)
  rw [e6] at e7
  obtain ⟨o8, p8, e8⟩ := push_hex st2.h o7 (by rw [measure e7]; simp only [List.length_append, hex_length, List.length_singleton]; decide)
  rw [e7] at e8
  obtain ⟨o9, p9, e9⟩ := push_nat o8 (⟨34, by decide⟩ : Std.U8) (by rw [measure e8]; simp only [List.length_append, hex_length, List.length_singleton]; decide)
  have value : nats o9.val = quoted m := by
    rw [e9]
    simp only [nats, List.map_append] at e8 ⊢
    rw [e8]
    simp [quoted, Hash.words]
  have valid : Utf8Valid o9.val := Utf8Valid.of_ascii fun b hb => ascii m b.val (value ▸ List.mem_map_of_mem hb)
  refine ⟨⟨o9⟩, ?_, value⟩
  have read : alloc.string.String.from_utf8 o9 = Result.ok (.Ok ⟨o9⟩) := alloc.string.String.from_utf8_ok_iff.mpr ⟨rfl, valid⟩
  rcases run3 with ⟨yes, run3⟩ | ⟨no, rfl⟩
  · simp -implicitDefEqProofs only [server.digest.quoted, run0, run1, bind_ok, run2, yes, ite_true, run3, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, read]
  · simp -implicitDefEqProofs only [server.digest.quoted, run0, run1, bind_ok, run2, no, ite_false, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, read]

end AuthzProof.Sha256
#print axioms AuthzProof.Sha256.exact
