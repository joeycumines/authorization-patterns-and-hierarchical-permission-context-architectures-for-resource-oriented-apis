module
public import AuthzProof.JsonText
public import AuthzProof.JsonLex

/-! Exact byte-level contracts for the named tokens and Unicode escapes. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.JsonRules
open Triple JsonText

private def Agrees (bytes lit : Bytes) (start i : Nat) : Prop :=
  ∀ k, k < i → bytes[start + k]? = lit[k]?

private theorem agrees_prefix {bytes lit : Bytes} {start : Nat} :
    Agrees bytes lit start lit.length ↔ lit <+: bytes.drop start := by
  rw [List.prefix_iff_eq_take]
  constructor
  · intro h
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_take]
    split
    · rw [List.getElem?_drop, h _ (by assumption)]
    · exact List.getElem?_eq_none (by omega)
  · intro h k hk
    have e := congrArg (fun xs : Bytes => xs[k]?) h
    simpa [List.getElem?_take, List.getElem?_drop, hk] using e.symm

private theorem prefix_fits {bytes lit : Bytes} {start : Nat} (within : start ≤ bytes.length)
    (h : lit <+: bytes.drop start) : start + lit.length ≤ bytes.length := by
  have := h.length_le
  simp only [List.length_drop] at this
  omega

private theorem literal_diff {bytes lit : Bytes} {start k : Nat} {b c : Std.U8}
    (head : bytes[start + k]? = some b) (letter : lit[k]? = some c) (inside : k < lit.length)
    (different : b ≠ c) : ¬lit <+: bytes.drop start := by
  intro proof
  have same := agrees_prefix.mpr proof k inside
  rw [head, letter, Option.some.injEq] at same
  exact different same

theorem literal_exact (bytes : Slice Std.U8) (start : Std.Usize) (lit : Slice Std.U8) :
    ⦃⌜Short bytes ∧ start.val ≤ bytes.val.length ∧ lit.val.length ≤ 8⌝⦄
    json.match_literal bytes start lit
    ⦃⇓ r => ⌜r = true ↔ lit.val <+: bytes.val.drop start.val⌝⦄ := by
  refine total_iff.mpr fun pre => total (P := True) ?_ trivial
  unfold json.match_literal
  by_cases room : start.val + lit.val.length ≤ bytes.val.length
  · have walk := loop_total (body := fun i => json.match_literal_loop.body bytes start lit i)
      (fun i => i.val ≤ lit.val.length ∧ Agrees bytes.val lit.val start.val i.val)
      (fun i => lit.val.length - i.val)
      (fun r => r = true ↔ lit.val <+: bytes.val.drop start.val)
      (by
        intro i inv
        unfold json.match_literal_loop.body
        mvcgen
        all_goals try solve | grind
        · simp only [Bool.false_eq_true, false_iff]
          intro pref
          have same := agrees_prefix.mpr pref i.val (by grind)
          rw [← ‹_ = start.val + i.val›] at same
          exact (bne_iff_ne.mp (by assumption)) (by grind)
        · refine ⟨⟨by grind, ?_⟩, by grind⟩
          intro k hk
          by_cases h : k < i.val
          · exact inv.2 _ h
          · have : k = i.val := by grind
            subst k
            rw [← ‹_ = start.val + i.val›]
            have equal := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr (by assumption))
            grind
        · refine ⟨fun _ => agrees_prefix.mp ?_, fun _ => trivial⟩
          have : i.val = lit.val.length := by grind
          simpa [← this] using inv.2)
      ⟨0, by decide⟩ ⟨Nat.zero_le _, by simp [Agrees]⟩
      (by simp only [LoopBound.steps]; grind)
    unfold json.match_literal_loop
    mvcgen [walk] <;> grind
  · mvcgen
    all_goals first
      | exact fun h => room (prefix_fits pre.2.1 h)
      | grind

private def HexResult (b : Std.U8) (o : Option Std.U32) : Prop :=
  match o with
  | none => ∀ n, ¬ Hex b n
  | some n => n.val < 16 ∧ ∀ m, Hex b m ↔ m = n.val

private theorem hex_digit_exact (b : Std.U8) :
    ⦃⌜True⌝⦄ json.hex_digit b ⦃⇓ o => ⌜HexResult b o⌝⦄ := by
  unfold json.hex_digit
  mvcgen <;> (try simp only [HexResult, Hex, UScalar.cast_val]) <;> grind [u8_size, u32_size]

private def HexAt (l : Bytes) (i n : Nat) : Prop :=
  ∃ b, l[i]? = some b ∧ Hex b n

private def Quad (l : Bytes) (i n : Nat) : Prop :=
  ∃ a b c d, HexAt l i a ∧ HexAt l (i + 1) b ∧ HexAt l (i + 2) c ∧ HexAt l (i + 3) d ∧
    n = a * 4096 + b * 256 + c * 16 + d

private theorem quad_at {l : Bytes} {i n : Nat} :
    Quad l i n ↔ Hex4 (l.drop i) n (l.drop (i + 4)) := by
  constructor
  · rintro ⟨a,b,c,d,⟨p,hp,pa⟩,⟨q,hq,qb⟩,⟨r,hr,rc⟩,⟨s,hs,sd⟩, hn⟩
    exact ⟨p,q,r,s,a,b,c,d,by
      rw [cons_at hp, cons_at hq, cons_at (i := i + 2) hr, cons_at (i := i + 3) hs],pa,qb,rc,sd,hn⟩
  · rintro ⟨p,q,r,s,a,b,c,d,h,pa,qb,rc,sd,hn⟩
    have idx (off : Nat) : (l.drop i)[off]? = l[i + off]? := by simp [List.getElem?_drop]
    exact ⟨a,b,c,d,⟨p, by rw [← Nat.add_zero i, ← idx, h]; rfl, pa⟩,
      ⟨q, by rw [← idx, h]; rfl, qb⟩, ⟨r, by rw [← idx, h]; rfl, rc⟩,
      ⟨s, by rw [← idx, h]; rfl, sd⟩, hn⟩

private theorem quad_fits {l : Bytes} {i n : Nat} (h : Quad l i n) : i + 4 ≤ l.length := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, atD, _⟩, _⟩ := h
  have := (List.getElem?_eq_some_iff.mp atD).1
  omega

private theorem digit_at {l : Bytes} {i : Nat} {b : Std.U8} {v : Std.U32}
    (hb : l[i]? = some b) (h : HexResult b (some v)) (n : Nat) :
    HexAt l i n ↔ n = v.val := by
  unfold HexAt
  simp only [hb, Option.some.injEq, exists_eq_left']
  exact h.2 n

private theorem miss_at {l : Bytes} {i : Nat} {b : Std.U8}
    (hb : l[i]? = some b) (h : HexResult b none) (n : Nat) : ¬ HexAt l i n :=
  fun ⟨c, hc, d⟩ => h n (by cases hb.symm.trans hc; exact d)

private theorem digit_in_quad {l : Bytes} {actual i : Nat} {b : Std.U8} {v : Std.U32}
    (eq : actual = i) (hb : l[actual]? = some b) (h : HexResult b (some v)) (n : Nat) :
    HexAt l i n ↔ n = v.val :=
  eq ▸ digit_at hb h n

private def QuadResult (l : Bytes) (i : Nat) (res : core.result.Result Std.U32 json.Error) : Prop :=
  match res with
  | .Ok n => i + 4 ≤ l.length ∧ n.val < 65536 ∧ ∀ m, Quad l i m ↔ m = n.val
  | .Err _ => ∀ m, ¬ Quad l i m

private theorem hex4_quad (bytes : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜Short bytes ∧ start.val ≤ bytes.val.length⌝⦄ json.hex4 bytes start
    ⦃⇓ r => ⌜QuadResult bytes.val start.val r⌝⦄ := by
  unfold json.hex4
  mvcgen [-JsonText.hex_digit_spec, hex_digit_exact]
  all_goals try solve | grind [u32_size, HexResult]
  all_goals solve
    | (intro n h; have := quad_fits h; grind)
    | (intro n h; obtain ⟨_,_,_,_,ha,hb,hc,hd,_⟩ := h
       have bad := ‹HexResult _ none›
       first
       | exact miss_at (by grind) bad _ ha
       | exact miss_at (by grind) bad _ hb
       | exact miss_at (by grind) bad _ hc
       | exact miss_at (by grind) bad _ hd)
    | (refine ⟨by grind, by grind [HexResult], fun m => ?_⟩
       rename_i _ _ _ x atX _ _ _ hx j ej y atY _ _ _ hy k ek z atZ _ _ _ hz p ep w atW _ _ _ hw _ _ _ _ _ _ _ _ _ _ _ _
       unfold Quad
       simp only [digit_at atX hx, digit_in_quad ej atY hy, digit_in_quad ek atZ hz, digit_in_quad ep atW hw]
       constructor
       · rintro ⟨a, b, c, d, ha, hb, hc, hd, eq⟩; omega
       · intro eq; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, by omega⟩)

/-- `hex4` recognizes exactly four hexadecimal digits at the cursor. -/
theorem hex4_exact (bytes : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜Short bytes ∧ start.val ≤ bytes.val.length⌝⦄ json.hex4 bytes start
    ⦃⇓ r => ⌜match r with
      | .Ok n => start.val + 4 ≤ bytes.val.length ∧ n.val < 65536 ∧
          ∀ m, Hex4 (bytes.val.drop start.val) m (bytes.val.drop (start.val + 4)) ↔ m = n.val
      | .Err _ => ∀ m, ¬ Hex4 (bytes.val.drop start.val) m (bytes.val.drop (start.val + 4))⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  obtain ⟨r, eq, rule⟩ := total (hex4_quad bytes start) pre
  exact ⟨r, eq, by cases r <;> simpa [QuadResult, quad_at] using rule⟩

theorem push_utf8_exact (out : alloc.vec.Vec Std.U8) (code : Std.U32) :
    ⦃⌜out.val.length + 4 < UScalarTy.Usize.size ∧ code.val < 2097152⌝⦄ json.push_utf8 out code
    ⦃⇓ r => ⌜r.val.map UScalar.val = out.val.map UScalar.val ++ utf8 code.val⌝⦄ := by
  unfold json.push_utf8
  mvcgen
  all_goals try solve | grind [u32_size]
  all_goals
    intro eq
    simp_all only [List.map_append, List.map_cons, List.map_nil, UScalar.cast_val, u8_size]
    simp only [utf8]
    split <;> (try split) <;> (try split)
    all_goals first
      | solve | grind
      | (repeat' rw [List.append_assoc]
         apply congrArg (List.map UScalar.val out.val ++ ·)
         simp only [List.cons_append, List.nil_append, List.cons.injEq]
         repeat' apply And.intro
         all_goals first | exact trivial | exact Nat.mod_eq_of_lt (by omega))

end AuthzProof.JsonRules
