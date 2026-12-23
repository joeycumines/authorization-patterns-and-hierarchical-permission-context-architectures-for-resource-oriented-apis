module
public import AuthzProof.JsonDecimal

/-! The bytes that a base64 text denotes. Either alphabet of RFC 4648 is read, never a mix of the two,
    and padding is either absent or exact. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonBase64
open Triple JsonDigits
open JsonRules (Bytes)

/-- The six bits a character stands for, in either alphabet. -/
def sextet (b : Std.U8) : Option Nat :=
  if 65 ≤ b.val ∧ b.val ≤ 90 then some (b.val - 65)
  else if 97 ≤ b.val ∧ b.val ≤ 122 then some (b.val - 97 + 26)
  else if 48 ≤ b.val ∧ b.val ≤ 57 then some (b.val - 48 + 52)
  else if b.val = 43 ∨ b.val = 45 then some 62
  else if b.val = 47 ∨ b.val = 95 then some 63
  else none

/-- The text before its padding. -/
def unpadded (l : Bytes) : Bytes := (l.reverse.dropWhile (fun b => b.val == 61)).reverse

/-- Characters found only in the standard alphabet, and only in the URL-safe one. -/
def Standard (l : Bytes) : Prop := ∃ b ∈ l, b.val = 43 ∨ b.val = 47
def UrlSafe (l : Bytes) : Prop := ∃ b ∈ l, b.val = 45 ∨ b.val = 95

structure WellFormed (l : Bytes) : Prop where
  whole : (unpadded l).length % 4 ≠ 1
  padding : (unpadded l).length = l.length ∨ (l.length ≤ (unpadded l).length + 2 ∧ l.length % 4 = 0)
  alphabet : ∀ b ∈ unpadded l, sextet b ≠ none
  unmixed : ¬ (Standard (unpadded l) ∧ UrlSafe (unpadded l))

/-- Four sextets make three bytes; a short last group drops its unused bits. -/
def regroup : List Nat → List Nat
  | a :: b :: c :: d :: rest =>
      (a * 4 + b / 16) :: (b % 16 * 16 + c / 4) :: (c % 4 * 64 + d) :: regroup rest
  | [a, b, c] => [a * 4 + b / 16, b % 16 * 16 + c / 4]
  | [a, b] => [a * 4 + b / 16]
  | _ => []

def decoded (l : Bytes) : List Nat := regroup ((unpadded l).filterMap sextet)

inductive Base64 (l : Bytes) : core.result.Result (alloc.vec.Vec Std.U8) wire.DecodeError → Prop
  | bytes {out : alloc.vec.Vec Std.U8} (good : WellFormed l) (fits : (decoded l).length ≤ 4194304)
      (same : out.val.map UScalar.val = decoded l) : Base64 l (.Ok out)
  | tooLarge (good : WellFormed l) (over : 4194304 < (decoded l).length) : Base64 l (.Err .TooLarge)
  | malformed (bad : ¬ WellFormed l) : Base64 l (.Err .Malformed)

theorem Base64.unique {l a b} (h : Base64 l a) (h' : Base64 l b) : a = b := by
  have inj {x y : alloc.vec.Vec Std.U8} (e : x.val.map UScalar.val = y.val.map UScalar.val) : x = y :=
    Slice.val_inj (List.map_inj_right (fun _ _ => UScalar.val_inj) |>.mp e)
  cases h <;> cases h' <;> first
    | rfl
    | contradiction
    | omega
    | (rename_i same _ _ _ same'; exact congrArg _ (inj (same.trans same'.symm)))

/-! ## The loops -/

theorem unpadded_push (l : Bytes) (x : Std.U8) :
    unpadded (l ++ [x]) = if x.val = 61 then unpadded l else l ++ [x] := by
  unfold unpadded
  rw [List.reverse_append]
  by_cases h : x.val = 61 <;> simp [h]

theorem take_push {l : Bytes} {i : Nat} {x} (h : l[i]? = some x) : l.take (i + 1) = l.take i ++ [x] := by
  rw [List.take_add_one, h]; rfl

theorem padding_exact (input : Slice Std.U8) (len : Std.Usize) :
    ⦃⌜input.val.length < 2 ^ 40 ∧ len.val = input.val.length⌝⦄
    request.json.decode_base64_loop0 input len ⟨0, by decide⟩
    ⦃⇓ r => ⌜input.val.take r.1.val = unpadded input.val ∧ r.1.val + r.2.val = input.val.length⌝⦄ := by
  refine total_iff.mpr fun ⟨short, eq⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun (s : Std.Usize × Std.Usize) =>
      request.json.decode_base64_loop0.body input s.1 s.2)
    (fun s => s.1.val + s.2.val = input.val.length ∧ unpadded (input.val.take s.1.val) = unpadded input.val)
    (fun s => s.1.val) _
    (by
      rintro ⟨i, pad⟩ ⟨total, same⟩
      dsimp only at *
      have back (x : Std.U8) (pos : 0 < i.val) (h : input.val[i.val - 1]? = some x) :
          input.val.take i.val = input.val.take (i.val - 1) ++ [x] := by
        have := take_push h; rwa [Nat.sub_add_cancel pos] at this
      have yes (x : Std.U8) (pos : 0 < i.val) (h : input.val[i.val - 1]? = some x) (e : x.val = 61) :
          unpadded (input.val.take (i.val - 1)) = unpadded input.val := by
        rw [← same, back x pos h, unpadded_push, ite_eq_left e]
      have no (x : Std.U8) (pos : 0 < i.val) (h : input.val[i.val - 1]? = some x) (e : x.val ≠ 61) :
          input.val.take i.val = unpadded input.val := by
        rw [← same, back x pos h, unpadded_push, ite_eq_right e]
      have none (h : i.val = 0) : input.val.take i.val = unpadded input.val := by
        rw [← same, h]; rfl
      unfold request.json.decode_base64_loop0.body
      mvcgen <;> (try simp only [Primitives.uscalar_eq_iff] at *) <;> grind)
    (len, ⟨0, by decide⟩) (by simp [eq]) (by simp only [LoopBound.steps]; grind)

/-- How the digit reader names the alphabet of a character. -/
def alphabetOf (b : Std.U8) : Nat := if b.val = 43 ∨ b.val = 47 then 1 else if b.val = 45 ∨ b.val = 95 then 2 else 0

/-- A character's bits, and the alphabet it belongs to. -/
def Reads (b : Std.U8) (r : Option (Std.U8 × Std.U8)) : Prop :=
  r.map (·.1.val) = sextet b ∧ ∀ p, r = some p → p.2.val = alphabetOf b ∧ p.1.val < 64

private theorem unlike {k : Std.U8} {n : Nat} :
    (∀ bound : n < UScalarTy.U8.size, k = ⟨n, bound⟩ → False) ↔ k.val ≠ n :=
  ⟨fun h same => h (same ▸ k.bound) (UScalar.val_inj same), fun h _ same => h (congrArg UScalar.val same)⟩

theorem character_exact (b : Std.U8) : ⦃⌜True⌝⦄ request.json.b64_val b
    ⦃⇓ r => ⌜Reads b r⌝⦄ := by
  unfold request.json.b64_val Reads sextet alphabetOf
  mvcgen <;> (try simp only [Option.map]) <;> (try simp only [unlike] at *) <;> grind

theorem drop_read {l : List Nat} {i x} (h : l[i]? = some x) : l.drop i = x :: l.drop (i + 1) := by
  obtain ⟨valid, h⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons valid, h]

theorem regroup_step {l : List Nat} {j : Nat} {a b c d : Nat} (ha : l[j]? = some a) (hb : l[j + 1]? = some b)
    (hc : l[j + 2]? = some c) (hd : l[j + 3]? = some d) :
    regroup (l.drop j) =
      [a * 4 + b / 16, b % 16 * 16 + c / 4, c % 4 * 64 + d] ++ regroup (l.drop (j + 4)) := by
  rw [drop_read ha, drop_read hb, drop_read hc, drop_read hd]
  rfl

abbrev Values (l : alloc.vec.Vec Std.U8) : List Nat := l.val.map UScalar.val

theorem groups_exact (vals : alloc.vec.Vec Std.U8) (short : vals.val.length < 2 ^ 40)
    (all : Sextets vals.val) (body) (same : body = request.json.decode_base64_loop1_loop0.body vals) :
    ⦃⌜True⌝⦄ loop (fun (s : alloc.vec.Vec Std.U8 × Std.Usize) => body s.1 s.2)
      (alloc.vec.Vec.new Std.U8, (⟨0, by decide⟩ : Std.Usize))
    ⦃⇓ r => ⌜r.2.val ≤ vals.val.length ∧ vals.val.length < r.2.val + 4 ∧ r.1.val.length ≤ r.2.val ∧
      Values r.1 ++ regroup ((Values vals).drop r.2.val) = regroup (Values vals)⌝⦄ := by
  subst same
  have sextet : ∀ (i : Nat) x, vals.val[i]? = some x → x.val < 64 := fun _ _ => all.at
  exact loop_total
    (fun (s : alloc.vec.Vec Std.U8 × Std.Usize) => s.2.val ≤ vals.val.length ∧ s.1.val.length ≤ s.2.val ∧
      Values s.1 ++ regroup ((Values vals).drop s.2.val) = regroup (Values vals))
    (fun s => vals.val.length - s.2.val) _
    (by
      rintro ⟨out, j⟩ ⟨inside, few, so⟩
      have step (a b c d : Std.U8) (k l m : Std.Usize) (hk : k.val = j.val + 1) (hl : l.val = j.val + 2)
          (hm : m.val = j.val + 3) (ha : vals.val[j.val]? = some a) (hb : vals.val[k.val]? = some b)
          (hc : vals.val[l.val]? = some c) (hd : vals.val[m.val]? = some d) :
          regroup ((Values vals).drop j.val) = [a.val * 4 + b.val / 16, b.val % 16 * 16 + c.val / 4,
            c.val % 4 * 64 + d.val] ++ regroup ((Values vals).drop (j.val + 4)) :=
        regroup_step (by simp [ha]) (by simp [← hk, hb]) (by simp [← hl, hc]) (by simp [← hm, hd])
      dsimp only at *
      unfold request.json.decode_base64_loop1_loop0.body
      mvcgen
      all_goals try (clear step so; grind)
      · have e := step _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption)
        refine ⟨⟨by clear step so; grind, by clear step so; grind, ?_⟩, by clear step so; grind⟩
        rw [← so, e]
        clear e step so
        simp only [Values, *]
        simp [*]
      · exact ⟨inside, by clear step so; grind, few, so⟩)
    (alloc.vec.Vec.new Std.U8, ⟨0, by decide⟩) (by simp [Values]) (by simp only [LoopBound.steps]; grind)

theorem groups1 (vals : alloc.vec.Vec Std.U8) :
    ⦃⌜vals.val.length < 2 ^ 40 ∧ Sextets vals.val⌝⦄
    request.json.decode_base64_loop1_loop0 vals (alloc.vec.Vec.new Std.U8) ⟨0, by decide⟩
    ⦃⇓ r => ⌜r.2.val ≤ vals.val.length ∧ vals.val.length < r.2.val + 4 ∧ r.1.val.length ≤ r.2.val ∧
      Values r.1 ++ regroup ((Values vals).drop r.2.val) = regroup (Values vals)⌝⦄ :=
  total_iff.mpr fun h => total (groups_exact vals h.1 h.2 _ rfl) trivial

theorem regroup_two {l : List Nat} {j a b : Nat} (len : l.length = j + 2) (ha : l[j]? = some a)
    (hb : l[j + 1]? = some b) : regroup (l.drop j) = [a * 4 + b / 16] := by
  rw [drop_read ha, drop_read hb, List.drop_eq_nil_iff.mpr (by omega)]; rfl

theorem regroup_three {l : List Nat} {j a b c : Nat} (len : l.length = j + 3) (ha : l[j]? = some a)
    (hb : l[j + 1]? = some b) (hc : l[j + 2]? = some c) :
    regroup (l.drop j) = [a * 4 + b / 16, b % 16 * 16 + c / 4] := by
  rw [drop_read ha, drop_read hb, drop_read hc, List.drop_eq_nil_iff.mpr (by omega)]; rfl

theorem regroup_less {l : List Nat} {j : Nat} (len : l.length ≤ j + 1) : regroup (l.drop j) = [] := by
  have : (l.drop j).length ≤ 1 := by simp; omega
  match h : l.drop j with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rw [h] at this; simp at this

/-- Characters that may stand together. -/
def Readable (l : Bytes) : Prop := (∀ b ∈ l, sextet b ≠ none) ∧ ¬ (Standard l ∧ UrlSafe l)

theorem Readable.prefix {a b : Bytes} (h : Readable (a ++ b)) : Readable a :=
  ⟨fun x m => h.1 x (by simp [m]), fun ⟨⟨x, m, p⟩, ⟨y, n, q⟩⟩ => h.2 ⟨⟨x, by simp [m], p⟩, ⟨y, by simp [n], q⟩⟩⟩

/-- What reading some characters leaves behind. -/
structure Seen (l : Bytes) (standard url : Bool) (vals : alloc.vec.Vec Std.U8) : Prop where
  length : vals.val.length = l.length
  all : Sextets vals.val
  values : Values vals = l.filterMap sextet
  good : Readable l
  standard : standard = true ↔ Standard l
  url : url = true ↔ UrlSafe l

theorem Seen.push {l s u vals} (h : Seen l s u vals) {x : Std.U8} {p : Std.U8 × Std.U8} {s' u' : Bool}
    {vals' : alloc.vec.Vec Std.U8}
    (read : (some p).map (·.1.val) = sextet x) (kind : p.2.val = alphabetOf x) (small : p.1.val < 64)
    (hs : s' = true ↔ s = true ∨ p.2.val = 1) (hu : u' = true ↔ u = true ∨ p.2.val = 2)
    (pushed : vals'.val = vals.val ++ [p.1]) :
    (¬ (s' = true ∧ u' = true) → Seen (l ++ [x]) s' u' vals') ∧
    ((s' = true ∧ u' = true) → ¬ Readable (l ++ [x])) := by
  have st : Standard (l ++ [x]) ↔ Standard l ∨ (x.val = 43 ∨ x.val = 47) := by
    simp [Standard, or_and_right, exists_or]
  have ur : UrlSafe (l ++ [x]) ↔ UrlSafe l ∨ (x.val = 45 ∨ x.val = 95) := by
    simp [UrlSafe, or_and_right, exists_or]
  have one : p.2.val = 1 ↔ (x.val = 43 ∨ x.val = 47) := by rw [kind]; unfold alphabetOf; grind
  have two : p.2.val = 2 ↔ (x.val = 45 ∨ x.val = 95) := by rw [kind]; unfold alphabetOf; grind
  have hs' : s' = true ↔ Standard (l ++ [x]) := by rw [hs, st, one, h.standard]
  have hu' : u' = true ↔ UrlSafe (l ++ [x]) := by rw [hu, ur, two, h.url]
  refine ⟨fun apart => ⟨by simp [pushed, h.length], pushed ▸ h.all.push small, ?_, ⟨?_, ?_⟩, hs', hu'⟩, ?_⟩
  · have := h.values
    simp only [Values] at *
    rw [pushed, List.map_append, List.filterMap_append, this]
    simp only [Option.map] at read
    simp [← read]
  · intro b m
    rcases List.mem_append.mp m with m | m
    · exact h.good.1 b m
    · cases List.mem_singleton.mp m; rw [← read]; simp
  · rwa [← hs', ← hu']
  · intro both good
    exact good.2 ⟨hs'.mp both.1, hu'.mp both.2⟩

/-- What the characters before the padding give. -/
inductive Characters (l : Bytes) : core.result.Result (alloc.vec.Vec Std.U8) wire.DecodeError → Prop
  | bytes {out : alloc.vec.Vec Std.U8} (good : Readable l)
      (fits : (regroup (l.filterMap sextet)).length ≤ 4194304)
      (same : Values out = regroup (l.filterMap sextet)) : Characters l (.Ok out)
  | tooLarge (good : Readable l) (over : 4194304 < (regroup (l.filterMap sextet)).length) :
      Characters l (.Err .TooLarge)
  | malformed (bad : ¬ Readable l) : Characters l (.Err .Malformed)

theorem Characters.of {l : Bytes} {out : alloc.vec.Vec Std.U8} (good : Readable l)
    (same : Values out = regroup (l.filterMap sextet)) :
    (out.val.length ≤ 4194304 → Characters l (.Ok out)) ∧
    (4194304 < out.val.length → Characters l (.Err .TooLarge)) := by
  have : out.val.length = (regroup (l.filterMap sextet)).length := by rw [← same]; simp [Values]
  exact ⟨fun h => .bytes good (this ▸ h) same, fun h => .tooLarge good (this ▸ h)⟩

set_option maxHeartbeats 4000000 in
theorem characters_exact (input : Slice Std.U8) (len : Std.Usize) (short : input.val.length < 2 ^ 40)
    (le : len.val ≤ input.val.length) (body)
    (same : body = request.json.decode_base64_loop1.body input len) :
    ⦃⌜True⌝⦄ loop (fun (s : Bool × Bool × alloc.vec.Vec Std.U8 × Std.Usize) =>
        body s.1 s.2.1 s.2.2.1 s.2.2.2) (false, false, alloc.vec.Vec.new Std.U8, (⟨0, by decide⟩ : Std.Usize))
    ⦃⇓ r => ⌜Characters (input.val.take len.val) r⌝⦄ := by
  subst same
  refine loop_total
    (fun (s : Bool × Bool × alloc.vec.Vec Std.U8 × Std.Usize) => s.2.2.2.val ≤ len.val ∧
      Seen (input.val.take s.2.2.2.val) s.1 s.2.1 s.2.2.1)
    (fun s => len.val - s.2.2.2.val) _ ?_ (false, false, alloc.vec.Vec.new Std.U8, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, by simp, by simp [Sextets], by simp [Values], by simp [Readable, Standard],
      by simp [Standard], by simp [UrlSafe]⟩ (by simp only [LoopBound.steps]; grind)
  rintro ⟨std, url, vals, i⟩ ⟨inside, seen⟩
  dsimp only at inside seen
  have size : vals.val.length = i.val := by rw [seen.length]; simp; omega
  have goesOn {x} (h : input.val[i.val]? = some x) (lt : i.val < len.val) :
      ∃ rest, input.val.take len.val = (input.val.take i.val ++ [x]) ++ rest := by
    refine ⟨(input.val.take len.val).drop (i.val + 1), ?_⟩
    rw [← take_push h]
    have := List.take_append_drop (i.val + 1) (input.val.take len.val)
    rwa [List.take_take, Nat.min_eq_left (by omega), eq_comm] at this
  have digit : ∀ (i : Nat) x, vals.val[i]? = some x → x.val < 64 := fun _ _ => seen.all.at
  have unreadable {x} (h : input.val[i.val]? = some x) (lt : i < len)
      (bad : ¬ Readable (input.val.take i.val ++ [x])) :
      Characters (input.val.take len.val) (.Err .Malformed) := by
    obtain ⟨rest, split⟩ := goesOn h lt
    exact .malformed fun good => bad (split ▸ good).prefix
  have unknown {x} (h : input.val[i.val]? = some x) (lt : i < len)
      (read : Reads x none) :
      Characters (input.val.take len.val) (.Err .Malformed) :=
    unreadable h lt fun good => good.1 x (by simp) (by rw [← read.1]; rfl)
  have mixed {x p} {s' u' : Bool} (h : input.val[i.val]? = some x)
      (lt : i < len) (read : Reads x (some p))
      (hs : s' = true ↔ std = true ∨ p.2.val = 1) (hu : u' = true ↔ url = true ∨ p.2.val = 2)
      (s1 : s' = true) (u1 : u' = true) : Characters (input.val.take len.val) (.Err .Malformed) := by
    have room : vals.val.length + 1 < UScalarTy.Usize.size := by grind
    exact unreadable h lt ((seen.push (vals' := ⟨vals.val ++ [p.1], by simpa using room⟩) read.1
      (read.2 p rfl).1 (read.2 p rfl).2 hs hu rfl).2 ⟨s1, u1⟩)
  have more {x p} {s' u' : Bool} {vals' : alloc.vec.Vec Std.U8} {n : Std.Usize}
      (h : input.val[i.val]? = some x) (lt : i < len) (read : Reads x (some p))
      (pushed : vals'.val = vals.val ++ [p.1]) (next : n.val = i.val + 1)
      (hs : s' = true ↔ std = true ∨ p.2.val = 1) (hu : u' = true ↔ url = true ∨ p.2.val = 2)
      (apart : ¬ (s' = true ∧ u' = true)) :
      (n.val ≤ len.val ∧ Seen (input.val.take n.val) s' u' vals') ∧ len.val - n.val < len.val - i.val := by
    have : i.val < len.val := lt
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [next, take_push h]
    exact (seen.push read.1 (read.2 p rfl).1 (read.2 p rfl).2 hs hu pushed).1 apart
  let Grouped (g : alloc.vec.Vec Std.U8 × Std.Usize) : Prop :=
    g.2.val ≤ vals.val.length ∧ vals.val.length < g.2.val + 4 ∧ g.1.val.length ≤ g.2.val ∧
      Values g.1 ++ regroup ((Values vals).drop g.2.val) = regroup (Values vals)
  let Ends (out : alloc.vec.Vec Std.U8) : Prop :=
    (¬ out.len > ⟨4194304, by decide⟩ → Characters (input.val.take len.val) (.Ok out)) ∧
    (out.len > ⟨4194304, by decide⟩ → Characters (input.val.take len.val) (.Err .TooLarge))
  have ended {out : alloc.vec.Vec Std.U8} {g : alloc.vec.Vec Std.U8 × Std.Usize} {tail : List Nat}
      (stop : ¬ i < len) (grouped : Grouped g) (last : regroup ((Values vals).drop g.2.val) = tail)
      (made : Values out = Values g.1 ++ tail) : Ends out := by
    have : len.val = i.val := by have : ¬ i.val < len.val := stop; omega
    have both := Characters.of (out := out) seen.good (by rw [made, ← last, grouped.2.2.2, seen.values])
    rw [← this] at both
    refine ⟨fun h => both.1 ?_, fun h => both.2 ?_⟩
    · have : ¬ 4194304 < out.len.val := h
      simpa using this
    · have : 4194304 < out.len.val := h
      simpa using this
  have endTwo {out : alloc.vec.Vec Std.U8} {g : alloc.vec.Vec Std.U8 × Std.Usize} {r k : Std.Usize}
      {a b x y z : Std.U8} (stop : ¬ i < len) (grouped : Grouped g) (rem : r.val = vals.len.val - g.2.val)
      (is : r.val = 2) (ha : vals.val[g.2.val]? = some a) (hk : k.val = g.2.val + 1)
      (hb : vals.val[k.val]? = some b) (hx : x.val = a.val * 4) (hy : y.val = b.val / 16)
      (hz : z.val = x.val + y.val) (made : out.val = g.1.val ++ [z]) : Ends out := by
    have size : vals.val.length = g.2.val + 2 := by simp at rem; omega
    exact ended stop grouped (regroup_two (a := a.val) (b := b.val) (by simpa using size) (by simp [ha]) (by simp [← hk, hb]))
      (by simp [Values, made, hz, hx, hy])
  have endThree {out mid : alloc.vec.Vec Std.U8} {g : alloc.vec.Vec Std.U8 × Std.Usize} {r k l : Std.Usize}
      {a b c x y z u v w q : Std.U8} (stop : ¬ i < len) (grouped : Grouped g)
      (rem : r.val = vals.len.val - g.2.val) (is : r.val = 3) (ha : vals.val[g.2.val]? = some a)
      (hk : k.val = g.2.val + 1) (hb : vals.val[k.val]? = some b) (hl : l.val = g.2.val + 2)
      (hc : vals.val[l.val]? = some c) (hx : x.val = a.val * 4) (hy : y.val = b.val / 16)
      (hz : z.val = x.val + y.val) (first : mid.val = g.1.val ++ [z]) (hu : u.val = b.val % 16)
      (hv : v.val = u.val * 16) (hw : w.val = c.val / 4) (hq : q.val = v.val + w.val)
      (made : out.val = mid.val ++ [q]) : Ends out := by
    have size : vals.val.length = g.2.val + 3 := by simp at rem; omega
    exact ended stop grouped (regroup_three (a := a.val) (b := b.val) (c := c.val) (by simpa using size) (by simp [ha]) (by simp [← hk, hb])
      (by simp [← hl, hc])) (by simp [Values, made, first, hz, hx, hy, hq, hv, hu, hw])
  have endLess {g : alloc.vec.Vec Std.U8 × Std.Usize} {r : Std.Usize} (stop : ¬ i < len) (grouped : Grouped g)
      (rem : r.val = vals.len.val - g.2.val) (no2 : ¬ r.val = 2) (no3 : ¬ r.val = 3) : Ends g.1 := by
    have := grouped.2.1
    exact ended stop grouped (regroup_less (by simp at rem; simp; omega)) (by simp)
  have all := seen.all
  dsimp only
  unfold request.json.decode_base64_loop1.body json.max_bytes
  mvcgen [character_exact, groups1, -b64_val_spec, -base64_groups1]
  all_goals try (clear goesOn seen unreadable unknown mixed more ended endTwo endThree endLess; grind)
  all_goals try simp only [Primitives.uscalar_eq_iff] at *
  all_goals first
    | exact unknown (by assumption) (by assumption) (by assumption)
    | exact mixed (s' := true) (u' := true) (by assumption) (by assumption) (by assumption)
        (by clear goesOn; simp_all) (by clear goesOn; simp_all) rfl rfl
    | exact more (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by clear goesOn; simp_all) (by clear goesOn; simp_all) (by clear goesOn; simp_all)
    | exact (endTwo (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).1 (by assumption)
    | exact (endTwo (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).2 (by assumption)
    | exact (endThree (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).1 (by assumption)
    | exact (endThree (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).2 (by assumption)
    | exact (endLess (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).1 (by assumption)
    | exact (endLess (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).2 (by assumption)

/-- A base64 text gives exactly the bytes it denotes, or the reason it denotes none. -/
theorem decode_base64_exact (input : Slice Std.U8) :
    ⦃⌜input.val.length < 2 ^ 40⌝⦄ request.json.decode_base64 input
    ⦃⇓ r => ⌜Base64 input.val r⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have finish {len : Std.Usize} {r} (pads : input.val.take len.val = unpadded input.val)
      (whole : (unpadded input.val).length % 4 ≠ 1)
      (padding : (unpadded input.val).length = input.val.length ∨
        (input.val.length ≤ (unpadded input.val).length + 2 ∧ input.val.length % 4 = 0))
      (h : Characters (input.val.take len.val) r) : Base64 input.val r := by
    rw [pads] at h
    cases h with
    | bytes good fits same => exact .bytes ⟨whole, padding, good.1, good.2⟩ fits same
    | tooLarge good over => exact .tooLarge ⟨whole, padding, good.1, good.2⟩ over
    | malformed bad => exact .malformed fun w => bad ⟨w.alphabet, w.unmixed⟩
  have one : ∀ len : Std.Usize, len.val ≤ input.val.length → ⦃⌜True⌝⦄
      request.json.decode_base64_loop1 input len false false (alloc.vec.Vec.new _) ⟨0, by decide⟩
      ⦃⇓ r => ⌜Characters (input.val.take len.val) r⌝⦄ :=
    fun len le => characters_exact input len short le _ rfl
  have two : ∀ len : Std.Usize, len.val ≤ input.val.length → ⦃⌜True⌝⦄
      request.json.decode_base64_loop2 input len false false (alloc.vec.Vec.new _) ⟨0, by decide⟩
      ⦃⇓ r => ⌜Characters (input.val.take len.val) r⌝⦄ :=
    fun len le => characters_exact input len short le _ (by
      funext a b vals i
      unfold request.json.decode_base64_loop1.body request.json.decode_base64_loop2.body
      rfl)
  have bad (h : WellFormed input.val → False) : Base64 input.val (.Err .Malformed) := .malformed h
  have full : input.len.val = input.val.length := by simp
  unfold request.json.decode_base64
  refine cut _ (total_iff.mpr fun _ => total (padding_exact input input.len) ⟨short, full⟩) fun ⟨len, pad⟩ h => ?_
  obtain ⟨pads, sum⟩ := h
  dsimp only at pads sum ⊢
  have size : (unpadded input.val).length = len.val := by rw [← pads]; simp; omega
  mvcgen [one, two, -base64_pad_spec, -base64_groups1, -base64_groups2]
  all_goals simp only [Primitives.uscalar_eq_iff, Primitives.uscalar_lt_iff, gt_iff_lt, bne_iff_ne, ne_eq, Slice.len_val, Decidable.not_not] at *
  all_goals first
    | grind
    | exact bad fun w => by have := w.whole; have := w.padding; grind
    | exact finish pads (by grind) (by grind) (by assumption)

end AuthzProof.JsonBase64
