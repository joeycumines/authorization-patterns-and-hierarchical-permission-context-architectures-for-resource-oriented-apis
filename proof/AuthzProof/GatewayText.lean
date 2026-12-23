module
public import AuthzProof.GatewayLex
public import AuthzProof.GatewaySections
public import AuthzProof.BinderItemValues
public import AuthzProof.JsonGrammar
public import AuthzProof.JsonParse

/-! §3.4 and RFC 3986. Percent-encoding belongs to the URL. Text is decoded
    once, after it was split on raw separators, and a `+` is a space only in
    a query string. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple
open JsonRules (Hex)

variable {α β : Type}

/-! ## A lookup that always returns, and finds exactly what the rule says -/

def Finds (x : Result (Option α)) (P : α → Prop) : Prop := ∃ o, x = .ok o ∧ ∀ a, o = some a ↔ P a

namespace Finds

theorem unique {x : Result (Option α)} {P a b} (h : Finds x P) (p : P a) (q : P b) : a = b := by
  obtain ⟨o, _, i⟩ := h
  exact Option.some.inj (((i a).mpr p).symm.trans ((i b).mpr q))

theorem same {x : Result (Option α)} {P Q : α → Prop} (h : Finds x P) (i : ∀ a, Q a ↔ P a) : Finds x Q := by
  obtain ⟨o, r, l⟩ := h; exact ⟨o, r, fun a => (l a).trans (i a).symm⟩

theorem none {P : α → Prop} (h : ∀ a, ¬ P a) : Finds (.ok .none) P := ⟨_, rfl, fun a => by simp [h a]⟩

theorem some {P : α → Prop} {a} (h : ∀ b, P b ↔ b = a) : Finds (.ok (.some a)) P :=
  ⟨_, rfl, fun b => by rw [h, Option.some.injEq]; exact eq_comm⟩

theorem step {x : Result (Option α)} {g : Option α → Result (Option β)} {P : α → Prop} {Q : α → β → Prop}
    (h : Finds x P) (off : g .none = .ok .none) (on : ∀ a, P a → Finds (g (.some a)) (Q a)) :
    Finds (x >>= g) (fun b => ∃ a, P a ∧ Q a b) := by
  have u : ∀ {a b}, P a → P b → a = b := h.unique
  obtain ⟨o, r, l⟩ := h
  rw [r, bind_ok]
  cases o with
  | none =>
    rw [off]; exact none fun b ⟨a, p, _⟩ => by cases (l a).mpr p
  | some a =>
    have p := (l a).mp rfl
    exact (on a p).same fun b => ⟨fun ⟨a', p', q⟩ => u p' p ▸ q, fun q => ⟨a, p, q⟩⟩

theorem test {x : Result Bool} {p : Prop} {y z : Result (Option α)} {P : α → Prop} (h : Tests x p)
    (yes : p → Finds y P) (no : ¬ p → z = .ok .none) :
    Finds (x >>= fun b => if b = true then y else z) (fun a => p ∧ P a) := by
  obtain ⟨b, r, i⟩ := h
  rw [r, bind_ok]
  by_cases hp : p
  · rw [ite_eq_left (i.mpr hp)]; exact (yes hp).same fun a => and_iff_right hp
  · rw [ite_eq_right (mt i.mp hp), no hp]; exact none fun a h => hp h.1

end Finds

/-! ## Percent-decoding -/

def percent : Std.U8 := ⟨37, by decide⟩
def plus : Std.U8 := ⟨43, by decide⟩
def space : Std.U8 := ⟨32, by decide⟩

/-- `out` is what the raw text stands for. A `+` is a space in a query. -/
inductive Decoded (query : Bool) : List Std.U8 → List Std.U8 → Prop
  | nil : Decoded query [] []
  | escape {x y v a b rest out} : Hex x a → Hex y b → v.val = a * 16 + b → Decoded query rest out →
      Decoded query (percent :: x :: y :: rest) (v :: out)
  | plus {rest out} : query = true → Decoded query rest out → Decoded query (plus :: rest) (space :: out)
  | plain {b rest out} : b ≠ percent → ¬ (query = true ∧ b = Transcoding.plus) → Decoded query rest out →
      Decoded query (b :: rest) (b :: out)

theorem hex_unique {x : Std.U8} {a b : Nat} (h : Hex x a) (g : Hex x b) : a = b := by unfold Hex at h g; omega

theorem hex_small {x : Std.U8} {a : Nat} (h : Hex x a) : a < UScalarTy.U8.size := by
  have : UScalarTy.U8.size = 256 := by decide
  unfold Hex at h; omega

set_option maxHeartbeats 1000000 in
theorem hex_value_finds (b : Std.U8) : Finds (hex_value b) (fun v => Hex b v.val) := by
  suffices ⦃⌜True⌝⦄ hex_value b ⦃⇓ o => ⌜∀ v, o = some v ↔ Hex b v.val⌝⦄ from total this trivial
  have size : UScalarTy.U8.size = 256 := by decide
  unfold hex_value
  mvcgen
  all_goals try simp only [Primitives.uscalar_le_iff] at *
  all_goals first
    | omega
    | (intro v; constructor
       · intro h; first | (cases h; done) | (cases h; unfold Hex; omega)
       · intro h; unfold Hex at h
         first
         | (refine congrArg some (UScalar.val_inj ?_); omega)
         | (exfalso; omega))

theorem Decoded.length {query raw out} (h : Decoded query raw out) : out.length ≤ raw.length := by
  induction h <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem decode_run (raw : Slice Std.U8) (query : Bool) (big : raw.val.length + 1 < UScalarTy.Usize.size) : ∀ (n : Nat) (rest : List Std.U8) (out : Vec Std.U8) (i : Std.Usize) (fuel : Nat),
    rest.length ≤ n → raw.val.drop i.val = rest → i.val + rest.length = raw.val.length → out.val.length ≤ i.val → rest.length < fuel →
    Finds (iterate (fun s : Vec Std.U8 × Std.Usize => percent_decode_loop.body raw query s.1 s.2) fuel (out, i))
      (fun v => ∃ tail, Decoded query rest tail ∧ v.val = out.val ++ tail) := by
  have ended : ∀ (out : Vec Std.U8) (i : Std.Usize) (fuel : Nat), i.val = raw.val.length → 0 < fuel →
      Finds (iterate (fun s : Vec Std.U8 × Std.Usize => percent_decode_loop.body raw query s.1 s.2) fuel (out, i))
        (fun v => ∃ tail, Decoded query [] tail ∧ v.val = out.val ++ tail) := by
    intro out i fuel len room
    cases fuel with
    | zero => omega
    | succ fuel =>
      have stop : ¬ i < raw.len := mt ShapeBound.below.mp (by omega)
      rw [iterate_done (y := some out) (by simp [percent_decode_loop.body, stop])]
      refine .some fun b => ⟨fun ⟨t, d, e⟩ => ?_, fun e => ⟨[], .nil, by simp [e]⟩⟩
      cases d; exact Slice.val_inj (by simpa using e)
  intro n
  induction n with
  | zero =>
    intro rest out i fuel small eq len grown room
    cases List.length_eq_zero_iff.mp (Nat.le_zero.mp small)
    exact ended out i fuel (by simpa using len) (by omega)
  | succ n ih =>
    intro rest out i fuel small eq len grown room
    cases fuel with
    | zero => omega
    | succ fuel =>
    cases rest with
    | nil => exact ended out i _ (by simpa using len) (by omega)
    | cons b rest =>
      simp only [List.length_cons] at small len room
      have lt : i.val < raw.val.length := by omega
      rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at eq
      obtain ⟨here, eq⟩ := eq
      let j : Std.Usize := ⟨i.val + 1, by omega⟩
      have test : i < raw.len := ShapeBound.below.mpr lt
      have go (c : Std.U8) (h : percent_decode_loop.body raw query out i = (alloc.vec.Vec.push out c >>= fun o => Result.ok (.cont (o, j)))) :
          Finds (iterate (fun s : Vec Std.U8 × Std.Usize => percent_decode_loop.body raw query s.1 s.2) (fuel + 1) (out, i))
            (fun v => ∃ tail, Decoded query rest tail ∧ v.val = out.val ++ c :: tail) := by
        have fits : out.val.length + 1 < UScalarTy.Usize.size := by omega
        rw [alloc.vec.Vec.push_of_lt out c fits, bind_ok] at h
        rw [iterate_step h]
        exact (ih rest _ j fuel (by omega) eq (by dsimp [j]; omega) (by simp [j]; omega) (by omega)).same fun v => by simp
      by_cases esc : b = percent
      · subst esc
        have open_ : raw.val[i.val] = (⟨37, by decide⟩ : Std.U8) := here
        cases rest with
        | nil =>
          have none' : percent_decode_loop.body raw query out i = .ok (.done none) := by
            let k : Std.Usize := ⟨j.val + 1, by simp [j]; simp at len; omega⟩
            have full : k ≥ raw.len := by change raw.len.val ≤ _; rw [Slice.len_val]; simp at len; dsimp [k, j]; omega
            simp only [percent_decode_loop.body, test, ite_true, Slice.index_usize_of_lt _ _ lt, bind_ok, open_, advance_known i j rfl, advance_known j k rfl, full]
          rw [iterate_done none']
          exact .none fun v ⟨t, d, _⟩ => by cases d with | plain no _ _ => exact no rfl
        | cons x rest =>
        cases rest with
        | nil =>
          have none' : percent_decode_loop.body raw query out i = .ok (.done none) := by
            let k : Std.Usize := ⟨j.val + 1, by simp [j]; simp at len; omega⟩
            have full : k ≥ raw.len := by change raw.len.val ≤ _; rw [Slice.len_val]; simp at len; dsimp [k, j]; omega
            simp only [percent_decode_loop.body, test, ite_true, Slice.index_usize_of_lt _ _ lt, bind_ok, open_, advance_known i j rfl, advance_known j k rfl, full]
          rw [iterate_done none']
          exact .none fun v ⟨t, d, _⟩ => by cases d with | plain no _ _ => exact no rfl
        | cons y rest =>
          simp only [List.length_cons] at small len room
          let k : Std.Usize := ⟨j.val + 1, by simp [j]; omega⟩
          let l : Std.Usize := ⟨j.val + 2, by simp [j]; omega⟩
          have ltx : j.val < raw.val.length := by dsimp [j]; omega
          have lty : k.val < raw.val.length := by dsimp [j, k]; omega
          have ex : raw.val[j.val] = x ∧ raw.val.drop k.val = y :: rest := by
            have e : raw.val.drop j.val = x :: y :: rest := eq
            rw [List.drop_eq_getElem_cons ltx, List.cons.injEq] at e; exact e
          have ey : raw.val[k.val] = y ∧ raw.val.drop l.val = rest := by
            have e := ex.2
            rw [List.drop_eq_getElem_cons lty, List.cons.injEq] at e; exact e
          have open2 : ¬ k ≥ raw.len := by change ¬ raw.len.val ≤ _; rw [Slice.len_val]; omega
          have two : j + (⟨2, by decide⟩ : Std.Usize) = Result.ok l := UScalar.add_eq_ok_iff.mpr rfl
          have shape : ∀ ox oy, hex_value x = .ok ox → hex_value y = .ok oy → percent_decode_loop.body raw query out i = (match ox with
              | none => Result.ok (.done none)
              | some value => match oy with
                | none => Result.ok (.done none)
                | some value1 => value * (⟨16, by decide⟩ : Std.U8) >>= fun i7 => i7 + value1 >>= fun i8 =>
                    alloc.vec.Vec.push out i8 >>= fun o => Result.ok (.cont (o, l))) := by
            intro ox oy rx ry
            simp only [percent_decode_loop.body, test, ite_true, Slice.index_usize_of_lt _ _ lt, bind_ok, open_, advance_known i j rfl, advance_known j k rfl, open2, ite_false,
              Slice.index_usize_of_lt _ _ ltx, ex.1, rx, Slice.index_usize_of_lt _ _ lty, ey.1, two]
            cases ox <;> cases oy <;> simp only [ry, bind_ok]
          obtain ⟨ox, rx, hx⟩ := hex_value_finds x
          obtain ⟨oy, ry, hy⟩ := hex_value_finds y
          replace shape := shape ox oy rx ry
          have esc_inv {v : Vec Std.U8} (h : ∃ tail, Decoded query (percent :: x :: y :: rest) tail ∧ v.val = out.val ++ tail) :
              ∃ c a b tail, Hex x a ∧ Hex y b ∧ c.val = a * 16 + b ∧ Decoded query rest tail ∧ v.val = out.val ++ c :: tail := by
            obtain ⟨t, d, e⟩ := h
            cases d with
            | escape p q r s => exact ⟨_, _, _, _, p, q, r, s, e⟩
            | plain no _ _ => exact (no rfl).elim
          cases ox with
          | none =>
            rw [iterate_done shape]
            refine .none fun v h => ?_
            obtain ⟨c, a, b, _, p, q, r, _⟩ := esc_inv h
            cases (hx ⟨a, hex_small p⟩).mpr p
          | some a =>
          have pa := (hx a).mp rfl
          cases oy with
          | none =>
            rw [iterate_done shape]
            refine .none fun v h => ?_
            obtain ⟨c, a, b, _, p, q, r, _⟩ := esc_inv h
            cases (hy ⟨b, hex_small q⟩).mpr q
          | some b =>
          have pb := (hy b).mp rfl
          have size : UScalarTy.U8.size = 256 := by decide
          have bound : a.val < 16 ∧ b.val < 16 := by unfold Hex at pa pb; omega
          let m : Std.U8 := ⟨a.val * 16, by omega⟩
          let c : Std.U8 := ⟨a.val * 16 + b.val, by omega⟩
          have times : a * (⟨16, by decide⟩ : Std.U8) = Result.ok m := UScalar.mul_eq_ok_iff.mpr rfl
          have more : m + b = Result.ok c := UScalar.add_eq_ok_iff.mpr rfl
          have fits : out.val.length + 1 < UScalarTy.Usize.size := by omega
          simp only [times, more, bind_ok, alloc.vec.Vec.push_of_lt out c fits] at shape
          rw [iterate_step shape]
          refine (ih rest _ l fuel (by omega) ey.2 (by dsimp [l, j]; omega) (by simp [l, j]; omega) (by omega)).same fun v => ?_
          constructor
          · intro h
            obtain ⟨c', a', b', t, p, q, r, d, e⟩ := esc_inv h
            have : c' = c := UScalar.val_inj (by rw [r, hex_unique p pa, hex_unique q pb])
            exact ⟨t, d, by simp [e, this]⟩
          · rintro ⟨t, d, e⟩
            exact ⟨c :: t, .escape pa pb rfl d, by simpa using e⟩
      · have shut : ¬ raw.val[i.val] = (⟨37, by decide⟩ : Std.U8) := fun h => esc (here.symm.trans h)
        by_cases sp : query = true ∧ b = plus
        · obtain ⟨q, rfl⟩ := sp
          have isPlus : raw.val[i.val] = (⟨43, by decide⟩ : Std.U8) := here
          refine (go space ?_).same fun v => ⟨fun ⟨t, d, e⟩ => ?_, fun ⟨t, d, e⟩ => ⟨_, .plus q d, e⟩⟩
          · have no : ¬ (⟨43, by decide⟩ : Std.U8) = ⟨37, by decide⟩ := by decide
            simp only [percent_decode_loop.body, test, ite_true, Slice.index_usize_of_lt _ _ lt, bind_ok, isPlus, advance_known i j rfl, no, ite_false, q]
            rfl
          · cases d with
            | plus _ d => exact ⟨_, d, e⟩
            | plain _ no _ => exact (no ⟨q, rfl⟩).elim
        · refine (go b ?_).same fun v => ⟨fun ⟨t, d, e⟩ => ?_, fun ⟨t, d, e⟩ => ⟨_, .plain esc sp d, e⟩⟩
          · simp only [percent_decode_loop.body, test, ite_true, Slice.index_usize_of_lt _ _ lt, bind_ok, advance_known i j rfl, shut, ite_false]
            cases query with
            | false => simp only [Bool.false_eq_true, ite_false, here]
            | true =>
              have : ¬ b = (⟨43, by decide⟩ : Std.U8) := fun h => sp ⟨rfl, h⟩
              simp only [ite_true, this, ite_false, here]
          · cases d with
            | escape => exact (esc rfl).elim
            | plus q _ => exact (sp ⟨q, rfl⟩).elim
            | plain _ _ d => exact ⟨_, d, e⟩

theorem percent_decode_finds (raw : Slice Std.U8) (query : Bool) (big : raw.val.length + 1 < UScalarTy.Usize.size) :
    Finds (percent_decode raw query) (fun v => Decoded query raw.val v.val) := by
  refine (decode_run raw query big _ raw.val (alloc.vec.Vec.new _) ⟨0, by decide⟩ _ (Nat.le_refl _) rfl (Nat.zero_add _) (Nat.le_refl _) (by
    change _ < UScalarTy.Usize.size - 0; exact raw.bound)).same fun v => ?_
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨t, d, e⟩ => by rw [e]; exact d⟩

theorem Decoded.unique {query raw a b} (h : Decoded query raw a) (g : Decoded query raw b) : a = b := by
  induction h generalizing b with
  | nil => cases g; rfl
  | escape p q r _ ih =>
    cases g with
    | escape p' q' r' d =>
      rw [ih d]; congr 1; exact UScalar.val_inj (by rw [r, r', hex_unique p p', hex_unique q q'])
    | plain no => exact (no rfl).elim
  | plus q _ ih =>
    cases g with
    | plus _ d => rw [ih d]
    | plain _ no _ => exact (no ⟨q, rfl⟩).elim
  | plain no no' _ ih =>
    cases g with
    | escape => exact (no rfl).elim
    | plus q => exact (no' ⟨q, rfl⟩).elim
    | plain _ _ d => rw [ih d]

/-! ## The first raw separator -/

/-- `j` is where `c` first stands, or the end. -/
def FirstAt (bs : List Std.U8) (c : Std.U8) (j : Nat) : Prop :=
  j ≤ bs.length ∧ c ∉ bs.take j ∧ ∀ h : j < bs.length, bs[j] = c

theorem find_byte_first (bs : Slice Std.U8) (c : Std.U8) : ∃ j, find_byte bs c = .ok j ∧ FirstAt bs.val c j.val := by
  have big := bs.bound
  suffices aux : ∀ (n : Nat) (i : Std.Usize), i.val + n = bs.val.length → c ∉ bs.val.take i.val → ∀ fuel, n < fuel →
      ∃ j, iterate (find_byte_loop.body bs c) fuel i = .ok j ∧ FirstAt bs.val c j.val from
    aux bs.val.length ⟨0, by decide⟩ (Nat.zero_add _) (by simp) _ (by change _ < UScalarTy.Usize.size - 0; omega)
  intro n
  induction n with
  | zero =>
    intro i len clean fuel room
    cases fuel with
    | zero => omega
    | succ fuel =>
      have stop : ¬ i < bs.len := mt ShapeBound.below.mp (by omega)
      refine ⟨bs.len, iterate_done (by simp [find_byte_loop.body, stop]), ?_⟩
      rw [Slice.len_val, FirstAt]
      exact ⟨Nat.le_refl _, by rw [show bs.val.length = i.val by omega]; exact clean, fun h => by omega⟩
  | succ n ih =>
    intro i len clean fuel room
    cases fuel with
    | zero => omega
    | succ fuel =>
      have lt : i.val < bs.val.length := by omega
      have test : i < bs.len := ShapeBound.below.mpr lt
      by_cases hit : bs.val[i.val] = c
      · exact ⟨i, iterate_done (by simp [find_byte_loop.body, test, Slice.index_usize_of_lt _ _ lt, hit]), by omega, clean, fun _ => hit⟩
      · let j : Std.Usize := ⟨i.val + 1, by omega⟩
        rw [iterate_step (x' := j) (by simp [find_byte_loop.body, test, Slice.index_usize_of_lt _ _ lt, hit, advance_known i j rfl])]
        refine ih j (by dsimp [j]; omega) ?_ fuel (by omega)
        change c ∉ bs.val.take (i.val + 1)
        rw [List.take_succ_eq_append_getElem lt]
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨clean, Ne.symm hit⟩

/-- The text before the first separator, and what follows it, if it is there. -/
def Cut (bs : List Std.U8) (c : Std.U8) (front : List Std.U8) : Option (List Std.U8) → Prop
  | none => bs = front ∧ c ∉ front
  | some back => bs = front ++ c :: back ∧ c ∉ front

theorem FirstAt.cut {bs c j} (h : FirstAt bs c j) : Cut bs c (bs.take j) (if j < bs.length then some (bs.drop (j + 1)) else none) := by
  obtain ⟨le, clean, here⟩ := h
  split
  · rename_i lt
    refine ⟨?_, clean⟩
    rw [← here lt, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
  · exact ⟨(List.take_of_length_le (by omega)).symm, clean⟩

theorem Cut.unique {bs c f g} {a b : Option (List Std.U8)} (h : Cut bs c f a) (k : Cut bs c g b) : f = g ∧ a = b := by
  have split : ∀ (f g x y : List Std.U8), c ∉ f → c ∉ g → f ++ c :: x = g ++ c :: y → f = g ∧ x = y := by
    intro f
    induction f with
    | nil =>
      intro g x y _ hg e
      cases g with
      | nil => simpa using e
      | cons z g => simp at e; simp [e.1] at hg
    | cons z f ih =>
      intro g x y hf hg e
      cases g with
      | nil => simp at e; simp [e.1] at hf
      | cons w g =>
        simp at e hf hg
        obtain ⟨p, q⟩ := ih g x y hf.2 hg.2 e.2
        exact ⟨by rw [e.1, p], q⟩
  cases a <;> cases b <;> obtain ⟨p, q⟩ := h <;> obtain ⟨r, s⟩ := k
  · exact ⟨p.symm.trans r, rfl⟩
  · rw [← p, r] at q; simp at q
  · rw [← r, p] at s; simp at s
  · obtain ⟨u, v⟩ := split _ _ _ _ q s (p.symm.trans r); exact ⟨u, by rw [v]⟩

/-! ## Owned text -/

theorem text_finds (bs : Slice Std.U8) (live : bs.val.length ≤ Capacity.isizeMax) :
    Finds (request.parse_text_opt bs) (fun t => Utf8Valid bs.val ∧ t.bytes.val = bs.val) := by
  suffices ⦃⌜True⌝⦄ request.parse_text_opt bs ⦃⇓ o => ⌜∀ t, o = some t ↔ Utf8Valid bs.val ∧ t.bytes.val = bs.val⌝⦄ from total this trivial
  unfold request.parse_text_opt
  rw [(Storage.byte_copy bs live).1, bind_ok]
  obtain ⟨r, run, law⟩ := total (BindingReads.owned_parse bs) trivial
  rw [run, bind_ok]
  cases r with
  | Ok t =>
    refine total_iff.mpr fun _ => ⟨_, rfl, fun u => ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h; exact ⟨law.2, law.1⟩
    · exact congrArg some (NameParse.str_ext (law.1.trans h.2.symm))
  | Err _ => exact total_iff.mpr fun _ => ⟨_, rfl, fun u => ⟨fun h => (by cases h), fun h => (law h.1).elim⟩⟩

#print axioms percent_decode_finds
#print axioms find_byte_first
#print axioms text_finds
end AuthzProof.Transcoding
