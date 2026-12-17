module
public import AuthzProof.CatalogExtraLaws

/-! Nested representation and change-sensitivity laws for the generated
catalog ETag encoder.

`CatalogExtraLaws` proves equality of the top-level catalog components from
ETag equality.  This file proves the missing nested injectivity for method
records and every value serialized inside a method (requirements, bindings,
patterns, permissions, batches, addresses, writer fields and guards), and
combines it with the top-level theorem into an exact characterization of
ETag equality by all serialized catalog fields.

All definitions of byte encodings are the public specification definitions in
`AuthzProof.CatalogExtraLaws`, which are proven equal to the generated Rust
functions there.  This file introduces an independent field-level canonical
relation and proves that each specification encoding is injective and that
its equality is equivalent to that relation.  The only catalog field not
serialized is `Catalog.schema`; the final theorem states the exact equality
and change-sensitivity with that omission explicit. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.CatalogExtraLaws

namespace AuthzProof.CatalogEtagNested

/-! ## Generic prefix-freeness and decimal framing helpers -/

private def PrefixFree {α : Type} (enc : α → List Std.U8) : Prop :=
  ∀ a b, enc a <+: enc b → a = b

private theorem prefixFree_single {α : Type} {f : α → Std.U8}
    (hinj : Function.Injective f) :
    PrefixFree (fun a => [f a]) := by
  intro a b h
  have ht := List.prefix_iff_eq_take.mp h
  have heq : f a = f b := by
    have hh := ht
    simp at hh
    exact hh
  exact hinj heq

private theorem prefix_or_prefix_of_append_prefix {α : Type} (X Y U V : List α)
    (h : X ++ U <+: Y ++ V) : X <+: Y ∨ Y <+: X := by
  by_cases hlen : X.length ≤ Y.length
  · left
    apply List.prefix_iff_eq_take.mpr
    have ht := List.prefix_iff_eq_take.mp h
    have h1 : List.take X.length (X ++ U) =
        List.take X.length (List.take (X ++ U).length (Y ++ V)) :=
      congrArg (List.take X.length) ht
    rw [List.take_left, List.take_take,
      Nat.min_eq_left (by simp : X.length ≤ (X ++ U).length)] at h1
    rw [List.take_append_of_le_length hlen] at h1
    exact h1
  · right
    have hle : Y.length ≤ X.length := Nat.le_of_not_ge hlen
    have ht := List.prefix_iff_eq_take.mp h
    have htake : List.take Y.length (X ++ U) = Y := by
      have hmin : Y.length ≤ (X ++ U).length := by
        simp only [List.length_append]; omega
      have h1 : List.take Y.length (X ++ U) =
          List.take Y.length (List.take (X ++ U).length (Y ++ V)) :=
        congrArg (List.take Y.length) ht
      rw [List.take_take, Nat.min_eq_left hmin, List.take_left] at h1
      exact h1
    rw [List.take_append_of_le_length hle] at htake
    exact List.prefix_iff_eq_take.mpr htake.symm

private theorem prefix_of_prefix_append_left {α : Type} {X P Q : List α}
    (h : X ++ P <+: X ++ Q) : P <+: Q := by
  rcases h with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [List.append_assoc] at ht
  exact List.append_cancel_left ht

private theorem prefixFree_common_left {α : Type} (pre : List Std.U8)
    {enc : α → List Std.U8} (hpf : PrefixFree enc) :
    PrefixFree (fun a => pre ++ enc a) := by
  intro a b h
  exact hpf a b (prefix_of_prefix_append_left h)

private theorem prefixFree_option_bytes {α : Type} {enc : α → List Std.U8}
    (hpf : PrefixFree enc) (noneByte someByte : Std.U8) (hne : noneByte ≠ someByte) :
    PrefixFree (fun o : Option α =>
      match o with
      | none => [noneByte]
      | some x => someByte :: enc x) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y =>
      have hfirst := (List.cons_prefix_cons.mp h).1
      exact False.elim (hne hfirst)
  | some x =>
    cases b with
    | none =>
      have hfirst := (List.cons_prefix_cons.mp h).1
      exact False.elim (hne hfirst.symm)
    | some y =>
      have htail := (List.cons_prefix_cons.mp h).2
      have hxy := hpf x y htail
      subst y
      rfl

private theorem PrefixFree.inj {α : Type} {enc : α → List Std.U8}
    (hpf : PrefixFree enc) {a b : α} (h : enc a = enc b) : a = b :=
  hpf a b (by rw [h]; exact List.prefix_refl _)

private theorem cancel_prefixFree {α : Type} {enc : α → List Std.U8}
    (hpf : PrefixFree enc) {a b : α} {R1 R2 : List Std.U8}
    (h : enc a ++ R1 = enc b ++ R2) : a = b ∧ R1 = R2 := by
  have hpre : enc a ++ R1 <+: enc b ++ R2 := ⟨[], by simpa using h⟩
  have hab : a = b := by
    rcases prefix_or_prefix_of_append_prefix (enc a) (enc b) R1 R2 hpre with hp | hp
    · exact hpf a b hp
    · exact (hpf b a hp).symm
  refine ⟨hab, ?_⟩
  subst b
  exact List.append_cancel_left h

private theorem decLsd_zero (fuel : Nat) : decLsd fuel 0 = [] := by
  cases fuel <;> simp [decLsd]

private theorem decLsd_succ_of_ne_zero (fuel value : Nat) (h : value ≠ 0) :
    decLsd (fuel + 1) value =
      value % 10 :: decLsd fuel (value / 10) := by
  simp [decLsd, h]

private theorem decLsd_length_le (fuel value : Nat) :
    (decLsd fuel value).length ≤ fuel := by
  induction fuel generalizing value with
  | zero => simp [decLsd]
  | succ fuel ih =>
    by_cases h : value = 0
    · simp [decLsd, h]
    · simp only [decLsd_succ_of_ne_zero fuel value h, List.length_cons]
      exact Nat.succ_le_succ (ih (value / 10))

private theorem decLsd_eq_of_div_pow_eq_zero (f k value : Nat)
    (h : value / 10 ^ f = 0) :
    decLsd (f + k) value = decLsd f value := by
  induction f generalizing value with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one] at h
    subst value
    simp [decLsd_zero]
  | succ f ih =>
    by_cases hv : value = 0
    · simp [decLsd_zero, hv]
    · rw [show f + 1 + k = (f + k) + 1 by omega]
      rw [decLsd_succ_of_ne_zero (f + k) value hv,
        decLsd_succ_of_ne_zero f value hv]
      congr 1
      apply ih
      rw [Nat.pow_succ] at h
      have hdiv : value / 10 / 10 ^ f = value / (10 * 10 ^ f) := by
        rw [Nat.div_div_eq_div_mul]
      have h' : value / (10 * 10 ^ f) = 0 := by
        rw [Nat.mul_comm]
        exact h
      exact hdiv.trans h'

private theorem decLsd_24_length_le_twenty (value : Std.Usize) :
    (decLsd 24 value.val).length ≤ 20 := by
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  have hpow : (10 : Nat) ^ 20 = 100000000000000000000 := by decide
  have hlt : value.val < 10 ^ 20 := by
    have h := value.bound
    change value.val < UScalarTy.Usize.size at h
    omega
  have hdiv : value.val / 10 ^ 20 = 0 := Nat.div_eq_of_lt hlt
  have heq : decLsd 24 value.val = decLsd 20 value.val := by
    have := decLsd_eq_of_div_pow_eq_zero 20 4 value.val hdiv
    simpa using this
  rw [heq]
  exact decLsd_length_le 20 value.val

private def lsdValue : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * lsdValue ds

private def msdValue (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * 10 + d) 0

private theorem lsdValue_decLsd (fuel value : Nat) (h : value < 10 ^ fuel) :
    lsdValue (decLsd fuel value) = value := by
  induction fuel generalizing value with
  | zero =>
    simp only [Nat.pow_zero] at h
    have hv : value = 0 := by omega
    simp [decLsd, hv, lsdValue]
  | succ fuel ih =>
    by_cases hv : value = 0
    · simp [decLsd, hv, lsdValue]
    · rw [decLsd_succ_of_ne_zero fuel value hv]
      simp only [lsdValue]
      have hdiv : value / 10 < 10 ^ fuel := by
        rw [Nat.pow_succ] at h
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      rw [ih (value / 10) hdiv]
      have hdm := Nat.div_add_mod value 10
      change 10 * (value / 10) + value % 10 = value at hdm
      omega

private theorem msdValue_reverse_eq_lsdValue (ds : List Nat) :
    msdValue ds.reverse = lsdValue ds := by
  unfold msdValue
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have step : List.foldl (fun acc x => acc * 10 + x) 0 rest.reverse = lsdValue rest := by
      simpa [msdValue] using ih
    rw [step]
    simp only [lsdValue]
    omega

private theorem decNats_value (n : Nat) (hn : n < 10 ^ 24) :
    msdValue (decNats n) = n := by
  unfold decNats
  by_cases h0 : n = 0
  · simp [h0, msdValue]
  · rw [ite_eq_right h0]
    rw [msdValue_reverse_eq_lsdValue]
    exact lsdValue_decLsd 24 n hn

private theorem map_digit_nbyte {ds : List Nat} (hds : ∀ d ∈ ds, d < 10) :
    (ds.map (fun d => nbyte (48 + d))).map (fun b : Std.U8 => b.val - 48) = ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.map_cons]
    congr 1
    · have hd := hds d (by simp)
      have hmod : (48 + d) % 256 = 48 + d := Nat.mod_eq_of_lt (by omega)
      simp [nbyte, hmod]
    · exact ih (fun x hx => hds x (by simp [hx]))

private theorem decBytes_digits_map (n : Nat) :
    (decBytes n).map (fun b : Std.U8 => b.val - 48) = decNats n := by
  unfold decBytes
  exact map_digit_nbyte (fun d hd => decNats_digits_lt_ten n d hd)

private theorem lt_ten_pow_twenty_four_of_lt_size {n : Nat}
    (h : n < UScalarTy.Usize.size) : n < 10 ^ 24 := by
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  have hpow : (10 : Nat) ^ 24 = 1000000000000000000000000 := by decide
  omega

private theorem decBytes_injective_bounded {n m : Nat}
    (hn : n < UScalarTy.Usize.size) (hm : m < UScalarTy.Usize.size)
    (h : decBytes n = decBytes m) : n = m := by
  have hmap := congrArg (List.map (fun b : Std.U8 => b.val - 48)) h
  rw [decBytes_digits_map, decBytes_digits_map] at hmap
  have hv := congrArg msdValue hmap
  rw [decNats_value n (lt_ten_pow_twenty_four_of_lt_size hn),
    decNats_value m (lt_ten_pow_twenty_four_of_lt_size hm)] at hv
  exact hv

private theorem head_of_decBytes_append {n : Nat} {rest : List Std.U8}
    {b : Std.U8} {t : List Std.U8}
    (h : decBytes n ++ rest = b :: t) : 48 ≤ b.val ∧ b.val ≤ 57 := by
  cases hdec : decBytes n with
  | nil =>
    have hpos := decBytes_length_pos' n
    rw [hdec] at hpos
    simp at hpos
  | cons d ds =>
    have hdb : d = b := by
      have hh := h
      rw [hdec] at hh
      simp only [List.cons_append] at hh
      exact (List.cons.injEq d (ds ++ rest) b t).mp hh |>.1
    rw [← hdb]
    exact decBytes_digit n d (by rw [hdec]; exact List.mem_cons_self)

private theorem decBytes_delim_eq {n m : Nat}
    (hn : n < UScalarTy.Usize.size) (hm : m < UScalarTy.Usize.size)
    {openByte : Std.U8}
    (hopen : ¬ (48 ≤ openByte.val ∧ openByte.val ≤ 57))
    {A B : List Std.U8}
    (h : decBytes n ++ (openByte :: A) = decBytes m ++ (openByte :: B)) :
    n = m ∧ A = B := by
  let ln := (decBytes n).length
  let lm := (decBytes m).length
  have hlenEq : ln = lm := by
    by_cases hlt : ln < lm
    · exfalso
      have hget := congrArg (fun l : List Std.U8 => l[ln]?) h
      have hlhs : (decBytes n ++ (openByte :: A))[ln]? = some openByte := by
        rw [List.getElem?_append_right (by dsimp [ln]; omega)]
        have h0 : ln - (decBytes n).length = 0 := by dsimp [ln]; omega
        rw [h0]
        rfl
      have hrhs : (decBytes m ++ (openByte :: B))[ln]? =
          some (decBytes m)[ln] := by
        rw [List.getElem?_append_left (by simpa [lm] using hlt)]
        exact List.getElem?_eq_getElem (by simpa [lm] using hlt)
      rw [hlhs, hrhs] at hget
      injection hget with hbyte
      have hval := congrArg UScalar.val hbyte
      have hdig := decBytes_digit m (decBytes m)[ln]
        (List.getElem_mem (by simpa [lm] using hlt))
      have hdig' : 48 ≤ openByte.val ∧ openByte.val ≤ 57 := by
        simpa [hval] using hdig
      exact hopen hdig'
    · by_cases hlt2 : lm < ln
      · exfalso
        have hget := congrArg (fun l : List Std.U8 => l[lm]?) h
        have hrhs : (decBytes m ++ (openByte :: B))[lm]? = some openByte := by
          rw [List.getElem?_append_right (by dsimp [lm]; omega)]
          have h0 : lm - (decBytes m).length = 0 := by dsimp [lm]; omega
          rw [h0]
          rfl
        have hlhs : (decBytes n ++ (openByte :: A))[lm]? =
            some (decBytes n)[lm] := by
          rw [List.getElem?_append_left (by simpa [ln] using hlt2)]
          exact List.getElem?_eq_getElem (by simpa [ln] using hlt2)
        rw [hlhs, hrhs] at hget
        injection hget with hbyte
        have hval := congrArg UScalar.val hbyte
        have hdig := decBytes_digit n (decBytes n)[lm]
          (List.getElem_mem (by simpa [ln] using hlt2))
        have hdig' : 48 ≤ openByte.val ∧ openByte.val ≤ 57 := by
          simpa [hval] using hdig
        exact hopen hdig'
      · omega
  have hpre : decBytes n = decBytes m := by
    have htake := congrArg (List.take ln) h
    have hA : List.take ln (decBytes n ++ (openByte :: A)) = decBytes n := by
      rw [List.take_append_of_le_length (by dsimp [ln]; omega)]
      exact List.take_length
    have hB : List.take ln (decBytes m ++ (openByte :: B)) = decBytes m := by
      rw [List.take_append_of_le_length (by dsimp [ln, lm]; omega)]
      exact List.take_of_length_le (by dsimp [ln, lm]; omega)
    rw [hA, hB] at htake
    exact htake
  have hnm : n = m := decBytes_injective_bounded hn hm hpre
  subst m
  have htail := List.append_cancel_left h
  injection htail with _ hAB
  exact ⟨rfl, hAB⟩

private def bracketEncoder {α : Type} (openByte closeByte : Std.U8)
    (enc : α → List Std.U8) (xs : Slice α) : List Std.U8 :=
  decBytes xs.val.length ++ [openByte] ++ xs.val.flatMap enc ++ [closeByte]

private theorem flatMap_prefix {α : Type} {enc : α → List Std.U8}
    (hpf : PrefixFree enc) (hne : ∀ a, enc a ≠ [])
    (xs ys : List α)
    (h : xs.flatMap enc <+: ys.flatMap enc) : xs <+: ys := by
  induction xs generalizing ys with
  | nil => exact List.nil_prefix
  | cons a xs ih =>
    cases ys with
    | nil =>
      rcases h with ⟨t, ht⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc] at ht
      have hlength : (enc a).length = 0 := by
        have hh := congrArg List.length ht
        simp only [List.length_append, List.length_nil] at hh
        omega
      have hempty : enc a = [] := List.length_eq_zero_iff.mp hlength
      exact False.elim (hne a hempty)
    | cons b ys =>
      simp only [List.flatMap_cons] at h
      rcases prefix_or_prefix_of_append_prefix (enc a) (enc b)
          (xs.flatMap enc) (ys.flatMap enc) h with hpre | hpre
      · have hab : a = b := hpf a b hpre
        subst b
        have htail := prefix_of_prefix_append_left h
        have hxs := ih ys htail
        exact List.cons_prefix_cons.mpr ⟨rfl, hxs⟩
      · have hba : b = a := hpf b a hpre
        subst b
        have htail := prefix_of_prefix_append_left h
        have hxs := ih ys htail
        exact List.cons_prefix_cons.mpr ⟨rfl, hxs⟩

private theorem bracketEncoder_prefixFree {α : Type} (openByte closeByte : Std.U8)
    (enc : α → List Std.U8)
    (hpf : PrefixFree enc) (hne : ∀ a, enc a ≠ [])
    (hopen : ¬ (48 ≤ openByte.val ∧ openByte.val ≤ 57))
    (hclose : ∀ a b t, enc a = b :: t → b ≠ closeByte) :
    PrefixFree (bracketEncoder openByte closeByte enc) := by
  intro xs ys h
  rcases h with ⟨t, ht⟩
  unfold bracketEncoder at ht
  simp only [List.append_assoc, List.singleton_append] at ht
  have hcount := decBytes_delim_eq xs.bound ys.bound hopen
    (A := xs.val.flatMap enc ++ ([closeByte] ++ t)) (B := ys.val.flatMap enc ++ [closeByte]) ht
  obtain ⟨hn, hAB⟩ := hcount
  have hpre : (xs.val.flatMap enc ++ [closeByte]) <+: (ys.val.flatMap enc ++ [closeByte]) := by
    exact ⟨t, by simpa [List.append_assoc] using hAB⟩
  have hlen : (xs.val.flatMap enc).length ≤ (ys.val.flatMap enc).length := by
    have hplen := hpre.length_le
    simp only [List.length_append, List.length_singleton] at hplen
    omega
  rcases prefix_or_prefix_of_append_prefix (xs.val.flatMap enc) (ys.val.flatMap enc)
      [closeByte] [closeByte] hpre with hxy | hyx
  · have hxs := flatMap_prefix hpf hne xs.val ys.val hxy
    rcases hxs with ⟨r, hr⟩
    cases r with
    | nil => exact Slice.val_inj (by simpa using hr)
    | cons z zs =>
      exfalso
      have hpre' : (xs.val.flatMap enc ++ [closeByte]) <+: (ys.val.flatMap enc ++ [closeByte]) := hpre
      have hpre2 : (xs.val.flatMap enc ++ [closeByte]) <+: (xs.val.flatMap enc ++ (enc z ++ zs.flatMap enc ++ [closeByte])) := by
        have hmap : ys.val.flatMap enc = xs.val.flatMap enc ++ (enc z ++ zs.flatMap enc) := by
          rw [← hr, List.flatMap_append, List.flatMap_cons]
        simpa [hmap, List.append_assoc] using hpre'
      have hcancel := prefix_of_prefix_append_left hpre2
      have hneZ := hne z
      cases henc : enc z with
      | nil => exact False.elim (hneZ henc)
      | cons hd tl =>
        have hpreClose : (closeByte :: []) <+: (hd :: (tl ++ zs.flatMap enc ++ [closeByte])) := by
          simpa [henc, List.append_assoc] using hcancel
        have hfirst : closeByte = hd := (List.cons_prefix_cons.mp hpreClose).1
        exact False.elim (hclose z hd tl henc hfirst.symm)
  · have heqflat : xs.val.flatMap enc = ys.val.flatMap enc := by
      rcases hyx with ⟨r, hr⟩
      have hlen_hr := congrArg List.length hr
      simp only [List.length_append] at hlen_hr
      have rlen : r.length = 0 := by omega
      have rnil : r = [] := List.length_eq_zero_iff.mp rlen
      subst r
      simp only [List.append_nil] at hr
      exact hr.symm
    have hxy := flatMap_prefix hpf hne xs.val ys.val (by rw [heqflat]; exact List.prefix_refl _)
    have hyx' := flatMap_prefix hpf hne ys.val xs.val (by rw [← heqflat]; exact List.prefix_refl _)
    have hlen1 := hxy.length_le
    have hlen2 := hyx'.length_le
    have hlen_eq : xs.val.length = ys.val.length := by omega
    have ht := List.prefix_iff_eq_take.mp hxy
    rw [hlen_eq, List.take_length] at ht
    exact Slice.val_inj ht

private structure FieldEnc (α : Type) where
  β : Type
  proj : α → β
  enc : β → List Std.U8
  hpf : PrefixFree enc

private def fieldsEncode {α : Type} : List (FieldEnc α) → α → List Std.U8
  | [], _ => []
  | f :: fs, a => f.enc (f.proj a) ++ fieldsEncode fs a

private theorem fieldsEncode_prefix_implies {α : Type}
    (fields : List (FieldEnc α)) (a b : α)
    (h : fieldsEncode fields a <+: fieldsEncode fields b) :
    ∀ f ∈ fields, f.proj a = f.proj b := by
  induction fields with
  | nil => intro f hf; simp at hf
  | cons g gs ih =>
    intro f hf
    simp only [fieldsEncode] at h
    have hg : g.proj a = g.proj b := by
      rcases prefix_or_prefix_of_append_prefix (g.enc (g.proj a)) (g.enc (g.proj b))
          (fieldsEncode gs a) (fieldsEncode gs b) h with hpre | hpre
      · exact g.hpf _ _ hpre
      · exact (g.hpf _ _ hpre).symm
    have htail : fieldsEncode gs a <+: fieldsEncode gs b := by
      have hh := h
      rw [← congrArg g.enc hg] at hh
      exact prefix_of_prefix_append_left hh
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact hg
    · exact ih htail f hf'

private theorem prefixFree_fieldsEncode {α : Type} (fields : List (FieldEnc α))
    (hsep : ∀ a b : α, (∀ f ∈ fields, f.proj a = f.proj b) → a = b) :
    PrefixFree (fieldsEncode fields) := by
  intro a b h
  exact hsep a b (fieldsEncode_prefix_implies fields a b h)

private theorem prefixFree_of_fieldsEncode {α : Type} (spec : α → List Std.U8)
    (fields : List (FieldEnc α))
    (heq : ∀ a, spec a = fieldsEncode fields a)
    (hsep : ∀ a b, (∀ f ∈ fields, f.proj a = f.proj b) → a = b) :
    PrefixFree spec := by
  intro a b h
  rw [heq a, heq b] at h
  exact prefixFree_fieldsEncode fields hsep a b h

private theorem nbyte_ne {a b : Nat} (h : a % 256 ≠ b % 256) :
    nbyte a ≠ nbyte b := fun he => h (congrArg UScalar.val he)

private theorem nbyte_ne_elim {a b : Nat} (h : nbyte a = nbyte b)
    (hne : a % 256 ≠ b % 256) : False :=
  hne (congrArg UScalar.val h)

private def StartsDigit (xs : List Std.U8) : Prop :=
  ∀ b t, xs = b :: t → 48 ≤ b.val ∧ b.val ≤ 57

private theorem startsDigit_append {L R : List Std.U8}
    (hL : StartsDigit L) (hne : L ≠ []) : StartsDigit (L ++ R) := by
  intro b t h
  cases hdec : L with
  | nil => exact False.elim (hne hdec)
  | cons d ds =>
    have hspec : L ++ R = d :: (ds ++ R) := by
      rw [hdec]; rfl
    rw [hspec] at h
    injection h with hd _
    have hdig := hL d ds hdec
    rw [← hd]
    exact hdig

private theorem startsDigit_lenPrefixed (bytes : List Std.U8) :
    StartsDigit (lenPrefixed bytes) := by
  intro b t h
  have h' : decBytes bytes.length ++
      (nbyte 58 :: (bytes ++ (nbyte 59 :: []))) = b :: t := by
    simpa only [lenPrefixed, tag, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using h
  exact head_of_decBytes_append h'

private theorem startsDigit_of_eq_append {X L R : List Std.U8}
    (hX : X = L ++ R) (hL : StartsDigit L) (hne : L ≠ []) : StartsDigit X := by
  rw [hX]
  exact startsDigit_append hL hne

private theorem lenPrefixed_ne_nil (bytes : List Std.U8) : lenPrefixed bytes ≠ [] := by
  intro h
  have hpos := lenPrefixed_length_pos bytes
  rw [h] at hpos
  simp at hpos

private theorem prefixFree_lenPrefixedText :
    PrefixFree (fun t : name.Text => lenPrefixed t.val) := by
  intro a b h
  rcases h with ⟨t, ht⟩
  unfold lenPrefixed at ht
  have hdelim : decBytes a.val.length ++
      (nbyte 58 :: (a.val ++ (nbyte 59 :: t))) =
      decBytes b.val.length ++
      (nbyte 58 :: (b.val ++ (nbyte 59 :: []))) := by
    simpa only [tag, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using ht
  have hopen : ¬ (48 ≤ (nbyte 58).val ∧ (nbyte 58).val ≤ 57) := by
    simp [nbyte]
  obtain ⟨hlen, hAB⟩ :=
    decBytes_delim_eq a.bound b.bound hopen hdelim
  have hAB' : a.val ++ (nbyte 59 :: t) = b.val ++ [nbyte 59] := by
    simpa using hAB
  obtain ⟨hval, _⟩ := List.append_inj hAB' (by simpa using hlen)
  exact Slice.val_inj hval

private theorem prefixFree_textListBracket :
    PrefixFree (fun ts : Slice name.Text =>
      bracketEncoder (nbyte 40) (nbyte 41) (fun t : name.Text => lenPrefixed t.val) ts) := by
  apply bracketEncoder_prefixFree (nbyte 40) (nbyte 41)
    (fun t : name.Text => lenPrefixed t.val) prefixFree_lenPrefixedText
    (fun t => lenPrefixed_ne_nil t.val)
  · simp [nbyte]
  · intro a b t ht hb
    have hdig := startsDigit_lenPrefixed a.val b t ht
    have hb41 : b.val = 41 := by
      rw [hb]; simp [nbyte]
    omega

private theorem classByte_injective : Function.Injective classByte := by
  intro a b h
  cases a <;> cases b <;>
    first
    | rfl
    | (exfalso
       have hv := congrArg UScalar.val h
       simp [classByte, nbyte] at hv
       try omega)

private theorem flagBool_injective :
    Function.Injective (fun b : Bool => nbyte (if b then 49 else 48)) := by
  intro a b h
  cases a <;> cases b <;>
    first
    | rfl
    | (exfalso
       have hv := congrArg UScalar.val h
       simp [nbyte] at hv
       try omega)

private theorem prefixFree_flagBool :
    PrefixFree (fun b : Bool => flag b 49 48) := by
  change PrefixFree (fun b : Bool => [nbyte (if b then 49 else 48)])
  exact prefixFree_single flagBool_injective

private theorem atomSpec_ne_nil (a : domain.Atom) : atomSpec a ≠ [] := by
  cases a <;> simp [atomSpec, tag]

private theorem atomSpec_first_ne (a : domain.Atom) (b : Std.U8) (t : List Std.U8)
    (h : atomSpec a = b :: t) : b.val ≠ 41 := by
  cases a with
  | Literal seg =>
    simp only [atomSpec, tag, List.singleton_append] at h
    injection h with hfirst _
    intro hb
    rw [← hfirst] at hb
    simp [nbyte] at hb
  | Id val =>
    simp only [atomSpec, tag, List.singleton_append] at h
    injection h with hfirst _
    intro hb
    rw [← hfirst] at hb
    simp [nbyte] at hb

private theorem prefixFree_atomSpec : PrefixFree atomSpec := by
  intro a b h
  cases a with
  | Literal x =>
    cases b with
    | Literal y =>
      simp only [atomSpec, tag, List.singleton_append] at h
      have htail := (List.cons_prefix_cons.mp h).2
      have hxy := prefixFree_lenPrefixedText x y htail
      subst y
      rfl
    | Id y =>
      simp only [atomSpec, tag, List.singleton_append] at h
      have hfirst := (List.cons_prefix_cons.mp h).1
      exfalso
      have hv := congrArg UScalar.val hfirst
      simp [nbyte] at hv
  | Id x =>
    cases b with
    | Literal y =>
      simp only [atomSpec, tag, List.singleton_append] at h
      have hfirst := (List.cons_prefix_cons.mp h).1
      exfalso
      have hv := congrArg UScalar.val hfirst
      simp [nbyte] at hv
    | Id y =>
      simp only [atomSpec, tag, List.singleton_append] at h
      have htail := (List.cons_prefix_cons.mp h).2
      have hxy := prefixFree_lenPrefixedText x y htail
      subst y
      rfl

private theorem patternSpec_ne_nil (p : domain.Pattern) : patternSpec p ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  have hpos := decBytes_length_pos' p.atoms.val.length
  simp only [patternSpec, List.length_append, List.length_nil,
    List.length_nil] at hlen
  omega

private theorem patternSpec_first_digit (p : domain.Pattern) (b : Std.U8) (t : List Std.U8)
    (h : patternSpec p = b :: t) : 48 ≤ b.val ∧ b.val ≤ 57 := by
  have h' : decBytes p.atoms.val.length ++
      (tag 40 ++ p.atoms.val.flatMap atomSpec ++ tag 41) = b :: t := by
    simpa only [patternSpec, List.append_assoc] using h
  exact head_of_decBytes_append h'

private theorem prefixFree_patternSpec : PrefixFree patternSpec := by
  intro a b h
  have h' : bracketEncoder (nbyte 40) (nbyte 41) atomSpec a.atoms <+:
      bracketEncoder (nbyte 40) (nbyte 41) atomSpec b.atoms := by
    simpa only [patternSpec, bracketEncoder, tag] using h
  have hopen : ¬ (48 ≤ (nbyte 40).val ∧ (nbyte 40).val ≤ 57) := by
    simp [nbyte]
  have hclose : ∀ (a : domain.Atom) (b : Std.U8) (t : List Std.U8),
      atomSpec a = b :: t → b ≠ nbyte 41 := by
    intro a b t ht hb
    have hne := atomSpec_first_ne a b t ht
    rw [hb] at hne
    simp [nbyte] at hne
  have hatoms := bracketEncoder_prefixFree (nbyte 40) (nbyte 41) atomSpec
    prefixFree_atomSpec atomSpec_ne_nil hopen hclose a.atoms b.atoms h'
  cases a
  cases b
  simp_all

private theorem prefixFree_patternsSpec : PrefixFree patternsSpec := by
  intro a b h
  have h' : bracketEncoder (nbyte 91) (nbyte 93) patternSpec a <+:
      bracketEncoder (nbyte 91) (nbyte 93) patternSpec b := by
    simpa only [patternsSpec, bracketEncoder, tag] using h
  have hopen : ¬ (48 ≤ (nbyte 91).val ∧ (nbyte 91).val ≤ 57) := by
    simp [nbyte]
  have hclose : ∀ (a : domain.Pattern) (b : Std.U8) (t : List Std.U8),
      patternSpec a = b :: t → b ≠ nbyte 93 := by
    intro a b t ht hb
    have hdig := patternSpec_first_digit a b t ht
    have hb93 : b.val = 93 := by
      rw [hb]; simp [nbyte]
    omega
  exact bracketEncoder_prefixFree (nbyte 91) (nbyte 93) patternSpec
    prefixFree_patternSpec patternSpec_ne_nil hopen hclose a b h'

private def permissionField1 : FieldEnc descriptor.Permission :=
  { β := name.Text, proj := fun p => p.key,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def permissionField2 : FieldEnc descriptor.Permission :=
  { β := name.Text, proj := fun p => p.resource_type,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def permissionField3 : FieldEnc descriptor.Permission :=
  { β := name.Text, proj := fun p => p.operation,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def permissionField4 : FieldEnc descriptor.Permission :=
  { β := descriptor.AccessClass, proj := fun p => p.class,
    enc := fun c => [classByte c], hpf := prefixFree_single classByte_injective }
private def permissionField5 : FieldEnc descriptor.Permission :=
  { β := Bool, proj := fun p => p.explicit_only,
    enc := fun b => flag b 49 48, hpf := prefixFree_flagBool }

private def permissionFields : List (FieldEnc descriptor.Permission) :=
  [permissionField1, permissionField2, permissionField3, permissionField4, permissionField5]

private theorem permissionSpec_eq_fieldsEncode (p : descriptor.Permission) :
    permissionSpec p = fieldsEncode permissionFields p := by
  simp [permissionSpec, permissionFields, permissionField1, permissionField2,
    permissionField3, permissionField4, permissionField5, fieldsEncode,
    List.append_assoc]

private theorem prefixFree_permissionSpec : PrefixFree permissionSpec := by
  apply prefixFree_of_fieldsEncode permissionSpec permissionFields permissionSpec_eq_fieldsEncode
  intro a b h
  have h1 : a.key = b.key := h permissionField1 (by simp [permissionFields])
  have h2 : a.resource_type = b.resource_type :=
    h permissionField2 (by simp [permissionFields])
  have h3 : a.operation = b.operation := h permissionField3 (by simp [permissionFields])
  have h4 : a.class = b.class := h permissionField4 (by simp [permissionFields])
  have h5 : a.explicit_only = b.explicit_only :=
    h permissionField5 (by simp [permissionFields])
  cases a
  cases b
  simp_all

private theorem startsDigit_permissionSpec (p : descriptor.Permission) :
    StartsDigit (permissionSpec p) := by
  have heq : permissionSpec p =
      lenPrefixed p.key.val ++
        (lenPrefixed p.resource_type.val ++
          (lenPrefixed p.operation.val ++
            ([classByte p.class] ++ flag p.explicit_only 49 48))) := by
    simp only [permissionSpec, List.append_assoc]
  apply startsDigit_of_eq_append heq (startsDigit_lenPrefixed _)
  exact lenPrefixed_ne_nil _

private def bracketedTexts (ts : Slice name.Text) : List Std.U8 :=
  bracketEncoder (nbyte 40) (nbyte 41) (fun t : name.Text => lenPrefixed t.val) ts

private theorem prefixFree_bracketedTexts : PrefixFree bracketedTexts := by
  intro a b h
  exact prefixFree_textListBracket a b h

private theorem bracketEncoder_eq_bracketedTexts (ts : Slice name.Text) :
    decBytes ts.val.length ++ tag 40 ++
      ts.val.flatMap (fun t : name.Text => lenPrefixed t.val) ++ tag 41 =
      bracketedTexts ts := by
  simp only [bracketedTexts, bracketEncoder, tag, List.append_assoc]

private theorem prefixFree_bindingTargetSpec : PrefixFree bindingTargetSpec := by
  intro a b h
  cases a with
  | Root =>
    cases b with
    | Root => rfl
    | Resource y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
    | Parent y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
    | ParentOf y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
  | Resource x =>
    cases b with
    | Root =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
    | Resource y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      have htail := (List.cons_prefix_cons.mp h).2
      have hxy := prefixFree_lenPrefixedText x y htail
      subst y
      rfl
    | Parent y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
    | ParentOf y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
  | Parent x =>
    cases b with
    | Root =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
    | Resource y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
    | Parent y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      have htail := (List.cons_prefix_cons.mp h).2
      have hxy := prefixFree_lenPrefixedText x y htail
      subst y
      rfl
    | ParentOf y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
  | ParentOf x =>
    cases b with
    | Root =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
    | Resource y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
    | Parent y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h).1
      simp [nbyte] at hv
    | ParentOf y =>
      simp only [bindingTargetSpec, tag, List.singleton_append] at h
      have htail := (List.cons_prefix_cons.mp h).2
      have hxy := prefixFree_lenPrefixedText x y htail
      subst y
      rfl

private def bindingField1 : FieldEnc descriptor.Binding :=
  { β := descriptor.Target, proj := fun b => b.target,
    enc := bindingTargetSpec, hpf := prefixFree_bindingTargetSpec }
private def bindingField2 : FieldEnc descriptor.Binding :=
  { β := Slice domain.Pattern, proj := fun b => b.patterns,
    enc := patternsSpec, hpf := prefixFree_patternsSpec }
private def bindingField3 : FieldEnc descriptor.Binding :=
  { β := Bool, proj := fun b => b.per_item,
    enc := fun v => flag v 49 48, hpf := prefixFree_flagBool }
private def bindingField4 : FieldEnc descriptor.Binding :=
  { β := Slice name.Text, proj := fun b => b.wildcard_variables,
    enc := bracketedTexts, hpf := prefixFree_bracketedTexts }

private def bindingFields : List (FieldEnc descriptor.Binding) :=
  [bindingField1, bindingField2, bindingField3, bindingField4]

private theorem bindingSpec_eq_fieldsEncode (b : descriptor.Binding) :
    bindingSpec b = fieldsEncode bindingFields b := by
  rcases b with ⟨target, patterns, perItem, wildcards⟩
  simp only [bindingSpec, bindingFields, bindingField1, bindingField2, bindingField3,
    bindingField4, fieldsEncode, bracketedTexts, bracketEncoder, tag,
    List.append_assoc, List.append_nil]

private theorem prefixFree_bindingSpec : PrefixFree bindingSpec := by
  apply prefixFree_of_fieldsEncode bindingSpec bindingFields bindingSpec_eq_fieldsEncode
  intro a b h
  have h1 : a.target = b.target := h bindingField1 (by simp [bindingFields])
  have h2 : a.patterns = b.patterns := h bindingField2 (by simp [bindingFields])
  have h3 : a.per_item = b.per_item := h bindingField3 (by simp [bindingFields])
  have h4 : a.wildcard_variables = b.wildcard_variables :=
    h bindingField4 (by simp [bindingFields])
  cases a
  cases b
  simp_all

private theorem prefixFree_dispositionSpec : PrefixFree dispositionSpec := by
  intro a b h
  cases a with
  | Requirements =>
    cases b with
    | Requirements => rfl
    | HandlerPolicy y =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
    | Unimplemented =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
    | Undeclared =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
  | HandlerPolicy x =>
    cases b with
    | Requirements =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
    | HandlerPolicy y =>
      simp [dispositionSpec, tag] at h
      have hxy := prefixFree_lenPrefixedText x y h
      subst y
      rfl
    | Unimplemented =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
    | Undeclared =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
  | Unimplemented =>
    cases b with
    | Requirements =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
    | HandlerPolicy y =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
    | Unimplemented => rfl
    | Undeclared =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
  | Undeclared =>
    cases b with
    | Requirements =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
    | HandlerPolicy y =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
    | Unimplemented =>
      simp [dispositionSpec, tag] at h
      first
      | exact False.elim (nbyte_ne_elim h (by decide))
      | exact False.elim (nbyte_ne_elim h.1 (by decide))
    | Undeclared => rfl

private theorem prefixFree_itemFilterSpec : PrefixFree itemFilterSpec := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some pb =>
      have h' : ([nbyte 45] : List Std.U8) <+: (nbyte 70 :: permissionSpec pb) := h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h').1
      simp [nbyte] at hv
  | some pa =>
    cases b with
    | none =>
      have h' : (nbyte 70 :: permissionSpec pa) <+: ([nbyte 45] : List Std.U8) := h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h').1
      simp [nbyte] at hv
    | some pb =>
      have h' : (nbyte 70 :: permissionSpec pa) <+: (nbyte 70 :: permissionSpec pb) := h
      have htail := (List.cons_prefix_cons.mp h').2
      have hab := prefixFree_permissionSpec pa pb htail
      subst pb
      rfl

private def requirementCondSpec : Option name.Text → List Std.U8
  | none => tag 45
  | some c => tag 67 ++ lenPrefixed c.val

private theorem prefixFree_requirementCondSpec : PrefixFree requirementCondSpec := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some cb =>
      have h' : ([nbyte 45] : List Std.U8) <+: (nbyte 67 :: lenPrefixed cb.val) := h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h').1
      simp [nbyte] at hv
  | some ca =>
    cases b with
    | none =>
      have h' : (nbyte 67 :: lenPrefixed ca.val) <+: ([nbyte 45] : List Std.U8) := h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h').1
      simp [nbyte] at hv
    | some cb =>
      have h' : (nbyte 67 :: lenPrefixed ca.val) <+: (nbyte 67 :: lenPrefixed cb.val) := h
      have htail := (List.cons_prefix_cons.mp h').2
      have hab := prefixFree_lenPrefixedText ca cb htail
      subst cb
      rfl

private def requirementField1 : FieldEnc descriptor.Requirement :=
  { β := descriptor.Permission, proj := fun r => r.permission,
    enc := permissionSpec, hpf := prefixFree_permissionSpec }
private def requirementField2 : FieldEnc descriptor.Requirement :=
  { β := descriptor.Binding, proj := fun r => r.binding,
    enc := bindingSpec, hpf := prefixFree_bindingSpec }
private def requirementField3 : FieldEnc descriptor.Requirement :=
  { β := Option name.Text, proj := fun r => r.condition,
    enc := requirementCondSpec, hpf := prefixFree_requirementCondSpec }

private def requirementFields : List (FieldEnc descriptor.Requirement) :=
  [requirementField1, requirementField2, requirementField3]

private theorem requirementSpec_eq_fieldsEncode (r : descriptor.Requirement) :
    requirementSpec r = fieldsEncode requirementFields r := by
  rcases r with ⟨perm, bnd, cond⟩
  cases cond with
  | none =>
    simp [requirementSpec, requirementCondSpec, requirementFields,
      requirementField1, requirementField2, requirementField3, fieldsEncode,
      tag, List.append_assoc]
  | some c =>
    simp [requirementSpec, requirementCondSpec, requirementFields,
      requirementField1, requirementField2, requirementField3, fieldsEncode,
      tag, List.append_assoc]

private theorem prefixFree_requirementSpec : PrefixFree requirementSpec := by
  apply prefixFree_of_fieldsEncode requirementSpec requirementFields requirementSpec_eq_fieldsEncode
  intro a b h
  have h1 : a.permission = b.permission := h requirementField1 (by simp [requirementFields])
  have h2 : a.binding = b.binding := h requirementField2 (by simp [requirementFields])
  have h3 : a.condition = b.condition := h requirementField3 (by simp [requirementFields])
  cases a
  cases b
  simp_all

private theorem requirementSpec_ne_nil (r : descriptor.Requirement) :
    requirementSpec r ≠ [] := by
  intro h
  have hpos := requirementSpec_length_pos r
  rw [h] at hpos
  simp at hpos

private theorem startsDigit_requirementSpec (r : descriptor.Requirement) :
    StartsDigit (requirementSpec r) := by
  rcases r with ⟨perm, bnd, cond⟩
  have hpermNe : permissionSpec perm ≠ [] := by
    intro h
    have hpos := permissionSpec_length_pos perm
    rw [h] at hpos
    simp at hpos
  cases cond with
  | none =>
    have heq : requirementSpec ⟨perm, bnd, none⟩ =
        permissionSpec perm ++ (bindingSpec bnd ++ tag 45) := by
      simp [requirementSpec, List.append_assoc]
    exact startsDigit_of_eq_append heq (startsDigit_permissionSpec perm) hpermNe
  | some c =>
    have heq : requirementSpec ⟨perm, bnd, some c⟩ =
        permissionSpec perm ++ (bindingSpec bnd ++ (tag 67 ++ lenPrefixed c.val)) := by
      simp [requirementSpec, tag, List.append_assoc]
    exact startsDigit_of_eq_append heq (startsDigit_permissionSpec perm) hpermNe

private theorem prefixFree_requirementsSpec : PrefixFree requirementsSpec := by
  intro a b h
  have h' : bracketEncoder (nbyte 91) (nbyte 93) requirementSpec a <+:
      bracketEncoder (nbyte 91) (nbyte 93) requirementSpec b := by
    simpa only [requirementsSpec, bracketEncoder, tag] using h
  have hopen : ¬ (48 ≤ (nbyte 91).val ∧ (nbyte 91).val ≤ 57) := by
    simp [nbyte]
  have hclose : ∀ (a : descriptor.Requirement) (b : Std.U8) (t : List Std.U8),
      requirementSpec a = b :: t → b ≠ nbyte 93 := by
    intro a b t ht hb
    have hdig := startsDigit_requirementSpec a b t ht
    have hb93 : b.val = 93 := by
      rw [hb]; simp [nbyte]
    omega
  exact bracketEncoder_prefixFree (nbyte 91) (nbyte 93) requirementSpec
    prefixFree_requirementSpec requirementSpec_ne_nil hopen hclose a b h'

private def partialByte : descriptor.PartialSuccess → Std.U8
  | .Never => nbyte 78
  | .Always => nbyte 65
  | .RequestSelected => nbyte 81

private theorem partialByte_injective : Function.Injective partialByte := by
  intro a b h
  cases a <;> cases b <;>
    first
    | rfl
    | exact False.elim (nbyte_ne_elim h (by decide))

private theorem prefixFree_partialByte :
    PrefixFree (fun p : descriptor.PartialSuccess => [partialByte p]) :=
  prefixFree_single partialByte_injective

private def batchParentSpec : Option descriptor.Binding → List Std.U8
  | none => tag 45
  | some b => tag 80 ++ bindingSpec b

private theorem prefixFree_batchParentSpec : PrefixFree batchParentSpec := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some pb =>
      have h' : ([nbyte 45] : List Std.U8) <+: (nbyte 80 :: bindingSpec pb) := h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h').1 (by decide))
  | some pa =>
    cases b with
    | none =>
      have h' : (nbyte 80 :: bindingSpec pa) <+: ([nbyte 45] : List Std.U8) := h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h').1 (by decide))
    | some pb =>
      have h' : (nbyte 80 :: bindingSpec pa) <+: (nbyte 80 :: bindingSpec pb) := h
      have htail := (List.cons_prefix_cons.mp h').2
      have hab := prefixFree_bindingSpec pa pb htail
      subst pb
      rfl

private def batchPayload (b : descriptor.Batch) : List Std.U8 :=
  lenPrefixed b.items.val ++ batchParentSpec b.parent ++
    bracketedTexts b.hoisted ++ [partialByte b.partial]

private def batchField1 : FieldEnc descriptor.Batch :=
  { β := name.Text, proj := fun b => b.items,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def batchField2 : FieldEnc descriptor.Batch :=
  { β := Option descriptor.Binding, proj := fun b => b.parent,
    enc := batchParentSpec, hpf := prefixFree_batchParentSpec }
private def batchField3 : FieldEnc descriptor.Batch :=
  { β := Slice name.Text, proj := fun b => b.hoisted,
    enc := bracketedTexts, hpf := prefixFree_bracketedTexts }
private def batchField4 : FieldEnc descriptor.Batch :=
  { β := descriptor.PartialSuccess, proj := fun b => b.partial,
    enc := fun p => [partialByte p], hpf := prefixFree_partialByte }

private def batchFields : List (FieldEnc descriptor.Batch) :=
  [batchField1, batchField2, batchField3, batchField4]

private theorem batchPayload_eq_fieldsEncode (b : descriptor.Batch) :
    batchPayload b = fieldsEncode batchFields b := by
  rcases b with ⟨items, parent, hoisted, part⟩
  simp only [batchPayload, batchFields, batchField1, batchField2, batchField3,
    batchField4, fieldsEncode, List.append_assoc, List.append_nil]

private theorem prefixFree_batchPayload : PrefixFree batchPayload := by
  apply prefixFree_of_fieldsEncode batchPayload batchFields batchPayload_eq_fieldsEncode
  intro a b h
  have h1 : a.items = b.items := h batchField1 (by simp [batchFields])
  have h2 : a.parent = b.parent := h batchField2 (by simp [batchFields])
  have h3 : a.hoisted = b.hoisted := h batchField3 (by simp [batchFields])
  have h4 : a.partial = b.partial := h batchField4 (by simp [batchFields])
  cases a
  cases b
  simp_all

private theorem batchSpec_none_eq : batchSpec none = [nbyte 45] := by
  simp only [batchSpec, tag]

private theorem batchSpec_some_eq (b : descriptor.Batch) :
    batchSpec (some b) = nbyte 66 :: batchPayload b := by
  rcases b with ⟨items, parent, hoisted, part⟩
  cases parent with
  | none =>
    cases part <;>
      simp [batchSpec, tag, batchPayload, bracketedTexts, bracketEncoder,
        partialByte, batchParentSpec]
  | some bnd =>
    cases part <;>
      simp [batchSpec, tag, batchPayload, bracketedTexts, bracketEncoder,
        partialByte, batchParentSpec]

private theorem prefixFree_batchSpec : PrefixFree batchSpec := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some pb =>
      rw [batchSpec_none_eq, batchSpec_some_eq] at h
      have h' : ([nbyte 45] : List Std.U8) <+: (nbyte 66 :: batchPayload pb) := h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h').1 (by decide))
  | some pa =>
    cases b with
    | none =>
      rw [batchSpec_some_eq, batchSpec_none_eq] at h
      have h' : (nbyte 66 :: batchPayload pa) <+: ([nbyte 45] : List Std.U8) := h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h').1 (by decide))
    | some pb =>
      rw [batchSpec_some_eq, batchSpec_some_eq] at h
      have h' : (nbyte 66 :: batchPayload pa) <+: (nbyte 66 :: batchPayload pb) := h
      have htail := (List.cons_prefix_cons.mp h').2
      have hab := prefixFree_batchPayload pa pb htail
      subst pb
      rfl

private theorem standardByte_injective : Function.Injective standardByte := by
  intro a b h
  cases a <;> cases b <;>
    first
    | rfl
    | exact False.elim (nbyte_ne_elim h (by decide))

private theorem prefixFree_standardByte :
    PrefixFree (fun s : descriptor.Standard => [standardByte s]) :=
  prefixFree_single standardByte_injective

private def addressPayload (address : descriptor.Address) : List Std.U8 :=
  standardByte address.operation :: (lenPrefixed address.resource_type.val ++
    bindingSpec address.binding)

private def addressField1 : FieldEnc descriptor.Address :=
  { β := descriptor.Standard, proj := fun a => a.operation,
    enc := fun s => [standardByte s], hpf := prefixFree_standardByte }
private def addressField2 : FieldEnc descriptor.Address :=
  { β := name.Text, proj := fun a => a.resource_type,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def addressField3 : FieldEnc descriptor.Address :=
  { β := descriptor.Binding, proj := fun a => a.binding,
    enc := bindingSpec, hpf := prefixFree_bindingSpec }

private def addressFields : List (FieldEnc descriptor.Address) :=
  [addressField1, addressField2, addressField3]

private theorem addressPayload_eq_fieldsEncode (address : descriptor.Address) :
    addressPayload address = fieldsEncode addressFields address := by
  rcases address with ⟨op, rt, bnd⟩
  simp only [addressPayload, addressFields, addressField1, addressField2,
    addressField3, fieldsEncode, List.append_nil, List.singleton_append]

private theorem prefixFree_addressPayload : PrefixFree addressPayload := by
  apply prefixFree_of_fieldsEncode addressPayload addressFields addressPayload_eq_fieldsEncode
  intro a b h
  have h1 : a.operation = b.operation := h addressField1 (by simp [addressFields])
  have h2 : a.resource_type = b.resource_type := h addressField2 (by simp [addressFields])
  have h3 : a.binding = b.binding := h addressField3 (by simp [addressFields])
  cases a
  cases b
  simp_all

private theorem addressSpec_none_eq : addressSpec none = [nbyte 45] := by
  simp only [addressSpec, tag]

private theorem addressSpec_some_eq (a : descriptor.Address) :
    addressSpec (some a) = nbyte 65 :: addressPayload a := by
  simp [addressSpec, tag, addressPayload]

private theorem prefixFree_addressSpec : PrefixFree addressSpec := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some pb =>
      rw [addressSpec_none_eq, addressSpec_some_eq] at h
      have h' : ([nbyte 45] : List Std.U8) <+: (nbyte 65 :: addressPayload pb) := h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h').1 (by decide))
  | some pa =>
    cases b with
    | none =>
      rw [addressSpec_some_eq, addressSpec_none_eq] at h
      have h' : (nbyte 65 :: addressPayload pa) <+: ([nbyte 45] : List Std.U8) := h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h').1 (by decide))
    | some pb =>
      rw [addressSpec_some_eq, addressSpec_some_eq] at h
      have h' : (nbyte 65 :: addressPayload pa) <+: (nbyte 65 :: addressPayload pb) := h
      have htail := (List.cons_prefix_cons.mp h').2
      have hab := prefixFree_addressPayload pa pb htail
      subst pb
      rfl

private theorem writeByte_injective : Function.Injective writeByte := by
  intro a b h
  cases a <;> cases b <;>
    first
    | rfl
    | (exfalso
       have hv := congrArg UScalar.val h
       simp [writeByte, nbyte] at hv
       try omega)

private theorem prefixFree_writeByteSingle :
    PrefixFree (fun w : guards.Write => [writeByte w]) :=
  prefixFree_single writeByte_injective

private theorem prefixFree_flag {yes no : Nat} (hne : yes % 256 ≠ no % 256) :
    PrefixFree (fun b : Bool => flag b yes no) := by
  have hinj : Function.Injective (fun b : Bool => nbyte (if b then yes else no)) := by
    intro a b h
    cases a <;> cases b <;>
      first
      | rfl
      | (exfalso
         have hv := congrArg UScalar.val h
         simp [nbyte] at hv
         exact hne hv)
      | (exfalso
         have hv := congrArg UScalar.val h
         simp [nbyte] at hv
         exact hne hv.symm)
  exact prefixFree_single hinj

private def oneofSpec : Option name.Text → List Std.U8
  | none => tag 48
  | some t => tag 49 ++ lenPrefixed t.val

private theorem oneofSpec_none_eq : oneofSpec none = [nbyte 48] := by
  simp [oneofSpec, tag]

private theorem oneofSpec_some_eq (t : name.Text) :
    oneofSpec (some t) = nbyte 49 :: lenPrefixed t.val := by
  simp [oneofSpec, tag]

private theorem prefixFree_oneofSpec : PrefixFree oneofSpec := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some tb =>
      rw [oneofSpec_none_eq, oneofSpec_some_eq] at h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h).1 (by decide))
  | some ta =>
    cases b with
    | none =>
      rw [oneofSpec_some_eq, oneofSpec_none_eq] at h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h).1 (by decide))
    | some tb =>
      rw [oneofSpec_some_eq, oneofSpec_some_eq] at h
      have htail := (List.cons_prefix_cons.mp h).2
      have hab := prefixFree_lenPrefixedText ta tb htail
      subst tb
      rfl

private def guardSpec : Option descriptor.Permission → List Std.U8
  | none => tag 45
  | some p => tag 103 ++ permissionSpec p

private theorem guardSpec_none_eq : guardSpec none = [nbyte 45] := by
  simp [guardSpec, tag]

private theorem guardSpec_some_eq (p : descriptor.Permission) :
    guardSpec (some p) = nbyte 103 :: permissionSpec p := by
  simp [guardSpec, tag]

private theorem prefixFree_guardSpec : PrefixFree guardSpec := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some pb =>
      rw [guardSpec_none_eq, guardSpec_some_eq] at h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h).1 (by decide))
  | some pa =>
    cases b with
    | none =>
      rw [guardSpec_some_eq, guardSpec_none_eq] at h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h).1 (by decide))
    | some pb =>
      rw [guardSpec_some_eq, guardSpec_some_eq] at h
      have htail := (List.cons_prefix_cons.mp h).2
      have hab := prefixFree_permissionSpec pa pb htail
      subst pb
      rfl

private def guardField1 : FieldEnc guards.Field :=
  { β := name.Text, proj := fun f => f.path,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def guardField2 : FieldEnc guards.Field :=
  { β := Bool, proj := fun f => f.message,
    enc := fun b => flag b 109 115,
    hpf := prefixFree_flag (by decide : 109 % 256 ≠ 115 % 256) }
private def guardField3 : FieldEnc guards.Field :=
  { β := Bool, proj := fun f => f.collection,
    enc := fun b => flag b 99 49,
    hpf := prefixFree_flag (by decide : 99 % 256 ≠ 49 % 256) }
private def guardField4 : FieldEnc guards.Field :=
  { β := Bool, proj := fun f => f.map,
    enc := fun b => flag b 109 49,
    hpf := prefixFree_flag (by decide : 109 % 256 ≠ 49 % 256) }
private def guardField5 : FieldEnc guards.Field :=
  { β := Bool, proj := fun f => f.output_only,
    enc := fun b => flag b 111 119,
    hpf := prefixFree_flag (by decide : 111 % 256 ≠ 119 % 256) }
private def guardField6 : FieldEnc guards.Field :=
  { β := Option name.Text, proj := fun f => f.oneof,
    enc := oneofSpec, hpf := prefixFree_oneofSpec }
private def guardField7 : FieldEnc guards.Field :=
  { β := Option descriptor.Permission, proj := fun f => f.guard,
    enc := guardSpec, hpf := prefixFree_guardSpec }

private def guardEncFields : List (FieldEnc guards.Field) :=
  [guardField1, guardField2, guardField3, guardField4, guardField5,
    guardField6, guardField7]

private theorem writerFieldSpec_eq_fieldsEncode (f : guards.Field) :
    writerFieldSpec f = fieldsEncode guardEncFields f := by
  rcases f with ⟨path, message, collection, mapFlag, outputOnly, oneof, guard⟩
  cases oneof <;> cases guard <;>
    simp only [writerFieldSpec, guardEncFields, guardField1, guardField2,
      guardField3, guardField4, guardField5, guardField6, guardField7,
      fieldsEncode, oneofSpec, guardSpec, tag, List.append_assoc,
      List.append_nil]

private theorem prefixFree_writerFieldSpec : PrefixFree writerFieldSpec := by
  apply prefixFree_of_fieldsEncode writerFieldSpec guardEncFields
    writerFieldSpec_eq_fieldsEncode
  intro a b h
  have h1 : a.path = b.path := h guardField1 (by simp [guardEncFields])
  have h2 : a.message = b.message := h guardField2 (by simp [guardEncFields])
  have h3 : a.collection = b.collection := h guardField3 (by simp [guardEncFields])
  have h4 : a.map = b.map := h guardField4 (by simp [guardEncFields])
  have h5 : a.output_only = b.output_only := h guardField5 (by simp [guardEncFields])
  have h6 : a.oneof = b.oneof := h guardField6 (by simp [guardEncFields])
  have h7 : a.guard = b.guard := h guardField7 (by simp [guardEncFields])
  cases a
  cases b
  simp_all

private theorem writerFieldSpec_ne_nil (f : guards.Field) :
    writerFieldSpec f ≠ [] := by
  rw [writerFieldSpec_eq_fieldsEncode]
  unfold guardEncFields fieldsEncode guardField1
  intro h
  have hpos := lenPrefixed_length_pos f.path.val
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_nil] at hlen
  omega

private theorem startsDigit_writerFieldSpec (f : guards.Field) :
    StartsDigit (writerFieldSpec f) := by
  rw [writerFieldSpec_eq_fieldsEncode]
  unfold guardEncFields fieldsEncode guardField1
  exact startsDigit_append (startsDigit_lenPrefixed f.path.val)
    (lenPrefixed_ne_nil f.path.val)

private def writerFieldsBracket (fs : Slice guards.Field) : List Std.U8 :=
  bracketEncoder (nbyte 123) (nbyte 125) writerFieldSpec fs

private theorem prefixFree_writerFieldsBracket :
    PrefixFree writerFieldsBracket := by
  apply bracketEncoder_prefixFree (nbyte 123) (nbyte 125) writerFieldSpec
    prefixFree_writerFieldSpec writerFieldSpec_ne_nil
  · simp [nbyte]
  · intro a b t ht hb
    have hdig := startsDigit_writerFieldSpec a b t ht
    have hb125 : b.val = 125 := by
      rw [hb]; simp [nbyte]
    omega

private def writerFieldOpEnc : FieldEnc guards.Writer :=
  { β := guards.Write, proj := fun w => w.operation,
    enc := fun op => [writeByte op], hpf := prefixFree_writeByteSingle }
private def writerFieldUpsertEnc : FieldEnc guards.Writer :=
  { β := Bool, proj := fun w => w.upsert_declared,
    enc := fun b => flag b 49 48, hpf := prefixFree_flagBool }
private def writerFieldBodyEnc : FieldEnc guards.Writer :=
  { β := name.Text, proj := fun w => w.body,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def writerFieldBindingEnc : FieldEnc guards.Writer :=
  { β := descriptor.Binding, proj := fun w => w.binding,
    enc := bindingSpec, hpf := prefixFree_bindingSpec }
private def writerFieldFieldsEnc : FieldEnc guards.Writer :=
  { β := Slice guards.Field, proj := fun w => w.fields,
    enc := writerFieldsBracket, hpf := prefixFree_writerFieldsBracket }

private def writerEncFields : List (FieldEnc guards.Writer) :=
  [writerFieldOpEnc, writerFieldUpsertEnc, writerFieldBodyEnc,
    writerFieldBindingEnc, writerFieldFieldsEnc]

private theorem writerSpec_none_eq : writerSpec none = [nbyte 45] := by
  simp [writerSpec, tag]

private theorem writerSpec_some_eq (w : guards.Writer) :
    writerSpec (some w) = fieldsEncode writerEncFields w := by
  rcases w with ⟨op, body, bnd, fields, upsert⟩
  simp only [writerSpec, writerEncFields, writerFieldOpEnc, writerFieldUpsertEnc,
    writerFieldBodyEnc, writerFieldBindingEnc, writerFieldFieldsEnc,
    fieldsEncode, writerFieldsBracket, bracketEncoder, tag, List.append_assoc,
    List.append_nil]

private theorem writerEncFields_separating :
    ∀ a b : guards.Writer,
      (∀ f ∈ writerEncFields, f.proj a = f.proj b) → a = b := by
  intro a b h
  have h1 : a.operation = b.operation :=
    h writerFieldOpEnc (by simp [writerEncFields])
  have h2 : a.upsert_declared = b.upsert_declared :=
    h writerFieldUpsertEnc (by simp [writerEncFields])
  have h3 : a.body = b.body :=
    h writerFieldBodyEnc (by simp [writerEncFields])
  have h4 : a.binding = b.binding :=
    h writerFieldBindingEnc (by simp [writerEncFields])
  have h5 : a.fields = b.fields :=
    h writerFieldFieldsEnc (by simp [writerEncFields])
  cases a
  cases b
  simp_all

private theorem writeByte_ne_nbyte45 (op : guards.Write) :
    writeByte op ≠ nbyte 45 := by
  cases op with
  | Create => intro h; exact nbyte_ne_elim h (by decide)
  | Update => intro h; exact nbyte_ne_elim h (by decide)
  | Replace => intro h; exact nbyte_ne_elim h (by decide)

private theorem prefixFree_writerSpec : PrefixFree writerSpec := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some wb =>
      rw [writerSpec_none_eq, writerSpec_some_eq] at h
      unfold writerEncFields fieldsEncode writerFieldOpEnc at h
      have h' : ([nbyte 45] : List Std.U8) <+:
          (writeByte wb.operation :: fieldsEncode [writerFieldUpsertEnc,
            writerFieldBodyEnc, writerFieldBindingEnc, writerFieldFieldsEnc] wb) := h
      have heq := (List.cons_prefix_cons.mp h').1
      exact False.elim (writeByte_ne_nbyte45 wb.operation heq.symm)
  | some wa =>
    cases b with
    | none =>
      rw [writerSpec_some_eq, writerSpec_none_eq] at h
      unfold writerEncFields fieldsEncode writerFieldOpEnc at h
      have h' : (writeByte wa.operation :: fieldsEncode [writerFieldUpsertEnc,
            writerFieldBodyEnc, writerFieldBindingEnc, writerFieldFieldsEnc] wa) <+:
          ([nbyte 45] : List Std.U8) := h
      have heq := (List.cons_prefix_cons.mp h').1
      exact False.elim (writeByte_ne_nbyte45 wa.operation heq)
    | some wb =>
      rw [writerSpec_some_eq, writerSpec_some_eq] at h
      exact congrArg some
        (prefixFree_fieldsEncode writerEncFields writerEncFields_separating wa wb h)

private theorem effectByte_injective : Function.Injective effectByte := by
  intro a b h
  cases a <;> cases b <;>
    first
    | rfl
    | (exfalso
       have hv := congrArg UScalar.val h
       simp [effectByte, nbyte] at hv
       try omega)

private theorem prefixFree_effectByteSingle :
    PrefixFree (fun e : descriptor.MethodEffect => [effectByte e]) :=
  prefixFree_single effectByte_injective

private def methodFieldRpc : FieldEnc descriptor.Method :=
  { β := name.Text, proj := fun m => m.rpc,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def methodFieldInput : FieldEnc descriptor.Method :=
  { β := name.Text, proj := fun m => m.input,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def methodFieldDisposition : FieldEnc descriptor.Method :=
  { β := descriptor.Disposition, proj := fun m => m.disposition,
    enc := dispositionSpec, hpf := prefixFree_dispositionSpec }
private def methodFieldEffect : FieldEnc descriptor.Method :=
  { β := descriptor.MethodEffect, proj := fun m => m.effect,
    enc := fun e => [effectByte e], hpf := prefixFree_effectByteSingle }
private def methodFieldServerStreaming : FieldEnc descriptor.Method :=
  { β := Bool, proj := fun m => m.server_streaming,
    enc := fun b => flag b 83 85,
    hpf := prefixFree_flag (by decide : 83 % 256 ≠ 85 % 256) }
private def methodFieldRequirements : FieldEnc descriptor.Method :=
  { β := Slice descriptor.Requirement, proj := fun m => m.requirements,
    enc := requirementsSpec, hpf := prefixFree_requirementsSpec }
private def methodFieldItemFilter : FieldEnc descriptor.Method :=
  { β := Option descriptor.Permission, proj := fun m => m.item_filter,
    enc := itemFilterSpec, hpf := prefixFree_itemFilterSpec }
private def methodFieldBatch : FieldEnc descriptor.Method :=
  { β := Option descriptor.Batch, proj := fun m => m.batch,
    enc := batchSpec, hpf := prefixFree_batchSpec }
private def methodFieldAddress : FieldEnc descriptor.Method :=
  { β := Option descriptor.Address, proj := fun m => m.address,
    enc := addressSpec, hpf := prefixFree_addressSpec }
private def methodFieldWriter : FieldEnc descriptor.Method :=
  { β := Option guards.Writer, proj := fun m => m.writer,
    enc := writerSpec, hpf := prefixFree_writerSpec }

private def methodFields : List (FieldEnc descriptor.Method) :=
  [methodFieldRpc, methodFieldInput, methodFieldDisposition, methodFieldEffect,
    methodFieldServerStreaming, methodFieldRequirements, methodFieldItemFilter,
    methodFieldBatch, methodFieldAddress, methodFieldWriter]

private theorem methodSpec_eq_fieldsEncode (m : descriptor.Method) :
    methodSpec m = fieldsEncode methodFields m := by
  rcases m with ⟨rpc, input, disposition, effect, requirements, address, batch,
    itemFilter, serverStreaming, writer⟩
  simp only [methodSpec, methodFields, methodFieldRpc, methodFieldInput,
    methodFieldDisposition, methodFieldEffect, methodFieldServerStreaming,
    methodFieldRequirements, methodFieldItemFilter, methodFieldBatch,
    methodFieldAddress, methodFieldWriter, fieldsEncode, List.append_assoc,
    List.append_nil]

private theorem prefixFree_methodSpec : PrefixFree methodSpec := by
  apply prefixFree_of_fieldsEncode methodSpec methodFields methodSpec_eq_fieldsEncode
  intro a b h
  have h1 : a.rpc = b.rpc := h methodFieldRpc (by simp [methodFields])
  have h2 : a.input = b.input := h methodFieldInput (by simp [methodFields])
  have h3 : a.disposition = b.disposition :=
    h methodFieldDisposition (by simp [methodFields])
  have h4 : a.effect = b.effect := h methodFieldEffect (by simp [methodFields])
  have h5 : a.server_streaming = b.server_streaming :=
    h methodFieldServerStreaming (by simp [methodFields])
  have h6 : a.requirements = b.requirements :=
    h methodFieldRequirements (by simp [methodFields])
  have h7 : a.item_filter = b.item_filter :=
    h methodFieldItemFilter (by simp [methodFields])
  have h8 : a.batch = b.batch := h methodFieldBatch (by simp [methodFields])
  have h9 : a.address = b.address :=
    h methodFieldAddress (by simp [methodFields])
  have h10 : a.writer = b.writer := h methodFieldWriter (by simp [methodFields])
  cases a
  cases b
  simp_all

private theorem methodSpec_ne_nil (m : descriptor.Method) : methodSpec m ≠ [] := by
  rw [methodSpec_eq_fieldsEncode]
  unfold methodFields fieldsEncode methodFieldRpc
  intro h
  have hpos := lenPrefixed_length_pos m.rpc.val
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_nil] at hlen
  omega

private theorem startsDigit_methodSpec (m : descriptor.Method) :
    StartsDigit (methodSpec m) := by
  rw [methodSpec_eq_fieldsEncode]
  unfold methodFields fieldsEncode methodFieldRpc
  exact startsDigit_append (startsDigit_lenPrefixed m.rpc.val)
    (lenPrefixed_ne_nil m.rpc.val)

private theorem prefixFree_methodsSpec : PrefixFree methodsSpec := by
  intro a b h
  have h' : tag 77 ++ bracketEncoder (nbyte 91) (nbyte 93) methodSpec a <+:
      tag 77 ++ bracketEncoder (nbyte 91) (nbyte 93) methodSpec b := by
    simpa only [methodsSpec, bracketEncoder, tag, List.append_assoc] using h
  have hbr : bracketEncoder (nbyte 91) (nbyte 93) methodSpec a <+:
      bracketEncoder (nbyte 91) (nbyte 93) methodSpec b :=
    prefix_of_prefix_append_left h'
  have hopen : ¬ (48 ≤ (nbyte 91).val ∧ (nbyte 91).val ≤ 57) := by
    simp [nbyte]
  have hclose : ∀ (m : descriptor.Method) (b : Std.U8) (t : List Std.U8),
      methodSpec m = b :: t → b ≠ nbyte 93 := by
    intro m b t ht hb
    have hdig := startsDigit_methodSpec m b t ht
    have hb93 : b.val = 93 := by
      rw [hb]; simp [nbyte]
    omega
  exact bracketEncoder_prefixFree (nbyte 91) (nbyte 93) methodSpec
    prefixFree_methodSpec methodSpec_ne_nil hopen hclose a b hbr

private theorem permissionSpec_ne_nil (p : descriptor.Permission) :
    permissionSpec p ≠ [] := by
  intro h
  have hpos := permissionSpec_length_pos p
  rw [h] at hpos
  simp at hpos

private def keyField1 : FieldEnc descriptor.Key :=
  { β := descriptor.Permission, proj := fun k => k.permission,
    enc := permissionSpec, hpf := prefixFree_permissionSpec }
private def keyField2 : FieldEnc descriptor.Key :=
  { β := Slice domain.Pattern, proj := fun k => k.patterns,
    enc := patternsSpec, hpf := prefixFree_patternsSpec }

private def keyFields : List (FieldEnc descriptor.Key) := [keyField1, keyField2]

private theorem keySpec_eq_fieldsEncode (k : descriptor.Key) :
    keySpec k = fieldsEncode keyFields k := by
  rcases k with ⟨perm, patterns⟩
  simp only [keySpec, keyFields, keyField1, keyField2, fieldsEncode,
    List.append_nil]

private theorem prefixFree_keySpec : PrefixFree keySpec := by
  apply prefixFree_of_fieldsEncode keySpec keyFields keySpec_eq_fieldsEncode
  intro a b h
  have h1 : a.permission = b.permission := h keyField1 (by simp [keyFields])
  have h2 : a.patterns = b.patterns := h keyField2 (by simp [keyFields])
  cases a
  cases b
  simp_all

private theorem startsDigit_keySpec (k : descriptor.Key) :
    StartsDigit (keySpec k) := by
  rcases k with ⟨perm, patterns⟩
  have heq : keySpec ⟨perm, patterns⟩ =
      permissionSpec perm ++ patternsSpec patterns := rfl
  exact startsDigit_of_eq_append heq (startsDigit_permissionSpec perm)
    (permissionSpec_ne_nil perm)

private theorem keySpec_ne_nil (k : descriptor.Key) : keySpec k ≠ [] := by
  intro h
  have hpos := permissionSpec_length_pos k.permission
  have heq : keySpec k = permissionSpec k.permission ++ patternsSpec k.patterns := rfl
  rw [heq] at h
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_nil] at hlen
  omega

private theorem prefixFree_keysSpec : PrefixFree keysSpec := by
  intro a b h
  have h' : tag 75 ++ bracketEncoder (nbyte 91) (nbyte 93) keySpec a <+:
      tag 75 ++ bracketEncoder (nbyte 91) (nbyte 93) keySpec b := by
    simpa only [keysSpec, bracketEncoder, tag, List.append_assoc] using h
  have hbr : bracketEncoder (nbyte 91) (nbyte 93) keySpec a <+:
      bracketEncoder (nbyte 91) (nbyte 93) keySpec b :=
    prefix_of_prefix_append_left h'
  have hopen : ¬ (48 ≤ (nbyte 91).val ∧ (nbyte 91).val ≤ 57) := by
    simp [nbyte]
  have hclose : ∀ (k : descriptor.Key) (b : Std.U8) (t : List Std.U8),
      keySpec k = b :: t → b ≠ nbyte 93 := by
    intro k b t ht hb
    have hdig := startsDigit_keySpec k b t ht
    have hb93 : b.val = 93 := by
      rw [hb]; simp [nbyte]
    omega
  exact bracketEncoder_prefixFree (nbyte 91) (nbyte 93) keySpec
    prefixFree_keySpec keySpec_ne_nil hopen hclose a b hbr

private def resourceField1 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.resource_type,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField2 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.plural,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField3 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.message,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField4 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.service,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField5 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.noun,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField6 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.name_field,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField7 : FieldEnc descriptor.Resource :=
  { β := Slice domain.Pattern, proj := fun r => r.patterns,
    enc := patternsSpec, hpf := prefixFree_patternsSpec }

private def resourceFields : List (FieldEnc descriptor.Resource) :=
  [resourceField1, resourceField2, resourceField3, resourceField4,
    resourceField5, resourceField6, resourceField7]

private theorem resourceSpec_eq_fieldsEncode (r : descriptor.Resource) :
    resourceSpec r = fieldsEncode resourceFields r := by
  rcases r with ⟨message, service, noun, nameField, resourceType, plural, patterns⟩
  simp only [resourceSpec, resourceFields, resourceField1, resourceField2,
    resourceField3, resourceField4, resourceField5, resourceField6,
    resourceField7, fieldsEncode, List.append_assoc, List.append_nil]

private theorem prefixFree_resourceSpec : PrefixFree resourceSpec := by
  apply prefixFree_of_fieldsEncode resourceSpec resourceFields
    resourceSpec_eq_fieldsEncode
  intro a b h
  have h1 : a.resource_type = b.resource_type :=
    h resourceField1 (by simp [resourceFields])
  have h2 : a.plural = b.plural := h resourceField2 (by simp [resourceFields])
  have h3 : a.message = b.message := h resourceField3 (by simp [resourceFields])
  have h4 : a.service = b.service := h resourceField4 (by simp [resourceFields])
  have h5 : a.noun = b.noun := h resourceField5 (by simp [resourceFields])
  have h6 : a.name_field = b.name_field :=
    h resourceField6 (by simp [resourceFields])
  have h7 : a.patterns = b.patterns := h resourceField7 (by simp [resourceFields])
  cases a
  cases b
  simp_all

private theorem resourceSpec_ne_nil (r : descriptor.Resource) :
    resourceSpec r ≠ [] := by
  rw [resourceSpec_eq_fieldsEncode]
  unfold resourceFields fieldsEncode resourceField1
  intro h
  have hpos := lenPrefixed_length_pos r.resource_type.val
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_nil] at hlen
  omega

private theorem startsDigit_resourceSpec (r : descriptor.Resource) :
    StartsDigit (resourceSpec r) := by
  rw [resourceSpec_eq_fieldsEncode]
  unfold resourceFields fieldsEncode resourceField1
  exact startsDigit_append (startsDigit_lenPrefixed r.resource_type.val)
    (lenPrefixed_ne_nil r.resource_type.val)

private theorem prefixFree_resourcesSpec : PrefixFree resourcesSpec := by
  intro a b h
  have h' : tag 82 ++ bracketEncoder (nbyte 91) (nbyte 93) resourceSpec a <+:
      tag 82 ++ bracketEncoder (nbyte 91) (nbyte 93) resourceSpec b := by
    simpa only [resourcesSpec, bracketEncoder, tag, List.append_assoc] using h
  have hbr : bracketEncoder (nbyte 91) (nbyte 93) resourceSpec a <+:
      bracketEncoder (nbyte 91) (nbyte 93) resourceSpec b :=
    prefix_of_prefix_append_left h'
  have hopen : ¬ (48 ≤ (nbyte 91).val ∧ (nbyte 91).val ≤ 57) := by
    simp [nbyte]
  have hclose : ∀ (r : descriptor.Resource) (b : Std.U8) (t : List Std.U8),
      resourceSpec r = b :: t → b ≠ nbyte 93 := by
    intro r b t ht hb
    have hdig := startsDigit_resourceSpec r b t ht
    have hb93 : b.val = 93 := by
      rw [hb]; simp [nbyte]
    omega
  exact bracketEncoder_prefixFree (nbyte 91) (nbyte 93) resourceSpec
    prefixFree_resourceSpec resourceSpec_ne_nil hopen hclose a b hbr

private theorem serviceSpec_none_eq : serviceSpec none = [nbyte 45] := by
  simp [serviceSpec, tag]

private theorem serviceSpec_some_eq (s : name.Text) :
    serviceSpec (some s) = nbyte 83 :: lenPrefixed s.val := by
  simp [serviceSpec, tag]

private theorem prefixFree_serviceSpec : PrefixFree serviceSpec := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some tb =>
      rw [serviceSpec_none_eq, serviceSpec_some_eq] at h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h).1 (by decide))
  | some ta =>
    cases b with
    | none =>
      rw [serviceSpec_some_eq, serviceSpec_none_eq] at h
      exact False.elim (nbyte_ne_elim (List.cons_prefix_cons.mp h).1 (by decide))
    | some tb =>
      rw [serviceSpec_some_eq, serviceSpec_some_eq] at h
      have htail := (List.cons_prefix_cons.mp h).2
      have hab := prefixFree_lenPrefixedText ta tb htail
      subst tb
      rfl

/-! ## Independent field-level canonical relation

Each predicate below names the fields actually present in the ETag byte
encoding, recursively through nested methods, requirements, bindings,
permissions, patterns, batches, addresses, writer fields and guards.  It is
independent of the encoder equality: the next section proves each encoder
equality is equivalent to the corresponding canonical predicate (and, for
all nested values, to ordinary equality). -/

def OptionCanonical {α : Type} (R : α → α → Prop) : Option α → Option α → Prop
  | none, none => True
  | some x, some y => R x y
  | _, _ => False

inductive ListRel {α : Type} (R : α → α → Prop) : List α → List α → Prop
  | nil : ListRel R [] []
  | cons {a b : α} {as bs : List α} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

def PermissionCanonical (a b : descriptor.Permission) : Prop :=
  a.key = b.key ∧ a.resource_type = b.resource_type ∧
    a.operation = b.operation ∧ a.class = b.class ∧
    a.explicit_only = b.explicit_only

def AtomCanonical : domain.Atom → domain.Atom → Prop
  | .Literal x, .Literal y => x = y
  | .Id x, .Id y => x = y
  | _, _ => False

def PatternCanonical (a b : domain.Pattern) : Prop :=
  ListRel AtomCanonical a.atoms.val b.atoms.val

def PatternsCanonical (a b : Slice domain.Pattern) : Prop :=
  ListRel PatternCanonical a.val b.val

def TargetCanonical : descriptor.Target → descriptor.Target → Prop
  | .Root, .Root => True
  | .Resource x, .Resource y => x = y
  | .Parent x, .Parent y => x = y
  | .ParentOf x, .ParentOf y => x = y
  | _, _ => False

def BindingCanonical (a b : descriptor.Binding) : Prop :=
  TargetCanonical a.target b.target ∧
    PatternsCanonical a.patterns b.patterns ∧
    a.per_item = b.per_item ∧
    a.wildcard_variables = b.wildcard_variables

def DispositionCanonical : descriptor.Disposition → descriptor.Disposition → Prop
  | .Requirements, .Requirements => True
  | .HandlerPolicy x, .HandlerPolicy y => x = y
  | .Unimplemented, .Unimplemented => True
  | .Undeclared, .Undeclared => True
  | _, _ => False

def RequirementCanonical (a b : descriptor.Requirement) : Prop :=
  PermissionCanonical a.permission b.permission ∧
    BindingCanonical a.binding b.binding ∧
    a.condition = b.condition

def RequirementsCanonical (a b : Slice descriptor.Requirement) : Prop :=
  ListRel RequirementCanonical a.val b.val

def BatchCanonical (a b : descriptor.Batch) : Prop :=
  a.items = b.items ∧
    OptionCanonical BindingCanonical a.parent b.parent ∧
    a.hoisted = b.hoisted ∧
    a.partial = b.partial

def AddressCanonical (a b : descriptor.Address) : Prop :=
  a.operation = b.operation ∧
    a.resource_type = b.resource_type ∧
    BindingCanonical a.binding b.binding

def WriterFieldCanonical (a b : guards.Field) : Prop :=
  a.path = b.path ∧ a.message = b.message ∧
    a.collection = b.collection ∧ a.map = b.map ∧
    a.output_only = b.output_only ∧ a.oneof = b.oneof ∧
    OptionCanonical PermissionCanonical a.guard b.guard

def WriterCanonical (a b : guards.Writer) : Prop :=
  a.operation = b.operation ∧ a.upsert_declared = b.upsert_declared ∧
    a.body = b.body ∧
    BindingCanonical a.binding b.binding ∧
    ListRel WriterFieldCanonical a.fields.val b.fields.val

def MethodCanonical (a b : descriptor.Method) : Prop :=
  a.rpc = b.rpc ∧ a.input = b.input ∧
    DispositionCanonical a.disposition b.disposition ∧
    a.effect = b.effect ∧
    a.server_streaming = b.server_streaming ∧
    RequirementsCanonical a.requirements b.requirements ∧
    OptionCanonical PermissionCanonical a.item_filter b.item_filter ∧
    OptionCanonical BatchCanonical a.batch b.batch ∧
    OptionCanonical AddressCanonical a.address b.address ∧
    OptionCanonical WriterCanonical a.writer b.writer

def KeyCanonical (a b : descriptor.Key) : Prop :=
  PermissionCanonical a.permission b.permission ∧
    PatternsCanonical a.patterns b.patterns

def ResourceCanonical (a b : descriptor.Resource) : Prop :=
  a.resource_type = b.resource_type ∧ a.plural = b.plural ∧
    a.message = b.message ∧ a.service = b.service ∧
    a.noun = b.noun ∧ a.name_field = b.name_field ∧
    PatternsCanonical a.patterns b.patterns

def CatalogCanonical (a b : descriptor.Catalog) : Prop :=
  a.service = b.service ∧
    ListRel ResourceCanonical a.resources.val b.resources.val ∧
    ListRel KeyCanonical a.keys.val b.keys.val ∧
    ListRel MethodCanonical a.methods.val b.methods.val

private theorem optionCanonical_iff_eq {α : Type} {R : α → α → Prop}
    (hR : ∀ a b, R a b ↔ a = b) (a b : Option α) :
    OptionCanonical R a b ↔ a = b := by
  cases a with
  | none =>
    cases b with
    | none => simp [OptionCanonical]
    | some y => simp [OptionCanonical]
  | some x =>
    cases b with
    | none => simp [OptionCanonical]
    | some y => simp [OptionCanonical, hR x y]

private theorem listRel_iff_eq {α : Type} {R : α → α → Prop}
    (hR : ∀ a b, R a b ↔ a = b) (xs ys : List α) :
    ListRel R xs ys ↔ xs = ys := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons hr _ ih =>
      rw [((hR _ _).mp hr), ih]
  · intro h
    subst ys
    induction xs with
    | nil => exact ListRel.nil
    | cons x xs ih =>
      exact ListRel.cons ((hR x x).mpr rfl) ih

private theorem listRel_slice_iff_eq {α : Type} {R : α → α → Prop}
    (hR : ∀ a b, R a b ↔ a = b) (xs ys : Slice α) :
    ListRel R xs.val ys.val ↔ xs = ys := by
  rw [listRel_iff_eq hR]
  constructor
  · intro h; exact Slice.val_inj h
  · intro h; exact congrArg Slice.val h

theorem permissionCanonical_iff_eq (a b : descriptor.Permission) :
    PermissionCanonical a b ↔ a = b := by
  rcases a with ⟨key, rt, op, cls, explicit⟩
  rcases b with ⟨key', rt', op', cls', explicit'⟩
  simp [PermissionCanonical]

theorem atomCanonical_iff_eq (a b : domain.Atom) :
    AtomCanonical a b ↔ a = b := by
  cases a <;> cases b <;> simp [AtomCanonical]

theorem patternCanonical_iff_eq (a b : domain.Pattern) :
    PatternCanonical a b ↔ a = b := by
  rcases a with ⟨aa⟩
  rcases b with ⟨bb⟩
  rw [PatternCanonical, listRel_iff_eq atomCanonical_iff_eq]
  constructor
  · intro h
    exact congrArg domain.Pattern.mk (Slice.val_inj h)
  · intro h
    exact congrArg (fun p : domain.Pattern => p.atoms.val) h

theorem patternsCanonical_iff_eq (a b : Slice domain.Pattern) :
    PatternsCanonical a b ↔ a = b := by
  rw [PatternsCanonical, listRel_slice_iff_eq patternCanonical_iff_eq]

theorem targetCanonical_iff_eq (a b : descriptor.Target) :
    TargetCanonical a b ↔ a = b := by
  cases a <;> cases b <;> simp [TargetCanonical]

theorem bindingCanonical_iff_eq (a b : descriptor.Binding) :
    BindingCanonical a b ↔ a = b := by
  rcases a with ⟨target, patterns, perItem, wildcards⟩
  rcases b with ⟨target', patterns', perItem', wildcards'⟩
  rw [BindingCanonical, targetCanonical_iff_eq, patternsCanonical_iff_eq]
  simp

theorem dispositionCanonical_iff_eq (a b : descriptor.Disposition) :
    DispositionCanonical a b ↔ a = b := by
  cases a <;> cases b <;> simp [DispositionCanonical]

theorem requirementCanonical_iff_eq (a b : descriptor.Requirement) :
    RequirementCanonical a b ↔ a = b := by
  rcases a with ⟨perm, bnd, cond⟩
  rcases b with ⟨perm', bnd', cond'⟩
  rw [RequirementCanonical, permissionCanonical_iff_eq,
    bindingCanonical_iff_eq]
  simp

theorem requirementsCanonical_iff_eq (a b : Slice descriptor.Requirement) :
    RequirementsCanonical a b ↔ a = b := by
  rw [RequirementsCanonical, listRel_slice_iff_eq requirementCanonical_iff_eq]

theorem batchCanonical_iff_eq (a b : descriptor.Batch) :
    BatchCanonical a b ↔ a = b := by
  rcases a with ⟨items, parent, hoisted, part⟩
  rcases b with ⟨items', parent', hoisted', part'⟩
  rw [BatchCanonical, optionCanonical_iff_eq bindingCanonical_iff_eq]
  simp

theorem addressCanonical_iff_eq (a b : descriptor.Address) :
    AddressCanonical a b ↔ a = b := by
  rcases a with ⟨op, rt, bnd⟩
  rcases b with ⟨op', rt', bnd'⟩
  rw [AddressCanonical, bindingCanonical_iff_eq]
  simp

theorem writerFieldCanonical_iff_eq (a b : guards.Field) :
    WriterFieldCanonical a b ↔ a = b := by
  rcases a with ⟨path, message, collection, mapFlag, outputOnly, oneof, guard⟩
  rcases b with ⟨path', message', collection', mapFlag', outputOnly', oneof', guard'⟩
  rw [WriterFieldCanonical, optionCanonical_iff_eq permissionCanonical_iff_eq]
  simp

theorem writerCanonical_iff_eq (a b : guards.Writer) :
    WriterCanonical a b ↔ a = b := by
  rcases a with ⟨op, body, bnd, fields, upsert⟩
  rcases b with ⟨op', body', bnd', fields', upsert'⟩
  rw [WriterCanonical, bindingCanonical_iff_eq,
    listRel_slice_iff_eq writerFieldCanonical_iff_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
  · intro h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem methodCanonical_iff_eq (a b : descriptor.Method) :
    MethodCanonical a b ↔ a = b := by
  rcases a with ⟨rpc, input, disp, eff, reqs, addr, batch, item, stream, writer⟩
  rcases b with ⟨rpc', input', disp', eff', reqs', addr', batch', item', stream', writer'⟩
  rw [MethodCanonical, dispositionCanonical_iff_eq, requirementsCanonical_iff_eq,
    optionCanonical_iff_eq permissionCanonical_iff_eq,
    optionCanonical_iff_eq batchCanonical_iff_eq,
    optionCanonical_iff_eq addressCanonical_iff_eq,
    optionCanonical_iff_eq writerCanonical_iff_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  · intro h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem keyCanonical_iff_eq (a b : descriptor.Key) :
    KeyCanonical a b ↔ a = b := by
  rcases a with ⟨perm, patterns⟩
  rcases b with ⟨perm', patterns'⟩
  rw [KeyCanonical, permissionCanonical_iff_eq, patternsCanonical_iff_eq]
  simp

theorem resourceCanonical_iff_eq (a b : descriptor.Resource) :
    ResourceCanonical a b ↔ a = b := by
  rcases a with ⟨message, service, noun, nameField, rt, plural, patterns⟩
  rcases b with ⟨message', service', noun', nameField', rt', plural', patterns'⟩
  rw [ResourceCanonical, patternsCanonical_iff_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h3, h4, h5, h6, h7]
  · intro h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem catalogCanonical_iff_serializedFields (a b : descriptor.Catalog) :
    CatalogCanonical a b ↔
      a.service = b.service ∧ a.resources = b.resources ∧
      a.keys = b.keys ∧ a.methods = b.methods := by
  rw [CatalogCanonical, listRel_slice_iff_eq resourceCanonical_iff_eq,
    listRel_slice_iff_eq keyCanonical_iff_eq,
    listRel_slice_iff_eq methodCanonical_iff_eq]

/-! ## Decoder / length-prefix cancellation and encoder injectivity -/

theorem decBytes_delim_cancel {n m : Nat}
    (hn : n < UScalarTy.Usize.size) (hm : m < UScalarTy.Usize.size)
    {openByte : Std.U8}
    (hopen : ¬ (48 ≤ openByte.val ∧ openByte.val ≤ 57))
    {A B : List Std.U8}
    (h : decBytes n ++ (openByte :: A) = decBytes m ++ (openByte :: B)) :
    n = m ∧ A = B :=
  decBytes_delim_eq hn hm hopen h

theorem lenPrefixed_cancel_bounded {xs ys R1 R2 : List Std.U8}
    (hxs : xs.length < UScalarTy.Usize.size)
    (hys : ys.length < UScalarTy.Usize.size)
    (h : lenPrefixed xs ++ R1 = lenPrefixed ys ++ R2) :
    xs = ys ∧ R1 = R2 := by
  have hdelim : decBytes xs.length ++
      (nbyte 58 :: (xs ++ (nbyte 59 :: R1))) =
      decBytes ys.length ++
      (nbyte 58 :: (ys ++ (nbyte 59 :: R2))) := by
    simpa only [lenPrefixed, tag, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using h
  have hopen : ¬ (48 ≤ (nbyte 58).val ∧ (nbyte 58).val ≤ 57) := by
    simp [nbyte]
  obtain ⟨hlen, hAB⟩ := decBytes_delim_eq hxs hys hopen hdelim
  obtain ⟨hxy, htail⟩ := List.append_inj hAB (by simpa using hlen)
  injection htail with _ hR
  exact ⟨hxy, hR⟩

theorem lenPrefixed_cancel {a b : name.Text} {R1 R2 : List Std.U8}
    (h : lenPrefixed a.val ++ R1 = lenPrefixed b.val ++ R2) :
    a = b ∧ R1 = R2 := by
  obtain ⟨hxy, hR⟩ := lenPrefixed_cancel_bounded a.bound b.bound h
  exact ⟨Slice.val_inj hxy, hR⟩

private theorem PrefixFree.eq_iff {α : Type} {enc : α → List Std.U8}
    (hpf : PrefixFree enc) (a b : α) :
    enc a = enc b ↔ a = b := by
  constructor
  · intro h; exact hpf.inj h
  · intro h; rw [h]

theorem permissionSpec_injective : Function.Injective permissionSpec :=
  fun _ _ h => prefixFree_permissionSpec.inj h
theorem atomSpec_injective : Function.Injective atomSpec :=
  fun _ _ h => prefixFree_atomSpec.inj h
theorem patternSpec_injective : Function.Injective patternSpec :=
  fun _ _ h => prefixFree_patternSpec.inj h
theorem patternsSpec_injective : Function.Injective patternsSpec :=
  fun _ _ h => prefixFree_patternsSpec.inj h
theorem bindingTargetSpec_injective : Function.Injective bindingTargetSpec :=
  fun _ _ h => prefixFree_bindingTargetSpec.inj h
theorem bindingSpec_injective : Function.Injective bindingSpec :=
  fun _ _ h => prefixFree_bindingSpec.inj h
theorem dispositionSpec_injective : Function.Injective dispositionSpec :=
  fun _ _ h => prefixFree_dispositionSpec.inj h
theorem itemFilterSpec_injective : Function.Injective itemFilterSpec :=
  fun _ _ h => prefixFree_itemFilterSpec.inj h
theorem requirementSpec_injective : Function.Injective requirementSpec :=
  fun _ _ h => prefixFree_requirementSpec.inj h
theorem requirementsSpec_injective : Function.Injective requirementsSpec :=
  fun _ _ h => prefixFree_requirementsSpec.inj h
theorem batchSpec_injective : Function.Injective batchSpec :=
  fun _ _ h => prefixFree_batchSpec.inj h
theorem addressSpec_injective : Function.Injective addressSpec :=
  fun _ _ h => prefixFree_addressSpec.inj h
theorem writerFieldSpec_injective : Function.Injective writerFieldSpec :=
  fun _ _ h => prefixFree_writerFieldSpec.inj h
theorem writerSpec_injective : Function.Injective writerSpec :=
  fun _ _ h => prefixFree_writerSpec.inj h
theorem methodSpec_injective : Function.Injective methodSpec :=
  fun _ _ h => prefixFree_methodSpec.inj h
theorem methodsSpec_injective : Function.Injective methodsSpec :=
  fun _ _ h => prefixFree_methodsSpec.inj h
theorem keySpec_injective : Function.Injective keySpec :=
  fun _ _ h => prefixFree_keySpec.inj h
theorem keysSpec_injective : Function.Injective keysSpec :=
  fun _ _ h => prefixFree_keysSpec.inj h
theorem resourceSpec_injective : Function.Injective resourceSpec :=
  fun _ _ h => prefixFree_resourceSpec.inj h
theorem resourcesSpec_injective : Function.Injective resourcesSpec :=
  fun _ _ h => prefixFree_resourcesSpec.inj h
theorem serviceSpec_injective : Function.Injective serviceSpec :=
  fun _ _ h => prefixFree_serviceSpec.inj h

def ResourcesCanonical (a b : Slice descriptor.Resource) : Prop :=
  ListRel ResourceCanonical a.val b.val

def KeysCanonical (a b : Slice descriptor.Key) : Prop :=
  ListRel KeyCanonical a.val b.val

def MethodsCanonical (a b : Slice descriptor.Method) : Prop :=
  ListRel MethodCanonical a.val b.val

theorem resourcesCanonical_iff_eq (a b : Slice descriptor.Resource) :
    ResourcesCanonical a b ↔ a = b := by
  rw [ResourcesCanonical, listRel_slice_iff_eq resourceCanonical_iff_eq]

theorem keysCanonical_iff_eq (a b : Slice descriptor.Key) :
    KeysCanonical a b ↔ a = b := by
  rw [KeysCanonical, listRel_slice_iff_eq keyCanonical_iff_eq]

theorem methodsCanonical_iff_eq (a b : Slice descriptor.Method) :
    MethodsCanonical a b ↔ a = b := by
  rw [MethodsCanonical, listRel_slice_iff_eq methodCanonical_iff_eq]

theorem permissionSpec_eq_iff_canonical (a b : descriptor.Permission) :
    permissionSpec a = permissionSpec b ↔ PermissionCanonical a b := by
  rw [permissionCanonical_iff_eq]
  exact prefixFree_permissionSpec.eq_iff a b

theorem atomSpec_eq_iff_canonical (a b : domain.Atom) :
    atomSpec a = atomSpec b ↔ AtomCanonical a b := by
  rw [atomCanonical_iff_eq]
  exact prefixFree_atomSpec.eq_iff a b

theorem patternSpec_eq_iff_canonical (a b : domain.Pattern) :
    patternSpec a = patternSpec b ↔ PatternCanonical a b := by
  rw [patternCanonical_iff_eq]
  exact prefixFree_patternSpec.eq_iff a b

theorem patternsSpec_eq_iff_canonical (a b : Slice domain.Pattern) :
    patternsSpec a = patternsSpec b ↔ PatternsCanonical a b := by
  rw [patternsCanonical_iff_eq]
  exact prefixFree_patternsSpec.eq_iff a b

theorem bindingTargetSpec_eq_iff_canonical (a b : descriptor.Target) :
    bindingTargetSpec a = bindingTargetSpec b ↔ TargetCanonical a b := by
  rw [targetCanonical_iff_eq]
  exact prefixFree_bindingTargetSpec.eq_iff a b

theorem bindingSpec_eq_iff_canonical (a b : descriptor.Binding) :
    bindingSpec a = bindingSpec b ↔ BindingCanonical a b := by
  rw [bindingCanonical_iff_eq]
  exact prefixFree_bindingSpec.eq_iff a b

theorem dispositionSpec_eq_iff_canonical (a b : descriptor.Disposition) :
    dispositionSpec a = dispositionSpec b ↔ DispositionCanonical a b := by
  rw [dispositionCanonical_iff_eq]
  exact prefixFree_dispositionSpec.eq_iff a b

theorem itemFilterSpec_eq_iff_canonical (a b : Option descriptor.Permission) :
    itemFilterSpec a = itemFilterSpec b ↔
      OptionCanonical PermissionCanonical a b := by
  rw [optionCanonical_iff_eq permissionCanonical_iff_eq]
  exact prefixFree_itemFilterSpec.eq_iff a b

theorem requirementSpec_eq_iff_canonical (a b : descriptor.Requirement) :
    requirementSpec a = requirementSpec b ↔ RequirementCanonical a b := by
  rw [requirementCanonical_iff_eq]
  exact prefixFree_requirementSpec.eq_iff a b

theorem requirementsSpec_eq_iff_canonical (a b : Slice descriptor.Requirement) :
    requirementsSpec a = requirementsSpec b ↔ RequirementsCanonical a b := by
  rw [requirementsCanonical_iff_eq]
  exact prefixFree_requirementsSpec.eq_iff a b

theorem batchSpec_eq_iff_canonical (a b : Option descriptor.Batch) :
    batchSpec a = batchSpec b ↔ OptionCanonical BatchCanonical a b := by
  rw [optionCanonical_iff_eq batchCanonical_iff_eq]
  exact prefixFree_batchSpec.eq_iff a b

theorem addressSpec_eq_iff_canonical (a b : Option descriptor.Address) :
    addressSpec a = addressSpec b ↔ OptionCanonical AddressCanonical a b := by
  rw [optionCanonical_iff_eq addressCanonical_iff_eq]
  exact prefixFree_addressSpec.eq_iff a b

theorem writerFieldSpec_eq_iff_canonical (a b : guards.Field) :
    writerFieldSpec a = writerFieldSpec b ↔ WriterFieldCanonical a b := by
  rw [writerFieldCanonical_iff_eq]
  exact prefixFree_writerFieldSpec.eq_iff a b

theorem writerSpec_eq_iff_canonical (a b : Option guards.Writer) :
    writerSpec a = writerSpec b ↔ OptionCanonical WriterCanonical a b := by
  rw [optionCanonical_iff_eq writerCanonical_iff_eq]
  exact prefixFree_writerSpec.eq_iff a b

theorem methodSpec_eq_iff_canonical (a b : descriptor.Method) :
    methodSpec a = methodSpec b ↔ MethodCanonical a b := by
  rw [methodCanonical_iff_eq]
  exact prefixFree_methodSpec.eq_iff a b

theorem methodsSpec_eq_iff_canonical (a b : Slice descriptor.Method) :
    methodsSpec a = methodsSpec b ↔ MethodsCanonical a b := by
  rw [methodsCanonical_iff_eq]
  exact prefixFree_methodsSpec.eq_iff a b

theorem methodSpec_eq_iff_fields (a b : descriptor.Method) :
    methodSpec a = methodSpec b ↔
      a.rpc = b.rpc ∧ a.input = b.input ∧
      DispositionCanonical a.disposition b.disposition ∧
      a.effect = b.effect ∧
      a.server_streaming = b.server_streaming ∧
      RequirementsCanonical a.requirements b.requirements ∧
      OptionCanonical PermissionCanonical a.item_filter b.item_filter ∧
      OptionCanonical BatchCanonical a.batch b.batch ∧
      OptionCanonical AddressCanonical a.address b.address ∧
      OptionCanonical WriterCanonical a.writer b.writer := by
  rw [methodSpec_eq_iff_canonical]
  rfl

theorem methodSpec_eq_iff (a b : descriptor.Method) :
    methodSpec a = methodSpec b ↔ a = b := by
  rw [methodSpec_eq_iff_canonical, methodCanonical_iff_eq]

theorem methodsSpec_eq_iff (a b : Slice descriptor.Method) :
    methodsSpec a = methodsSpec b ↔ a = b :=
  prefixFree_methodsSpec.eq_iff a b

theorem keySpec_eq_iff_canonical (a b : descriptor.Key) :
    keySpec a = keySpec b ↔ KeyCanonical a b := by
  rw [keyCanonical_iff_eq]
  exact prefixFree_keySpec.eq_iff a b

theorem keySpec_eq_iff (a b : descriptor.Key) :
    keySpec a = keySpec b ↔ a = b := by
  rw [keySpec_eq_iff_canonical, keyCanonical_iff_eq]

theorem keysSpec_eq_iff_canonical (a b : Slice descriptor.Key) :
    keysSpec a = keysSpec b ↔ KeysCanonical a b := by
  rw [keysCanonical_iff_eq]
  exact prefixFree_keysSpec.eq_iff a b

theorem resourceSpec_eq_iff_canonical (a b : descriptor.Resource) :
    resourceSpec a = resourceSpec b ↔ ResourceCanonical a b := by
  rw [resourceCanonical_iff_eq]
  exact prefixFree_resourceSpec.eq_iff a b

theorem resourcesSpec_eq_iff_canonical (a b : Slice descriptor.Resource) :
    resourcesSpec a = resourcesSpec b ↔ ResourcesCanonical a b := by
  rw [resourcesCanonical_iff_eq]
  exact prefixFree_resourcesSpec.eq_iff a b

theorem serviceSpec_eq_iff (a b : Option name.Text) :
    serviceSpec a = serviceSpec b ↔ a = b :=
  prefixFree_serviceSpec.eq_iff a b

theorem methodSpec_change_iff_canonical (a b : descriptor.Method) :
    methodSpec a ≠ methodSpec b ↔ ¬ MethodCanonical a b := by
  constructor
  · intro hne hcanon
    exact hne ((methodSpec_eq_iff_canonical a b).mpr hcanon)
  · intro hnc heq
    exact hnc ((methodSpec_eq_iff_canonical a b).mp heq)

theorem methodsSpec_change_iff_canonical (a b : Slice descriptor.Method) :
    methodsSpec a ≠ methodsSpec b ↔ ¬ MethodsCanonical a b := by
  constructor
  · intro hne hcanon
    exact hne ((methodsSpec_eq_iff_canonical a b).mpr hcanon)
  · intro hnc heq
    exact hnc ((methodsSpec_eq_iff_canonical a b).mp heq)

theorem canonicalSpec_eq_iff_serialized (a b : descriptor.Catalog) :
    canonicalSpec a = canonicalSpec b ↔
      a.service = b.service ∧ a.resources = b.resources ∧
      a.keys = b.keys ∧ a.methods = b.methods := by
  constructor
  · intro h
    obtain ⟨hserv, hres, hkeys, _, _, _, hmethSpec⟩ :=
      canonicalSpec_eq_components h
    exact ⟨hserv, hres, hkeys, prefixFree_methodsSpec.inj hmethSpec⟩
  · rintro ⟨hserv, hres, hkeys, hmeth⟩
    simp [canonicalSpec, hserv, hres, hkeys, hmeth]

theorem canonicalSpec_eq_iff_catalogCanonical (a b : descriptor.Catalog) :
    canonicalSpec a = canonicalSpec b ↔ CatalogCanonical a b := by
  rw [canonicalSpec_eq_iff_serialized, catalogCanonical_iff_serializedFields]

theorem catalog_etag_eq_iff_catalogCanonical
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb) :
    ta = tb ↔ CatalogCanonical a b := by
  rw [catalog_etag_eq_iff_canonical_eq a b hra hrb ha hb,
    canonicalSpec_eq_iff_catalogCanonical]

theorem catalog_etag_eq_iff_serialized
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb) :
    ta = tb ↔
      a.service = b.service ∧ a.resources = b.resources ∧
      a.keys = b.keys ∧ a.methods = b.methods := by
  rw [catalog_etag_eq_iff_canonical_eq a b hra hrb ha hb,
    canonicalSpec_eq_iff_serialized]

theorem catalog_etag_eq_implies_methods_eq
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb)
    (heq : ta = tb) :
    a.methods = b.methods := by
  have h := (catalog_etag_eq_iff_serialized a b hra hrb ha hb).mp heq
  exact h.2.2.2

theorem catalog_etag_eq_implies_methodsSpec_eq
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb)
    (heq : ta = tb) :
    methodsSpec a.methods = methodsSpec b.methods :=
  congrArg methodsSpec (catalog_etag_eq_implies_methods_eq a b hra hrb ha hb heq)

theorem catalog_etag_eq_implies_methodsCanonical
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb)
    (heq : ta = tb) :
    MethodsCanonical a.methods b.methods := by
  have h := (catalog_etag_eq_iff_catalogCanonical a b hra hrb ha hb).mp heq
  exact h.2.2.2

theorem catalog_etag_ne_iff_canonical_change
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb) :
    ta ≠ tb ↔ ¬ CatalogCanonical a b := by
  constructor
  · intro hne hcanon
    exact hne ((catalog_etag_eq_iff_catalogCanonical a b hra hrb ha hb).mpr hcanon)
  · intro hnc heq
    exact hnc ((catalog_etag_eq_iff_catalogCanonical a b hra hrb ha hb).mp heq)

theorem catalog_methods_change_changes_etag
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb)
    (hchange : a.methods ≠ b.methods) :
    ta ≠ tb := by
  intro heq
  exact hchange (catalog_etag_eq_implies_methods_eq a b hra hrb ha hb heq)

theorem catalog_methodsCanonical_change_changes_etag
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb)
    (hchange : ¬ MethodsCanonical a.methods b.methods) :
    ta ≠ tb := by
  intro heq
  exact hchange (catalog_etag_eq_implies_methodsCanonical a b hra hrb ha hb heq)

theorem canonicalSpec_schema_irrelevant (a : descriptor.Catalog)
    (schema : descriptor.schema.Schema) :
    canonicalSpec { a with schema := schema } = canonicalSpec a := by
  rfl

theorem etagSpec_schema_irrelevant (a : descriptor.Catalog)
    (schema : descriptor.schema.Schema) :
    etagSpec { a with schema := schema } = etagSpec a := by
  unfold etagSpec
  rw [canonicalSpec_schema_irrelevant]

theorem catalog_schema_change_preserves_etag
    (a : descriptor.Catalog) (schema : descriptor.schema.Schema)
    (hroom : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    {ta ts : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hs : descriptor.Catalog.etag { a with schema := schema } = .ok ts) :
    ta = ts := by
  have hroom' : (etagSpec { a with schema := schema }).length + 21 <
      UScalarTy.Usize.size := by
    rw [etagSpec_schema_irrelevant]
    exact hroom
  apply (catalog_etag_eq_iff_canonical_eq a { a with schema := schema }
    hroom hroom' ha hs).mpr
  exact (canonicalSpec_schema_irrelevant a schema).symm

theorem etagSpec_eq_iff_canonicalSpec (a b : descriptor.Catalog) :
    etagSpec a = etagSpec b ↔ canonicalSpec a = canonicalSpec b := by
  constructor
  · intro h
    exact escapeBytes_injective h
  · intro h
    unfold etagSpec
    rw [h]

theorem etagSpec_eq_iff_catalogCanonical (a b : descriptor.Catalog) :
    etagSpec a = etagSpec b ↔ CatalogCanonical a b := by
  rw [etagSpec_eq_iff_canonicalSpec, canonicalSpec_eq_iff_catalogCanonical]

theorem etagSpec_eq_iff_serialized (a b : descriptor.Catalog) :
    etagSpec a = etagSpec b ↔
      a.service = b.service ∧ a.resources = b.resources ∧
      a.keys = b.keys ∧ a.methods = b.methods := by
  rw [etagSpec_eq_iff_canonicalSpec, canonicalSpec_eq_iff_serialized]

end AuthzProof.CatalogEtagNested
