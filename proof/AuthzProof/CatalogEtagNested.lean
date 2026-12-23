module
public import AuthzProof.Install

/-! §3.7. Prefix-freeness of the roster encoding. Equality of the ETag
    is equivalent to equality of all serialized authorization data. -/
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


private theorem close_prefix {α : Type} (closeByte : Std.U8)
    (enc : α → List Std.U8)
    (hpf : PrefixFree enc) (hne : ∀ a, enc a ≠ [])
    (hclose : ∀ a b t, enc a = b :: t → b ≠ closeByte)
    (xs ys : Slice α)
    (hpre : (xs.val.flatMap enc ++ [closeByte]) <+: (ys.val.flatMap enc ++ [closeByte])) :
    xs = ys := by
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
  exact close_prefix closeByte enc hpf hne hclose xs ys hpre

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
    PrefixFree (fun t : Str => lenPrefixed t.bytes.val) := by
  intro a b h
  rcases h with ⟨t, ht⟩
  unfold lenPrefixed at ht
  have hdelim : decBytes a.bytes.val.length ++
      (nbyte 58 :: (a.bytes.val ++ (nbyte 59 :: t))) =
      decBytes b.bytes.val.length ++
      (nbyte 58 :: (b.bytes.val ++ (nbyte 59 :: []))) := by
    simpa only [tag, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using ht
  have hopen : ¬ (48 ≤ (nbyte 58).val ∧ (nbyte 58).val ≤ 57) := by
    simp [nbyte]
  obtain ⟨hlen, hAB⟩ :=
    decBytes_delim_eq a.bytes.bound b.bytes.bound hopen hdelim
  have hAB' : a.bytes.val ++ (nbyte 59 :: t) = b.bytes.val ++ [nbyte 59] := by
    simpa using hAB
  obtain ⟨hval, _⟩ := List.append_inj hAB' (by simpa using hlen)
  exact NameParse.str_ext hval

private theorem prefixFree_textListBracket :
    PrefixFree (fun ts : Slice Str =>
      bracketEncoder (nbyte 40) (nbyte 41) (fun t : Str => lenPrefixed t.bytes.val) ts) := by
  apply bracketEncoder_prefixFree (nbyte 40) (nbyte 41)
    (fun t : Str => lenPrefixed t.bytes.val) prefixFree_lenPrefixedText
    (fun t => lenPrefixed_ne_nil t.bytes.val)
  · simp [nbyte]
  · intro a b t ht hb
    have hdig := startsDigit_lenPrefixed a.bytes.val b t ht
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
  { β := Str, proj := fun p => p.key,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
private def permissionField2 : FieldEnc descriptor.Permission :=
  { β := Str, proj := fun p => p.resource_type,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
private def permissionField3 : FieldEnc descriptor.Permission :=
  { β := Str, proj := fun p => p.operation,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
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
      lenPrefixed p.key.bytes.val ++
        (lenPrefixed p.resource_type.bytes.val ++
          (lenPrefixed p.operation.bytes.val ++
            ([classByte p.class] ++ flag p.explicit_only 49 48))) := by
    simp only [permissionSpec, List.append_assoc]
  apply startsDigit_of_eq_append heq (startsDigit_lenPrefixed _)
  exact lenPrefixed_ne_nil _

private def bracketedTexts (ts : Slice Str) : List Std.U8 :=
  bracketEncoder (nbyte 40) (nbyte 41) (fun t : Str => lenPrefixed t.bytes.val) ts

private theorem prefixFree_bracketedTexts : PrefixFree bracketedTexts := by
  intro a b h
  exact prefixFree_textListBracket a b h

private theorem bracketEncoder_eq_bracketedTexts (ts : Slice Str) :
    decBytes ts.val.length ++ tag 40 ++
      ts.val.flatMap (fun t : Str => lenPrefixed t.bytes.val) ++ tag 41 =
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
  { β := Slice Str, proj := fun b => b.wildcard_variables,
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

private def requirementCondSpec : Option Str → List Std.U8
  | none => tag 45
  | some c => tag 67 ++ lenPrefixed c.bytes.val

private theorem prefixFree_requirementCondSpec : PrefixFree requirementCondSpec := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some cb =>
      have h' : ([nbyte 45] : List Std.U8) <+: (nbyte 67 :: lenPrefixed cb.bytes.val) := h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h').1
      simp [nbyte] at hv
  | some ca =>
    cases b with
    | none =>
      have h' : (nbyte 67 :: lenPrefixed ca.bytes.val) <+: ([nbyte 45] : List Std.U8) := h
      exfalso
      have hv := congrArg UScalar.val (List.cons_prefix_cons.mp h').1
      simp [nbyte] at hv
    | some cb =>
      have h' : (nbyte 67 :: lenPrefixed ca.bytes.val) <+: (nbyte 67 :: lenPrefixed cb.bytes.val) := h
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
  { β := Option Str, proj := fun r => r.condition,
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
        permissionSpec perm ++ (bindingSpec bnd ++ (tag 67 ++ lenPrefixed c.bytes.val)) := by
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

private def idBytes : Option Str → List Std.U8
  | none => tag 45
  | some t => tag 73 ++ lenPrefixed t.bytes.val

private theorem id_prefix : PrefixFree idBytes := by
  intro a b
  have spec := prefixFree_option_bytes prefixFree_lenPrefixedText (nbyte 45) (nbyte 73) (by decide)
  specialize spec a b
  cases a <;> cases b <;> exact spec

private def batchPayload (b : descriptor.Batch) : List Std.U8 :=
  lenPrefixed b.items.bytes.val ++ batchParentSpec b.parent ++
    bracketedTexts b.hoisted ++ [partialByte b.partial] ++ idBytes b.item_id ++
    lenPrefixed b.all_failed.bytes.val

private def batchField1 : FieldEnc descriptor.Batch :=
  { β := Str, proj := fun b => b.items,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
private def batchField2 : FieldEnc descriptor.Batch :=
  { β := Option descriptor.Binding, proj := fun b => b.parent,
    enc := batchParentSpec, hpf := prefixFree_batchParentSpec }
private def batchField3 : FieldEnc descriptor.Batch :=
  { β := Slice Str, proj := fun b => b.hoisted,
    enc := bracketedTexts, hpf := prefixFree_bracketedTexts }
private def batchField4 : FieldEnc descriptor.Batch :=
  { β := descriptor.PartialSuccess, proj := fun b => b.partial,
    enc := fun p => [partialByte p], hpf := prefixFree_partialByte }

private def batchId : FieldEnc descriptor.Batch :=
  { β := Option Str, proj := fun b => b.item_id, enc := idBytes, hpf := id_prefix }

private def batchFailed : FieldEnc descriptor.Batch :=
  { β := Str, proj := fun b => b.all_failed,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }

private def batchFields : List (FieldEnc descriptor.Batch) :=
  [batchField1, batchField2, batchField3, batchField4, batchId, batchFailed]

private theorem batchPayload_eq_fieldsEncode (b : descriptor.Batch) :
    batchPayload b = fieldsEncode batchFields b := by
  rcases b with ⟨items, parent, hoisted, part, id, failed⟩
  simp only [batchPayload, batchFields, batchField1, batchField2, batchField3,
    batchField4, batchId, batchFailed, fieldsEncode, List.append_assoc, List.append_nil]

private theorem prefixFree_batchPayload : PrefixFree batchPayload := by
  apply prefixFree_of_fieldsEncode batchPayload batchFields batchPayload_eq_fieldsEncode
  intro a b h
  have h1 : a.items = b.items := h batchField1 (by simp [batchFields])
  have h2 : a.parent = b.parent := h batchField2 (by simp [batchFields])
  have h3 : a.hoisted = b.hoisted := h batchField3 (by simp [batchFields])
  have h4 : a.partial = b.partial := h batchField4 (by simp [batchFields])
  have h5 : a.item_id = b.item_id := h batchId (by simp [batchFields])
  have h6 : a.all_failed = b.all_failed := h batchFailed (by simp [batchFields])
  cases a
  cases b
  simp_all

private theorem batchSpec_none_eq : batchSpec none = [nbyte 45] := by
  simp only [batchSpec, tag]

private theorem batchSpec_some_eq (b : descriptor.Batch) :
    batchSpec (some b) = nbyte 66 :: batchPayload b := by
  rcases b with ⟨items, parent, hoisted, part, id, failed⟩
  cases parent <;> cases part <;> cases id <;>
    simp [batchSpec,tag,batchPayload,bracketedTexts,bracketEncoder,partialByte,batchParentSpec,idBytes]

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
  standardByte address.operation :: (lenPrefixed address.resource_type.bytes.val ++
    bindingSpec address.binding)

private def addressField1 : FieldEnc descriptor.Address :=
  { β := descriptor.Standard, proj := fun a => a.operation,
    enc := fun s => [standardByte s], hpf := prefixFree_standardByte }
private def addressField2 : FieldEnc descriptor.Address :=
  { β := Str, proj := fun a => a.resource_type,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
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
    PrefixFree (fun w : descriptor.Write => [writeByte w]) :=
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

private def oneofSpec : Option Str → List Std.U8
  | none => tag 48
  | some t => tag 49 ++ lenPrefixed t.bytes.val

private theorem oneofSpec_none_eq : oneofSpec none = [nbyte 48] := by
  simp [oneofSpec, tag]

private theorem oneofSpec_some_eq (t : Str) :
    oneofSpec (some t) = nbyte 49 :: lenPrefixed t.bytes.val := by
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

private def guardField1 : FieldEnc descriptor.WriteField :=
  { β := Str, proj := fun f => f.name,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
private def guardField3 : FieldEnc descriptor.WriteField :=
  { β := Bool, proj := fun f => f.collection,
    enc := fun b => flag b 99 49,
    hpf := prefixFree_flag (by decide : 99 % 256 ≠ 49 % 256) }
private def guardField5 : FieldEnc descriptor.WriteField :=
  { β := Bool, proj := fun f => f.excluded,
    enc := fun b => flag b 111 119,
    hpf := prefixFree_flag (by decide : 111 % 256 ≠ 119 % 256) }

private theorem child_prefix : PrefixFree childSpec := by
  intro a b h
  rcases a with _ | i <;> rcases b with _ | j
  · rfl
  · exact (show nbyte 115 ≠ nbyte 109 by decide) (List.cons_prefix_cons.mp h).1 |>.elim
  · exact (show nbyte 109 ≠ nbyte 115 by decide) (List.cons_prefix_cons.mp h).1 |>.elim
  obtain ⟨t,eq⟩ := h
  simp only [childSpec,tag,List.append_assoc,List.cons_append,List.cons.injEq,true_and] at eq
  exact congrArg some (UScalar.val_inj (decBytes_delim_eq i.bound j.bound (openByte := nbyte 59)
    (by decide) (A := t) (B := []) eq).1)

private def childField : FieldEnc descriptor.WriteField :=
  { β := Option Std.Usize, proj := fun f => f.child,
    enc := childSpec, hpf := child_prefix }
private def guardField6 : FieldEnc descriptor.WriteField :=
  { β := Option Str, proj := fun f => f.oneof,
    enc := oneofSpec, hpf := prefixFree_oneofSpec }
private def guardField7 : FieldEnc descriptor.WriteField :=
  { β := Option descriptor.Permission, proj := fun f => f.guard,
    enc := guardSpec, hpf := prefixFree_guardSpec }

private def guardEncFields : List (FieldEnc descriptor.WriteField) :=
  [guardField1, guardField3, guardField5, childField,
    guardField6, guardField7]

private theorem writerFieldSpec_eq_fieldsEncode (f : descriptor.WriteField) :
    writerFieldSpec f = fieldsEncode guardEncFields f := by
  rcases f with ⟨name, child, collection, outputOnly, oneof, guard⟩
  cases oneof <;> cases guard <;>
    simp only [writerFieldSpec, guardEncFields, guardField1, guardField3,
      guardField5, childField, guardField6, guardField7,
      fieldsEncode, oneofSpec, guardSpec, tag, List.append_assoc,
      List.append_nil]

private theorem prefixFree_writerFieldSpec : PrefixFree writerFieldSpec := by
  apply prefixFree_of_fieldsEncode writerFieldSpec guardEncFields
    writerFieldSpec_eq_fieldsEncode
  intro a b h
  have h1 : a.name = b.name := h guardField1 (by simp [guardEncFields])
  have h2 : a.child = b.child := h childField (by simp [guardEncFields])
  have h3 : a.collection = b.collection := h guardField3 (by simp [guardEncFields])
  have h5 : a.excluded = b.excluded := h guardField5 (by simp [guardEncFields])
  have h6 : a.oneof = b.oneof := h guardField6 (by simp [guardEncFields])
  have h7 : a.guard = b.guard := h guardField7 (by simp [guardEncFields])
  cases a
  cases b
  simp_all

private theorem writerFieldSpec_ne_nil (f : descriptor.WriteField) :
    writerFieldSpec f ≠ [] := by
  rw [writerFieldSpec_eq_fieldsEncode]
  unfold guardEncFields fieldsEncode guardField1
  intro h
  have hpos := lenPrefixed_length_pos f.name.bytes.val
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_nil] at hlen
  omega

private theorem startsDigit_writerFieldSpec (f : descriptor.WriteField) :
    StartsDigit (writerFieldSpec f) := by
  rw [writerFieldSpec_eq_fieldsEncode]
  unfold guardEncFields fieldsEncode guardField1
  exact startsDigit_append (startsDigit_lenPrefixed f.name.bytes.val)
    (lenPrefixed_ne_nil f.name.bytes.val)

private def writerFieldsBracket (fs : Slice descriptor.WriteField) : List Std.U8 :=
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

/-! The writer's row count and its first row's arity are adjacent
    decimals. The first `}` determines the arity independently. Cancel
    those digits on the right to recover the row count. Zero rows are
    distinguished by the absence of leading zeroes on positive counts. -/

private theorem leading_lsd (fuel n : Nat) (pos : n ≠ 0) (fits : n < 10 ^ fuel) :
    ∃ d ds, (decLsd fuel n).reverse = d :: ds ∧ 0 < d ∧ d < 10 := by
  induction fuel generalizing n with
  | zero => simp at fits;omega
  | succ fuel ih =>
    rw [decLsd,ite_eq_right pos,List.reverse_cons]
    by_cases small : n < 10
    · have nil : decLsd fuel 0 = [] := by cases fuel <;> simp [decLsd]
      rw [Nat.div_eq_of_lt small,nil,Nat.mod_eq_of_lt small]
      exact ⟨n,[],rfl,by omega,small⟩
    have room : n / 10 < 10 ^ fuel := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rw [Nat.pow_succ] at fits;exact fits
    obtain ⟨d,ds,head,lo,hi⟩ := ih (n/10) (by omega) room
    rw [head]
    exact ⟨d,_,rfl,lo,hi⟩

private theorem positive_head (n : Nat) (fit : n+1 < UScalarTy.Usize.size) :
    ∃ d ds, decBytes (n+1) = d :: ds ∧ d ≠ nbyte 48 := by
  have cap : UScalarTy.Usize.size < 10 ^ 24 := by decide
  obtain ⟨d,ds,head,lo,hi⟩ := leading_lsd 24 (n+1) (by omega) (Nat.lt_trans fit cap)
  simp only [decBytes,decNats,Nat.succ_ne_zero,ite_false,head,List.map_cons]
  exact ⟨_,_,rfl,nbyte_ne (by omega)⟩

private def shapeBytes (s : descriptor.Shape) :=
  decBytes s.messages.val.length ++ s.messages.val.flatMap writerRowSpec

private theorem row_start (n k : Nat) (rest : List Std.U8) :
    ((decBytes n ++ decBytes k) ++ nbyte 123 :: rest).takeWhile (fun b => decide (b.val ≤ 57)) =
      decBytes n ++ decBytes k := by
  rw [List.takeWhile_append_of_pos]
  · simp [List.takeWhile,nbyte]
  intro b mem
  rcases List.mem_append.mp mem with left | right
  · exact decide_eq_true (decBytes_digit _ b left).2
  · exact decide_eq_true (decBytes_digit _ b right).2

private theorem first_row {a b : Etag.Row} {n k : Nat} {xs ys : List Std.U8}
    (h : decBytes n ++ (writerRowSpec a ++ xs) = decBytes k ++ (writerRowSpec b ++ ys)) :
    decBytes n = decBytes k := by
  let payload := fun r : Etag.Row => r.val.flatMap writerFieldSpec ++ [nbyte 125]
  have both : (decBytes n ++ decBytes a.val.length) ++ nbyte 123 :: (payload a ++ xs) =
      (decBytes k ++ decBytes b.val.length) ++ nbyte 123 :: (payload b ++ ys) := by
    simpa only [writerRowSpec,payload,tag,List.append_assoc,List.cons_append,List.nil_append] using h
  have digits := congrArg (List.takeWhile (fun b : Std.U8 => decide (b.val ≤ 57))) both
  rw [row_start,row_start] at digits
  rw [digits] at both
  have tails := (List.cons.inj (List.append_cancel_left both)).2
  have unique : PrefixFree payload := by
    refine close_prefix _ _ prefixFree_writerFieldSpec writerFieldSpec_ne_nil ?_
    intro f byte t eq e
    have hi := (startsDigit_writerFieldSpec f byte t eq).2
    rw [e] at hi
    exact (by decide : ¬ (nbyte 125).val ≤ 57) hi
  obtain ⟨rfl,_⟩ := cancel_prefixFree unique tails
  exact List.append_cancel_right digits

private theorem shape_prefix : PrefixFree shapeBytes := by
  rintro ⟨as⟩ ⟨bs⟩ ⟨t,eq⟩
  unfold shapeBytes at eq
  have count : decBytes as.val.length = decBytes bs.val.length := by
    have a := as.bound
    have b := bs.bound
    generalize as.val = xs at eq a ⊢
    generalize bs.val = ys at eq b ⊢
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        obtain ⟨_,_,word,ne⟩ := positive_head ys.length b
        rw [List.length_cons,word] at eq
        exact (ne (List.cons.inj eq).1.symm).elim
    | cons x xs =>
      cases ys with
      | nil =>
        obtain ⟨_,_,word,ne⟩ := positive_head xs.length a
        rw [List.length_cons,word] at eq
        exact (ne (List.cons.inj eq).1).elim
      | cons y ys =>
        rw [List.append_assoc,List.flatMap_cons,List.flatMap_cons,List.append_assoc (writerRowSpec x)] at eq
        exact first_row eq
  have len := decBytes_injective_bounded as.bound bs.bound count
  rw [List.append_assoc,count] at eq
  have fields := flatMap_prefix (enc := writerRowSpec) prefixFree_writerFieldsBracket
    (fun row empty => by have := Etag.row_pos row;rw [empty] at this;cases this) as.val bs.val
    ⟨t,List.append_cancel_left eq⟩
  exact congrArg descriptor.Shape.mk (Slice.val_inj (fields.eq_of_length len))

private def writerFieldOpEnc : FieldEnc descriptor.Writer :=
  { β := descriptor.Write, proj := fun w => w.operation,
    enc := fun op => [writeByte op], hpf := prefixFree_writeByteSingle }
private def writerFieldUpsertEnc : FieldEnc descriptor.Writer :=
  { β := Bool, proj := fun w => w.upsert_declared,
    enc := fun b => flag b 49 48, hpf := prefixFree_flagBool }
private def writerFieldBodyEnc : FieldEnc descriptor.Writer :=
  { β := Str, proj := fun w => w.body,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
private def writerFieldBindingEnc : FieldEnc descriptor.Writer :=
  { β := descriptor.Binding, proj := fun w => w.binding,
    enc := bindingSpec, hpf := prefixFree_bindingSpec }
private def writerFieldFieldsEnc : FieldEnc descriptor.Writer :=
  { β := descriptor.Shape, proj := fun w => w.shape,
    enc := shapeBytes, hpf := shape_prefix }

private def writerEncFields : List (FieldEnc descriptor.Writer) :=
  [writerFieldOpEnc, writerFieldUpsertEnc, writerFieldBodyEnc,
    writerFieldBindingEnc, writerFieldFieldsEnc]

private theorem writerSpec_none_eq : writerSpec none = [nbyte 45] := by
  simp [writerSpec, tag]

private theorem writerSpec_some_eq (w : descriptor.Writer) :
    writerSpec (some w) = fieldsEncode writerEncFields w := by
  rcases w with ⟨op, body, bnd, fields, upsert⟩
  simp only [writerSpec, writerEncFields, writerFieldOpEnc, writerFieldUpsertEnc,
    writerFieldBodyEnc, writerFieldBindingEnc, writerFieldFieldsEnc,
    fieldsEncode, shapeBytes, List.append_assoc,
    List.append_nil]

private theorem writerEncFields_separating :
    ∀ a b : descriptor.Writer,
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
  have h5 : a.shape = b.shape :=
    h writerFieldFieldsEnc (by simp [writerEncFields])
  cases a
  cases b
  simp_all

private theorem writeByte_ne_nbyte45 (op : descriptor.Write) :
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
  { β := Str, proj := fun m => m.rpc,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
private def methodFieldInput : FieldEnc descriptor.Method :=
  { β := Str, proj := fun m => m.input,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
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
  { β := Option descriptor.Writer, proj := fun m => m.writer,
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
  have hpos := lenPrefixed_length_pos m.rpc.bytes.val
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_nil] at hlen
  omega

private theorem startsDigit_methodSpec (m : descriptor.Method) :
    StartsDigit (methodSpec m) := by
  rw [methodSpec_eq_fieldsEncode]
  unfold methodFields fieldsEncode methodFieldRpc
  exact startsDigit_append (startsDigit_lenPrefixed m.rpc.bytes.val)
    (lenPrefixed_ne_nil m.rpc.bytes.val)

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
  { β := Str, proj := fun r => r.resource_type,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
private def resourceField2 : FieldEnc descriptor.Resource :=
  { β := Str, proj := fun r => r.plural,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
private def resourceField3 : FieldEnc descriptor.Resource :=
  { β := Str, proj := fun r => r.message,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
private def resourceField4 : FieldEnc descriptor.Resource :=
  { β := Str, proj := fun r => r.service,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
private def resourceField5 : FieldEnc descriptor.Resource :=
  { β := Str, proj := fun r => r.noun,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
private def resourceField6 : FieldEnc descriptor.Resource :=
  { β := Str, proj := fun r => r.name_field,
    enc := fun t => lenPrefixed t.bytes.val, hpf := prefixFree_lenPrefixedText }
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
  have hpos := lenPrefixed_length_pos r.resource_type.bytes.val
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_nil] at hlen
  omega

private theorem startsDigit_resourceSpec (r : descriptor.Resource) :
    StartsDigit (resourceSpec r) := by
  rw [resourceSpec_eq_fieldsEncode]
  unfold resourceFields fieldsEncode resourceField1
  exact startsDigit_append (startsDigit_lenPrefixed r.resource_type.bytes.val)
    (lenPrefixed_ne_nil r.resource_type.bytes.val)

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

private theorem serviceSpec_some_eq (s : Str) :
    serviceSpec (some s) = nbyte 83 :: lenPrefixed s.bytes.val := by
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

/-- The selected protobuf symbol is a way into a logical API roster;
    raw schema bookkeeping is likewise not part of the authorization tag. -/
def SameRoster (a b : descriptor.Catalog) :=
  a.service = b.service ∧ a.resources = b.resources ∧ a.keys = b.keys ∧ a.methods = b.methods

theorem canonical_iff (a b : descriptor.Catalog) :
    canonicalSpec a = canonicalSpec b ↔ SameRoster a b := by
  constructor
  · intro eq
    simp only [canonicalSpec,List.append_assoc] at eq
    have suffix := List.append_cancel_left (List.append_cancel_left eq)
    obtain ⟨service,rest⟩ := cancel_prefixFree prefixFree_serviceSpec suffix
    obtain ⟨resources,rest⟩ := cancel_prefixFree prefixFree_resourcesSpec rest
    obtain ⟨keys,methods⟩ := cancel_prefixFree prefixFree_keysSpec rest
    exact ⟨service,resources,keys,prefixFree_methodsSpec.inj methods⟩
  rintro ⟨s,r,k,m⟩
  rw [canonicalSpec,canonicalSpec,s,r,k,m]

theorem etag_iff (a b : descriptor.Catalog) :
    etagSpec a = etagSpec b ↔ SameRoster a b := by
  rw [← canonical_iff]
  exact ⟨fun eq => escapeBytes_injective eq,fun eq => congrArg escapeBytes eq⟩

theorem descriptor_etag_iff {a b} (left : SchemaRules.CatalogFacts a)
    (right : SchemaRules.CatalogFacts b) (la : Resident a) (lb : Resident b) :
    server.etag.descriptor_etag a = server.etag.descriptor_etag b ↔ SameRoster a b :=
  (Etag.eq_iff_canonical a b (Etag.writer_indices left la) (Etag.writer_indices right lb)
    (Etag.StorageCost.fits la) (Etag.StorageCost.fits lb)).trans (canonical_iff a b)

#print axioms descriptor_etag_iff
end AuthzProof.CatalogEtagNested
