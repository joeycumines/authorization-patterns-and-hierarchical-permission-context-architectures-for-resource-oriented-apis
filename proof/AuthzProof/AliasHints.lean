module
public import AuthzProof.AdviceAgreed

/-! §§3.4, 4.4. **Hints that say no more than the aliases do.** A host that derives a client's
    hints from the aliases it verifies, entry by entry, never misleads the client: every name
    resolves the same way for both, but for the one segment a hint left open. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.AliasHints
open PlanNames AliasViews
open PlanPlaces (Dash)

abbrev segs (n : name.Name) : List Str := n.segments.val

/-- An alias that stands for a name of its own depth. -/
def Level : alias.Alias → Prop
  | .Resolved n m _ => (segs m).length = (segs n).length
  | .Missing _ => True

/-- What one hint may say of the alias at its place. A target that the caller may not learn is not told. A hint that leaves a name open leaves only its last
    segment open: no alias reaches below it, and one that resolves it keeps its parent as written. -/
def Tells (aliases : Slice alias.Alias) : alias.AliasHint → alias.Alias → Prop
  | .Resolved n m, .Resolved n' m' v => n = n' ∧ m = m' ∧ Visible v = true
  | .InPlace n, .Missing n' => n = n' ∧ Canonical n ∧ ∀ a ∈ aliases.val, (segs (Alias.Spelling a)).length ≤ (segs n).length ∧ Level a
  | .InPlace n, .Resolved n' m _ => n = n' ∧ Canonical n ∧ (segs m).dropLast = (segs n).dropLast ∧
      ∀ a ∈ aliases.val, (segs (Alias.Spelling a)).length = (segs n).length ∧ Level a
  | .Unknown n, a => n = Alias.Spelling a
  | .Resolved _ _, .Missing _ => False

/-- The hints speak of the same names as the aliases, in the same order. -/
def Mirrors (hints : Slice alias.AliasHint) (aliases : Slice alias.Alias) : Prop := List.Forall₂ (Tells aliases) hints.val aliases.val

theorem Tells.name {aliases h a} (t : Tells aliases h a) : HintName h = Alias.Spelling a := by
  cases h <;> cases a <;> first | exact t.1 | exact t | exact t.elim

/-- Both sides find the entry at the same place, or neither finds one. -/
theorem lookup_pair {α β : Type} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop} (iff_ : ∀ x y, R x y → (P x ↔ Q y)) {xs ys} (h : List.Forall₂ R xs ys) :
    ∀ {x y}, Scan.Lookup P xs x → Scan.Lookup Q ys y → (x = none ∧ y = none) ∨ ∃ a ∈ xs, ∃ b ∈ ys, x = some a ∧ y = some b ∧ R a b ∧ P a := by
  induction h with
  | nil =>
    intro x y hx hy
    cases x with
    | some _ => cases Scan.First.mem (P := P) hx
    | none => cases y with
      | some _ => cases Scan.First.mem (P := Q) hy
      | none => exact .inl ⟨rfl, rfl⟩
  | @cons a b ls ms one _ ih =>
    intro x y hx hy
    by_cases p : P a
    · have q := (iff_ a b one).mp p
      cases Scan.Lookup.unique hx (y := some a) (Scan.First.cons.mpr (.inl ⟨rfl, p⟩))
      cases Scan.Lookup.unique hy (y := some b) (Scan.First.cons.mpr (.inl ⟨rfl, q⟩))
      exact .inr ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl, rfl, one, p⟩
    · have q : ¬ Q b := fun q => p ((iff_ a b one).mpr q)
      have tailX : Scan.Lookup P ls x := by
        cases x with
        | none => exact fun z m => hx z (List.mem_cons_of_mem _ m)
        | some z => exact ((Scan.First.cons.mp hx).resolve_left fun h => p (h.1 ▸ h.2)).2
      have tailY : Scan.Lookup Q ms y := by
        cases y with
        | none => exact fun z m => hy z (List.mem_cons_of_mem _ m)
        | some z => exact ((Scan.First.cons.mp hy).resolve_left fun h => q (h.1 ▸ h.2)).2
      rcases ih tailX tailY with none_ | ⟨a, ma, b, mb, rest⟩
      · exact .inl none_
      · exact .inr ⟨a, List.mem_cons_of_mem _ ma, b, List.mem_cons_of_mem _ mb, rest⟩

/-- So far the two sides have resolved the name alike. -/
structure Same (aliases : Slice alias.Alias) (w : List Str) (c r : alias.Resolution) : Prop where
  mine : c.missing.val = []
  theirs : r.missing.val = []
  text : c.segments.val = r.segments.val
  len : (∀ a ∈ aliases.val, Level a) → c.segments.val.length = w.length
  shown : r.known.val = r.segments.val ∧ r.open.val = []
  early : ∀ d, (∀ a ∈ aliases.val, (segs (Alias.Spelling a)).length = d ∧ Level a) → w.length < d → c.segments.val = w

/-- One segment is open for the client, and no alias reaches past it. -/
structure Open (aliases : Slice alias.Alias) (w : List Str) (c r : alias.Resolution) (i : Nat) : Prop where
  mine : c.missing.val.map UScalar.val = [i]
  theirs : ∀ j ∈ r.missing.val.map UScalar.val, j = i
  inside : i < w.length
  lenC : c.segments.val.length = w.length
  lenR : r.segments.val.length = w.length
  shallow : ∀ a ∈ aliases.val, (segs (Alias.Spelling a)).length ≤ i + 1
  same : ∀ j : Nat, j ≠ i → c.segments.val[j]? = r.segments.val[j]?
  here : ∀ t, c.segments.val[i]? = some t → Segment t.bytes.val
  there : ∀ t, r.segments.val[i]? = some t → Segment t.bytes.val
  lost : r.missing.val ≠ [] → r.open.val ≠ []
  kept : r.open.val ≠ [] → r.known.val = c.segments.val ∧ r.open.val.map UScalar.val = [i]

theorem canonical_last {n : name.Name} {xs : List Str} {s : Str} (h : Canonical n) (e : segs n = xs ++ [s]) : Segment s.bytes.val :=
  ((NameBytes.limits h).2.2.2 s (by change s ∈ segs n; rw [e]; exact List.mem_append_right _ List.mem_cons_self)).1

theorem grown {xs ys : List Str} {s : Str} (len : xs.length = ys.length) {i : Nat} (inside : i < xs.length) :
    ((xs ++ [s])[i]? = xs[i]?) ∧ ((ys ++ [s])[i]? = ys[i]?) ∧ ∀ j : Nat, (xs[j]? = ys[j]? → (xs ++ [s])[j]? = (ys ++ [s])[j]?) := by
  refine ⟨List.getElem?_append_left inside, List.getElem?_append_left (len ▸ inside), fun j e => ?_⟩
  by_cases h : j < xs.length
  · rw [List.getElem?_append_left h, List.getElem?_append_left (len ▸ h), e]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h), List.getElem?_append_right (len ▸ Nat.le_of_not_lt h), len]

section
variable {hints : Slice alias.AliasHint} {aliases : Slice alias.Alias}

theorem step_same (mirror : Mirrors hints aliases) (targets : Targets (.Verified aliases)) {w : List Str} {s : Str} {c r c' r' : alias.Resolution} {xs ys kc ks : Vec Str}
    (st : Same aliases w c r) (hx : xs.val = c.segments.val ++ [s]) (hy : ys.val = r.segments.val ++ [s])
    (hk : ks.val = r.known.val ++ [s])
    (sc : Step (.Advisory hints) (w ++ [s]) { c with segments := xs, known := kc } c')
    (sr : Step (.Verified aliases) (w ++ [s]) { r with segments := ys, known := ks } r') :
    c'.unknown = true ∨ Same aliases (w ++ [s]) c' r' ∨ ∃ i, Open aliases (w ++ [s]) c' r' i := by
  unfold Step at sc sr
  dsimp only at sc sr
  obtain ⟨x, lx, ex⟩ := sc
  obtain ⟨y, ly, ey⟩ := sr
  have both : ys.val = xs.val := by rw [hx, hy, st.text]
  have told : ks.val = xs.val := by rw [hk, st.shown.1, ← hy, both]
  rw [both] at ly
  have lenX (lev : ∀ a ∈ aliases.val, Level a) : xs.val.length = (w ++ [s]).length := by rw [hx, List.length_append, st.len lev, List.length_append]
  rcases lookup_pair (Q := fun a => PlanNames.Matches (Alias.Spelling a) (w ++ [s]) xs.val) (fun h a t => by rw [t.name]) mirror lx ly with ⟨rfl, rfl⟩ | ⟨h, mh, a, ma, rfl, rfl, t, hit⟩
  · cases (ex : c' = _); cases (ey : r' = _)
    refine .inr (.inl ⟨st.mine, st.theirs, both.symm, lenX, ⟨told.trans both.symm, st.shown.2⟩, fun d all lt => ?_⟩)
    change xs.val = _
    rw [hx, st.early d all (by rw [List.length_append] at lt; omega)]
  have ends {n : name.Name} (hit : PlanNames.Matches n (w ++ [s]) xs.val) : ∃ zs, segs n = zs ++ [s] := by
    rcases hit with e | e
    · exact ⟨w, e⟩
    · exact ⟨_, e.trans hx⟩
  have size {n : name.Name} (hit : PlanNames.Matches n (w ++ [s]) xs.val) (lev : ∀ a ∈ aliases.val, Level a) : (segs n).length = w.length + 1 := by
    rcases hit with e | e
    · rw [segs, e]; simp
    · rw [segs, e, lenX lev]; simp
  cases h with
  | Unknown n => exact .inl ex.1.2.2.2.1
  | Resolved n m =>
    cases a with
    | Missing _ => exact t.elim
    | Resolved n' m' v =>
      obtain ⟨rfl, rfl, seen⟩ := t
      have ex := ex.1
      have path := ey.path
      rw [ite_eq_left st.theirs] at path
      have shown := ey.shows_
      unfold PlanNames.Shows at shown
      rw [ite_eq_left ⟨seen, st.shown.2⟩] at shown
      refine .inr (.inl ⟨ex.2.2.2.2, by rw [ey.missing]; exact st.theirs, by rw [ex.1, path.1], fun lev => ?_,
        ⟨by rw [shown.1, path.1], by rw [shown.2]; exact st.shown.2⟩, fun d all lt => ?_⟩)
      · rw [ex.1]; exact (lev _ ma).trans ((size hit lev).trans (by simp))
      · have deep : (segs n).length = d := (all _ ma).1
        have long : (segs n).length = w.length + 1 := size hit fun a m => (all a m).2
        rw [List.length_append, List.length_singleton] at lt
        omega
  | InPlace n =>
    have ex := ex.1
    have gap : c'.missing.val.map UScalar.val = [xs.val.length - 1] := by rw [ex.2.2.2.2, st.mine]; rfl
    have inside {k : Nat} (e : xs.val.length = k + 1) : xs.val[k]? = some s := by
      rw [hx] at e ⊢
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at e
      rw [← e]; simp
    have hx' : xs.val.length = c.segments.val.length + 1 := by rw [hx]; simp
    cases a with
    | Missing n' =>
      obtain ⟨rfl, canon, all⟩ := t
      have lev := fun a m => (all a m).2
      have long : (segs n).length = w.length + 1 := size hit lev
      have wide : xs.val.length = w.length + 1 := (lenX lev).trans (by simp)
      have seg : Segment s.bytes.val := canonical_last canon (ends hit).choose_spec
      refine .inr (.inr ⟨w.length, by rw [gap, wide]; rfl, fun j m => ?_, by simp, by rw [ex.1]; exact lenX lev, by rw [ey.segments]; change ys.val.length = _; rw [both]; exact lenX lev,
        fun a m => long ▸ (all a m).1, fun j _ => by rw [ex.1, ey.segments]; change xs.val[j]? = ys.val[j]?; rw [both], fun q e => ?_, fun q e => ?_, fun _ e => ?_, fun _ => ⟨?_, ?_⟩⟩)
      · have lost := ey.missing
        rw [ite_eq_left st.theirs] at lost
        rw [show r'.missing.val.map UScalar.val = _ from lost, st.theirs] at m
        change j ∈ [ks.val.length - 1] at m
        rw [List.mem_singleton.mp m, told, wide]; rfl
      · rw [ex.1] at e; cases (inside wide).symm.trans e; exact seg
      · rw [ey.segments] at e; change ys.val[_]? = _ at e; rw [both] at e; cases (inside wide).symm.trans e; exact seg
      · have gap : r'.open.val.map UScalar.val = _ := ey.gap
        rw [e] at gap; simp at gap
      · rw [ey.known, ex.1]; exact told
      · rw [show r'.open.val.map UScalar.val = _ from ey.gap, st.shown.2]
        change [ks.val.length - 1] = _
        rw [told, wide]; rfl
    | Resolved n' m v =>
      obtain ⟨rfl, canon, parent, all⟩ := t
      have lev := fun a m => (all a m).2
      have long : (segs n).length = w.length + 1 := size hit lev
      have wide : xs.val.length = w.length + 1 := (lenX lev).trans (by simp)
      have written : segs n = xs.val := by
        have e := st.early _ all (by omega)
        rcases hit with h | h
        · exact (h : segs n = _).trans (by rw [hx, e])
        · exact h
      have deep : (segs m).length = w.length + 1 := (lev _ ma).trans long
      have path := ey.path
      rw [ite_eq_left st.theirs] at path
      have found : r'.missing.val = [] := by rw [ey.missing]; exact st.theirs
      refine .inr (.inr ⟨w.length, by rw [gap, wide]; rfl, fun j m => ?_, by simp, by rw [ex.1]; exact lenX lev, by rw [path.1]; exact deep.trans (by simp),
        fun a m => Nat.le_of_eq ((all a m).1.trans long), fun j ne => ?_, fun q e => ?_, fun q e => ?_, fun lost => (lost found).elim, fun shut => ?_⟩)
      · rw [found] at m; cases m
      · rw [ex.1, path.1]; change xs.val[j]? = (segs m)[j]?
        rw [← written]
        by_cases lt : j < w.length
        · have := congrArg (·[j]?) parent
          simp only [List.getElem?_dropLast] at this
          rw [ite_eq_left (by omega), ite_eq_left (by omega)] at this
          exact this.symm
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · rw [ex.1] at e; cases (inside wide).symm.trans e
        exact canonical_last canon (ends hit).choose_spec
      · rw [path.1] at e
        exact ((NameBytes.limits (targets _ _ _ ma)).2.2.2 q (List.mem_of_getElem? e)).1
      · have shown := ey.shows_
        unfold PlanNames.Shows at shown
        split at shown
        · exact (shut (by rw [shown.2]; exact st.shown.2)).elim
        · refine ⟨by rw [shown.1, ex.1]; exact told, ?_⟩
          rw [shown.2, st.shown.2]
          change [ks.val.length - 1] = _
          rw [told, wide]; rfl

theorem step_open (mirror : Mirrors hints aliases) {w : List Str} {s : Str} {c r c' r' : alias.Resolution} {xs ys kc ks : Vec Str} {i : Nat}
    (st : Open aliases w c r i) (hx : xs.val = c.segments.val ++ [s]) (hy : ys.val = r.segments.val ++ [s])
    (hk : ks.val = r.known.val ++ [s])
    (sc : Step (.Advisory hints) (w ++ [s]) { c with segments := xs, known := kc } c')
    (sr : Step (.Verified aliases) (w ++ [s]) { r with segments := ys, known := ks } r') :
    Open aliases (w ++ [s]) c' r' i := by
  have hi := st.inside
  have none_ {zs : List Str} (e : zs.length = w.length + 1) {a} (m : a ∈ aliases.val) : ¬ PlanNames.Matches (Alias.Spelling a) (w ++ [s]) zs := by
    have := st.shallow a m
    rintro (h | h) <;> (unfold segs at this; rw [h] at this)
    · rw [List.length_append, List.length_singleton] at this; omega
    · omega
  have lx : xs.val.length = w.length + 1 := by rw [hx, List.length_append, st.lenC]; rfl
  have ly : ys.val.length = w.length + 1 := by rw [hy, List.length_append, st.lenR]; rfl
  have ec : c' = { c with segments := xs, known := kc } := by
    unfold Step at sc; dsimp only at sc
    obtain ⟨x, look, eff⟩ := sc
    cases x with
    | none => exact eff
    | some h =>
      obtain ⟨a, ma, t⟩ := AdviceTruth.paired mirror h (Scan.First.mem (P := fun h => PlanNames.Matches (HintName h) (w ++ [s]) xs.val) look)
      have hit : PlanNames.Matches (HintName h) (w ++ [s]) xs.val := look.1
      rw [t.name] at hit
      exact (none_ lx ma hit).elim
  have er : r' = { r with segments := ys, known := ks } := by
    unfold Step at sr; dsimp only at sr
    obtain ⟨y, look, eff⟩ := sr
    cases y with
    | none => exact eff
    | some a =>
      exact (none_ ly (Scan.First.mem (P := fun a => PlanNames.Matches (Alias.Spelling a) (w ++ [s]) ys.val) look) look.1).elim
  subst ec; subst er
  have g := grown (s := s) (st.lenC.trans st.lenR.symm) (i := i) (by rw [st.lenC]; exact hi)
  refine ⟨st.mine, st.theirs, by rw [List.length_append]; omega, lx.trans (by simp), ly.trans (by simp), st.shallow, fun j ne => ?_, fun t e => st.here t ?_, fun t e => st.there t ?_,
    st.lost, fun lost => ⟨by change ks.val = xs.val; rw [hk, hx, (st.kept lost).1], (st.kept lost).2⟩⟩
  · change xs.val[j]? = ys.val[j]?; rw [hx, hy]; exact g.2.2 j (st.same j ne)
  · change xs.val[i]? = _ at e; rw [hx, g.1] at e; exact e
  · change ys.val[i]? = _ at e; rw [hy, g.2.1] at e; exact e

/-- Once unknown, a name stays unknown. -/
theorem unknown_stays {c c' : alias.Resolution} {w} (h : Step (.Advisory hints) w c c') (e : c.unknown = true) : c'.unknown = true := by
  obtain ⟨_ | a, _, effect⟩ := h
  · rw [effect]; exact e
  · obtain ⟨core, _⟩ := effect
    cases a with
    | Resolved _ _ => exact core.2.2.2.1.trans e
    | InPlace _ => exact core.2.2.2.1.trans e
    | Unknown _ => exact core.2.2.2.1

theorem alike (mirror : Mirrors hints aliases) (targets : Targets (.Verified aliases)) {parts c} (hc : Resolved (.Advisory hints) parts c) :
    ∀ {r}, Resolved (.Verified aliases) parts r → c.unknown = true ∨ Same aliases parts c r ∨ ∃ i, Open aliases parts c r i := by
  induction hc with
  | initial =>
    intro r hr
    cases hr.unique .initial
    exact .inr (.inl ⟨rfl, rfl, rfl, fun _ => rfl, ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩)
  | @next w s prior xs kc out _ hx _ step ih =>
    intro r hr
    obtain ⟨before, ys, ks, hr', hy, hk, step'⟩ := resolved_more hr
    cases u : prior.unknown with
    | true => exact .inl (unknown_stays step u)
    | false =>
      rcases ih hr' with bad | same | ⟨i, open_⟩
      · rw [u] at bad; cases bad
      · exact step_same mirror targets same hx hy hk step step'
      · exact .inr (.inr ⟨i, step_open mirror open_ hx hy hk step step'⟩)

/-- Neither reading of a name is longer than the text it began from and the longest target. -/
theorem resolved_weight {M : Nat} (big : ∀ n m v, alias.Alias.Resolved n m v ∈ aliases.val → weight (segs m) ≤ M) {parts r} (h : Resolved (.Verified aliases) parts r) :
    weight r.segments.val ≤ weight parts + M ∧ weight r.known.val ≤ weight parts + M := by
  induction h with
  | initial => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | @next w s prior xs ks out _ hx hk step ih =>
    have grew : weight xs.val ≤ weight (w ++ [s]) + M := by have := ih.1; rw [hx, weight_append, weight_append]; omega
    have told : weight ks.val ≤ weight (w ++ [s]) + M := by have := ih.2; rw [hk, weight_append, weight_append]; omega
    rcases step_effect step with same | ⟨a, ma, eff⟩
    · rw [same]; exact ⟨grew, told⟩
    cases a with
    | Resolved n m v =>
      have fits := Nat.le_trans (big n m v ma) (Nat.le_add_left M (weight (w ++ [s])))
      have path := eff.path
      have shown := eff.shows_
      unfold PlanNames.Shows at shown
      constructor
      · split at path <;> rw [path.1] <;> assumption
      · split at shown <;> rw [shown.1] <;> assumption
    | Missing n => rw [eff.segments, eff.known]; exact ⟨grew, told⟩

/-- **Hints that mirror the aliases never contradict them**, over any name short enough that the server can
    still spell it once resolved. -/
theorem mirrors_agree (mirror : Mirrors hints aliases) (targets : Targets (.Verified aliases)) {s : Str} {M : Nat}
    (big : ∀ n m v, alias.Alias.Resolved n m v ∈ aliases.val → weight (segs m) ≤ M) (room : s.bytes.val.length + M ≤ 65536) : Agreeing hints aliases s := by
  intro parts split _ c r hc hr known
  have weigh : weight parts = s.bytes.val.length + 1 := by
    rw [← split_weight s.bytes.val, ← split, List.map_map]; rfl
  have small {xs : List Str} (h : weight xs ≤ weight parts + M) : (spelling xs).length ≤ 65536 := by
    have b := spelling_weight xs
    split at b <;> rename_i empty
    · rw [empty]; exact Nat.zero_le _
    · omega
  obtain ⟨found, told⟩ := resolved_weight big hr
  have found := small found
  have told := small told
  rcases alike mirror targets hc hr with bad | same | ⟨i, op⟩
  · rw [known] at bad; cases bad
  · refine ⟨?_, fun shut => (shut same.shown.2).elim⟩
    rw [Serves.found same.theirs]
    refine ⟨by rw [same.text], fun j _ => ⟨by rw [same.theirs]; simp, by rw [same.text]⟩, ?_, ?_, fun _ => found⟩ <;> intro i m <;> rw [same.mine] at m <;> cases m
  -- What the caller may know is what the client was told: the name with one segment open.
  have veiled (shut : r.open.val ≠ []) : Keeps c (Veils r) := by
    obtain ⟨own, open_⟩ := op.kept shut
    unfold Veils
    refine ⟨by rw [own], fun j no => ?_, fun j m => ?_, fun j m => ?_, fun _ => told⟩
    · rw [own, open_, ← op.mine]; exact ⟨no, rfl⟩
    · rw [op.mine] at m; cases List.mem_singleton.mp m; exact op.here
    · rw [op.mine] at m; cases List.mem_singleton.mp m; rw [own]; exact op.here
  refine ⟨?_, veiled⟩
  by_cases miss : r.missing.val = []
  case neg =>
    have shut := op.lost miss
    rw [show Serves r = Veils r by simp [Serves, shut, miss]]
    exact veiled shut
  rw [Serves.found miss]
  refine ⟨op.lenC.trans op.lenR.symm, fun j no => ?_, fun j m => ?_, fun j m => ?_, fun _ => found⟩
  · rw [op.mine] at no
    have ne : j ≠ i := fun e => no (e ▸ List.mem_cons_self)
    exact ⟨fun m => ne (op.theirs j m), op.same j ne⟩
  · rw [op.mine] at m; cases List.mem_singleton.mp m; exact op.here
  · rw [op.mine] at m; cases List.mem_singleton.mp m; exact op.there

open AdviceAgreed Binder in
/-- **A call's hints, made from its aliases, are consistent with them.** -/
theorem mirrors_consistent {cat : descriptor.Catalog} {call : request.Call} (mirror : Mirrors hints aliases) (targets : Targets (.Verified aliases)) {M : Nat}
    (big : ∀ n m v, alias.Alias.Resolved n m v ∈ aliases.val → weight (segs m) ≤ M)
    (room : ∀ m ∈ cat.methods.val, m.rpc = call.rpc → ∀ msg, ReadsBody JsonBody cat.schema m call msg → PlanPairs.Speaks (fun s => s.bytes.val.length + M ≤ 65536) msg m) :
    Consistent cat call hints aliases := fun m mem rpc msg reads =>
  let short := room m mem rpc msg reads
  ⟨fun p s t => mirrors_agree mirror targets big (short.text p s t), fun e f i p vs v s ms => mirrors_agree mirror targets big (short.item e f i p vs v s ms)⟩
end

#print axioms mirrors_consistent
end AuthzProof.AliasHints
