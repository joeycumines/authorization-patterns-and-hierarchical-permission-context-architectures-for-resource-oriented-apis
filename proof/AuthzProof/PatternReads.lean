module
public import AuthzProof.PatternRules
public import AuthzProof.OptionReads
public import AuthzProof.Storage

/-! Reading a pattern or a resource option gives exactly what it declares. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.PatternLex (TokenBytes VariableMeaning)

namespace AuthzProof.SchemaRules
open Gives DescriptorSize
variable {γ : Type}

theorem usize_is (a : Std.Usize) (n : Nat) (h : n < UScalarTy.Usize.size) : a = ⟨n, h⟩ ↔ a.val = n :=
  ⟨fun e => by rw [e], fun e => UScalar.val_inj e⟩

/-- A choice on a test proved to decide `p`. -/
theorem pick_test {V : γ → β → Prop} {p : Prop} {x y : Result γ} {P Q : β → Prop} {f : Result Bool} (t : ∃ b, f = .ok b ∧ (b = true ↔ p))
    (hx : p → Gives V x P) (hy : ¬ p → Gives V y Q) : Gives V (f >>= fun b => if b = true then x else y) (Pick p P Q) := by
  obtain ⟨b, e, i⟩ := t
  exact known e (pick_iff i hx hy)

theorem sized_at {n : Nat} {K : Std.Usize → β → Prop} (h : n < UScalarTy.Usize.size) (o) : Sized n K o ↔ K ⟨n, h⟩ o :=
  ⟨fun ⟨u, e, k⟩ => (UScalar.val_inj e : u = ⟨n, h⟩) ▸ k, fun k => ⟨_, rfl, k⟩⟩

theorem index_known {v : Vec α} {i : Std.Usize} {x} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp h
  rw [alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,Slice.index_usize_of_lt _ _ lt,e]

/-! ## Parts -/

theorem part_le {b : List Std.U8} : ∀ {ps : List (List Std.U8)}, ∀ p ∈ ps, p.length ≤ (List.intercalate [b.headD ⟨47, by decide⟩] ps).length := by
  intro ps; induction ps with
  | nil => intro p m; cases m
  | cons q qs ih =>
    intro p m
    cases qs with
    | nil => simp at m; subst m; simp [List.intercalate]
    | cons r rs =>
      have e : List.intercalate [b.headD ⟨47, by decide⟩] (q :: r :: rs) = q ++ [b.headD ⟨47, by decide⟩] ++ List.intercalate [b.headD ⟨47, by decide⟩] (r :: rs) := by
        simp [List.intercalate]
      rw [e]; simp only [List.length_append]
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := ih p m; omega

theorem parts_gives {V : γ → β → Prop} {t : Str} {K : List Str → β → Prop} {g : Vec Str → Result γ}
    (valid : Utf8Valid t.bytes.val)
    (room : t.bytes.val.length + 1 < UScalarTy.Usize.size)
    (h : ∀ v : Vec Str, (∀ p ∈ v.val, p.bytes.val.length ≤ t.bytes.val.length ∧ Utf8Valid p.bytes.val) →
      Gives V (g v) (K v.val)) :
    Gives V (name.parts t >>= g) (Parts t K) := by
  obtain ⟨v,e,split⟩ := NameFields.split t valid room
  have join : List.intercalate [Slash] (v.val.map NameFields.octets) = t.bytes.val := by
    rw [split,List.intercalate_splitOn]
  have short : ∀ p ∈ v.val, p.bytes.val.length ≤ t.bytes.val.length ∧ Utf8Valid p.bytes.val := by
    intro p m
    rw [← join]
    have mem : NameFields.octets p ∈ v.val.map NameFields.octets := List.mem_map_of_mem m
    exact ⟨part_le (b := []) _ mem, NameParse.fields_utf8 (join.symm ▸ valid) _ mem⟩
  refine known e ((h v short).same fun o => ⟨?_, fun k => ⟨_, split, k⟩⟩)
  rintro ⟨ps, eq, k⟩
  have : ps = v.val := (List.map_inj_right fun _ _ h => NameParse.str_ext h).mp (eq.trans split.symm)
  rw [← this]; exact k

theorem declares_known (v : Vec Atom) (id : Str) :
    ∃ b, domain.Pattern.declares ⟨v⟩ id = .ok b ∧ (b = true ↔ .Id id ∈ v.val) := by
  have same (a b : Str) : alloc.string.String.eq_slice a b = .ok (decide (a = b)) := textEquality a b
  obtain ⟨b,e,h⟩ := Scan.any (domain.Pattern.declares_loop.body id) (· = .Id id) rfl
    (by
      intro a rest
      cases a with
      | Literal _ => exact .inr ⟨by simp,rfl⟩
      | Id word =>
        by_cases h : word = id <;> simp [domain.Pattern.declares_loop.body,same,h]) v.val
  exact ⟨b,e,by simpa using h⟩

theorem pattern_gives {t : Str} (valid : Utf8Valid t.bytes.val) (live : t.bytes.val.length ≤ Storage.userEnd) :
    Gives Eq (domain.Pattern.parse t) (PatternDecl t) := by
  refine parts_gives valid (Nat.lt_of_le_of_lt (Nat.succ_le_succ live) (by decide)) fun v small => known rfl ?_
  refine each (body := fun x => domain.Pattern.parse_loop.body x.1 x.2.1 x.2.2)
    (fun xs s => s.1.val.length ≤ 256 ∧ s.2.val ≤ 65536 ∧
      ∀ x ∈ xs, x.bytes.val.length ≤ Storage.userEnd ∧ Utf8Valid x.bytes.val)
    (fun s _ => known rfl (ret (.done rfl))) (fun x xs s inv => ⟨?_, ?_⟩) v.val _
    ⟨by simp, by simp, fun p m => ⟨Nat.le_trans (small p m).1 live,(small p m).2⟩⟩

  · obtain ⟨count, size, fits⟩ := inv
    have ⟨fit,valid⟩ := fits x (by simp)
    have big : Storage.userEnd + 200000 < UScalarTy.Usize.size := by decide
    refine known rfl (pick_iff ((usize_is _ _ _).trans (by simp)) (fun _ => ret (.err rfl)) fun n256 => ?_)
    have before : ∃ u : Std.Usize, (∀ {δ : Type} (k : Std.Usize → Result δ),
        (if (alloc.vec.Vec.len s.1 != (⟨0, by decide⟩ : Std.Usize)) = true then HAdd.hAdd s.2 (⟨1, by decide⟩ : Std.Usize) >>= k else .ok s.2 >>= k) = k u) ∧
        u.val = s.2.val + if s.1.val.length = 0 then 0 else 1 := by
      by_cases z : s.1.val.length = 0
      · have : alloc.vec.Vec.len s.1 = (⟨0, by decide⟩ : Std.Usize) := (usize_is _ _ _).mpr (by simpa using z)
        exact ⟨s.2, fun k => ite_eq_right (by simp [this]), by simp [z]⟩
      · have : alloc.vec.Vec.len s.1 ≠ (⟨0, by decide⟩ : Std.Usize) := fun h => z (by simpa using (usize_is _ _ _).mp h)
        have e := UScalar.add_of_lt s.2 (⟨1, by decide⟩ : Std.Usize) (show s.2.val + 1 < _ by omega)
        exact ⟨_, fun k => (ite_eq_left (by simp [this])).trans (by rw [e]; rfl), by simp [z]⟩
    obtain ⟨u, eu, hu⟩ := before
    have hu' : u.val ≤ 65537 := by rw [hu]; split <;> omega
    rw [← hu]
    open_join k
    refine becomes (eu k) (known (UScalar.mod_of_ne_zero (alloc.vec.Vec.len s.1) (⟨2, by decide⟩ : Std.Usize) (by simp)) (pick_iff ((usize_is _ _ _).trans (by simp)) (fun _ => ?_) fun _ => ?_))
    · refine known rfl (pick_test (PatternLex.token_exact x) (fun _ => ?_) fun _ => ret (.err rfl))
      refine known (show alloc.string.String.len x = .ok x.bytes.len from rfl) ?_
      have sum : u + x.bytes.len = Result.ok ⟨u.val + x.bytes.val.length,by omega⟩ :=
        UScalar.add_eq_ok_iff.mpr (by simp)
      refine known sum ?_
      refine known (textClone x) (pick_iff Iff.rfl (fun _ => ret (.err rfl)) fun _ => ?_)
      refine push_gives (by dsimp only; omega) fun w _ => (ret (.on (s := (w, _)))).same (sized_at _)
    · refine known (show alloc.string.String.deref x = .ok x from rfl) ?_
      refine tries (PatternLex.variable_gives x valid) (fun id _ => pick_test (declares_known _ _) (fun _ => ret (.err rfl)) fun _ => ?_) (by passes)
      refine known (UScalar.add_of_lt u (⟨1, by decide⟩ : Std.Usize) (show u.val + 1 < _ by omega)) ?_
      refine known (show alloc.string.String.from_str id = .ok id from rfl) ?_
      refine pick_iff Iff.rfl (fun _ => ret (.err rfl)) fun _ => ?_
      refine push_gives (by dsimp only; omega) fun w _ => (ret (.on (s := (w, _)))).same (sized_at _)
  · intro s' h
    obtain ⟨count, size, fits⟩ := inv
    have fits : ∀ y ∈ xs, y.bytes.val.length ≤ Storage.userEnd ∧ Utf8Valid y.bytes.val := fun y m => fits y (by simp [m])
    rcases h with ⟨_, h⟩ | ⟨n, ⟨_, ⟨_, ⟨_, h⟩ | ⟨le, w, hw, n, hn, h⟩⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩⟩
    · cases h
    · cases h
    · cases h; exact ⟨by rw [hw]; simp; omega, by dsimp only; omega, fits⟩
    · cases h
    · obtain ⟨_, _, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨le, w, hw, n, hn, h⟩⟩⟩ := Then.ok h
      · cases h
      · cases h
      · cases h; exact ⟨by rw [hw]; simp; omega, by dsimp only; omega, fits⟩

/-! ## Conflicts -/

theorem ne_known (a b : Str) : core.cmp.impls.PartialEqShared.ne alloc.string.PartialEqString a b = .ok (decide (a ≠ b)) := by
  change (alloc.string.String.eq a b >>= _) = _
  rw [textEquality]; by_cases h : a = b <;> simp [h]

/-- The two agree wherever both have a literal, from `i` up to `n`. -/
def Agree (p q : List Atom) (i n : Nat) : Prop := ∀ j, i ≤ j → j < n → ∀ x y, p[j]? = some (.Literal x) → q[j]? = some (.Literal y) → x = y

theorem agree_known (p q : Vec Atom) (n : Std.Usize) (hp : n.val ≤ p.val.length) (hq : n.val ≤ q.val.length) :
    ∀ (k m : Nat) (i : Std.Usize), i.val + k = n.val → k + 1 ≤ m →
      ∃ b, iterate (fun i => descriptor.geometry.Pattern.conflicts_loop0.body p q n i) m i = .ok b ∧ (b = true ↔ Agree p.val q.val i.val n.val) := by
  intro k
  induction k with
  | zero =>
    intro m i e le
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have stop : ¬ i < n := fun h => by have : i.val < n.val := h; omega
    exact ⟨true, by simp [iterate, descriptor.geometry.Pattern.conflicts_loop0.body, stop], by simp [Agree]; omega⟩
  | succ k ih =>
    intro m i e le
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have lt : i < n := show i.val < n.val by omega
    have bound := p.bound
    have next := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (show i.val + 1 < _ by omega)
    have ap : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Atom) p i = .ok (p.val[i.val]'(by omega)) := ShapeBound.index_eq _ i (by omega)
    have aq : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Atom) q i = .ok (q.val[i.val]'(by omega)) := ShapeBound.index_eq _ i (by omega)
    have gp : p.val[i.val]? = some (p.val[i.val]'(by omega)) := List.getElem?_eq_getElem _
    have gq : q.val[i.val]? = some (q.val[i.val]'(by omega)) := List.getElem?_eq_getElem _
    have split : Agree p.val q.val i.val n.val ↔
        (∀ x y, p.val[i.val]? = some (.Literal x) → q.val[i.val]? = some (.Literal y) → x = y) ∧ Agree p.val q.val (i.val + 1) n.val :=
      ⟨fun h => ⟨h _ (Nat.le_refl _) lt, fun j a b => h j (by omega) b⟩, fun ⟨h, h'⟩ j a b => by
        by_cases e : j = i.val
        · subst e; exact h
        · exact h' j (by omega) b⟩
    obtain ⟨b, run, spec⟩ := ih m ⟨i.val + 1, by omega⟩ (by dsimp only; omega) (by omega)
    rw [split, gp, gq]
    generalize p.val[i.val]'(by omega) = x at ap
    generalize q.val[i.val]'(by omega) = y at aq
    cases x with
    | Id _ => exact ⟨b, by simpa [iterate, descriptor.geometry.Pattern.conflicts_loop0.body, lt, ap, aq, next] using run, by simpa using spec⟩
    | Literal x =>
      cases y with
      | Id _ => exact ⟨b, by simpa [iterate, descriptor.geometry.Pattern.conflicts_loop0.body, lt, ap, aq, next] using run, by simpa using spec⟩
      | Literal y =>
        by_cases same : x = y
        · exact ⟨b, by simpa [iterate, descriptor.geometry.Pattern.conflicts_loop0.body, lt, ap, aq, next, ne_known, same] using run, by simpa [same] using spec⟩
        · exact ⟨false, by simp [iterate, descriptor.geometry.Pattern.conflicts_loop0.body, lt, ap, aq, ne_known, same], by simp [same]⟩

theorem conflict_known (p q : Pattern) : ∃ b, descriptor.geometry.Pattern.conflicts p q = .ok b ∧ (b = true ↔ Conflict p q) := by
  obtain ⟨n, en, hn⟩ : ∃ n : Std.Usize, (∀ r,
      (if (alloc.vec.Vec.len p.atoms != alloc.vec.Vec.len q.atoms) = true then n % (⟨2, by decide⟩ : Std.Usize) >>= fun i =>
          if i = (⟨0, by decide⟩ : Std.Usize) then .ok false else descriptor.geometry.Pattern.conflicts_loop0 p.atoms q.atoms n ⟨0, by decide⟩
        else descriptor.geometry.Pattern.conflicts_loop1 p.atoms q.atoms n ⟨0, by decide⟩) = .ok r → descriptor.geometry.Pattern.conflicts p q = .ok r) ∧
      n.val = min p.atoms.val.length q.atoms.val.length := by
    by_cases h : alloc.vec.Vec.len p.atoms < alloc.vec.Vec.len q.atoms
    · have lt : p.atoms.len.val < q.atoms.len.val := h
      exact ⟨_, fun r e => (ite_eq_left h).trans e, by simpa using (Nat.min_eq_left (Nat.le_of_lt lt)).symm⟩
    · have ge : ¬ p.atoms.len.val < q.atoms.len.val := h
      exact ⟨_, fun r e => (ite_eq_right h).trans e, by simpa using (Nat.min_eq_right (Nat.le_of_not_lt ge)).symm⟩
  have walk : ∀ zero : Std.Usize, zero.val = 0 → ∃ b, descriptor.geometry.Pattern.conflicts_loop0 p.atoms q.atoms n zero = .ok b ∧ (b = true ↔ Agree p.atoms.val q.atoms.val 0 n.val) := fun zero h => by
    have := n.bound
    obtain ⟨b, e, i⟩ := agree_known p.atoms q.atoms n (by omega) (by omega) n.val (UScalarTy.Usize.size - zero.val) zero (by omega) (by omega)
    exact ⟨b, e, h ▸ i⟩
  obtain ⟨b, run, spec⟩ := walk ⟨0, by decide⟩ rfl
  have agree : Conflict p q ↔ (p.atoms.val.length = q.atoms.val.length ∨ n.val % 2 = 1) ∧ Agree p.atoms.val q.atoms.val 0 n.val := by
    unfold Conflict Agree; rw [hn]; simp
  by_cases len : p.atoms.val.length = q.atoms.val.length
  · have same : alloc.vec.Vec.len p.atoms = alloc.vec.Vec.len q.atoms := UScalar.val_inj (by simpa using len)
    exact ⟨b, en _ ((ite_eq_right (by simp [same])).trans run), by rw [agree]; simp [len, spec]⟩
  · have diff : alloc.vec.Vec.len p.atoms ≠ alloc.vec.Vec.len q.atoms := fun h => len (by simpa using congrArg UScalar.val h)
    have rem := UScalar.mod_of_ne_zero n (⟨2, by decide⟩ : Std.Usize) (by simp)
    by_cases even : n.val % 2 = 0
    · exact ⟨false, en _ ((ite_eq_left (by simp [diff])).trans (on_ok.mpr ⟨_, rem, ite_eq_left ((usize_is _ _ _).mpr even)⟩)),
        by rw [agree]; simp [len, even]⟩
    · exact ⟨b, en _ ((ite_eq_left (by simp [diff])).trans (on_ok.mpr ⟨_, rem, (ite_eq_right (mt (usize_is _ _ _).mp even)).trans run⟩)),
        by rw [agree]; simp [len, spec, show n.val % 2 = 1 by omega]⟩

theorem apart_gives (ps : Slice Pattern) (p) : Gives Eq (descriptor.geometry.check_pattern ps p) (Apart ps.val p) := by
  suffices go : ∀ xs : List Pattern, Gives Eq (iterate (fun i => descriptor.geometry.check_pattern_loop.body p i) (xs.length + 1) ⟨xs⟩) (Apart xs p) from
    known rfl (go ps.val)
  intro xs
  induction xs with
  | nil => unfold Apart; rw [pick_false (by simp)]; exact is_ok rfl
  | cons x xs ih =>
    obtain ⟨b, e, i⟩ := conflict_known x p
    by_cases h : Conflict x p
    · unfold Apart; rw [pick_true ⟨x, by simp, h⟩]
      have := i.mpr h; subst this
      exact becomes (y := .ok (.Err .ConflictingPatterns)) (by simp [iterate, descriptor.geometry.check_pattern_loop.body, core.slice.iter.IteratorSliceIter.next, e]) (refuses _)
    · have : b = false := by cases b <;> simp_all
      subst this
      refine becomes (by rw [List.length_cons, iterate]; simp [descriptor.geometry.check_pattern_loop.body, core.slice.iter.IteratorSliceIter.next, e]) (ih.same fun o => ?_)
      simp [Apart, h]

theorem apart_all_gives (ps qs : Slice Pattern) : Gives Eq (descriptor.geometry.check_domains ps qs) (ApartAll ps.val qs.val) := by
  suffices go : ∀ xs : List Pattern, Gives Eq (iterate (fun i => descriptor.geometry.check_domains_loop.body ps i) (xs.length + 1) ⟨xs⟩) (ApartAll ps.val xs) from
    known rfl (go qs.val)
  intro xs
  induction xs with
  | nil => unfold ApartAll; rw [pick_false (by simp)]; exact is_ok rfl
  | cons x xs ih =>
    obtain ⟨r, _, e, rfl, u⟩ := apart_gives ps x
    by_cases h : ∃ q ∈ ps.val, Conflict q x
    · unfold ApartAll; rw [pick_true ⟨x, by simp, h⟩]
      cases (u (.Err .ConflictingPatterns)).mp (.inl ⟨h, rfl⟩)
      exact becomes (y := .ok (.Err .ConflictingPatterns)) (by simp [iterate, descriptor.geometry.check_domains_loop.body, core.slice.iter.IteratorSliceIter.next, e]; rfl) (refuses _)
    · cases (u (.Ok ())).mp (.inr ⟨h, rfl⟩)
      refine becomes (by rw [List.length_cons, iterate]; simp [descriptor.geometry.check_domains_loop.body, core.slice.iter.IteratorSliceIter.next, e]; rfl) (ih.same fun o => ?_)
      simp only [ApartAll, List.mem_cons, exists_eq_or_imp, h, false_or]

theorem pattern_exact (s : Str) (valid : Utf8Valid s.bytes.val)
    (live : Storage.Addressable 1 s.bytes.val.length) (answer : PatternAnswer Pattern) :
    domain.Pattern.parse s = .ok answer ↔ PatternDecl s answer :=
  (pattern_gives valid live.count).iff answer

theorem pattern_from_str (s : Str) (valid : Utf8Valid s.bytes.val)
    (live : Storage.Addressable 1 s.bytes.val.length) (answer : PatternAnswer Pattern) :
    domain.Pattern.Insts.CoreStrTraitsFromStrPatternError.from_str s = .ok answer ↔ PatternDecl s answer :=
  pattern_exact s valid live answer

theorem atoms (p : Pattern) : domain.Pattern.impl.atoms p = .ok p.atoms := rfl

#print axioms pattern_exact
#print axioms conflict_known
end AuthzProof.SchemaRules
