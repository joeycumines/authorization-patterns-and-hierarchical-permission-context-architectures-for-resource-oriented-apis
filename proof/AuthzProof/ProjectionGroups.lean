module
public import AuthzProof.ProjectionClaims

/-! §4.1. A context lists each claim form once with the set of keys it holds
    for, and a response lists each key set once under its own positive number. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionGroups
open Triple ContextProjectionGeometry NameOrder Hierarchy

/-- What a group states, apart from its keys. -/
abbrev Form := context.Scope × context.Kind × alloc.vec.Vec context.Scope

def Neat (f : Form) : Prop := Canonical (ScopeName f.1) ∧ ∀ h ∈ f.2.2.val, Canonical (ScopeName h)

theorem scope_matches_exact (a b : context.Scope) (ha : Canonical (ScopeName a)) (hb : Canonical (ScopeName b)) :
    ∃ r, context.scope_matches a b = .ok r ∧ (r = true ↔ a = b) := by
  cases a <;> cases b <;> try first | (refine ⟨false, rfl, ?_⟩; simp) | (refine ⟨true, rfl, ?_⟩; simp)
  all_goals
    refine ⟨_, nameEquality _ _, ?_⟩
    have := nameEqualityTrue ha hb
    simp only [ScopeName] at this
    rw [nameEquality, Result.ok.injEq] at this
    exact this.trans (by simp)

theorem kind_matches (a b : context.Kind) :
    ∃ r, context.Kind.Insts.CoreCmpPartialEqKind.eq a b = .ok r ∧ (r = true ↔ a = b) := by
  cases a <;> cases b <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

theorem holes_match_exact (a b : Slice context.Scope) (ha : ∀ h ∈ a.val, Canonical (ScopeName h))
    (hb : ∀ h ∈ b.val, Canonical (ScopeName h)) : ∃ r, context.holes_match a b = .ok r ∧ (r = true ↔ a = b) := by
  unfold context.holes_match
  by_cases len : a.val.length = b.val.length
  case neg =>
    have ne : (a.len != b.len) = true := by
      rw [bne_iff_ne]; intro e
      exact len (by have := congrArg (·.val) e; simpa [ProjectionCells.slen] using this)
    exact ⟨false, by simp only [ne, ite_true], by simp; intro e; exact len (e ▸ rfl)⟩
  have eqn : (a.len != b.len) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.val_inj; rw [ProjectionCells.slen, ProjectionCells.slen, len]
  simp only [eqn, Bool.false_eq_true, ite_false]
  have walk : ⦃⌜True⌝⦄ context.holes_match_loop a b ⟨0, by decide⟩ ⦃⇓ r => ⌜r = true ↔ a = b⌝⦄ := by
    refine loop_total (σ := Std.Usize) (fun i => i.val ≤ a.val.length ∧ a.val.take i.val = b.val.take i.val)
      (fun i => a.val.length - i.val) (fun r : Bool => r = true ↔ a = b) ?_ _ ⟨Nat.zero_le _, by simp⟩
      (by have := a.bound; simp [LoopBound.steps]; omega)
    rintro i ⟨le, same⟩
    refine total_iff.mpr fun _ => ?_
    unfold context.holes_match_loop.body
    by_cases lt : i < a.len
    case neg =>
      simp only [lt, ite_false]
      refine ⟨_, rfl, ?_⟩
      have := mt (ProjectionCells.slen a ▸ id : i.val < a.val.length → i.val < a.len.val) lt
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at same
      simpa using Slice.val_inj same
    have la : i.val < a.val.length := ProjectionCells.slen a ▸ lt
    have lb : i.val < b.val.length := len ▸ la
    obtain ⟨x, rx, ex⟩ := total (slice_index_spec a i) la
    obtain ⟨y, ry, ey⟩ := total (slice_index_spec b i) lb
    have gx : a.val[i.val]? = some x := ex
    have gy : b.val[i.val]? = some y := ey
    obtain ⟨r, run, law⟩ := scope_matches_exact x y (ha _ (List.mem_of_getElem? gx)) (hb _ (List.mem_of_getElem? gy))
    simp only [lt, ite_true, rx, ry, run, bind_ok]
    cases r
    · refine ⟨_, rfl, ?_⟩
      have ne : x ≠ y := fun e => Bool.false_ne_true (law.mpr e)
      simp only [Bool.false_eq_true, false_iff]
      rintro rfl; rw [gx] at gy; exact ne (Option.some.inj gy)
    · have e := law.mp rfl
      obtain ⟨j, rj, ej⟩ := total (add_spec i ⟨1, by decide⟩) (by have := a.bound; show i.val + 1 < _; omega)
      have ej : j.val = i.val + 1 := ej
      simp only [ite_true, rj, bind_ok]
      refine ⟨_, rfl, ⟨by omega, ?_⟩, by omega⟩
      rw [ej, List.take_add_one, List.take_add_one, same, gx, gy, e]
  exact total walk trivial

/-! ## Collecting the keys of each form -/

/-- The forms told so far, each once, with the keys told for it. -/
structure Grouped (told : Str → Form → Prop) (n : Nat) (forms : List Form) (keys : List (alloc.vec.Vec Str)) : Prop where
  size : forms.length ≤ n
  even : keys.length = forms.length
  neat : ∀ f ∈ forms, Neat f
  once : forms.Nodup
  few : ∀ ks ∈ keys, ks.val.length ≤ n
  some_ : ∀ ks ∈ keys, ks.val ≠ []
  mem : ∀ (i : Nat) f ks, forms[i]? = some f → keys[i]? = some ks → ∀ k, k ∈ ks.val ↔ told k f
  all : ∀ k f, told k f → f ∈ forms

theorem Grouped.empty : Grouped (fun _ _ => False) 0 [] [] :=
  ⟨Nat.le_refl _, rfl, nofun, .nil, nofun, nofun, fun i f ks h => by simp at h, nofun⟩

theorem Grouped.congr {told told' n forms keys} (g : Grouped told n forms keys) (h : ∀ k f, told k f ↔ told' k f) :
    Grouped told' n forms keys :=
  ⟨g.size, g.even, g.neat, g.once, g.few, g.some_, fun i f ks hf hk k => (g.mem i f ks hf hk k).trans (h k f),
    fun k f t => g.all k f ((h k f).mpr t)⟩

theorem Grouped.weaken {told n m forms keys} (g : Grouped told n forms keys) (h : n ≤ m) : Grouped told m forms keys :=
  ⟨Nat.le_trans g.size h, g.even, g.neat, g.once, fun ks m' => Nat.le_trans (g.few ks m') h, g.some_, g.mem, g.all⟩

/-- Adding a key to a listed form replaces only that form's keys. -/
private theorem Grouped.join {told n forms keys} (g : Grouped told n forms keys) {i : Nat} {f : Form}
    {ks ks' : alloc.vec.Vec Str} {key : Str} (hf : forms[i]? = some f) (hk : keys[i]? = some ks)
    (put : ∀ k, k ∈ ks'.val ↔ k ∈ ks.val ∨ k = key) (len : ks'.val.length ≤ ks.val.length + 1) :
    Grouped (fun k f' => told k f' ∨ k = key ∧ f' = f) (n + 1) forms (keys.set i ks') := by
  have li : i < keys.length := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨by have := g.size; omega, by simp [g.even], g.neat, g.once, fun x m => ?_, fun x m => ?_, fun j f' x hj hx k => ?_, ?_⟩
  · rcases List.mem_or_eq_of_mem_set m with m | rfl
    · have := g.few x m; omega
    · have := g.few ks (List.mem_of_getElem? hk); omega
  · rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact g.some_ x m
    · exact List.ne_nil_of_mem ((put key).mpr (.inr rfl))
  · by_cases e : j = i
    · subst e
      rw [hf] at hj; cases hj
      rw [List.getElem?_set_self li] at hx; cases hx
      rw [put, g.mem j f ks hf hk]; simp
    · rw [List.getElem?_set_ne (Ne.symm e)] at hx
      rw [g.mem j f' x hj hx]
      have ne : f' ≠ f := by
        rintro rfl
        have lj := (List.getElem?_eq_some_iff.mp hj)
        have li' := (List.getElem?_eq_some_iff.mp hf)
        exact e ((List.Nodup.getElem_inj_iff g.once).mp (lj.2.trans li'.2.symm))
      simp [ne]
  · rintro k f' (t | ⟨_, rfl⟩)
    · exact g.all k f' t
    · exact List.mem_of_getElem? hf

private theorem Grouped.open_ {told n forms keys} (g : Grouped told n forms keys) {f : Form} {key : Str} (neat : Neat f)
    (fresh : f ∉ forms) {ks : alloc.vec.Vec Str} (one : ks.val = [key]) :
    Grouped (fun k f' => told k f' ∨ k = key ∧ f' = f) (n + 1) (forms ++ [f]) (keys ++ [ks]) := by
  refine ⟨by simp [g.size], by simp [g.even], fun x m => ?_, ?_, fun x m => ?_, fun x m => ?_, fun j f' x hj hx k => ?_, ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact g.neat x m
    · exact List.mem_singleton.mp m ▸ neat
  · exact List.nodup_append.mpr ⟨g.once, by simp, fun a ha b hb e => fresh (List.mem_singleton.mp hb ▸ e ▸ ha)⟩
  · rcases List.mem_append.mp m with m | m
    · have := g.few x m; omega
    · rw [List.mem_singleton.mp m, one]; simp
  · rcases List.mem_append.mp m with m | m
    · exact g.some_ x m
    · rw [List.mem_singleton.mp m, one]; simp
  · by_cases l : j < forms.length
    · rw [List.getElem?_append_left l] at hj
      rw [List.getElem?_append_left (g.even ▸ l)] at hx
      have ne : f' ≠ f := fun e => fresh (e ▸ List.mem_of_getElem? hj)
      rw [g.mem j f' x hj hx]; simp [ne]
    · have e : j = forms.length := by have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
      subst e
      simp at hj; subst hj
      rw [← g.even] at hx; simp at hx; subst hx
      rw [one, List.mem_singleton]
      exact ⟨fun h => .inr ⟨h, rfl⟩, fun h => h.elim (fun t => absurd (g.all k _ t) fresh) (·.1)⟩
  · rintro k f' (t | ⟨_, rfl⟩)
    · exact List.mem_append_left _ (g.all k f' t)
    · exact List.mem_append_right _ List.mem_cons_self

theorem add_form_exact {told n} (forms : alloc.vec.Vec Form) (keys : alloc.vec.Vec (alloc.vec.Vec Str))
    (g : Grouped told n forms.val keys.val) (scope : context.Scope) (kind : context.Kind)
    (holes : alloc.vec.Vec context.Scope) (neat : Neat (scope, kind, holes)) (key : Str)
    (room : n + 2 < UScalarTy.Usize.size) :
    ∃ r, context.add_form forms keys scope kind holes key = .ok r ∧
      Grouped (fun k f => told k f ∨ k = key ∧ f = (scope, kind, holes)) (n + 1) r.1.val r.2.val := by
  have size := g.size
  have walk : ⦃⌜True⌝⦄ context.add_form_loop forms keys scope kind holes key ⟨0, by decide⟩
      ⦃⇓ r => ⌜Grouped (fun k f => told k f ∨ k = key ∧ f = (scope, kind, holes)) (n + 1) r.1.val r.2.val⌝⦄ := by
    refine loop_total (σ := Std.Usize) (fun i => i.val ≤ forms.val.length ∧ (scope, kind, holes) ∉ forms.val.take i.val)
      (fun i => forms.val.length - i.val)
      (fun r : alloc.vec.Vec Form × alloc.vec.Vec (alloc.vec.Vec Str) =>
        Grouped (fun k f => told k f ∨ k = key ∧ f = (scope, kind, holes)) (n + 1) r.1.val r.2.val) ?_ _ ⟨Nat.zero_le _, by simp⟩
      (by simp [LoopBound.steps]; omega)
    rintro i ⟨le, fresh⟩
    refine total_iff.mpr fun _ => ?_
    unfold context.add_form_loop.body
    by_cases lt : i < forms.len
    case neg =>
      have full : forms.val.length ≤ i.val := by have := mt (inside forms i).mpr lt; omega
      rw [List.take_of_length_le full] at fresh
      obtain ⟨fs, r1, e1⟩ := total (push_spec forms (scope, kind, holes)) (by omega)
      obtain ⟨one, r2, e2⟩ := total (push_spec (alloc.vec.Vec.new Str) key) (by show 0 + 1 < _; omega)
      obtain ⟨ks, r3, e3⟩ := total (push_spec keys one) (by rw [g.even]; omega)
      simp only [lt, ite_false, r1, textClone, r2, r3, bind_ok]
      refine ⟨_, rfl, show Grouped _ _ fs.val ks.val from ?_⟩
      rw [e1, e3]
      exact g.open_ neat fresh (by simpa using e2)
    have li := (inside forms i).mp lt
    have hf := List.getElem?_eq_getElem li
    generalize forms.val[i.val] = f at hf
    obtain ⟨s, k, v⟩ := f
    obtain ⟨cs, chs⟩ := g.neat _ (List.mem_of_getElem? hf)
    obtain ⟨b, rb, lb⟩ := scope_matches_exact s scope cs neat.1
    obtain ⟨b1, rb1, lb1⟩ := kind_matches k kind
    obtain ⟨b2, rb2, lb2⟩ := holes_match_exact v holes chs neat.2
    obtain ⟨j, rj, ej⟩ := total (add_spec i ⟨1, by decide⟩) (by show i.val + 1 < _; omega)
    have ej : j.val = i.val + 1 := ej
    have on (ne : (s, k, v) ≠ (scope, kind, holes)) : j.val ≤ forms.val.length ∧ (scope, kind, holes) ∉ forms.val.take j.val := by
      refine ⟨by omega, ?_⟩
      rw [ej, List.take_add_one, hf]
      simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
      exact ⟨fresh, Ne.symm ne⟩
    simp only [lt, ite_true, ProjectionMerge.known hf, rb, bind_ok]
    cases b
    · simp only [Bool.false_eq_true, ite_false, rj, bind_ok]
      exact ⟨_, rfl, on fun e => Bool.false_ne_true (lb.mpr (congrArg (·.1) e)), by omega⟩
    cases b1
    · simp only [Bool.false_eq_true, ite_false, ite_true, rb1, rj, bind_ok]
      exact ⟨_, rfl, on fun e => Bool.false_ne_true (lb1.mpr (congrArg (·.2.1) e)), by omega⟩
    cases b2
    · simp only [Bool.false_eq_true, ite_false, ite_true, rb1, alloc.vec.Vec.deref_eq, rb2, rj, bind_ok]
      exact ⟨_, rfl, on fun e => Bool.false_ne_true (lb2.mpr (congrArg (·.2.2) e)), by omega⟩
    obtain rfl := lb.mp rfl
    obtain rfl := lb1.mp rfl
    obtain rfl := lb2.mp rfl
    have lk : i.val < keys.val.length := g.even ▸ li
    have hk := List.getElem?_eq_getElem lk
    generalize keys.val[i.val] = ks at hk
    have few := g.few ks (List.mem_of_getElem? hk)
    simp only [ite_true, rb1, alloc.vec.Vec.deref_eq, rb2, bind_ok, ProjectionMerge.known hk, containsString]
    by_cases has : key ∈ ks.val
    · simp only [has, decide_true, ite_true]
      refine ⟨_, rfl, ?_⟩
      have := g.join (ks' := ks) hf hk (key := key) (fun x => ⟨.inl, fun h => h.elim id (· ▸ has)⟩) (by omega)
      rwa [show keys.val.set i.val ks = keys.val by
        obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.mp hk; rw [← e, List.set_getElem_self]] at this
    · obtain ⟨⟨w, back⟩, rw_, ew, eb⟩ := total (vec_index_mut_spec keys i) lk
      obtain ⟨ks', rp, ep⟩ := total (push_spec ks key) (by omega)
      have : w = ks := by have : keys.val[i.val]? = some w := ew; rw [hk] at this; exact (Option.some.inj this).symm
      subst this
      simp only [has, decide_false, Bool.false_eq_true, ite_false, rw_, textClone, rp, bind_ok]
      refine ⟨_, rfl, show Grouped _ _ forms.val (back ks').val from ?_⟩
      have e : (back ks').val = keys.val.set i.val ks' := by rw [eb]
      rw [e]
      exact g.join hf hk (by simp [ep]) (by simp [ep])
  exact total walk trivial

/-! ## Numbering key sets -/

/-- Each set of keys is sorted, nonempty and listed once, numbered from one in the wire's 32-bit field. The field
    wraps, so the numbers tell the sets apart as long as there are fewer than `2 ^ 31` of them. -/
structure Table (sets : List context.KeySet) : Prop where
  ids : ∀ (i : Nat) s, sets[i]? = some s → s.id = IScalar.wrap .I32 ((i + 1 : Nat) : Int)
  sorted : ∀ s ∈ sets, s.keys.val.Pairwise (Lt text) ∧ s.keys.val ≠ []
  once : (sets.map (·.keys)).Nodup

theorem Table.nil : Table [] := ⟨fun _ _ h => (List.not_mem_nil (List.mem_of_getElem? h)).elim, fun _ h => (List.not_mem_nil h).elim, List.nodup_nil⟩

theorem Table.number {sets} (t : Table sets) (short : sets.length < 2 ^ 31) {i : Nat} {s} (at_ : sets[i]? = some s) : s.id.val = i + 1 := by
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  rw [t.ids i s at_]
  refine (IScalar.wrap_val_of_in_range .I32 _ ?_).trans rfl
  have h : (IScalarTy.I32.half : Int) = 2 ^ 31 := rfl
  rw [h]; omega

/-- A number names one set. -/
theorem Table.named {sets} (t : Table sets) (short : sets.length < 2 ^ 31) {a b : context.KeySet} (ha : a ∈ sets) (hb : b ∈ sets)
    (e : a.id = b.id) : a = b := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
  have x := t.number short hi
  have y := t.number short hj
  rw [e] at x
  have : i = j := by omega
  subst this; rw [hi] at hj; exact Option.some.inj hj

theorem sort_texts (xs : alloc.vec.Vec Str) (room : xs.val.length + 2 < UScalarTy.Usize.size) :
    ∃ ys, context.sort_dedup_texts xs = .ok ys ∧ ys.val.Pairwise (Lt text) ∧ ∀ k, k ∈ ys.val ↔ k ∈ xs.val := by
  have walk : ⦃⌜True⌝⦄ context.sort_dedup_texts_loop xs (alloc.vec.Vec.new Str) ⟨0, by decide⟩
      ⦃⇓ ys => ⌜ys.val.Pairwise (Lt text) ∧ ∀ k, k ∈ ys.val ↔ k ∈ xs.val⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec Str × Std.Usize)
      (fun s => s.2.val ≤ xs.val.length ∧ s.1.val.length ≤ s.2.val ∧ s.1.val.Pairwise (Lt text) ∧
        ∀ k, k ∈ s.1.val ↔ k ∈ xs.val.take s.2.val)
      (fun s => xs.val.length - s.2.val)
      (fun ys : alloc.vec.Vec Str => ys.val.Pairwise (Lt text) ∧ ∀ k, k ∈ ys.val ↔ k ∈ xs.val) ?_
      (alloc.vec.Vec.new Str, ⟨0, by decide⟩) ⟨Nat.zero_le _, by simp, by simp, by simp⟩ (by simp [LoopBound.steps]; omega)
    rintro ⟨out, i⟩ ⟨le, size, sorted, mem⟩
    dsimp only at le size sorted mem ⊢
    refine total_iff.mpr fun _ => ?_
    unfold context.sort_dedup_texts_loop.body
    by_cases lt : i < xs.len
    case neg =>
      simp only [lt, ite_false]
      refine ⟨_, rfl, sorted, fun k => ?_⟩
      have := mt (inside xs i).mpr lt
      rw [mem, List.take_of_length_le (by omega)]
    have li := (inside xs i).mp lt
    have hx := List.getElem?_eq_getElem li
    generalize xs.val[i.val] = x at hx
    obtain ⟨ys, run, sorted', mem', size'⟩ := insert_text out x sorted (by omega)
    obtain ⟨j, rj, ej⟩ := total (add_spec i ⟨1, by decide⟩) (by show i.val + 1 < _; omega)
    have ej : j.val = i.val + 1 := ej
    simp only [lt, ite_true, ProjectionMerge.known hx, run, rj, bind_ok]
    refine ⟨_, rfl, ⟨?_, ?_, sorted', fun k => ?_⟩, ?_⟩
    · show j.val ≤ _; omega
    · show ys.val.length ≤ j.val; omega
    · show _ ↔ k ∈ xs.val.take j.val
      rw [mem', mem, ej, List.take_add_one, hx]; simp
    · show _ - j.val < _; omega
  exact total walk trivial

private theorem same_keys (sets : alloc.vec.Vec context.KeySet) (keys : Slice Str) (i : Std.Usize) (s : context.KeySet)
    (here : sets.val[i.val]? = some s) (len : s.keys.val.length = keys.val.length) :
    ∃ r, context.key_set_id_loop0_loop0 sets keys i ⟨0, by decide⟩ = .ok r ∧ (r = true ↔ s.keys = keys) := by
  have walk : ⦃⌜True⌝⦄ context.key_set_id_loop0_loop0 sets keys i ⟨0, by decide⟩ ⦃⇓ r => ⌜r = true ↔ s.keys = keys⌝⦄ := by
    refine loop_total (σ := Std.Usize) (fun j => j.val ≤ keys.val.length ∧ s.keys.val.take j.val = keys.val.take j.val)
      (fun j => keys.val.length - j.val) (fun r : Bool => r = true ↔ s.keys = keys) ?_ _ ⟨Nat.zero_le _, by simp⟩
      (by have := keys.bound; simp [LoopBound.steps]; omega)
    rintro j ⟨le, same⟩
    refine total_iff.mpr fun _ => ?_
    unfold context.key_set_id_loop0_loop0.body
    by_cases lt : j < keys.len
    case neg =>
      simp only [lt, ite_false]
      refine ⟨_, rfl, ?_⟩
      have := mt (ProjectionCells.slen keys ▸ id : j.val < keys.val.length → j.val < keys.len.val) lt
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at same
      simpa using Slice.val_inj same
    have lb : j.val < keys.val.length := ProjectionCells.slen keys ▸ lt
    have la : j.val < s.keys.val.length := len ▸ lb
    obtain ⟨y, ry, ey⟩ := total (slice_index_spec keys j) lb
    have gy : keys.val[j.val]? = some y := ey
    have gx := List.getElem?_eq_getElem la
    generalize s.keys.val[j.val] = x at gx
    have test : core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString x y = .ok (!decide (x = y)) := by
      show (do let b ← alloc.string.String.eq x y; pure (!b)) = _
      rw [textEquality, bind_ok]; rfl
    simp only [lt, ite_true, ProjectionMerge.known here, ProjectionMerge.known gx, ry, bind_ok, test]
    by_cases e : x = y
    · obtain ⟨j', rj, ej⟩ := total (add_spec j ⟨1, by decide⟩) (by have := keys.bound; show j.val + 1 < _; omega)
      have ej : j'.val = j.val + 1 := ej
      simp only [e, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, rj, bind_ok]
      refine ⟨_, rfl, ⟨?_, ?_⟩, ?_⟩
      · show j'.val ≤ _; omega
      · show s.keys.val.take j'.val = keys.val.take j'.val
        rw [ej, List.take_add_one, List.take_add_one, same, gx, gy, e]
      · show _ - j'.val < _; omega
    · simp only [e, decide_false, Bool.not_false, ite_true]
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro eq; rw [eq, gy] at gx; exact e (Option.some.inj gx).symm
  exact total walk trivial

/-- A set already listed keeps its number; a new one is appended under the next. -/
theorem key_set_id_exact (sets : alloc.vec.Vec context.KeySet) (keys : alloc.vec.Vec Str) (t : Table sets.val)
    (sorted : keys.val.Pairwise (Lt text)) (some_ : keys.val ≠ []) (room : sets.val.length + 1 < UScalarTy.Usize.size) :
    ∃ id out, context.key_set_id sets keys = .ok (id, out) ∧ Table out.val ∧
      (∃ s ∈ out.val, s.id = id ∧ s.keys = keys) ∧
      (out = sets ∨ ∃ s, out.val = sets.val ++ [s] ∧ s.id = id ∧ s.keys = keys) := by
  have walk : ⦃⌜True⌝⦄ context.key_set_id_loop0 sets keys ⟨0, by decide⟩
      ⦃⇓ r => ⌜Table r.2.val ∧ (∃ s ∈ r.2.val, s.id = r.1 ∧ s.keys = keys) ∧
        (r.2 = sets ∨ ∃ s, r.2.val = sets.val ++ [s] ∧ s.id = r.1 ∧ s.keys = keys)⌝⦄ := by
    refine loop_total (σ := Std.Usize) (fun i => i.val ≤ sets.val.length ∧ ∀ s ∈ sets.val.take i.val, s.keys ≠ keys)
      (fun i => sets.val.length - i.val)
      (fun r : Std.I32 × alloc.vec.Vec context.KeySet => Table r.2.val ∧ (∃ s ∈ r.2.val, s.id = r.1 ∧ s.keys = keys) ∧
        (r.2 = sets ∨ ∃ s, r.2.val = sets.val ++ [s] ∧ s.id = r.1 ∧ s.keys = keys)) ?_ (⟨0, by decide⟩ : Std.Usize) ⟨Nat.zero_le _, by simp⟩
      (by simp [LoopBound.steps]; omega)
    rintro i ⟨le, fresh⟩
    refine total_iff.mpr fun _ => ?_
    unfold context.key_set_id_loop0.body
    by_cases lt : i < sets.len
    case neg =>
      have full : sets.val.length ≤ i.val := by have := mt (inside sets i).mpr lt; omega
      rw [List.take_of_length_le full] at fresh
      obtain ⟨j, rj, ej⟩ := total (add_spec sets.len ⟨1, by decide⟩) (by rw [alloc.vec.Vec.len_val]; show _ + 1 < _; omega)
      have ej : j.val = sets.val.length + 1 := by rw [ej, alloc.vec.Vec.len_val]
      have copy : alloc.slice.Slice.to_vec alloc.string.CloneString keys = .ok keys :=
        alloc.vec.CloneVec.clone_eq_self_iff.mpr fun s _ => textClone s
      obtain ⟨out, ro, eo⟩ := total (push_spec sets ⟨UScalar.hcast .I32 j, keys⟩) (by omega)
      simp only [lt, ite_false, rj, lift, copy, ro, bind_ok]
      have num : (UScalar.hcast .I32 j : Std.I32) = IScalar.wrap .I32 ((sets.val.length + 1 : Nat) : Int) := by rw [← ej]; rfl
      refine ⟨_, rfl, ⟨fun k s h => ?_, fun s m => ?_, ?_⟩, ⟨⟨UScalar.hcast .I32 j, keys⟩, by rw [eo]; exact List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩,
        .inr ⟨⟨UScalar.hcast .I32 j, keys⟩, eo, rfl, rfl⟩⟩
      · rw [eo] at h
        by_cases l : k < sets.val.length
        · rw [List.getElem?_append_left l] at h; exact t.ids k s h
        · have e : k = sets.val.length := by have := (List.getElem?_eq_some_iff.mp h).1; simp at this; omega
          subst e; simp at h; subst h; exact num
      · rw [eo] at m
        rcases List.mem_append.mp m with m | m
        · exact t.sorted s m
        · rw [List.mem_singleton.mp m]; exact ⟨sorted, some_⟩
      · rw [eo, List.map_append]
        refine List.nodup_append.mpr ⟨t.once, by simp, fun a ha b hb e => ?_⟩
        obtain ⟨s, ms, rfl⟩ := List.mem_map.mp ha
        exact fresh s ms (e.trans (by simpa using hb))
    have li := (inside sets i).mp lt
    have hs := List.getElem?_eq_getElem li
    generalize sets.val[i.val] = s at hs
    obtain ⟨j, rj, ej⟩ := total (add_spec i ⟨1, by decide⟩) (by show i.val + 1 < _; omega)
    have ej : j.val = i.val + 1 := ej
    have on (ne : s.keys ≠ keys) : j.val ≤ sets.val.length ∧ ∀ s ∈ sets.val.take j.val, s.keys ≠ keys := by
      refine ⟨by omega, fun x m => ?_⟩
      rw [ej, List.take_add_one, hs] at m
      rcases List.mem_append.mp m with m | m
      · exact fresh x m
      · rw [show x = s by simpa using m]; exact ne
    simp only [lt, ite_true, ProjectionMerge.known hs, bind_ok]
    by_cases len : s.keys.len = (Slice.len keys)
    case neg =>
      simp only [len, ite_false, rj, bind_ok]
      exact ⟨_, rfl, on fun e => len (by rw [e]; rfl), by omega⟩
    have len' : s.keys.val.length = keys.val.length := by
      have := congrArg (·.val) len; simpa [ProjectionCells.slen, alloc.vec.Vec.len_val] using this
    obtain ⟨r, run, law⟩ := same_keys sets keys i s hs len'
    simp only [len, ite_true, run, bind_ok]
    cases r
    · simp only [Bool.false_eq_true, ite_false, rj, bind_ok]
      exact ⟨_, rfl, on fun e => Bool.false_ne_true (law.mpr e), by omega⟩
    · simp only [ite_true]
      exact ⟨_, rfl, t, ⟨s, List.mem_of_getElem? hs, rfl, law.mp rfl⟩, .inl rfl⟩
  obtain ⟨⟨id, out⟩, run, law⟩ := total walk trivial
  exact ⟨id, out, run, law⟩

end AuthzProof.ProjectionGroups
