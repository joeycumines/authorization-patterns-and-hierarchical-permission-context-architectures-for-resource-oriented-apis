module
public import AuthzProof.AdviceListing
public import AuthzProof.PlanPairs

/-! §4.4, discovery at the service root: for each key the regions a live ALLOW
    still proves, exactly, and the methods whose every such key has one. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.Advice
open Triple Grants Hierarchy ClientExpand Gives AdviceOffer
open SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter core.slice.iter

/-- A loop over a list by index that keeps `I` of the part it has read. -/
theorem index_fold {α β : Type} (xs : Slice α) (body : Vec β × Std.Usize → Result (ControlFlow (Vec β × Std.Usize) (Vec β)))
    (I : List α → Vec β → Prop) (first : Vec β) (start : I [] first)
    (stop : ∀ (i : Std.Usize) out, ¬ i < Slice.len xs → body (out, i) = .ok (.done out))
    (turn : ∀ (i : Std.Usize) (x : α) out, i < Slice.len xs → xs.val[i.val]? = some x → Slice.index_usize xs i = .ok x → I (xs.val.take i.val) out →
      ∃ out', body (out, i) = ((i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont (out', j))) ∧ I (xs.val.take i.val ++ [x]) out') :
    ∃ out, loop body (first, (⟨0, by decide⟩ : Std.Usize)) = .ok out ∧ I xs.val out := by
  have fits := xs.bound
  refine total (loop_total (body := body) (fun s => s.2.val ≤ xs.val.length ∧ I (xs.val.take s.2.val) s.1) (fun s => xs.val.length - s.2.val)
    (fun out => I xs.val out) ?_ (first, ⟨0, by decide⟩) ⟨Nat.zero_le _, start⟩ (by change xs.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨out, i⟩ ⟨le, kept⟩
  dsimp only at le kept
  refine total_iff.mpr fun _ => ?_
  by_cases lt : i.val < xs.val.length
  · have h : i < Slice.len xs := by change i.val < (Slice.len xs).val; rwa [Slice.len_val]
    obtain ⟨out', run, next⟩ := turn i xs.val[i.val] out h (List.getElem?_eq_getElem lt) (Slice.index_usize_of_lt xs i lt) kept
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    rw [run, add, bind_ok]
    exact ⟨_, rfl, ⟨by dsimp only; omega, by dsimp only; rwa [List.take_succ_eq_append_getElem lt]⟩, by dsimp only; omega⟩
  · have h : ¬ i < Slice.len xs := by change ¬ i.val < (Slice.len xs).val; rwa [Slice.len_val]
    refine ⟨_, stop i out h, ?_⟩
    dsimp only
    rwa [List.take_of_length_le (by omega)] at kept

/-! ## Collecting regions once each -/

theorem name_ne (a b : name.Name) : core.cmp.PartialEq.ne.trait_default name.Name.Insts.CoreCmpPartialEqName a b = .ok (!decide (a.path = b.path)) := by
  have same := nameEquality a b
  change (name.Name.Insts.CoreCmpPartialEqName.eq a b >>= fun x => Result.ok (!x)) = _
  rw [same]; rfl

theorem names_same (a b : Slice name.Name) (ha : ∀ n ∈ a.val, Canonical n) (hb : ∀ n ∈ b.val, Canonical n) :
    Tests (client.same_name_slice a b) (a = b) := by
  unfold client.same_name_slice
  by_cases len : a.val.length = b.val.length
  case neg =>
    have h : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; have := congrArg UScalar.val e; simp only [Slice.len_val] at this; exact len this
    exact ⟨false, by simp only [h, ↓reduceIte], no fun e => len (by rw [e])⟩
  have h : (Slice.len a != Slice.len b) = false := by
    have : Slice.len a = Slice.len b := UScalar.val_inj (by simpa only [Slice.len_val] using len)
    simp [this]
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  have fits := a.bound
  unfold client.same_name_slice_loop
  refine total (loop_total (body := fun i => client.same_name_slice_loop.body a b i)
    (fun i => i.val ≤ a.val.length ∧ a.val.take i.val = b.val.take i.val) (fun i => a.val.length - i.val) (fun r => r = true ↔ a = b) ?_
    (⟨0, by decide⟩ : Std.Usize) ⟨Nat.zero_le _, by simp⟩ (by change a.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro i ⟨le, same⟩
  refine total_iff.mpr fun _ => ?_
  unfold client.same_name_slice_loop.body
  by_cases lt : i.val < a.val.length
  · have g : i < Slice.len a := by change i.val < (Slice.len a).val; rwa [Slice.len_val]
    have ea := Slice.index_usize_of_lt a i lt
    have eb := Slice.index_usize_of_lt b i (len ▸ lt)
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    simp only [g, ↓reduceIte, ea, eb, bind_ok, name_ne, add]
    by_cases e : a.val[i.val].path = (b.val[i.val]'(len ▸ lt)).path
    · have e' : a.val[i.val] = b.val[i.val]'(len ▸ lt) := (nameEqualityTrue (ha _ (List.getElem_mem _)) (hb _ (List.getElem_mem _))).mp (by rw [nameEquality, e]; simp)
      refine ⟨.cont ⟨i.val + 1, by omega⟩, by simp [e], ⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [List.take_succ_eq_append_getElem lt, List.take_succ_eq_append_getElem (len ▸ lt), same, e']
    · exact ⟨.done false, by simp [e], no fun h => by subst h; exact e rfl⟩
  · have g : ¬ i < Slice.len a := by change ¬ i.val < (Slice.len a).val; rwa [Slice.len_val]
    simp only [g, ↓reduceIte]
    refine ⟨_, rfl, yes (Slice.val_inj ?_)⟩
    rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at same

theorem region_same (a b : domain.Region) (na : Neat a) (nb : Neat b) : Tests (client.same_region a b) (a = b) := by
  unfold client.same_region
  have at_ := nameEqualityTrue na.scope nb.scope
  rw [nameEquality] at at_ ⊢
  simp only [bind_ok, Vec.deref_eq]
  by_cases e : a.scope.path = b.scope.path
  · have es : a.scope = b.scope := at_.mp (by simp [e])
    obtain ⟨r, run, law⟩ := names_same a.holes b.holes na.holes nb.holes
    simp only [e, decide_true, ↓reduceIte]
    refine ⟨r, run, law.trans ⟨fun h => ?_, fun h => by rw [h]⟩⟩
    cases a; cases b; cases es; cases h; rfl
  · exact ⟨false, by simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte], no fun h => e (by rw [h])⟩

theorem push_region (rs : Vec domain.Region) (c : domain.Region) (neat : ∀ r ∈ rs.val, Neat r) (nc : Neat c) (room : rs.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, client.push_unique_region rs c = .ok out ∧ (∀ r, r ∈ out.val ↔ r ∈ rs.val ∨ r = c) ∧ (rs.val.Nodup → out.val.Nodup) := by
  unfold client.push_unique_region client.push_unique_region_loop
  by_cases old : c ∈ rs.val
  · obtain ⟨r, run, law⟩ := index_scan rs (client.push_unique_region_loop.body rs c) (fun r => r = c) (fun _ => rs) ⟨rs.val ++ [c], by simpa using room⟩
      (fun i h => by
        have h : ¬ i < Vec.len rs := h
        simp only [client.push_unique_region_loop.body, h, ↓reduceIte, region_clone, bind_ok, alloc.vec.Vec.push_of_lt rs c room]) fun i x h m at_ => by
        have h : i < Vec.len rs := h
        obtain ⟨b, go, l⟩ := region_same x c (neat x m) nc
        rw [← l]
        simp only [client.push_unique_region_loop.body, h, ↓reduceIte, alloc.vec.Vec.index_usize_eq, Vec.deref_eq, at_, bind_ok, go]
        cases b <;> simp
    refine ⟨r, run, ?_⟩
    rcases law with ⟨_, _, rfl⟩ | ⟨none_, _⟩
    · exact ⟨fun x => ⟨.inl, fun h => h.elim id fun e => e ▸ old⟩, id⟩
    · exact (none_ c old rfl).elim
  · obtain ⟨r, run, law⟩ := index_scan rs (client.push_unique_region_loop.body rs c) (fun r => r = c) (fun _ => rs) ⟨rs.val ++ [c], by simpa using room⟩
      (fun i h => by
        have h : ¬ i < Vec.len rs := h
        simp only [client.push_unique_region_loop.body, h, ↓reduceIte, region_clone, bind_ok, alloc.vec.Vec.push_of_lt rs c room]) fun i x h m at_ => by
        have h : i < Vec.len rs := h
        obtain ⟨b, go, l⟩ := region_same x c (neat x m) nc
        rw [← l]
        simp only [client.push_unique_region_loop.body, h, ↓reduceIte, alloc.vec.Vec.index_usize_eq, Vec.deref_eq, at_, bind_ok, go]
        cases b <;> simp
    refine ⟨r, run, ?_⟩
    rcases law with ⟨x, first, _⟩ | ⟨_, rfl⟩
    · exact (old (first.1 ▸ first.mem)).elim
    · exact ⟨fun x => by simp, fun nd => by
        dsimp only; exact List.nodup_append.mpr ⟨nd, by simp, fun a ma b mb e => by cases List.mem_singleton.mp mb; exact old (e ▸ ma)⟩⟩

/-- Everywhere any held claim speaks. No list of distinct ones is longer. -/
def AllRegions (h : List client.Frame) : List domain.Region := (Contexts h).flatMap fun c => c.claims.val.map (·.region)

theorem regions_room {h : List client.Frame} (clean : Clean h) : (AllRegions h).length + 1 < UScalarTy.Usize.size := by
  have big := clean.many
  suffices ∀ cs : List client.Projected, (∀ c ∈ cs, c.claims.val.length ≤ 8192) →
      (cs.flatMap fun c => c.claims.val.map (·.region)).length ≤ cs.length * 8192 by
    have := this _ clean.few; unfold AllRegions; omega
  intro cs few
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have := few c List.mem_cons_self
    have := ih fun c m => few c (List.mem_cons_of_mem _ m)
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]; omega

theorem Says.region {P h t f key k} (s : Says P h t f key k) : k.region ∈ AllRegions h := by
  obtain ⟨_, fr, c, _, e, e', _, m, _⟩ := s
  exact List.mem_flatMap.mpr ⟨c, List.mem_flatMap.mpr ⟨fr, List.mem_of_getElem? e, List.mem_of_getElem? e'⟩, List.mem_map.mpr ⟨k, m, rfl⟩⟩

theorem all_neat {h : List client.Frame} (clean : Clean h) : ∀ r ∈ AllRegions h, Neat r := fun r m => by
  obtain ⟨c, mc, m⟩ := List.mem_flatMap.mp m
  obtain ⟨k, mk, rfl⟩ := List.mem_map.mp m
  exact clean.neat c mc k mk

/-- Distinct regions of the history, and which. -/
structure Distinct (h : List client.Frame) (P : domain.Region → Prop) (out : Vec domain.Region) : Prop where
  are : ∀ r, r ∈ out.val ↔ P r
  once : out.val.Nodup
  held : ∀ r, P r → r ∈ AllRegions h

theorem Distinct.room {h P out} (clean : Clean h) (d : Distinct h P out) : out.val.length + 1 < UScalarTy.Usize.size := by
  have := (d.once.subperm (l₂ := AllRegions h) fun r m => d.held r ((d.are r).mp m)).length_le
  have := regions_room clean; omega

theorem Distinct.add {h P out c} (clean : Clean h) (d : Distinct h P out) (mc : c ∈ AllRegions h) :
    ∃ out', client.push_unique_region out c = .ok out' ∧ Distinct h (fun r => P r ∨ r = c) out' := by
  obtain ⟨out', run, are, once⟩ := push_region out c (fun r m => all_neat clean r (d.held r ((d.are r).mp m))) (all_neat clean c mc) (d.room clean)
  exact ⟨out', run, fun r => by rw [are, d.are], once d.once, fun r h => h.elim (d.held r) fun e => e ▸ mc⟩

theorem Distinct.same {h P Q out} (d : Distinct h P out) (e : ∀ r, P r ↔ Q r) : Distinct h Q out :=
  ⟨fun r => (d.are r).trans (e r), d.once, fun r q => d.held r ((e r).mpr q)⟩

theorem Distinct.append {h P Q out} {items : Vec domain.Region} (clean : Clean h) (d : Distinct h P out) (more : Distinct h Q items) :
    ∃ out', client.push_unique_regions out items = .ok out' ∧ Distinct h (fun r => P r ∨ Q r) out' := by
  unfold client.push_unique_regions client.push_unique_regions_loop
  obtain ⟨out', run, law⟩ := index_fold items (fun s => client.push_unique_regions_loop.body items s.1 s.2)
    (fun seen out => (∀ r ∈ seen, Q r) ∧ Distinct h (fun r => P r ∨ r ∈ seen) out) out ⟨by simp, d.same (by simp)⟩
    (fun i out no => by simp only [client.push_unique_regions_loop.body, no, ↓reduceIte]) fun i x out lt here at_ ⟨told, kept⟩ => by
      have q : Q x := (more.are x).mp (List.mem_of_getElem? here)
      obtain ⟨out', run, next⟩ := kept.add clean (more.held x q)
      refine ⟨out', by simp only [client.push_unique_regions_loop.body, lt, ↓reduceIte, at_, bind_ok, run], ?_, next.same fun r => by simp [or_assoc]⟩
      intro r m; rcases List.mem_append.mp m with m | m
      · exact told r m
      · cases List.mem_singleton.mp m; exact q
  exact ⟨out', run, law.2.same fun r => by rw [more.are]⟩

/-! ## The snapshots, newest first -/

/-- The snapshot `t'` was still heard from after the last word of `t`. -/
def Later (h : List client.Frame) (t' t : Str) : Prop :=
  ∃ before fr after, h = before ++ fr :: after ∧ fr.stamp.token = t' ∧ ∀ g ∈ fr :: after, g.stamp.token ≠ t

theorem Later.irrefl {h t} : ¬ Later h t t := fun ⟨_, _, _, _, e, all⟩ => all _ List.mem_cons_self e

theorem Later.asymm {h t t'} (a : Later h t' t) (b : Later h t t') : False := by
  obtain ⟨xs, f, ys, e, tf, all⟩ := a; obtain ⟨xs', g, ys', e', tg, all'⟩ := b
  rw [e] at e'
  rcases List.append_eq_append_iff.mp e' with ⟨mid, rfl, eq⟩ | ⟨mid, rfl, eq⟩
  · exact all g (by rw [eq]; simp) tg
  · exact all' f (by rw [eq]; simp) tf

/-- The distinct tokens held, each ahead of those heard from less recently. -/
structure Recent (h : List client.Frame) (out : List Str) : Prop where
  are : ∀ t, t ∈ out ↔ ∃ fr ∈ h, fr.stamp.token = t
  order : out.Pairwise (Later h)

theorem token_seen (ts : Slice Str) (t : Str) : Tests (client.token_seen ts t (⟨0, by decide⟩ : Std.Usize)) (t ∈ ts.val) := by
  refine (index_any ts (client.token_seen_loop.body ts t) (fun x => x = t) (fun i h => by simp only [client.token_seen_loop.body, h, ↓reduceIte])
    fun i x h _ at_ => ⟨decide (x = t), by simp, by simp only [client.token_seen_loop.body, h, ↓reduceIte, at_, bind_ok, Lookup.equal]⟩).same (by simp)

theorem collect_tokens (h : Slice client.Frame) (room : Holdable h.val) :
    ∃ out, client.collect_tokens_back h (Vec.new Str) (Slice.len h) = .ok out ∧ Recent h.val out.val ∧ out.val.length ≤ h.val.length := by
  unfold client.collect_tokens_back client.collect_tokens_back_loop
  refine total (loop_total (body := fun s : Vec Str × Std.Usize => client.collect_tokens_back_loop.body h s.1 s.2)
    (fun s => s.2.val ≤ h.val.length ∧ (∀ t, t ∈ s.1.val ↔ ∃ fr ∈ h.val.drop s.2.val, fr.stamp.token = t) ∧ s.1.val.Pairwise (Later h.val) ∧
      s.1.val.length + s.2.val ≤ h.val.length) (fun s => s.2.val)
    (fun out => Recent h.val out.val ∧ out.val.length ≤ h.val.length) ?_ (Vec.new Str, Slice.len h) ⟨by simp, by simp [Vec.new], by simp [Vec.new], by simp [Vec.new]⟩
    (by change (Slice.len h).val < UScalarTy.Usize.size - (Slice.len h).val; rw [Slice.len_val]; omega)) trivial
  rintro ⟨out, i⟩ ⟨le, are, order, size⟩
  dsimp only at le are order size
  refine total_iff.mpr fun _ => ?_
  unfold client.collect_tokens_back_loop.body
  dsimp only
  by_cases pos : i > (⟨0, by decide⟩ : Std.Usize)
  case neg =>
    have zero : i.val = 0 := Nat.eq_zero_of_not_pos pos
    exact ⟨.done out, by rw [ite_eq_right pos], ⟨by simpa [zero] using are, order⟩, by omega⟩
  have pos' : 0 < i.val := pos
  have lt : i.val - 1 < h.val.length := by omega
  have sub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val - 1, by have := i.bound; omega⟩ := UScalar.sub_of_le i _ pos'
  have split : h.val.drop (i.val - 1) = h.val[i.val - 1] :: h.val.drop i.val := by
    rw [List.drop_eq_getElem_cons lt, show i.val - 1 + 1 = i.val by omega]
  obtain ⟨b, run, law⟩ := token_seen out h.val[i.val - 1].stamp.token
  rw [ite_eq_left pos, sub, bind_ok, Slice.index_usize_of_lt h ⟨i.val - 1, _⟩ lt, bind_ok]
  simp only [Vec.deref_eq, run, bind_ok]
  cases b with
  | true =>
    refine ⟨_, rfl, ⟨by dsimp only; omega, fun t => ?_, order, by dsimp only; omega⟩, by dsimp only; omega⟩
    dsimp only
    rw [split, are]
    constructor
    · rintro ⟨fr, m, e⟩; exact ⟨fr, List.mem_cons_of_mem _ m, e⟩
    · rintro ⟨fr, m, e⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact (are t).mp (e ▸ law.mp rfl)
      · exact ⟨fr, m, e⟩
  | false =>
    have fresh : h.val[i.val - 1].stamp.token ∉ out.val := fun m => Bool.noConfusion (law.mpr m)
    simp only [Bool.false_eq_true, ↓reduceIte, textClone, bind_ok, alloc.vec.Vec.push_of_lt out h.val[i.val - 1].stamp.token (by omega)]
    refine ⟨_, rfl, ⟨by dsimp only; omega, fun t => ?_, ?_, by simp; omega⟩, by dsimp only; omega⟩
    · dsimp only
      rw [split, List.mem_append, are]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨fr, m, e⟩ | rfl)
        · exact ⟨fr, .inr m, e⟩
        · exact ⟨_, .inl rfl, rfl⟩
      · rintro ⟨fr, rfl | m, e⟩
        · exact .inr e.symm
        · exact .inl ⟨fr, m, e⟩
    · dsimp only
      refine List.pairwise_append.mpr ⟨order, by simp, fun t mt t' mt' => ?_⟩
      cases List.mem_singleton.mp mt'
      obtain ⟨fr, m, e⟩ := (are t).mp mt
      obtain ⟨xs, ys, eq⟩ := List.append_of_mem m
      refine ⟨h.val.take i.val ++ xs, fr, ys, ?_, e, fun g mg bad => ?_⟩
      · rw [List.append_assoc, ← eq, List.take_append_drop]
      · exact fresh ((are _).mpr ⟨g, by rw [eq]; exact List.mem_append_right _ mg, bad⟩)

/-- An earlier place in the list is exactly a snapshot heard from later. -/
theorem Recent.ahead {h out} (r : Recent h out) {i : Nat} {t t' : Str} (at_ : out[i]? = some t) :
    (∃ j, j < i ∧ out[j]? = some t') ↔ Later h t' t := by
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp at_
  constructor
  · rintro ⟨j, lt, e⟩
    obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp e
    rw [← ei, ← ej]; exact List.pairwise_iff_getElem.mp r.order j i lj li lt
  · intro late
    have m : t' ∈ out := (r.are t').mpr (by obtain ⟨xs, f, ys, e, tf, _⟩ := late; exact ⟨f, by rw [e]; simp, tf⟩)
    obtain ⟨j, lj, ej⟩ := List.getElem_of_mem m
    refine ⟨j, ?_, by rw [List.getElem?_eq_getElem lj, ej]⟩
    rcases Nat.lt_trichotomy j i with lt | rfl | lt
    · exact lt
    · rw [ej] at ei; cases ei; exact (Later.irrefl late).elim
    · have := List.pairwise_iff_getElem.mp r.order i j li lj lt
      rw [ei, ej] at this; exact (Later.asymm late this).elim

/-- Every context of a snapshot has a newest one at its anchor. -/
theorem newest_at {h : List client.Frame} {t f p} (q : Nat × Nat) (sits : Sits h t f q p) : ∃ r, Newest h t f r ∧ Sits h t f r p := by
  by_cases best : ∀ r, Sits h t f r p → r = q ∨ Ahead q r
  · exact ⟨q, ⟨p, sits, best⟩, sits⟩
  · have ⟨r, sr, ne⟩ : ∃ r, Sits h t f r p ∧ ¬ (r = q ∨ Ahead q r) := by
      apply Classical.byContradiction; intro no; exact best fun r sr => Classical.byContradiction fun ne => no ⟨r, sr, ne⟩
    have lt : r.1 < h.length := by obtain ⟨_, _, e, _⟩ := sr; exact (List.getElem?_eq_some_iff.mp e).1
    have up : h.length - r.1 < h.length - q.1 ∨ (h.length - r.1 = h.length - q.1 ∧ r.2 < q.2) := by
      have : ¬ (r.1 = q.1 ∧ r.2 = q.2) := fun e => ne (.inl (Prod.ext e.1 e.2))
      have : ¬ Ahead q r := fun a => ne (.inr a)
      unfold Ahead at this; omega
    exact newest_at r sr
termination_by (h.length - q.1, q.2)
decreasing_by
  simp only [Prod.lex_def]
  exact up

/-! ## What the root listing may still show -/

/-- A newer snapshot has a context that could speak for the claim: its anchor is where the key binds, and
    shares a legal target of the key with the claim's region. -/
def Overtaken (h : List client.Frame) (t : Str) (ps : List domain.Pattern) (k : client.Claim) : Prop :=
  ∃ t', Later h t' t ∧ ∃ fr ∈ h, fr.stamp.token = t' ∧ ∃ c ∈ fr.contexts.val, (∃ p ∈ ps, Reaches p c.anchor) ∧
    Within ps k.region.scope k.region.holes.val c.anchor

theorem key_reaches (ps : Slice domain.Pattern) (a : name.Name) : Tests (client.key_reaches_patterns ps a) (∃ p ∈ ps.val, Reaches p a) := by
  refine index_any ps _ _ (fun i h => by simp only [client.key_reaches_patterns_loop.body, h, ↓reduceIte]) fun i p h _ at_ => ?_
  obtain ⟨b, run, law⟩ := pattern_reaches p a
  exact ⟨b, law, by simp only [client.key_reaches_patterns_loop.body, h, ↓reduceIte, at_, bind_ok, run]⟩

theorem newer_context {h : Slice client.Frame} (clean : Clean h.val) {t} {latest : Slice (Std.Usize × Std.Usize)} (ps : Slice domain.Pattern) (k : client.Claim)
    (neat : Neat k.region) (found : ∀ a b : Std.Usize, (a, b) ∈ latest.val ↔ Newest h.val t .Any (a.val, b.val)) :
    Tests (client.newer_context_intersects_claim h latest ps k (⟨0, by decide⟩ : Std.Usize))
      (∃ fr ∈ h.val, fr.stamp.token = t ∧ ∃ c ∈ fr.contexts.val, (∃ p ∈ ps.val, Reaches p c.anchor) ∧ Within ps.val k.region.scope k.region.holes.val c.anchor) := by
  have few := neat.few
  let P (q : Std.Usize × Std.Usize) : Prop := ∃ fr c, h.val[q.1.val]? = some fr ∧ fr.contexts.val[q.2.val]? = some c ∧
    (∃ p ∈ ps.val, Reaches p c.anchor) ∧ Within ps.val k.region.scope k.region.holes.val c.anchor
  have canon {fr c} (mf : fr ∈ h.val) (mc : c ∈ fr.contexts.val) : Canonical c.anchor := clean.anchors c (List.mem_flatMap.mpr ⟨fr, mf, mc⟩)
  refine (index_any latest (client.newer_context_intersects_claim_loop.body h latest ps k) P
    (fun i no => by simp only [client.newer_context_intersects_claim_loop.body, no, ↓reduceIte]) fun i q lt m at_ => ?_).same ?_
  · obtain ⟨a, b⟩ := q
    obtain ⟨_, ⟨fr, c, e, e', _, _, _⟩, _⟩ := (found a b).mp m
    dsimp only at e e'
    have mf := List.mem_of_getElem? e; have mc := List.mem_of_getElem? e'
    obtain ⟨x, rx, lx⟩ := key_reaches ps c.anchor
    obtain ⟨y, ry, ly⟩ := within_region ps k.region.scope k.region.holes c.anchor neat.scope (canon mf mc) neat.holes (by omega)
    have ef : Slice.index_usize h a = .ok fr := by
      obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.mp e; exact Slice.index_usize_of_lt h a l
    refine ⟨x && y, ?_, ?_⟩
    · rw [Bool.and_eq_true, lx, ly]
      constructor
      · exact fun ⟨r, w⟩ => ⟨fr, c, e, e', r, w⟩
      · rintro ⟨fr', c', g, g', r, w⟩
        dsimp only at g g'
        cases e.symm.trans g; cases e'.symm.trans g'; exact ⟨r, w⟩
    · simp only [client.newer_context_intersects_claim_loop.body, lt, ↓reduceIte, at_, bind_ok, ef, SchemaRules.index_known e', rx,
        client.anchor_intersects_claim_region, Vec.deref_eq, ry]
      cases x <;> cases y <;> rfl
  · constructor
    · rintro ⟨⟨a, b⟩, m, fr, c, e, e', reach, within⟩
      obtain ⟨_, ⟨fr', _, g, _, tok, _⟩, _⟩ := (found a b).mp m
      cases e.symm.trans g
      exact ⟨fr, List.mem_of_getElem? e, tok, c, List.mem_of_getElem? e', reach, within⟩
    · rintro ⟨fr, mf, tok, c, mc, reach, within⟩
      obtain ⟨i, li, ei⟩ := List.getElem_of_mem mf
      obtain ⟨j, lj, ej⟩ := List.getElem_of_mem mc
      have sits : Sits h.val t .Any (i, j) c.anchor.path := ⟨fr, c, by rw [List.getElem?_eq_getElem li, ei], by rw [List.getElem?_eq_getElem lj, ej], tok, trivial, rfl⟩
      obtain ⟨⟨a, b⟩, new, ⟨fr', c', e, e', _, _, same⟩⟩ := newest_at _ sits
      dsimp only at e e'
      have la := (List.getElem?_eq_some_iff.mp e).1; have lb := (List.getElem?_eq_some_iff.mp e').1
      have ba := h.bound; have bb := fr'.contexts.bound
      have eq : c'.anchor = c.anchor := (nameEqualityTrue (canon (List.mem_of_getElem? e) (List.mem_of_getElem? e')) (canon mf mc)).mp (by rw [nameEquality, same]; simp)
      exact ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), (found _ _).mpr new, fr', c', e, e', by rw [eq]; exact reach, by rw [eq]; exact within⟩

theorem superseded {h : Slice client.Frame} (clean : Clean h.val) {ts : Slice Str} (recent : Recent h.val ts.val) (n : Std.Usize) {t} (at_ : ts.val[n.val]? = some t)
    (ps : Slice domain.Pattern) (k : client.Claim) (neat : Neat k.region) :
    Tests (client.root_claim_superseded h ts n ps k) (Overtaken h.val t ps.val k) := by
  have ln := (List.getElem?_eq_some_iff.mp at_).1
  have fits := ts.bound
  let P (t' : Str) : Prop := ∃ fr ∈ h.val, fr.stamp.token = t' ∧ ∃ c ∈ fr.contexts.val, (∃ p ∈ ps.val, Reaches p c.anchor) ∧
    Within ps.val k.region.scope k.region.holes.val c.anchor
  suffices Tests (client.root_claim_superseded h ts n ps k) (∃ j t', j < n.val ∧ ts.val[j]? = some t' ∧ P t') from
    this.same ⟨fun ⟨j, t', lt, e, p⟩ => ⟨t', (recent.ahead at_).mp ⟨j, lt, e⟩, p⟩,
      fun ⟨t', late, p⟩ => by obtain ⟨j, lt, e⟩ := (recent.ahead at_).mpr late; exact ⟨j, t', lt, e, p⟩⟩
  unfold client.root_claim_superseded client.root_claim_superseded_loop
  refine total (loop_total (body := fun i => client.root_claim_superseded_loop.body h ts n ps k i)
    (fun i => i.val ≤ n.val ∧ ∀ j t', j < i.val → ts.val[j]? = some t' → ¬ P t') (fun i => n.val - i.val)
    (fun b => b = true ↔ ∃ j t', j < n.val ∧ ts.val[j]? = some t' ∧ P t') ?_ (⟨0, by decide⟩ : Std.Usize) ⟨Nat.zero_le _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    (by change n.val - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro i ⟨le, clear⟩
  refine total_iff.mpr fun _ => ?_
  unfold client.root_claim_superseded_loop.body
  by_cases lt : i.val < n.val
  · have g : i < n := lt
    obtain ⟨latest, newest, size, found⟩ := latest_contexts h ts.val[i.val] .Any clean.replies (by have := clean.many; omega)
    obtain ⟨b, run, law⟩ := newer_context clean ps k neat found
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    simp only [g, ↓reduceIte, Slice.index_usize_of_lt ts i (by omega), bind_ok, newest, Vec.deref_eq, run, add]
    have here : ts.val[i.val]? = some ts.val[i.val] := List.getElem?_eq_getElem (by omega)
    cases b with
    | true => exact ⟨_, rfl, yes ⟨i.val, _, lt, here, law.mp rfl⟩⟩
    | false =>
      refine ⟨_, rfl, ⟨by dsimp only; omega, fun j t' lj e p => ?_⟩, by dsimp only; omega⟩
      dsimp only at lj
      rcases Nat.lt_succ_iff_lt_or_eq.mp lj with lj | rfl
      · exact clear j t' lj e p
      · cases here.symm.trans e; exact Bool.noConfusion (law.mpr p)
  · have g : ¬ i < n := lt
    simp only [g, ↓reduceIte]
    exact ⟨_, rfl, no fun ⟨j, t', lj, e, p⟩ => clear j t' (by omega) e p⟩

/-- A claim the root listing shows: an ALLOW with a legal target, that no DENY of its snapshot contradicts
    and no newer snapshot may have replaced. -/
def Shown (h : List client.Frame) (key : Str) (ps : List domain.Pattern) (t : Str) (k : client.Claim) : Prop :=
  k.kind = .Allow ∧ (∃ p ∈ ps, Region.Intersects k.region p) ∧
    (¬ ∃ l, Says (fun _ => True) h t .Any key l ∧ l.kind = .Deny ∧ Meet ps k.region l.region) ∧ ¬ Overtaken h t ps k

theorem claim_selected {h : Slice client.Frame} (clean : Clean h.val) {ts : Slice Str} (recent : Recent h.val ts.val) (n : Std.Usize) {t} (at_ : ts.val[n.val]? = some t)
    {key} (ps : Slice domain.Pattern) {all : Slice client.Claim} (are : ∀ k, k ∈ all.val ↔ Says (fun _ => True) h.val t .Any key k) (k : client.Claim) (neat : Neat k.region) :
    Tests (client.token_claim_selected h ts n ps all k) (Shown h.val key ps.val t k) := by
  obtain ⟨a, ra, la⟩ := kind_is k.kind .Allow
  obtain ⟨b, rb, lb⟩ := region_has_name_patterns ps k.region.scope k.region.holes neat.scope neat.holes (by have := neat.few; omega)
  obtain ⟨c, rc, lc⟩ : Tests (client.claim_denied_in all k ps (⟨0, by decide⟩ : Std.Usize)) (∃ l ∈ all.val, l.kind = .Deny ∧ Meet ps.val k.region l.region) :=
    kind_scan all .Deny _ (fun l => client.regions_overlap_domain ps k.region l.region) (fun l => Meet ps.val k.region l.region)
      (fun l m => overlap ps k.region l.region neat (((are l).mp m).neat clean))
      (fun i no => by simp only [client.claim_denied_in_loop.body, no, ↓reduceIte])
      fun i l lt at_ => by simp only [client.claim_denied_in_loop.body, lt, ↓reduceIte, at_, bind_ok]
  obtain ⟨d, rd, ld⟩ := superseded clean recent n at_ ps k neat
  have lc : c = true ↔ ∃ l, Says (fun _ => True) h.val t .Any key l ∧ l.kind = .Deny ∧ Meet ps.val k.region l.region :=
    lc.trans (exists_congr fun l => and_congr_left fun _ => are l)
  unfold client.token_claim_selected
  simp only [ra, Vec.deref_eq, rb, rc, rd, bind_ok]
  refine ⟨a && (b && (!c && !d)), by cases a <;> cases b <;> cases c <;> cases d <;> rfl, ?_⟩
  unfold Shown
  rw [← la, ← lc, ← ld]
  have lb : (∃ p ∈ ps.val, Region.Intersects k.region p) ↔ b = true := lb.symm
  rw [lb]
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- A region of the root listing for a key. -/
def Proved (h : List client.Frame) (key : Str) (ps : List domain.Pattern) (now : freshness.Timestamp) (maximum : context.Profile) (r : domain.Region) : Prop :=
  ∃ t k, Says (Live now maximum) h t .Any key k ∧ Shown h key ps t k ∧ k.region = r

theorem token_regions (s : client.Advice) (clean : Clean s.history.val) (key : Str) (ps : Slice domain.Pattern) (now : freshness.Timestamp)
    {ts : Slice Str} (recent : Recent s.history.val ts.val) (n : Std.Usize) {t} (at_ : ts.val[n.val]? = some t) :
    ∃ out, client.Advice.token_root_regions s key ps now ts n = .ok out ∧
      Distinct s.history.val (fun r => ∃ k, Says (Live now s.maximum) s.history.val t .Any key k ∧ Shown s.history.val key ps.val t k ∧ k.region = r) out := by
  have here : Slice.index_usize ts n = .ok t := by
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.mp at_; exact Slice.index_usize_of_lt ts n l
  obtain ⟨latest, newest, size, found⟩ := latest_contexts s.history t .Any clean.replies (by have := clean.many; omega)
  obtain ⟨all, gather, are⟩ := claims_for_latest clean key size found
  obtain ⟨live, alive, lives⟩ := live_claims s clean key now s.maximum size found
  unfold client.Advice.token_root_regions
  simp only [here, newest, Vec.deref_eq, gather, alive, bind_ok]
  obtain ⟨out, run, _, law⟩ := index_fold live (fun x => client.Advice.token_root_regions_loop.body s.history ps ts n all live x.1 x.2)
    (fun seen out => (∀ k ∈ seen, k ∈ live.val) ∧ Distinct s.history.val (fun r => ∃ k ∈ seen, Shown s.history.val key ps.val t k ∧ k.region = r) out) (Vec.new _)
    ⟨by simp, by simp [Vec.new], by simp [Vec.new], by simp⟩
    (fun i out no => by
      have no : ¬ i < Vec.len live := no
      simp only [client.Advice.token_root_regions_loop.body, no, ↓reduceIte]) fun i k out lt here at_' ⟨from_, kept⟩ => by
      have lt : i < Vec.len live := lt
      have mk : k ∈ live.val := List.mem_of_getElem? here
      have voiced := (lives k).mp mk
      obtain ⟨b, sel, law⟩ := claim_selected clean recent n at_ ps are k (voiced.neat clean)
      have wider : ∀ x ∈ live.val.take i.val ++ [k], x ∈ live.val := fun x m => (List.mem_append.mp m).elim (from_ x) fun m => List.mem_singleton.mp m ▸ mk
      cases b with
      | true =>
        obtain ⟨out', run, next⟩ := kept.add clean voiced.region
        refine ⟨out', by simp only [client.Advice.token_root_regions_loop.body, lt, ↓reduceIte, SchemaRules.index_known here, bind_ok, Vec.deref_eq, sel, region_clone, run],
          wider, next.same fun r => ?_⟩
        constructor
        · rintro (⟨x, m, h⟩ | rfl)
          · exact ⟨x, List.mem_append_left _ m, h⟩
          · exact ⟨k, by simp, law.mp rfl, rfl⟩
        · rintro ⟨x, m, h⟩
          rcases List.mem_append.mp m with m | m
          · exact .inl ⟨x, m, h⟩
          · cases List.mem_singleton.mp m; exact .inr h.2.symm
      | false =>
        refine ⟨out, by simp only [client.Advice.token_root_regions_loop.body, lt, ↓reduceIte, SchemaRules.index_known here, bind_ok, Vec.deref_eq, sel, Bool.false_eq_true],
          wider, kept.same fun r => ?_⟩
        constructor
        · rintro ⟨x, m, h⟩; exact ⟨x, List.mem_append_left _ m, h⟩
        · rintro ⟨x, m, h⟩
          rcases List.mem_append.mp m with m | m
          · exact ⟨x, m, h⟩
          · cases List.mem_singleton.mp m; exact Bool.noConfusion (law.mpr h.1)
  exact ⟨out, run, law.same fun r => exists_congr fun k => and_congr_left fun _ => lives k⟩

/-- **The regions shown for a key**: each once, and exactly those of its shown claims. -/
theorem key_regions (s : client.Advice) (clean : Clean s.history.val) (key : Str) (ps : Slice domain.Pattern) (now : freshness.Timestamp) :
    ∃ out, client.Advice.key_root_regions s key ps now = .ok out ∧ Distinct s.history.val (Proved s.history.val key ps.val now s.maximum) out := by
  obtain ⟨ts, collect_, recent, _⟩ := collect_tokens s.history clean.replies
  unfold client.Advice.key_root_regions
  simp only [collect_, bind_ok]
  obtain ⟨out, run, law⟩ := index_fold ts (fun x => client.Advice.key_root_regions_loop.body s.catalog s.history s.now s.maximum key ps now ts x.1 x.2)
    (fun seen out => Distinct s.history.val (fun r => ∃ t ∈ seen, ∃ k, Says (Live now s.maximum) s.history.val t .Any key k ∧ Shown s.history.val key ps.val t k ∧ k.region = r) out)
    (Vec.new _) ⟨by simp [Vec.new], by simp [Vec.new], by simp⟩
    (fun i out no => by
      have no : ¬ i < Vec.len ts := no
      simp only [client.Advice.key_root_regions_loop.body, no, ↓reduceIte]) fun i t out lt here _ kept => by
      have lt : i < Vec.len ts := lt
      obtain ⟨extra, more, told⟩ := token_regions s clean key ps now recent i here
      obtain ⟨out', run, next⟩ := kept.append clean told
      refine ⟨out', by simp only [client.Advice.key_root_regions_loop.body, lt, ↓reduceIte, Vec.deref_eq, more, run, bind_ok], next.same fun r => ?_⟩
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  refine ⟨out, run, law.same fun r => ⟨fun ⟨t, _, h⟩ => ⟨t, h⟩, fun ⟨t, k, voiced, h⟩ => ⟨t, (recent.are t).mpr ?_, k, voiced, h⟩⟩⟩
  obtain ⟨_, _, _, ⟨_, ⟨fr, _, e, _, tok, _⟩, _⟩, _⟩ := voiced
  exact ⟨fr, List.mem_of_getElem? e, tok⟩

/-! ## The methods that may be usable somewhere -/

/-- The key has at least one legal target, and a shown region. -/
def Somewhere (cat : descriptor.Catalog) (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (r : descriptor.Requirement) : Prop :=
  ∃ ps, Patterns cat r.permission.key ps ∧ ps ≠ [] ∧ ∃ region, Proved h r.permission.key ps now maximum region

/-- What discovery says of one requirement: its key, and each shown region once. -/
def Coverage (cat : descriptor.Catalog) (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (r : descriptor.Requirement) (c : client.Coverage) : Prop :=
  c.key = r.permission.key ∧ ∃ ps, Patterns cat r.permission.key ps ∧ Distinct h (Proved h r.permission.key ps now maximum) c.regions

/-- Requirements that apply to every call, in declaration order. -/
def Always (m : descriptor.Method) (n : Nat) : List descriptor.Requirement := (m.requirements.val.take n).filter (·.condition.isNone)

def Reachable (cat : descriptor.Catalog) (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (m : descriptor.Method) : Prop :=
  (∃ r ∈ m.requirements.val, r.condition = none) ∧ ∀ r ∈ m.requirements.val, r.condition = none → Somewhere cat h now maximum r

theorem method_somewhere (s : client.Advice) (clean : Clean s.history.val) (m : descriptor.Method) (now : freshness.Timestamp) :
    ∃ b cs, client.Advice.method_usable_at_root s m now (Vec.new _) = .ok (b, cs) ∧ (b = true ↔ Reachable s.catalog s.history.val now s.maximum m) ∧
      (b = true → List.Forall₂ (Coverage s.catalog s.history.val now s.maximum) (m.requirements.val.filter (·.condition.isNone)) cs.val) := by
  have fits := m.requirements.bound
  let S := Somewhere s.catalog s.history.val now s.maximum
  let C := Coverage s.catalog s.history.val now s.maximum
  suffices ∃ out, client.Advice.method_usable_at_root s m now (Vec.new _) = .ok out ∧ ((out.1 = true ↔ Reachable s.catalog s.history.val now s.maximum m) ∧
      (out.1 = true → List.Forall₂ C (m.requirements.val.filter (·.condition.isNone)) out.2.val)) by
    obtain ⟨⟨b, cs⟩, h⟩ := this; exact ⟨b, cs, h⟩
  unfold client.Advice.method_usable_at_root client.Advice.method_usable_at_root_loop
  refine total (loop_total (body := fun x : Vec client.Coverage × Bool × Std.Usize =>
      client.Advice.method_usable_at_root_loop.body s.catalog s.history s.now s.maximum m now x.1 x.2.1 x.2.2)
    (fun x => x.2.2.val ≤ m.requirements.val.length ∧ (x.2.1 = true ↔ ∃ r ∈ m.requirements.val.take x.2.2.val, r.condition = none) ∧
      (∀ r ∈ m.requirements.val.take x.2.2.val, r.condition = none → S r) ∧ List.Forall₂ C (Always m x.2.2.val) x.1.val)
    (fun x => m.requirements.val.length - x.2.2.val)
    (fun out => (out.1 = true ↔ Reachable s.catalog s.history.val now s.maximum m) ∧ (out.1 = true → List.Forall₂ C (m.requirements.val.filter (·.condition.isNone)) out.2.val)) ?_
    (Vec.new _, false, ⟨0, by decide⟩) ⟨Nat.zero_le _, by simp, by simp, by simp [Always, Vec.new]⟩
    (by change m.requirements.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨out, checked, i⟩ ⟨le, seen, each, rows⟩
  dsimp only at le seen each rows
  refine total_iff.mpr fun _ => ?_
  unfold client.Advice.method_usable_at_root_loop.body
  dsimp only
  by_cases lt : i.val < m.requirements.val.length
  case neg =>
    have h : ¬ i < Vec.len m.requirements := by change ¬ i.val < (Vec.len m.requirements).val; rwa [Vec.len_val]
    refine ⟨.done (checked, out), by simp only [h, ↓reduceIte], ?_, fun _ => ?_⟩
    · rw [List.take_of_length_le (by omega)] at seen each
      exact seen.trans ⟨fun some_ => ⟨some_, each⟩, And.left⟩
    · unfold Always at rows; rwa [List.take_of_length_le (by omega)] at rows
  have h : i < Vec.len m.requirements := by change i.val < (Vec.len m.requirements).val; rwa [Vec.len_val]
  have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.Requirement) m.requirements i = .ok m.requirements.val[i.val] :=
    SchemaRules.index_known (List.getElem?_eq_getElem lt)
  have mem : m.requirements.val[i.val] ∈ m.requirements.val := List.getElem_mem lt
  have next : m.requirements.val.take (i.val + 1) = m.requirements.val.take i.val ++ [m.requirements.val[i.val]] := List.take_succ_eq_append_getElem lt
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
  have short : out.val.length ≤ i.val := by
    rw [← rows.length_eq]; unfold Always
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
  generalize m.requirements.val[i.val] = r at at_ mem next
  simp only [h, ↓reduceIte, at_, bind_ok, add, core.option.Option.is_some]
  cases cond : r.condition with
  | some c =>
    refine ⟨.cont (out, checked, ⟨i.val + 1, by omega⟩), by simp, ⟨by dsimp only; omega, ?_, ?_, ?_⟩, by dsimp only; omega⟩
    · dsimp only; rw [next, seen]; simp [cond]
    · dsimp only; rw [next]; intro r' mr' free
      rcases List.mem_append.mp mr' with mr' | mr'
      · exact each r' mr' free
      · cases List.mem_singleton.mp mr'; rw [cond] at free; cases free
    · unfold Always at rows ⊢; dsimp only; rw [next, List.filter_append]; simpa [cond] using rows
  | none =>
  have refuse (bad : ¬ S r) : (false = true ↔ Reachable s.catalog s.history.val now s.maximum m) := no fun ⟨_, all⟩ => bad (all r mem cond)
  obtain ⟨o, look, known⟩ := Lookup.key s.catalog r.permission.key
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, alloc.string.String.deref, alloc.string.String.as_str, bind_ok, look, core.option.Option.is_none]
  cases o with
  | none =>
    refine ⟨.done (false, out), by simp, refuse ?_, nofun⟩
    rintro ⟨ps, ⟨e, hit, _⟩ | ⟨_, e⟩, ne, _⟩
    · exact known e hit.mem hit.1
    · exact ne e
  | some e =>
  obtain ⟨ps, pat, pats⟩ := target_patterns s.catalog r.permission.key
  have empty : core.slice.Slice.is_empty ps = .ok ps.val.isEmpty := rfl
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, pat, bind_ok, empty]
  by_cases ne : ps.val = []
  · refine ⟨.done (false, out), by simp [ne], refuse ?_, nofun⟩
    rintro ⟨qs, hq, some_, _⟩
    exact some_ ((hq.unique pats).trans ne)
  have full : ps.val.isEmpty = false := by cases e : ps.val with | nil => exact (ne e).elim | cons => rfl
  obtain ⟨regions, run, law⟩ := key_regions s clean r.permission.key ps now
  simp only [full, Bool.false_eq_true, ↓reduceIte, run, bind_ok]
  cases rs : regions.val with
  | nil =>
    have e : alloc.vec.Vec.is_empty regions = .ok true := by simp [alloc.vec.Vec.is_empty, rs]
    refine ⟨.done (false, out), by simp only [e, bind_ok, ↓reduceIte], refuse ?_, nofun⟩
    rintro ⟨qs, hq, _, region, shown⟩
    rw [hq.unique pats] at shown
    have := (law.are region).mpr shown; rw [rs] at this; cases this
  | cons region rest =>
    have e : alloc.vec.Vec.is_empty regions = .ok false := by simp [alloc.vec.Vec.is_empty, rs]
    simp only [e, bind_ok, Bool.false_eq_true, ↓reduceIte, textClone, alloc.vec.Vec.push_of_lt out (⟨r.permission.key, regions⟩ : client.Coverage) (by omega)]
    refine ⟨_, rfl, ⟨by dsimp only; omega, ?_, ?_, ?_⟩, by dsimp only; omega⟩
    · dsimp only; rw [next]; exact yes ⟨r, by simp, cond⟩
    · dsimp only; rw [next]; intro r' mr' free
      rcases List.mem_append.mp mr' with mr' | mr'
      · exact each r' mr' free
      · cases List.mem_singleton.mp mr'; exact ⟨ps.val, pats, ne, region, (law.are region).mp (by rw [rs]; simp)⟩
    · unfold Always at rows ⊢; dsimp only
      rw [next, List.filter_append]
      refine PlanPairs.each_append rows ?_
      simpa [cond] using List.Forall₂.cons (R := C) ⟨rfl, ps.val, pats, law⟩ .nil

/-- A loop over a list that keeps something related to each element with `P`, in order. -/
theorem collect_related {α β : Type} (body : core.slice.iter.Iter α × Vec β → Result (ControlFlow (core.slice.iter.Iter α × Vec β) (Vec β)))
    (P : α → Prop) [DecidablePred P] (R : α → β → Prop) (xs : Slice α)
    (stop : ∀ out, body (⟨[]⟩, out) = .ok (.done out))
    (turn : ∀ x ∈ xs.val, ∀ rest out, out.val.length < xs.val.length →
      (P x ∧ ∃ y out', R x y ∧ body (⟨x :: rest⟩, out) = .ok (.cont (⟨rest⟩, out')) ∧ out'.val = out.val ++ [y]) ∨
      (¬ P x ∧ body (⟨x :: rest⟩, out) = .ok (.cont (⟨rest⟩, out)))) :
    ∃ out, loop body (⟨xs.val⟩, Vec.new β) = .ok out ∧ List.Forall₂ R (xs.val.filter fun x => decide (P x)) out.val := by
  refine total (loop_total (body := body)
    (fun s => ∃ done, xs.val = done ++ s.1.remaining ∧ List.Forall₂ R (done.filter fun x => decide (P x)) s.2.val) (fun s => s.1.remaining.length)
    (fun out => List.Forall₂ R (xs.val.filter fun x => decide (P x)) out.val) ?_ (⟨xs.val⟩, Vec.new β) ⟨[], by simp, by simp [Vec.new]⟩
    (by change xs.val.length < xs.val.length + 1; omega)) trivial
  rintro ⟨⟨rest⟩, out⟩ ⟨done, split, rows⟩
  dsimp only at split rows
  refine total_iff.mpr fun _ => ?_
  cases rest with
  | nil => refine ⟨_, stop out, ?_⟩; dsimp only; rwa [split, List.append_nil]
  | cons x rest =>
    have small : out.val.length < xs.val.length := by
      have := List.length_filter_le (fun x => decide (P x)) done
      rw [← rows.length_eq, split]; simp only [List.length_append, List.length_cons]; omega
    rcases turn x (by rw [split]; simp) rest out small with ⟨p, y, out', rel, run, add⟩ | ⟨np, run⟩
    · refine ⟨_, run, ⟨done ++ [x], by simp [split], ?_⟩, by simp⟩
      dsimp only
      rw [add, List.filter_append]
      exact PlanPairs.each_append rows (by simpa [p] using List.Forall₂.cons rel .nil)
    · refine ⟨_, run, ⟨done ++ [x], by simp [split], ?_⟩, by simp⟩
      dsimp only
      rw [List.filter_append]; simpa [np] using rows

/-- A method discovery lists: it declares requirements, the ceiling leaves it available, and each requirement
    that always applies has a shown region somewhere. -/
def Discoverable (cat : descriptor.Catalog) (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (ceiling : policy.Ceiling) (m : descriptor.Method) : Prop :=
  m.disposition = .Requirements ∧ Barred m ceiling none ∧ Reachable cat h now maximum m

theorem barred_unique {m ceiling a b} (x : Barred m ceiling a) (y : Barred m ceiling b) : a = b := by
  unfold Barred at x y
  cases d : m.disposition <;> rw [d] at x y <;> dsimp only at x y
  · rcases x with ⟨c, x⟩ | ⟨c, ⟨e, x⟩ | ⟨e, x⟩⟩ <;> rcases y with ⟨c', y⟩ | ⟨c', ⟨e', y⟩ | ⟨e', y⟩⟩ <;> first | exact x.trans y.symm | contradiction
  · rcases x with ⟨e, x⟩ | ⟨e, x⟩ <;> rcases y with ⟨e', y⟩ | ⟨e', y⟩ <;> first | exact x.trans y.symm | contradiction
  · exact x.trans y.symm
  · rcases x with ⟨e, x⟩ | ⟨e, x⟩ <;> rcases y with ⟨e', y⟩ | ⟨e', y⟩ <;> first | exact x.trans y.symm | contradiction

open Classical in
/-- **Discovery is exact**: every method some shown regions may cover, in catalog order, with those regions key by key. -/
theorem discover (s : client.Advice) (clean : Clean s.history.val) (ceiling : policy.Ceiling) :
    ∃ out, client.Advice.discover s ceiling = .ok out ∧
      List.Forall₂ (fun m (u : client.UsableMethod) => u.rpc = m.rpc ∧
          List.Forall₂ (Coverage s.catalog s.history.val s.now s.maximum) (m.requirements.val.filter (·.condition.isNone)) u.requirements.val)
        (s.catalog.methods.val.filter fun m => decide (Discoverable s.catalog s.history.val s.now s.maximum ceiling m)) out.val := by
  unfold client.Advice.discover client.Advice.discover_loop
  simp only [descriptor.Catalog.impl.methods, Vec.deref_eq, into_iter_eq_ok, bind_ok]
  refine collect_related (fun x => client.Advice.discover_loop.body s.catalog s.history s.now s.maximum ceiling x.1 x.2)
    (Discoverable s.catalog s.history.val s.now s.maximum ceiling) _ s.catalog.methods (fun out => rfl) fun m _ rest out small => ?_
  have fits := s.catalog.methods.bound
  have copy : { m with disposition := .Requirements } = m ↔ m.disposition = .Requirements :=
    ⟨fun e => by rw [← e], fun e => by cases m; cases e; rfl⟩
  simp only [client.Advice.discover_loop.body, IteratorSliceIter.next_cons, bind_ok]
  cases d : m.disposition with
  | HandlerPolicy _ | Unimplemented | Undeclared => exact .inr ⟨by simp [Discoverable, d], by simp⟩
  | Requirements =>
  obtain ⟨w, avail, bar⟩ := availability m ceiling
  obtain ⟨b, cs, run, law, rows⟩ := method_somewhere s clean m s.now
  simp only [↓reduceIte, copy.mpr d, avail, bind_ok]
  cases w with
  | some u => exact .inr ⟨fun h => (nomatch barred_unique h.2.1 bar), rfl⟩
  | none =>
  simp only [answer, run, bind_ok]
  cases b with
  | false => exact .inr ⟨fun h => Bool.noConfusion (law.mpr h.2.2), rfl⟩
  | true =>
    refine .inl ⟨⟨d, bar, law.mp rfl⟩, ⟨m.rpc, cs⟩, ⟨out.val ++ [⟨m.rpc, cs⟩], by simp; omega⟩, ⟨rfl, rows rfl⟩, ?_, rfl⟩
    simp only [↓reduceIte, textClone, bind_ok, alloc.vec.Vec.push_of_lt out (⟨m.rpc, cs⟩ : client.UsableMethod) (by omega)]

#print axioms key_regions
#print axioms discover
end AuthzProof.Advice
