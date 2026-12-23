module
public import AuthzProof.AdviceOffer
public import AuthzProof.ObserveRead

/-! §4.4, listing the methods usable at a chosen scope: exactly what the
    client's evidence must hold for a key, a method and a whole listing. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.Advice
open Triple Grants Hierarchy ClientExpand Gives

/-! ## Regions seen from a scope -/

/-- One of two names is at or above the other. -/
def Along (a b : name.Name) : Prop := Covers a b ∨ Covers b a

theorem along (a b : name.Name) : Tests (client.hole_within_name a b) (Along a b) := by
  obtain ⟨x, rx, lx⟩ := prefixTest a b
  obtain ⟨y, ry, ly⟩ := prefixTest b a
  unfold client.hole_within_name Along
  simp only [rx, bind_ok, ← lx, ← ly]
  cases x with
  | true => exact ⟨true, rfl, by simp⟩
  | false => exact ⟨y, by simpa using ry, by simp⟩

theorem along_paths {a b : name.Name} {x : Path} (ha : Region.namePath a <+: x) (hb : Region.namePath b <+: x) : Along a b :=
  (List.prefix_or_prefix_of_prefix ha hb).imp name_path_mono.mpr name_path_mono.mpr

/-- The holes that touch a name, appended to those already kept. -/
theorem constrained (s : name.Name) (holes : Slice name.Name) (clip : name.Name) (out : Vec name.Name)
    (room : out.val.length + holes.val.length < UScalarTy.Usize.size) :
    ∃ r, client.region_constrained s holes clip out (⟨0, by decide⟩ : Std.Usize) = .ok r ∧ r.val.length ≤ out.val.length + holes.val.length ∧
      ∀ h, h ∈ r.val ↔ h ∈ out.val ∨ (h ∈ holes.val ∧ Along h clip) := by
  have fits := holes.bound
  unfold client.region_constrained client.region_constrained_loop
  refine total (loop_total (body := fun s : Vec name.Name × Std.Usize => client.region_constrained_loop.body holes clip s.1 s.2)
    (fun s => s.2.val ≤ holes.val.length ∧ s.1.val.length ≤ out.val.length + s.2.val ∧
      ∀ h, h ∈ s.1.val ↔ h ∈ out.val ∨ (h ∈ holes.val.take s.2.val ∧ Along h clip)) (fun s => holes.val.length - s.2.val)
    (fun r => r.val.length ≤ out.val.length + holes.val.length ∧ ∀ h, h ∈ r.val ↔ h ∈ out.val ∨ (h ∈ holes.val ∧ Along h clip)) ?_
    (out, ⟨0, by decide⟩) ⟨Nat.zero_le _, Nat.le_refl _, by simp⟩ (by change holes.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨acc, i⟩ ⟨le, size, are⟩
  dsimp only at le size are
  refine total_iff.mpr fun _ => ?_
  unfold client.region_constrained_loop.body
  dsimp only
  by_cases lt : i.val < holes.val.length
  · have h : i < Slice.len holes := by change i.val < (Slice.len holes).val; rwa [Slice.len_val]
    have at_ : Slice.index_usize holes i = .ok holes.val[i.val] := Slice.index_usize_of_lt holes i lt
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    obtain ⟨b, run, law⟩ := along holes.val[i.val] clip
    simp only [h, ↓reduceIte, at_, run, bind_ok]
    cases b with
    | true =>
      simp only [↓reduceIte, nameClone, alloc.vec.Vec.push_of_lt acc holes.val[i.val] (by omega), bind_ok, add]
      refine ⟨_, rfl, ⟨by dsimp only; omega, by simp; omega, fun x => ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [List.take_succ_eq_append_getElem lt]
      simp only [List.mem_append, List.mem_singleton, are]
      constructor
      · rintro ((m | m) | rfl)
        · exact .inl m
        · exact .inr ⟨.inl m.1, m.2⟩
        · exact .inr ⟨.inr rfl, law.mp rfl⟩
      · rintro (m | ⟨m | rfl, a⟩)
        · exact .inl (.inl m)
        · exact .inl (.inr ⟨m, a⟩)
        · exact .inr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, add]
      refine ⟨_, rfl, ⟨by dsimp only; omega, by dsimp only; omega, fun x => ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [List.take_succ_eq_append_getElem lt]
      simp only [List.mem_append, List.mem_singleton, are]
      refine or_congr_right ⟨fun m => ⟨.inl m.1, m.2⟩, fun ⟨m, a⟩ => ⟨m.resolve_right ?_, a⟩⟩
      rintro rfl; exact Bool.noConfusion (law.mpr a)
  · have h : ¬ i < Slice.len holes := by change ¬ i.val < (Slice.len holes).val; rwa [Slice.len_val]
    simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [List.take_of_length_le (by omega)] at are
    exact ⟨by omega, are⟩

/-- Some legal target of these patterns lies in the region, at or below the name. -/
def Within (patterns : List domain.Pattern) (scope : name.Name) (holes : List name.Name) (clip : name.Name) : Prop :=
  ∃ p ∈ patterns, ∃ x : Path, Realizes p x ∧ BoundedPath x ∧ Region.namePath clip <+: x ∧ Region.namePath scope <+: x ∧
    ∀ h ∈ holes, ¬ Region.namePath h <+: x

/-- The translation writes the search once per branch. -/
private theorem search_twice (ps : Slice domain.Pattern) (limit : name.Name) (cut : Vec name.Name) (i : Std.Usize) :
    client.region_has_in_scope_loop1 ps limit cut i = client.region_has_in_scope_loop0 ps limit cut i := by
  have same : client.region_has_in_scope_loop1.body = client.region_has_in_scope_loop0.body := by
    funext a b c d
    unfold client.region_has_in_scope_loop1.body client.region_has_in_scope_loop0.body
    rfl
  unfold client.region_has_in_scope_loop1 client.region_has_in_scope_loop0
  rw [same]

theorem within_region (ps : Slice domain.Pattern) (scope : name.Name) (holes : Slice name.Name) (clip : name.Name)
    (cs : Canonical scope) (cc : Canonical clip) (canon : ∀ h ∈ holes.val, Canonical h) (few : holes.val.length ≤ 8388608) :
    Tests (client.region_has_in_scope ps scope holes clip) (Within ps.val scope holes.val clip) := by
  have usize : 8388608 < UScalarTy.Usize.size := by decide
  obtain ⟨c1, r1, l1⟩ := prefixTest scope clip
  obtain ⟨c2, r2, l2⟩ := prefixTest clip scope
  have search (limit : name.Name) (cl : Canonical limit) :
      ∃ cut, client.region_constrained scope holes limit (Vec.new name.Name) (⟨0, by decide⟩ : Std.Usize) = .ok cut ∧
        Tests (client.region_has_in_scope_loop0 ps limit cut (⟨0, by decide⟩ : Std.Usize))
          (∃ p ∈ ps.val, ∃ x : Path, Realizes p x ∧ BoundedPath x ∧ Region.namePath limit <+: x ∧ ∀ h ∈ holes.val, ¬ Region.namePath h <+: x) := by
    obtain ⟨cut, run, size, are⟩ := constrained scope holes limit (Vec.new name.Name) (by simp [Vec.new]; omega)
    have size : cut.val.length ≤ holes.val.length := by simpa [Vec.new] using size
    refine ⟨cut, run, ?_⟩
    refine index_any ps _ _ (fun i h => by simp only [client.region_has_in_scope_loop0.body, h, ↓reduceIte]) fun i p h _ at_ => ?_
    have big : 2 * (1 + 256 * 8388608) + 65540 < UScalarTy.Usize.size := by decide
    obtain ⟨b, run, law⟩ := Region.intersects_total ⟨limit, cut⟩ p (ProjectionClaims.canonical_ids cl p)
      (fun h m seg ms => (NameBytes.limits (canon h (((are h).mp m).resolve_left (by simp [Vec.new])).1)).2.2.2 _ ms) (by dsimp only; omega)
    refine ⟨b, law.trans ?_, by simp only [client.region_has_in_scope_loop0.body, h, ↓reduceIte, at_, bind_ok, run]⟩
    refine exists_congr fun x => ⟨fun ⟨real, start, bounded, out⟩ => ⟨real, bounded, start, fun h m under => ?_⟩,
      fun ⟨real, bounded, start, out⟩ => ⟨real, start, bounded, fun h m => out h (((are h).mp m).resolve_left (by simp [Vec.new])).1⟩⟩
    exact out h ((are h).mpr (.inr ⟨m, along_paths under start⟩)) under
  unfold client.region_has_in_scope
  simp only [r1, bind_ok]
  cases c1 with
  | true =>
    have below := name_path_mono.mp (l1.mp rfl)
    obtain ⟨cut, run, test⟩ := search clip cc
    simp only [↓reduceIte, nameClone, bind_ok, run]
    exact test.same (exists_congr fun p => and_congr_right fun _ => exists_congr fun x =>
      ⟨fun ⟨r, b, c, o⟩ => ⟨r, b, c, below.trans c, o⟩, fun ⟨r, b, c, _, o⟩ => ⟨r, b, c, o⟩⟩)
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, r2, bind_ok]
  cases c2 with
  | true =>
    have below := name_path_mono.mp (l2.mp rfl)
    obtain ⟨cut, run, test⟩ := search scope cs
    simp only [↓reduceIte, nameClone, bind_ok, run, search_twice]
    exact test.same (exists_congr fun p => and_congr_right fun _ => exists_congr fun x =>
      ⟨fun ⟨r, b, s, o⟩ => ⟨r, b, below.trans s, s, o⟩, fun ⟨r, b, _, s, o⟩ => ⟨r, b, s, o⟩⟩)
  | false =>
    refine ⟨false, rfl, no ?_⟩
    rintro ⟨_, _, x, _, _, c, s, _⟩
    rcases along_paths s c with h | h
    · exact Bool.noConfusion (l1.mpr h)
    · exact Bool.noConfusion (l2.mpr h)

/-- The claim covers the whole scope: it starts at or above it, and no hole touches it. -/
def Entire (scope : name.Name) (k : client.Claim) : Prop :=
  Covers k.region.scope scope ∧ ∀ h ∈ k.region.holes.val, ¬ Along h scope

theorem covers_scope (scope : name.Name) (k : client.Claim) : Tests (client.region_covers_scope scope k) (Entire scope k) := by
  obtain ⟨b, run, law⟩ := prefixTest k.region.scope scope
  have rest : Tests (client.region_covers_scope_loop scope k.region.holes (⟨0, by decide⟩ : Std.Usize)) (∀ h ∈ k.region.holes.val, ¬ Along h scope) := by
    refine index_all k.region.holes _ _ (fun i h => ?_) fun i hole h _ at_ => ?_
    · have h : ¬ i < Vec.len k.region.holes := h
      simp only [client.region_covers_scope_loop.body, h, ↓reduceIte]
    · have h : i < Vec.len k.region.holes := h
      obtain ⟨x, rx, lx⟩ := prefixTest hole scope
      obtain ⟨y, ry, ly⟩ := prefixTest scope hole
      refine ⟨!(x || y), by unfold Along; rw [← lx, ← ly]; cases x <;> cases y <;> simp, ?_⟩
      simp only [client.region_covers_scope_loop.body, h, ↓reduceIte, alloc.vec.Vec.index_usize_eq, Vec.deref_eq, at_, bind_ok, rx, ry]
      cases x <;> cases y <;> rfl
  unfold client.region_covers_scope Entire
  simp only [run, bind_ok]
  cases b with
  | false => exact ⟨false, rfl, no fun h => Bool.noConfusion (law.mpr h.1)⟩
  | true =>
    obtain ⟨d, go, l⟩ := rest
    exact ⟨d, go, l.trans ⟨fun h => ⟨law.mp rfl, h⟩, And.right⟩⟩

/-- A DENY applies to some legal target of the key at or below the scope. -/
def Hits (patterns : List domain.Pattern) (scope : name.Name) (k : client.Claim) : Prop :=
  Within patterns k.region.scope k.region.holes.val scope

private theorem append_both (more holes : Vec name.Name) (i : Std.Usize) :
    client.deny_conflicts_scope_loop more holes i = client.regions_overlap_domain_loop0 more holes i := by
  have same : client.deny_conflicts_scope_loop.body = client.regions_overlap_domain_loop0.body := by
    funext a b c
    unfold client.deny_conflicts_scope_loop.body client.regions_overlap_domain_loop0.body
    rfl
  unfold client.deny_conflicts_scope_loop client.regions_overlap_domain_loop0
  rw [same]

/-- What the conflict test asks once it has chosen the name to look beneath. -/
private def settle (ps : Slice domain.Pattern) (l r : client.Claim) (clip : name.Name) : Result Bool := do
  let b4 ← client.region_has_in_scope ps l.region.scope (Vec.deref l.region.holes) clip
  if b4 then
    let b5 ← client.region_has_in_scope ps r.region.scope (Vec.deref r.region.holes) clip
    if b5 then
      let left_holes ← client.region_constrained l.region.scope (Vec.deref l.region.holes) clip (Vec.new name.Name) (⟨0, by decide⟩ : Std.Usize)
      let right_holes ← client.region_constrained r.region.scope (Vec.deref r.region.holes) clip (Vec.new name.Name) (⟨0, by decide⟩ : Std.Usize)
      let both ← client.deny_conflicts_scope_loop right_holes left_holes (⟨0, by decide⟩ : Std.Usize)
      client.region_has_in_scope ps clip (Vec.deref both) clip
    else .ok false
  else .ok false

private theorem settled (ps : Slice domain.Pattern) (scope : name.Name) (l r : client.Claim) (nl : Neat l.region) (nr : Neat r.region) (clip : name.Name)
    (cc : Canonical clip) (below : Covers scope clip) :
    ∃ v, settle ps l r clip = .ok v ∧ (v = true → Hits ps.val scope r) ∧ (clip = scope → Entire scope l → Hits ps.val scope r → v = true) := by
  have usize : 8388608 < UScalarTy.Usize.size := by decide
  have fl := nl.few; have fr := nr.few
  obtain ⟨g, rg, lg⟩ := within_region ps l.region.scope l.region.holes clip nl.scope cc nl.holes (by omega)
  obtain ⟨h, rh, lh⟩ := within_region ps r.region.scope r.region.holes clip nr.scope cc nr.holes (by omega)
  obtain ⟨hl, rl, sl, al⟩ := constrained l.region.scope l.region.holes clip (Vec.new name.Name) (by simp [Vec.new]; omega)
  obtain ⟨hr, rr, sr, ar⟩ := constrained r.region.scope r.region.holes clip (Vec.new name.Name) (by simp [Vec.new]; omega)
  have sl : hl.val.length ≤ l.region.holes.val.length := by simpa [Vec.new] using sl
  have sr : hr.val.length ≤ r.region.holes.val.length := by simpa [Vec.new] using sr
  have al : ∀ x, x ∈ hl.val → x ∈ l.region.holes.val := fun x m => (((al x).mp m).resolve_left (by simp [Vec.new])).1
  have ar : ∀ x, x ∈ hr.val → x ∈ r.region.holes.val := fun x m => (((ar x).mp m).resolve_left (by simp [Vec.new])).1
  obtain ⟨both, rboth, eboth⟩ := append_holes hr hl (by omega)
  obtain ⟨j, rj, lj⟩ := within_region ps clip both clip cc cc
    (by rw [eboth]; intro x m; exact (List.mem_append.mp m).elim (fun m => nl.holes x (al x m)) (fun m => nr.holes x (ar x m)))
    (by rw [eboth, List.length_append]; omega)
  unfold settle
  simp only [Vec.deref_eq, rg, rh, rl, rr, append_both, rboth, rj, bind_ok]
  refine ⟨g && (h && j), by cases g <;> cases h <;> simp, fun yes => ?_, ?_⟩
  · simp only [Bool.and_eq_true] at yes
    obtain ⟨p, mp, x, real, bounded, cx, rx, out⟩ := lh.mp yes.2.1
    exact ⟨p, mp, x, real, bounded, (name_path_mono.mp below).trans cx, rx, out⟩
  · rintro rfl en ⟨p, mp, x, real, bounded, sx, rx, out⟩
    have clear : ∀ h ∈ l.region.holes.val, ¬ Region.namePath h <+: x := fun h m under => en.2 h m (along_paths under sx)
    rw [lg.mpr ⟨p, mp, x, real, bounded, sx, (name_path_mono.mp en.1).trans sx, clear⟩, lh.mpr ⟨p, mp, x, real, bounded, sx, rx, out⟩,
      lj.mpr ⟨p, mp, x, real, bounded, sx, sx, by
        rw [eboth]; intro h m; exact (List.mem_append.mp m).elim (fun m => clear h (al h m)) fun m => out h (ar h m)⟩]
    rfl

/-- An ALLOW and a DENY are only said to conflict in a scope the DENY reaches, and always are when the
    ALLOW covers all of it. Between claims that leave some of the scope out, the test may say either. -/
theorem deny_conflicts (ps : Slice domain.Pattern) (scope : name.Name) (l r : client.Claim) (cs : Canonical scope) (nl : Neat l.region) (nr : Neat r.region) :
    ∃ b, client.deny_conflicts_scope ps scope l r = .ok b ∧ (b = true → Hits ps.val scope r) ∧ (Entire scope l → Hits ps.val scope r → b = true) := by
  obtain ⟨b, rb, lb⟩ := prefixTest l.region.scope scope
  obtain ⟨b', rb', lb'⟩ := prefixTest scope l.region.scope
  obtain ⟨d, rd, ld⟩ := prefixTest r.region.scope scope
  obtain ⟨d', rd', ld'⟩ := prefixTest scope r.region.scope
  obtain ⟨e, re, le⟩ := prefixTest l.region.scope r.region.scope
  let outer : name.Name := if e then l.region.scope else r.region.scope
  obtain ⟨f, rf, lf⟩ := prefixTest outer scope
  let clip : name.Name := if f then scope else outer
  have go : client.deny_conflicts_scope ps scope l r = if (b || b') && (d || d') then settle ps l r clip else .ok false := by
    unfold client.deny_conflicts_scope
    dsimp only [clip]
    cases e with
    | true =>
      have rf : l.region.scope.covers scope = .ok f := rf
      have same : f = b := by rw [rb] at rf; exact (Result.ok.inj rf).symm
      subst same
      simp only [rb, rd, rb', rd', re, nameClone, bind_ok, outer]
      cases f <;> cases b' <;> cases d <;> cases d' <;> rfl
    | false =>
      have rf : r.region.scope.covers scope = .ok f := rf
      have same : f = d := by rw [rd] at rf; exact (Result.ok.inj rf).symm
      subst same
      simp only [rb, rd, rb', rd', re, nameClone, bind_ok, outer]
      cases b <;> cases b' <;> cases f <;> cases d' <;> rfl
  rw [go]
  by_cases near : ((b || b') && (d || d')) = true
  case neg =>
    refine ⟨false, by rw [ite_eq_right near], nofun, fun en ⟨_, _, x, _, _, sx, rx, _⟩ => (near ?_).elim⟩
    rw [lb.mpr en.1]
    rcases along_paths rx sx with h | h
    · rw [ld.mpr h]; rfl
    · rw [ld'.mpr h]; simp
  have near' := near
  simp only [Bool.and_eq_true, Bool.or_eq_true, lb, lb', ld, ld'] at near'
  have co : Canonical outer := by dsimp only [outer]; split; exacts [nl.scope, nr.scope]
  have along_ : Along outer scope := by dsimp only [outer]; split; exacts [near'.1, near'.2]
  have cc : Canonical clip := by dsimp only [clip]; split; exacts [cs, co]
  have below : Covers scope clip := by
    dsimp only [clip]
    cases f with
    | true => exact List.prefix_rfl
    | false => exact along_.resolve_left fun h => Bool.noConfusion (lf.mpr h)
  obtain ⟨v, run, only, back⟩ := settled ps scope l r nl nr clip cc below
  refine ⟨v, by rw [ite_eq_left near, run], only, fun en hit => back ?_ en hit⟩
  have whole : f = true := by
    refine lf.mpr ?_
    dsimp only [outer]
    cases e with
    | true => exact en.1
    | false =>
      obtain ⟨_, _, x, _, _, sx, rx, _⟩ := hit
      exact (along_paths rx sx).resolve_right fun under => Bool.noConfusion (le.mpr (List.IsPrefix.trans en.1 under))
  dsimp only [clip]; rw [whole]; rfl

/-- A scan for a claim of one kind whose test is only known to answer. -/
theorem kind_seek (xs : Slice client.Claim) (kind : context.Kind) (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (test : client.Claim → Result Bool) (runs : ∀ k ∈ xs.val, ∃ b, test k = .ok b)
    (stop : ∀ i : Std.Usize, ¬ i < Slice.len xs → body i = .ok (.done false))
    (turn : ∀ (i : Std.Usize) (k : client.Claim), i < Slice.len xs → Slice.index_usize xs i = .ok k →
      body i = context.Kind.Insts.CoreCmpPartialEqKind.eq k.kind kind >>= fun b => if b then
        test k >>= fun b => if b then .ok (.done true) else (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont j)
        else (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont j)) :
    Tests (loop body (⟨0, by decide⟩ : Std.Usize)) (∃ k ∈ xs.val, k.kind = kind ∧ test k = .ok true) :=
  kind_scan xs kind body test (fun k => test k = .ok true) (fun k m => by
    obtain ⟨b, run⟩ := runs k m; exact ⟨b, run, by rw [run]; simp⟩) stop turn

/-- When one ALLOW covers the whole scope, the client finds a conflict exactly when some DENY reaches into it. -/
theorem scope_conflict (ps : Slice domain.Pattern) (scope : name.Name) (all : Slice client.Claim) (cs : Canonical scope)
    (neat : ∀ k ∈ all.val, Neat k.region) :
    ∃ b, client.scope_conflict ps scope all = .ok b ∧
      ((∃ k ∈ all.val, k.kind = .Allow ∧ Entire scope k) → (b = true ↔ ∃ k ∈ all.val, k.kind = .Deny ∧ Hits ps.val scope k)) := by
  have inner (k) (mk : k ∈ all.val) : Tests (client.allow_conflicts_in_scope ps scope k all (⟨0, by decide⟩ : Std.Usize))
      (∃ l ∈ all.val, l.kind = .Deny ∧ client.deny_conflicts_scope ps scope k l = .ok true) :=
    kind_seek all .Deny _ (client.deny_conflicts_scope ps scope k) (fun l ml => by
        obtain ⟨b, run, _⟩ := deny_conflicts ps scope k l cs (neat k mk) (neat l ml); exact ⟨b, run⟩)
      (fun i h => by simp only [client.allow_conflicts_in_scope_loop.body, h, ↓reduceIte])
      fun i l h at_ => by simp only [client.allow_conflicts_in_scope_loop.body, h, ↓reduceIte, at_, bind_ok]
  obtain ⟨b, run, law⟩ := kind_seek all .Allow (client.scope_conflict_loop.body ps scope all) (fun k => client.allow_conflicts_in_scope ps scope k all (⟨0, by decide⟩ : Std.Usize))
    (fun k mk => by obtain ⟨b, run, _⟩ := inner k mk; exact ⟨b, run⟩)
    (fun i h => by simp only [client.scope_conflict_loop.body, h, ↓reduceIte])
    fun i k h at_ => by simp only [client.scope_conflict_loop.body, h, ↓reduceIte, at_, bind_ok]
  refine ⟨b, run, fun ⟨k, mk, allow, en⟩ => law.trans ⟨?_, ?_⟩⟩
  · rintro ⟨k', mk', _, yes⟩
    obtain ⟨b', run', law'⟩ := inner k' mk'
    obtain ⟨l, ml, deny, yes⟩ := law'.mp (Result.ok.inj (run'.symm.trans yes))
    obtain ⟨_, run'', hit, _⟩ := deny_conflicts ps scope k' l cs (neat k' mk') (neat l ml)
    exact ⟨l, ml, deny, hit (Result.ok.inj (run''.symm.trans yes))⟩
  · rintro ⟨l, ml, deny, hit⟩
    refine ⟨k, mk, allow, ?_⟩
    obtain ⟨b', run', law'⟩ := inner k mk
    obtain ⟨b'', run'', _, back⟩ := deny_conflicts ps scope k l cs (neat k mk) (neat l ml)
    rw [run', law'.mpr ⟨l, ml, deny, by rw [run'', back en hit]⟩]

/-! ## One key at the scope -/

/-- The snapshot `t` is the newest that speaks about the scope for this key, one live ALLOW of it covers
    the whole scope, and none of its DENYs, live or not, reaches a legal target there. -/
def Holds (h : List client.Frame) (key : Str) (ps : List domain.Pattern) (scope : name.Name) (f : client.AnchorFilter)
    (now : freshness.Timestamp) (maximum : context.Profile) (t : Str) : Prop :=
  Winner h f (some t) ∧ (∃ k, Says (Live now maximum) h t f key k ∧ k.kind = .Allow ∧ Entire scope k) ∧
    ¬ ∃ k, Says (fun _ => True) h t f key k ∧ k.kind = .Deny ∧ Hits ps scope k

theorem Says.mono {P Q : client.Frame → Prop} {h t f key k} (s : Says P h t f key k) (imp : ∀ fr, P fr → Q fr) : Says Q h t f key k := by
  obtain ⟨q, fr, c, a, b, d, p, e⟩ := s; exact ⟨q, fr, c, a, b, d, imp fr p, e⟩

theorem Holds.unique {h key ps scope f now maximum t t'} (a : Holds h key ps scope f now maximum t) (b : Holds h key ps scope f now maximum t') : t = t' :=
  Option.some.inj (a.1.unique b.1)

/-- Descriptor patterns copy to themselves. -/
theorem patterns_vec (ps : Slice domain.Pattern) : alloc.slice.Slice.to_vec domain.Pattern.Insts.CoreCloneClone ps = .ok ps :=
  SchemaRules.patterns_copy ps

theorem scope_token (s : client.Advice) (clean : Clean s.history.val) (key : Str) (scope : name.Name) (cs : Canonical scope) (ps : Slice domain.Pattern)
    (now : freshness.Timestamp) :
    ∃ out, client.Advice.scope_token s key scope ps now = .ok out ∧
      ∀ t, out = some t ↔ Holds s.history.val key ps.val scope (.Scope scope ps) now s.maximum t := by
  obtain ⟨w, win, won⟩ := winning_token s (.Scope scope ps) clean.replies
  unfold client.Advice.scope_token
  simp only [nameClone, patterns_vec, bind_ok, win]
  cases w with
  | none =>
    refine ⟨none, rfl, fun t => ⟨nofun, fun h => ?_⟩⟩
    cases h.1.unique won
  | some t =>
  obtain ⟨latest, newest, size, found⟩ := latest_contexts s.history t (.Scope scope ps) clean.replies (by have := clean.many; omega)
  obtain ⟨all, gather, are⟩ := claims_for_latest clean key size found
  obtain ⟨live, alive, lives⟩ := live_claims s clean key now s.maximum size found
  obtain ⟨b, clash, law⟩ := scope_conflict ps scope all cs fun k m => ((are k).mp m).neat clean
  have walk : ∃ out, client.Advice.scope_token_loop scope t live (⟨0, by decide⟩ : Std.Usize) = .ok out ∧
      ∀ t', out = some t' ↔ t' = t ∧ ∃ k ∈ live.val, k.kind = .Allow ∧ Entire scope k := by
    obtain ⟨r, run, meaning⟩ := index_scan live (client.Advice.scope_token_loop.body scope t live) (fun k => k.kind = .Allow ∧ Entire scope k)
      (fun _ => some t) none (fun i h => by
        have h : ¬ i < Vec.len live := h
        simp only [client.Advice.scope_token_loop.body, h, ↓reduceIte]) fun i k h m at_ => by
        have h : i < Vec.len live := h
        obtain ⟨x, rx, lx⟩ := kind_is k.kind .Allow
        obtain ⟨y, ry, ly⟩ := covers_scope scope k
        rw [← lx, ← ly]
        simp only [client.Advice.scope_token_loop.body, h, ↓reduceIte, alloc.vec.Vec.index_usize_eq, Vec.deref_eq, at_, bind_ok, rx, ry]
        cases x <;> cases y <;> simp
    refine ⟨r, run, fun t' => ?_⟩
    rcases meaning with ⟨k, first, rfl⟩ | ⟨none_, rfl⟩
    · exact ⟨fun e => ⟨(Option.some.inj e).symm, k, first.mem, first.1⟩, fun e => by rw [e.1]⟩
    · exact ⟨nofun, fun ⟨_, k, m, h⟩ => (none_ k m h).elim⟩
  obtain ⟨out, go, meaning⟩ := walk
  simp only [newest, gather, clash, alive, bind_ok, Vec.deref_eq]
  have entire : (∃ k ∈ live.val, k.kind = .Allow ∧ Entire scope k) → ∃ k ∈ all.val, k.kind = .Allow ∧ Entire scope k := fun ⟨k, m, h⟩ =>
    ⟨k, (are k).mpr (((lives k).mp m).mono fun _ _ => trivial), h⟩
  cases b with
  | true =>
    refine ⟨none, rfl, fun t' => ⟨nofun, fun ⟨w', ⟨k, told, h⟩, calm⟩ => ?_⟩⟩
    cases w'.unique won
    obtain ⟨l, ml, deny, hit⟩ := (law (entire ⟨k, (lives k).mpr told, h⟩)).mp rfl
    exact (calm ⟨l, (are l).mp ml, deny, hit⟩).elim
  | false =>
    refine ⟨out, go, fun t' => (meaning t').trans ⟨?_, ?_⟩⟩
    · rintro ⟨rfl, k, m, h⟩
      refine ⟨won, ⟨k, (lives k).mp m, h⟩, fun ⟨l, told, deny, hit⟩ => ?_⟩
      exact Bool.noConfusion ((law (entire ⟨k, m, h⟩)).mpr ⟨l, (are l).mpr told, deny, hit⟩)
    · rintro ⟨w', ⟨k, told, h⟩, _⟩
      cases w'.unique won
      exact ⟨rfl, k, (lives k).mpr told, h⟩

#print axioms scope_token
end AuthzProof.Advice
