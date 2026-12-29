module
public import AuthzProof.ClientExpand
public import AuthzProof.ClientHistory
public import AuthzProof.Storage

/-! §4.4. What a client's history says about a place: the snapshot that wins
    there, the newest context at each anchor of that snapshot, and the claims
    those contexts make about one key. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.Advice
open Triple Grants Hierarchy ClientExpand

/-! ## Which contexts speak about a place -/

/-- An anchor speaks about a name at or below it, about a wildcard one of whose
    names lies at or below it, and about a scope it covers, or sits inside
    where the key can still bind. -/
def Near : client.AnchorFilter → name.Name → Prop
  | .Any, _ => True
  | .Target (.Concrete n), a => Covers a n
  | .Target (.Wildcard p), a => Reaches p a
  | .Scope s ps, a => Covers a s ∨ (Covers s a ∧ ∃ p ∈ ps.val, Reaches p a)

theorem step_true {P : Prop} {x : Result Bool} {i : Std.Usize} (t : Tests x P) :
    ∃ b, (b = true ↔ P) ∧ (x >>= fun b => if b then Result.ok (ControlFlow.done true)
      else (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont j)) =
      if b then .ok (.done true) else (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont j) := by
  obtain ⟨b, run, law⟩ := t
  exact ⟨b, law, by rw [run]; rfl⟩

theorem anchor_matches (a : name.Name) (f : client.AnchorFilter) : Tests (client.anchor_matches_filter a f) (Near f a) := by
  cases f with
  | Any => exact ⟨true, rfl, yes trivial⟩
  | Target t => cases t with
    | Concrete n => exact prefixTest a n
    | Wildcard p => exact pattern_reaches p a
  | Scope s ps =>
    obtain ⟨b, r, l⟩ := prefixTest a s
    obtain ⟨d, r', l'⟩ := prefixTest s a
    simp only [client.anchor_matches_filter, client.context_reaches_scope, r, bind_ok, Vec.deref_eq]
    cases b with
    | true => exact ⟨true, rfl, yes (.inl (l.mp rfl))⟩
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, r', bind_ok]
    have far : ¬ Covers a s := fun h => Bool.noConfusion (l.mpr h)
    cases d with
    | false => exact ⟨false, rfl, no fun h => h.elim far fun h => Bool.noConfusion (l'.mpr h.1)⟩
    | true =>
      simp only [↓reduceIte]
      refine (index_any ps _ (fun p => Reaches p a)
        (fun i h => by simp only [client.context_reaches_scope_loop.body, h, ↓reduceIte]) fun i p h _ at_ => ?_).same
        ⟨fun h => .inr ⟨l'.mp rfl, h⟩, fun h => h.elim (far · |>.elim) (·.2)⟩
      obtain ⟨b, run, law⟩ := pattern_reaches p a
      exact ⟨b, law, by simp only [client.context_reaches_scope_loop.body, h, ↓reduceIte, at_, bind_ok, run]⟩

/-- Some context of this reply speaks about the place. -/
def Speaks (f : client.AnchorFilter) (fr : client.Frame) : Prop := ∃ c ∈ fr.contexts.val, Near f c.anchor

theorem frame_has_anchor (fr : client.Frame) (f : client.AnchorFilter) : Tests (client.frame_has_anchor fr f) (Speaks f fr) := by
  refine index_any fr.contexts _ (fun c => Near f c.anchor)
    (fun i h => by
      have h : ¬ i < Vec.len fr.contexts := h
      simp only [client.frame_has_anchor_loop.body, h, ↓reduceIte]) fun i c h _ at_ => ?_
  have h : i < Vec.len fr.contexts := h
  obtain ⟨b, run, law⟩ := anchor_matches c.anchor f
  refine ⟨b, law, ?_⟩
  simp only [client.frame_has_anchor_loop.body, h, ↓reduceIte, alloc.vec.Vec.index_usize_eq, Vec.deref_eq, at_, bind_ok, run]

/-- The slot of the newest accepted reply that speaks about the place. -/
def Winner (h : List client.Frame) (f : client.AnchorFilter) : Option Std.Usize → Prop
  | some t => ∃ fr, Scan.First (Speaks f) h.reverse fr ∧ fr.slot = t
  | none => ∀ fr ∈ h, ¬ Speaks f fr

theorem Winner.unique {h f a b} (ha : Winner h f a) (hb : Winner h f b) : a = b := by
  have clash {t} (x : Winner h f (some t)) (y : Winner h f none) : False := by
    obtain ⟨fr, first, _⟩ := x; exact y fr (List.mem_reverse.mp first.mem) first.1
  cases a <;> cases b
  · rfl
  · exact (clash hb ha).elim
  · exact (clash ha hb).elim
  · obtain ⟨_, x, rfl⟩ := ha; obtain ⟨_, y, rfl⟩ := hb; rw [x.unique y]

/-- Half the index space is more replies than an address space can hold. -/
abbrev Holdable (h : List client.Frame) : Prop := 2 * h.length + 2 < UScalarTy.Usize.size

theorem winning_slot (s : client.Advice) (f : client.AnchorFilter) (room : Holdable s.history.val) :
    ∃ r, client.Advice.winning_slot s f = .ok r ∧ Winner s.history.val f r := by
  unfold client.Advice.winning_slot client.Advice.winning_slot_loop
  refine total (loop_total (body := fun i => client.Advice.winning_slot_loop.body s.history f i)
    (fun i => i.val ≤ s.history.val.length ∧ ∀ fr ∈ s.history.val.drop i.val, ¬ Speaks f fr) (fun i => i.val)
    (Winner s.history.val f) ?_ _ ⟨by simp, by simp⟩
    (by change (Slice.len s.history).val < UScalarTy.Usize.size - (Slice.len s.history).val; rw [Slice.len_val]; omega)) trivial
  rintro i ⟨le, clear⟩
  refine total_iff.mpr fun _ => ?_
  unfold client.Advice.winning_slot_loop.body
  by_cases pos : i > (⟨0, by decide⟩ : Std.Usize)
  case neg =>
    have zero : i.val = 0 := Nat.eq_zero_of_not_pos pos
    exact ⟨_, by rw [ite_eq_right pos], by simpa [zero, Winner] using clear⟩
  have pos' : 0 < i.val := pos
  have lt : i.val - 1 < s.history.val.length := by omega
  have sub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val - 1, by have := i.bound; omega⟩ := UScalar.sub_of_le i _ pos'
  obtain ⟨b, run, law⟩ := frame_has_anchor s.history.val[i.val - 1] f
  have split : s.history.val.drop (i.val - 1) = s.history.val[i.val - 1] :: s.history.val.drop i.val := by
    rw [List.drop_eq_getElem_cons lt, show i.val - 1 + 1 = i.val by omega]
  rw [ite_eq_left pos, sub, bind_ok, Slice.index_usize_of_lt s.history ⟨i.val - 1, _⟩ lt, bind_ok, run, bind_ok]
  cases b with
  | true =>
    refine ⟨_, rfl, _, ⟨law.mp rfl, (s.history.val.drop i.val).reverse, (s.history.val.take (i.val - 1)).reverse, ?_, fun x m => ?_⟩, rfl⟩
    · conv => lhs; rw [← List.take_append_drop (i.val - 1) s.history.val, split]
      simp
    · exact clear x (List.mem_reverse.mp m)
  | false =>
    refine ⟨_, rfl, ⟨by dsimp only; omega, fun x m => ?_⟩, by dsimp only; omega⟩
    dsimp only at m
    rw [split] at m
    rcases List.mem_cons.mp m with rfl | m
    · exact fun h => Bool.noConfusion (law.mpr h)
    · exact clear x m

/-! ## The newest context at each anchor -/

/-- The context at this position belongs to the snapshot, speaks about the place, and is anchored at `p`. -/
def Sits (h : List client.Frame) (t : Std.Usize) (f : client.AnchorFilter) (q : Nat × Nat) (p : Str) : Prop :=
  ∃ fr c, h[q.1]? = some fr ∧ fr.contexts.val[q.2]? = some c ∧ fr.slot = t ∧ Near f c.anchor ∧ c.anchor.path = p

theorem Sits.same {h t f q p p'} (a : Sits h t f q p) (b : Sits h t f q p') : p = p' := by
  obtain ⟨_, _, e1, e2, _, _, rfl⟩ := a; obtain ⟨_, _, g1, g2, _, _, rfl⟩ := b
  cases e1.symm.trans g1; cases e2.symm.trans g2; rfl

/-- `q` comes ahead of `r`: from a later reply, or earlier in the same one. -/
def Ahead (q r : Nat × Nat) : Prop := r.1 < q.1 ∨ (r.1 = q.1 ∧ q.2 < r.2)

theorem Ahead.asymm {q r} (a : Ahead q r) (b : Ahead r q) : False := by unfold Ahead at a b; omega

/-- What the search holds once it has looked at the positions `S`. -/
structure Gathered (h : List client.Frame) (t : Std.Usize) (f : client.AnchorFilter) (S : Nat × Nat → Prop)
    (anchors : List name.Name) (out : List (Std.Usize × Std.Usize)) : Prop where
  names : ∀ p, p ∈ anchors.map (·.path) ↔ ∃ q, S q ∧ Sits h t f q p
  kept : ∀ a b : Std.Usize, (a, b) ∈ out ↔ S (a.val, b.val) ∧ ∃ p, Sits h t f (a.val, b.val) p ∧
    ∀ q, S q → Sits h t f q p → q = (a.val, b.val) ∨ Ahead (a.val, b.val) q
  sizes : out.length = anchors.length
  distinct : (anchors.map (·.path)).Nodup
  once : out.Nodup

theorem Gathered.start {h t f} : Gathered h t f (fun _ => False) [] [] :=
  ⟨by simp, by simp, rfl, by simp, .nil⟩

theorem Gathered.congr {h t f S S' as out} (g : Gathered h t f S as out) (e : ∀ q p, Sits h t f q p → (S q ↔ S' q)) :
    Gathered h t f S' as out := by
  refine ⟨fun p => (g.names p).trans (exists_congr fun q => and_congr_left (e q p)), fun a b => (g.kept a b).trans ?_, g.sizes, g.distinct, g.once⟩
  constructor
  · rintro ⟨s, p, sit, first⟩; exact ⟨(e _ _ sit).mp s, p, sit, fun q m k => first q ((e _ _ k).mpr m) k⟩
  · rintro ⟨s, p, sit, first⟩; exact ⟨(e _ _ sit).mpr s, p, sit, fun q m k => first q ((e _ _ k).mp m) k⟩

/-- One more position, behind everything looked at so far, that sits nowhere new. -/
theorem Gathered.skip {h t f S as out} {n : Nat × Nat} (g : Gathered h t f S as out) (last : ∀ q, S q → Ahead q n)
    (old : ∀ p, Sits h t f n p → p ∈ as.map (·.path)) : Gathered h t f (fun q => S q ∨ q = n) as out := by
  refine ⟨fun p => (g.names p).trans ⟨fun ⟨q, s, k⟩ => ⟨q, .inl s, k⟩, ?_⟩, fun a b => (g.kept a b).trans ⟨?_, ?_⟩, g.sizes, g.distinct, g.once⟩
  · rintro ⟨q, s | rfl, k⟩
    · exact ⟨q, s, k⟩
    · exact (g.names p).mp (old p k)
  · rintro ⟨s, p, k, first⟩
    exact ⟨.inl s, p, k, fun q m k' => m.elim (first q · k') fun e => .inr (e ▸ last _ s)⟩
  · rintro ⟨s, p, k, first⟩
    rcases s with s | e
    · exact ⟨s, p, k, fun q m k' => first q (.inl m) k'⟩
    · obtain ⟨q, m, k'⟩ := (g.names p).mp (old p (e ▸ k))
      rcases first q (.inl m) k' with e' | behind
      · have := last q m; rw [e', e] at this; exact (this.asymm this).elim
      · exact ((last q m).asymm (e ▸ behind)).elim

/-- One more position with an anchor not seen before. -/
theorem Gathered.add {h t f S as out} {i c : Std.Usize} {a : name.Name} (g : Gathered h t f S as out)
    (last : ∀ q, S q → Ahead q (i.val, c.val)) (sits : Sits h t f (i.val, c.val) a.path) (fresh : a.path ∉ as.map (·.path)) :
    Gathered h t f (fun q => S q ∨ q = (i.val, c.val)) (as ++ [a]) (out ++ [(i, c)]) := by
  refine ⟨fun p => ?_, fun x y => ?_, by simp [g.sizes], ?_, List.nodup_append.mpr ⟨g.once, by simp, ?_⟩⟩
  · rw [List.map_append, List.mem_append, g.names]
    constructor
    · rintro (⟨q, s, k⟩ | m)
      · exact ⟨q, .inl s, k⟩
      · cases List.mem_singleton.mp m; exact ⟨_, .inr rfl, sits⟩
    · rintro ⟨q, s | rfl, k⟩
      · exact .inl ⟨q, s, k⟩
      · exact .inr (by simp [k.same sits])
  · rw [List.mem_append, g.kept, List.mem_singleton]
    constructor
    · rintro (⟨s, p, k, first⟩ | e)
      · exact ⟨.inl s, p, k, fun q m k' => m.elim (first q · k') fun e => .inr (e ▸ last _ s)⟩
      · cases e
        exact ⟨.inr rfl, _, sits, fun q m k' => m.elim (fun m => (fresh ((g.names _).mpr ⟨q, m, k'⟩)).elim) .inl⟩
    · rintro ⟨s | e, p, k, first⟩
      · exact .inl ⟨s, p, k, fun q m k' => first q (.inl m) k'⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact .inr (by rw [UScalar.val_inj e1, UScalar.val_inj e2])
  · rw [List.map_append, List.nodup_append]
    exact ⟨g.distinct, by simp, by rintro x mx y my rfl; cases List.mem_singleton.mp my; exact fresh mx⟩
  · rintro x mx y my rfl; cases List.mem_singleton.mp my
    exact (last _ ((g.kept i c).mp mx).1).asymm (last _ ((g.kept i c).mp mx).1)

/-- Every context of every reply. -/
def Contexts (h : List client.Frame) : List client.Projected := h.flatMap (·.contexts.val)

theorem Sits.mem {h t f q p} (s : Sits h t f q p) : p ∈ (Contexts h).map (·.anchor.path) := by
  obtain ⟨fr, c, e1, e2, _, _, rfl⟩ := s
  exact List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨fr, List.mem_of_getElem? e1, List.mem_of_getElem? e2⟩, rfl⟩

theorem Gathered.small {h t f S as out} (g : Gathered h t f S as out) : as.length ≤ (Contexts h).length := by
  have := (g.distinct.subperm (l₂ := (Contexts h).map (·.anchor.path)) fun p m => by
    obtain ⟨_, _, s⟩ := (g.names p).mp m; exact s.mem).length_le
  simpa using this

theorem anchor_in (as : Slice name.Name) (a : name.Name) :
    Tests (client.anchor_in as a (⟨0, by decide⟩ : Std.Usize)) (a.path ∈ as.val.map (·.path)) := by
  refine (index_any as _ (fun n => n.path = a.path) (fun i h => by simp only [client.anchor_in_loop.body, h, ↓reduceIte])
    fun i n h _ at_ => ?_).same (by simp)
  refine ⟨decide (n.path = a.path), by simp, ?_⟩
  simp only [client.anchor_in_loop.body, h, ↓reduceIte, at_, bind_ok, name.Name.Insts.CoreCmpPartialEqName.eq,
    textEquality n.path a.path]

abbrev Found := Vec name.Name × Vec (Std.Usize × Std.Usize)

theorem maybe_add {h : List client.Frame} {t f S} {as : Vec name.Name} {out : Vec (Std.Usize × Std.Usize)} {i c : Std.Usize} {fr : client.Frame}
    {x : client.Projected} (g : Gathered h t f S as.val out.val) (room : (Contexts h).length + 1 < UScalarTy.Usize.size)
    (last : ∀ q, S q → Ahead q (i.val, c.val)) (e1 : h[i.val]? = some fr) (tok : fr.slot = t) (e2 : fr.contexts.val[c.val]? = some x) :
    ∃ r : Found, client.maybe_add_latest i c x f as out = .ok r ∧
      Gathered h t f (fun q => S q ∨ q = (i.val, c.val)) r.1.val r.2.val := by
  obtain ⟨b, r1, l1⟩ := anchor_matches x.anchor f
  obtain ⟨d, r2, l2⟩ := anchor_in as x.anchor
  have small := g.small
  have sizes := g.sizes
  have only {p} (k : Sits h t f (i.val, c.val) p) : Near f x.anchor ∧ p = x.anchor.path := by
    obtain ⟨_, _, a1, a2, _, near, rfl⟩ := k
    cases e1.symm.trans a1; cases e2.symm.trans a2; exact ⟨near, rfl⟩
  simp only [client.maybe_add_latest, r1, bind_ok, Vec.deref_eq, r2]
  cases b with
  | false => exact ⟨_, rfl, g.skip last fun p k => Bool.noConfusion (l1.mpr (only k).1)⟩
  | true => cases d with
    | true => exact ⟨_, rfl, g.skip last fun p k => (only k).2 ▸ l2.mp rfl⟩
    | false =>
      simp only [↓reduceIte, Bool.false_eq_true, nameClone, bind_ok, alloc.vec.Vec.push_of_lt as x.anchor (by omega),
        alloc.vec.Vec.push_of_lt out (i, c) (by omega)]
      exact ⟨_, rfl, g.add last ⟨fr, x, e1, e2, tok, l1.mp rfl, rfl⟩ fun m => Bool.noConfusion (l2.mpr m)⟩

theorem add_latest {h : List client.Frame} {t f S} {as : Vec name.Name} {out : Vec (Std.Usize × Std.Usize)} {i : Std.Usize} {fr : client.Frame}
    (g : Gathered h t f S as.val out.val) (room : (Contexts h).length + 1 < UScalarTy.Usize.size)
    (last : ∀ q, S q → i.val < q.1) (e1 : h[i.val]? = some fr) :
    ∃ r : Found, client.add_latest_from_frame i fr t f as out (⟨0, by decide⟩ : Std.Usize) = .ok r ∧
      Gathered h t f (fun q => S q ∨ q.1 = i.val) r.1.val r.2.val := by
  unfold client.add_latest_from_frame
  by_cases tok : fr.slot = t
  case neg =>
    have ne : (fr.slot != t) = true := bne_iff_ne.mpr tok
    refine ⟨(as, out), by simp [ne], g.congr fun q p k => ⟨.inl, fun m => m.elim id fun e => ?_⟩⟩
    obtain ⟨_, _, a, _, b, _⟩ := k
    rw [e, e1] at a; cases a; exact (tok b).elim
  have eq : (fr.slot != t) = false := by simp [tok]
  rw [eq, ite_eq_right Bool.false_ne_true]
  have bound := fr.contexts.bound
  refine total (loop_total (body := fun s : Vec name.Name × Vec (Std.Usize × Std.Usize) × Std.Usize =>
      client.add_latest_from_frame_loop.body i fr.contexts f s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val ≤ fr.contexts.val.length ∧ Gathered h t f (fun q => S q ∨ (q.1 = i.val ∧ q.2 < s.2.2.val)) s.1.val s.2.1.val)
    (fun s => fr.contexts.val.length - s.2.2.val) (fun r => Gathered h t f (fun q => S q ∨ q.1 = i.val) r.1.val r.2.val) ?_
    (as, out, ⟨0, by decide⟩) ⟨Nat.zero_le _, by simpa using g⟩
    (by change fr.contexts.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨as, out, c⟩ ⟨le, g⟩
  dsimp only at le g
  refine total_iff.mpr fun _ => ?_
  unfold client.add_latest_from_frame_loop.body
  dsimp only
  by_cases lt : c.val < fr.contexts.val.length
  · have h' : c < Vec.len fr.contexts := by change c.val < (Vec.len fr.contexts).val; rwa [alloc.vec.Vec.len_val]
    have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice client.Projected) fr.contexts c = .ok fr.contexts.val[c.val] :=
      SchemaRules.index_known (List.getElem?_eq_getElem lt)
    have add : c + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨c.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    obtain ⟨r, run, g'⟩ := maybe_add g room (i := i) (c := c) (fun q m => by
      rcases m with m | ⟨m, m'⟩
      · exact .inl (last q m)
      · exact .inr ⟨m.symm, m'⟩) e1 tok (List.getElem?_eq_getElem lt)
    simp only [h', ↓reduceIte, at_, bind_ok, run, add]
    refine ⟨_, rfl, ⟨by dsimp only; omega, g'.congr fun q _ _ => ?_⟩, by dsimp only; omega⟩
    rcases q with ⟨a, b⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro ((m | m) | m)
      · exact .inl m
      · exact .inr ⟨m.1, by omega⟩
      · exact .inr ⟨m.1, by omega⟩
    · rintro (m | m)
      · exact .inl (.inl m)
      · by_cases e : b = c.val
        · exact .inr ⟨m.1, e⟩
        · exact .inl (.inr ⟨m.1, by omega⟩)
  · have h' : ¬ c < Vec.len fr.contexts := by change ¬ c.val < (Vec.len fr.contexts).val; rwa [alloc.vec.Vec.len_val]
    simp only [h', ↓reduceIte]
    refine ⟨.done (as, out), rfl, g.congr fun q _ k => ⟨Or.imp id And.left, Or.imp id fun e => ⟨e, ?_⟩⟩⟩
    obtain ⟨_, _, a, b, _⟩ := k
    rw [e, e1] at a; cases a
    have := (List.getElem?_eq_some_iff.mp b).1; omega

/-- The newest context the snapshot holds at one anchor near the place. -/
def Newest (h : List client.Frame) (t : Std.Usize) (f : client.AnchorFilter) (q : Nat × Nat) : Prop :=
  ∃ p, Sits h t f q p ∧ ∀ r, Sits h t f r p → r = q ∨ Ahead q r

theorem latest_contexts (h : Slice client.Frame) (t : Std.Usize) (f : client.AnchorFilter) (room : Holdable h.val)
    (many : (Contexts h.val).length + 1 < UScalarTy.Usize.size) :
    ∃ out, client.latest_contexts h t f = .ok out ∧ (out.val.length ≤ (Contexts h.val).length ∧ out.val.Nodup) ∧
      ∀ a b : Std.Usize, (a, b) ∈ out.val ↔ Newest h.val t f (a.val, b.val) := by
  unfold client.latest_contexts client.latest_contexts_loop
  refine total (loop_total (body := fun s : Vec name.Name × Vec (Std.Usize × Std.Usize) × Std.Usize =>
      client.latest_contexts_loop.body h t f s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val ≤ h.val.length ∧ Gathered h.val t f (fun q => s.2.2.val ≤ q.1) s.1.val s.2.1.val) (fun s => s.2.2.val)
    (fun out => (out.val.length ≤ (Contexts h.val).length ∧ out.val.Nodup) ∧ ∀ a b : Std.Usize, (a, b) ∈ out.val ↔ Newest h.val t f (a.val, b.val))
    ?_ (Vec.new _, Vec.new _, Slice.len h) ⟨by simp, Gathered.start.congr fun q p k => ?_⟩
    (by change (Slice.len h).val < UScalarTy.Usize.size - (Slice.len h).val; rw [Slice.len_val]; omega)) trivial
  case refine_2 =>
    obtain ⟨_, _, a, _⟩ := k
    have := (List.getElem?_eq_some_iff.mp a).1
    simp; omega
  rintro ⟨as, out, i⟩ ⟨le, g⟩
  dsimp only at le g
  refine total_iff.mpr fun _ => ?_
  unfold client.latest_contexts_loop.body
  dsimp only
  by_cases pos : i > (⟨0, by decide⟩ : Std.Usize)
  case neg =>
    have zero : i.val = 0 := Nat.eq_zero_of_not_pos pos
    refine ⟨.done out, by rw [ite_eq_right pos], ⟨by have := g.small; have := g.sizes; omega, g.once⟩, fun a b => (g.kept a b).trans ?_⟩
    simp [zero, Newest]
  have pos' : 0 < i.val := pos
  have lt : i.val - 1 < h.val.length := by omega
  have sub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val - 1, by have := i.bound; omega⟩ := UScalar.sub_of_le i _ pos'
  obtain ⟨r, run, g'⟩ := add_latest g many (i := ⟨i.val - 1, by have := i.bound; omega⟩) (fun q m => show i.val - 1 < q.1 by omega)
    (List.getElem?_eq_getElem lt)
  rw [ite_eq_left pos, sub, bind_ok, Slice.index_usize_of_lt h ⟨i.val - 1, _⟩ lt, bind_ok, run, bind_ok]
  refine ⟨.cont (r.1, r.2, ⟨i.val - 1, by have := i.bound; omega⟩), rfl, ⟨by dsimp only; omega, g'.congr fun q _ _ => ?_⟩, by dsimp only; omega⟩
  show i.val ≤ q.1 ∨ q.1 = i.val - 1 ↔ i.val - 1 ≤ q.1
  omega

/-! ## The claims they make -/

/-- Every claim of every context of every reply. -/
def Claims (h : List client.Frame) : List client.Claim := (Contexts h).flatMap (·.claims.val)

/-- The claims a client holds are distinct live objects, so there are fewer than there are user addresses. -/
def InMemory (h : List client.Frame) : Prop := (Claims h).length ≤ Storage.userEnd

/-- What it takes to search a history: its claims fit in memory, and every region is parsed. -/
structure Clean (h : List client.Frame) : Prop where
  held : InMemory h
  neat : ∀ c ∈ Contexts h, ∀ k ∈ c.claims.val, Neat k.region
  anchors : ∀ c ∈ Contexts h, Canonical c.anchor
  many : (Contexts h).length + 1 < UScalarTy.Usize.size
  replies : Holdable h

/-- A reply still counts as proof: it has not expired and is within the profile asked for. -/
def Live (now : freshness.Timestamp) (maximum : context.Profile) (fr : client.Frame) : Prop :=
  Freshness.EarlierInstant now fr.stamp.expires ∧ (maximum = .GrantShaped → fr.profile = .GrantShaped)

/-- A claim about the key, made by one of the snapshot's newest contexts near the place, in a reply with `P`. -/
def Says (P : client.Frame → Prop) (h : List client.Frame) (t : Std.Usize) (f : client.AnchorFilter) (key : Str) (k : client.Claim) : Prop :=
  ∃ q fr c, Newest h t f q ∧ h[q.1]? = some fr ∧ fr.contexts.val[q.2]? = some c ∧ P fr ∧ k ∈ c.claims.val ∧ k.key = key

theorem claimClone (k : client.Claim) : client.Claim.Insts.CoreCloneClone.clone k = .ok k := by
  unfold client.Claim.Insts.CoreCloneClone.clone
  simp [textClone, region_clone, context.Kind.Insts.CoreCloneClone.clone]

theorem claims_in_context (c : client.Projected) (key : Str) (out : Vec client.Claim)
    (room : out.val.length + c.claims.val.length + 1 < UScalarTy.Usize.size) :
    ∃ r, client.live_claims_in_context c key out (⟨0, by decide⟩ : Std.Usize) = .ok r ∧
      r.val.length ≤ out.val.length + c.claims.val.length ∧ ∀ k, k ∈ r.val ↔ k ∈ out.val ∨ (k ∈ c.claims.val ∧ k.key = key) := by
  unfold client.live_claims_in_context client.live_claims_in_context_loop
  refine total (loop_total (body := fun s : Vec client.Claim × Std.Usize => client.live_claims_in_context_loop.body c key s.1 s.2)
    (fun s => s.2.val ≤ c.claims.val.length ∧ s.1.val.length ≤ out.val.length + s.2.val ∧
      ∀ k, k ∈ s.1.val ↔ k ∈ out.val ∨ (k ∈ c.claims.val.take s.2.val ∧ k.key = key)) (fun s => c.claims.val.length - s.2.val)
    _ ?_ (out, ⟨0, by decide⟩) ⟨Nat.zero_le _, Nat.le_refl _, by simp⟩
    (by change c.claims.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨w, i⟩ ⟨le, size, mem⟩
  dsimp only at le size mem
  refine total_iff.mpr fun _ => ?_
  unfold client.live_claims_in_context_loop.body
  dsimp only
  by_cases lt : i.val < c.claims.val.length
  · have h : i < Vec.len c.claims := by change i.val < (Vec.len c.claims).val; rwa [alloc.vec.Vec.len_val]
    have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice client.Claim) c.claims i = .ok c.claims.val[i.val] :=
      SchemaRules.index_known (List.getElem?_eq_getElem lt)
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    simp only [h, ↓reduceIte, at_, bind_ok, textEquality c.claims.val[i.val].key key]
    by_cases hit : c.claims.val[i.val].key = key
    · simp only [hit, decide_true, ↓reduceIte, claimClone, bind_ok, alloc.vec.Vec.push_of_lt w c.claims.val[i.val] (by omega), add]
      refine ⟨.cont (_, _), rfl, ⟨by dsimp only; omega, by simp; omega, fun k => ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [List.take_succ_eq_append_getElem lt, List.mem_append, List.mem_append, mem, List.mem_singleton]
      constructor
      · rintro ((m | m) | rfl)
        · exact .inl m
        · exact .inr ⟨.inl m.1, m.2⟩
        · exact .inr ⟨.inr rfl, hit⟩
      · rintro (m | ⟨m | m, e⟩)
        · exact .inl (.inl m)
        · exact .inl (.inr ⟨m, e⟩)
        · exact .inr m
    · simp only [hit, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, add]
      refine ⟨.cont (_, _), rfl, ⟨by dsimp only; omega, by dsimp only; omega, fun k => ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [List.take_succ_eq_append_getElem lt, List.mem_append, mem, List.mem_singleton]
      exact ⟨Or.imp id fun m => ⟨.inl m.1, m.2⟩, Or.imp id fun m => ⟨m.1.resolve_right fun e => hit (e ▸ m.2), m.2⟩⟩
  · have h : ¬ i < Vec.len c.claims := by change ¬ i.val < (Vec.len c.claims).val; rwa [alloc.vec.Vec.len_val]
    simp only [h, ↓reduceIte]
    refine ⟨.done _, rfl, by omega, ?_⟩
    rwa [List.take_of_length_le (by omega)] at mem

/-- How many claims the context at this position makes. -/
def Weight (h : List client.Frame) (q : Nat × Nat) : Nat :=
  ((h[q.1]?.bind fun fr => fr.contexts.val[q.2]?).map (·.claims.val.length)).getD 0

private def later : Nat → Option Nat
  | 0 => none
  | j + 1 => some j

private theorem later_once {js : List Nat} (once : js.Nodup) : (js.filterMap later).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_filterMap]
  refine (List.nodup_iff_pairwise_ne.mp once).imp fun {i j} ne a ha b hb e => ne ?_
  cases i with
  | zero => cases ha
  | succ i => cases j with
    | zero => cases hb
    | succ j => cases ha; cases hb; rw [e]

private theorem weigh_one {α : Type} (f : α → Nat) (xs : List α) : ∀ {js : List Nat}, js.Nodup →
    (js.map fun j => (xs[j]?.map f).getD 0).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil =>
    intro js _
    have : (js.map fun j => ((([] : List α)[j]?).map f).getD 0) = js.map fun _ => 0 := List.map_congr_left fun j _ => by simp
    rw [this]; simp
  | cons x xs ih =>
    intro js once
    have split : (js.map fun j => (((x :: xs)[j]?).map f).getD 0).sum =
        js.count 0 * f x + ((js.filterMap later).map fun j => (xs[j]?.map f).getD 0).sum := by
      clear once
      induction js with
      | nil => simp
      | cons j js more =>
        cases j with
        | zero =>
          rw [List.filterMap_cons_none rfl, List.map_cons, List.sum_cons, more, List.count_cons_self, Nat.add_mul, Nat.one_mul]
          simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some]; omega
        | succ j =>
          rw [List.filterMap_cons_some (f := later) (a := j + 1) (b := j) rfl, List.map_cons, List.sum_cons, more, List.count_cons_of_ne (by omega),
            List.map_cons, List.sum_cons, List.getElem?_cons_succ]
          omega
    have one := Nat.mul_le_mul_right (f x) (List.nodup_iff_count.mp once 0)
    have rest := ih (later_once once)
    rw [split, List.map_cons, List.sum_cons]
    omega

/-- Different positions make different claims, so together they make no more than are held. -/
theorem weight_held (h : List client.Frame) {qs : List (Nat × Nat)} (once : qs.Nodup) : (qs.map (Weight h)).sum ≤ (Claims h).length := by
  induction h generalizing qs with
  | nil =>
    have : qs.map (Weight []) = qs.map fun _ => 0 := List.map_congr_left fun q _ => by simp [Weight]
    rw [this]; simp
  | cons fr h ih =>
    have total : (Claims (fr :: h)).length = (fr.contexts.val.map (·.claims.val.length)).sum + (Claims h).length := by
      simp [Claims, Contexts, List.length_flatMap]
    let now := qs.filter (·.1 = 0)
    let later := qs.filter fun q => ¬ q.1 = 0
    have halves : (qs.map (Weight (fr :: h))).sum = (now.map (Weight (fr :: h))).sum + (later.map (Weight (fr :: h))).sum := by
      clear once total
      induction qs with
      | nil => rfl
      | cons q qs jh =>
        simp only [now, later] at jh ⊢
        by_cases z : q.1 = 0 <;> simp [z, jh] <;> omega
    have first : (now.map (Weight (fr :: h))).sum ≤ (fr.contexts.val.map (·.claims.val.length)).sum := by
      have alone : (now.map (·.2)).Nodup := List.Nodup.map_on (fun a ma b mb e => by
        have za := of_decide_eq_true (List.mem_filter.mp ma).2; have zb := of_decide_eq_true (List.mem_filter.mp mb).2
        exact Prod.ext (za.trans zb.symm) e) (once.filter _)
      refine Nat.le_trans (Nat.le_of_eq ?_) (weigh_one (·.claims.val.length) fr.contexts.val alone)
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun q m => ?_
      have z := of_decide_eq_true (List.mem_filter.mp m).2
      simp [Weight, z]
    have rest : (later.map (Weight (fr :: h))).sum ≤ (Claims h).length := by
      have alone : (later.map fun q => (q.1 - 1, q.2)).Nodup := List.Nodup.map_on (fun a ma b mb e => by
        have za := of_decide_eq_true (List.mem_filter.mp ma).2; have zb := of_decide_eq_true (List.mem_filter.mp mb).2
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact Prod.ext (by omega) e2) (once.filter _)
      refine Nat.le_trans (Nat.le_of_eq ?_) (ih alone)
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun q m => ?_
      have z := of_decide_eq_true (List.mem_filter.mp m).2
      obtain ⟨a, b⟩ := q
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
      simp [Weight]
    omega

/-- Both searches walk the same positions; one of them passes over some replies. -/
private theorem claims_at {body : Vec client.Claim → Std.Usize → Result (ControlFlow (Vec client.Claim × Std.Usize) (Vec client.Claim))}
    {h : Slice client.Frame} (clean : Clean h.val) {t f key} (P : client.Frame → Prop) (latest : Slice (Std.Usize × Std.Usize))
    (size : latest.val.length ≤ (Contexts h.val).length ∧ latest.val.Nodup) (found : ∀ a b : Std.Usize, (a, b) ∈ latest.val ↔ Newest h.val t f (a.val, b.val))
    (stop : ∀ out i, ¬ i < Slice.len latest → body out i = .ok (.done out))
    (turn : ∀ (out : Vec client.Claim) (i a b : Std.Usize) (fr : client.Frame) (c : client.Projected) (r : Vec client.Claim), i < Slice.len latest →
      Slice.index_usize latest i = .ok (a, b) → Slice.index_usize h a = .ok fr → fr.contexts.val[b.val]? = some c →
      client.live_claims_in_context c key out (⟨0, by decide⟩ : Std.Usize) = .ok r →
      (P fr ∧ body out i = (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont (r, j))) ∨
      (¬ P fr ∧ body out i = (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont (out, j)))) :
    ∃ r, loop (fun s : Vec client.Claim × Std.Usize => body s.1 s.2) (Vec.new _, ⟨0, by decide⟩) = .ok r ∧
      ∀ k, k ∈ r.val ↔ Says P h.val t f key k := by
  have wide := clean.held
  unfold InMemory at wide
  have cap : Storage.userEnd + 1 < UScalarTy.Usize.size := by decide
  have fits := latest.bound
  let Spent (i : Nat) : Nat := (((latest.val.take i).map fun q => (q.1.val, q.2.val)).map (Weight h.val)).sum
  have within (i) : Spent i ≤ (Claims h.val).length := weight_held _ (List.Nodup.map (fun a b e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e; exact Prod.ext (UScalar.val_inj e1) (UScalar.val_inj e2)) (size.2.sublist (List.take_sublist _ _)))
  let Here (i : Nat) (k : client.Claim) : Prop := ∃ (a b : Std.Usize) (fr : client.Frame) (c : client.Projected), (a, b) ∈ latest.val.take i ∧ h.val[a.val]? = some fr ∧
    fr.contexts.val[b.val]? = some c ∧ P fr ∧ k ∈ c.claims.val ∧ k.key = key
  refine total (loop_total (body := fun s : Vec client.Claim × Std.Usize => body s.1 s.2)
    (fun s => s.2.val ≤ latest.val.length ∧ s.1.val.length ≤ Spent s.2.val ∧ ∀ k, k ∈ s.1.val ↔ Here s.2.val k)
    (fun s => latest.val.length - s.2.val) _ ?_ (Vec.new _, ⟨0, by decide⟩) ⟨Nat.zero_le _, by simp [Spent], by simp [Here]⟩
    (by change latest.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨out, i⟩ ⟨le, grown, mem⟩
  dsimp only at le grown mem
  refine total_iff.mpr fun _ => ?_
  dsimp only
  by_cases lt : i.val < latest.val.length
  · have here : i < Slice.len latest := by change i.val < (Slice.len latest).val; rwa [Slice.len_val]
    have at_ := Slice.index_usize_of_lt latest i lt
    have m : latest.val[i.val] ∈ latest.val := List.getElem_mem lt
    have split := List.take_succ_eq_append_getElem lt
    generalize latest.val[i.val] = ab at at_ m split
    obtain ⟨a, b⟩ := ab
    obtain ⟨p, ⟨fr, c, e1, e2, _⟩, _⟩ := (found a b).mp m
    have inside := (List.getElem?_eq_some_iff.mp e1)
    have get : Slice.index_usize h a = .ok fr := by rw [Slice.index_usize_of_lt h a inside.1, inside.2]
    have own : c ∈ Contexts h.val := List.mem_flatMap.mpr ⟨fr, List.mem_of_getElem? e1, List.mem_of_getElem? e2⟩
    have more : Spent (i.val + 1) = Spent i.val + c.claims.val.length := by
      simp only [Spent, split, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      simp [Weight, e1, e2]
    have bound := within (i.val + 1)
    have room : out.val.length + c.claims.val.length + 1 < UScalarTy.Usize.size := by omega
    obtain ⟨r, run, len, law⟩ := claims_in_context c key out room
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    have next (k) : Here (i.val + 1) k ↔ Here i.val k ∨ (P fr ∧ k ∈ c.claims.val ∧ k.key = key) := by
      simp only [Here, split, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨a', b', fr', c', m | e, x1, x2, x3⟩
        · exact .inl ⟨a', b', fr', c', m, x1, x2, x3⟩
        · cases e; cases e1.symm.trans x1; cases e2.symm.trans x2; exact .inr x3
      · rintro (⟨a', b', fr', c', m, x⟩ | x)
        · exact ⟨a', b', fr', c', .inl m, x⟩
        · exact ⟨a, b, fr, c, .inr rfl, e1, e2, x⟩
    rcases turn out i a b fr c r here at_ get e2 run with ⟨good, go⟩ | ⟨bad, go⟩ <;> rw [go, add, bind_ok]
    · refine ⟨.cont (_, _), rfl, ⟨by dsimp only; omega, by dsimp only; omega, fun k => ?_⟩, by dsimp only; omega⟩
      dsimp only; rw [law, mem, next]; simp [good]
    · refine ⟨.cont (_, _), rfl, ⟨by dsimp only; omega, by dsimp only; omega, fun k => ?_⟩, by dsimp only; omega⟩
      dsimp only; rw [mem, next]; simp [bad]
  · have here : ¬ i < Slice.len latest := by change ¬ i.val < (Slice.len latest).val; rwa [Slice.len_val]
    refine ⟨.done _, stop out i here, fun k => (mem k).trans ?_⟩
    simp only [Here, List.take_of_length_le (Nat.le_of_not_lt lt)]
    constructor
    · rintro ⟨a, b, fr, c, m, e1, e2, rest⟩
      exact ⟨(a.val, b.val), fr, c, (found a b).mp m, e1, e2, rest⟩
    · rintro ⟨⟨a, b⟩, fr, c, new, e1, e2, rest⟩
      have ha := (List.getElem?_eq_some_iff.mp e1).1; have hb := (List.getElem?_eq_some_iff.mp e2).1
      have := h.bound; have := fr.contexts.bound
      exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩, fr, c, (found _ _).mpr new, e1, e2, rest⟩

theorem claims_for_latest {h : Slice client.Frame} (clean : Clean h.val) {t f} (key : Str) {latest : Slice (Std.Usize × Std.Usize)}
    (size : latest.val.length ≤ (Contexts h.val).length ∧ latest.val.Nodup) (found : ∀ a b : Std.Usize, (a, b) ∈ latest.val ↔ Newest h.val t f (a.val, b.val)) :
    ∃ r, client.claims_for_latest h latest key = .ok r ∧ ∀ k, k ∈ r.val ↔ Says (fun _ => True) h.val t f key k := by
  refine claims_at clean (fun _ => True) latest size found (body := client.claims_for_latest_loop.body h latest key)
    (fun out i no => by simp only [client.claims_for_latest_loop.body, no, ↓reduceIte]) fun out i a b fr c r lt at_ get e2 run => .inl ⟨trivial, ?_⟩
  simp only [client.claims_for_latest_loop.body, lt, ↓reduceIte, at_, bind_ok, get, SchemaRules.index_known e2, run]

theorem frame_live (fr : client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) :
    Tests (client.frame_live fr now (some maximum)) (Live now maximum fr) := by
  obtain ⟨b, run, law⟩ := Freshness.is_expired_at_iff fr.stamp.expires now
  simp only [client.frame_live, run, bind_ok]
  cases b with
  | true => exact ⟨false, rfl, no fun h => law.mp rfl h.1⟩
  | false =>
    have fresh : Freshness.EarlierInstant now fr.stamp.expires := Classical.byContradiction fun h => Bool.noConfusion (law.mpr h)
    cases maximum with
    | ScopedClaims => exact ⟨true, rfl, yes ⟨fresh, nofun⟩⟩
    | GrantShaped =>
      cases e : fr.profile with
      | GrantShaped => exact ⟨true, by simp only [Bool.false_eq_true, ↓reduceIte]; rfl, yes ⟨fresh, fun _ => e⟩⟩
      | ScopedClaims => exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte]; rfl, no fun h => by have := h.2 rfl; rw [e] at this; cases this⟩

theorem live_claims (s : client.Advice) (clean : Clean s.history.val) {t f} (key : Str) (now : freshness.Timestamp) (maximum : context.Profile)
    {latest : Slice (Std.Usize × Std.Usize)} (size : latest.val.length ≤ (Contexts s.history.val).length ∧ latest.val.Nodup)
    (found : ∀ a b : Std.Usize, (a, b) ∈ latest.val ↔ Newest s.history.val t f (a.val, b.val)) :
    ∃ r, client.Advice.live_claims s latest key now (some maximum) = .ok r ∧
      ∀ k, k ∈ r.val ↔ Says (Live now maximum) s.history.val t f key k := by
  refine claims_at clean (Live now maximum) latest size found (body := client.Advice.live_claims_loop.body s.history latest key now (some maximum))
    (fun out i no => by simp only [client.Advice.live_claims_loop.body, no, ↓reduceIte]) fun out i a b fr c r lt at_ get e2 run => ?_
  obtain ⟨b', live, law⟩ := frame_live fr now maximum
  simp only [client.Advice.live_claims_loop.body, lt, ↓reduceIte, at_, bind_ok, get, live]
  cases b' with
  | true => exact .inl ⟨law.mp rfl, by simp only [↓reduceIte, SchemaRules.index_known e2, bind_ok, run]⟩
  | false => exact .inr ⟨fun h => Bool.noConfusion (law.mpr h), by simp only [Bool.false_eq_true, ↓reduceIte]⟩

end AuthzProof.Advice
