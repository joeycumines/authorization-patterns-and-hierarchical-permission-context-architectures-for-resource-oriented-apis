module
public import AuthzProof.ProjectionContext
public import AuthzProof.Freshness

/-! §3.8, shared proofs. What one projection found for an anchor can stand in
    another reply: its claims take the numbers of that reply's key table, and a
    lookup finds only a live proof with this basis and anchor. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextReuse
open Triple NameOrder Hierarchy ProjectionCells ProjectionGroups ProjectionContext Freshness

/-! ## The first entry that fits -/

/-- Where a scan by index stops. -/
def Position {α : Type} (P : α → Prop) (xs : List α) : Option Std.Usize → Prop
  | some i => ∃ x, xs[i.val]? = some x ∧ P x ∧ ∀ y ∈ xs.take i.val, ¬ P y
  | none => ∀ x ∈ xs, ¬ P x

theorem position {α : Type} (P : α → Prop) (xs : List α) (body : Std.Usize → Result (ControlFlow Std.Usize (Option Std.Usize)))
    (fits : xs.length < UScalarTy.Usize.size)
    (last : ∀ i, xs.length ≤ i.val → body i = .ok (.done none))
    (turn : ∀ i x, xs[i.val]? = some x →
      (P x ∧ body i = .ok (.done (some i))) ∨ (¬ P x ∧ ∃ j, body i = .ok (.cont j) ∧ j.val = i.val + 1)) :
    ∃ o, loop body ⟨0, by decide⟩ = .ok o ∧ Position P xs o := by
  have walk : ⦃⌜True⌝⦄ loop body ⟨0, by decide⟩ ⦃⇓ o => ⌜Position P xs o⌝⦄ := by
    refine loop_total (σ := Std.Usize) (fun i => i.val ≤ xs.length ∧ ∀ y ∈ xs.take i.val, ¬ P y)
      (fun i => xs.length - i.val) (Position P xs) ?_ _ ⟨Nat.zero_le _, by simp⟩ (by simp [LoopBound.steps]; omega)
    rintro i ⟨le, before⟩
    refine total_iff.mpr fun _ => ?_
    by_cases full : xs.length ≤ i.val
    · refine ⟨_, last i full, ?_⟩
      rw [List.take_of_length_le full] at before
      exact before
    have here := List.getElem?_eq_getElem (Nat.lt_of_not_le full)
    generalize xs[i.val]'(Nat.lt_of_not_le full) = x at here
    rcases turn i x here with ⟨yes, run⟩ | ⟨no, j, run, next⟩
    · exact ⟨_, run, x, here, yes, before⟩
    · refine ⟨_, run, ⟨by omega, fun y m => ?_⟩, by omega⟩
      rw [next, List.take_add_one, here] at m
      rcases List.mem_append.mp m with m | m
      · exact before y m
      · rw [show y = x by simpa using m]; exact no
  exact total walk trivial

private theorem slice_known {α : Type} {v : Slice α} {i : Std.Usize} {x : α} (at_ : v.val[i.val]? = some x) :
    Slice.index_usize v i = .ok x := by
  obtain ⟨y, run, got⟩ := total (slice_index_spec v i) (List.getElem?_eq_some_iff.mp at_).1
  have got : v.val[i.val]? = some y := got
  rw [at_] at got; cases got; exact run

private theorem slice_inside {α : Type} (v : Slice α) (i : Std.Usize) : i < v.len ↔ i.val < v.val.length := by
  rw [← slen v]; exact Iff.rfl

theorem find_key_set_exact (sets : Slice context.KeySet) (id : Std.I32) :
    ∃ o, context.find_key_set sets id = .ok o ∧ Position (fun s : context.KeySet => s.id = id) sets.val o := by
  refine position _ sets.val _ sets.bound (fun i full => ?_) fun i s here => ?_
  · have : ¬ i < sets.len := mt (slice_inside sets i).mp (by omega)
    simp only [context.find_key_set_loop.body, this, ite_false]
  have li := (List.getElem?_eq_some_iff.mp here).1
  have lt : i < sets.len := (slice_inside sets i).mpr li
  simp only [context.find_key_set_loop.body, lt, ite_true, slice_known here, bind_ok]
  by_cases same : s.id = id
  · exact .inl ⟨same, by simp only [same, ite_true]⟩
  · obtain ⟨j, rj, ej⟩ := total (add_spec i ⟨1, by decide⟩) (by have := sets.bound; show i.val + 1 < _; omega)
    exact .inr ⟨same, j, by simp only [same, ite_false, rj, bind_ok], ej⟩

/-! ## The same claims in another table -/

/-- `b` states what `a` states, for the same set of keys. -/
def Moved (frm into : List context.KeySet) (a b : context.Group) : Prop :=
  shape b = shape a ∧ ∃ s ∈ frm, s.id = a.key_set ∧ ∃ t ∈ into, t.id = b.key_set ∧ t.keys = s.keys

theorem Moved.grow {frm into into' a b} (h : Moved frm into a b) (more : ∀ s ∈ into, s ∈ into') : Moved frm into' a b := by
  obtain ⟨same, s, ms, es, t, mt, rest⟩ := h
  exact ⟨same, s, ms, es, t, more t mt, rest⟩

theorem renumber_exact (claims : Slice context.Group) (frm : Slice context.KeySet) (into : alloc.vec.Vec context.KeySet)
    (table : Table into.val) (sorted : ∀ s ∈ frm.val, s.keys.val.Pairwise (Lt text) ∧ s.keys.val ≠ [])
    (listed : ∀ g ∈ claims.val, ∃ s ∈ frm.val, s.id = g.key_set)
    (room : into.val.length + claims.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out after, context.renumber claims frm into = .ok (out, after) ∧
      List.Forall₂ (Moved frm.val after.val) claims.val out.val ∧ Table after.val ∧ into.val <+: after.val ∧
      after.val.length ≤ into.val.length + claims.val.length ∧
      ∀ s ∈ after.val, s ∈ into.val ∨ (∃ g ∈ out.val, g.key_set = s.id) ∧ ∃ f ∈ frm.val, f.keys = s.keys := by
  let Good (pre : List context.Group) (after : alloc.vec.Vec context.KeySet) (out : alloc.vec.Vec context.Group) : Prop :=
    List.Forall₂ (Moved frm.val after.val) pre out.val ∧ Table after.val ∧ into.val <+: after.val ∧
      after.val.length ≤ into.val.length + pre.length ∧
      ∀ s ∈ after.val, s ∈ into.val ∨ (∃ g ∈ out.val, g.key_set = s.id) ∧ ∃ f ∈ frm.val, f.keys = s.keys
  have walk : ⦃⌜True⌝⦄ context.renumber_loop ⟨claims.val⟩ frm into (alloc.vec.Vec.new context.Group)
      ⦃⇓ r => ⌜Good claims.val r.2 r.1⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter context.Group × alloc.vec.Vec context.KeySet × alloc.vec.Vec context.Group)
      (fun s => ∃ pre, claims.val = pre ++ s.1.remaining ∧ Good pre s.2.1 s.2.2) (fun s => s.1.remaining.length)
      (fun r : alloc.vec.Vec context.Group × alloc.vec.Vec context.KeySet => Good claims.val r.2 r.1) ?_ _
      ⟨[], rfl, .nil, table, List.prefix_rfl, Nat.le_refl _, fun s m => .inl m⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, sets, out⟩ ⟨pre, split, each, tab, ext, few, used⟩
    dsimp only at split each tab ext few used
    refine total_iff.mpr fun _ => ?_
    unfold context.renumber_loop.body
    cases rest with
    | nil =>
      simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
      rw [List.append_nil] at split
      exact ⟨_, rfl, split ▸ ⟨each, tab, ext, few, used⟩⟩
    | cons g rest =>
      have len := congrArg List.length split
      simp only [List.length_append, List.length_cons] at len
      obtain ⟨o, look, place⟩ := find_key_set_exact frm g.key_set
      obtain ⟨s, ms, es⟩ := listed g (by rw [split]; simp)
      cases o with
      | none => exact absurd es (place s ms)
      | some i =>
        obtain ⟨s, here, es, _⟩ := place
        have ms := List.mem_of_getElem? here
        obtain ⟨id, after, run, tab', ⟨t, mt, et, kt⟩, grew⟩ := key_set_id_exact sets s.keys tab (sorted s ms).1 (sorted s ms).2 (by omega)
        have count := each.length_eq
        obtain ⟨out', push, eo⟩ := total (push_spec out {g with key_set := id}) (by omega)
        have more : sets.val <+: after.val := by
          rcases grew with rfl | ⟨x, e, _⟩
          · exact List.prefix_rfl
          · exact e ▸ List.prefix_append _ _
        simp only [core.slice.iter.IteratorSliceIter.next_cons, look, slice_known here, alloc.vec.Vec.deref_eq, run, scopeClone,
          holesClone, push, bind_ok]
        refine ⟨_, rfl, ⟨pre ++ [g], by simp [split], ?_, tab', ext.trans more, ?_, fun x m => ?_⟩, by simp⟩
        · show List.Forall₂ _ _ out'.val
          rw [eo]
          exact List.rel_append (each.imp fun _ _ h => h.grow fun _ m => more.subset m) (.cons ⟨rfl, s, ms, es, t, mt, et, kt⟩ .nil)
        · show after.val.length ≤ _
          rw [List.length_append, List.length_singleton]
          rcases grew with rfl | ⟨x, e, _⟩
          · omega
          · rw [e]; simp; omega
        · show _ ∨ (∃ g ∈ out'.val, _) ∧ _
          rw [eo]
          have old (m : x ∈ sets.val) : x ∈ into.val ∨ (∃ h ∈ out.val ++ [{g with key_set := id}], h.key_set = x.id) ∧
              ∃ f ∈ frm.val, f.keys = x.keys :=
            (used x m).imp_right fun ⟨⟨c, mc, e⟩, kept⟩ => ⟨⟨c, List.mem_append_left _ mc, e⟩, kept⟩
          rcases grew with rfl | ⟨y, e, ey⟩
          · exact old m
          · rw [show after.val = sets.val ++ [y] from e] at m
            rcases List.mem_append.mp m with m | m
            · exact old m
            · rw [List.mem_singleton.mp m]
              exact .inr ⟨⟨_, List.mem_append_right _ List.mem_cons_self, ey.1.symm⟩, s, ms, ey.2.symm⟩
  obtain ⟨⟨out, after⟩, run, law⟩ := total walk trivial
  exact ⟨out, after, run, law⟩

/-- A context means the same over either table. -/
theorem renumbered {catalog rules boundaries anchor profile budget} {sets after : List context.KeySet} {c : context.Context}
    (d : Described catalog rules boundaries anchor profile budget sets c) (table : Table sets) (short : sets.length < 2 ^ 31)
    {claims : alloc.vec.Vec context.Group} (each : List.Forall₂ (Moved sets after) c.claims.val claims.val)
    (requested : alloc.vec.Vec name.Name) :
    Described catalog rules boundaries anchor profile budget after ⟨c.anchor, requested, claims, c.descendants_omitted⟩ := by
  have shapes : claims.val.map shape = c.claims.val.map shape := by
    generalize c.claims.val = a at each
    generalize claims.val = b at each
    induction each with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, h.1, ih]
  refine ⟨d.here, d.omitted, shapes ▸ d.once, fun g m => ?_, fun k f h => ?_⟩
  · obtain ⟨a, ma, same, s, ms, es, t, mt, et, kt⟩ : ∃ a ∈ c.claims.val, Moved sets after a g := by
      generalize c.claims.val = xs at each
      generalize claims.val = ys at each m
      induction each with
      | nil => exact absurd m List.not_mem_nil
      | cons h _ ih =>
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨_, List.mem_cons_self, h⟩
        · obtain ⟨a, ma, h⟩ := ih m
          exact ⟨a, List.mem_cons_of_mem _ ma, h⟩
    obtain ⟨s', ms', es', keys⟩ := d.keys a ma
    have : s' = s := table.named short ms' ms (es'.trans es.symm)
    subst this
    exact ⟨t, mt, et, fun k => by rw [kt, same]; exact keys k⟩
  · obtain ⟨g, m, e⟩ := d.all k f h
    obtain ⟨g', m', e'⟩ := List.mem_map.mp (shapes ▸ List.mem_map_of_mem (f := shape) m)
    exact ⟨g', m', e'.trans e⟩

/-! ## The proof that settles an anchor -/

/-- A stored proof for this basis and anchor whose deadline has not passed. -/
def Settles (basis : Str) (anchor : name.Name) (now : freshness.Timestamp) (p : server.cache.SharedProof) : Prop :=
  p.basis = basis ∧ p.anchor.path = anchor.path ∧ EarlierInstant now p.expires

/-- An empty basis settles nothing. Otherwise the first proof that fits does. -/
theorem find_exact (proofs : Slice server.cache.SharedProof) (basis : Str) (anchor : name.Name) (now : freshness.Timestamp) :
    ∃ o, server.cache.find proofs basis anchor now = .ok o ∧
      Position (fun p => basis.bytes.val ≠ [] ∧ Settles basis anchor now p) proofs.val o := by
  unfold server.cache.find
  rw [textIsEmpty]
  by_cases none_ : basis.bytes.val = []
  · exact ⟨none, by simp only [none_, decide_true, bind_ok, ite_true], fun p _ h => h.1 none_⟩
  simp only [none_, decide_false, bind_ok, Bool.false_eq_true, ite_false]
  refine position _ proofs.val _ proofs.bound (fun i full => ?_) fun i p here => ?_
  · have : ¬ i < proofs.len := mt (slice_inside proofs i).mp (by omega)
    simp only [server.cache.find_loop.body, this, ite_false]
  have li := (List.getElem?_eq_some_iff.mp here).1
  have lt : i < proofs.len := (slice_inside proofs i).mpr li
  obtain ⟨j, rj, ej⟩ := total (add_spec i ⟨1, by decide⟩) (by have := proofs.bound; show i.val + 1 < _; omega)
  have first : alloc.string.String.eq p.basis basis = .ok (decide (p.basis = basis)) := textEquality _ _
  simp only [server.cache.find_loop.body, lt, ite_true, slice_known here, first, nameEquality, rj, bind_ok]
  by_cases a : p.basis = basis
  case neg => exact .inr ⟨fun h => a h.2.1, j, by simp only [a, decide_false, Bool.false_eq_true, ite_false], ej⟩
  by_cases b : p.anchor.path = anchor.path
  case neg => exact .inr ⟨fun h => b h.2.2.1, j, by simp only [a, b, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false], ej⟩
  obtain ⟨late, run, law⟩ := is_expired_at_iff p.expires now
  simp only [a, b, decide_true, ite_true, run, bind_ok]
  cases late with
  | true => exact .inr ⟨fun h => law.mp rfl h.2.2.2, j, by simp only [ite_true], ej⟩
  | false => exact .inl ⟨⟨none_, a, b, Classical.not_not.mp (mt law.mpr Bool.false_ne_true)⟩, by simp only [Bool.false_eq_true, ite_false]⟩

/-- The proof that stands in for a projection at this anchor. -/
def Stands (basis : Str) (proofs : List server.cache.SharedProof) (now : freshness.Timestamp) (anchor : name.Name) :
    server.cache.SharedProof → Prop :=
  Scan.First (fun p => basis.bytes.val ≠ [] ∧ Settles basis anchor now p) proofs

theorem stands_exact (proofs : Slice server.cache.SharedProof) (basis : Str) (anchor : name.Name) (now : freshness.Timestamp) :
    ∃ o, server.cache.find proofs basis anchor now = .ok o ∧ match o with
      | some i => ∃ p, Slice.index_usize proofs i = .ok p ∧ Stands basis proofs.val now anchor p
      | none => ∀ p, ¬ Stands basis proofs.val now anchor p := by
  obtain ⟨o, run, place⟩ := find_exact proofs basis anchor now
  refine ⟨o, run, ?_⟩
  cases o with
  | none => exact fun p h => place p h.mem h.1
  | some i =>
    obtain ⟨p, here, fits, before⟩ := place
    obtain ⟨li, eq⟩ := List.getElem?_eq_some_iff.mp here
    exact ⟨p, slice_known here, fits, proofs.val.take i.val, proofs.val.drop (i.val + 1),
      by rw [← eq, List.getElem_cons_drop, List.take_append_drop], before⟩

/-- A reply lives as long as its own deadline and that of each proof it uses. -/
def Shortened (basis : Str) (proofs : List server.cache.SharedProof) (now : freshness.Timestamp) (anchors : List name.Name)
    (own last : freshness.Timestamp) : Prop :=
  ∀ t, EarlierInstant t last ↔
    EarlierInstant t own ∧ ∀ a ∈ anchors, ∀ p, Stands basis proofs now a p → EarlierInstant t p.expires

/-- The places of the contexts that no proof settles, in order. -/
def Computed (basis : Str) (proofs : List server.cache.SharedProof) (now : freshness.Timestamp) (anchors : List name.Name)
    (places : List Std.Usize) : Prop :=
  places.Pairwise (·.val < ·.val) ∧
    ∀ i : Std.Usize, i ∈ places ↔ ∃ a, anchors[i.val]? = some a ∧ ∀ p, ¬ Stands basis proofs now a p

section
variable {basis : Str} {proofs : List server.cache.SharedProof} {now own last last' : freshness.Timestamp}
  {anchors : List name.Name} {a : name.Name} {p : server.cache.SharedProof} {places : List Std.Usize}

theorem Shortened.nil : Shortened basis proofs now [] own own := fun t => by simp

theorem Shortened.fresh (h : Shortened basis proofs now anchors own last) (no : ∀ p, ¬ Stands basis proofs now a p) :
    Shortened basis proofs now (anchors ++ [a]) own last := fun t => by
  rw [h t]
  refine and_congr_right fun _ => ⟨fun g x m q st => ?_, fun g x m q st => g x (List.mem_append_left _ m) q st⟩
  rcases List.mem_append.mp m with m | m
  · exact g x m q st
  · exact absurd (List.mem_singleton.mp m ▸ st) (no q)

theorem Shortened.reuse (h : Shortened basis proofs now anchors own last) (st : Stands basis proofs now a p)
    (run : freshness.Timestamp.earlier last p.expires = .ok last') : Shortened basis proofs now (anchors ++ [a]) own last' := fun t => by
  rw [earlier_live run t, h t, and_assoc]
  refine and_congr_right fun _ => ⟨fun ⟨g, live⟩ x m q sq => ?_, fun g => ⟨fun x m q sq => g x (List.mem_append_left _ m) q sq,
    g a (List.mem_append_right _ List.mem_cons_self) p st⟩⟩
  rcases List.mem_append.mp m with m | m
  · exact g x m q sq
  · rw [List.mem_singleton.mp m] at sq
    exact st.unique sq ▸ live

theorem Computed.nil : Computed basis proofs now [] [] := ⟨.nil, fun i => by simp⟩

private theorem Computed.inside (h : Computed basis proofs now anchors places) {i : Std.Usize} (m : i ∈ places) : i.val < anchors.length := by
  obtain ⟨_, here, _⟩ := (h.2 i).mp m
  exact (List.getElem?_eq_some_iff.mp here).1

private theorem last_place {x : name.Name} {i : Nat} :
    (anchors ++ [a])[i]? = some x ↔ anchors[i]? = some x ∨ i = anchors.length ∧ a = x := by
  rw [List.getElem?_append]
  by_cases l : i < anchors.length
  · simp only [l, ite_true]
    exact ⟨.inl, fun h => h.elim id fun h => absurd h.1 (by omega)⟩
  · simp only [l, ite_false, List.getElem?_eq_none (Nat.le_of_not_lt l), reduceCtorEq, false_or]
    rw [List.getElem?_singleton]
    by_cases e : i = anchors.length
    · simp [e]
    · have : i - anchors.length ≠ 0 := by omega
      simp [e, this]

theorem Computed.reuse (h : Computed basis proofs now anchors places) (st : Stands basis proofs now a p) :
    Computed basis proofs now (anchors ++ [a]) places := by
  refine ⟨h.1, fun i => (h.2 i).trans ⟨fun ⟨x, here, no⟩ => ⟨x, last_place.mpr (.inl here), no⟩, fun ⟨x, here, no⟩ => ?_⟩⟩
  rcases last_place.mp here with here | ⟨_, rfl⟩
  · exact ⟨x, here, no⟩
  · exact absurd st (no p)

theorem Computed.fresh (h : Computed basis proofs now anchors places) (no : ∀ p, ¬ Stands basis proofs now a p) {i : Std.Usize}
    (end_ : i.val = anchors.length) : Computed basis proofs now (anchors ++ [a]) (places ++ [i]) := by
  refine ⟨List.pairwise_append.mpr ⟨h.1, List.pairwise_singleton _ _, fun x m y my => ?_⟩, fun j => ?_⟩
  · rw [List.mem_singleton.mp my, end_]; exact h.inside m
  · rw [List.mem_append, List.mem_singleton, h.2 j]
    refine ⟨fun g => ?_, fun ⟨x, here, no'⟩ => ?_⟩
    · rcases g with ⟨x, here, no'⟩ | rfl
      · exact ⟨x, last_place.mpr (.inl here), no'⟩
      · exact ⟨a, last_place.mpr (.inr ⟨end_, rfl⟩), no⟩
    · rcases last_place.mp here with here | ⟨e, _⟩
      · exact .inl ⟨x, here, no'⟩
      · exact .inr (UScalar.val_inj (e.trans end_.symm))
end

/-- Without a basis nothing is reused. -/
theorem stands_basis {basis proofs now anchor p} (h : Stands basis proofs now anchor p) : basis.bytes.val ≠ [] := h.1.1

/-- An instant is known by what comes before it. -/
theorem same_instant {a b : freshness.Timestamp} (h : ∀ t, EarlierInstant t a ↔ EarlierInstant t b) : a = b := by
  have x := h a
  have y := h b
  unfold EarlierInstant at x y
  have secs : a.seconds.val = b.seconds.val := by omega
  have nanos : a.nanos.val = b.nanos.val := by omega
  cases a; cases b
  cases IScalar.val_inj secs; cases UScalar.val_inj nanos; rfl

theorem Shortened.source {basis proofs now anchors own last} (h : Shortened basis proofs now anchors own last) :
    last = own ∨ ∃ a ∈ anchors, ∃ p, Stands basis proofs now a p ∧ last = p.expires := by
  have still : ¬ EarlierInstant last last := by unfold EarlierInstant; omega
  have order {t x : freshness.Timestamp} (a : EarlierInstant t x) (b : ¬ EarlierInstant last x) : EarlierInstant t last := by
    unfold EarlierInstant at a b ⊢; omega
  rw [h last] at still
  by_cases before : EarlierInstant last own
  · right
    have : ∃ a ∈ anchors, ∃ p, Stands basis proofs now a p ∧ ¬ EarlierInstant last p.expires :=
      Classical.byContradiction fun none_ => still ⟨before, fun a m p st => Classical.byContradiction fun no => none_ ⟨a, m, p, st, no⟩⟩
    obtain ⟨a, m, p, st, no⟩ := this
    exact ⟨a, m, p, st, same_instant fun t => ⟨fun e => ((h t).mp e).2 a m p st, fun e => order e no⟩⟩
  · exact .inl (same_instant fun t => ⟨fun e => ((h t).mp e).1, fun e => order e before⟩)

#print axioms renumber_exact
#print axioms renumbered
#print axioms stands_exact
end AuthzProof.ContextReuse
