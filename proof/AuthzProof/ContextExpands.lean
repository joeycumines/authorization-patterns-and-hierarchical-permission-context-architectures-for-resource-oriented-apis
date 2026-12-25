module
public import AuthzProof.ClientTruth
public import AuthzProof.ProjectionMeaning
public import AuthzProof.RuleSites

/-! §§3.6, 4.1, 4.4. **A client never discards a context its server built.** The client drops a context whole when one
    claim is out of place or two claims disagree, so an answer is only as useful as this: every context in it expands,
    into every claim it makes, on a client that holds the same descriptors. The one spelling a client may still turn
    away is a requested anchor that is no resource name itself; a client's own query never sends one. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextExpands
open Hierarchy ContextLaws ContextProjectionGeometry ProjectionCells ProjectionClaims ProjectionContext ProjectionGroups
open ProjectionMeaning ClientExpand Client RuleSites Grants NameOrder

/-! ## A name for every path -/

theorem short_label {x : Path} {l} (m : l ∈ x) (b : BoundedPath x) : l.length ≤ 65536 := by
  have : l.length ≤ (x.map List.length).sum := by
    clear b
    induction x with
    | nil => simp at m
    | cons a x ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := ih m; omega
  have := b.2; unfold PathBytes at this; omega

theorem path_name {x : Path} (b : BoundedPath x) : ∃ n : name.Name, Region.namePath n = x := by
  have big : 65536 < UScalarTy.Usize.size := by decide
  let segs : List Str := x.pmap (fun l (h : l.length ≤ 65536) => (⟨⟨l, by omega⟩⟩ : Str)) fun _ m => short_label m b
  refine ⟨⟨⟨⟨[], by decide⟩⟩, ⟨segs, by have := b.1; simp only [segs, List.length_pmap]; omega⟩⟩, ?_⟩
  simp only [Region.namePath, segs, List.map_pmap]
  exact (List.pmap_eq_map (f := id) ..).trans (List.map_id _)

/-! ## One group -/

section
variable {cat : descriptor.Catalog} {rules : List policy.Rule} {boundaries : Slice policy.document.Boundary}
  {anchor : name.Name} {profile : context.Profile} {budget : Option Std.Usize}

/-- Wherever a cell of an exposed key starts, there is a place the key can bind. -/
theorem start_seated (distinct : (cat.keys.val.map (·.permission.key)).Nodup) (seated : ∀ r ∈ rules, Seated cat r)
    (local_ : LocalAnchor cat anchor) {k : descriptor.Key} (mk : k ∈ cat.keys.val) (reach : ReachKey k anchor) {n}
    (h : Starts rules k.permission.key anchor n) : LocalAnchor cat n ∧ ReachKey k n := by
  rcases h with rfl | ⟨_, r, m, has, rfl⟩
  · exact ⟨local_, reach⟩
  · obtain ⟨k', mk', same, there⟩ := (seated r m).keys _ has
    exact ⟨(seated r m).site, List.inj_on_of_nodup_map distinct mk' mk same ▸ there⟩

theorem tag_placed {n t} (tag : Tag cat n t) (local_ : LocalAnchor cat n) : Placed cat t := by
  cases t with
  | Root => exact trivial
  | Collection m => obtain ⟨rfl, _, h⟩ := tag; exact h
  | Resource m => obtain ⟨rfl, ne, _⟩ := tag; exact local_.resolve_left ne

theorem reach_fits {k : descriptor.Key} {n} (h : ReachKey k n) : ClientExpand.Fits k n := by
  obtain ⟨p, m, r⟩ := h; exact ⟨p, m, r.2.2.1⟩

variable (distinct : (cat.keys.val.map (·.permission.key)).Nodup) (seated : ∀ r ∈ rules, Seated cat r)
  (local_ : LocalAnchor cat anchor) (ca : Canonical anchor) (canon : ∀ r ∈ rules, Canonical r.scope)
include distinct seated local_ ca canon

/-- **A group the server listed is one the client may believe.** -/
theorem listed_sound {g : context.Group} {keys : List Str} (some_ : keys ≠ [])
    (told : ∀ k, k ∈ keys → ProjectionContext.Told cat rules boundaries anchor profile budget cat.keys.val k (shape g)) :
    ClientExpand.Sound cat profile anchor g keys := by
  -- What one key of the group says of it.
  have each : ∀ key ∈ keys, ∃ k ∈ cat.keys.val, k.permission.key = key ∧ Covers anchor (ScopeName g.scope) ∧
      (profile = .GrantShaped → g.kind = .Allow ∧ g.holes.val = []) ∧
      Placed cat g.scope ∧ ReachKey k (ScopeName g.scope) ∧
      ∀ h ∈ g.holes.val, Beneath (ScopeName g.scope) (ScopeName h) ∧ Placed cat h ∧ ReachKey k (ScopeName h) := by
    intro key m
    obtain ⟨k, mk, rfl, open_, _, ⟨kind, scope, holes⟩, claimed, tag, ek, eh⟩ := told key m
    dsimp only [shape] at tag ek eh
    have named : ScopeName g.scope = scope := ClientTruth.tag_name (claimed.1.canonical ca canon) tag
    have at_ := start_seated distinct seated local_ mk open_.1 claimed.1
    refine ⟨k, mk, rfl, named ▸ ClientTruth.starts_within claimed.1, fun e => ?_, tag_placed tag at_.1, named ▸ at_.2, fun h mh => ?_⟩
    · subst e; exact ⟨ek.trans claimed.2.2.2.1, eh ▸ claimed.2.2.2.2.1⟩
    · rw [eh] at mh
      cases profile with
      | GrantShaped => rw [claimed.2.2.2.2.1] at mh; exact absurd mh List.not_mem_nil
      | ScopedClaims =>
        obtain ⟨n, turn, th⟩ := (claimed.2.2.2.2.2 h).mp mh
        have hn : ScopeName h = n := ClientTruth.tag_name (turn.1.canonical ca canon) th
        have there := start_seated distinct seated local_ mk open_.1 turn.1
        rw [named, hn]
        exact ⟨⟨turn.2.1.2, turn.2.1.1⟩, tag_placed th there.1, there.2⟩
  obtain ⟨first, m⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨_, _, _, below, plain, placed, _, holes⟩ := each first m
  refine ⟨below, plain, fun h mh => (holes h mh).1, fun _ => ⟨placed, fun h mh => (holes h mh).2.1⟩, fun key mk e he => ?_⟩
  obtain ⟨k, mem, same, _, _, _, reach, deep⟩ := each key mk
  obtain rfl := List.inj_on_of_nodup_map distinct he.mem mem (he.1.trans same.symm)
  exact ⟨reach_fits reach, fun h mh => reach_fits (deep h mh).2.2⟩

omit distinct seated local_ in
/-- **Two listed groups never disagree**: no name lies in both regions of one key. -/
theorem listed_apart (distinct : (cat.keys.val.map (·.permission.key)).Nodup) {a b : context.Group} {key : Str}
    (ta : ProjectionContext.Told cat rules boundaries anchor profile budget cat.keys.val key (shape a))
    (tb : ProjectionContext.Told cat rules boundaries anchor profile budget cat.keys.val key (shape b)) :
    ¬ Clash cat ⟨key, a.kind, RegionOf a⟩ ⟨key, b.kind, RegionOf b⟩ := by
  rintro ⟨_, differ, e, _, p, _, x, _, bounded, ia, ib⟩
  obtain ⟨ka, ma, na, _, _, ca', claimA, tagA, kindA, holesA⟩ := ta
  obtain ⟨kb, mb, nb, _, _, cb', claimB, tagB, kindB, holesB⟩ := tb
  obtain rfl := List.inj_on_of_nodup_map distinct ma mb (na.trans nb.symm)
  obtain ⟨n, rfl⟩ := path_name bounded
  have within {g : context.Group} {c : Claim} (claimed : Claimed rules key anchor cat ka profile c) (tag : Tag cat c.2.1 (shape g).1)
      (holes : (shape g).2.2 = c.2.2) (i : Inside (RegionOf g) (Region.namePath n)) : ProjectionMeaning.Region c n := by
    have named : ScopeName g.scope = c.2.1 := ClientTruth.tag_name (claimed.1.canonical ca canon) tag
    have holes : g.holes = c.2.2 := holes
    refine ⟨named ▸ name_path_mono.mpr i.1, fun h m cov => ?_⟩
    rw [← holes] at m
    exact i.2 h m (name_path_mono.mp cov)
  have same := claims_apart ca canon claimA claimB (within claimA tagA holesA ia) (within claimB tagB holesB ib)
  exact differ (kindA.trans ((congrArg (·.1) same).trans kindB.symm))

end

/-! ## The whole context -/

theorem choose_all {α β : Type} {R : α → β → Prop} {xs : List α} (h : ∀ x ∈ xs, ∃ y, R x y) : ∃ ys, List.Forall₂ R xs ys := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨y, one⟩ := h x List.mem_cons_self
    obtain ⟨ys, rest⟩ := ih fun x m => h x (List.mem_cons_of_mem _ m)
    exact ⟨y :: ys, .cons one rest⟩

theorem first_of {α : Type} {P : α → Prop} {xs : List α} (h : ∃ x ∈ xs, P x) : ∃ x, Scan.First P xs x := by
  classical
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases p : P x
    · exact ⟨x, Scan.First.cons.mpr (.inl ⟨rfl, p⟩)⟩
    · obtain ⟨y, m, py⟩ := h
      obtain ⟨z, f⟩ := ih ⟨y, (List.mem_cons.mp m).resolve_left (fun e => p (e ▸ py)), py⟩
      exact ⟨z, Scan.First.cons.mpr (.inr ⟨p, f⟩)⟩

/-- Distinct things that each hold a place in a list, no two the same one, are no more than its places. -/
theorem count_places {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (once : xs.Nodup) (some_ : ∀ x ∈ xs, ∃ y ∈ ys, R x y)
    (one : ∀ a ∈ xs, ∀ b ∈ xs, ∀ y, R a y → R b y → a = b) : xs.length ≤ ys.length := by
  classical
  let f : α → Option β := fun x => if h : ∃ y ∈ ys, R x y then some h.choose else none
  have at_ {x} (m : x ∈ xs) : ∃ y, f x = some y ∧ y ∈ ys ∧ R x y := by
    have h := some_ x m
    exact ⟨h.choose, by simp only [f, dite_eq_left h], h.choose_spec⟩
  have nd : (xs.map f).Nodup := once.map_on fun a ma b mb e => by
    obtain ⟨y, ea, _, ra⟩ := at_ ma
    obtain ⟨z, eb, _, rb⟩ := at_ mb
    rw [ea, eb] at e
    exact one a ma b mb y ra (Option.some.inj e ▸ rb)
  have sub : xs.map f ⊆ ys.map some := by
    intro o m
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
    obtain ⟨y, e, my, _⟩ := at_ mx
    exact List.mem_map.mpr ⟨y, my, e.symm⟩
  simpa using (nd.subperm sub).length_le

/-- Each key of each group, with what tells the group apart. -/
def Spread (gs : List context.Group) (ss : List context.KeySet) : List (ProjectionGroups.Form × Str) :=
  (List.zipWith (fun g (s : context.KeySet) => s.keys.val.map fun k => (shape g, k)) gs ss).flatten

theorem spread {R : context.Group → context.KeySet → Prop} {gs ss} (each : List.Forall₂ R gs ss) (keys : ∀ g s, R g s → s.keys.val.Nodup)
    (once : (gs.map shape).Nodup) : (Spread gs ss).Nodup ∧ (Spread gs ss).length = (ss.map (·.keys.val.length)).sum ∧
      ∀ x ∈ Spread gs ss, ∃ g ∈ gs, ∃ s, R g s ∧ x.1 = shape g ∧ x.2 ∈ s.keys.val := by
  induction each with
  | nil => simp [Spread]
  | @cons g s gs ss one _ ih =>
    obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
    obtain ⟨nd, len, from_⟩ := ih once
    simp only [Spread, List.zipWith_cons_cons, List.flatten_cons] at nd len from_ ⊢
    refine ⟨List.nodup_append.mpr ⟨(keys g s one).map_on fun a _ b _ e => (Prod.mk.inj e).2, nd, fun a ma b mb e => ?_⟩, ?_, fun x m => ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ma
      obtain ⟨g', mg, _, _, same, _⟩ := from_ b mb
      exact fresh (List.mem_map.mpr ⟨g', mg, (same.symm.trans (congrArg (·.1) e.symm))⟩)
    · simp only [List.length_append, List.length_map, List.map_cons, List.sum_cons, len]
    · rcases List.mem_append.mp m with m | m
      · obtain ⟨k, mk, rfl⟩ := List.mem_map.mp m
        exact ⟨g, List.mem_cons_self, s, one, rfl, mk⟩
      · obtain ⟨g', mg, rest⟩ := from_ x m
        exact ⟨g', List.mem_cons_of_mem _ mg, rest⟩

theorem told_few {cat : descriptor.Catalog} {R : context.Group → context.KeySet → Prop} {gs ss} (each : List.Forall₂ R gs ss) :
    (List.zipWith (fun g (s : context.KeySet) => ClientExpand.Told cat g (RegionOf g) s.keys.val) gs ss).flatten.length ≤
      (ss.map (·.keys.val.length)).sum := by
  induction each with
  | nil => simp
  | cons one rest ih =>
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add told_length ih

theorem told_origin {cat : descriptor.Catalog} {R : context.Group → context.KeySet → Prop} {gs ss} (each : List.Forall₂ R gs ss) :
    ∀ k ∈ (List.zipWith (fun g (s : context.KeySet) => ClientExpand.Told cat g (RegionOf g) s.keys.val) gs ss).flatten,
      ∃ g s, R g s ∧ k.key ∈ s.keys.val ∧ k = ⟨k.key, g.kind, RegionOf g⟩ := by
  induction each with
  | nil => simp
  | @cons g s gs ss one rest ih =>
    intro k m
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.mem_append] at m
    rcases m with m | m
    · unfold ClientExpand.Told at m
      obtain ⟨key, mk, rfl⟩ := List.mem_map.mp m
      exact ⟨g, s, one, (List.mem_filter.mp mk).1, rfl⟩
    · exact ih k m

/-- **A context as the server describes it expands**, whole, for a client with the server's descriptors. -/
theorem described_expands {cat : descriptor.Catalog} {rules : List policy.Rule} {boundaries : Slice policy.document.Boundary}
    {anchor : name.Name} {profile : context.Profile} {budget : Option Std.Usize} {sets : Slice context.KeySet} {c : context.Context}
    (distinct : (cat.keys.val.map (·.permission.key)).Nodup) (seated : ∀ r ∈ rules, Seated cat r)
    (local_ : LocalAnchor cat anchor) (ca : Canonical anchor) (canon : ∀ r ∈ rules, Canonical r.scope) (table : Table sets.val)
    (once : (sets.val.map (·.id)).Nodup) (room : cat.keys.val.length * (rules.length + 1) < UScalarTy.Usize.size - 1)
    (d : ProjectionContext.Described cat rules boundaries anchor profile budget sets.val c) :
    ∃ p, Expands cat sets profile c (some p) := by
  let T := ProjectionContext.Told cat rules boundaries anchor profile budget cat.keys.val
  -- The set each group names, and what its keys say.
  obtain ⟨chosen, each⟩ := choose_all (R := fun g s => (SetOf sets.val g s ∧ ClientExpand.Sound cat profile anchor g s.keys.val) ∧
      s.keys.val.Nodup ∧ ∀ k ∈ s.keys.val, T k (shape g)) (xs := c.claims.val) fun g m => by
    obtain ⟨s, ms, id_, told⟩ := d.keys g m
    obtain ⟨s', first⟩ := first_of (P := fun s => s.id = g.key_set) ⟨s, ms, id_⟩
    obtain rfl := List.inj_on_of_nodup_map once first.mem ms (first.1.trans id_.symm)
    obtain ⟨sorted, some_⟩ := table.sorted s' ms
    exact ⟨s', ⟨first, listed_sound distinct seated local_ ca canon some_ fun k mk => (told k).mp mk⟩,
      sorted.imp fun h e => by subst e; exact before_irrefl _ h, fun k mk => (told k).mp mk⟩
  -- No more claims than keys and places a cell can start.
  obtain ⟨pairs, size, origins⟩ := spread each (fun _ _ h => h.2.1) d.once
  have total : (chosen.map (·.keys.val.length)).sum ≤ cat.keys.val.length * (rules.length + 1) := by
    let places := cat.keys.val.flatMap fun k => (anchor :: rules.map (·.scope)).map fun n => (k, n)
    have count : places.length = cat.keys.val.length * (rules.length + 1) := by simp [places, List.length_flatMap]
    rw [← size, ← count]
    refine count_places (R := fun x (y : descriptor.Key × name.Name) => y.1.permission.key = x.2 ∧
      ∃ cl, Claimed rules y.1.permission.key anchor cat y.1 profile cl ∧ cl.2.1 = y.2 ∧ Shaped cat cl x.1) pairs ?_ ?_
    · rintro ⟨f, key⟩ m
      obtain ⟨g, _, s, one, rfl, mk⟩ := origins _ m
      obtain ⟨k, mem, rfl, _, _, cl, claimed, shaped⟩ := one.2.2 key mk
      refine ⟨(k, cl.2.1), List.mem_flatMap.mpr ⟨k, mem, List.mem_map.mpr ⟨cl.2.1, ?_, rfl⟩⟩, rfl, cl, claimed, rfl, shaped⟩
      rcases claimed.1 with e | ⟨_, r, mr, _, e⟩
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, mr, e⟩)
    · rintro a _ b _ y ⟨na, ca', ha, ea, ta, ka, la⟩ ⟨nb, cb', hb, eb, tb, kb, lb⟩
      obtain rfl := ha.unique hb (ea.trans eb.symm)
      exact Prod.ext (Prod.ext (Tag.unique ta tb) (Prod.ext (ka.trans kb.symm) (la.trans lb.symm))) (na.symm.trans nb)
  let claims := (List.zipWith (fun g (s : context.KeySet) => ClientExpand.Told cat g (RegionOf g) s.keys.val) c.claims.val chosen).flatten
  have few : claims.length ≤ (chosen.map (·.keys.val.length)).sum := told_few each
  have origin : ∀ k ∈ claims, ∃ g, T k.key (shape g) ∧ k = ⟨k.key, g.kind, RegionOf g⟩ := fun k m => by
    obtain ⟨g, s, one, mk, eq⟩ := told_origin each k m
    exact ⟨g, one.2.2 _ mk, eq⟩
  refine ⟨⟨c.anchor, ⟨claims, by omega⟩⟩, rfl, chosen, ?_, by unfold ClaimLimit; omega, rfl, ?_⟩
  · rw [d.here]; exact each.imp fun _ _ h => h.1
  · refine List.pairwise_of_forall_mem_list (l := claims) fun a ma b mb => ?_
    intro clash
    obtain ⟨g, tg, ea⟩ := origin a ma
    obtain ⟨g', tg', eb⟩ := origin b mb
    rw [ea, eb] at clash
    have same : a.key = b.key := clash.1
    rw [← same] at clash tg'
    exact listed_apart ca canon distinct tg tg' clash

/-- The claims of an expanded context are all of them: each known key of each group, over the group's region. -/
theorem expanded_all {cat : descriptor.Catalog} {sets : Slice context.KeySet} {profile : context.Profile} {c : context.Context} {p : client.Projected}
    (h : Expands cat sets profile c (some p)) {g : context.Group} (m : g ∈ c.claims.val) {s : context.KeySet} (named : SetOf sets.val g s)
    {key : Str} (mk : key ∈ s.keys.val) (known : Known cat key) : (⟨key, g.kind, RegionOf g⟩ : client.Claim) ∈ p.claims.val := by
  classical
  obtain ⟨_, chosen, each, few, eq, _⟩ := h
  rw [eq, List.nil_append]
  clear eq few
  generalize c.claims.val = gs at m each
  induction each with
  | nil => exact absurd m List.not_mem_nil
  | @cons g' s' gs ss one _ ih =>
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.mem_append]
    rcases List.mem_cons.mp m with rfl | m
    · obtain rfl := Scan.First.unique named one.1
      exact .inl (List.mem_map.mpr ⟨key, List.mem_filter.mpr ⟨mk, by simpa using known⟩, rfl⟩)
    · exact .inr (ih m)

/-! ## The whole answer -/

open ProjectionAnswer ProjectionAnchors ContextProjectionAnchors

/-- What a requested anchor comes to is the root or a resource, whatever aliases it went through. -/
theorem landed_local {cat : descriptor.Catalog} {aliases : Slice alias.Alias} {n m : name.Name} (asked : Admissible cat aliases n)
    (h : Lands cat aliases n (.Ok (some m))) : LocalAnchor cat m := by
  obtain ⟨r, resolved, out⟩ := h
  unfold AnchorOutcome at out
  split at out
  · cases out
  · split at out
    · next direct =>
      cases out
      rcases asked with root | res | ⟨r', resolved', yes⟩
      · exact .inl root
      · exact .inr res
      · rw [resolved'.unique resolved, direct] at yes; cases yes
    · exact .inr out.2

/-- What an answer computed from a caller's authority rests on. -/
structure Grounded (cat : descriptor.Catalog) (rules : List policy.Rule) (q : context.Query) : Prop where
  distinct : (cat.keys.val.map (·.permission.key)).Nodup
  seated : ∀ r ∈ rules, Seated cat r
  canon : ∀ r ∈ rules, Canonical r.scope
  room : q.anchors.val.length * (cat.keys.val.length * (rules.length + 1)) + 2 < UScalarTy.Usize.size

/-- **Every context of an answer expands** on a client with the same descriptors that asked for anchors its descriptors
    know, and with it every claim the server listed. -/
theorem answer_expands {cat : descriptor.Catalog} {rules : List policy.Rule} {q : context.Query} {snapshot : context.Snapshot} {etag subject : Str}
    {aliases : Slice alias.Alias} {mode : context.Projection} {boundaries : Slice policy.document.Boundary} {r : context.Response}
    (ground : Grounded cat rules q) (own : ∀ n ∈ q.anchors.val, LocalAnchor cat n) (once : (r.key_sets.val.map (·.id)).Nodup)
    (answer : Answers cat rules q snapshot etag subject aliases mode boundaries (.Ok r)) :
    ∀ raw ∈ r.contexts.val, ∃ p, ProjectsContext cat r.key_sets r.profile raw (some p) := by
  rcases answer with ⟨_, bad⟩ | ⟨asked, ⟨_, bad⟩ | ⟨_, ⟨_, _, bad⟩ | ⟨token, expires, _, _, reply⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  cases e : Budget mode with
  | none => rw [e] at reply; cases reply
  | some budget =>
  rw [e] at reply
  obtain ⟨pools, resolved, _, same, _, listed⟩ := reply
  intro raw m
  obtain ⟨pool, mp, described, requested⟩ := ProjectionServer.behind listed.each raw m
  obtain ⟨ca, _, some_, lands⟩ := resolved.2.2.2.1 pool mp
  obtain ⟨first, mf⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨sent, landed⟩ := (lands first).mp mf
  have local_ := landed_local (asked.2.2.2.1 first sent) landed
  have one : 0 < q.anchors.val.length := List.length_pos_of_ne_nil asked.2.1
  have room := ground.room
  have := Nat.le_mul_of_pos_left (cat.keys.val.length * (rules.length + 1)) one
  obtain ⟨p, expands⟩ := described_expands ground.distinct ground.seated local_ ca ground.canon listed.table once (by omega) described
  refine ⟨p, .inl ⟨⟨described.here ▸ local_, fun n mn => ?_⟩, same ▸ expands⟩⟩
  rw [requested] at mn
  exact own n ((lands n).mp mn).1

/-- What the client keeps of a list of contexts holds each context it can project. -/
theorem kept_all {project : context.Context → Option client.Projected → Prop} (one : ∀ raw a b, project raw a → project raw b → a = b)
    {raws xs} (h : ProjectedInOrder project raws xs) : ∀ raw ∈ raws, ∀ p, project raw (some p) → p ∈ xs := by
  induction h with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | kept got _ ih =>
    intro raw m p is
    rcases List.mem_cons.mp m with rfl | m
    · cases one _ _ _ got is; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih raw m p is)
  | dropped got _ ih =>
    intro raw m p is
    rcases List.mem_cons.mp m with rfl | m
    · cases one _ _ _ got is
    · exact ih raw m p is

theorem projects_unique {cat : descriptor.Catalog} {keys : Slice context.KeySet} {profile : context.Profile} {raw : context.Context} {a b}
    (ha : ProjectsContext cat keys profile raw a) (hb : ProjectsContext cat keys profile raw b) : a = b := by
  rcases ha with ⟨la, ha⟩ | ⟨na, ha⟩ <;> rcases hb with ⟨lb, hb⟩ | ⟨nb, hb⟩
  · exact Expands.unique ha hb
  · exact absurd la nb
  · exact absurd lb na
  · exact ha.trans hb.symm

#print axioms described_expands
#print axioms answer_expands
end AuthzProof.ContextExpands
