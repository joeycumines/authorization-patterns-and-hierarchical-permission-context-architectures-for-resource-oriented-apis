module
public import AuthzProof.AdviceEnforced
public import AuthzProof.ContextExpands

/-! §§1.4, 3.3, 4.4. **An informed client is not kept from what the caller may do.** Every other law of the
    client bounds what it may say, and a client that always deferred would keep them all. Here the last answer
    the client holds about each place of a call is live, comes from one snapshot and states the call's keys there;
    the rules behind it allow the call; and the client offers it. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.AdviceInformed
open Advice AdviceTruth AdviceOffer ClientTruth Hierarchy ClientExpand Client ContextLaws ContextWire
open ContextProjectionGeometry ProjectionCells ProjectionClaims ProjectionContext ProjectionGroups ProjectionMeaning NameOrder
open PlanNames (leading)

/-! ## What an answer states -/

/-- §§3.6, 3.7, 4.1. An answer at this anchor states what the rules say of the key at the place and beneath it: the key can be
    named there without giving away a private rule, its rules fit the server's budget, and in the Grant-Shaped
    profile, which has no exceptions, one scope over the place is allowed throughout. -/
structure States (b : Basis) (budget : Option Std.Usize) (profile : context.Profile) (anchor place : name.Name) (k : descriptor.Key) : Prop where
  over : Covers anchor place
  exposed : Exposed b.rules b.boundaries anchor k
  within : ¬ OverBudget b.rules k.permission.key anchor budget
  whole : profile = .GrantShaped → ∃ s, Starts b.rules k.permission.key anchor s ∧ Covers s place ∧
    ∀ n, Canonical n → Covers s n → CellVerdict b.rules k.permission.key n .Allow

/-- These claims hold an ALLOW of the key from at or above the place, and none of its holes is over an allowed name. -/
def Allows (rules : List policy.Rule) (key : Str) (place : name.Name) (claims : List client.Claim) : Prop :=
  ∃ c ∈ claims, c.key = key ∧ c.kind = .Allow ∧ Covers c.region.scope place ∧
    ∀ h ∈ c.region.holes.val, ∀ n, Covers h n → ¬ CellVerdict rules key n .Allow

/-- **What the server states, the client reads.** -/
theorem expanded_allows {cat : descriptor.Catalog} {b : Basis} {anchor : name.Name} {profile : context.Profile} {budget : Option Std.Usize}
    {sets : Slice context.KeySet} {raw : context.Context} {p : client.Projected} (canon : ∀ r ∈ b.rules, Canonical r.scope)
    (few : b.rules.length + 1 < UScalarTy.Usize.size) (ca : Canonical anchor) (once : (sets.val.map (·.id)).Nodup)
    (d : ProjectionContext.Described cat b.rules b.boundaries anchor profile budget sets.val raw) (read : Expands cat sets profile raw (some p))
    {k : descriptor.Key} (mk : k ∈ cat.keys.val) {place n : name.Name} (states : States b budget profile anchor place k)
    (here : CellVerdict b.rules k.permission.key place .Allow) (cn : Canonical n) (under : Covers place n) (target : Targets k n)
    (allowed : CellVerdict b.rules k.permission.key n .Allow) : Allows b.rules k.permission.key place p.claims.val := by
  obtain ⟨c, claimed, kind, over, holes⟩ := place_told (rules := ⟨b.rules, by omega⟩) (catalog := cat) (profile := profile) ca canon few states.over here cn
    under target allowed states.whole
  obtain ⟨tag, _, tagged⟩ := scope_kind_exact cat c.2.1
  obtain ⟨g, mg, shaped⟩ := d.all k.permission.key (tag, c.1, c.2.2) ⟨k, mk, rfl, states.exposed, states.within, c, claimed, tagged, rfl, rfl⟩
  obtain ⟨s, ms, id_, told⟩ := d.keys g mg
  obtain ⟨s', first⟩ := ContextExpands.first_of (P := fun s => s.id = g.key_set) ⟨s, ms, id_⟩
  obtain rfl := List.inj_on_of_nodup_map once first.mem ms (first.1.trans id_.symm)
  have has : k.permission.key ∈ s'.keys.val := (told _).mpr (shaped ▸ ⟨k, mk, rfl, states.exposed, states.within, c, claimed, tagged, rfl, rfl⟩)
  unfold shape at shaped
  obtain ⟨es, eks⟩ := Prod.mk.inj shaped
  obtain ⟨ek, eh⟩ := Prod.mk.inj eks
  have scope : ScopeName g.scope = c.2.1 := by rw [es]; exact tag_name (claimed.1.canonical ca canon) tagged
  refine ⟨_, ContextExpands.expanded_all read mg first has ⟨k, mk, rfl⟩, rfl, ek.trans kind, ?_, ?_⟩
  · show Covers (ScopeName g.scope) place
    rw [scope]; exact over
  · intro h mh
    obtain ⟨t, mt, rfl⟩ := List.mem_map.mp (show h ∈ g.holes.val.map ScopeName from mh)
    exact holes t (by rw [← eh]; exact mt)

/-- What the client keeps of an answer: one context at each anchor, each with every ALLOW the answer states. -/
structure Full (cat : descriptor.Catalog) (b : Basis) (budget : Option Std.Usize) (fr : client.Frame) : Prop where
  apart : (fr.contexts.val.map (·.anchor.path)).Nodup
  tells : ∀ p ∈ fr.contexts.val, ∀ k ∈ cat.keys.val, ∀ place n, States b budget fr.profile p.anchor place k →
    CellVerdict b.rules k.permission.key place .Allow → Canonical n → Covers place n → Targets k n →
    CellVerdict b.rules k.permission.key n .Allow → Allows b.rules k.permission.key place p.claims.val

theorem projected_paths {cat : descriptor.Catalog} {sets : Slice context.KeySet} {profile : context.Profile} {raws xs}
    (h : ProjectedInOrder (ProjectsContext cat sets profile) raws xs) : (xs.map (·.anchor.path)).Sublist (raws.map (·.anchor.path)) := by
  induction h with
  | nil => exact .slnil
  | kept one _ ih => rw [List.map_cons, List.map_cons, (believed one).1]; exact ih.cons_cons _
  | dropped _ _ ih => exact ih.cons _

open ProjectionAnswer ProjectionAnchors in
/-- **A frame loses nothing its answer states about the anchors it kept.** -/
theorem leaves_full {cat : descriptor.Catalog} {b : Basis} {q : context.Query} {aliases : Slice alias.Alias} {budget : Option Std.Usize}
    {pools : Vec Pool} {r : context.Response} {fr : client.Frame} (canon : ∀ x ∈ b.rules, Canonical x.scope) (few : b.rules.length + 1 < UScalarTy.Usize.size)
    (resolved : Resolves cat aliases q.anchors.val (.Ok pools))
    (listed : Listed cat b.rules b.boundaries r.profile budget pools.val r.contexts.val r.key_sets.val) (h : Leaves cat r fr) : Full cat b budget fr := by
  obtain ⟨_, profile, ⟨_, unique⟩, kept⟩ := h
  have paths : r.contexts.val.map (·.anchor.path) = pools.val.map (·.1.path) := by
    have each := listed.each
    generalize pools.val = gs at each
    generalize r.contexts.val = cs at each
    induction each with
    | nil => rfl
    | cons one _ ih => rw [List.map_cons, List.map_cons, ih, one.1.here]
  have once : (pools.val.map (·.1.path)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp (fun {a c} lt e => ?_) resolved.2.1
    have lt : Before (path a.1) (path c.1) := lt
    rw [show path a.1 = path c.1 from congrArg (·.bytes.val) e] at lt
    exact before_irrefl _ lt
  refine ⟨(paths ▸ projected_paths kept : List.Sublist _ (pools.val.map (·.1.path))).nodup once, ?_⟩
  intro p mp k mk place n states here cn under target allowed
  obtain ⟨raw, mr, one⟩ := projected_from kept p mp
  obtain ⟨pool, mg, described, _⟩ := ProjectionServer.behind listed.each raw mr
  have read := believed one
  have at_ : p.anchor = pool.1 := read.1.trans described.here
  rw [at_, profile] at states
  exact expanded_allows canon few (resolved.2.2.2.1 pool mg).1 unique described read mk states here cn under target allowed

/-! ## What the client goes by -/

/-- The last answer that speaks about a place holds the newest context at each of its anchors near it. -/
theorem newest_last {h : List client.Frame} {f : client.AnchorFilter} {fr : client.Frame} (last : Scan.First (Speaks f) h.reverse fr)
    (apart : (fr.contexts.val.map (·.anchor.path)).Nodup) {p : client.Projected} (mp : p ∈ fr.contexts.val) (near : Near f p.anchor) :
    ∃ q, Newest h fr.slot f q ∧ h[q.1]? = some fr ∧ fr.contexts.val[q.2]? = some p := by
  obtain ⟨_, newer, older, split, none_⟩ := last
  have split : h = older.reverse ++ fr :: newer.reverse := by
    have := congrArg List.reverse split; simpa using this
  obtain ⟨j, hj⟩ := List.getElem?_of_mem mp
  have at_ : h[older.length]? = some fr := by
    rw [split, List.getElem?_append_right (by simp)]; simp
  refine ⟨(older.length, j), ⟨p.anchor.path, ⟨fr, p, at_, hj, rfl, near, rfl⟩, ?_⟩, at_, hj⟩
  rintro ⟨a, i⟩ ⟨fr', c, ha, hi, _, near', same⟩
  dsimp only at ha hi
  rcases Nat.lt_trichotomy a older.length with lt | rfl | gt
  · exact .inr (.inl lt)
  · cases at_.symm.trans ha
    refine .inl (Prod.ext rfl ?_)
    have li := (List.getElem?_eq_some_iff.mp hi).1; have lj := (List.getElem?_eq_some_iff.mp hj).1
    refine (apart.getElem_inj_iff (hi := by simpa using li) (hj := by simpa using lj)).mp ?_
    rw [List.getElem_map, List.getElem_map, (List.getElem?_eq_some_iff.mp hi).2, (List.getElem?_eq_some_iff.mp hj).2, same]
  · have m : fr' ∈ newer.reverse := by
      rw [split, List.getElem?_append_right (by simp; omega)] at ha
      obtain ⟨d, e⟩ : ∃ d, a - older.reverse.length = d + 1 := ⟨a - older.length - 1, by simp; omega⟩
      rw [e, List.getElem?_cons_succ] at ha
      exact List.mem_of_getElem? ha
    exact (none_ fr' (List.mem_reverse.mp m) ⟨c, List.mem_of_getElem? hi, near'⟩).elim

/-- What stood behind a frame: the rules its answer was computed from, and how many scopes under an anchor the server lists for a key. -/
abbrev Source := client.Frame → Basis → Option Std.Usize → Prop

variable {cat : descriptor.Catalog} {source : Source} {b : Basis} {h : List client.Frame} {now : freshness.Timestamp}
  {maximum : context.Profile} {t : Std.U64} {key : Str}

/-- The last answer the client holds about a target is live, comes from the rules `b` at the snapshot slot `t`, and states the
    key at the place and beneath it. -/
def Heard (source : Source) (b : Basis) (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (t : Std.U64)
    (k : descriptor.Key) (target : client.QueryTarget) (place : name.Name) : Prop :=
  ∃ fr p budget, Scan.First (Speaks (.Target target)) h.reverse fr ∧ fr.slot = t ∧ Live now maximum fr ∧ source fr b budget ∧
    p ∈ fr.contexts.val ∧ States b budget fr.profile p.anchor place k

/-- What is behind a history: each frame holds all its answer states, claims nothing its rules do not give, and rules are fixed by the snapshot. -/
structure Behind (cat : descriptor.Catalog) (world : World) (source : Source) (h : List client.Frame) : Prop where
  honest : ∀ fr ∈ h, Honest world fr
  coherent : Coherent world
  one : OneCaller h
  full : ∀ fr ∈ h, ∀ b budget, source fr b budget → Full cat b budget fr ∧ world fr.stamp b

variable {world : World}

/-- Every claim the client reads at a snapshot is a verdict of the snapshot's rules. -/
theorem says_here (back : Behind cat world source h) {fr : client.Frame} (mf : fr ∈ h) (at_ : world fr.stamp b)
    {P : client.Frame → Prop} {f} {c : client.Claim} (s : Says P h fr.slot f key c) {n} (within : Region.InRegion c.region n) : CellVerdict b.rules key n c.kind := by
  obtain ⟨q, fr', p, ⟨_, sits, _⟩, e, e', _, m, rfl⟩ := s
  obtain ⟨_, _, a, _, slot', _⟩ := sits
  cases e.symm.trans a
  have mem := List.mem_of_getElem? e
  obtain ⟨b', at', all⟩ := back.honest fr' mem
  obtain ⟨svc, sub, sameTok⟩ := back.one fr mf fr' mem
  cases back.coherent _ _ svc sub (sameTok slot'.symm) _ _ at_ at'
  exact (all p (List.mem_of_getElem? e') c m).1 n within

/-- The rules allow the key at the place and at some name it can target there, so the client holds an ALLOW over the place. -/
theorem heard_allows (back : Behind cat world source h) {k : descriptor.Key} (mk : k ∈ cat.keys.val) {target : client.QueryTarget} {place n : name.Name}
    (heard : Heard source b h now maximum t k target place) (near : ∀ a, Covers a place → Near (.Target target) a)
    (here : CellVerdict b.rules k.permission.key place .Allow) (cn : Canonical n) (under : Covers place n) (aims : Targets k n)
    (allowed : CellVerdict b.rules k.permission.key n .Allow) :
    ∃ fr ∈ h, fr.slot = t ∧ world fr.stamp b ∧ Winner h (.Target target) (some t) ∧
      ∃ c, Says (Live now maximum) h t (.Target target) k.permission.key c ∧ c.kind = .Allow ∧ Covers c.region.scope place ∧
        ∀ x ∈ c.region.holes.val, ∀ n, Covers x n → ¬ CellVerdict b.rules k.permission.key n .Allow := by
  obtain ⟨fr, p, budget, last, slot, live, src, mp, states⟩ := heard
  have mf := List.mem_reverse.mp last.mem
  obtain ⟨full, at_⟩ := back.full fr mf b budget src
  obtain ⟨c, mc, ek, kind, over, holes⟩ := full.tells p mp k mk place n states here cn under aims allowed
  obtain ⟨q, newest, e, e'⟩ := newest_last last full.apart mp (near _ states.over)
  exact ⟨fr, mf, slot, at_, ⟨fr, last, slot⟩, c, ⟨q, fr, p, slot ▸ newest, e, e', live, mc, ek⟩, kind, over, holes⟩

/-! ## A concrete name -/

theorem key_patterns (distinct : (cat.keys.val.map (·.permission.key)).Nodup) {k : descriptor.Key} (mk : k ∈ cat.keys.val) {ps}
    (h : Patterns cat k.permission.key ps) : ps = k.patterns.val := by
  rcases h with ⟨e, first, rfl⟩ | ⟨none_, _⟩
  · rw [List.inj_on_of_nodup_map distinct first.mem mk first.1]
  · exact (none_ ⟨k, mk, rfl⟩).elim

/-- **An allowed name is shown allowed.** -/
theorem point_informed (back : Behind cat world source h) (distinct : (cat.keys.val.map (·.permission.key)).Nodup) {k : descriptor.Key}
    (mk : k ∈ cat.keys.val) {n : name.Name} (cn : Canonical n) (aims : Targets k n) (heard : Heard source b h now maximum t k (.Concrete n) n)
    (allowed : CellVerdict b.rules k.permission.key n .Allow) {out} (found : PointFinding cat h k.permission.key n now maximum out) : out = (.Allow, some t) := by
  obtain ⟨fr, mf, slot, at_, win, c, said, kind, over, holes⟩ := heard_allows back mk heard (fun _ h => h) allowed cn List.prefix_rfl aims allowed
  obtain ⟨ps, w, pats, won, law⟩ := found
  cases won.unique win
  rw [key_patterns distinct mk pats] at law
  obtain ⟨p, mp, real⟩ := aims
  have binds : Binds p n := ⟨AdviceEnforced.scope_reaches real (path_bounded cn) List.prefix_rfl, by have := real.1; simpa [Region.namePath] using this.symm⟩
  rcases law with ⟨_, tok', law⟩ | ⟨no, _⟩
  case inr => exact (no ⟨p, mp, binds⟩).elim
  have has : Advice.Has (Says (Live now maximum) h t (.Target (.Concrete n)) k.permission.key) .Allow n :=
    ⟨c, said, kind, over, fun x mx under => holes x mx n under allowed⟩
  obtain ⟨v, tk⟩ := out
  dsimp only at tok' law
  rcases law with ⟨⟨_, c', said', kind', within⟩, _⟩ | ⟨_, ⟨_, e⟩ | ⟨no, _⟩⟩
  · have := (kind' ▸ says_here back mf at_ (slot ▸ said') within : CellVerdict b.rules k.permission.key n .Deny).unique allowed
    cases this
  · rw [e, tok']
  · exact (no has).elim

/-! ## A wildcard -/

/-- A name under a wildcard's narrowing of a key pattern is one the key can target. -/
theorem narrow_aims {p q r : domain.Pattern} (narrow : Narrows p q r) {n} (stands : Stands q n) : Realizes p (Region.namePath n) := by
  obtain ⟨len, all⟩ := stands.2
  obtain ⟨pq, _, each⟩ := narrow
  refine ⟨pq.trans len, fun i hi hj => ?_⟩
  obtain ⟨c, _, one⟩ := each i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))
  have here := all i (by omega) hj
  generalize p.atoms.val[i] = a at one
  generalize q.atoms.val[i]'(by omega) = d at one here
  cases one with
  | same w => exact here
  | chosen v w =>
    have hn : i < n.segments.val.length := by simpa [Region.namePath] using hj
    show OpenID _
    have := (NameBytes.limits stands.1).2.2.2 _ (List.getElem_mem hn)
    simpa [Region.namePath, OpenID, NameFields.octets] using this
  | open_ v u => exact here

/-- The common prefix of a wildcard's names is a name, spelled by exactly its leading literals. -/
theorem fixed_exact {q : domain.Pattern} {place n : name.Name} (at_ : Fixed q place) (stands : Stands q n) :
    Canonical place ∧ place.segments.val = leading q.atoms.val := by
  have pre := leading_under stands.2
  obtain ⟨m, _, cm, segs⟩ := NameBytes.prefix_closed stands.1 ⟨(leading q.atoms.val).length, Nat.lt_of_le_of_lt pre.length_le n.segments.bound⟩
  have segs : m.segments.val = leading q.atoms.val := segs.trans (List.prefix_iff_eq_take.mp pre).symm
  have path : m.path.bytes.val = spelling (leading q.atoms.val) := (represented cm).trans (congrArg _ segs)
  rcases at_ with spelled | ⟨none_, root, path_⟩
  · have cp : Canonical place := .inr ⟨_, spelled⟩
    have : m = place := name_inj cm cp (path.trans spelled.2.2.2.2.2.1.symm)
    exact ⟨cp, this ▸ segs⟩
  · refine ⟨.inl ⟨root, path_⟩, ?_⟩
    rcases cm with ⟨empty, _⟩ | ⟨bytes, spells⟩
    · rw [root, ← segs, empty]
    · exact (none_ m (by rw [← path, spells.2.2.2.2.2.1]; exact spells)).elim

theorem fixed_one {q : domain.Pattern} {a b n : name.Name} (ha : Fixed q a) (hb : Fixed q b) (stands : Stands q n) : a = b := by
  obtain ⟨ca, ea⟩ := fixed_exact ha stands
  obtain ⟨cb, eb⟩ := fixed_exact hb stands
  exact (NameBytes.components_equal ca cb).mp (ea.trans eb.symm)

/-- The key can be used at names this wildcard stands for, and the last answer about it states the key at the prefix they share. -/
def Ranges (source : Source) (b : Basis) (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (t : Std.U64)
    (k : descriptor.Key) (q : domain.Pattern) : Prop :=
  (∃ n, Stands q n) ∧ (∃ p ∈ k.patterns.val, ∃ c, Narrows p q c) ∧ ∃ place, Fixed q place ∧ Heard source b h now maximum t k (.Wildcard q) place

/-- **A wildcard allowed throughout is shown allowed.** -/
theorem sweep_informed (back : Behind cat world source h) (distinct : (cat.keys.val.map (·.permission.key)).Nodup) {k : descriptor.Key}
    (mk : k ∈ cat.keys.val) {q : domain.Pattern} (ranges : Ranges source b h now maximum t k q) (allowed : Throughout b k.permission.key q) {out}
    (found : SweepFinding cat h k.permission.key q now maximum out) : out = (.Allow, some t) := by
  obtain ⟨⟨n, st⟩, ⟨p, mp, c0, narrow⟩, place, at_, heard⟩ := ranges
  obtain ⟨all, ⟨f, short, vf⟩, _⟩ := allowed.2 ⟨n, st⟩
  have under := fixed_covers at_ st
  have segs := (fixed_exact at_ st).2
  have here : CellVerdict b.rules k.permission.key place .Allow :=
    allow_between vf (show f.segments.val <+: place.segments.val by rw [segs]; exact short) under (allowed.1 n st)
  have near : ∀ a, Covers a place → Near (.Target (.Wildcard q)) a := fun a h =>
    AdviceEnforced.scope_reaches st.2 (path_bounded st.1) (h.trans under)
  obtain ⟨fr, mf, slot, at', win, c, said, kind, over, holes⟩ :=
    heard_allows back mk heard near here st.1 under ⟨p, mp, narrow_aims narrow st⟩ (allowed.1 n st)
  obtain ⟨ps, cs, w, fixed, pats, cands, won, fix_, law⟩ := found
  cases won.unique win
  cases fixed_one fix_ at_ st
  rw [key_patterns distinct mk pats] at cands
  rcases law with ⟨none_, _⟩ | ⟨_, tok', law⟩
  · have := (cands c0).mpr ⟨p, mp, narrow⟩; rw [none_] at this; cases this
  have spans : Spans cs place c := by
    refine ⟨over, fun x mx ⟨p', mp', y, real, below, bounded, _⟩ => ?_⟩
    obtain ⟨m, rfl⟩ := ContextExpands.path_name bounded
    obtain ⟨d, _, narrow'⟩ := (cands p').mp mp'
    exact holes x mx m (name_path_mono.mpr below) (all m ((narrow_same narrow' _).mp real) bounded)
  obtain ⟨v, tk⟩ := out
  dsimp only at tok' law
  rcases law with ⟨⟨c1, s1, k1, c2, s2, k2, _, _, x, _, bounded, i1, i2⟩, _⟩ | ⟨_, ⟨_, e⟩ | ⟨no, _⟩⟩
  · obtain ⟨m, rfl⟩ := ContextExpands.path_name bounded
    have inside {c : client.Claim} (i : ClientExpand.Inside c.region (Region.namePath m)) : Region.InRegion c.region m :=
      ⟨name_path_mono.mpr i.1, fun h mh cov => i.2 h mh (name_path_mono.mp cov)⟩
    have := (k1 ▸ says_here back mf at' (slot ▸ s1) (inside i1) : CellVerdict b.rules k.permission.key m .Allow).unique
      (k2 ▸ says_here back mf at' (slot ▸ s2) (inside i2))
    cases this
  · rw [e, tok']
  · exact (no ⟨c, said, kind, spans⟩).elim

/-! ## The checks of a call -/

/-- §4.4. What the client needs to settle a check: the key can be used at each place the check could mean, and the
    last answer the client holds about each states the key there. -/
def Informed (cat : descriptor.Catalog) (source : Source) (b : Basis) (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile)
    (t : Std.U64) (c : request.Check) : Prop :=
  ∃ k ∈ cat.keys.val, k.permission.key = c.permission.key ∧ match c.address with
    | .Concrete n => Canonical n ∧ Targets k n ∧ Heard source b h now maximum t k (.Concrete n) n
    | .Wildcard q => Ranges source b h now maximum t k q
    | .Missing qs => qs.val ≠ [] ∧ ∀ q ∈ qs.val, Ranges source b h now maximum t k q
    | .Unknown | .Unbound => False

/-- A check that nothing keeps the client from allowing: the credential covers it, the rules `b` allow it wherever it could apply,
    it is the client's to decide, and the client has been told. -/
structure Free (source : Source) (b : Basis) (t : Std.U64) (s : client.Advice) (m : descriptor.Method) (ceiling : policy.Ceiling) (c : request.Check) : Prop where
  within : Selectors.Permits ceiling c.permission
  direct : Direct m c
  granted : Granted b c
  informed : Informed s.catalog source b s.history.val s.now s.maximum t c

variable {s : client.Advice} {m : descriptor.Method} {ceiling : policy.Ceiling}

theorem finds_informed (back : Behind s.catalog world source s.history.val) (distinct : (s.catalog.keys.val.map (·.permission.key)).Nodup) {c : request.Check}
    (free : Free source b t s m ceiling c) {out} (found : Finds s m s.now c out) : ∃ fs, out = some fs ∧ fs ≠ [] ∧ ∀ f ∈ fs, f = (client.Verdict.Allow, some t) := by
  obtain ⟨_, direct, granted, k, mk, same, informed⟩ := free
  unfold Finds at found
  unfold Granted at granted
  cases a : c.address with
  | Unbound | Unknown => rw [a] at informed; exact informed.elim
  | Concrete n =>
    rw [a] at found granted informed
    obtain ⟨f, law, rfl⟩ := found
    obtain ⟨cn, aims, heard⟩ := informed
    rw [← same] at law granted
    exact ⟨[f], rfl, by simp, fun g m => by cases List.mem_singleton.mp m; exact point_informed back distinct mk cn aims heard granted law⟩
  | Wildcard q =>
    rw [a] at found granted informed
    rcases found with ⟨short, _⟩ | ⟨_, f, law, rfl⟩
    · exact (direct.wildcard q a short).elim
    rw [← same] at law granted
    exact ⟨[f], rfl, by simp, fun g m => by cases List.mem_singleton.mp m; exact sweep_informed back distinct mk informed granted law⟩
  | Missing qs =>
    rw [a] at found granted informed
    rcases found with ⟨short, _⟩ | ⟨_, fs, each, rfl⟩
    · exact (direct.missing qs a short).elim
    refine ⟨fs, rfl, fun e => ?_, fun f mf => ?_⟩
    · subst e; exact informed.1 (List.eq_nil_of_length_eq_zero each.length_eq)
    · obtain ⟨q, mq, g, law, rfl⟩ := ProjectionServer.behind each f mf
      have granted : Throughout b c.permission.key q := granted q mq
      rw [← same] at law granted
      cases sweep_informed back distinct mk (informed.2 q mq) granted law
      rfl

/-- **Checks that nothing stands against are allowed together.** -/
theorem evaluated_informed (back : Behind s.catalog world source s.history.val) (distinct : (s.catalog.keys.val.map (·.permission.key)).Nodup)
    {cs : List request.Check} (some_ : cs ≠ []) (free : ∀ c ∈ cs, Free source b t s m ceiling c) {v} (h : Evaluated s m cs ceiling s.now v) : v = .Allow := by
  rcases h with ⟨⟨c, mc, no⟩, _⟩ | ⟨_, ⟨⟨c, mc, none_⟩, _⟩ | ⟨found, each, comb⟩⟩
  · exact (no (free c mc).within).elim
  · obtain ⟨_, bad, _⟩ := finds_informed back distinct (free c mc) none_; cases bad
  have all : ∀ f ∈ found.flatten, f = (client.Verdict.Allow, some t) := fun f mf => by
    obtain ⟨fs, mfs, mf⟩ := List.mem_flatten.mp mf
    obtain ⟨c, mc, law⟩ := ProjectionServer.behind each fs mfs
    obtain ⟨_, e, _, good⟩ := finds_informed back distinct (free c mc) law
    cases e; exact good f mf
  have filled : found.flatten ≠ [] := fun e => by
    obtain ⟨c, mc⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨fs, mfs, law⟩ := paired each c mc
    obtain ⟨_, e', ne, _⟩ := finds_informed back distinct (free c mc) law
    cases e'; exact ne (List.flatten_eq_nil_iff.mp e fs mfs)
  have only {f} (mf : f ∈ found.flatten) {w : client.Verdict} (e : f.1 = w) : w = .Allow := by rw [all f mf] at e; exact e.symm
  rcases comb with ⟨e, _⟩ | ⟨_, ⟨⟨f, mf, bad⟩, _⟩ | ⟨_, ⟨⟨f, mf, bad⟩, _⟩ | ⟨_, ⟨⟨f, mf, bad⟩, _⟩ | ⟨_, ⟨_, e⟩ | ⟨bad, _⟩⟩⟩⟩⟩
  · exact (filled e).elim
  · rcases bad with e | e | e <;> cases only mf e
  · cases only mf bad
  · cases only mf bad
  · exact e
  · exact (bad ⟨_, fun f mf _ => by rw [all f mf]⟩).elim

/-! ## The offer -/

theorem whole_informed (back : Behind s.catalog world source s.history.val) (distinct : (s.catalog.keys.val.map (·.permission.key)).Nodup) {p : request.Plan}
    (proper : p.invalid = false) (written : p.blank = none) (named : ∀ it ∈ p.items.val, ¬ Unnamed it) (some_ : AllChecks p ≠ [])
    (free : ∀ c ∈ AllChecks p, Free source b t s m ceiling c) {v} (h : Whole s m p ceiling v) : v = .Allow := by
  have bare : BlankChecks p = [] := by rw [BlankChecks, written]
  rw [Whole, bare, List.append_nil] at h
  rcases h with ⟨⟨c, mc, no⟩, _⟩ | ⟨_, ⟨bad | ⟨it, mi, bad⟩ | bad | bad, _⟩ | ⟨_, w, law, rfl⟩⟩
  · exact (no (free c mc).within).elim
  · rw [proper] at bad; cases bad
  · exact (named it mi bad).elim
  · exact (bad rfl).elim
  · exact (some_ bad).elim
  · cases evaluated_informed back distinct some_ free law
    rw [ite_eq_right fun h => h.1 written]

theorem single_informed (back : Behind s.catalog world source s.history.val) (distinct : (s.catalog.keys.val.map (·.permission.key)).Nodup) {p : request.Plan} {it : request.Item}
    (proper : p.invalid = false) (valid : it.invalid = false) (named : ¬ Unnamed it) (some_ : it.checks.val ≠ [])
    (free : ∀ c ∈ p.operation.val ++ it.checks.val, Free source b t s m ceiling c) {v} (h : Single s m p ceiling it v) : v = .Allow := by
  rcases h with ⟨⟨c, mc, no⟩, _⟩ | ⟨_, ⟨bad | bad | bad | bad, _⟩ | ⟨_, law⟩⟩
  · exact (no (free c mc).within).elim
  · rw [proper] at bad; cases bad
  · rw [valid] at bad; cases bad
  · exact (named bad).elim
  · exact (some_ bad).elim
  · exact evaluated_informed back distinct (by simp [some_]) free law

/-- The offer the plan deserves when nothing stands against its checks: ALLOW for a call that succeeds or fails as one;
    ALLOW for every free item of a batch whose items do not. -/
def Deserves (source : Source) (b : Basis) (t : Std.U64) (s : client.Advice) (m : descriptor.Method) (p : request.Plan) (ceiling : policy.Ceiling) (o : client.Offer) : Prop :=
  (¬ Apart m p → p.blank = none → (∀ it ∈ p.items.val, ¬ Unnamed it) → AllChecks p ≠ [] → (∀ c ∈ AllChecks p, Free source b t s m ceiling c) → o = .Atomic .Allow) ∧
  (Apart m p → p.items.val ≠ [] → (∀ c ∈ p.operation.val, Free source b t s m ceiling c) → ∃ vs, o = .Partial .Allow vs ∧ vs.val.length = p.items.val.length ∧
    ∀ (i : Nat) (it : request.Item), p.items.val[i]? = some it → it.invalid = false → ¬ Unnamed it → it.checks.val ≠ [] →
      (∀ c ∈ it.checks.val, Free source b t s m ceiling c) → vs.val[i]? = some .Allow)

theorem planned_informed (back : Behind s.catalog world source s.history.val) (distinct : (s.catalog.keys.val.map (·.permission.key)).Nodup) {p : request.Plan}
    (proper : p.invalid = false) {o} (h : Planned s m p ceiling o) : Deserves source b t s m p ceiling o := by
  rcases h with ⟨apart, v, first, rest⟩ | ⟨whole, v, law, rfl⟩
  · refine ⟨fun no => (no apart).elim, fun _ items free => ?_⟩
    have good : v = .Allow := by
      rcases first with ⟨_, e⟩ | ⟨some_, law⟩
      · exact e
      · exact evaluated_informed back distinct some_ free law
    subst good
    rcases rest with ⟨bad, _⟩ | ⟨_, ⟨bad, _⟩ | ⟨_, ⟨bad, _⟩ | ⟨_, vs, each, rfl⟩⟩⟩
    · cases bad
    · rcases bad with bad | bad <;> cases bad
    · exact (items bad).elim
    refine ⟨vs, rfl, each.length_eq.symm, fun i it at_ valid named some_ own => ?_⟩
    obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    have lv : i < vs.val.length := by rw [← each.length_eq]; exact li
    have law : Single s m p ceiling p.items.val[i] vs.val[i] := (List.forall₂_iff_get.mp each).2 i li lv
    rw [List.getElem?_eq_getElem lv]
    exact congrArg some (single_informed back distinct proper valid named some_ (fun c mc => (List.mem_append.mp mc).elim (free c) (own c)) law)
  · refine ⟨fun _ written named some_ free => ?_, fun apart => (whole apart).elim⟩
    exact congrArg _ (whole_informed back distinct proper written named some_ free law)

open Binder FromDescriptors in
/-- **§4.4. The client offers what nothing stands against.** The descriptors declare the method's permissions, the credential may
    call it, and its aliases can be used. Then whatever plan the call binds, the offer is the one the plan deserves. -/
theorem offered_informed (known : Described s.catalog) (back : Behind s.catalog world source s.history.val) {under : alias.Aliases} (targets : PlanNames.Targets under)
    (usable : Usable s.catalog under) {call : request.Call} (called : Called s.catalog call m) (may : Barred m ceiling none) {p : request.Plan}
    (bound : FullBodyUnder JsonBody s.catalog m call under (some p)) (proper : p.invalid = false) {out} (h : OfferedUnder under s call ceiling out) :
    ∃ o, out = .Ok o ∧ Deserves source b t s m p ceiling o := by
  have := known.indexed
  obtain ⟨⟨_, _, _, _, _, desc⟩, live⟩ := known
  have facts := (SchemaRules.catalog_facts desc).2.2.2
  obtain ⟨found, look, law⟩ := h
  cases look.unique called.1
  obtain ⟨w, barred, law⟩ := law
  have open_ : w = none := by
    unfold Barred at barred may
    rw [called.2] at barred may
    rcases may with ⟨_, bad⟩ | ⟨free, ⟨_, bad⟩ | ⟨free', _⟩⟩
    · cases bad
    · cases bad
    rcases barred with ⟨no, _⟩ | ⟨_, ⟨no, _⟩ | ⟨_, e⟩⟩
    · exact (free no).elim
    · exact (free' no).elim
    · exact e
  subst open_
  change AdviceOffer.Carried under s m call ceiling out at law
  unfold AdviceOffer.Carried at law
  rw [called.2] at law
  rcases law with ⟨no, _⟩ | ⟨_, plan, bound', law⟩
  · exact (no usable).elim
  have mem : m ∈ s.catalog.methods.val := by have hit := called.1; rw [Scan.Lookup] at hit; exact hit.mem
  obtain ⟨paths, named⟩ := catalog_method_inputs desc m mem
  have one := (bind_full_exact facts live m mem call under targets paths named JsonBody
    (fun _ => json_exact s.catalog.schema m call.body) (fun _ _ reads => json_sound reads)).unique bound bound'
  subst one
  obtain ⟨o, law, rfl⟩ := law
  exact ⟨o, rfl, planned_informed back (distinct_keys facts) proper law⟩

/-! ## Becoming informed -/

/-- **An accepted answer is the one the client goes by**, wherever it speaks. -/
theorem accepted_last {c : client.Client} {ticket : client.Ticket} {r : context.Response} {at_ : freshness.Timestamp} {action discarded next}
    (h : Delivers c ticket r at_ (.Accepted action discarded, next)) :
    ∃ fr, Leaves c.catalog r fr ∧ ∀ f, Speaks f fr → Scan.First (Speaks f) next.history.val.reverse fr := by
  have refused (c : client.Client) (reason) : ClientLaws.Refusal c reason ≠ (client.Receipt.Accepted action discarded, next) := by
    unfold ClientLaws.Refusal; cases c.retention <;> exact nofun
  rcases h with ⟨_, en, env, law⟩ | ⟨_, bad⟩
  case inr => cases bad
  cases en with
  | Err reason => exact (refused _ _ law.symm).elim
  | Ok u =>
  rcases law with ⟨_, bad⟩ | ⟨_, contexts, dropped, listed, _, law⟩
  · exact (refused _ _ bad.symm).elim
  rw [(base_history c).2] at listed
  have last {base : client.Client} (h : Installs base r contexts dropped (.Accepted action discarded, next)) :
      ∃ fr, Leaves c.catalog r fr ∧ ∀ f, Speaks f fr → Scan.First (Speaks f) next.history.val.reverse fr := by
    obtain ⟨s, _, _, _, body⟩ := h
    by_cases emptyC : contexts.val = []
    · rw [ite_eq_left emptyC] at body
      exact ⟨StampedFrame s r contexts, ⟨rfl, rfl, ⟨by have := env.bounds; omega, env.accepted.2.2.2.2.2⟩, listed⟩,
        fun f ⟨x, mx, _⟩ => by simp [StampedFrame, emptyC] at mx⟩
    · rw [ite_eq_right emptyC] at body
      obtain ⟨history, eq, e⟩ := body
      cases e
      refine ⟨StampedFrame s r contexts, ⟨rfl, rfl, ⟨by have := env.bounds; omega, env.accepted.2.2.2.2.2⟩, listed⟩, fun f speaks => ?_⟩
      rw [eq, List.reverse_append]
      exact ⟨speaks, [], (CompactHistory base.history.val s contexts.val).reverse, rfl, fun _ m => absurd m List.not_mem_nil⟩
  rcases law with ⟨_, bad⟩ | ⟨_, ⟨_, law⟩ | ⟨_, law⟩⟩
  · cases bad
  · exact last law
  · exact last law

open ProjectionAnswer ProjectionAnchors ContextProjectionAnchors in
/-- **Every anchor a client asks for is answered.** A client's own query names anchors its descriptors know; the frame its
    answer leaves has a context at the place each of them came to. -/
theorem asked_kept {cat : descriptor.Catalog} {b : Basis} {q : context.Query} {snapshot : context.Snapshot} {etag subject : Str} {aliases : Slice alias.Alias}
    {mode : context.Projection} {r : context.Response} {fr : client.Frame} (ground : ContextExpands.Grounded cat b.rules q) (own : ∀ n ∈ q.anchors.val, LocalAnchor cat n)
    (answer : Answers cat b.rules q snapshot etag subject aliases mode b.boundaries (.Ok r)) (leaves : Leaves cat r fr)
    {n a : name.Name} (asked : n ∈ q.anchors.val) (lands : Lands cat aliases n (.Ok (some a))) : ∃ p ∈ fr.contexts.val, p.anchor = a := by
  have all := ContextExpands.answer_expands ground own leaves.2.2.1.2 answer
  rcases answer with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, _, bad⟩ | ⟨_, _, _, _, reply⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  cases e : Budget mode <;> rw [e] at reply
  · cases reply
  obtain ⟨pools, resolved, _, _, _, listed⟩ := reply
  obtain ⟨g, mg, rfl⟩ := resolved.2.2.2.2 n asked a lands
  obtain ⟨raw, mr, described, _⟩ := paired listed.each g mg
  obtain ⟨p, projects⟩ := all raw mr
  exact ⟨p, ContextExpands.kept_all (project := ProjectsContext cat r.key_sets r.profile) (fun _ _ _ => ContextExpands.projects_unique) leaves.2.2.2 raw mr p projects, (believed projects).1.trans described.here⟩

#print axioms accepted_last
#print axioms asked_kept
#print axioms leaves_full
#print axioms point_informed
#print axioms sweep_informed
#print axioms offered_informed
end AuthzProof.AdviceInformed
