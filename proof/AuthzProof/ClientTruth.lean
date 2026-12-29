module
public import AuthzProof.ProjectionServer
public import AuthzProof.ContextWireServer
public import AuthzProof.AdviceHistory

/-! §§1.4, 4.4. What a client holds is true. A claim it expands from a served
    answer is the verdict of the rules that answer was computed from, at every
    name of the claim's region, and no later step of the client changes that. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ClientTruth
open Client ClientHistory ClientLaws ClientExpand History ContextLaws ContextWire ContextProjectionGeometry
open ProjectionAnswer ProjectionClaims ProjectionContext ProjectionGroups

/-- A scope typed by what it names still names it. -/
theorem tag_name {cat n t} (cn : Canonical n) (tag : Tag cat n t) : ScopeName t = n := by
  cases t with
  | Root =>
    have root : n.segments.val = [] := tag
    have path : n.path.bytes.val = spelling n.segments.val := represented cn
    rw [root] at path
    obtain ⟨⟨p⟩, segs⟩ := n
    exact congrArg₂ name.Name.mk (congrArg Str.mk (Slice.val_inj path.symm)) (Slice.val_inj root.symm)
  | Resource x | Collection x => exact tag.1

/-! ## One answer -/

/-- What a server decides from at one snapshot: the caller's rules, and where private ones may sit. -/
structure Basis where
  rules : List policy.Rule
  boundaries : Slice policy.document.Boundary

/-- The response is what the server answers some query with on this basis. -/
def Served (b : Basis) (r : context.Response) : Prop :=
  (∀ x ∈ b.rules, Canonical x.scope) ∧ ∃ (cat : descriptor.Catalog) (q : context.Query) (snapshot : context.Snapshot) (etag subject : Str)
    (aliases : Slice alias.Alias) (mode : context.Projection),
    (∀ n ∈ q.anchors.val, Canonical n) ∧ Answers cat b.rules q snapshot etag subject aliases mode b.boundaries (.Ok r)

/-- The key was described from a place no private rule may sit beneath, at or above the claim. -/
def Disclosed (boundaries : Slice policy.document.Boundary) (key : Str) (scope : name.Name) : Prop :=
  ∃ anchor : name.Name, Covers anchor scope ∧
    ∀ region : domain.Pattern, region.atoms.val = anchor.segments.val.map .Literal → ¬ Grants.PrivateBelow boundaries key region

/-- The rules give the claim's verdict at every name it is about, whatever private rules are permitted. -/
def Holds (b : Basis) (k : client.Claim) : Prop :=
  (∀ n, Region.InRegion k.region n → CellVerdict b.rules k.key n k.kind) ∧ Disclosed b.boundaries k.key k.region.scope

/-- A claim the client expands came from one group and one key of its set. -/
theorem expansion_origin {cat sets profile anchor gs prior total claims k}
    (h : Expansion cat sets profile anchor gs prior total claims) (m : k ∈ claims) :
    k ∈ prior ∨ ∃ g ∈ gs, ∃ s, SetOf sets g s ∧ k.key ∈ s.keys.val ∧ k.kind = g.kind ∧ k.region = RegionOf g := by
  obtain ⟨chosen, each, _, eq, _⟩ := h
  rw [eq] at m
  refine (List.mem_append.mp m).imp id fun m' => ?_
  clear eq m; rename_i few _; clear few
  have m := m'; clear m'
  induction each with
  | nil => simp at m
  | @cons g s gs ss one _ ih =>
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.mem_append] at m
    rcases m with m | m
    · unfold ClientExpand.Told at m
      obtain ⟨key, mk, rfl⟩ := List.mem_map.mp m
      exact ⟨g, List.mem_cons_self, s, one.1, (List.mem_filter.mp mk).1, rfl, rfl⟩
    · obtain ⟨g', mg, rest⟩ := ih m
      exact ⟨g', List.mem_cons_of_mem _ mg, rest⟩

/-- A claim starts at or below the anchor it was made for. -/
theorem starts_within {rules key anchor n} (h : ProjectionCells.Starts rules key anchor n) : Covers anchor n := by
  rcases h with rfl | cut
  · exact List.prefix_rfl
  · exact cut.1.1

/-- **Every claim the client reads out of a served answer is true.** -/
theorem expanded_true {b r} (served : Served b r) {cat : descriptor.Catalog} {raw : context.Context} {p : client.Projected}
    (once : (r.key_sets.val.map (·.id)).Nodup) (m : raw ∈ r.contexts.val) (h : Expands cat r.key_sets r.profile raw (some p)) : ∀ k ∈ p.claims.val, Holds b k := by
  intro k mk
  obtain ⟨canon, sc, q, snapshot, etag, subject, aliases, mode, names, answer⟩ := served
  rcases answer with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, _, bad⟩ | ⟨token, expires, _, _, reply⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  cases e : Budget mode with
  | none => rw [e] at reply; cases reply
  | some budget =>
  rw [e] at reply
  obtain ⟨pools, resolved, _, _, _, listed⟩ := reply
  obtain ⟨g, mg, s, found, has, kind, region⟩ := (expansion_origin h.2 mk).resolve_left (by simp)
  obtain ⟨pool, mp, described, _⟩ := ProjectionServer.behind listed.each raw m
  obtain ⟨s', ms', id_, told⟩ := described.keys g mg
  obtain rfl := List.inj_on_of_nodup_map once found.mem ms' (found.1.trans id_.symm)
  obtain ⟨entry, _, same, open_, _, c, claimed, tag, ek, eh⟩ := (told k.key).mp has
  have ca := (resolved.2.2.2.1 pool mp).1
  have scope : ScopeName g.scope = c.2.1 := tag_name (claimed.1.canonical ca canon) tag
  have ek : g.kind = c.1 := ek
  have eh : g.holes = c.2.2 := eh
  refine ⟨fun n within => ?_, pool.1, ?_, fun region at_ => same ▸ open_.2.1 region at_⟩
  case refine_2 => rw [region]; exact (congrArg (Covers pool.1) scope).mpr (starts_within claimed.1)
  rw [kind, ek]
  refine ProjectionMeaning.claim_true ca canon claimed ⟨?_, ?_⟩
  · rw [← scope]; have := within.1; rw [region] at this; exact this
  · intro x mx; have := within.2 x; rw [region] at this; exact this (by rw [← eh] at mx; exact mx)

/-! ## Every step of the client -/

/-- The frame a reply left in the history: its stamp and profile, and the contexts the client could believe, read
    from a table that numbers no two key sets alike. -/
def Leaves (cat : descriptor.Catalog) (r : context.Response) (fr : client.Frame) : Prop :=
  fr.stamp = r.stamp ∧ fr.profile = r.profile ∧ (r.contexts.val.length ≤ ReceiptLimit ∧ (r.key_sets.val.map (·.id)).Nodup) ∧
    ProjectedInOrder (ProjectsContext cat r.key_sets r.profile) r.contexts.val fr.contexts.val

/-- A frame whose contents all came from `r`, possibly compacted by dropping
    contexts superseded by newer frames. -/
def FromReply (cat : descriptor.Catalog) (r : context.Response) (fr : client.Frame) : Prop :=
  fr.stamp = r.stamp ∧ fr.profile = r.profile ∧ (r.contexts.val.length ≤ ReceiptLimit ∧ (r.key_sets.val.map (·.id)).Nodup) ∧
    fr.contexts.val.length ≤ r.contexts.val.length ∧
    ∀ c ∈ fr.contexts.val, ∃ raw ∈ r.contexts.val, ProjectsContext cat r.key_sets r.profile raw (some c)

/-- A frame the client did not hold before this input came with it. -/
def Brings (cat : descriptor.Catalog) (i : Input) (fr : client.Frame) : Prop :=
  ∃ t r now, i = .receive t r now ∧ FromReply cat r fr

/-- `fr'` retains a sublist of `fr`'s contexts with the same stamp and profile. -/
def CompactsFrame (fr fr' : client.Frame) : Prop :=
  fr'.stamp = fr.stamp ∧ fr'.profile = fr.profile ∧ fr'.contexts.val.Sublist fr.contexts.val

theorem Leaves.toFromReply {cat r fr} (h : Leaves cat r fr) : FromReply cat r fr := by
  obtain ⟨stamp, prof, bounds, listed⟩ := h
  have rec_ : ∀ {p raws xs}, ProjectedInOrder p raws xs → ∀ x ∈ xs, ∃ raw ∈ raws, p raw (some x) := by
    intro p raws xs hp
    induction hp with
    | nil => exact fun _ m => absurd m List.not_mem_nil
    | kept one _ ih =>
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, List.mem_cons_self, one⟩
      · obtain ⟨raw, mr, h⟩ := ih x m; exact ⟨raw, List.mem_cons_of_mem _ mr, h⟩
    | dropped _ _ ih => intro x m; obtain ⟨raw, mr, h⟩ := ih x m; exact ⟨raw, List.mem_cons_of_mem _ mr, h⟩
  exact ⟨stamp, prof, bounds, listed.length_le, rec_ listed⟩

theorem CompactsFrame.refl (fr : client.Frame) : CompactsFrame fr fr :=
  ⟨rfl, rfl, List.Sublist.refl _⟩

theorem CompactsFrame.trans {a b c : client.Frame} (h1 : CompactsFrame a b) (h2 : CompactsFrame b c) :
    CompactsFrame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem from_reply_compact {cat r fr fr'} (h : FromReply cat r fr) (cmp : CompactsFrame fr fr') :
    FromReply cat r fr' :=
  ⟨cmp.1.trans h.1, cmp.2.1.trans h.2.1, h.2.2.1,
    Nat.le_trans cmp.2.2.length_le h.2.2.2.1,
    fun c m => h.2.2.2.2 c (cmp.2.2.subset m)⟩

theorem base_history (c : client.Client) : (DeliveryBase c).history = c.history ∧ (DeliveryBase c).catalog = c.catalog := by
  unfold DeliveryBase; cases c.retention <;> exact ⟨rfl, rfl⟩

theorem refusal_history (c : client.Client) (reason) : ∀ fr ∈ (Refusal c reason).2.history.val, fr ∈ c.history.val := by
  unfold Refusal
  cases c.retention with
  | Single => exact fun fr m => absurd m List.not_mem_nil
  | Multi => exact fun fr m => m

/-- A step keeps (possibly compacted) prior frames or adds the frame of the reply it delivers. -/
theorem step_frames {c i out} (h : ClientHistory.Law c i out) :
    ∀ fr' ∈ out.2.history.val, (∃ fr ∈ c.history.val, CompactsFrame fr fr') ∨ Brings c.catalog i fr' := by
  have none_ : ∀ fr : client.Frame, fr ∉ (Vec.new client.Frame).val := fun fr m => absurd m List.not_mem_nil
  have same (fr : client.Frame) (m : fr ∈ c.history.val) :
      ∃ orig ∈ c.history.val, CompactsFrame orig fr := ⟨fr, m, .refl _⟩
  cases i with
  | invalidate => subst h; exact fun fr m => absurd m (none_ fr)
  | evictExpired now =>
    obtain ⟨r, law, rfl⟩ := h
    exact fun fr m => .inl (same fr (List.mem_of_mem_drop (by simpa [ClientHistory.tag, law.2] using m)))
  | retainSlots maxSlots =>
    obtain ⟨r, law, rfl⟩ := h
    exact fun fr m => .inl (same fr (List.mem_of_mem_drop (by simpa [ClientHistory.tag, law.2] using m)))
  | dispatch names p =>
    obtain ⟨r, law, rfl⟩ := h
    have sameH : r.2.history = c.history := by
      rcases law.effects with ⟨_, rfl⟩ | ⟨_, g, _, _, rfl, _⟩ <;> rfl
    exact fun fr m => .inl (same fr (by rw [← sameH]; exact m))
  | root =>
    obtain ⟨r, law, rfl⟩ := h
    have sameH : r.2.history = c.history := by
      rcases law.effects with ⟨_, rfl⟩ | ⟨_, g, _, _, rfl, _⟩ <;> rfl
    exact fun fr m => .inl (same fr (by rw [← sameH]; exact m))
  | signIn s =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact fun fr m => .inl (same fr m)
    · exact fun fr m => absurd m (none_ fr)
  | refresh cat etag =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact fun fr m => .inl (same fr m)
    · exact fun fr m => absurd m (none_ fr)
    · exact fun fr m => .inl (same fr m)
  | malformed t =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact fun fr m => .inl (same fr (by have := refusal_history _ _ fr m; rwa [(base_history c).1] at this))
    · exact fun fr m => .inl (same fr m)
  | receive t r now =>
    obtain ⟨d, law, rfl⟩ := h
    rcases law with ⟨_, en, env, law⟩ | ⟨_, rfl⟩
    case inr => exact fun fr m => .inl (same fr m)
    cases en with
    | Err reason =>
      cases law
      exact fun fr m => .inl (same fr (by have := refusal_history _ _ fr m; rwa [(base_history c).1] at this))
    | Ok u =>
    rcases law with ⟨_, rfl⟩ | ⟨_, contexts, discarded, listed, _, law⟩
    · exact fun fr m => .inl (same fr (by have := refusal_history _ _ fr m; rwa [(base_history c).1] at this))
    rw [(base_history c).2] at listed
    have few : r.contexts.val.length ≤ ReceiptLimit := by have := env.bounds; omega
    have leaves (slot : Std.U64) : Leaves c.catalog r (StampedFrame slot r contexts) :=
      ⟨rfl, rfl, ⟨few, env.accepted.2.2.2.2.2⟩, listed⟩
    have added {b : client.Client} (installs : Installs b r contexts discarded d)
        (old : ∀ fr ∈ b.history.val, fr ∈ c.history.val) :
        ∀ fr' ∈ d.2.history.val, (∃ fr ∈ c.history.val, CompactsFrame fr fr') ∨ Brings c.catalog (.receive t r now) fr' := by
      obtain ⟨slot, _, _, _, body⟩ := installs
      by_cases emptyC : contexts.val = []
      · rw [ite_eq_left emptyC] at body; subst d
        exact fun fr m => .inl (same fr (old fr m))
      · rw [ite_eq_right emptyC] at body
        obtain ⟨history, eq, rfl⟩ := body
        intro fr' m
        have m : fr' ∈ history.val := m
        rw [eq] at m
        rcases List.mem_append.mp m with m | m
        · obtain ⟨orig, om, _, st, pr, sub⟩ := CompactHistory.from_orig m
          exact .inl ⟨orig, old orig om, st, pr, sub⟩
        · cases List.mem_singleton.mp m
          exact .inr ⟨t, r, now, rfl, (leaves slot).toFromReply⟩
    rcases law with ⟨_, rfl⟩ | ⟨_, ⟨_, law⟩ | ⟨_, law⟩⟩
    · exact fun fr m => absurd m (none_ fr)
    · exact added law fun fr m => absurd m (none_ fr)
    · exact added law fun fr m => by rwa [(base_history c).1] at m

/-- **What every held frame satisfies**, when the property is preserved by compaction. -/
theorem held {P : client.Frame → Prop} {c inputs outputs last} (trace : Trace ClientHistory.Law c inputs outputs last)
    (compact : ∀ fr fr', P fr → CompactsFrame fr fr' → P fr')
    (first : ∀ fr ∈ c.history.val, P fr) (later : ∀ i ∈ inputs, ∀ cat fr, Brings cat i fr → P fr) :
    ∀ fr ∈ last.history.val, P fr := by
  induction trace with
  | nil => exact first
  | cons step _ ih =>
    refine ih (fun fr' m => ?_) fun i m => later i (List.mem_cons_of_mem _ m)
    rcases step_frames step fr' m with ⟨orig, om, cmp⟩ | brought
    · exact compact orig fr' (first orig om) cmp
    · exact later _ List.mem_cons_self _ fr' brought

/-! ## What the held claims say -/

/-- What the server decided from at a stamp: a service, subject and snapshot token. -/
abbrev World := context.Stamp → Basis → Prop

/-- Every reply that reaches the client is one the server gave, with the rules it had. -/
def Sincere (world : World) (inputs : List Input) : Prop :=
  ∀ t r now, .receive t r now ∈ inputs → ∃ b, world r.stamp b ∧ Served b r

/-- The rules of this frame's stamp give every verdict it claims. -/
def Honest (world : World) (fr : client.Frame) : Prop :=
  ∃ b, world fr.stamp b ∧ ∀ c ∈ fr.contexts.val, ∀ k ∈ c.claims.val, Holds b k

theorem projected_from {project raws xs} (h : ProjectedInOrder project raws xs) : ∀ x ∈ xs, ∃ raw ∈ raws, project raw (some x) := by
  induction h with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | kept one _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, one⟩
    · obtain ⟨raw, mr, h⟩ := ih x m; exact ⟨raw, List.mem_cons_of_mem _ mr, h⟩
  | dropped _ _ ih => intro x m; obtain ⟨raw, mr, h⟩ := ih x m; exact ⟨raw, List.mem_cons_of_mem _ mr, h⟩

theorem believed {cat keys profile raw p} (h : ProjectsContext cat keys profile raw (some p)) : Expands cat keys profile raw (some p) := by
  rcases h with ⟨_, h⟩ | ⟨_, bad⟩
  · exact h
  · cases bad

theorem from_reply_honest {world : World} {rules cat r fr} (at_ : world r.stamp rules) (served : Served rules r) (h : FromReply cat r fr) :
    Honest world fr := by
  obtain ⟨stamp, _, ⟨_, once⟩, _, each⟩ := h
  refine ⟨rules, stamp ▸ at_, fun c m => ?_⟩
  obtain ⟨raw, mr, step⟩ := each c m
  exact expanded_true served once mr (believed step)

theorem leaves_honest {world : World} {rules cat r fr} (at_ : world r.stamp rules) (served : Served rules r) (h : Leaves cat r fr) :
    Honest world fr :=
  from_reply_honest at_ served h.toFromReply

theorem honest_compact {world : World} {fr fr' : client.Frame} (h : Honest world fr) (cmp : CompactsFrame fr fr') :
    Honest world fr' := by
  obtain ⟨b, at_, all⟩ := h
  exact ⟨b, cmp.1 ▸ at_, fun c m => all c (cmp.2.2.subset m)⟩

/-- **Everything the client holds is true**, after any finite run of calls in any order. -/
theorem history_honest {world : World} {c inputs outputs last} (trace : Trace ClientHistory.Law c inputs outputs last)
    (empty : c.history.val = []) (sincere : Sincere world inputs) : ∀ fr ∈ last.history.val, Honest world fr := by
  refine held trace (fun _ _ => honest_compact) (by simp [empty]) ?_
  rintro i m cat fr ⟨t, r, now, rfl, fromR⟩
  obtain ⟨rules, at_, served⟩ := sincere t r now m
  exact from_reply_honest at_ served fromR

/-! ## The held history is safe to search -/

theorem expansion_neat {cat sets profile anchor gs total claims} (parsed : ∀ g ∈ gs, Parsed g)
    (h : Expansion cat sets profile anchor gs [] total claims) : ∀ k ∈ claims, Neat k.region := by
  intro k m
  obtain ⟨g, mg, _, _, _, _, region⟩ := (expansion_origin h m).resolve_left (by simp)
  rw [region]; exact (parsed g mg).neat

/-- A frame whose contexts can be searched without a bad name. -/
def Tidy (fr : client.Frame) : Prop :=
  fr.contexts.val.length ≤ ReceiptLimit ∧ ∀ c ∈ fr.contexts.val, Canonical c.anchor ∧
    ∀ k ∈ c.claims.val, Neat k.region

theorem from_reply_tidy {cat r fr} (arrived : Received r.contexts.val) (h : FromReply cat r fr) : Tidy fr := by
  obtain ⟨_, _, ⟨few, _⟩, le, each⟩ := h
  refine ⟨Nat.le_trans le few, fun c m => ?_⟩
  obtain ⟨raw, mr, step⟩ := each c m
  obtain ⟨anchor, h⟩ := believed step
  exact ⟨anchor ▸ (arrived raw mr).1, expansion_neat (arrived raw mr).2 h⟩

theorem leaves_tidy {cat r fr} (arrived : Received r.contexts.val) (h : Leaves cat r fr) : Tidy fr :=
  from_reply_tidy arrived h.toFromReply

theorem tidy_compact {fr fr' : client.Frame} (h : Tidy fr) (cmp : CompactsFrame fr fr') : Tidy fr' :=
  ⟨Nat.le_trans cmp.2.2.length_le h.1, fun c m => h.2 c (cmp.2.2.subset m)⟩

theorem history_tidy {c inputs outputs last} (trace : Trace ClientHistory.Law c inputs outputs last)
    (empty : c.history.val = []) (arrived : ∀ i ∈ inputs, Arrives i) : ∀ fr ∈ last.history.val, Tidy fr := by
  refine held trace (fun _ _ => tidy_compact) (by simp [empty]) ?_
  rintro i m cat fr ⟨t, r, now, rfl, fromR⟩
  exact from_reply_tidy (arrived _ m) fromR

/-- One call adds at most one frame. -/
theorem history_length {c inputs outputs last} (trace : Trace ClientHistory.Law c inputs outputs last) (state : WellState c) :
    last.history.val.length ≤ c.history.val.length + inputs.length := by
  induction trace with
  | nil => simp
  | @cons _ i o _ _ _ step _ ih =>
    obtain ⟨next, _, grow, _, _⟩ := step.preserves state
    have charge : (Charged i o.1).length ≤ 1 := by
      refine Nat.le_trans (Charged.sublist i o.1).length_le ?_
      cases i <;> simp [Deliveries]
    have := ih next
    simp only [List.length_cons]; omega

/-- Up to 2³⁸ frames whose claims fit in memory can be searched without overflow. -/
theorem tidy_clean {h : List client.Frame} (tidy : ∀ fr ∈ h, Tidy fr) (short : h.length ≤ 2 ^ 38) (held : Advice.InMemory h) : Advice.Clean h := by
  have each : ∀ c ∈ Advice.Contexts h, ∃ fr ∈ h, c ∈ fr.contexts.val := fun c m => List.mem_flatMap.mp m
  have total : (Advice.Contexts h).length ≤ h.length * ReceiptLimit := by
    unfold Advice.Contexts
    clear each short held
    induction h with
    | nil => simp
    | cons fr h ih =>
      have := (tidy fr List.mem_cons_self).1
      have := ih fun fr m => tidy fr (List.mem_cons_of_mem _ m)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  have size : UScalarTy.Usize.size = 2 ^ 64 := by decide
  have limit : ReceiptLimit = 4096 := rfl
  refine ⟨held, fun c m => ?_, fun c m => ?_, ?_, ?_⟩
  · obtain ⟨fr, mf, mc⟩ := each c m; exact ((tidy fr mf).2 c mc).2
  · obtain ⟨fr, mf, mc⟩ := each c m; exact ((tidy fr mf).2 c mc).1
  · rw [limit] at total; rw [size]; omega
  · unfold Advice.Holdable; rw [size]; omega

/-- **Advice can always be read out of a received history** of up to 2³⁸ calls that fits in memory. -/
theorem history_clean {c inputs outputs last} (trace : Trace ClientHistory.Law c inputs outputs last) (state : WellState c)
    (empty : c.history.val = []) (arrived : ∀ i ∈ inputs, Arrives i) (calls : inputs.length ≤ 2 ^ 38)
    (held : Advice.InMemory last.history.val) : Advice.Clean last.history.val := by
  have short := history_length trace state
  rw [empty] at short
  simp only [List.length_nil, Nat.zero_add] at short
  exact tidy_clean (history_tidy trace empty arrived) (Nat.le_trans short calls) held

#print axioms expanded_true
#print axioms history_honest
#print axioms history_clean
end AuthzProof.ClientTruth
