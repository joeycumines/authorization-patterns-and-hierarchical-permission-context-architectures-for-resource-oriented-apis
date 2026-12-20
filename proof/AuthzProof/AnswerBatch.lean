module
public import AuthzProof.AnswerSingular

/-! A batch settles each item as its singular method would, then answers for all of them (§4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false
namespace AuthzProof.Answer
open Triple RequestTree Alternation
open Scan (First)
open CheckPreview Selectors Hierarchy Decision
attribute [local spec 1] RequestTree.any

theorem key_spec (m) : ⦃⌜True⌝⦄ server.method_key m ⦃⇓? t => ⌜t = ServerHelpers.methodKeySpec m⌝⦄ :=
  lawful ⟨_, ServerHelpers.method_key_exact m, rfl⟩
theorem missing_spec (cs) : ⦃⌜True⌝⦄ server.has_missing cs ⦃⇓? b => ⌜b = true ↔ Case.Missed cs.val⌝⦄ :=
  lawful (ServerScanTotals.has_missing_exact cs)
theorem selects_spec (r : policy.Rule) (key) : ⦃⌜True⌝⦄ policy.Rule.selects r key ⦃⇓? b => ⌜b = true ↔ key ∈ r.keys.val⌝⦄ :=
  lawful ⟨_, ruleLaws.selects r key, by simp⟩
theorem effect_eq_spec (a b : policy.Effect) : ⦃⌜True⌝⦄ policy.Effect.Insts.CoreCmpPartialEqEffect.eq a b
    ⦃⇓? r => ⌜r = true ↔ a = b⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases a <;> cases b <;> cases e <;> simp [policy.Effect.read_discriminant]
theorem touch_spec (p n) : ⦃⌜True⌝⦄ server.scopes_touch p n ⦃⇓? b => ⌜b = true ↔ ScopesTouchP p n⌝⦄ :=
  lawful (scopes_touch_exact p n)
theorem empty_spec {α : Type} (v : alloc.vec.Vec α) : ⦃⌜True⌝⦄ alloc.vec.Vec.is_empty v ⦃⇓? b => ⌜b = true ↔ v.val = []⌝⦄ :=
  partial_iff.mpr fun _ _ e => by unfold alloc.vec.Vec.is_empty at e; cases e; simp
theorem status_clone_spec (s : server.Status) : ⦃⌜True⌝⦄ server.Status.Insts.CoreCloneClone.clone s ⦃⇓? t => ⌜t = s⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    unfold server.Status.Insts.CoreCloneClone.clone at e
    obtain ⟨c, m, r, d, p, n⟩ := s
    cases c <;> simp [server.Code.Insts.CoreCloneClone.clone, textClone, bind_ok] at e <;> exact e.symm
theorem text_clone_spec (s : name.Text) : ⦃⌜True⌝⦄ name.Text.Insts.CoreCloneClone.clone s ⦃⇓? t => ⌜t = s⌝⦄ :=
  lawful ⟨_, textClone s, rfl⟩
attribute [local spec high] text_clone_spec
theorem exactly_spec (n : name.Name) : ⦃⌜True⌝⦄ domain.Pattern.exactly n ⦃⇓? p => ⌜p.atoms.val = n.segments.val.map .Literal⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : Iter name.Text × alloc.vec.Vec domain.Atom) => domain.Pattern.exactly_loop.body x.1 x.2)
    (fun x => ∃ before, n.segments.val = before ++ x.1.remaining ∧ x.2.val = before.map .Literal)
    (fun v => v.val = n.segments.val.map .Literal)
    (by
      rintro ⟨it, v⟩ ⟨before, same, out⟩
      dsimp only at same out ⊢
      unfold domain.Pattern.exactly_loop.body
      returned
      · rw [same, Next.last ‹_› ‹_›, List.append_nil]; exact out
      · exact ⟨before ++ [_], by rw [same, Next.more ‹_› ‹_›]; exact (List.append_assoc _ [_] _).symm, by simp [*]⟩)
  unfold domain.Pattern.exactly domain.Pattern.exactly_loop
  returned [walk]
  exact ⟨[], by simp_all, rfl⟩

/-- A denial that names no resource. -/
theorem nameless {d key : name.Text} {s : List Std.U8} {st} (none : s = []) (h : ∃ r, Shown s r ∧ Denial d key r st) :
    Denial d key [] st := by obtain ⟨r, hr, h⟩ := h; subst none; cases shown_nil hr; exact h

attribute [local spec high] key_spec missing_spec selects_spec effect_eq_spec touch_spec empty_spec status_clone_spec exactly_spec
  parent_spec pattern_clone_spec is_root_spec invalid_spec not_found_spec aborted_spec denied_spec

section
variable (k : Case)

/-! ## Where the items live -/

/-- A pattern whose rows sit at the service root, or are the root's. -/
def Low (target : descriptor.Target) (p : domain.Pattern) : Prop := match target with
  | .Root => True
  | .Parent _ => p.atoms.val = []
  | _ => above p.atoms.val = []

theorem binds_at_root_spec (b : descriptor.Binding) : ⦃⌜True⌝⦄ server.binds_at_root b ⦃⇓? r => ⌜r = true ↔ Case.AtRoot b⌝⦄ := by
  have walk := seek_all (Low b.target) (last := (· = true))
    (body := fun it => server.binds_at_root_loop.body b.target it)
    (by
      intro it
      unfold server.binds_at_root_loop.body
      returned
      all_goals first
        | exact .inl ⟨Next.last ‹_› ‹_›, rfl⟩
        | (refine .inr ⟨_, _, Next.more ‹_› ‹_›, ?_, rfl⟩; simp_all [Low]; done)
        | (refine ⟨_, Next.more ‹_› ‹_›, ?_⟩; simp_all [Low]; done))
    b.patterns.val
  refine partial_iff.mpr fun _ r e => ?_
  unfold server.binds_at_root server.binds_at_root_loop at e
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok] at e
  rcases of_ok walk trivial e with ⟨yes, rfl⟩ | ⟨⟨p, m, no⟩, rfl⟩
  · exact ⟨fun _ => yes, fun _ => rfl⟩
  · exact ⟨nofun, fun h => (no (h p m)).elim⟩

theorem items_at_root_spec : ⦃⌜True⌝⦄ server.items_at_root k.method ⦃⇓? r => ⌜r = true ↔ k.ItemsAtRoot⌝⦄ := by
  have at' := binds_at_root_spec
  have walk := loop_partial
    (body := fun (x : Iter descriptor.Requirement × Bool) => server.items_at_root_loop.body x.1 x.2)
    (fun x => ∃ before, k.method.requirements.val = before ++ x.1.remaining ∧
      (x.2 = true ↔ ∃ r ∈ before, r.binding.per_item = true) ∧ ∀ r ∈ before, r.binding.per_item = true → Case.AtRoot r.binding)
    (fun b => b = true ↔ (∃ r ∈ k.method.requirements.val, r.binding.per_item = true) ∧
      ∀ r ∈ k.method.requirements.val, r.binding.per_item = true → Case.AtRoot r.binding)
    (by
      rintro ⟨it, seen⟩ ⟨before, same, flag, ok⟩
      dsimp only at same flag ok ⊢
      unfold server.items_at_root_loop.body
      returned [at']
      all_goals clear at'
      case vc1.success.h_1 =>
        have all : before = k.method.requirements.val := by rw [same, Next.last ‹_› ‹_›, List.append_nil]
        subst all
        rw [flag]; exact ⟨fun h => ⟨h, ok⟩, fun h => h.1⟩
      all_goals
        rw [Next.more ‹_› ‹_›] at same
        first
        | (rw [same]; grind)
        | (refine ⟨before ++ [_], by rw [same]; exact (List.append_assoc _ [_] _).symm, ?_, ?_⟩ <;> grind))
  unfold server.items_at_root server.items_at_root_loop
  returned [walk, at']
  all_goals clear walk at'
  all_goals simp_all [Case.ItemsAtRoot]

/-- The region a batch settled on, if any. -/
def InRegion (plan : request.Plan) (o : Option domain.Pattern) : Prop := ∀ p, k.Region plan p ↔ o = some p

theorem region_spec (plan : request.Plan) : ⦃⌜True⌝⦄ server.batch_region k.method plan ⦃⇓? o => ⌜InRegion k plan o⌝⦄ := by
  have root := items_at_root_spec k
  unfold server.batch_region
  returned [root]
  all_goals clear root
  all_goals intro p
  all_goals simp_all [Case.Region]
  · exact ⟨fun h => pattern_same h.symm, fun h => h ▸ rfl⟩
  · exact ⟨fun h => pattern_same (by simp_all), fun h => h ▸ ‹_›⟩
  · exact eq_comm

/-! ## What may be said of a name that cannot bind -/

open scoped Classical in
/-- One check's share of the proof that the caller could reach the item. -/
def Reached (region : domain.Pattern) (c : request.Check) : Prop :=
  if c.target = .Root then ∃ root, root.atoms.val = [] ∧ k.Universal c.permission.key root
  else (∀ r ∈ k.rules.val, ¬ (r.effect = .Forbid ∧ c.permission.key ∈ r.keys.val ∧ ScopesTouchP region r.scope)) ∧
    k.Proven c.permission.key region

theorem reached_root {region c} (h : c.target = .Root)
    (u : k.Universal c.permission.key ⟨alloc.vec.Vec.new domain.Atom⟩) : Reached k region c := by
  unfold Reached; rw [ite_eq_left h]; exact ⟨_, rfl, u⟩
theorem reached_root' {region c} (h : c.target = .Root) (r : Reached k region c) :
    k.Universal c.permission.key ⟨alloc.vec.Vec.new domain.Atom⟩ := by
  unfold Reached at r; rw [ite_eq_left h] at r
  obtain ⟨q, e, u⟩ := r
  cases pattern_same (p := q) (q := ⟨alloc.vec.Vec.new domain.Atom⟩) e; exact u
theorem reached_below {region c} (h : ¬ c.target = .Root) : Reached k region c ↔
    (∀ r ∈ k.rules.val, ¬ (r.effect = .Forbid ∧ c.permission.key ∈ r.keys.val ∧ ScopesTouchP region r.scope)) ∧
      k.Proven c.permission.key region := by unfold Reached; rw [ite_eq_right h]

variable {B : Slice store.Boundary} (hB : B.val = k.boundaries)
include hB

theorem holds_below_spec (key region) : ⦃⌜True⌝⦄ server.holds_below k.rules B key region
    ⦃⇓? b => ⌜b = true ↔ (∀ r ∈ k.rules.val, ¬ (r.effect = .Forbid ∧ key ∈ r.keys.val ∧ ScopesTouchP region r.scope)) ∧
      k.Proven key region⌝⦄ := by
  have all := universal_spec k
  have hidden := private_spec k hB
  have walk := seek_all (fun r : policy.Rule => ¬ (r.effect = .Forbid ∧ key ∈ r.keys.val ∧ ScopesTouchP region r.scope))
    (last := fun b => b = true ↔ k.Proven key region)
    (body := fun it => server.holds_below_loop.body k.rules B key region it)
    (by
      intro it
      unfold server.holds_below_loop.body
      returned [all, hidden]
      all_goals clear all hidden
      all_goals first
        | (refine .inl ⟨Next.last ‹_› ‹_›, ?_⟩
           simp only [Case.Proven]
           first
           | (have secret := ‹_ ↔ k.Private _ _›
              have every := (‹_ ↔ k.Universal _ _›).mp ‹_›
              rw [← secret]; simp [every]; done)
           | (have every := mt (‹_ ↔ k.Universal _ _›).mpr ‹_›
              simp [every]))
        | (refine .inr ⟨_, _, Next.more ‹_› ‹_›, ?_, rfl⟩; grind)
        | (refine ⟨_, Next.more ‹_› ‹_›, ?_⟩; grind))
    k.rules.val
  unfold server.holds_below server.holds_below_loop
  returned [walk]
  grind

theorem may_spec (plan : request.Plan) (item : request.Item) (o) (here : InRegion k plan o) : ⦃⌜True⌝⦄
    server.may_report_unbindable o item k.rules B ⦃⇓? b => ⌜b = true ↔ k.MayReport plan item⌝⦄ := by
  have all := universal_spec k
  have below := holds_below_spec k hB
  have walk := fun region xs => seek_all (Reached k region) (last := fun b => b = true ↔ item.checks.val ≠ [] ∨ item.address.isSome)
    (body := fun it => server.may_report_unbindable_loop.body region item.checks item.address k.rules B it)
    (by
      intro it
      unfold server.may_report_unbindable_loop.body
      returned [all, below]
      all_goals clear all below
      case vc1 => exact .inl ⟨Next.last ‹_› ‹_›, by simp_all; rfl⟩
      case vc2 => exact .inl ⟨Next.last ‹_› ‹_›, by simp_all⟩
      all_goals
        have step := Next.more ‹_› ‹_›
        have at' := ‹_ ↔ request.Check.target _ = descriptor.Target.Root›
        first
        | (have every := ‹_ ↔ k.Universal _ _›
           have root := at'.mp ‹_›
           first
           | exact ⟨_, step, not_not_intro (reached_root k root (every.mp ‹_›))⟩
           | exact .inr ⟨_, _, step, fun h => ‹¬ _› (every.mpr (reached_root' k root h)), rfl⟩)
        | (have every := ‹_ ↔ _ ∧ k.Proven _ _›
           have other := mt at'.mpr ‹_›
           first
           | exact ⟨_, step, not_not_intro ((reached_below k other).mpr (every.mp ‹_›))⟩
           | exact .inr ⟨_, _, step, fun h => ‹¬ _› (every.mpr ((reached_below k other).mp h)), rfl⟩))
    xs
  unfold server.may_report_unbindable server.may_report_unbindable_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  returned [walk]
  all_goals clear walk all below
  · exact ⟨nofun, fun ⟨p, h, _⟩ => by cases ‹o = none› ▸ (here p).mp h⟩
  · rename_i region some' _
    have only : k.Region plan region := (here _).mpr some'
    have same : ∀ p, k.Region plan p → p = region := fun p h => Option.some.inj (((here p).mp h).symm.trans some')
    rintro (⟨yes, flag⟩ | ⟨⟨c, m, no⟩, rfl⟩)
    · rw [flag]; exact ⟨fun any => ⟨_, only, any, yes⟩, fun ⟨_, _, any, _⟩ => any⟩
    · refine ⟨nofun, fun ⟨p, h, _, every⟩ => (no ?_).elim⟩
      cases same p h; exact every c m

/-! ## One item -/

omit hB in
/-- The first open check at or after `start`. -/
def FirstOpen (cs : List request.Check) (start : Nat) : Option Std.Usize → Prop
  | some i => start ≤ i.val ∧ (∃ c, cs[i.val]? = some c ∧ k.Open c) ∧
      ∀ j, start ≤ j → j < i.val → ∀ c, cs[j]? = some c → ¬ k.Open c
  | none => ∀ j, start ≤ j → ∀ c, cs[j]? = some c → ¬ k.Open c

omit hB in
theorem split_at {xs : List α} {i : Nat} {x} (h : xs[i]? = some x) :
    xs = xs.take i ++ x :: xs.drop (i + 1) ∧ (xs.take i).length = i := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨by rw [← e, ← List.drop_eq_getElem_cons l, List.take_append_drop], List.length_take_of_le (Nat.le_of_lt l)⟩

omit hB in
theorem opens {k : Case} {c : request.Check} {cs : List request.Check} {i : Std.Usize} {n} (h : FirstOpen k cs n (some i)) (hc : cs[i.val]? = some c) : k.Open c := by
  obtain ⟨_, ⟨d, hd, op⟩, _⟩ := h; cases hc.symm.trans hd; exact op

omit hB in
theorem none_after {k : Case} {cs : List request.Check} {i : Std.Usize} {n} (e : i.val = n) (h : FirstOpen k cs i.val none) :
    ∀ st, ¬ k.FirstDenial k.Open (cs.drop n) st := by
  rintro st ⟨d, f, _⟩
  obtain ⟨j, l, e'⟩ := List.mem_iff_getElem.mp f.mem
  exact h (n + j) (by omega) d (by rw [← List.getElem?_drop, List.getElem?_eq_getElem l, e']) f.1

omit hB in
theorem some_after {k : Case} {cs : List request.Check} {i o : Std.Usize} {n d st} (e : i.val = n) (h : FirstOpen k cs i.val (some o))
    (hd : cs[o.val]? = some d) (deny : k.CheckDenial d st) : k.FirstDenial k.Open (cs.drop n) st := by
  obtain ⟨low, ⟨d', hd', op⟩, before⟩ := h
  cases hd.symm.trans hd'
  have at'' : (cs.drop n)[o.val - n]? = some d := by rw [List.getElem?_drop, show n + (o.val - n) = o.val by omega]; exact hd
  refine ⟨d, ⟨op, _, _, (split_at at'').1, fun x m => ?_⟩, deny⟩
  obtain ⟨j, l, e'⟩ := List.mem_iff_getElem.mp m
  rw [List.length_take] at l
  refine before (n + j) (by omega) (by omega) x ?_
  rw [← List.getElem?_drop, ← e', List.getElem_take]; exact List.getElem?_eq_getElem _


omit hB in
theorem some_first {k : Case} {cs : List request.Check} {o : Std.Usize} {d st} (h : FirstOpen k cs 0 (some o))
    (hd : cs[o.val]? = some d) (deny : k.CheckDenial d st) : k.FirstDenial k.Open cs st :=
  some_after (i := (⟨0, by decide⟩ : Std.Usize)) (n := 0) rfl h hd deny
omit hB in
theorem none_first {k : Case} {cs : List request.Check} (h : FirstOpen k cs 0 none) : ∀ st, ¬ k.FirstDenial k.Open cs st :=
  none_after (i := (⟨0, by decide⟩ : Std.Usize)) (n := 0) rfl h

theorem item_spec (plan : request.Plan) (item : request.Item) (o) (here : InRegion k plan o)
    (c : descriptor.Catalog) (same : c = k.srv.catalog)
    (regular : ∀ m ∈ c.methods.val, ∀ r ∈ m.requirements.val, Regular r.binding.patterns.val) : ⦃⌜True⌝⦄
    server.item_status c k.method o item k.caller k.rules B k.errors k.domain k.key ⦃⇓? s => ⌜k.ItemStatus plan item s⌝⦄ := by
  have may := may_spec k hB plan item o here
  have cred := credential_spec k item.checks.deref
  have miss := miss_spec k hB c same item.checks.deref regular
  have bound := bound_spec k hB item.checks.deref
  have open' : ∀ start, ⦃⌜True⌝⦄ server.pending_index_after k.method item.checks.deref start k.rules k.errors
      ⦃⇓? o => ⌜FirstOpen k item.checks.val start.val o⌝⦄ := fun start => pending_spec k item.checks.deref start
  have deny := denial_spec k
  have unbound := lawful (ServerScans.item_unbound_exact item)
  have walk := fun xs : List request.Check => seek Case.Unbound (last := fun st => Denial k.domain k.key [] st) (hit := k.CheckDenial)
    (body := fun it => server.item_status_loop.body k.domain k.key it)
    (by
      intro it
      unfold server.item_status_loop.body
      returned [deny]
      all_goals clear deny
      all_goals first
        | exact .inl ⟨Next.last ‹_› ‹_›, nameless rfl ‹_›⟩
        | (have bare := ‹request.Check.address _ = request.Address.Unbound›
           refine .inr ⟨_, _, Next.more ‹_› ‹_›, bare, ?_⟩
           have said := ‹k.CheckDenial _ _›
           rw [← bare] at said; exact said)
        | exact ⟨_, Next.more ‹_› ‹_›, bound_of ‹request.Check.address _ = _› (by simp)⟩)
    ⟨xs⟩
  unfold server.item_status server.item_denial server.pending_index server.item_status_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  returned [may, cred, miss, bound, open', deny, unbound, walk]
  all_goals clear may cred miss bound open' deny unbound walk
  all_goals
    have missed := ‹_ ↔ Case.Missed _›
    have excluded := ‹Tells (k.FirstDenial k.Excluded _) _›
  -- A credential that does not cover the item, then a name that resolved to nothing.
  all_goals first
    | exact .stop excluded
    | refine .go excluded ?_
  all_goals first
    | exact .yes (missed.mp ‹_›) (.stop ‹Tells (k.FirstDenial (fun c => ¬ k.Discloses c) _) (some _)›)
    | exact .yes (missed.mp ‹_›) (.go ‹Tells (k.FirstDenial (fun c => ¬ k.Discloses c) _) none› ⟨_, ‹Missing _ _›, rfl⟩)
    | refine .no (mt missed.mpr ‹_›) ?_
  all_goals have denied := ‹Tells (k.FirstDenial (fun c => ¬ Case.Unbound c ∧ k.Refused c) _) _›
  all_goals first
    | exact .stop denied
    | refine .go denied ?_
  all_goals first
    | exact .stop (some_first ‹FirstOpen _ _ _ (some _)› ‹_› ‹_›)
    | refine .go (none_first ‹FirstOpen _ _ _ none›) ?_
  all_goals have loose := ‹_ ↔ item.address = some request.Address.Unbound ∨ _›
  all_goals first
    | refine .yes (loose.mp ‹_›) ?_
    | refine .no (mt loose.mpr ‹_›) ?_
  all_goals first
    | exact .yes (‹_ ↔ k.MayReport _ _›.mp ‹_›) ⟨_, ‹Invalid _ _›, rfl⟩
    | exact .yes ‹_› ⟨_, ‹Invalid _ _›, rfl⟩
    | exact .no ‹_› rfl
    | (refine .no (mt ‹_ ↔ k.MayReport _ _›.mpr ‹_›) ?_
       rcases ‹_ ∨ _› with ⟨no, st⟩ | ⟨c, first', st⟩
       · exact .go (fun st ⟨c, f, _⟩ => no c f.mem f.1) ⟨_, st, rfl⟩
       · exact .stop ⟨c, first', st⟩)

/-! ## Every item -/

/-- One status for each item so far. -/
def Settles (plan : request.Plan) (items : List request.Item) (ss : List (Option server.Status)) : Prop :=
  ss.length = items.length ∧ ∀ (i : Nat) item s, items[i]? = some item → ss[i]? = some s → k.ItemStatus plan item s

omit hB in
theorem Settles.add {k : Case} {plan items ss item s} (h : Settles k plan items ss) (one : k.ItemStatus plan item s) :
    Settles k plan (items ++ [item]) (ss ++ [s]) := by
  obtain ⟨len, each⟩ := h
  refine ⟨by simp [len], fun i x y hx hy => ?_⟩
  rcases Nat.lt_trichotomy i items.length with l | rfl | l
  · rw [List.getElem?_append_left l] at hx
    rw [List.getElem?_append_left (len ▸ l)] at hy
    exact each i x y hx hy
  · simp at hx; rw [← len] at hy; simp at hy; subst hx; subst hy; exact one
  · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx

theorem statuses_spec (plan : request.Plan) (o) (here : InRegion k plan o) (c : descriptor.Catalog) (same : c = k.srv.catalog)
    (regular : ∀ m ∈ c.methods.val, ∀ r ∈ m.requirements.val, Regular r.binding.patterns.val) (it : Iter request.Item) :
    ⦃⌜True⌝⦄ server.authorize_batch_loop0 it c k.method k.caller k.rules B k.errors k.domain k.key o
      (alloc.vec.Vec.new (Option server.Status)) ⦃⇓? v => ⌜Settles k plan it.remaining v.val⌝⦄ := by
  have one := fun item => item_spec k hB plan item o here c same regular
  unfold server.authorize_batch_loop0
  refine loop_partial (fun x => ∃ before, it.remaining = before ++ x.1.remaining ∧ Settles k plan before x.2.val)
    _ ?_ _ ⟨[], rfl, rfl, by simp⟩
  rintro ⟨i, v⟩ ⟨before, e, h⟩
  dsimp only at e h ⊢
  unfold server.authorize_batch_loop0.body
  returned [one]
  all_goals clear one
  · rw [e, Next.last ‹_› ‹_›, List.append_nil]; exact h
  · refine ⟨before ++ [_], by rw [e, Next.more ‹_› ‹_›]; exact (List.append_assoc _ [_] _).symm, ?_⟩
    have grown := ‹(_ : List (Option server.Status)) = v.val ++ [_]›
    exact grown ▸ h.add ‹k.ItemStatus _ _ _›

omit hB
theorem effect_spec (item : request.Item) : ⦃⌜True⌝⦄ server.item_effect k.method item ⦃⇓? e => ⌜e = k.effect item⌝⦄ := by
  have row := lawful (Q := fun t => t = Case.target item) ⟨_, ServerScans.item_target_exact item, rfl⟩
  have kind := kind_spec k
  unfold server.item_effect
  returned [row, kind]
  all_goals clear row kind
  all_goals simp_all [Case.effect]
  all_goals first
    | simp [← ‹_ = Case.target item›, ← ‹_ = k.kind›]
    | simp [← ‹_ = Case.target item›]

theorem effects_spec (items : Slice request.Item) : ⦃⌜True⌝⦄ server.batch_effects k.method items
    ⦃⇓? v => ⌜v.val = items.val.filterMap k.effect⌝⦄ := by
  have one := effect_spec k
  have walk := loop_partial
    (body := fun (x : Iter request.Item × alloc.vec.Vec server.Effect) => server.batch_effects_loop.body k.method x.1 x.2)
    (fun x => ∃ before, items.val = before ++ x.1.remaining ∧ x.2.val = before.filterMap k.effect)
    (fun v => v.val = items.val.filterMap k.effect)
    (by
      rintro ⟨it, v⟩ ⟨before, e, h⟩
      dsimp only at e h ⊢
      unfold server.batch_effects_loop.body
      returned [one]
      all_goals clear one
      · rw [e, Next.last ‹_› ‹_›, List.append_nil]; exact h
      all_goals
        refine ⟨before ++ [_], by rw [e, Next.more ‹_› ‹_›]; exact (List.append_assoc _ [_] _).symm, ?_⟩
        have e := ‹_ = k.effect _›
        first
        | (rw [List.filterMap_append, ← h]; simp [← e, ‹_ = none›]; done)
        | (have grown := ‹(_ : List server.Effect) = v.val ++ [_]›
           rw [grown, List.filterMap_append, ← h]; simp [← e, ‹_ = some _›]))
  unfold server.batch_effects server.batch_effects_loop
  returned [walk]
  exact ⟨[], by simp_all, rfl⟩

/-- The answer an outcome makes. -/
def closed (os : alloc.vec.Vec server.Obligation) : core.result.Result server.Outcome server.Status → Reply
  | .Ok o => .Ok ⟨os, .Complete o⟩
  | .Err s => .Err s

/-! ## All or nothing -/

/-- What the failures so far decide. -/
def Seen (plan : request.Plan) (seen : List (Option server.Status)) (malformed missing : Bool) : Prop :=
  (∀ st, some st ∈ seen → st.code ≠ .PermissionDenied) ∧
  (malformed = true ↔ plan.invalid = true ∨ ∃ st, some st ∈ seen ∧ st.code ≠ .NotFound) ∧
  (missing = true ↔ ∃ st, some st ∈ seen ∧ st.code = .NotFound)

theorem Seen.pass {plan seen a b} (h : Seen plan seen a b) : Seen plan (seen ++ [none]) a b := by
  simpa [Seen] using h
theorem Seen.fault {plan seen a b st} (h : Seen plan seen a b) (no : st.code ≠ .PermissionDenied) (other : st.code ≠ .NotFound) :
    Seen plan (seen ++ [some st]) true b := by unfold Seen at *; grind
theorem Seen.lost {plan seen a b st} (h : Seen plan seen a b) (e : st.code = .NotFound) :
    Seen plan (seen ++ [some st]) a true := by unfold Seen at *; grind

theorem atomic_spec (plan : request.Plan) (ss : Slice (Option server.Status)) : ⦃⌜True⌝⦄
    server.atomic_batch_outcome k.method ss plan k.domain k.key
    ⦃⇓? r => ⌜∀ os, os.val = [] → k.Atomic plan ss.val (closed os r)⌝⦄ := by
  have deny := batch_denial_spec
  have effects := effects_spec k
  unfold server.atomic_batch_outcome server.atomic_batch_outcome_loop
  refine loop_partial (fun x => Seen plan (ss.val.take x.2.2.val) x.1 x.2.1) _ ?_ _ (by simp [Seen])
  rintro ⟨malformed, missing, i⟩ h
  dsimp only at h ⊢
  unfold server.atomic_batch_outcome_loop.body
  returned [deny, effects]
  all_goals clear deny effects
  all_goals try have one := ‹ss.val[i.val]? = some _›
  all_goals try have far : (_ : UScalar .Usize).val = i.val + 1 := ‹_›
  all_goals try rw [far, take_more one]
  all_goals try have found := List.mem_of_getElem? one
  all_goals try have code := ‹server.Status.code _ = _›
  all_goals first
    | exact h.pass
    | exact h.lost code
    | exact h.fault (by rw [code]; exact nofun) (by rw [code]; exact nofun)
    | exact fun _ _ => .yes ⟨_, found, code⟩ ⟨_, ‹∃ r, _ ∧ Denial _ _ _ _›, rfl⟩
    | skip
  all_goals rw [take_all (Nat.not_lt.mp (show ¬ i.val < ss.val.length from ‹¬ i < _›))] at h
  all_goals intro os empty
  all_goals have fine : ¬ ∃ st, some st ∈ ss.val ∧ st.code = .PermissionDenied := fun ⟨st, m, c⟩ => h.1 st m c
  all_goals refine .no fine ?_
  all_goals first
    | exact .yes (h.2.1.mp ‹_›) ⟨_, ‹Invalid _ _›, rfl⟩
    | refine .no (mt h.2.1.mpr ‹_›) ?_
  · obtain ⟨st, m, _⟩ := h.2.2.mp ‹_›
    exact .yes ⟨st, m⟩ ⟨_, ‹Missing _ _›, rfl⟩
  · refine .no (fun ⟨st, m⟩ => ?_) ⟨_, _, rfl, empty, rfl, ‹_›, rfl⟩
    by_cases c : st.code = .NotFound
    · exact ‹¬ missing = true› (h.2.2.mpr ⟨st, m, c⟩)
    · exact ‹¬ malformed = true› (h.2.1.mpr (.inr ⟨st, m, c⟩))

/-! ## Some and not others -/

noncomputable def Kept (x : request.Item × Option server.Status) : Option server.Effect := match x.2 with
  | none => k.effect x.1
  | some _ => none
def Dropped (x : Option server.Status × Nat) : Option (Nat × server.Status) := x.1.map fun st => (x.2, st)

theorem zipped {ss : List (Option server.Status)} {i : Nat} {s} (h : ss[i]? = some s) : ss.zipIdx[i]? = some (s, i) := by
  rw [List.getElem?_zipIdx, h]; simp

theorem dropped_length (ss : List (Option server.Status)) (n : Nat) :
    ((ss.zipIdx n).filterMap Dropped).length ≤ ss.length ∧
    (((ss.zipIdx n).filterMap Dropped).length = ss.length ↔ none ∉ ss) := by
  induction ss generalizing n with
  | nil => simp
  | cons s ss ih =>
    have := ih (n + 1)
    cases s <;> simp only [List.zipIdx_cons, List.filterMap_cons, Dropped, Option.map_none, Option.map_some, List.length_cons, List.mem_cons] <;> grind

theorem partial_spec (plan : request.Plan) (ss : Slice (Option server.Status)) (len : ss.val.length = plan.items.val.length) :
    ⦃⌜True⌝⦄ server.partial_batch_outcome k.method ss plan k.domain
    ⦃⇓? r => ⌜∀ os, os.val = [.PartialBatch] → k.Partial plan ss.val (closed os r)⌝⦄ := by
  have one := effect_spec k
  have walk := loop_partial
    (body := fun (x : request.Plan × alloc.vec.Vec server.Effect × alloc.vec.Vec (Std.Usize × server.Status) × Std.Usize) =>
      server.partial_batch_outcome_loop.body k.method ss x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => x.1 = plan ∧ x.2.1.val = ((plan.items.val.zip ss.val).take x.2.2.2.val).filterMap (Kept k) ∧
      x.2.2.1.val.map (fun (i, st) => (i.val, st)) = (ss.val.zipIdx.take x.2.2.2.val).filterMap Dropped)
    (fun x => x.1 = plan ∧ x.2.1.val = (plan.items.val.zip ss.val).filterMap (Kept k) ∧
      x.2.2.val.map (fun (i, st) => (i.val, st)) = ss.val.zipIdx.filterMap Dropped)
    (by
      rintro ⟨q, es, fs, i⟩ ⟨same, kept, dropped⟩
      dsimp only at same kept dropped ⊢
      subst same
      unfold server.partial_batch_outcome_loop.body
      returned [one]
      all_goals clear one
      case vc2 =>
        have one := ‹ss.val[i.val]? = some _›
        have there := ‹q.items.val[i.val]? = some _›
        have pair : (q.items.val.zip ss.val)[i.val]? = some (_, none) := List.getElem?_zip_eq_some.mpr ⟨there, one⟩
        have e := ‹none = k.effect _›
        have far : (_ : UScalar .Usize).val = i.val + 1 := ‹_›
        rw [far, take_more pair, take_more (zipped one), List.filterMap_append, List.filterMap_append, ← kept, ← dropped]
        simp [Kept, Dropped, ← e]
      case vc3 =>
        have one := ‹ss.val[i.val]? = some _›
        have there := ‹q.items.val[i.val]? = some _›
        have pair : (q.items.val.zip ss.val)[i.val]? = some (_, none) := List.getElem?_zip_eq_some.mpr ⟨there, one⟩
        have e := ‹some _ = k.effect _›
        have grown := ‹(_ : List server.Effect) = es.val ++ [_]›
        have far : (_ : UScalar .Usize).val = i.val + 1 := ‹_›
        rw [far, take_more pair, take_more (zipped one), List.filterMap_append, List.filterMap_append, ← kept, ← dropped, grown]
        simp [Kept, Dropped, ← e]
      case vc4 =>
        have one := ‹ss.val[i.val]? = some _›
        obtain ⟨item, there⟩ : ∃ item, q.items.val[i.val]? = some item :=
          ⟨_, List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.mp one).1)⟩
        have pair : (q.items.val.zip ss.val)[i.val]? = some (item, _) := List.getElem?_zip_eq_some.mpr ⟨there, one⟩
        have grown := ‹(_ : List (Std.Usize × server.Status)) = fs.val ++ [_]›
        have far : (_ : UScalar .Usize).val = i.val + 1 := ‹_›
        rw [far, take_more pair, take_more (zipped one), List.filterMap_append, List.filterMap_append, ← kept, grown,
          List.map_append, dropped]
        simp_all [Kept, Dropped]
      case vc5 =>
        have over := Nat.not_lt.mp (show ¬ i.val < ss.val.length from ‹¬ i < _›)
        rw [take_all (by simp; omega)] at kept dropped
        exact ⟨trivial, kept, dropped⟩)
  unfold server.partial_batch_outcome server.partial_batch_outcome_loop
  returned [walk]
  all_goals clear walk
  all_goals
    obtain ⟨same, kept, dropped⟩ := ‹_ ∧ _ ∧ _›
    intro os only
    have count := congrArg List.length dropped
    rw [List.length_map] at count
    have all := (dropped_length ss.val 0).2
  · refine .yes (all.mp ?_) ⟨_, ‹Aborted _ _›, rfl⟩
    rw [← count, len, ← same]; exact congrArg UScalar.val ‹alloc.vec.Vec.len _ = _›
  · refine .no (fun none => ?_) (.yes (same ▸ ‹_ = true›) ⟨_, ‹Invalid _ _›, rfl⟩)
    exact ‹¬ alloc.vec.Vec.len _ = _› (UScalar.val_inj (by
      show _ = List.length _; rw [same, ← len, ← all.mpr none, ← count]; rfl))
  · refine .no (fun none => ?_) (.no (same ▸ ‹¬ _ = true›) ⟨_, _, rfl, only, rfl, ?_, ?_⟩)
    · exact ‹¬ alloc.vec.Vec.len _ = _› (UScalar.val_inj (by
        show _ = List.length _; rw [same, ← len, ← all.mpr none, ← count]; rfl))
    · rw [kept]; congr 1; funext ⟨item, s⟩; cases s <;> simp [Kept]
    · rw [dropped]; rfl

theorem partly_spec (plan : request.Plan) : ⦃⌜True⌝⦄ server.is_partial k.method plan ⦃⇓? b => ⌜b = true ↔ k.Partly plan⌝⦄ := by
  unfold server.is_partial
  returned
  all_goals simp_all [Case.Partly]

/-! ## The batch -/

theorem some_open {k : Case} {cs : List request.Check} {o} (h : FirstOpen k cs 0 o) (s : core.option.Option.is_some o = true) :
    ∃ c ∈ cs, k.Open c := by
  cases o with
  | none => cases s
  | some i => obtain ⟨_, ⟨c, hc, op⟩, _⟩ := h; exact ⟨c, List.mem_of_getElem? hc, op⟩
theorem none_open {k : Case} {cs : List request.Check} {o} (h : FirstOpen k cs 0 o) (s : ¬ core.option.Option.is_some o = true) :
    ¬ ∃ c ∈ cs, k.Open c := fun ⟨c, m, op⟩ => by
  cases o with
  | some i => exact s rfl
  | none =>
    obtain ⟨j, l, e⟩ := List.mem_iff_getElem.mp m
    exact h j (Nat.zero_le _) c (by rw [← e]; exact List.getElem?_eq_getElem l) op

theorem unsaid {k : Case} {plan : request.Plan} (h : plan.blank = none) : ¬ ∃ b, plan.blank = some b ∧ k.MayReport plan b := by
  simp [h]
theorem unreported {k : Case} {plan : request.Plan} {item} {b : Bool} (h : plan.blank = some item)
    (law : b = true ↔ k.MayReport plan item) (no : ¬ b = true) : ¬ ∃ b, plan.blank = some b ∧ k.MayReport plan b := by
  rintro ⟨x, e, m⟩; cases h.symm.trans e; exact no (law.mpr m)

theorem batch_spec (plan : request.Plan) {B : Slice store.Boundary} (hB : B.val = k.boundaries) (regular : k.Regular) : ⦃⌜True⌝⦄
    server.authorize_batch k.srv.catalog k.method plan k.caller k.rules B k.errors k.srv.handlers k.domain
    ⦃⇓? r => ⌜k.Batch plan r⌝⦄ := by
  have key : server.method_key k.method = .ok k.key := ServerHelpers.method_key_exact k.method
  have cred := credential_spec k
  have static := static_spec k hB
  have open' : ∀ cs : Slice request.Check, ⦃⌜True⌝⦄ server.pending_index k.method cs k.rules k.errors
      ⦃⇓? o => ⌜FirstOpen k cs.val 0 o⌝⦄ := fun cs => by unfold server.pending_index; exact pending_spec k cs _
  have partly := partly_spec k plan
  have serves := serves_spec k k.srv.handlers.partial_batches
  have region := region_spec k plan
  have may := fun o item => (partial_iff (P := True) (r := server.may_report_unbindable o item k.rules B)
    (Q := fun b => InRegion k plan o → (b = true ↔ k.MayReport plan item))).mpr
      fun _ _ e here => of_ok (may_spec k hB plan item o here) trivial e
  have walk := fun (it : Iter request.Item) o => (partial_iff (P := True)
    (r := server.authorize_batch_loop0 it k.srv.catalog k.method k.caller k.rules B k.errors k.domain k.key o (alloc.vec.Vec.new (Option server.Status)))
    (Q := fun v => InRegion k plan o → Settles k plan it.remaining v.val)).mpr
      fun _ _ e here => of_ok (statuses_spec k hB plan o here _ rfl regular it) trivial e
  have walk' : ∀ (it : Iter request.Item) o, ⦃⌜True⌝⦄
    server.authorize_batch_loop1 it k.srv.catalog k.method k.caller k.rules B k.errors k.domain k.key o (alloc.vec.Vec.new (Option server.Status))
    ⦃⇓? v => ⌜InRegion k plan o → Settles k plan it.remaining v.val⌝⦄ := walk
  have some' := fun ss => (partial_iff (P := True) (r := server.partial_batch_outcome k.method ss plan k.domain)
    (Q := fun r => ss.val.length = plan.items.val.length → ∀ os, os.val = [.PartialBatch] → k.Partial plan ss.val (closed os r))).mpr
      fun _ _ e len => of_ok (partial_spec k plan ss len) trivial e
  have all := atomic_spec k plan
  have deny := batch_denial_spec
  unfold server.authorize_batch
  simp only [core.slice.iter.iter_eq_ok, key, bind_ok]
  returned [cred, static, open', partly, serves, region, may, walk, walk', some', all, deny]
  all_goals clear cred static open' partly serves region may walk walk' some' all deny
  all_goals first
    | exact .stop ‹Tells (k.FirstDenial k.Excluded _) (some _)›
    | refine .go ‹Tells (k.FirstDenial k.Excluded _) none› ?_
  all_goals first
    | exact .stop ‹Tells (k.FirstDenial k.Refused _) (some _)›
    | refine .go ‹Tells (k.FirstDenial k.Refused _) none› ?_
  all_goals have first' := ‹FirstOpen _ _ _ _›
  all_goals first
    | exact .yes (some_open first' ‹_›) ⟨_, ‹∃ r, _ ∧ Denial _ _ _ _›, rfl⟩
    | refine .no (none_open first' ‹_›) ?_
  all_goals have part := ‹_ ↔ k.Partly plan›
  all_goals first
    | exact .yes ⟨part.mp ‹_›, mt (‹_ ↔ k.Serves _›).mpr ‹_›⟩ ⟨_, ‹∃ r, _ ∧ Denial _ _ _ _›, rfl⟩
    | refine .no (fun h => h.2 ((‹_ ↔ k.Serves _›).mp ‹_›)) ?_
    | refine .no (fun h => ‹¬ _ = true› (part.mpr h.1)) ?_
  all_goals have here := ‹InRegion k plan _›
  all_goals have bare := ‹_ ↔ plan.items.val = []›
  all_goals first
    | refine .yes (bare.mp ‹_›) ?_
    | refine .no (mt bare.mpr ‹_›) ?_
  all_goals try first
    | exact .yes ⟨_, ‹plan.blank = some _›, (‹InRegion k plan _ → (_ ↔ k.MayReport _ _)› here).mp ‹_›⟩ ⟨_, ‹Invalid _ _›, rfl⟩
    | exact .no (unsaid ‹plan.blank = none›) ⟨_, ‹∃ r, _ ∧ Denial _ _ _ _›, rfl⟩
    | exact .no (unreported ‹plan.blank = some _› (‹InRegion k plan _ → (_ ↔ k.MayReport _ _)› here) ‹_›) ⟨_, ‹∃ r, _ ∧ Denial _ _ _ _›, rfl⟩
  all_goals
    have settles := ‹InRegion k plan _ → Settles _ _ _ _› here
    refine ⟨_, settles.1, settles.2, ?_⟩
  all_goals
    rename_i r told v ended
    cases r <;> cases ended
  all_goals first
    | (have pushed := ‹(_ : List server.Obligation) = _ ++ [server.Obligation.PartialBatch]›
       exact .yes (part.mp ‹_›) (told settles.1 _ pushed))
    | exact .yes (part.mp ‹_›) (told settles.1 ⟨[.PartialBatch], by decide⟩ rfl)
    | exact .no (mt part.mpr ‹_›) (told (alloc.vec.Vec.new server.Obligation) rfl)
end
end AuthzProof.Answer
