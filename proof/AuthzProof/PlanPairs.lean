module
public import AuthzProof.BinderJson
public import AuthzProof.AddressBindingRanges
public import Mathlib.Data.List.Forall2

/-! §3.4. **One call under two views of its aliases.** The client binds a call with what
    it was told of the aliases, the server with what it looked up. Both plans ask for the
    same permissions, over the same supplied names, in the same places; only what the
    names resolve to may differ. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.PlanPairs
open Binder SchemaRules

/-! ## Lists in step -/

section
variable {α β : Type} {R : α → β → Prop}

theorem each_append {a b c d} (h : List.Forall₂ R a b) (k : List.Forall₂ R c d) : List.Forall₂ R (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | cons r _ ih => exact .cons r ih

theorem each_replicate {x y} (r : R x y) (n : Nat) : List.Forall₂ R (List.replicate n x) (List.replicate n y) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons r ih

theorem each_set {xs ys x y} (h : List.Forall₂ R xs ys) (r : R x y) (i : Nat) : List.Forall₂ R (xs.set i x) (ys.set i y) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons a t ih =>
    cases i with
    | zero => exact .cons r t
    | succ i => exact .cons a (ih i)

theorem each_at {xs ys x y} {i : Nat} (h : List.Forall₂ R xs ys) (a : xs[i]? = some x) (b : ys[i]? = some y) : R x y := by
  induction h generalizing i with
  | nil => simp at a
  | cons r _ ih =>
    cases i with
    | zero => simp at a b; subst a; subst b; exact r
    | succ i => exact ih (by simpa using a) (by simpa using b)

theorem each_dropLast {xs ys} (h : List.Forall₂ R xs ys) : List.Forall₂ R xs.dropLast ys.dropLast := by
  induction h with
  | nil => exact .nil
  | cons r t ih =>
    cases t with
    | nil => exact .nil
    | cons a b => exact .cons r ih

theorem each_map {xs ys} {f : α → α} {g : β → β} (h : List.Forall₂ R xs ys) (keep : ∀ x y, R x y → R (f x) (g y)) :
    List.Forall₂ R (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (keep _ _ r) ih

theorem each_mapLeft {xs ys} {f : α → α} (h : List.Forall₂ R xs ys) (keep : ∀ x y, R x y → R (f x) y) :
    List.Forall₂ R (xs.map f) ys := by simpa using each_map (g := id) h keep

theorem each_mapRight {xs ys} {g : β → β} (h : List.Forall₂ R xs ys) (keep : ∀ x y, R x y → R x (g y)) :
    List.Forall₂ R xs (ys.map g) := by simpa using each_map (f := id) h keep

theorem each_of {xs : List α} {ys : List β} (len : xs.length = ys.length) (h : ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → R x y) : List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons _ _ => cases len
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys => exact .cons (h 0 x y rfl rfl) (ih (Nat.succ.inj len) fun i a b p q => h (i + 1) a b (by simpa using p) (by simpa using q))
end

/-! ## Two plans in step -/

section
variable {E : Prop} {N : Str → request.Address → request.Address → Option request.Address → Prop}

/-- The same question about the same supplied name, whose addresses are `N`. The second plan also says what the name
    would stand for if it led nowhere, when its caller may not learn where it leads. If the first view hides nothing and
    looks up the names that the second one does (`E`), then both plans report the same permission. -/
structure Alike (E : Prop) (N : Str → request.Address → request.Address → Option request.Address → Prop) (c k : request.Check) : Prop where
  permission : c.permission = k.permission
  target : c.target = k.target
  supplied : c.supplied = k.supplied
  indirect : E → c.indirect = k.indirect
  shown : E → c.hidden = none
  reported : E → c.reported = k.reported
  address : N c.supplied c.address k.address k.hidden
  marked : ∀ ps, k.address = .Missing ps → k.missing = true

def Near (N : Str → request.Address → request.Address → Option request.Address → Prop) : Option request.Address → Option request.Address → Prop
  | none, none => True
  | some a, some b => ∃ s h, N s a b h
  | _, _ => False

structure Slot (E : Prop) (N : Str → request.Address → request.Address → Option request.Address → Prop) (it jt : request.Item) : Prop where
  checks : List.Forall₂ (Alike E N) it.checks.val jt.checks.val
  address : Near N it.address jt.address

abbrev Slots (E : Prop) (N : Str → request.Address → request.Address → Option request.Address → Prop) := List.Forall₂ (Slot E N)

/-- The same place changed in both, each to a slot that matches the other. -/
theorem put {xs ys : List request.Item} {u v : request.Item} (h : List.Forall₂ (Slot E N) xs ys) (i : Nat)
    (checks : List.Forall₂ (Alike E N) u.checks.val v.checks.val) (address : Near N u.address v.address) : List.Forall₂ (Slot E N) (xs.set i u) (ys.set i v) :=
  each_set h ⟨checks, address⟩ i

theorem blank_slot : Slot E N EmptyItem EmptyItem := ⟨.nil, trivial⟩

def Both (E : Prop) (N : Str → request.Address → request.Address → Option request.Address → Prop) (s t : ChecksAndItems) : Prop :=
  List.Forall₂ (Alike E N) s.1.val t.1.val ∧ Slots E N s.2.val t.2.val

theorem padded {xs ys} {i : Std.Usize} {ps qs} (h : Slots E N xs ys) (a : Reserved xs i (true, ps)) (b : Reserved ys i (true, qs)) : Slots E N ps.val qs.val := by
  rw [show ps.val = _ from a.2, show qs.val = _ from b.2, h.length_eq]
  exact each_append h (each_replicate blank_slot _)

theorem Appended.pair {per i c k s t s' t'} (h : Both E N s t) (one : Alike E N c k) (a : Appended per i c s.1.val s.2.val s') (b : Appended per i k t.1.val t.2.val t') : Both E N s' t' := by
  unfold Appended at a b
  cases per with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at a b
    refine ⟨?_, by rw [a.2, b.2]; exact h.2⟩
    rw [a.1, b.1]; exact each_append h.1 (.cons one .nil)
  | true =>
    simp only [ite_true] at a b
    obtain ⟨p, x, ha, ix, oa, cs, ea, sa⟩ := a
    obtain ⟨q, y, hb, iy, ob, ds, eb, sb⟩ := b
    have wide := padded h.2 ha hb
    have here := each_at wide ix iy
    refine ⟨by rw [oa, ob]; exact h.1, ?_⟩
    rw [sa, sb]
    refine put wide _ ?_ here.address
    change List.Forall₂ _ cs.val ds.val
    rw [ea, eb]; exact each_append here.checks (.cons one .nil)

theorem primary_unique {m : descriptor.Method} {x y} (h : Enforcement.Primary m x) (k : Enforcement.Primary m y) : x = y := by
  unfold Enforcement.Primary at h k
  cases a : Enforcement.AddressOf m <;> rw [a] at h k <;> dsimp only at h k
  · exact h.trans k.symm
  · unfold Enforcement.SelectedKey at h k
    rcases h with ⟨r, first, rfl⟩ | ⟨none_, rfl⟩ <;> rcases k with ⟨r', first', rfl⟩ | ⟨none', rfl⟩
    · rw [first.unique first']
    · exact (none' _ first.mem first.1).elim
    · exact (none_ _ first'.mem first'.1).elim
    · rfl

theorem indirect_pair {xs ys} (e : E) (h : List.Forall₂ (Alike E N) xs ys) : Indirect xs ↔ Indirect ys := by
  unfold Indirect
  induction h with
  | nil => exact Iff.rfl
  | cons r _ ih => simp only [List.mem_cons, exists_eq_or_imp]; rw [r.indirect e, ih]

theorem reported_pair {d xs ys xs' ys'} (h : List.Forall₂ (Alike E N) xs ys) (a : Reported d xs xs') (b : Reported d ys ys') : List.Forall₂ (Alike E N) xs' ys' := by
  rcases a with ⟨on, key, first, rfl⟩ | ⟨off, rfl⟩ <;> rcases b with ⟨on', key', first', rfl⟩ | ⟨off', rfl⟩
  · exact each_map h fun x y r => ⟨r.permission, r.target, r.supplied, r.indirect, r.shown, fun _ => primary_unique first first', r.address, r.marked⟩
  · exact each_mapLeft h fun x y r => ⟨r.permission, r.target, r.supplied, r.indirect, r.shown, fun e => (off' ((indirect_pair e h).mp on)).elim, r.address, r.marked⟩
  · exact each_mapRight h fun x y r => ⟨r.permission, r.target, r.supplied, r.indirect, r.shown, fun e => (off ((indirect_pair e h).mpr on')).elim, r.address, r.marked⟩
  · exact h
end

/-! ## The two resolutions -/

/-- How two sets of aliases relate over the names one call supplies. -/
structure Views (E : Prop) (N : Str → request.Address → request.Address → Option request.Address → Prop) (Spoken : Str → Prop) (A B : alias.Aliases) : Prop where
  sought : E → ∀ b, SmallBinding b → ∀ s, s = Str.ofBytes [] ∨ Spoken s → ∀ x y, AddressRead b s A x → AddressRead b s B y → x.indirect = y.indirect ∧ x.hidden = none
  unbound : ∀ s, N s .Unbound .Unbound none
  root : ∀ s h, (∀ a, h = some a → a = .Concrete PlanPlaces.RootName) → N s (.Concrete PlanPlaces.RootName) (.Concrete PlanPlaces.RootName) h
  made : ∀ b, SmallBinding b → ∀ s, Spoken s → ∀ x y, AddressRead b s A x → AddressRead b s B y →
    ∀ v w h, PlanAddress.Targeted b x.address v → PlanAddress.Targeted b y.address w → RequestAddress.AbsentTarget b w y.hidden h → N s v w h

/-- Every name the binder reads from this message. -/
structure Speaks (Spoken : Str → Prop) (m : request.Message) (d : descriptor.Method) : Prop where
  text : ∀ path s, RootText m path s → Spoken s
  item : ∀ b container i path vs, ItemValuesOf m d b container i path vs → ∀ s ∈ vs.val, Spoken s

section
variable {E : Prop} {N : Str → request.Address → request.Address → Option request.Address → Prop} {Spoken : Str → Prop} {A B : alias.Aliases} (views : Views E N Spoken A B)
  {m : request.Message} {d : descriptor.Method} (speaks : Speaks Spoken m d)

include views in
theorem binds_pair {b p s c k} (small : SmallBinding b) (here : (b.target = .Root ∧ s = Str.ofBytes []) ∨ Spoken s) (x : BindsName AddressRead b p s A c) (y : BindsName AddressRead b p s B k) : Alike E N c k := by
  obtain ⟨u, ru, v, tv, h', th', rfl⟩ := x
  obtain ⟨u', ru', w, tw, h, th, rfl⟩ := y
  refine ⟨rfl, rfl, rfl, fun e => ?_, fun e => ?_, fun _ => rfl, ?_, fun ps e => ?_⟩
  case refine_1 => exact (views.sought e b small s (here.imp_left (·.2)) u u' ru ru').1
  case refine_2 => rw [(views.sought e b small s (here.imp_left (·.2)) u u' ru ru').2] at th'; exact th'
  case refine_4 =>
    obtain ⟨ranges, gone⟩ := (show PlanAddress.Targeted b u'.address (.Missing ps) from e ▸ tw).missing
    exact (address_real ru').gone ranges gone
  change N s v w h
  rcases here with ⟨top, _⟩ | here
  · unfold PlanAddress.Targeted at tv tw
    rw [top] at tv tw
    rw [tv, tw]
    refine views.root s h fun a e => ?_
    unfold RequestAddress.AbsentTarget PlanAddress.Targeted at th
    split at th
    · rw [th] at e; cases e
    · obtain ⟨t, place, same⟩ := th
      rw [top] at place; subst place
      exact RequestAddress.Differing.only (same.symm.trans e)
  · exact views.made b small s here _ _ ru ru' _ _ _ tv tw th

include views in
theorem root_pair (p : descriptor.Permission) : Alike E N (RootCheck p) (RootCheck p) := ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, views.root _ _ nofun, nofun⟩

include views speaks in
theorem direct_pair {b p c k} (small : SmallBinding b) (x : DirectCheck AddressRead m b p A c) (y : DirectCheck AddressRead m b p B k) : Alike E N c k := by
  unfold DirectCheck at x y
  cases t : b.target <;> rw [t] at x y <;> dsimp only at x y
  · rw [x, y]; exact root_pair views p
  all_goals
    obtain ⟨s, rs, x⟩ := x
    obtain ⟨s', rs', y⟩ := y
    cases text_unique rs rs'
    exact binds_pair views small (.inr (speaks.text _ _ rs)) x y

/-! ## Requirements -/

theorem positions_unique {container a b} (x : PositionsFor m d container a) (y : PositionsFor m d container b) : a = b := by
  have count {p a b} (x : ItemCount m p a) (y : ItemCount m p b) : a = b := by
    obtain ⟨s, ⟨l, hl, hs⟩, ea⟩ := x
    obtain ⟨t, ⟨l', hl', ht⟩, eb⟩ := y
    cases labels_unique hl hl'
    cases hs.unique ht
    exact UScalar.val_inj (ea.trans eb.symm)
  unfold PositionsFor at x y
  split at x
  · rename_i yes
    rw [ite_eq_left yes] at y
    obtain ⟨r, hr, ea⟩ := x
    obtain ⟨r', hr', eb⟩ := y
    cases count hr hr'
    exact UScalar.val_inj (ea.trans eb.symm)
  · rename_i no
    rw [ite_eq_right no] at y
    exact count x y

theorem container_unique {b : descriptor.Binding} {x y} (h : ContainerName b x) (j : ContainerName b y) : x = y := by
  unfold ContainerName at h j
  split at h <;> rename_i t <;> simp only [t] at j
  · exact h.trans j.symm
  · obtain ⟨_, a, rfl⟩ := h
    obtain ⟨_, b, rfl⟩ := j
    rw [containerAt_unique a b]

theorem names_pair {R S : Str → request.Check → Prop} {texts xs ys} (each : ∀ t ∈ texts, ∀ c k, R t c → S t k → Alike E N c k) (h : BoundNames R texts xs) (j : BoundNames S texts ys) :
    List.Forall₂ (Alike E N) xs ys := by
  induction h generalizing ys with
  | none => cases j; exact .nil
  | next r _ ih =>
    cases j with
    | next r' rest => exact .cons (each _ List.mem_cons_self _ _ r r') (ih (fun t m => each t (List.mem_cons_of_mem _ m)) rest)

include views speaks in
theorem item_checks_pair {r container i xs ys xs' ys'} (small : SmallBinding r.binding) (h : Slots E N xs ys)
    (x : ItemChecksOf m d r container i A xs xs') (y : ItemChecksOf m d r container i B ys ys') : Slots E N xs' ys' := by
  unfold ItemChecksOf at x y
  cases t : TargetPath r.binding.target with
  | none =>
    rw [t] at x y
    obtain ⟨u, iu, cs, ec, rfl⟩ := x
    obtain ⟨w, iw, ds, ed, rfl⟩ := y
    have here := each_at h iu iw
    refine put h _ ?_ here.address
    change List.Forall₂ _ cs.val ds.val
    rw [ec, ed]; exact each_append here.checks (.cons (root_pair views _) .nil)
  | some path =>
    rw [t] at x y
    obtain ⟨vs, hv, u, iu, ps, cs, na, ec, rfl⟩ := x
    obtain ⟨vs', hv', w, iw, qs, ds, nb, ed, rfl⟩ := y
    cases hv.unique hv'
    have here := each_at h iu iw
    refine put h _ ?_ here.address
    change List.Forall₂ _ cs.val ds.val
    rw [ec, ed]
    exact each_append here.checks (names_pair (fun s ms c k p q => binds_pair views small (.inr (speaks.item _ _ _ _ _ hv s ms)) p q) na nb)

include views speaks in
theorem collect_items_pair {r container count i xs ys xs' ys'} (small : SmallBinding r.binding) (h : Slots E N xs ys)
    (x : CollectItemsOf m d r container A count i xs xs') (y : CollectItemsOf m d r container B count i ys ys') : Slots E N xs' ys' := by
  induction x generalizing ys with
  | done stop =>
    cases y with
    | done => exact h
    | step go => exact (stop go).elim
  | step go inc res act iff upd _ ih =>
    cases y with
    | done stop => exact (stop go).elim
    | step _ inc' res' act' iff' upd' rest' =>
      cases UScalar.val_inj (inc.trans inc'.symm)
      have wide := padded h res res'
      refine ih ?_ rest'
      by_cases on : act
      · rw [ite_eq_left on] at upd
        rw [ite_eq_left (iff'.mpr (iff.mp on))] at upd'
        exact item_checks_pair views speaks small wide upd upd'
      · rw [ite_eq_right on] at upd
        rw [ite_eq_right fun on' => on (iff.mpr (iff'.mp on'))] at upd'
        rw [upd, upd']; exact wide

include views speaks in
theorem requirement_pair {r s t s' t'} (small : SmallBinding r.binding) (h : Both E N s t) (x : CollectRequirementOf m d r A s s') (y : CollectRequirementOf m d r B t t') : Both E N s' t' := by
  unfold CollectRequirementOf at x y
  cases per : r.binding.per_item with
  | false =>
    rw [per] at x y
    simp only [Bool.false_eq_true, ite_false] at x y
    rcases x with ⟨on, c, dc, a, b⟩ | ⟨off, rfl⟩
    · rcases y with ⟨_, k, dk, a', b'⟩ | ⟨off, _⟩
      · exact ⟨by rw [a, a']; exact each_append h.1 (.cons (direct_pair views speaks small dc dk) .nil), by rw [b, b']; exact h.2⟩
      · exact (off on).elim
    · rcases y with ⟨on, _⟩ | ⟨_, rfl⟩
      · exact (off on).elim
      · exact h
  | true =>
    rw [per] at x y
    simp only [ite_true] at x y
    obtain ⟨c, n, hc, hn, x⟩ := x
    obtain ⟨c', n', hc', hn', y⟩ := y
    cases container_unique hc hc'
    cases positions_unique hn hn'
    split at x <;> rename_i zero
    · rw [ite_eq_left zero] at y
      rcases x with ⟨on, a, b⟩ | ⟨off, rfl⟩
      · rcases y with ⟨_, a', b'⟩ | ⟨off, _⟩
        · exact ⟨by rw [a, a']; exact each_append h.1 (.cons ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, views.unbound _, nofun⟩ .nil), by rw [b, b']; exact h.2⟩
        · exact (off on).elim
      · rcases y with ⟨on, _⟩ | ⟨_, rfl⟩
        · exact (off on).elim
        · exact h
    · rw [ite_eq_right zero] at y
      exact ⟨by rw [x.1, y.1]; exact h.1, collect_items_pair views speaks small h.2 x.2 y.2⟩

include views speaks in
theorem requirements_pair {rs s t s' t'} (small : ∀ r ∈ rs, SmallBinding r.binding) (h : Both E N s t)
    (x : Collected (fun r a b => CollectRequirementOf m d r A a b) rs s s') (y : Collected (fun r a b => CollectRequirementOf m d r B a b) rs t t') : Both E N s' t' := by
  induction x generalizing t with
  | ready => cases y; exact h
  | check one _ ih =>
    cases y with
    | check one' rest => exact ih (fun r m => small r (List.mem_cons_of_mem _ m)) (requirement_pair views speaks (small _ List.mem_cons_self) h one one') rest

/-! ## The writer -/

include views in
theorem guard_pair {w : descriptor.Writer} {i upsert g s a b a' b'} (small : SmallBinding w.binding) (here : (w.binding.target = .Root ∧ s = Str.ofBytes []) ∨ Spoken s) (h : Both E N a b)
    (x : GuardStepOf w i upsert g s A a a') (y : GuardStepOf w i upsert g s B b b') : Both E N a' b' := by
  obtain ⟨c, u, bc, ac, x⟩ := x
  obtain ⟨k, v, bk, ak, y⟩ := y
  have mid := Appended.pair h (binds_pair views small here bc bk) ac ak
  split at x <;> rename_i need
  · rw [ite_eq_left need] at y
    cases t : w.binding.target <;> rw [t] at x y <;> dsimp only at x y
    case Resource path =>
      obtain ⟨c, bc, ac⟩ := x
      obtain ⟨k, bk, ak⟩ := y
      refine Appended.pair mid (binds_pair views (b := ParentBinding w.binding path) small (.inr ?_) bc bk) ac ak
      exact here.resolve_left fun no => by rw [t] at no; cases no.1
    all_goals rw [x, y]; exact mid
  · rw [ite_eq_right need] at y
    rw [x, y]; exact mid

include views in
theorem guards_pair {w : descriptor.Writer} {i upsert gs s a b a' b'} (small : SmallBinding w.binding) (here : (w.binding.target = .Root ∧ s = Str.ofBytes []) ∨ Spoken s) (h : Both E N a b)
    (x : GuardStepsOf w i upsert s A gs a a') (y : GuardStepsOf w i upsert s B gs b b') : Both E N a' b' := by
  induction x generalizing b with
  | nil => cases y; exact h
  | cons one _ ih => cases y with | cons one' rest => exact ih (guard_pair views small here h one one') rest

include views in
theorem name_steps_pair {w : descriptor.Writer} {i upsert gs ns a b a' b'} (small : SmallBinding w.binding) (here : ∀ s ∈ ns, (w.binding.target = .Root ∧ s = Str.ofBytes []) ∨ Spoken s) (h : Both E N a b)
    (x : NameStepsOf w i upsert gs A ns a a') (y : NameStepsOf w i upsert gs B ns b b') : Both E N a' b' := by
  induction x generalizing b with
  | nil => cases y; exact h
  | cons one _ ih =>
    cases y with
    | cons one' rest => exact ih (fun s m => here s (List.mem_cons_of_mem _ m)) (guards_pair views small (here _ List.mem_cons_self) h one one') rest

theorem writer_names_unique {w i a b} (x : WriterNamesOf m d w i a) (y : WriterNamesOf m d w i b) : a = b := by
  unfold WriterNamesOf WriterNames at x y
  cases t : w.binding.target <;> simp only [t] at x y
  · exact Slice.val_inj (x.trans y.symm)
  all_goals
    split at x <;> rename_i per
    · rw [ite_eq_left per] at y
      obtain ⟨c, hc, hx⟩ := x
      obtain ⟨c', hc', hy⟩ := y
      cases hc.unique hc'
      exact hx.unique hy
    · rw [ite_eq_right per] at y
      obtain ⟨s, hs, ex⟩ := x
      obtain ⟨s', hs', ey⟩ := y
      cases text_unique hs hs'
      exact Slice.val_inj (ex.trans ey.symm)

include speaks in
theorem writer_names_spoken {w i a} (x : WriterNamesOf m d w i a) : ∀ s ∈ a.val, (w.binding.target = .Root ∧ s = Str.ofBytes []) ∨ Spoken s := by
  unfold WriterNamesOf WriterNames at x
  intro s ms
  cases t : w.binding.target <;> simp only [t] at x
  · rw [x] at ms; exact .inl ⟨rfl, List.mem_singleton.mp ms⟩
  all_goals
    refine .inr ?_
    split at x
    · obtain ⟨c, _, hx⟩ := x
      exact speaks.item _ _ _ _ _ hx s ms
    · obtain ⟨u, hu, ex⟩ := x
      rw [ex] at ms; cases List.mem_singleton.mp ms
      exact speaks.text _ _ hu

include views speaks in
theorem step_pair {w : descriptor.Writer} {i a b sa sb x' y'} (small : SmallBinding w.binding) (h : Both E N a b) (x : WriterStepOf m d w i A (a, sa) x') (y : WriterStepOf m d w i B (b, sb) y') :
    x'.1 = y'.1 ∧ Both E N (x'.2.1, x'.2.2.1) (y'.2.1, y'.2.2.1) := by
  obtain ⟨s, r, ns, mid, hs, hr, bad, _, hn, steps, op, its⟩ := x
  obtain ⟨s', r', ns', mid', hs', hr', bad', _, hn', steps', op', its'⟩ := y
  cases WriterSelectionOf.unique hs hs'
  cases TriggeredBy.unique hr hr'
  cases writer_names_unique hn hn'
  have next := name_steps_pair views small (writer_names_spoken speaks hn) h steps steps'
  refine ⟨bad.trans bad'.symm, ?_⟩
  unfold Both
  dsimp only
  rw [op, op']
  refine ⟨next.1, ?_⟩
  split at its <;> rename_i up
  · rw [ite_eq_left up] at its'
    obtain ⟨p, u, hp, iu, cs, rep, ex⟩ := its
    obtain ⟨q, v, hq, iv, ds, rep', ey⟩ := its'
    have wide := padded next.2 hp hq
    have here := each_at wide iu iv
    rw [ex, ey]
    exact put wide _ (reported_pair here.checks rep rep') here.address
  · rw [ite_eq_right up] at its'
    rw [its, its']; exact next.2

theorem mark_pair {per i step a b xs ys a' b' xs' ys'} (h : Slots E N xs.val ys.val) (x : WriterMarkOf per i step a xs a' xs') (y : WriterMarkOf per i step b ys b' ys') : Slots E N xs'.val ys'.val := by
  unfold WriterMarkOf at x y
  cases step <;> cases per <;> simp only [Bool.false_eq_true, ite_false, ite_true] at x y
  case true.true =>
    obtain ⟨p, u, hp, iu, ex, _⟩ := x
    obtain ⟨q, v, hq, iv, ey, _⟩ := y
    have wide := padded h hp hq
    have here := each_at wide iu iv
    rw [ex, ey]
    exact put wide _ here.checks here.address
  all_goals rw [x.1, y.1]; exact h

include views speaks in
theorem loop_pair {w : descriptor.Writer} {count i sa sb bad bad' x' y'} {a b : ChecksAndItems} (small : SmallBinding w.binding) (h : Both E N a b)
    (x : WriterLoopOf m d w A count i (a, sa) bad x') (y : WriterLoopOf m d w B count i (b, sb) bad' y') : Both E N (x'.2.1, x'.2.2.1) (y'.2.1, y'.2.2.1) := by
  generalize es : (a, sa) = st at x
  induction x generalizing a b sa sb bad' with
  | done le =>
    cases es
    cases y with
    | done => exact h
    | step _ lt => omega
  | step j lt one mark _ ih =>
    cases es
    generalize ej : j.val = n at y
    cases y with
    | done le => omega
    | step j' _ one' mark' rest' =>
      cases UScalar.val_inj ej
      obtain ⟨same, next⟩ := step_pair views speaks small h one one'
      dsimp only at same next
      cases same
      refine ih ?_ rest' rfl
      exact ⟨next.1, mark_pair next.2 mark mark'⟩

include views speaks in
theorem writer_pair {a b x' y'} (small : ∀ w, d.writer = some w → SmallBinding w.binding) (h : Both E N a b) (x : WriterAppliedOf m d A a x') (y : WriterAppliedOf m d B b y') :
    Both E N (x'.2.1, x'.2.2.1) (y'.2.1, y'.2.2.1) := by
  unfold WriterAppliedOf at x y
  cases hw : d.writer with
  | none => rw [hw] at x y; rw [x, y]; exact h
  | some w =>
    rw [hw] at x y
    obtain ⟨n, cn, x⟩ := x
    obtain ⟨n', cn', y⟩ := y
    have : n = n' := by
      unfold WriterCountOf WriterCount at cn cn'
      split at cn <;> rename_i per
      · rw [ite_eq_left per] at cn'
        obtain ⟨c, hc, p⟩ := cn
        obtain ⟨c', hc', p'⟩ := cn'
        cases hc.unique hc'
        exact positions_unique p p'
      · rw [ite_eq_right per] at cn'
        exact cn.trans cn'.symm
    subst this
    exact loop_pair views speaks (small w hw) h x y

/-! ## The names of the items, and the plan -/

theorem reserved_pair {xs ys ps qs} (h : Slots E N xs ys) (x : BatchReserved m d xs ps) (y : BatchReserved m d ys qs) : Slots E N ps.val qs.val := by
  unfold BatchReserved at x y
  cases hb : d.batch with
  | none => rw [hb] at x y; rw [x, y]; exact h
  | some cfg =>
    rw [hb] at x y
    obtain ⟨n, ⟨u, cu, eu⟩, ex⟩ := x
    obtain ⟨n', ⟨v, cv, ev⟩, ey⟩ := y
    have : u = v := by
      obtain ⟨s, ⟨l, hl, hs⟩, ea⟩ := cu
      obtain ⟨t, ⟨l', hl', ht⟩, eb⟩ := cv
      cases labels_unique hl hl'
      cases hs.unique ht
      exact UScalar.val_inj (ea.trans eb.symm)
    subst this
    cases UScalar.val_inj (eu.trans ev.symm)
    rw [ex, ey, h.length_eq]
    exact each_append h (each_replicate blank_slot _)

include views speaks in
theorem item_address_pair {b container i x y} (small : SmallBinding b) (hx : ItemAddressOf m d b container i A x) (hy : ItemAddressOf m d b container i B y) : ∃ s h, N s x.1 y.1 h := by
  unfold ItemAddressOf at hx hy
  cases t : TargetPath b.target with
  | none => rw [t] at hx hy; rw [hx, hy]; exact ⟨pb%"", none, views.root _ _ nofun⟩
  | some path =>
    rw [t] at hx hy
    obtain ⟨r, vs, own, c, hr, hv, last, bc, rfl⟩ := hx
    obtain ⟨r', vs', own', k, hr', hv', last', bk, rfl⟩ := hy
    cases hr.symm.trans hr'
    cases hv.unique hv'
    cases last.symm.trans last'
    exact ⟨_, _, (binds_pair views small (.inr (speaks.item _ _ _ _ _ hv own (List.mem_of_getLast? last))) bc bk).address⟩

include views speaks in
theorem named_pair {b container count i xs ys xs' ys'} (small : SmallBinding b) (h : Slots E N xs ys)
    (x : NamedItemsOf m d b container A count i xs xs') (y : NamedItemsOf m d b container B count i ys ys') : Slots E N xs' ys' := by
  induction x generalizing ys with
  | done stop =>
    cases y with
    | done => exact h
    | step go => exact (stop go).elim
  | step go inc addr res at_ _ ih =>
    cases y with
    | done stop => exact (stop go).elim
    | step _ inc' addr' res' at_' rest' =>
      cases UScalar.val_inj (inc.trans inc'.symm)
      have wide := padded h res res'
      refine ih (put wide _ ?_ ?_) rest'
      · exact (each_at wide at_ at_').checks
      · exact item_address_pair views speaks small addr addr'

include views speaks in
theorem addresses_pair {xs ys xs' ys'} (small : ∀ a, d.address = some a → SmallBinding a.binding) (h : Slots E N xs ys)
    (x : BindItemAddressesOf m d A xs xs') (y : BindItemAddressesOf m d B ys ys') : Slots E N xs' ys' := by
  unfold BindItemAddressesOf at x y
  cases ha : d.address with
  | none => rw [ha] at x y; rw [x, y]; exact h
  | some a =>
    rw [ha] at x y
    dsimp only at x y
    split at x <;> rename_i per
    · rw [ite_eq_left per] at y
      obtain ⟨c, hc, n, pn, x⟩ := x
      obtain ⟨c', hc', n', pn', y⟩ := y
      cases container_unique hc hc'
      cases positions_unique pn pn'
      exact named_pair views speaks (small a ha) h x y
    · rw [ite_eq_right per] at y
      rw [x, y]; exact h

/-- What two plans of one call share. -/
structure Paired (E : Prop) (N : Str → request.Address → request.Address → Option request.Address → Prop) (p q : request.Plan) : Prop where
  operation : List.Forall₂ (Alike E N) p.operation.val q.operation.val
  items : Slots E N p.items.val q.items.val
  target : Near N p.target q.target
  blank : p.blank = none ↔ q.blank = none
  apart : p.partial = q.partial
  missing : p.allow_missing = q.allow_missing
  dry : p.validate_only = q.validate_only

theorem finished_pair {x y : Std.Usize → Prop} {xs ys pa ia pb ib} {u v : ItemVector × Bool} (h : Slots E N xs ys) (a : FinalItems m d x xs pa ia u) (b : FinalItems m d y ys pb ib v) :
    Slots E N u.1.val v.1.val := by
  refine each_of (by rw [a.count, b.count, h.length_eq]) fun i s t at_s at_t => ?_
  have is_ := (List.getElem?_eq_some_iff.mp at_s).1
  have it_ := (List.getElem?_eq_some_iff.mp at_t).1
  have ix : i < xs.length := by rw [← a.count]; exact is_
  have iy : i < ys.length := by rw [← b.count]; exact it_
  let j : Std.Usize := ⟨i, Nat.lt_trans is_ u.1.bound⟩
  have fa := a.items j _ s (List.getElem?_eq_getElem ix) at_s
  have fb := b.items j _ t (List.getElem?_eq_getElem iy) at_t
  have here := each_at h (List.getElem?_eq_getElem ix) (List.getElem?_eq_getElem iy)
  exact ⟨by rw [fa.checks, fb.checks]; exact here.checks, by rw [fa.address, fb.address]; exact here.address⟩

include views speaks in
theorem target_pair {x y} (small : ∀ a, d.address = some a → SmallBinding a.binding) (hx : SingularTargetOf m d A x) (hy : SingularTargetOf m d B y) : Near N x.1 y.1 := by
  unfold SingularTargetOf at hx hy
  split at hx
  · rename_i a r ha hr
    rw [ha, hr] at hy
    dsimp only at hy
    split at hx <;> rename_i per
    · rw [ite_eq_left per] at hy
      rw [hx, hy]; trivial
    · rw [ite_eq_right per] at hy
      obtain ⟨c, dc, rfl⟩ := hx
      obtain ⟨k, dk, rfl⟩ := hy
      exact ⟨_, _, (direct_pair views speaks (small a ha) dc dk).address⟩
  · rename_i none_
    split at hy
    · rename_i ha hr; exact (none_ _ _ ha hr).elim
    · rw [hx, hy]; trivial

include views speaks in
/-- **Two views of one call ask the same questions.** -/
theorem plan_pair {p q} (small : SmallMethod d) (x : FullPlan d m A p) (y : FullPlan d m B q) : Paired E N p q := by
  obtain ⟨r, w, op, i2, i3, i4, bl, par, part, i5, inv, tgt, al, va, _, req, wr, _, hal, hva, rep, res, addr, empty, _, hp, fin, at_, rfl⟩ := x
  obtain ⟨r', w', op', i2', i3', i4', bl', par', part', i5', inv', tgt', al', va', _, req', wr', _, hal', hva', rep', res', addr', empty', _, hp', fin', at', rfl⟩ := y
  have first := requirements_pair views speaks small.2.1 ⟨.nil, .nil⟩ req req'
  have second := writer_pair views speaks (fun w e => (small.2.2.1 w e).1) first wr wr'
  have third := addresses_pair views speaks small.2.2.2 (reserved_pair second.2 res res') addr addr'
  have sameAl : al = al' := Bool.eq_iff_iff.mpr (hal.trans hal'.symm)
  have fourth : Slots E N i4.val i4'.val ∧ (bl = none ↔ bl' = none) := by
    split at empty <;> rename_i none_
    · rw [ite_eq_left none_] at empty'
      rw [empty.1, empty.2, empty'.1, empty'.2, List.getLast?_eq_none_iff, List.getLast?_eq_none_iff]
      refine ⟨each_dropLast third, fun e => ?_, fun e => ?_⟩
      · exact List.eq_nil_of_length_eq_zero (by rw [← third.length_eq, e]; rfl)
      · exact List.eq_nil_of_length_eq_zero (by rw [third.length_eq, e]; rfl)
    · rw [ite_eq_right none_] at empty'
      rw [empty.1, empty.2, empty'.1, empty'.2]
      exact ⟨third, Iff.rfl⟩
  refine ⟨?_, finished_pair fourth.1 fin fin', target_pair views speaks small.2.2.2 at_ at', fourth.2, Bool.eq_iff_iff.mpr (hp.trans hp'.symm), sameAl, Bool.eq_iff_iff.mpr (hva.trans hva'.symm)⟩
  change List.Forall₂ _ op.val op'.val
  subst sameAl
  rcases rep with ⟨on, rep⟩ | ⟨off, rep⟩
  · rcases rep' with ⟨_, rep'⟩ | ⟨off, _⟩
    · exact reported_pair second.1 rep rep'
    · exact (off on).elim
  · rcases rep' with ⟨on, _⟩ | ⟨_, rep'⟩
    · exact (off on).elim
    · rw [rep, rep']; exact second.1
end

#print axioms plan_pair
end AuthzProof.PlanPairs
