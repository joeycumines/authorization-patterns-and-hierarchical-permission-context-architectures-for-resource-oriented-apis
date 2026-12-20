module
public import AuthzProof.PlanExact
public import AuthzProof.BindingTotal

/-! The contract allows a request one plan, so binding computes it: the rules and the Rust agree in both directions. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false
set_option linter.deprecated false

namespace AuthzProof.PlanUnique
open PlanRules

/-! ## Values -/

theorem Each.unique {α β} {R : α → β → Prop} {as : List α} {xs ys : List β} (h : Each R as xs) (g : Each R as ys)
    (one : ∀ a x y, R a x → R a y → x = y) : xs = ys := by
  refine List.ext_getElem? fun i => ?_
  by_cases lt : i < as.length
  · have a := List.getElem?_eq_getElem lt
    have b := List.getElem?_eq_getElem (h.1 ▸ lt : i < xs.length)
    have c := List.getElem?_eq_getElem (g.1 ▸ lt : i < ys.length)
    rw [b, c, one _ _ _ (h.2 i _ _ a b) (g.2 i _ _ a c)]
  · rw [List.getElem?_eq_none (by have := h.1; omega), List.getElem?_eq_none (by have := g.1; omega)]

theorem name_eq {a b : name.Name} (h : a.segments.val = b.segments.val) : a = b := by
  cases a; cases b; cases Slice.val_inj h; rfl

theorem pattern_eq {a b : domain.Pattern} (h : a.atoms.val = b.atoms.val) : a = b := by
  cases a; cases b; cases Slice.val_inj h; rfl

theorem bytes_eq {xs ys : List name.Text} (h : xs.map Slice.val = ys.map Slice.val) : xs = ys :=
  List.map_inj_right (fun _ _ => Slice.val_inj) |>.mp h

theorem spells_eq {s : Bytes} {a b : name.Name} (h : Spells s a) (g : Spells s b) : a = b :=
  Answer.spells_unique (t := ⟨s, by have := h.1; have := BindingReads.big; omega⟩) a b h g

/-! ## Addresses -/

theorem Root.unique {a b} (h : Root a) (g : Root b) : a = b := by
  obtain ⟨n, rfl, hn⟩ := h; obtain ⟨k, rfl, hk⟩ := g
  rw [name_eq (hn.trans hk.symm)]

theorem Narrow.unique {w a s x y} (h : Narrow w a s x) (g : Narrow w a s y) : x = y := by
  rcases h with ⟨e, rfl, _⟩ | ⟨ne, _, _, t, ht, rfl⟩ <;> rcases g with ⟨e', rfl, _⟩ | ⟨ne', _, _, u, hu, rfl⟩
  · rfl
  · exact absurd e ne'
  · exact absurd e' ne
  · rw [Slice.val_inj (ht.trans hu.symm)]

theorem Narrows.unique {w p xs x y} (h : Narrows w p xs x) (g : Narrows w p xs y) : x = y :=
  pattern_eq (Each.unique h.1 g.1 fun _ _ _ h g => Narrow.unique h g)

theorem Located.unique {b s x y} (h : Located b s x) (g : Located b s y) : x = y := by
  unfold Located at h g
  split at h <;> rename_i long
  · rw [if_pos long] at g; rw [h, g]
  rw [if_neg long] at g
  split at h <;> rename_i empty
  · rw [if_pos empty] at g
    split at h <;> rename_i root
    · rw [if_pos root] at g; exact Root.unique h g
    · rw [if_neg root] at g; rw [h, g]
  rw [if_neg empty] at g
  split at h <;> rename_i spelled
  · rw [if_pos spelled] at g
    obtain ⟨n, hn, h⟩ := h; obtain ⟨k, hk, g⟩ := g
    cases spells_eq hn hk
    split at h <;> rename_i bound
    · rw [if_pos bound] at g; rw [h, g]
    · rw [if_neg bound] at g; rw [h, g]
  rw [if_neg spelled] at g
  split at h <;> rename_i narrowed
  · rw [if_pos narrowed] at g
    obtain ⟨p, q, fp, hq, rfl⟩ := h; obtain ⟨p', q', fp', hq', rfl⟩ := g
    cases Scan.First.unique fp fp'
    rw [Narrows.unique hq hq']
  · rw [if_neg narrowed] at g; rw [h, g]

theorem Siblings.unique {xs k p x y} (h : Siblings xs k p x) (g : Siblings xs k p y) : x = y := by
  obtain ⟨v, hv, h⟩ := h; obtain ⟨u, hu, g⟩ := g
  rw [hv] at hu; cases hu
  exact Narrows.unique h g

theorem Possible.unique {b xs k x y} (h : Possible b xs k x) (g : Possible b xs k y) : x = y := by
  unfold Possible at h g
  split at h <;> rename_i odd
  · rw [if_pos odd] at g; rw [h, g]
  rw [if_neg odd] at g
  obtain ⟨r, rfl, h⟩ := h; obtain ⟨q, rfl, g⟩ := g
  split at h <;> rename_i near
  · rw [if_pos near] at g
    rw [Slice.val_inj (Each.unique h g fun _ _ _ h g => Siblings.unique h g)]
  · rw [if_neg near] at g
    rw [Slice.val_inj (h.trans g.symm)]

theorem Up.unique {p x y} (h : Up p x) (g : Up p y) : x = y := pattern_eq (Eq.trans h (Eq.symm g))

theorem Parent.unique {ps n x y} (h : Parent ps n x) (g : Parent ps n y) : x = y := by
  cases n with
  | Concrete n =>
    obtain ⟨p, hp, h⟩ := h; obtain ⟨q, hq, g⟩ := g
    cases name_eq (hp.trans hq.symm)
    split at h <;> rename_i c
    · rw [if_pos c] at g; rw [h, g]
    · rw [if_neg c] at g; rw [h, g]
  | Wildcard q =>
    simp only [Parent] at h g
    split at h <;> rename_i c
    · rw [if_pos c] at g; rw [h, g]
    · rw [if_neg c] at g
      obtain ⟨u, hu, rfl⟩ := h; obtain ⟨v, hv, rfl⟩ := g
      rw [Up.unique hu hv]
  | Missing rs =>
    obtain ⟨us, rfl, h⟩ := h; obtain ⟨vs, rfl, g⟩ := g
    rw [Slice.val_inj (Each.unique h g fun _ _ _ h g => Up.unique h g)]
  | Unbound => exact Eq.trans h (Eq.symm g)

theorem Addressed.unique {aliases b s i j x y} (h : Addressed aliases b s i x) (g : Addressed aliases b s j y) : i = j ∧ x = y := by
  obtain ⟨n, hn, h⟩ := h; obtain ⟨k, hk, g⟩ := g
  have targets : n = k → x = y := by
    rintro rfl
    unfold Targets at hn hk
    split at hn <;> simp_all only
    · exact Root.unique hn hk
    · exact Parent.unique hn hk
  split at h <;> rename_i direct
  · rw [if_pos direct] at g
    exact ⟨h.1.trans g.1.symm, targets (Located.unique h.2 g.2)⟩
  · rw [if_neg direct] at g
    refine ⟨h.1.trans g.1.symm, targets ?_⟩
    replace h := h.2; replace g := g.2
    split at h <;> simp_all only
    · exact Located.unique h g
    · exact Possible.unique h g

/-! ## Checks -/

theorem Checks.unique {aliases w} {x y : request.Check} (h : Checks aliases w x) (g : Checks aliases w y) (told : x.reported = y.reported) :
    x = y := by
  obtain ⟨hp, h⟩ := h; obtain ⟨gp, g⟩ := g
  obtain ⟨p, t, r, s, i, a⟩ := x; obtain ⟨p', t', r', s', i', a'⟩ := y
  dsimp only at hp gp told h g
  cases hp.trans gp.symm; cases told
  cases w with
  | root =>
    obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨g1, g2, g3, g4⟩ := g
    cases h1.trans g1.symm; cases Slice.val_inj (h2.trans g2.symm); cases h3.trans g3.symm; cases Root.unique h4 g4; rfl
  | named =>
    obtain ⟨h1, h2, h3⟩ := h; obtain ⟨g1, g2, g3⟩ := g
    obtain ⟨e, e'⟩ := Addressed.unique h3 g3
    cases h1.trans g1.symm; cases Slice.val_inj (h2.trans g2.symm); cases e; cases e'; rfl
  | nothing =>
    obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨g1, g2, g3, g4⟩ := g
    cases h1.trans g1.symm; cases Slice.val_inj (h2.trans g2.symm); cases h3.trans g3.symm; cases h4.trans g4.symm; rfl

/-- What a check says of the name it was given, whatever it reports. -/
theorem Checks.agree {aliases w} {x y : request.Check} (h : Checks aliases w x) (g : Checks aliases w y) :
    x.indirect = y.indirect ∧ x.address = y.address := by
  have := Checks.unique (x := x) (y := { y with reported := x.reported }) h g rfl
  exact ⟨(congrArg (·.indirect) this).trans rfl, (congrArg (·.address) this).trans rfl⟩

theorem Made.unique {d aliases U ws xs ys} (h : Made d aliases U ws xs) (g : Made d aliases U ws ys) : xs = ys := by
  have some_indirect : ∀ {as bs : List request.Check}, Each (Checks aliases) ws as → Each (Checks aliases) ws bs →
      (∃ x ∈ as, x.indirect = true) → ∃ x ∈ bs, x.indirect = true := by
    rintro as bs ha hb ⟨x, hx, ind⟩
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hx
    have l1 := ha.1; have l2 := hb.1
    have w := List.getElem?_eq_getElem (show i < ws.length by omega)
    have b := List.getElem?_eq_getElem (show i < bs.length by omega)
    exact ⟨_, List.mem_of_getElem? b, (Checks.agree (ha.2 i _ _ w (List.getElem?_eq_getElem lt)) (hb.2 i _ _ w b)).1 ▸ ind⟩
  have same : (U ∧ ∃ x ∈ xs, x.indirect = true) ↔ U ∧ ∃ x ∈ ys, x.indirect = true :=
    and_congr Iff.rfl ⟨some_indirect h.1 g.1, some_indirect g.1 h.1⟩
  refine List.ext_getElem? fun i => ?_
  have l1 := h.1.1; have l2 := g.1.1
  by_cases lt : i < ws.length
  · have w := List.getElem?_eq_getElem lt
    have a := List.getElem?_eq_getElem (show i < xs.length by omega)
    have b := List.getElem?_eq_getElem (show i < ys.length by omega)
    have ha := h.1.2 i _ _ w a
    have hb := g.1.2 i _ _ w b
    rw [a, b, Checks.unique ha hb]
    rw [h.2 _ (List.mem_of_getElem? a), g.2 _ (List.mem_of_getElem? b), ha.1, hb.1]
    by_cases c : U ∧ ∃ x ∈ xs, x.indirect = true
    · rw [if_pos c, if_pos (same.mp c)]
    · rw [if_neg c, if_neg fun x => c (same.mpr x)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## Writes -/

theorem Read.unique {m w q xs ys} (h : Read m w q xs) (g : Read m w q ys) : xs = ys := by
  induction h generalizing ys with
  | done => cases g; rfl
  | next _ ih => cases g with | next g => rw [ih g]

theorem Selects.unique {m d w i x y} (h : Selects m d w i x) (g : Selects m d w i y) : x = y := by
  obtain ⟨⟨ps, hp, h1⟩, h2, h3⟩ := h; obtain ⟨⟨qs, hq, g1⟩, g2, g3⟩ := g
  have pops : ps = qs := by
    refine Slice.val_inj ?_
    split at h1 <;> simp_all only
    obtain ⟨s, hs, h1⟩ := h1; obtain ⟨t, ht, g1⟩ := g1
    cases Read.unique hs ht
    exact bytes_eq (h1.trans g1.symm)
  have masks : x.masks = y.masks := by
    refine Slice.val_inj ?_
    have := h2.trans g2.symm
    exact (List.map_inj_right fun a b e => Slice.val_inj (bytes_eq e)).mp this
  cases x; cases y
  simp_all

theorem Triggers.unique {m d t u} (h : Triggers m d t) (g : Triggers m d u) {w} (own : d.writer = some w) {i} (lt : i < writes m d w) : t i = u i := by
  obtain ⟨s, hs, ht⟩ := h w own i lt; obtain ⟨r, hr, hu⟩ := g w own i lt
  cases Selects.unique hs hr
  exact GuardRules.Triggered.unique ht hu

theorem guarded_unique {m d t u} (h : Triggers m d t) (g : Triggers m d u) (each i) : guarded m d t each i = guarded m d u each i := by
  unfold guarded
  cases own : d.writer with
  | none => rfl
  | some w =>
    simp only [Option.elim_some]
    split
    · rename_i c; rw [Triggers.unique h g own c.2]
    · rfl

theorem malformed_unique {m d t u} (h : Triggers m d t) (g : Triggers m d u) (each i) : Malformed m d t each i ↔ Malformed m d u each i := by
  unfold Malformed
  refine exists_congr fun w => and_congr_right fun own => and_congr Iff.rfl (and_congr_right fun lt => ?_)
  rw [Triggers.unique h g own lt]

/-! ## The plan -/

theorem ItemAddress.unique {m d aliases i x y} (h : ItemAddress m d aliases i x) (g : ItemAddress m d aliases i y) : x = y := by
  unfold ItemAddress at h g
  split at h <;> simp_all only
  split at h <;> rename_i lt
  · rw [if_pos lt] at g
    obtain ⟨a, rfl, h⟩ := h; obtain ⟨b, rfl, g⟩ := g
    split at h <;> simp_all only
    · rw [Root.unique h g]
    · obtain ⟨s, i, hs, h⟩ := h; obtain ⟨r, j, hr, g⟩ := g
      rw [hs] at hr; cases hr
      rw [(Addressed.unique h g).2]
  · rw [if_neg lt] at g; rw [h, g]

/-- Two items that hold the same checks and stand for the same resource. -/
def Alike (a b : request.Item) : Prop := a.checks = b.checks ∧ a.address = b.address

theorem Items.alike {m d aliases t u xs ys} (tt : Triggers m d t) (tu : Triggers m d u) (h : Items m d aliases t xs) (g : Items m d aliases u ys) :
    Each Alike xs ys := by
  have wants : ∀ i, itemWants m d t i = itemWants m d u i := fun i => by unfold itemWants; rw [guarded_unique tt tu]
  have present : ∀ i, Present m d t i ↔ Present m d u i := fun i => by
    unfold Present; rw [guarded_unique tt tu, malformed_unique tt tu]
  have long : ∀ i, i < xs.length ↔ i < ys.length := fun i => by rw [h.1, g.1]; simp only [present]
  refine ⟨Nat.le_antisymm (Nat.le_of_not_lt fun lt => Nat.lt_irrefl _ ((long _).mp lt)) (Nat.le_of_not_lt fun lt => Nat.lt_irrefl _ ((long _).mpr lt)),
    fun i x y hx hy => ?_⟩
  obtain ⟨a, b⟩ := h.2 i x hx; obtain ⟨c, e⟩ := g.2 i y hy
  rw [← wants] at c
  exact ⟨Slice.val_inj (Made.unique a c), ItemAddress.unique b e⟩

theorem BatchParent.unique {m d aliases x y} (h : BatchParent m d aliases x) (g : BatchParent m d aliases y) : x = y := by
  unfold BatchParent at h g
  split at h <;> simp_all only
  split at h <;> rename_i c
  · rw [if_pos c] at g; rw [h, g]
  · rw [if_neg c] at g
    obtain ⟨a, rfl, h⟩ := h; obtain ⟨b, rfl, g⟩ := g
    cases Made.unique h g; rfl

theorem SingularTarget.unique {m d aliases x y} (h : SingularTarget m d aliases x) (g : SingularTarget m d aliases y) : x = y := by
  unfold SingularTarget at h g
  split at h <;> simp_all only
  split at h <;> rename_i c
  · rw [if_pos c] at g; rw [h, g]
  · rw [if_neg c] at g
    obtain ⟨a, rfl, h⟩ := h; obtain ⟨b, rfl, g⟩ := g
    rw [(Checks.agree h g).2]

/-- **One plan.** Two plans the contract allows for a request are equal. -/
theorem Plans.unique {m d aliases} {p q : request.Plan} (h : Plans m d aliases p) (g : Plans m d aliases q) : p = q := by
  obtain ⟨⟨t, tt, op, ⟨xs, hx, blank, kept, mark⟩, judged, bad⟩, target, parent, part, allow, validate⟩ := h
  obtain ⟨⟨u, tu, op', ⟨ys, hy, blank', kept', mark'⟩, judged', bad'⟩, target', parent', part', allow', validate'⟩ := g
  have alike := Items.alike tt tu hx hy
  have same_op : p.operation = q.operation := Slice.val_inj (Made.unique op (by
    unfold operationWants at op' ⊢; rw [guarded_unique tt tu]; exact op'))
  have same_parent := BatchParent.unique parent parent'
  have same_part := part.trans part'.symm
  have item : ∀ a b : request.Item, Alike a b → (a.invalid = true ↔ b.invalid = true) → a = b := fun a b h i => by
    obtain ⟨x, y, z⟩ := a; obtain ⟨x', y', z'⟩ := b
    cases h.1; cases h.2; cases Bool.eq_iff_iff.mpr i; rfl
  have alike_kept : Each Alike p.items.val q.items.val := by
    have cut : Each Alike (if Empty m d then xs.dropLast else xs) (if Empty m d then ys.dropLast else ys) := by
      split
      · refine ⟨by simp [alike.1], fun i x y a b => ?_⟩
        rw [List.getElem?_dropLast] at a b
        split at a <;> split at b <;> first | exact alike.2 i x y a b | cases a | cases b
      · exact alike
    refine ⟨kept.1.symm.trans (cut.1.trans kept'.1), fun i x y a b => ?_⟩
    have lt := (List.getElem?_eq_some_iff.mp a).1
    have l1 := kept.1; have l2 := cut.1
    have c := List.getElem?_eq_getElem (l1.symm ▸ lt)
    have e := List.getElem?_eq_getElem (l2 ▸ l1.symm ▸ lt)
    obtain ⟨k1, k2⟩ := kept.2 i _ _ c a
    obtain ⟨k3, k4⟩ := kept'.2 i _ _ e b
    obtain ⟨k5, k6⟩ := cut.2 i _ _ c e
    exact ⟨k1.trans (k5.trans k3.symm), k2.trans (k6.trans k4.symm)⟩
  have addresses : ∀ k : Nat, p.items.val[k]?.map (·.address) = q.items.val[k]?.map (·.address) := fun k => by
    by_cases lt : k < p.items.val.length
    · have a := List.getElem?_eq_getElem lt
      have b := List.getElem?_eq_getElem (alike_kept.1 ▸ lt)
      rw [a, b, Option.map_some, Option.map_some, (alike_kept.2 k _ _ a b).2]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by have := alike_kept.1; omega)]
  have same_items : p.items = q.items := by
    refine Slice.val_inj (List.ext_getElem? fun k => ?_)
    by_cases lt : k < p.items.val.length
    · have a := List.getElem?_eq_getElem lt
      have b := List.getElem?_eq_getElem (alike_kept.1 ▸ lt)
      rw [a, b, item _ _ (alike_kept.2 k _ _ a b)]
      rw [judged k _ a, judged' k _ b, malformed_unique tt tu, same_parent]
      exact or_congr Iff.rfl (PlanExact.misfits_addresses m d addresses k)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by have := alike_kept.1; omega)]
  have same_blank : p.blank = q.blank := by
    by_cases e : Empty m d
    · rw [if_pos e] at blank blank'
      have last : ∀ o o' : Option request.Item, o.toList = o'.toList → o = o' := fun o o' h => by cases o <;> cases o' <;> simp_all
      have h1 := last _ _ blank; have h2 := last _ _ blank'
      rw [List.getLast?_eq_getElem?] at h1 h2
      rw [← alike.1] at h2
      cases a : p.blank with
      | none =>
        rw [a] at h1
        have := List.getElem?_eq_none_iff.mp h1.symm
        rw [h2, List.getElem?_eq_none (by have := alike.1; omega)]
      | some x =>
        have hx := h1.symm.trans a
        have lt := (List.getElem?_eq_some_iff.mp hx).1
        have b := List.getElem?_eq_getElem (show xs.length - 1 < ys.length from alike.1 ▸ lt)
        rw [b] at h2
        rw [h2, item x _ (alike.2 _ _ _ hx b)]
        rw [mark x a, mark' _ h2, malformed_unique tt tu, alike.1]
    · rw [if_neg e] at blank blank'
      cases a : p.blank <;> cases b : q.blank <;> simp_all
  have same_bad : p.invalid = q.invalid := Bool.eq_iff_iff.mpr (by
    rw [bad, bad', malformed_unique tt tu, same_part, same_items])
  have same_target := SingularTarget.unique target target'
  have same_allow := allow.trans allow'.symm
  have same_validate := validate.trans validate'.symm
  cases p; cases q
  simp_all

/-- **The plan law.** For a method of an interpreted descriptor and a decoded request, binding returns one plan,
    and it is the plan the contract describes. Nothing else is, and binding neither fails nor runs forever. -/
theorem bind_message_exact {m : request.Message} {d : descriptor.Method} {aliases : Slice alias.Alias} (fit : PlanExact.Patterned d)
    (sound : BindingReads.Sound m) (ready : BindingParts.Ready d) (names : RequestAddress.Aliases aliases.val) (p : request.Plan) :
    request.bind_message_with_aliases d m aliases = .ok p ↔ Plans m d aliases.val p := by
  obtain ⟨q, run, _⟩ := Triple.total_iff.mp (BindingTotal.bind_message_spec d m aliases) ⟨sound, ready, names⟩
  have is_plan := Triple.of_ok (PlanExact.bind_message_any m d aliases fit) trivial run
  exact ⟨fun h => Triple.of_ok (PlanExact.bind_message_any m d aliases fit) trivial h, fun h => by rw [run, Plans.unique h is_plan]⟩

end AuthzProof.PlanUnique
