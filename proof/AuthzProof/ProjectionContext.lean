module
public import AuthzProof.ProjectionGroups
public import AuthzProof.ProjectionMeaning
public import AuthzProof.KeyIdentity
public import AuthzProof.Lookup
public import AuthzProof.ScreenBatchRegion

/-! §§3.6, 4.1. One context states, for one anchor, the claims of every key that
    reaches it and hides no private rule beneath it. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionContext
open Triple ContextProjectionGeometry NameOrder Hierarchy ProjectionCells ProjectionClaims ProjectionGroups SchemaRules

/-! ## Keys of a catalog -/

private theorem distinct_step {keys p ps out} (prior : (keys.val.map (·.permission.key)).Nodup)
    (h : Contributes keys p ps (.Ok out)) : (out.val.map (·.permission.key)).Nodup := by
  obtain ⟨_, rel, view⟩ := h
  cases view
  cases rel with
  | pushOk _ fresh eq =>
    rw [eq, List.map_append]
    refine List.nodup_append.mpr ⟨prior, by simp, fun a ha b hb e => ?_⟩
    obtain ⟨k, m, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp m
    exact fresh i hi (e.trans (by simpa using hb))
  | mergeOk i hi _ _ _ _ _ _ eq =>
    have same : out.val.map (·.permission.key) = keys.val.map (·.permission.key) := by
      rw [eq, List.map_set]
      conv_rhs => rw [← List.set_getElem_self (as := keys.val.map (·.permission.key)) (i := i) (by simpa using hi)]
      simp
    rw [same]; exact prior

/-- A catalog lists each permission key once. -/
theorem distinct_keys {c} (facts : CatalogFacts c) : (c.keys.val.map (·.permission.key)).Nodup := by
  let D (v : Keys) := (v.val.map (·.permission.key)).Nodup
  refine Goes.keeps (fun _ v => D v) (fun m _ v w prior step => ?_) (by simp [D]) facts.keys
  obtain ⟨mid, reqs, writer⟩ := Then.ok step
  have ok : D mid := Goes.keeps (fun _ v => D v)
    (fun _ _ _ _ prev h => by obtain ⟨_, _, add⟩ := h; exact distinct_step prev add) prior reqs
  unfold WriterKeys at writer
  cases heq : m.writer <;> rw [heq] at writer
  case none => cases writer; exact ok
  obtain ⟨_, _, guards⟩ := writer
  refine Goes.keeps (fun _ v => D v) (fun _ _ _ _ prev h => ?_) ok guards
  obtain ⟨_, add, ⟨_, again⟩ | ⟨_, done⟩⟩ := Then.ok h
  · exact distinct_step (distinct_step prev add) again
  · cases done; exact distinct_step prev add

theorem key_found {c : descriptor.Catalog} (distinct : (c.keys.val.map (·.permission.key)).Nodup) {k}
    (m : k ∈ c.keys.val) : descriptor.Catalog.key c k.permission.key = .ok (some k) := by
  obtain ⟨r, run, law⟩ := Lookup.key c k.permission.key
  cases r with
  | none => exact absurd rfl (law k m)
  | some e =>
    have law : Scan.First (fun q => q.permission.key = k.permission.key) c.keys.val e := law
    have : e = k := List.inj_on_of_nodup_map distinct law.mem m law.1
    rw [run, this]

/-! ## What a context states -/

section
variable (catalog : descriptor.Catalog) (rules : List policy.Rule) (boundaries : Slice policy.document.Boundary)
  (anchor : name.Name) (profile : context.Profile) (budget : Option Std.Usize)

/-- A key is described at the anchor when it reaches it and no private rule may lie there or beneath (§3.7). -/
def Exposed (k : descriptor.Key) : Prop :=
  ReachKey k anchor ∧
  (∀ region : domain.Pattern, region.atoms.val = anchor.segments.val.map .Literal →
    ¬ Grants.PrivateBelow boundaries k.permission.key region) ∧
  ¬ ∃ r ∈ rules, HiddenRisk k.permission.key anchor r

/-- A listed form is a claim with its scope typed by what it names. -/
def Shaped (c : Claim) (f : Form) : Prop := Tag catalog c.2.1 f.1 ∧ f.2.1 = c.1 ∧ f.2.2 = c.2.2

/-- The context holds `f` for the permission `key`. -/
def Told (among : List descriptor.Key) (key : Str) (f : Form) : Prop :=
  ∃ k ∈ among, k.permission.key = key ∧ Exposed rules boundaries anchor k ∧
    ¬ OverBudget rules key anchor budget ∧ ∃ c, Claimed rules key anchor catalog k profile c ∧ Shaped catalog c f

def Omitted (among : List descriptor.Key) : Prop :=
  ∃ k ∈ among, Exposed rules boundaries anchor k ∧ OverBudget rules k.permission.key anchor budget

def shape (g : context.Group) : Form := (g.scope, g.kind, g.holes)

/-- **The context §3.6 asks for**, read through the response's key sets. -/
structure Described (sets : List context.KeySet) (c : context.Context) : Prop where
  here : c.anchor = anchor
  omitted : c.descendants_omitted = true ↔ Omitted rules boundaries anchor budget catalog.keys.val
  once : (c.claims.val.map shape).Nodup
  keys : ∀ g ∈ c.claims.val, ∃ s ∈ sets, s.id = g.key_set ∧
    ∀ k, k ∈ s.keys.val ↔ Told catalog rules boundaries anchor profile budget catalog.keys.val k (shape g)
  all : ∀ k f, Told catalog rules boundaries anchor profile budget catalog.keys.val k f → ∃ g ∈ c.claims.val, shape g = f
end

theorem Described.grow {catalog rules boundaries anchor profile budget sets sets' c}
    (d : Described catalog rules boundaries anchor profile budget sets c) (more : ∀ s ∈ sets, s ∈ sets') :
    Described catalog rules boundaries anchor profile budget sets' c :=
  ⟨d.here, d.omitted, d.once, fun g m => by obtain ⟨s, ms, h⟩ := d.keys g m; exact ⟨s, more s ms, h⟩, d.all⟩

theorem claimed_neat {rules : List policy.Rule} {key anchor catalog entry profile} (ca : Canonical anchor)
    (canon : ∀ r ∈ rules, Canonical r.scope) {c : Claim} (h : Claimed rules key anchor catalog entry profile c) :
    Canonical c.2.1 ∧ ∀ t ∈ c.2.2.val, Canonical (ScopeName t) := by
  refine ⟨h.1.canonical ca canon, fun t m => ?_⟩
  have rest := h.2.2.2
  cases profile with
  | ScopedClaims =>
    obtain ⟨n, turn, tag⟩ := (rest.2.2 t).mp m
    exact Tag.canonical (n := n) (turn.1.canonical ca canon) tag
  | GrantShaped => rw [rest.2.1] at m; exact absurd m List.not_mem_nil

/-! ## Reading the claims of one key into forms -/

theorem holesClone (v : alloc.vec.Vec context.Scope) :
    alloc.vec.CloneVec.clone context.Scope.Insts.CoreCloneClone v = .ok v :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr fun s _ => scopeClone s

theorem gathered (catalog : descriptor.Catalog) (key : Str) (cs : List Claim) {told n}
    (forms : alloc.vec.Vec Form) (keys : alloc.vec.Vec (alloc.vec.Vec Str)) (g : Grouped told n forms.val keys.val)
    (neat : ∀ c ∈ cs, Canonical c.2.1 ∧ ∀ t ∈ c.2.2.val, Canonical (ScopeName t))
    (room : n + cs.length + 2 < UScalarTy.Usize.size) :
    ∃ r, context.project_context_loop0_loop0 ⟨cs⟩ catalog forms keys key = .ok r ∧
      Grouped (fun k f => told k f ∨ k = key ∧ ∃ c ∈ cs, Shaped catalog c f) (n + cs.length) r.1.val r.2.val := by
  have walk : ⦃⌜True⌝⦄ context.project_context_loop0_loop0 ⟨cs⟩ catalog forms keys key
      ⦃⇓ r => ⌜Grouped (fun k f => told k f ∨ k = key ∧ ∃ c ∈ cs, Shaped catalog c f) (n + cs.length) r.1.val r.2.val⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter Claim × alloc.vec.Vec Form × alloc.vec.Vec (alloc.vec.Vec Str))
      (fun s => ∃ pre, cs = pre ++ s.1.remaining ∧
        Grouped (fun k f => told k f ∨ k = key ∧ ∃ c ∈ pre, Shaped catalog c f) (n + pre.length) s.2.1.val s.2.2.val)
      (fun s => s.1.remaining.length)
      (fun r : alloc.vec.Vec Form × alloc.vec.Vec (alloc.vec.Vec Str) =>
        Grouped (fun k f => told k f ∨ k = key ∧ ∃ c ∈ cs, Shaped catalog c f) (n + cs.length) r.1.val r.2.val) ?_ _
      ⟨[], rfl, g.congr fun k f => by simp⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, fs, ks⟩ ⟨pre, split, inv⟩
    dsimp only at split inv
    refine total_iff.mpr fun _ => ?_
    unfold context.project_context_loop0_loop0.body
    cases rest with
    | nil =>
      simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
      refine ⟨_, rfl, ?_⟩
      rw [List.append_nil] at split
      subst split; exact inv
    | cons c rest =>
      obtain ⟨kind, scope, holes⟩ := c
      obtain ⟨cn, chs⟩ := neat (kind, scope, holes) (by rw [split]; simp)
      obtain ⟨tag, rt, lt⟩ := scope_kind_exact catalog scope
      have len := congrArg List.length split
      simp only [List.length_append, List.length_cons] at len
      obtain ⟨⟨fs', ks'⟩, run, inv'⟩ := add_form_exact fs ks inv tag kind holes ⟨Tag.canonical cn lt, chs⟩ key (by omega)
      simp only [core.slice.iter.IteratorSliceIter.next_cons, rt, holesClone, run, bind_ok]
      refine ⟨_, rfl, ⟨pre ++ [(kind, scope, holes)], by simp [split], ?_⟩, by simp⟩
      rw [List.length_append, List.length_singleton, ← Nat.add_assoc]
      refine inv'.congr fun k f => ?_
      constructor
      · rintro ((h | ⟨e, c, m, s⟩) | ⟨e, rfl⟩)
        · exact .inl h
        · exact .inr ⟨e, c, List.mem_append_left _ m, s⟩
        · exact .inr ⟨e, _, List.mem_append_right _ List.mem_cons_self, lt, rfl, rfl⟩
      · rintro (h | ⟨e, c, m, s⟩)
        · exact .inl (.inl h)
        · rcases List.mem_append.mp m with m | m
          · exact .inl (.inr ⟨e, c, m, s⟩)
          · rw [List.mem_singleton.mp m] at s
            refine .inr ⟨e, ?_⟩
            obtain ⟨a, b, d⟩ := f
            obtain ⟨sa, sb, sd⟩ := s
            exact Prod.ext (Tag.unique sa lt) (Prod.ext sb sd)
  exact total walk trivial

/-! ## Reading every key -/

section
variable {catalog : descriptor.Catalog} {rules : Slice policy.Rule} {boundaries : Slice policy.document.Boundary}
  {anchor : name.Name} {profile : context.Profile} {budget : Option Std.Usize}

private theorem swept (distinct : (catalog.keys.val.map (·.permission.key)).Nodup) (ca : Canonical anchor)
    (canon : ∀ r ∈ rules.val, Canonical r.scope) (region : domain.Pattern)
    (here : region.atoms.val = anchor.segments.val.map .Literal)
    (room : 512 * rules.val.length + 70000 < UScalarTy.Usize.size)
    (wide : catalog.keys.val.length * (rules.val.length + 1) + 2 < UScalarTy.Usize.size) :
    ∃ r, context.project_context_loop0 ⟨catalog.keys.val⟩ catalog rules boundaries anchor profile budget
        (alloc.vec.Vec.new Form) (alloc.vec.Vec.new (alloc.vec.Vec Str)) false region = .ok r ∧
      Grouped (Told catalog rules.val boundaries anchor profile budget catalog.keys.val)
        (catalog.keys.val.length * (rules.val.length + 1)) r.1.val r.2.1.val ∧
      (r.2.2 = true ↔ Omitted rules.val boundaries anchor budget catalog.keys.val) := by
  have only : ∀ q : domain.Pattern, q.atoms.val = anchor.segments.val.map .Literal → q = region := by
    rintro ⟨q⟩ e
    rcases region with ⟨p⟩
    exact congrArg domain.Pattern.mk (Slice.val_inj (e.trans here.symm))
  have walk : ⦃⌜True⌝⦄ context.project_context_loop0 ⟨catalog.keys.val⟩ catalog rules boundaries anchor profile budget
        (alloc.vec.Vec.new Form) (alloc.vec.Vec.new (alloc.vec.Vec Str)) false region
      ⦃⇓ r => ⌜Grouped (Told catalog rules.val boundaries anchor profile budget catalog.keys.val)
          (catalog.keys.val.length * (rules.val.length + 1)) r.1.val r.2.1.val ∧
        (r.2.2 = true ↔ Omitted rules.val boundaries anchor budget catalog.keys.val)⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter descriptor.Key × alloc.vec.Vec Form × alloc.vec.Vec (alloc.vec.Vec Str) × Bool)
      (fun s => ∃ pre, catalog.keys.val = pre ++ s.1.remaining ∧
        Grouped (Told catalog rules.val boundaries anchor profile budget pre) (pre.length * (rules.val.length + 1))
          s.2.1.val s.2.2.1.val ∧ (s.2.2.2 = true ↔ Omitted rules.val boundaries anchor budget pre))
      (fun s => s.1.remaining.length)
      (fun r : alloc.vec.Vec Form × alloc.vec.Vec (alloc.vec.Vec Str) × Bool =>
        Grouped (Told catalog rules.val boundaries anchor profile budget catalog.keys.val)
          (catalog.keys.val.length * (rules.val.length + 1)) r.1.val r.2.1.val ∧
        (r.2.2 = true ↔ Omitted rules.val boundaries anchor budget catalog.keys.val)) ?_ _
      ⟨[], rfl, (Grouped.empty.weaken (Nat.zero_le _)).congr fun k f => by simp [Told], by simp [Omitted]⟩
      (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, fs, ks, omitted⟩ ⟨pre, split, inv, om⟩
    dsimp only at split inv om
    refine total_iff.mpr fun _ => ?_
    cases rest with
    | nil =>
      unfold context.project_context_loop0.body
      simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
      refine ⟨_, rfl, ?_⟩
      rw [List.append_nil] at split
      rw [split]; exact ⟨inv, om⟩
    | cons k rest =>
      have member : k ∈ catalog.keys.val := by rw [split]; simp
      have len := congrArg List.length split
      simp only [List.length_append, List.length_cons] at len
      have more : (pre ++ [k]).length * (rules.val.length + 1) =
          pre.length * (rules.val.length + 1) + (rules.val.length + 1) := by
        rw [List.length_append, List.length_singleton, Nat.succ_mul]
      have fits : (pre ++ [k]).length * (rules.val.length + 1) ≤ catalog.keys.val.length * (rules.val.length + 1) :=
        Nat.mul_le_mul_right _ (by simp; omega)
      have told (key f) : Told catalog rules.val boundaries anchor profile budget (pre ++ [k]) key f ↔
          Told catalog rules.val boundaries anchor profile budget pre key f ∨
          Told catalog rules.val boundaries anchor profile budget [k] key f := by
        simp only [Told, List.mem_append, or_and_right, exists_or]
      have oms : Omitted rules.val boundaries anchor budget (pre ++ [k]) ↔
          Omitted rules.val boundaries anchor budget pre ∨ Omitted rules.val boundaries anchor budget [k] := by
        simp only [Omitted, List.mem_append, or_and_right, exists_or]
      by_cases open_ : Exposed rules.val boundaries anchor k
      case neg =>
        have why : (¬ ∃ p ∈ k.patterns.val, Reaches p anchor) ∨
            Grants.PrivateBelow boundaries k.permission.key region ∨
            (∃ r ∈ rules.val, HiddenRisk k.permission.key anchor r) := by
          by_cases a : ReachKey k anchor
          · by_cases b : Grants.PrivateBelow boundaries k.permission.key region
            · exact .inr (.inl b)
            · by_cases c : ∃ r ∈ rules.val, HiddenRisk k.permission.key anchor r
              · exact .inr (.inr c)
              · exact absurd ⟨a, fun q e => only q e ▸ b, c⟩ open_
          · exact .inl a
        have skip := context_key_withheld catalog rules boundaries anchor profile budget region k rest fs ks omitted why
        refine ⟨_, skip, ⟨pre ++ [k], by simp [split], (inv.weaken (by omega)).congr fun key f => ?_, ?_⟩, by simp⟩
        · rw [told]
          exact ⟨.inl, fun h => h.elim id fun ⟨q, m, _, e, _⟩ => absurd (List.mem_singleton.mp m ▸ e) open_⟩
        · rw [oms]
          exact om.trans ⟨.inl, fun h => h.elim id fun ⟨q, m, e, _⟩ => absurd (List.mem_singleton.mp m ▸ e) open_⟩
      obtain ⟨b, rb, lb⟩ := key_reaches k anchor
      obtain ⟨b1, rb1, lb1⟩ := Grants.private_below boundaries k.permission.key region
      obtain ⟨b2, rb2, lb2⟩ := private_rule_exact rules k.permission.key anchor
      obtain rfl : b = true := lb.mpr open_.1
      obtain rfl : b1 = false := Bool.eq_false_iff.mpr fun h => open_.2.1 region here (lb1.mp h)
      obtain rfl : b2 = false := Bool.eq_false_iff.mpr fun h => open_.2.2 (lb2.mp h)
      obtain ⟨cs, late, run, over, size, _, mem⟩ := project_key_exact catalog rules k.permission.key anchor profile budget k
        (key_found distinct member) ca canon room
      obtain ⟨⟨fs', ks'⟩, go, inv'⟩ := gathered catalog k.permission.key cs.val fs ks inv
        (fun c m => claimed_neat ca canon ((mem c).mp m).2) (by omega)
      refine ⟨.cont (⟨rest⟩, fs', ks', omitted || late), ?_, ⟨pre ++ [k], by simp [split], ?_, ?_⟩, by simp⟩
      · unfold context.project_context_loop0.body
        simp only [core.slice.iter.IteratorSliceIter.next_cons, rb, rb1, rb2, run, bind_ok, ite_true, Bool.false_eq_true, ite_false,
          alloc.vec.Vec.deref_eq, core.slice.Slice.iter, go]
        cases omitted <;> rfl
      · refine (inv'.weaken (by omega)).congr fun key f => ?_
        rw [told]
        refine or_congr Iff.rfl ?_
        constructor
        · rintro ⟨rfl, c, m, s⟩
          obtain ⟨ok, claim⟩ := (mem c).mp m
          exact ⟨k, List.mem_cons_self, rfl, open_, fun h => Bool.false_ne_true (ok.symm.trans (over.mpr h)), c, claim, s⟩
        · rintro ⟨q, m, e, _, within, c, claim, s⟩
          obtain rfl := List.mem_singleton.mp m
          subst e
          refine ⟨rfl, c, (mem c).mpr ⟨Bool.eq_false_iff.mpr (mt over.mp within), claim⟩, s⟩
      · rw [oms, Bool.or_eq_true, om, over]
        refine or_congr Iff.rfl ⟨fun h => ⟨k, List.mem_cons_self, open_, h⟩, ?_⟩
        rintro ⟨q, m, _, h⟩
        exact List.mem_singleton.mp m ▸ h
  exact total walk trivial
end

/-! ## Numbering the key sets of a context -/

private theorem group_turn {forms : alloc.vec.Vec Form} {keys : alloc.vec.Vec (alloc.vec.Vec Str)}
    {sets out : alloc.vec.Vec context.KeySet} {claims claims' : alloc.vec.Vec context.Group} {i j : Std.Usize}
    {s : context.Scope} {k : context.Kind} {v : alloc.vec.Vec context.Scope} {ks ys : alloc.vec.Vec Str} {id : Std.I32}
    (lt : i < forms.len) (hk : keys.val[i.val]? = some ks) (hf : forms.val[i.val]? = some (s, k, v))
    (ry : context.sort_dedup_texts ks = .ok ys) (ro : context.key_set_id sets ys = .ok (id, out))
    (rc : claims.push ⟨s, id, k, v⟩ = .ok claims') (rj : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok j) :
    context.project_context_loop1.body forms keys sets claims i = .ok (.cont (out, claims', j)) := by
  have copy : alloc.vec.CloneVec.clone alloc.string.CloneString ks = .ok ks :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun s _ => textClone s
  unfold context.project_context_loop1.body
  simp -implicitDefEqProofs only [lt, ite_true, ProjectionMerge.known hk, copy, ry, alloc.vec.Vec.deref_eq, ro, ProjectionMerge.known hf,
    scopeClone, holesClone, rc, rj, bind_ok]

private theorem numbered {told n} (forms : alloc.vec.Vec Form) (keys : alloc.vec.Vec (alloc.vec.Vec Str))
    (g : Grouped told n forms.val keys.val) (sets : alloc.vec.Vec context.KeySet) (t : Table sets.val)
    (room : sets.val.length + n + 2 < 2 ^ 31) :
    ∃ out claims, context.project_context_loop1 sets (alloc.vec.Vec.new context.Group) forms keys ⟨0, by decide⟩ =
        .ok (out, claims) ∧ Table out.val ∧ sets.val <+: out.val ∧ out.val.length ≤ sets.val.length + n ∧
      claims.val.map shape = forms.val ∧
      (∀ c ∈ claims.val, ∃ s ∈ out.val, s.id = c.key_set ∧ ∀ k, k ∈ s.keys.val ↔ told k (shape c)) ∧
      ∀ s ∈ out.val, s ∈ sets.val ∨ ∃ c ∈ claims.val, c.key_set = s.id := by
  have big : 2 ^ 31 < UScalarTy.Usize.size := by decide
  have size := g.size
  obtain ⟨cap, limit⟩ : ∃ cap : Nat, cap = 2 ^ 31 := ⟨_, rfl⟩
  rw [← limit] at room big
  let Good (i : Nat) (out : alloc.vec.Vec context.KeySet) (claims : alloc.vec.Vec context.Group) : Prop :=
    Table out.val ∧ sets.val <+: out.val ∧ out.val.length ≤ sets.val.length + i ∧ claims.val.map shape = forms.val.take i ∧
      (∀ c ∈ claims.val, ∃ s ∈ out.val, s.id = c.key_set ∧ ∀ k, k ∈ s.keys.val ↔ told k (shape c)) ∧
      ∀ s ∈ out.val, s ∈ sets.val ∨ ∃ c ∈ claims.val, c.key_set = s.id
  have walk : ⦃⌜True⌝⦄ context.project_context_loop1 sets (alloc.vec.Vec.new context.Group) forms keys ⟨0, by decide⟩
      ⦃⇓ r => ⌜Good forms.val.length r.1 r.2⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec context.KeySet × alloc.vec.Vec context.Group × Std.Usize)
      (fun s => s.2.2.val ≤ forms.val.length ∧ Good s.2.2.val s.1 s.2.1) (fun s => forms.val.length - s.2.2.val)
      (fun r : alloc.vec.Vec context.KeySet × alloc.vec.Vec context.Group => Good forms.val.length r.1 r.2) ?_
      (sets, alloc.vec.Vec.new context.Group, ⟨0, by decide⟩)
      ⟨Nat.zero_le _, t, List.prefix_rfl, Nat.le_refl _, by simp, by simp, fun s m => .inl m⟩
      (by simp [LoopBound.steps]; omega)
    rintro ⟨out, claims, i⟩ ⟨le, tab, ext, few, shapes, named, used⟩
    dsimp only at le tab ext few shapes named used
    refine total_iff.mpr fun _ => ?_
    by_cases lt : i < forms.len
    case neg =>
      unfold context.project_context_loop1.body
      simp only [lt, ite_false]
      have e : i.val = forms.val.length := by have := mt (inside forms i).mpr lt; omega
      exact ⟨_, rfl, e ▸ ⟨tab, ext, few, shapes, named, used⟩⟩
    have li := (inside forms i).mp lt
    have lk : i.val < keys.val.length := g.even ▸ li
    have hf := List.getElem?_eq_getElem li
    generalize forms.val[i.val] = f at hf
    have hk := List.getElem?_eq_getElem lk
    generalize keys.val[i.val] = ks at hk
    have mk := List.mem_of_getElem? hk
    have fks := g.few ks mk
    obtain ⟨s, k, v⟩ := f
    obtain ⟨ys, ry, sorted, mem⟩ := sort_texts ks (by omega)
    have some_ : ys.val ≠ [] := by
      obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil _ (g.some_ ks mk)
      exact List.ne_nil_of_mem ((mem x).mpr m)
    obtain ⟨id, out', ro, tab', ⟨new, mn, idn, keysn⟩, grew⟩ := key_set_id_exact out ys tab sorted some_ (limit ▸ by omega)
    have cl : claims.val.length = i.val := by have := congrArg List.length shapes; simp at this; omega
    obtain ⟨claims', rc, ec⟩ := total (push_spec claims ⟨s, id, k, v⟩) (by omega)
    obtain ⟨j, rj, ej⟩ := total (add_spec i ⟨1, by decide⟩) (by show i.val + 1 < _; omega)
    have ej : j.val = i.val + 1 := ej
    have pre : out.val <+: out'.val := by
      rcases grew with rfl | ⟨x, e, _⟩
      · exact List.prefix_rfl
      · exact e ▸ List.prefix_append _ _
    refine ⟨_, group_turn lt hk hf ry ro rc rj, ⟨show j.val ≤ _ by omega, show Good j.val out' claims' from ?_⟩,
      show forms.val.length - j.val < forms.val.length - i.val by omega⟩
    refine ⟨tab', ext.trans pre, ?_, ?_, fun c m => ?_, fun x m => ?_⟩
    · rcases grew with rfl | ⟨x, e, _⟩
      · omega
      · rw [e]; simp; omega
    · rw [ec, ej, List.take_add_one, hf, List.map_append, shapes]; rfl
    · rw [ec] at m
      rcases List.mem_append.mp m with m | m
      · obtain ⟨x, mx, h⟩ := named c m
        exact ⟨x, pre.subset mx, h⟩
      · rw [List.mem_singleton.mp m]
        exact ⟨new, mn, idn, fun q => by rw [keysn, mem]; exact g.mem i.val _ ks hf hk q⟩
    · rw [ec]
      have old (m : x ∈ out.val) : x ∈ sets.val ∨ ∃ c ∈ claims.val ++ [(⟨s, id, k, v⟩ : context.Group)], c.key_set = x.id :=
        (used x m).imp_right fun ⟨c, mc, e⟩ => ⟨c, List.mem_append_left _ mc, e⟩
      rcases grew with rfl | ⟨y, e, ey⟩
      · exact old m
      · rw [e] at m
        rcases List.mem_append.mp m with m | m
        · exact old m
        · exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self, by rw [List.mem_singleton.mp m, ey]⟩
  obtain ⟨⟨out, claims⟩, run, tab, ext, few, shapes, named, used⟩ := total walk trivial
  replace few : out.val.length ≤ sets.val.length + forms.val.length := few
  rw [List.take_length] at shapes
  exact ⟨out, claims, run, tab, ext, by omega, shapes, named, used⟩

/-- **One context, exactly.** Its key sets extend the response's table, and every set added is used here. -/
theorem project_context_exact (catalog : descriptor.Catalog) (rules : Slice policy.Rule)
    (boundaries : Slice policy.document.Boundary) (anchor : name.Name) (requested : Slice name.Name)
    (profile : context.Profile) (budget : Option Std.Usize) (sets : alloc.vec.Vec context.KeySet)
    (distinct : (catalog.keys.val.map (·.permission.key)).Nodup) (ca : Canonical anchor)
    (canon : ∀ r ∈ rules.val, Canonical r.scope) (t : Table sets.val)
    (room : 512 * rules.val.length + 70000 < UScalarTy.Usize.size)
    (wide : sets.val.length + catalog.keys.val.length * (rules.val.length + 1) + 2 < 2 ^ 31) :
    ∃ c out, context.project_context catalog rules boundaries anchor requested profile budget sets = .ok (c, out) ∧
      Described catalog rules.val boundaries anchor profile budget out.val c ∧ c.requested_anchors = requested ∧
      Table out.val ∧ sets.val <+: out.val ∧
      out.val.length ≤ sets.val.length + catalog.keys.val.length * (rules.val.length + 1) ∧
      ∀ s ∈ out.val, s ∈ sets.val ∨ ∃ g ∈ c.claims.val, g.key_set = s.id := by
  have big : 2 ^ 31 < UScalarTy.Usize.size := by decide
  obtain ⟨region, _, rr, same, rl⟩ := Enforcement.exactly anchor
  have here := (rl region).mpr same
  obtain ⟨⟨fs, ks, omitted⟩, r0, g, om⟩ := swept (boundaries := boundaries) (profile := profile) (budget := budget)
    distinct ca canon region here room (by omega)
  obtain ⟨out, claims, r1, tab, ext, few, shapes, named, used⟩ := numbered fs ks g sets t (by omega)
  have copy : alloc.slice.Slice.to_vec name.Name.Insts.CoreCloneClone requested = .ok requested :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun n _ => nameClone n
  have ks_ : descriptor.Catalog.impl.keys catalog = .ok catalog.keys := rfl
  refine ⟨⟨anchor, requested, claims, omitted⟩, out, ?_, ⟨rfl, om, shapes ▸ g.once, named, fun k f h => ?_⟩, rfl, tab, ext, few, used⟩
  · unfold context.project_context
    simp only [rr, ks_, core.slice.Slice.iter, r0, r1, nameClone, copy, bind_ok]
  · obtain ⟨c, m, e⟩ := List.mem_map.mp (shapes ▸ g.all k f h)
    exact ⟨c, m, e⟩

#print axioms project_context_exact
end AuthzProof.ProjectionContext
