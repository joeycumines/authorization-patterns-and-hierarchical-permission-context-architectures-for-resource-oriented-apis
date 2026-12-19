module
public import AuthzProof.AnswerChecks
public import AuthzProof.Alternation

/-! What a name that resolved to nothing may tell the caller (§4.3). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false
namespace AuthzProof.Answer
open Triple RequestTree Alternation
open Scan (First)
open CheckPreview Selectors Hierarchy Decision
attribute [local spec 1] RequestTree.any

/-! ## Where a binding looks for its target -/

theorem parent_spec (p : domain.Pattern) : ⦃⌜True⌝⦄ descriptor.geometry.Pattern.parent p
    ⦃⇓? q => ⌜q.atoms.val = above p.atoms.val⌝⦄ :=
  partial_iff.mpr fun _ _ e => by rw [pattern_parent] at e; cases e; rfl

attribute [local spec high] overlaps_spec parent_spec

theorem twin_spec (out : alloc.vec.Vec domain.Pattern) (p : domain.Pattern) :
    ⦃⌜True⌝⦄ descriptor.Binding.target_patterns_loop0_loop0 out p ⟨0, by decide⟩
    ⦃⇓? r => ⌜r.1 = p ∧ (r.2 = true → ∃ q ∈ out.val, Overlaps q p)⌝⦄ := by
  have walk := loop_partial (body := fun j => descriptor.Binding.target_patterns_loop0_loop0.body out p j)
    (fun _ => True) (fun r => r.1 = p ∧ (r.2 = true → ∃ q ∈ out.val, Overlaps q p))
    (by
      intro j _
      unfold descriptor.Binding.target_patterns_loop0_loop0.body
      returned [overlaps_spec] <;> grind [→ List.mem_of_getElem?])
  unfold descriptor.Binding.target_patterns_loop0_loop0
  exact walk _ trivial

/-- The names that `out` reaches are those that the parents of `qs` reach. -/
def Reaches (out qs : List domain.Pattern) : Prop :=
  Regular out ∧ ∀ s, (∃ p ∈ out, Overlaps p s) ↔ ∃ q ∈ qs, ∃ p : domain.Pattern, p.atoms.val = above q.atoms.val ∧ Overlaps p s

theorem same_overlaps {p q s : domain.Pattern} (h : p.atoms.val = q.atoms.val) : Overlaps p s ↔ Overlaps q s := by
  rw [pattern_same h]

theorem Reaches.grow {out qs q p} (h : Reaches out qs) (hq : Alternates q.atoms.val) (e : p.atoms.val = above q.atoms.val) :
    Reaches (out ++ [p]) (qs ++ [q]) := by
  refine ⟨fun x hx => ?_, fun s => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.1 x hx
    · cases List.mem_singleton.mp hx; rw [e]; exact hq.take _
  · simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, h.2 s]
    exact or_congr_right ⟨fun o => ⟨p, e, o⟩, fun ⟨r, er, o⟩ => (same_overlaps (er.trans e.symm)).mp o⟩

theorem Reaches.skip {out qs q p r} (h : Reaches out qs) (hq : Alternates q.atoms.val) (e : p.atoms.val = above q.atoms.val)
    (hr : r ∈ out) (twin : Overlaps r p) : Reaches out (qs ++ [q]) := by
  refine ⟨h.1, fun s => ?_⟩
  have hp : Alternates p.atoms.val := by rw [e]; exact hq.take _
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← h.2 s]
  refine ⟨.inl, fun o => o.elim id ?_⟩
  rintro ⟨x, ex, o⟩
  exact ⟨r, hr, (overlaps_congr (h.1 r hr) hp twin).mpr ((same_overlaps (ex.trans e.symm)).mp o)⟩

theorem take_more {xs : List α} {i : Nat} {x} (h : xs[i]? = some x) : xs.take (i + 1) = xs.take i ++ [x] := by
  rw [List.take_add_one, h]; rfl

theorem take_all {xs : List α} {i : Nat} (h : xs.length ≤ i) : xs.take i = xs := List.take_of_length_le h

theorem parents_reach (v : alloc.vec.Vec domain.Pattern) (regular : Regular v.val) :
    ⦃⌜True⌝⦄ descriptor.Binding.target_patterns_loop0 v (alloc.vec.Vec.new _) ⟨0, by decide⟩
    ⦃⇓? out => ⌜Reaches out.val v.val⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : alloc.vec.Vec domain.Pattern × Std.Usize) => descriptor.Binding.target_patterns_loop0.body v x.1 x.2)
    (fun x => Reaches x.1.val (v.val.take x.2.val)) (fun out => Reaches out.val v.val)
    (by
      rintro ⟨out, i⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.Binding.target_patterns_loop0.body
      returned [twin_spec]
      case vc3.isFalse h => rwa [take_all (Nat.le_of_not_lt h)] at ok
      all_goals
        have turn := regular _ (List.mem_of_getElem? ‹v.val[i.val]? = some _›)
        simp only [‹UScalar.val _ = i.val + 1›, take_more ‹v.val[i.val]? = some _›]
      · obtain ⟨_, dup⟩ := ‹_ ∧ (_ → ∃ q, q ∈ out.val ∧ _)›
        obtain ⟨q, hq, twin⟩ := dup ‹_›
        exact ok.skip turn ‹_› hq twin
      · obtain ⟨same, _⟩ := ‹_ ∧ (_ → ∃ q, q ∈ out.val ∧ _)›
        have grown := ok.grow turn ‹_›
        rw [← same] at grown
        simpa only [‹_ = out.val ++ [_]›] using grown)
  unfold descriptor.Binding.target_patterns_loop0
  exact walk _ ⟨by simp [Regular, alloc.vec.Vec.new], by simp [alloc.vec.Vec.new]⟩

/-- Dropping a parent that overlaps an earlier one loses nothing: both name the same resources. -/
theorem target_patterns_spec (b : descriptor.Binding) : ⦃⌜True⌝⦄ descriptor.Binding.target_patterns b
    ⦃⇓? v => ⌜Regular b.patterns.val → ∀ s, (∃ p ∈ v.val, Overlaps p s) ↔
      ∃ q ∈ b.patterns.val, ∃ p, Case.Site b q p ∧ Overlaps p s⌝⦄ := by
  refine partial_iff.mpr fun _ v e regular s => ?_
  unfold descriptor.Binding.target_patterns at e
  cases t : b.target with
  | ParentOf n =>
    rw [t] at e
    simpa [Case.Site, t] using (of_ok (parents_reach _ regular) trivial e).2 s
  | _ => rw [t] at e; cases (patterns_same b.patterns).symm.trans e; simp [Case.Site, t]

theorem binds_range_spec (b : descriptor.Binding) (site) : ⦃⌜True⌝⦄ server.binds_range b site
    ⦃⇓? r => ⌜Regular b.patterns.val → (r = true ↔ b.target = .Root ∨
      ∃ q ∈ b.patterns.val, ∃ p, Case.Site b q p ∧ Overlaps p site)⌝⦄ := by
  have walk := seek (fun p : domain.Pattern => Overlaps p site) (body := fun it => server.binds_range_loop.body b site it)
    (last := fun r => r = true ↔ b.target = .Root) (hit := fun _ r => r = true)
    (by
      intro it
      unfold server.binds_range_loop.body
      returned [is_root_spec]
      stepped)
  unfold server.binds_range server.binds_range_loop
  returned [target_patterns_spec, walk]
  rename_i reach _
  intro found regular
  rw [← reach regular site]
  rcases found with ⟨no, root⟩ | ⟨p, h, yes⟩
  · rw [root]; exact ⟨.inl, fun o => o.elim id fun ⟨p, m, o⟩ => absurd o (no p m)⟩
  · simp only [yes, true_iff]; exact .inr ⟨p, h.mem, h.1⟩

theorem overlaps_any_spec (ps : Slice domain.Pattern) (range) : ⦃⌜True⌝⦄ server.overlaps_any ps range
    ⦃⇓? r => ⌜r = true ↔ ∃ p ∈ ps.val, Overlaps p range⌝⦄ := by
  have walk := seek_any (fun p : domain.Pattern => Overlaps p range) (body := fun it => server.overlaps_any_loop.body range it)
    (by
      intro it
      unfold server.overlaps_any_loop.body
      returned
      stepped) ps.val
  unfold server.overlaps_any server.overlaps_any_loop
  returned [walk]

/-! ## What the caller could already observe -/

section
variable (k : Case) {B : Slice store.Boundary} (hB : B.val = k.boundaries)

/-- The binding names the site: the root always does, any other target through one of its patterns. -/
def Lands (b : descriptor.Binding) (site : domain.Pattern) : Prop :=
  b.target = .Root ∨ ∃ q ∈ b.patterns.val, ∃ p, Case.Site b q p ∧ Overlaps p site

theorem lands_spec (b site) : ⦃⌜True⌝⦄ server.binds_range b site
    ⦃⇓? r => ⌜Regular b.patterns.val → (r = true ↔ Lands b site)⌝⦄ := binds_range_spec b site

/-- One unconditional requirement of a read holds over all of `range`. -/
def HoldsOver (range : domain.Pattern) (r : descriptor.Requirement) : Prop :=
  ∃ site, Case.ReadSite r.binding range site ∧
    Lands r.binding site ∧ k.Proven r.permission.key site

theorem pattern_clone_spec (p : domain.Pattern) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 p⦄ domain.Pattern.Insts.CoreCloneClone.clone p ⦃Q⦄ := by rw [Alternation.pattern_same]; exact fun h => h

attribute [local spec high] pattern_clone_spec

/-- A read's site is unique, so the requirement holds there or nowhere. -/
theorem holds_at {k : Case} {range site r} (at' : Case.ReadSite r.binding range site) : HoldsOver k range r ↔
    Lands r.binding site ∧ k.Universal r.permission.key site ∧ ¬ k.Private r.permission.key site := by
  constructor
  · rintro ⟨s, h, rest⟩
    have : s = site := by
      unfold Case.ReadSite at h at'
      generalize r.binding.target = t at h at'
      cases t <;> first | exact h.trans (Eq.symm at') | exact pattern_same (h.trans (Eq.symm at'))
    exact this ▸ rest
  · exact fun h => ⟨site, at', h⟩

/-- The server rebuilds a binding around its own target. -/
theorem same_binding {b : descriptor.Binding} {t} (h : b.target = t) : { b with target := t } = b := by cases h; rfl

theorem bound_at {b : descriptor.Binding} {t site} {r : Bool} (regular : Regular b.patterns.val) (h : b.target = t)
    (x : Regular b.patterns.val → (r = true ↔ Lands { b with target := t } site)) :
    r = true ↔ Lands b site := by subst h; exact x regular

theorem at_root {b : descriptor.Binding} {range} (h : b.target = .Root) :
    Case.ReadSite b range ⟨alloc.vec.Vec.new _⟩ := by simp [Case.ReadSite, h, alloc.vec.Vec.new]
theorem at_resource {b : descriptor.Binding} {range n} (h : b.target = .Resource n) : Case.ReadSite b range range := by
  simp [Case.ReadSite, h]
theorem at_parent {b : descriptor.Binding} {range n q} (h : b.target = .Parent n) (e : q.atoms.val = above range.atoms.val) :
    Case.ReadSite b range q := by simpa [Case.ReadSite, h] using e
theorem at_parent_of {b : descriptor.Binding} {range n q} (h : b.target = .ParentOf n)
    (e : q.atoms.val = above range.atoms.val) : Case.ReadSite b range q := by simpa [Case.ReadSite, h] using e

section
variable {m : descriptor.Method} {before rest : List descriptor.Requirement} {P : descriptor.Requirement → Prop}
  {r : descriptor.Requirement} (same : m.requirements.val = before ++ r :: rest) (must : ¬ r.condition.isSome = true)
include same must

/-- One unconditional requirement that fails decides for the method. -/
theorem unobserved (no : ¬ P r) : false = true ↔ Case.unconditional m ≠ [] ∧ ∀ r ∈ Case.unconditional m, P r :=
  ⟨nofun, fun h => (no (h.2 r (by simp [Case.unconditional, same] at must ⊢; simp [must]))).elim⟩

omit must in
theorem passed_over {proved : Bool} (given : r.condition.isSome = true)
    (flag : proved = true ↔ before.filter (fun r => r.condition.isNone) ≠ [])
    (ok : ∀ r ∈ before.filter (fun r => r.condition.isNone), P r) :
    ∃ before, m.requirements.val = before ++ rest ∧
      (proved = true ↔ before.filter (fun r => r.condition.isNone) ≠ []) ∧
      ∀ r ∈ before.filter (fun r => r.condition.isNone), P r := by
  have skip : [r].filter (fun r => r.condition.isNone) = [] := by
    cases h : r.condition <;> simp [h] at given ⊢
  refine ⟨before ++ [r], by simp [same], ?_⟩
  rw [List.filter_append, skip, List.append_nil]; exact ⟨flag, ok⟩

theorem observed (ok : ∀ r ∈ before.filter (fun r => r.condition.isNone), P r) (yes : P r) :
    ∃ before, m.requirements.val = before ++ rest ∧
      (true = true ↔ before.filter (fun r => r.condition.isNone) ≠ []) ∧
      ∀ r ∈ before.filter (fun r => r.condition.isNone), P r := by
  have none : r.condition = none := by simpa using must
  refine ⟨before ++ [r], by simp [same], by simp [List.filter_append, none], fun x hx => ?_⟩
  simp only [List.filter_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact ok x hx
  · obtain ⟨hx, _⟩ := List.mem_filter.mp hx; cases List.mem_singleton.mp hx; exact yes
end

include hB in
theorem observes_spec (m : descriptor.Method) (range) (regular : ∀ r ∈ m.requirements.val, Regular r.binding.patterns.val) :
    ⦃⌜True⌝⦄ server.observes_range m range k.rules B ⦃⇓? b => ⌜b = true ↔ k.Observes m range⌝⦄ := by
  have closed := private_spec k hB
  have all := universal_spec k
  have walk := loop_partial
    (body := fun (x : Iter descriptor.Requirement × Bool) => server.observes_range_loop.body range k.rules B x.1 x.2)
    (fun x => ∃ before, m.requirements.val = before ++ x.1.remaining ∧
      (x.2 = true ↔ before.filter (fun r => r.condition.isNone) ≠ []) ∧
      ∀ r ∈ before.filter (fun r => r.condition.isNone), HoldsOver k range r)
    (fun b => b = true ↔ k.Observes m range)
    (by
      rintro ⟨it, proved⟩ ⟨before, same, flag, ok⟩
      dsimp only at same flag ok ⊢
      unfold server.observes_range_loop.body
      returned [closed, all, lands_spec]
      all_goals clear closed all
      case vc1.success.h_1 =>
        have all : before = m.requirements.val := by rw [same, Next.last ‹_› ‹_›, List.append_nil]
        subst all
        rw [flag]; exact ⟨fun h => ⟨h, ok⟩, fun h => h.1⟩
      case vc2.success.h_2.isTrue =>
        rw [Next.more ‹_› ‹_›] at same
        exact passed_over (P := HoldsOver k range) same (by assumption) flag ok
      all_goals
        rw [Next.more ‹_› ‹_›] at same
        have turn := regular _ (by rw [same]; exact List.mem_append_right _ (List.mem_cons_self ..))
        have bound := by
          first
          | exact bound_at turn ‹_› ‹Regular _ → (_ ↔ Lands _ _)›
          | exact bound_at turn rfl ‹Regular _ → (_ ↔ Lands _ _)›
        have here := by
          first
          | exact holds_at (k := k) (at_root (range := range) ‹_›)
          | exact holds_at (k := k) (at_resource (range := range) ‹_›)
          | exact holds_at (k := k) (at_parent ‹_› ‹_›)
          | exact holds_at (k := k) (at_parent_of ‹_› ‹_›)
        first
        | exact unobserved (P := HoldsOver k range) same ‹_› fun h => by
            have := bound.mpr (here.mp h).1; contradiction
        | exact unobserved (P := HoldsOver k range) same ‹_› fun h => by
            have := ‹_ ↔ k.Universal _ _›.mpr (here.mp h).2.1; contradiction
        | exact unobserved (P := HoldsOver k range) same ‹_› fun h => (here.mp h).2.2 (‹_ ↔ k.Private _ _›.mp ‹_›)
        | exact observed (P := HoldsOver k range) same ‹_› ok (here.mpr ⟨bound.mp ‹_›, ‹_ ↔ k.Universal _ _›.mp ‹_›,
            mt ‹_ ↔ k.Private _ _›.mpr ‹_›⟩)
        | simpa only [true_iff] using observed (P := HoldsOver k range) same ‹_› ok (here.mpr ⟨bound.mp ‹_›, ‹_ ↔ k.Universal _ _›.mp ‹_›,
            mt ‹_ ↔ k.Private _ _›.mpr ‹_›⟩))
  unfold server.observes_range server.observes_range_loop
  returned [walk]
  exact ⟨[], rfl, by simp, by simp⟩

theorem standard_eq_spec (a b : descriptor.Standard) : ⦃⌜True⌝⦄ descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a b
    ⦃⇓? r => ⌜r = true ↔ a = b⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    cases a <;> cases b <;> cases e <;> simp [descriptor.Standard.read_discriminant]

theorem methods_spec (c : descriptor.Catalog) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 c.methods.deref⦄ descriptor.Catalog.impl.methods c ⦃Q⦄ := fun h => h

theorem is_standard_spec (m : descriptor.Method) (o) : ⦃⌜True⌝⦄ descriptor.Method.is_standard m o
    ⦃⇓? b => ⌜b = true ↔ ∃ a, m.address = some a ∧ a.operation = o⌝⦄ := by
  unfold descriptor.Method.is_standard
  returned [standard_eq_spec] <;> simp_all

attribute [local spec high] is_standard_spec methods_spec

theorem reads_spec (c : descriptor.Catalog) (same : c = k.srv.catalog) (m : descriptor.Method) (range) :
    ⦃⌜True⌝⦄ server.reads_range c m range
    ⦃⇓? b => ⌜∀ a, m.address = some a → a.operation = .Get ∨ a.operation = .List → (b = true ↔ k.Reads m range)⌝⦄ := by
  have find := fun a : descriptor.Address => seek (fun r : descriptor.Resource => r.resource_type = a.resource_type)
    (body := fun it => server.reads_range_loop.body range a it)
    (last := fun b => b = false) (hit := fun r b => b = true ↔ ∃ p ∈ r.patterns.val, Overlaps p range)
    (by
      intro it
      unfold server.reads_range_loop.body
      returned [overlaps_any_spec]
      stepped)
  unfold server.reads_range server.reads_range_loop
  returned [find]
  · simp_all
  · rename_i a ha b
    intro h a' ha' op
    cases ha.symm.trans ha'
    subst same
    simp only [Case.Reads, ha, Option.some.injEq, exists_eq_left', op, true_and]
    rcases h with ⟨no, rfl⟩ | ⟨r, h, e⟩
    · simp only [Bool.false_eq_true, false_iff]; rintro ⟨r, h, _⟩; exact no r h.mem h.1
    · rw [e]; exact ⟨fun p => ⟨r, h, p⟩, fun ⟨r', h', p⟩ => First.unique h h' ▸ p⟩

include hB in
theorem range_observable_spec (c : descriptor.Catalog) (same : c = k.srv.catalog) (range)
    (regular : ∀ m ∈ c.methods.val, ∀ r ∈ m.requirements.val, Regular r.binding.patterns.val) :
    ⦃⌜True⌝⦄ server.range_observable c range k.rules B
    ⦃⇓? b => ⌜b = true ↔ ∃ m ∈ c.methods.val, k.Reads m range ∧ k.Observes m range⌝⦄ := by
  have reads := fun m => reads_spec k c same m range
  have walk := loop_partial (body := fun it => server.range_observable_loop.body c range k.rules B it)
    (fun it => ∃ before, c.methods.val = before ++ it.remaining ∧ ∀ m ∈ before, ¬ (k.Reads m range ∧ k.Observes m range))
    (fun b => b = true ↔ ∃ m ∈ c.methods.val, k.Reads m range ∧ k.Observes m range)
    (by
      rintro it ⟨before, all, no⟩
      have seen := fun m (h : m ∈ it.remaining) =>
        observes_spec k hB m range (regular m (all ▸ List.mem_append_right _ h))
      have seen' := fun m => (partial_iff (P := True)
        (Q := fun b => m ∈ it.remaining → (b = true ↔ k.Observes m range))).mpr fun _ _ e h => of_ok (seen m h) trivial e
      unfold server.range_observable_loop.body
      returned [reads, seen']
      all_goals clear seen seen' reads
      case vc1.success.h_1 =>
        have : before = c.methods.val := by rw [all, Next.last ‹_› ‹_›, List.append_nil]
        subst this; simpa using no
      all_goals
        have step := Next.more ‹_› ‹_›
        rw [step] at all
        first
        | (simp only [true_iff]
           refine ⟨_, all ▸ List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
           grind)
        | (refine ⟨before ++ [_], by rw [all]; exact (List.append_assoc _ [_] _).symm, fun m h => ?_⟩
           rcases List.mem_append.mp h with h | h
           · exact no m h
           · cases List.mem_singleton.mp h
             have only : ∀ m, k.Reads m range → ∃ a, m.address = some a ∧ (a.operation = .Get ∨ a.operation = .List) :=
               fun _ ⟨a, e, o, _⟩ => ⟨a, e, o⟩
             grind))
  unfold server.range_observable server.range_observable_loop
  returned [walk]
  exact ⟨[], rfl, by simp⟩

include hB in
theorem all_observable_spec (c : descriptor.Catalog) (same : c = k.srv.catalog) (ranges : Slice domain.Pattern)
    (regular : ∀ m ∈ c.methods.val, ∀ r ∈ m.requirements.val, Regular r.binding.patterns.val) :
    ⦃⌜True⌝⦄ server.all_observable c ranges k.rules B
    ⦃⇓? b => ⌜b = true ↔ ranges.val ≠ [] ∧ ∀ p ∈ ranges.val, k.Observable p⌝⦄ := by
  have one := fun range => range_observable_spec k hB c same range regular
  have walk := seek_all k.Observable (last := fun b => b = true ↔ ranges.val ≠ [])
    (body := fun it => server.all_observable_loop.body c ranges k.rules B it)
    (by
      intro it
      unfold server.all_observable_loop.body
      returned [one]
      all_goals clear one
      all_goals first
        | exact .inl ⟨Next.last ‹_› ‹_›, by simp_all⟩
        | (refine .inr ⟨_, _, Next.more ‹_› ‹_›, ?_, rfl⟩; subst same; simp_all [Case.Observable]; done)
        | (refine ⟨_, Next.more ‹_› ‹_›, ?_⟩; subst same; simp_all [Case.Observable]; done))
    ranges.val
  unfold server.all_observable server.all_observable_loop
  returned [walk]
  grind

/-- A caller is denied, or allowed, at every range or not at all. -/
theorem denied_everywhere_spec (key) (ranges : Slice domain.Pattern) :
    ⦃⌜True⌝⦄ server.denied_everywhere k.rules key ranges k.errors
    ⦃⇓? b => ⌜b = true ↔ ranges.val ≠ [] ∧ ∀ p ∈ ranges.val, k.Forbidden key p⌝⦄ := by
  have one := campaign_spec k
  have walk := seek_all (k.Forbidden key) (last := fun b => b = true ↔ ranges.val ≠ [])
    (body := fun it => server.denied_everywhere_loop.body k.rules key ranges k.errors it)
    (by
      intro it
      unfold server.denied_everywhere_loop.body
      returned [one]
      all_goals first
        | exact .inl ⟨Next.last ‹_› ‹_›, by simp_all⟩
        | (refine .inr ⟨_, _, Next.more ‹_› ‹_›, ?_, rfl⟩; grind)
        | (refine ⟨_, Next.more ‹_› ‹_›, ?_⟩; grind))
    ranges.val
  unfold server.denied_everywhere server.denied_everywhere_loop
  returned [walk]
  grind

include hB in
theorem holds_everywhere_spec (key) (ranges : Slice domain.Pattern) :
    ⦃⌜True⌝⦄ server.holds_everywhere k.rules B key ranges
    ⦃⇓? b => ⌜b = true ↔ ranges.val ≠ [] ∧ ∀ p ∈ ranges.val, k.Proven key p⌝⦄ := by
  have all := universal_spec k
  have closed := private_spec k hB
  have walk := seek_all (k.Proven key) (last := fun b => b = true ↔ ranges.val ≠ [])
    (body := fun it => server.holds_everywhere_loop.body k.rules B key ranges it)
    (by
      intro it
      unfold server.holds_everywhere_loop.body
      returned [all, closed]
      all_goals first
        | exact .inl ⟨Next.last ‹_› ‹_›, by simp_all⟩
        | (refine .inr ⟨_, _, Next.more ‹_› ‹_›, ?_, rfl⟩; grind [Case.Proven])
        | (refine ⟨_, Next.more ‹_› ‹_›, ?_⟩; grind [Case.Proven]))
    ranges.val
  unfold server.holds_everywhere server.holds_everywhere_loop
  returned [walk]
  grind

include hB in
theorem discloses_spec (c : descriptor.Catalog) (same : c = k.srv.catalog) (q : request.Check)
    (regular : ∀ m ∈ c.methods.val, ∀ r ∈ m.requirements.val, Regular r.binding.patterns.val) :
    ⦃⌜True⌝⦄ server.discloses_miss c k.method q k.rules B k.errors ⦃⇓? b => ⌜b = true ↔ k.Discloses q⌝⦄ := by
  have view := view_spec k
  have held := withheld_spec k hB
  have denied := denied_everywhere_spec k
  have holds := holds_everywhere_spec k hB
  have seen := fun ranges => all_observable_spec k hB c same ranges regular
  unfold server.discloses_miss
  returned [view, held, denied, holds, seen]
  all_goals clear view held denied holds seen
  all_goals simp_all [Case.Discloses]
  all_goals grind

include hB in
theorem miss_spec (c : descriptor.Catalog) (same : c = k.srv.catalog) (cs : Slice request.Check)
    (regular : ∀ m ∈ c.methods.val, ∀ r ∈ m.requirements.val, Regular r.binding.patterns.val) :
    ⦃⌜True⌝⦄ server.miss_denial c k.method cs k.rules B k.errors k.domain
    ⦃⇓? o => ⌜Tells (k.FirstDenial (fun c => ¬ k.Discloses c) cs.val) o⌝⦄ := by
  have may := fun q => discloses_spec k hB c same q regular
  have deny := denial_spec k
  have walk := seek_denial (fun c => ¬ k.Discloses c) (D := k.CheckDenial)
    (body := fun it => server.miss_denial_loop.body c k.method k.rules B k.errors k.domain it)
    (by
      intro it
      unfold server.miss_denial_loop.body
      returned [may, deny]
      stepped)
    cs.val
  unfold server.miss_denial server.miss_denial_loop
  returned [walk]
end

end AuthzProof.Answer
