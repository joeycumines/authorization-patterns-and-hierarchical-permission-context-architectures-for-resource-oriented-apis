module
public import AuthzProof.Chain
public import AuthzProof.ItemFilters
public import AuthzProof.PendingDemand

/-! Exact specification and totality for `Pin::check_served_read`, `ReadCheck::finish`,
    and `Pin::may_report_missing` (§4.3). -/

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
set_option autoImplicit false
set_option linter.deprecated.syntax false

namespace AuthzProof.ServedReadLaws
open Chain Enforcement Grants Hierarchy

/-! ## Canonical names, domains, and parent patterns -/

private theorem pathBytes_eq_spelling (parts : List Str) :
    PathBytes (parts.map NameFields.octets) = (spelling parts).length := by
  induction parts with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [PathBytes, spelling, NameFields.octets]
    | cons y ys =>
      have h1 : PathBytes ((x :: y :: ys).map NameFields.octets) =
          x.bytes.val.length + PathBytes ((y :: ys).map NameFields.octets) + 1 := by
        simp only [List.map_cons, PathBytes, List.isEmpty_cons, Bool.false_eq_true, ite_false,
          List.sum_cons, List.length_cons, NameFields.octets]
        omega
      have h2 : (spelling (x :: y :: ys)).length = x.bytes.val.length + 1 + (spelling (y :: ys)).length := by
        rw [spelling_cons]
        simp [List.length_append, List.length_cons]
        omega
      omega

private theorem canonical_valid_ids {n : name.Name} (hn : Canonical n) (p : domain.Pattern) :
    ValidPrefixIDs p n := by
  intro i hs _ _ _
  exact (NameBytes.limits hn).2.2.2 _ (List.getElem_mem hs)

private theorem canonical_bounded {n : name.Name} (hn : Canonical n) :
    BoundedPath (n.segments.val.map NameFields.octets) := by
  obtain ⟨hbytes, _, hsegs, _⟩ := NameBytes.limits hn
  have hsp : n.path.bytes.val = spelling n.segments.val := represented hn
  refine ⟨by simpa using hsegs, ?_⟩
  rw [pathBytes_eq_spelling, ← hsp]
  exact hbytes

private theorem binds_iff_realizes {p : domain.Pattern} {n : name.Name} (hn : Canonical n) :
    Binds p n ↔ Realizes p (n.segments.val.map NameFields.octets) := by
  obtain ⟨b, hrun, hlaw⟩ := pattern_matches p n
  have hiff := pattern_matches_iff_realizes p n (canonical_valid_ids hn p)
  have htr : Binds p n ↔ domain.Pattern.matches p n = .ok true := by
    rw [hrun, Result.ok.injEq]; exact hlaw.symm
  rw [htr, hiff]
  exact and_iff_left (canonical_bounded hn)

private theorem parentFold_sound {xs acc ps : List domain.Pattern}
    (h : CatalogRegisterMethodsKeys.ParentFold xs acc ps)
    {P : domain.Pattern → Prop} (hacc : ∀ q ∈ acc, P q)
    (hstep : ∀ p ∈ xs, ∀ q, CatalogRegisterMethodsKeys.ParentOf p q → P q) :
    ∀ q ∈ ps, P q := by
  induction h with
  | nil => exact hacc
  | skip _ _ _ _ ih => exact ih hacc (fun p hp => hstep p (List.mem_cons_of_mem _ hp))
  | push parent hof _ _ _ ih =>
    refine ih (fun q hq => ?_) (fun p hp => hstep p (List.mem_cons_of_mem _ hp))
    rcases List.mem_append.mp hq with hq | hq
    · exact hacc q hq
    · cases List.mem_singleton.mp hq
      exact hstep _ List.mem_cons_self _ hof

private theorem parentFold_domain_iff {xs : List domain.Pattern} {ps : List domain.Pattern}
    (h : CatalogRegisterMethodsKeys.ParentFold xs [] ps)
    (hreg : ∀ p ∈ xs, SchemaRules.Regular p)
    {n : name.Name} (hn : Canonical n) :
    (∃ q ∈ ps, Binds q n) ↔ ∃ p ∈ xs, MatchesAtoms (above p.atoms.val) (n.segments.val.map NameFields.octets) := by
  have hps_reg : ∀ q ∈ ps, SchemaRules.Regular q :=
    SchemaRules.parents_regular h (by simp) hreg
  constructor
  · rintro ⟨q, hq, hbinds⟩
    have hq_from : ∃ p ∈ xs, CatalogRegisterMethodsKeys.ParentOf p q :=
      parentFold_sound (P := fun q => ∃ p ∈ xs, CatalogRegisterMethodsKeys.ParentOf p q)
        h (by simp) (fun p hp q hof => ⟨p, hp, hof⟩) q hq
    obtain ⟨p, hp, hof⟩ := hq_from
    have hreal : Realizes q (n.segments.val.map NameFields.octets) := (binds_iff_realizes hn).mp hbinds
    refine ⟨p, hp, ?_⟩
    unfold MatchesAtoms
    have heq : q.atoms.val = above p.atoms.val := hof
    refine ⟨heq ▸ hreal.1, fun i hi hj => ?_⟩
    have hqi : i < q.atoms.val.length := by rw [heq]; exact hi
    have hdes := hreal.2 i hqi hj
    simpa [heq] using hdes
  · rintro ⟨p, hp, hmatch⟩
    let parentAtoms : Vec domain.Atom :=
      ⟨above p.atoms.val, Nat.lt_of_le_of_lt (by unfold above; exact List.length_take_le' _ _) p.atoms.bound⟩
    let parent : domain.Pattern := { atoms := parentAtoms }
    have hof : CatalogRegisterMethodsKeys.ParentOf p parent := rfl
    have hpar_reg : SchemaRules.Regular parent := (hreg p hp).front hof
    obtain ⟨q, hq, hover⟩ := SchemaRules.parents_cover h p hp parent hof
    have hpar_real : Realizes parent (n.segments.val.map NameFields.octets) := hmatch
    have hpar_binds : Binds parent n := (binds_iff_realizes hn).mpr hpar_real
    exact ⟨q, hq, SchemaRules.overlap_binds hpar_reg (hps_reg q hq) hover hpar_binds⟩

private theorem binding_domain_test (b : descriptor.Binding)
    (hreg : ∀ p ∈ b.patterns.val, SchemaRules.Regular p)
    {site : name.Name} (hsite : Canonical site) :
    ∃ ps ok_, descriptor.Binding.target_patterns b = .ok ps ∧
      domain.in_domain ps.deref site = .ok ok_ ∧
      (ok_ = true ↔ BindingDomain b (site.segments.val.map NameFields.octets)) := by
  obtain ⟨ps, _, hrun, rfl, hlaw⟩ := Grants.domains b
  have hdom : Domains b ps := (hlaw ps).mpr rfl
  obtain ⟨ok_, hin, hin_iff⟩ := Grants.in_domain ps site
  refine ⟨ps, ok_, hrun, by simpa [Vec.deref_eq] using hin, hin_iff.trans ?_⟩
  unfold BindingDomain
  unfold Domains at hdom
  cases hbt : b.target with
  | ParentOf _ =>
    rw [hbt] at hdom
    exact parentFold_domain_iff hdom hreg hsite
  | Root | Resource _ | Parent _ =>
    rw [hbt] at hdom
    subst hdom
    unfold Hierarchy.Domain
    exact exists_congr fun p => and_congr_right fun _ => binds_iff_realizes hsite

/-! ## `binds_target` and `observable_reads` -/

private theorem binds_target_exact (m : descriptor.Method)
    (hreg : ∀ r ∈ m.requirements.val, ∀ p ∈ r.binding.patterns.val, SchemaRules.Regular p)
    {target : name.Name} (htarget : Canonical target) :
    Tests (server.flow.binds_target m target) (BindsTarget m target) := by
  have hrep : Represented target := represented htarget
  obtain ⟨par, hpar_run, hpar_can, hpar_segs⟩ := NameBytes.parent_closed htarget
  have hdp : DirectParent target par := ⟨represented hpar_can, hpar_segs⟩
  have hpar_only : ∀ p, DirectParent target p ↔ p = par :=
    fun p => ⟨fun hp => hp.unique hdp, fun e => e ▸ hdp⟩
  have hloop : ∀ (rs : List descriptor.Requirement),
      (∀ r ∈ rs, ∀ p ∈ r.binding.patterns.val, SchemaRules.Regular p) →
      Tests (server.flow.binds_target_loop ⟨rs⟩ target)
        (∀ r ∈ rs, r.condition = none →
          match r.binding.target with
          | .Root => True
          | .Resource _ => BindingDomain r.binding (target.segments.val.map NameFields.octets)
          | .Parent _ | .ParentOf _ => ∃ parent, DirectParent target parent ∧
              BindingDomain r.binding (parent.segments.val.map NameFields.octets)) := by
    intro rs
    induction rs with
    | nil =>
      intro _
      refine ⟨true, ?_, by simp⟩
      unfold server.flow.binds_target_loop
      exact SchemaRules.iterate_done (by simp [server.flow.binds_target_loop.body])
    | cons r rest ih =>
      intro hreg_rs
      have hr_reg : ∀ p ∈ r.binding.patterns.val, SchemaRules.Regular p :=
        hreg_rs r List.mem_cons_self
      have hrest_reg : ∀ r' ∈ rest, ∀ p ∈ r'.binding.patterns.val, SchemaRules.Regular p :=
        fun r' hr' => hreg_rs r' (List.mem_cons_of_mem _ hr')
      obtain ⟨b_rest, hrest_run, hrest_iff⟩ := ih hrest_reg
      unfold server.flow.binds_target_loop
      cases hbt : r.binding.target with
      | Root =>
        have hstep : server.flow.binds_target_loop.body target ⟨r :: rest⟩ = .ok (.cont ⟨rest⟩) := by
          simp [server.flow.binds_target_loop.body, hbt]
        refine ⟨b_rest, ?_, hrest_iff.trans (by simp [hbt])⟩
        change iterate (fun x => server.flow.binds_target_loop.body target x) (rest.length + 1 + 1) _ = _
        rw [SchemaRules.iterate_step hstep]
        exact hrest_run
      | Resource _ =>
        cases hcond : r.condition with
        | some c =>
          have hstep : server.flow.binds_target_loop.body target ⟨r :: rest⟩ = .ok (.cont ⟨rest⟩) := by
            simp [server.flow.binds_target_loop.body, hbt, nameClone, hcond, core.option.Option.is_none]
          refine ⟨b_rest, ?_, hrest_iff.trans (by simp [hcond])⟩
          change iterate (fun x => server.flow.binds_target_loop.body target x) (rest.length + 1 + 1) _ = _
          rw [SchemaRules.iterate_step hstep]
          exact hrest_run
        | none =>
          obtain ⟨ps, ok_, hpats, hin, htest_iff⟩ := binding_domain_test r.binding hr_reg htarget
          cases ok_ with
          | false =>
            have hstep : server.flow.binds_target_loop.body target ⟨r :: rest⟩ = .ok (.done false) := by
              unfold server.flow.binds_target_loop.body
              simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hbt, nameClone, hcond,
                core.option.Option.is_none, Option.isNone_none, ite_true, hpats, hin, Bool.false_eq_true, ite_false]
            refine ⟨false, SchemaRules.iterate_done hstep, ?_⟩
            have hno : ¬ BindingDomain r.binding (target.segments.val.map NameFields.octets) :=
              fun h => Bool.noConfusion (htest_iff.mpr h)
            simp [hbt, hcond, hno]
          | true =>
            have hstep : server.flow.binds_target_loop.body target ⟨r :: rest⟩ = .ok (.cont ⟨rest⟩) := by
              unfold server.flow.binds_target_loop.body
              simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hbt, nameClone, hcond,
                core.option.Option.is_none, Option.isNone_none, ite_true, hpats, hin]
            have hyes : BindingDomain r.binding (target.segments.val.map NameFields.octets) := htest_iff.mp rfl
            refine ⟨b_rest, ?_, hrest_iff.trans (by simp [hbt, hcond, hyes])⟩
            change iterate (fun x => server.flow.binds_target_loop.body target x) (rest.length + 1 + 1) _ = _
            rw [SchemaRules.iterate_step hstep]
            exact hrest_run
      | Parent _ | ParentOf _ =>
        cases hcond : r.condition with
        | some c =>
          have hstep : server.flow.binds_target_loop.body target ⟨r :: rest⟩ = .ok (.cont ⟨rest⟩) := by
            simp [server.flow.binds_target_loop.body, hbt, hpar_run, hcond, core.option.Option.is_none]
          refine ⟨b_rest, ?_, hrest_iff.trans (by simp [hcond])⟩
          change iterate (fun x => server.flow.binds_target_loop.body target x) (rest.length + 1 + 1) _ = _
          rw [SchemaRules.iterate_step hstep]
          exact hrest_run
        | none =>
          obtain ⟨ps, ok_, hpats, hin, htest_iff⟩ := binding_domain_test r.binding hr_reg hpar_can
          cases ok_ with
          | false =>
            have hstep : server.flow.binds_target_loop.body target ⟨r :: rest⟩ = .ok (.done false) := by
              unfold server.flow.binds_target_loop.body
              simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hbt, hpar_run, hcond,
                core.option.Option.is_none, Option.isNone_none, ite_true, hpats, hin, Bool.false_eq_true, ite_false]
            refine ⟨false, SchemaRules.iterate_done hstep, ?_⟩
            have hno : ¬ BindingDomain r.binding (par.segments.val.map NameFields.octets) :=
              fun h => Bool.noConfusion (htest_iff.mpr h)
            simp [hbt, hcond, hpar_only, hno]
          | true =>
            have hstep : server.flow.binds_target_loop.body target ⟨r :: rest⟩ = .ok (.cont ⟨rest⟩) := by
              unfold server.flow.binds_target_loop.body
              simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hbt, hpar_run, hcond,
                core.option.Option.is_none, Option.isNone_none, ite_true, hpats, hin]
            have hyes : BindingDomain r.binding (par.segments.val.map NameFields.octets) := htest_iff.mp rfl
            refine ⟨b_rest, ?_, hrest_iff.trans (by simp [hbt, hcond, hpar_only, hyes])⟩
            change iterate (fun x => server.flow.binds_target_loop.body target x) (rest.length + 1 + 1) _ = _
            rw [SchemaRules.iterate_step hstep]
            exact hrest_run
  unfold server.flow.binds_target BindsTarget
  obtain ⟨b, hrun, hiff⟩ := hloop m.requirements.val hreg
  refine ⟨b, ?_, hiff⟩
  dsimp only
  rw [show core.slice.Slice.iter (Vec.deref m.requirements) = .ok ⟨m.requirements.val⟩ from rfl, bind_ok, hrun]

/-- Served reads of `target`: address-only Get or List methods (matching `Method::observes` / `Collision.Observer`). -/
def ServedReadsExact (cat : descriptor.Catalog) (target : name.Name) (read : List (Str × descriptor.Target)) : Prop :=
  ∃ r ∈ cat.resources.val, Hierarchy.Domain r.patterns.val (target.segments.val.map NameFields.octets) ∧
    ∃ m ∈ cat.methods.val, Observer r.resource_type m ∧
      BindsTarget m target ∧ read = (ReadTests m).val

private theorem observable_reads_inner (ty : Str) (ms : List descriptor.Method)
    (hreg : ∀ m ∈ ms, ∀ r ∈ m.requirements.val, ∀ p ∈ r.binding.patterns.val, SchemaRules.Regular p)
    {target : name.Name} (htarget : Canonical target)
    (acc : Vec (Vec (Str × descriptor.Target)))
    (room : acc.val.length + ms.length < UScalarTy.Usize.size) :
    ∃ out, server.flow.observable_reads_loop0_loop0 ⟨ms⟩ target acc ty = .ok out ∧
      out.val.length ≤ acc.val.length + ms.length ∧
      ∀ read : List (Str × descriptor.Target),
        (∃ v ∈ out.val, v.val = read) ↔
          (∃ v ∈ acc.val, v.val = read) ∨
          (∃ m ∈ ms, Observer ty m ∧ BindsTarget m target ∧ read = (ReadTests m).val) := by
  induction ms generalizing acc with
  | nil =>
    refine ⟨acc, ?_, by simp, by simp⟩
    unfold server.flow.observable_reads_loop0_loop0
    exact SchemaRules.iterate_done (by simp [server.flow.observable_reads_loop0_loop0.body])
  | cons m rest ih =>
    have hm_reg : ∀ r ∈ m.requirements.val, ∀ p ∈ r.binding.patterns.val, SchemaRules.Regular p :=
      hreg m List.mem_cons_self
    have hrest_reg : ∀ m' ∈ rest, ∀ r ∈ m'.requirements.val, ∀ p ∈ r.binding.patterns.val, SchemaRules.Regular p :=
      fun m' hm' => hreg m' (List.mem_cons_of_mem _ hm')
    obtain ⟨bg, hbg, hbg_iff⟩ := Grants.served_read m ty .Get
    obtain ⟨bl, hbl, hbl_iff⟩ := Grants.served_read m ty .List
    obtain ⟨bt, hbt, hbt_iff⟩ := binds_target_exact m hm_reg htarget
    have hobs_iff : (bg = true ∨ bl = true) ↔ Observer ty m := by
      unfold Observer; rw [hbg_iff, hbl_iff]
    by_cases htake : (bg = true ∨ bl = true) ∧ bt = true
    · obtain ⟨hobs_b, hbt_eq⟩ := htake
      have hlt : acc.val.length + 1 < UScalarTy.Usize.size :=
        Nat.lt_of_le_of_lt (by rw [List.length_cons]; omega) room
      let acc1 : Vec (Vec (Str × descriptor.Target)) := ⟨acc.val ++ [ReadTests m], by simpa using hlt⟩
      have hpush : Vec.push acc (ReadTests m) = .ok acc1 := Vec.push_of_lt acc (ReadTests m) hlt
      have hstep : server.flow.observable_reads_loop0_loop0.body target ty ⟨m :: rest⟩ acc =
          .ok (.cont (⟨rest⟩, acc1)) := by
        rcases hobs_b with hbg_eq | hbl_eq
        · simp [server.flow.observable_reads_loop0_loop0.body, hbg, hbg_eq, hbt, hbt_eq, read_tests, hpush]
        · cases bg <;>
            simp [server.flow.observable_reads_loop0_loop0.body, hbg, hbl, hbl_eq, hbt, hbt_eq, read_tests, hpush]
      have ha1 : acc1.val.length = acc.val.length + 1 := by simp [acc1]
      obtain ⟨out, hrun, hlen, hmem⟩ := ih hrest_reg acc1 (by
        rw [ha1]; exact Nat.lt_of_le_of_lt (by rw [List.length_cons]; omega) room)
      refine ⟨out, ?_, by rw [List.length_cons]; omega, fun read => (hmem read).trans ?_⟩
      · unfold server.flow.observable_reads_loop0_loop0
        change iterate (fun x => server.flow.observable_reads_loop0_loop0.body target ty x.1 x.2)
          (rest.length + 1 + 1) _ = _
        rw [SchemaRules.iterate_step hstep]
        exact hrun
      · have hobs_m : Observer ty m := hobs_iff.mp hobs_b
        have hbt_m : BindsTarget m target := hbt_iff.mp hbt_eq
        have hmem_acc1 : ∀ v, v ∈ acc1.val ↔ v ∈ acc.val ∨ v = ReadTests m := by
          intro v; simp [acc1]
        constructor
        · rintro (⟨v, hv, rfl⟩ | ⟨m', hm', ho, hb, rfl⟩)
          · rcases (hmem_acc1 v).mp hv with hv | rfl
            · exact .inl ⟨v, hv, rfl⟩
            · exact .inr ⟨m, List.mem_cons_self, hobs_m, hbt_m, rfl⟩
          · exact .inr ⟨m', List.mem_cons_of_mem _ hm', ho, hb, rfl⟩
        · rintro (⟨v, hv, rfl⟩ | ⟨m', hm', ho, hb, rfl⟩)
          · exact .inl ⟨v, (hmem_acc1 v).mpr (.inl hv), rfl⟩
          · rcases List.mem_cons.mp hm' with rfl | hm'
            · exact .inl ⟨ReadTests m', (hmem_acc1 _).mpr (.inr rfl), rfl⟩
            · exact .inr ⟨m', hm', ho, hb, rfl⟩
    · have hstep : server.flow.observable_reads_loop0_loop0.body target ty ⟨m :: rest⟩ acc =
          .ok (.cont (⟨rest⟩, acc)) := by
        cases hbg_v : bg <;> cases hbl_v : bl <;> cases hbt_v : bt <;>
          simp_all [server.flow.observable_reads_loop0_loop0.body]
      obtain ⟨out, hrun, hlen, hmem⟩ := ih hrest_reg acc
        (Nat.lt_of_le_of_lt (by rw [List.length_cons]; omega) room)
      refine ⟨out, ?_, by rw [List.length_cons]; omega, fun read => (hmem read).trans ?_⟩
      · unfold server.flow.observable_reads_loop0_loop0
        change iterate (fun x => server.flow.observable_reads_loop0_loop0.body target ty x.1 x.2)
          (rest.length + 1 + 1) _ = _
        rw [SchemaRules.iterate_step hstep]
        exact hrun
      · have hnot : ¬ (Observer ty m ∧ BindsTarget m target) := by
          rintro ⟨ho, hb⟩
          exact htake ⟨hobs_iff.mpr ho, hbt_iff.mpr hb⟩
        simp only [List.mem_cons]
        constructor
        · rintro (h | ⟨m', hm', ho, hb, rfl⟩)
          · exact .inl h
          · exact .inr ⟨m', .inr hm', ho, hb, rfl⟩
        · rintro (h | ⟨m', rfl | hm', ho, hb, rfl⟩)
          · exact .inl h
          · exact (hnot ⟨ho, hb⟩).elim
          · exact .inr ⟨m', hm', ho, hb, rfl⟩

private theorem observable_reads_exact (cat : descriptor.Catalog)
    (hreg : ∀ m ∈ cat.methods.val, ∀ r ∈ m.requirements.val, ∀ p ∈ r.binding.patterns.val, SchemaRules.Regular p)
    (hroom : cat.resources.val.length * cat.methods.val.length < UScalarTy.Usize.size)
    {target : name.Name} (htarget : Canonical target) :
    ∃ reads, server.flow.observable_reads cat target = .ok reads ∧
      ∀ read : List (Str × descriptor.Target),
        (∃ v ∈ reads.val, v.val = read) ↔ ServedReadsExact cat target read := by
  have houter : ∀ (rs : List descriptor.Resource) (acc : Vec (Vec (Str × descriptor.Target))),
      acc.val.length + rs.length * cat.methods.val.length < UScalarTy.Usize.size →
      ∃ out, server.flow.observable_reads_loop0 ⟨rs⟩ cat target acc = .ok out ∧
        ∀ read : List (Str × descriptor.Target),
          (∃ v ∈ out.val, v.val = read) ↔
            (∃ v ∈ acc.val, v.val = read) ∨
            (∃ r ∈ rs, Hierarchy.Domain r.patterns.val (target.segments.val.map NameFields.octets) ∧
              ∃ m ∈ cat.methods.val, Observer r.resource_type m ∧ BindsTarget m target ∧ read = (ReadTests m).val) := by
    intro rs
    induction rs with
    | nil =>
      intro acc _
      refine ⟨acc, ?_, by simp⟩
      unfold server.flow.observable_reads_loop0
      exact SchemaRules.iterate_done (by simp [server.flow.observable_reads_loop0.body])
    | cons r rest ih =>
      intro acc room
      obtain ⟨inDom, hinDom, hinDom_iff⟩ := Grants.in_domain r.patterns target
      have hdom_iff : inDom = true ↔ Hierarchy.Domain r.patterns.val (target.segments.val.map NameFields.octets) := by
        refine hinDom_iff.trans ?_
        unfold Hierarchy.Domain
        exact exists_congr fun p => and_congr_right fun _ => binds_iff_realizes htarget
      cases inDom with
      | false =>
        have hno : ¬ Hierarchy.Domain r.patterns.val (target.segments.val.map NameFields.octets) :=
          fun h => Bool.noConfusion (hdom_iff.mpr h)
        have hstep : server.flow.observable_reads_loop0.body cat target ⟨r :: rest⟩ acc = .ok (.cont (⟨rest⟩, acc)) := by
          simp [server.flow.observable_reads_loop0.body, descriptor.Resource.impl.patterns, hinDom]
        obtain ⟨out, hrun, hmem⟩ := ih acc
          (Nat.lt_of_le_of_lt (by rw [List.length_cons, Nat.succ_mul]; omega) room)
        refine ⟨out, ?_, fun read => (hmem read).trans ?_⟩
        · unfold server.flow.observable_reads_loop0
          change iterate (fun x => server.flow.observable_reads_loop0.body cat target x.1 x.2)
            (rest.length + 1 + 1) _ = _
          rw [SchemaRules.iterate_step hstep]
          exact hrun
        · simp [hno]
      | true =>
        have hyes : Hierarchy.Domain r.patterns.val (target.segments.val.map NameFields.octets) := hdom_iff.mp rfl
        have hstep_room : acc.val.length + cat.methods.val.length < UScalarTy.Usize.size :=
          Nat.lt_of_le_of_lt (by rw [List.length_cons, Nat.succ_mul]; omega) room
        obtain ⟨acc1, hinner, hlen1, hmem1⟩ := observable_reads_inner r.resource_type cat.methods.val hreg htarget acc hstep_room
        have hstep : server.flow.observable_reads_loop0.body cat target ⟨r :: rest⟩ acc = .ok (.cont (⟨rest⟩, acc1)) := by
          unfold server.flow.observable_reads_loop0.body
          simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, descriptor.Resource.impl.patterns,
            Vec.deref_eq, hinDom, ite_true, descriptor.Resource.impl.resource_type,
            descriptor.Catalog.impl.methods, core.slice.iter.into_iter_eq_ok,
            show alloc.string.String.deref r.resource_type = .ok r.resource_type from rfl, hinner]
        have hnext_room : acc1.val.length + rest.length * cat.methods.val.length < UScalarTy.Usize.size :=
          Nat.lt_of_le_of_lt (by rw [List.length_cons, Nat.succ_mul]; omega) room
        obtain ⟨out, hrun, hmem⟩ := ih acc1 hnext_room
        refine ⟨out, ?_, fun read => (hmem read).trans ?_⟩
        · unfold server.flow.observable_reads_loop0
          change iterate (fun x => server.flow.observable_reads_loop0.body cat target x.1 x.2)
            (rest.length + 1 + 1) _ = _
          rw [SchemaRules.iterate_step hstep]
          exact hrun
        · rw [hmem1 read]
          constructor
          · rintro ((hacc | hcur) | ⟨r', hr', hd, hm⟩)
            · exact .inl hacc
            · exact .inr ⟨r, List.mem_cons_self, hyes, hcur⟩
            · exact .inr ⟨r', List.mem_cons_of_mem _ hr', hd, hm⟩
          · rintro (hacc | ⟨r', hr', hd, hm⟩)
            · exact .inl (.inl hacc)
            · rcases List.mem_cons.mp hr' with rfl | hr'
              · exact .inl (.inr hm)
              · exact .inr ⟨r', hr', hd, hm⟩
  obtain ⟨out, hrun, hmem⟩ := houter cat.resources.val (Vec.new _) (by simpa [Vec.new] using hroom)
  refine ⟨out, ?_, fun read => (hmem read).trans (by simp [ServedReadsExact, Vec.new])⟩
  unfold server.flow.observable_reads
  simp only [descriptor.Catalog.impl.resources, core.slice.iter.into_iter_eq_ok, bind_ok]
  exact hrun

/-! ## `Pending.judge`, `visibility`, and `shows` -/

private theorem judge_exact (s : server.Server) (a : server.Authority) :
    ∃ st, Pending.judge s a = .ok st ∧
      st.revision = a.revision ∧ st.subject = a.subject ∧ st.domain = Grants.Domain s ∧
      st.alerts = a.alerts ∧ st.rules = a.rules ∧ st.predicates = s.handlers.predicates ∧
      st.errors = s.errors := by
  unfold Pending.judge Pending.start
  have hdom : server.Server.impl.domain s = .ok (Grants.Domain s) := rfl
  have hrules : alloc.vec.CloneVec.clone policy.Rule.Insts.CoreCloneClone a.rules = .ok a.rules :=
    PointCheck.rules_copy a.rules
  have hpreds : alloc.vec.CloneVec.clone alloc.string.CloneString s.handlers.predicates = .ok s.handlers.predicates :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun _ _ => textClone _
  have halerts : alloc.vec.CloneVec.clone policy.Alert.Insts.CoreCloneClone a.alerts = .ok a.alerts :=
    Handler.alerts_clone _
  obtain ⟨vopen, hvopen⟩ : ∃ v, server.verdict.Verdict.open false = .ok v := ⟨_, rfl⟩
  simp only [hdom, textClone, alloc.string.String.from_str, halerts, hvopen,
    show alloc.string.String.new = .ok (Str.ofBytes []) from rfl, hrules, hpreds, bind_ok]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sureAt_iff_static_allowed {s : server.Server} {a : server.Authority} {st : Pending}
    (hr : st.rules = a.rules)
    (target : name.Name) (req : Str × descriptor.Target) :
    SureAt st target req ↔ ReadReqStatic s a target req .Allowed := by
  unfold SureAt ReadReqStatic
  cases req.2 <;> simp [hr]

private theorem refused_iff_not_sure_not_open {s : server.Server} {a : server.Authority} {st : Pending}
    (hr : st.rules = a.rules) (he : st.errors = s.errors) (hp : st.predicates = s.handlers.predicates)
    (target : name.Name) (req : Str × descriptor.Target) :
    (¬ SureAt st target req ∧ ¬ OpenAt st target req) ↔ ReadReqStatic s a target req .Refused := by
  unfold SureAt OpenAt Undecided ReadReqStatic
  cases req.2 with
  | Root => simp [hr]
  | Parent _ | ParentOf _ => simp [hr]
  | Resource _ =>
    have hdisj : ¬ (Decision.Established a.rules.val req.1 target ∧ Decision.Refused a.rules.val req.1 target s.errors) := by
      rintro ⟨hest, href⟩
      obtain ⟨v, _, hrr, hrs, _⟩ := Decision.screening a.rules req.1 target s.errors
      have h1 : v = .Allowed := hrs.mpr hest
      have h2 : v = .Refuse := hrr.mpr href
      rw [h1] at h2; cases h2
    simp only [hr, he, hp]
    tauto

private theorem visibility_loop_exact (st : Pending) (target : name.Name) (rep : Represented target)
    (rs : List (Vec (Str × descriptor.Target))) (best : ReadVisibility)
    (hbest : best = .Refused ∨ best = .Pending) :
    ∃ rv, server.flow.visibility_loop ⟨rs⟩ st target best = .ok rv ∧
      (rv = .Allowed ↔ ∃ read ∈ rs, ReadSure st target read.val) ∧
      (rv = .Refused ↔ best = .Refused ∧ ∀ read ∈ rs, ¬ ReadSure st target read.val ∧ ¬ ReadOpen st target read.val) := by
  induction rs generalizing best with
  | nil =>
    refine ⟨best, ?_, ?_, ?_⟩
    · unfold server.flow.visibility_loop
      exact SchemaRules.iterate_done (by simp [server.flow.visibility_loop.body])
    · rcases hbest with rfl | rfl <;> simp
    · rcases hbest with rfl | rfl <;> simp
  | cons read rest ih =>
    obtain ⟨v, hv_run, hv_sure, hv_open⟩ := Enforcement.visibility st target rep read
    unfold server.flow.visibility_loop
    cases v with
    | Allowed =>
      have hstep : server.flow.visibility_loop.body st target ⟨read :: rest⟩ best = .ok (.done .Allowed) := by
        simp [server.flow.visibility_loop.body, Vec.deref_eq, hv_run]
      have hsure : ReadSure st target read.val := hv_sure.mp rfl
      refine ⟨.Allowed, SchemaRules.iterate_done hstep, ?_, ?_⟩
      · exact iff_of_true rfl ⟨read, List.mem_cons_self, hsure⟩
      · exact iff_of_false (by intro h; cases h) (fun ⟨_, h⟩ => (h read List.mem_cons_self).1 hsure)
    | Pending =>
      have hstep : server.flow.visibility_loop.body st target ⟨read :: rest⟩ best = .ok (.cont (⟨rest⟩, .Pending)) := by
        simp [server.flow.visibility_loop.body, Vec.deref_eq, hv_run]
      have hnsure : ¬ ReadSure st target read.val := fun h => by cases hv_sure.mpr h
      have hopen : ReadOpen st target read.val := hv_open.mp rfl
      obtain ⟨rv, hrun, ha, hr⟩ := ih .Pending (.inr rfl)
      refine ⟨rv, ?_, ha.trans ?_, hr.trans ?_⟩
      · change iterate (fun x => server.flow.visibility_loop.body st target x.1 x.2) (rest.length + 1 + 1) _ = _
        rw [SchemaRules.iterate_step hstep]
        exact hrun
      · simp [hnsure]
      · simp [hopen]
    | Refused =>
      have hstep : server.flow.visibility_loop.body st target ⟨read :: rest⟩ best = .ok (.cont (⟨rest⟩, best)) := by
        simp [server.flow.visibility_loop.body, Vec.deref_eq, hv_run]
      have hnsure : ¬ ReadSure st target read.val := fun h => by cases hv_sure.mpr h
      have hnopen : ¬ ReadOpen st target read.val := fun h => by cases hv_open.mpr h
      obtain ⟨rv, hrun, ha, hr⟩ := ih best hbest
      refine ⟨rv, ?_, ha.trans ?_, hr.trans ?_⟩
      · change iterate (fun x => server.flow.visibility_loop.body st target x.1 x.2) (rest.length + 1 + 1) _ = _
        rw [SchemaRules.iterate_step hstep]
        exact hrun
      · simp [hnsure]
      · simp [hnsure, hnopen]

private theorem shows_exact (st : Pending) (reads : Slice (Vec (Str × descriptor.Target)))
    (target : name.Name) (rep : Represented target) (facts : policy.Facts) :
    Tests (server.flow.shows st reads target facts)
      (∃ read ∈ reads.val, Enforcement.ServedRead st target facts read.val) := by
  unfold server.flow.shows server.flow.shows_loop
  refine Scan.any (server.flow.shows_loop.body st target facts) _ rfl (fun read rest => ?_) reads.val
  obtain ⟨b, hrun, hiff⟩ := readable_exact st target facts rep read
  cases b with
  | true => exact .inl ⟨hiff.mp rfl, by simp [server.flow.shows_loop.body, Vec.deref_eq, hrun]⟩
  | false => exact .inr ⟨fun h => Bool.noConfusion (hiff.mpr h), by simp [server.flow.shows_loop.body, Vec.deref_eq, hrun]⟩

private theorem readCheck_iff_dynamic {s : server.Server} {a : server.Authority} {st : Pending}
    (hr : st.rules = a.rules) (he : st.errors = s.errors) (hp : st.predicates = s.handlers.predicates)
    (hs : st.subject = a.subject) (hv : st.revision = a.revision)
    (target : name.Name) (facts : policy.Facts) (req : Str × descriptor.Target) :
    Enforcement.ReadCheck st target facts req ↔ ReadReqDynamic s a target facts req := by
  unfold Enforcement.ReadCheck ReadReqDynamic Authorizes
  cases req.2 with
  | Root => simp [hr]
  | Parent _ | ParentOf _ => simp [hr]
  | Resource _ => simp [hr, he, hp, hs, hv]

/-! ## Public specifications -/

/-- Exact specification of `Pin::check_served_read` and `ReadCheck::finish`, using `ServedReadsExact`. -/
def ServedReadSpecExact (pin : server.Pin) (target : name.Name) (sr : server.point.ServedRead) : Prop :=
  let staticAllows := ∃ read, ServedReadsExact pin.server.store.catalog target read ∧ read ≠ [] ∧
    ∀ req ∈ read, ReadReqStatic pin.server pin.authority target req .Allowed
  let staticRefused := ∀ read, ServedReadsExact pin.server.store.catalog target read → read = [] ∨
    ∃ req ∈ read, ReadReqStatic pin.server pin.authority target req .Refused
  (sr = .Readable ↔ staticAllows) ∧ (sr = .Hidden ↔ staticRefused) ∧
    ∀ rc, sr = .NeedsFacts rc →
      ∀ obsRaw : Made.Raw server.Observation, Made.size (α := server.Observation) obsRaw ≤ Storage.userEnd →
        ∃ mo, Made.make (α := server.Observation) obsRaw = .ok mo ∧ ∀ obs, mo = some obs →
          ∃ fr, server.point.ReadCheck.finish rc obs = .ok fr ∧
            ((obs.revision ≠ pin.authority.revision ∨ obs.name ≠ target) → ∃ st, fr = .Err st ∧ PinFault pin st) ∧
            (obs.revision = pin.authority.revision ∧ obs.name = target →
              (fr = .Ok .Readable ∨ fr = .Ok .Hidden) ∧
              (fr = .Ok .Readable ↔ ∃ facts, obs.row = .Member facts ∧ ∃ read, ServedReadsExact pin.server.store.catalog target read ∧ read ≠ [] ∧
                ∀ req ∈ read, ReadReqDynamic pin.server pin.authority target facts req))

/-- **`Pin::check_served_read` and `ReadCheck::finish` satisfy `ServedReadSpecExact`.** -/
theorem check_served_read_spec (pin : server.Pin) (target : name.Name) (htarget : Canonical target)
    (hreg : ∀ m ∈ pin.server.store.catalog.methods.val, ∀ r ∈ m.requirements.val,
      ∀ p ∈ r.binding.patterns.val, SchemaRules.Regular p)
    (hcatRoom : pin.server.store.catalog.resources.val.length * pin.server.store.catalog.methods.val.length < UScalarTy.Usize.size)
    (hrulesFit : pin.authority.rules.val.length + pin.authority.rules.val.length < UScalarTy.Usize.size) :
    ∃ sr, server.point.Pin.check_served_read pin target = .ok sr ∧ ServedReadSpecExact pin target sr := by
  have hrep : Represented target := represented htarget
  obtain ⟨st, hjudge, hrev, hsub, hdom, halerts, hrules, hpreds, herrs⟩ := judge_exact pin.server pin.authority
  obtain ⟨reads, hreads, hreads_iff⟩ := observable_reads_exact pin.server.store.catalog hreg hcatRoom htarget
  obtain ⟨rv, hvis, hvis_allow, hvis_ref⟩ := visibility_loop_exact st target hrep reads.val .Refused (.inl rfl)
  have hcat : store.Store.impl.catalog pin.server.store = .ok pin.server.store.catalog := rfl
  have hvis_full : server.flow.visibility st reads.deref target = .ok rv := by
    unfold server.flow.visibility
    simpa [Vec.deref_eq, core.slice.iter.into_iter_eq_ok] using hvis
  have hallow_iff : (∃ read ∈ reads.val, ReadSure st target read.val) ↔
      ∃ read, ServedReadsExact pin.server.store.catalog target read ∧ read ≠ [] ∧
        ∀ req ∈ read, ReadReqStatic pin.server pin.authority target req .Allowed := by
    constructor
    · rintro ⟨v, hv, hne, hall⟩
      exact ⟨v.val, (hreads_iff v.val).mp ⟨v, hv, rfl⟩, hne,
        fun req hq => (sureAt_iff_static_allowed hrules target req).mp (hall req hq)⟩
    · rintro ⟨read, hsr, hne, hall⟩
      obtain ⟨v, hv, rfl⟩ := (hreads_iff read).mpr hsr
      exact ⟨v, hv, hne, fun req hq => (sureAt_iff_static_allowed hrules target req).mpr (hall req hq)⟩
  have href_read_iff (read : List (Str × descriptor.Target)) :
      (¬ ReadSure st target read ∧ ¬ ReadOpen st target read) ↔
      (read = [] ∨ ∃ req ∈ read, ReadReqStatic pin.server pin.authority target req .Refused) := by
    unfold ReadSure ReadOpen
    constructor
    · rintro ⟨hns, hno⟩
      by_cases hnil : read = []
      · exact .inl hnil
      · right
        by_contra hall
        push Not at hall
        have hso : ∀ req ∈ read, SureAt st target req ∨ OpenAt st target req := by
          intro req hq
          have hnr := hall req hq
          rw [← refused_iff_not_sure_not_open hrules herrs hpreds target req] at hnr
          tauto
        by_cases hany : ∃ req ∈ read, OpenAt st target req
        · exact hno ⟨hnil, hso, hany⟩
        · push Not at hany
          exact hns ⟨hnil, fun req hq => (hso req hq).resolve_right (hany req hq)⟩
    · rintro (rfl | ⟨req, hq, href⟩)
      · simp
      · have ⟨hns, hno⟩ := (refused_iff_not_sure_not_open hrules herrs hpreds target req).mpr href
        exact ⟨fun ⟨_, hall⟩ => hns (hall req hq), fun ⟨_, hall, _⟩ => (hall req hq).elim hns hno⟩
  have href_iff : (∀ read ∈ reads.val, ¬ ReadSure st target read.val ∧ ¬ ReadOpen st target read.val) ↔
      ∀ read, ServedReadsExact pin.server.store.catalog target read →
        read = [] ∨ ∃ req ∈ read, ReadReqStatic pin.server pin.authority target req .Refused := by
    constructor
    · intro h read hsr
      obtain ⟨v, hv, rfl⟩ := (hreads_iff read).mpr hsr
      exact (href_read_iff v.val).mp (h v hv)
    · intro h v hv
      exact (href_read_iff v.val).mpr (h v.val ((hreads_iff v.val).mp ⟨v, hv, rfl⟩))
  unfold server.point.Pin.check_served_read
  rw [hjudge, bind_ok, hcat, bind_ok, hreads, bind_ok]
  dsimp only
  rw [hvis_full, bind_ok]
  cases rv with
  | Allowed =>
    refine ⟨.Readable, rfl, ?_, ?_, fun _ h => by cases h⟩
    · exact iff_of_true rfl (hallow_iff.mp (hvis_allow.mp rfl))
    · refine iff_of_false (by intro h; cases h) (fun href => ?_)
      have hcontra := hvis_ref.mpr ⟨rfl, href_iff.mpr href⟩
      cases hcontra
  | Refused =>
    refine ⟨.Hidden, rfl, ?_, ?_, fun _ h => by cases h⟩
    · refine iff_of_false (by intro h; cases h) (fun hall => ?_)
      have hcontra := hvis_allow.mpr (hallow_iff.mpr hall)
      cases hcontra
    · exact iff_of_true rfl (href_iff.mp (hvis_ref.mp rfl).2)
  | Pending =>
    have hfits : RulesFit st := by rw [RulesFit, hrules]; exact hrulesFit
    obtain ⟨dem, hdem, hgathers⟩ := Enforcement.destination_demand hfits target hrep reads
    let rc : server.point.ReadCheck := { state := st, reads, demand := dem }
    refine ⟨.NeedsFacts rc, by simp [Vec.deref_eq, hdem, rc], ?_, ?_, fun rc' hrc => ?_⟩
    · refine iff_of_false (by intro h; cases h) (fun hall => ?_)
      have hcontra := hvis_allow.mpr (hallow_iff.mpr hall)
      cases hcontra
    · refine iff_of_false (by intro h; cases h) (fun href => ?_)
      have hcontra := hvis_ref.mpr ⟨rfl, href_iff.mpr href⟩
      cases hcontra
    · cases hrc
      intro obsRaw _
      rcases obsRaw with ⟨nameRaw, revRaw, pres⟩
      obtain ⟨nr, hnr⟩ := NameParse.total nameRaw
      cases nr with
      | Err _ =>
        refine ⟨none, ?_, fun _ h => by cases h⟩
        simp only [Made.make, hnr.1, bind_ok]; rfl
      | Ok nm =>
        rcases core.str.converts.from_utf8_spec revRaw with ⟨hutf, _⟩ | ⟨_, hbad, _⟩
        · let obs : server.Observation := ⟨nm, ⟨revRaw⟩, pres⟩
          refine ⟨some obs, ?_, fun obs' hobs => ?_⟩
          · simp only [Made.make, hnr.1, hutf, bind_ok]; rfl
          · cases Option.some.inj hobs
            have hfault : Pending.fault st = .ok ⟨.Single .ServerFault, Grants.Domain pin.server, pin.authority.alerts⟩ := by
              unfold Pending.fault
              rw [show alloc.string.String.deref st.domain = .ok st.domain from rfl, bind_ok,
                Handler.fault, bind_ok, hdom, halerts]
              rfl
            have hrev_ne : core.cmp.impls.PartialEqShared.ne core.str.traits.PartialEqStr obs.revision st.revision =
                .ok (!decide (obs.revision = st.revision)) := ClientLaws.str_ne _ _
            have hnm_ne : core.cmp.PartialEq.ne.trait_default name.Name.Insts.CoreCmpPartialEqName dem.target obs.name =
                .ok (!decide (dem.target.path = obs.name.path)) := by
              change (name.Name.Insts.CoreCmpPartialEqName.eq dem.target obs.name >>= fun b => Result.ok (!b)) = _
              rw [nameEquality, bind_ok]
            have hdem_t : dem.target = target := hgathers.here
            have hpath_eq_iff : target.path = nm.path ↔ nm = target := by
              constructor
              · intro hp
                have hnm_fb : name.Name.from_bytes nm.path.bytes = .ok (.Ok nm) := by
                  rw [(NameBytes.roundTrip hnr.1).1]; exact hnr.1
                rcases htarget with ⟨_, hp0⟩ | ⟨xs, hsp⟩
                · have hnm_empty : nm.path.bytes = (Str.ofBytes []).bytes :=
                    Slice.val_inj (by rw [← hp, hp0]; rfl)
                  rw [hnm_empty] at hnm_fb
                  have hbad : name.Name.from_bytes (Str.ofBytes []).bytes = .ok (.Err .InvalidSegment) := rfl
                  rw [hbad] at hnm_fb; cases hnm_fb
                · have ht_fb : name.Name.from_bytes target.path.bytes = .ok (.Ok target) :=
                    (NameParse.success _ _).mpr (by rw [hsp.2.2.2.2.2.1]; exact hsp)
                  rw [← hp] at hnm_fb
                  exact core.result.Result.Ok.inj (Result.ok.inj (hnm_fb.symm.trans ht_fb))
              · intro e; rw [e]
            by_cases hrev_eq : obs.revision = pin.authority.revision
            · by_cases hnm_eq : obs.name = target
              · have hrv_f : (!decide (obs.revision = st.revision)) = false := by simp [hrev, hrev_eq]
                have hnm_f : (!decide (dem.target.path = obs.name.path)) = false := by
                  simp [hdem_t, hnm_eq]
                have hbase : server.point.ReadCheck.finish rc obs =
                    (match obs.row with
                    | .Absent => .ok (.Ok .Hidden)
                    | .NonMember => .ok (.Ok .Hidden)
                    | .Member facts => do
                      let b ← server.flow.shows st reads.deref obs.name facts
                      if b then .ok (.Ok .Readable) else .ok (.Ok .Hidden)) := by
                  unfold server.point.ReadCheck.finish
                  dsimp only [rc]
                  rw [show alloc.string.String.as_str obs.revision = .ok obs.revision from rfl, bind_ok,
                    show Pending.impl.revision st = .ok st.revision from rfl, bind_ok,
                    hrev_ne, bind_ok, hrv_f]
                  simp only [Bool.false_eq_true, ite_false]
                  rw [hnm_ne, bind_ok, hnm_f]
                  simp only [Bool.false_eq_true, ite_false, Vec.deref_eq]
                  cases obs.row <;> rfl
                cases hrow : obs.row with
                | Absent =>
                  refine ⟨.Ok .Hidden, by rw [hbase, hrow], fun h => (h.elim (· hrev_eq) (· hnm_eq)).elim,
                    fun _ => ⟨.inr rfl, by simp⟩⟩
                | NonMember =>
                  refine ⟨.Ok .Hidden, by rw [hbase, hrow], fun h => (h.elim (· hrev_eq) (· hnm_eq)).elim,
                    fun _ => ⟨.inr rfl, by simp⟩⟩
                | Member facts =>
                  obtain ⟨b, hb_run, hb_iff⟩ := shows_exact st reads target hrep facts
                  have hrun_f : server.point.ReadCheck.finish rc obs =
                      .ok (.Ok (if b then .Readable else .Hidden)) := by
                    rw [hbase, hrow]; dsimp only; rw [hnm_eq, Vec.deref_eq, hb_run, bind_ok]
                    cases b <;> rfl
                  refine ⟨.Ok (if b then .Readable else .Hidden), hrun_f,
                    fun h => (h.elim (· hrev_eq) (· hnm_eq)).elim, fun _ => ?_⟩
                  refine ⟨by cases b <;> simp, ?_⟩
                  have hok_iff : (core.result.Result.Ok (if b then server.point.ServedRead.Readable else .Hidden) :
                      core.result.Result server.point.ServedRead server.Status) = .Ok .Readable ↔ b = true := by
                    cases b <;> simp
                  rw [hok_iff, hb_iff]
                  constructor
                  · rintro ⟨v, hv, hne, hall⟩
                    exact ⟨facts, rfl, v.val, (hreads_iff v.val).mp ⟨v, hv, rfl⟩, hne,
                      fun req hq => (readCheck_iff_dynamic hrules herrs hpreds hsub hrev target facts req).mp (hall req hq)⟩
                  · rintro ⟨facts', hf', read, hsr, hne, hall⟩
                    cases hf'
                    obtain ⟨v, hv, rfl⟩ := (hreads_iff read).mpr hsr
                    exact ⟨v, hv, hne,
                      fun req hq => (readCheck_iff_dynamic hrules herrs hpreds hsub hrev target facts req).mpr (hall req hq)⟩
              · have hrv_f : (!decide (obs.revision = st.revision)) = false := by simp [hrev, hrev_eq]
                have hnm_t : (!decide (dem.target.path = obs.name.path)) = true := by
                  have hne_p : dem.target.path ≠ obs.name.path := by
                    rw [hdem_t]; intro hp; exact hnm_eq (hpath_eq_iff.mp hp)
                  simp [hne_p]
                let fst : server.Status := ⟨.Single .ServerFault, Grants.Domain pin.server, pin.authority.alerts⟩
                refine ⟨.Err fst, ?_, fun _ => ⟨fst, rfl, rfl⟩, fun h => (hnm_eq h.2).elim⟩
                unfold server.point.ReadCheck.finish
                dsimp only [rc]
                rw [show alloc.string.String.as_str obs.revision = .ok obs.revision from rfl, bind_ok,
                  show Pending.impl.revision st = .ok st.revision from rfl, bind_ok,
                  hrev_ne, bind_ok, hrv_f]
                simp only [Bool.false_eq_true, ite_false]
                rw [hnm_ne, bind_ok, hnm_t]
                simp only [ite_true, hfault, bind_ok, fst]
            · have hrv_t : (!decide (obs.revision = st.revision)) = true := by simp [hrev, hrev_eq]
              let fst : server.Status := ⟨.Single .ServerFault, Grants.Domain pin.server, pin.authority.alerts⟩
              refine ⟨.Err fst, ?_, fun _ => ⟨fst, rfl, rfl⟩, fun h => (hrev_eq h.1).elim⟩
              unfold server.point.ReadCheck.finish
              dsimp only [rc]
              rw [show alloc.string.String.as_str obs.revision = .ok obs.revision from rfl, bind_ok,
                show Pending.impl.revision st = .ok st.revision from rfl, bind_ok,
                hrev_ne, bind_ok, hrv_t]
              simp only [ite_true, hfault, bind_ok, fst]
        · refine ⟨none, ?_, fun _ h => by cases h⟩
          simp only [Made.make, hnr.1, hbad, bind_ok]; rfl

/-- **`Pin::may_report_missing` matches `Enforcement.ReportsMissing`.** -/
theorem may_report_missing_spec (pin : server.Pin) (target : name.Name) (htarget : Canonical target) :
    ∃ b, server.point.Pin.may_report_missing pin target = .ok b ∧
      (b = true ↔ ReportsMissing pin.server pin.authority.rules.val target) := by
  unfold server.point.Pin.may_report_missing
  exact Enforcement.may_report_missing pin.server pin.authority.rules htarget

#print axioms check_served_read_spec
#print axioms may_report_missing_spec
end AuthzProof.ServedReadLaws
