module
public import AuthzProof.ServerScans
public import AuthzProof.Rpc

/-! Totality of descriptor binding pattern expansion, disclosure checks,
    key collection and missing-report checks under finite capacity bounds. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.DescriptorHelpers
open AuthzProof
open AuthzProof.ServerHelpers
open AuthzProof.ServerScans
open AuthzProof.CheckPreview
open AuthzProof.Hierarchy
open AuthzProof.Decision

private theorem atomClone_exact (a : domain.Atom) :
    domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a with
  | Literal text =>
    simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]
  | Id label =>
    simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]

private theorem patternClone_exact (p : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  have hc : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms =
      .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atomClone_exact a)
  simp [domain.Pattern.Insts.CoreCloneClone.clone, hc]

private theorem patternParent_total (p : domain.Pattern) :
    ∃ out, descriptor.geometry.Pattern.parent p = .ok out := by
  unfold descriptor.geometry.Pattern.parent
  have hcAtoms : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms =
      .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atomClone_exact a)
  simp only [hcAtoms, bind_ok]
  simp only [alloc.vec.Vec.pop, bind_ok]
  repeat' (first | split | simp only [bind_ok])
  all_goals exact ⟨_, rfl⟩

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem target_inner_runs (out : alloc.vec.Vec domain.Pattern)
    (parent : domain.Pattern) :
    ∀ (rest : List domain.Pattern) (j : Std.Usize),
      j.val + rest.length = out.val.length →
      out.val.drop j.val = rest →
      ∃ n res, n ≤ rest.length + 1 ∧
        Runs (fun idx => descriptor.Binding.target_patterns_loop0_loop0.body
          out parent idx) j n (.ok res) := by
  intro rest
  induction rest with
  | nil =>
    intro j hfit hdrop
    have hnot : ¬ j < alloc.vec.Vec.len out := by
      show ¬ j.val < out.val.length
      simp at hfit; omega
    exact ⟨1, (parent, false), Nat.le_refl _, .done (by
      simp [descriptor.Binding.target_patterns_loop0_loop0.body, hnot])⟩
  | cons p tail ih =>
    intro j hfit hdrop
    have hlt : j.val < out.val.length := by simp at hfit; omega
    have hcond : j < alloc.vec.Vec.len out := hlt
    have hhead := drop_head_eq hlt hdrop
    have hget : out.val[j.val] = p := hhead.1
    have htail : out.val.drop (j.val + 1) = tail := hhead.2
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Pattern)
        out j = .ok p := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, hget⟩
    have hbound : j.val + 1 < UScalarTy.Usize.size := by
      have := out.bound; omega
    let next : Std.Usize := ⟨j.val + 1, hbound⟩
    have hnext : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt j _ hbound
    have hfitNext : next.val + tail.length = out.val.length := by
      show j.val + 1 + tail.length = out.val.length
      simp at hfit; omega
    have hdropNext : out.val.drop next.val = tail := by
      show out.val.drop (j.val + 1) = tail
      exact htail
    by_cases hlen : alloc.vec.Vec.len p.atoms = alloc.vec.Vec.len parent.atoms
    · obtain ⟨b, hb, _⟩ := pattern_overlaps p parent
      cases b with
      | true =>
        refine ⟨1, (parent, true), Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
        simp [descriptor.Binding.target_patterns_loop0_loop0.body, hcond, hidx,
          hlen, hb]
      | false =>
        obtain ⟨n, res, bound, run⟩ := ih next hfitNext hdropNext
        refine ⟨n + 1, res, Nat.succ_le_succ bound, .cont ?_ run⟩
        simp [descriptor.Binding.target_patterns_loop0_loop0.body, hcond, hidx,
          hlen, hb, hnext]
    · obtain ⟨n, res, bound, run⟩ := ih next hfitNext hdropNext
      refine ⟨n + 1, res, Nat.succ_le_succ bound, .cont ?_ run⟩
      simp [descriptor.Binding.target_patterns_loop0_loop0.body, hcond, hidx,
        hlen, hnext]

private theorem target_inner_total (out : alloc.vec.Vec domain.Pattern)
    (parent : domain.Pattern) :
    ∃ res, descriptor.Binding.target_patterns_loop0_loop0 out parent
      (⟨0, by decide⟩ : Std.Usize) = .ok res := by
  obtain ⟨n, res, bound, run⟩ :=
    target_inner_runs out parent out.val (⟨0, by decide⟩ : Std.Usize)
      (by simp) (by simp)
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := out.bound
    omega
  refine ⟨res, ?_⟩
  unfold descriptor.Binding.target_patterns_loop0_loop0 loop
  exact run.iterate_eq steps

private theorem target_outer_runs (v : alloc.vec.Vec domain.Pattern) :
    ∀ (rest : List domain.Pattern) (out : alloc.vec.Vec domain.Pattern) (i : Std.Usize),
      i.val + rest.length = v.val.length →
      v.val.drop i.val = rest →
      out.val.length + rest.length ≤ v.val.length →
      ∃ n outFinal, n ≤ rest.length + 1 ∧
        Runs (fun state : alloc.vec.Vec domain.Pattern × Std.Usize =>
          descriptor.Binding.target_patterns_loop0.body v state.1 state.2)
          (out, i) n (.ok outFinal) ∧
        outFinal.val.length ≤ v.val.length := by
  intro rest
  induction rest with
  | nil =>
    intro out i hfit hdrop hbound
    have hnot : ¬ i < alloc.vec.Vec.len v := by
      show ¬ i.val < v.val.length
      simp at hfit; omega
    refine ⟨1, out, Nat.le_refl _, .done ?_, by omega⟩
    simp [descriptor.Binding.target_patterns_loop0.body, hnot]
  | cons p tail ih =>
    intro out i hfit hdrop hbound
    have hlt : i.val < v.val.length := by simp at hfit; omega
    have hcond : i < alloc.vec.Vec.len v := hlt
    have hhead := drop_head_eq hlt hdrop
    have hget : v.val[i.val] = p := hhead.1
    have htail : v.val.drop (i.val + 1) = tail := hhead.2
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Pattern)
        v i = .ok p := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, hget⟩
    obtain ⟨parent, hparent⟩ := patternParent_total p
    obtain ⟨ires, hinner⟩ := target_inner_total out parent
    rcases ires with ⟨parent1, dup⟩
    have hboundNext : i.val + 1 < UScalarTy.Usize.size := by
      have := v.bound; omega
    let next : Std.Usize := ⟨i.val + 1, hboundNext⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt i _ hboundNext
    have hfitNext : next.val + tail.length = v.val.length := by
      show i.val + 1 + tail.length = v.val.length
      simp at hfit; omega
    have hdropNext : v.val.drop next.val = tail := by
      show v.val.drop (i.val + 1) = tail
      exact htail
    cases dup with
    | true =>
      have hstep : descriptor.Binding.target_patterns_loop0.body v out i =
          .ok (.cont (out, next)) := by
        simp [descriptor.Binding.target_patterns_loop0.body, hcond, hidx, hparent,
          hinner, hnext]
      have hboundNextInv : out.val.length + tail.length ≤ v.val.length := by
        simp only [List.length_cons] at hbound; omega
      obtain ⟨n, outFinal, bound, run, hlen⟩ :=
        ih out next hfitNext hdropNext hboundNextInv
      refine ⟨n + 1, outFinal, Nat.succ_le_succ bound, .cont hstep run, hlen⟩
    | false =>
      have hroom : out.val.length + 1 < UScalarTy.Usize.size := by
        have := v.bound
        simp only [List.length_cons] at hbound
        omega
      let out1 : alloc.vec.Vec domain.Pattern :=
        ⟨out.val ++ [parent1], by simpa using hroom⟩
      have hpush : alloc.vec.Vec.push out parent1 = .ok out1 :=
        alloc.vec.Vec.push_of_lt out parent1 hroom
      have hstep : descriptor.Binding.target_patterns_loop0.body v out i =
          .ok (.cont (out1, next)) := by
        simp [descriptor.Binding.target_patterns_loop0.body, hcond, hidx, hparent,
          hinner, hpush, hnext]
      have hboundNextInv : out1.val.length + tail.length ≤ v.val.length := by
        change (out.val ++ [parent1]).length + tail.length ≤ v.val.length
        simp only [List.length_append, List.length_cons, List.length_nil]
        simp only [List.length_cons] at hbound
        omega
      obtain ⟨n, outFinal, bound, run, hlen⟩ :=
        ih out1 next hfitNext hdropNext hboundNextInv
      refine ⟨n + 1, outFinal, Nat.succ_le_succ bound, .cont hstep run, hlen⟩

private theorem target_outer_total (v : alloc.vec.Vec domain.Pattern) :
    ∃ out, descriptor.Binding.target_patterns_loop0 v
      (alloc.vec.Vec.new domain.Pattern) (⟨0, by decide⟩ : Std.Usize) = .ok out := by
  obtain ⟨n, out, bound, run, _⟩ :=
    target_outer_runs v v.val (alloc.vec.Vec.new domain.Pattern)
      (⟨0, by decide⟩ : Std.Usize) (by simp) (by simp) (by simp)
  have steps : n ≤ LoopBound.steps
      ((alloc.vec.Vec.new domain.Pattern, (⟨0, by decide⟩ : Std.Usize)) :
        alloc.vec.Vec domain.Pattern × Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := v.bound
    omega
  refine ⟨out, ?_⟩
  unfold descriptor.Binding.target_patterns_loop0 loop
  exact run.iterate_eq steps

theorem target_patterns_total (self : descriptor.Binding) :
    ∃ out, descriptor.Binding.target_patterns self = .ok out := by
  have hclone : alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone
      self.patterns = .ok self.patterns :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun p _ => patternClone_exact p)
  cases ht : self.target with
  | ParentOf value =>
    obtain ⟨out, hout⟩ := target_outer_total self.patterns
    refine ⟨out, ?_⟩
    simp only [descriptor.Binding.target_patterns]
    rw [show self.target = .ParentOf value from ht]
    simp only [bind_ok]
    exact hout
  | Root =>
    refine ⟨self.patterns, ?_⟩
    simp [descriptor.Binding.target_patterns, ht, hclone]
  | Resource value =>
    refine ⟨self.patterns, ?_⟩
    simp [descriptor.Binding.target_patterns, ht, hclone]
  | Parent value =>
    refine ⟨self.patterns, ?_⟩
    simp [descriptor.Binding.target_patterns, ht, hclone]

private abbrev DiscState := core.slice.iter.Iter descriptor.Requirement × Bool
private abbrev DiscResult := Result (ControlFlow DiscState Bool)

private theorem isRoot_total (value : name.Name) :
    ∃ b, name.Name.is_root value = .ok b := by
  rw [nameIsRoot]
  exact ⟨_, rfl⟩

private theorem nameParent_total (value : name.Name) :
    ∃ parent, name.Name.parent value = .ok parent := by
  let n := value.segments.val.length
  let keep := n - (if n % 2 = 0 then 2 else 1)
  refine ⟨⟨⟨value.segments.val.take keep,
    Nat.lt_of_le_of_lt (by rw [List.length_take]; exact Nat.min_le_right ..)
      value.segments.bound⟩⟩, ?_⟩
  exact nameParent value

private theorem can_disclose_tail_result (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (req : descriptor.Requirement)
    (t : descriptor.Target) (site : name.Name)
    (rest : List descriptor.Requirement) (_checked : Bool)
    (hprevSite : ∃ v, policy.preview rules req.permission.key site errors = .ok v)
    (hpat : ∃ v, descriptor.Binding.target_patterns
      { req.binding with target := t } = .ok v) :
    ∃ out : ControlFlow DiscState Bool,
      (do
        let b1 ← name.Name.is_root site
        if b1 then do
          let view ← policy.preview rules req.permission.key site errors
          let b2 ← match view with
            | .Refuse => Result.ok false
            | .Pending => Result.ok false
            | .Allowed => Result.ok true
          if b2 then Result.ok (ControlFlow.cont ((⟨rest⟩ : core.slice.iter.Iter descriptor.Requirement), true))
          else Result.ok (ControlFlow.done false)
        else do
          let v ← descriptor.Binding.target_patterns { req.binding with target := t }
          let s := alloc.vec.Vec.deref v
          let b2 ← server.in_domain s site
          if b2 then do
            let view ← policy.preview rules req.permission.key site errors
            let b3 ← match view with
              | .Refuse => Result.ok false
              | .Pending => Result.ok false
              | .Allowed => Result.ok true
            if b3 then Result.ok (ControlFlow.cont ((⟨rest⟩ : core.slice.iter.Iter descriptor.Requirement), true))
            else Result.ok (ControlFlow.done false)
          else Result.ok (ControlFlow.done false)) = .ok out ∧
      (out = .done false ∨
        out = .cont ((⟨rest⟩ : core.slice.iter.Iter descriptor.Requirement), true)) := by
  obtain ⟨br, hbr⟩ := isRoot_total site
  cases br with
  | true =>
    obtain ⟨v, hv⟩ := hprevSite
    cases v with
    | Refuse =>
      refine ⟨.done false, ?_, Or.inl rfl⟩
      simp [hbr, hv]
    | Pending =>
      refine ⟨.done false, ?_, Or.inl rfl⟩
      simp [hbr, hv]
    | Allowed =>
      refine ⟨.cont (⟨rest⟩, true), ?_, Or.inr rfl⟩
      simp [hbr, hv]
  | false =>
    obtain ⟨v, hv⟩ := hpat
    have hin : ∃ b, server.in_domain (alloc.vec.Vec.deref v) site = .ok b := by
      obtain ⟨b, hb, _⟩ := in_domain_exact v site
      exact ⟨b, by simpa [alloc.vec.Vec.deref_eq] using hb⟩
    obtain ⟨bi, hbi⟩ := hin
    have hbi' : server.in_domain v site = .ok bi := by
      simpa only [alloc.vec.Vec.deref_eq] using hbi
    cases bi with
    | false =>
      refine ⟨.done false, ?_, Or.inl rfl⟩
      simp [hbr, hv, hbi']
    | true =>
      obtain ⟨w, hw⟩ := hprevSite
      cases w with
      | Refuse =>
        refine ⟨.done false, ?_, Or.inl rfl⟩
        simp [hbr, hv, hbi', hw]
      | Pending =>
        refine ⟨.done false, ?_, Or.inl rfl⟩
        simp [hbr, hv, hbi', hw]
      | Allowed =>
        refine ⟨.cont (⟨rest⟩, true), ?_, Or.inr rfl⟩
        simp [hbr, hv, hbi', hw]

private theorem can_disclose_body_result (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (parent : name.Name)
    (req : descriptor.Requirement) (rest : List descriptor.Requirement)
    (checked : Bool)
    (hcond : req.condition = none)
    (t : descriptor.Target) (site : name.Name)
    (hpair : (match req.binding.target with
      | .Root => do
        let site1 ← name.Name.root
        Result.ok (descriptor.Target.Root, site1)
      | .Resource _ => do
        let site1 ← name.Name.Insts.CoreCloneClone.clone parent
        Result.ok (req.binding.target, site1)
      | .Parent _ => do
        let site1 ← name.Name.Insts.CoreCloneClone.clone parent
        Result.ok (req.binding.target, site1)
      | .ParentOf _ => do
        let site1 ← name.Name.Insts.CoreCloneClone.clone parent
        Result.ok (req.binding.target, site1)) = .ok (t, site)) :
    ∃ out : ControlFlow DiscState Bool,
      server.can_disclose_loop.body rules errors parent
        ((⟨req :: rest⟩ : core.slice.iter.Iter descriptor.Requirement)) checked = .ok out ∧
      (out = .done false ∨
        out = .cont ((⟨rest⟩ : core.slice.iter.Iter descriptor.Requirement), true)) := by
  have hprevSite : ∃ v, policy.preview rules req.permission.key site errors = .ok v := by
    obtain ⟨v, hv, _⟩ := preview_of_laws ruleLaws rules req.permission.key site errors
    exact ⟨v, hv⟩
  have hpat : ∃ v, descriptor.Binding.target_patterns
      { req.binding with target := t } = .ok v := target_patterns_total _
  obtain ⟨out, htail, hcase⟩ :=
    can_disclose_tail_result rules errors req t site rest checked hprevSite hpat
  refine ⟨out, ?_, hcase⟩
  cases htarget : req.binding.target with
  | Root =>
    simp only [htarget, nameRoot, bind_ok] at hpair
    simp only [Result.ok.injEq, Prod.mk.injEq] at hpair
    obtain ⟨ht, hs⟩ := hpair
    simp only [server.can_disclose_loop.body, IteratorSliceIter.next_cons, bind_ok]
    rw [hcond, htarget]
    simp only [core.option.Option.is_some_none, Bool.false_eq_true,
      ite_true, ite_false, nameRoot, bind_ok]
    rw [ht, hs]
    obtain ⟨br, hbr⟩ := isRoot_total site
    simp only [hbr, bind_ok, Bool.false_eq_true, ite_true, ite_false] at htail ⊢
    cases br with
    | true =>
      obtain ⟨v, hv, _, _, _⟩ :=
        preview_of_laws ruleLaws rules req.permission.key site errors
      simp only [hv, bind_ok] at htail ⊢
      cases v <;> simpa using htail
    | false =>
      obtain ⟨pat, hpatv⟩ := target_patterns_total { req.binding with target := t }
      simp only [hpatv, bind_ok] at htail ⊢
      obtain ⟨bi, hbi0, _⟩ := in_domain_exact pat site
      have hbi : server.in_domain (alloc.vec.Vec.deref pat) site = .ok bi := by
        simpa only [alloc.vec.Vec.deref_eq] using hbi0
      simp only [hbi, bind_ok] at htail ⊢
      cases bi with
      | false => simpa using htail
      | true =>
        obtain ⟨v, hv, _, _, _⟩ :=
          preview_of_laws ruleLaws rules req.permission.key site errors
        simp only [hv, bind_ok] at htail ⊢
        cases v <;> simpa using htail
  | Resource value =>
    simp only [htarget, nameClone, bind_ok] at hpair
    simp only [Result.ok.injEq, Prod.mk.injEq] at hpair
    obtain ⟨ht, hs⟩ := hpair
    simp only [server.can_disclose_loop.body, IteratorSliceIter.next_cons, bind_ok]
    rw [hcond, htarget]
    simp only [core.option.Option.is_some_none, Bool.false_eq_true,
      ite_true, ite_false, nameClone, bind_ok]
    rw [ht, hs]
    obtain ⟨br, hbr⟩ := isRoot_total site
    simp only [hbr, bind_ok, Bool.false_eq_true, ite_true, ite_false] at htail ⊢
    cases br with
    | true =>
      obtain ⟨v, hv, _, _, _⟩ :=
        preview_of_laws ruleLaws rules req.permission.key site errors
      simp only [hv, bind_ok] at htail ⊢
      cases v <;> simpa using htail
    | false =>
      obtain ⟨pat, hpatv⟩ := target_patterns_total { req.binding with target := t }
      simp only [hpatv, bind_ok] at htail ⊢
      obtain ⟨bi, hbi0, _⟩ := in_domain_exact pat site
      have hbi : server.in_domain (alloc.vec.Vec.deref pat) site = .ok bi := by
        simpa only [alloc.vec.Vec.deref_eq] using hbi0
      simp only [hbi, bind_ok] at htail ⊢
      cases bi with
      | false => simpa using htail
      | true =>
        obtain ⟨v, hv, _, _, _⟩ :=
          preview_of_laws ruleLaws rules req.permission.key site errors
        simp only [hv, bind_ok] at htail ⊢
        cases v <;> simpa using htail
  | Parent value =>
    simp only [htarget, nameClone, bind_ok] at hpair
    simp only [Result.ok.injEq, Prod.mk.injEq] at hpair
    obtain ⟨ht, hs⟩ := hpair
    simp only [server.can_disclose_loop.body, IteratorSliceIter.next_cons, bind_ok]
    rw [hcond, htarget]
    simp only [core.option.Option.is_some_none, Bool.false_eq_true,
      ite_true, ite_false, nameClone, bind_ok]
    rw [ht, hs]
    obtain ⟨br, hbr⟩ := isRoot_total site
    simp only [hbr, bind_ok, Bool.false_eq_true, ite_true, ite_false] at htail ⊢
    cases br with
    | true =>
      obtain ⟨v, hv, _, _, _⟩ :=
        preview_of_laws ruleLaws rules req.permission.key site errors
      simp only [hv, bind_ok] at htail ⊢
      cases v <;> simpa using htail
    | false =>
      obtain ⟨pat, hpatv⟩ := target_patterns_total { req.binding with target := t }
      simp only [hpatv, bind_ok] at htail ⊢
      obtain ⟨bi, hbi0, _⟩ := in_domain_exact pat site
      have hbi : server.in_domain (alloc.vec.Vec.deref pat) site = .ok bi := by
        simpa only [alloc.vec.Vec.deref_eq] using hbi0
      simp only [hbi, bind_ok] at htail ⊢
      cases bi with
      | false => simpa using htail
      | true =>
        obtain ⟨v, hv, _, _, _⟩ :=
          preview_of_laws ruleLaws rules req.permission.key site errors
        simp only [hv, bind_ok] at htail ⊢
        cases v <;> simpa using htail
  | ParentOf value =>
    simp only [htarget, nameClone, bind_ok] at hpair
    simp only [Result.ok.injEq, Prod.mk.injEq] at hpair
    obtain ⟨ht, hs⟩ := hpair
    simp only [server.can_disclose_loop.body, IteratorSliceIter.next_cons, bind_ok]
    rw [hcond, htarget]
    simp only [core.option.Option.is_some_none, Bool.false_eq_true,
      ite_true, ite_false, nameClone, bind_ok]
    rw [ht, hs]
    obtain ⟨br, hbr⟩ := isRoot_total site
    simp only [hbr, bind_ok, Bool.false_eq_true, ite_true, ite_false] at htail ⊢
    cases br with
    | true =>
      obtain ⟨v, hv, _, _, _⟩ :=
        preview_of_laws ruleLaws rules req.permission.key site errors
      simp only [hv, bind_ok] at htail ⊢
      cases v <;> simpa using htail
    | false =>
      obtain ⟨pat, hpatv⟩ := target_patterns_total { req.binding with target := t }
      simp only [hpatv, bind_ok] at htail ⊢
      obtain ⟨bi, hbi0, _⟩ := in_domain_exact pat site
      have hbi : server.in_domain (alloc.vec.Vec.deref pat) site = .ok bi := by
        simpa only [alloc.vec.Vec.deref_eq] using hbi0
      simp only [hbi, bind_ok] at htail ⊢
      cases bi with
      | false => simpa using htail
      | true =>
        obtain ⟨v, hv, _, _, _⟩ :=
          preview_of_laws ruleLaws rules req.permission.key site errors
        simp only [hv, bind_ok] at htail ⊢
        cases v <;> simpa using htail

private theorem can_disclose_loop_runs (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (parent : name.Name) :
    ∀ (rest : List descriptor.Requirement) (checked : Bool),
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (fun state : DiscState =>
          server.can_disclose_loop.body rules errors parent state.1 state.2)
          (⟨rest⟩, checked) n (.ok b) := by
  intro rest
  induction rest with
  | nil =>
    intro checked
    refine ⟨1, checked, Nat.le_refl _, .done ?_⟩
    simp [server.can_disclose_loop.body, IteratorSliceIter.next_nil]
  | cons req tail ih =>
    intro checked
    rcases req with ⟨permission, binding, condition⟩
    rcases binding with ⟨target, patterns, perItem, wildvars⟩
    cases condition with
    | some value =>
      let baseBinding : descriptor.Binding :=
        { target := target, patterns := patterns, per_item := perItem,
          wildcard_variables := wildvars }
      let requirement : descriptor.Requirement :=
        { permission := permission, binding := baseBinding, condition := some value }
      have hstep : server.can_disclose_loop.body rules errors parent
          (⟨requirement :: tail⟩ :
            core.slice.iter.Iter descriptor.Requirement) checked =
          .ok (.cont (⟨tail⟩, checked)) := by
        simp [server.can_disclose_loop.body, IteratorSliceIter.next_cons,
          core.option.Option.is_some]
      obtain ⟨n, b, bound, run⟩ := ih checked
      exact ⟨n + 1, b, Nat.succ_le_succ bound, .cont hstep run⟩
    | none =>
      let baseBinding : descriptor.Binding :=
        { target := target, patterns := patterns, per_item := perItem,
          wildcard_variables := wildvars }
      let requirement : descriptor.Requirement :=
        { permission := permission, binding := baseBinding, condition := none }
      cases target with
      | Root =>
        let rootName : name.Name := ⟨alloc.vec.Vec.new name.Text⟩
        have hpair : (match requirement.binding.target with
          | .Root => do
            let site1 ← name.Name.root
            Result.ok (descriptor.Target.Root, site1)
          | .Resource _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)
          | .Parent _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)
          | .ParentOf _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)) =
            .ok (.Root, rootName) := by
          simp [requirement, baseBinding, nameRoot, rootName]
        obtain ⟨out, hbody, hcase⟩ :=
          can_disclose_body_result rules errors parent requirement tail checked rfl
            .Root rootName hpair
        rcases hcase with hdone | hcont
        · refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
          rw [hbody, hdone]
        · rw [hcont] at hbody
          obtain ⟨n, b, bound, run⟩ := ih true
          refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
          exact hbody
      | Resource value =>
        have hpair : (match requirement.binding.target with
          | .Root => do
            let site1 ← name.Name.root
            Result.ok (descriptor.Target.Root, site1)
          | .Resource _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)
          | .Parent _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)
          | .ParentOf _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)) =
            .ok (.Resource value, parent) := by
          simp [requirement, baseBinding, nameClone]
        obtain ⟨out, hbody, hcase⟩ :=
          can_disclose_body_result rules errors parent requirement tail checked rfl
            (.Resource value) parent hpair
        rcases hcase with hdone | hcont
        · refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
          rw [hbody, hdone]
        · rw [hcont] at hbody
          obtain ⟨n, b, bound, run⟩ := ih true
          refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
          exact hbody
      | Parent value =>
        have hpair : (match requirement.binding.target with
          | .Root => do
            let site1 ← name.Name.root
            Result.ok (descriptor.Target.Root, site1)
          | .Resource _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)
          | .Parent _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)
          | .ParentOf _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)) =
            .ok (.Parent value, parent) := by
          simp [requirement, baseBinding, nameClone]
        obtain ⟨out, hbody, hcase⟩ :=
          can_disclose_body_result rules errors parent requirement tail checked rfl
            (.Parent value) parent hpair
        rcases hcase with hdone | hcont
        · refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
          rw [hbody, hdone]
        · rw [hcont] at hbody
          obtain ⟨n, b, bound, run⟩ := ih true
          refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
          exact hbody
      | ParentOf value =>
        have hpair : (match requirement.binding.target with
          | .Root => do
            let site1 ← name.Name.root
            Result.ok (descriptor.Target.Root, site1)
          | .Resource _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)
          | .Parent _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)
          | .ParentOf _ => do
            let site1 ← name.Name.Insts.CoreCloneClone.clone parent
            Result.ok (requirement.binding.target, site1)) =
            .ok (.ParentOf value, parent) := by
          simp [requirement, baseBinding, nameClone]
        obtain ⟨out, hbody, hcase⟩ :=
          can_disclose_body_result rules errors parent requirement tail checked rfl
            (.ParentOf value) parent hpair
        rcases hcase with hdone | hcont
        · refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
          rw [hbody, hdone]
        · rw [hcont] at hbody
          obtain ⟨n, b, bound, run⟩ := ih true
          refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
          exact hbody

private theorem vec_is_empty_total {α : Type} (v : alloc.vec.Vec α) :
    ∃ b, alloc.vec.Vec.is_empty v = .ok b := by
  cases h : alloc.vec.Vec.is_empty v with
  | ok b => exact ⟨b, rfl⟩
  | fail e => exact False.elim (alloc.vec.Vec.is_empty_ne_fail v e h)
  | exhausted => exact False.elim (alloc.vec.Vec.is_empty_ne_exhausted v h)

theorem can_disclose_total (rules : Slice policy.Rule)
    (list : descriptor.Method) (target : name.Name)
    (errors : policy.ErrorPolicy) :
    ∃ b, server.can_disclose rules list target errors = .ok b := by
  obtain ⟨eb, heb⟩ := vec_is_empty_total list.requirements
  cases eb with
  | true =>
    refine ⟨false, ?_⟩
    simp only [server.can_disclose, heb, bind_ok, ite_true]
  | false =>
    obtain ⟨parent, hparent⟩ := nameParent_total target
    obtain ⟨n, b, bound, run⟩ :=
      can_disclose_loop_runs rules errors parent list.requirements.val false
    have loopEq : server.can_disclose_loop ⟨list.requirements.val⟩ rules errors
        parent false = .ok b := by
      unfold server.can_disclose_loop loop
      exact run.iterate_eq bound
    refine ⟨b, ?_⟩
    simp only [server.can_disclose, heb, bind_ok, Bool.false_eq_true, ite_false,
      hparent, alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok, loopEq]


def insertKey (x : name.Text) (acc : List name.Text) : List name.Text :=
  if x ∈ acc then acc else acc ++ [x]

def collectKeysList (key : name.Text) (extra : List name.Text) : List name.Text :=
  extra.foldl (fun acc x => insertKey x acc) [key]

private theorem collect_keys_loop_runs :
    ∀ (rest : List name.Text) (keys : alloc.vec.Vec name.Text),
      keys.val.length + rest.length < UScalarTy.Usize.size →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun state : (core.slice.iter.Iter name.Text) ×
            alloc.vec.Vec name.Text =>
          server.collect_keys_loop.body state.1 state.2)
          (⟨rest⟩, keys) n (.ok out) ∧
        out.val = rest.foldl (fun acc x => insertKey x acc) keys.val ∧
        out.val.length ≤ keys.val.length + rest.length := by
  intro rest
  induction rest with
  | nil =>
    intro keys hbound
    refine ⟨1, keys, Nat.le_refl _, .done ?_, by simp, by simp⟩
    simp [server.collect_keys_loop.body, IteratorSliceIter.next_nil]
  | cons x tail ih =>
    intro keys hbound
    have hbound' : keys.val.length + (x :: tail).length < UScalarTy.Usize.size := hbound
    simp only [List.length_cons] at hbound'
    obtain ⟨b, hb, hbiff⟩ := contains_exact keys x
    by_cases hmem : x ∈ keys.val
    · have hbT : b = true := hbiff.mpr ⟨x, hmem, rfl⟩
      have hstep : server.collect_keys_loop.body ⟨x :: tail⟩ keys =
          .ok (.cont (⟨tail⟩, keys)) := by
        simp [server.collect_keys_loop.body, IteratorSliceIter.next_cons,
          hb, hbT, alloc.vec.Vec.deref_eq]
      have hboundTail : keys.val.length + tail.length < UScalarTy.Usize.size := by omega
      obtain ⟨n, out, bound, run, hout, hlen⟩ := ih keys hboundTail
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_⟩
      · simpa [insertKey, hmem] using hout
      · simp only [List.length_cons] at hbound ⊢
        omega
    · have hbF : b = false := by
        cases b with
        | false => rfl
        | true =>
          rcases hbiff.mp rfl with ⟨y, hy, hyx⟩
          exact False.elim (hmem (by rw [← hyx]; exact hy))
      have hroom : keys.val.length + 1 < UScalarTy.Usize.size := by omega
      let newKeys : alloc.vec.Vec name.Text :=
        ⟨keys.val ++ [x], by simpa using hroom⟩
      have hpush : alloc.vec.Vec.push keys x = .ok newKeys :=
        alloc.vec.Vec.push_of_lt keys x hroom
      have hclone : name.Text.Insts.CoreCloneClone.clone x = .ok x := textClone x
      have hstep : server.collect_keys_loop.body ⟨x :: tail⟩ keys =
          .ok (.cont (⟨tail⟩, newKeys)) := by
        simp [server.collect_keys_loop.body, IteratorSliceIter.next_cons,
          hb, hbF, hclone, hpush, bind_ok]
      have hlenNew : newKeys.val.length = keys.val.length + 1 := by simp [newKeys]
      have hboundNew : newKeys.val.length + tail.length < UScalarTy.Usize.size := by
        omega
      obtain ⟨n, out, bound, run, hout, hlen⟩ := ih newKeys hboundNew
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_⟩
      · have hnot : x ∉ keys.val := hmem
        simpa [insertKey, hnot, newKeys, List.foldl] using hout
      · simp only [List.length_cons]
        omega

theorem collect_keys_exact (key : name.Text) (extra_keys : Slice name.Text)
    (hcap : 1 + extra_keys.val.length < UScalarTy.Usize.size) :
    ∃ out, server.collect_keys key extra_keys = .ok out ∧
      out.val = collectKeysList key extra_keys.val := by
  let initialVec : alloc.vec.Vec name.Text :=
    ⟨[key], by change (1 : Nat) < UScalarTy.Usize.size; decide⟩
  have hclone : name.Text.Insts.CoreCloneClone.clone key = .ok key := textClone key
  have hpush : alloc.vec.Vec.push (alloc.vec.Vec.new name.Text) key =
      .ok initialVec := by
    apply alloc.vec.Vec.push_of_lt
    change (0 : Nat) + 1 < UScalarTy.Usize.size
    decide
  have hloc : initialVec.val.length + extra_keys.val.length < UScalarTy.Usize.size := by
    simpa [initialVec] using hcap
  obtain ⟨n, out, bound, run, hout, _⟩ := collect_keys_loop_runs extra_keys.val initialVec hloc
  have hloop : server.collect_keys_loop ⟨extra_keys.val⟩ initialVec = .ok out := by
    unfold server.collect_keys_loop loop
    exact run.iterate_eq bound
  refine ⟨out, ?_, ?_⟩
  · simp only [server.collect_keys, hclone, hpush, core.slice.Slice.iter,
      bind_ok, hloop]
  · simpa [collectKeysList, initialVec] using hout


private def standardIsList : descriptor.Standard → Bool
  | .List => true
  | _ => false

private theorem standardEqList (op : descriptor.Standard) :
    descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq op descriptor.Standard.List =
      .ok (standardIsList op) := by
  cases op <;> rfl

def MayReportMethod (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (check : request.Check) (target : name.Name) (method : descriptor.Method) : Prop :=
  ∃ address, method.address = some address ∧
    address.operation = descriptor.Standard.List ∧
    address.resource_type = check.permission.resource_type ∧
    server.can_disclose rules method target errors = .ok true

theorem may_report_missing_exact (self : server.Server) (rules : Slice policy.Rule)
    (check : request.Check) (target : name.Name) :
    ∃ b, server.Server.may_report_missing self rules check target = .ok b ∧
      (b = true ↔ ∃ method ∈ self.catalog.methods.val,
        MayReportMethod rules self.errors check target method) := by
  obtain ⟨b, hloop, spec⟩ := Scan.any
    (fun iter => server.Server.may_report_missing_loop.body self.errors rules check target iter)
    (MayReportMethod rules self.errors check target)
    (by simp [server.Server.may_report_missing_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      cases haddr : x.address with
      | none =>
        right
        refine ⟨?_, by simp [server.Server.may_report_missing_loop.body,
          IteratorSliceIter.next_cons, haddr]⟩
        rintro ⟨a, ha, _⟩
        rw [haddr] at ha
        cases ha
      | some address =>
        have hstd := standardEqList address.operation
        have htext := textEquality address.resource_type check.permission.resource_type
        by_cases hop : address.operation = descriptor.Standard.List
        · have hstdT : descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq
              address.operation descriptor.Standard.List = .ok true := by
            rw [hop] at hstd ⊢
            exact hstd
          by_cases hres : address.resource_type = check.permission.resource_type
          · have htextT : name.Text.Insts.CoreCmpPartialEqText.eq
                address.resource_type check.permission.resource_type = .ok true := by
              simpa [hres] using htext
            obtain ⟨bc, hbc⟩ := can_disclose_total rules x target self.errors
            cases bc with
            | true =>
              left
              refine ⟨⟨address, haddr, hop, hres, hbc⟩, ?_⟩
              simp [server.Server.may_report_missing_loop.body,
                IteratorSliceIter.next_cons, haddr, hstdT, htextT, hbc]
            | false =>
              right
              refine ⟨?_, ?_⟩
              · rintro ⟨a, ha, hop', hres', hbc'⟩
                rw [haddr] at ha
                injection ha with hae
                subst a
                rw [hbc'] at hbc
                cases hbc
              · simp [server.Server.may_report_missing_loop.body,
                  IteratorSliceIter.next_cons, haddr, hstdT, htextT, hbc, bind_ok]
          · have htextF : name.Text.Insts.CoreCmpPartialEqText.eq
                address.resource_type check.permission.resource_type = .ok false := by
              simpa [hres] using htext
            right
            refine ⟨?_, ?_⟩
            · rintro ⟨a, ha, hop', hres', _⟩
              rw [haddr] at ha
              injection ha with hae
              subst a
              exact hres hres' 
            · simp [server.Server.may_report_missing_loop.body,
                IteratorSliceIter.next_cons, haddr, hstdT, htextF, bind_ok]
        · have hfalse : standardIsList address.operation = false := by
            cases h : address.operation <;>
              first | rfl | exact False.elim (hop h)
          have hstdF : descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq
              address.operation descriptor.Standard.List = .ok false := by
            rw [standardEqList, hfalse]
          right
          refine ⟨?_, ?_⟩
          · rintro ⟨a, ha, hop', _⟩
            rw [haddr] at ha
            injection ha with hae
            subst a
            exact hop hop'
          · simp [server.Server.may_report_missing_loop.body,
              IteratorSliceIter.next_cons, haddr, hstdF, bind_ok])
    self.catalog.methods.val
  refine ⟨b, ?_, ?_⟩
  · simpa [server.Server.may_report_missing, descriptor.Catalog.impl.methods,
      alloc.vec.Vec.deref_eq, core.slice.iter.into_iter_eq_ok, bind_ok,
      server.Server.may_report_missing_loop] using hloop
  · simpa using spec

def coversBool (scope target : name.Name) : Bool :=
  decide (scope.segments.val <+: target.segments.val)

private theorem coversBool_exact (scope target : name.Name) :
    name.Name.covers scope target = .ok (coversBool scope target) := by
  obtain ⟨b, hb, hiff⟩ := prefixTest scope target
  have hb' : b = coversBool scope target := by
    by_cases h : Covers scope target
    · have hC : scope.segments.val <+: target.segments.val := h
      have hbt : b = true := hiff.mpr h
      have hct : coversBool scope target = true := by simp [coversBool, hC]
      rw [hbt, hct]
    · have hC : ¬ scope.segments.val <+: target.segments.val := h
      have hbf : b = false := by
        cases b with
        | false => rfl
        | true => exact False.elim (h (hiff.mp rfl))
      have hcf : coversBool scope target = false := by simp [coversBool, hC]
      rw [hbf, hcf]
  rw [hb, hb']

def selectsAnyBoolList (rule : policy.Rule) (keys : List name.Text) : Bool :=
  keys.any (fun key => decide (key ∈ rule.keys.val))

private theorem selectsAnyBoolList_iff (rule : policy.Rule) (keys : List name.Text) :
    selectsAnyBoolList rule keys = true ↔ ∃ key ∈ keys, key ∈ rule.keys.val := by
  simp [selectsAnyBoolList, List.any_eq_true]

private theorem rule_selects_any_bool_eq (rule : policy.Rule) (keys : Slice name.Text) :
    server.rule_selects_any rule keys = .ok (selectsAnyBoolList rule keys.val) := by
  obtain ⟨b, hb, hiff⟩ := rule_selects_any_exact rule keys
  have hb' : b = selectsAnyBoolList rule keys.val := by
    by_cases h : ∃ key ∈ keys.val, key ∈ rule.keys.val
    · have hbt : b = true := hiff.mpr h
      have hst : selectsAnyBoolList rule keys.val = true :=
        (selectsAnyBoolList_iff rule keys.val).mpr h
      rw [hbt, hst]
    · have hbf : b = false := by
        cases b with
        | false => rfl
        | true => exact False.elim (h (hiff.mp rfl))
      have hsf : selectsAnyBoolList rule keys.val = false := by
        cases hs : selectsAnyBoolList rule keys.val with
        | false => rfl
        | true => exact False.elim (h ((selectsAnyBoolList_iff rule keys.val).mp hs))
      rw [hbf, hsf]
  rw [hb, hb']

def evalOfRule (rule : policy.Rule) : policy.Evaluation :=
  { source := rule.source, scope := rule.scope,
    predicate := rule.predicate, effect := rule.effect }

def requireFactsSpec (n : name.Name) (keys : List name.Text)
    (handlerPreds : List name.Text) :
    List policy.Rule → List name.Text → List policy.Evaluation →
      Bool × List name.Text × List policy.Evaluation
  | [], v, v1 => (true, v, v1)
  | rule :: rest, v, v1 =>
    if coversBool rule.scope n && selectsAnyBoolList rule keys then
      match rule.predicate with
      | none =>
        if rule.may_error then
          requireFactsSpec n keys handlerPreds rest v (v1 ++ [evalOfRule rule])
        else requireFactsSpec n keys handlerPreds rest v v1
      | some p =>
        if decide (p ∈ handlerPreds) then
          let v' := if decide (p ∈ v) then v else v ++ [p]
          if rule.may_error then
            requireFactsSpec n keys handlerPreds rest v' (v1 ++ [evalOfRule rule])
          else requireFactsSpec n keys handlerPreds rest v' v1
        else (false, v, v1)
    else requireFactsSpec n keys handlerPreds rest v v1

private theorem optionClone_none :
    core.option.Option.clone name.Text.Insts.CoreCloneClone (none : Option name.Text) =
      .ok none := rfl

private theorem optionClone_some (p : name.Text) :
    core.option.Option.clone name.Text.Insts.CoreCloneClone (some p) =
      .ok (some p) := by
  simp [core.option.Option.clone, textClone p]

private theorem require_facts_loop_runs (n : name.Name)
    (handlers : server.Handlers) (keys : alloc.vec.Vec name.Text) :
    ∀ (rest : List policy.Rule) (v : alloc.vec.Vec name.Text)
      (v1 : alloc.vec.Vec policy.Evaluation),
      v.val.length + rest.length < UScalarTy.Usize.size →
      v1.val.length + rest.length < UScalarTy.Usize.size →
      ∃ steps b vo eo, steps ≤ rest.length + 1 ∧
        Runs (fun state : (core.slice.iter.Iter policy.Rule) ×
              alloc.vec.Vec name.Text × alloc.vec.Vec policy.Evaluation =>
          server.Read.require_facts_loop.body n handlers keys
            state.1 state.2.1 state.2.2)
          (⟨rest⟩, v, v1) steps (.ok (b, vo, eo)) ∧
        (b, vo.val, eo.val) = requireFactsSpec n keys.val handlers.predicates.val
          rest v.val v1.val ∧
        vo.val.length ≤ v.val.length + rest.length ∧
        eo.val.length ≤ v1.val.length + rest.length := by
  intro rest
  induction rest with
  | nil =>
    intro v v1 hV hE
    refine ⟨1, true, v, v1, Nat.le_refl _, .done ?_, by simp [requireFactsSpec],
      by simp, by simp⟩
    simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_nil]
  | cons rule tail ih =>
    intro v v1 hV hE
    simp only [List.length_cons] at hV hE
    have hcov := coversBool_exact rule.scope n
    cases hcv : coversBool rule.scope n with
    | false =>
      have hcovF : name.Name.covers rule.scope n = .ok false := by
        rw [hcov, hcv]
      have hstep : server.Read.require_facts_loop.body n handlers keys
          ⟨rule :: tail⟩ v v1 = .ok (.cont (⟨tail⟩, v, v1)) := by
        simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons, hcovF]
      have hVtail : v.val.length + tail.length < UScalarTy.Usize.size := by omega
      have hEtail : v1.val.length + tail.length < UScalarTy.Usize.size := by omega
      obtain ⟨steps, b, vo, eo, bound, run, hspec, hlenV, hlenE⟩ := ih v v1 hVtail hEtail
      refine ⟨steps + 1, b, vo, eo, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_, ?_⟩
      · simpa [requireFactsSpec, hcv] using hspec
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
    | true =>
      have hcovT : name.Name.covers rule.scope n = .ok true := by
        rw [hcov, hcv]
      have hsel := rule_selects_any_bool_eq rule keys
      cases hsv : selectsAnyBoolList rule keys.val with
      | false =>
        have hselF : server.rule_selects_any rule keys = .ok false := by
          rw [hsel, hsv]
        have hstep : server.Read.require_facts_loop.body n handlers keys
            ⟨rule :: tail⟩ v v1 = .ok (.cont (⟨tail⟩, v, v1)) := by
          simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
            hcovT, alloc.vec.Vec.deref_eq, hselF]
        have hVtail : v.val.length + tail.length < UScalarTy.Usize.size := by omega
        have hEtail : v1.val.length + tail.length < UScalarTy.Usize.size := by omega
        obtain ⟨steps, b, vo, eo, bound, run, hspec, hlenV, hlenE⟩ := ih v v1 hVtail hEtail
        refine ⟨steps + 1, b, vo, eo, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_, ?_⟩
        · simpa [requireFactsSpec, hcv, hsv] using hspec
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
      | true =>
        have hselT : server.rule_selects_any rule keys = .ok true := by
          rw [hsel, hsv]
        cases hpred : rule.predicate with
        | none =>
          cases hmerr : rule.may_error with
          | false =>
            have hstep : server.Read.require_facts_loop.body n handlers keys
                ⟨rule :: tail⟩ v v1 = .ok (.cont (⟨tail⟩, v, v1)) := by
              simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                hcovT, alloc.vec.Vec.deref_eq, hselT, hpred, hmerr]
            have hVtail : v.val.length + tail.length < UScalarTy.Usize.size := by omega
            have hEtail : v1.val.length + tail.length < UScalarTy.Usize.size := by omega
            obtain ⟨steps, b, vo, eo, bound, run, hspec, hlenV, hlenE⟩ := ih v v1 hVtail hEtail
            refine ⟨steps + 1, b, vo, eo, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_, ?_⟩
            · simpa [requireFactsSpec, hcv, hsv, hpred, hmerr] using hspec
            · simp only [List.length_cons]; omega
            · simp only [List.length_cons]; omega
          | true =>
            have hroomE : v1.val.length + 1 < UScalarTy.Usize.size := by omega
            let ev : policy.Evaluation :=
              { source := rule.source, scope := rule.scope,
                predicate := none, effect := rule.effect }
            let newE : alloc.vec.Vec policy.Evaluation :=
              ⟨v1.val ++ [ev], by simpa using hroomE⟩
            have hpushE : alloc.vec.Vec.push v1 ev = .ok newE :=
              alloc.vec.Vec.push_of_lt v1 ev hroomE
            have hstep : server.Read.require_facts_loop.body n handlers keys
                ⟨rule :: tail⟩ v v1 = .ok (.cont (⟨tail⟩, v, newE)) := by
              simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                hcovT, alloc.vec.Vec.deref_eq, hselT, hpred, hmerr, nameClone,
                ev, hpushE, bind_ok]
            have hVtail : v.val.length + tail.length < UScalarTy.Usize.size := by omega
            have hlenNewE : newE.val.length = v1.val.length + 1 := by simp [newE]
            have hEtailNew : newE.val.length + tail.length < UScalarTy.Usize.size := by omega
            obtain ⟨steps, b, vo, eo, bound, run, hspec, hlenV, hlenE⟩ :=
              ih v newE hVtail hEtailNew
            refine ⟨steps + 1, b, vo, eo, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_, ?_⟩
            · simpa [requireFactsSpec, hcv, hsv, hpred, hmerr, newE, ev, evalOfRule]
                using hspec
            · simp only [List.length_cons]; omega
            · simp only [List.length_cons]; omega
        | some p =>
          obtain ⟨bh, hbh, hbhh⟩ := contains_exact handlers.predicates p
          by_cases hpHandlers : p ∈ handlers.predicates.val
          · have hbhT : bh = true := hbhh.mpr ⟨p, hpHandlers, rfl⟩
            have hpHandlersDec : decide (p ∈ handlers.predicates.val) = true :=
              decide_eq_true hpHandlers
            obtain ⟨bv, hbv, hbvv⟩ := contains_exact v p
            by_cases hpV : p ∈ v.val
            · have hbvT : bv = true := hbvv.mpr ⟨p, hpV, rfl⟩
              have hpVDec : decide (p ∈ v.val) = true := decide_eq_true hpV
              cases hmerr : rule.may_error with
              | false =>
                have hstep : server.Read.require_facts_loop.body n handlers keys
                    ⟨rule :: tail⟩ v v1 = .ok (.cont (⟨tail⟩, v, v1)) := by
                  simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                    hcovT, alloc.vec.Vec.deref_eq, hselT, hpred, hbh, hbhT,
                    hbv, hbvT, hmerr, bind_ok]
                have hVtail : v.val.length + tail.length < UScalarTy.Usize.size := by omega
                have hEtail : v1.val.length + tail.length < UScalarTy.Usize.size := by omega
                obtain ⟨steps, b, vo, eo, bound, run, hspec, hlenV, hlenE⟩ :=
                  ih v v1 hVtail hEtail
                refine ⟨steps + 1, b, vo, eo, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_, ?_⟩
                · simpa [requireFactsSpec, hcv, hsv, hpred, hpHandlersDec, hpVDec, hmerr]
                    using hspec
                · simp only [List.length_cons]; omega
                · simp only [List.length_cons]; omega
              | true =>
                have hroomE : v1.val.length + 1 < UScalarTy.Usize.size := by omega
                let ev : policy.Evaluation :=
                  { source := rule.source, scope := rule.scope,
                    predicate := some p, effect := rule.effect }
                let newE : alloc.vec.Vec policy.Evaluation :=
                  ⟨v1.val ++ [ev], by simpa using hroomE⟩
                have hpushE : alloc.vec.Vec.push v1 ev = .ok newE :=
                  alloc.vec.Vec.push_of_lt v1 ev hroomE
                have hstep : server.Read.require_facts_loop.body n handlers keys
                    ⟨rule :: tail⟩ v v1 = .ok (.cont (⟨tail⟩, v, newE)) := by
                  simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                    hcovT, alloc.vec.Vec.deref_eq, hselT, hpred, hbh, hbhT,
                    hbv, hbvT, hmerr, nameClone, optionClone_some,
                    ev, hpushE, bind_ok]
                have hVtail : v.val.length + tail.length < UScalarTy.Usize.size := by omega
                have hlenNewE : newE.val.length = v1.val.length + 1 := by simp [newE]
                have hEtailNew : newE.val.length + tail.length < UScalarTy.Usize.size := by omega
                obtain ⟨steps, b, vo, eo, bound, run, hspec, hlenV, hlenE⟩ :=
                  ih v newE hVtail hEtailNew
                refine ⟨steps + 1, b, vo, eo, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_, ?_⟩
                · simpa [requireFactsSpec, hcv, hsv, hpred, hpHandlersDec, hpVDec,
                    hmerr, newE, ev, evalOfRule] using hspec
                · simp only [List.length_cons]; omega
                · simp only [List.length_cons]; omega
            · have hbvF : bv = false := by
                cases bv with
                | false => rfl
                | true =>
                  rcases hbvv.mp rfl with ⟨y, hy, hyx⟩
                  exact False.elim (hpV (by rw [← hyx]; exact hy))
              have hpVDecF : decide (p ∈ v.val) = false := decide_eq_false hpV
              have hroomP : v.val.length + 1 < UScalarTy.Usize.size := by omega
              let newP : alloc.vec.Vec name.Text :=
                ⟨v.val ++ [p], by simpa using hroomP⟩
              have hpushP : alloc.vec.Vec.push v p = .ok newP :=
                alloc.vec.Vec.push_of_lt v p hroomP
              have hlenNewP : newP.val.length = v.val.length + 1 := by simp [newP]
              cases hmerr : rule.may_error with
              | false =>
                have hstep : server.Read.require_facts_loop.body n handlers keys
                    ⟨rule :: tail⟩ v v1 = .ok (.cont (⟨tail⟩, newP, v1)) := by
                  simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                    hcovT, alloc.vec.Vec.deref_eq, hselT, hpred, hbh, hbhT,
                    hbv, hbvF, hmerr, textClone p, hpushP, bind_ok]
                have hVtailNew : newP.val.length + tail.length < UScalarTy.Usize.size := by omega
                have hEtail : v1.val.length + tail.length < UScalarTy.Usize.size := by omega
                obtain ⟨steps, b, vo, eo, bound, run, hspec, hlenV, hlenE⟩ :=
                  ih newP v1 hVtailNew hEtail
                refine ⟨steps + 1, b, vo, eo, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_, ?_⟩
                · simpa [requireFactsSpec, hcv, hsv, hpred, hpHandlersDec, hpVDecF,
                    hmerr, newP] using hspec
                · simp only [List.length_cons]
                  omega
                · simp only [List.length_cons]; omega
              | true =>
                have hroomE : v1.val.length + 1 < UScalarTy.Usize.size := by omega
                let ev : policy.Evaluation :=
                  { source := rule.source, scope := rule.scope,
                    predicate := some p, effect := rule.effect }
                let newE : alloc.vec.Vec policy.Evaluation :=
                  ⟨v1.val ++ [ev], by simpa using hroomE⟩
                have hpushE : alloc.vec.Vec.push v1 ev = .ok newE :=
                  alloc.vec.Vec.push_of_lt v1 ev hroomE
                have hstep : server.Read.require_facts_loop.body n handlers keys
                    ⟨rule :: tail⟩ v v1 = .ok (.cont (⟨tail⟩, newP, newE)) := by
                  simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                    hcovT, alloc.vec.Vec.deref_eq, hselT, hpred, hbh, hbhT,
                    hbv, hbvF, hmerr, textClone p, hpushP, nameClone,
                    optionClone_some, ev, hpushE, bind_ok]
                have hlenNewE : newE.val.length = v1.val.length + 1 := by simp [newE]
                have hVtailNew : newP.val.length + tail.length < UScalarTy.Usize.size := by omega
                have hEtailNew : newE.val.length + tail.length < UScalarTy.Usize.size := by omega
                obtain ⟨steps, b, vo, eo, bound, run, hspec, hlenV, hlenE⟩ :=
                  ih newP newE hVtailNew hEtailNew
                refine ⟨steps + 1, b, vo, eo, Nat.succ_le_succ bound, .cont hstep run, ?_, ?_, ?_⟩
                · simpa [requireFactsSpec, hcv, hsv, hpred, hpHandlersDec, hpVDecF,
                    hmerr, newP, newE, ev, evalOfRule] using hspec
                · simp only [List.length_cons]; omega
                · simp only [List.length_cons]; omega
          · have hbhF : bh = false := by
              cases bh with
              | false => rfl
              | true =>
                rcases hbhh.mp rfl with ⟨y, hy, hyx⟩
                exact False.elim (hpHandlers (by rw [← hyx]; exact hy))
            have hpHandlersDecF : decide (p ∈ handlers.predicates.val) = false :=
              decide_eq_false hpHandlers
            have hstep : server.Read.require_facts_loop.body n handlers keys
                ⟨rule :: tail⟩ v v1 = .ok (.done (false, v, v1)) := by
              simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                hcovT, alloc.vec.Vec.deref_eq, hselT, hpred, hbh, hbhF]
            refine ⟨1, false, v, v1, Nat.succ_le_succ (Nat.zero_le _), .done hstep, ?_,
              by simp, by simp⟩
            simp [requireFactsSpec, hcv, hsv, hpred, hpHandlersDecF]


theorem require_facts_exact (self : server.Read) (handlers : server.Handlers)
    (hkeysCap : 1 + self.extra_keys.val.length < UScalarTy.Usize.size)
    (hpredCap : self.predicates.val.length + self.rules.val.length <
      UScalarTy.Usize.size)
    (hevCap : self.evaluations.val.length + self.rules.val.length <
      UScalarTy.Usize.size) :
    ∃ b outP outE,
      server.Read.require_facts self handlers =
        .ok (b, { self with predicates := outP, evaluations := outE }) ∧
      (b, outP.val, outE.val) =
        requireFactsSpec self.name
          (collectKeysList self.key self.extra_keys.val)
          handlers.predicates.val
          self.rules.val self.predicates.val self.evaluations.val ∧
      outP.val.length ≤ self.predicates.val.length + self.rules.val.length ∧
      outE.val.length ≤ self.evaluations.val.length + self.rules.val.length := by
  obtain ⟨keysVec, hkeys, hkeysVal⟩ :=
    collect_keys_exact self.key self.extra_keys hkeysCap
  obtain ⟨steps, b, vo, eo, bound, run, hspec, hlenV, hlenE⟩ :=
    require_facts_loop_runs self.name handlers keysVec
      self.rules.val self.predicates self.evaluations hpredCap hevCap
  have loopEq : server.Read.require_facts_loop ⟨self.rules.val⟩
      self.name self.predicates self.evaluations handlers keysVec =
      .ok (b, vo, eo) := by
    unfold server.Read.require_facts_loop loop
    exact run.iterate_eq bound
  have htop : server.Read.require_facts self handlers =
      .ok (b, { self with predicates := vo, evaluations := eo }) := by
    simp only [server.Read.require_facts, hkeys, alloc.vec.Vec.deref_eq,
      core.slice.iter.iter_eq_ok, bind_ok, loopEq]
  refine ⟨b, vo, eo, htop, ?_, hlenV, hlenE⟩
  rw [hkeysVal] at hspec
  exact hspec


def readKindForSpec : descriptor.Standard → server.ReadKind
  | .Get => .Read
  | .List => .List
  | .Create => .Write
  | .Update => .Write
  | .Delete => .Delete
  | .BatchGet => .Read
  | .BatchCreate => .Write
  | .BatchUpdate => .Write
  | .BatchDelete => .Delete

end AuthzProof.DescriptorHelpers
