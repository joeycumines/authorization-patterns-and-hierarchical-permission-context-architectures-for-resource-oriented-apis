module
public import AuthzProof.ServerFlow
public import AuthzProof.ServerScanTotals
public import AuthzProof.Alias
public import AuthzProof.Lookup
public import AuthzProof.DescriptorHelpers
public import AuthzProof.ReadFinish
public import AuthzProof.BatchGate
public import AuthzProof.BatchEffects
public import AuthzProof.Rpc
public import AuthzProof.ServerLaws

/-! Total and reachable-state composition of the `Server::authorize` path on the
    fresh translation (`Generated.lean`). -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.ServerComposition
open AuthzProof
open AuthzProof.ServerHelpers
open AuthzProof.ServerScans
open AuthzProof.ServerScanTotals
open AuthzProof.CheckPreview
open AuthzProof.DescriptorHelpers
open AuthzProof.ServerFlow
open AuthzProof.ReadFinish
open AuthzProof.Denial
open AuthzProof.BatchGate
open AuthzProof.BatchEffects

def CheckCap (c : request.Check) : Prop :=
  c.supplied.val.length * 2 + 2 < UScalarTy.Usize.size ∧
  permPrefix.val.length + c.reported.val.length +
    resourceSep.bytes.val.length + c.supplied.val.length * 2 +
    resourceTail.val.length < UScalarTy.Usize.size ∧
  permPrefix.val.length + c.reported.val.length +
    resourceSep.bytes.val.length + 65536 +
    resourceTail.val.length < UScalarTy.Usize.size

theorem check_denial_ok (domain1 : name.Text) (c : request.Check)
    (h : CheckCap c) :
    ∃ st resource, server.check_denial domain1 c = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain1 ∧ st.permission = c.reported ∧
      st.resource = resource ∧ CheckDenialResourceSpec c resource := by
  exact check_denial_total domain1 c h.1 h.2.1 h.2.2

def KeyStatusCap (key : name.Text) : Prop :=
  permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
    resourceTail.val.length < UScalarTy.Usize.size ∧
  permPrefix.val.length + key.val.length + deniedSuffix.val.length <
    UScalarTy.Usize.size

theorem denied_empty_supplied_ok (domain1 key : name.Text)
    (h : KeyStatusCap key) :
    ∃ st resource, server.Status.denied domain1 key ServerFlow.emptyText = .ok st ∧
      st.resource = resource ∧
      resource.val.length ≤ ServerFlow.emptyText.val.length * 2 := by
  have hdiag : ServerFlow.emptyText.val.length * 2 + 2 < UScalarTy.Usize.size := by
    change (0 : Nat) * 2 + 2 < UScalarTy.Usize.size
    decide
  have hroom : permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + ServerFlow.emptyText.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size := by
    change permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      0 + resourceTail.val.length < UScalarTy.Usize.size
    simpa using h.1
  obtain ⟨st, resource, hden, _, _, _, _, hres, _, hlen⟩ :=
    denied_total domain1 key ServerFlow.emptyText hdiag hroom
  exact ⟨st, resource, hden, hres, hlen⟩

def BatchDenialCap (plan : request.Plan) (key : name.Text) : Prop :=
  permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      resourceTail.val.length < UScalarTy.Usize.size ∧
  (∀ (check : request.Check), plan.parent = some check →
    check.supplied.val.length * 2 + 2 < UScalarTy.Usize.size ∧
    permPrefix.val.length + key.val.length +
      resourceSep.bytes.val.length + check.supplied.val.length * 2 +
      resourceTail.val.length < UScalarTy.Usize.size)

theorem batch_denial_ok (domain1 : name.Text) (plan : request.Plan)
    (key : name.Text) (h : BatchDenialCap plan key) :
    ∃ st resource, server.batch_denial domain1 plan key = .ok st ∧
      st.code = .PermissionDenied ∧ st.reason = reasonText ∧
      st.domain = domain1 ∧ st.permission = key ∧
      st.resource = resource ∧ resource.val.length < UScalarTy.Usize.size := by
  exact batch_denial_total domain1 plan key h.1 h.2

def ItemDenialCap (item : request.Item) (key : name.Text) : Prop :=
  (∀ c ∈ item.checks.val, CheckCap c) ∧
  permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
    resourceTail.val.length < UScalarTy.Usize.size

def PlanRoom (plan : request.Plan) : Prop :=
  ∀ c ∈ plan.operation.val, ∀ resource,
    CheckDenialResourceSpec c resource →
      ∀ d ∈ plan.operation.val, RoomFor resource d.permission.key

def PlanCheckCap (plan : request.Plan) : Prop :=
  ∀ c ∈ plan.operation.val, CheckCap c

def PlanItemCap (plan : request.Plan) (key : name.Text) : Prop :=
  ∀ item ∈ plan.items.val, ItemDenialCap item key

def FlowCap (plan : request.Plan) (key : name.Text) : Prop :=
  PlanCheckCap plan ∧
  PlanRoom plan ∧
  BatchDenialCap plan key ∧
  PlanItemCap plan key ∧
  plan.operation.val.length + 1 < UScalarTy.Usize.size ∧
  KeyStatusCap key

def AnswerHasRoom : core.result.Result server.Proceed server.Status → Prop
  | .Ok p => ∀ d, p.next = server.Step.Read d → ReadRoom d
  | .Err _ => True

private theorem answerRoom_err (st : server.Status) :
    AnswerHasRoom (core.result.Result.Err st) := trivial

private theorem answerRoom_complete (obs : alloc.vec.Vec server.Obligation)
    (out : server.Outcome) :
    AnswerHasRoom (core.result.Result.Ok
      (⟨obs, server.Step.Complete out⟩ : server.Proceed)) := by
  intro d h
  cases h

private theorem answerRoom_read (obs : alloc.vec.Vec server.Obligation)
    (d : server.Read) (h : ReadRoom d) :
    AnswerHasRoom (core.result.Result.Ok
      (⟨obs, server.Step.Read d⟩ : server.Proceed)) := by
  intro d' heq
  injection heq with heq'
  subst heq'
  exact h

theorem is_batch_exists (method : descriptor.Method) (plan : request.Plan) :
    ∃ b, server.is_batch method plan = .ok b := by
  exact ⟨_, is_batch_exact method plan⟩

theorem is_partial_exists (method : descriptor.Method) (plan : request.Plan) :
    ∃ b, server.is_partial method plan = .ok b := by
  cases hp : plan.partial with
  | false => exact ⟨false, is_partial_false method plan hp⟩
  | true =>
    cases hb : method.batch with
    | none => exact ⟨false, is_partial_no_batch method plan hp hb⟩
    | some batch =>
      exact ⟨_, is_partial_batch method plan batch hp hb⟩

/-! ## Leaf totality helpers -/

private theorem patternClone_ok (p : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  have hatom : ∀ a : domain.Atom, domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
    intro a
    cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone, bind_ok]
  have hcopy : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms := by
    apply alloc.vec.CloneVec.clone_eq_self_iff.mpr
    intro x _
    exact hatom x
  cases p with
  | mk atoms =>
    simp [domain.Pattern.Insts.CoreCloneClone.clone, hcopy, bind_ok]

private theorem vec_index_usize_eq_ok {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hlt : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok v.val[i.val] := by
  change Slice.index_usize v i = .ok v.val[i.val]
  exact Slice.index_usize_of_lt v i hlt

private theorem textEq_of_eq {a b : name.Text} (h : a = b) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok true := by
  have := textEquality a b
  simpa [h] using this

private theorem textEq_of_ne {a b : name.Text} (h : a ≠ b) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok false := by
  have := textEquality a b
  simpa [h] using this

private theorem textNe_eq_ok (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (decide (a ≠ b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  simp [textEquality a b, bind_ok]

private theorem pattern_fixed_runs (p : domain.Pattern) :
    ∀ (rest : List domain.Atom) (i : Std.Usize),
      i.val + rest.length = p.atoms.val.length →
      p.atoms.val.drop i.val = rest →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun j => domain.Pattern.fixed_loop.body p j) i n (.ok out) := by
  intro rest
  induction rest with
  | nil =>
    intro i hfit _
    have hnot : ¬ i < alloc.vec.Vec.len p.atoms := by
      show ¬ i.val < p.atoms.val.length
      simp at hfit; omega
    exact ⟨1, i, Nat.le_refl _, .done (by simp [domain.Pattern.fixed_loop.body, hnot])⟩
  | cons a xs ih =>
    intro i hfit hdrop
    have hlt : i.val < p.atoms.val.length := by simp at hfit; omega
    have hlt' : i < alloc.vec.Vec.len p.atoms := hlt
    rw [List.drop_eq_getElem_cons hlt] at hdrop
    injection hdrop with hget htail
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom) p.atoms i = .ok a := by
      rw [vec_index_usize_eq_ok p.atoms i hlt, hget]
    cases a with
    | Id _ =>
      exact ⟨1, i, Nat.succ_le_succ (Nat.zero_le _),
        .done (by simp [domain.Pattern.fixed_loop.body, hlt', hidx])⟩
    | Literal _ =>
      have hfit1 : i.val + 1 < UScalarTy.Usize.size := by have := p.atoms.bound; omega
      let next : Std.Usize := ⟨i.val + 1, hfit1⟩
      have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt i _ hfit1
      obtain ⟨n, out, bound, run⟩ := ih next
        (by dsimp [next]; simp at hfit; omega)
        (by dsimp [next]; exact htail)
      exact ⟨n + 1, out, Nat.succ_le_succ bound,
        .cont (by simp [domain.Pattern.fixed_loop.body, hlt', hidx, hadd]) run⟩

private theorem pattern_fixed_total (p : domain.Pattern) :
    ∃ out, domain.Pattern.fixed p = .ok out := by
  obtain ⟨n, out, bound, run⟩ := pattern_fixed_runs p p.atoms.val ⟨0, by decide⟩ (by simp) (by simp)
  have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := p.atoms.bound; omega
  exact ⟨out, by unfold domain.Pattern.fixed domain.Pattern.fixed_loop; exact run.iterate_eq hsteps⟩

private theorem pattern_exactly_runs (segs : List name.Text) :
    ∀ (acc : alloc.vec.Vec domain.Atom),
      acc.val.length + segs.length < UScalarTy.Usize.size →
      ∃ n out, n ≤ segs.length + 1 ∧
        Runs (fun s : core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Atom =>
          domain.Pattern.exactly_loop.body s.1 s.2)
          (⟨segs⟩, acc) n (.ok out) := by
  induction segs with
  | nil =>
    intro acc _
    exact ⟨1, acc, Nat.le_refl _,
      .done (by simp [domain.Pattern.exactly_loop.body, IteratorSliceIter.next_nil])⟩
  | cons seg rest ih =>
    intro acc hfit
    have hpush_lt : acc.val.length + 1 < UScalarTy.Usize.size := by simp at hfit; omega
    let acc' : alloc.vec.Vec domain.Atom :=
      ⟨acc.val ++ [domain.Atom.Literal seg], by rw [List.length_append]; simp; omega⟩
    have hpush : alloc.vec.Vec.push acc (domain.Atom.Literal seg) = .ok acc' := by
      rw [alloc.vec.Vec.push_eq_ok_iff]
    obtain ⟨n, out, bound, run⟩ := ih acc'
      (by dsimp [acc']; rw [List.length_append]; simp at hfit ⊢; omega)
    exact ⟨n + 1, out, Nat.succ_le_succ bound,
      .cont (by simp [domain.Pattern.exactly_loop.body, IteratorSliceIter.next_cons, textClone, hpush]) run⟩

private theorem pattern_exactly_total (n : name.Name) :
    ∃ out, domain.Pattern.exactly n = .ok out := by
  obtain ⟨k, atoms, bound, run⟩ := pattern_exactly_runs n.segments.val (alloc.vec.Vec.new domain.Atom)
    (by simp [alloc.vec.Vec.new]; exact n.segments.bound)
  refine ⟨⟨atoms⟩, ?_⟩
  have hloop : domain.Pattern.exactly_loop ⟨n.segments.val⟩ (alloc.vec.Vec.new domain.Atom) = .ok atoms := by
    unfold domain.Pattern.exactly_loop
    exact run.iterate_eq bound
  unfold domain.Pattern.exactly
  simp only [name.Name.impl.segments, alloc.vec.Vec.deref, bind_ok]
  change (do
    let atoms ← domain.Pattern.exactly_loop ⟨n.segments.val⟩ (alloc.vec.Vec.new domain.Atom)
    Result.ok ({ atoms := atoms } : domain.Pattern)) = Result.ok ({ atoms := atoms } : domain.Pattern)
  simp only [hloop, bind_ok]

private theorem atom_overlaps_total (a b : domain.Atom) :
    ∃ r, policy.expand.atom_overlaps a b = .ok r := by
  unfold policy.expand.atom_overlaps
  cases a <;> cases b <;> try exact ⟨true, rfl⟩
  rename_i x y
  by_cases h : x = y
  · exact ⟨true, by simp [textEq_of_eq h]⟩
  · exact ⟨false, by simp [textEq_of_ne h]⟩

private theorem patterns_overlap_total (left right : domain.Pattern) :
    ∃ b, policy.expand.patterns_overlap left right = .ok b := by
  have hruns : ∀ (k : Nat) (i : Std.Usize),
      left.atoms.val.length - i.val = k →
      ∃ n b, n ≤ k + 1 ∧
        Runs (fun j => policy.expand.patterns_overlap_loop.body left right j) i n (.ok b) := by
    intro k
    induction k with
    | zero =>
      intro i hk
      have hnot : ¬ i < alloc.vec.Vec.len left.atoms := by
        show ¬ i.val < left.atoms.val.length; omega
      exact ⟨1, true, Nat.le_refl _,
        .done (by simp [policy.expand.patterns_overlap_loop.body, hnot])⟩
    | succ k' ih =>
      intro i hk
      have hltL : i.val < left.atoms.val.length := by omega
      have hltL' : i < alloc.vec.Vec.len left.atoms := hltL
      by_cases hltR : i.val < right.atoms.val.length
      · have hltR' : i < alloc.vec.Vec.len right.atoms := hltR
        have hiL := vec_index_usize_eq_ok left.atoms i hltL
        have hiR := vec_index_usize_eq_ok right.atoms i hltR
        let aL := left.atoms.val[i.val]
        let aR := right.atoms.val[i.val]
        obtain ⟨ov, hov⟩ := atom_overlaps_total aL aR
        cases ov with
        | false =>
          refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
          rw [policy.expand.patterns_overlap_loop.body]
          simp only [hltL', hltR', hiL, hiR, ite_true, bind_ok]
          change (do
            let b ← policy.expand.atom_overlaps aL aR
            if b = true then do
                let i3 ← i + (⟨1, by decide⟩ : Std.Usize)
                Result.ok (ControlFlow.cont i3)
              else Result.ok (ControlFlow.done false)) = Result.ok (ControlFlow.done false)
          rw [hov]; rfl
        | true =>
          have hfit1 : i.val + 1 < UScalarTy.Usize.size := by have := left.atoms.bound; omega
          let next : Std.Usize := ⟨i.val + 1, hfit1⟩
          have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt i _ hfit1
          obtain ⟨n, b, bound, run⟩ := ih next (by dsimp [next]; omega)
          refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
          rw [policy.expand.patterns_overlap_loop.body]
          simp only [hltL', hltR', hiL, hiR, ite_true, bind_ok]
          change (do
            let b ← policy.expand.atom_overlaps aL aR
            if b = true then do
                let i3 ← i + (⟨1, by decide⟩ : Std.Usize)
                Result.ok (ControlFlow.cont i3)
              else Result.ok (ControlFlow.done false)) = Result.ok (ControlFlow.cont next)
          rw [hov]; simp only [ite_true, bind_ok, hadd]
      · have hnotR : ¬ i < alloc.vec.Vec.len right.atoms := hltR
        exact ⟨1, true, Nat.succ_le_succ (Nat.zero_le _),
          .done (by simp [policy.expand.patterns_overlap_loop.body, hltL', hnotR])⟩
  obtain ⟨n, b, bound, run⟩ := hruns left.atoms.val.length ⟨0, by decide⟩ (by simp)
  have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := left.atoms.bound; omega
  exact ⟨b, by unfold policy.expand.patterns_overlap policy.expand.patterns_overlap_loop; exact run.iterate_eq hsteps⟩

private theorem private_below_total (boundaries : Slice store.Boundary)
    (key : name.Text) (region : domain.Pattern) :
    ∃ b, policy.expand.private_below boundaries key region = .ok b := by
  have hruns : ∀ (xs : List store.Boundary),
      ∃ n b, n ≤ xs.length + 1 ∧
        Runs (fun it => policy.expand.private_below_loop.body key region it) ⟨xs⟩ n (.ok b) := by
    intro xs
    induction xs with
    | nil =>
      exact ⟨1, false, Nat.le_refl _,
        .done (by simp [policy.expand.private_below_loop.body, IteratorSliceIter.next_nil])⟩
    | cons bd rest ih =>
      obtain ⟨n, b, bound, run⟩ := ih
      by_cases hk : bd.key = key
      · obtain ⟨fx, hfx⟩ := pattern_fixed_total region
        by_cases hgt : fx.val < bd.level.atoms.val.length
        · obtain ⟨ov, hov⟩ := patterns_overlap_total bd.level region
          cases ov with
          | true =>
            refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
            have hcmp : bd.level.atoms.len > fx := by exact hgt
            simp only [policy.expand.private_below_loop.body, IteratorSliceIter.next_cons,
              hk, textEq_of_eq rfl, hfx, hcmp, hov, ite_true, bind_ok]
          | false =>
            refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
            have hcmp : bd.level.atoms.len > fx := by exact hgt
            simp only [policy.expand.private_below_loop.body, IteratorSliceIter.next_cons,
              hk, textEq_of_eq rfl, hfx, hcmp, hov, ite_true, Bool.false_eq_true, ite_false, bind_ok]
        · refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
          have hcmp : ¬ bd.level.atoms.len > fx := by exact hgt
          simp only [policy.expand.private_below_loop.body, IteratorSliceIter.next_cons,
            hk, textEq_of_eq rfl, hfx, hcmp, ite_true, ite_false, bind_ok]
      · have hne : name.Text.Insts.CoreCmpPartialEqText.eq bd.key key = .ok false :=
          textEq_of_ne hk
        refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
        simp [policy.expand.private_below_loop.body, IteratorSliceIter.next_cons, hne]
  obtain ⟨n, b, bound, run⟩ := hruns boundaries.val
  refine ⟨b, ?_⟩
  have hrun : policy.expand.private_below_loop ⟨boundaries.val⟩ key region = .ok b := by
    unfold policy.expand.private_below_loop
    exact run.iterate_eq bound
  simpa [policy.expand.private_below, core.slice.iter.iter_eq_ok] using hrun

private theorem search_filter_check_total (method : descriptor.Method) (check : request.Check) :
    ∃ b, server.search_filter_check method check = .ok b := by
  unfold server.search_filter_check
  cases method.item_filter with
  | none => exact ⟨false, rfl⟩
  | some _ =>
    cases check.target with
    | Resource _ => exact ⟨false, by simp [core.option.Option.is_none, descriptor.Target.is_resource]⟩
    | Root | Parent _ | ParentOf _ =>
      cases check.address with
      | Unbound | Concrete _ | Missing _ =>
        exact ⟨false, by simp [core.option.Option.is_none, descriptor.Target.is_resource]⟩
      | Wildcard _ =>
        exact ⟨true, by simp [core.option.Option.is_none, descriptor.Target.is_resource]⟩

private theorem is_withheld_total (method : descriptor.Method) (check : request.Check)
    (boundaries : Slice store.Boundary) :
    ∃ b, server.is_withheld method check boundaries = .ok b := by
  unfold server.is_withheld
  cases check.address with
  | Unbound => exact ⟨false, rfl⟩
  | Concrete _ => exact ⟨false, rfl⟩
  | Missing _ => exact ⟨false, rfl⟩
  | Wildcard pattern =>
    obtain ⟨b, hb⟩ := search_filter_check_total method check
    cases b with
    | true => exact ⟨false, by simp [hb]⟩
    | false =>
      cases ht : check.target with
      | Resource _ => exact ⟨false, by simp [hb, descriptor.Target.is_resource]⟩
      | Root | Parent _ | ParentOf _ =>
        obtain ⟨pv, hpv⟩ := private_below_total boundaries check.permission.key pattern
        exact ⟨pv, by simp [hb, descriptor.Target.is_resource, hpv]⟩

private theorem universal_total (rules : Slice policy.Rule) (key : name.Text)
    (pattern : domain.Pattern) :
    ∃ b, server.universal rules key pattern = .ok b := by
  have hhidden_total : ∀ (r : policy.Rule) (k : name.Text), ∃ b, policy.Rule.is_hidden r k = .ok b := by
    intro r k
    have hruns : ∀ (ks : List name.Text),
        ∃ n b, n ≤ ks.length + 1 ∧
          Runs (fun it => policy.Rule.is_hidden_loop.body k it) ⟨ks⟩ n (.ok b) := by
      intro ks
      induction ks with
      | nil =>
        exact ⟨1, false, Nat.le_refl _,
          .done (by simp [policy.Rule.is_hidden_loop.body, IteratorSliceIter.next_nil])⟩
      | cons c rest ih =>
        by_cases heq : c = k
        · exact ⟨1, true, Nat.succ_le_succ (Nat.zero_le _),
            .done (by simp [policy.Rule.is_hidden_loop.body, IteratorSliceIter.next_cons,
              textEq_of_eq heq])⟩
        · obtain ⟨n, b, bound, run⟩ := ih
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [policy.Rule.is_hidden_loop.body, IteratorSliceIter.next_cons,
              textEq_of_ne heq]) run⟩
    obtain ⟨n, b, bound, run⟩ := hruns r.hidden.val
    refine ⟨b, ?_⟩
    have hrun : policy.Rule.is_hidden_loop ⟨r.hidden.val⟩ k = .ok b := by
      unfold policy.Rule.is_hidden_loop; exact run.iterate_eq bound
    simp [policy.Rule.is_hidden, alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, hrun]
  have heffect_eq : ∀ a b : policy.Effect,
      policy.Effect.Insts.CoreCmpPartialEqEffect.eq a b = .ok (match a, b with
        | .Permit, .Permit => true | .Forbid, .Forbid => true | _, _ => false) := by
    intro a b; cases a <;> cases b <;> rfl
  have hcovered_total : ∀ (pat : domain.Pattern) (scope : name.Name),
      domain.Pattern.reaches pat scope = .ok true →
      ∃ b, domain.Pattern.covered_by pat scope = .ok b := by
    intro pat scope hr
    have hlen : scope.segments.val.length ≤ pat.atoms.val.length := by
      by_cases h : scope.segments.val.length ≤ pat.atoms.val.length
      · exact h
      · have hlt : pat.atoms.len < Slice.len scope.segments := Nat.lt_of_not_ge h
        have : domain.Pattern.reaches pat scope = .ok false := by
          unfold domain.Pattern.reaches
          simp only [name.Name.impl.segments, alloc.vec.Vec.deref, bind_ok, hlt, ite_true]
        rw [this] at hr; cases hr
    have hruns : ∀ (k : Nat) (i : Std.Usize),
        scope.segments.val.length - i.val = k →
        ∃ n b, n ≤ k + 1 ∧
          Runs (fun j => domain.Pattern.covered_by_loop.body pat scope j) i n (.ok b) := by
      intro k
      induction k with
      | zero =>
        intro i hk
        have hnot : ¬ i < Slice.len (alloc.vec.Vec.deref scope.segments) := by
          show ¬ i.val < scope.segments.val.length; omega
        refine ⟨1, true, Nat.le_refl _, .done ?_⟩
        rw [domain.Pattern.covered_by_loop.body]
        simp only [name.Name.impl.segments, bind_ok, hnot, ite_false]
      | succ k' ih =>
        intro i hk
        have hltS : i.val < scope.segments.val.length := by omega
        have hltS' : i < Slice.len (alloc.vec.Vec.deref scope.segments) := hltS
        have hltP : i.val < pat.atoms.val.length := by omega
        have hiP := vec_index_usize_eq_ok pat.atoms i hltP
        cases ha : pat.atoms.val[i.val] with
        | Id _ =>
          refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
          rw [domain.Pattern.covered_by_loop.body]
          simp only [name.Name.impl.segments, bind_ok, hltS', ite_true, hiP, ha]
        | Literal _ =>
          have hfit1 : i.val + 1 < UScalarTy.Usize.size := by have := scope.segments.bound; omega
          let next : Std.Usize := ⟨i.val + 1, hfit1⟩
          have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt i _ hfit1
          obtain ⟨n, b, bound, run⟩ := ih next (by dsimp [next]; omega)
          refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
          rw [domain.Pattern.covered_by_loop.body]
          simp only [name.Name.impl.segments, bind_ok, hltS', ite_true, hiP, ha, hadd]
    obtain ⟨n, b, bound, run⟩ := hruns scope.segments.val.length ⟨0, by decide⟩ (by simp)
    have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      show n ≤ UScalarTy.Usize.size - 0
      have := scope.segments.bound; omega
    refine ⟨b, ?_⟩
    unfold domain.Pattern.covered_by
    simp only [hr, ite_true, bind_ok]
    exact run.iterate_eq hsteps
  have hruns : ∀ (rs : List policy.Rule) (perm : Bool),
      ∃ n b, n ≤ rs.length + 1 ∧
        Runs (fun s : core.slice.iter.Iter policy.Rule × Bool =>
          server.universal_loop.body key pattern s.1 s.2) (⟨rs⟩, perm) n (.ok b) := by
    intro rs
    induction rs with
    | nil =>
      intro perm
      exact ⟨1, perm, Nat.le_refl _,
        .done (by simp [server.universal_loop.body, IteratorSliceIter.next_nil])⟩
    | cons r rest ih =>
      intro perm
      have hsel := Decision.ruleLaws.selects r key
      by_cases hk : key ∈ r.keys.val
      · have hselT : policy.Rule.selects r key = .ok true := by simpa [hk] using hsel
        obtain ⟨reach, hreach, _⟩ := Hierarchy.pattern_reaches pattern r.scope
        cases reach with
        | false =>
          obtain ⟨n, b, bound, run⟩ := ih perm
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [server.universal_loop.body, IteratorSliceIter.next_cons, hselT, hreach]) run⟩
        | true =>
          cases hre : r.effect with
          | Forbid =>
            exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
              .done (by simp [server.universal_loop.body, IteratorSliceIter.next_cons, hselT, hreach,
                hre, heffect_eq])⟩
          | Permit =>
            obtain ⟨hid, hhid⟩ := hhidden_total r key
            cases hid with
            | true =>
              obtain ⟨n, b, bound, run⟩ := ih perm
              exact ⟨n + 1, b, Nat.succ_le_succ bound,
                .cont (by simp [server.universal_loop.body, IteratorSliceIter.next_cons, hselT, hreach,
                  hre, heffect_eq, hhid]) run⟩
            | false =>
              cases hp : r.predicate with
              | none =>
                cases hme : r.may_error with
                | true =>
                  obtain ⟨n, b, bound, run⟩ := ih perm
                  exact ⟨n + 1, b, Nat.succ_le_succ bound,
                    .cont (by simp [server.universal_loop.body, IteratorSliceIter.next_cons, hselT, hreach,
                      hre, heffect_eq, hhid, hp, hme]) run⟩
                | false =>
                  obtain ⟨cb, hcb⟩ := hcovered_total pattern r.scope hreach
                  cases cb with
                  | true =>
                    obtain ⟨n, b, bound, run⟩ := ih true
                    exact ⟨n + 1, b, Nat.succ_le_succ bound,
                      .cont (by simp [server.universal_loop.body, IteratorSliceIter.next_cons, hselT, hreach,
                        hre, heffect_eq, hhid, hp, hme, hcb]) run⟩
                  | false =>
                    obtain ⟨n, b, bound, run⟩ := ih perm
                    exact ⟨n + 1, b, Nat.succ_le_succ bound,
                      .cont (by simp [server.universal_loop.body, IteratorSliceIter.next_cons, hselT, hreach,
                        hre, heffect_eq, hhid, hp, hme, hcb]) run⟩
              | some _ =>
                obtain ⟨n, b, bound, run⟩ := ih perm
                exact ⟨n + 1, b, Nat.succ_le_succ bound,
                  .cont (by simp [server.universal_loop.body, IteratorSliceIter.next_cons, hselT, hreach,
                    hre, heffect_eq, hhid, hp]) run⟩
      · have hselF : policy.Rule.selects r key = .ok false := by simpa [hk] using hsel
        obtain ⟨n, b, bound, run⟩ := ih perm
        exact ⟨n + 1, b, Nat.succ_le_succ bound,
          .cont (by simp [server.universal_loop.body, IteratorSliceIter.next_cons, hselF]) run⟩
  obtain ⟨n, b, bound, run⟩ := hruns rules.val false
  refine ⟨b, ?_⟩
  have hrun : server.universal_loop ⟨rules.val⟩ key pattern false = .ok b := by
    unfold server.universal_loop
    exact run.iterate_eq bound
  simpa [server.universal, core.slice.iter.iter_eq_ok] using hrun

private theorem scopes_touch_total (region : domain.Pattern) (scope : name.Name) :
    ∃ b, server.scopes_touch region scope = .ok b := by
  have hruns : ∀ (k : Nat) (i : Std.Usize),
      region.atoms.val.length - i.val = k →
      ∃ n b, n ≤ k + 1 ∧
        Runs (fun j => server.scopes_touch_loop.body region scope j) i n (.ok b) := by
    intro k
    induction k with
    | zero =>
      intro i hk
      have hnot : ¬ i < alloc.vec.Vec.len region.atoms := by
        show ¬ i.val < region.atoms.val.length; omega
      exact ⟨1, true, Nat.le_refl _,
        .done (by simp [server.scopes_touch_loop.body, hnot])⟩
    | succ k' ih =>
      intro i hk
      have hltL : i.val < region.atoms.val.length := by omega
      have hltL' : i < alloc.vec.Vec.len region.atoms := hltL
      by_cases hltR : i.val < scope.segments.val.length
      · have hltR' : i < Slice.len (alloc.vec.Vec.deref scope.segments) := hltR
        have hiL := vec_index_usize_eq_ok region.atoms i hltL
        have hiR : Slice.index_usize (alloc.vec.Vec.deref scope.segments) i =
            .ok scope.segments.val[i.val] :=
          Slice.index_usize_of_lt (alloc.vec.Vec.deref scope.segments) i hltR
        have hfit1 : i.val + 1 < UScalarTy.Usize.size := by have := region.atoms.bound; omega
        let next : Std.Usize := ⟨i.val + 1, hfit1⟩
        have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt i _ hfit1
        have hstep_body :
            server.scopes_touch_loop.body region scope i =
              .ok (match region.atoms.val[i.val] with
                | .Id _ => .cont next
                | .Literal l => if l = scope.segments.val[i.val] then .cont next else .done false) := by
          rw [server.scopes_touch_loop.body]
          simp only [hltL', name.Name.impl.segments, hltR', hiL, ite_true, bind_ok]
          cases region.atoms.val[i.val] with
          | Id _ => simp only [hadd, bind_ok]
          | Literal l =>
            by_cases heq : l = scope.segments.val[i.val]
            · simp only [hiR, textNe_eq_ok, heq, ne_eq, not_true_eq_false, decide_false,
                hadd, Bool.false_eq_true, ite_false, ite_true, bind_ok]
            · simp only [hiR, textNe_eq_ok, heq, ne_eq, not_false_eq_true, decide_true,
                ite_true, ite_false, bind_ok]
        cases ha : region.atoms.val[i.val] with
        | Id _ =>
          obtain ⟨n, b, bound, run⟩ := ih next (by dsimp [next]; omega)
          exact ⟨n + 1, b, Nat.succ_le_succ bound, .cont (by rw [hstep_body, ha]) run⟩
        | Literal l =>
          by_cases heq : l = scope.segments.val[i.val]
          · obtain ⟨n, b, bound, run⟩ := ih next (by dsimp [next]; omega)
            exact ⟨n + 1, b, Nat.succ_le_succ bound, .cont (by rw [hstep_body, ha]; dsimp only; rw [if_pos heq]) run⟩
          · exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done (by rw [hstep_body, ha]; dsimp only; rw [if_neg heq])⟩
      · have hnotR : ¬ i < Slice.len (alloc.vec.Vec.deref scope.segments) := hltR
        refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
        rw [server.scopes_touch_loop.body]
        simp only [hltL', name.Name.impl.segments, ite_true, bind_ok]
        rw [if_neg hnotR]
  obtain ⟨n, b, bound, run⟩ := hruns region.atoms.val.length ⟨0, by decide⟩ (by simp)
  have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := region.atoms.bound; omega
  exact ⟨b, by unfold server.scopes_touch server.scopes_touch_loop; exact run.iterate_eq hsteps⟩

private theorem holds_below_total (rules : Slice policy.Rule)
    (boundaries : Slice store.Boundary) (key : name.Text) (region : domain.Pattern) :
    ∃ b, server.holds_below rules boundaries key region = .ok b := by
  have heffect_eq : ∀ a b : policy.Effect,
      policy.Effect.Insts.CoreCmpPartialEqEffect.eq a b = .ok (match a, b with
        | .Permit, .Permit => true | .Forbid, .Forbid => true | _, _ => false) := by
    intro a b; cases a <;> cases b <;> rfl
  have hruns : ∀ (rs : List policy.Rule),
      ∃ n b, n ≤ rs.length + 1 ∧
        Runs (fun it => server.holds_below_loop.body rules boundaries key region it)
          ⟨rs⟩ n (.ok b) := by
    intro rs
    induction rs with
    | nil =>
      obtain ⟨u, hu⟩ := universal_total rules key region
      cases u with
      | false =>
        exact ⟨1, false, Nat.le_refl _,
          .done (by simp [server.holds_below_loop.body, IteratorSliceIter.next_nil, hu])⟩
      | true =>
        obtain ⟨pv, hpv⟩ := private_below_total boundaries key region
        exact ⟨1, !pv, Nat.le_refl _,
          .done (by simp [server.holds_below_loop.body, IteratorSliceIter.next_nil, hu, hpv])⟩
    | cons r rest ih =>
      cases hre : r.effect with
      | Permit =>
        obtain ⟨n, b, bound, run⟩ := ih
        exact ⟨n + 1, b, Nat.succ_le_succ bound,
          .cont (by simp [server.holds_below_loop.body, IteratorSliceIter.next_cons,
            hre, heffect_eq]) run⟩
      | Forbid =>
        have hsel := Decision.ruleLaws.selects r key
        by_cases hk : key ∈ r.keys.val
        · have hselT : policy.Rule.selects r key = .ok true := by simpa [hk] using hsel
          obtain ⟨t, ht⟩ := scopes_touch_total region r.scope
          cases t with
          | true =>
            exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
              .done (by simp [server.holds_below_loop.body, IteratorSliceIter.next_cons,
                hre, heffect_eq, hselT, ht])⟩
          | false =>
            obtain ⟨n, b, bound, run⟩ := ih
            exact ⟨n + 1, b, Nat.succ_le_succ bound,
              .cont (by simp [server.holds_below_loop.body, IteratorSliceIter.next_cons,
                hre, heffect_eq, hselT, ht]) run⟩
        · have hselF : policy.Rule.selects r key = .ok false := by simpa [hk] using hsel
          obtain ⟨n, b, bound, run⟩ := ih
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [server.holds_below_loop.body, IteratorSliceIter.next_cons,
              hre, heffect_eq, hselF]) run⟩
  obtain ⟨n, b, bound, run⟩ := hruns rules.val
  refine ⟨b, ?_⟩
  have hrun : server.holds_below_loop ⟨rules.val⟩ rules boundaries key region = .ok b := by
    unfold server.holds_below_loop
    exact run.iterate_eq bound
  simpa [server.holds_below, core.slice.iter.iter_eq_ok] using hrun

private theorem may_report_unbindable_total (region : Option domain.Pattern)
    (item : request.Item) (rules : Slice policy.Rule) (boundaries : Slice store.Boundary) :
    ∃ b, server.may_report_unbindable region item rules boundaries = .ok b := by
  unfold server.may_report_unbindable
  cases region with
  | none => exact ⟨false, rfl⟩
  | some reg =>
    have hruns : ∀ (cs : List request.Check),
        ∃ n b, n ≤ cs.length + 1 ∧
          Runs (fun it => server.may_report_unbindable_loop.body reg item.checks item.address
            rules boundaries it) ⟨cs⟩ n (.ok b) := by
      intro cs
      induction cs with
      | nil =>
        cases he : item.checks.val with
        | nil =>
          exact ⟨1, item.address.isSome, Nat.le_refl _,
            .done (by cases item.address <;> simp [server.may_report_unbindable_loop.body,
              IteratorSliceIter.next_nil, alloc.vec.Vec.is_empty, he, core.option.Option.is_some])⟩
        | cons _ _ =>
          exact ⟨1, true, Nat.le_refl _,
            .done (by simp [server.may_report_unbindable_loop.body, IteratorSliceIter.next_nil,
              alloc.vec.Vec.is_empty, he])⟩
      | cons c rest ih =>
        have hh : ∃ h, (match c.target with
            | descriptor.Target.Root =>
              server.universal rules c.permission.key { atoms := alloc.vec.Vec.new domain.Atom }
            | _ => server.holds_below rules boundaries c.permission.key reg) = .ok h := by
          cases c.target
          · exact universal_total rules c.permission.key _
          · exact holds_below_total rules boundaries c.permission.key reg
          · exact holds_below_total rules boundaries c.permission.key reg
          · exact holds_below_total rules boundaries c.permission.key reg
        obtain ⟨h, hh⟩ := hh
        cases h with
        | false =>
          refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
          cases ht : c.target <;> simp [server.may_report_unbindable_loop.body,
            IteratorSliceIter.next_cons, descriptor.Target.is_root, ht] at hh ⊢ <;>
            simp [hh]
        | true =>
          obtain ⟨n, b, bound, run⟩ := ih
          refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
          cases ht : c.target <;> simp [server.may_report_unbindable_loop.body,
            IteratorSliceIter.next_cons, descriptor.Target.is_root, ht] at hh ⊢ <;>
            simp [hh]
    obtain ⟨n, b, bound, run⟩ := hruns item.checks.val
    refine ⟨b, ?_⟩
    have hrun : server.may_report_unbindable_loop ⟨item.checks.val⟩ reg item.checks item.address
        rules boundaries = .ok b := by
      unfold server.may_report_unbindable_loop
      exact run.iterate_eq bound
    simp [alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, hrun]

private theorem vec_pop_total {α : Type} (v : alloc.vec.Vec α) :
    ∃ (o : Option α) (v' : alloc.vec.Vec α), alloc.vec.Vec.pop v = .ok (o, v') := by
  by_cases h : 0 < v.val.length
  · have hlist : ∀ (xs : List α), xs ≠ [] → ∃ front last, xs = front ++ [last] := by
      intro xs
      induction xs with
      | nil => intro hn; exact False.elim (hn rfl)
      | cons x rest ih =>
        intro _
        cases rest with
        | nil => exact ⟨[], x, rfl⟩
        | cons y ys =>
          obtain ⟨front, last, hfl⟩ := ih (List.cons_ne_nil _ _)
          exact ⟨x :: front, last, by rw [hfl]; rfl⟩
    obtain ⟨front, last, hsplit⟩ := hlist v.val (List.ne_nil_of_length_pos h)
    have hlen : front.length < UScalarTy.Usize.size := by
      have := v.bound
      have : v.val.length = front.length + 1 := by rw [hsplit]; simp
      omega
    exact ⟨some last, ⟨front, hlen⟩, by simp [alloc.vec.Vec.pop, hsplit]⟩
  · have hempty : v.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨none, v, by cases v; dsimp at hempty; subst hempty; simp [alloc.vec.Vec.pop]⟩

private theorem pattern_parent_total (p : domain.Pattern) :
    ∃ out, descriptor.geometry.Pattern.parent p = .ok out := by
  have hcopy : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms := by
    apply alloc.vec.CloneVec.clone_eq_self_iff.mpr
    intro x _
    cases x <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone, bind_ok]
  unfold descriptor.geometry.Pattern.parent
  simp only [hcopy, bind_ok]
  obtain ⟨o, atoms1, hp⟩ := vec_pop_total p.atoms
  simp only [hp, bind_ok]
  cases o with
  | none =>
    obtain ⟨o1, atoms2, hp2⟩ := vec_pop_total atoms1
    simp only [hp2, bind_ok]
    cases o1 with
    | none => exact ⟨{ atoms := atoms2 }, rfl⟩
    | some a => cases a <;> exact ⟨{ atoms := atoms2 }, rfl⟩
  | some a =>
    obtain ⟨o1, atoms2, hp2⟩ := vec_pop_total atoms1
    simp only [hp2, bind_ok]
    cases a with
    | Id _ => exact ⟨{ atoms := atoms2 }, rfl⟩
    | Literal _ =>
      cases o1 with
      | none => exact ⟨{ atoms := atoms2 }, rfl⟩
      | some b => cases b <;> exact ⟨{ atoms := atoms2 }, rfl⟩

private theorem items_at_root_total (method : descriptor.Method) :
    ∃ b, server.items_at_root method = .ok b := by
  have hbinds : ∀ (bind : descriptor.Binding), ∃ b, server.binds_at_root bind = .ok b := by
    intro bind
    unfold server.binds_at_root
    have hruns : ∀ (t : descriptor.Target) (ps : List domain.Pattern),
        ∃ n b, n ≤ ps.length + 1 ∧
          Runs (fun it => server.binds_at_root_loop.body t it) ⟨ps⟩ n (.ok b) := by
      intro t ps
      induction ps with
      | nil =>
        exact ⟨1, true, Nat.le_refl _,
          .done (by simp [server.binds_at_root_loop.body, IteratorSliceIter.next_nil])⟩
      | cons p rest ih =>
        cases t with
        | Root =>
          obtain ⟨n, b, bound, run⟩ := ih
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [server.binds_at_root_loop.body, IteratorSliceIter.next_cons]) run⟩
        | Parent _ =>
          cases he : p.atoms.val with
          | nil =>
            obtain ⟨n, b, bound, run⟩ := ih
            exact ⟨n + 1, b, Nat.succ_le_succ bound,
              .cont (by simp [server.binds_at_root_loop.body, IteratorSliceIter.next_cons,
                alloc.vec.Vec.is_empty, he]) run⟩
          | cons _ _ =>
            exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
              .done (by simp [server.binds_at_root_loop.body, IteratorSliceIter.next_cons,
                alloc.vec.Vec.is_empty, he])⟩
        | Resource _ =>
          obtain ⟨q, hq⟩ := pattern_parent_total p
          cases he : q.atoms.val with
          | nil =>
            obtain ⟨n, b, bound, run⟩ := ih
            exact ⟨n + 1, b, Nat.succ_le_succ bound,
              .cont (by simp [server.binds_at_root_loop.body, IteratorSliceIter.next_cons,
                hq, alloc.vec.Vec.is_empty, he]) run⟩
          | cons _ _ =>
            exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
              .done (by simp [server.binds_at_root_loop.body, IteratorSliceIter.next_cons,
                hq, alloc.vec.Vec.is_empty, he])⟩
        | ParentOf _ =>
          obtain ⟨q, hq⟩ := pattern_parent_total p
          cases he : q.atoms.val with
          | nil =>
            obtain ⟨n, b, bound, run⟩ := ih
            exact ⟨n + 1, b, Nat.succ_le_succ bound,
              .cont (by simp [server.binds_at_root_loop.body, IteratorSliceIter.next_cons,
                hq, alloc.vec.Vec.is_empty, he]) run⟩
          | cons _ _ =>
            exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
              .done (by simp [server.binds_at_root_loop.body, IteratorSliceIter.next_cons,
                hq, alloc.vec.Vec.is_empty, he])⟩
    obtain ⟨n, b, bound, run⟩ := hruns bind.target bind.patterns.val
    refine ⟨b, ?_⟩
    have hrun : server.binds_at_root_loop ⟨bind.patterns.val⟩ bind.target = .ok b := by
      unfold server.binds_at_root_loop; exact run.iterate_eq bound
    simp [alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, hrun]
  unfold server.items_at_root
  cases hfa : method.address with
  | some addr =>
    cases hpi : addr.binding.per_item with
    | false => exact ⟨false, by simp [hpi]⟩
    | true => simp only [hpi, ite_true]; exact hbinds addr.binding
  | none =>
    have hruns : ∀ (rs : List descriptor.Requirement) (seen : Bool),
        ∃ n b, n ≤ rs.length + 1 ∧
          Runs (fun s : core.slice.iter.Iter descriptor.Requirement × Bool =>
            server.items_at_root_loop.body s.1 s.2) (⟨rs⟩, seen) n (.ok b) := by
      intro rs
      induction rs with
      | nil =>
        intro seen
        exact ⟨1, seen, Nat.le_refl _,
          .done (by simp [server.items_at_root_loop.body, IteratorSliceIter.next_nil])⟩
      | cons r rest ih =>
        intro seen
        cases hpi : r.binding.per_item with
        | false =>
          obtain ⟨n, b, bound, run⟩ := ih seen
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [server.items_at_root_loop.body, IteratorSliceIter.next_cons, hpi]) run⟩
        | true =>
          obtain ⟨rb, hrb⟩ := hbinds r.binding
          cases rb with
          | false =>
            exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
              .done (by simp [server.items_at_root_loop.body, IteratorSliceIter.next_cons, hpi, hrb])⟩
          | true =>
            obtain ⟨n, b, bound, run⟩ := ih true
            exact ⟨n + 1, b, Nat.succ_le_succ bound,
              .cont (by simp [server.items_at_root_loop.body, IteratorSliceIter.next_cons, hpi, hrb]) run⟩
    obtain ⟨n, b, bound, run⟩ := hruns method.requirements.val false
    refine ⟨b, ?_⟩
    have hrun : server.items_at_root_loop ⟨method.requirements.val⟩ false = .ok b := by
      unfold server.items_at_root_loop; exact run.iterate_eq bound
    simp [alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, hrun]

private theorem batch_region_total (method : descriptor.Method) (plan : request.Plan) :
    ∃ r, server.batch_region method plan = .ok r := by
  unfold server.batch_region
  cases hpp : plan.parent with
  | none =>
    obtain ⟨b, hb⟩ := items_at_root_total method
    cases b with
    | false => exact ⟨none, by simp [hb]⟩
    | true => exact ⟨some { atoms := alloc.vec.Vec.new domain.Atom }, by simp [hb]⟩
  | some check =>
    cases hca : check.address with
    | Unbound => exact ⟨none, by simp [hca]⟩
    | Missing _ => exact ⟨none, by simp [hca]⟩
    | Concrete name1 =>
      obtain ⟨p, hp⟩ := pattern_exactly_total name1
      exact ⟨some p, by simp [hca, hp]⟩
    | Wildcard pat =>
      exact ⟨some pat, by simp [hca, patternClone_ok]⟩

private theorem first_bound_denial_total (method : descriptor.Method)
    (checks : Slice request.Check) (rules : Slice policy.Rule)
    (boundaries : Slice store.Boundary) (errors : policy.ErrorPolicy)
    (domain1 : name.Text)
    (hden : ∀ c ∈ checks.val, ∃ st, server.check_denial domain1 c = .ok st) :
    ∃ out, server.first_bound_denial method checks rules boundaries errors domain1 = .ok out := by
  have hruns : ∀ (cs : List request.Check),
      (∀ c ∈ cs, ∃ st, server.check_denial domain1 c = .ok st) →
      ∃ n out, n ≤ cs.length + 1 ∧
        Runs (fun it => server.first_bound_denial_loop.body method rules boundaries errors domain1 it)
          ⟨cs⟩ n (.ok out) := by
    intro cs
    induction cs with
    | nil =>
      intro _
      exact ⟨1, none, Nat.le_refl _,
        .done (by simp [server.first_bound_denial_loop.body, IteratorSliceIter.next_nil])⟩
    | cons c rest ih =>
      intro hcs
      have hc := hcs c List.mem_cons_self
      have hrest : ∀ x ∈ rest, ∃ st, server.check_denial domain1 x = .ok st :=
        fun x hx => hcs x (List.mem_cons_of_mem _ hx)
      cases ha : c.address with
      | Unbound =>
        obtain ⟨n, out, bound, run⟩ := ih hrest
        exact ⟨n + 1, out, Nat.succ_le_succ bound,
          .cont (by simp [server.first_bound_denial_loop.body, IteratorSliceIter.next_cons, ha]) run⟩
      | Concrete addr | Wildcard addr | Missing addr =>
        obtain ⟨bw, hbw⟩ := is_withheld_total method c boundaries
        have hstep_base :
            server.first_bound_denial_loop.body method rules boundaries errors domain1 ⟨c :: rest⟩ =
              (do
                let b1 ← server.is_withheld method c boundaries
                if b1 = true then do
                  let s ← server.check_denial domain1 c
                  Result.ok (ControlFlow.done (some s))
                else do
                  let p ← server.method_check_preview method c rules errors
                  match p with
                  | .Refuse => do
                    let s ← server.check_denial domain1 c
                    Result.ok (ControlFlow.done (some s))
                  | .Pending => Result.ok (ControlFlow.cont ⟨rest⟩)
                  | .Allowed => Result.ok (ControlFlow.cont ⟨rest⟩)) := by
          unfold server.first_bound_denial_loop.body
          simp only [IteratorSliceIter.next_cons, bind_ok]
          cases c with
          | mk perm targ rep sup ind adr =>
            dsimp at ha; subst ha
            simp only [Bool.false_eq_true, ite_false, bind_ok]
            rfl
        cases bw with
        | true =>
          obtain ⟨st, hst⟩ := hc
          refine ⟨1, some st, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
          rw [hstep_base]; simp only [hbw, ite_true, bind_ok, hst]
        | false =>
          obtain ⟨p, hp, _⟩ := method_check_preview_exact method c rules errors
          cases p with
          | Refuse =>
            obtain ⟨st, hst⟩ := hc
            refine ⟨1, some st, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
            rw [hstep_base]; simp only [hbw, Bool.false_eq_true, ite_false, bind_ok, hp, hst]
          | Pending | Allowed =>
            obtain ⟨n, out, bound, run⟩ := ih hrest
            refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run⟩
            rw [hstep_base]; simp only [hbw, Bool.false_eq_true, ite_false, bind_ok, hp]
  obtain ⟨n, out, bound, run⟩ := hruns checks.val hden
  refine ⟨out, ?_⟩
  have hrun : server.first_bound_denial_loop ⟨checks.val⟩ method rules boundaries errors domain1 = .ok out := by
    unfold server.first_bound_denial_loop
    exact run.iterate_eq bound
  simpa [server.first_bound_denial, core.slice.iter.iter_eq_ok] using hrun

private theorem all_pending_share_target_total (method : descriptor.Method)
    (plan : request.Plan) (chosen : Std.Usize) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (hchosen : chosen.val < plan.operation.val.length) :
    ∃ b, server.all_pending_share_target method plan chosen rules errors = .ok b := by
  have hidx : ∃ ref, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok ref :=
    ⟨plan.operation.val[chosen.val], vec_index_usize_eq_ok plan.operation chosen hchosen⟩
  obtain ⟨ref, href⟩ := hidx
  have hruns : ∀ (cs : List request.Check),
      ∃ n b, n ≤ cs.length + 1 ∧
        Runs (fun it => server.all_pending_share_target_loop.body method rules errors ref.address it)
          ⟨cs⟩ n (.ok b) := by
    intro cs
    induction cs with
    | nil =>
      exact ⟨1, true, Nat.le_refl _,
        .done (by simp [server.all_pending_share_target_loop.body, IteratorSliceIter.next_nil])⟩
    | cons c rest ih =>
      obtain ⟨p, hp, _⟩ := method_check_preview_exact method c rules errors
      cases p with
      | Pending =>
        obtain ⟨same, hsame, _⟩ := same_target_exact ref.address c.address
        cases same with
        | false =>
          exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
            .done (by simp [server.all_pending_share_target_loop.body, IteratorSliceIter.next_cons,
              hp, hsame])⟩
        | true =>
          obtain ⟨n, b, bound, run⟩ := ih
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [server.all_pending_share_target_loop.body, IteratorSliceIter.next_cons,
              hp, hsame]) run⟩
      | Refuse | Allowed =>
        obtain ⟨n, b, bound, run⟩ := ih
        exact ⟨n + 1, b, Nat.succ_le_succ bound,
          .cont (by simp [server.all_pending_share_target_loop.body, IteratorSliceIter.next_cons,
            hp]) run⟩
  obtain ⟨n, b, bound, run⟩ := hruns plan.operation.val
  refine ⟨b, ?_⟩
  have hrun : server.all_pending_share_target_loop ⟨plan.operation.val⟩ method rules errors ref.address = .ok b := by
    unfold server.all_pending_share_target_loop
    exact run.iterate_eq bound
  simp [server.all_pending_share_target, href, alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, hrun]

private theorem extra_pending_keys_total (method : descriptor.Method)
    (plan : request.Plan) (chosen : Std.Usize) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (hchosen : chosen.val < plan.operation.val.length) :
    ∃ keys, server.extra_pending_keys method plan chosen rules errors = .ok keys ∧
      keys.val.length ≤ plan.operation.val.length ∧
      ∀ key ∈ keys.val, ∃ d ∈ plan.operation.val, key = d.permission.key := by
  have href : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok plan.operation.val[chosen.val] :=
    vec_index_usize_eq_ok plan.operation chosen hchosen
  let ref := plan.operation.val[chosen.val]
  have hruns : ∀ (rest : List request.Check) (idx : Std.Usize) (acc : alloc.vec.Vec name.Text),
      idx.val + rest.length = plan.operation.val.length →
      plan.operation.val.drop idx.val = rest →
      acc.val.length + rest.length ≤ plan.operation.val.length →
      (∀ k ∈ acc.val, ∃ d ∈ plan.operation.val, k = d.permission.key) →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun s : alloc.vec.Vec name.Text × Std.Usize =>
          server.extra_pending_keys_loop.body method plan.operation chosen rules errors ref.address s.1 s.2)
          (acc, idx) n (.ok out) ∧
        out.val.length ≤ plan.operation.val.length ∧
        ∀ k ∈ out.val, ∃ d ∈ plan.operation.val, k = d.permission.key := by
    intro rest
    induction rest with
    | nil =>
      intro idx acc hfit _ hacc hmem
      have hnot : ¬ idx < alloc.vec.Vec.len plan.operation := by
        show ¬ idx.val < plan.operation.val.length
        simp at hfit; omega
      exact ⟨1, acc, Nat.le_refl _,
        .done (by simp [server.extra_pending_keys_loop.body, hnot]),
        by simp at hacc; exact hacc, hmem⟩
    | cons c tail ih =>
      intro idx acc hfit hdrop hacc hmem
      have hlt : idx.val < plan.operation.val.length := by simp at hfit; omega
      have hlt' : idx < alloc.vec.Vec.len plan.operation := hlt
      rw [List.drop_eq_getElem_cons hlt] at hdrop
      injection hdrop with hget htail
      have hfit1 : idx.val + 1 < UScalarTy.Usize.size := by have := plan.operation.bound; omega
      let next : Std.Usize := ⟨idx.val + 1, hfit1⟩
      have hadd : idx + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt idx _ hfit1
      have hstep_body : ∃ acc',
          server.extra_pending_keys_loop.body method plan.operation chosen rules errors ref.address acc idx =
            .ok (ControlFlow.cont (acc', next)) ∧
          acc'.val.length ≤ acc.val.length + 1 ∧
          ∀ k ∈ acc'.val, ∃ d ∈ plan.operation.val, k = d.permission.key := by
        by_cases hne : idx = chosen
        · refine ⟨acc, ?_, Nat.le_succ _, hmem⟩
          rw [server.extra_pending_keys_loop.body]
          simp only [hne, bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok]
          rw [← hne, if_pos hlt', hadd]; rfl
        · have hidx : Slice.index_usize plan.operation idx = .ok c := by
            rw [Slice.index_usize_of_lt plan.operation idx hlt, hget]
          obtain ⟨same, hsame, _⟩ := same_target_exact ref.address c.address
          cases same with
          | false =>
            exact ⟨acc, by simp [server.extra_pending_keys_loop.body, hlt', hne, hidx, hsame, hadd],
              Nat.le_succ _, hmem⟩
          | true =>
            obtain ⟨p, hp, _⟩ := method_check_preview_exact method c rules errors
            cases p with
            | Refuse | Allowed =>
              exact ⟨acc, by simp [server.extra_pending_keys_loop.body, hlt', hne, hidx, hsame, hp, hadd],
                Nat.le_succ _, hmem⟩
            | Pending =>
              have hpush_lt : acc.val.length + 1 < UScalarTy.Usize.size := by
                have := plan.operation.bound; simp at hacc; omega
              let acc' : alloc.vec.Vec name.Text :=
                ⟨acc.val ++ [c.permission.key], by rw [List.length_append]; simp; omega⟩
              have hpush : alloc.vec.Vec.push acc c.permission.key = .ok acc' := by
                rw [alloc.vec.Vec.push_eq_ok_iff]
              refine ⟨acc',
                by simp [server.extra_pending_keys_loop.body, hlt', hne, hidx, hsame, hp, textClone, hpush, hadd],
                by dsimp [acc']; rw [List.length_append]; simp, ?_⟩
              intro k hk
              dsimp [acc'] at hk
              rcases List.mem_append.mp hk with h1 | h2
              · exact hmem k h1
              · rcases List.mem_singleton.mp h2 with rfl
                exact ⟨c, by rw [← hget]; exact List.getElem_mem hlt, rfl⟩
      obtain ⟨acc', hbody, haccLen, haccMem⟩ := hstep_body
      obtain ⟨n, out, bound, run, houtLen, houtMem⟩ := ih next acc'
        (by dsimp [next]; simp at hfit; omega)
        (by dsimp [next]; exact htail)
        (by simp at hacc; omega)
        haccMem
      exact ⟨n + 1, out, Nat.succ_le_succ bound, .cont hbody run, houtLen, houtMem⟩
  obtain ⟨n, keys, bound, run, hlen, hmem⟩ := hruns plan.operation.val ⟨0, by decide⟩
    (alloc.vec.Vec.new name.Text) (by simp) (by simp) (by simp [alloc.vec.Vec.new])
    (fun _ h => by cases h)
  have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := plan.operation.bound; omega
  refine ⟨keys, ?_, hlen, hmem⟩
  unfold server.extra_pending_keys server.extra_pending_keys_loop
  simp only [href, bind_ok]
  exact run.iterate_eq hsteps

private theorem item_status_loop_total (checks : Slice request.Check)
    (domain1 key : name.Text) (hkey : KeyStatusCap key)
    (hden : ∀ c ∈ checks.val, ∃ st, server.check_denial domain1 c = .ok st) :
    ∃ st, server.item_status_loop ⟨checks.val⟩ domain1 key = .ok st := by
  have hruns : ∀ (cs : List request.Check),
      (∀ c ∈ cs, ∃ st, server.check_denial domain1 c = .ok st) →
      ∃ n st, n ≤ cs.length + 1 ∧
        Runs (fun it => server.item_status_loop.body domain1 key it) ⟨cs⟩ n (.ok st) := by
    intro cs
    induction cs with
    | nil =>
      intro _
      obtain ⟨st, _, hst, _, _⟩ := denied_empty_supplied_ok domain1 key hkey
      refine ⟨1, st, Nat.le_refl _, .done ?_⟩
      rw [server.item_status_loop.body]
      simp only [IteratorSliceIter.next_nil, textFrom, bind_ok]
      rw [show (Str.ofBytes []).bytes = ServerFlow.emptyText from rfl, hst]
      rfl
    | cons c rest ih =>
      intro hcs
      cases ha : c.address with
      | Unbound =>
        have hc : ∃ st, server.check_denial domain1 { c with address := .Unbound } = .ok st := by
          have : { c with address := .Unbound } = c := by cases c; simp_all
          rw [this]; exact hcs c List.mem_cons_self
        obtain ⟨st, hst⟩ := hc
        exact ⟨1, st, Nat.succ_le_succ (Nat.zero_le _),
          .done (by simp [server.item_status_loop.body, IteratorSliceIter.next_cons, ha, hst])⟩
      | Concrete _ | Wildcard _ | Missing _ =>
        obtain ⟨n, st, bound, run⟩ := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
        exact ⟨n + 1, st, Nat.succ_le_succ bound,
          .cont (by simp [server.item_status_loop.body, IteratorSliceIter.next_cons, ha]) run⟩
  obtain ⟨n, st, bound, run⟩ := hruns checks.val hden
  exact ⟨st, by unfold server.item_status_loop; exact run.iterate_eq bound⟩

private theorem rule_is_hidden_total (r : policy.Rule) (k : name.Text) :
    ∃ b, policy.Rule.is_hidden r k = .ok b := by
  have hruns : ∀ (ks : List name.Text),
      ∃ n b, n ≤ ks.length + 1 ∧
        Runs (fun it => policy.Rule.is_hidden_loop.body k it) ⟨ks⟩ n (.ok b) := by
    intro ks
    induction ks with
    | nil =>
      exact ⟨1, false, Nat.le_refl _,
        .done (by simp [policy.Rule.is_hidden_loop.body, IteratorSliceIter.next_nil])⟩
    | cons c rest ih =>
      by_cases heq : c = k
      · exact ⟨1, true, Nat.succ_le_succ (Nat.zero_le _),
          .done (by simp [policy.Rule.is_hidden_loop.body, IteratorSliceIter.next_cons,
            textEq_of_eq heq])⟩
      · obtain ⟨n, b, bound, run⟩ := ih
        exact ⟨n + 1, b, Nat.succ_le_succ bound,
          .cont (by simp [policy.Rule.is_hidden_loop.body, IteratorSliceIter.next_cons,
            textEq_of_ne heq]) run⟩
  obtain ⟨n, b, bound, run⟩ := hruns r.hidden.val
  refine ⟨b, ?_⟩
  have hrun : policy.Rule.is_hidden_loop ⟨r.hidden.val⟩ k = .ok b := by
    unfold policy.Rule.is_hidden_loop; exact run.iterate_eq bound
  simp [policy.Rule.is_hidden, alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, hrun]

private theorem pattern_covered_by_total (pat : domain.Pattern) (scope : name.Name)
    (hr : domain.Pattern.reaches pat scope = .ok true) :
    ∃ b, domain.Pattern.covered_by pat scope = .ok b := by
  have hlen : scope.segments.val.length ≤ pat.atoms.val.length := by
    by_cases h : scope.segments.val.length ≤ pat.atoms.val.length
    · exact h
    · have hlt : pat.atoms.len < Slice.len scope.segments := Nat.lt_of_not_ge h
      have : domain.Pattern.reaches pat scope = .ok false := by
        unfold domain.Pattern.reaches
        simp only [name.Name.impl.segments, alloc.vec.Vec.deref, bind_ok, hlt, ite_true]
      rw [this] at hr; cases hr
  have hruns : ∀ (k : Nat) (i : Std.Usize),
      scope.segments.val.length - i.val = k →
      ∃ n b, n ≤ k + 1 ∧
        Runs (fun j => domain.Pattern.covered_by_loop.body pat scope j) i n (.ok b) := by
    intro k
    induction k with
    | zero =>
      intro i hk
      have hnot : ¬ i < Slice.len (alloc.vec.Vec.deref scope.segments) := by
        show ¬ i.val < scope.segments.val.length; omega
      refine ⟨1, true, Nat.le_refl _, .done ?_⟩
      rw [domain.Pattern.covered_by_loop.body]
      simp only [name.Name.impl.segments, bind_ok, hnot, ite_false]
    | succ k' ih =>
      intro i hk
      have hltS : i.val < scope.segments.val.length := by omega
      have hltS' : i < Slice.len (alloc.vec.Vec.deref scope.segments) := hltS
      have hltP : i.val < pat.atoms.val.length := by omega
      have hiP := vec_index_usize_eq_ok pat.atoms i hltP
      cases ha : pat.atoms.val[i.val] with
      | Id _ =>
        refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
        rw [domain.Pattern.covered_by_loop.body]
        simp only [name.Name.impl.segments, bind_ok, hltS', ite_true, hiP, ha]
      | Literal _ =>
        have hfit1 : i.val + 1 < UScalarTy.Usize.size := by have := scope.segments.bound; omega
        let next : Std.Usize := ⟨i.val + 1, hfit1⟩
        have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt i _ hfit1
        obtain ⟨n, b, bound, run⟩ := ih next (by dsimp [next]; omega)
        refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
        rw [domain.Pattern.covered_by_loop.body]
        simp only [name.Name.impl.segments, bind_ok, hltS', ite_true, hiP, ha, hadd]
  obtain ⟨n, b, bound, run⟩ := hruns scope.segments.val.length ⟨0, by decide⟩ (by simp)
  have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := scope.segments.bound; omega
  refine ⟨b, ?_⟩
  unfold domain.Pattern.covered_by
  simp only [hr, ite_true, bind_ok]
  exact run.iterate_eq hsteps

private theorem pattern_covered_by_any_total (pat : domain.Pattern) (scope : name.Name) :
    ∃ b, domain.Pattern.covered_by pat scope = .ok b := by
  obtain ⟨r, hr, _⟩ := Hierarchy.pattern_reaches pat scope
  cases r with
  | false =>
    exact ⟨false, by unfold domain.Pattern.covered_by; simp only [hr, Bool.false_eq_true, ite_false, bind_ok]⟩
  | true => exact pattern_covered_by_total pat scope hr

private theorem pattern_overlaps_total (left right : domain.Pattern) :
    ∃ b, domain.Pattern.overlaps left right = .ok b := by
  unfold domain.Pattern.overlaps
  by_cases hlen : left.atoms.val.length = right.atoms.val.length
  · have hruns : ∀ (xs : List domain.Atom) (i : Std.Usize),
        i.val + xs.length = right.atoms.val.length →
        ∃ n b, n ≤ xs.length + 1 ∧
          Runs (fun s : core.slice.iter.Iter domain.Atom × Std.Usize =>
            domain.Pattern.overlaps_loop.body right.atoms s.1 s.2) (⟨xs⟩, i) n (.ok b) := by
      intro xs
      induction xs with
      | nil =>
        intro i _
        exact ⟨1, true, Nat.le_refl _,
          .done (by simp [domain.Pattern.overlaps_loop.body, IteratorSliceIter.next_nil])⟩
      | cons atom rest ih =>
        intro i hfit
        have hlt : i.val < right.atoms.val.length := by simp at hfit; omega
        have hi := vec_index_usize_eq_ok right.atoms i hlt
        have hfit1 : i.val + 1 < UScalarTy.Usize.size := by have := right.atoms.bound; omega
        let next : Std.Usize := ⟨i.val + 1, hfit1⟩
        have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt i _ hfit1
        cases atom with
        | Id _ =>
          obtain ⟨n, b, bound, run⟩ := ih next (by dsimp [next]; simp at hfit; omega)
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [domain.Pattern.overlaps_loop.body, IteratorSliceIter.next_cons, hi, hadd]) run⟩
        | Literal a1 =>
          cases ha : right.atoms.val[i.val] with
          | Id _ =>
            obtain ⟨n, b, bound, run⟩ := ih next (by dsimp [next]; simp at hfit; omega)
            refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
            rw [domain.Pattern.overlaps_loop.body]
            simp only [IteratorSliceIter.next_cons, hi, ha, hadd, bind_ok]
          | Literal b1 =>
            by_cases heq : a1 = b1
            · obtain ⟨n, b, bound, run⟩ := ih next (by dsimp [next]; simp at hfit; omega)
              refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
              rw [domain.Pattern.overlaps_loop.body]
              simp only [IteratorSliceIter.next_cons, hi, ha, textNe_eq_ok, heq,
                ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, hadd, bind_ok]
            · refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
              rw [domain.Pattern.overlaps_loop.body]
              simp only [IteratorSliceIter.next_cons, hi, ha, textNe_eq_ok, heq,
                ne_eq, not_false_eq_true, decide_true, ite_true, bind_ok]
    obtain ⟨n, b, bound, run⟩ := hruns left.atoms.val ⟨0, by decide⟩ (by simp [hlen])
    have hlen_eq : alloc.vec.Vec.len left.atoms = alloc.vec.Vec.len right.atoms := by
      cases hL : alloc.vec.Vec.len left.atoms
      cases hR : alloc.vec.Vec.len right.atoms
      have : left.atoms.val.length = right.atoms.val.length := hlen
      change (⟨left.atoms.val.length, left.atoms.bound⟩ : Std.Usize) = _ at hL
      change (⟨right.atoms.val.length, right.atoms.bound⟩ : Std.Usize) = _ at hR
      cases hL; cases hR; congr
    have hrun : domain.Pattern.overlaps_loop ⟨left.atoms.val⟩ right.atoms ⟨0, by decide⟩ = .ok b := by
      unfold domain.Pattern.overlaps_loop; exact run.iterate_eq bound
    refine ⟨b, ?_⟩
    simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ite_false,
      alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, bind_ok, hrun]
  · have hne_len : alloc.vec.Vec.len left.atoms ≠ alloc.vec.Vec.len right.atoms :=
      fun h => hlen (congrArg UScalar.val h)
    exact ⟨false, by simp [hne_len]⟩

private theorem campaign_forbid_covers_total (rules : Slice policy.Rule) (key : name.Text)
    (pattern : domain.Pattern) (errors : policy.ErrorPolicy) :
    ∃ b, server.campaign_forbid_covers rules key pattern errors = .ok b := by
  have heffect_eq : ∀ a b : policy.Effect,
      policy.Effect.Insts.CoreCmpPartialEqEffect.eq a b = .ok (match a, b with
        | .Permit, .Permit => true | .Forbid, .Forbid => true | _, _ => false) := by
    intro a b; cases a <;> cases b <;> rfl
  have herr_eq : ∀ a b : policy.ErrorPolicy,
      policy.ErrorPolicy.Insts.CoreCmpPartialEqErrorPolicy.eq a b = .ok (match a, b with
        | .FailClosed, .FailClosed => true | .SkipErrors, .SkipErrors => true | _, _ => false) := by
    intro a b; cases a <;> cases b <;> rfl
  have hruns : ∀ (rs : List policy.Rule),
      ∃ n b, n ≤ rs.length + 1 ∧
        Runs (fun it => server.campaign_forbid_covers_loop.body key pattern errors it)
          ⟨rs⟩ n (.ok b) := by
    intro rs
    induction rs with
    | nil =>
      exact ⟨1, false, Nat.le_refl _,
        .done (by simp [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_nil])⟩
    | cons r rest ih =>
      have hsel := Decision.ruleLaws.selects r key
      by_cases hk : key ∈ r.keys.val
      · have hselT : policy.Rule.selects r key = .ok true := by simpa [hk] using hsel
        cases hre : r.effect with
        | Permit =>
          obtain ⟨n, b, bound, run⟩ := ih
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_cons,
              hselT, hre, heffect_eq]) run⟩
        | Forbid =>
          obtain ⟨hid, hhid⟩ := rule_is_hidden_total r key
          cases hid with
          | true =>
            obtain ⟨n, b, bound, run⟩ := ih
            exact ⟨n + 1, b, Nat.succ_le_succ bound,
              .cont (by simp [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_cons,
                hselT, hre, heffect_eq, hhid]) run⟩
          | false =>
            cases hp : r.predicate with
            | some _ =>
              obtain ⟨n, b, bound, run⟩ := ih
              exact ⟨n + 1, b, Nat.succ_le_succ bound,
                .cont (by simp [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_cons,
                  hselT, hre, heffect_eq, hhid, hp, core.option.Option.is_none]) run⟩
            | none =>
              obtain ⟨cb, hcb⟩ := pattern_covered_by_any_total pattern r.scope
              cases hme : r.may_error with
              | false =>
                cases cb with
                | true =>
                  exact ⟨1, true, Nat.succ_le_succ (Nat.zero_le _),
                    .done (by simp [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_cons,
                      hselT, hre, heffect_eq, hhid, hp, core.option.Option.is_none, hme, hcb])⟩
                | false =>
                  obtain ⟨n, b, bound, run⟩ := ih
                  exact ⟨n + 1, b, Nat.succ_le_succ bound,
                    .cont (by simp [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_cons,
                      hselT, hre, heffect_eq, hhid, hp, core.option.Option.is_none, hme, hcb]) run⟩
              | true =>
                by_cases he : errors = .SkipErrors
                · obtain ⟨n, b, bound, run⟩ := ih
                  exact ⟨n + 1, b, Nat.succ_le_succ bound,
                    .cont (by simp [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_cons,
                      hselT, hre, heffect_eq, hhid, hp, core.option.Option.is_none, hme, he, herr_eq]) run⟩
                · have hfc : errors = .FailClosed := by cases errors <;> simp_all
                  cases cb with
                  | true =>
                    exact ⟨1, true, Nat.succ_le_succ (Nat.zero_le _),
                      .done (by simp [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_cons,
                        hselT, hre, heffect_eq, hhid, hp, core.option.Option.is_none, hme, hfc, herr_eq, hcb])⟩
                  | false =>
                    obtain ⟨n, b, bound, run⟩ := ih
                    exact ⟨n + 1, b, Nat.succ_le_succ bound,
                      .cont (by simp [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_cons,
                        hselT, hre, heffect_eq, hhid, hp, core.option.Option.is_none, hme, hfc, herr_eq, hcb]) run⟩
      · have hselF : policy.Rule.selects r key = .ok false := by simpa [hk] using hsel
        obtain ⟨n, b, bound, run⟩ := ih
        exact ⟨n + 1, b, Nat.succ_le_succ bound,
          .cont (by simp [server.campaign_forbid_covers_loop.body, IteratorSliceIter.next_cons,
            hselF]) run⟩
  obtain ⟨n, b, bound, run⟩ := hruns rules.val
  refine ⟨b, ?_⟩
  have hrun : server.campaign_forbid_covers_loop ⟨rules.val⟩ key pattern errors = .ok b := by
    unfold server.campaign_forbid_covers_loop; exact run.iterate_eq bound
  simpa [server.campaign_forbid_covers, core.slice.iter.iter_eq_ok] using hrun

private theorem holds_everywhere_total (rules : Slice policy.Rule)
    (boundaries : Slice store.Boundary) (key : name.Text) (candidates : Slice domain.Pattern) :
    ∃ b, server.holds_everywhere rules boundaries key candidates = .ok b := by
  have hruns : ∀ (ps : List domain.Pattern),
      ∃ n b, n ≤ ps.length + 1 ∧
        Runs (fun it => server.holds_everywhere_loop.body rules boundaries key candidates it)
          ⟨ps⟩ n (.ok b) := by
    intro ps
    induction ps with
    | nil =>
      exact ⟨1, !(candidates.val.isEmpty), Nat.le_refl _,
        .done (by cases hc : candidates.val <;> simp [server.holds_everywhere_loop.body,
          IteratorSliceIter.next_nil, core.slice.Slice.is_empty, hc])⟩
    | cons rng rest ih =>
      obtain ⟨u, hu⟩ := universal_total rules key rng
      cases u with
      | false =>
        exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
          .done (by simp [server.holds_everywhere_loop.body, IteratorSliceIter.next_cons, hu])⟩
      | true =>
        obtain ⟨pv, hpv⟩ := private_below_total boundaries key rng
        cases pv with
        | true =>
          exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
            .done (by simp [server.holds_everywhere_loop.body, IteratorSliceIter.next_cons, hu, hpv])⟩
        | false =>
          obtain ⟨n, b, bound, run⟩ := ih
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [server.holds_everywhere_loop.body, IteratorSliceIter.next_cons, hu, hpv]) run⟩
  obtain ⟨n, b, bound, run⟩ := hruns candidates.val
  refine ⟨b, ?_⟩
  have hrun : server.holds_everywhere_loop ⟨candidates.val⟩ rules boundaries key candidates = .ok b := by
    unfold server.holds_everywhere_loop; exact run.iterate_eq bound
  simpa [server.holds_everywhere, core.slice.iter.iter_eq_ok] using hrun

private theorem denied_everywhere_total (rules : Slice policy.Rule) (key : name.Text)
    (candidates : Slice domain.Pattern) (errors : policy.ErrorPolicy) :
    ∃ b, server.denied_everywhere rules key candidates errors = .ok b := by
  have hruns : ∀ (ps : List domain.Pattern),
      ∃ n b, n ≤ ps.length + 1 ∧
        Runs (fun it => server.denied_everywhere_loop.body rules key candidates errors it)
          ⟨ps⟩ n (.ok b) := by
    intro ps
    induction ps with
    | nil =>
      exact ⟨1, !(candidates.val.isEmpty), Nat.le_refl _,
        .done (by cases hc : candidates.val <;> simp [server.denied_everywhere_loop.body,
          IteratorSliceIter.next_nil, core.slice.Slice.is_empty, hc])⟩
    | cons rng rest ih =>
      obtain ⟨fc, hfc⟩ := campaign_forbid_covers_total rules key rng errors
      cases fc with
      | false =>
        exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
          .done (by simp [server.denied_everywhere_loop.body, IteratorSliceIter.next_cons, hfc])⟩
      | true =>
        obtain ⟨n, b, bound, run⟩ := ih
        exact ⟨n + 1, b, Nat.succ_le_succ bound,
          .cont (by simp [server.denied_everywhere_loop.body, IteratorSliceIter.next_cons, hfc]) run⟩
  obtain ⟨n, b, bound, run⟩ := hruns candidates.val
  refine ⟨b, ?_⟩
  have hrun : server.denied_everywhere_loop ⟨candidates.val⟩ rules key candidates errors = .ok b := by
    unfold server.denied_everywhere_loop; exact run.iterate_eq bound
  simpa [server.denied_everywhere, core.slice.iter.iter_eq_ok] using hrun

private theorem target_patterns_total (binding : descriptor.Binding) :
    ∃ v, descriptor.Binding.target_patterns binding = .ok v := by
  unfold descriptor.Binding.target_patterns
  cases ht : binding.target with
  | Root | Resource _ | Parent _ =>
    have hcopy : alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone binding.patterns =
        .ok binding.patterns := by
      apply alloc.vec.CloneVec.clone_eq_self_iff.mpr
      intro x _; exact patternClone_ok x
    exact ⟨binding.patterns, by simp [hcopy]⟩
  | ParentOf _ =>
    have hdup : ∀ (out : alloc.vec.Vec domain.Pattern) (parent : domain.Pattern),
        ∃ dup, descriptor.Binding.target_patterns_loop0_loop0 out parent ⟨0, by decide⟩ =
          .ok (parent, dup) := by
      intro out parent
      have hruns : ∀ (k : Nat) (j : Std.Usize),
          out.val.length - j.val = k →
          ∃ n dup, n ≤ k + 1 ∧
            Runs (fun j1 => descriptor.Binding.target_patterns_loop0_loop0.body out parent j1)
              j n (.ok (parent, dup)) := by
        intro k
        induction k with
        | zero =>
          intro j hk
          have hnot : ¬ j < alloc.vec.Vec.len out := by
            show ¬ j.val < out.val.length; omega
          exact ⟨1, false, Nat.le_refl _,
            .done (by simp [descriptor.Binding.target_patterns_loop0_loop0.body, hnot])⟩
        | succ k' ih =>
          intro j hk
          have hlt : j.val < out.val.length := by omega
          have hlt' : j < alloc.vec.Vec.len out := hlt
          have hj : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Pattern)
              out j = .ok out.val[j.val] :=
            vec_index_usize_eq_ok out j hlt
          have hfit1 : j.val + 1 < UScalarTy.Usize.size := by have := out.bound; omega
          let next : Std.Usize := ⟨j.val + 1, hfit1⟩
          have hadd : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt j _ hfit1
          have hstep0 :
              descriptor.Binding.target_patterns_loop0_loop0.body out parent j =
                (if alloc.vec.Vec.len out.val[j.val].atoms = alloc.vec.Vec.len parent.atoms then do
                  let b ← domain.Pattern.overlaps out.val[j.val] parent
                  if b = true then Result.ok (ControlFlow.done (parent, true))
                  else Result.ok (ControlFlow.cont next)
                else Result.ok (ControlFlow.cont next)) := by
            rw [descriptor.Binding.target_patterns_loop0_loop0.body]
            simp only [hlt', ite_true, hj, bind_ok, hadd]
          by_cases hlen : alloc.vec.Vec.len out.val[j.val].atoms = alloc.vec.Vec.len parent.atoms
          · obtain ⟨ov, hov⟩ := pattern_overlaps_total out.val[j.val] parent
            cases ov with
            | true =>
              exact ⟨1, true, Nat.succ_le_succ (Nat.zero_le _),
                .done (by rw [hstep0, if_pos hlen, hov]; simp only [ite_true, bind_ok])⟩
            | false =>
              obtain ⟨n, dup, bound, run⟩ := ih next (by dsimp [next]; omega)
              exact ⟨n + 1, dup, Nat.succ_le_succ bound,
                .cont (by rw [hstep0, if_pos hlen, hov]; simp only [Bool.false_eq_true, ite_false, bind_ok]) run⟩
          · obtain ⟨n, dup, bound, run⟩ := ih next (by dsimp [next]; omega)
            exact ⟨n + 1, dup, Nat.succ_le_succ bound,
              .cont (by rw [hstep0, if_neg hlen]) run⟩
      obtain ⟨n, dup, bound, run⟩ := hruns out.val.length ⟨0, by decide⟩ (by simp)
      have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
        show n ≤ UScalarTy.Usize.size - 0; have := out.bound; omega
      exact ⟨dup, by unfold descriptor.Binding.target_patterns_loop0_loop0; exact run.iterate_eq hsteps⟩
    have hruns : ∀ (k : Nat) (out : alloc.vec.Vec domain.Pattern) (i : Std.Usize),
        binding.patterns.val.length - i.val = k →
        out.val.length ≤ i.val →
        ∃ n res, n ≤ k + 1 ∧
          Runs (fun s : alloc.vec.Vec domain.Pattern × Std.Usize =>
            descriptor.Binding.target_patterns_loop0.body binding.patterns s.1 s.2)
            (out, i) n (.ok res) := by
      intro k
      induction k with
      | zero =>
        intro out i hk _
        have hnot : ¬ i < alloc.vec.Vec.len binding.patterns := by
          show ¬ i.val < binding.patterns.val.length; omega
        exact ⟨1, out, Nat.le_refl _,
          .done (by simp [descriptor.Binding.target_patterns_loop0.body, hnot])⟩
      | succ k' ih =>
        intro out i hk hle
        have hlt : i.val < binding.patterns.val.length := by omega
        have hlt' : i < alloc.vec.Vec.len binding.patterns := hlt
        have hi : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Pattern)
            binding.patterns i = .ok binding.patterns.val[i.val] :=
          vec_index_usize_eq_ok binding.patterns i hlt
        obtain ⟨parent, hparent⟩ := pattern_parent_total binding.patterns.val[i.val]
        obtain ⟨dup, hdup1⟩ := hdup out parent
        have hfit1 : i.val + 1 < UScalarTy.Usize.size := by have := binding.patterns.bound; omega
        let next : Std.Usize := ⟨i.val + 1, hfit1⟩
        have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt i _ hfit1
        have hstep1 :
            descriptor.Binding.target_patterns_loop0.body binding.patterns out i =
              (if dup = true then Result.ok (ControlFlow.cont (out, next))
               else do let out1 ← alloc.vec.Vec.push out parent; Result.ok (ControlFlow.cont (out1, next))) := by
          rw [descriptor.Binding.target_patterns_loop0.body]
          simp only [hlt', ite_true, hi, bind_ok, hparent, hdup1, hadd]
        cases dup with
        | true =>
          obtain ⟨n, res, bound, run⟩ := ih out next (by dsimp [next]; omega) (by dsimp [next]; omega)
          exact ⟨n + 1, res, Nat.succ_le_succ bound, .cont (by rw [hstep1, if_pos rfl]) run⟩
        | false =>
          have hpush_lt : out.val.length + 1 < UScalarTy.Usize.size := by
            have := binding.patterns.bound; omega
          let out' : alloc.vec.Vec domain.Pattern :=
            ⟨out.val ++ [parent], by rw [List.length_append]; simp; omega⟩
          have hpush : alloc.vec.Vec.push out parent = .ok out' := by
            rw [alloc.vec.Vec.push_eq_ok_iff]
          obtain ⟨n, res, bound, run⟩ := ih out' next (by dsimp [next]; omega)
            (by dsimp [out', next]; rw [List.length_append]; simp; omega)
          exact ⟨n + 1, res, Nat.succ_le_succ bound,
            .cont (by rw [hstep1, if_neg Bool.false_ne_true]; simp only [hpush, bind_ok]) run⟩
    obtain ⟨n, res, bound, run⟩ := hruns binding.patterns.val.length (alloc.vec.Vec.new domain.Pattern)
      ⟨0, by decide⟩ (by simp) (by simp [alloc.vec.Vec.new])
    have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      show n ≤ UScalarTy.Usize.size - 0; have := binding.patterns.bound; omega
    exact ⟨res, by
      simp only [ite_true, bind_ok]
      unfold descriptor.Binding.target_patterns_loop0
      exact run.iterate_eq hsteps⟩

private theorem binds_range_total (binding : descriptor.Binding) (site : domain.Pattern) :
    ∃ b, server.binds_range binding site = .ok b := by
  obtain ⟨v, hv⟩ := target_patterns_total binding
  have hruns : ∀ (ps : List domain.Pattern),
      ∃ n b, n ≤ ps.length + 1 ∧
        Runs (fun it => server.binds_range_loop.body binding site it) ⟨ps⟩ n (.ok b) := by
    intro ps
    induction ps with
    | nil =>
      refine ⟨1, (match binding.target with | .Root => true | _ => false), Nat.le_refl _, .done ?_⟩
      cases ht : binding.target <;> simp [server.binds_range_loop.body,
        IteratorSliceIter.next_nil, descriptor.Target.is_root, ht]
    | cons p rest ih =>
      obtain ⟨ov, hov⟩ := pattern_overlaps_total p site
      cases ov with
      | true =>
        exact ⟨1, true, Nat.succ_le_succ (Nat.zero_le _),
          .done (by simp [server.binds_range_loop.body, IteratorSliceIter.next_cons, hov])⟩
      | false =>
        obtain ⟨n, b, bound, run⟩ := ih
        exact ⟨n + 1, b, Nat.succ_le_succ bound,
          .cont (by simp [server.binds_range_loop.body, IteratorSliceIter.next_cons, hov]) run⟩
  obtain ⟨n, b, bound, run⟩ := hruns v.val
  refine ⟨b, ?_⟩
  have hrun : server.binds_range_loop ⟨v.val⟩ binding site = .ok b := by
    unfold server.binds_range_loop; exact run.iterate_eq bound
  simp [server.binds_range, hv, alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, hrun]

private theorem observes_range_total (method : descriptor.Method) (rng : domain.Pattern)
    (rules : Slice policy.Rule) (boundaries : Slice store.Boundary) :
    ∃ b, server.observes_range method rng rules boundaries = .ok b := by
  have hruns : ∀ (rs : List descriptor.Requirement) (proved : Bool),
      ∃ n b, n ≤ rs.length + 1 ∧
        Runs (fun s : core.slice.iter.Iter descriptor.Requirement × Bool =>
          server.observes_range_loop.body rng rules boundaries s.1 s.2) (⟨rs⟩, proved) n (.ok b) := by
    intro rs
    induction rs with
    | nil =>
      intro proved
      exact ⟨1, proved, Nat.le_refl _,
        .done (by simp [server.observes_range_loop.body, IteratorSliceIter.next_nil])⟩
    | cons req rest ih =>
      intro proved
      cases hc : req.condition with
      | some _ =>
        obtain ⟨n, b, bound, run⟩ := ih proved
        exact ⟨n + 1, b, Nat.succ_le_succ bound,
          .cont (by simp [server.observes_range_loop.body, IteratorSliceIter.next_cons,
            hc, core.option.Option.is_some]) run⟩
      | none =>
        have hbody : ∃ site,
            server.observes_range_loop.body rng rules boundaries ⟨req :: rest⟩ proved =
              (do
                let b1' ← server.binds_range req.binding site
                if b1' = true then do
                  let b2 ← server.universal rules req.permission.key site
                  if b2 = true then do
                    let b3 ← policy.expand.private_below boundaries req.permission.key site
                    if b3 = true then Result.ok (ControlFlow.done false)
                    else Result.ok (ControlFlow.cont (⟨rest⟩, true))
                  else Result.ok (ControlFlow.done false)
                else Result.ok (ControlFlow.done false)) := by
          rcases req with ⟨perm, bnd, cond⟩
          have hcond_none : cond = none := hc
          subst hcond_none
          rcases bnd with ⟨targ, pats, per_item, is_opt⟩
          cases targ with
          | Root =>
            exact ⟨{ atoms := alloc.vec.Vec.new domain.Atom },
              by simp [server.observes_range_loop.body, IteratorSliceIter.next_cons,
                core.option.Option.is_some]⟩
          | Resource _ =>
            exact ⟨rng,
              by simp [server.observes_range_loop.body, IteratorSliceIter.next_cons,
                core.option.Option.is_some, patternClone_ok]⟩
          | Parent _ =>
            obtain ⟨q, hq⟩ := pattern_parent_total rng
            exact ⟨q,
              by simp [server.observes_range_loop.body, IteratorSliceIter.next_cons,
                core.option.Option.is_some, hq]⟩
          | ParentOf _ =>
            obtain ⟨q, hq⟩ := pattern_parent_total rng
            exact ⟨q,
              by simp [server.observes_range_loop.body, IteratorSliceIter.next_cons,
                core.option.Option.is_some, hq]⟩
        obtain ⟨site, hbody⟩ := hbody
        obtain ⟨b1, hb1⟩ := binds_range_total req.binding site
        cases b1 with
        | false =>
          refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
          rw [hbody]; simp only [hb1, Bool.false_eq_true, ite_false, bind_ok]
        | true =>
          obtain ⟨b2, hb2⟩ := universal_total rules req.permission.key site
          cases b2 with
          | false =>
            refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
            rw [hbody]; simp only [hb1, ite_true, hb2, Bool.false_eq_true, ite_false, bind_ok]
          | true =>
            obtain ⟨b3, hb3⟩ := private_below_total boundaries req.permission.key site
            cases b3 with
            | true =>
              refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
              rw [hbody]; simp only [hb1, ite_true, hb2, hb3, bind_ok]
            | false =>
              obtain ⟨n, b, bound, run⟩ := ih true
              refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
              rw [hbody]; simp only [hb1, ite_true, hb2, hb3, Bool.false_eq_true, ite_false, bind_ok]
  obtain ⟨n, b, bound, run⟩ := hruns method.requirements.val false
  refine ⟨b, ?_⟩
  have hrun : server.observes_range_loop ⟨method.requirements.val⟩ rng rules boundaries false = .ok b := by
    unfold server.observes_range_loop; exact run.iterate_eq bound
  simp [server.observes_range, alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, hrun]

private theorem discloses_miss_total (catalog : descriptor.Catalog)
    (method : descriptor.Method) (check : request.Check)
    (rules : Slice policy.Rule) (boundaries : Slice store.Boundary)
    (errors : policy.ErrorPolicy) :
    ∃ b, server.discloses_miss catalog method check rules boundaries errors = .ok b := by
  have hranges : ∀ (pats : Slice domain.Pattern) (rng : domain.Pattern),
      ∃ b, server.overlaps_any pats rng = .ok b := by
    intro pats rng
    have hruns : ∀ (ps : List domain.Pattern),
        ∃ n b, n ≤ ps.length + 1 ∧
          Runs (fun it => server.overlaps_any_loop.body rng it) ⟨ps⟩ n (.ok b) := by
      intro ps
      induction ps with
      | nil =>
        exact ⟨1, false, Nat.le_refl _,
          .done (by simp [server.overlaps_any_loop.body, IteratorSliceIter.next_nil])⟩
      | cons p rest ih =>
        obtain ⟨ov, hov⟩ := pattern_overlaps_total p rng
        cases ov with
        | true =>
          exact ⟨1, true, Nat.succ_le_succ (Nat.zero_le _),
            .done (by simp [server.overlaps_any_loop.body, IteratorSliceIter.next_cons, hov, bind_ok])⟩
        | false =>
          obtain ⟨n, b, bound, run⟩ := ih
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [server.overlaps_any_loop.body, IteratorSliceIter.next_cons, hov, bind_ok]) run⟩
    obtain ⟨n, b, bound, run⟩ := hruns pats.val
    refine ⟨b, ?_⟩
    have hrun : server.overlaps_any_loop ⟨pats.val⟩ rng = .ok b := by
      unfold server.overlaps_any_loop; exact run.iterate_eq bound
    simpa [server.overlaps_any, core.slice.iter.iter_eq_ok] using hrun
  have hreads : ∀ (m : descriptor.Method) (rng : domain.Pattern),
      ∃ b, server.reads_range catalog m rng = .ok b := by
    intro m rng
    unfold server.reads_range
    cases m.address with
    | none => exact ⟨false, rfl⟩
    | some addr =>
      have hruns : ∀ (rs : List descriptor.Resource),
          ∃ n b, n ≤ rs.length + 1 ∧
            Runs (fun it => server.reads_range_loop.body rng addr it) ⟨rs⟩ n (.ok b) := by
        intro rs
        induction rs with
        | nil =>
          exact ⟨1, false, Nat.le_refl _,
            .done (by simp [server.reads_range_loop.body, IteratorSliceIter.next_nil])⟩
        | cons r rest ih =>
          by_cases hty : r.resource_type = addr.resource_type
          · obtain ⟨ov, hov⟩ := hranges (alloc.vec.Vec.deref r.patterns) rng
            cases ov with
            | true =>
              refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
              rw [server.reads_range_loop.body]
              simp only [IteratorSliceIter.next_cons, hty, textEq_of_eq rfl, ite_true, bind_ok]
              rw [hov]; rfl
            | false =>
              refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
              rw [server.reads_range_loop.body]
              simp only [IteratorSliceIter.next_cons, hty, textEq_of_eq rfl, ite_true, bind_ok]
              rw [hov]; rfl
          · have hne : name.Text.Insts.CoreCmpPartialEqText.eq r.resource_type addr.resource_type = .ok false :=
              textEq_of_ne hty
            obtain ⟨n, b, bound, run⟩ := ih
            exact ⟨n + 1, b, Nat.succ_le_succ bound,
              .cont (by simp [server.reads_range_loop.body, IteratorSliceIter.next_cons, hne]) run⟩
      obtain ⟨n, b, bound, run⟩ := hruns catalog.resources.val
      refine ⟨b, ?_⟩
      have hrun : server.reads_range_loop ⟨catalog.resources.val⟩ rng addr = .ok b := by
        unfold server.reads_range_loop; exact run.iterate_eq bound
      simp only [alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, bind_ok, hrun]
  have hobs_range : ∀ (rng : domain.Pattern),
      ∃ b, server.range_observable catalog rng rules boundaries = .ok b := by
    intro rng
    have hruns : ∀ (ms : List descriptor.Method),
        ∃ n b, n ≤ ms.length + 1 ∧
          Runs (fun it => server.range_observable_loop.body catalog rng rules boundaries it)
            ⟨ms⟩ n (.ok b) := by
      intro ms
      induction ms with
      | nil =>
        exact ⟨1, false, Nat.le_refl _,
          .done (by simp [server.range_observable_loop.body, IteratorSliceIter.next_nil])⟩
      | cons m rest ih =>
        have hstep_std : ∀ (s : descriptor.Standard),
            ∃ b, descriptor.Method.is_standard m s = .ok b := by
          intro s
          unfold descriptor.Method.is_standard
          cases m.address with
          | none => exact ⟨false, rfl⟩
          | some a =>
            cases a.operation <;> cases s <;> exact ⟨_, rfl⟩
        obtain ⟨bG, hbG⟩ := hstep_std .Get
        have hcheck : ∃ b, (do
            let b1 ← server.reads_range catalog m rng
            if b1 then server.observes_range m rng rules boundaries else Result.ok false) = .ok b := by
          obtain ⟨b1, hb1⟩ := hreads m rng
          cases b1 with
          | false => exact ⟨false, by simp [hb1]⟩
          | true =>
            obtain ⟨b2, hb2⟩ := observes_range_total m rng rules boundaries
            exact ⟨b2, by simp [hb1, hb2]⟩
        obtain ⟨bc, hbc⟩ := hcheck
        cases bG with
        | true =>
          cases bc with
          | true =>
            refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
            rw [server.range_observable_loop.body]
            simp only [IteratorSliceIter.next_cons, bind_ok, hbG, ite_true]
            obtain ⟨b1, hb1⟩ := hreads m rng
            cases b1 with
            | false => simp [hb1] at hbc
            | true =>
              obtain ⟨b2, hb2⟩ := observes_range_total m rng rules boundaries
              simp [hb1, hb2] at hbc ⊢; exact hbc
          | false =>
            obtain ⟨n, b, bound, run⟩ := ih
            refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
            rw [server.range_observable_loop.body]
            simp only [IteratorSliceIter.next_cons, bind_ok, hbG, ite_true]
            obtain ⟨b1, hb1⟩ := hreads m rng
            cases b1 with
            | false => simp [hb1]
            | true =>
              obtain ⟨b2, hb2⟩ := observes_range_total m rng rules boundaries
              simp [hb1, hb2] at hbc ⊢; exact hbc
        | false =>
          obtain ⟨bL, hbL⟩ := hstep_std .List
          cases bL with
          | false =>
            obtain ⟨n, b, bound, run⟩ := ih
            exact ⟨n + 1, b, Nat.succ_le_succ bound,
              .cont (by simp [server.range_observable_loop.body, IteratorSliceIter.next_cons, hbG, hbL]) run⟩
          | true =>
            cases bc with
            | true =>
              refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
              rw [server.range_observable_loop.body]
              simp only [IteratorSliceIter.next_cons, bind_ok, hbG, Bool.false_eq_true, ite_false, hbL, ite_true]
              obtain ⟨b1, hb1⟩ := hreads m rng
              cases b1 with
              | false => simp [hb1] at hbc
              | true =>
                obtain ⟨b2, hb2⟩ := observes_range_total m rng rules boundaries
                simp [hb1, hb2] at hbc ⊢; exact hbc
            | false =>
              obtain ⟨n, b, bound, run⟩ := ih
              refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
              rw [server.range_observable_loop.body]
              simp only [IteratorSliceIter.next_cons, bind_ok, hbG, Bool.false_eq_true, ite_false, hbL, ite_true]
              obtain ⟨b1, hb1⟩ := hreads m rng
              cases b1 with
              | false => simp [hb1]
              | true =>
                obtain ⟨b2, hb2⟩ := observes_range_total m rng rules boundaries
                simp [hb1, hb2] at hbc ⊢; exact hbc
    obtain ⟨n, b, bound, run⟩ := hruns catalog.methods.val
    refine ⟨b, ?_⟩
    have hrun : server.range_observable_loop ⟨catalog.methods.val⟩ catalog rng rules boundaries = .ok b := by
      unfold server.range_observable_loop; exact run.iterate_eq bound
    simp [server.range_observable, descriptor.Catalog.impl.methods, alloc.vec.Vec.deref,
      core.slice.iter.iter_eq_ok, hrun]
  have hall_obs : ∀ (cands : Slice domain.Pattern),
      ∃ b, server.all_observable catalog cands rules boundaries = .ok b := by
    intro cands
    have hruns : ∀ (ps : List domain.Pattern),
        ∃ n b, n ≤ ps.length + 1 ∧
          Runs (fun it => server.all_observable_loop.body catalog cands rules boundaries it)
            ⟨ps⟩ n (.ok b) := by
      intro ps
      induction ps with
      | nil =>
        exact ⟨1, !(cands.val.isEmpty), Nat.le_refl _,
          .done (by cases hc : cands.val <;> simp [server.all_observable_loop.body,
            IteratorSliceIter.next_nil, core.slice.Slice.is_empty, hc])⟩
      | cons p rest ih =>
        cases he : p.atoms.val with
        | nil =>
          obtain ⟨n, b, bound, run⟩ := ih
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [server.all_observable_loop.body, IteratorSliceIter.next_cons,
              alloc.vec.Vec.is_empty, he]) run⟩
        | cons _ _ =>
          obtain ⟨ro, hro⟩ := hobs_range p
          cases ro with
          | false =>
            exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
              .done (by simp [server.all_observable_loop.body, IteratorSliceIter.next_cons,
                alloc.vec.Vec.is_empty, he, hro])⟩
          | true =>
            obtain ⟨n, b, bound, run⟩ := ih
            exact ⟨n + 1, b, Nat.succ_le_succ bound,
              .cont (by simp [server.all_observable_loop.body, IteratorSliceIter.next_cons,
                alloc.vec.Vec.is_empty, he, hro]) run⟩
    obtain ⟨n, b, bound, run⟩ := hruns cands.val
    refine ⟨b, ?_⟩
    have hrun : server.all_observable_loop ⟨cands.val⟩ catalog cands rules boundaries = .ok b := by
      unfold server.all_observable_loop; exact run.iterate_eq bound
    simpa [server.all_observable, core.slice.iter.iter_eq_ok] using hrun
  unfold server.discloses_miss
  cases ha : check.address with
  | Unbound | Concrete _ | Wildcard _ =>
    obtain ⟨bw, hbw⟩ := is_withheld_total method check boundaries
    cases bw with
    | true => exact ⟨false, by simp [hbw]⟩
    | false =>
      obtain ⟨p, hp, _⟩ := method_check_preview_exact method check rules errors
      cases p <;> simp [hbw, hp]
  | Missing ranges =>
    obtain ⟨de, hde⟩ := denied_everywhere_total rules check.permission.key (alloc.vec.Vec.deref ranges) errors
    rw [alloc.vec.Vec.deref] at hde
    cases de with
    | true => exact ⟨false, by simp [hde]⟩
    | false =>
      obtain ⟨he, hhe⟩ := holds_everywhere_total rules boundaries check.permission.key (alloc.vec.Vec.deref ranges)
      rw [alloc.vec.Vec.deref] at hhe
      cases he with
      | true => exact ⟨true, by simp [hde, hhe]⟩
      | false =>
        obtain ⟨ao, hao⟩ := hall_obs (alloc.vec.Vec.deref ranges)
        rw [alloc.vec.Vec.deref] at hao
        exact ⟨ao, by simp [hde, hhe, hao]⟩

private theorem miss_denial_total (catalog : descriptor.Catalog)
    (method : descriptor.Method) (checks : Slice request.Check)
    (rules : Slice policy.Rule) (boundaries : Slice store.Boundary)
    (errors : policy.ErrorPolicy) (domain1 : name.Text)
    (hden : ∀ c ∈ checks.val, ∃ st, server.check_denial domain1 c = .ok st) :
    ∃ out, server.miss_denial catalog method checks rules boundaries errors domain1 = .ok out := by
  have hruns : ∀ (cs : List request.Check),
      (∀ c ∈ cs, ∃ st, server.check_denial domain1 c = .ok st) →
      ∃ n out, n ≤ cs.length + 1 ∧
        Runs (fun it => server.miss_denial_loop.body catalog method rules boundaries errors domain1 it)
          ⟨cs⟩ n (.ok out) := by
    intro cs
    induction cs with
    | nil =>
      intro _
      exact ⟨1, none, Nat.le_refl _,
        .done (by simp [server.miss_denial_loop.body, IteratorSliceIter.next_nil])⟩
    | cons c rest ih =>
      intro hcs
      obtain ⟨d, hd⟩ := discloses_miss_total catalog method c rules boundaries errors
      cases d with
      | true =>
        obtain ⟨n, out, bound, run⟩ := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
        exact ⟨n + 1, out, Nat.succ_le_succ bound,
          .cont (by simp [server.miss_denial_loop.body, IteratorSliceIter.next_cons, hd]) run⟩
      | false =>
        obtain ⟨st, hst⟩ := hcs c List.mem_cons_self
        exact ⟨1, some st, Nat.succ_le_succ (Nat.zero_le _),
          .done (by simp [server.miss_denial_loop.body, IteratorSliceIter.next_cons, hd, hst])⟩
  obtain ⟨n, out, bound, run⟩ := hruns checks.val hden
  refine ⟨out, ?_⟩
  have hrun : server.miss_denial_loop ⟨checks.val⟩ catalog method rules boundaries errors domain1 = .ok out := by
    unfold server.miss_denial_loop; exact run.iterate_eq bound
  simpa [server.miss_denial, core.slice.iter.iter_eq_ok] using hrun

private theorem item_denial_total (method : descriptor.Method) (item : request.Item)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (boundaries : Slice store.Boundary) (errors : policy.ErrorPolicy)
    (domain1 : name.Text)
    (hden : ∀ c ∈ item.checks.val, ∃ st, server.check_denial domain1 c = .ok st) :
    ∃ out, server.item_denial method item caller rules boundaries errors domain1 = .ok out := by
  have hperm : ∀ c ∈ item.checks.val, ∃ b, policy.Ceiling.permits caller.credential c.permission = .ok b :=
    fun c _ => permits_total caller.credential c.permission
  obtain ⟨o, ho⟩ := first_credential_denial_total (alloc.vec.Vec.deref item.checks) caller domain1 hden hperm
  rw [alloc.vec.Vec.deref] at ho
  cases o with
  | some st => exact ⟨some st, by simp [server.item_denial, ho]⟩
  | none =>
    obtain ⟨o1, ho1⟩ := first_bound_denial_total method (alloc.vec.Vec.deref item.checks)
      rules boundaries errors domain1 hden
    rw [alloc.vec.Vec.deref] at ho1
    cases o1 with
    | some st => exact ⟨some st, by simp [server.item_denial, ho, ho1]⟩
    | none =>
      obtain ⟨o2, ho2, hbound⟩ := pending_index_total method (alloc.vec.Vec.deref item.checks) rules errors
      rw [alloc.vec.Vec.deref] at ho2
      cases o2 with
      | none => exact ⟨none, by simp [server.item_denial, ho, ho1, ho2]⟩
      | some openIdx =>
        have hlt : openIdx.val < item.checks.val.length := hbound openIdx rfl
        have hidx : Slice.index_usize item.checks openIdx = .ok item.checks.val[openIdx.val] :=
          Slice.index_usize_of_lt item.checks openIdx hlt
        obtain ⟨st, hst⟩ := hden item.checks.val[openIdx.val] (List.getElem_mem hlt)
        exact ⟨some st, by simp [server.item_denial, ho, ho1, ho2, hidx, hst]⟩

private theorem item_status_total (catalog : descriptor.Catalog)
    (method : descriptor.Method) (region : Option domain.Pattern)
    (item : request.Item) (caller : server.Caller) (rules : Slice policy.Rule)
    (boundaries : Slice store.Boundary) (errors : policy.ErrorPolicy)
    (domain1 key : name.Text) (hkey : KeyStatusCap key)
    (hden : ∀ c ∈ item.checks.val, ∃ st, server.check_denial domain1 c = .ok st) :
    ∃ out, server.item_status catalog method region item caller rules boundaries errors domain1 key = .ok out := by
  have hperm : ∀ c ∈ item.checks.val, ∃ b, policy.Ceiling.permits caller.credential c.permission = .ok b :=
    fun c _ => permits_total caller.credential c.permission
  unfold server.item_status
  obtain ⟨hm, hhm, _⟩ := has_missing_exact (alloc.vec.Vec.deref item.checks)
  rw [alloc.vec.Vec.deref] at hhm
  cases hm with
  | true =>
    obtain ⟨o, ho⟩ := first_credential_denial_total (alloc.vec.Vec.deref item.checks) caller domain1 hden hperm
    rw [alloc.vec.Vec.deref] at ho
    cases o with
    | some st => exact ⟨some st, by simp [hhm, ho]⟩
    | none =>
      obtain ⟨o1, ho1⟩ := miss_denial_total catalog method (alloc.vec.Vec.deref item.checks)
        rules boundaries errors domain1 hden
      rw [alloc.vec.Vec.deref] at ho1
      cases o1 with
      | some st => exact ⟨some st, by simp [hhm, ho, ho1]⟩
      | none =>
        exact ⟨some (notFound domain1), by simp [hhm, ho, ho1, ServerHelpers.not_found_exact]⟩
  | false =>
    obtain ⟨o, ho⟩ := item_denial_total method item caller rules boundaries errors domain1 hden
    cases o with
    | some st => exact ⟨some st, by simp [hhm, ho]⟩
    | none =>
      obtain ⟨ub, hub, _⟩ := item_unbound_exact item
      cases ub with
      | true =>
        obtain ⟨mr, hmr⟩ := may_report_unbindable_total region item rules boundaries
        cases mr with
        | true =>
          exact ⟨some (invalidArgument domain1),
            by simp [hhm, ho, hub, hmr, ServerHelpers.invalid_argument_exact]⟩
        | false =>
          obtain ⟨st, hst⟩ := item_status_loop_total (alloc.vec.Vec.deref item.checks) domain1 key hkey hden
          exact ⟨some st, by
            simp [hhm, ho, hub, hmr, alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok] at hst ⊢
            simp [hst]⟩
      | false =>
        cases item.invalid with
        | true =>
          exact ⟨some (invalidArgument domain1),
            by simp [hhm, ho, hub, ServerHelpers.invalid_argument_exact]⟩
        | false =>
          exact ⟨none, by simp [hhm, ho, hub]⟩

private theorem batch_effects_total (method : descriptor.Method) (items : Slice request.Item) :
    ∃ effs, server.batch_effects method items = .ok effs := by
  have hruns : ∀ (xs : List request.Item) (acc : alloc.vec.Vec server.Effect),
      acc.val.length + xs.length < UScalarTy.Usize.size →
      ∃ n out, n ≤ xs.length + 1 ∧
        Runs (fun s : core.slice.iter.Iter request.Item × alloc.vec.Vec server.Effect =>
          server.batch_effects_loop.body method s.1 s.2) (⟨xs⟩, acc) n (.ok out) := by
    intro xs
    induction xs with
    | nil =>
      intro acc _
      exact ⟨1, acc, Nat.le_refl _,
        .done (by simp [server.batch_effects_loop.body, IteratorSliceIter.next_nil])⟩
    | cons item rest ih =>
      intro acc hfit
      obtain ⟨oe, hoe⟩ := item_effect_exact method item
      cases oe with
      | none =>
        obtain ⟨n, out, bound, run⟩ := ih acc (by simp at hfit; omega)
        exact ⟨n + 1, out, Nat.succ_le_succ bound,
          .cont (by simp [server.batch_effects_loop.body, IteratorSliceIter.next_cons, hoe]) run⟩
      | some eff =>
        have hpush_lt : acc.val.length + 1 < UScalarTy.Usize.size := by simp at hfit; omega
        let acc' : alloc.vec.Vec server.Effect :=
          ⟨acc.val ++ [eff], by rw [List.length_append]; simp; omega⟩
        have hpush : alloc.vec.Vec.push acc eff = .ok acc' := by
          rw [alloc.vec.Vec.push_eq_ok_iff]
        obtain ⟨n, out, bound, run⟩ := ih acc'
          (by dsimp [acc']; rw [List.length_append]; simp at hfit ⊢; omega)
        exact ⟨n + 1, out, Nat.succ_le_succ bound,
          .cont (by simp [server.batch_effects_loop.body, IteratorSliceIter.next_cons, hoe, hpush]) run⟩
  obtain ⟨n, out, bound, run⟩ := hruns items.val (alloc.vec.Vec.new server.Effect)
    (by simp [alloc.vec.Vec.new]; exact items.bound)
  refine ⟨out, ?_⟩
  have hrun : server.batch_effects_loop ⟨items.val⟩ method (alloc.vec.Vec.new server.Effect) = .ok out := by
    unfold server.batch_effects_loop; exact run.iterate_eq bound
  simpa [server.batch_effects, core.slice.iter.iter_eq_ok] using hrun

private theorem atomic_batch_outcome_total (method : descriptor.Method)
    (statuses : Slice (Option server.Status)) (plan : request.Plan)
    (domain1 key : name.Text) (hbatch : BatchDenialCap plan key) :
    ∃ out, server.atomic_batch_outcome method statuses plan domain1 key = .ok out := by
  have hruns : ∀ (rest : List (Option server.Status)) (malf miss : Bool) (idx : Std.Usize),
      idx.val + rest.length = statuses.val.length →
      statuses.val.drop idx.val = rest →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun s : Bool × Bool × Std.Usize =>
          server.atomic_batch_outcome_loop.body method statuses plan.operation plan.items
            plan.blank plan.target plan.parent plan.partial plan.allow_missing
            plan.validate_only plan.invalid domain1 key s.1 s.2.1 s.2.2)
          (malf, miss, idx) n (.ok out) := by
    intro rest
    induction rest with
    | nil =>
      intro malf miss idx hfit _
      have hnot : ¬ idx < Slice.len statuses := by
        show ¬ idx.val < statuses.val.length; simp at hfit; omega
      cases malf with
      | true =>
        exact ⟨1, .Err (invalidArgument domain1), Nat.le_refl _,
          .done (by simp [server.atomic_batch_outcome_loop.body, hnot,
            ServerHelpers.invalid_argument_exact])⟩
      | false =>
        cases miss with
        | true =>
          exact ⟨1, .Err (notFound domain1), Nat.le_refl _,
            .done (by simp [server.atomic_batch_outcome_loop.body, hnot,
              ServerHelpers.not_found_exact])⟩
        | false =>
          obtain ⟨effs, heffs⟩ := batch_effects_total method (alloc.vec.Vec.deref plan.items)
          rw [alloc.vec.Vec.deref] at heffs
          exact ⟨1, .Ok { effects := effs, failed_requests := alloc.vec.Vec.new _ }, Nat.le_refl _,
            .done (by simp [server.atomic_batch_outcome_loop.body, hnot, heffs])⟩
    | cons st tail ih =>
      intro malf miss idx hfit hdrop
      have hlt : idx.val < statuses.val.length := by simp at hfit; omega
      have hlt' : idx < Slice.len statuses := hlt
      rw [List.drop_eq_getElem_cons hlt] at hdrop
      injection hdrop with hget htail
      have hidx : Slice.index_usize statuses idx = .ok st := by
        rw [Slice.index_usize_of_lt statuses idx hlt, hget]
      have hfit1 : idx.val + 1 < UScalarTy.Usize.size := by have := statuses.bound; omega
      let next : Std.Usize := ⟨idx.val + 1, hfit1⟩
      have hadd : idx + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt idx _ hfit1
      cases st with
      | none =>
        obtain ⟨n, out, bound, run⟩ := ih malf miss next
          (by dsimp [next]; simp at hfit; omega) (by dsimp [next]; exact htail)
        exact ⟨n + 1, out, Nat.succ_le_succ bound,
          .cont (by simp [server.atomic_batch_outcome_loop.body, hlt', hidx, hadd]) run⟩
      | some s =>
        cases hsc : s.code with
        | PermissionDenied =>
          obtain ⟨bs, _, hbs, _⟩ := batch_denial_ok domain1 plan key hbatch
          exact ⟨1, .Err bs, Nat.succ_le_succ (Nat.zero_le _),
            .done (by simp [server.atomic_batch_outcome_loop.body, hlt', hidx, hsc, hbs])⟩
        | NotFound =>
          obtain ⟨n, out, bound, run⟩ := ih malf true next
            (by dsimp [next]; simp at hfit; omega) (by dsimp [next]; exact htail)
          exact ⟨n + 1, out, Nat.succ_le_succ bound,
            .cont (by simp [server.atomic_batch_outcome_loop.body, hlt', hidx, hsc, hadd]) run⟩
        | InvalidArgument | AlreadyExists | Unimplemented | Unavailable
        | FailedPrecondition | Aborted | ServerFault =>
          obtain ⟨n, out, bound, run⟩ := ih true miss next
            (by dsimp [next]; simp at hfit; omega) (by dsimp [next]; exact htail)
          exact ⟨n + 1, out, Nat.succ_le_succ bound,
            .cont (by simp [server.atomic_batch_outcome_loop.body, hlt', hidx, hsc, hadd]) run⟩
  obtain ⟨n, out, bound, run⟩ := hruns statuses.val plan.invalid false ⟨0, by decide⟩ (by simp) (by simp)
  have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := statuses.bound; omega
  exact ⟨out, by unfold server.atomic_batch_outcome server.atomic_batch_outcome_loop; exact run.iterate_eq hsteps⟩

private theorem partial_batch_outcome_total (method : descriptor.Method)
    (statuses : Slice (Option server.Status)) (plan : request.Plan)
    (domain1 : name.Text) (hlen : statuses.val.length = plan.items.val.length) :
    ∃ out, server.partial_batch_outcome method statuses plan domain1 = .ok out := by
  have hruns : ∀ (rest : List (Option server.Status))
      (effs : alloc.vec.Vec server.Effect)
      (failed : alloc.vec.Vec (Std.Usize × server.Status)) (idx : Std.Usize),
      idx.val + rest.length = statuses.val.length →
      statuses.val.drop idx.val = rest →
      effs.val.length + rest.length < UScalarTy.Usize.size →
      failed.val.length + rest.length < UScalarTy.Usize.size →
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun s : request.Plan × alloc.vec.Vec server.Effect ×
            alloc.vec.Vec (Std.Usize × server.Status) × Std.Usize =>
          server.partial_batch_outcome_loop.body method statuses s.1 s.2.1 s.2.2.1 s.2.2.2)
          (plan, effs, failed, idx) n (.ok out) := by
    intro rest
    induction rest with
    | nil =>
      intro effs failed idx hfit _ _ _
      have hnot : ¬ idx < Slice.len statuses := by
        show ¬ idx.val < statuses.val.length; simp at hfit; omega
      exact ⟨1, (plan, effs, failed), Nat.le_refl _,
        .done (by simp [server.partial_batch_outcome_loop.body, hnot])⟩
    | cons st tail ih =>
      intro effs failed idx hfit hdrop heff hfail
      have hlt : idx.val < statuses.val.length := by simp at hfit; omega
      have hlt' : idx < Slice.len statuses := hlt
      rw [List.drop_eq_getElem_cons hlt] at hdrop
      injection hdrop with hget htail
      have hidx : Slice.index_usize statuses idx = .ok st := by
        rw [Slice.index_usize_of_lt statuses idx hlt, hget]
      have hfit1 : idx.val + 1 < UScalarTy.Usize.size := by have := statuses.bound; omega
      let next : Std.Usize := ⟨idx.val + 1, hfit1⟩
      have hadd : idx + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt idx _ hfit1
      cases st with
      | none =>
        have hlt_item : idx.val < plan.items.val.length := by omega
        have hitem : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Item)
            plan.items idx = .ok plan.items.val[idx.val] :=
          vec_index_usize_eq_ok plan.items idx hlt_item
        obtain ⟨oe, hoe⟩ := item_effect_exact method plan.items.val[idx.val]
        cases oe with
        | none =>
          obtain ⟨n, out, bound, run⟩ := ih effs failed next
            (by dsimp [next]; simp at hfit; omega) (by dsimp [next]; exact htail)
            (by simp at heff; omega) (by simp at hfail; omega)
          exact ⟨n + 1, out, Nat.succ_le_succ bound,
            .cont (by simp [server.partial_batch_outcome_loop.body, hlt', hidx, hitem, hoe, hadd]) run⟩
        | some eff =>
          have hpush_lt : effs.val.length + 1 < UScalarTy.Usize.size := by simp at heff; omega
          let effs' : alloc.vec.Vec server.Effect :=
            ⟨effs.val ++ [eff], by rw [List.length_append]; simp; omega⟩
          have hpush : alloc.vec.Vec.push effs eff = .ok effs' := by
            rw [alloc.vec.Vec.push_eq_ok_iff]
          obtain ⟨n, out, bound, run⟩ := ih effs' failed next
            (by dsimp [next]; simp at hfit; omega) (by dsimp [next]; exact htail)
            (by dsimp [effs']; rw [List.length_append]; simp at heff ⊢; omega)
            (by simp at hfail; omega)
          exact ⟨n + 1, out, Nat.succ_le_succ bound,
            .cont (by simp [server.partial_batch_outcome_loop.body, hlt', hidx, hitem, hoe, hpush, hadd]) run⟩
      | some s =>
        have hsclone : server.Status.Insts.CoreCloneClone.clone s = .ok s := by
          cases s; simp [server.Status.Insts.CoreCloneClone.clone, textClone, bind_ok]; rfl
        have hpush_lt : failed.val.length + 1 < UScalarTy.Usize.size := by simp at hfail; omega
        let failed' : alloc.vec.Vec (Std.Usize × server.Status) :=
          ⟨failed.val ++ [(idx, s)], by rw [List.length_append]; simp; omega⟩
        have hpush : alloc.vec.Vec.push failed (idx, s) = .ok failed' := by
          rw [alloc.vec.Vec.push_eq_ok_iff]
        obtain ⟨n, out, bound, run⟩ := ih effs failed' next
          (by dsimp [next]; simp at hfit; omega) (by dsimp [next]; exact htail)
          (by simp at heff; omega)
          (by dsimp [failed']; rw [List.length_append]; simp at hfail ⊢; omega)
        exact ⟨n + 1, out, Nat.succ_le_succ bound,
          .cont (by simp [server.partial_batch_outcome_loop.body, hlt', hidx, hsclone, hpush, hadd]) run⟩
  obtain ⟨n, ⟨plan1, effs, failed⟩, bound, run⟩ := hruns statuses.val
    (alloc.vec.Vec.new server.Effect) (alloc.vec.Vec.new _) ⟨0, by decide⟩
    (by simp) (by simp)
    (by simp [alloc.vec.Vec.new]; exact statuses.bound)
    (by simp [alloc.vec.Vec.new]; exact statuses.bound)
  have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := statuses.bound; omega
  have hloop : server.partial_batch_outcome_loop method statuses plan
      (alloc.vec.Vec.new server.Effect) (alloc.vec.Vec.new _) ⟨0, by decide⟩ =
      .ok (plan1, effs, failed) := by
    unfold server.partial_batch_outcome_loop; exact run.iterate_eq hsteps
  unfold server.partial_batch_outcome
  by_cases heq : alloc.vec.Vec.len failed = alloc.vec.Vec.len plan1.items
  · exact ⟨.Err ⟨.Aborted, (utf8% "Operation aborted.").bytes,
        (utf8% "ABORTED").bytes, domain1,
        (Str.ofBytes []).bytes, (Str.ofBytes []).bytes⟩, by
      simp only [hloop, bind_ok, heq, ite_true, ServerLaws.aborted_exact]⟩
  · exact ⟨.Ok { effects := effs, failed_requests := failed }, by simp [hloop, heq]⟩

private theorem authorize_batch_loop_runs (catalog : descriptor.Catalog)
    (method : descriptor.Method) (caller : server.Caller) (rules : Slice policy.Rule)
    (boundaries : Slice store.Boundary) (errors : policy.ErrorPolicy)
    (domain1 key : name.Text) (region : Option domain.Pattern)
    (hkey : KeyStatusCap key)
    (xs : List request.Item) (acc : alloc.vec.Vec (Option server.Status))
    (hitems : ∀ item ∈ xs, ∀ c ∈ item.checks.val, ∃ st, server.check_denial domain1 c = .ok st)
    (hfit : acc.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ n out, n ≤ xs.length + 1 ∧
      Runs (fun s : core.slice.iter.Iter request.Item × alloc.vec.Vec (Option server.Status) =>
        server.authorize_batch_loop0.body catalog method caller rules boundaries errors
          domain1 key region s.1 s.2) (⟨xs⟩, acc) n (.ok out) ∧
      out.val.length = acc.val.length + xs.length := by
  induction xs generalizing acc with
  | nil =>
    exact ⟨1, acc, Nat.le_refl _,
      .done (by simp [server.authorize_batch_loop0.body, IteratorSliceIter.next_nil]), by simp⟩
  | cons item rest ih =>
    obtain ⟨st, hst⟩ := item_status_total catalog method region item caller rules boundaries
      errors domain1 key hkey (hitems item List.mem_cons_self)
    have hpush_lt : acc.val.length + 1 < UScalarTy.Usize.size := by simp at hfit; omega
    let acc' : alloc.vec.Vec (Option server.Status) :=
      ⟨acc.val ++ [st], by rw [List.length_append]; simp; omega⟩
    have hpush : alloc.vec.Vec.push acc st = .ok acc' := by
      rw [alloc.vec.Vec.push_eq_ok_iff]
    obtain ⟨n, out, bound, run, hlen⟩ := ih acc'
      (fun x hx => hitems x (List.mem_cons_of_mem _ hx))
      (by dsimp [acc']; rw [List.length_append]; simp at hfit ⊢; omega)
    refine ⟨n + 1, out, Nat.succ_le_succ bound,
      .cont (by simp [server.authorize_batch_loop0.body, IteratorSliceIter.next_cons, hst, hpush]) run,
      by rw [hlen]; dsimp [acc']; rw [List.length_append]; simp; omega⟩

theorem authorize_batch_total
    (catalog : descriptor.Catalog) (method : descriptor.Method) (plan : request.Plan)
    (caller : server.Caller) (rules : Slice policy.Rule) (boundaries : Slice store.Boundary)
    (errors : policy.ErrorPolicy) (handlers : server.Handlers) (domain1 key : name.Text)
    (hkey : server.method_key method = .ok key)
    (hcap : FlowCap plan key) :
    ∃ answer, server.authorize_batch catalog method plan caller rules boundaries
      errors handlers domain1 = .ok answer ∧ AnswerHasRoom answer := by
  rcases hcap with ⟨hcheckCap, _hroom, hbatchCap, hitemsCap, _hopLen, hkeyCap⟩
  have hdenOp : ∀ c ∈ plan.operation.val, ∃ st, server.check_denial domain1 c = .ok st :=
    fun c hc => let ⟨st, _, hst, _⟩ := check_denial_ok domain1 c (hcheckCap c hc); ⟨st, hst⟩
  have hpermOp : ∀ c ∈ plan.operation.val, ∃ b, policy.Ceiling.permits caller.credential c.permission = .ok b :=
    fun c _ => permits_total caller.credential c.permission
  have hwithOp : ∀ c ∈ plan.operation.val, ∃ b, server.is_withheld method c boundaries = .ok b :=
    fun c _ => is_withheld_total method c boundaries
  have hdenItem : ∀ item ∈ plan.items.val, ∀ c ∈ item.checks.val,
      ∃ st, server.check_denial domain1 c = .ok st :=
    fun item hi c hc =>
      let ⟨st, _, hst, _⟩ := check_denial_ok domain1 c ((hitemsCap item hi).1 c hc); ⟨st, hst⟩
  unfold server.authorize_batch
  simp only [hkey, bind_ok]
  obtain ⟨o1, ho1⟩ := first_credential_denial_total (alloc.vec.Vec.deref plan.operation) caller domain1 hdenOp hpermOp
  rw [alloc.vec.Vec.deref] at ho1
  cases o1 with
  | some st => exact ⟨.Err st, by simp [ho1], answerRoom_err st⟩
  | none =>
    obtain ⟨o2, ho2⟩ := first_static_denial_total method (alloc.vec.Vec.deref plan.operation)
      rules boundaries errors domain1 hdenOp hwithOp
    rw [alloc.vec.Vec.deref] at ho2
    cases o2 with
    | some st => exact ⟨.Err st, by simp [ho1, ho2], answerRoom_err st⟩
    | none =>
      obtain ⟨o3, ho3, _⟩ := pending_index_total method (alloc.vec.Vec.deref plan.operation) rules errors
      rw [alloc.vec.Vec.deref] at ho3
      cases o3 with
      | some _ =>
        obtain ⟨bs, _, hbs, _⟩ := batch_denial_ok domain1 plan key hbatchCap
        exact ⟨.Err bs, by simp [ho1, ho2, ho3, core.option.Option.is_some, hbs], answerRoom_err bs⟩
      | none =>
        have hrun_items : ∀ (isPart : Bool) (reg : Option domain.Pattern),
            ∃ answer, (if plan.items.val.isEmpty = true then
                do
                  let (o3, disclose) ← match plan.blank with
                    | none => Result.ok (none, false)
                    | some blank => do
                        let d ← server.may_report_unbindable reg blank rules boundaries
                        Result.ok (plan.blank, d)
                  if disclose then
                    let s ← server.Status.invalid_argument domain1
                    Result.ok (core.result.Result.Err s)
                  else
                    let s ← server.batch_denial domain1 { plan with blank := o3 } key
                    Result.ok (core.result.Result.Err s)
              else do
                let s4 := alloc.vec.Vec.deref plan.items
                let iter ← core.slice.Slice.iter s4
                let statuses ← server.authorize_batch_loop0 iter catalog method caller rules
                  boundaries errors domain1 key reg (alloc.vec.Vec.new _)
                if isPart then do
                  let obligations ← alloc.vec.Vec.push (alloc.vec.Vec.new server.Obligation) .PartialBatch
                  let r ← server.partial_batch_outcome method (alloc.vec.Vec.deref statuses) plan domain1
                  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                  match cf with
                  | .Continue val => Result.ok (core.result.Result.Ok { obligations, next := .Complete val })
                  | .Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      server.Proceed (core.convert.FromSame server.Status) residual
                else do
                  let r ← server.atomic_batch_outcome method (alloc.vec.Vec.deref statuses) plan domain1 key
                  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                  match cf with
                  | .Continue val => Result.ok (core.result.Result.Ok { obligations := alloc.vec.Vec.new _, next := .Complete val })
                  | .Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      server.Proceed (core.convert.FromSame server.Status) residual) = .ok answer ∧
            AnswerHasRoom answer := by
          intro isPart reg
          by_cases hemp : plan.items.val.isEmpty = true
          · simp only [hemp, ↓reduceIte]
            cases hbl : plan.blank with
            | none =>
              obtain ⟨bs, _, hbs, _⟩ := batch_denial_ok domain1 plan key hbatchCap
              exact ⟨.Err bs, by
                have hp : { plan with blank := none } = plan := by cases plan; simp_all
                simp [hp, hbs], answerRoom_err bs⟩
            | some blank =>
              obtain ⟨d, hd⟩ := may_report_unbindable_total reg blank rules boundaries
              cases d with
              | true =>
                exact ⟨.Err (invalidArgument domain1),
                  by simp [hd, ServerHelpers.invalid_argument_exact], answerRoom_err _⟩
              | false =>
                obtain ⟨bs, _, hbs, _⟩ := batch_denial_ok domain1 plan key hbatchCap
                exact ⟨.Err bs, by
                  have hp : { plan with blank := some blank } = plan := by cases plan; simp_all
                  simp [hd, hp, hbs], answerRoom_err bs⟩
          · simp only [hemp, ↓reduceIte]
            obtain ⟨n, statuses, bound, run, hslen⟩ := authorize_batch_loop_runs catalog method
              caller rules boundaries errors domain1 key reg hkeyCap plan.items.val
              (alloc.vec.Vec.new _) hdenItem (by simp [alloc.vec.Vec.new]; exact plan.items.bound)
            have hloop : server.authorize_batch_loop0 ⟨plan.items.val⟩ catalog method caller
                rules boundaries errors domain1 key reg (alloc.vec.Vec.new _) = .ok statuses := by
              unfold server.authorize_batch_loop0; exact run.iterate_eq bound
            simp only [alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, hloop, bind_ok]
            cases isPart with
            | true =>
              obtain ⟨out, hout⟩ := partial_batch_outcome_total method (alloc.vec.Vec.deref statuses) plan domain1
                (by simpa [alloc.vec.Vec.new] using hslen)
              rw [alloc.vec.Vec.deref] at hout
              cases out with
              | Ok val =>
                have hpush : alloc.vec.Vec.push (alloc.vec.Vec.new server.Obligation) .PartialBatch =
                    .ok (vec1 .PartialBatch) := by
                  rw [alloc.vec.Vec.push_eq_ok_iff]; rfl
                refine ⟨.Ok { obligations := vec1 .PartialBatch, next := .Complete val }, ?_,
                  answerRoom_complete _ _⟩
                simp [hpush, hout, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              | Err st =>
                have hpush : alloc.vec.Vec.push (alloc.vec.Vec.new server.Obligation) .PartialBatch =
                    .ok (vec1 .PartialBatch) := by
                  rw [alloc.vec.Vec.push_eq_ok_iff]; rfl
                refine ⟨.Err st, ?_, answerRoom_err st⟩
                simp [hpush, hout, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, bind_ok]
            | false =>
              obtain ⟨out, hout⟩ := atomic_batch_outcome_total method (alloc.vec.Vec.deref statuses) plan domain1 key hbatchCap
              rw [alloc.vec.Vec.deref] at hout
              cases out with
              | Ok val =>
                refine ⟨.Ok { obligations := alloc.vec.Vec.new _, next := .Complete val }, ?_,
                  answerRoom_complete _ _⟩
                simp [hout, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              | Err st =>
                refine ⟨.Err st, ?_, answerRoom_err st⟩
                simp [hout, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, bind_ok]
        obtain ⟨isPart, hisPart⟩ := is_partial_exists method plan
        obtain ⟨reg, hreg⟩ := batch_region_total method plan
        cases isPart with
        | false =>
          obtain ⟨ans, hans, hroom⟩ := hrun_items false reg
          have heq_loop : server.authorize_batch_loop1 = server.authorize_batch_loop0 := by
            funext iter cat m c r b e d k rg acc
            rfl
          refine ⟨ans, ?_, hroom⟩
          simp only [alloc.vec.Vec.deref, bind_ok]
          rw [ho1]; dsimp only [bind_ok]
          rw [ho2]; dsimp only [bind_ok]
          rw [ho3]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false, bind_ok]
          rw [hisPart]; simp only [Bool.false_eq_true, ite_false, bind_ok]
          rw [hreg]; simp only [bind_ok]
          simp only [alloc.vec.Vec.is_empty, alloc.vec.Vec.deref, heq_loop,
            core.slice.iter.iter_eq_ok, List.isEmpty_iff, Bool.false_eq_true, ite_false, bind_ok] at hans ⊢
          cases hni : plan.items.val with
          | nil =>
            simp only [hni, ite_true] at hans ⊢
            cases hbl : plan.blank <;> simp only [hbl] at hans ⊢ <;> exact hans
          | cons _ _ =>
            simp only [hni, reduceCtorEq, ite_false] at hans ⊢
            exact hans
        | true =>
          obtain ⟨flag, hcr, _⟩ := Rpc.contains_rpc_exact method (alloc.vec.Vec.deref handlers.partial_batches)
          rw [alloc.vec.Vec.deref] at hcr
          cases flag with
          | true =>
            obtain ⟨ans, hans, hroom⟩ := hrun_items true reg
            refine ⟨ans, ?_, hroom⟩
            simp only [alloc.vec.Vec.deref, bind_ok]
            rw [ho1]; simp only [bind_ok]
            rw [ho2]; simp only [bind_ok]
            rw [ho3]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false, bind_ok]
            rw [hisPart]; simp only [ite_true, bind_ok]
            rw [hcr]; simp only [ite_true, bind_ok]
            rw [hreg]; simp only [bind_ok]
            simp only [alloc.vec.Vec.is_empty, alloc.vec.Vec.deref,
              core.slice.iter.iter_eq_ok, List.isEmpty_iff, Bool.false_eq_true, ite_false, bind_ok] at hans ⊢
            cases hni : plan.items.val with
            | nil =>
              simp only [hni, ite_true] at hans ⊢
              cases hbl : plan.blank <;> simp only [hbl] at hans ⊢ <;> exact hans
            | cons _ _ =>
              simp only [hni, reduceCtorEq, ite_false] at hans ⊢
              exact hans
          | false =>
            obtain ⟨bs, _, hbs, _⟩ := batch_denial_ok domain1 plan key hbatchCap
            exact ⟨.Err bs, by
              simp only [alloc.vec.Vec.deref, bind_ok]
              rw [ho1]; simp only [bind_ok]
              rw [ho2]; simp only [bind_ok]
              rw [ho3]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false, bind_ok]
              rw [hisPart]; simp only [ite_true, bind_ok]
              rw [hcr]; simp only [Bool.false_eq_true, ite_false, bind_ok]
              rw [hbs],
              answerRoom_err bs⟩

/-! ## `authorize_settled` and `authorize_pending_wildcard` -/

private theorem authorize_settled_total
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller) (revision : Str)
    (domain1 : name.Text)
    (hnonempty : 0 < plan.operation.val.length)
    (hcheckCap : PlanCheckCap plan)
    (hroom : PlanRoom plan) :
    ∃ answer, server.Server.authorize_settled srv method plan rules caller revision domain1 =
      .ok answer ∧ AnswerHasRoom answer := by
  have hobs : ∃ obs, server.maybe_push_item_filter (alloc.vec.Vec.new server.Obligation)
      method.item_filter = .ok obs := by
    cases hf : method.item_filter with
    | none => exact ⟨_, maybe_push_item_filter_none _⟩
    | some p =>
      exact ⟨vec1 (.FilterItems p.key),
        by simp [server.maybe_push_item_filter, textClone, alloc.vec.Vec.push_eq_ok_iff,
          alloc.vec.Vec.new, vec1]⟩
  obtain ⟨obs, hobs⟩ := hobs
  unfold server.Server.authorize_settled
  simp only [hobs, bind_ok]
  cases method.server_streaming with
  | true =>
    exact ⟨.Ok { obligations := obs, next := .Complete ⟨vec1 .OpenStream, vec0⟩ },
      by simp [server.complete, ServerHelpers.outcome_one_exact, ServerHelpers.vecOne, ServerHelpers.vecZero, vec1, vec0], answerRoom_complete _ _⟩
  | false =>
    have hfirst_range : ∃ o, server.first_range (alloc.vec.Vec.deref plan.operation) = .ok o := by
      have hruns : ∀ (cs : List request.Check),
          ∃ n o, n ≤ cs.length + 1 ∧
            Runs (fun it => server.first_range_loop.body it) ⟨cs⟩ n (.ok o) := by
        intro cs
        induction cs with
        | nil =>
          exact ⟨1, none, Nat.le_refl _,
            .done (by simp [server.first_range_loop.body, IteratorSliceIter.next_nil])⟩
        | cons c rest ih =>
          cases ha : c.address with
          | Wildcard p =>
            exact ⟨1, some p, Nat.succ_le_succ (Nat.zero_le _),
              .done (by simp [server.first_range_loop.body, IteratorSliceIter.next_cons,
                ha, patternClone_ok])⟩
          | Unbound | Concrete _ | Missing _ =>
            obtain ⟨n, o, bound, run⟩ := ih
            exact ⟨n + 1, o, Nat.succ_le_succ bound,
              .cont (by simp [server.first_range_loop.body, IteratorSliceIter.next_cons, ha]) run⟩
      obtain ⟨n, o, bound, run⟩ := hruns plan.operation.val
      refine ⟨o, ?_⟩
      have hrun : server.first_range_loop ⟨plan.operation.val⟩ = .ok o := by
        unfold server.first_range_loop; exact run.iterate_eq bound
      simpa [server.first_range, core.slice.iter.iter_eq_ok] using hrun
    obtain ⟨rng, hrng⟩ := hfirst_range
    rw [alloc.vec.Vec.deref] at hrng
    cases rng with
    | some p =>
      exact ⟨.Ok { obligations := obs, next := .Complete ⟨vec1 (.ListRange p), vec0⟩ },
        by simp [hrng, server.complete, ServerHelpers.outcome_one_exact, ServerHelpers.vecOne, ServerHelpers.vecZero, vec1, vec0], answerRoom_complete _ _⟩
    | none =>
      cases hf : method.item_filter with
      | some _ =>
        exact ⟨.Ok { obligations := obs, next := .Complete ⟨vec1 .NoChange, vec0⟩ },
          by simp [hrng, core.option.Option.is_some, server.complete, ServerHelpers.outcome_one_exact, ServerHelpers.vecOne, ServerHelpers.vecZero, vec1, vec0],
          answerRoom_complete _ _⟩
      | none =>
        let src := plan.operation.val[0]
        have hsrc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
            plan.operation ⟨0, by decide⟩ = .ok src :=
          vec_index_usize_eq_ok plan.operation ⟨0, by decide⟩ hnonempty
        let addr := match plan.target with | none => src.address | some a => a
        have haddr : (match plan.target with
            | none => Result.ok (src, src.address)
            | some a => Result.ok (src, a)) = Result.ok (src, addr) := by
          cases hpt : plan.target <;> simp [addr, hpt]
        have hstep_addr :
            (match plan.target with
              | none => Result.ok (src, src.address)
              | some a => Result.ok (src, a)) = Result.ok (src, addr) := haddr
        have hconcr : ∀ (target : name.Name), addr = .Concrete target →
            (match addr with
              | .Unbound | .Wildcard _ | .Missing _ => do
                  let s1 ← server.Status.invalid_argument domain1
                  Result.ok (core.result.Result.Err s1)
              | .Concrete t => do
                  let kind ← server.read_kind method
                  let b1 ← server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq kind server.ReadKind.List
                  if b1 = true then do
                    let n ← name.Name.Insts.CoreCloneClone.clone t
                    let p ← server.complete obs (server.Effect.List n)
                    Result.ok (core.result.Result.Ok p)
                  else do
                    let rev ← name.Text.Insts.CoreConvertFromShared0Str.from revision
                    let sub ← name.Text.Insts.CoreCloneClone.clone caller.subject_context
                    let n ← name.Name.Insts.CoreCloneClone.clone t
                    let key ← name.Text.Insts.CoreCloneClone.clone src.permission.key
                    let den ← server.check_denial domain1 src
                    let opq ← core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText src.reported src.permission.key
                    Result.ok (core.result.Result.Ok {
                      obligations := obs,
                      next := .Read {
                        «name» := n, effect := n, settled := true,
                        revision := rev, subject := sub,
                        predicates := alloc.vec.Vec.new name.Text,
                        evaluations := alloc.vec.Vec.new policy.Evaluation,
                        rules, errors := srv.errors, key := key,
                        denial := den, «opaque» := opq,
                        disclose_missing := true, kind := kind,
                        allow_missing := plan.allow_missing,
                        validate_only := plan.validate_only,
                        invalid := plan.invalid,
                        extra_keys := alloc.vec.Vec.new name.Text } })) =
            (do
              let kind ← server.read_kind method
              let b1 ← server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq kind server.ReadKind.List
              if b1 = true then do
                let n ← name.Name.Insts.CoreCloneClone.clone target
                let p ← server.complete obs (server.Effect.List n)
                Result.ok (core.result.Result.Ok p)
              else do
                let rev ← name.Text.Insts.CoreConvertFromShared0Str.from revision
                let sub ← name.Text.Insts.CoreCloneClone.clone caller.subject_context
                let n ← name.Name.Insts.CoreCloneClone.clone target
                let key ← name.Text.Insts.CoreCloneClone.clone src.permission.key
                let den ← server.check_denial domain1 src
                let opq ← core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText src.reported src.permission.key
                Result.ok (core.result.Result.Ok {
                  obligations := obs,
                  next := .Read {
                    «name» := n, effect := n, settled := true,
                    revision := rev, subject := sub,
                    predicates := alloc.vec.Vec.new name.Text,
                    evaluations := alloc.vec.Vec.new policy.Evaluation,
                    rules, errors := srv.errors, key := key,
                    denial := den, «opaque» := opq,
                    disclose_missing := true, kind := kind,
                    allow_missing := plan.allow_missing,
                    validate_only := plan.validate_only,
                    invalid := plan.invalid,
                    extra_keys := alloc.vec.Vec.new name.Text } })) := by
          intro target ht; rw [ht]
        simp only [Bool.false_eq_true, ite_false, alloc.vec.Vec.deref, hrng,
          core.option.Option.is_some, Option.isSome, hf, bind_ok]
        rw [hsrc]; dsimp only [bind_ok]
        have haddr_rw : (match plan.target with
          | none => Result.ok (src, src.address)
          | some a => Result.ok (src, a)) = Result.ok (src, addr) := by
          cases hpt : plan.target <;> simp [addr, hpt]
        rw [haddr_rw]; dsimp only [bind_ok]
        cases ha_v : addr with
        | Unbound | Wildcard _ | Missing _ =>
          exact ⟨.Err (invalidArgument domain1),
            by simp [ServerHelpers.invalid_argument_exact], answerRoom_err _⟩
        | Concrete target =>
          rw [hconcr target ha_v]
          have hkind : ∃ k, server.read_kind method = .ok k := by
            unfold server.read_kind
            cases hm : method.address with
            | some a =>
              obtain ⟨rk, hrk⟩ := AuthzProof.Server.read_kind_for_total a.operation
              exact ⟨rk, by simp [hrk]⟩
            | none =>
              unfold server.custom_read_kind
              cases method.server_streaming
              · obtain ⟨bd, hbd, _⟩ := has_delete_requirement_exact (alloc.vec.Vec.deref method.requirements)
                obtain ⟨bw, hbw, _⟩ := has_write_requirement_exact (alloc.vec.Vec.deref method.requirements)
                cases bd <;> cases bw <;>
                  (simp only [alloc.vec.Vec.deref_eq] at hbd hbw ⊢;
                   rw [hbd, bind_ok];
                   first | exact ⟨.Delete, rfl⟩ | (rw [hbw, bind_ok]; exact ⟨_, rfl⟩))
              · exact ⟨.OpenStream, rfl⟩
          obtain ⟨k, hk⟩ := hkind
          cases hkv : k with
          | List =>
            rw [hkv] at hk
            exact ⟨.Ok { obligations := obs, next := .Complete ⟨vec1 (.List target), vec0⟩ },
              by simp [hk, server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq,
                nameClone, server.complete, ServerHelpers.outcome_one_exact, ServerHelpers.vecOne, ServerHelpers.vecZero, vec1, vec0],
              answerRoom_complete _ _⟩
          | Read | Write | Delete | OpenStream =>
            obtain ⟨denSt, _, hdenSt, _⟩ := check_denial_ok domain1 src (hcheckCap src (List.getElem_mem hnonempty))
            refine ⟨.Ok {
              obligations := obs,
              next := .Read {
                «name» := target, effect := target, settled := true,
                revision := revision.bytes, subject := caller.subject_context,
                predicates := alloc.vec.Vec.new name.Text,
                evaluations := alloc.vec.Vec.new policy.Evaluation,
                rules, errors := srv.errors, key := src.permission.key,
                denial := denSt,
                «opaque» := decide (src.reported ≠ src.permission.key),
                disclose_missing := true, kind := k,
                allow_missing := plan.allow_missing,
                validate_only := plan.validate_only,
                invalid := plan.invalid,
                extra_keys := alloc.vec.Vec.new name.Text } }, ?_, ?_⟩
            · simp [hk, server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq,
                nameClone, textFrom, textClone, hdenSt, textNe_eq_ok, hkv]
            · apply answerRoom_read
              intro key hk'
              simp [alloc.vec.Vec.new] at hk'

theorem authorize_pending_wildcard_total
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (hcap : CheckCap check) :
    ∃ answer, server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      .ok answer ∧ AnswerHasRoom answer := by
  obtain ⟨sf, hsf⟩ := search_filter_check_total method check
  by_cases hz : sf = true ∧ chosen = usizeZero
  · rcases hz with ⟨hsfT, hcz⟩
    cases hf : method.item_filter with
    | none =>
      exact ⟨_, authorize_pending_wildcard_zero_none srv method check chosen pattern domain1
        (hsfT ▸ hsf) hcz hf, answerRoom_complete _ _⟩
    | some filter =>
      exact ⟨_, authorize_pending_wildcard_zero_filter srv method check chosen pattern domain1
        filter (hsfT ▸ hsf) hcz hf, answerRoom_complete _ _⟩
  · have hnz : sf = true → chosen ≠ usizeZero := fun ht hcz => hz ⟨ht, hcz⟩
    cases ht : check.target with
    | Resource resource =>
      obtain ⟨flag, hcr, _⟩ := Rpc.contains_rpc_exact method (alloc.vec.Vec.deref srv.handlers.wildcard_gets)
      cases flag with
      | true =>
        exact ⟨_, authorize_pending_wildcard_resource_ok srv method check chosen pattern domain1
          resource sf hsf hnz ht hcr, answerRoom_complete _ _⟩
      | false =>
        obtain ⟨st, _, hst, _⟩ := check_denial_ok domain1 check hcap
        exact ⟨.Err st, authorize_pending_wildcard_resource_denied srv method check chosen
          pattern domain1 resource sf st hsf hnz ht hcr hst, answerRoom_err st⟩
    | Root | Parent _ | ParentOf _ =>
      have hnot : ¬ targetIsResource check.target := by simp [targetIsResource, ht]
      obtain ⟨st, _, hst, _⟩ := check_denial_ok domain1 check hcap
      exact ⟨.Err st, authorize_pending_wildcard_denied srv method check chosen pattern domain1
        sf st hsf hnz hnot hst, answerRoom_err st⟩

/-! ## Public `authorize_with_aliases` and `authorize` composition -/

private theorem read_kind_total (method : descriptor.Method) :
    ∃ k, server.read_kind method = .ok k := by
  unfold server.read_kind
  cases hm : method.address with
  | some a =>
    obtain ⟨rk, hrk⟩ := AuthzProof.Server.read_kind_for_total a.operation
    exact ⟨rk, by simp [hrk]⟩
  | none =>
    unfold server.custom_read_kind
    cases method.server_streaming
    · obtain ⟨bd, hbd, _⟩ := has_delete_requirement_exact (alloc.vec.Vec.deref method.requirements)
      obtain ⟨bw, hbw, _⟩ := has_write_requirement_exact (alloc.vec.Vec.deref method.requirements)
      cases bd <;> cases bw <;>
        (simp only [alloc.vec.Vec.deref_eq] at hbd hbw ⊢;
         rw [hbd, bind_ok];
         first | exact ⟨.Delete, rfl⟩ | (rw [hbw, bind_ok]; exact ⟨_, rfl⟩))
    · exact ⟨.OpenStream, rfl⟩

private theorem zero_match_total (srv : server.Server) (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule) (domain1 : name.Text)
    (hnonempty : 0 < plan.operation.val.length)
    (hdenOp : ∀ c ∈ plan.operation.val, ∃ st, server.check_denial domain1 c = .ok st) :
    ∃ answer, server.Server.zero_match srv method plan rules domain1 = .ok answer ∧
      AnswerHasRoom answer := by
  unfold server.Server.zero_match
  have ⟨bnds, hbnd⟩ : ∃ bnds, server.Server.boundaries srv = .ok bnds := by
    unfold server.Server.boundaries; cases srv.projection <;> exact ⟨_, rfl⟩
  simp only [hbnd, bind_ok]
  obtain ⟨md, hmd⟩ := miss_denial_total srv.catalog method (alloc.vec.Vec.deref plan.operation)
    rules bnds srv.errors domain1 hdenOp
  rw [alloc.vec.Vec.deref] at hmd
  cases md with
  | some st => exact ⟨.Err st, by simp [hmd], answerRoom_err st⟩
  | none =>
    cases hf : method.item_filter with
    | some _ =>
      have hsrc : Slice.index_usize plan.operation ⟨0, by decide⟩ = .ok plan.operation.val[0] :=
        Slice.index_usize_of_lt plan.operation ⟨0, by decide⟩ hnonempty
      obtain ⟨st, hst⟩ := hdenOp plan.operation.val[0] (List.getElem_mem hnonempty)
      exact ⟨.Err st, by simp [hmd, hf, core.option.Option.is_some, hsrc, hst], answerRoom_err st⟩
    | none =>
      cases ham : plan.allow_missing with
      | false =>
        exact ⟨.Err (notFound domain1), by simp [alloc.vec.Vec.deref, hmd, hf, core.option.Option.is_some, ham, ServerHelpers.not_found_exact],
          answerRoom_err _⟩
      | true =>
        obtain ⟨rk, hrk⟩ := read_kind_total method
        cases rk with
        | Delete =>
          exact ⟨.Ok { obligations := alloc.vec.Vec.new _, next := .Complete ⟨vec1 .NoChange, vec0⟩ },
            by simp [alloc.vec.Vec.deref, hmd, hf, core.option.Option.is_some, ham, hrk,
              server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq, server.ReadKind.read_discriminant,
              server.complete,
              ServerHelpers.outcome_one_exact, ServerHelpers.vecOne, ServerHelpers.vecZero, vec1, vec0], answerRoom_complete _ _⟩
        | Read | Write | List | OpenStream =>
          exact ⟨.Err (notFound domain1), by
            simp [alloc.vec.Vec.deref, hmd, hf, core.option.Option.is_some, ham, hrk,
              server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq, server.ReadKind.read_discriminant,
              ServerHelpers.not_found_exact], answerRoom_err _⟩

private theorem can_disclose_total (rules : Slice policy.Rule) (list : descriptor.Method)
    (target : name.Name) (errors : policy.ErrorPolicy) :
    ∃ b, server.can_disclose rules list target errors = .ok b := by
  unfold server.can_disclose
  cases he : list.requirements.val with
  | nil => exact ⟨false, by simp [alloc.vec.Vec.is_empty, he]⟩
  | cons _ _ =>
    have hpar : ∃ p, name.Name.parent target = .ok p := by
      let n := target.segments.val.length
      let keep := n - (if n % 2 = 0 then 2 else 1)
      refine ⟨⟨⟨target.segments.val.take keep,
        Nat.lt_of_le_of_lt (by rw [List.length_take]; exact Nat.min_le_right ..)
          target.segments.bound⟩⟩, nameParent target⟩
    obtain ⟨parent, hparent⟩ := hpar
    have hruns : ∀ (rs : List descriptor.Requirement) (checked : Bool),
        ∃ n b, n ≤ rs.length + 1 ∧
          Runs (fun s : core.slice.iter.Iter descriptor.Requirement × Bool =>
            server.can_disclose_loop.body rules errors parent s.1 s.2) (⟨rs⟩, checked) n (.ok b) := by
      intro rs
      induction rs with
      | nil =>
        intro checked
        exact ⟨1, checked, Nat.le_refl _,
          .done (by simp [server.can_disclose_loop.body, IteratorSliceIter.next_nil])⟩
      | cons req rest ih =>
        intro checked
        cases hc : req.condition with
        | some _ =>
          obtain ⟨n, b, bound, run⟩ := ih checked
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [server.can_disclose_loop.body, IteratorSliceIter.next_cons,
              hc, core.option.Option.is_some]) run⟩
        | none =>
          have hsite : ∃ site,
              (match req.binding.target with
                | .Root => Result.ok (descriptor.Target.Root, ({ segments := alloc.vec.Vec.new name.Text } : name.Name))
                | .Resource _ => do let s ← name.Name.Insts.CoreCloneClone.clone parent; Result.ok (req.binding.target, s)
                | .Parent _ => do let s ← name.Name.Insts.CoreCloneClone.clone parent; Result.ok (req.binding.target, s)
                | .ParentOf _ => do let s ← name.Name.Insts.CoreCloneClone.clone parent; Result.ok (req.binding.target, s)) =
              .ok (req.binding.target, site) := by
            cases ht : req.binding.target with
            | Root => exact ⟨{ segments := alloc.vec.Vec.new name.Text }, rfl⟩
            | Resource _ | Parent _ | ParentOf _ => exact ⟨parent, by simp [nameClone]⟩
          obtain ⟨site, hsite⟩ := hsite
          have hbr_arg : { req.binding with target := req.binding.target } = req.binding := by
            cases req.binding; rfl
          obtain ⟨v, hv⟩ := target_patterns_total req.binding
          obtain ⟨ind, hind, _⟩ := in_domain_exact (alloc.vec.Vec.deref v) site
          obtain ⟨view, hview, _⟩ := Decision.screening rules req.permission.key site errors
          cases ht : req.binding.target with
          | Root =>
            have hsite_eq : site = { segments := { val := [], bound := by decide } } := by
              simp [ht] at hsite; exact hsite.symm
            have hview_r : policy.preview rules req.permission.key { segments := { val := [], bound := by decide } } errors = .ok view :=
              hsite_eq ▸ hview
            cases view with
            | Allowed =>
              obtain ⟨n, b, bound, run⟩ := ih true
              refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
              simp [server.can_disclose_loop.body, IteratorSliceIter.next_cons,
                hc, core.option.Option.is_some, ht, name.Name.root, name.Name.is_root,
                alloc.vec.Vec.new, alloc.vec.Vec.is_empty, hview_r]
            | Refuse | Pending =>
              refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
              simp [server.can_disclose_loop.body, IteratorSliceIter.next_cons,
                hc, core.option.Option.is_some, ht, name.Name.root, name.Name.is_root,
                alloc.vec.Vec.new, alloc.vec.Vec.is_empty, hview_r]
          | Resource _ | Parent _ | ParentOf _ =>
            rw [ht] at hsite
            have hsite_eq : site = parent := by
              simp [nameClone] at hsite; exact hsite.symm
            subst hsite_eq
            have hbr_mk : descriptor.Binding.mk req.binding.target req.binding.patterns
                req.binding.per_item req.binding.wildcard_variables = req.binding := by
              cases req.binding; rfl
            cases hir : name.Name.is_root site with
            | fail _ | exhausted =>
              simp [name.Name.is_root, alloc.vec.Vec.is_empty] at hir
            | ok isR =>
              cases isR with
              | true =>
                cases view with
                | Allowed =>
                  obtain ⟨n, b, bound, run⟩ := ih true
                  refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
                  simp [server.can_disclose_loop.body, IteratorSliceIter.next_cons,
                    hc, core.option.Option.is_some, ht, nameClone, hir, hview]
                | Refuse | Pending =>
                  refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
                  simp [server.can_disclose_loop.body, IteratorSliceIter.next_cons,
                    hc, core.option.Option.is_some, ht, nameClone, hir, hview]
              | false =>
                rw [alloc.vec.Vec.deref] at hind
                have hbr_rw : ∀ t, t = req.binding.target →
                    ({ req.binding with target := t } : descriptor.Binding) = req.binding := by
                  intro t h; subst h; cases req.binding; rfl
                cases ind with
                | false =>
                  refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
                  rw [server.can_disclose_loop.body]
                  simp [IteratorSliceIter.next_cons, hc, core.option.Option.is_some, Option.isSome,
                    ht, nameClone, hir, hbr_rw _ ht.symm, hv, hind]
                | true =>
                  cases view with
                  | Allowed =>
                    obtain ⟨n, b, bound, run⟩ := ih true
                    refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run⟩
                    rw [server.can_disclose_loop.body]
                    simp [IteratorSliceIter.next_cons, hc, core.option.Option.is_some, Option.isSome,
                      ht, nameClone, hir, hbr_rw _ ht.symm, hv, hind, hview]
                  | Refuse | Pending =>
                    refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
                    rw [server.can_disclose_loop.body]
                    simp [IteratorSliceIter.next_cons, hc, core.option.Option.is_some, Option.isSome,
                      ht, nameClone, hir, hbr_rw _ ht.symm, hv, hind, hview]
    obtain ⟨n, b, bound, run⟩ := hruns list.requirements.val false
    refine ⟨b, ?_⟩
    have hrun : server.can_disclose_loop ⟨list.requirements.val⟩ rules errors parent false = .ok b := by
      unfold server.can_disclose_loop; exact run.iterate_eq bound
    simp [alloc.vec.Vec.is_empty, he, hparent, alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok]
    rw [he] at hrun
    exact hrun

private theorem may_report_missing_total (srv : server.Server) (rules : Slice policy.Rule)
    (check : request.Check) (target : name.Name) :
    ∃ b, server.Server.may_report_missing srv rules check target = .ok b := by
  have hruns : ∀ (ms : List descriptor.Method),
      ∃ n b, n ≤ ms.length + 1 ∧
        Runs (fun it => server.Server.may_report_missing_loop.body srv.errors rules check target it)
          ⟨ms⟩ n (.ok b) := by
    intro ms
    induction ms with
    | nil =>
      exact ⟨1, false, Nat.le_refl _,
        .done (by simp [server.Server.may_report_missing_loop.body, IteratorSliceIter.next_nil])⟩
    | cons m rest ih =>
      cases hma : m.address with
      | none =>
        obtain ⟨n, b, bound, run⟩ := ih
        exact ⟨n + 1, b, Nat.succ_le_succ bound,
          .cont (by simp [server.Server.may_report_missing_loop.body, IteratorSliceIter.next_cons, hma]) run⟩
      | some addr =>
        cases ho : addr.operation with
        | List =>
          by_cases hty : addr.resource_type = check.permission.resource_type
          · obtain ⟨cd, hcd⟩ := can_disclose_total rules m target srv.errors
            cases cd with
            | true =>
              exact ⟨1, true, Nat.succ_le_succ (Nat.zero_le _),
                .done (by simp [server.Server.may_report_missing_loop.body, IteratorSliceIter.next_cons,
                  hma, ho, descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq,
                  hty, textEq_of_eq rfl, hcd])⟩
            | false =>
              obtain ⟨n, b, bound, run⟩ := ih
              exact ⟨n + 1, b, Nat.succ_le_succ bound,
                .cont (by simp [server.Server.may_report_missing_loop.body, IteratorSliceIter.next_cons,
                  hma, ho, descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq,
                  hty, textEq_of_eq rfl, hcd]) run⟩
          · obtain ⟨n, b, bound, run⟩ := ih
            exact ⟨n + 1, b, Nat.succ_le_succ bound,
              .cont (by simp [server.Server.may_report_missing_loop.body, IteratorSliceIter.next_cons,
                hma, ho, descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq,
                textEq_of_ne hty]) run⟩
        | Get | Create | Update | Delete | BatchGet | BatchCreate | BatchUpdate | BatchDelete =>
          obtain ⟨n, b, bound, run⟩ := ih
          exact ⟨n + 1, b, Nat.succ_le_succ bound,
            .cont (by simp [server.Server.may_report_missing_loop.body, IteratorSliceIter.next_cons,
              hma, ho, descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq,
              descriptor.Standard.read_discriminant]) run⟩
  obtain ⟨n, b, bound, run⟩ := hruns srv.catalog.methods.val
  refine ⟨b, ?_⟩
  have hrun : server.Server.may_report_missing_loop ⟨srv.catalog.methods.val⟩ srv.errors rules check target = .ok b := by
    unfold server.Server.may_report_missing_loop; exact run.iterate_eq bound
  simp [server.Server.may_report_missing, descriptor.Catalog.impl.methods, alloc.vec.Vec.deref,
    core.slice.iter.iter_eq_ok, hrun]

private theorem collect_keys_total (key : name.Text) (extra : Slice name.Text)
    (hfit : extra.val.length + 1 < UScalarTy.Usize.size) :
    ∃ keys, server.collect_keys key extra = .ok keys ∧
      keys.val.length ≤ extra.val.length + 1 ∧
      ∀ k ∈ keys.val, k = key ∨ k ∈ extra.val := by
  have hpush0 : alloc.vec.Vec.push (alloc.vec.Vec.new name.Text) key = .ok (vec1 key) := by
    rw [alloc.vec.Vec.push_eq_ok_iff]; rfl
  have hruns : ∀ (xs : List name.Text) (acc : alloc.vec.Vec name.Text),
      acc.val.length + xs.length < UScalarTy.Usize.size →
      (∀ k ∈ acc.val, k = key ∨ k ∈ extra.val) →
      (∀ x ∈ xs, x ∈ extra.val) →
      ∃ n out, n ≤ xs.length + 1 ∧
        Runs (fun s : core.slice.iter.Iter name.Text × alloc.vec.Vec name.Text =>
          server.collect_keys_loop.body s.1 s.2) (⟨xs⟩, acc) n (.ok out) ∧
        out.val.length ≤ acc.val.length + xs.length ∧
        ∀ k ∈ out.val, k = key ∨ k ∈ extra.val := by
    intro xs
    induction xs with
    | nil =>
      intro acc _ hacc _
      exact ⟨1, acc, Nat.le_refl _,
        .done (by simp [server.collect_keys_loop.body, IteratorSliceIter.next_nil]),
        by simp, hacc⟩
    | cons x rest ih =>
      intro acc hroom hacc hmem
      obtain ⟨bc, hbc, _⟩ := contains_exact (alloc.vec.Vec.deref acc) x
      rw [alloc.vec.Vec.deref] at hbc
      cases bc with
      | true =>
        obtain ⟨n, out, bound, run, hlen, hout⟩ := ih acc
          (by simp at hroom ⊢; omega) hacc
          (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
        exact ⟨n + 1, out, Nat.succ_le_succ bound,
          .cont (by simp [server.collect_keys_loop.body, IteratorSliceIter.next_cons, hbc]) run,
          by simp at hlen ⊢; omega, hout⟩
      | false =>
        have hpush_lt : acc.val.length + 1 < UScalarTy.Usize.size := by simp at hroom; omega
        let acc' : alloc.vec.Vec name.Text :=
          ⟨acc.val ++ [x], by rw [List.length_append]; simp; omega⟩
        have hpush : alloc.vec.Vec.push acc x = .ok acc' := by
          rw [alloc.vec.Vec.push_eq_ok_iff]
        obtain ⟨n, out, bound, run, hlen, hout⟩ := ih acc'
          (by dsimp [acc']; rw [List.length_append]; simp at hroom ⊢; omega)
          (by
            intro k hk
            dsimp [acc'] at hk
            rcases List.mem_append.mp hk with h1 | h2
            · exact hacc k h1
            · rcases List.mem_singleton.mp h2 with rfl
              exact Or.inr (hmem k List.mem_cons_self))
          (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
        refine ⟨n + 1, out, Nat.succ_le_succ bound,
          .cont (by simp [server.collect_keys_loop.body, IteratorSliceIter.next_cons, textClone, hbc, hpush]) run,
          by dsimp [acc'] at hlen; rw [List.length_append] at hlen; simp at hlen ⊢; omega,
          hout⟩
  obtain ⟨n, keys, bound, run, hlen, hmem⟩ := hruns extra.val (vec1 key)
    (by simp [vec1]; omega)
    (fun k hk => by simp [vec1] at hk; exact Or.inl hk)
    (fun _ hx => hx)
  refine ⟨keys, ?_, by simp [vec1] at hlen; omega, hmem⟩
  have hrun : server.collect_keys_loop ⟨extra.val⟩ (vec1 key) = .ok keys := by
    unfold server.collect_keys_loop; exact run.iterate_eq bound
  simp [server.collect_keys, textClone, hpush0, core.slice.iter.iter_eq_ok, hrun]

private theorem read_require_facts_total (r : server.Read) (handlers : server.Handlers)
    (hfit : r.extra_keys.val.length + 1 < UScalarTy.Usize.size)
    (hpreds : r.predicates.val.length + r.rules.val.length < UScalarTy.Usize.size)
    (hevals : r.evaluations.val.length + r.rules.val.length < UScalarTy.Usize.size) :
    ∃ b r', server.Read.require_facts r handlers = .ok (b, r') := by
  obtain ⟨keys, hkeys, _, _⟩ := collect_keys_total r.key (alloc.vec.Vec.deref r.extra_keys) hfit
  have hruns : ∀ (rs : List policy.Rule) (ps : alloc.vec.Vec name.Text)
      (es : alloc.vec.Vec policy.Evaluation),
      ps.val.length + rs.length < UScalarTy.Usize.size →
      es.val.length + rs.length < UScalarTy.Usize.size →
      ∃ n b ps' es', n ≤ rs.length + 1 ∧
        Runs (fun s : core.slice.iter.Iter policy.Rule × alloc.vec.Vec name.Text × alloc.vec.Vec policy.Evaluation =>
          server.Read.require_facts_loop.body r.name handlers keys s.1 s.2.1 s.2.2)
          (⟨rs⟩, ps, es) n (.ok (b, ps', es')) := by
    intro rs
    induction rs with
    | nil =>
      intro ps es _ _
      exact ⟨1, true, ps, es, Nat.le_refl _,
        .done (by simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_nil])⟩
    | cons rule rest ih =>
      intro ps es hp he
      obtain ⟨cov, hcov, _⟩ := prefixTest rule.scope r.name
      cases cov with
      | false =>
        obtain ⟨n, b, ps', es', bound, run⟩ := ih ps es (by simp at hp; omega) (by simp at he; omega)
        exact ⟨n + 1, b, ps', es', Nat.succ_le_succ bound,
          .cont (by simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons, hcov]) run⟩
      | true =>
        obtain ⟨sel, hsel, _⟩ := rule_selects_any_exact rule (alloc.vec.Vec.deref keys)
        rw [alloc.vec.Vec.deref] at hsel
        cases sel with
        | false =>
          obtain ⟨n, b, ps', es', bound, run⟩ := ih ps es (by simp at hp; omega) (by simp at he; omega)
          exact ⟨n + 1, b, ps', es', Nat.succ_le_succ bound,
            .cont (by simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons, hcov, hsel]) run⟩
        | true =>
          have hpush_eval : ∀ (es0 : alloc.vec.Vec policy.Evaluation) (ev : policy.Evaluation),
              es0.val.length + 1 < UScalarTy.Usize.size →
              ∃ es1, alloc.vec.Vec.push es0 ev = .ok es1 ∧ es1.val.length = es0.val.length + 1 := by
            intro es0 ev hlt
            refine ⟨⟨es0.val ++ [ev], by rw [List.length_append]; simp; omega⟩, ?_, by rw [List.length_append]; simp⟩
            rw [alloc.vec.Vec.push_eq_ok_iff]
          cases hpred : rule.predicate with
          | none =>
            cases hme : rule.may_error with
            | false =>
              obtain ⟨n, b, ps', es', bound, run⟩ := ih ps es (by simp at hp; omega) (by simp at he; omega)
              exact ⟨n + 1, b, ps', es', Nat.succ_le_succ bound,
                .cont (by simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                  hcov, hsel, hpred, hme]) run⟩
            | true =>
              obtain ⟨es1, hes1, hesl⟩ := hpush_eval es
                { source := rule.source, scope := rule.scope, predicate := none, effect := rule.effect }
                (by simp at he; omega)
              obtain ⟨n, b, ps', es', bound, run⟩ := ih ps es1
                (by simp at hp; omega) (by rw [hesl]; simp at he; omega)
              exact ⟨n + 1, b, ps', es', Nat.succ_le_succ bound,
                .cont (by simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                  hcov, hsel, hpred, hme, nameClone, hes1,
                  core.option.Option.clone]) run⟩
          | some pred =>
            obtain ⟨b1, hb1, _⟩ := contains_exact (alloc.vec.Vec.deref handlers.predicates) pred
            rw [alloc.vec.Vec.deref] at hb1
            cases b1 with
            | false =>
              exact ⟨1, false, ps, es, Nat.succ_le_succ (Nat.zero_le _),
                .done (by simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                  hcov, hsel, hpred, hb1])⟩
            | true =>
              obtain ⟨b2, hb2, _⟩ := contains_exact (alloc.vec.Vec.deref ps) pred
              rw [alloc.vec.Vec.deref] at hb2
              have hps_step : ∃ ps1, (if b2 then Result.ok ps else do
                  let t ← name.Text.Insts.CoreCloneClone.clone pred
                  alloc.vec.Vec.push ps t) = .ok ps1 ∧ ps1.val.length ≤ ps.val.length + 1 := by
                cases b2 with
                | true => exact ⟨ps, rfl, Nat.le_succ _⟩
                | false =>
                  have hlt : ps.val.length + 1 < UScalarTy.Usize.size := by simp at hp; omega
                  refine ⟨⟨ps.val ++ [pred], by rw [List.length_append]; simp; omega⟩, ?_,
                    by rw [List.length_append]; simp⟩
                  simp only [Bool.false_eq_true, ite_false, textClone, bind_ok]
                  rw [alloc.vec.Vec.push_eq_ok_iff]
              obtain ⟨ps1, hps1, hpsl⟩ := hps_step
              cases hme : rule.may_error with
              | false =>
                obtain ⟨n, b, ps', es', bound, run⟩ := ih ps1 es
                  (by simp at hp; omega) (by simp at he; omega)
                exact ⟨n + 1, b, ps', es', Nat.succ_le_succ bound,
                  .cont (by
                    cases b2 <;>
                      simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                        hcov, hsel, hpred, hb1, hb2, hme, textClone] at hps1 ⊢ <;>
                      simp [hps1]) run⟩
              | true =>
                obtain ⟨es1, hes1, hesl⟩ := hpush_eval es
                  { source := rule.source, scope := rule.scope, predicate := some pred, effect := rule.effect }
                  (by simp at he; omega)
                obtain ⟨n, b, ps', es', bound, run⟩ := ih ps1 es1
                  (by simp at hp; omega) (by rw [hesl]; simp at he; omega)
                exact ⟨n + 1, b, ps', es', Nat.succ_le_succ bound,
                  .cont (by
                    cases b2 <;>
                      simp [server.Read.require_facts_loop.body, IteratorSliceIter.next_cons,
                        hcov, hsel, hpred, hb1, hb2, hme, nameClone, hes1,
                        core.option.Option.clone, textClone] at hps1 ⊢ <;>
                      simp [hps1]) run⟩
  obtain ⟨n, b, ps', es', bound, run⟩ := hruns r.rules.val r.predicates r.evaluations hpreds hevals
  have hrun : server.Read.require_facts_loop ⟨r.rules.val⟩ r.name r.predicates r.evaluations handlers keys =
      .ok (b, ps', es') := by
    unfold server.Read.require_facts_loop; exact run.iterate_eq bound
  rw [alloc.vec.Vec.deref] at hkeys
  exact ⟨b, { r with predicates := ps', evaluations := es' },
    by simp [server.Read.require_facts, hkeys, core.slice.iter.iter_eq_ok, hrun]⟩

private theorem authorize_nonbatch_total
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller) (revision : Str)
    (domain1 : name.Text)
    (hnonempty : 0 < plan.operation.val.length)
    (hcheckCap : PlanCheckCap plan)
    (hroom : PlanRoom plan)
    (hopRoom : plan.operation.val.length + 1 < UScalarTy.Usize.size) :
    ∃ answer, (do
      let s3 := alloc.vec.Vec.deref plan.operation
      let o1 ← server.first_credential_denial s3 caller domain1
      match o1 with
      | none =>
        let s4 := alloc.vec.Vec.deref plan.operation
        let b7 ← server.has_missing s4
        if b7
        then let s5 := alloc.vec.Vec.deref rules
             server.Server.zero_match srv method plan s5 domain1
        else
          let s5 := alloc.vec.Vec.deref plan.operation
          let s6 := alloc.vec.Vec.deref rules
          let s7 ← server.Server.boundaries srv
          let o2 ← server.first_static_denial method s5 s6 s7 srv.errors domain1
          match o2 with
          | none =>
            let s8 := alloc.vec.Vec.deref plan.operation
            let s9 := alloc.vec.Vec.deref rules
            let o3 ← server.pending_index method s8 s9 srv.errors
            match o3 with
            | none => server.Server.authorize_settled srv method plan rules caller revision domain1
            | some chosen =>
              let check ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check) plan.operation chosen
              match check.address with
              | request.Address.Unbound =>
                let s10 := alloc.vec.Vec.deref rules
                let b8 ← server.all_pending_share_target method plan chosen s10 srv.errors
                if b8
                then let s11 ← server.check_denial domain1 check
                     Result.ok (core.result.Result.Err s11)
                else let s11 ← server.check_denial domain1 check
                     Result.ok (core.result.Result.Err s11)
              | request.Address.Concrete name1 =>
                let s10 := alloc.vec.Vec.deref rules
                let b8 ← server.all_pending_share_target method plan chosen s10 srv.errors
                if b8
                then
                  let target ← name.Name.Insts.CoreCloneClone.clone name1
                  let s11 := alloc.vec.Vec.deref rules
                  let extra ← server.extra_pending_keys method plan chosen s11 srv.errors
                  let denial ← server.check_denial domain1 check
                  let s12 := alloc.vec.Vec.deref rules
                  let disclose_missing ← server.Server.may_report_missing srv s12 check target
                  let t ← name.Text.Insts.CoreConvertFromShared0Str.from revision
                  let t1 ← name.Text.Insts.CoreCloneClone.clone caller.subject_context
                  let n ← name.Name.Insts.CoreCloneClone.clone target
                  let n1 ← server.acted_on plan target
                  let t2 ← name.Text.Insts.CoreCloneClone.clone check.permission.key
                  let b9 ← server.reports_update_only plan check
                  let rk ← server.pending_kind method
                  let b10 ← server.is_malformed plan
                  let (b11, read) ←
                    server.Read.require_facts
                      {
                        «name» := n, effect := n1, settled := false,
                        revision := t, subject := t1,
                        predicates := alloc.vec.Vec.new name.Text,
                        evaluations := alloc.vec.Vec.new policy.Evaluation,
                        rules, errors := srv.errors, key := t2,
                        denial, «opaque» := b9, disclose_missing,
                        kind := rk, allow_missing := plan.allow_missing,
                        validate_only := plan.validate_only, invalid := b10,
                        extra_keys := extra
                      } srv.handlers
                  if b11
                  then
                    let obligations ← alloc.vec.Vec.push (alloc.vec.Vec.new server.Obligation) (server.Obligation.Predicate t2 target)
                    let obligations1 ← server.maybe_push_item_filter obligations method.item_filter
                    Result.ok (core.result.Result.Ok { obligations := obligations1, next := server.Step.Read read })
                  else Result.ok (core.result.Result.Err read.denial)
                else let s11 ← server.check_denial domain1 check
                     Result.ok (core.result.Result.Err s11)
              | request.Address.Wildcard pattern =>
                let s10 := alloc.vec.Vec.deref plan.operation
                let i ← chosen + (⟨1, by decide⟩ : Std.Usize)
                let s11 := alloc.vec.Vec.deref rules
                let o4 ← server.pending_index_after method s10 i s11 srv.errors
                match o4 with
                | none => server.Server.authorize_pending_wildcard srv method check chosen pattern domain1
                | some «open» =>
                  let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check) plan.operation «open»
                  let s12 ← server.check_denial domain1 c
                  Result.ok (core.result.Result.Err s12)
              | request.Address.Missing _ =>
                let s10 := alloc.vec.Vec.deref rules
                let b8 ← server.all_pending_share_target method plan chosen s10 srv.errors
                if b8
                then let s11 ← server.check_denial domain1 check
                     Result.ok (core.result.Result.Err s11)
                else let s11 ← server.check_denial domain1 check
                     Result.ok (core.result.Result.Err s11)
          | some status => Result.ok (core.result.Result.Err status)
      | some status => Result.ok (core.result.Result.Err status)) = .ok answer ∧
      AnswerHasRoom answer := by
  have hdenOp : ∀ c ∈ plan.operation.val, ∃ st, server.check_denial domain1 c = .ok st :=
    fun c hc => let ⟨st, _, hst, _⟩ := check_denial_ok domain1 c (hcheckCap c hc); ⟨st, hst⟩
  have hpermOp : ∀ c ∈ plan.operation.val, ∃ b, policy.Ceiling.permits caller.credential c.permission = .ok b :=
    fun c _ => permits_total caller.credential c.permission
  have ⟨bnds, hbnd⟩ : ∃ bnds, server.Server.boundaries srv = .ok bnds := by
    unfold server.Server.boundaries; cases srv.projection <;> exact ⟨_, rfl⟩
  have hwithOp : ∀ c ∈ plan.operation.val, ∃ b, server.is_withheld method c bnds = .ok b :=
    fun c _ => is_withheld_total method c bnds
  obtain ⟨o1, ho1⟩ := first_credential_denial_total (alloc.vec.Vec.deref plan.operation) caller domain1 hdenOp hpermOp
  rw [alloc.vec.Vec.deref] at ho1
  cases o1 with
  | some st => exact ⟨.Err st, by simp [ho1], answerRoom_err st⟩
  | none =>
    obtain ⟨hm, hhm, _⟩ := has_missing_exact (alloc.vec.Vec.deref plan.operation)
    rw [alloc.vec.Vec.deref] at hhm
    cases hm with
    | true =>
      obtain ⟨ans, hans, hroomA⟩ := zero_match_total srv method plan (alloc.vec.Vec.deref rules) domain1 hnonempty hdenOp
      rw [alloc.vec.Vec.deref] at hans
      exact ⟨ans, by simp [ho1, hhm, hans], hroomA⟩
    | false =>
      obtain ⟨o2, ho2⟩ := first_static_denial_total method (alloc.vec.Vec.deref plan.operation)
        (alloc.vec.Vec.deref rules) bnds srv.errors domain1 hdenOp hwithOp
      rw [alloc.vec.Vec.deref, alloc.vec.Vec.deref] at ho2
      cases o2 with
      | some st => exact ⟨.Err st, by simp [ho1, hhm, hbnd, ho2], answerRoom_err st⟩
      | none =>
        obtain ⟨o3, ho3, hbound3⟩ := pending_index_total method (alloc.vec.Vec.deref plan.operation)
          (alloc.vec.Vec.deref rules) srv.errors
        rw [alloc.vec.Vec.deref, alloc.vec.Vec.deref] at ho3
        cases o3 with
        | none =>
          obtain ⟨ans, hans, hroomA⟩ := authorize_settled_total srv method plan rules caller revision domain1
            hnonempty hcheckCap hroom
          exact ⟨ans, by simp [ho1, hhm, hbnd, ho2, ho3, hans], hroomA⟩
        | some chosen =>
          have hlt : chosen.val < plan.operation.val.length := hbound3 chosen rfl
          let check := plan.operation.val[chosen.val]
          have hidx : Slice.index_usize plan.operation chosen = .ok check :=
            Slice.index_usize_of_lt plan.operation chosen hlt
          have hcheckMem : check ∈ plan.operation.val := List.getElem_mem hlt
          obtain ⟨denSt, w, hdenSt, _, _, _, _, hres, hspec⟩ := check_denial_ok domain1 check (hcheckCap check hcheckMem)
          cases ha : check.address with
          | Unbound | Missing _ =>
            obtain ⟨b8, hb8⟩ := all_pending_share_target_total method plan chosen (alloc.vec.Vec.deref rules) srv.errors hlt
            rw [alloc.vec.Vec.deref] at hb8
            cases b8 <;> exact ⟨.Err denSt, by simp [ho1, hhm, hbnd, ho2, ho3, hidx, ha, hb8, hdenSt], answerRoom_err denSt⟩
          | Wildcard pattern =>
            have hfit1 : chosen.val + 1 < UScalarTy.Usize.size := by omega
            let next : Std.Usize := ⟨chosen.val + 1, hfit1⟩
            have hadd : chosen + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_of_lt chosen _ hfit1
            obtain ⟨o4, ho4, hbound4⟩ := pending_index_after_total method (alloc.vec.Vec.deref plan.operation)
              (alloc.vec.Vec.deref rules) srv.errors next (by dsimp [next]; omega)
            rw [alloc.vec.Vec.deref, alloc.vec.Vec.deref] at ho4
            cases o4 with
            | none =>
              obtain ⟨ans, hans, hroomA⟩ := authorize_pending_wildcard_total srv method check chosen pattern domain1
                (hcheckCap check hcheckMem)
              exact ⟨ans, by simp [ho1, hhm, hbnd, ho2, ho3, hidx, ha, hadd, ho4, hans], hroomA⟩
            | some openIdx =>
              have hlt4 : openIdx.val < plan.operation.val.length := (hbound4 openIdx rfl).2
              have hidx4 : Slice.index_usize plan.operation openIdx = .ok plan.operation.val[openIdx.val] :=
                Slice.index_usize_of_lt plan.operation openIdx hlt4
              obtain ⟨st4, hst4⟩ := hdenOp plan.operation.val[openIdx.val] (List.getElem_mem hlt4)
              exact ⟨.Err st4, by simp [ho1, hhm, hbnd, ho2, ho3, hidx, ha, hadd, ho4, hidx4, hst4], answerRoom_err st4⟩
          | Concrete target =>
            obtain ⟨b8, hb8⟩ := all_pending_share_target_total method plan chosen (alloc.vec.Vec.deref rules) srv.errors hlt
            rw [alloc.vec.Vec.deref] at hb8
            cases b8 with
            | false =>
              exact ⟨.Err denSt, by simp [ho1, hhm, hbnd, ho2, ho3, hidx, ha, hb8, hdenSt], answerRoom_err denSt⟩
            | true =>
              obtain ⟨extra, hextra, hexLen, hexMem⟩ := extra_pending_keys_total method plan chosen (alloc.vec.Vec.deref rules) srv.errors hlt
              rw [alloc.vec.Vec.deref] at hextra
              obtain ⟨dm, hdm⟩ := may_report_missing_total srv (alloc.vec.Vec.deref rules) check target
              rw [alloc.vec.Vec.deref] at hdm
              have hacted : ∃ n1, server.acted_on plan target = .ok n1 := by
                unfold server.acted_on
                cases plan.target with
                | none => exact ⟨target, nameClone target⟩
                | some a => cases a <;> exact ⟨_, nameClone _⟩
              obtain ⟨n1, hn1⟩ := hacted
              have hruo : ∃ b9, server.reports_update_only plan check = .ok b9 := by
                unfold server.reports_update_only
                cases plan.allow_missing <;> exact ⟨_, rfl⟩
              obtain ⟨b9, hb9⟩ := hruo
              have hpk : ∃ rk, server.pending_kind method = .ok rk := by
                unfold server.pending_kind
                cases method.server_streaming
                · exact read_kind_total method
                · exact ⟨.OpenStream, rfl⟩
              obtain ⟨rk, hrk⟩ := hpk
              have hmal : ∃ b10, server.is_malformed plan = .ok b10 := by
                unfold server.is_malformed
                cases plan.invalid
                · cases plan.target with
                  | none => exact ⟨false, rfl⟩
                  | some a => cases a <;> exact ⟨_, rfl⟩
                · exact ⟨true, rfl⟩
              obtain ⟨b10, hb10⟩ := hmal
              let read0 : server.Read := {
                «name» := target, effect := n1, settled := false,
                revision := revision.bytes, subject := caller.subject_context,
                predicates := alloc.vec.Vec.new name.Text,
                evaluations := alloc.vec.Vec.new policy.Evaluation,
                rules, errors := srv.errors, key := check.permission.key,
                denial := denSt, «opaque» := b9, disclose_missing := dm,
                kind := rk, allow_missing := plan.allow_missing,
                validate_only := plan.validate_only, invalid := b10,
                extra_keys := extra }
              obtain ⟨b11, read1, hreq⟩ := read_require_facts_total read0 srv.handlers
                (by dsimp [read0]; omega)
                (by dsimp [read0]; simp [alloc.vec.Vec.new]; exact rules.bound)
                (by dsimp [read0]; simp [alloc.vec.Vec.new]; exact rules.bound)
              cases b11 with
              | false =>
                exact ⟨.Err read1.denial,
                  by simp [ho1, hhm, hbnd, ho2, ho3, hidx, ha, hb8, nameClone, hextra,
                    hdenSt, hdm, textFrom, textClone, hn1, hb9, hrk, hb10, read0, hreq],
                  answerRoom_err read1.denial⟩
              | true =>
                have hobs_push : alloc.vec.Vec.push (alloc.vec.Vec.new server.Obligation)
                    (server.Obligation.Predicate check.permission.key target) =
                    .ok (vec1 (server.Obligation.Predicate check.permission.key target)) := by
                  rw [alloc.vec.Vec.push_eq_ok_iff]; rfl
                have hobs_fin : ∃ obs1, server.maybe_push_item_filter
                    (vec1 (server.Obligation.Predicate check.permission.key target))
                    method.item_filter = .ok obs1 := by
                          cases hf : method.item_filter with
                  | none => exact ⟨_, maybe_push_item_filter_none _⟩
                  | some p =>
                    refine ⟨vec2 (server.Obligation.Predicate check.permission.key target) (.FilterItems p.key), ?_⟩
                    simp [server.maybe_push_item_filter, textClone, alloc.vec.Vec.push_eq_ok_iff, vec1, vec2]
                obtain ⟨obs1, hobs1⟩ := hobs_fin
                refine ⟨.Ok { obligations := obs1, next := .Read read1 },
                  by simp [ho1, hhm, hbnd, ho2, ho3, hidx, ha, hb8, nameClone, hextra,
                    hdenSt, hdm, textFrom, textClone, hn1, hb9, hrk, hb10, read0, hreq,
                    hobs_push, hobs1], ?_⟩
                apply answerRoom_read
                intro k hk
                have hfields : read1.denial = read0.denial ∧ read1.extra_keys = read0.extra_keys := by
                  unfold server.Read.require_facts at hreq
                  simp only [alloc.vec.Vec.deref, core.slice.iter.iter_eq_ok, bind_ok] at hreq
                  cases hc : server.collect_keys read0.key read0.extra_keys with
                  | ok ks =>
                    simp only [hc, bind_ok] at hreq
                    cases hl : server.Read.require_facts_loop ⟨read0.rules.val⟩ read0.name read0.predicates read0.evaluations srv.handlers ks with
                    | ok res =>
                      simp only [hl, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hreq
                      rw [← hreq.2]; exact ⟨rfl, rfl⟩
                    | fail _ | exhausted => simp only [hl, bind_fail, bind_exhausted] at hreq; cases hreq
                  | fail _ | exhausted => simp only [hc, bind_fail, bind_exhausted] at hreq; cases hreq
                rw [hfields.2] at hk
                rw [hfields.1]
                obtain ⟨d, hd, hkeyEq⟩ := hexMem k hk
                rw [hkeyEq]
                exact hroom check hcheckMem denSt.resource (hres ▸ hspec) d hd

theorem answer_finish_total (answer : core.result.Result server.Proceed server.Status)
    (ansRoom : AnswerHasRoom answer) (o : server.Observation)
    (p : server.Proceed) (hAns : answer = .Ok p) (d : server.Read)
    (hstep : p.next = server.Step.Read d) :
    ∃ fin, server.Read.finish d o = .ok fin := by
  cases answer with
  | Err st => cases hAns
  | Ok p' =>
    injection hAns with hp
    subst p'
    have hroomD : ReadRoom d := ansRoom d hstep
    exact finish_total d o hroomD

theorem authorize_with_aliases_total
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        aliases = .ok result) :
    ∃ answer,
      server.Server.authorize_with_aliases srv caller call revision aliases =
        .ok answer ∧ AnswerHasRoom answer := by
  have hvalid : ∃ v, alias.valid_for_catalog srv.catalog aliases = .ok v := by
    obtain ⟨v, hv, _⟩ := Alias.valid_for_catalog_iff srv.catalog aliases
    exact ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hvalid
  cases v with
  | false =>
    exact ⟨.Err (Handler.unavailable (domainOf srv)),
      authorize_invalid_aliases srv caller call revision aliases hv, answerRoom_err _⟩
  | true =>
    have hdom_empty : KeyStatusCap ServerFlow.emptyText := by
      refine ⟨?_, ?_⟩ <;> decide
    obtain ⟨o, ho, _⟩ := Lookup.rpc srv.catalog call.rpc
    cases o with
    | none =>
      obtain ⟨st, _, hst, _⟩ := denied_empty_supplied_ok (domainOf srv) ServerFlow.emptyText hdom_empty
      exact ⟨.Err st, authorize_unknown_rpc srv caller call revision aliases st hv ho hst,
        answerRoom_err st⟩
    | some method =>
      cases hdisp : method.disposition with
      | Undeclared =>
        obtain ⟨st, _, hst, _⟩ := denied_empty_supplied_ok (domainOf srv) ServerFlow.emptyText hdom_empty
        exact ⟨.Err st, authorize_undeclared srv caller call revision aliases method st hv ho hdisp hst,
          answerRoom_err st⟩
      | Unimplemented =>
        exact ⟨.Err _,
          authorize_unimplemented srv caller call revision aliases method _ hv ho hdisp
            (ServerLaws.unimplemented_exact _), answerRoom_err _⟩
      | HandlerPolicy policyName =>
        obtain ⟨b, hb, _⟩ := contains_exact (alloc.vec.Vec.deref srv.handlers.policies) policyName
        rw [alloc.vec.Vec.deref] at hb
        cases b with
        | true =>
          exact ⟨_, authorize_handler_policy_registered srv caller call revision aliases method
            policyName hv ho hdisp hb, answerRoom_complete _ _⟩
        | false =>
          obtain ⟨st, _, hst, _⟩ := denied_empty_supplied_ok (domainOf srv) ServerFlow.emptyText hdom_empty
          exact ⟨.Err st, authorize_handler_policy_unregistered srv caller call revision aliases
            method policyName st hv ho hdisp hb hst, answerRoom_err st⟩
      | Requirements =>
        have hkey_ex : ∃ key, server.method_key method = .ok key :=
          ⟨_, method_key_exact method⟩
        obtain ⟨key, hkey⟩ := hkey_ex
        have hkeyCap := hKeyCap method key ho hkey
        cases he_req : alloc.vec.Vec.is_empty method.requirements with
        | ok flag =>
          cases flag with
          | true =>
            obtain ⟨st, _, hst, _⟩ := denied_empty_supplied_ok (domainOf srv) key hkeyCap
            exact ⟨.Err st, authorize_empty_requirements srv caller call revision aliases method
              key st hv ho hdisp hkey he_req hst, answerRoom_err st⟩
          | false =>
            cases hrev : core.slice.Slice.is_empty revision.bytes with
            | ok rflag =>
              cases rflag with
              | true =>
                exact ⟨.Err (Handler.unavailable (domainOf srv)),
                  authorize_empty_revision srv caller call revision aliases method key hv ho hdisp
                    hkey he_req hrev, answerRoom_err _⟩
              | false =>
                obtain ⟨gr, hgr⟩ := hGrantsTotal method ho
                cases gr with
                | Err e =>
                  exact ⟨.Err (Handler.unavailable (domainOf srv)),
                    authorize_effective_grants_error srv caller call revision aliases method key e
                      hv ho hdisp hkey he_req hrev hgr, answerRoom_err _⟩
                | Ok rules =>
                  obtain ⟨br, hbr⟩ := hBindTotal method ho
                  cases br with
                  | Err e =>
                    obtain ⟨st, _, hst, _⟩ := denied_empty_supplied_ok (domainOf srv) key hkeyCap
                    exact ⟨.Err st, authorize_bind_error srv caller call revision aliases method
                      key rules e st hv ho hdisp hkey he_req hrev hgr hbr hst, answerRoom_err st⟩
                  | Ok plan =>
                    have hflow := hFlowCap method key plan ho hkey hbr
                    obtain ⟨isB, hisB⟩ := is_batch_exists method plan
                    cases isB with
                    | true =>
                      have ⟨bnds, hbnd⟩ : ∃ bnds, server.Server.boundaries srv = .ok bnds := by
                        unfold server.Server.boundaries; cases srv.projection <;> exact ⟨_, rfl⟩
                      rw [authorize_batch_dispatch srv caller call revision aliases method key rules
                        plan bnds hv ho hdisp hkey he_req hrev hgr hbr hisB hbnd]
                      exact authorize_batch_total srv.catalog method plan caller
                        (alloc.vec.Vec.deref rules) bnds srv.errors srv.handlers (domainOf srv) key
                        hkey hflow
                    | false =>
                      by_cases hop_empty : plan.operation.val.length = 0
                      · have hemp : alloc.vec.Vec.is_empty plan.operation = .ok true := by
                          simp [alloc.vec.Vec.is_empty, List.isEmpty_iff, List.eq_nil_of_length_eq_zero hop_empty]
                        obtain ⟨st, _, hst, _⟩ := denied_empty_supplied_ok (domainOf srv) key hkeyCap
                        exact ⟨.Err st, authorize_empty_operation srv caller call revision aliases
                          method key rules plan st hv ho hdisp hkey he_req hrev hgr hbr hisB hemp hst,
                          answerRoom_err st⟩
                      · have hnonempty : 0 < plan.operation.val.length := Nat.pos_of_ne_zero hop_empty
                        have hempF : alloc.vec.Vec.is_empty plan.operation = .ok false := by
                          simp [alloc.vec.Vec.is_empty, List.isEmpty_iff]
                          intro hnil; rw [hnil] at hop_empty; exact hop_empty rfl
                        obtain ⟨ans, hans, hroomA⟩ := authorize_nonbatch_total srv method plan rules
                          caller revision (domainOf srv) hnonempty hflow.1 hflow.2.1 hflow.2.2.2.2.1
                        cases hf : method.item_filter with
                        | none =>
                          refine ⟨ans, ?_, hroomA⟩
                          cases hsvc : srv.catalog.service <;>
                            simp only [server.Server.authorize_with_aliases, domainOf, hsvc,
                              textFrom, textClone, textAsBytes, hv, bind_ok, ho, hdisp, hkey,
                              he_req, hrev, hgr, hbr, hisB, hempF, hf,
                              core.option.Option.is_some, Bool.false_eq_true, ite_false,
                              core.str.Str.as_bytes_eq_ok, alloc.vec.Vec.deref] at hans ⊢ <;>
                            exact hans
                        | some filt =>
                          obtain ⟨flag, hcr, _⟩ := Rpc.contains_rpc_exact method
                            (alloc.vec.Vec.deref srv.handlers.item_filters)
                          rw [alloc.vec.Vec.deref] at hcr
                          cases flag with
                          | true =>
                            refine ⟨ans, ?_, hroomA⟩
                            cases hsvc : srv.catalog.service <;>
                              simp only [server.Server.authorize_with_aliases, domainOf, hsvc,
                                textFrom, textClone, textAsBytes, hv, bind_ok, ho, hdisp, hkey,
                                he_req, hrev, hgr, hbr, hisB, hempF, hf,
                                core.option.Option.is_some, ite_true, hcr,
                                core.str.Str.as_bytes_eq_ok, alloc.vec.Vec.deref] at hans ⊢ <;>
                              exact hans
                          | false =>
                            have hsrc : Slice.index_usize plan.operation ⟨0, by decide⟩ = .ok plan.operation.val[0] :=
                              Slice.index_usize_of_lt plan.operation ⟨0, by decide⟩ hnonempty
                            obtain ⟨st, _, hst, _⟩ := check_denial_ok (domainOf srv)
                              plan.operation.val[0] (hflow.1 _ (List.getElem_mem hnonempty))
                            refine ⟨.Err st, ?_, answerRoom_err st⟩
                            cases hsvc : srv.catalog.service with
                            | none =>
                              have hst' : server.check_denial (Str.ofBytes [] alias.join._proof_1 alias.join._proof_2).bytes
                                  plan.operation.val[0] = .ok st := by simpa [domainOf, hsvc] using hst
                              simp [server.Server.authorize_with_aliases, hsvc,
                                textFrom, textClone, textAsBytes, hv, ho, hdisp, hkey,
                                he_req, hrev, hgr, hbr, hisB, hempF, hf,
                                core.option.Option.is_some, hcr, hsrc, hst',
                                core.str.Str.as_bytes_eq_ok, alloc.vec.Vec.deref]
                            | some dom =>
                              have hst' : server.check_denial dom plan.operation.val[0] = .ok st := by
                                simpa [domainOf, hsvc] using hst
                              simp [server.Server.authorize_with_aliases, hsvc,
                                textFrom, textClone, textAsBytes, hv, ho, hdisp, hkey,
                                he_req, hrev, hgr, hbr, hisB, hempF, hf,
                                core.option.Option.is_some, hcr, hsrc, hst',
                                core.str.Str.as_bytes_eq_ok, alloc.vec.Vec.deref]
            | fail _ | exhausted => simp [core.slice.Slice.is_empty] at hrev
        | fail _ | exhausted => simp [alloc.vec.Vec.is_empty] at he_req

theorem authorize_with_aliases_finish_total
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (o : server.Observation)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body aliases =
        .ok (.Ok plan) → FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        aliases = .ok result) :
    ∃ answer,
      server.Server.authorize_with_aliases srv caller call revision aliases =
        .ok answer ∧
      AnswerHasRoom answer ∧
      ∀ (p : server.Proceed), answer = .Ok p →
        ∀ (d : server.Read), p.next = server.Step.Read d →
          ∃ fin, server.Read.finish d o = .ok fin := by
  obtain ⟨answer, hAns, hroom⟩ :=
    authorize_with_aliases_total srv caller call revision aliases hKeyCap
      hFlowCap hGrantsTotal hBindTotal
  refine ⟨answer, hAns, hroom, ?_⟩
  intro p hp d hd
  exact answer_finish_total answer hroom o p hp d hd

theorem authorize_total
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok (.Ok plan) →
      FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok result) :
    ∃ answer,
      server.Server.authorize srv caller call revision = .ok answer ∧
      AnswerHasRoom answer := by
  rw [AuthzProof.Server.authorize_uses_empty_aliases]
  exact authorize_with_aliases_total srv caller call revision
    (⟨[], by decide⟩ : Slice alias.Alias) hKeyCap hFlowCap hGrantsTotal
    hBindTotal

theorem authorize_finish_total
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (o : server.Observation)
    (hKeyCap : ∀ method key,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key → KeyStatusCap key)
    (hFlowCap : ∀ method key plan,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      server.method_key method = .ok key →
      request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok (.Ok plan) →
      FlowCap plan key)
    (hGrantsTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, policy.expand.effective_grants srv.catalog srv.policy caller
        srv.projection = .ok result)
    (hBindTotal : ∀ method,
      descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method) →
      ∃ result, request.bind_with_aliases srv.catalog.schema method call.body
        (⟨[], by decide⟩ : Slice alias.Alias) = .ok result) :
    ∃ answer,
      server.Server.authorize srv caller call revision = .ok answer ∧
      AnswerHasRoom answer ∧
      ∀ (p : server.Proceed), answer = .Ok p →
        ∀ (d : server.Read), p.next = server.Step.Read d →
          ∃ fin, server.Read.finish d o = .ok fin := by
  obtain ⟨answer, hAns, hroom⟩ :=
    authorize_total srv caller call revision hKeyCap hFlowCap hGrantsTotal
      hBindTotal
  refine ⟨answer, hAns, hroom, ?_⟩
  intro p hp d hd
  exact answer_finish_total answer hroom o p hp d hd

end AuthzProof.ServerComposition
