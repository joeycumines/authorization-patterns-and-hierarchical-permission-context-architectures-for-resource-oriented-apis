module
public import AuthzProof.VisibleStep

/-! §3.6. The set derivable by the visibility rules agrees, in both
    directions, with the generated root-to-leaf traversal. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Hierarchy

/-- Only names strictly above count as evidence, so it is enough to know those. -/
theorem Reveals.narrow {p c subject n} {known known' : name.Name → Prop} (h : Reveals p c subject known n)
    (sub : ∀ m, Covers m n → m ≠ n → known m → known' m) : Reveals p c subject known' n := by
  rcases h with h | h | ⟨res, r, hr, q, m, hm, a, e1, e2, e3, read, all⟩ | ⟨res, collection, m, par, k⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr (.inl ⟨res, r, hr, q, m, hm, a, e1, e2, e3, read, fun r hr hc => ?_⟩))
    obtain ⟨key, f, t, rt, tg, ⟨x, hx, ap, a1, a2, a3, a4, a5, a6⟩, no⟩ := all r hr hc
    exact ⟨key, f, t, rt, tg, ⟨x, hx, ap, a1, a2, a3, a4, a5, fun g e => by
      obtain ⟨b1, b2, b3⟩ := a6 g e; exact ⟨b1, b2, sub _ b1 b2 b3⟩⟩, no⟩
  · refine .inr (.inr (.inr ⟨res, collection, m, par, sub m (by unfold Covers; rw [par.2]; exact List.take_prefix ..) ?_ k⟩))
    rintro rfl
    have odd := collection.1
    have := congrArg List.length par.2
    rw [List.length_take] at this; split at this <;> omega

theorem Nameable.canonical {p c subject n} (h : Nameable p c subject n) : Canonical n := by
  cases h <;> assumption

theorem nameable_iff {p c subject n} (hn : Canonical n) :
    Nameable p c subject n ↔ n.segments.val = [] ∨ Reveals p c subject (Nameable p c subject) n := by
  constructor
  · intro h
    cases h with
    | root _ eq => exact .inl eq
    | step _ _ sub reason => exact .inr (reason.narrow fun m _ _ k => sub m k)
  · rintro (h | h)
    · exact .root hn h
    · exact .step _ hn (fun _ h => h) h

private def Before (p : Policy) (c : descriptor.Catalog) (who : Str) (scope : name.Name)
    (depth : Nat) (seen : Slice name.Name) :=
  ∀ n, n ∈ seen.val ↔ Covers n scope ∧ n.segments.val.length < depth ∧ Nameable p c who n

private theorem extend {p c who scope depth seen n}
    (prior : Before p c who scope depth seen) (pos : 0 < depth) (le : depth ≤ scope.segments.val.length)
    (valid : Canonical n) (parts : n.segments.val = scope.segments.val.take depth) :
    (Reveals p c who (· ∈ seen.val) n ↔ Nameable p c who n) ∧
    (∀ m, Covers m scope → m.segments.val.length = depth → Canonical m → m = n) ∧
    Covers n scope ∧ n.segments.val.length = depth := by
  have within : Covers n scope := by unfold Covers;rw [parts];exact List.take_prefix ..
  have len : n.segments.val.length = depth := by rw [parts,List.length_take];omega
  refine ⟨⟨?_,?_⟩,?_,within,len⟩
  · exact fun h => .step _ valid (fun x hx => ((prior x).mp hx).2.2) h
  · intro h
    rcases (nameable_iff valid).mp h with root | reveal
    · rw [root,List.length_nil] at len;omega
    refine reveal.narrow fun x above ne hx => (prior x).mpr ⟨above.trans within,?_,hx⟩
    rcases Nat.lt_or_eq_of_le above.length_le with lt | eq
    · omega
    exact (ne ((NameBytes.components_equal hx.canonical valid).mp (above.eq_of_length eq))).elim
  intro m cover length canonical
  apply (NameBytes.components_equal canonical valid).mp
  rw [parts,← length];exact List.prefix_iff_eq_take.mp cover

private abbrev body (p : Policy) (c : descriptor.Catalog) (who : Str) (scope : name.Name)
    (v : Slice name.Name × Std.Usize) :=
  policy.expand.Policy.visible_prefixes_loop.body p c who scope v.1 v.2

theorem visible_prefixes {p} (valid : ScopeNames p) (c : descriptor.Catalog) (who : Str)
    {scope} (h : Canonical scope) :
    ∃ visible, policy.expand.Policy.visible_prefixes p c who scope = .ok visible ∧
      ∀ m, m ∈ visible.val ↔ Covers m scope ∧ Nameable p c who m := by
  let root : name.Name := ⟨Str.ofBytes [],alloc.vec.Vec.new _⟩
  let initial : Slice name.Name := ⟨[root],by change 1 < UScalarTy.Usize.size;decide⟩
  have start : Before p c who scope 1 initial := by
    have ok : Canonical root := .inl ⟨rfl,rfl⟩
    intro m
    change m ∈ [root] ↔ _
    rw [List.mem_singleton]
    refine ⟨fun eq => eq.symm ▸ ⟨List.nil_prefix,Nat.le_refl _,.root ok rfl⟩,?_⟩
    rintro ⟨_,len,nameable⟩
    exact (NameBytes.components_equal nameable.canonical ok).mp (List.length_eq_zero_iff.mp (by omega))
  suffices aux : ∀ (fuel : Nat) (seen : Slice name.Name) (i : Std.Usize),
      Before p c who scope i.val seen → 0 < i.val → seen.val.length ≤ i.val →
      i.val + fuel = UScalarTy.Usize.size →
      ∃ visible, iterate (body p c who scope) fuel (seen,i) = .ok visible ∧
        ∀ m, m ∈ visible.val ↔ Covers m scope ∧ Nameable p c who m by
    have hroot : name.Name.root = .ok root := rfl
    have hpush : alloc.vec.Vec.push (alloc.vec.Vec.new name.Name) root = .ok initial := by
      rw [alloc.vec.Vec.push_of_lt _ _ (by change 0 + 1 < UScalarTy.Usize.size; decide)]
      rfl
    unfold policy.expand.Policy.visible_prefixes
    rw [hroot, bind_ok, hpush, bind_ok]
    have scan (i : Std.Usize) (one : i.val = 1) :
        ∃ visible, policy.expand.Policy.visible_prefixes_loop p c who scope initial i = .ok visible ∧
          ∀ m, m ∈ visible.val ↔ Covers m scope ∧ Nameable p c who m :=
      aux (LoopBound.steps i) initial i (one.symm ▸ start) (by omega)
        (by change 1 ≤ i.val;omega) (by change i.val + (UScalarTy.Usize.size - i.val) = _; have := i.bound;omega)
    exact scan ⟨1,by decide⟩ rfl
  intro fuel
  induction fuel with
  | zero => intro seen i _ _ _ budget;have := i.bound;omega
  | succ fuel ih =>
    intro seen i prior pos size budget
    have cond : i ≤ Slice.len scope.segments ↔ i.val ≤ scope.segments.val.length := by
      change i.val ≤ (Slice.len scope.segments).val ↔ _
      rw [Slice.len_val]
    by_cases le : i.val ≤ scope.segments.val.length
    case neg =>
      have stop : body p c who scope (seen,i) = .ok (.done seen) := by
        simp [body,policy.expand.Policy.visible_prefixes_loop.body,nameSegments,mt cond.mp le]
      exact ⟨_,SchemaRules.iterate_done stop,fun m => by
        rw [prior m];exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h =>
          ⟨h.1,Nat.lt_of_le_of_lt h.1.length_le (Nat.lt_of_not_ge le),h.2⟩⟩⟩
    have room : i.val + 1 < UScalarTy.Usize.size :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans le (NameBytes.limits h).2.2.1) 1) (by decide)
    let j : Std.Usize := ⟨i.val+1,room⟩
    obtain ⟨n,cut,canonical,parts⟩ := NameBytes.prefix_closed h i
    obtain ⟨iff,unique,cover,len⟩ := extend prior pos le canonical parts
    obtain ⟨b,step,yes⟩ := visible_step valid c who canonical
      (xs := seen) (fun x mem => ((prior x).mp mem).2.2.canonical)
    have decides := yes.trans iff
    let next : Slice name.Name := if b then ⟨seen.val ++ [n],by simp;omega⟩ else seen
    have growth : next.val.length ≤ j.val := by unfold next;split <;> simp [j] <;> omega
    have changeSeen : Before p c who scope j.val next := by
      intro m
      have member : m ∈ next.val ↔ m ∈ seen.val ∨ (m = n ∧ b = true) := by
        unfold next;cases b <;> simp
      rw [member,prior m,decides]
      constructor
      · rintro (⟨inScope,earlier,known⟩ | ⟨rfl,known⟩)
        · exact ⟨inScope,Nat.lt_succ_of_lt earlier,known⟩
        exact ⟨cover,by dsimp [j];omega,known⟩
      rintro ⟨inScope,earlier,known⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ earlier) with lt | eq
      · exact .inl ⟨inScope,lt,known⟩
      have same := unique m inScope eq known.canonical
      exact .inr ⟨same,same ▸ known⟩
    have go : body p c who scope (seen,i) = .ok (.cont (next,j)) := by
      simp only [body,policy.expand.Policy.visible_prefixes_loop.body,nameSegments,cond.mpr le,ite_true,
        bind_ok,cut,alloc.vec.Vec.deref_eq,step,SchemaRules.advance_known i j rfl]
      unfold next
      cases b
      · rfl
      rw [ite_eq_left rfl,alloc.vec.Vec.push_of_lt seen n (by omega)];rfl
    rw [SchemaRules.iterate_step go]
    exact ih next j changeSeen (by dsimp [j];omega) growth (by dsimp [j];omega)

theorem nameable {p} (valid : ScopeNames p) (c : descriptor.Catalog) (who : Str)
    {n} (hn : Canonical n) :
    Tests (policy.expand.Policy.is_visible p c who n) (Nameable p c who n) := by
  by_cases root : n.segments.val = []
  · exact ⟨true,by simp [policy.expand.Policy.is_visible,nameIsRoot,root],
      iff_of_true rfl (.root hn root)⟩
  obtain ⟨v,run,all⟩ := visible_prefixes valid c who hn
  have canonical : Known v := fun m mem => ((all m).mp mem).2.canonical
  simp only [policy.expand.Policy.is_visible,nameIsRoot,bind_ok,root,decide_false,Bool.false_eq_true,ite_false,
    run,alloc.vec.Vec.deref_eq]
  exact (contains_name canonical hn).same ((all n).trans (and_iff_right List.prefix_rfl))

theorem hidden {p} (valid : ScopeNames p) (c : descriptor.Catalog) (who : Str)
    (g : policy.Grant) (hg : Canonical g.scope) (direct : Bool) :
    Tests (policy.expand.Policy.is_private_for_subject p c who g direct)
      (Hidden p c who g (direct = true)) := by
  obtain ⟨y,own,holds⟩ := owns_scope g direct
  obtain ⟨z,visible,iff⟩ := nameable valid c who hg
  cases mark : g.private <;> cases y <;> cases z <;>
    simp [Tests,policy.expand.Policy.is_private_for_subject,mark,own,visible,Hidden,← holds,← iff]

#print axioms nameable
#print axioms hidden
end AuthzProof.Grants
