module
public import AuthzProof.Admission
public import AuthzProof.Assignments
public import AuthzProof.Storage
import all Aeneas.Bounded.Capacity

/-!
§3.3. Stored assignments and grants supplied with the authenticated caller
form one ordered roster. A dynamic grant never reuses an earlier origin,
even when all the earlier grant's keys were removed by attenuation.
-/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.Admission AuthzProof.Expansion AuthzProof.Proposition
namespace AuthzProof.Resolver

abbrev Reply := Checked (Slice policy.Rule)

theorem append {p c cred a b xs ys} (left : Compilation p c cred a xs)
    (right : Compilation p c cred b ys) : Compilation p c cred (a ++ b) (xs ++ ys) := by
  induction left with
  | nil => exact right
  | cons expansion _ ih => exact .cons expansion ih

inductive Numbered : Nat → List policy.Grant → List Source → Prop
  | nil : Numbered i [] []
  | cons {origin : Std.Usize} (number : origin.val = i)
      (tail : Numbered (i + 1) gs sources) :
      Numbered i (g :: gs) ((origin, g) :: sources)

theorem Numbered.unique {i gs xs ys} (left : Numbered i gs xs) (right : Numbered i gs ys) :
    xs = ys := by
  induction left generalizing ys with
  | nil => cases right; rfl
  | cons num _ ih =>
    cases right with
    | cons index tail => rw [UScalar.val_inj (num.trans index.symm), ih tail]

theorem Numbered.indices {i gs xs} (h : Numbered i gs xs) :
    xs.map (fun x => x.1.val) = List.range' i gs.length := by
  induction h with
  | nil => rfl
  | cons num _ ih => simp [List.range', num, ih]

theorem stored_indices {p principal i assignments sources}
    (h : Assignments.Roster p principal i assignments sources) :
    sources.map (fun x => x.1.val) = List.range' i sources.length := by
  induction h with
  | nil => rfl
  | skipBinding _ _ ih => exact ih
  | includeBinding num _ _ ih => simp [List.range', num, ih]

def Rejects (valid : policy.Ceiling → Prop) (c : descriptor.Catalog) (p : store.Policy)
    (cred : policy.Ceiling) (direct : Bool) (g : policy.Grant) (e : policy.expand.PolicyError) : Prop :=
  Grant valid c p g direct false (.Err e) ∨
    (Grant valid c p g direct false (.Ok ()) ∧ e = .BroaderThanCeiling ∧
      ∃ k ∈ c.keys.val, UnsafeSite p g cred k)

def Extension (valid : policy.Ceiling → Prop) (c : descriptor.Catalog) (p : store.Policy)
    (cred : policy.Ceiling) (direct : Bool) (gs : List policy.Grant)
    (prior : Slice policy.Rule) : Reply → Prop
  | .Err e => ∃ g, Scan.First (fun g => ∃ e, Rejects valid c p cred direct g e) gs g ∧
      Rejects valid c p cred direct g e
  | .Ok out =>
      (∀ g ∈ gs, Grant valid c p g direct false (.Ok ())) ∧
      ∃ sources more, Numbered prior.val.length gs sources ∧
        Compilation p c cred sources more ∧ out.val = prior.val ++ more

private theorem consistent {valid c} (limit : LimitLaw valid) (resource : ResourceLaw c)
    (bound : Authoring.ServiceBound c) {p cred direct gs prior out}
    (h : Extension valid c p cred direct gs prior (.Ok out)) :
    ∀ g ∈ gs, ¬ ∃ e, Rejects valid c p cred direct g e := by
  obtain ⟨ok, _, more, numbered, compiled, suffix⟩ := h
  clear suffix
  generalize prior.val.length = i at numbered
  induction numbered generalizing more with
  | nil => simp
  | @cons _ _ _ g _ _ _ ih =>
    cases compiled with
    | cons head tail =>
      rw [List.forall_mem_cons] at ok ⊢
      refine ⟨?_, ih ok.2 _ tail⟩
      rintro ⟨_, failed | ⟨_, _, bad⟩⟩
      · cases (check_grant limit resource bound p g direct false).unique ok.1 failed
      · exact head.2.2 bad

private theorem reject_unique {valid c} (limit : LimitLaw valid) (resource : ResourceLaw c)
    (bound : Authoring.ServiceBound c) {p cred d g e e'}
    (left : Rejects valid c p cred d g e) (right : Rejects valid c p cred d g e') : e = e' := by
  have grant := check_grant limit resource bound p g d false
  rcases left with bad | ⟨good, rfl, _⟩ <;> rcases right with bad' | ⟨good', rfl, _⟩
  · exact core.result.Result.Err.inj (grant.unique bad bad')
  · cases grant.unique bad good'
  · cases grant.unique good bad'
  · rfl

private theorem unique {valid c} (limit : LimitLaw valid) (resource : ResourceLaw c)
    (bound : Authoring.ServiceBound c) {p cred d gs prior x y}
    (left : Extension valid c p cred d gs prior x)
    (right : Extension valid c p cred d gs prior y) : x = y := by
  cases x <;> cases y
  · obtain ⟨_, _, _, ns, compiled, lhs⟩ := left
    obtain ⟨_, _, _, ns', compiled', rhs⟩ := right
    cases ns.unique ns'
    cases Assignments.Compilation_unique compiled compiled'
    exact congrArg core.result.Result.Ok (Slice.val_inj (lhs.trans rhs.symm))
  · obtain ⟨_, first, _⟩ := right
    exact (consistent limit resource bound left _ first.mem first.1).elim
  · obtain ⟨_, first, _⟩ := left
    exact (consistent limit resource bound right _ first.mem first.1).elim
  · obtain ⟨_, head, err⟩ := left
    obtain ⟨_, head', err'⟩ := right
    cases head.unique head'
    exact congrArg core.result.Result.Err (reject_unique limit resource bound err err')

private abbrev body (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (d : Bool) := fun (it, rules) =>
  policy.expand.effective_grants_loop.body c p caller.principal caller.subject_context
    caller.credential caller.grants d it rules

private theorem scan {valid c} (limit : LimitLaw valid) (resource : ResourceLaw c)
    (bound : Authoring.ServiceBound c) (reach : Reachability) (p : store.Policy)
    (caller : server.Caller) (d : Bool) (gs : List policy.Grant) (prior : Slice policy.Rule)
    (room : prior.val.length + gs.length < UScalarTy.Usize.size)
    (hnp : ∀ g ∈ gs, g.private = false)
    (hvis : ∀ g ∈ gs, ∃ v, policy.expand.Policy.is_visible p c caller.principal g.scope = .ok v ∧
      policy.expand.Policy.check_grant_privacy p c g v false d = .ok (.Ok ()))
    (hhid : ∀ g ∈ gs, ∀ keys,
      policy.expand.hidden_keys c p caller g true keys = .ok (alloc.vec.Vec.new name.Text)) :
    ∃ n reply, n ≤ gs.length + 1 ∧ Runs (body c p caller d) (⟨gs⟩, prior) n (.ok reply) ∧
      Extension valid c p caller.credential d gs prior reply := by
  induction gs generalizing prior with
  | nil =>
    exact ⟨1, .Ok prior, Nat.le_refl _, .done rfl, by simp, [], [], .nil, .nil, by simp⟩
  | cons g gs ih =>
    simp only [List.length_cons] at room
    have law := check_grant limit resource bound p g d false
    obtain ⟨r, exec, spec⟩ := law.out
    have stop (e) (h : Rejects valid c p caller.credential d g e)
        (step : body c p caller d (⟨g :: gs⟩, prior) = .ok (.done (.Err e))) :
        ∃ n reply, n ≤ (g :: gs).length + 1 ∧
          Runs (body c p caller d) (⟨g :: gs⟩, prior) n (.ok reply) ∧
          Extension valid c p caller.credential d (g :: gs) prior reply :=
      ⟨1, .Err e, by simp, .done step, g, Scan.First.cons.mpr (.inl ⟨rfl, e, h⟩), h⟩
    have hgp : g.private = false := hnp g List.mem_cons_self
    cases r with
    | Err e =>
      apply stop e (.inl spec)
      cases d <;> simp only [body, policy.expand.effective_grants_loop.body,
        core.slice.iter.IteratorSliceIter.next, bind_ok, exec, hgp,
        Bool.false_eq_true, ↓reduceIte] <;> rfl
    | Ok _ =>
      obtain ⟨vis, hvis_eq, hpriv_g⟩ := hvis g List.mem_cons_self
      obtain ⟨expanded, compiled, meaning⟩ :=
        total_of_reach reach p g caller.credential c (alloc.vec.Vec.len prior)
      cases expanded with
      | Err e =>
        apply stop e (.inr ⟨spec, meaning⟩)
        cases d <;> simp only [body, policy.expand.effective_grants_loop.body,
          core.slice.iter.IteratorSliceIter.next, bind_ok, exec, hvis_eq, hpriv_g,
          core.result.Result.Insts.CoreOpsTry.branch, compiled, hgp,
          Bool.false_eq_true, ↓reduceIte] <;> rfl
      | Ok rule =>
        have good : ¬ ∃ e, Rejects valid c p caller.credential d g e := by
          rintro ⟨_, failure | ⟨_, _, bad⟩⟩
          · cases law.unique spec failure
          · exact meaning.2.2 bad
        have hval_empty : rule.hidden = alloc.vec.Vec.new name.Text := by
          cases rule with | mk sc ks ef pr me fr hi so =>
          have : hi.val = [] := meaning.1.2.2.2.2.1
          apply Slice.val_inj
          simpa [alloc.vec.Vec.new] using this
        have hrule_eq : { rule with hidden := alloc.vec.Vec.new name.Text } = rule := by
          cases rule; simpa using hval_empty.symm
        have hhid_g : policy.expand.hidden_keys c p
            { principal := caller.principal, subject_context := caller.subject_context,
              credential := caller.credential, grants := caller.grants } g true
            (alloc.vec.Vec.deref rule.keys) = .ok (alloc.vec.Vec.new name.Text) :=
          hhid g List.mem_cons_self _
        let next : Slice policy.Rule := ⟨prior.val ++ [rule], by simp; omega⟩
        have len : next.val.length = prior.val.length + 1 := by simp [next]
        have push : alloc.vec.Vec.push prior rule = .ok next :=
          alloc.vec.Vec.push_eq_ok_iff.mpr rfl
        have step : body c p caller d (⟨g :: gs⟩, prior) = .ok (.cont (⟨gs⟩, next)) := by
          cases d <;> simp only [body, policy.expand.effective_grants_loop.body,
            core.slice.iter.IteratorSliceIter.next, bind_ok, exec, hvis_eq, hpriv_g,
            core.result.Result.Insts.CoreOpsTry.branch, compiled, hhid_g, hrule_eq, push, hgp,
            Bool.false_eq_true, ↓reduceIte]
        obtain ⟨n, r, budget, trace, result⟩ :=
          ih next (by rw [len]; omega)
            (fun g' hg' => hnp g' (List.mem_cons_of_mem _ hg'))
            (fun g' hg' => hvis g' (List.mem_cons_of_mem _ hg'))
            (fun g' hg' => hhid g' (List.mem_cons_of_mem _ hg'))
        refine ⟨n + 1, r, Nat.succ_le_succ budget, .cont step trace, ?_⟩
        cases r with
        | Err e =>
          obtain ⟨later, first, err⟩ := result
          exact ⟨later, Scan.First.cons.mpr (.inr ⟨good, first⟩), err⟩
        | Ok rules =>
          obtain ⟨rest, sources, more, numbered, tail, eq⟩ := result
          rw [len] at numbered
          exact ⟨List.forall_mem_cons.mpr ⟨spec, rest⟩,
            (prior.len, g) :: sources, rule :: more, .cons rfl numbered, .cons meaning tail,
            by simp [eq, next]⟩

def Identity (caller : server.Caller) : Prop :=
  caller.principal.val ≠ [] ∧ caller.subject_context.val ≠ []

def Meaning (valid : policy.Ceiling → Prop) (c : descriptor.Catalog) (p : store.Policy)
    (caller : server.Caller) (mode : context.Projection) : Reply → Prop :=
  FollowedBy (Check (Identity caller) .InvalidSubject) fun _ =>
  FollowedBy (Check (valid caller.credential) .InvalidResourceType) fun _ =>
  FollowedBy (Assignments.Meaning p c caller) fun prior =>
    Extension valid c p caller.credential
      (match mode with | .Direct => true | .Indexed .. => false) caller.grants.val prior

private theorem extend {valid c} (limit : LimitLaw valid) (resource : ResourceLaw c)
    (bound : Authoring.ServiceBound c) (reach : Reachability)
    (p : store.Policy) (caller : server.Caller) (d : Bool)
    (size : p.bindings.val.length + caller.grants.val.length < UScalarTy.Usize.size)
    (hnp : ∀ g ∈ caller.grants.val, g.private = false)
    (hvis : ∀ g ∈ caller.grants.val, ∃ v,
      policy.expand.Policy.is_visible p c caller.principal g.scope = .ok v ∧
      policy.expand.Policy.check_grant_privacy p c g v false d = .ok (.Ok ()))
    (hhid : ∀ g ∈ caller.grants.val, ∀ keys,
      policy.expand.hidden_keys c p caller g true keys = .ok (alloc.vec.Vec.new name.Text))
    (prior : Slice policy.Rule) (accepted : Assignments.Meaning p c caller (.Ok prior)) :
    Exact (policy.expand.effective_grants_loop ⟨caller.grants.val⟩ c p
      caller.principal caller.subject_context caller.credential caller.grants d prior)
      (Extension valid c p caller.credential d caller.grants.val prior) := by
  obtain ⟨_, roster, compiled⟩ := accepted
  have enough : prior.val.length + caller.grants.val.length < UScalarTy.Usize.size := by
    rw [Assignments.Compilation_length compiled]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add roster.bound (Nat.le_refl _)) size
  obtain ⟨_, reply, budget, run, result⟩ := scan limit resource bound reach p
    caller d caller.grants.val prior enough hnp hvis hhid
  exact .of_total ⟨reply, run.iterate_eq budget, result⟩ (fun _ _ => unique limit resource bound)

def NoCallerPrivacy (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller)
    (mode : context.Projection) : Prop :=
  let d := match mode with | .Direct => true | .Indexed .. => false
  (∀ g ∈ caller.grants.val, ∃ v,
    policy.expand.Policy.is_visible p c caller.principal g.scope = .ok v ∧
    policy.expand.Policy.check_grant_privacy p c g v false d = .ok (.Ok ())) ∧
  (∀ g ∈ caller.grants.val, ∀ keys,
    policy.expand.hidden_keys c p caller g true keys = .ok (alloc.vec.Vec.new name.Text))

theorem effective {valid c} (limit : LimitLaw valid) (resource : ResourceLaw c)
    (bound : Authoring.ServiceBound c) (reach : Reachability)
    (p : store.Policy) (caller : server.Caller) (mode : context.Projection)
    (hpriv : Assignments.NoPrivacyMark c p caller)
    (hcaller : NoCallerPrivacy c p caller mode)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length) :
    Exact (policy.expand.effective_grants c p caller mode) (Meaning valid c p caller mode) := by
  have room := Storage.resolver_capacity p caller stored provided
  have size : p.bindings.val.length + caller.grants.val.length < UScalarTy.Usize.size := room.1
  unfold policy.expand.effective_grants Meaning
  by_cases identity : Identity caller
  · rw [check_pass identity]
    obtain ⟨principal, session⟩ := identity
    simp only [textIsEmpty, principal, session, decide_false, bind_ok, Bool.false_eq_true, ite_false]
    refine Exact.chain (limit caller.credential) (by intros; rfl) ?_
    intro _ _
    have assigned : Exact (policy.expand.assigned c p caller) (Assignments.Meaning p c caller) :=
      ⟨(Assignments.assigned reach c p caller hpriv).imp (fun _ h => h.1),
        Assignments.assigned_iff reach c p caller hpriv⟩
    cases mode <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] <;>
      refine Exact.chain assigned (by intros; rfl) ?_
    · exact extend limit resource bound reach p caller true size hpriv.2 hcaller.1 hcaller.2
    · exact extend limit resource bound reach p caller false size hpriv.2 hcaller.1 hcaller.2
  · apply Exact.of_result (x := .Err .InvalidSubject)
    · by_cases empty : caller.principal.val = []
      · simp [textIsEmpty, empty]
      have session : caller.subject_context.val = [] := Classical.byContradiction
        fun h => identity ⟨empty, h⟩
      simp [textIsEmpty, empty, session]
    · intro r
      simp [FollowedBy, Check, identity]

def Origins (p : store.Policy) (caller : server.Caller) (sources : List Source) : Prop :=
  ∃ stored provided,
    Assignments.Roster p caller.principal 0 p.bindings.val stored ∧
    Numbered stored.length caller.grants.val provided ∧ sources = stored ++ provided

theorem Origins.unique {p caller a b} (h : Origins p caller a) (k : Origins p caller b) :
    a = b := by
  obtain ⟨_, _, s, d, rfl⟩ := h
  obtain ⟨_, _, s', d', rfl⟩ := k
  cases s.unique s'
  cases d.unique d'
  rfl

theorem Origins.distinct {p caller sources} (h : Origins p caller sources) :
    (sources.map (fun x => x.1.val)).Nodup := by
  obtain ⟨stored, _, roster, provided, rfl⟩ := h
  rw [List.map_append, stored_indices roster, provided.indices]
  have seq := List.range'_append_1 (s := 0) (m := stored.length) (n := caller.grants.val.length)
  rw [Nat.zero_add] at seq
  rw [seq]
  exact List.nodup_range'

theorem Meaning.compilation {valid c p caller mode rules}
    (h : Meaning valid c p caller mode (.Ok rules)) :
    ∃ sources, Origins p caller sources ∧ Compilation p c caller.credential sources rules.val := by
  simp only [Meaning, followed_ok] at h
  obtain ⟨_, _, _, _, prior, ⟨stored, roster, assigned⟩, _, provided, _, numbered, compiled, eq⟩ := h
  rw [Assignments.Compilation_length assigned] at numbered
  rw [eq]
  exact ⟨stored ++ provided, ⟨stored, provided, roster, numbered, rfl⟩, append assigned compiled⟩

/-- Proposition 3.1, now starting at the Rust resolver. No compiled
    permission, rule list, or origin assignment is supplied as a premise. -/
theorem expanded_decision {valid c} (limit : LimitLaw valid) (resource : ResourceLaw c)
    (bound : Authoring.ServiceBound c) (reach : Reachability)
    (p : store.Policy) (caller : server.Caller) (mode : context.Projection)
    (hpriv : Assignments.NoPrivacyMark c p caller)
    (hcaller : NoCallerPrivacy c p caller mode)
    (stored : Storage.Addressable 144 p.bindings.val.length)
    (provided : Storage.Addressable 112 caller.grants.val.length)
    {key t} (one : OneMeaning c key)
    (domain : ∃ pattern ∈ key.patterns.val, Hierarchy.Binds pattern t)
    (f : policy.Facts) (errors : policy.ErrorPolicy) :
    (∃ rules, policy.expand.effective_grants c p caller mode = .ok (.Ok rules) ∧
       policy.decide rules key.permission.key t f errors = .ok .Allow) ↔
    (∃ out, Meaning valid c p caller mode (.Ok out)) ∧
      ∃ sources, Origins p caller sources ∧ Direct p caller.credential key t f errors sources := by
  have h := effective limit resource bound reach p caller mode hpriv hcaller stored provided
  constructor
  · rintro ⟨rules, exec, allow⟩
    have spec := (h.iff _).mp exec
    obtain ⟨sources, origin, compiled⟩ := spec.compilation
    exact ⟨⟨rules, spec⟩, sources, origin, (evaluated_iff one domain compiled f errors).mp allow⟩
  · rintro ⟨⟨rules, accepted⟩, _, original, direct⟩
    obtain ⟨_, origin, compiled⟩ := accepted.compilation
    cases original.unique origin
    exact ⟨rules, (h.iff _).mpr accepted, (evaluated_iff one domain compiled f errors).mpr direct⟩

end AuthzProof.Resolver
