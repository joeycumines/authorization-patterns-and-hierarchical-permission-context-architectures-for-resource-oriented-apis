module
public import AuthzProof.Proposition

/-!
Stored bindings at one snapshot. Group membership is tested on the same
subject as direct assignments. Two physical bindings that happen to expand
to identical keys still occupy distinct positions in the roster.
-/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.Proposition AuthzProof.Expansion
namespace AuthzProof.Assignments

def Member (p : store.Policy) (principal : name.Text) : store.Recipient → Prop
  | .Subject id => id = principal
  | .Group group => ∃ link ∈ p.memberships.val, link.group = group ∧ link.subject = principal

theorem member (p : store.Policy) (principal : name.Text) (who : store.Recipient) :
    ∃ b, policy.expand.Policy.member p who principal = .ok b ∧ (b = true ↔ Member p principal who) := by
  cases who with
  | Subject id =>
    refine ⟨decide (id = principal), ?_, by simp [Member]⟩
    by_cases eq : id = principal <;> simp [policy.expand.Policy.member, Lookup.equal, eq]
  | Group group =>
    apply Scan.any (policy.expand.Policy.member_loop.body group principal)
      (fun link => link.group = group ∧ link.subject = principal) rfl _ p.memberships.val
    intro link rest
    by_cases g : link.group = group <;> by_cases s : link.subject = principal <;>
      simp [policy.expand.Policy.member_loop.body, Lookup.equal, g, s]

inductive Roster (p : store.Policy) (principal : name.Text) :
    Nat → List store.Assignment → List Source → Prop
  | nil : Roster p principal i [] []
  | includeBinding {origin : Std.Usize} (number : origin.val = i)
      (hit : Member p principal a.recipient) (later : Roster p principal (i+1) rest sources) :
      Roster p principal i (a :: rest) ((origin, a.grant) :: sources)
  | skipBinding (miss : ¬ Member p principal a.recipient) (later : Roster p principal i rest sources) :
      Roster p principal i (a :: rest) sources

theorem Roster.unique {p principal i xs ss ts} (h : Roster p principal i xs ss)
    (h' : Roster p principal i xs ts) : ss = ts := by
  induction h generalizing ts with
  | nil => cases h'; rfl
  | includeBinding n m _ ih =>
    cases h' with
    | skipBinding => contradiction
    | includeBinding n' _ rest => rw [UScalar.val_inj (n.trans n'.symm), ih rest]
  | skipBinding _ _ ih => cases h' <;> first | contradiction | apply ih; assumption

theorem Roster.bound {p principal i xs ss} (h : Roster p principal i xs ss) :
    ss.length ≤ xs.length := by
  induction h <;> simp_all <;> omega

theorem Compilation_length {p cat cred sources rules}
    (h : Compilation p cat cred sources rules) : rules.length = sources.length := by
  induction h <;> simp_all

theorem Compilation_unique {p cat cred sources rules other}
    (h : Compilation p cat cred sources rules) (h' : Compilation p cat cred sources other) :
    rules = other := by
  induction h generalizing other with
  | nil => cases h'; rfl
  | cons expanded _ ih =>
    cases h' with
    | cons expanded' rest => rw [expanded.unique expanded', ih rest]

def Bad (p : store.Policy) (c : descriptor.Catalog) (caller : server.Caller) (a : store.Assignment) :
    Prop :=
  Member p caller.principal a.recipient ∧
    ∃ k ∈ c.keys.val, UnsafeSite p a.grant caller.credential k

private theorem safe {p c caller i xs sources rules}
    (chosen : Roster p caller.principal i xs sources)
    (compiled : Compilation p c caller.credential sources rules) :
    ∀ a ∈ xs, ¬ Bad p c caller a := by
  induction chosen generalizing rules with
  | nil => simp
  | includeBinding _ _ _ ih =>
    cases compiled with
    | cons expanded tail =>
      rw [List.forall_mem_cons]
      exact ⟨fun bad => expanded.2.2 bad.2, ih tail⟩
  | skipBinding miss _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨fun bad => miss bad.1, ih compiled⟩

abbrev Reply := Checked (Slice policy.Rule)

def Meaning (p : store.Policy) (c : descriptor.Catalog) (caller : server.Caller) : Reply → Prop
  | .Ok rules => ∃ sources, Roster p caller.principal 0 p.bindings.val sources ∧
      Compilation p c caller.credential sources rules.val
  | .Err err => err = .BroaderThanCeiling ∧ ∃ a ∈ p.bindings.val, Bad p c caller a

theorem Meaning.unique {p c caller a b} (h : Meaning p c caller a) (h' : Meaning p c caller b) :
    a = b := by
  cases a <;> cases b <;> simp only [Meaning] at h h'
  · obtain ⟨_, left, compiled⟩ := h
    obtain ⟨_, right, compiled'⟩ := h'
    cases left.unique right
    exact congrArg core.result.Result.Ok (Slice.val_inj (Compilation_unique compiled compiled'))
  · obtain ⟨_, chosen, compiled⟩ := h
    obtain ⟨_, x, mem, bad⟩ := h'
    exact (safe chosen compiled x mem bad).elim
  · obtain ⟨_, chosen, compiled⟩ := h'
    obtain ⟨_, x, mem, bad⟩ := h
    exact (safe chosen compiled x mem bad).elim
  · exact congrArg core.result.Result.Err (h.1.trans h'.1.symm)

private abbrev body (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller) :=
  fun (it, rules) => policy.expand.assigned_loop.body c p.roles p.bindings p.memberships
    p.boundaries p.visible_parents p.ceilings p.as_written_types caller it rules

def NoPrivacyMark (c : descriptor.Catalog) (p : store.Policy) (caller : server.Caller) : Prop :=
  (∀ a ∈ p.bindings.val, ∀ direct keys,
    policy.expand.hidden_keys c p caller a.grant direct keys = .ok (alloc.vec.Vec.new name.Text)) ∧
    (∀ g ∈ caller.grants.val, g.private = false)

private theorem scan (reach : Reachability) (c : descriptor.Catalog) (p : store.Policy)
    (caller : server.Caller) (xs : List store.Assignment) (rules : Slice policy.Rule)
    (room : rules.val.length + xs.length < UScalarTy.Usize.size)
    (hpriv : ∀ a ∈ xs, ∀ direct keys,
      policy.expand.hidden_keys c p caller a.grant direct keys = .ok (alloc.vec.Vec.new name.Text)) :
    ∃ n reply, n ≤ xs.length + 1 ∧
      Runs (body c p caller) (⟨xs⟩, rules) n (.ok reply) ∧
      ((reply = .Err .BroaderThanCeiling ∧ ∃ a ∈ xs, Bad p c caller a) ∨
       ∃ result : Slice policy.Rule, ∃ sources more, reply = .Ok result ∧
         Roster p caller.principal rules.val.length xs sources ∧
         Compilation p c caller.credential sources more ∧ result.val = rules.val ++ more) := by
  induction xs generalizing rules with
  | nil =>
    exact ⟨1, .Ok rules, Nat.le_refl _, .done rfl,
      .inr ⟨rules, [], [], rfl, .nil, .nil, by simp⟩⟩
  | cons a xs ih =>
    simp only [List.length_cons] at room
    obtain ⟨hit, membership, meaning⟩ := member p caller.principal a.recipient
    cases hit with
    | false =>
      have skip : body c p caller (⟨a :: xs⟩, rules) = .ok (.cont (⟨xs⟩, rules)) := by
        simp [body, policy.expand.assigned_loop.body, membership]
      obtain ⟨n, reply, bound, run, result⟩ :=
        ih rules (by omega) (fun b hb => hpriv b (List.mem_cons_of_mem _ hb))
      refine ⟨n+1, reply, Nat.succ_le_succ bound, .cont skip run, ?_⟩
      rcases result with ⟨err, x, mem, bad⟩ | ⟨out, sources, more, eq, roster, compiled, finish⟩
      · exact .inl ⟨err, x, List.mem_cons_of_mem _ mem, bad⟩
      exact .inr ⟨out, sources, more, eq,
        .skipBinding (fun h => Bool.false_ne_true (meaning.mpr h)) roster, compiled, finish⟩
    | true =>
      have applies := meaning.mp rfl
      obtain ⟨outcome, eq, spec⟩ :=
        total_of_reach reach p a.grant caller.credential c (alloc.vec.Vec.len rules)
      cases outcome with
      | Err e =>
        obtain ⟨rfl, conflict⟩ := spec
        refine ⟨1, .Err .BroaderThanCeiling, by omega, .done ?_,
          .inl ⟨rfl, a, List.mem_cons_self, applies, conflict⟩⟩
        simp only [body, policy.expand.assigned_loop.body, core.slice.iter.IteratorSliceIter.next,
          bind_ok, membership, ↓reduceIte, eq]
        rfl
      | Ok rule =>
        have fits : rules.val.length + 1 < UScalarTy.Usize.size := by omega
        let direct : Bool := match a.recipient with | .Subject _ => true | .Group _ => false
        have hmark : ∀ d, policy.expand.hidden_keys c
            { roles := p.roles, bindings := p.bindings, memberships := p.memberships,
              boundaries := p.boundaries, visible_parents := p.visible_parents,
              ceilings := p.ceilings, as_written_types := p.as_written_types } caller a.grant d
            (alloc.vec.Vec.deref rule.keys) = .ok (alloc.vec.Vec.new name.Text) :=
          fun d => hpriv a List.mem_cons_self d _
        have hval_empty : rule.hidden = alloc.vec.Vec.new name.Text := by
          cases rule with | mk sc ks ef pr me fr hi so =>
          have : hi.val = [] := spec.1.2.2.2.2.1
          apply Slice.val_inj
          simpa [alloc.vec.Vec.new] using this
        have hrule_eq : { rule with hidden := alloc.vec.Vec.new name.Text } = rule := by
          cases rule; simpa using hval_empty.symm
        let extended : Slice policy.Rule := ⟨rules.val ++ [rule], by simpa using fits⟩
        have push : alloc.vec.Vec.push rules rule = .ok extended :=
          alloc.vec.Vec.push_eq_ok_iff.mpr rfl
        have step : body c p caller (⟨a :: xs⟩, rules) = .ok (.cont (⟨xs⟩, extended)) := by
          simp only [body, policy.expand.assigned_loop.body, core.slice.iter.IteratorSliceIter.next,
            bind_ok, membership, ↓reduceIte, eq, core.result.Result.Insts.CoreOpsTry.branch]
          cases a.recipient <;> simp only [bind_ok, hmark, hrule_eq, push]
        have len : extended.val.length = rules.val.length + 1 := by simp [extended]
        obtain ⟨n, reply, bound, run, result⟩ :=
          ih extended (by rw [len]; omega) (fun b hb => hpriv b (List.mem_cons_of_mem _ hb))
        refine ⟨n+1, reply, Nat.succ_le_succ bound, .cont step run, ?_⟩
        rcases result with ⟨err, x, mem, bad⟩ | ⟨out, sources, more, result, roster, compiled, finish⟩
        · exact .inl ⟨err, x, List.mem_cons_of_mem _ mem, bad⟩
        rw [len] at roster
        exact .inr ⟨out, (rules.len, a.grant) :: sources, rule :: more, result,
          .includeBinding rfl applies roster, .cons spec compiled, by simp [finish, extended]⟩

theorem assigned (reach : Reachability) (c : descriptor.Catalog) (p : store.Policy)
    (caller : server.Caller) (hpriv : NoPrivacyMark c p caller) :
    ∃ reply, policy.expand.assigned c p caller = .ok reply ∧ Meaning p c caller reply := by
  obtain ⟨_, reply, bound, run, result⟩ :=
    scan reach c p caller p.bindings.val (alloc.vec.Vec.new _) (by simpa using p.bindings.bound) hpriv.1
  refine ⟨reply, run.iterate_eq bound, ?_⟩
  rcases result with ⟨rfl, bad⟩ | ⟨out, sources, more, rfl, roster, compiled, finish⟩
  · exact ⟨rfl, bad⟩
  · exact ⟨sources, roster, by simpa [finish] using compiled⟩

theorem assigned_iff (reach : Reachability) (c : descriptor.Catalog) (p : store.Policy)
    (caller : server.Caller) (hpriv : NoPrivacyMark c p caller) (reply : Reply) :
    policy.expand.assigned c p caller = .ok reply ↔ Meaning p c caller reply := by
  obtain ⟨out, eq, spec⟩ := assigned reach c p caller hpriv
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ spec, spec.unique⟩

end AuthzProof.Assignments
