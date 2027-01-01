module
public import AuthzProof.Selection

/-! §3.3. Only permits are attenuated. Check the narrower sites after
    credential, grant and ancestor ceilings, but never silently drop a
    surviving key to work around a hole in a broader grant. -/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.Selection
namespace AuthzProof.Expansion

def Reachability : Prop :=
  ∀ k s, ∃ b, descriptor.Key.reaches k s = .ok b ∧ (b = true ↔ Hierarchy.ReachKey k s)

abbrev Checked (α : Type) := core.result.Result α policy.expand.PolicyError

private theorem descendants (reach : Reachability) (sites : List policy.ScopedCeiling)
    (s : name.Name) (k : descriptor.Key) :
    let inspect := policy.expand.permitted_loop ⟨sites⟩ s k.permission k.patterns k.permission
    let conflict := ∃ site ∈ sites, Interrupted s k site
    (conflict ∧ inspect = .ok (.Err .BroaderThanCeiling)) ∨
    (¬ conflict ∧ inspect = .ok (.Ok true)) := by
  let body := policy.expand.permitted_loop.body s k.permission k.patterns k.permission
  induction sites with
  | nil => exact .inr ⟨by simp, rfl⟩
  | cons site rest ih =>
    obtain ⟨a, cover, ha⟩ := prefixTest s site.scope
    obtain ⟨b, permit, hb⟩ := Selectors.permits textEquality site.ceiling k.permission
    obtain ⟨c, canBind, hc⟩ := reach k site.scope
    have step :
        (Interrupted s k site ∧ body ⟨site :: rest⟩ = .ok (.done (.Err .BroaderThanCeiling))) ∨
        (¬ Interrupted s k site ∧ body ⟨site :: rest⟩ = .ok (.cont ⟨rest⟩)) := by
      simp only [body, policy.expand.permitted_loop.body, core.slice.iter.IteratorSliceIter.next,
        bind_ok, cover, permit, canBind, Interrupted, ← ha, ← hb, ← hc]
      cases a <;> cases b <;> cases c <;> simp
    dsimp [body] at step
    have at_head : (∃ x ∈ site :: rest, Interrupted s k x) ↔
        Interrupted s k site ∨ ∃ x ∈ rest, Interrupted s k x := by simp
    dsimp only
    unfold policy.expand.permitted_loop loop
    simp only [show LoopBound.steps (⟨site :: rest⟩ : core.slice.iter.Iter policy.ScopedCeiling)
        = rest.length + 1 + 1 from rfl, at_head]
    rw [iterate]
    rcases step with ⟨yes, stop⟩ | ⟨no, more⟩
    · exact .inl ⟨.inl yes, by rw [stop]⟩
    · rw [more]
      simp only [no, false_or]
      exact ih

theorem attenuation (reach : Reachability) (sites : Slice policy.ScopedCeiling) (g : policy.Grant)
    (k : descriptor.Key) (cred : policy.Ceiling) :
    let outcome := policy.expand.permitted g k cred sites
    (Conflict sites.val g cred k ∧ outcome = .ok (.Err .BroaderThanCeiling)) ∨
    (¬ Kept sites.val g cred k ∧ outcome = .ok (.Ok false)) ∨
    (Kept sites.val g cred k ∧ ¬ Conflict sites.val g cred k ∧ outcome = .ok (.Ok true)) := by
  obtain ⟨d, delegated, hd⟩ := Selectors.permits textEquality cred k.permission
  obtain ⟨a, own, ha⟩ := Selectors.permits textEquality g.ceiling k.permission
  obtain ⟨s, above, hs⟩ := Selection.survives sites g.scope k.permission
  have check := descendants reach sites.val g.scope k
  have cmp : policy.Effect.Insts.CoreCmpPartialEqEffect.eq g.effect .Forbid =
      .ok (match g.effect with | .Permit => false | .Forbid => true) := by
    cases g.effect <;> rfl
  simp only [policy.expand.permitted, cmp, bind_ok, delegated, own, above, Kept, Conflict, Limited, ← hd, ← ha, ← hs]
  cases g.effect with
  | Forbid => simp
  | Permit =>
    cases d <;> cases a <;> cases s <;> simp
    simpa using check

def Eligible (p : policy.document.Policy) (g : policy.Grant) (k : descriptor.Key) : Prop :=
  Hierarchy.ReachKey k g.scope ∧ Selected p g k.permission

def Included (p : policy.document.Policy) (sites : List policy.ScopedCeiling) (g : policy.Grant) (cred : policy.Ceiling)
    (k : descriptor.Key) : Prop := Eligible p g k ∧ Kept sites g cred k

def UnsafeSite (p : policy.document.Policy) (sites : List policy.ScopedCeiling) (g : policy.Grant) (cred : policy.Ceiling)
    (k : descriptor.Key) : Prop := Eligible p g k ∧ Conflict sites g cred k

/-- The selected subsequence, in descriptor order, with no lost key or
    extra occurrence. This is a relation, not an expansion function. -/
inductive Ordered (selected : descriptor.Key → Prop) :
    List descriptor.Key → List Str → Prop
  | nil : Ordered selected [] []
  | keep (yes : selected k) (tail : Ordered selected ks keys) :
    Ordered selected (k :: ks) (k.permission.key :: keys)
  | drop (no : ¬ selected k) (tail : Ordered selected ks keys) :
    Ordered selected (k :: ks) keys

theorem Ordered.unique {selected ks a b} (left : Ordered selected ks a) (right : Ordered selected ks b) :
    a = b := by
  induction left generalizing b <;> cases right <;> first | rfl | contradiction | grind

theorem Ordered.membership {selected ks keys} (h : Ordered selected ks keys) (name : Str) :
    name ∈ keys ↔ ∃ k ∈ ks, k.permission.key = name ∧ selected k := by
  induction h with
  | nil => simp
  | keep yes _ ih => simp [ih, yes, eq_comm]
  | drop no _ ih => simp [ih, no]

def Metadata (g : policy.Grant) (id : Std.Usize) (r : policy.Rule) : Prop :=
  r.scope = g.scope ∧ r.effect = g.effect ∧ r.predicate = g.predicate ∧
  r.may_error = g.may_error ∧ r.hidden = false ∧ r.source = id ∧
  (r.final_rule = true ↔ g.effect = .Forbid ∧ g.predicate = none ∧ g.may_error = false)

def Expanded (p : policy.document.Policy) (sites : List policy.ScopedCeiling) (g : policy.Grant) (cred : policy.Ceiling)
    (catalog : List descriptor.Key) (id : Std.Usize) (rule : policy.Rule) : Prop :=
  Metadata g id rule ∧ Ordered (Included p sites g cred) catalog rule.keys.val ∧
    ¬ ∃ k ∈ catalog, UnsafeSite p sites g cred k

theorem Expanded.unique {p sites g cred catalog id r r'} (h : Expanded p sites g cred catalog id r)
    (h' : Expanded p sites g cred catalog id r') : r = r' := by
  have eq := Slice.val_inj (h.2.1.unique h'.2.1)
  have left := h.1
  have right := h'.1
  cases r; cases r'
  unfold Metadata at left right
  grind

private abbrev body (p : policy.document.Policy) (sites : Slice policy.ScopedCeiling) (g : policy.Grant) (cred : policy.Ceiling)
    (id : Std.Usize) :=
  fun (it, keys) => policy.expand.Policy.expand_loop.body p g cred sites id it keys

private theorem finished (p : policy.document.Policy) (sites : Slice policy.ScopedCeiling) (g : policy.Grant) (cred : policy.Ceiling)
    (id : Std.Usize) (keys : Slice Str) :
    ∃ r, body p sites g cred id (⟨[]⟩, keys) = .ok (.done (.Ok r)) ∧
      Metadata g id r ∧ r.keys = keys := by
  have copy : core.option.Option.clone alloc.string.CloneString g.predicate =
      .ok g.predicate :=
    core.option.Option.clone_eq_self_iff.mpr (fun x _ => textClone x)
  simp only [body, policy.expand.Policy.expand_loop.body, core.slice.iter.IteratorSliceIter.next,
    bind_ok, nameClone, copy]
  have no : policy.Effect.Insts.CoreCmpPartialEqEffect.eq .Permit .Forbid = .ok false := rfl
  have yes : policy.Effect.Insts.CoreCmpPartialEqEffect.eq .Forbid .Forbid = .ok true := rfl
  cases hf : g.effect <;> cases hp : g.predicate <;>
    simp [policy.expand.is_final, core.option.Option.is_none, Metadata, hf, hp, no, yes]

private theorem step (reach : Reachability) (p : policy.document.Policy) (sites : Slice policy.ScopedCeiling) (g : policy.Grant)
    (cred : policy.Ceiling) (id : Std.Usize) (k : descriptor.Key) (ks : List descriptor.Key)
    (keys : Slice Str) (room : keys.val.length + 1 < UScalarTy.Usize.size) :
    let next := body p sites g cred id (⟨k :: ks⟩, keys)
    (UnsafeSite p sites.val g cred k ∧ next = .ok (.done (.Err .BroaderThanCeiling))) ∨
    (¬ UnsafeSite p sites.val g cred k ∧
      ((¬ Included p sites.val g cred k ∧ next = .ok (.cont (⟨ks⟩, keys))) ∨
        (Included p sites.val g cred k ∧ ∃ updated, next = .ok (.cont (⟨ks⟩, updated)) ∧
          updated.val = keys.val ++ [k.permission.key]))) := by
  obtain ⟨b, bindable, domain⟩ := reach k g.scope
  obtain ⟨s, selected, action⟩ := Selection.grant p g k.permission
  simp only [body, policy.expand.Policy.expand_loop.body, core.slice.iter.IteratorSliceIter.next,
    bind_ok, bindable, selected, UnsafeSite, Included, Eligible, ← action, ← domain]
  cases b with
  | false => simp
  | true =>
    cases s with
    | false => simp
    | true =>
      rcases attenuation reach sites g k cred with ⟨bad, err⟩ | ⟨no, drop⟩ | ⟨keep, safe, yes⟩
      · exact .inl ⟨⟨⟨rfl, rfl⟩, bad⟩, by rw [err]; rfl⟩
      · have safe : ¬ Conflict sites.val g cred k := fun h => no (.inr h.1)
        exact .inr ⟨fun h => safe h.2, .inl ⟨fun h => no h.2, by rw [drop]; rfl⟩⟩
      · refine .inr ⟨fun h => safe h.2,
          .inr ⟨⟨⟨rfl, rfl⟩, keep⟩, ⟨keys.val ++ [k.permission.key], by simpa using room⟩, ?_, rfl⟩⟩
        simp [yes, core.result.Result.Insts.CoreOpsTry.branch, textClone,
          alloc.vec.Vec.push_of_lt keys k.permission.key room]

private def Suffix (p : policy.document.Policy) (sites : Slice policy.ScopedCeiling) (g : policy.Grant) (cred : policy.Ceiling)
    (id : Std.Usize) (ks : List descriptor.Key) (keys : Slice Str) (r : policy.Rule) : Prop :=
  Metadata g id r ∧ (∃ more, Ordered (Included p sites.val g cred) ks more ∧ r.keys.val = keys.val ++ more) ∧
    ¬ ∃ k ∈ ks, UnsafeSite p sites.val g cred k

private theorem scan (reach : Reachability) (p : policy.document.Policy) (sites : Slice policy.ScopedCeiling) (g : policy.Grant)
    (cred : policy.Ceiling) (id : Std.Usize) (ks : List descriptor.Key)
    (keys : Slice Str) (room : keys.val.length + ks.length < UScalarTy.Usize.size) :
    ∃ n reply, n ≤ ks.length + 1 ∧ Runs (body p sites g cred id) (⟨ks⟩, keys) n (.ok reply) ∧
      ((reply = .Err .BroaderThanCeiling ∧ ∃ k ∈ ks, UnsafeSite p sites.val g cred k) ∨
       (∃ r, reply = .Ok r ∧ Suffix p sites g cred id ks keys r)) := by
  induction ks generalizing keys with
  | nil =>
    obtain ⟨r, eq, metadata, same⟩ := finished p sites g cred id keys
    exact ⟨1, _, Nat.le_refl _, .done eq,
      .inr ⟨r, rfl, metadata, ⟨[], .nil, by simp [same]⟩, by simp⟩⟩
  | cons k ks ih =>
    simp only [List.length_cons] at room
    rcases step reach p sites g cred id k ks keys (by omega) with ⟨bad, halt⟩ | ⟨safe, proceed⟩
    · exact ⟨1, _, by omega, .done halt, .inl ⟨rfl, k, List.mem_cons_self, bad⟩⟩
    rcases proceed with ⟨drop, skip⟩ | ⟨keep, updated, push, order⟩
    · obtain ⟨n, reply, bound, run, result⟩ := ih keys (by omega)
      refine ⟨n + 1, reply, Nat.succ_le_succ bound, .cont skip run, ?_⟩
      rcases result with ⟨err, x, mem, bad⟩ | ⟨r, eq, metadata, ⟨more, seq, names⟩, ok⟩
      · exact .inl ⟨err, x, List.mem_cons_of_mem _ mem, bad⟩
      exact .inr ⟨r, eq, metadata, ⟨more, .drop drop seq, names⟩, by simp_all⟩
    · have room' : updated.val.length + ks.length < UScalarTy.Usize.size := by
        rw [order, List.length_append, List.length_singleton]
        omega
      obtain ⟨n, reply, bound, run, result⟩ := ih updated room'
      refine ⟨n + 1, reply, Nat.succ_le_succ bound, .cont push run, ?_⟩
      rcases result with ⟨err, x, mem, bad⟩ | ⟨r, eq, metadata, ⟨more, seq, names⟩, ok⟩
      · exact .inl ⟨err, x, List.mem_cons_of_mem _ mem, bad⟩
      exact .inr ⟨r, eq, metadata, ⟨_, .keep keep seq, by simp [names, order]⟩, by simp_all⟩

def Meaning (p : policy.document.Policy) (sites : List policy.ScopedCeiling) (g : policy.Grant) (cred : policy.Ceiling)
    (catalog : descriptor.Catalog) (id : Std.Usize) : Checked policy.Rule → Prop
  | .Err e => e = .BroaderThanCeiling ∧ ∃ k ∈ catalog.keys.val, UnsafeSite p sites g cred k
  | .Ok r => Expanded p sites g cred catalog.keys.val id r

theorem total_of_reach (reach : Reachability) (p : policy.document.Policy) (sites : Slice policy.ScopedCeiling) (g : policy.Grant)
    (cred : policy.Ceiling) (catalog : descriptor.Catalog) (id : Std.Usize) :
    ∃ r, policy.expand.Policy.expand p catalog g cred sites id = .ok r ∧
      Meaning p sites.val g cred catalog id r := by
  have room : (alloc.vec.Vec.new Str).val.length + catalog.keys.val.length <
      UScalarTy.Usize.size := by simpa using catalog.keys.bound
  obtain ⟨_, reply, bound, run, result⟩ :=
    scan reach p sites g cred id catalog.keys.val (alloc.vec.Vec.new _) room
  refine ⟨reply, run.iterate_eq bound, ?_⟩
  rcases result with ⟨rfl, bad⟩ | ⟨r, rfl, metadata, ⟨more, seq, names⟩, safe⟩
  · exact ⟨rfl, bad⟩
  · exact ⟨metadata, by simpa [names] using seq, safe⟩

theorem exact_of_reach (reach : Reachability) (p : policy.document.Policy) (sites : Slice policy.ScopedCeiling) (g : policy.Grant)
    (cred : policy.Ceiling) (catalog : descriptor.Catalog) (id : Std.Usize) (reply : Checked policy.Rule) :
    policy.expand.Policy.expand p catalog g cred sites id = .ok reply ↔
      Meaning p sites.val g cred catalog id reply := by
  obtain ⟨actual, eq, spec⟩ := total_of_reach reach p sites g cred catalog id
  rw [eq, Result.ok.injEq]
  constructor
  · rintro rfl; exact spec
  · intro h
    cases actual <;> cases reply <;> simp only [Meaning] at spec h
    · exact congrArg core.result.Result.Ok (spec.unique h)
    · exact (spec.2.2 h.2).elim
    · exact (h.2.2 spec.2).elim
    · exact congrArg core.result.Result.Err (spec.1.trans h.1.symm)

end AuthzProof.Expansion
