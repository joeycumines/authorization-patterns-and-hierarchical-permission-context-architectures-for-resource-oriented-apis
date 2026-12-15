module
public import AuthzProof.Authoring
public import Aeneas.Bounded.Capacity
import all Aeneas.Bounded.Capacity

/-! The role portion of capability review (§§3.3, 3.7). Held keys are
    selected as permits. Diagnostics use the stricter authoring rules. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.RoleDiff

def RuntimeValid (c : descriptor.Catalog) (r : store.Role) : Prop :=
  r.selectors.val ≠ [] ∧
    ∀ s ∈ r.selectors.val, ¬ ∃ e, Authoring.SelectorError c false s e

def Selected (r : store.Role) (k : descriptor.Key) : Prop :=
  ∃ s ∈ r.selectors.val, Selectors.Selects s k.permission .Permit

/-- Every selected descriptor occurrence, in declaration order, provided
    the entire role is valid for runtime use. -/
def Held (c : descriptor.Catalog) (r : store.Role) (keys : List name.Text) : Prop :=
  (RuntimeValid c r ∧ Expansion.Ordered (Selected r) c.keys.val keys) ∨
    (¬ RuntimeValid c r ∧ keys = [])

/-- Exactly the left-hand occurrences absent from the right, in left order. -/
inductive Difference : List name.Text → List name.Text → List name.Text → Prop
  | nil : Difference [] right []
  | keep (absent : x ∉ right) (tail : Difference xs right keys) :
      Difference (x :: xs) right (x :: keys)
  | drop (present : x ∈ right) (tail : Difference xs right keys) :
      Difference (x :: xs) right keys

/-- Every invalid selector contributes its reason and physical index.
    Valid selectors advance that index too. -/
inductive InvalidSelectors (c : descriptor.Catalog) :
    Nat → List policy.Selector → List policy.evolution.SelectorIssue → Prop
  | nil : InvalidSelectors c start [] []
  | report (bad : Authoring.SelectorError c true s reason) (position : index.val = start)
      (tail : InvalidSelectors c (start + 1) xs issues) :
      InvalidSelectors c start (s :: xs) (.Invalid index reason :: issues)
  | skip (good : ¬ ∃ e, Authoring.SelectorError c true s e)
      (tail : InvalidSelectors c (start + 1) xs issues) :
      InvalidSelectors c start (s :: xs) issues

def Issues (c : descriptor.Catalog) (r : store.Role)
    (issues : List policy.evolution.SelectorIssue) : Prop :=
  match r.selectors.val with
  | [] => issues = [.EmptySelection]
  | s :: xs => InvalidSelectors c 0 (s :: xs) issues

theorem Held.unique {c r a b} (ha : Held c r a) (hb : Held c r b) : a = b := by
  rcases ha with ⟨valid, order⟩ | ⟨invalid, rfl⟩
  · rcases hb with ⟨_, order'⟩ | ⟨invalid, _⟩
    · exact order.unique order'
    · exact (invalid valid).elim
  · rcases hb with ⟨valid, _⟩ | ⟨_, rfl⟩
    · exact (invalid valid).elim
    · rfl

theorem Held.mem_iff {c r keys} (held : Held c r keys) (key : name.Text) :
    key ∈ keys ↔ RuntimeValid c r ∧
      ∃ k ∈ c.keys.val, k.permission.key = key ∧ Selected r k := by
  rcases held with ⟨valid, order⟩ | ⟨invalid, rfl⟩
  · simp [order.membership, valid]
  · simp [invalid]

theorem Held.invalid_type {c r keys} (held : Held c r keys)
    {s : policy.Selector} (member : s ∈ r.selectors.val)
    (bad : ¬ Authoring.ValidResource c s.resource) : keys = [] := by
  rcases held with ⟨valid, _⟩ | ⟨_, empty⟩
  · exact (valid.2 s member ⟨.InvalidResourceType, bad⟩).elim
  · exact empty

theorem Held.length_le {c r keys} (held : Held c r keys) :
    keys.length ≤ c.keys.val.length := by
  rcases held with ⟨_, order⟩ | ⟨_, rfl⟩
  · generalize c.keys.val = entries at order
    induction order with
    | nil => exact Nat.le_refl _
    | keep _ _ ih => exact Nat.succ_le_succ ih
    | drop _ _ ih => exact Nat.le_succ_of_le ih
  · exact Nat.zero_le _

private theorem ordered_congr {p q : descriptor.Key → Prop} {entries keys}
    (order : Expansion.Ordered p entries keys) (pointwise : ∀ k ∈ entries, p k ↔ q k) :
    Expansion.Ordered q entries keys := by
  induction order with
  | nil => exact .nil
  | keep yes _ ih =>
    exact .keep ((pointwise _ List.mem_cons_self).mp yes)
      (ih (fun k mem => pointwise k (List.mem_cons_of_mem _ mem)))
  | drop no _ ih =>
    exact .drop (fun yes => no ((pointwise _ List.mem_cons_self).mpr yes))
      (ih (fun k mem => pointwise k (List.mem_cons_of_mem _ mem)))

/-- Inserting a retired operation anywhere in a runtime-valid role preserves
    the exact key list. -/
theorem Held.insert_retired_operation {c r r' keys} (held : Held c r keys)
    (valid : RuntimeValid c r) (before after : List policy.Selector)
    (resource : policy.ResourceType) (op : name.Text)
    (old : r.selectors.val = before ++ after)
    (new : r'.selectors.val = before ++ ⟨resource, .Operation op⟩ :: after)
    (typeOK : Authoring.ValidResource c resource) (spelling : Authoring.LowerCamel op)
    (retired : ¬ Authoring.Declared c ⟨resource, .Operation op⟩) :
    Held c r' keys := by
  let added : policy.Selector := ⟨resource, .Operation op⟩
  have member (s : policy.Selector) :
      s ∈ r'.selectors.val ↔ s = added ∨ s ∈ r.selectors.val := by
    simp only [old, new, List.mem_append, List.mem_cons, added]
    grind
  have good : ¬ ∃ e, Authoring.SelectorError c false added e := by
    rintro ⟨e, issue⟩
    cases e <;> simp_all [Authoring.SelectorError, Authoring.InvalidAction, added]
  have valid' : RuntimeValid c r' := by
    refine ⟨?_, ?_⟩
    · intro empty
      have present := (member added).mpr (.inl rfl)
      rw [empty] at present
      cases present
    · intro s present
      rcases (member s).mp present with rfl | original
      · exact good
      · exact valid.2 _ original
  rcases held with ⟨_, order⟩ | ⟨invalid, _⟩
  · refine .inl ⟨valid', ordered_congr order ?_⟩
    intro k mem
    constructor
    · rintro ⟨s, original, selects⟩
      exact ⟨s, (member s).mpr (.inr original), selects⟩
    · rintro ⟨s, present, selects⟩
      rcases (member s).mp present with rfl | original
      · exact (retired ⟨k, mem, selects⟩).elim
      · exact ⟨s, original, selects⟩
  · exact (invalid valid).elim

theorem Difference.unique {left right a b} (ha : Difference left right a)
    (hb : Difference left right b) : a = b := by
  induction ha generalizing b <;> cases hb <;> first | rfl | contradiction | grind

theorem Difference.mem_iff {left right result} (diff : Difference left right result)
    (key : name.Text) : key ∈ result ↔ key ∈ left ∧ key ∉ right := by
  induction diff with
  | nil => simp
  | keep absent _ ih => simp only [List.mem_cons, ih]; grind
  | drop present _ ih => simp only [List.mem_cons, ih]; grind

theorem Difference.sublist {left right result} (diff : Difference left right result) :
    List.Sublist result left := by
  induction diff with
  | nil => exact .slnil
  | keep _ _ ih => exact .cons_cons _ ih
  | drop _ _ ih => exact .cons _ ih

theorem InvalidSelectors.unique {c start xs a b} (ha : InvalidSelectors c start xs a)
    (hb : InvalidSelectors c start xs b) : a = b := by
  induction ha generalizing b with
  | nil => cases hb; rfl
  | report bad position _ ih =>
    cases hb with
    | report bad' position' tail' =>
      cases Authoring.selector_error_unique bad bad'
      cases UScalar.val_inj (position.trans position'.symm)
      rw [ih tail']
    | skip good _ => exact (good ⟨_, bad⟩).elim
  | skip good _ ih =>
    cases hb with
    | report bad _ _ => exact (good ⟨_, bad⟩).elim
    | skip _ tail' => exact ih tail'

theorem Issues.unique {c r a b} (ha : Issues c r a) (hb : Issues c r b) : a = b := by
  cases entries : r.selectors.val with
  | nil =>
    simp only [Issues, entries] at ha hb
    exact ha.trans hb.symm
  | cons s xs =>
    simp only [Issues, entries] at ha hb
    exact ha.unique hb

theorem InvalidSelectors.length_le {c start xs result}
    (law : InvalidSelectors c start xs result) : result.length ≤ xs.length := by
  induction law with
  | nil => exact Nat.le_refl _
  | report _ _ _ ih => exact Nat.succ_le_succ ih
  | skip _ _ ih => exact Nat.le_succ_of_le ih

theorem Issues.length_le {c r result} (law : Issues c r result) :
    result.length ≤ max 1 r.selectors.val.length := by
  cases entries : r.selectors.val with
  | nil =>
    simp only [Issues, entries] at law
    simp [law]
  | cons s xs =>
    simp only [Issues, entries] at law
    exact Nat.le_trans law.length_le (Nat.le_max_right ..)

private def IssueAt (c : descriptor.Catalog) (start : Nat) (xs : List policy.Selector)
    (index : Std.Usize) (reason : policy.expand.PolicyError) : Prop :=
  ∃ before s after, xs = before ++ s :: after ∧ index.val = start + before.length ∧
    Authoring.SelectorError c true s reason

private theorem issueAt_cons {c start s xs index reason} :
    IssueAt c start (s :: xs) index reason ↔
      (index.val = start ∧ Authoring.SelectorError c true s reason) ∨
        IssueAt c (start + 1) xs index reason := by
  constructor
  · rintro ⟨before, found, after, eq, position, bad⟩
    cases before with
    | nil => cases eq; exact .inl ⟨position, bad⟩
    | cons first before =>
      simp only [List.cons_append, List.cons.injEq] at eq
      exact .inr ⟨before, found, after, eq.2, by simp only [List.length_cons] at position; omega, bad⟩
  · rintro (⟨position, bad⟩ | ⟨before, found, after, eq, position, bad⟩)
    · exact ⟨[], s, xs, rfl, position, bad⟩
    · exact ⟨s :: before, found, after, by simp [eq],
        by simp only [List.length_cons]; omega, bad⟩

private theorem invalidSelectors_mem {c start xs result} (law : InvalidSelectors c start xs result)
    (index : Std.Usize) (reason : policy.expand.PolicyError) :
    policy.evolution.SelectorIssue.Invalid index reason ∈ result ↔
      IssueAt c start xs index reason := by
  induction law with
  | nil =>
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨before, _, _, eq, _, _⟩
    cases before <;> simp at eq
  | report bad position _ ih =>
    rw [List.mem_cons, ih, issueAt_cons]
    constructor
    · rintro (eq | later)
      · cases eq; exact .inl ⟨position, bad⟩
      · exact .inr later
    · rintro (⟨position', bad'⟩ | later)
      · cases UScalar.val_inj (position'.trans position.symm)
        cases Authoring.selector_error_unique bad' bad
        exact .inl rfl
      · exact .inr later
  | skip good _ ih =>
    rw [ih, issueAt_cons]
    exact ⟨Or.inr, fun h => h.resolve_left (fun head => good ⟨reason, head.2⟩)⟩

/-- The number of selectors physically preceding the entry is its index,
    even if an earlier entry has the same selector or the same error. -/
theorem Issues.invalid_iff {c r result} (law : Issues c r result)
    (index : Std.Usize) (reason : policy.expand.PolicyError) :
    policy.evolution.SelectorIssue.Invalid index reason ∈ result ↔
      ∃ before s after, r.selectors.val = before ++ s :: after ∧ index.val = before.length ∧
        Authoring.SelectorError c true s reason := by
  cases entries : r.selectors.val with
  | nil =>
    simp [Issues, entries] at law
    subst result
    have distinct : policy.evolution.SelectorIssue.Invalid index reason ≠ .EmptySelection := by
      intro eq
      cases eq
    simp only [List.mem_singleton, distinct, false_iff]
    rintro ⟨before, _, _, eq, _, _⟩
    cases before <;> simp at eq
  | cons s xs =>
    simp only [Issues, entries] at law
    simpa [IssueAt] using invalidSelectors_mem law index reason

theorem Issues.empty_iff {c r result} (law : Issues c r result) :
    policy.evolution.SelectorIssue.EmptySelection ∈ result ↔ r.selectors.val = [] := by
  cases entries : r.selectors.val with
  | nil => simp_all [Issues]
  | cons s xs =>
    simp only [Issues, entries] at law
    suffices ∀ {start xs result}, InvalidSelectors c start xs result →
        policy.evolution.SelectorIssue.EmptySelection ∉ result by
      simp [this law]
    intro _ _ _ h
    induction h <;> simp_all

private theorem collect
    (body : Iter α × Slice β → Result (ControlFlow (Iter α × Slice β) (Slice β)))
    (selected : α → Prop) (emit : α → β) (ordered : List α → List β → Prop)
    (nil : ordered [] [])
    (keep : ∀ {x xs ys}, selected x → ordered xs ys → ordered (x :: xs) (emit x :: ys))
    (drop : ∀ {x xs ys}, ¬ selected x → ordered xs ys → ordered (x :: xs) ys)
    (done : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc))
    (step : ∀ x xs (acc : Slice β) (room : acc.val.length + 1 < UScalarTy.Usize.size),
      (selected x ∧ body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [emit x], by simpa using room⟩))) ∨
      (¬ selected x ∧ body (⟨x :: xs⟩, acc) = .ok (.cont (⟨xs⟩, acc))))
    (xs : List α) (acc : Slice β) (room : acc.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ out suffix, Runs body (⟨xs⟩, acc) (xs.length + 1) (.ok out) ∧
      ordered xs suffix ∧ out.val = acc.val ++ suffix := by
  induction xs generalizing acc with
  | nil => exact ⟨acc, [], .done (done acc), nil, by simp⟩
  | cons x xs ih =>
    simp only [List.length_cons] at room
    rcases step x xs acc (by omega) with ⟨yes, more⟩ | ⟨no, more⟩
    · let next : Slice β := ⟨acc.val ++ [emit x], by simp; omega⟩
      have nextRoom : next.val.length + xs.length < UScalarTy.Usize.size := by
        simp only [next, List.length_append, List.length_singleton]
        omega
      obtain ⟨out, suffix, run, spec, eq⟩ := ih next nextRoom
      exact ⟨out, emit x :: suffix, .cont more run, keep yes spec,
        by simpa [next, List.append_assoc] using eq⟩
    · obtain ⟨out, suffix, run, spec, eq⟩ := ih acc (by omega)
      exact ⟨out, suffix, .cont more run, drop no spec, eq⟩

private theorem held_scan (r : store.Role) (keys : Slice descriptor.Key) :
    ∃ out, policy.evolution.Catalog.role_keys_loop ⟨keys.val⟩ r.selectors
      (alloc.vec.Vec.new _) = .ok out ∧ Expansion.Ordered (Selected r) keys.val out.val := by
  let body := fun (it, acc) => policy.evolution.Catalog.role_keys_loop.body r.selectors it acc
  obtain ⟨out, suffix, run, order, eq⟩ :=
    collect body (Selected r) (fun k => k.permission.key) (Expansion.Ordered (Selected r))
      .nil .keep .drop (fun _ => rfl) (by
        intro k rest acc room
        obtain ⟨b, exec, spec⟩ := Selection.selects r.selectors k.permission .Permit
        change b = true ↔ Selected r k at spec
        simp only [body, policy.evolution.Catalog.role_keys_loop.body, IteratorSliceIter.next_cons,
          bind_ok, alloc.vec.Vec.deref_eq, exec, ← spec]
        cases b <;> simp [textClone, alloc.vec.Vec.push_of_lt _ _ room])
      keys.val (alloc.vec.Vec.new _) (by simpa using keys.bound)
  exact ⟨out, run.iterate_eq (Nat.le_refl _), by simpa [eq] using order⟩

private theorem runtime_ok (c : descriptor.Catalog) (bound : Authoring.ServiceBound c)
    (r : store.Role) :
    policy.expand.Catalog.selectors c r.selectors false = .ok (.Ok ()) ↔ RuntimeValid c r := by
  rw [Authoring.selectors_iff c bound]
  cases entries : r.selectors.val <;>
    simp [RuntimeValid, Authoring.SelectorMeaning, entries, Authoring.EntryListMeaning]

theorem role_keys (c : descriptor.Catalog) (bound : Authoring.ServiceBound c) (r : store.Role) :
    ∃ keys, policy.evolution.Catalog.role_keys c r = .ok keys ∧ Held c r keys.val := by
  obtain ⟨reply, validated, _⟩ := Authoring.selectors_total c bound r.selectors false
  cases reply with
  | Ok value =>
    cases value
    obtain ⟨out, exec, order⟩ := held_scan r c.keys
    refine ⟨out, ?_, .inl ⟨(runtime_ok c bound r).mp validated, order⟩⟩
    simpa [policy.evolution.Catalog.role_keys, alloc.vec.Vec.deref_eq, validated,
      descriptor.Catalog.impl.keys, core.slice.iter.into_iter_eq_ok] using exec
  | Err _ =>
    refine ⟨alloc.vec.Vec.new _, by simp [policy.evolution.Catalog.role_keys,
      alloc.vec.Vec.deref_eq, validated],
      .inr ⟨?_, rfl⟩⟩
    intro valid
    have accepted := (runtime_ok c bound r).mpr valid
    rw [validated] at accepted
    cases Result.ok.inj accepted

private theorem exact_result {run : Result (Slice α)} {spec : List α → Prop}
    (total : ∃ out, run = .ok out ∧ spec out.val)
    (unique : ∀ {a b}, spec a → spec b → a = b) (out : Slice α) :
    run = .ok out ↔ spec out.val := by
  obtain ⟨actual, exec, law⟩ := total
  rw [exec, Result.ok.injEq]
  exact ⟨fun eq => eq ▸ law, fun h => Slice.val_inj (unique law h)⟩

theorem role_keys_iff (c : descriptor.Catalog) (bound : Authoring.ServiceBound c) (r : store.Role)
    (keys : Slice name.Text) :
    policy.evolution.Catalog.role_keys c r = .ok keys ↔ Held c r keys.val :=
  exact_result (role_keys c bound r) Held.unique keys

private abbrev issueBody (c : descriptor.Catalog) :=
  fun (it, acc, index) => policy.evolution.Catalog.issues_loop.body c it acc index

private theorem issues_scan (c : descriptor.Catalog) (bound : Authoring.ServiceBound c)
    (xs : List policy.Selector) (acc : Slice policy.evolution.SelectorIssue) (index : Std.Usize)
    (indexFits : index.val + xs.length < UScalarTy.Usize.size)
    (room : acc.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ out suffix, Runs (issueBody c) (⟨xs⟩, acc, index) (xs.length + 1) (.ok out) ∧
      InvalidSelectors c index.val xs suffix ∧ out.val = acc.val ++ suffix := by
  induction xs generalizing acc index with
  | nil => exact ⟨acc, [], .done rfl, .nil, by simp⟩
  | cons s xs ih =>
    simp only [List.length_cons] at indexFits room
    let next : Std.Usize := ⟨index.val + 1, by omega⟩
    have inc : (index + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) =
        .ok next := UScalar.add_eq_ok_iff.mpr rfl
    have nextFits : next.val + xs.length < UScalarTy.Usize.size := by
      change index.val + 1 + xs.length < _
      omega
    rcases Authoring.selector c bound true s with ⟨good, exec⟩ | ⟨reason, bad, exec⟩
    · obtain ⟨out, suffix, run, order, eq⟩ := ih acc next nextFits (by omega)
      have step : issueBody c (⟨s :: xs⟩, acc, index) = .ok (.cont (⟨xs⟩, acc, next)) := by
        simp only [issueBody, policy.evolution.Catalog.issues_loop.body, IteratorSliceIter.next_cons,
          bind_ok, exec, inc]
      exact ⟨out, suffix, .cont step run, .skip good order, eq⟩
    · let issue := policy.evolution.SelectorIssue.Invalid index reason
      have pushFits : acc.val.length + 1 < UScalarTy.Usize.size := by omega
      let updated : Slice policy.evolution.SelectorIssue :=
        ⟨acc.val ++ [issue], by simpa using pushFits⟩
      have updatedFits : updated.val.length + xs.length < UScalarTy.Usize.size := by
        simp only [updated, List.length_append, List.length_singleton]
        omega
      obtain ⟨out, suffix, run, order, eq⟩ := ih updated next nextFits updatedFits
      have step : issueBody c (⟨s :: xs⟩, acc, index) = .ok (.cont (⟨xs⟩, updated, next)) := by
        simp only [issueBody, policy.evolution.Catalog.issues_loop.body, IteratorSliceIter.next_cons,
          bind_ok, exec, inc, alloc.vec.Vec.push_of_lt _ _ pushFits, issue, updated]
      exact ⟨out, issue :: suffix, .cont step run, .report bad rfl order,
        by simpa [updated, List.append_assoc] using eq⟩

theorem issues (c : descriptor.Catalog) (bound : Authoring.ServiceBound c) (r : store.Role) :
    ∃ out, policy.evolution.Catalog.issues c r = .ok out ∧ Issues c r out.val := by
  cases entries : r.selectors.val with
  | nil =>
    refine ⟨⟨[.EmptySelection], by decide⟩, ?_, by simp [Issues, entries]⟩
    simp only [policy.evolution.Catalog.issues, alloc.vec.Vec.is_empty, entries, List.isEmpty_nil,
      bind_ok, ite_true, alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok]
    rfl
  | cons s xs =>
    have fits : (s :: xs).length < UScalarTy.Usize.size := entries ▸ r.selectors.bound
    obtain ⟨out, suffix, run, order, eq⟩ := issues_scan c bound (s :: xs)
      (alloc.vec.Vec.new _) ⟨0, by decide⟩ (by simpa using fits) (by simpa using fits)
    refine ⟨out, ?_, by simpa [Issues, entries, eq] using order⟩
    have loopExec : policy.evolution.Catalog.issues_loop ⟨s :: xs⟩ c (alloc.vec.Vec.new _)
        ⟨0, by decide⟩ = .ok out := run.iterate_eq (Nat.le_refl _)
    simpa [policy.evolution.Catalog.issues, alloc.vec.Vec.is_empty, alloc.vec.Vec.deref_eq,
      entries, core.slice.iter.iter_eq_ok] using loopExec

theorem issues_iff (c : descriptor.Catalog) (bound : Authoring.ServiceBound c) (r : store.Role)
    (out : Slice policy.evolution.SelectorIssue) :
    policy.evolution.Catalog.issues c r = .ok out ↔ Issues c r out.val :=
  exact_result (issues c bound r) Issues.unique out

theorem difference
    (named : ∀ names id, ∃ b, policy.expand.already_named names id = .ok b ∧
      (b = true ↔ id ∈ names.val)) (left right : Slice name.Text) :
    ∃ out, policy.evolution.difference left right = .ok out ∧ Difference left.val right.val out.val := by
  let body := fun (it, acc) => policy.evolution.difference_loop.body right it acc
  obtain ⟨out, suffix, run, order, eq⟩ :=
    collect body (fun key => key ∉ right.val) id (fun xs ys => Difference xs right.val ys)
      .nil .keep (fun present tail => .drop (Classical.not_not.mp present) tail)
      (fun _ => rfl) (by
        intro key rest acc room
        obtain ⟨b, exec, spec⟩ := named right key
        simp only [body, policy.evolution.difference_loop.body, IteratorSliceIter.next_cons,
          bind_ok, exec, ← spec, id_eq]
        cases b <;> simp [textClone, alloc.vec.Vec.push_of_lt _ _ room])
      left.val (alloc.vec.Vec.new _) (by simpa using left.bound)
  have loopExec : policy.evolution.difference_loop ⟨left.val⟩ right (alloc.vec.Vec.new _) =
      .ok out := run.iterate_eq (Nat.le_refl _)
  exact ⟨out, by simpa [policy.evolution.difference, core.slice.iter.into_iter_eq_ok] using loopExec,
    by simpa [eq] using order⟩

theorem difference_iff
    (named : ∀ names id, ∃ b, policy.expand.already_named names id = .ok b ∧
      (b = true ↔ id ∈ names.val)) (left right out : Slice name.Text) :
    policy.evolution.difference left right = .ok out ↔ Difference left.val right.val out.val :=
  exact_result (difference named left right) Difference.unique out

open Aeneas.Bounded.Capacity

-- Candidate layouts.tsv: Key 104 bytes, Text 24, Selector 48, SelectorIssue 16.
-- These are bounds on requested packed layouts; they do not supply memory.
theorem role_keys_capacity {keyCount required : Nat}
    (input : LengthFits 104 keyCount) (processed : required ≤ keyCount) :
    UniformAmortizedBound 24 required := by
  obtain ⟨count, bytes⟩ := input.mono processed
  refine ⟨count, ?_⟩
  rw [← Nat.mul_max_mul_right, Nat.max_le]
  exact ⟨by decide, by omega⟩

theorem issues_capacity {selectorCount required : Nat}
    (input : LengthFits 48 selectorCount) (processed : required ≤ max 1 selectorCount) :
    UniformAmortizedBound 16 required := by
  cases selectorCount with
  | zero =>
    have one : UniformAmortizedBound 16 1 := ⟨by decide, by decide⟩
    exact one.mono (by simpa using processed)
  | succ n =>
    have le : required ≤ n + 1 := by simpa using processed
    obtain ⟨count, bytes⟩ := input.mono le
    refine ⟨count, ?_⟩
    rw [← Nat.mul_max_mul_right, Nat.max_le]
    exact ⟨by decide, by omega⟩

/-- Both directions of the real role diff use a `role_keys` result as their
    left-hand input. The original descriptor layout bounds its difference. -/
theorem difference_held_capacity {c r keys required} (held : Held c r keys)
    (catalog : LengthFits 104 c.keys.val.length) (processed : required ≤ keys.length) :
    UniformAmortizedBound 24 required :=
  role_keys_capacity catalog (Nat.le_trans processed held.length_le)

/-- A representable slice length alone is insufficient for Rust's amortized
    `Vec<Text>` growth on arbitrary difference inputs. This is a layout
    calculation, independent of whether such an allocation exists. -/
theorem arbitrary_difference_growth_gap :
    LengthFits 24 (2^58 + 1) ∧ ¬ ∃ next, AmortizedReserve 24 (2^58) (2^58) 1 next := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  apply AmortizedReserve.rejects_byte_overflow (candidate := 2^59)
  · decide
  · exact ⟨4, .small (by decide) (by decide), by decide⟩
  · decide

section

private def text (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def service : name.Text := text [97, 46, 105, 111] -- a.io
private def serviceType : name.Text := text [97, 46, 105, 111, 47, 115, 101, 114, 118, 105, 99, 101]
private def listOp : name.Text := text [108, 105, 115, 116]
private def exportOp : name.Text := text [101, 120, 112, 111, 114, 116]
private def getOp : name.Text := text [103, 101, 116]
private def listKey : name.Text := text [115, 101, 114, 118, 105, 99, 101, 46, 108, 105, 115, 116]
private def exportKey : name.Text := text [115, 101, 114, 118, 105, 99, 101, 46, 101, 120, 112, 111, 114, 116]
private def getKey : name.Text := text [115, 101, 114, 118, 105, 99, 101, 46, 103, 101, 116]

private def catalog : descriptor.Catalog :=
  ⟨some service, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    ⟨[⟨⟨listKey, serviceType, listOp, .Read, false⟩, alloc.vec.Vec.new _⟩,
      ⟨⟨exportKey, serviceType, exportOp, .Read, true⟩, alloc.vec.Vec.new _⟩,
      ⟨⟨getKey, serviceType, getOp, .Read, false⟩, alloc.vec.Vec.new _⟩], by decide⟩,
    ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
      alloc.vec.Vec.new _⟩⟩

private def readClass : policy.Selector := ⟨.Exact serviceType, .Class .Read⟩
private def exportNamed : policy.Selector := ⟨.Any, .Operation exportOp⟩
private def retiredOp : policy.Selector :=
  ⟨.Any, .Operation (text [115, 101, 97, 114, 99, 104])⟩ -- search
private def malformedOp : policy.Selector := ⟨.Any, .Operation (text [97, 255])⟩
private def missingType : policy.Selector :=
  { malformedOp with resource := .Exact (text [98, 46, 105, 111, 47, 87, 105, 100, 103, 101, 116]) }

private def role (selectors : List policy.Selector)
    (fits : selectors.length < UScalarTy.Usize.size := by decide) : store.Role :=
  ⟨text [118, 105, 101, 119, 101, 114], ⟨selectors, fits⟩⟩

-- A retired operation leaves class-selected keys in descriptor order.
example : policy.evolution.Catalog.role_keys catalog (role [retiredOp, readClass]) =
    .ok ⟨[listKey, getKey], by decide⟩ := rfl

-- A duplicate selector does not duplicate keys; naming export grants it.
example : policy.evolution.Catalog.role_keys catalog (role [exportNamed, readClass, readClass]) =
    .ok ⟨[listKey, exportKey, getKey], by decide⟩ := rfl

example : policy.evolution.Catalog.role_keys catalog (role [readClass, missingType]) =
    .ok ⟨[], by decide⟩ := rfl

example : policy.evolution.Catalog.role_keys catalog (role [readClass, malformedOp]) =
    .ok ⟨[], by decide⟩ := rfl

example : policy.evolution.Catalog.role_keys catalog (role []) = .ok ⟨[], by decide⟩ := rfl

example : policy.evolution.Catalog.issues catalog (role [exportNamed, readClass]) =
    .ok ⟨[], by decide⟩ := rfl

example : policy.evolution.Catalog.issues catalog (role []) =
    .ok ⟨[.EmptySelection], by decide⟩ := rfl

example : policy.evolution.Catalog.issues catalog
    (role [readClass, retiredOp, exportNamed, missingType, malformedOp, retiredOp]) =
    .ok ⟨[.Invalid ⟨1, by decide⟩ .InvalidOperation, .Invalid ⟨3, by decide⟩ .InvalidResourceType,
      .Invalid ⟨4, by decide⟩ .InvalidOperation, .Invalid ⟨5, by decide⟩ .InvalidOperation],
      by decide⟩ := rfl

example : policy.evolution.difference ⟨[listKey, exportKey, getKey, exportKey, listKey], by decide⟩
    ⟨[listKey, listKey], by decide⟩ = .ok ⟨[exportKey, getKey, exportKey], by decide⟩ := rfl

example : policy.evolution.difference ⟨[], by decide⟩ ⟨[listKey], by decide⟩ =
    .ok ⟨[], by decide⟩ := rfl

example : policy.evolution.difference ⟨[getKey, getKey], by decide⟩ ⟨[], by decide⟩ =
    .ok ⟨[getKey, getKey], by decide⟩ := rfl

example : policy.evolution.difference ⟨[getKey, getKey], by decide⟩ ⟨[getKey], by decide⟩ =
    .ok ⟨[], by decide⟩ := rfl

#reduce policy.evolution.Catalog.role_keys catalog (role [retiredOp, readClass])
#reduce policy.evolution.Catalog.issues catalog
    (role [readClass, retiredOp, exportNamed, missingType, malformedOp, retiredOp])
#reduce policy.evolution.difference ⟨[listKey, exportKey, getKey, exportKey, listKey], by decide⟩
    ⟨[listKey, listKey], by decide⟩

end

#print axioms policy.evolution.Catalog.role_keys
#print axioms policy.evolution.Catalog.issues
#print axioms policy.evolution.difference
#print axioms role_keys
#print axioms role_keys_iff
#print axioms Held.mem_iff
#print axioms Held.invalid_type
#print axioms Held.insert_retired_operation
#print axioms issues
#print axioms issues_iff
#print axioms Issues.invalid_iff
#print axioms Issues.empty_iff
#print axioms difference
#print axioms difference_iff
#print axioms Difference.mem_iff
#print axioms Difference.sublist
#print axioms role_keys_capacity
#print axioms issues_capacity
#print axioms difference_held_capacity
#print axioms arbitrary_difference_growth_gap

end AuthzProof.RoleDiff
