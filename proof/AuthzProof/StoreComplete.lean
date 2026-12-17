module
public import AuthzProof.StoreLaws
public import AuthzProof.Registration
public import AuthzProof.Pattern
public import AuthzProof.Ceiling
public import AuthzProof.Service
public import AuthzProof.Segments
public import AuthzProof.Utf8
public import AuthzProof.NameParse

/-!
Complete total laws for the public `store::Store` entry points (§§3.5–3.7).

No privacy-free premise is assumed: validation outcomes are kept as exact
cases. The only representation premises are explicit capacity/arithmetic
bounds that the bounded Rust model checks at `Vec::push`, checked integer
addition, and checked pattern-size accumulation.
-/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.StoreComplete

open AuthzProof.Expansion (Checked)

/-! ## Independent list transformation relations -/

/-- The exact order- and duplicate-preserving filter relation. The
    recursion is standard `List.filter`; no generated helper is referenced. -/
def Filtered (keep : α → Bool) (src dst : List α) : Prop :=
  dst = List.filter keep src

theorem Filtered.mem_iff {keep : α → Bool} {src dst : List α}
    (h : Filtered keep src dst) (y : α) :
    y ∈ dst ↔ ∃ x ∈ src, x = y ∧ keep x = true := by
  rw [Filtered] at h
  subst dst
  simp only [List.mem_filter]
  constructor
  · rintro ⟨mem, ok⟩
    exact ⟨y, mem, rfl, ok⟩
  · rintro ⟨x, mem, rfl, ok⟩
    exact ⟨mem, ok⟩

theorem Filtered.length_le {keep : α → Bool} {src dst : List α}
    (h : Filtered keep src dst) : dst.length ≤ src.length := by
  rw [Filtered] at h
  subst dst
  exact List.length_filter_le keep src

theorem Filtered.unique {keep : α → Bool} {src dst1 dst2 : List α}
    (h : Filtered keep src dst1) (k : Filtered keep src dst2) : dst1 = dst2 := by
  rw [Filtered] at h k
  exact h.trans k.symm

theorem Filtered.append_empty {keep : α → Bool} {xs : List α} :
    Filtered keep xs ((List.filter keep xs)) := rfl

/-- Replace the first role with the supplied name, or append if absent. -/
inductive Upserted (role : store.Role) : List store.Role → List store.Role → Prop
  | absent (fresh : ∀ r ∈ xs, r.name ≠ role.name) :
      Upserted role xs (xs ++ [role])
  | first (before : List store.Role) (old : store.Role) (after : List store.Role)
      (fresh : ∀ r ∈ before, r.name ≠ role.name) (same : old.name = role.name) :
      Upserted role (before ++ old :: after) (before ++ role :: after)

theorem Upserted.role_mem {role : store.Role} {xs ys : List store.Role}
    (h : Upserted role xs ys) : role ∈ ys := by
  cases h with
  | absent _ => simp
  | first before old after _ _ => simp

theorem Upserted.mem_new {role x : store.Role} {xs ys : List store.Role}
    (h : Upserted role xs ys) (mem : x ∈ ys) : x = role ∨ x ∈ xs := by
  cases h with
  | absent _ =>
    rcases List.mem_append.mp mem with hmem | hsingle
    · exact Or.inr hmem
    · exact Or.inl (by simpa using hsingle)
  | first before old after fresh same =>
    rcases List.mem_append.mp mem with hb | hrest
    · exact Or.inr (by
        rw [List.mem_append]
        exact Or.inl hb)
    · rcases List.mem_cons.mp hrest with rfl | ha
      · exact Or.inl rfl
      · exact Or.inr (by
          rw [List.mem_append]
          exact Or.inr (List.mem_cons_of_mem _ ha))

theorem Upserted.before_mem {role x : store.Role} {xs ys : List store.Role}
    (h : Upserted role xs ys) (mem : x ∈ xs) (ne : x.name ≠ role.name) : x ∈ ys := by
  cases h with
  | absent _ =>
    rw [List.mem_append]
    exact Or.inl mem
  | first before old after fresh same =>
    rcases List.mem_append.mp mem with hb | hrest
    · rw [List.mem_append]
      exact Or.inl hb
    · rcases List.mem_cons.mp hrest with rfl | ha
      · exact (ne same).elim
      · rw [List.mem_append]
        exact Or.inr (List.mem_cons_of_mem _ ha)

theorem Upserted.eq_append_or_first {role : store.Role} {xs ys : List store.Role}
    (h : Upserted role xs ys) :
    ys = xs ++ [role] ∨
      ∃ before old after, xs = before ++ old :: after ∧
        ys = before ++ role :: after ∧
        (∀ r ∈ before, r.name ≠ role.name) ∧ old.name = role.name := by
  cases h with
  | absent _ => exact Or.inl rfl
  | first before old after fresh same =>
    exact Or.inr ⟨before, old, after, rfl, rfl, fresh, same⟩

/-- Structural recipient identity used by `Recipient::same`. -/
def SameRecipient : store.Recipient → store.Recipient → Prop
  | .Subject a, .Subject b => a = b
  | .Group a, .Group b => a = b
  | _, _ => False

theorem recipient_same_exact (a b : store.Recipient) :
    ∃ s : Bool, store.Recipient.same a b = .ok s ∧ (s = true ↔ SameRecipient a b) := by
  cases a <;> cases b <;> simp only [store.Recipient.same, SameRecipient]
  · exact ⟨decide (_ = _), textEquality _ _, by simp⟩
  · exact ⟨false, rfl, by simp⟩
  · exact ⟨false, rfl, by simp⟩
  · exact ⟨decide (_ = _), textEquality _ _, by simp⟩


/-! ## Generic bounded-loop termination helpers -/

private theorem iter_runs_ok {α β : Type}
    (body : core.slice.iter.Iter α → Result (ControlFlow (core.slice.iter.Iter α) β))
    (nil : ∃ y, body ⟨[]⟩ = .ok (.done y))
    (step : ∀ x xs, (∃ y, body ⟨x :: xs⟩ = .ok (.done y)) ∨
      body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) :
    ∀ xs : List α, ∃ n y, n ≤ xs.length + 1 ∧ Runs body ⟨xs⟩ n (.ok y) := by
  intro xs
  induction xs with
  | nil =>
    obtain ⟨y, hy⟩ := nil
    exact ⟨1, y, Nat.le_refl _, .done hy⟩
  | cons x xs ih =>
    rcases step x xs with ⟨y, hy⟩ | hcont
    · exact ⟨1, y, Nat.succ_le_succ (Nat.zero_le _), .done hy⟩
    · obtain ⟨n, y, hn, run⟩ := ih
      exact ⟨n + 1, y, Nat.succ_le_succ hn, .cont hcont run⟩

private theorem iter_loop_ok {α β : Type}
    (body : core.slice.iter.Iter α → Result (ControlFlow (core.slice.iter.Iter α) β))
    (nil : ∃ y, body ⟨[]⟩ = .ok (.done y))
    (step : ∀ x xs, (∃ y, body ⟨x :: xs⟩ = .ok (.done y)) ∨
      body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) :
    ∀ xs : List α, ∃ y, (Aeneas.Bounded.loop body ⟨xs⟩ : Result β) = .ok y := by
  intro xs
  obtain ⟨n, y, hn, run⟩ := iter_runs_ok body nil step xs
  exact ⟨y, run.iterate_eq hn⟩

private theorem iter_pair_runs {α β ρ : Type}
    (body : core.slice.iter.Iter α × ρ →
      Result (ControlFlow (core.slice.iter.Iter α × ρ) β))
    (nil : ∀ s, ∃ y, body (⟨[]⟩, s) = .ok (.done y))
    (step : ∀ x xs s, (∃ y, body (⟨x :: xs⟩, s) = .ok (.done y)) ∨
      ∃ s', body (⟨x :: xs⟩, s) = .ok (.cont (⟨xs⟩, s'))) :
    ∀ xs : List α, ∀ s : ρ, ∃ n y, n ≤ xs.length + 1 ∧ Runs body (⟨xs⟩, s) n (.ok y) := by
  intro xs
  induction xs with
  | nil =>
    intro s
    obtain ⟨y, hy⟩ := nil s
    exact ⟨1, y, Nat.le_refl _, .done hy⟩
  | cons x xs ih =>
    intro s
    rcases step x xs s with ⟨y, hy⟩ | ⟨s', hs⟩
    · exact ⟨1, y, Nat.succ_le_succ (Nat.zero_le _), .done hy⟩
    · obtain ⟨n, y, hn, run⟩ := ih s'
      exact ⟨n + 1, y, Nat.succ_le_succ hn, .cont hs run⟩

private theorem iter_pair_loop_ok {α β ρ : Type}
    (body : core.slice.iter.Iter α × ρ →
      Result (ControlFlow (core.slice.iter.Iter α × ρ) β))
    (nil : ∀ s, ∃ y, body (⟨[]⟩, s) = .ok (.done y))
    (step : ∀ x xs s, (∃ y, body (⟨x :: xs⟩, s) = .ok (.done y)) ∨
      ∃ s', body (⟨x :: xs⟩, s) = .ok (.cont (⟨xs⟩, s'))) :
    ∀ xs : List α, ∀ s : ρ, ∃ y, (Aeneas.Bounded.loop body (⟨xs⟩, s) : Result β) = .ok y := by
  intro xs s
  obtain ⟨n, y, hn, run⟩ := iter_pair_runs body nil step xs s
  exact ⟨y, run.iterate_eq hn⟩

private theorem iter_grow_runs {α β : Type}
    (body : core.slice.iter.Iter α × alloc.vec.Vec β →
      Result (ControlFlow (core.slice.iter.Iter α × alloc.vec.Vec β) (alloc.vec.Vec β)))
    (nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc))
    (step : ∀ x xs acc, acc.val.length + 1 < UScalarTy.Usize.size →
      ∃ out, body (⟨x :: xs⟩, acc) = .ok (.cont (⟨xs⟩, out)) ∧
        out.val.length ≤ acc.val.length + 1)
    (xs : List α) (acc : alloc.vec.Vec β)
    (fits : acc.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ n out, n ≤ xs.length + 1 ∧ Runs body (⟨xs⟩, acc) n (.ok out) := by
  induction xs generalizing acc with
  | nil => exact ⟨1, acc, Nat.le_refl _, .done (nil acc)⟩
  | cons x xs ih =>
    have room : acc.val.length + 1 < UScalarTy.Usize.size := by
      simp only [List.length_cons] at fits
      omega
    obtain ⟨out1, hstep, hlen⟩ := step x xs acc room
    have fits1 : out1.val.length + xs.length < UScalarTy.Usize.size := by
      simp only [List.length_cons] at fits
      omega
    obtain ⟨n, out, hn, run⟩ := ih out1 fits1
    exact ⟨n + 1, out, Nat.succ_le_succ hn, .cont hstep run⟩

private theorem iter_grow_loop_ok {α β : Type}
    (body : core.slice.iter.Iter α × alloc.vec.Vec β →
      Result (ControlFlow (core.slice.iter.Iter α × alloc.vec.Vec β) (alloc.vec.Vec β)))
    (nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc))
    (step : ∀ x xs acc, acc.val.length + 1 < UScalarTy.Usize.size →
      ∃ out, body (⟨x :: xs⟩, acc) = .ok (.cont (⟨xs⟩, out)) ∧
        out.val.length ≤ acc.val.length + 1)
    (xs : List α) (acc : alloc.vec.Vec β)
    (fits : acc.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ out, (Aeneas.Bounded.loop body (⟨xs⟩, acc) : Result (alloc.vec.Vec β)) = .ok out := by
  obtain ⟨n, out, hn, run⟩ := iter_grow_runs body nil step xs acc fits
  exact ⟨out, run.iterate_eq hn⟩

private theorem iter_filter_runs {α : Type} (keep : α → Bool)
    (body : core.slice.iter.Iter α × alloc.vec.Vec α →
      Result (ControlFlow (core.slice.iter.Iter α × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc))
    (step_true : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      keep x = true →
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)))
    (step_false : ∀ x xs acc, keep x = false →
      body (⟨x :: xs⟩, acc) = .ok (.cont (⟨xs⟩, acc)))
    (xs : List α) (acc : alloc.vec.Vec α)
    (fits : acc.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ n out suffix, n ≤ xs.length + 1 ∧ Runs body (⟨xs⟩, acc) n (.ok out) ∧
      out.val = acc.val ++ suffix ∧ Filtered keep xs suffix := by
  induction xs generalizing acc with
  | nil =>
    exact ⟨1, acc, [], Nat.le_refl _, .done (nil acc), by simp, by simp [Filtered]⟩
  | cons x xs ih =>
    have room : acc.val.length + 1 < UScalarTy.Usize.size := by
      simp only [List.length_cons] at fits
      omega
    cases kx : keep x with
    | true =>
      let next : alloc.vec.Vec α :=
        ⟨acc.val ++ [x], by simpa using room⟩
      have fitsNext : next.val.length + xs.length < UScalarTy.Usize.size := by
        simp only [next, List.length_append, List.length_cons, List.length_nil] at fits ⊢
        omega
      obtain ⟨n, out, suffix, hn, run, eq, filt⟩ := ih next fitsNext
      refine ⟨n + 1, out, x :: suffix, Nat.succ_le_succ hn, ?_, ?_, ?_⟩
      · exact .cont (step_true x xs acc room kx) run
      · rw [eq]
        simp [next, List.append_assoc]
      · rw [Filtered] at filt ⊢
        rw [filt]
        simp [List.filter, kx]
    | false =>
      have fitsTail : acc.val.length + xs.length < UScalarTy.Usize.size := by
        simp only [List.length_cons] at fits
        omega
      obtain ⟨n, out, suffix, hn, run, eq, filt⟩ := ih acc fitsTail
      refine ⟨n + 1, out, suffix, Nat.succ_le_succ hn, ?_, eq, ?_⟩
      · exact .cont (step_false x xs acc kx) run
      · rw [Filtered] at filt ⊢
        rw [filt]
        simp [List.filter, kx]

private theorem iter_filter_loop {α : Type} (keep : α → Bool)
    (body : core.slice.iter.Iter α × alloc.vec.Vec α →
      Result (ControlFlow (core.slice.iter.Iter α × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc))
    (step_true : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      keep x = true →
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)))
    (step_false : ∀ x xs acc, keep x = false →
      body (⟨x :: xs⟩, acc) = .ok (.cont (⟨xs⟩, acc)))
    (xs : List α) (bound : xs.length < UScalarTy.Usize.size) :
    ∃ out, (Aeneas.Bounded.loop body (⟨xs⟩, alloc.vec.Vec.new α) : Result (alloc.vec.Vec α)) =
      .ok out ∧ Filtered keep xs out.val := by
  obtain ⟨n, out, suffix, hn, run, eq, filt⟩ :=
    iter_filter_runs keep body nil step_true step_false xs (alloc.vec.Vec.new α)
      (by simpa using bound)
  have hout : out.val = suffix := by simpa using eq
  refine ⟨out, run.iterate_eq hn, ?_⟩
  rw [Filtered] at filt ⊢
  rw [hout, filt]


private theorem indexed_loop_ok {β : Type}
    (body : Std.Usize → Result (ControlFlow Std.Usize β))
    (bound : Nat) (hbound : bound < UScalarTy.Usize.size)
    (step : ∀ i, i.val < bound →
      (∃ y, body i = .ok (.done y)) ∨
      (∃ j, j.val = i.val + 1 ∧ body i = .ok (.cont j)))
    (done : ∀ i, bound ≤ i.val → ∃ y, body i = .ok (.done y))
    (start : Std.Usize) (hstart : start.val ≤ bound) :
    ∃ y, (Aeneas.Bounded.loop body start : Result β) = .ok y := by
  have aux : ∀ rem : Nat, ∀ i : Std.Usize, bound - i.val = rem → i.val ≤ bound →
      ∃ n y, n ≤ rem + 1 ∧ Runs body i n (.ok y) := by
    intro rem
    induction rem with
    | zero =>
      intro i _ hle
      have ge : bound ≤ i.val := by omega
      obtain ⟨y, hy⟩ := done i ge
      exact ⟨1, y, Nat.succ_le_succ (Nat.zero_le _), .done hy⟩
    | succ rem ih =>
      intro i hrem hle
      by_cases below : i.val < bound
      · rcases step i below with ⟨y, hy⟩ | ⟨j, hj, hbody⟩
        · exact ⟨1, y, Nat.succ_le_succ (Nat.zero_le _), .done hy⟩
        · have hrem' : bound - j.val = rem := by omega
          have hle' : j.val ≤ bound := by omega
          obtain ⟨n, y, hn, run⟩ := ih j hrem' hle'
          exact ⟨n + 1, y, Nat.succ_le_succ hn, .cont hbody run⟩
      · have ge : bound ≤ i.val := Nat.le_of_not_gt below
        obtain ⟨y, hy⟩ := done i ge
        exact ⟨1, y, Nat.succ_le_succ (Nat.zero_le _), .done hy⟩
  obtain ⟨n, y, hn, run⟩ := aux (bound - start.val) start rfl hstart
  refine ⟨y, ?_⟩
  have budget : n ≤ UScalarTy.Usize.size - start.val := by
    have := hbound
    omega
  exact run.iterate_eq budget

private theorem textNe_exact (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, textEquality a b]

private theorem resourceType_matches_ok (r : policy.ResourceType) (name1 : name.Text) :
    ∃ b, policy.ResourceType.matches r name1 = .ok b := by
  cases r with
  | Any => exact ⟨true, rfl⟩
  | Exact value => exact ⟨decide (value = name1), textEquality value name1⟩

private theorem accessClass_eq_ok (a b : descriptor.AccessClass) :
    ∃ x, descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq a b = .ok x := by
  exact ⟨_, rfl⟩

private theorem effect_eq_ok (a b : policy.Effect) :
    ∃ x, policy.Effect.Insts.CoreCmpPartialEqEffect.eq a b = .ok x := by
  exact ⟨_, rfl⟩

private theorem standard_eq_ok (a b : descriptor.Standard) :
    ∃ x, descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a b = .ok x := by
  exact ⟨_, rfl⟩

private theorem selector_selects_ok (s : policy.Selector)
    (permission : descriptor.Permission) (effect : policy.Effect) :
    ∃ b, policy.Selector.selects s permission effect = .ok b := by
  obtain ⟨rb, hrb⟩ := resourceType_matches_ok s.resource permission.resource_type
  cases rb with
  | false =>
    refine ⟨false, ?_⟩
    simp [policy.Selector.selects, hrb]
  | true =>
    cases hs : s.action with
    | Class cls =>
      obtain ⟨cb, hcb⟩ := accessClass_eq_ok cls permission.class
      cases cb with
      | false =>
        refine ⟨false, ?_⟩
        simp [policy.Selector.selects, hrb, hcb, hs]
      | true =>
        cases hp : permission.explicit_only with
        | false =>
          refine ⟨true, ?_⟩
          simp [policy.Selector.selects, hrb, hcb, hp, hs]
        | true =>
          obtain ⟨eb, heb⟩ := effect_eq_ok effect policy.Effect.Forbid
          refine ⟨eb, ?_⟩
          simp [policy.Selector.selects, hrb, hcb, hp, heb, hs]
    | Operation op =>
      refine ⟨decide (op = permission.operation), ?_⟩
      simp [policy.Selector.selects, hrb, hs, textEquality op permission.operation]


private theorem iter_push_identity_loop {α : Type}
    (body : core.slice.iter.Iter α × alloc.vec.Vec α →
      Result (ControlFlow (core.slice.iter.Iter α × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (hnil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc))
    (hstep : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)))
    (xs : List α) (bound : xs.length < UScalarTy.Usize.size) :
    ∃ out, (Aeneas.Bounded.loop body (⟨xs⟩, alloc.vec.Vec.new α) : Result (alloc.vec.Vec α)) =
      .ok out ∧ out.val = xs := by
  have runs : ∀ (rest : List α) (acc : alloc.vec.Vec α),
      acc.val.length + rest.length < UScalarTy.Usize.size →
      ∃ n out, n ≤ rest.length + 1 ∧ Runs body (⟨rest⟩, acc) n (.ok out) ∧
        out.val = acc.val ++ rest := by
    intro rest
    induction rest with
    | nil =>
      intro acc _
      exact ⟨1, acc, Nat.le_refl _, .done (hnil acc), by simp⟩
    | cons x xs ih =>
      intro acc fits
      have room : acc.val.length + 1 < UScalarTy.Usize.size := by
        simp only [List.length_cons] at fits
        omega
      let next : alloc.vec.Vec α := ⟨acc.val ++ [x], by simpa using room⟩
      have nextFits : next.val.length + xs.length < UScalarTy.Usize.size := by
        simp only [next, List.length_append, List.length_cons, List.length_nil] at fits ⊢
        omega
      obtain ⟨n, out, hn, run, contents⟩ := ih next nextFits
      refine ⟨n + 1, out, Nat.succ_le_succ hn, ?_, ?_⟩
      · exact .cont (hstep x xs acc room) run
      · rw [contents]
        simp [next, List.append_assoc]
  obtain ⟨n, out, hn, run, contents⟩ := runs xs (alloc.vec.Vec.new α) (by simpa using bound)
  exact ⟨out, run.iterate_eq hn, by simpa using contents⟩

private theorem accessClassClone (x : descriptor.AccessClass) :
    descriptor.AccessClass.Insts.CoreCloneClone.clone x = .ok x := by
  rfl

private theorem effectClone (x : policy.Effect) :
    policy.Effect.Insts.CoreCloneClone.clone x = .ok x := by
  rfl

private theorem actionClone (x : policy.Action) :
    policy.Action.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | Class cls => simp [policy.Action.Insts.CoreCloneClone.clone, accessClassClone cls]
  | Operation t => simp [policy.Action.Insts.CoreCloneClone.clone, textClone t]

private theorem resourceTypeClone (x : policy.ResourceType) :
    policy.ResourceType.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | Any => rfl
  | Exact t => simp [policy.ResourceType.Insts.CoreCloneClone.clone, textClone t]

private theorem selectorClone (x : policy.Selector) :
    policy.Selector.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | mk rt act =>
    simp [policy.Selector.Insts.CoreCloneClone.clone, resourceTypeClone rt, actionClone act]

private theorem limitClone (x : policy.Limit) :
    policy.Limit.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | mk rt cls =>
    simp [policy.Limit.Insts.CoreCloneClone.clone, resourceTypeClone rt, accessClassClone cls]

private theorem ceilingClone (x : policy.Ceiling) :
    policy.Ceiling.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | Unrestricted => rfl
  | Restricted limits =>
    have hlim : alloc.vec.CloneVec.clone policy.Limit.Insts.CoreCloneClone limits = .ok limits :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun l _ => limitClone l)
    simp [policy.Ceiling.Insts.CoreCloneClone.clone, hlim]

private theorem selectionClone (x : policy.Selection) :
    policy.Selection.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | Roles names =>
    have hnames : alloc.vec.CloneVec.clone name.Text.Insts.CoreCloneClone names = .ok names :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun t _ => textClone t)
    simp [policy.Selection.Insts.CoreCloneClone.clone, hnames]
  | Selectors sels =>
    have hsels : alloc.vec.CloneVec.clone policy.Selector.Insts.CoreCloneClone sels = .ok sels :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun s _ => selectorClone s)
    simp [policy.Selection.Insts.CoreCloneClone.clone, hsels]

private theorem grantClone (x : policy.Grant) :
    policy.Grant.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | mk scope selection effect ceiling predicate may_error final_rule priv =>
    have hpred : core.option.Option.clone name.Text.Insts.CoreCloneClone predicate = .ok predicate :=
      core.option.Option.clone_eq_self_iff.mpr (fun t _ => textClone t)
    simp [policy.Grant.Insts.CoreCloneClone.clone, nameClone scope, selectionClone selection,
      effectClone effect, ceilingClone ceiling, hpred, core.clone.impls.CloneBool.clone,
      Aeneas.Bounded.lift]

private theorem recipientClone (x : store.Recipient) :
    store.Recipient.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | Subject t => simp [store.Recipient.Insts.CoreCloneClone.clone, textClone t]
  | Group t => simp [store.Recipient.Insts.CoreCloneClone.clone, textClone t]

private theorem roleClone (x : store.Role) :
    store.Role.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | mk name selectors =>
    have hsels : alloc.vec.CloneVec.clone policy.Selector.Insts.CoreCloneClone selectors = .ok selectors :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun s _ => selectorClone s)
    simp [store.Role.Insts.CoreCloneClone.clone, textClone name, hsels]

private theorem assignmentClone (x : store.Assignment) :
    store.Assignment.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | mk recipient grant =>
    simp [store.Assignment.Insts.CoreCloneClone.clone, recipientClone recipient, grantClone grant]

private theorem membershipClone (x : store.Membership) :
    store.Membership.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | mk group subject =>
    simp [store.Membership.Insts.CoreCloneClone.clone, textClone group, textClone subject]

private theorem atomClone (x : domain.Atom) :
    domain.Atom.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | Literal t => simp [domain.Atom.Insts.CoreCloneClone.clone, textClone t]
  | Id t => simp [domain.Atom.Insts.CoreCloneClone.clone, textClone t]

private theorem patternClone (x : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | mk atoms =>
    have hatoms : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone atoms = .ok atoms :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atomClone a)
    simp [domain.Pattern.Insts.CoreCloneClone.clone, hatoms]

private theorem boundaryClone (x : store.Boundary) :
    store.Boundary.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | mk key level =>
    simp [store.Boundary.Insts.CoreCloneClone.clone, textClone key, patternClone level]

private theorem visibleParentClone (x : store.VisibleParent) :
    store.VisibleParent.Insts.CoreCloneClone.clone x = .ok x := by
  cases x with
  | mk subject scope =>
    simp [store.VisibleParent.Insts.CoreCloneClone.clone, textClone subject, nameClone scope]


private theorem clone_limits_eq (limits : Slice policy.Limit) :
    store.Policy.clone_limits limits = .ok limits := by
  let body : core.slice.iter.Iter policy.Limit × alloc.vec.Vec policy.Limit →
      Result (ControlFlow (core.slice.iter.Iter policy.Limit × alloc.vec.Vec policy.Limit)
        (alloc.vec.Vec policy.Limit)) :=
    fun st => store.Policy.clone_limits_loop.body st.1 st.2
  have step : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)) := by
    intro x xs acc room
    simp only [body, store.Policy.clone_limits_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, limitClone x,
      alloc.vec.Vec.push_of_lt acc x room]
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, store.Policy.clone_limits_loop.body]
  obtain ⟨out, hloop, hval⟩ :=
    iter_push_identity_loop body nil step limits.val limits.bound
  have hout : out = limits := Slice.val_inj hval
  rw [hout] at hloop
  simpa [body, store.Policy.clone_limits, store.Policy.clone_limits_loop,
    core.slice.Slice.iter, bind_ok] using hloop

private theorem clone_ceiling_eq (c : policy.Ceiling) :
    store.Policy.clone_ceiling c = .ok c := by
  cases c with
  | Unrestricted => rfl
  | Restricted limits =>
    have hlim := clone_limits_eq limits
    simp [store.Policy.clone_ceiling, hlim]

private theorem clone_roles_eq (roles : Slice store.Role) :
    store.Policy.clone_roles roles = .ok roles := by
  let body : core.slice.iter.Iter store.Role × alloc.vec.Vec store.Role →
      Result (ControlFlow (core.slice.iter.Iter store.Role × alloc.vec.Vec store.Role)
        (alloc.vec.Vec store.Role)) :=
    fun st => store.Policy.clone_roles_loop.body st.1 st.2
  have step : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)) := by
    intro x xs acc room
    simp only [body, store.Policy.clone_roles_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, roleClone x,
      alloc.vec.Vec.push_of_lt acc x room]
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, store.Policy.clone_roles_loop.body]
  obtain ⟨out, hloop, hval⟩ :=
    iter_push_identity_loop body nil step roles.val roles.bound
  have hout : out = roles := Slice.val_inj hval
  rw [hout] at hloop
  simpa [body, store.Policy.clone_roles, store.Policy.clone_roles_loop,
    core.slice.Slice.iter, bind_ok] using hloop

private theorem clone_assignments_eq (bindings : Slice store.Assignment) :
    store.Policy.clone_assignments bindings = .ok bindings := by
  let body : core.slice.iter.Iter store.Assignment × alloc.vec.Vec store.Assignment →
      Result (ControlFlow (core.slice.iter.Iter store.Assignment × alloc.vec.Vec store.Assignment)
        (alloc.vec.Vec store.Assignment)) :=
    fun st => store.Policy.clone_assignments_loop.body st.1 st.2
  have step : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)) := by
    intro x xs acc room
    simp only [body, store.Policy.clone_assignments_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, assignmentClone x,
      alloc.vec.Vec.push_of_lt acc x room]
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, store.Policy.clone_assignments_loop.body]
  obtain ⟨out, hloop, hval⟩ :=
    iter_push_identity_loop body nil step bindings.val bindings.bound
  have hout : out = bindings := Slice.val_inj hval
  rw [hout] at hloop
  simpa [body, store.Policy.clone_assignments, store.Policy.clone_assignments_loop,
    core.slice.Slice.iter, bind_ok] using hloop

private theorem clone_memberships_eq (memberships : Slice store.Membership) :
    store.Policy.clone_memberships memberships = .ok memberships := by
  let body : core.slice.iter.Iter store.Membership × alloc.vec.Vec store.Membership →
      Result (ControlFlow (core.slice.iter.Iter store.Membership × alloc.vec.Vec store.Membership)
        (alloc.vec.Vec store.Membership)) :=
    fun st => store.Policy.clone_memberships_loop.body st.1 st.2
  have step : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)) := by
    intro x xs acc room
    simp only [body, store.Policy.clone_memberships_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, membershipClone x,
      alloc.vec.Vec.push_of_lt acc x room]
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, store.Policy.clone_memberships_loop.body]
  obtain ⟨out, hloop, hval⟩ :=
    iter_push_identity_loop body nil step memberships.val memberships.bound
  have hout : out = memberships := Slice.val_inj hval
  rw [hout] at hloop
  simpa [body, store.Policy.clone_memberships, store.Policy.clone_memberships_loop,
    core.slice.Slice.iter, bind_ok] using hloop

private theorem clone_boundaries_eq (boundaries : Slice store.Boundary) :
    store.Policy.clone_boundaries boundaries = .ok boundaries := by
  let body : core.slice.iter.Iter store.Boundary × alloc.vec.Vec store.Boundary →
      Result (ControlFlow (core.slice.iter.Iter store.Boundary × alloc.vec.Vec store.Boundary)
        (alloc.vec.Vec store.Boundary)) :=
    fun st => store.Policy.clone_boundaries_loop.body st.1 st.2
  have step : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)) := by
    intro x xs acc room
    simp only [body, store.Policy.clone_boundaries_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, boundaryClone x,
      alloc.vec.Vec.push_of_lt acc x room]
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, store.Policy.clone_boundaries_loop.body]
  obtain ⟨out, hloop, hval⟩ :=
    iter_push_identity_loop body nil step boundaries.val boundaries.bound
  have hout : out = boundaries := Slice.val_inj hval
  rw [hout] at hloop
  simpa [body, store.Policy.clone_boundaries, store.Policy.clone_boundaries_loop,
    core.slice.Slice.iter, bind_ok] using hloop

private theorem clone_visible_parents_eq (parents : Slice store.VisibleParent) :
    store.Policy.clone_visible_parents parents = .ok parents := by
  let body : core.slice.iter.Iter store.VisibleParent × alloc.vec.Vec store.VisibleParent →
      Result (ControlFlow (core.slice.iter.Iter store.VisibleParent × alloc.vec.Vec store.VisibleParent)
        (alloc.vec.Vec store.VisibleParent)) :=
    fun st => store.Policy.clone_visible_parents_loop.body st.1 st.2
  have step : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)) := by
    intro x xs acc room
    simp only [body, store.Policy.clone_visible_parents_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, visibleParentClone x,
      alloc.vec.Vec.push_of_lt acc x room]
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, store.Policy.clone_visible_parents_loop.body]
  obtain ⟨out, hloop, hval⟩ :=
    iter_push_identity_loop body nil step parents.val parents.bound
  have hout : out = parents := Slice.val_inj hval
  rw [hout] at hloop
  simpa [body, store.Policy.clone_visible_parents, store.Policy.clone_visible_parents_loop,
    core.slice.Slice.iter, bind_ok] using hloop

private theorem clone_ceilings_eq (sites : Slice policy.ScopedCeiling) :
    store.Policy.clone_ceilings sites = .ok sites := by
  let body : core.slice.iter.Iter policy.ScopedCeiling × alloc.vec.Vec policy.ScopedCeiling →
      Result (ControlFlow (core.slice.iter.Iter policy.ScopedCeiling × alloc.vec.Vec policy.ScopedCeiling)
        (alloc.vec.Vec policy.ScopedCeiling)) :=
    fun st => store.Policy.clone_ceilings_loop.body st.1 st.2
  have step : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)) := by
    intro x xs acc room
    have hscope := nameClone x.scope
    have hceil := clone_ceiling_eq x.ceiling
    simp only [body, store.Policy.clone_ceilings_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hscope, hceil,
      alloc.vec.Vec.push_of_lt acc x room]
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, store.Policy.clone_ceilings_loop.body]
  obtain ⟨out, hloop, hval⟩ :=
    iter_push_identity_loop body nil step sites.val sites.bound
  have hout : out = sites := Slice.val_inj hval
  rw [hout] at hloop
  simpa [body, store.Policy.clone_ceilings, store.Policy.clone_ceilings_loop,
    core.slice.Slice.iter, bind_ok] using hloop

private theorem clone_types_eq (types : Slice name.Text) :
    store.Policy.clone_types types = .ok types := by
  let body : core.slice.iter.Iter name.Text × alloc.vec.Vec name.Text →
      Result (ControlFlow (core.slice.iter.Iter name.Text × alloc.vec.Vec name.Text)
        (alloc.vec.Vec name.Text)) :=
    fun st => store.Policy.clone_types_loop.body st.1 st.2
  have step : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)) := by
    intro x xs acc room
    simp only [body, store.Policy.clone_types_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, textClone x,
      alloc.vec.Vec.push_of_lt acc x room]
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, store.Policy.clone_types_loop.body]
  obtain ⟨out, hloop, hval⟩ :=
    iter_push_identity_loop body nil step types.val types.bound
  have hout : out = types := Slice.val_inj hval
  rw [hout] at hloop
  simpa [body, store.Policy.clone_types, store.Policy.clone_types_loop,
    core.slice.Slice.iter, bind_ok] using hloop

theorem policy_clone_eq (p : store.Policy) :
    store.Policy.clone_from p = .ok p := by
  have hr := clone_roles_eq p.roles
  have hb := clone_assignments_eq p.bindings
  have hm := clone_memberships_eq p.memberships
  have hbd := clone_boundaries_eq p.boundaries
  have hvp := clone_visible_parents_eq p.visible_parents
  have hc := clone_ceilings_eq p.ceilings
  have ht := clone_types_eq p.as_written_types
  cases p with
  | mk roles bindings memberships boundaries visible_parents ceilings as_written_types =>
    simp only [store.Policy.clone_from, alloc.vec.Vec.deref_eq, bind_ok, hr, hb, hm, hbd,
      hvp, hc, ht]


private theorem covered_by_pattern_ok (pattern : domain.Pattern) (scope : name.Name) :
    ∃ b, policy.expand.covered_by_pattern pattern scope = .ok b := by
  by_cases longer : scope.segments.val.length > pattern.atoms.val.length
  · refine ⟨false, ?_⟩
    have hcond : Slice.len scope.segments > alloc.vec.Vec.len pattern.atoms := by
      change scope.segments.val.length > pattern.atoms.val.length
      exact longer
    simp only [policy.expand.covered_by_pattern, name.Name.impl.segments, alloc.vec.Vec.deref_eq,
      bind_ok, hcond, ite_true]
  · have hle : scope.segments.val.length ≤ pattern.atoms.val.length :=
      Nat.le_of_not_gt longer
    let body : Std.Usize → Result (ControlFlow Std.Usize Bool) :=
      fun i => policy.expand.covered_by_pattern_loop.body pattern.atoms scope i
    have hbound : scope.segments.val.length < UScalarTy.Usize.size := scope.segments.bound
    have step : ∀ i, i.val < scope.segments.val.length →
        (∃ y, body i = .ok (.done y)) ∨
        (∃ j, j.val = i.val + 1 ∧ body i = .ok (.cont j)) := by
      intro i hi
      have hiv : i.val < pattern.atoms.val.length := Nat.lt_of_lt_of_le hi hle
      have hroom : i.val + 1 < UScalarTy.Usize.size := by
        have := scope.segments.bound
        omega
      let j : Std.Usize := ⟨i.val + 1, hroom⟩
      have hnext : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok j :=
        UScalar.add_of_lt i ⟨1, by decide⟩ (by simpa using hroom)
      have hseg : name.Name.impl.segments scope = .ok scope.segments := rfl
      have hcond : i < Slice.len scope.segments := by
        change i.val < scope.segments.val.length
        exact hi
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
          pattern.atoms i = .ok pattern.atoms.val[i.val] := by
        change Slice.index_usize pattern.atoms i = .ok pattern.atoms.val[i.val]
        exact Slice.index_usize_of_lt pattern.atoms i hiv
      have hidxScope : Slice.index_usize scope.segments i = .ok scope.segments.val[i.val] :=
        Slice.index_usize_of_lt scope.segments i hi
      simp only [body, policy.expand.covered_by_pattern_loop.body, hseg, bind_ok,
        hidx, hcond, ite_true]
      cases hatom : pattern.atoms.val[i.val] with
      | Id label =>
        simp only [bind_ok, hnext]
        exact Or.inr ⟨j, rfl, rfl⟩
      | Literal value =>
        have hb : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
            value scope.segments.val[i.val] = .ok (decide (value ≠ scope.segments.val[i.val])) := by
          simpa [hidxScope] using textNe_exact value scope.segments.val[i.val]
        cases hv : decide (value ≠ scope.segments.val[i.val]) with
        | true =>
          refine Or.inl ⟨false, ?_⟩
          simp only [bind_ok, hidxScope, hb, hv, hnext, ite_true]
        | false =>
          simp only [bind_ok, hidxScope, hb, hv, hnext, Bool.false_eq_true, ite_false]
          exact Or.inr ⟨j, rfl, rfl⟩
    have done : ∀ i, scope.segments.val.length ≤ i.val →
        ∃ y, body i = .ok (.done y) := by
      intro i hi
      refine ⟨true, ?_⟩
      have hseg : name.Name.impl.segments scope = .ok scope.segments := rfl
      have hnot : ¬ i < Slice.len scope.segments := by
        change ¬ i.val < scope.segments.val.length
        omega
      simp only [body, policy.expand.covered_by_pattern_loop.body, hseg, bind_ok,
        hnot, ite_false]
    obtain ⟨y, hloop⟩ := indexed_loop_ok body scope.segments.val.length hbound step done
      ⟨0, by decide⟩ (Nat.zero_le _)
    refine ⟨y, ?_⟩
    have hnot : ¬ Slice.len scope.segments > alloc.vec.Vec.len pattern.atoms := by
      change ¬ scope.segments.val.length > pattern.atoms.val.length
      exact longer
    simp only [policy.expand.covered_by_pattern, name.Name.impl.segments, alloc.vec.Vec.deref_eq,
      bind_ok, hnot, ite_false]
    exact hloop

private theorem below_pattern_ok (pattern : domain.Pattern) (scope : name.Name) :
    ∃ b, policy.expand.below_pattern pattern scope = .ok b := by
  by_cases shorter : scope.segments.val.length ≤ pattern.atoms.val.length
  · refine ⟨false, ?_⟩
    have hcond : Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms := by
      change scope.segments.val.length ≤ pattern.atoms.val.length
      exact shorter
    simp only [policy.expand.below_pattern, name.Name.impl.segments, alloc.vec.Vec.deref_eq, bind_ok,
      hcond, ite_true]
  · have hgt : pattern.atoms.val.length < scope.segments.val.length :=
      Nat.lt_of_not_ge shorter
    let body : Std.Usize → Result (ControlFlow Std.Usize Bool) :=
      fun i => policy.expand.below_pattern_loop.body pattern.atoms scope i
    have hbound : pattern.atoms.val.length < UScalarTy.Usize.size := pattern.atoms.bound
    have step : ∀ i, i.val < pattern.atoms.val.length →
        (∃ y, body i = .ok (.done y)) ∨
        (∃ j, j.val = i.val + 1 ∧ body i = .ok (.cont j)) := by
      intro i hi
      have hiScope : i.val < scope.segments.val.length := Nat.lt_trans hi hgt
      have hroom : i.val + 1 < UScalarTy.Usize.size := by
        have := pattern.atoms.bound
        omega
      let j : Std.Usize := ⟨i.val + 1, hroom⟩
      have hnext : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok j :=
        UScalar.add_of_lt i ⟨1, by decide⟩ (by simpa using hroom)
      have hseg : name.Name.impl.segments scope = .ok scope.segments := rfl
      have hcond : i < alloc.vec.Vec.len pattern.atoms := by
        change i.val < pattern.atoms.val.length
        exact hi
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
          pattern.atoms i = .ok pattern.atoms.val[i.val] := by
        change Slice.index_usize pattern.atoms i = .ok pattern.atoms.val[i.val]
        exact Slice.index_usize_of_lt pattern.atoms i hi
      have hidxScope : Slice.index_usize scope.segments i = .ok scope.segments.val[i.val] :=
        Slice.index_usize_of_lt scope.segments i hiScope
      simp only [body, policy.expand.below_pattern_loop.body, hseg, bind_ok, hidx, hcond, ite_true]
      cases hatom : pattern.atoms.val[i.val] with
      | Id label =>
        simp only [bind_ok, hnext]
        exact Or.inr ⟨j, rfl, rfl⟩
      | Literal value =>
        have hb : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
            value scope.segments.val[i.val] = .ok (decide (value ≠ scope.segments.val[i.val])) := by
          simpa [hidxScope] using textNe_exact value scope.segments.val[i.val]
        cases hv : decide (value ≠ scope.segments.val[i.val]) with
        | true =>
          refine Or.inl ⟨false, ?_⟩
          simp only [bind_ok, hidxScope, hb, hv, hnext, ite_true]
        | false =>
          simp only [bind_ok, hidxScope, hb, hv, hnext, Bool.false_eq_true, ite_false]
          exact Or.inr ⟨j, rfl, rfl⟩
    have done : ∀ i, pattern.atoms.val.length ≤ i.val →
        ∃ y, body i = .ok (.done y) := by
      intro i hi
      refine ⟨true, ?_⟩
      have hnot : ¬ i < alloc.vec.Vec.len pattern.atoms := by
        change ¬ i.val < pattern.atoms.val.length
        omega
      simp only [body, policy.expand.below_pattern_loop.body, hnot, ite_false]
    obtain ⟨y, hloop⟩ := indexed_loop_ok body pattern.atoms.val.length hbound step done
      ⟨0, by decide⟩ (Nat.zero_le _)
    refine ⟨y, ?_⟩
    have hnot : ¬ Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms := by
      change ¬ scope.segments.val.length ≤ pattern.atoms.val.length
      exact shorter
    simp only [policy.expand.below_pattern, name.Name.impl.segments, alloc.vec.Vec.deref_eq, bind_ok,
      hnot, ite_false]
    exact hloop

private theorem store_pattern_below_ok (pattern : domain.Pattern) (scope : name.Name) :
    ∃ b, store.pattern_below pattern scope = .ok b := by
  by_cases shorter : scope.segments.val.length ≤ pattern.atoms.val.length
  · refine ⟨false, ?_⟩
    have hcond : Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms := by
      change scope.segments.val.length ≤ pattern.atoms.val.length
      exact shorter
    simp only [store.pattern_below, name.Name.impl.segments, alloc.vec.Vec.deref_eq, bind_ok,
      hcond, ite_true]
  · have hgt : pattern.atoms.val.length < scope.segments.val.length :=
      Nat.lt_of_not_ge shorter
    let body : Std.Usize → Result (ControlFlow Std.Usize Bool) :=
      fun i => store.pattern_below_loop.body pattern.atoms scope i
    have hbound : pattern.atoms.val.length < UScalarTy.Usize.size := pattern.atoms.bound
    have step : ∀ i, i.val < pattern.atoms.val.length →
        (∃ y, body i = .ok (.done y)) ∨
        (∃ j, j.val = i.val + 1 ∧ body i = .ok (.cont j)) := by
      intro i hi
      have hiScope : i.val < scope.segments.val.length := Nat.lt_trans hi hgt
      have hroom : i.val + 1 < UScalarTy.Usize.size := by
        have := pattern.atoms.bound
        omega
      let j : Std.Usize := ⟨i.val + 1, hroom⟩
      have hnext : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok j :=
        UScalar.add_of_lt i ⟨1, by decide⟩ (by simpa using hroom)
      have hseg : name.Name.impl.segments scope = .ok scope.segments := rfl
      have hcond : i < alloc.vec.Vec.len pattern.atoms := by
        change i.val < pattern.atoms.val.length
        exact hi
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
          pattern.atoms i = .ok pattern.atoms.val[i.val] := by
        change Slice.index_usize pattern.atoms i = .ok pattern.atoms.val[i.val]
        exact Slice.index_usize_of_lt pattern.atoms i hi
      have hidxScope : Slice.index_usize scope.segments i = .ok scope.segments.val[i.val] :=
        Slice.index_usize_of_lt scope.segments i hiScope
      simp only [body, store.pattern_below_loop.body, hseg, bind_ok, hidx, hcond, ite_true]
      cases hatom : pattern.atoms.val[i.val] with
      | Id label =>
        simp only [bind_ok, hnext]
        exact Or.inr ⟨j, rfl, rfl⟩
      | Literal value =>
        have hb : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
            value scope.segments.val[i.val] = .ok (decide (value ≠ scope.segments.val[i.val])) := by
          simpa [hidxScope] using textNe_exact value scope.segments.val[i.val]
        cases hv : decide (value ≠ scope.segments.val[i.val]) with
        | true =>
          refine Or.inl ⟨false, ?_⟩
          simp only [bind_ok, hidxScope, hb, hv, hnext, ite_true]
        | false =>
          simp only [bind_ok, hidxScope, hb, hv, hnext, Bool.false_eq_true, ite_false]
          exact Or.inr ⟨j, rfl, rfl⟩
    have done : ∀ i, pattern.atoms.val.length ≤ i.val →
        ∃ y, body i = .ok (.done y) := by
      intro i hi
      refine ⟨true, ?_⟩
      have hnot : ¬ i < alloc.vec.Vec.len pattern.atoms := by
        change ¬ i.val < pattern.atoms.val.length
        omega
      simp only [body, store.pattern_below_loop.body, hnot, ite_false]
    obtain ⟨y, hloop⟩ := indexed_loop_ok body pattern.atoms.val.length hbound step done
      ⟨0, by decide⟩ (Nat.zero_le _)
    refine ⟨y, ?_⟩
    have hnot : ¬ Slice.len scope.segments ≤ alloc.vec.Vec.len pattern.atoms := by
      change ¬ scope.segments.val.length ≤ pattern.atoms.val.length
      exact shorter
    simp only [store.pattern_below, name.Name.impl.segments, alloc.vec.Vec.deref_eq, bind_ok,
      hnot, ite_false]
    exact hloop

private theorem as_written_pattern_covers_ok (pattern : domain.Pattern) (scope : name.Name) :
    ∃ b, policy.expand.as_written_pattern_covers pattern scope = .ok b := by
  by_cases shorter : scope.segments.val.length < pattern.atoms.val.length
  · refine ⟨false, ?_⟩
    have hcond : Slice.len scope.segments < alloc.vec.Vec.len pattern.atoms := by
      change scope.segments.val.length < pattern.atoms.val.length
      exact shorter
    simp only [policy.expand.as_written_pattern_covers, name.Name.impl.segments,
      alloc.vec.Vec.deref_eq, bind_ok, hcond, ite_true]
  · have hge : pattern.atoms.val.length ≤ scope.segments.val.length :=
      Nat.le_of_not_gt shorter
    let body : Std.Usize → Result (ControlFlow Std.Usize Bool) :=
      fun i => policy.expand.as_written_pattern_covers_loop.body pattern.atoms scope i
    have hbound : pattern.atoms.val.length < UScalarTy.Usize.size := pattern.atoms.bound
    have step : ∀ i, i.val < pattern.atoms.val.length →
        (∃ y, body i = .ok (.done y)) ∨
        (∃ j, j.val = i.val + 1 ∧ body i = .ok (.cont j)) := by
      intro i hi
      have hiScope : i.val < scope.segments.val.length := Nat.lt_of_lt_of_le hi hge
      have hroom : i.val + 1 < UScalarTy.Usize.size := by
        have := pattern.atoms.bound
        omega
      let j : Std.Usize := ⟨i.val + 1, hroom⟩
      have hnext : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok j :=
        UScalar.add_of_lt i ⟨1, by decide⟩ (by simpa using hroom)
      have hseg : name.Name.impl.segments scope = .ok scope.segments := rfl
      have hcond : i < alloc.vec.Vec.len pattern.atoms := by
        change i.val < pattern.atoms.val.length
        exact hi
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
          pattern.atoms i = .ok pattern.atoms.val[i.val] := by
        change Slice.index_usize pattern.atoms i = .ok pattern.atoms.val[i.val]
        exact Slice.index_usize_of_lt pattern.atoms i hi
      have hidxScope : Slice.index_usize scope.segments i = .ok scope.segments.val[i.val] :=
        Slice.index_usize_of_lt scope.segments i hiScope
      simp only [body, policy.expand.as_written_pattern_covers_loop.body, hseg, bind_ok,
        hidx, hcond, ite_true]
      cases hatom : pattern.atoms.val[i.val] with
      | Id label =>
        simp only [bind_ok, hnext]
        exact Or.inr ⟨j, rfl, rfl⟩
      | Literal value =>
        have hb : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
            value scope.segments.val[i.val] = .ok (decide (value ≠ scope.segments.val[i.val])) := by
          simpa [hidxScope] using textNe_exact value scope.segments.val[i.val]
        cases hv : decide (value ≠ scope.segments.val[i.val]) with
        | true =>
          refine Or.inl ⟨false, ?_⟩
          simp only [bind_ok, hidxScope, hb, hv, hnext, ite_true]
        | false =>
          simp only [bind_ok, hidxScope, hb, hv, hnext, Bool.false_eq_true, ite_false]
          exact Or.inr ⟨j, rfl, rfl⟩
    have done : ∀ i, pattern.atoms.val.length ≤ i.val →
        ∃ y, body i = .ok (.done y) := by
      intro i hi
      refine ⟨true, ?_⟩
      have hnot : ¬ i < alloc.vec.Vec.len pattern.atoms := by
        change ¬ i.val < pattern.atoms.val.length
        omega
      simp only [body, policy.expand.as_written_pattern_covers_loop.body, hnot, ite_false]
    obtain ⟨y, hloop⟩ := indexed_loop_ok body pattern.atoms.val.length hbound step done
      ⟨0, by decide⟩ (Nat.zero_le _)
    refine ⟨y, ?_⟩
    have hnot : ¬ Slice.len scope.segments < alloc.vec.Vec.len pattern.atoms := by
      change ¬ scope.segments.val.length < pattern.atoms.val.length
      exact shorter
    simp only [policy.expand.as_written_pattern_covers, name.Name.impl.segments,
      alloc.vec.Vec.deref_eq, bind_ok, hnot, ite_false]
    exact hloop

private theorem atom_overlaps_ok (a b : domain.Atom) :
    ∃ x, policy.expand.atom_overlaps a b = .ok x := by
  cases a with
  | Literal x =>
    cases b with
    | Literal y => exact ⟨decide (x = y), textEquality x y⟩
    | Id y => exact ⟨true, rfl⟩
  | Id x =>
    cases b <;> exact ⟨true, rfl⟩

private theorem patterns_overlap_ok (left right : domain.Pattern) :
    ∃ b, policy.expand.patterns_overlap left right = .ok b := by
  let body : Std.Usize → Result (ControlFlow Std.Usize Bool) :=
    fun i => policy.expand.patterns_overlap_loop.body left right i
  have hbound : left.atoms.val.length < UScalarTy.Usize.size := left.atoms.bound
  have step : ∀ i, i.val < left.atoms.val.length →
      (∃ y, body i = .ok (.done y)) ∨
      (∃ j, j.val = i.val + 1 ∧ body i = .ok (.cont j)) := by
    intro i hi
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := left.atoms.bound
      omega
    let j : Std.Usize := ⟨i.val + 1, hroom⟩
    have hnext : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok j :=
      UScalar.add_of_lt i ⟨1, by decide⟩ (by simpa using hroom)
    have hcond : i < alloc.vec.Vec.len left.atoms := by
      change i.val < left.atoms.val.length
      exact hi
    have hidxLeft : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        left.atoms i = .ok left.atoms.val[i.val] := by
      change Slice.index_usize left.atoms i = .ok left.atoms.val[i.val]
      exact Slice.index_usize_of_lt left.atoms i hi
    simp only [body, policy.expand.patterns_overlap_loop.body, hcond, ite_true, hidxLeft,
      bind_ok]
    by_cases hr : i.val < right.atoms.val.length
    · have hcondR : i < alloc.vec.Vec.len right.atoms := by
        change i.val < right.atoms.val.length
        exact hr
      have hidxRight : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
          right.atoms i = .ok right.atoms.val[i.val] := by
        change Slice.index_usize right.atoms i = .ok right.atoms.val[i.val]
        exact Slice.index_usize_of_lt right.atoms i hr
      simp only [hcondR, ite_true, hidxRight, bind_ok]
      obtain ⟨x, hx⟩ := atom_overlaps_ok left.atoms.val[i.val] right.atoms.val[i.val]
      cases x with
      | true =>
        simp only [hx, bind_ok, hnext, ite_true]
        exact Or.inr ⟨j, rfl, rfl⟩
      | false =>
        refine Or.inl ⟨false, ?_⟩
        simp only [hx, bind_ok, Bool.false_eq_true, ite_false]
    · have hnotR : ¬ i < alloc.vec.Vec.len right.atoms := by
        change ¬ i.val < right.atoms.val.length
        exact hr
      refine Or.inl ⟨true, ?_⟩
      simp only [hnotR, ite_false]
  have done : ∀ i, left.atoms.val.length ≤ i.val →
      ∃ y, body i = .ok (.done y) := by
    intro i hi
    refine ⟨true, ?_⟩
    have hnot : ¬ i < alloc.vec.Vec.len left.atoms := by
      change ¬ i.val < left.atoms.val.length
      omega
    simp only [body, policy.expand.patterns_overlap_loop.body, hnot, ite_false]
  obtain ⟨y, hloop⟩ := indexed_loop_ok body left.atoms.val.length hbound step done
    ⟨0, by decide⟩ (Nat.zero_le _)
  refine ⟨y, ?_⟩
  simpa [body, policy.expand.patterns_overlap, policy.expand.patterns_overlap_loop] using hloop

private theorem duplicate_variable_ok (pattern : domain.Pattern) (name1 : name.Text)
    (limit : Std.Usize) (hlimit : limit.val ≤ pattern.atoms.val.length) :
    ∃ b, policy.expand.duplicate_variable pattern name1 limit = .ok b := by
  let body : Std.Usize → Result (ControlFlow Std.Usize Bool) :=
    fun i => policy.expand.duplicate_variable_loop.body pattern name1 limit i
  have hbound : limit.val < UScalarTy.Usize.size :=
    Nat.lt_of_le_of_lt hlimit pattern.atoms.bound
  have step : ∀ i, i.val < limit.val →
      (∃ y, body i = .ok (.done y)) ∨
      (∃ j, j.val = i.val + 1 ∧ body i = .ok (.cont j)) := by
    intro i hi
    have hiPat : i.val < pattern.atoms.val.length := Nat.lt_of_lt_of_le hi hlimit
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := pattern.atoms.bound
      omega
    let j : Std.Usize := ⟨i.val + 1, hroom⟩
    have hnext : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok j :=
      UScalar.add_of_lt i ⟨1, by decide⟩ (by simpa using hroom)
    have hcond : i < limit := hi
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
        pattern.atoms i = .ok pattern.atoms.val[i.val] := by
      change Slice.index_usize pattern.atoms i = .ok pattern.atoms.val[i.val]
      exact Slice.index_usize_of_lt pattern.atoms i hiPat
    simp only [body, policy.expand.duplicate_variable_loop.body, hcond, ite_true, hidx,
      bind_ok]
    cases hatom : pattern.atoms.val[i.val] with
    | Literal v =>
      simp only [bind_ok, hnext]
      exact Or.inr ⟨j, rfl, rfl⟩
    | Id existing =>
      have hb := textEquality existing name1
      cases hv : decide (existing = name1) with
      | true =>
        refine Or.inl ⟨true, ?_⟩
        simp only [hb, hv, bind_ok, ite_true]
      | false =>
        simp only [hb, hv, bind_ok, Bool.false_eq_true, ite_false, hnext]
        exact Or.inr ⟨j, rfl, rfl⟩
  have done : ∀ i, limit.val ≤ i.val →
      ∃ y, body i = .ok (.done y) := by
    intro i hi
    refine ⟨false, ?_⟩
    have hnot : ¬ i < limit := by
      change ¬ i.val < limit.val
      omega
    simp only [body, policy.expand.duplicate_variable_loop.body, hnot, ite_false]
  obtain ⟨y, hloop⟩ := indexed_loop_ok body limit.val hbound step done
    ⟨0, by decide⟩ (Nat.zero_le _)
  refine ⟨y, ?_⟩
  simpa [body, policy.expand.duplicate_variable, policy.expand.duplicate_variable_loop] using hloop


private theorem role_ok (self : store.Policy) (name1 : name.Text) :
    ∃ r, policy.expand.Policy.role self name1 = .ok r := by
  let body : core.slice.iter.Iter store.Role → Result (ControlFlow (core.slice.iter.Iter store.Role)
      (Option store.Role)) := fun it => policy.expand.Policy.role_loop.body name1 it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) := ⟨none, by simp [body, policy.expand.Policy.role_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro role rest
    have hb : name.Text.Insts.CoreCmpPartialEqText.eq role.name name1 =
        .ok (decide (role.name = name1)) := textEquality role.name name1
    simp only [body, policy.expand.Policy.role_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases hdec : decide (role.name = name1) with
    | true => exact Or.inl ⟨some role, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step self.roles.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.Policy.role, policy.expand.Policy.role_loop, core.slice.Slice.iter,
    bind_ok, alloc.vec.Vec.deref_eq] using hy

private theorem group_contains_ok (self : store.Policy) (group subject : name.Text) :
    ∃ b, policy.expand.Policy.group_contains self group subject = .ok b := by
  let body : core.slice.iter.Iter store.Membership → Result
      (ControlFlow (core.slice.iter.Iter store.Membership) Bool) :=
    fun it => policy.expand.Policy.group_contains_loop.body group subject it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.group_contains_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro membership rest
    have hg : name.Text.Insts.CoreCmpPartialEqText.eq membership.group group =
        .ok (decide (membership.group = group)) := textEquality _ _
    simp only [body, policy.expand.Policy.group_contains_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hg]
    cases hgv : decide (membership.group = group) with
    | false => exact Or.inr rfl
    | true =>
      have hs : name.Text.Insts.CoreCmpPartialEqText.eq membership.subject subject =
          .ok (decide (membership.subject = subject)) := textEquality _ _
      simp only [bind_ok, hs]
      cases hsv : decide (membership.subject = subject) with
      | true => exact Or.inl ⟨true, rfl⟩
      | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step self.memberships.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.Policy.group_contains, policy.expand.Policy.group_contains_loop,
    core.slice.Slice.iter, bind_ok, alloc.vec.Vec.deref_eq] using hy

private theorem subject_member_ok (self : store.Policy) (subject : name.Text)
    (recipient : store.Recipient) :
    ∃ b, policy.expand.Policy.subject_member self subject recipient = .ok b := by
  cases recipient with
  | Subject id =>
    refine ⟨decide (id = subject), ?_⟩
    simp [policy.expand.Policy.subject_member, textEquality id subject]
  | Group group =>
    obtain ⟨b, hb⟩ := group_contains_ok self group subject
    exact ⟨b, by simp [policy.expand.Policy.subject_member, hb]⟩

private theorem selects_ok (selectors : Slice policy.Selector)
    (permission : descriptor.Permission) (effect : policy.Effect) :
    ∃ b, policy.expand.selects selectors permission effect = .ok b := by
  let body : core.slice.iter.Iter policy.Selector → Result
      (ControlFlow (core.slice.iter.Iter policy.Selector) Bool) :=
    fun it => policy.expand.selects_loop.body permission effect it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.selects_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro selector rest
    obtain ⟨b, hb⟩ := selector_selects_ok selector permission effect
    simp only [body, policy.expand.selects_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases b with
    | true => exact Or.inl ⟨true, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step selectors.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.selects, policy.expand.selects_loop,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] using hy

private theorem roles_select_ok (self : store.Policy) (names : Slice name.Text)
    (permission : descriptor.Permission) (effect : policy.Effect) :
    ∃ b, policy.expand.Policy.roles_select self names permission effect = .ok b := by
  let body : core.slice.iter.Iter name.Text → Result
      (ControlFlow (core.slice.iter.Iter name.Text) Bool) :=
    fun it => policy.expand.Policy.roles_select_loop.body self permission effect it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.roles_select_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro name1 rest
    obtain ⟨o, ho⟩ := role_ok self name1
    simp only [body, policy.expand.Policy.roles_select_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, ho]
    cases o with
    | none => exact Or.inr rfl
    | some role =>
      obtain ⟨b, hb⟩ := selects_ok role.selectors permission effect
      simp only [alloc.vec.Vec.deref_eq, bind_ok, hb]
      cases b with
      | true => exact Or.inl ⟨true, rfl⟩
      | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step names.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.Policy.roles_select, policy.expand.Policy.roles_select_loop,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] using hy

private theorem matches_ok (self : store.Policy) (grant : policy.Grant)
    (permission : descriptor.Permission) :
    ∃ b, policy.expand.Policy.matches self grant permission = .ok b := by
  cases hs : grant.selection with
  | Roles names =>
    obtain ⟨b, hb⟩ := roles_select_ok self names permission grant.effect
    exact ⟨b, by simp [policy.expand.Policy.matches, hs, alloc.vec.Vec.deref_eq, hb]⟩
  | Selectors sels =>
    obtain ⟨b, hb⟩ := selects_ok sels permission grant.effect
    exact ⟨b, by simp [policy.expand.Policy.matches, hs, alloc.vec.Vec.deref_eq, hb]⟩

private theorem lookup_key_ok (catalog : descriptor.Catalog) (name1 : name.Text) :
    ∃ o, policy.expand.Catalog.lookup_key catalog name1 = .ok o := by
  let body : core.slice.iter.Iter descriptor.Key → Result
      (ControlFlow (core.slice.iter.Iter descriptor.Key) (Option descriptor.Key)) :=
    fun it => policy.expand.Catalog.lookup_key_loop.body name1 it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨none, by simp [body, policy.expand.Catalog.lookup_key_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro key rest
    have hb : name.Text.Insts.CoreCmpPartialEqText.eq key.permission.key name1 =
        .ok (decide (key.permission.key = name1)) := textEquality _ _
    simp only [body, policy.expand.Catalog.lookup_key_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases hdec : decide (key.permission.key = name1) with
    | true => exact Or.inl ⟨some key, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step catalog.keys.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.Catalog.lookup_key, policy.expand.Catalog.lookup_key_loop,
    descriptor.Catalog.impl.keys, alloc.vec.Vec.deref_eq,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] using hy


private theorem pattern_matches_name_ok (pattern : domain.Pattern) (name1 : name.Name) :
    ∃ b, policy.expand.pattern_matches_name pattern name1 = .ok b := by
  have hseg : name.Name.impl.segments name1 = .ok name1.segments := rfl
  simp only [policy.expand.pattern_matches_name, hseg, bind_ok]
  by_cases same : alloc.vec.Vec.len pattern.atoms = Slice.len name1.segments
  · obtain ⟨b, hb⟩ := covered_by_pattern_ok pattern name1
    exact ⟨b, by simp [same, hb]⟩
  · exact ⟨false, by simp [same]⟩

private theorem patterns_match_name_ok (patterns : Slice domain.Pattern) (name1 : name.Name) :
    ∃ b, policy.expand.patterns_match_name patterns name1 = .ok b := by
  let body : core.slice.iter.Iter domain.Pattern → Result
      (ControlFlow (core.slice.iter.Iter domain.Pattern) Bool) :=
    fun it => policy.expand.patterns_match_name_loop.body name1 it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.patterns_match_name_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro pattern rest
    obtain ⟨b, hb⟩ := pattern_matches_name_ok pattern name1
    simp only [body, policy.expand.patterns_match_name_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases b with
    | true => exact Or.inl ⟨true, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step patterns.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.patterns_match_name, policy.expand.patterns_match_name_loop,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] using hy

private theorem resource_patterns_match_ok (resource : descriptor.Resource) (scope : name.Name) :
    ∃ b, policy.expand.resource_patterns_match resource scope = .ok b := by
  obtain ⟨b, hb⟩ := patterns_match_name_ok resource.patterns scope
  exact ⟨b, by simp [policy.expand.resource_patterns_match, alloc.vec.Vec.deref_eq, hb]⟩

private theorem key_reaches_name_ok (key : descriptor.Key) (name1 : name.Name) :
    ∃ b, policy.expand.key_reaches_name key name1 = .ok b := by
  let body : core.slice.iter.Iter domain.Pattern → Result
      (ControlFlow (core.slice.iter.Iter domain.Pattern) Bool) :=
    fun it => policy.expand.key_reaches_name_loop.body name1 it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.key_reaches_name_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro pattern rest
    obtain ⟨b, hb⟩ := covered_by_pattern_ok pattern name1
    simp only [body, policy.expand.key_reaches_name_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases b with
    | true => exact Or.inl ⟨true, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step key.patterns.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.key_reaches_name, policy.expand.key_reaches_name_loop,
    core.slice.Slice.iter, bind_ok, alloc.vec.Vec.deref_eq] using hy

private theorem contains_name_ok (names : Slice name.Name) (candidate : name.Name) :
    ∃ b, policy.expand.contains_name names candidate = .ok b := by
  let body : core.slice.iter.Iter name.Name → Result
      (ControlFlow (core.slice.iter.Iter name.Name) Bool) :=
    fun it => policy.expand.contains_name_loop.body candidate it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.contains_name_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro name1 rest
    have hb := nameEquality name1 candidate
    simp only [body, policy.expand.contains_name_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases h : decide (name1.segments.val = candidate.segments.val) with
    | true => exact Or.inl ⟨true, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step names.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.contains_name, policy.expand.contains_name_loop,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] using hy

private theorem any_pattern_covers_ok (patterns : Slice domain.Pattern) (scope : name.Name) :
    ∃ b, policy.expand.any_pattern_covers patterns scope = .ok b := by
  let body : core.slice.iter.Iter domain.Pattern → Result
      (ControlFlow (core.slice.iter.Iter domain.Pattern) Bool) :=
    fun it => policy.expand.any_pattern_covers_loop.body scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.any_pattern_covers_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro pattern rest
    obtain ⟨b, hb⟩ := covered_by_pattern_ok pattern scope
    simp only [body, policy.expand.any_pattern_covers_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases b with
    | true => exact Or.inl ⟨true, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step patterns.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.any_pattern_covers, policy.expand.any_pattern_covers_loop,
    core.slice.Slice.iter, bind_ok] using hy

private theorem resource_matches_exact_ok (catalog : descriptor.Catalog) (scope : name.Name) :
    ∃ b, policy.expand.Policy.resource_matches_exact catalog scope = .ok b := by
  let body : core.slice.iter.Iter descriptor.Resource → Result
      (ControlFlow (core.slice.iter.Iter descriptor.Resource) Bool) :=
    fun it => policy.expand.Policy.resource_matches_exact_loop.body scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.resource_matches_exact_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro resource rest
    obtain ⟨b, hb⟩ := resource_patterns_match_ok resource scope
    simp only [body, policy.expand.Policy.resource_matches_exact_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases b with
    | true => exact Or.inl ⟨true, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step catalog.resources.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.Policy.resource_matches_exact,
    policy.expand.Policy.resource_matches_exact_loop, core.slice.Slice.iter, bind_ok,
    alloc.vec.Vec.deref_eq] using hy

private theorem declared_visible_ok (self : store.Policy) (subject : name.Text) (scope : name.Name) :
    ∃ b, policy.expand.Policy.declared_visible self subject scope = .ok b := by
  let body : core.slice.iter.Iter store.VisibleParent → Result
      (ControlFlow (core.slice.iter.Iter store.VisibleParent) Bool) :=
    fun it => policy.expand.Policy.declared_visible_loop.body subject scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.declared_visible_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro entry rest
    have hs := textEquality entry.subject subject
    have hn := nameEquality entry.scope scope
    cases hv : decide (entry.subject = subject) with
    | false =>
      exact Or.inr (by simp [body, policy.expand.Policy.declared_visible_loop.body,
        core.slice.iter.IteratorSliceIter.next_cons, policy.expand.same_name, hs, hv])
    | true =>
      cases hnv : decide (entry.scope.segments.val = scope.segments.val) with
      | true =>
        exact Or.inl ⟨true, by simp [body, policy.expand.Policy.declared_visible_loop.body,
          core.slice.iter.IteratorSliceIter.next_cons, policy.expand.same_name, hs, hv, hn, hnv]⟩
      | false =>
        exact Or.inr (by simp [body, policy.expand.Policy.declared_visible_loop.body,
          core.slice.iter.IteratorSliceIter.next_cons, policy.expand.same_name, hs, hv, hn, hnv])
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step self.visible_parents.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.Policy.declared_visible,
    policy.expand.Policy.declared_visible_loop, core.slice.Slice.iter, bind_ok,
    alloc.vec.Vec.deref_eq] using hy

private theorem patternParent_ok (p : domain.Pattern) :
    ∃ out, descriptor.geometry.Pattern.parent p = .ok out := by
  cases p with
  | mk atoms =>
    have hc : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone atoms = .ok atoms :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atomClone a)
    let out : domain.Pattern := ⟨⟨atoms.val.dropLast.dropLast, by
      change (List.dropLast (List.dropLast atoms.val)).length < UScalarTy.Usize.size
      rw [List.length_dropLast, List.length_dropLast]
      have h := atoms.bound
      omega⟩⟩
    cases h1 : atoms.val.getLast? with
    | none =>
      cases h2 : atoms.val.dropLast.getLast? with
      | none =>
        exact ⟨out, by simp [descriptor.geometry.Pattern.parent, hc, bind_ok,
          alloc.vec.Vec.pop, h1, h2, out]⟩
      | some a =>
        cases a <;>
          exact ⟨out, by simp [descriptor.geometry.Pattern.parent, hc, bind_ok,
            alloc.vec.Vec.pop, h1, h2, out]⟩
    | some a =>
      cases a with
      | Literal x =>
        cases h2 : atoms.val.dropLast.getLast? with
        | none =>
          exact ⟨out, by simp [descriptor.geometry.Pattern.parent, hc, bind_ok,
            alloc.vec.Vec.pop, h1, h2, out]⟩
        | some b =>
          cases b <;>
            exact ⟨out, by simp [descriptor.geometry.Pattern.parent, hc, bind_ok,
              alloc.vec.Vec.pop, h1, h2, out]⟩
      | Id x =>
        exact ⟨out, by simp [descriptor.geometry.Pattern.parent, hc, bind_ok,
          alloc.vec.Vec.pop, h1, out]⟩

private theorem store_is_private_rule_ok (p : store.Policy) (key : name.Text)
    (scope : name.Name) (explicit : Bool) :
    ∃ b, store.is_private_rule p key scope explicit = .ok b := by
  by_cases hp : explicit = true
  · refine ⟨true, by simp [store.is_private_rule, hp]⟩
  · have hfalse : explicit = false := by cases explicit <;> simp_all
    let body : core.slice.iter.Iter store.Boundary → Result
        (ControlFlow (core.slice.iter.Iter store.Boundary) Bool) :=
      fun it => store.is_private_rule_loop.body key scope it
    have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
      ⟨false, by simp [body, store.is_private_rule_loop.body]⟩
    have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
        body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
      intro boundary rest
      have hk : name.Text.Insts.CoreCmpPartialEqText.eq boundary.key key =
          .ok (decide (boundary.key = key)) := textEquality _ _
      simp only [body, store.is_private_rule_loop.body,
        core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hk]
      cases hkv : decide (boundary.key = key) with
      | false => exact Or.inr rfl
      | true =>
        obtain ⟨b, hb⟩ :=
          store_pattern_below_ok boundary.level scope
        simp only [bind_ok, hb]
        cases b with
        | true => exact Or.inl ⟨true, rfl⟩
        | false => exact Or.inr rfl
    obtain ⟨y, hy⟩ := iter_loop_ok body nil step p.boundaries.val
    refine ⟨y, ?_⟩
    simpa [store.is_private_rule, hfalse, store.is_private_rule_loop,
      core.slice.Slice.iter, bind_ok, alloc.vec.Vec.deref_eq] using hy


private theorem ne_ok_of_eq {α : Type} (inst : core.cmp.PartialEq α α) {a b : α}
    (h : ∃ x, inst.eq a b = .ok x) :
    ∃ x, core.cmp.PartialEq.ne.trait_default inst a b = .ok x := by
  obtain ⟨x, hx⟩ := h
  exact ⟨!x, by simp [core.cmp.PartialEq.ne.trait_default, hx]⟩

private theorem selected_keys_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (grant : policy.Grant) :
    ∃ out, policy.expand.Policy.selected_keys self catalog grant = .ok out := by
  let body : core.slice.iter.Iter descriptor.Key × alloc.vec.Vec name.Text →
      Result (ControlFlow (core.slice.iter.Iter descriptor.Key × alloc.vec.Vec name.Text)
        (alloc.vec.Vec name.Text)) :=
    fun st => policy.expand.Policy.selected_keys_loop.body self grant st.1 st.2
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, policy.expand.Policy.selected_keys_loop.body]
  have step : ∀ x xs acc, acc.val.length + 1 < UScalarTy.Usize.size →
      ∃ out, body (⟨x :: xs⟩, acc) = .ok (.cont (⟨xs⟩, out)) ∧
        out.val.length ≤ acc.val.length + 1 := by
    intro key rest acc room
    obtain ⟨b, hb⟩ := matches_ok self grant key.permission
    simp only [body, policy.expand.Policy.selected_keys_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases b with
    | false =>
      exact ⟨acc, by simp, by simp⟩
    | true =>
      have hclone := textClone key.permission.key
      let next : alloc.vec.Vec name.Text := ⟨acc.val ++ [key.permission.key], by simpa using room⟩
      refine ⟨next, ?_, ?_⟩
      · simp only [bind_ok, hclone, alloc.vec.Vec.push_of_lt acc _ room]
        rfl
      · simp [next]
  obtain ⟨out, hloop⟩ :=
    iter_grow_loop_ok body nil step catalog.keys.val (alloc.vec.Vec.new name.Text)
      (by simpa using catalog.keys.bound)
  refine ⟨out, ?_⟩
  simpa [body, policy.expand.Policy.selected_keys, policy.expand.Policy.selected_keys_loop,
    descriptor.Catalog.impl.keys, alloc.vec.Vec.deref_eq,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] using hloop

private theorem keys_valid_for_scope_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (grant : policy.Grant) (scope : name.Name) :
    ∃ b, policy.expand.Policy.keys_valid_for_scope self catalog grant scope = .ok b := by
  let body : core.slice.iter.Iter name.Text → Result
      (ControlFlow (core.slice.iter.Iter name.Text) Bool) :=
    fun it => policy.expand.Policy.keys_valid_for_scope_loop.body catalog scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨true, by simp [body, policy.expand.Policy.keys_valid_for_scope_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro name1 rest
    obtain ⟨o, ho⟩ := lookup_key_ok catalog name1
    simp only [body, policy.expand.Policy.keys_valid_for_scope_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, ho]
    cases o with
    | none => exact Or.inr rfl
    | some key =>
      obtain ⟨b, hb⟩ := key_reaches_name_ok key scope
      simp only [bind_ok, hb]
      cases b with
      | true => exact Or.inr rfl
      | false => exact Or.inl ⟨false, rfl⟩
  obtain ⟨v, hv⟩ := selected_keys_ok self catalog grant
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step v.val
  refine ⟨y, ?_⟩
  simp only [policy.expand.Policy.keys_valid_for_scope, hv, bind_ok,
    alloc.vec.Vec.deref_eq, core.slice.Slice.iter,
    policy.expand.Policy.keys_valid_for_scope_loop]
  exact hy

private theorem grant_has_readable_key_reaching_ok (self : store.Policy)
    (catalog : descriptor.Catalog) (grant : policy.Grant) (scope : name.Name) :
    ∃ b, policy.expand.Policy.grant_has_readable_key_reaching self catalog grant scope = .ok b := by
  let body : core.slice.iter.Iter name.Text → Result
      (ControlFlow (core.slice.iter.Iter name.Text) Bool) :=
    fun it => policy.expand.Policy.grant_has_readable_key_reaching_loop.body catalog scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.grant_has_readable_key_reaching_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro name1 rest
    obtain ⟨o, ho⟩ := lookup_key_ok catalog name1
    simp only [body, policy.expand.Policy.grant_has_readable_key_reaching_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, ho]
    cases o with
    | none => exact Or.inr rfl
    | some key =>
      obtain ⟨b, hb⟩ := key_reaches_name_ok key scope
      simp only [bind_ok, hb]
      cases b with
      | false => exact Or.inr rfl
      | true =>
        cases key.permission.class <;>
          first
          | exact Or.inl ⟨true, rfl⟩
          | exact Or.inr rfl
  obtain ⟨v, hv⟩ := selected_keys_ok self catalog grant
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step v.val
  refine ⟨y, ?_⟩
  simp only [policy.expand.Policy.grant_has_readable_key_reaching, hv, bind_ok,
    alloc.vec.Vec.deref_eq, core.slice.Slice.iter,
    policy.expand.Policy.grant_has_readable_key_reaching_loop]
  exact hy


private theorem target_inner_ok (out : alloc.vec.Vec domain.Pattern) (parent : domain.Pattern) :
    ∃ pair, descriptor.Binding.target_patterns_loop0_loop0 out parent
      (⟨0, by decide⟩ : Std.Usize) = .ok pair := by
  let body : Std.Usize → Result (ControlFlow Std.Usize (domain.Pattern × Bool)) :=
    fun j => descriptor.Binding.target_patterns_loop0_loop0.body out parent j
  have hbound : out.val.length < UScalarTy.Usize.size := out.bound
  have step : ∀ j, j.val < out.val.length →
      (∃ y, body j = .ok (.done y)) ∨
      (∃ j', j'.val = j.val + 1 ∧ body j = .ok (.cont j')) := by
    intro j hj
    have hroom : j.val + 1 < UScalarTy.Usize.size := by
      have := out.bound
      omega
    let jnext : Std.Usize := ⟨j.val + 1, hroom⟩
    have hnext : (j + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok jnext :=
      UScalar.add_of_lt j ⟨1, by decide⟩ (by simpa using hroom)
    have hcond : j < alloc.vec.Vec.len out := by
      change j.val < out.val.length
      exact hj
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Pattern)
        out j = .ok out.val[j.val] := by
      change Slice.index_usize out j = .ok out.val[j.val]
      exact Slice.index_usize_of_lt out j hj
    simp only [body, descriptor.Binding.target_patterns_loop0_loop0.body, hcond, ite_true,
      hidx, bind_ok]
    by_cases same : alloc.vec.Vec.len out.val[j.val].atoms = alloc.vec.Vec.len parent.atoms
    · simp only [same, ite_true]
      obtain ⟨b, hb⟩ := Hierarchy.pattern_overlaps out.val[j.val] parent
      simp only [hb, bind_ok]
      cases b with
      | true =>
        exact Or.inl ⟨(parent, true), by simp⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, hnext, bind_ok]
        exact Or.inr ⟨jnext, rfl, rfl⟩
    · simp only [same, ite_false, hnext, bind_ok]
      exact Or.inr ⟨jnext, rfl, rfl⟩
  have done : ∀ j, out.val.length ≤ j.val →
      ∃ y, body j = .ok (.done y) := by
    intro j hj
    refine ⟨(parent, false), ?_⟩
    have hnot : ¬ j < alloc.vec.Vec.len out := by
      change ¬ j.val < out.val.length
      omega
    simp only [body, descriptor.Binding.target_patterns_loop0_loop0.body, hnot, ite_false]
  obtain ⟨pair, hloop⟩ := indexed_loop_ok body out.val.length hbound step done
    (⟨0, by decide⟩ : Std.Usize) (Nat.zero_le _)
  refine ⟨pair, ?_⟩
  simpa [body, descriptor.Binding.target_patterns_loop0_loop0] using hloop


private theorem target_outer_runs (v : alloc.vec.Vec domain.Pattern) (n : Nat) :
    ∀ (i : Std.Usize) (out : alloc.vec.Vec domain.Pattern),
      v.val.length - i.val = n → i.val ≤ v.val.length → out.val.length ≤ i.val →
      ∃ steps res, steps ≤ n + 1 ∧
        Runs (fun st : alloc.vec.Vec domain.Pattern × Std.Usize =>
            descriptor.Binding.target_patterns_loop0.body v st.1 st.2)
          (out, i) steps (.ok res) := by
  induction n with
  | zero =>
    intro i out hdiff hle hout
    have hnot : ¬ i < alloc.vec.Vec.len v := by
      change ¬ i.val < v.val.length
      omega
    refine ⟨1, out, Nat.le_refl _, .done ?_⟩
    simp only [descriptor.Binding.target_patterns_loop0.body, hnot, ite_false]
  | succ n ih =>
    intro i out hdiff hle hout
    have hlt : i.val < v.val.length := by omega
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := v.bound
      omega
    let inext : Std.Usize := ⟨i.val + 1, hroom⟩
    have hnext : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok inext :=
      UScalar.add_of_lt i ⟨1, by decide⟩ (by simpa using hroom)
    have hcond : i < alloc.vec.Vec.len v := by
      change i.val < v.val.length
      exact hlt
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Pattern)
        v i = .ok v.val[i.val] := by
      change Slice.index_usize v i = .ok v.val[i.val]
      exact Slice.index_usize_of_lt v i hlt
    obtain ⟨par, hpar⟩ := patternParent_ok v.val[i.val]
    obtain ⟨pair, hpair⟩ := target_inner_ok out par
    rcases pair with ⟨parent1, duplicate⟩
    have hdiffNext : v.val.length - inext.val = n := by
      simp only [inext]
      omega
    have hleNext : inext.val ≤ v.val.length := by
      simp only [inext]
      omega
    cases duplicate with
    | true =>
      have houtNext : out.val.length ≤ inext.val := by
        simp only [inext]
        omega
      obtain ⟨steps, res, hsteps, run⟩ := ih inext out hdiffNext hleNext houtNext
      have hstep : (fun st : alloc.vec.Vec domain.Pattern × Std.Usize =>
          descriptor.Binding.target_patterns_loop0.body v st.1 st.2) (out, i) =
          .ok (.cont (out, inext)) := by
        simp only [descriptor.Binding.target_patterns_loop0.body, hcond, ite_true, hidx,
          hpar, bind_ok, hpair]
        simp [hnext]
      refine ⟨steps + 1, res, by omega, .cont hstep run⟩
    | false =>
      have hpush : out.val.length + 1 < UScalarTy.Usize.size := by
        have := v.bound
        omega
      let outNext : alloc.vec.Vec domain.Pattern :=
        ⟨out.val ++ [parent1], by simpa using hpush⟩
      have houtNext : outNext.val.length ≤ inext.val := by
        simp only [outNext, inext, List.length_append, List.length_singleton]
        omega
      obtain ⟨steps, res, hsteps, run⟩ := ih inext outNext hdiffNext hleNext houtNext
      have hstep : (fun st : alloc.vec.Vec domain.Pattern × Std.Usize =>
          descriptor.Binding.target_patterns_loop0.body v st.1 st.2) (out, i) =
          .ok (.cont (outNext, inext)) := by
        simp only [descriptor.Binding.target_patterns_loop0.body, hcond, ite_true, hidx,
          hpar, bind_ok, hpair]
        simp only [Bool.false_eq_true, ite_false, alloc.vec.Vec.push_of_lt out parent1 hpush,
          outNext, hnext, bind_ok]
      refine ⟨steps + 1, res, by omega, .cont hstep run⟩

private theorem target_patterns_ok (self : descriptor.Binding) :
    ∃ out, descriptor.Binding.target_patterns self = .ok out := by
  have hclone : alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone self.patterns =
      .ok self.patterns :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun p _ => patternClone p)
  cases ht : self.target with
  | Root =>
    exact ⟨self.patterns, by simp [descriptor.Binding.target_patterns, ht, hclone]⟩
  | Resource t =>
    exact ⟨self.patterns, by simp [descriptor.Binding.target_patterns, ht, hclone]⟩
  | Parent t =>
    exact ⟨self.patterns, by simp [descriptor.Binding.target_patterns, ht, hclone]⟩
  | ParentOf t =>
    obtain ⟨steps, res, hsteps, run⟩ :=
      target_outer_runs self.patterns self.patterns.val.length
        (⟨0, by decide⟩ : Std.Usize) (alloc.vec.Vec.new domain.Pattern)
        (by simp) (Nat.zero_le _) (by simp)
    have budget : steps ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val := by
      show steps ≤ UScalarTy.Usize.size
      have := self.patterns.bound
      omega
    have hloop : Aeneas.Bounded.loop (fun st : alloc.vec.Vec domain.Pattern × Std.Usize =>
        descriptor.Binding.target_patterns_loop0.body self.patterns st.1 st.2)
        (alloc.vec.Vec.new domain.Pattern, (⟨0, by decide⟩ : Std.Usize)) = .ok res :=
      run.iterate_eq budget
    have htarget : descriptor.Binding.target_patterns_loop0 self.patterns
        (alloc.vec.Vec.new domain.Pattern) (⟨0, by decide⟩ : Std.Usize) = .ok res := by
      simpa [descriptor.Binding.target_patterns_loop0] using hloop
    refine ⟨res, ?_⟩
    simp [descriptor.Binding.target_patterns, ht, htarget]


private theorem binding_matches_target_ok (binding : descriptor.Binding) (target : name.Name) :
    ∃ b, policy.expand.binding_matches_target binding target = .ok b := by
  let body : core.slice.iter.Iter domain.Pattern → Result
      (ControlFlow (core.slice.iter.Iter domain.Pattern) Bool) :=
    fun it => policy.expand.binding_matches_target_loop.body target it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.binding_matches_target_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro pattern rest
    obtain ⟨b, hb⟩ := pattern_matches_name_ok pattern target
    simp only [body, policy.expand.binding_matches_target_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases b with
    | true => exact Or.inl ⟨true, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨pats, hpats⟩ := target_patterns_ok binding
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step pats.val
  refine ⟨y, ?_⟩
  simp only [policy.expand.binding_matches_target, hpats, bind_ok,
    alloc.vec.Vec.deref_eq, core.slice.Slice.iter,
    policy.expand.binding_matches_target_loop]
  exact hy

private theorem isRoot_ok (scope : name.Name) :
    ∃ b, name.Name.is_root scope = .ok b ∧ (b = true ↔ scope.segments.val = []) := by
  refine ⟨decide (scope.segments.val = []), nameIsRoot scope, ?_⟩
  simp [decide_eq_true_eq]

private theorem read_target_ok (requirement : descriptor.Requirement) (scope : name.Name) :
    ∃ out, policy.expand.Policy.read_target requirement scope = .ok out := by
  cases ht : requirement.binding.target with
  | Root =>
    refine ⟨⟨alloc.vec.Vec.new name.Text⟩, ?_⟩
    simp [policy.expand.Policy.read_target, ht, nameRoot]
  | Resource t =>
    refine ⟨scope, ?_⟩
    simp [policy.expand.Policy.read_target, ht, nameClone scope]
  | Parent t =>
    obtain ⟨out, hout⟩ : ∃ out, name.Name.parent scope = .ok out := ⟨_, nameParent scope⟩
    exact ⟨out, by simp [policy.expand.Policy.read_target, ht, hout]⟩
  | ParentOf t =>
    obtain ⟨out, hout⟩ : ∃ out, name.Name.parent scope = .ok out := ⟨_, nameParent scope⟩
    exact ⟨out, by simp [policy.expand.Policy.read_target, ht, hout]⟩

private theorem strict_descendant_ok (parent child : name.Name) :
    ∃ b, policy.expand.strict_descendant parent child = .ok b := by
  obtain ⟨b, hb, _⟩ := prefixTest parent child
  cases b with
  | false =>
    exact ⟨false, by simp [policy.expand.strict_descendant, hb]⟩
  | true =>
    have hn := nameEquality parent child
    refine ⟨Bool.not (decide (parent.segments.val = child.segments.val)), ?_⟩
    simp [policy.expand.strict_descendant, hb, policy.expand.same_name, hn]

private theorem local_parent_ok (catalog : descriptor.Catalog) (scope : name.Name) :
    ∃ b, policy.expand.Policy.local_parent catalog scope = .ok b := by
  obtain ⟨rooth, hroot, _⟩ := isRoot_ok scope
  cases rooth with
  | true =>
    exact ⟨true, by simp [policy.expand.Policy.local_parent, hroot]⟩
  | false =>
    obtain ⟨ir, hir, _⟩ := Hierarchy.catalog_is_resource catalog scope
    cases ir with
    | false =>
      exact ⟨true, by simp [policy.expand.Policy.local_parent, hroot, hir]⟩
    | true =>
      obtain ⟨b2, h2⟩ := resource_matches_exact_ok catalog scope
      exact ⟨!b2, by simp [policy.expand.Policy.local_parent, hroot, hir, h2]⟩

private theorem is_collection_prefix_ok (catalog : descriptor.Catalog) (scope : name.Name) :
    ∃ b, policy.expand.Policy.is_collection_prefix catalog scope = .ok b := by
  let body : core.slice.iter.Iter descriptor.Resource → Result
      (ControlFlow (core.slice.iter.Iter descriptor.Resource) Bool) :=
    fun it => policy.expand.Policy.is_collection_prefix_loop.body scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.is_collection_prefix_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro resource rest
    obtain ⟨b, hb⟩ := any_pattern_covers_ok resource.patterns scope
    simp only [body, policy.expand.Policy.is_collection_prefix_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.vec.Vec.deref_eq, hb]
    cases b with
    | true => exact Or.inl ⟨true, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step catalog.resources.val
  let rem : Std.Usize :=
    ⟨scope.segments.val.length % (2 : Nat),
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 2)) (by decide)⟩
  have hmod : (Slice.len scope.segments % (⟨2, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok rem := by
    have h := UScalar.mod_of_ne_zero (Slice.len scope.segments) (⟨2, by decide⟩ : Std.Usize)
      (by decide)
    simpa [rem] using h
  obtain ⟨rooth, hroot, _⟩ := isRoot_ok scope
  cases rooth with
  | true =>
    exact ⟨false, by simp [policy.expand.Policy.is_collection_prefix, hroot]⟩
  | false =>
    by_cases hzero : scope.segments.val.length % (2 : Nat) = 0
    · have hrem0 : rem = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj hzero
      refine ⟨false, ?_⟩
      simp [policy.expand.Policy.is_collection_prefix, hroot, name.Name.impl.segments, hmod,
        hrem0]
    · have hrem0 : rem ≠ (⟨0, by decide⟩ : Std.Usize) := by
        intro eq
        exact hzero (congrArg UScalar.val eq)
      refine ⟨y, ?_⟩
      simpa [policy.expand.Policy.is_collection_prefix, hroot, name.Name.impl.segments,
        hmod, hrem0, policy.expand.Policy.is_collection_prefix_loop, core.slice.Slice.iter,
        alloc.vec.Vec.deref_eq] using hy

private theorem private_capable_ok (self : store.Policy) (key : name.Text) (scope : name.Name) :
    ∃ b, policy.expand.Policy.private_capable self key scope = .ok b := by
  let body : core.slice.iter.Iter store.Boundary → Result
      (ControlFlow (core.slice.iter.Iter store.Boundary) Bool) :=
    fun it => policy.expand.Policy.private_capable_loop.body key scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.private_capable_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro boundary rest
    have hk : name.Text.Insts.CoreCmpPartialEqText.eq boundary.key key =
        .ok (decide (boundary.key = key)) := textEquality _ _
    simp only [body, policy.expand.Policy.private_capable_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hk]
    cases hkv : decide (boundary.key = key) with
    | false => exact Or.inr rfl
    | true =>
      obtain ⟨b, hb⟩ := covered_by_pattern_ok boundary.level scope
      simp only [bind_ok, hb]
      cases b with
      | true => exact Or.inl ⟨true, rfl⟩
      | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step self.boundaries.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.Policy.private_capable, policy.expand.Policy.private_capable_loop,
    core.slice.Slice.iter, bind_ok, alloc.vec.Vec.deref_eq] using hy

private theorem below_boundary_ok (self : store.Policy) (key : name.Text) (scope : name.Name) :
    ∃ b, policy.expand.Policy.below_boundary self key scope = .ok b := by
  let body : core.slice.iter.Iter store.Boundary → Result
      (ControlFlow (core.slice.iter.Iter store.Boundary) Bool) :=
    fun it => policy.expand.Policy.below_boundary_loop.body key scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.below_boundary_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro boundary rest
    have hk : name.Text.Insts.CoreCmpPartialEqText.eq boundary.key key =
        .ok (decide (boundary.key = key)) := textEquality _ _
    simp only [body, policy.expand.Policy.below_boundary_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hk]
    cases hkv : decide (boundary.key = key) with
    | false => exact Or.inr rfl
    | true =>
      obtain ⟨b, hb⟩ := below_pattern_ok boundary.level scope
      simp only [bind_ok, hb]
      cases b with
      | true => exact Or.inl ⟨true, rfl⟩
      | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step self.boundaries.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.Policy.below_boundary, policy.expand.Policy.below_boundary_loop,
    core.slice.Slice.iter, bind_ok, alloc.vec.Vec.deref_eq] using hy

private theorem key_patterns_overlap_level_ok (patterns : Slice domain.Pattern)
    (level : domain.Pattern) :
    ∃ b, policy.expand.key_patterns_overlap_level patterns level = .ok b := by
  let body : core.slice.iter.Iter domain.Pattern → Result
      (ControlFlow (core.slice.iter.Iter domain.Pattern) Bool) :=
    fun it => policy.expand.key_patterns_overlap_level_loop.body level it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.key_patterns_overlap_level_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro pattern rest
    by_cases hlen : alloc.vec.Vec.len level.atoms ≤ alloc.vec.Vec.len pattern.atoms
    · simp only [body, policy.expand.key_patterns_overlap_level_loop.body,
        core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hlen, ite_true]
      obtain ⟨b, hb⟩ := patterns_overlap_ok level pattern
      simp only [hb, bind_ok]
      cases b with
      | true => exact Or.inl ⟨true, rfl⟩
      | false => exact Or.inr rfl
    · have hnot : ¬ alloc.vec.Vec.len level.atoms ≤ alloc.vec.Vec.len pattern.atoms := hlen
      exact Or.inr (by simp [body, policy.expand.key_patterns_overlap_level_loop.body,
        core.slice.iter.IteratorSliceIter.next_cons, hnot])
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step patterns.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.key_patterns_overlap_level,
    policy.expand.key_patterns_overlap_level_loop, core.slice.Slice.iter, bind_ok] using hy


private theorem grant_requirement_permit_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (assignment : store.Assignment) (key : descriptor.Key)
    (candidate target : name.Name) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.grant_requirement_permit self catalog subject assignment key
      candidate target visible_prefixes = .ok b := by
  obtain ⟨b, hb, _⟩ := prefixTest assignment.grant.scope target
  simp only [policy.expand.Policy.grant_requirement_permit, hb, bind_ok]
  cases b with
  | false => exact ⟨false, rfl⟩
  | true =>
    obtain ⟨b1, h1⟩ := matches_ok self assignment.grant key.permission
    simp only [h1, bind_ok]
    cases b1 with
    | false => exact ⟨false, rfl⟩
    | true =>
      obtain ⟨b2, h2⟩ := effect_eq_ok assignment.grant.effect policy.Effect.Forbid
      simp only [h2, bind_ok]
      cases b2 with
      | true => exact ⟨false, rfl⟩
      | false =>
        cases hp : assignment.grant.private with
        | true => exact ⟨false, by simp⟩
        | false =>
          cases hpred : assignment.grant.predicate with
          | some p => exact ⟨false, by simp⟩
          | none =>
            cases hme : assignment.grant.may_error with
            | true => exact ⟨false, by simp⟩
            | false =>
              obtain ⟨b4, h4⟩ := store_is_private_rule_ok self key.permission.key
                assignment.grant.scope false
              simp only [policy.expand.Policy.is_private_rule_for_key, h4, bind_ok]
              cases b4 with
              | true => exact ⟨false, rfl⟩
              | false =>
                cases assignment.recipient with
                | Subject id => exact ⟨true, by simp⟩
                | Group grp =>
                  obtain ⟨b5, h5⟩ := strict_descendant_ok assignment.grant.scope candidate
                  simp only [h5, bind_ok]
                  cases b5 with
                  | false => exact ⟨false, rfl⟩
                  | true =>
                    obtain ⟨b6, h6⟩ := contains_name_ok visible_prefixes assignment.grant.scope
                    simp only [h6, bind_ok]
                    cases b6 with
                    | true => exact ⟨true, rfl⟩
                    | false => exact ⟨false, rfl⟩


private theorem requirement_readable_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (candidate target : name.Name) (key : descriptor.Key)
    (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.requirement_readable self catalog subject candidate target key
      visible_prefixes = .ok b := by
  let body : core.slice.iter.Iter store.Assignment × Bool →
      Result (ControlFlow (core.slice.iter.Iter store.Assignment × Bool) Bool) :=
    fun st => policy.expand.Policy.requirement_readable_loop.body self.roles self.bindings
      self.memberships self.boundaries self.visible_parents self.ceilings
      self.as_written_types catalog subject candidate target key visible_prefixes st.1 st.2
  have nil : ∀ s, ∃ y, body (⟨[]⟩, s) = .ok (.done y) := by
    intro s
    exact ⟨s, by simp [body, policy.expand.Policy.requirement_readable_loop.body]⟩
  have step : ∀ x xs s, (∃ y, body (⟨x :: xs⟩, s) = .ok (.done y)) ∨
      ∃ s', body (⟨x :: xs⟩, s) = .ok (.cont (⟨xs⟩, s')) := by
    intro assignment rest permit
    simp only [body, policy.expand.Policy.requirement_readable_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    obtain ⟨b, hb⟩ := subject_member_ok self subject assignment.recipient
    simp only [hb, bind_ok]
    cases b with
    | false => exact Or.inr ⟨permit, by simp⟩
    | true =>
      obtain ⟨b1, h1, _⟩ := prefixTest assignment.grant.scope target
      simp only [h1, bind_ok]
      cases b1 with
      | false => exact Or.inr ⟨permit, by simp⟩
      | true =>
        obtain ⟨b2, h2⟩ := matches_ok self assignment.grant key.permission
        simp only [h2, bind_ok]
        cases b2 with
        | false => exact Or.inr ⟨permit, by simp⟩
        | true =>
          obtain ⟨b3, h3⟩ := effect_eq_ok assignment.grant.effect policy.Effect.Forbid
          simp only [h3, bind_ok]
          cases b3 with
          | true => exact Or.inl ⟨false, by simp⟩
          | false =>
            obtain ⟨b4, h4⟩ := grant_requirement_permit_ok self catalog subject assignment key
              candidate target visible_prefixes
            simp only [h4, bind_ok]
            cases b4 with
            | true => exact Or.inr ⟨true, by simp⟩
            | false => exact Or.inr ⟨permit, by simp⟩
  obtain ⟨y, hy⟩ := iter_pair_loop_ok body nil step self.bindings.val false
  refine ⟨y, ?_⟩
  simpa [body, policy.expand.Policy.requirement_readable,
    policy.expand.Policy.requirement_readable_loop, core.slice.Slice.iter,
    alloc.vec.Vec.deref_eq, bind_ok] using hy


private theorem method_observes_read_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (candidate : name.Name) (method : descriptor.Method)
    (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.method_observes_read self catalog subject candidate method
      visible_prefixes = .ok b := by
  let body : core.slice.iter.Iter descriptor.Requirement → Result
      (ControlFlow (core.slice.iter.Iter descriptor.Requirement) Bool) :=
    fun it => policy.expand.Policy.method_observes_read_loop.body self catalog subject
      candidate visible_prefixes it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨true, by simp [body, policy.expand.Policy.method_observes_read_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro requirement rest
    simp only [body, policy.expand.Policy.method_observes_read_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    cases hcond : requirement.condition with
    | some c =>
      refine Or.inl ⟨false, ?_⟩
      simp [core.option.Option.is_some]
    | none =>
      obtain ⟨o, ho⟩ := lookup_key_ok catalog requirement.permission.key
      simp only [core.option.Option.is_some_none, Bool.false_eq_true, ite_false,
        ho, bind_ok]
      cases o with
      | none => exact Or.inl ⟨false, rfl⟩
      | some key =>
        obtain ⟨target, htarget⟩ := read_target_ok requirement candidate
        simp only [htarget, bind_ok]
        obtain ⟨b1, hb1⟩ := binding_matches_target_ok requirement.binding target
        simp only [hb1, bind_ok]
        cases b1 with
        | false => exact Or.inl ⟨false, rfl⟩
        | true =>
          obtain ⟨b2, hb2⟩ := requirement_readable_ok self catalog subject candidate target key
            visible_prefixes
          simp only [hb2, bind_ok]
          cases b2 with
          | true => exact Or.inr rfl
          | false => exact Or.inl ⟨false, rfl⟩
  by_cases empty : method.requirements.val.isEmpty = true
  · have he : alloc.vec.Vec.is_empty method.requirements = .ok true := by
      change Result.ok method.requirements.val.isEmpty = .ok true
      rw [empty]
    refine ⟨false, ?_⟩
    simp [policy.expand.Policy.method_observes_read, he]
  · have hfalse : method.requirements.val.isEmpty = false := by
      cases h : method.requirements.val.isEmpty <;> simp_all
    have he : alloc.vec.Vec.is_empty method.requirements = .ok false := by
      change Result.ok method.requirements.val.isEmpty = .ok false
      rw [hfalse]
    obtain ⟨y, hy⟩ := iter_loop_ok body nil step method.requirements.val
    refine ⟨y, ?_⟩
    simpa [policy.expand.Policy.method_observes_read, he, bind_ok,
      policy.expand.Policy.method_observes_read_loop, core.slice.Slice.iter,
      alloc.vec.Vec.deref_eq] using hy

private theorem any_read_method_allowed_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (candidate : name.Name) (resource_type : name.Text)
    (operation : descriptor.Standard) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.any_read_method_allowed self catalog subject candidate
      resource_type operation visible_prefixes = .ok b := by
  let body : core.slice.iter.Iter descriptor.Method → Result
      (ControlFlow (core.slice.iter.Iter descriptor.Method) Bool) :=
    fun it => policy.expand.Policy.any_read_method_allowed_loop.body self catalog subject
      candidate resource_type operation visible_prefixes it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.any_read_method_allowed_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro method rest
    simp only [body, policy.expand.Policy.any_read_method_allowed_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    cases ha : method.address with
    | none =>
      refine Or.inr ?_
      simp
    | some address =>
      obtain ⟨eb, heb⟩ := ne_ok_of_eq descriptor.Standard.Insts.CoreCmpPartialEqStandard
        (standard_eq_ok address.operation operation)
      simp only [heb, bind_ok]
      cases eb with
      | true => exact Or.inr rfl
      | false =>
        obtain ⟨tb, htb⟩ := ne_ok_of_eq name.Text.Insts.CoreCmpPartialEqText
          ⟨decide (address.resource_type = resource_type),
            textEquality address.resource_type resource_type⟩
        simp only [htb, bind_ok]
        cases tb with
        | true => exact Or.inr rfl
        | false =>
          cases method.disposition with
          | Requirements =>
            cases method.item_filter with
            | some p => exact Or.inr (by simp)
            | none =>
              cases method.batch with
              | some b => exact Or.inr (by simp)
              | none =>
                let mreq : descriptor.Method :=
                  { rpc := method.rpc, input := method.input,
                    disposition := descriptor.Disposition.Requirements, effect := method.effect,
                    requirements := method.requirements, address := some address, batch := none,
                    item_filter := none, server_streaming := method.server_streaming,
                    writer := method.writer }
                obtain ⟨b5, hb5⟩ := method_observes_read_ok self catalog subject candidate
                  mreq visible_prefixes
                cases b5 with
                | true => exact Or.inl ⟨true, by simp [mreq, hb5]⟩
                | false => exact Or.inr (by simp [mreq, hb5])
          | HandlerPolicy id => exact Or.inr (by simp)
          | Unimplemented => exact Or.inr (by simp)
          | Undeclared => exact Or.inr (by simp)
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step catalog.methods.val
  refine ⟨y, ?_⟩
  simpa [body, policy.expand.Policy.any_read_method_allowed,
    policy.expand.Policy.any_read_method_allowed_loop, descriptor.Catalog.impl.methods,
    alloc.vec.Vec.deref_eq,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] using hy

private theorem type_read_allowed_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (candidate : name.Name) (resource_type : name.Text)
    (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.type_read_allowed self catalog subject candidate resource_type
      visible_prefixes = .ok b := by
  obtain ⟨b, hb⟩ := any_read_method_allowed_ok self catalog subject candidate resource_type
    descriptor.Standard.Get visible_prefixes
  cases b with
  | true =>
    exact ⟨true, by simp [policy.expand.Policy.type_read_allowed, hb]⟩
  | false =>
    obtain ⟨b2, hb2⟩ := any_read_method_allowed_ok self catalog subject candidate resource_type
      descriptor.Standard.List visible_prefixes
    exact ⟨b2, by simp [policy.expand.Policy.type_read_allowed, hb, hb2]⟩

private theorem observed_read_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (candidate : name.Name) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.observed_read self catalog subject candidate visible_prefixes = .ok b := by
  let body : core.slice.iter.Iter descriptor.Resource → Result
      (ControlFlow (core.slice.iter.Iter descriptor.Resource) Bool) :=
    fun it => policy.expand.Policy.observed_read_loop.body self catalog.service
      catalog.resources catalog.methods catalog.keys catalog.schema subject candidate
      visible_prefixes it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.observed_read_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro resource rest
    simp only [body, policy.expand.Policy.observed_read_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    obtain ⟨b, hb⟩ := resource_patterns_match_ok resource candidate
    simp only [hb, bind_ok]
    cases b with
    | false => exact Or.inr rfl
    | true =>
      obtain ⟨b1, hb1⟩ := type_read_allowed_ok self catalog subject candidate
        resource.resource_type visible_prefixes
      simp only [hb1, bind_ok]
      cases b1 with
      | true => exact Or.inl ⟨true, rfl⟩
      | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step catalog.resources.val
  refine ⟨y, ?_⟩
  simpa [body, policy.expand.Policy.observed_read, policy.expand.Policy.observed_read_loop,
    core.slice.Slice.iter, alloc.vec.Vec.deref_eq, bind_ok] using hy


private theorem textSharedNe_exact (a b : name.Text) :
    core.cmp.impls.PartialEqShared.ne name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (decide (a ≠ b)) := by
  change core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
    .ok (decide (a ≠ b))
  exact textNe_exact a b

private theorem same_name_ok (a b : name.Name) :
    ∃ x, policy.expand.same_name a b = .ok x := by
  refine ⟨decide (a.segments.val = b.segments.val), ?_⟩
  simpa [policy.expand.same_name] using nameEquality a b

private theorem direct_visibility_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) :
    ∃ b, policy.expand.Policy.direct_visibility self catalog subject scope = .ok b := by
  let body : core.slice.iter.Iter store.Assignment → Result
      (ControlFlow (core.slice.iter.Iter store.Assignment) Bool) :=
    fun it => policy.expand.Policy.direct_visibility_loop.body self.roles self.bindings
      self.memberships self.boundaries self.visible_parents self.ceilings
      self.as_written_types catalog subject scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.direct_visibility_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro assignment rest
    simp only [body, policy.expand.Policy.direct_visibility_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    cases assignment.recipient with
    | Group g =>
      exact Or.inr (by simp)
    | Subject id =>
      have hb := textSharedNe_exact id subject
      simp only [hb, bind_ok]
      cases hne : decide (id ≠ subject) with
      | true => exact Or.inr (by simp)
      | false =>
        obtain ⟨eb, heb⟩ := ne_ok_of_eq policy.Effect.Insts.CoreCmpPartialEqEffect
          (effect_eq_ok assignment.grant.effect policy.Effect.Permit)
        simp only [heb, bind_ok]
        cases eb with
        | true => exact Or.inr (by simp)
        | false =>
          cases assignment.grant.private with
          | true => exact Or.inr (by simp)
          | false =>
            cases assignment.grant.predicate with
            | some p => exact Or.inr (by simp [core.option.Option.is_some])
            | none =>
              cases assignment.grant.may_error with
              | true => exact Or.inr (by simp)
              | false =>
                obtain ⟨b3, hb3⟩ := same_name_ok assignment.grant.scope scope
                simp only [hb3, bind_ok]
                cases b3 with
                | false => exact Or.inr (by simp)
                | true =>
                  obtain ⟨b4, hb4⟩ := grant_has_readable_key_reaching_ok self catalog
                    assignment.grant scope
                  simp only [hb4, bind_ok]
                  cases b4 with
                  | true => exact Or.inl ⟨true, by simp⟩
                  | false => exact Or.inr (by simp)
  obtain ⟨rooth, hroot, _⟩ := isRoot_ok scope
  cases rooth with
  | true =>
    exact ⟨true, by simp [policy.expand.Policy.direct_visibility, hroot]⟩
  | false =>
    obtain ⟨y, hy⟩ := iter_loop_ok body nil step self.bindings.val
    refine ⟨y, ?_⟩
    simpa [body, policy.expand.Policy.direct_visibility, hroot,
      policy.expand.Policy.direct_visibility_loop, core.slice.Slice.iter,
      alloc.vec.Vec.deref_eq, bind_ok] using hy


private theorem nameParent_ok (scope : name.Name) :
    ∃ out, name.Name.parent scope = .ok out :=
  ⟨_, nameParent scope⟩

private theorem visible_step_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) (visible_prefixes : Slice name.Name) :
    ∃ b, policy.expand.Policy.visible_step self catalog subject scope visible_prefixes = .ok b := by
  obtain ⟨b, hb⟩ := direct_visibility_ok self catalog subject scope
  simp only [policy.expand.Policy.visible_step, hb, bind_ok]
  cases b with
  | true => exact ⟨true, by simp⟩
  | false =>
    obtain ⟨b1, hb1⟩ := declared_visible_ok self subject scope
    simp only [hb1, bind_ok]
    cases b1 with
    | true => exact ⟨true, by simp⟩
    | false =>
      obtain ⟨b2, hb2, _⟩ := isRoot_ok scope
      simp only [hb2, bind_ok]
      cases b2 with
      | true =>
        obtain ⟨b3, hb3⟩ := local_parent_ok catalog scope
        simp only [hb3, bind_ok]
        cases b3 with
        | true => exact ⟨false, by simp⟩
        | false =>
          obtain ⟨b4, hb4⟩ := observed_read_ok self catalog subject scope visible_prefixes
          exact ⟨b4, by simp [hb4]⟩
      | false =>
        obtain ⟨b3, hb3, _⟩ := Hierarchy.catalog_is_resource catalog scope
        simp only [hb3, bind_ok]
        cases b3 with
        | true =>
          obtain ⟨b4, hb4⟩ := local_parent_ok catalog scope
          simp only [hb4, bind_ok]
          cases b4 with
          | true => exact ⟨false, by simp⟩
          | false =>
            obtain ⟨b5, hb5⟩ := observed_read_ok self catalog subject scope visible_prefixes
            exact ⟨b5, by simp [hb5]⟩
        | false =>
          obtain ⟨b4, hb4⟩ := is_collection_prefix_ok catalog scope
          simp only [hb4, bind_ok]
          cases b4 with
          | false => exact ⟨false, by simp⟩
          | true =>
            obtain ⟨par, hpar⟩ := nameParent_ok scope
            simp only [hpar, bind_ok]
            obtain ⟨b5, hb5⟩ := contains_name_ok visible_prefixes par
            exact ⟨b5, by simp [hb5]⟩

private theorem visible_loop_runs (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name) :
    ∀ (rem : Nat) (visible : alloc.vec.Vec name.Name) (depth : Std.Usize),
      scope.segments.val.length + 1 < UScalarTy.Usize.size →
      depth.val ≤ scope.segments.val.length + 1 →
      visible.val.length ≤ depth.val →
      scope.segments.val.length + 1 - depth.val = rem →
      ∃ steps res, steps ≤ rem + 1 ∧
        Runs (fun st : alloc.vec.Vec name.Name × Std.Usize =>
            policy.expand.Policy.visible_prefixes_loop.body self catalog subject scope st.1 st.2)
          (visible, depth) steps (.ok res) := by
  intro rem
  induction rem with
  | zero =>
    intro visible depth hscope hle hlen hdiff
    have hnot : ¬ depth ≤ Slice.len scope.segments := by
      change ¬ depth.val ≤ scope.segments.val.length
      omega
    refine ⟨1, visible, Nat.le_refl _, .done ?_⟩
    simp only [policy.expand.Policy.visible_prefixes_loop.body, nameSegments scope, bind_ok,
      alloc.vec.Vec.deref_eq, hnot, ite_false]
  | succ rem ih =>
    intro visible depth hscope hle hlen hdiff
    have hcond : depth ≤ Slice.len scope.segments := by
      change depth.val ≤ scope.segments.val.length
      omega
    have hdepthRoom : depth.val + 1 < UScalarTy.Usize.size := by omega
    let depth1 : Std.Usize := ⟨depth.val + 1, hdepthRoom⟩
    have hnext : (depth + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok depth1 :=
      UScalar.add_of_lt depth ⟨1, by decide⟩ (by simpa using hdepthRoom)
    obtain ⟨pref, hprefix⟩ : ∃ out, name.Name.prefix scope depth = .ok out :=
      ⟨_, namePrefix scope depth⟩
    obtain ⟨b, hb⟩ := visible_step_ok self catalog subject pref visible
    have hpushRoom : visible.val.length + 1 < UScalarTy.Usize.size := by omega
    cases b with
    | false =>
      have hbody : (fun st : alloc.vec.Vec name.Name × Std.Usize =>
          policy.expand.Policy.visible_prefixes_loop.body self catalog subject scope st.1 st.2)
          (visible, depth) = .ok (.cont (visible, depth1)) := by
        simp only [policy.expand.Policy.visible_prefixes_loop.body, nameSegments scope, bind_ok,
          hcond, ite_true, hprefix, alloc.vec.Vec.deref_eq, hb,
          Bool.false_eq_true, ite_false, hnext]
      have hdiff1 : scope.segments.val.length + 1 - depth1.val = rem := by
        simp only [depth1]
        omega
      have hlen1 : visible.val.length ≤ depth1.val := by
        simp only [depth1]
        omega
      obtain ⟨steps, res, hsteps, run⟩ :=
        ih visible depth1 hscope (by simp only [depth1]; omega) hlen1 hdiff1
      exact ⟨steps + 1, res, by omega, .cont hbody run⟩
    | true =>
      let visible1 : alloc.vec.Vec name.Name :=
        ⟨visible.val ++ [pref], by simpa using hpushRoom⟩
      have hbody : (fun st : alloc.vec.Vec name.Name × Std.Usize =>
          policy.expand.Policy.visible_prefixes_loop.body self catalog subject scope st.1 st.2)
          (visible, depth) = .ok (.cont (visible1, depth1)) := by
        simp only [policy.expand.Policy.visible_prefixes_loop.body, nameSegments scope, bind_ok,
          hcond, ite_true, hprefix, alloc.vec.Vec.deref_eq, hb,
          ite_true, alloc.vec.Vec.push_of_lt visible pref hpushRoom,
          visible1, hnext]
      have hdiff1 : scope.segments.val.length + 1 - depth1.val = rem := by
        simp only [depth1]
        omega
      have hlen1 : visible1.val.length ≤ depth1.val := by
        simp only [visible1, depth1, List.length_append, List.length_singleton]
        omega
      obtain ⟨steps, res, hsteps, run⟩ :=
        ih visible1 depth1 hscope (by simp only [depth1]; omega) hlen1 hdiff1
      exact ⟨steps + 1, res, by omega, .cont hbody run⟩

private theorem visible_prefixes_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name)
    (hscope : scope.segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, policy.expand.Policy.visible_prefixes self catalog subject scope = .ok out := by
  have hroot := nameRoot
  have hpush : (alloc.vec.Vec.new name.Name).val.length + 1 < UScalarTy.Usize.size := by
    decide
  let root : name.Name := ⟨alloc.vec.Vec.new name.Text⟩
  let visible0 : alloc.vec.Vec name.Name :=
    ⟨(alloc.vec.Vec.new name.Name).val ++ [root], by simpa using hpush⟩
  have hrootEq : name.Name.root = .ok root := by simpa [root] using hroot
  have hpushEq : alloc.vec.Vec.push (alloc.vec.Vec.new name.Name) root = .ok visible0 := by
    simpa [visible0] using alloc.vec.Vec.push_of_lt (alloc.vec.Vec.new name.Name) root hpush
  obtain ⟨steps, res, hsteps, run⟩ :=
    visible_loop_runs self catalog subject scope scope.segments.val.length visible0
      (⟨1, by decide⟩ : Std.Usize) hscope (by simp) (by simp [visible0]) (by simp)
  have budget : steps ≤ UScalarTy.Usize.size - (⟨1, by decide⟩ : Std.Usize).val := by
    have := hsteps
    have := hscope
    change steps ≤ UScalarTy.Usize.size - 1
    omega
  have hloop := run.iterate_eq budget
  refine ⟨res, ?_⟩
  simp only [policy.expand.Policy.visible_prefixes, hrootEq, bind_ok, hpushEq,
    policy.expand.Policy.visible_prefixes_loop]
  exact hloop

private theorem is_visible_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (subject : name.Text) (scope : name.Name)
    (hscope : scope.segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b, policy.expand.Policy.is_visible self catalog subject scope = .ok b := by
  obtain ⟨rooth, hroot, _⟩ := isRoot_ok scope
  cases rooth with
  | true =>
    exact ⟨true, by simp [policy.expand.Policy.is_visible, hroot]⟩
  | false =>
    obtain ⟨vis, hvis⟩ := visible_prefixes_ok self catalog subject scope hscope
    obtain ⟨b, hb⟩ := contains_name_ok vis scope
    refine ⟨b, ?_⟩
    simp [policy.expand.Policy.is_visible, hroot, hvis, alloc.vec.Vec.deref_eq, hb]


private theorem any_group_member_unnameable_ok (self : store.Policy)
    (catalog : descriptor.Catalog) (group : name.Text) (scope : name.Name)
    (hscope : scope.segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b, policy.expand.Policy.any_group_member_unnameable self catalog group scope = .ok b := by
  let body : core.slice.iter.Iter store.Membership → Result
      (ControlFlow (core.slice.iter.Iter store.Membership) Bool) :=
    fun it => policy.expand.Policy.any_group_member_unnameable_loop.body self.roles
      self.bindings self.memberships self.boundaries self.visible_parents self.ceilings
      self.as_written_types catalog group scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.any_group_member_unnameable_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro membership rest
    have hg := textEquality membership.group group
    simp only [body, policy.expand.Policy.any_group_member_unnameable_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hg]
    cases hkv : decide (membership.group = group) with
    | false => exact Or.inr (by simp)
    | true =>
      obtain ⟨b, hb⟩ := is_visible_ok self catalog membership.subject scope hscope
      simp only [hb, bind_ok]
      cases b with
      | true => exact Or.inr (by simp)
      | false => exact Or.inl ⟨true, by simp⟩
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step self.memberships.val
  refine ⟨y, ?_⟩
  simpa [body, policy.expand.Policy.any_group_member_unnameable,
    policy.expand.Policy.any_group_member_unnameable_loop, core.slice.Slice.iter,
    alloc.vec.Vec.deref_eq, bind_ok] using hy

private theorem check_key_privacy_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (assignment : store.Assignment) (key : name.Text) (direct_mode : Bool)
    (hscope : assignment.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ r, policy.expand.Policy.check_key_privacy self catalog assignment key direct_mode = .ok r := by
  obtain ⟨cross, hcross⟩ := below_boundary_ok self key assignment.grant.scope
  obtain ⟨cap, hcap⟩ := private_capable_ok self key assignment.grant.scope
  obtain ⟨permitVal, hpermit⟩ := effect_eq_ok assignment.grant.effect policy.Effect.Permit
  simp only [policy.expand.Policy.check_key_privacy, hcross, bind_ok, hpermit, hcap]
  cases assignment.recipient with
  | Subject id =>
    obtain ⟨vis, hvis⟩ := is_visible_ok self catalog id assignment.grant.scope hscope
    simp only [hvis, bind_ok]
    cases assignment.grant.predicate with
    | some p =>
      simp only [core.option.Option.is_some_some]
      cases cross <;> cases assignment.grant.private <;> cases direct_mode <;>
        cases permitVal <;> cases cap <;> cases vis <;> cases assignment.grant.may_error <;>
        simp
    | none =>
      simp only [core.option.Option.is_some_none]
      cases cross <;> cases assignment.grant.private <;> cases direct_mode <;>
        cases permitVal <;> cases cap <;> cases vis <;> cases assignment.grant.may_error <;>
        simp
  | Group grp =>
    obtain ⟨vis, hvis⟩ := any_group_member_unnameable_ok self catalog grp assignment.grant.scope hscope
    simp only [hvis, bind_ok]
    cases assignment.grant.predicate with
    | some p =>
      simp only [core.option.Option.is_some_some]
      cases cross <;> cases assignment.grant.private <;> cases direct_mode <;>
        cases permitVal <;> cases cap <;> cases vis <;> cases assignment.grant.may_error <;>
        simp
    | none =>
      simp only [core.option.Option.is_some_none]
      cases cross <;> cases assignment.grant.private <;> cases direct_mode <;>
        cases permitVal <;> cases cap <;> cases vis <;> cases assignment.grant.may_error <;>
        simp


private theorem check_assignment_privacy_ok (self : store.Policy)
    (catalog : descriptor.Catalog) (assignment : store.Assignment) (direct_mode : Bool)
    (hscope : assignment.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ r, policy.expand.Policy.check_assignment_privacy self catalog assignment direct_mode = .ok r := by
  let body : core.slice.iter.Iter name.Text → Result
      (ControlFlow (core.slice.iter.Iter name.Text)
        (core.result.Result Unit policy.expand.PolicyError)) :=
    fun it => policy.expand.Policy.check_assignment_privacy_loop.body self catalog
      assignment.recipient assignment.grant.scope assignment.grant.selection
      assignment.grant.effect assignment.grant.ceiling assignment.grant.predicate
      assignment.grant.may_error assignment.grant.final_rule assignment.grant.private
      direct_mode it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨.Ok (), by simp [body, policy.expand.Policy.check_assignment_privacy_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro key rest
    simp only [body, policy.expand.Policy.check_assignment_privacy_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    obtain ⟨r1, hr1⟩ := check_key_privacy_ok self catalog assignment key direct_mode hscope
    simp only [hr1, bind_ok]
    cases r1 with
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases val with
      | true => exact Or.inl ⟨.Ok (), by simp⟩
      | false => exact Or.inr (by simp)
    | Err e =>
      refine Or.inl ⟨.Err e, ?_⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, Pure.pure]
  obtain ⟨b, hb⟩ := keys_valid_for_scope_ok self catalog assignment.grant assignment.grant.scope
  cases b with
  | false =>
    refine ⟨.Err .InvalidScope, ?_⟩
    simp [policy.expand.Policy.check_assignment_privacy, hb]
  | true =>
    obtain ⟨v, hv⟩ := selected_keys_ok self catalog assignment.grant
    obtain ⟨y, hy⟩ := iter_loop_ok body nil step v.val
    refine ⟨y, ?_⟩
    simpa [body, policy.expand.Policy.check_assignment_privacy, hb, hv, bind_ok,
      alloc.vec.Vec.deref_eq, core.slice.Slice.iter,
      policy.expand.Policy.check_assignment_privacy_loop] using hy


private theorem textIsEmpty_ok (t : name.Text) :
    ∃ b, name.Text.is_empty t = .ok b :=
  ⟨_, textIsEmpty t⟩

private theorem validate_visible_parents_ok (self : store.Policy) (catalog : descriptor.Catalog) :
    ∃ r, policy.expand.Policy.validate_visible_parents self catalog = .ok r := by
  let body : core.slice.iter.Iter store.VisibleParent → Result
      (ControlFlow (core.slice.iter.Iter store.VisibleParent)
        (core.result.Result Unit policy.expand.PolicyError)) :=
    fun it => policy.expand.Policy.validate_visible_parents_loop.body catalog it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨.Ok (), by simp [body, policy.expand.Policy.validate_visible_parents_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro parent rest
    simp only [body, policy.expand.Policy.validate_visible_parents_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    obtain ⟨b, hb⟩ := textIsEmpty_ok parent.subject
    simp only [hb, bind_ok]
    cases b with
    | true => exact Or.inl ⟨.Err .InvalidSubject, by simp⟩
    | false =>
      obtain ⟨b1, h1, _⟩ := isRoot_ok parent.scope
      simp only [h1, bind_ok]
      cases b1 with
      | true => exact Or.inl ⟨.Err .InvalidScope, by simp⟩
      | false =>
        obtain ⟨b2, h2, _⟩ := Hierarchy.catalog_is_resource catalog parent.scope
        simp only [h2, bind_ok]
        cases b2 with
        | false => exact Or.inl ⟨.Err .InvalidScope, by simp⟩
        | true => exact Or.inr (by simp)
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step self.visible_parents.val
  refine ⟨y, ?_⟩
  simpa [body, policy.expand.Policy.validate_visible_parents,
    policy.expand.Policy.validate_visible_parents_loop, core.slice.Slice.iter,
    alloc.vec.Vec.deref_eq] using hy

private theorem validate_memberships_ok (self : store.Policy) :
    ∃ r, policy.expand.Policy.validate_memberships self = .ok r := by
  let body : core.slice.iter.Iter store.Membership → Result
      (ControlFlow (core.slice.iter.Iter store.Membership)
        (core.result.Result Unit policy.expand.PolicyError)) :=
    fun it => policy.expand.Policy.validate_memberships_loop.body it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨.Ok (), by simp [body, policy.expand.Policy.validate_memberships_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro membership rest
    simp only [body, policy.expand.Policy.validate_memberships_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    obtain ⟨b, hb⟩ := textIsEmpty_ok membership.group
    simp only [hb, bind_ok]
    cases b with
    | true => exact Or.inl ⟨.Err .InvalidSubject, by simp⟩
    | false =>
      obtain ⟨b1, h1⟩ := textIsEmpty_ok membership.subject
      simp only [h1, bind_ok]
      cases b1 with
      | true => exact Or.inl ⟨.Err .InvalidSubject, by simp⟩
      | false => exact Or.inr (by simp)
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step self.memberships.val
  refine ⟨y, ?_⟩
  simpa [body, policy.expand.Policy.validate_memberships,
    policy.expand.Policy.validate_memberships_loop, core.slice.Slice.iter,
    alloc.vec.Vec.deref_eq] using hy

private theorem validate_as_written_inner_ok (resources : Slice descriptor.Resource)
    (name1 : name.Text) (declared : Bool) :
    ∃ b, policy.expand.Policy.validate_as_written_loop0_loop0 ⟨resources.val⟩ name1 declared = .ok b := by
  let body : core.slice.iter.Iter descriptor.Resource × Bool → Result
      (ControlFlow (core.slice.iter.Iter descriptor.Resource × Bool) Bool) :=
    fun st => policy.expand.Policy.validate_as_written_loop0_loop0.body name1 st.1 st.2
  have nil : ∀ s, ∃ y, body (⟨[]⟩, s) = .ok (.done y) := by
    intro s
    exact ⟨s, by simp [body, policy.expand.Policy.validate_as_written_loop0_loop0.body]⟩
  have step : ∀ x xs s, (∃ y, body (⟨x :: xs⟩, s) = .ok (.done y)) ∨
      ∃ s', body (⟨x :: xs⟩, s) = .ok (.cont (⟨xs⟩, s')) := by
    intro resource rest s
    simp only [body, policy.expand.Policy.validate_as_written_loop0_loop0.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    have hb := textEquality resource.resource_type name1
    simp only [hb, bind_ok]
    cases hdec : decide (resource.resource_type = name1) with
    | true => exact Or.inr ⟨true, by simp⟩
    | false => exact Or.inr ⟨s, by simp⟩
  obtain ⟨y, hy⟩ := iter_pair_loop_ok body nil step resources.val declared
  refine ⟨y, ?_⟩
  simpa [body, policy.expand.Policy.validate_as_written_loop0_loop0,
    policy.expand.Policy.validate_as_written_loop0_loop0.body] using hy

private theorem validate_as_written_ok (self : store.Policy) (catalog : descriptor.Catalog) :
    ∃ r, policy.expand.Policy.validate_as_written self catalog = .ok r := by
  let body : core.slice.iter.Iter name.Text → Result
      (ControlFlow (core.slice.iter.Iter name.Text)
        (core.result.Result Unit policy.expand.PolicyError)) :=
    fun it => policy.expand.Policy.validate_as_written_loop0.body catalog it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨.Ok (), by simp [body, policy.expand.Policy.validate_as_written_loop0.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro name1 rest
    obtain ⟨decl, hdecl⟩ := validate_as_written_inner_ok catalog.resources name1 false
    simp only [body, policy.expand.Policy.validate_as_written_loop0.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.vec.Vec.deref_eq,
      core.slice.Slice.iter, hdecl, bind_ok]
    cases decl with
    | true => exact Or.inr (by simp)
    | false => exact Or.inl ⟨.Err .InvalidResourceType, by simp⟩
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step self.as_written_types.val
  refine ⟨y, ?_⟩
  simpa [body, policy.expand.Policy.validate_as_written,
    policy.expand.Policy.validate_as_written_loop0, core.slice.Slice.iter,
    alloc.vec.Vec.deref_eq] using hy


private theorem valid_pattern_token_ok (segment : name.Text) :
    ∃ b, policy.expand.valid_pattern_token segment = .ok b := by
  let body : core.slice.iter.Iter Std.U8 → Result
      (ControlFlow (core.slice.iter.Iter Std.U8) Bool) :=
    fun it => policy.expand.valid_pattern_token_loop.body it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨true, by simp [body, policy.expand.valid_pattern_token_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro byte rest
    rcases byte with ⟨n, hn⟩
    simp only [body, policy.expand.valid_pattern_token_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    by_cases h1 : n = 123
    · subst h1
      exact Or.inl ⟨false, by simp⟩
    · by_cases h2 : n = 125
      · subst h2
        exact Or.inl ⟨false, by simp⟩
      · by_cases h3 : n = 42
        · subst h3
          exact Or.inl ⟨false, by simp⟩
        · right
          simp [h1, h2, h3]
  obtain ⟨b, hb⟩ := textIsEmpty_ok segment
  simp only [policy.expand.valid_pattern_token, hb, bind_ok]
  cases b with
  | true => exact ⟨false, by simp⟩
  | false =>
    obtain ⟨bs, hbs, _⟩ := segmentTest segment
    simp only [textAsBytes, hbs, bind_ok]
    cases bs with
    | false => exact ⟨false, by simp⟩
    | true =>
      obtain ⟨y, hy⟩ := iter_loop_ok body nil step segment.val
      refine ⟨y, ?_⟩
      simpa [body, policy.expand.valid_pattern_token_loop,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
        bind_ok] using hy


def TokensFit (atoms : alloc.vec.Vec domain.Atom) : Prop :=
  ∀ value, domain.Atom.Literal value ∈ atoms.val →
    value.val.length + 65537 < UScalarTy.Usize.size

private theorem valid_resource_pattern_step (atoms : alloc.vec.Vec domain.Atom)
    (length : Std.Usize) (hlength : length.val = atoms.val.length)
    (htok : TokensFit atoms) (i size : Std.Usize)
    (hi : i.val < length.val) (hsize : size.val ≤ 65536) :
    (∃ y, policy.expand.valid_resource_pattern_loop.body atoms length size i =
      .ok (.done y)) ∨
    (∃ size2 j, size2.val ≤ 65536 ∧ j.val = i.val + 1 ∧
      policy.expand.valid_resource_pattern_loop.body atoms length size i =
        .ok (.cont (size2, j))) := by
  have hU : 1000000 < UScalarTy.Usize.size := by decide
  have hiAtoms : i.val < atoms.val.length := by omega
  have hcond : i < length := by
    change i.val < length.val
    exact hi
  have hroom1 : i.val + 1 < UScalarTy.Usize.size := by
    have := atoms.bound
    omega
  let inext : Std.Usize := ⟨i.val + 1, hroom1⟩
  have hnext : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok inext :=
    UScalar.add_of_lt i ⟨1, by decide⟩ (by simpa using hroom1)
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom)
      atoms i = .ok atoms.val[i.val] := by
    change Slice.index_usize atoms i = .ok atoms.val[i.val]
    exact Slice.index_usize_of_lt atoms i hiAtoms
  let mod2 : Std.Usize :=
    ⟨i.val % 2, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 2)) (by decide)⟩
  have hmod : (i % (⟨2, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok mod2 := by
    have h := UScalar.mod_of_ne_zero i (⟨2, by decide⟩ : Std.Usize) (by decide)
    simpa [mod2] using h
  have hsizeRoom : size.val + 1 < UScalarTy.Usize.size := by omega
  have hsizeAdd : (size + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) =
      .ok ⟨size.val + 1, hsizeRoom⟩ :=
    UScalar.add_of_lt size ⟨1, by decide⟩ (by simpa using hsizeRoom)
  simp only [policy.expand.valid_resource_pattern_loop.body, hcond, ite_true, hidx,
    bind_ok, hmod]
  cases hatom : atoms.val[i.val] with
  | Literal value =>
    have hmem : domain.Atom.Literal value ∈ atoms.val := by
      rw [← hatom]
      exact List.getElem_mem hiAtoms
    have hvalFit := htok value hmem
    by_cases hodd : i.val % 2 = 0
    · have hmod0 : mod2 = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj hodd
      simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ite_false]
      obtain ⟨bv, hbv⟩ := valid_pattern_token_ok value
      simp only [hbv, bind_ok]
      cases bv with
      | false => exact Or.inl ⟨false, by simp⟩
      | true =>
        have hroomSize : size.val + 1 < UScalarTy.Usize.size := hsizeRoom
        by_cases izero : i.val = 0
        · have hposFalse : ¬ i > (⟨0, by decide⟩ : Std.Usize) := by
            change ¬ i.val > 0
            omega
          simp only [hposFalse, ite_false, bind_ok, textAsBytes]
          have hsize1Le : size.val ≤ 65537 := by omega
          have hroom2 : size.val + value.val.length < UScalarTy.Usize.size := by omega
          let size2 : Std.Usize := ⟨size.val + value.val.length, hroom2⟩
          have hadd2 : (size + Slice.len value : Result Std.Usize) = .ok size2 := by
            have h := UScalar.add_of_lt size (Slice.len value) (by simpa using hroom2)
            simpa [size2, Slice.len] using h
          simp only [hadd2, bind_ok]
          by_cases big2 : size2 > (⟨65536, by decide⟩ : Std.Usize)
          · refine Or.inl ⟨false, ?_⟩
            simp [big2]
          · have hle2 : size2.val ≤ 65536 := by
              have := big2
              change ¬ size2.val > 65536 at this
              omega
            refine Or.inr ⟨size2, inext, hle2, rfl, ?_⟩
            simp [big2, hnext, bind_ok]
        · have hposTrue : i > (⟨0, by decide⟩ : Std.Usize) := by
            change i.val > 0
            omega
          simp only [hposTrue, ite_true, bind_ok, hsizeAdd, textAsBytes]
          let size1 : Std.Usize := ⟨size.val + 1, hsizeRoom⟩
          have hroom2 : size1.val + value.val.length < UScalarTy.Usize.size := by
            simp only [size1]
            omega
          let size2 : Std.Usize := ⟨size1.val + value.val.length, hroom2⟩
          have hadd2 : ((⟨size.val + 1, hsizeRoom⟩ : Std.Usize) + Slice.len value :
              Result Std.Usize) = .ok size2 := by
            have h := UScalar.add_of_lt (⟨size.val + 1, hsizeRoom⟩ : Std.Usize)
              (Slice.len value) (by simpa using hroom2)
            simpa [size2, Slice.len] using h
          simp only [hadd2, bind_ok]
          by_cases big2 : size2 > (⟨65536, by decide⟩ : Std.Usize)
          · refine Or.inl ⟨false, ?_⟩
            simp [big2]
          · have hle2 : size2.val ≤ 65536 := by
              have := big2
              change ¬ size2.val > 65536 at this
              omega
            refine Or.inr ⟨size2, inext, hle2, rfl, ?_⟩
            simp [big2, hnext, bind_ok]
    · have hm : i.val % 2 = 1 := by
        have hlt := Nat.mod_lt i.val (by decide : 0 < 2)
        omega
      have hmod1 : mod2 = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj hm
      have hne : mod2 ≠ (⟨0, by decide⟩ : Std.Usize) := by
        intro eq
        have hz : i.val % 2 = 0 := by
          simpa [mod2] using congrArg UScalar.val eq
        omega
      exact Or.inl ⟨false, by simp [hmod1]⟩
  | Id name1 =>
    by_cases hzero : i.val % 2 = 0
    · have hmod0 : mod2 = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj hzero
      exact Or.inl ⟨false, by simp [hmod0]⟩
    · have hm : i.val % 2 = 1 := by
        have hlt := Nat.mod_lt i.val (by decide : 0 < 2)
        omega
      have hmod1 : mod2 = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj hm
      have hmodne : mod2 ≠ (⟨0, by decide⟩ : Std.Usize) := by
        intro eq
        have hz : i.val % 2 = 0 := by
          simpa [mod2] using congrArg UScalar.val eq
        omega
      simp only [hmod1, show (⟨1, by decide⟩ : Std.Usize) ≠
        (⟨0, by decide⟩ : Std.Usize) by decide, ite_false]
      obtain ⟨bv, hbv⟩ := valid_pattern_token_ok name1
      simp only [hbv, bind_ok]
      cases bv with
      | false => exact Or.inl ⟨false, by simp⟩
      | true =>
        obtain ⟨bdup, hdup⟩ := duplicate_variable_ok { atoms := atoms } name1 i
          (Nat.le_of_lt hiAtoms)
        simp only [hdup, bind_ok]
        cases bdup with
        | true => exact Or.inl ⟨false, by simp⟩
        | false =>
          have hpos : i > (⟨0, by decide⟩ : Std.Usize) := by
            change i.val > 0
            omega
          simp only [hpos, ite_true, bind_ok, hsizeAdd]
          let size1 : Std.Usize := ⟨size.val + 1, hsizeRoom⟩
          have hroom2 : size1.val + 1 < UScalarTy.Usize.size := by
            have := atoms.bound
            simp only [size1]
            omega
          let size2 : Std.Usize := ⟨size1.val + 1, hroom2⟩
          have hadd2 : ((⟨size.val + 1, hsizeRoom⟩ : Std.Usize) +
                (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok size2 := by
            have h := UScalar.add_of_lt (⟨size.val + 1, hsizeRoom⟩ : Std.Usize)
              (⟨1, by decide⟩ : Std.Usize) (by simpa using hroom2)
            simpa [size2] using h
          simp only [hadd2, bind_ok]
          by_cases big2 : size2 > (⟨65536, by decide⟩ : Std.Usize)
          · refine Or.inl ⟨false, ?_⟩
            simp [big2]
          · have hle2 : size2.val ≤ 65536 := by
              have := big2
              change ¬ size2.val > 65536 at this
              omega
            refine Or.inr ⟨size2, inext, hle2, rfl, ?_⟩
            simp [big2, hnext, bind_ok]


private theorem valid_resource_pattern_ok (pattern : domain.Pattern)
    (htok : TokensFit pattern.atoms) :
    ∃ b, policy.expand.valid_resource_pattern pattern = .ok b := by
  let length : Std.Usize := alloc.vec.Vec.len pattern.atoms
  have hlength : length.val = pattern.atoms.val.length := rfl
  by_cases zero : length = (⟨0, by decide⟩ : Std.Usize)
  · refine ⟨false, ?_⟩
    simp [policy.expand.valid_resource_pattern, length, zero]
  · by_cases big : length > (⟨256, by decide⟩ : Std.Usize)
    · refine ⟨false, ?_⟩
      simp [policy.expand.valid_resource_pattern, length, zero, big]
    · have hle256 : length.val ≤ 256 := by
        have := big
        change ¬ length.val > 256 at this
        omega
      have hU : 1000000 < UScalarTy.Usize.size := by decide
      have aux : ∀ n : Nat, ∀ (i size : Std.Usize),
          length.val - i.val = n → i.val ≤ length.val → size.val ≤ 65536 →
          ∃ steps b, steps ≤ n + 1 ∧
            Runs (fun st : Std.Usize × Std.Usize =>
                policy.expand.valid_resource_pattern_loop.body pattern.atoms length st.1 st.2)
              (size, i) steps (.ok b) := by
        intro n
        induction n with
        | zero =>
          intro i size hdiff hle hsize
          have hnot : ¬ i < length := by
            change ¬ i.val < length.val
            omega
          refine ⟨1, true, Nat.le_refl _, .done ?_⟩
          simp only [policy.expand.valid_resource_pattern_loop.body, hnot, ite_false]
        | succ n ih =>
          intro i size hdiff hle hsize
          have hi : i.val < length.val := by omega
          rcases valid_resource_pattern_step pattern.atoms length hlength htok i size hi hsize with
            ⟨y, hy⟩ | ⟨size2, j, hle2, hj, hcont⟩
          · exact ⟨1, y, by omega, .done hy⟩
          · have hdiff2 : length.val - j.val = n := by omega
            have hjle : j.val ≤ length.val := by omega
            obtain ⟨steps, b, hsteps, run⟩ := ih j size2 hdiff2 hjle hle2
            exact ⟨steps + 1, b, by omega, .cont hcont run⟩
      obtain ⟨steps, b, hsteps, run⟩ :=
        aux length.val (⟨0, by decide⟩ : Std.Usize) (⟨0, by decide⟩ : Std.Usize)
          (by simp) (Nat.zero_le _) (by decide)
      have budget : steps ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val := by
        have := hsteps
        have := hle256
        change steps ≤ UScalarTy.Usize.size
        omega
      have hloop := run.iterate_eq budget
      have hfn : policy.expand.valid_resource_pattern pattern =
          policy.expand.valid_resource_pattern_loop pattern.atoms length
            (⟨0, by decide⟩ : Std.Usize) (⟨0, by decide⟩ : Std.Usize) := by
        unfold policy.expand.valid_resource_pattern
        dsimp only
        rw [ite_eq_right zero, ite_eq_right big]
      refine ⟨b, ?_⟩
      rw [hfn]
      unfold policy.expand.valid_resource_pattern_loop Aeneas.Bounded.loop
      exact hloop


private theorem boundary_level_ok (catalog : descriptor.Catalog) (boundary : store.Boundary)
    (htok : TokensFit boundary.level.atoms) :
    ∃ b, policy.expand.boundary_level_ok catalog boundary = .ok b := by
  obtain ⟨o, ho⟩ := lookup_key_ok catalog boundary.key
  simp only [policy.expand.boundary_level_ok, ho, bind_ok]
  cases o with
  | none => exact ⟨false, rfl⟩
  | some key =>
    obtain ⟨b, hb⟩ := valid_resource_pattern_ok boundary.level htok
    simp only [hb, bind_ok]
    cases b with
    | false => exact ⟨false, rfl⟩
    | true =>
      obtain ⟨c, hc⟩ := key_patterns_overlap_level_ok key.patterns boundary.level
      exact ⟨c, by simp [hc]⟩

private theorem validate_boundaries_ok (self : store.Policy) (catalog : descriptor.Catalog)
    (htok : ∀ boundary ∈ self.boundaries.val, TokensFit boundary.level.atoms) :
    ∃ r, policy.expand.Policy.validate_boundaries self catalog = .ok r := by
  let body : core.slice.iter.Iter store.Boundary → Result
      (ControlFlow (core.slice.iter.Iter store.Boundary)
        (core.result.Result Unit policy.expand.PolicyError)) :=
    fun it => policy.expand.Policy.validate_boundaries_loop.body catalog it
  have runs : ∀ (xs : List store.Boundary),
      (∀ boundary ∈ xs, TokensFit boundary.level.atoms) →
      ∃ n r, n ≤ xs.length + 1 ∧ Runs body ⟨xs⟩ n (.ok r) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨1, .Ok (), Nat.le_refl _, .done (by
        simp [body, policy.expand.Policy.validate_boundaries_loop.body])⟩
    | cons boundary rest ih =>
      intro hfit
      have hb := hfit boundary List.mem_cons_self
      have hrest : ∀ x ∈ rest, TokensFit x.level.atoms :=
        fun x hx => hfit x (List.mem_cons_of_mem _ hx)
      obtain ⟨okb, hokb⟩ := boundary_level_ok catalog boundary hb
      cases okb with
      | false =>
        have hbody : body ⟨boundary :: rest⟩ =
            .ok (.done (.Err .InvalidPrivacy)) := by
          simp [body, policy.expand.Policy.validate_boundaries_loop.body, hokb]
        exact ⟨1, .Err .InvalidPrivacy, Nat.succ_le_succ (Nat.zero_le _), .done hbody⟩
      | true =>
        have hbody : body ⟨boundary :: rest⟩ = .ok (.cont ⟨rest⟩) := by
          simp [body, policy.expand.Policy.validate_boundaries_loop.body, hokb]
        obtain ⟨n, r, hn, run⟩ := ih hrest
        exact ⟨n + 1, r, Nat.succ_le_succ hn, .cont hbody run⟩
  obtain ⟨n, r, hn, run⟩ := runs self.boundaries.val htok
  refine ⟨r, ?_⟩
  have hloop : Aeneas.Bounded.loop body ⟨self.boundaries.val⟩ = .ok r :=
    run.iterate_eq hn
  simpa [body, policy.expand.Policy.validate_boundaries,
    policy.expand.Policy.validate_boundaries_loop, core.slice.Slice.iter,
    alloc.vec.Vec.deref_eq] using hloop


private theorem serviceDnsLaw : Ceiling.ServiceLaw Service.Dns := fun s => Service.dns s

private theorem intercalate_dot_ascii_local (parts : List (List Std.U8))
    (hparts : ∀ part ∈ parts, ∀ b ∈ part, b.val < 128) :
    ∀ b ∈ List.intercalate [Service.dot] parts, b.val < 128 := by
  induction parts with
  | nil => simp
  | cons part rest ih =>
    have hpart : ∀ b ∈ part, b.val < 128 := hparts part List.mem_cons_self
    have hrest : ∀ p ∈ rest, ∀ b ∈ p, b.val < 128 :=
      fun p hp => hparts p (List.mem_cons_of_mem part hp)
    cases rest with
    | nil => simpa using hpart
    | cons next tail =>
      intro b hb
      rw [List.intercalate_cons_cons] at hb
      rcases List.mem_append.mp hb with hbpart | hbtail
      · rcases List.mem_append.mp hbpart with hp | hdot
        · exact hpart b hp
        · rw [List.mem_singleton] at hdot
          rw [hdot]
          decide
      · exact ih hrest b hbtail

private theorem dns_utf8_local (s : name.Text) (h : Service.Dns s) : Utf8Valid s.val := by
  apply Utf8Valid.of_ascii
  intro b hb
  have hparts : ∀ part ∈ s.val.splitOn Service.dot, ∀ x ∈ part, x.val < 128 := by
    intro part hp x hx
    have hlabel := h.2 part hp
    have hchar := hlabel.1.chars x hx
    rcases hchar with alnum | eq
    · unfold Service.AsciiAlnum at alnum
      rcases alnum with ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> omega
    · rw [eq]; decide
  have hjoin : List.intercalate [Service.dot] (s.val.splitOn Service.dot) = s.val :=
    List.intercalate_splitOn Service.dot
  rw [← hjoin] at hb
  exact intercalate_dot_ascii_local _ hparts b hb

private theorem dns_limitLaw : Admission.LimitLaw (Ceiling.Valid Service.Dns) := by
  intro limit
  obtain ⟨r, hvalidate, hok, herr⟩ :=
    Ceiling.validate Service.Dns serviceDnsLaw (fun _ h => h.1) dns_utf8_local limit
  by_cases hv : Ceiling.Valid Service.Dns limit
  · have hr : r = .Ok () := hok.mpr hv
    rw [hr] at hvalidate
    refine Exact.of_result hvalidate ?_
    intro y
    cases y <;> simp [Check, hv]
  · have hr : r = .Err .InvalidResourceType := herr.mpr hv
    rw [hr] at hvalidate
    refine Exact.of_result hvalidate ?_
    intro y
    cases y <;> simp [Check, hv]

private theorem admission_resourceLaw (c : descriptor.Catalog) : Admission.ResourceLaw c := by
  intro s
  obtain ⟨b, hb, hiff⟩ := Hierarchy.catalog_is_resource c s
  refine ⟨b, hb, ?_⟩
  simpa [Admission.Resource, Hierarchy.IsResource, Hierarchy.HasResourceAt] using hiff

private theorem expansion_reachability : Expansion.Reachability := by
  intro k s
  exact Hierarchy.key_reaches k s

private theorem validate_roles_ok (c : descriptor.Catalog) (bound : Authoring.ServiceBound c)
    (p : store.Policy) :
    ∃ r, policy.expand.Policy.validate_roles p c = .ok r := by
  obtain ⟨r, hr, _⟩ := Roles.roles c bound p
  exact ⟨r, hr⟩

private theorem validate_sites_ok (c : descriptor.Catalog) (p : store.Policy) :
    ∃ r, policy.expand.Policy.validate_sites p c = .ok r :=
  (Registration.validate_sites dns_limitLaw (admission_resourceLaw c) p).total

private theorem check_grant_ok (c : descriptor.Catalog) (bound : Authoring.ServiceBound c)
    (p : store.Policy) (g : policy.Grant) (direct authoring : Bool) :
    ∃ r, policy.expand.check_grant c p g direct authoring = .ok r :=
  (Admission.check_grant dns_limitLaw (admission_resourceLaw c) bound p g direct authoring).total

private theorem as_written_resource_covers_ok (resource : descriptor.Resource) (scope : name.Name) :
    ∃ b, policy.expand.as_written_resource_covers resource scope = .ok b := by
  let body : core.slice.iter.Iter domain.Pattern → Result
      (ControlFlow (core.slice.iter.Iter domain.Pattern) Bool) :=
    fun it => policy.expand.as_written_resource_covers_loop.body scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.as_written_resource_covers_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro pattern rest
    obtain ⟨b, hb⟩ := as_written_pattern_covers_ok pattern scope
    simp only [body, policy.expand.as_written_resource_covers_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases b with
    | true => exact Or.inl ⟨true, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step resource.patterns.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.as_written_resource_covers,
    policy.expand.as_written_resource_covers_loop, core.slice.Slice.iter,
    alloc.vec.Vec.deref_eq] using hy

private theorem as_written_type_covers_ok (catalog : descriptor.Catalog) (name1 : name.Text)
    (scope : name.Name) :
    ∃ b, policy.expand.as_written_type_covers catalog name1 scope = .ok b := by
  let body : core.slice.iter.Iter descriptor.Resource → Result
      (ControlFlow (core.slice.iter.Iter descriptor.Resource) Bool) :=
    fun it => policy.expand.as_written_type_covers_loop.body name1 scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.as_written_type_covers_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro resource rest
    have ht := textEquality resource.resource_type name1
    simp only [body, policy.expand.as_written_type_covers_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, ht]
    cases hv : decide (resource.resource_type = name1) with
    | false => exact Or.inr (by simp)
    | true =>
      obtain ⟨b, hb⟩ := as_written_resource_covers_ok resource scope
      simp only [hb, bind_ok]
      exact Or.inl ⟨b, by simp⟩
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step catalog.resources.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.as_written_type_covers,
    policy.expand.as_written_type_covers_loop, core.slice.Slice.iter,
    alloc.vec.Vec.deref_eq] using hy

private theorem as_written_forbids_scope_ok (self : store.Policy)
    (catalog : descriptor.Catalog) (scope : name.Name) :
    ∃ b, policy.expand.Policy.as_written_forbids_scope self catalog scope = .ok b := by
  let body : core.slice.iter.Iter name.Text → Result
      (ControlFlow (core.slice.iter.Iter name.Text) Bool) :=
    fun it => policy.expand.Policy.as_written_forbids_scope_loop.body catalog scope it
  have nil : ∃ y, body ⟨[]⟩ = .ok (.done y) :=
    ⟨false, by simp [body, policy.expand.Policy.as_written_forbids_scope_loop.body]⟩
  have step : ∀ x xs, (∃ y, body (⟨x :: xs⟩) = .ok (.done y)) ∨
      body (⟨x :: xs⟩) = .ok (.cont ⟨xs⟩) := by
    intro name1 rest
    obtain ⟨b, hb⟩ := as_written_type_covers_ok catalog name1 scope
    simp only [body, policy.expand.Policy.as_written_forbids_scope_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    cases b with
    | true => exact Or.inl ⟨true, rfl⟩
    | false => exact Or.inr rfl
  obtain ⟨y, hy⟩ := iter_loop_ok body nil step self.as_written_types.val
  refine ⟨y, ?_⟩
  simpa [policy.expand.Policy.as_written_forbids_scope,
    policy.expand.Policy.as_written_forbids_scope_loop, core.slice.Slice.iter,
    alloc.vec.Vec.deref_eq] using hy


private theorem policy_expand_ok (p : store.Policy) (catalog : descriptor.Catalog)
    (g : policy.Grant) (cred : policy.Ceiling) (origin : Std.Usize) :
    ∃ r, policy.expand.Policy.expand p catalog g cred origin = .ok r := by
  obtain ⟨r, hr, _⟩ := Expansion.total_of_reach expansion_reachability p g cred catalog origin
  exact ⟨r, hr⟩

private theorem check_assignment_ok (catalog : descriptor.Catalog)
    (bound : Authoring.ServiceBound catalog) (policy1 : store.Policy)
    (assignment : store.Assignment) (direct : Bool)
    (hscope : assignment.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ r, policy.expand.check_assignment catalog policy1 assignment direct = .ok r := by
  rcases assignment with ⟨recipient, grant⟩
  cases recipient with
  | Subject id =>
    obtain ⟨b, hb⟩ := textIsEmpty_ok id
    simp only [policy.expand.check_assignment, hb, bind_ok]
    cases b with
    | true => exact ⟨.Err .InvalidSubject, by simp⟩
    | false =>
      cases direct with
      | true =>
        cases grant.private with
        | true => exact ⟨.Err .InvalidPrivacy, by simp⟩
        | false =>
            obtain ⟨rg, hg⟩ := check_grant_ok catalog bound policy1 grant true true
            simp only [hg, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
            cases rg with
            | Err e =>
              refine ⟨.Err e, ?_⟩
              simp [
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, Pure.pure]
            | Ok u =>
              cases u
              obtain ⟨re, hr⟩ := policy_expand_ok policy1 catalog grant .Unrestricted
                (⟨0, by decide⟩ : Std.Usize)
              simp only [hr, bind_ok]
              cases re with
              | Err e =>
                refine ⟨.Err e, ?_⟩
                simp [
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, Pure.pure]
              | Ok rule =>
                obtain ⟨b1, hb1⟩ := as_written_forbids_scope_ok policy1 catalog grant.scope
                simp only [hb1, bind_ok]
                cases b1 with
                | true => exact ⟨.Err .InvalidScope, by simp⟩
                | false =>
                  obtain ⟨rp, hrp⟩ :=
                    check_assignment_privacy_ok policy1 catalog
                      { recipient := .Subject id, grant := grant } true hscope
                  exact ⟨rp, by simp [hrp]⟩
      | false =>
          obtain ⟨rg, hg⟩ := check_grant_ok catalog bound policy1 grant false true
          simp only [hg, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
          cases rg with
          | Err e =>
            refine ⟨.Err e, ?_⟩
            simp [
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, Pure.pure]
          | Ok u =>
            cases u
            obtain ⟨re, hr⟩ := policy_expand_ok policy1 catalog grant .Unrestricted
              (⟨0, by decide⟩ : Std.Usize)
            simp only [hr, bind_ok]
            cases re with
            | Err e =>
              refine ⟨.Err e, ?_⟩
              simp [
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, Pure.pure]
            | Ok rule =>
              obtain ⟨b1, hb1⟩ := as_written_forbids_scope_ok policy1 catalog grant.scope
              simp only [hb1, bind_ok]
              cases b1 with
              | true => exact ⟨.Err .InvalidScope, by simp⟩
              | false =>
                obtain ⟨rp, hrp⟩ :=
                  check_assignment_privacy_ok policy1 catalog
                    { recipient := .Subject id, grant := grant } false hscope
                exact ⟨rp, by simp [hrp]⟩
  | Group id =>
    obtain ⟨b, hb⟩ := textIsEmpty_ok id
    simp only [policy.expand.check_assignment, hb, bind_ok]
    cases b with
    | true => exact ⟨.Err .InvalidSubject, by simp⟩
    | false =>
      cases direct with
      | true =>
        cases grant.private with
        | true => exact ⟨.Err .InvalidPrivacy, by simp⟩
        | false =>
            obtain ⟨rg, hg⟩ := check_grant_ok catalog bound policy1 grant true true
            simp only [hg, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
            cases rg with
            | Err e =>
              refine ⟨.Err e, ?_⟩
              simp [
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, Pure.pure]
            | Ok u =>
              cases u
              obtain ⟨re, hr⟩ := policy_expand_ok policy1 catalog grant .Unrestricted
                (⟨0, by decide⟩ : Std.Usize)
              simp only [hr, bind_ok]
              cases re with
              | Err e =>
                refine ⟨.Err e, ?_⟩
                simp [
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, Pure.pure]
              | Ok rule =>
                obtain ⟨b1, hb1⟩ := as_written_forbids_scope_ok policy1 catalog grant.scope
                simp only [hb1, bind_ok]
                cases b1 with
                | true => exact ⟨.Err .InvalidScope, by simp⟩
                | false =>
                  obtain ⟨rp, hrp⟩ :=
                    check_assignment_privacy_ok policy1 catalog
                      { recipient := .Group id, grant := grant } true hscope
                  exact ⟨rp, by simp [hrp]⟩
      | false =>
          obtain ⟨rg, hg⟩ := check_grant_ok catalog bound policy1 grant false true
          simp only [hg, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
          cases rg with
          | Err e =>
            refine ⟨.Err e, ?_⟩
            simp [
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, Pure.pure]
          | Ok u =>
            cases u
            obtain ⟨re, hr⟩ := policy_expand_ok policy1 catalog grant .Unrestricted
              (⟨0, by decide⟩ : Std.Usize)
            simp only [hr, bind_ok]
            cases re with
            | Err e =>
              refine ⟨.Err e, ?_⟩
              simp [
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, Pure.pure]
            | Ok rule =>
              obtain ⟨b1, hb1⟩ := as_written_forbids_scope_ok policy1 catalog grant.scope
              simp only [hb1, bind_ok]
              cases b1 with
              | true => exact ⟨.Err .InvalidScope, by simp⟩
              | false =>
                obtain ⟨rp, hrp⟩ :=
                  check_assignment_privacy_ok policy1 catalog
                    { recipient := .Group id, grant := grant } false hscope
                exact ⟨rp, by simp [hrp]⟩

private theorem validate_loop_ok (catalog : descriptor.Catalog)
    (bound : Authoring.ServiceBound catalog) (p : store.Policy) (direct : Bool)
    (hfit : ∀ a ∈ p.bindings.val, a.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ r, policy.expand.validate_loop ⟨p.bindings.val⟩ catalog p.roles p.bindings
      p.memberships p.boundaries p.visible_parents p.ceilings p.as_written_types direct = .ok r := by
  let body : core.slice.iter.Iter store.Assignment → Result
      (ControlFlow (core.slice.iter.Iter store.Assignment)
        (core.result.Result Unit policy.expand.PolicyError)) :=
    fun it => policy.expand.validate_loop.body catalog p.roles p.bindings p.memberships
      p.boundaries p.visible_parents p.ceilings p.as_written_types direct it
  have runs : ∀ (xs : List store.Assignment),
      (∀ a ∈ xs, a.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size) →
      ∃ n r, n ≤ xs.length + 1 ∧ Runs body ⟨xs⟩ n (.ok r) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨1, .Ok (), Nat.le_refl _, .done (by
        simp [body, policy.expand.validate_loop.body])⟩
    | cons a rest ih =>
      intro hxs
      have ha := hxs a List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size :=
        fun x hx => hxs x (List.mem_cons_of_mem _ hx)
      obtain ⟨rca, hca⟩ := check_assignment_ok catalog bound p a direct ha
      cases rca with
      | Ok u =>
        cases u
        have hbody : body ⟨a :: rest⟩ = .ok (.cont ⟨rest⟩) := by
          simp [body, policy.expand.validate_loop.body, hca,
            core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨n, r, hn, run⟩ := ih hrest
        exact ⟨n + 1, r, Nat.succ_le_succ hn, .cont hbody run⟩
      | Err e =>
        have hbody : body ⟨a :: rest⟩ = .ok (.done (.Err e)) := by
          simp [body, policy.expand.validate_loop.body, hca,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, Pure.pure]
        exact ⟨1, .Err e, Nat.succ_le_succ (Nat.zero_le _), .done hbody⟩
  obtain ⟨n, r, hn, run⟩ := runs p.bindings.val hfit
  refine ⟨r, ?_⟩
  have hloop : Aeneas.Bounded.loop body ⟨p.bindings.val⟩ = .ok r := run.iterate_eq hn
  simpa [body, policy.expand.validate_loop] using hloop

private theorem validate_ok (catalog : descriptor.Catalog)
    (bound : Authoring.ServiceBound catalog) (p : store.Policy)
    (mode : context.Projection)
    (hfit : ∀ a ∈ p.bindings.val, a.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size)
    (htok : ∀ boundary ∈ p.boundaries.val, TokensFit boundary.level.atoms) :
    ∃ r, policy.expand.validate catalog p mode = .ok r := by
  by_cases cap : alloc.vec.Vec.len p.bindings > (⟨262144, by decide⟩ : Std.Usize)
  · refine ⟨.Err .Capacity, ?_⟩
    simp [policy.expand.validate, cap]
  · obtain ⟨r1, hr1⟩ := validate_roles_ok catalog bound p
    simp only [policy.expand.validate, cap, ite_false, hr1, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    cases r1 with
    | Err e =>
      refine ⟨.Err e, ?_⟩
      simp [
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Pure.pure]
    | Ok u1 =>
      cases u1
      obtain ⟨r2, hr2⟩ := validate_sites_ok catalog p
      simp only [hr2, bind_ok]
      cases r2 with
      | Err e =>
        refine ⟨.Err e, ?_⟩
        simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, Pure.pure]
      | Ok u2 =>
        cases u2
        obtain ⟨r3, hr3⟩ := validate_boundaries_ok p catalog htok
        simp only [hr3, bind_ok]
        cases r3 with
        | Err e =>
          refine ⟨.Err e, ?_⟩
          simp [
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, Pure.pure]
        | Ok u3 =>
          cases u3
          obtain ⟨r4, hr4⟩ := validate_visible_parents_ok p catalog
          simp only [hr4, bind_ok]
          cases r4 with
          | Err e =>
            refine ⟨.Err e, ?_⟩
            simp [
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, Pure.pure]
          | Ok u4 =>
            cases u4
            obtain ⟨r5, hr5⟩ := validate_memberships_ok p
            simp only [hr5, bind_ok]
            cases r5 with
            | Err e =>
              refine ⟨.Err e, ?_⟩
              simp [
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, Pure.pure]
            | Ok u5 =>
              cases u5
              obtain ⟨r6, hr6⟩ := validate_as_written_ok p catalog
              simp only [hr6, bind_ok]
              cases r6 with
              | Err e =>
                refine ⟨.Err e, ?_⟩
                simp [
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, Pure.pure]
              | Ok u6 =>
                cases u6
                cases mode with
                | Direct =>
                  obtain ⟨rl, hrl⟩ := validate_loop_ok catalog bound p true hfit
                  refine ⟨rl, ?_⟩
                  simp only [hrl, bind_ok, alloc.vec.Vec.deref_eq, core.slice.Slice.iter]
                | Indexed profile budget =>
                  obtain ⟨rl, hrl⟩ := validate_loop_ok catalog bound p false hfit
                  refine ⟨rl, ?_⟩
                  simp only [hrl, bind_ok, alloc.vec.Vec.deref_eq, core.slice.Slice.iter]


private theorem remove_role_loop_spec (roles : Slice store.Role) (name1 : name.Text) :
    ∃ out, store.Store.remove_role_loop ⟨roles.val⟩ name1 (alloc.vec.Vec.new store.Role) = .ok out ∧
      Filtered (fun r => decide (r.name ≠ name1)) roles.val out.val := by
  let body : core.slice.iter.Iter store.Role × alloc.vec.Vec store.Role →
      Result (ControlFlow (core.slice.iter.Iter store.Role × alloc.vec.Vec store.Role)
        (alloc.vec.Vec store.Role)) :=
    fun st => store.Store.remove_role_loop.body name1 st.1 st.2
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, store.Store.remove_role_loop.body]
  have step_true : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      (decide (x.name ≠ name1)) = true →
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)) := by
    intro x xs acc room hx
    have hb := textNe_exact x.name name1
    simp only [body, store.Store.remove_role_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb]
    have hrole := roleClone x
    simp only [hx, ite_true, bind_ok, hrole, alloc.vec.Vec.push_of_lt acc x room]
  have step_false : ∀ x xs acc, (decide (x.name ≠ name1)) = false →
      body (⟨x :: xs⟩, acc) = .ok (.cont (⟨xs⟩, acc)) := by
    intro x xs acc hx
    have hb := textNe_exact x.name name1
    simp only [body, store.Store.remove_role_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hb, hx, Bool.false_eq_true, ite_false]
  obtain ⟨out, hloop, hfilt⟩ :=
    iter_filter_loop (fun r => decide (r.name ≠ name1)) body nil step_true step_false
      roles.val roles.bound
  refine ⟨out, ?_, hfilt⟩
  simpa [body, store.Store.remove_role_loop] using hloop

theorem remove_role_eq_replace (s : store.Store) (catalog : descriptor.Catalog)
    (name1 : name.Text) :
    ∃ kept, Filtered (fun r => decide (r.name ≠ name1)) s.policy.roles.val kept.val ∧
      store.Store.remove_role s catalog name1 =
        store.Store.replace s catalog { s.policy with roles := kept } := by
  obtain ⟨kept, hloop, hfilt⟩ := remove_role_loop_spec s.policy.roles name1
  refine ⟨kept, hfilt, ?_⟩
  have hclone := policy_clone_eq s.policy
  simp only [store.Store.remove_role, hclone, bind_ok, alloc.vec.Vec.deref_eq,
    core.slice.Slice.iter, hloop, bind_ok]


def sameRecipientBool : store.Recipient → store.Recipient → Bool
  | .Subject a, .Subject b => decide (a = b)
  | .Group a, .Group b => decide (a = b)
  | _, _ => false

private theorem recipient_same_exact_bool (a b : store.Recipient) :
    store.Recipient.same a b = .ok (sameRecipientBool a b) := by
  cases a with
  | Subject x =>
    cases b with
    | Subject y =>
      simp only [store.Recipient.same, sameRecipientBool]
      rw [textEquality x y]
    | Group y => rfl
  | Group x =>
    cases b with
    | Subject y => rfl
    | Group y =>
      simp only [store.Recipient.same, sameRecipientBool]
      rw [textEquality x y]

def keepMembership (group subject : name.Text) (m : store.Membership) : Bool :=
  !((decide (m.group = group)) && (decide (m.subject = subject)))

private theorem remove_membership_loop_spec (memberships : Slice store.Membership)
    (group subject : name.Text) :
    ∃ out, store.Store.remove_membership_loop ⟨memberships.val⟩ group subject
        (alloc.vec.Vec.new store.Membership) = .ok out ∧
      Filtered (keepMembership group subject) memberships.val out.val := by
  let body : core.slice.iter.Iter store.Membership × alloc.vec.Vec store.Membership →
      Result (ControlFlow (core.slice.iter.Iter store.Membership × alloc.vec.Vec store.Membership)
        (alloc.vec.Vec store.Membership)) :=
    fun st => store.Store.remove_membership_loop.body group subject st.1 st.2
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, store.Store.remove_membership_loop.body]
  have step_true : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      keepMembership group subject x = true →
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)) := by
    intro x xs acc room hx
    have hg := textEquality x.group group
    have hs := textEquality x.subject subject
    cases hge : decide (x.group = group) with
    | false =>
      simp only [body, store.Store.remove_membership_loop.body,
        core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hg, hge,
        Bool.false_eq_true, ite_false]
      have hclone := membershipClone x
      simp only [bind_ok, hclone, alloc.vec.Vec.push_of_lt acc x room]
    | true =>
      simp only [body, store.Store.remove_membership_loop.body,
        core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hg, hge, ite_true, bind_ok]
      cases hse : decide (x.subject = subject) with
      | true => simp [keepMembership, hge, hse] at hx
      | false =>
        simp only [hs, hse, bind_ok, Bool.false_eq_true, ite_false]
        have hclone := membershipClone x
        simp only [hclone, bind_ok, alloc.vec.Vec.push_of_lt acc x room]
  have step_false : ∀ x xs acc, keepMembership group subject x = false →
      body (⟨x :: xs⟩, acc) = .ok (.cont (⟨xs⟩, acc)) := by
    intro x xs acc hx
    have hg := textEquality x.group group
    have hs := textEquality x.subject subject
    cases hge : decide (x.group = group) with
    | false => simp [keepMembership, hge] at hx
    | true =>
      simp only [body, store.Store.remove_membership_loop.body,
        core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hg, hge, ite_true, bind_ok]
      cases hse : decide (x.subject = subject) with
      | false => simp [keepMembership, hge, hse] at hx
      | true => simp only [hs, hse, bind_ok, ite_true]
  obtain ⟨out, hloop, hfilt⟩ :=
    iter_filter_loop (keepMembership group subject) body nil step_true step_false
      memberships.val memberships.bound
  refine ⟨out, ?_, hfilt⟩
  simpa [body, store.Store.remove_membership_loop] using hloop

theorem remove_membership_eq_replace (s : store.Store) (catalog : descriptor.Catalog)
    (group subject : name.Text) :
    ∃ kept, Filtered (keepMembership group subject) s.policy.memberships.val kept.val ∧
      store.Store.remove_membership s catalog group subject =
        store.Store.replace s catalog { s.policy with memberships := kept } := by
  obtain ⟨kept, hloop, hfilt⟩ :=
    remove_membership_loop_spec s.policy.memberships group subject
  refine ⟨kept, hfilt, ?_⟩
  have hclone := policy_clone_eq s.policy
  simp only [store.Store.remove_membership, hclone, bind_ok, alloc.vec.Vec.deref_eq,
    core.slice.Slice.iter, hloop, bind_ok]

def keepAssignment (recipient : store.Recipient) (scope : name.Name)
    (a : store.Assignment) : Bool :=
  !((sameRecipientBool a.recipient recipient) &&
    (decide (a.grant.scope.segments.val = scope.segments.val)))

private theorem remove_assignment_loop_spec (bindings : Slice store.Assignment)
    (recipient : store.Recipient) (scope : name.Name) :
    ∃ out, store.Store.remove_assignment_loop ⟨bindings.val⟩ recipient scope
        (alloc.vec.Vec.new store.Assignment) = .ok out ∧
      Filtered (keepAssignment recipient scope) bindings.val out.val := by
  let body : core.slice.iter.Iter store.Assignment × alloc.vec.Vec store.Assignment →
      Result (ControlFlow (core.slice.iter.Iter store.Assignment × alloc.vec.Vec store.Assignment)
        (alloc.vec.Vec store.Assignment)) :=
    fun st => store.Store.remove_assignment_loop.body recipient scope st.1 st.2
  have nil : ∀ acc, body (⟨[]⟩, acc) = .ok (.done acc) := by
    intro acc
    simp [body, store.Store.remove_assignment_loop.body]
  have step_true : ∀ x xs acc (room : acc.val.length + 1 < UScalarTy.Usize.size),
      keepAssignment recipient scope x = true →
      body (⟨x :: xs⟩, acc) =
        .ok (.cont (⟨xs⟩, ⟨acc.val ++ [x], by simpa using room⟩)) := by
    intro x xs acc room hx
    have hsame := recipient_same_exact_bool x.recipient recipient
    have hname := nameEquality x.grant.scope scope
    simp only [body, store.Store.remove_assignment_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hsame]
    cases hb : sameRecipientBool x.recipient recipient with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hclone := assignmentClone x
      simp only [bind_ok, hclone, alloc.vec.Vec.push_of_lt acc x room]
    | true =>
      simp only [ite_true, bind_ok, hname]
      cases hb1 : decide (x.grant.scope.segments.val = scope.segments.val) with
      | true => simp [keepAssignment, hb, hb1] at hx
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hclone := assignmentClone x
        simp only [bind_ok, hclone, alloc.vec.Vec.push_of_lt acc x room]
  have step_false : ∀ x xs acc, keepAssignment recipient scope x = false →
      body (⟨x :: xs⟩, acc) = .ok (.cont (⟨xs⟩, acc)) := by
    intro x xs acc hx
    have hsame := recipient_same_exact_bool x.recipient recipient
    have hname := nameEquality x.grant.scope scope
    simp only [body, store.Store.remove_assignment_loop.body,
      core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hsame]
    cases hb : sameRecipientBool x.recipient recipient with
    | false => simp [keepAssignment, hb] at hx
    | true =>
      simp only [ite_true, bind_ok, hname]
      cases hb1 : decide (x.grant.scope.segments.val = scope.segments.val) with
      | false => simp [keepAssignment, hb, hb1] at hx
      | true => simp
  obtain ⟨out, hloop, hfilt⟩ :=
    iter_filter_loop (keepAssignment recipient scope) body nil step_true step_false
      bindings.val bindings.bound
  refine ⟨out, ?_, hfilt⟩
  simpa [body, store.Store.remove_assignment_loop] using hloop

theorem remove_assignment_eq_replace (s : store.Store)
    (catalog : descriptor.Catalog) (recipient : store.Recipient) (scope : name.Name) :
    ∃ kept, Filtered (keepAssignment recipient scope) s.policy.bindings.val kept.val ∧
      store.Store.remove_assignment s catalog recipient scope =
        store.Store.replace s catalog { s.policy with bindings := kept } := by
  obtain ⟨kept, hloop, hfilt⟩ :=
    remove_assignment_loop_spec s.policy.bindings recipient scope
  refine ⟨kept, hfilt, ?_⟩
  have hclone := policy_clone_eq s.policy
  simp only [store.Store.remove_assignment, hclone, bind_ok, alloc.vec.Vec.deref_eq,
    core.slice.Slice.iter, hloop, bind_ok]


theorem add_assignment_eq_replace (s : store.Store) (catalog : descriptor.Catalog)
    (assignment : store.Assignment) (hslot : s.policy.bindings.val.length + 1 < UScalarTy.Usize.size) :
    ∃ v : alloc.vec.Vec store.Assignment, v.val = s.policy.bindings.val ++ [assignment] ∧
      store.Store.add_assignment s catalog assignment =
        store.Store.replace s catalog { s.policy with bindings := v } := by
  let v : alloc.vec.Vec store.Assignment :=
    ⟨s.policy.bindings.val ++ [assignment], by simpa using hslot⟩
  have hpush : alloc.vec.Vec.push s.policy.bindings assignment = .ok v :=
    alloc.vec.Vec.push_of_lt s.policy.bindings assignment hslot
  refine ⟨v, rfl, ?_⟩
  simp [store.Store.add_assignment, policy_clone_eq s.policy, bind_ok, hpush]

theorem add_assignment_push_fail (s : store.Store) (catalog : descriptor.Catalog)
    (assignment : store.Assignment) (hslot : ¬ s.policy.bindings.val.length + 1 < UScalarTy.Usize.size) :
    store.Store.add_assignment s catalog assignment = .fail .maximumSizeExceeded := by
  have hfail : alloc.vec.Vec.push s.policy.bindings assignment = .fail .maximumSizeExceeded :=
    alloc.vec.Vec.push_eq_fail_iff.mpr ⟨Nat.le_of_not_gt hslot, rfl⟩
  simp [store.Store.add_assignment, policy_clone_eq s.policy, bind_ok, hfail]

theorem add_membership_eq_replace (s : store.Store) (catalog : descriptor.Catalog)
    (membership : store.Membership) (hslot : s.policy.memberships.val.length + 1 < UScalarTy.Usize.size) :
    ∃ v : alloc.vec.Vec store.Membership, v.val = s.policy.memberships.val ++ [membership] ∧
      store.Store.add_membership s catalog membership =
        store.Store.replace s catalog { s.policy with memberships := v } := by
  let v : alloc.vec.Vec store.Membership :=
    ⟨s.policy.memberships.val ++ [membership], by simpa using hslot⟩
  have hpush : alloc.vec.Vec.push s.policy.memberships membership = .ok v :=
    alloc.vec.Vec.push_of_lt s.policy.memberships membership hslot
  refine ⟨v, rfl, ?_⟩
  simp [store.Store.add_membership, policy_clone_eq s.policy, bind_ok, hpush]

theorem add_membership_push_fail (s : store.Store) (catalog : descriptor.Catalog)
    (membership : store.Membership) (hslot : ¬ s.policy.memberships.val.length + 1 < UScalarTy.Usize.size) :
    store.Store.add_membership s catalog membership = .fail .maximumSizeExceeded := by
  have hfail : alloc.vec.Vec.push s.policy.memberships membership = .fail .maximumSizeExceeded :=
    alloc.vec.Vec.push_eq_fail_iff.mpr ⟨Nat.le_of_not_gt hslot, rfl⟩
  simp [store.Store.add_membership, policy_clone_eq s.policy, bind_ok, hfail]

theorem add_ceiling_eq_replace (s : store.Store) (catalog : descriptor.Catalog)
    (ceiling : policy.ScopedCeiling) (hslot : s.policy.ceilings.val.length + 1 < UScalarTy.Usize.size) :
    ∃ v : alloc.vec.Vec policy.ScopedCeiling, v.val = s.policy.ceilings.val ++ [ceiling] ∧
      store.Store.add_ceiling s catalog ceiling =
        store.Store.replace s catalog { s.policy with ceilings := v } := by
  let v : alloc.vec.Vec policy.ScopedCeiling :=
    ⟨s.policy.ceilings.val ++ [ceiling], by simpa using hslot⟩
  have hpush : alloc.vec.Vec.push s.policy.ceilings ceiling = .ok v :=
    alloc.vec.Vec.push_of_lt s.policy.ceilings ceiling hslot
  refine ⟨v, rfl, ?_⟩
  simp [store.Store.add_ceiling, policy_clone_eq s.policy, bind_ok, hpush]

theorem add_ceiling_push_fail (s : store.Store) (catalog : descriptor.Catalog)
    (ceiling : policy.ScopedCeiling) (hslot : ¬ s.policy.ceilings.val.length + 1 < UScalarTy.Usize.size) :
    store.Store.add_ceiling s catalog ceiling = .fail .maximumSizeExceeded := by
  have hfail : alloc.vec.Vec.push s.policy.ceilings ceiling = .fail .maximumSizeExceeded :=
    alloc.vec.Vec.push_eq_fail_iff.mpr ⟨Nat.le_of_not_gt hslot, rfl⟩
  simp [store.Store.add_ceiling, policy_clone_eq s.policy, bind_ok, hfail]

theorem add_boundary_eq_replace (s : store.Store) (catalog : descriptor.Catalog)
    (boundary : store.Boundary) (hslot : s.policy.boundaries.val.length + 1 < UScalarTy.Usize.size) :
    ∃ v : alloc.vec.Vec store.Boundary, v.val = s.policy.boundaries.val ++ [boundary] ∧
      store.Store.add_boundary s catalog boundary =
        store.Store.replace s catalog { s.policy with boundaries := v } := by
  let v : alloc.vec.Vec store.Boundary :=
    ⟨s.policy.boundaries.val ++ [boundary], by simpa using hslot⟩
  have hpush : alloc.vec.Vec.push s.policy.boundaries boundary = .ok v :=
    alloc.vec.Vec.push_of_lt s.policy.boundaries boundary hslot
  refine ⟨v, rfl, ?_⟩
  simp [store.Store.add_boundary, policy_clone_eq s.policy, bind_ok, hpush]

theorem add_boundary_push_fail (s : store.Store) (catalog : descriptor.Catalog)
    (boundary : store.Boundary) (hslot : ¬ s.policy.boundaries.val.length + 1 < UScalarTy.Usize.size) :
    store.Store.add_boundary s catalog boundary = .fail .maximumSizeExceeded := by
  have hfail : alloc.vec.Vec.push s.policy.boundaries boundary = .fail .maximumSizeExceeded :=
    alloc.vec.Vec.push_eq_fail_iff.mpr ⟨Nat.le_of_not_gt hslot, rfl⟩
  simp [store.Store.add_boundary, policy_clone_eq s.policy, bind_ok, hfail]

def UpsertPrefix (role : store.Role) (xs acc : List store.Role)
    (replaced : Bool) : Prop :=
  match replaced with
  | false => (∀ r ∈ xs, r.name ≠ role.name) ∧ acc = xs
  | true => ∃ before old after, xs = before ++ old :: after ∧
      (∀ r ∈ before, r.name ≠ role.name) ∧ old.name = role.name ∧
      acc = before ++ role :: after

private theorem UpsertPrefix.nil (role : store.Role) :
    UpsertPrefix role [] [] false := by
  refine ⟨?_, rfl⟩
  simp

private theorem UpsertPrefix.extend_true {role : store.Role} {xs acc : List store.Role}
    (h : UpsertPrefix role xs acc true) (r : store.Role) :
    UpsertPrefix role (xs ++ [r]) (acc ++ [r]) true := by
  simp only [UpsertPrefix] at h
  obtain ⟨before, old, after, hxs, fresh, same, hacc⟩ := h
  refine ⟨before, old, after ++ [r], ?_, fresh, same, ?_⟩
  · rw [hxs, List.append_assoc]
    rfl
  · rw [hacc, List.append_assoc]
    rfl

private theorem UpsertPrefix.extend_miss {role : store.Role} {xs acc : List store.Role}
    (h : UpsertPrefix role xs acc false) {r : store.Role} (hne : r.name ≠ role.name) :
    UpsertPrefix role (xs ++ [r]) (acc ++ [r]) false := by
  simp only [UpsertPrefix] at h
  obtain ⟨fresh, hacc⟩ := h
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hmem | hsingle
    · exact fresh z hmem
    · rw [List.mem_singleton] at hsingle
      subst hsingle
      exact hne
  · rw [hacc]

private theorem UpsertPrefix.extend_hit {role : store.Role} {xs acc : List store.Role}
    (h : UpsertPrefix role xs acc false) {r : store.Role} (same : r.name = role.name) :
    UpsertPrefix role (xs ++ [r]) (acc ++ [role]) true := by
  simp only [UpsertPrefix] at h
  obtain ⟨fresh, hacc⟩ := h
  refine ⟨xs, r, [], ?_, fresh, same, ?_⟩
  · simp
  · rw [hacc]

private theorem UpsertPrefix.to_upserted {role : store.Role} {xs acc : List store.Role}
    (h : UpsertPrefix role xs acc true) : Upserted role xs acc := by
  simp only [UpsertPrefix] at h
  obtain ⟨before, old, after, hxs, fresh, same, hacc⟩ := h
  rw [hxs, hacc]
  exact Upserted.first before old after fresh same

private theorem upsert_role_loop_spec (proposed : store.Policy) (role : store.Role) :
    ∃ outRoles outReplaced,
      store.Store.upsert_role_loop role proposed (alloc.vec.Vec.new store.Role) false
        (⟨0, by decide⟩ : Std.Usize) =
        .ok (role, proposed.bindings, proposed.memberships, proposed.boundaries,
          proposed.visible_parents, proposed.ceilings, proposed.as_written_types,
          outRoles, outReplaced) ∧
      UpsertPrefix role proposed.roles.val outRoles.val outReplaced := by
  let body := fun (st : store.Role × alloc.vec.Vec store.Role × Bool × Std.Usize) =>
    store.Store.upsert_role_loop.body proposed st.1 st.2.1 st.2.2.1 st.2.2.2
  have lenBound : proposed.roles.val.length < UScalarTy.Usize.size := proposed.roles.bound
  have aux : ∀ (rem : Nat) (i : Std.Usize) (roles : alloc.vec.Vec store.Role)
      (replaced : Bool),
      proposed.roles.val.length - i.val = rem →
      i.val ≤ proposed.roles.val.length →
      roles.val.length = i.val →
      UpsertPrefix role (proposed.roles.val.take i.val) roles.val replaced →
      ∃ n out outRep,
        n ≤ rem + 1 ∧
        Runs body (role, roles, replaced, i) n
          (Result.ok
            (role, proposed.bindings, proposed.memberships, proposed.boundaries,
              proposed.visible_parents, proposed.ceilings, proposed.as_written_types,
              out, outRep)) ∧
        UpsertPrefix role proposed.roles.val out.val outRep := by
    intro rem
    induction rem with
    | zero =>
      intro i roles replaced hdiff hle hlen hpref
      have hiEq : i.val = proposed.roles.val.length := by omega
      have hnot : ¬ i < alloc.vec.Vec.len proposed.roles := by
        change ¬ i.val < proposed.roles.val.length
        omega
      have hbody : body (role, roles, replaced, i) =
          .ok (.done (role, proposed.bindings, proposed.memberships, proposed.boundaries,
            proposed.visible_parents, proposed.ceilings, proposed.as_written_types,
            roles, replaced)) := by
        simp only [body, store.Store.upsert_role_loop.body, hnot, ite_false]
      refine ⟨1, roles, replaced, Nat.le_refl _, .done hbody, ?_⟩
      rw [show proposed.roles.val.take i.val = proposed.roles.val by
        rw [hiEq]; exact List.take_length] at hpref
      exact hpref
    | succ rem ih =>
      intro i roles replaced hdiff hle hlen hpref
      have hi : i.val < proposed.roles.val.length := by omega
      have hcond : i < alloc.vec.Vec.len proposed.roles := by
        change i.val < proposed.roles.val.length
        exact hi
      have hroomI : i.val + 1 < UScalarTy.Usize.size := by omega
      let inext : Std.Usize := ⟨i.val + 1, hroomI⟩
      have hnext : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok inext :=
        UScalar.add_of_lt i ⟨1, by decide⟩ (by simpa using hroomI)
      let r : store.Role := proposed.roles.val[i.val]'hi
      have hidx : Slice.index_usize proposed.roles i = .ok r := by
        have h := Slice.index_usize_of_lt proposed.roles i hi
        simpa [r] using h
      have hroomPush : roles.val.length + 1 < UScalarTy.Usize.size := by omega
      have htakeSucc : proposed.roles.val.take inext.val =
          proposed.roles.val.take i.val ++ [r] := by
        have hnextVal : inext.val = i.val + 1 := rfl
        simp [hnextVal, r]
      have hlenNext : roles.val.length = i.val := hlen
      have hlenInext : inext.val ≤ proposed.roles.val.length := by
        simp only [inext]
        omega
      have hdiffNext : proposed.roles.val.length - inext.val = rem := by
        simp only [inext]; omega
      cases replaced with
      | true =>
        let rolesNext : alloc.vec.Vec store.Role :=
          ⟨roles.val ++ [r], by simpa using hroomPush⟩
        have hrolesNextLen : rolesNext.val.length = inext.val := by
          simp [rolesNext, inext, hlenNext]
        have hpushAll : ∀ x : store.Role, roles.push x =
            .ok ⟨roles.val ++ [x], by simpa using hroomPush⟩ :=
          fun x => alloc.vec.Vec.push_of_lt roles x hroomPush
        have hbody : body (role, roles, true, i) =
            .ok (.cont (role, rolesNext, true, inext)) := by
          simp [body, store.Store.upsert_role_loop.body, hcond, roleClone, hpushAll, hidx,
            rolesNext, hnext]
        have hprefNext : UpsertPrefix role (proposed.roles.val.take inext.val)
            rolesNext.val true := by
          have h := UpsertPrefix.extend_true hpref r
          rw [htakeSucc]
          have hro : rolesNext.val = roles.val ++ [r] := rfl
          rw [hro]
          exact h
        obtain ⟨n, out, outRep, hn, run, hfinal⟩ :=
          ih inext rolesNext true hdiffNext hlenInext hrolesNextLen hprefNext
        exact ⟨n + 1, out, outRep, Nat.succ_le_succ hn, .cont hbody run, hfinal⟩
      | false =>
        have hrb := textEquality r.name role.name
        cases hb : decide (r.name = role.name) with
        | true =>
          have same : r.name = role.name := decide_eq_true_eq.mp hb
          let rolesNext : alloc.vec.Vec store.Role :=
            ⟨roles.val ++ [role], by simpa using hroomPush⟩
          have hrolesNextLen : rolesNext.val.length = inext.val := by
            simp [rolesNext, inext, hlenNext]
          have hpushAll : ∀ x : store.Role, roles.push x =
              .ok ⟨roles.val ++ [x], by simpa using hroomPush⟩ :=
            fun x => alloc.vec.Vec.push_of_lt roles x hroomPush
          have hbody : body (role, roles, false, i) =
              .ok (.cont (role, rolesNext, true, inext)) := by
            simp [body, store.Store.upsert_role_loop.body, hcond, hrb, hb, roleClone,
              hpushAll, hidx, rolesNext, hnext]
          have hprefNext : UpsertPrefix role (proposed.roles.val.take inext.val)
              rolesNext.val true := by
            have h := UpsertPrefix.extend_hit hpref same
            rw [htakeSucc]
            have hro : rolesNext.val = roles.val ++ [role] := rfl
            rw [hro]
            exact h
          obtain ⟨n, out, outRep, hn, run, hfinal⟩ :=
            ih inext rolesNext true hdiffNext hlenInext hrolesNextLen hprefNext
          exact ⟨n + 1, out, outRep, Nat.succ_le_succ hn, .cont hbody run, hfinal⟩
        | false =>
          have hne : r.name ≠ role.name := by
            intro eq
            have htrue : decide (r.name = role.name) = true := decide_eq_true eq
            rw [htrue] at hb
            cases hb
          let rolesNext : alloc.vec.Vec store.Role :=
            ⟨roles.val ++ [r], by simpa using hroomPush⟩
          have hrolesNextLen : rolesNext.val.length = inext.val := by
            simp [rolesNext, inext, hlenNext]
          have hpushAll : ∀ x : store.Role, roles.push x =
              .ok ⟨roles.val ++ [x], by simpa using hroomPush⟩ :=
            fun x => alloc.vec.Vec.push_of_lt roles x hroomPush
          have hbody : body (role, roles, false, i) =
              .ok (.cont (role, rolesNext, false, inext)) := by
            simp [body, store.Store.upsert_role_loop.body, hcond, hrb, hb, roleClone,
              hpushAll, hidx, rolesNext, hnext]
          have hprefNext : UpsertPrefix role (proposed.roles.val.take inext.val)
              rolesNext.val false := by
            have h := UpsertPrefix.extend_miss hpref hne
            rw [htakeSucc]
            have hro : rolesNext.val = roles.val ++ [r] := rfl
            rw [hro]
            exact h
          obtain ⟨n, out, outRep, hn, run, hfinal⟩ :=
            ih inext rolesNext false hdiffNext hlenInext hrolesNextLen hprefNext
          exact ⟨n + 1, out, outRep, Nat.succ_le_succ hn, .cont hbody run, hfinal⟩
  have hpref0 : UpsertPrefix role (proposed.roles.val.take (0 : Nat)) [] false := by
    simpa using UpsertPrefix.nil role
  obtain ⟨n, out, outRep, hn, run, hfinal⟩ :=
    aux proposed.roles.val.length (⟨0, by decide⟩ : Std.Usize) (alloc.vec.Vec.new store.Role)
      false (by simp) (Nat.zero_le _) (by simp) hpref0
  have budget : n ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val := by
    have := lenBound
    change n ≤ UScalarTy.Usize.size
    omega
  have hloop : Aeneas.Bounded.loop body
      (role, alloc.vec.Vec.new store.Role, false, (⟨0, by decide⟩ : Std.Usize)) =
      Result.ok (role, proposed.bindings, proposed.memberships, proposed.boundaries,
        proposed.visible_parents, proposed.ceilings, proposed.as_written_types,
        out, outRep) := run.iterate_eq budget
  refine ⟨out, outRep, ?_, hfinal⟩
  simpa [body, store.Store.upsert_role_loop] using hloop


theorem upsert_role_eq_replace (s : store.Store) (catalog : descriptor.Catalog)
    (role : store.Role) (hslot : s.policy.roles.val.length + 1 < UScalarTy.Usize.size) :
    ∃ kept, Upserted role s.policy.roles.val kept.val ∧
      store.Store.upsert_role s catalog role =
        store.Store.replace s catalog { s.policy with roles := kept } := by
  obtain ⟨outRoles, outRep, hloop, hpref⟩ := upsert_role_loop_spec s.policy role
  have hclone := policy_clone_eq s.policy
  cases outRep with
  | true =>
    refine ⟨outRoles, hpref.to_upserted, ?_⟩
    simp [store.Store.upsert_role, hclone, hloop]
  | false =>
    simp only [UpsertPrefix] at hpref
    obtain ⟨fresh, houtEq⟩ := hpref
    have hpushSlot : outRoles.val.length + 1 < UScalarTy.Usize.size := by
      rw [houtEq]
      exact hslot
    let rolesNext : alloc.vec.Vec store.Role :=
      ⟨outRoles.val ++ [role], by simpa using hpushSlot⟩
    have hups : Upserted role s.policy.roles.val rolesNext.val := by
      have hvals : rolesNext.val = s.policy.roles.val ++ [role] := by
        simp [rolesNext, houtEq]
      rw [hvals]
      exact Upserted.absent fresh
    refine ⟨rolesNext, hups, ?_⟩
    have hpush : alloc.vec.Vec.push outRoles role = .ok rolesNext :=
      alloc.vec.Vec.push_of_lt outRoles role hpushSlot
    simp [store.Store.upsert_role, hclone, hloop, houtEq, hpush, rolesNext]

theorem upsert_role_push_fail (s : store.Store) (catalog : descriptor.Catalog)
    (role : store.Role)
    (hfresh : ∀ r ∈ s.policy.roles.val, r.name ≠ role.name)
    (hslot : ¬ s.policy.roles.val.length + 1 < UScalarTy.Usize.size) :
    store.Store.upsert_role s catalog role = .fail .maximumSizeExceeded := by
  obtain ⟨outRoles, outRep, hloop, hpref⟩ := upsert_role_loop_spec s.policy role
  have hclone := policy_clone_eq s.policy
  cases outRep with
  | true =>
    simp only [UpsertPrefix] at hpref
    obtain ⟨before, old, after, hxs, _, same, _⟩ := hpref
    have hmem : old ∈ s.policy.roles.val := by
      rw [hxs]
      simp
    exact (hfresh old hmem same).elim
  | false =>
    simp only [UpsertPrefix] at hpref
    obtain ⟨_, houtEq⟩ := hpref
    have hfail : alloc.vec.Vec.push outRoles role = .fail .maximumSizeExceeded :=
      alloc.vec.Vec.push_eq_fail_iff.mpr ⟨by rw [houtEq]; exact Nat.le_of_not_gt hslot, rfl⟩
    simp [store.Store.upsert_role, hclone, hloop, hfail]


/-! ## Store projections, state invariants and replace outcomes -/

def Capacity (p : store.Policy) : Prop := p.bindings.val.length ≤ 262144

def RevisionBound (s : store.Store) : Prop := s.revision.val ≤ 18446744073709551615

def ValidFor (c : descriptor.Catalog) (mode : context.Projection) (p : store.Policy) : Prop :=
  policy.expand.validate c p mode = .ok (.Ok ())

def Invariant (c : descriptor.Catalog) (mode : context.Projection) (s : store.Store) : Prop :=
  s.mode = mode ∧ Capacity s.policy ∧ RevisionBound s ∧ ValidFor c mode s.policy

theorem policy_projection (s : store.Store) :
    store.Store.impl.policy s = .ok s.policy := rfl

theorem revision_projection (s : store.Store) :
    store.Store.impl.revision s = .ok s.revision := rfl

private theorem capacity_of_valid {c : descriptor.Catalog} {p : store.Policy}
    {mode : context.Projection}
    (h : policy.expand.validate c p mode = .ok (.Ok ())) : Capacity p := by
  unfold Capacity
  by_cases hcap : p.bindings.val.length ≤ 262144
  · exact hcap
  · have hnot : ¬ Registration.Capacity p := hcap
    have hcapErr := Registration.over_capacity hnot c mode
    rw [hcapErr] at h
    cases h

private theorem u64_lt_of_ne_max {u : Std.U64} (h : u ≠ core.num.U64.MAX) :
    u.val < 18446744073709551615 := by
  have hle0 := UScalar.le_max u
  have hmaxval' : (UScalar.max .U64).val = 18446744073709551615 := by decide
  have hmaxval : (core.num.U64.MAX).val = 18446744073709551615 := by decide
  have hle : u.val ≤ 18446744073709551615 := by
    change u.val ≤ (UScalar.max .U64).val at hle0
    rw [hmaxval'] at hle0
    exact hle0
  have hne : u.val ≠ 18446744073709551615 := by
    intro eq
    apply h
    apply UScalar.val_inj
    rw [hmaxval]
    exact eq
  omega

private theorem revision_bound_always (s : store.Store) : RevisionBound s := by
  unfold RevisionBound
  have hb := s.revision.bound
  have hmax : UScalarTy.U64.size = 18446744073709551616 := by decide
  omega

theorem new_success (c : descriptor.Catalog) (p : store.Policy) (mode : context.Projection)
    (h : policy.expand.validate c p mode = .ok (.Ok ())) :
    store.Store.new c p mode = .ok (.Ok ⟨p, ⟨0, by decide⟩, mode⟩) := by
  unfold store.Store.new
  simp [h, core.result.Result.Insts.CoreOpsTry.branch]

theorem new_error (c : descriptor.Catalog) (p : store.Policy) (mode : context.Projection)
    (e : policy.expand.PolicyError)
    (h : policy.expand.validate c p mode = .ok (.Err e)) :
    store.Store.new c p mode = .ok (.Err e) := by
  unfold store.Store.new
  simp [h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, Pure.pure]

theorem new_total (c : descriptor.Catalog) (bound : Authoring.ServiceBound c)
    (p : store.Policy) (mode : context.Projection)
    (hfit : ∀ a ∈ p.bindings.val, a.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size)
    (htok : ∀ boundary ∈ p.boundaries.val, TokensFit boundary.level.atoms) :
    ∃ r, store.Store.new c p mode = .ok r := by
  obtain ⟨r, hr⟩ := validate_ok c bound p mode hfit htok
  cases r with
  | Ok u =>
    cases u
    exact ⟨.Ok ⟨p, ⟨0, by decide⟩, mode⟩, new_success c p mode hr⟩
  | Err e => exact ⟨.Err e, new_error c p mode e hr⟩

theorem new_invariant (c : descriptor.Catalog) (p : store.Policy) (mode : context.Projection)
    (h : policy.expand.validate c p mode = .ok (.Ok ())) :
    Invariant c mode ⟨p, ⟨0, by decide⟩, mode⟩ := by
  refine ⟨rfl, capacity_of_valid h, ?_, h⟩
  unfold RevisionBound
  exact Nat.zero_le _

theorem replace_invalid (s : store.Store) (c : descriptor.Catalog) (proposed : store.Policy)
    (e : policy.expand.PolicyError)
    (h : policy.expand.validate c proposed s.mode = .ok (.Err e)) :
    store.Store.replace s c proposed = .ok (.Err e, s) :=
  StorePrivacy.replace_preserves_state_on_error s c proposed e h

theorem replace_saturated (s : store.Store) (c : descriptor.Catalog) (proposed : store.Policy)
    (h : policy.expand.validate c proposed s.mode = .ok (.Ok ()))
    (hmax : s.revision = core.num.U64.MAX) :
    store.Store.replace s c proposed = .ok (.Err .Capacity, s) :=
  StorePrivacy.replace_overflow_preserves_state s c proposed h hmax

theorem replace_advances (s : store.Store) (c : descriptor.Catalog) (proposed : store.Policy)
    (h : policy.expand.validate c proposed s.mode = .ok (.Ok ()))
    (hne : s.revision ≠ core.num.U64.MAX) :
    ∃ next : Std.U64, next.val = s.revision.val + 1 ∧ s.revision.val < 18446744073709551615 ∧
      store.Store.replace s c proposed =
        .ok (.Ok next, { s with policy := proposed, revision := next }) := by
  have hlt := u64_lt_of_ne_max hne
  obtain ⟨next, hnext, hres⟩ := StorePrivacy.replace_increments_revision s c proposed h hlt
  exact ⟨next, hnext, hlt, hres⟩

theorem replace_outcome (s : store.Store) (c : descriptor.Catalog) (proposed : store.Policy)
    (bound : Authoring.ServiceBound c)
    (hfit : ∀ a ∈ proposed.bindings.val,
      a.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size)
    (htok : ∀ boundary ∈ proposed.boundaries.val, TokensFit boundary.level.atoms) :
    (∃ next, s.revision.val < 18446744073709551615 ∧ next.val = s.revision.val + 1 ∧
      policy.expand.validate c proposed s.mode = .ok (.Ok ()) ∧
      store.Store.replace s c proposed =
        .ok (.Ok next, { s with policy := proposed, revision := next })) ∨
    (∃ e, policy.expand.validate c proposed s.mode = .ok (.Err e) ∧
      store.Store.replace s c proposed = .ok (.Err e, s)) ∨
    (s.revision = core.num.U64.MAX ∧
      policy.expand.validate c proposed s.mode = .ok (.Ok ()) ∧
      store.Store.replace s c proposed = .ok (.Err .Capacity, s)) := by
  obtain ⟨r, hr⟩ := validate_ok c bound proposed s.mode hfit htok
  cases r with
  | Err e => exact Or.inr (Or.inl ⟨e, hr, replace_invalid s c proposed e hr⟩)
  | Ok u =>
    cases u
    by_cases hmax : s.revision = core.num.U64.MAX
    · exact Or.inr (Or.inr ⟨hmax, hr, replace_saturated s c proposed hr hmax⟩)
    · obtain ⟨next, hnext, hlt, hres⟩ := replace_advances s c proposed hr hmax
      exact Or.inl ⟨next, hlt, hnext, hr, hres⟩

theorem replace_preserves_invariant (s : store.Store) (c : descriptor.Catalog)
    (proposed : store.Policy) (bound : Authoring.ServiceBound c)
    (hfit : ∀ a ∈ proposed.bindings.val,
      a.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size)
    (htok : ∀ boundary ∈ proposed.boundaries.val, TokensFit boundary.level.atoms)
    (hinv : Invariant c s.mode s) :
    ∃ r t, store.Store.replace s c proposed = .ok (r, t) ∧
      t.mode = s.mode ∧ Invariant c s.mode t ∧ RevisionBound t ∧
      s.revision.val ≤ t.revision.val := by
  rcases replace_outcome s c proposed bound hfit htok with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · refine ⟨.Ok next, { s with policy := proposed, revision := next }, hres, rfl, ?_,
      revision_bound_always _, ?_⟩
    · refine ⟨rfl, capacity_of_valid hval, revision_bound_always _, hval⟩
    · rw [hnext]
      omega
  · exact ⟨.Err e, s, hres, rfl, hinv, hinv.2.2.1, Nat.le_refl _⟩
  · exact ⟨.Err .Capacity, s, hres, rfl, hinv, hinv.2.2.1, Nat.le_refl _⟩

private theorem filtered_forall {α : Type} {keep : α → Bool} {xs ys : List α}
    {P : α → Prop} (hf : Filtered keep xs ys) (h : ∀ x ∈ xs, P x) :
    ∀ y ∈ ys, P y := by
  intro y hy
  obtain ⟨x, hx, rfl, _⟩ := (hf.mem_iff y).mp hy
  exact h x hx


def ScopeFit (a : store.Assignment) : Prop :=
  a.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size

private theorem forall_append {α : Type} {P : α → Prop} {xs : List α} {y : α}
    (h : ∀ x ∈ xs, P x) (hy : P y) : ∀ z ∈ xs ++ [y], P z := by
  intro z hz
  rcases List.mem_append.mp hz with hm | hs
  · exact h z hm
  · rw [List.mem_singleton] at hs
    subst hs
    exact hy


theorem remove_role_outcome (s : store.Store) (catalog : descriptor.Catalog) (name1 : name.Text)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) :
    ∃ kept, Filtered (fun r => decide (r.name ≠ name1)) s.policy.roles.val kept.val ∧
      ((∃ next, s.revision.val < 18446744073709551615 ∧ next.val = s.revision.val + 1 ∧
          policy.expand.validate catalog { s.policy with roles := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.remove_role s catalog name1 =
            .ok (.Ok next, { s with policy := { s.policy with roles := kept }, revision := next })) ∨
       (∃ e, policy.expand.validate catalog { s.policy with roles := kept } s.mode = .ok (.Err e) ∧
          store.Store.remove_role s catalog name1 = .ok (.Err e, s)) ∨
       (s.revision = core.num.U64.MAX ∧
          policy.expand.validate catalog { s.policy with roles := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.remove_role s catalog name1 = .ok (.Err .Capacity, s))) := by
  obtain ⟨kept, hfilt, heq⟩ := remove_role_eq_replace s catalog name1
  refine ⟨kept, hfilt, ?_⟩
  have hfitQ : ∀ a ∈ ({ s.policy with roles := kept } : store.Policy).bindings.val, ScopeFit a := by intro a ha; exact hfit a ha
  have htokQ : ∀ b ∈ ({ s.policy with roles := kept } : store.Policy).boundaries.val, TokensFit b.level.atoms := by intro b hb; exact htok b hb
  rcases replace_outcome s catalog { s.policy with roles := kept } bound hfitQ htokQ with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · exact Or.inl ⟨next, hlt, hnext, hval, by rw [heq]; exact hres⟩
  · exact Or.inr (Or.inl ⟨e, herr, by rw [heq]; exact hres⟩)
  · exact Or.inr (Or.inr ⟨hmax, hval, by rw [heq]; exact hres⟩)

theorem remove_role_preserves_invariant (s : store.Store) (catalog : descriptor.Catalog) (name1 : name.Text)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms)
    (hinv : Invariant catalog s.mode s) :
    ∃ r t, store.Store.remove_role s catalog name1 = .ok (r, t) ∧ t.mode = s.mode ∧
      Invariant catalog s.mode t ∧ s.revision.val ≤ t.revision.val := by
  rcases remove_role_outcome s catalog (name1 : name.Text) bound hfit htok with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · refine ⟨.Ok next, { s with policy := { s.policy with roles := kept }, revision := next }, hres, rfl, ?_, ?_⟩
    · exact ⟨rfl, capacity_of_valid hval, revision_bound_always _, hval⟩
    · rw [hnext]; omega
  · exact ⟨.Err e, s, hres, rfl, hinv, Nat.le_refl _⟩
  · exact ⟨.Err .Capacity, s, hres, rfl, hinv, Nat.le_refl _⟩

theorem remove_role_total (s : store.Store) (catalog : descriptor.Catalog) (name1 : name.Text)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) :
    ∃ r t, store.Store.remove_role s catalog name1 = .ok (r, t) := by
  rcases remove_role_outcome s catalog (name1 : name.Text) bound hfit htok with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, _, _, _, hres⟩ | ⟨e, _, hres⟩ | ⟨_, _, hres⟩
  · exact ⟨.Ok next, _, hres⟩
  · exact ⟨.Err e, s, hres⟩
  · exact ⟨.Err .Capacity, s, hres⟩

theorem remove_assignment_outcome (s : store.Store) (catalog : descriptor.Catalog) (recipient : store.Recipient) (scope : name.Name)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) :
    ∃ kept, Filtered (keepAssignment recipient scope) s.policy.bindings.val kept.val ∧
      ((∃ next, s.revision.val < 18446744073709551615 ∧ next.val = s.revision.val + 1 ∧
          policy.expand.validate catalog { s.policy with bindings := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.remove_assignment s catalog recipient scope =
            .ok (.Ok next, { s with policy := { s.policy with bindings := kept }, revision := next })) ∨
       (∃ e, policy.expand.validate catalog { s.policy with bindings := kept } s.mode = .ok (.Err e) ∧
          store.Store.remove_assignment s catalog recipient scope = .ok (.Err e, s)) ∨
       (s.revision = core.num.U64.MAX ∧
          policy.expand.validate catalog { s.policy with bindings := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.remove_assignment s catalog recipient scope = .ok (.Err .Capacity, s))) := by
  obtain ⟨kept, hfilt, heq⟩ := remove_assignment_eq_replace s catalog recipient scope
  refine ⟨kept, hfilt, ?_⟩
  have hfitQ : ∀ a ∈ ({ s.policy with bindings := kept } : store.Policy).bindings.val, ScopeFit a := by intro a ha; exact filtered_forall hfilt hfit a ha
  have htokQ : ∀ b ∈ ({ s.policy with bindings := kept } : store.Policy).boundaries.val, TokensFit b.level.atoms := by intro b hb; exact htok b hb
  rcases replace_outcome s catalog { s.policy with bindings := kept } bound hfitQ htokQ with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · exact Or.inl ⟨next, hlt, hnext, hval, by rw [heq]; exact hres⟩
  · exact Or.inr (Or.inl ⟨e, herr, by rw [heq]; exact hres⟩)
  · exact Or.inr (Or.inr ⟨hmax, hval, by rw [heq]; exact hres⟩)

theorem remove_assignment_preserves_invariant (s : store.Store) (catalog : descriptor.Catalog) (recipient : store.Recipient) (scope : name.Name)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms)
    (hinv : Invariant catalog s.mode s) :
    ∃ r t, store.Store.remove_assignment s catalog recipient scope = .ok (r, t) ∧ t.mode = s.mode ∧
      Invariant catalog s.mode t ∧ s.revision.val ≤ t.revision.val := by
  rcases remove_assignment_outcome s catalog (recipient : store.Recipient) (scope : name.Name) bound hfit htok with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · refine ⟨.Ok next, { s with policy := { s.policy with bindings := kept }, revision := next }, hres, rfl, ?_, ?_⟩
    · exact ⟨rfl, capacity_of_valid hval, revision_bound_always _, hval⟩
    · rw [hnext]; omega
  · exact ⟨.Err e, s, hres, rfl, hinv, Nat.le_refl _⟩
  · exact ⟨.Err .Capacity, s, hres, rfl, hinv, Nat.le_refl _⟩

theorem remove_assignment_total (s : store.Store) (catalog : descriptor.Catalog) (recipient : store.Recipient) (scope : name.Name)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) :
    ∃ r t, store.Store.remove_assignment s catalog recipient scope = .ok (r, t) := by
  rcases remove_assignment_outcome s catalog (recipient : store.Recipient) (scope : name.Name) bound hfit htok with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, _, _, _, hres⟩ | ⟨e, _, hres⟩ | ⟨_, _, hres⟩
  · exact ⟨.Ok next, _, hres⟩
  · exact ⟨.Err e, s, hres⟩
  · exact ⟨.Err .Capacity, s, hres⟩

theorem remove_membership_outcome (s : store.Store) (catalog : descriptor.Catalog) (group : name.Text) (subject : name.Text)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) :
    ∃ kept, Filtered (keepMembership group subject) s.policy.memberships.val kept.val ∧
      ((∃ next, s.revision.val < 18446744073709551615 ∧ next.val = s.revision.val + 1 ∧
          policy.expand.validate catalog { s.policy with memberships := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.remove_membership s catalog group subject =
            .ok (.Ok next, { s with policy := { s.policy with memberships := kept }, revision := next })) ∨
       (∃ e, policy.expand.validate catalog { s.policy with memberships := kept } s.mode = .ok (.Err e) ∧
          store.Store.remove_membership s catalog group subject = .ok (.Err e, s)) ∨
       (s.revision = core.num.U64.MAX ∧
          policy.expand.validate catalog { s.policy with memberships := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.remove_membership s catalog group subject = .ok (.Err .Capacity, s))) := by
  obtain ⟨kept, hfilt, heq⟩ := remove_membership_eq_replace s catalog group subject
  refine ⟨kept, hfilt, ?_⟩
  have hfitQ : ∀ a ∈ ({ s.policy with memberships := kept } : store.Policy).bindings.val, ScopeFit a := by intro a ha; exact hfit a ha
  have htokQ : ∀ b ∈ ({ s.policy with memberships := kept } : store.Policy).boundaries.val, TokensFit b.level.atoms := by intro b hb; exact htok b hb
  rcases replace_outcome s catalog { s.policy with memberships := kept } bound hfitQ htokQ with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · exact Or.inl ⟨next, hlt, hnext, hval, by rw [heq]; exact hres⟩
  · exact Or.inr (Or.inl ⟨e, herr, by rw [heq]; exact hres⟩)
  · exact Or.inr (Or.inr ⟨hmax, hval, by rw [heq]; exact hres⟩)

theorem remove_membership_preserves_invariant (s : store.Store) (catalog : descriptor.Catalog) (group : name.Text) (subject : name.Text)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms)
    (hinv : Invariant catalog s.mode s) :
    ∃ r t, store.Store.remove_membership s catalog group subject = .ok (r, t) ∧ t.mode = s.mode ∧
      Invariant catalog s.mode t ∧ s.revision.val ≤ t.revision.val := by
  rcases remove_membership_outcome s catalog (group : name.Text) (subject : name.Text) bound hfit htok with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · refine ⟨.Ok next, { s with policy := { s.policy with memberships := kept }, revision := next }, hres, rfl, ?_, ?_⟩
    · exact ⟨rfl, capacity_of_valid hval, revision_bound_always _, hval⟩
    · rw [hnext]; omega
  · exact ⟨.Err e, s, hres, rfl, hinv, Nat.le_refl _⟩
  · exact ⟨.Err .Capacity, s, hres, rfl, hinv, Nat.le_refl _⟩

theorem remove_membership_total (s : store.Store) (catalog : descriptor.Catalog) (group : name.Text) (subject : name.Text)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) :
    ∃ r t, store.Store.remove_membership s catalog group subject = .ok (r, t) := by
  rcases remove_membership_outcome s catalog (group : name.Text) (subject : name.Text) bound hfit htok with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, _, _, _, hres⟩ | ⟨e, _, hres⟩ | ⟨_, _, hres⟩
  · exact ⟨.Ok next, _, hres⟩
  · exact ⟨.Err e, s, hres⟩
  · exact ⟨.Err .Capacity, s, hres⟩

theorem add_assignment_outcome (s : store.Store) (catalog : descriptor.Catalog) (assignment : store.Assignment)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.bindings.val.length + 1 < UScalarTy.Usize.size) (hnew : ScopeFit assignment) :
    ∃ kept, kept.val = s.policy.bindings.val ++ [assignment] ∧
      ((∃ next, s.revision.val < 18446744073709551615 ∧ next.val = s.revision.val + 1 ∧
          policy.expand.validate catalog { s.policy with bindings := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.add_assignment s catalog assignment =
            .ok (.Ok next, { s with policy := { s.policy with bindings := kept }, revision := next })) ∨
       (∃ e, policy.expand.validate catalog { s.policy with bindings := kept } s.mode = .ok (.Err e) ∧
          store.Store.add_assignment s catalog assignment = .ok (.Err e, s)) ∨
       (s.revision = core.num.U64.MAX ∧
          policy.expand.validate catalog { s.policy with bindings := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.add_assignment s catalog assignment = .ok (.Err .Capacity, s))) := by
  obtain ⟨kept, hkept, heq⟩ := add_assignment_eq_replace s catalog assignment hslot
  refine ⟨kept, hkept, ?_⟩
  have hfitQ : ∀ a ∈ ({ s.policy with bindings := kept } : store.Policy).bindings.val, ScopeFit a := by intro a ha; change a ∈ kept.val at ha; rw [hkept] at ha; exact forall_append hfit hnew a ha
  have htokQ : ∀ b ∈ ({ s.policy with bindings := kept } : store.Policy).boundaries.val, TokensFit b.level.atoms := by intro b hb; exact htok b hb
  rcases replace_outcome s catalog { s.policy with bindings := kept } bound hfitQ htokQ with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · exact Or.inl ⟨next, hlt, hnext, hval, by rw [heq]; exact hres⟩
  · exact Or.inr (Or.inl ⟨e, herr, by rw [heq]; exact hres⟩)
  · exact Or.inr (Or.inr ⟨hmax, hval, by rw [heq]; exact hres⟩)

theorem add_assignment_preserves_invariant (s : store.Store) (catalog : descriptor.Catalog) (assignment : store.Assignment)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.bindings.val.length + 1 < UScalarTy.Usize.size) (hnew : ScopeFit assignment)
    (hinv : Invariant catalog s.mode s) :
    ∃ r t, store.Store.add_assignment s catalog assignment = .ok (r, t) ∧ t.mode = s.mode ∧
      Invariant catalog s.mode t ∧ s.revision.val ≤ t.revision.val := by
  rcases add_assignment_outcome s catalog (assignment : store.Assignment) bound hfit htok (hslot : s.policy.bindings.val.length + 1 < UScalarTy.Usize.size) (hnew : ScopeFit assignment) with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · refine ⟨.Ok next, { s with policy := { s.policy with bindings := kept }, revision := next }, hres, rfl, ?_, ?_⟩
    · exact ⟨rfl, capacity_of_valid hval, revision_bound_always _, hval⟩
    · rw [hnext]; omega
  · exact ⟨.Err e, s, hres, rfl, hinv, Nat.le_refl _⟩
  · exact ⟨.Err .Capacity, s, hres, rfl, hinv, Nat.le_refl _⟩

theorem add_assignment_total (s : store.Store) (catalog : descriptor.Catalog) (assignment : store.Assignment)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.bindings.val.length + 1 < UScalarTy.Usize.size) (hnew : ScopeFit assignment) :
    ∃ r t, store.Store.add_assignment s catalog assignment = .ok (r, t) := by
  rcases add_assignment_outcome s catalog (assignment : store.Assignment) bound hfit htok (hslot : s.policy.bindings.val.length + 1 < UScalarTy.Usize.size) (hnew : ScopeFit assignment) with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, _, _, _, hres⟩ | ⟨e, _, hres⟩ | ⟨_, _, hres⟩
  · exact ⟨.Ok next, _, hres⟩
  · exact ⟨.Err e, s, hres⟩
  · exact ⟨.Err .Capacity, s, hres⟩

theorem add_membership_outcome (s : store.Store) (catalog : descriptor.Catalog) (membership : store.Membership)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.memberships.val.length + 1 < UScalarTy.Usize.size) :
    ∃ kept, kept.val = s.policy.memberships.val ++ [membership] ∧
      ((∃ next, s.revision.val < 18446744073709551615 ∧ next.val = s.revision.val + 1 ∧
          policy.expand.validate catalog { s.policy with memberships := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.add_membership s catalog membership =
            .ok (.Ok next, { s with policy := { s.policy with memberships := kept }, revision := next })) ∨
       (∃ e, policy.expand.validate catalog { s.policy with memberships := kept } s.mode = .ok (.Err e) ∧
          store.Store.add_membership s catalog membership = .ok (.Err e, s)) ∨
       (s.revision = core.num.U64.MAX ∧
          policy.expand.validate catalog { s.policy with memberships := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.add_membership s catalog membership = .ok (.Err .Capacity, s))) := by
  obtain ⟨kept, hkept, heq⟩ := add_membership_eq_replace s catalog membership hslot
  refine ⟨kept, hkept, ?_⟩
  have hfitQ : ∀ a ∈ ({ s.policy with memberships := kept } : store.Policy).bindings.val, ScopeFit a := by intro a ha; exact hfit a ha
  have htokQ : ∀ b ∈ ({ s.policy with memberships := kept } : store.Policy).boundaries.val, TokensFit b.level.atoms := by intro b hb; exact htok b hb
  rcases replace_outcome s catalog { s.policy with memberships := kept } bound hfitQ htokQ with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · exact Or.inl ⟨next, hlt, hnext, hval, by rw [heq]; exact hres⟩
  · exact Or.inr (Or.inl ⟨e, herr, by rw [heq]; exact hres⟩)
  · exact Or.inr (Or.inr ⟨hmax, hval, by rw [heq]; exact hres⟩)

theorem add_membership_preserves_invariant (s : store.Store) (catalog : descriptor.Catalog) (membership : store.Membership)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.memberships.val.length + 1 < UScalarTy.Usize.size)
    (hinv : Invariant catalog s.mode s) :
    ∃ r t, store.Store.add_membership s catalog membership = .ok (r, t) ∧ t.mode = s.mode ∧
      Invariant catalog s.mode t ∧ s.revision.val ≤ t.revision.val := by
  rcases add_membership_outcome s catalog (membership : store.Membership) bound hfit htok (hslot : s.policy.memberships.val.length + 1 < UScalarTy.Usize.size) with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · refine ⟨.Ok next, { s with policy := { s.policy with memberships := kept }, revision := next }, hres, rfl, ?_, ?_⟩
    · exact ⟨rfl, capacity_of_valid hval, revision_bound_always _, hval⟩
    · rw [hnext]; omega
  · exact ⟨.Err e, s, hres, rfl, hinv, Nat.le_refl _⟩
  · exact ⟨.Err .Capacity, s, hres, rfl, hinv, Nat.le_refl _⟩

theorem add_membership_total (s : store.Store) (catalog : descriptor.Catalog) (membership : store.Membership)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.memberships.val.length + 1 < UScalarTy.Usize.size) :
    ∃ r t, store.Store.add_membership s catalog membership = .ok (r, t) := by
  rcases add_membership_outcome s catalog (membership : store.Membership) bound hfit htok (hslot : s.policy.memberships.val.length + 1 < UScalarTy.Usize.size) with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, _, _, _, hres⟩ | ⟨e, _, hres⟩ | ⟨_, _, hres⟩
  · exact ⟨.Ok next, _, hres⟩
  · exact ⟨.Err e, s, hres⟩
  · exact ⟨.Err .Capacity, s, hres⟩

theorem add_ceiling_outcome (s : store.Store) (catalog : descriptor.Catalog) (ceiling : policy.ScopedCeiling)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.ceilings.val.length + 1 < UScalarTy.Usize.size) :
    ∃ kept, kept.val = s.policy.ceilings.val ++ [ceiling] ∧
      ((∃ next, s.revision.val < 18446744073709551615 ∧ next.val = s.revision.val + 1 ∧
          policy.expand.validate catalog { s.policy with ceilings := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.add_ceiling s catalog ceiling =
            .ok (.Ok next, { s with policy := { s.policy with ceilings := kept }, revision := next })) ∨
       (∃ e, policy.expand.validate catalog { s.policy with ceilings := kept } s.mode = .ok (.Err e) ∧
          store.Store.add_ceiling s catalog ceiling = .ok (.Err e, s)) ∨
       (s.revision = core.num.U64.MAX ∧
          policy.expand.validate catalog { s.policy with ceilings := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.add_ceiling s catalog ceiling = .ok (.Err .Capacity, s))) := by
  obtain ⟨kept, hkept, heq⟩ := add_ceiling_eq_replace s catalog ceiling hslot
  refine ⟨kept, hkept, ?_⟩
  have hfitQ : ∀ a ∈ ({ s.policy with ceilings := kept } : store.Policy).bindings.val, ScopeFit a := by intro a ha; exact hfit a ha
  have htokQ : ∀ b ∈ ({ s.policy with ceilings := kept } : store.Policy).boundaries.val, TokensFit b.level.atoms := by intro b hb; exact htok b hb
  rcases replace_outcome s catalog { s.policy with ceilings := kept } bound hfitQ htokQ with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · exact Or.inl ⟨next, hlt, hnext, hval, by rw [heq]; exact hres⟩
  · exact Or.inr (Or.inl ⟨e, herr, by rw [heq]; exact hres⟩)
  · exact Or.inr (Or.inr ⟨hmax, hval, by rw [heq]; exact hres⟩)

theorem add_ceiling_preserves_invariant (s : store.Store) (catalog : descriptor.Catalog) (ceiling : policy.ScopedCeiling)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.ceilings.val.length + 1 < UScalarTy.Usize.size)
    (hinv : Invariant catalog s.mode s) :
    ∃ r t, store.Store.add_ceiling s catalog ceiling = .ok (r, t) ∧ t.mode = s.mode ∧
      Invariant catalog s.mode t ∧ s.revision.val ≤ t.revision.val := by
  rcases add_ceiling_outcome s catalog (ceiling : policy.ScopedCeiling) bound hfit htok (hslot : s.policy.ceilings.val.length + 1 < UScalarTy.Usize.size) with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · refine ⟨.Ok next, { s with policy := { s.policy with ceilings := kept }, revision := next }, hres, rfl, ?_, ?_⟩
    · exact ⟨rfl, capacity_of_valid hval, revision_bound_always _, hval⟩
    · rw [hnext]; omega
  · exact ⟨.Err e, s, hres, rfl, hinv, Nat.le_refl _⟩
  · exact ⟨.Err .Capacity, s, hres, rfl, hinv, Nat.le_refl _⟩

theorem add_ceiling_total (s : store.Store) (catalog : descriptor.Catalog) (ceiling : policy.ScopedCeiling)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.ceilings.val.length + 1 < UScalarTy.Usize.size) :
    ∃ r t, store.Store.add_ceiling s catalog ceiling = .ok (r, t) := by
  rcases add_ceiling_outcome s catalog (ceiling : policy.ScopedCeiling) bound hfit htok (hslot : s.policy.ceilings.val.length + 1 < UScalarTy.Usize.size) with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, _, _, _, hres⟩ | ⟨e, _, hres⟩ | ⟨_, _, hres⟩
  · exact ⟨.Ok next, _, hres⟩
  · exact ⟨.Err e, s, hres⟩
  · exact ⟨.Err .Capacity, s, hres⟩

theorem add_boundary_outcome (s : store.Store) (catalog : descriptor.Catalog) (boundary : store.Boundary)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.boundaries.val.length + 1 < UScalarTy.Usize.size) (hnewTok : TokensFit boundary.level.atoms) :
    ∃ kept, kept.val = s.policy.boundaries.val ++ [boundary] ∧
      ((∃ next, s.revision.val < 18446744073709551615 ∧ next.val = s.revision.val + 1 ∧
          policy.expand.validate catalog { s.policy with boundaries := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.add_boundary s catalog boundary =
            .ok (.Ok next, { s with policy := { s.policy with boundaries := kept }, revision := next })) ∨
       (∃ e, policy.expand.validate catalog { s.policy with boundaries := kept } s.mode = .ok (.Err e) ∧
          store.Store.add_boundary s catalog boundary = .ok (.Err e, s)) ∨
       (s.revision = core.num.U64.MAX ∧
          policy.expand.validate catalog { s.policy with boundaries := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.add_boundary s catalog boundary = .ok (.Err .Capacity, s))) := by
  obtain ⟨kept, hkept, heq⟩ := add_boundary_eq_replace s catalog boundary hslot
  refine ⟨kept, hkept, ?_⟩
  have hfitQ : ∀ a ∈ ({ s.policy with boundaries := kept } : store.Policy).bindings.val, ScopeFit a := by intro a ha; exact hfit a ha
  have htokQ : ∀ b ∈ ({ s.policy with boundaries := kept } : store.Policy).boundaries.val, TokensFit b.level.atoms := by intro b hb; change b ∈ kept.val at hb; rw [hkept] at hb; exact forall_append htok hnewTok b hb
  rcases replace_outcome s catalog { s.policy with boundaries := kept } bound hfitQ htokQ with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · exact Or.inl ⟨next, hlt, hnext, hval, by rw [heq]; exact hres⟩
  · exact Or.inr (Or.inl ⟨e, herr, by rw [heq]; exact hres⟩)
  · exact Or.inr (Or.inr ⟨hmax, hval, by rw [heq]; exact hres⟩)

theorem add_boundary_preserves_invariant (s : store.Store) (catalog : descriptor.Catalog) (boundary : store.Boundary)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.boundaries.val.length + 1 < UScalarTy.Usize.size) (hnewTok : TokensFit boundary.level.atoms)
    (hinv : Invariant catalog s.mode s) :
    ∃ r t, store.Store.add_boundary s catalog boundary = .ok (r, t) ∧ t.mode = s.mode ∧
      Invariant catalog s.mode t ∧ s.revision.val ≤ t.revision.val := by
  rcases add_boundary_outcome s catalog (boundary : store.Boundary) bound hfit htok (hslot : s.policy.boundaries.val.length + 1 < UScalarTy.Usize.size) (hnewTok : TokensFit boundary.level.atoms) with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · refine ⟨.Ok next, { s with policy := { s.policy with boundaries := kept }, revision := next }, hres, rfl, ?_, ?_⟩
    · exact ⟨rfl, capacity_of_valid hval, revision_bound_always _, hval⟩
    · rw [hnext]; omega
  · exact ⟨.Err e, s, hres, rfl, hinv, Nat.le_refl _⟩
  · exact ⟨.Err .Capacity, s, hres, rfl, hinv, Nat.le_refl _⟩

theorem add_boundary_total (s : store.Store) (catalog : descriptor.Catalog) (boundary : store.Boundary)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.boundaries.val.length + 1 < UScalarTy.Usize.size) (hnewTok : TokensFit boundary.level.atoms) :
    ∃ r t, store.Store.add_boundary s catalog boundary = .ok (r, t) := by
  rcases add_boundary_outcome s catalog (boundary : store.Boundary) bound hfit htok (hslot : s.policy.boundaries.val.length + 1 < UScalarTy.Usize.size) (hnewTok : TokensFit boundary.level.atoms) with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, _, _, _, hres⟩ | ⟨e, _, hres⟩ | ⟨_, _, hres⟩
  · exact ⟨.Ok next, _, hres⟩
  · exact ⟨.Err e, s, hres⟩
  · exact ⟨.Err .Capacity, s, hres⟩

theorem upsert_role_outcome (s : store.Store) (catalog : descriptor.Catalog) (role : store.Role)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.roles.val.length + 1 < UScalarTy.Usize.size) :
    ∃ kept, Upserted role s.policy.roles.val kept.val ∧
      ((∃ next, s.revision.val < 18446744073709551615 ∧ next.val = s.revision.val + 1 ∧
          policy.expand.validate catalog { s.policy with roles := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.upsert_role s catalog role =
            .ok (.Ok next, { s with policy := { s.policy with roles := kept }, revision := next })) ∨
       (∃ e, policy.expand.validate catalog { s.policy with roles := kept } s.mode = .ok (.Err e) ∧
          store.Store.upsert_role s catalog role = .ok (.Err e, s)) ∨
       (s.revision = core.num.U64.MAX ∧
          policy.expand.validate catalog { s.policy with roles := kept } s.mode = .ok (.Ok ()) ∧
          store.Store.upsert_role s catalog role = .ok (.Err .Capacity, s))) := by
  obtain ⟨kept, hups, heq⟩ := upsert_role_eq_replace s catalog role hslot
  refine ⟨kept, hups, ?_⟩
  have hfitQ : ∀ a ∈ ({ s.policy with roles := kept } : store.Policy).bindings.val, ScopeFit a := by intro a ha; exact hfit a ha
  have htokQ : ∀ b ∈ ({ s.policy with roles := kept } : store.Policy).boundaries.val, TokensFit b.level.atoms := by intro b hb; exact htok b hb
  rcases replace_outcome s catalog { s.policy with roles := kept } bound hfitQ htokQ with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · exact Or.inl ⟨next, hlt, hnext, hval, by rw [heq]; exact hres⟩
  · exact Or.inr (Or.inl ⟨e, herr, by rw [heq]; exact hres⟩)
  · exact Or.inr (Or.inr ⟨hmax, hval, by rw [heq]; exact hres⟩)

theorem upsert_role_preserves_invariant (s : store.Store) (catalog : descriptor.Catalog) (role : store.Role)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.roles.val.length + 1 < UScalarTy.Usize.size)
    (hinv : Invariant catalog s.mode s) :
    ∃ r t, store.Store.upsert_role s catalog role = .ok (r, t) ∧ t.mode = s.mode ∧
      Invariant catalog s.mode t ∧ s.revision.val ≤ t.revision.val := by
  rcases upsert_role_outcome s catalog (role : store.Role) bound hfit htok (hslot : s.policy.roles.val.length + 1 < UScalarTy.Usize.size) with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, hlt, hnext, hval, hres⟩ | ⟨e, herr, hres⟩ | ⟨hmax, hval, hres⟩
  · refine ⟨.Ok next, { s with policy := { s.policy with roles := kept }, revision := next }, hres, rfl, ?_, ?_⟩
    · exact ⟨rfl, capacity_of_valid hval, revision_bound_always _, hval⟩
    · rw [hnext]; omega
  · exact ⟨.Err e, s, hres, rfl, hinv, Nat.le_refl _⟩
  · exact ⟨.Err .Capacity, s, hres, rfl, hinv, Nat.le_refl _⟩

theorem upsert_role_total (s : store.Store) (catalog : descriptor.Catalog) (role : store.Role)
    (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) (hslot : s.policy.roles.val.length + 1 < UScalarTy.Usize.size) :
    ∃ r t, store.Store.upsert_role s catalog role = .ok (r, t) := by
  rcases upsert_role_outcome s catalog (role : store.Role) bound hfit htok (hslot : s.policy.roles.val.length + 1 < UScalarTy.Usize.size) with
    ⟨kept, _, hcases⟩
  rcases hcases with
    ⟨next, _, _, _, hres⟩ | ⟨e, _, hres⟩ | ⟨_, _, hres⟩
  · exact ⟨.Ok next, _, hres⟩
  · exact ⟨.Err e, s, hres⟩
  · exact ⟨.Err .Capacity, s, hres⟩

theorem validate_total (catalog : descriptor.Catalog) (bound : Authoring.ServiceBound catalog)
    (p : store.Policy) (mode : context.Projection)
    (hfit : ∀ a ∈ p.bindings.val, a.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size)
    (htok : ∀ boundary ∈ p.boundaries.val, TokensFit boundary.level.atoms) :
    ∃ r, policy.expand.validate catalog p mode = .ok r :=
  validate_ok catalog bound p mode hfit htok

theorem replace_total (s : store.Store) (c : descriptor.Catalog) (proposed : store.Policy)
    (bound : Authoring.ServiceBound c)
    (hfit : ∀ a ∈ proposed.bindings.val,
      a.grant.scope.segments.val.length + 1 < UScalarTy.Usize.size)
    (htok : ∀ boundary ∈ proposed.boundaries.val, TokensFit boundary.level.atoms) :
    ∃ r t, store.Store.replace s c proposed = .ok (r, t) := by
  rcases replace_outcome s c proposed bound hfit htok with
    ⟨next, _, _, _, hres⟩ | ⟨e, _, hres⟩ | ⟨_, _, hres⟩
  · exact ⟨.Ok next, _, hres⟩
  · exact ⟨.Err e, s, hres⟩
  · exact ⟨.Err .Capacity, s, hres⟩

theorem upsert_role_match_eq_replace (s : store.Store) (catalog : descriptor.Catalog)
    (role : store.Role)
    (hmatch : ∃ r ∈ s.policy.roles.val, r.name = role.name) :
    ∃ kept, Upserted role s.policy.roles.val kept.val ∧
      store.Store.upsert_role s catalog role =
        store.Store.replace s catalog { s.policy with roles := kept } := by
  obtain ⟨outRoles, outRep, hloop, hpref⟩ := upsert_role_loop_spec s.policy role
  have hclone := policy_clone_eq s.policy
  cases outRep with
  | true =>
    refine ⟨outRoles, hpref.to_upserted, ?_⟩
    simp [store.Store.upsert_role, hclone, hloop]
  | false =>
    simp only [UpsertPrefix] at hpref
    obtain ⟨fresh, _⟩ := hpref
    obtain ⟨r, hmem, hsame⟩ := hmatch
    exact (fresh r hmem hsame).elim


theorem sameRecipientBool_eq_true_iff (a b : store.Recipient) :
    sameRecipientBool a b = true ↔ SameRecipient a b := by
  cases a <;> cases b <;> simp [sameRecipientBool, SameRecipient]

theorem keepMembership_true_iff (group subject : name.Text) (m : store.Membership) :
    keepMembership group subject m = true ↔
      ¬ (m.group = group ∧ m.subject = subject) := by
  by_cases hg : m.group = group <;> by_cases hs : m.subject = subject <;>
    simp [keepMembership, hg, hs]

theorem keepAssignment_true_iff (recipient : store.Recipient) (scope : name.Name)
    (a : store.Assignment) :
    keepAssignment recipient scope a = true ↔
      ¬ (SameRecipient a.recipient recipient ∧
        a.grant.scope.segments.val = scope.segments.val) := by
  by_cases hsame : SameRecipient a.recipient recipient
  · have hb : sameRecipientBool a.recipient recipient = true :=
      (sameRecipientBool_eq_true_iff _ _).mpr hsame
    by_cases hs : a.grant.scope.segments.val = scope.segments.val <;>
      simp [keepAssignment, hb, hsame, hs]
  · have hb : sameRecipientBool a.recipient recipient = false := by
      cases h : sameRecipientBool a.recipient recipient with
      | false => rfl
      | true => exact (hsame ((sameRecipientBool_eq_true_iff _ _).mp h)).elim
    simp [keepAssignment, hb, hsame]

theorem name_eq_segments_iff (a b : name.Name) :
    a = b ↔ a.segments.val = b.segments.val := by
  constructor
  · intro h
    rw [h]
  · intro h
    cases a with
    | mk sa =>
      cases b with
      | mk sb =>
        exact congrArg name.Name.mk (Slice.val_inj h)


theorem add_assignment_complete (s : store.Store) (catalog : descriptor.Catalog)
    (assignment : store.Assignment) (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms)
    (hnew : ScopeFit assignment) :
    (∃ r t, store.Store.add_assignment s catalog assignment = .ok (r, t)) ∨
      store.Store.add_assignment s catalog assignment = .fail .maximumSizeExceeded := by
  by_cases hslot : s.policy.bindings.val.length + 1 < UScalarTy.Usize.size
  · exact Or.inl (add_assignment_total s catalog assignment bound hfit htok hslot hnew)
  · exact Or.inr (add_assignment_push_fail s catalog assignment hslot)

theorem add_membership_complete (s : store.Store) (catalog : descriptor.Catalog)
    (membership : store.Membership) (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) :
    (∃ r t, store.Store.add_membership s catalog membership = .ok (r, t)) ∨
      store.Store.add_membership s catalog membership = .fail .maximumSizeExceeded := by
  by_cases hslot : s.policy.memberships.val.length + 1 < UScalarTy.Usize.size
  · exact Or.inl (add_membership_total s catalog membership bound hfit htok hslot)
  · exact Or.inr (add_membership_push_fail s catalog membership hslot)

theorem add_ceiling_complete (s : store.Store) (catalog : descriptor.Catalog)
    (ceiling : policy.ScopedCeiling) (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) :
    (∃ r t, store.Store.add_ceiling s catalog ceiling = .ok (r, t)) ∨
      store.Store.add_ceiling s catalog ceiling = .fail .maximumSizeExceeded := by
  by_cases hslot : s.policy.ceilings.val.length + 1 < UScalarTy.Usize.size
  · exact Or.inl (add_ceiling_total s catalog ceiling bound hfit htok hslot)
  · exact Or.inr (add_ceiling_push_fail s catalog ceiling hslot)

theorem add_boundary_complete (s : store.Store) (catalog : descriptor.Catalog)
    (boundary : store.Boundary) (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ b ∈ s.policy.boundaries.val, TokensFit b.level.atoms)
    (hnewTok : TokensFit boundary.level.atoms) :
    (∃ r t, store.Store.add_boundary s catalog boundary = .ok (r, t)) ∨
      store.Store.add_boundary s catalog boundary = .fail .maximumSizeExceeded := by
  by_cases hslot : s.policy.boundaries.val.length + 1 < UScalarTy.Usize.size
  · exact Or.inl (add_boundary_total s catalog boundary bound hfit htok hslot hnewTok)
  · exact Or.inr (add_boundary_push_fail s catalog boundary hslot)

theorem upsert_role_complete (s : store.Store) (catalog : descriptor.Catalog)
    (role : store.Role) (bound : Authoring.ServiceBound catalog)
    (hfit : ∀ a ∈ s.policy.bindings.val, ScopeFit a)
    (htok : ∀ boundary ∈ s.policy.boundaries.val, TokensFit boundary.level.atoms) :
    (∃ r t, store.Store.upsert_role s catalog role = .ok (r, t)) ∨
      store.Store.upsert_role s catalog role = .fail .maximumSizeExceeded := by
  by_cases hslot : s.policy.roles.val.length + 1 < UScalarTy.Usize.size
  · exact Or.inl (upsert_role_total s catalog role bound hfit htok hslot)
  · by_cases hmatch : ∃ r ∈ s.policy.roles.val, r.name = role.name
    · obtain ⟨kept, _, heq⟩ :=
        upsert_role_match_eq_replace s catalog role hmatch
      obtain ⟨r, t, hres⟩ :=
        replace_total s catalog { s.policy with roles := kept } bound hfit htok
      exact Or.inl ⟨r, t, by rw [heq]; exact hres⟩
    · apply Or.inr
      apply upsert_role_push_fail s catalog role
      · intro r hr hsame
        exact hmatch ⟨r, hr, hsame⟩
      · exact hslot

end AuthzProof.StoreComplete
