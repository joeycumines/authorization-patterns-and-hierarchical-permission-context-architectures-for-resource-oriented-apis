module
public import AuthzProof.FromDescriptors
public import AuthzProof.CatalogFacts
public import AuthzProof.DescriptorMembership
public import AuthzProof.PlanPairs

/-! §3.7. What a role selects in a catalog, and what a release changes for the
    roles in use. Each list is stated by which entries of its source it keeps. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
open AuthzProof.Expansion (Checked)
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Evolution
open SchemaRules Authoring FromDescriptors Gives
open AuthzProof.Selectors (Selects)
open policy.evolution

/-- `ys` holds, in order, what `R` gives for the entries of `xs`. An entry for
    which `R` gives nothing is left out. -/
inductive Kept {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Kept R [] []
  | keep {x y xs ys} : R x y → Kept R xs ys → Kept R (x :: xs) (y :: ys)
  | skip {x xs ys} : (∀ y, ¬ R x y) → Kept R xs ys → Kept R (x :: xs) ys

theorem Kept.unique {α β : Type} {R : α → β → Prop} (one : ∀ {x a b}, R x a → R x b → a = b) {xs ys zs} (h : Kept R xs ys) (k : Kept R xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases k; rfl
  | keep r _ ih => cases k with
    | keep r' k => rw [one r r', ih k]
    | skip no => exact (no _ r).elim
  | skip no _ ih => cases k with
    | keep r => exact (no _ r).elim
    | skip _ k => exact ih k

theorem Kept.length {α β : Type} {R : α → β → Prop} {xs ys} (h : Kept R xs ys) : ys.length ≤ xs.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | keep _ _ ih => simp; omega
  | skip _ _ ih => simp; omega

/-- An entry is in the result exactly when some source entry gives it. -/
theorem Kept.mem {α β : Type} {R : α → β → Prop} (one : ∀ {x a b}, R x a → R x b → a = b) {xs ys} (h : Kept R xs ys) (y : β) : y ∈ ys ↔ ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp
  | @keep x z _ _ r _ ih =>
    simp only [List.mem_cons, ih, exists_eq_or_imp]
    exact or_congr ⟨fun e => e ▸ r, fun r' => one r' r⟩ Iff.rfl
  | skip no _ ih => simp only [ih, List.mem_cons, exists_eq_or_imp, no, false_or]

theorem Kept.plain {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {n : Nat} {ys}, Kept (fun p : α × Nat => R p.1) (xs.zipIdx n) ys → Kept R xs ys
  | [], _, _, h => by cases h; exact .nil
  | _ :: xs, _, _, h => by
    rw [List.zipIdx_cons] at h
    cases h with
    | keep r h => exact .keep r h.plain
    | skip no h => exact .skip no h.plain

theorem Kept.all {α β : Type} {R : α → β → Prop} {xs ys} (h : Kept R xs ys) (some_ : ∀ x ∈ xs, ∃ y, R x y) : List.Forall₂ R xs ys := by
  induction h with
  | nil => exact .nil
  | keep r _ ih => exact .cons r (ih fun x m => some_ x (by simp [m]))
  | skip no _ _ => obtain ⟨y, r⟩ := some_ _ (List.mem_cons_self ..); exact (no y r).elim

/-- A loop that visits every entry with its position and keeps some of them.
    `St` ties the loop state to the position and the results so far. -/
theorem keeps {α β σ : Type} {R : α × Nat → β → Prop} {body : Iter α × σ → Result (ControlFlow (Iter α × σ) (alloc.vec.Vec β))}
    (St : Nat → List β → σ → Prop)
    (stop : ∀ {i ys s}, St i ys s → ∃ out, body (⟨[]⟩, s) = .ok (.done out) ∧ out.val = ys)
    (step : ∀ {i ys s x} xs, St i ys s → i + 1 < UScalarTy.Usize.size → ys.length ≤ i → ∃ s', body (⟨x :: xs⟩, s) = .ok (.cont (⟨xs⟩, s')) ∧
      ((∃ y, R (x, i) y ∧ St (i + 1) (ys ++ [y]) s') ∨ (∀ y, ¬ R (x, i) y) ∧ St (i + 1) ys s')) :
    ∀ xs i ys s, St i ys s → i + xs.length < UScalarTy.Usize.size → ys.length ≤ i →
      ∃ n out more, n ≤ xs.length + 1 ∧ Runs body (⟨xs⟩, s) n (.ok out) ∧ out.val = ys ++ more ∧ Kept R (xs.zipIdx i) more := by
  intro xs
  induction xs with
  | nil =>
    intro i ys s h _ _
    obtain ⟨out, e, same⟩ := stop h
    exact ⟨1, out, [], Nat.le_refl _, .done e, by simpa using same, .nil⟩
  | cons x xs ih =>
    intro i ys s h room few
    simp only [List.length_cons] at room
    obtain ⟨s', e, next⟩ := step xs h (by omega) few
    rw [List.zipIdx_cons]
    rcases next with ⟨y, r, h⟩ | ⟨no, h⟩
    · obtain ⟨n, out, more, le, run, same, kept⟩ := ih _ _ _ h (by omega) (by simp; omega)
      exact ⟨n + 1, out, y :: more, by simp; omega, .cont e run, by simpa using same, .keep r kept⟩
    · obtain ⟨n, out, more, le, run, same, kept⟩ := ih _ _ _ h (by omega) (by omega)
      exact ⟨n + 1, out, more, by simp; omega, .cont e run, same, .skip no kept⟩

theorem grown {β : Type} (v : alloc.vec.Vec β) (x : β) (room : v.val.length + 1 < UScalarTy.Usize.size) : ∃ t, alloc.vec.Vec.push v x = .ok t ∧ t.val = v.val ++ [x] :=
  ⟨_, alloc.vec.Vec.push_of_lt v x room, rfl⟩

/-! ## The keys of a role -/

/-- A deployed role is read only when it selects something and every entry
    names a known type and a well-spelled operation. -/
def Usable (c : descriptor.Catalog) (role : policy.document.Role) : Prop := SelectorMeaning c role.selectors false (.Ok ())

/-- The keys that `role` permits in `c`, in the catalog's order. -/
def RoleKeys (c : descriptor.Catalog) (role : policy.document.Role) (keys : List Str) : Prop :=
  (Usable c role → Kept (fun k id => (∃ s ∈ role.selectors.val, Selects s k.permission .Permit) ∧ id = k.permission.key) c.keys.val keys) ∧
  (¬ Usable c role → keys = [])

theorem RoleKeys.unique {c role a b} (h : RoleKeys c role a) (k : RoleKeys c role b) : a = b := by
  by_cases u : Usable c role
  · exact (h.1 u).unique (fun h k => h.2.trans k.2.symm) (k.1 u)
  · exact (h.2 u).trans (k.2 u).symm

theorem role_keys (c : descriptor.Catalog) (bound : ServiceBound c) (role : policy.document.Role) :
    ∃ out, Catalog.role_keys c role = .ok out ∧ RoleKeys c role out.val := by
  obtain ⟨r, run, meaning⟩ := selectors_total c bound role.selectors false
  unfold Catalog.role_keys
  simp only [alloc.vec.Vec.deref_eq, run, bind_ok]
  cases r with
  | Err e =>
    refine ⟨_, rfl, fun u => ?_, fun _ => rfl⟩
    have := (selectors_iff c bound role.selectors false _).mpr u
    rw [run] at this; cases this
  | Ok _ =>
    obtain ⟨n, out, more, le, run, same, kept⟩ := keeps (body := fun p => Catalog.role_keys_loop.body role.selectors p.1 p.2)
      (R := fun (k : descriptor.Key × Nat) id => (∃ s ∈ role.selectors.val, Selects s k.1.permission .Permit) ∧ id = k.1.permission.key)
      (fun _ ys s => s.val = ys) (fun h => ⟨_, rfl, h⟩) (fun {i ys s x} xs h room few => by
        obtain ⟨b, hit, spec⟩ := Selection.selects role.selectors x.permission .Permit
        simp only [Catalog.role_keys_loop.body, IteratorSliceIter.next_cons, bind_ok, alloc.vec.Vec.deref_eq, hit]
        cases b with
        | false => exact ⟨s, rfl, .inr ⟨fun y r => Bool.false_ne_true (spec.mpr r.1), h⟩⟩
        | true =>
          subst h
          obtain ⟨t, push, more⟩ := grown s x.permission.key (by omega)
          simp only [ite_true, textClone, bind_ok, push]
          exact ⟨t, rfl, .inl ⟨_, ⟨spec.mp rfl, rfl⟩, more⟩⟩)
      c.keys.val 0 [] (alloc.vec.Vec.new _) rfl (by simpa using c.keys.bound) (by simp)
    refine ⟨out, run.iterate_eq le, fun _ => ?_, fun no => (no meaning).elim⟩
    rw [same]; exact kept.plain

/-- Authoring checks what serving checks and more. -/
theorem authored_usable {c : descriptor.Catalog} {role : policy.document.Role} (h : SelectorMeaning c role.selectors true (.Ok ())) : Usable c role := by
  unfold Usable SelectorMeaning at *
  cases e : role.selectors.val with
  | nil => rw [e] at h; cases h
  | cons s ss =>
    rw [e] at h
    intro x m ⟨err, bad⟩
    refine h x m ⟨err, ?_⟩
    cases err <;> simp only [SelectorError] at bad ⊢
    · exact bad
    · refine ⟨bad.1, ?_⟩
      have b := bad.2
      unfold InvalidAction at b ⊢
      cases a : x.action with
      | Class => rw [a] at b; exact b
      | Operation => rw [a] at b; exact .inl (b.resolve_right (by simp))

/-- **`expand_role`.** An unnamed role and one that authoring refuses are
    refused with that reason. Any other role gives its permitted keys. -/
def Expanded (c : descriptor.Catalog) (role : policy.document.Role) : Checked (alloc.vec.Vec Str) → Prop :=
  Pick (role.name.bytes.val = []) (· = .Err .InvalidRole) <|
  Then (SelectorMeaning c role.selectors true) fun _ r => ∃ keys, r = .Ok keys ∧ RoleKeys c role keys.val

theorem expand_role (c : descriptor.Catalog) (bound : ServiceBound c) (role : policy.document.Role) :
    Gives Eq (Catalog.expand_role c role) (Expanded c role) := by
  obtain ⟨r, run, meaning⟩ := validate_selectors c bound role.selectors
  have only {a} (h : SelectorMeaning c role.selectors true a) : a = r := by
    have := (validate_selectors_iff c bound role.selectors a).mpr h
    rw [run] at this; exact (Result.ok.inj this).symm
  unfold Catalog.expand_role
  by_cases empty : role.name.bytes.val = []
  · simp only [textIsEmpty, empty, decide_true, bind_ok, ite_true]
    refine ⟨_, _, rfl, rfl, fun a => ⟨fun h => ?_, fun h => .inl ⟨empty, h⟩⟩⟩
    rcases h with ⟨_, h⟩ | ⟨no, _⟩
    · exact h
    · exact (no empty).elim
  simp only [textIsEmpty, empty, decide_false, Bool.false_eq_true, bind_ok, ite_false, alloc.vec.Vec.deref_eq, run]
  cases r with
  | Err e =>
    refine ⟨_, _, rfl, rfl, fun a => ⟨fun h => ?_, fun h => .inr ⟨empty, .inr ⟨e, meaning, h⟩⟩⟩⟩
    rcases h with ⟨h, _⟩ | ⟨_, ⟨_, h, _⟩ | ⟨e', h, same⟩⟩
    · exact (empty h).elim
    · cases only h
    · cases only h; exact same
  | Ok _ =>
    obtain ⟨keys, run, law⟩ := role_keys c bound role
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, run]
    refine ⟨_, _, rfl, rfl, fun a => ⟨fun h => ?_, fun h => .inr ⟨empty, .inl ⟨(), meaning, keys, h, law⟩⟩⟩⟩
    rcases h with ⟨h, _⟩ | ⟨_, ⟨_, _, ks, same, h⟩ | ⟨e', h, _⟩⟩
    · exact (empty h).elim
    · rw [same, Slice.val_inj (h.unique law)]
    · cases only h

/-! ## What a release changes -/

/-- What `left` has and `right` lacks, in the order of `left`. -/
def Without (left right : List Str) : List Str → Prop := Kept (fun a b => a ∉ right ∧ b = a) left

theorem Without.unique {left right a b} (h : Without left right a) (k : Without left right b) : a = b :=
  Kept.unique (R := fun a b => a ∉ right ∧ b = a) (fun h k => h.2.trans k.2.symm) h k

theorem difference (left right : Slice Str) : ∃ out, policy.evolution.difference left right = .ok out ∧ Without left.val right.val out.val := by
  obtain ⟨n, out, more, le, run, same, kept⟩ := keeps (body := fun p => difference_loop.body right p.1 p.2)
    (R := fun (a : Str × Nat) b => a.1 ∉ right.val ∧ b = a.1)
    (fun _ ys s => s.val = ys) (fun h => ⟨_, rfl, h⟩) (fun {i ys s x} xs h room few => by
      obtain ⟨b, hit, spec⟩ := SchemaRules.field_contains right x
      simp only [difference_loop.body, IteratorSliceIter.next_cons, bind_ok, hit]
      cases b with
      | true => exact ⟨s, rfl, .inr ⟨fun y r => r.1 (spec.mp rfl), h⟩⟩
      | false =>
        subst h
        obtain ⟨t, push, more⟩ := grown s x (by omega)
        simp only [Bool.false_eq_true, ite_false, textClone, bind_ok, push]
        exact ⟨t, rfl, .inl ⟨_, ⟨fun m => Bool.false_ne_true (spec.mpr m), rfl⟩, more⟩⟩)
    left.val 0 [] (alloc.vec.Vec.new _) rfl (by simpa using left.bound) (by simp)
  refine ⟨out, run.iterate_eq le, ?_⟩
  rw [same]; exact kept.plain

/-- Everything wrong with the entries of a role, each at its position. -/
def Issues (c : descriptor.Catalog) (role : policy.document.Role) (issues : List SelectorIssue) : Prop :=
  (role.selectors.val = [] → issues = [.EmptySelection]) ∧ (role.selectors.val ≠ [] →
    Kept (fun p y => ∃ e i, SelectorError c true p.1 e ∧ y = .Invalid i e ∧ i.val = p.2) role.selectors.val.zipIdx issues)

theorem Issues.unique {c role a b} (h : Issues c role a) (k : Issues c role b) : a = b := by
  by_cases e : role.selectors.val = []
  · rw [h.1 e, k.1 e]
  · refine (h.2 e).unique (fun {x a b} h k => ?_) (k.2 e)
    obtain ⟨_, _, h, rfl, i⟩ := h; obtain ⟨_, _, k, rfl, j⟩ := k
    rw [selector_error_unique h k, UScalar.val_inj (i.trans j.symm)]

theorem issues (c : descriptor.Catalog) (bound : ServiceBound c) (role : policy.document.Role) :
    ∃ out, Catalog.issues c role = .ok out ∧ Issues c role out.val := by
  unfold Catalog.issues
  by_cases empty : role.selectors.val = []
  · obtain ⟨t, push, more⟩ := grown (alloc.vec.Vec.new SelectorIssue) .EmptySelection (by decide)
    have e : role.selectors = alloc.vec.Vec.new _ := Slice.val_inj empty
    rw [e]
    refine ⟨t, ?_, fun _ => more, fun no => (no empty).elim⟩
    change (do let issues ← alloc.vec.Vec.push (alloc.vec.Vec.new SelectorIssue) .EmptySelection; Catalog.issues_loop ⟨[]⟩ c issues ⟨0, by decide⟩) = _
    rw [push, bind_ok]; rfl
  obtain ⟨n, out, more, le, run, same, kept⟩ := keeps (body := fun p => Catalog.issues_loop.body c p.1 p.2.1 p.2.2)
    (R := fun (p : policy.Selector × Nat) y => ∃ e i, SelectorError c true p.1 e ∧ y = SelectorIssue.Invalid i e ∧ i.val = p.2)
    (fun i ys s => s.1.val = ys ∧ s.2.val = i) (fun h => ⟨_, rfl, h.1⟩) (fun {i ys s x} xs h room few => by
      obtain ⟨v, index⟩ := s
      obtain ⟨rfl, rfl⟩ := h
      let next : Std.Usize := ⟨index.val + 1, room⟩
      have plus := advance_known index next rfl
      simp only [Catalog.issues_loop.body, IteratorSliceIter.next_cons, bind_ok]
      rcases selector c bound true x with ⟨good, run⟩ | ⟨e, bad, run⟩
      · simp only [run, bind_ok, plus]
        exact ⟨(v, next), rfl, .inr ⟨fun y ⟨e, _, h, _⟩ => good ⟨e, h⟩, rfl, rfl⟩⟩
      · obtain ⟨t, push, more⟩ := grown v (.Invalid index e) (by dsimp only at few room; omega)
        simp only [run, bind_ok, push, plus]
        exact ⟨(t, next), rfl, .inl ⟨_, ⟨e, index, bad, rfl, rfl⟩, more, rfl⟩⟩)
    role.selectors.val 0 [] (alloc.vec.Vec.new _, ⟨0, by decide⟩) ⟨rfl, rfl⟩ (by simpa using role.selectors.bound) (by simp)
  have no : alloc.vec.Vec.is_empty role.selectors = .ok false := by
    simp [alloc.vec.Vec.is_empty, empty]
  rw [no, bind_ok]
  refine ⟨out, run.iterate_eq le, fun e => (empty e).elim, fun _ => ?_⟩
  rw [same]; exact kept

/-- A method that both releases implement and whose effect changed. -/
def EffectChanged (next : descriptor.Catalog) (before : descriptor.Method) (change : EffectChange) : Prop :=
  ∃ after, Scan.First (fun m => m.rpc = before.rpc) next.methods.val after ∧ before.disposition ≠ .Unimplemented ∧
    after.disposition ≠ .Unimplemented ∧ before.effect ≠ after.effect ∧ change = ⟨before.rpc, before.effect, after.effect⟩

theorem effect_changes (next previous : descriptor.Catalog) :
    ∃ out, Catalog.effect_changes next previous = .ok out ∧ Kept (EffectChanged next) previous.methods.val out.val := by
  obtain ⟨n, out, more, le, run, same, kept⟩ := keeps (body := fun p => Catalog.effect_changes_loop.body next p.1 p.2)
    (R := fun (p : descriptor.Method × Nat) y => EffectChanged next p.1 y)
    (fun _ ys s => s.val = ys) (fun h => ⟨_, rfl, h⟩) (fun {i ys s x} xs h room few => by
      subst h
      obtain ⟨found, hit, spec⟩ := Lookup.rpc next x.rpc
      simp only [Catalog.effect_changes_loop.body, IteratorSliceIter.next_cons, bind_ok, show alloc.string.String.deref x.rpc = .ok x.rpc from rfl, hit]
      cases found with
      | none => exact ⟨s, rfl, .inr ⟨fun y ⟨a, first, _⟩ => spec a first.mem first.1, rfl⟩⟩
      | some after =>
        have first : Scan.First (fun m => m.rpc = x.rpc) next.methods.val after := spec
        have skip (no : x.disposition = .Unimplemented ∨ after.disposition = .Unimplemented ∨ x.effect = after.effect) : ∀ y, ¬ EffectChanged next x y := by
          rintro y ⟨a, f, h₁, h₂, h₃, _⟩
          cases f.unique first
          exact no.elim h₁ (Or.rec h₂ h₃)
        by_cases h₁ : x.disposition = .Unimplemented
        · dsimp only; rw [h₁]; exact ⟨s, rfl, .inr ⟨skip (.inl h₁), rfl⟩⟩
        by_cases h₂ : after.disposition = .Unimplemented
        · refine ⟨s, ?_, .inr ⟨skip (.inr (.inl h₂)), rfl⟩⟩
          dsimp only; rw [h₂]; cases x.disposition <;> rfl
        by_cases h₃ : x.effect = after.effect
        · refine ⟨s, ?_, .inr ⟨skip (.inr (.inr h₃)), rfl⟩⟩
          dsimp only; rw [h₃]
          cases e : x.disposition <;> cases f : after.disposition <;> first | exact (h₁ e).elim | exact (h₂ f).elim | (cases after.effect <;> rfl)
        obtain ⟨t, push, more⟩ := grown s ⟨x.rpc, x.effect, after.effect⟩ (by omega)
        refine ⟨t, ?_, .inl ⟨_, ⟨after, first, h₁, h₂, h₃, rfl⟩, more⟩⟩
        have ne : core.cmp.PartialEq.ne.trait_default descriptor.MethodEffect.Insts.CoreCmpPartialEqMethodEffect x.effect after.effect = .ok true := by
          generalize x.effect = a at h₃; generalize after.effect = b at h₃
          cases a <;> cases b <;> first | rfl | exact (h₃ rfl).elim
        dsimp only
        cases e : x.disposition <;> cases f : after.disposition <;> first | exact (h₁ e).elim | exact (h₂ f).elim |
          simp only [bind_ok, Bool.false_eq_true, ite_false, ne, ite_true, textClone, push])
    previous.methods.val 0 [] (alloc.vec.Vec.new _) rfl (by simpa using previous.methods.bound) (by simp)
  refine ⟨out, run.iterate_eq le, ?_⟩
  rw [same]; exact kept.plain

/-- What the release does to one role. -/
def RoleChanged (next previous : descriptor.Catalog) (role : policy.document.Role) (change : RoleChange) : Prop :=
  change.role = role.name ∧ ∃ before after, RoleKeys previous role before ∧ RoleKeys next role after ∧
    Without after before change.gained.val ∧ Without before after change.lost.val ∧ Issues next role change.issues.val

theorem RoleChanged.unique {next previous role a b} (h : RoleChanged next previous role a) (k : RoleChanged next previous role b) : a = b := by
  obtain ⟨n, _, _, b₁, a₁, g₁, l₁, i₁⟩ := h; obtain ⟨m, _, _, b₂, a₂, g₂, l₂, i₂⟩ := k
  cases b₁.unique b₂; cases a₁.unique a₂
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  cases n; cases m
  cases Slice.val_inj (g₁.unique g₂); cases Slice.val_inj (l₁.unique l₂); cases Slice.val_inj (i₁.unique i₂)
  rfl

theorem forall₂_unique {α β : Type} {R : α → β → Prop} (one : ∀ {x a b}, R x a → R x b → a = b) {xs ys zs} (h : List.Forall₂ R xs ys) (k : List.Forall₂ R xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases k; rfl
  | cons r _ ih => cases k with | cons r' k => rw [one r r', ih k]

/-- **`capability_diff`.** One entry for each role, in order, and one for each
    method whose effect changed. -/
def Released (next previous : descriptor.Catalog) (roles : List policy.document.Role) (d : CapabilityDiff) : Prop :=
  List.Forall₂ (RoleChanged next previous) roles d.roles.val ∧ Kept (EffectChanged next) previous.methods.val d.effects.val

theorem Released.unique {next previous roles a b} (h : Released next previous roles a) (k : Released next previous roles b) : a = b := by
  have same : a.roles = b.roles := Slice.val_inj (forall₂_unique (R := RoleChanged next previous) (fun h k => RoleChanged.unique h k) h.1 k.1)
  have also : a.effects = b.effects := Slice.val_inj (h.2.unique (fun {x a b} h k => by
    obtain ⟨_, f, _, _, _, rfl⟩ := h; obtain ⟨_, g, _, _, _, rfl⟩ := k
    cases f.unique g; rfl) k.2)
  obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b
  cases same; cases also; rfl

theorem capability_diff (next previous : descriptor.Catalog) (new : ServiceBound next) (old : ServiceBound previous) (roles : Slice policy.document.Role) :
    ∃ d, Catalog.capability_diff next previous roles = .ok d ∧ ∀ e, Released next previous roles.val e ↔ e = d := by
  obtain ⟨n, out, more, le, run, same, kept⟩ := keeps (body := fun p => Catalog.capability_diff_loop.body next previous p.1 p.2)
    (R := fun (p : policy.document.Role × Nat) y => RoleChanged next previous p.1 y)
    (fun _ ys s => s.val = ys) (fun h => ⟨_, rfl, h⟩) (fun {i ys s x} xs h room few => by
      subst h
      obtain ⟨before, r₁, l₁⟩ := role_keys previous old x
      obtain ⟨after, r₂, l₂⟩ := role_keys next new x
      obtain ⟨gained, r₃, l₃⟩ := difference after before
      obtain ⟨lost, r₄, l₄⟩ := difference before after
      obtain ⟨found, r₅, l₅⟩ := issues next new x
      obtain ⟨t, push, more⟩ := grown s ⟨x.name, gained, lost, found⟩ (by omega)
      simp only [Catalog.capability_diff_loop.body, IteratorSliceIter.next_cons, bind_ok, r₁, r₂, textClone, alloc.vec.Vec.deref_eq, r₃, r₄, r₅, push]
      exact ⟨t, rfl, .inl ⟨_, ⟨rfl, _, _, l₁, l₂, l₃, l₄, l₅⟩, more⟩⟩)
    roles.val 0 [] (alloc.vec.Vec.new _) rfl (by simpa using roles.bound) (by simp)
  obtain ⟨effects, run', changed⟩ := effect_changes next previous
  have loop : Catalog.capability_diff_loop ⟨roles.val⟩ next previous (alloc.vec.Vec.new _) = .ok out := run.iterate_eq le
  have released : Released next previous roles.val ⟨out, effects⟩ := by
    refine ⟨?_, changed⟩
    change List.Forall₂ _ _ out.val
    rw [same]
    refine kept.plain.all fun x _ => ?_
    obtain ⟨before, _, l₁⟩ := role_keys previous old x
    obtain ⟨after, _, l₂⟩ := role_keys next new x
    obtain ⟨gained, _, l₃⟩ := difference after before
    obtain ⟨lost, _, l₄⟩ := difference before after
    obtain ⟨found, _, l₅⟩ := issues next new x
    exact ⟨⟨x.name, gained, lost, found⟩, rfl, _, _, l₁, l₂, l₃, l₄, l₅⟩
  refine ⟨⟨out, effects⟩, ?_, fun e => ⟨fun h => h.unique released, fun h => h ▸ released⟩⟩
  unfold Catalog.capability_diff
  change (do let changes ← Catalog.capability_diff_loop ⟨roles.val⟩ next previous (alloc.vec.Vec.new _); _) = _
  rw [loop, bind_ok, run']; rfl

/-! ## In terms of permissions -/

/-- The role permits the key `id` in `c`. -/
def Permitted (c : descriptor.Catalog) (role : policy.document.Role) (id : Str) : Prop :=
  Usable c role ∧ ∃ k ∈ c.keys.val, k.permission.key = id ∧ ∃ s ∈ role.selectors.val, Selects s k.permission .Permit

theorem RoleKeys.mem {c role keys} (h : RoleKeys c role keys) (id : Str) : id ∈ keys ↔ Permitted c role id := by
  by_cases u : Usable c role
  · rw [(h.1 u).mem fun h k => h.2.trans k.2.symm]
    exact ⟨fun ⟨k, m, s, e⟩ => ⟨u, k, m, e.symm, s⟩, fun ⟨_, k, m, e, s⟩ => ⟨k, m, s, e.symm⟩⟩
  · rw [h.2 u]; exact ⟨fun m => (by cases m), fun h => (u h.1).elim⟩

/-- A review misses nothing and invents nothing: a key is gained when only the
    new release permits it, and lost when only the old one did. -/
theorem RoleChanged.keys {next previous role change} (h : RoleChanged next previous role change) (id : Str) :
    (id ∈ change.gained.val ↔ Permitted next role id ∧ ¬ Permitted previous role id) ∧
    (id ∈ change.lost.val ↔ Permitted previous role id ∧ ¬ Permitted next role id) := by
  obtain ⟨_, _, _, b, a, g, l, _⟩ := h
  have side {left right ys : List Str} (w : Without left right ys) : id ∈ ys ↔ id ∈ left ∧ id ∉ right := by
    rw [w.mem fun h k => h.2.trans k.2.symm]
    exact ⟨fun ⟨_, m, no, e⟩ => e ▸ ⟨m, no⟩, fun ⟨m, no⟩ => ⟨id, m, no, rfl⟩⟩
  rw [side g, side l, b.mem, a.mem]; exact ⟨Iff.rfl, Iff.rfl⟩

/-- **From descriptor bytes.** Two releases that registration accepts are
    compared in one way, with no further condition on them or on the roles. -/
theorem release_exact {new old : Installation} {next previous} (n : Interpreted new (.Ok next)) (p : Interpreted old (.Ok previous)) (roles : Slice policy.document.Role) :
    ∃ d, Catalog.capability_diff next previous roles = .ok d ∧ ∀ e, Released next previous roles.val e ↔ e = d :=
  capability_diff next previous (catalog_facts n).2.2.2.logical (catalog_facts p).2.2.2.logical roles

theorem expand_exact {i : Installation} {c} (h : Interpreted i (.Ok c)) (role : policy.document.Role) :
    Gives Eq (Catalog.expand_role c role) (Expanded c role) := expand_role c (catalog_facts h).2.2.2.logical role

#print axioms RoleChanged.keys
#print axioms release_exact
#print axioms expand_exact
end AuthzProof.Evolution
