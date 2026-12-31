module
public import AuthzProof.FromDescriptors
public import AuthzProof.CatalogFacts
public import AuthzProof.DescriptorMembership
public import AuthzProof.PlanPairs
public import AuthzProof.ReleaseChanges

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

/-- The keys that a role had in the previous release. The first release has none before it. -/
def PreviousKeys : Option descriptor.Catalog → policy.document.Role → List Str → Prop
  | none, _, keys => keys = []
  | some c, role, keys => RoleKeys c role keys

theorem PreviousKeys.unique {c role a b} (h : PreviousKeys c role a) (k : PreviousKeys c role b) : a = b := by
  cases c with
  | none => exact h.trans (Eq.symm k)
  | some c => exact RoleKeys.unique h k

def PreviousMethods (previous : Option descriptor.Catalog) : List descriptor.Method := (previous.map (·.methods.val)).getD []

/-- What the release does to one role: the keys and the RPCs that it gains and
    loses, and everything that is wrong with its entries now. -/
def RoleChanged (next : descriptor.Catalog) (previous : Option descriptor.Catalog) (role : policy.document.Role) (change : RoleChange) : Prop :=
  change.role = role.name ∧ ∃ before after was now, PreviousKeys previous role before ∧ RoleKeys next role after ∧
    Without after before change.gained.val ∧ Without before after change.lost.val ∧
    Kept (Open before) (PreviousMethods previous) was ∧ Kept (Open after) next.methods.val now ∧
    Without now was change.opened.val ∧ Without was now change.closed.val ∧ Issues next role change.issues.val

theorem Open.unique {keys m a b} (h : Open keys m a) (k : Open keys m b) : a = b := h.2.2.trans k.2.2.symm

theorem RoleChanged.unique {next previous role a b} (h : RoleChanged next previous role a) (k : RoleChanged next previous role b) : a = b := by
  obtain ⟨n, _, _, _, _, b₁, a₁, g₁, l₁, w₁, x₁, o₁, c₁, i₁⟩ := h; obtain ⟨m, _, _, _, _, b₂, a₂, g₂, l₂, w₂, x₂, o₂, c₂, i₂⟩ := k
  cases b₁.unique b₂; cases a₁.unique a₂
  cases Kept.unique (R := Open _) (fun h k => h.unique k) w₁ w₂; cases Kept.unique (R := Open _) (fun h k => h.unique k) x₁ x₂
  obtain ⟨_, _, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _, _⟩ := b
  cases n; cases m
  cases Slice.val_inj (g₁.unique g₂); cases Slice.val_inj (l₁.unique l₂); cases Slice.val_inj (i₁.unique i₂)
  cases Slice.val_inj (o₁.unique o₂); cases Slice.val_inj (c₁.unique c₂)
  rfl

theorem Kept.all {α β : Type} {R : α → β → Prop} {xs ys} (h : Kept R xs ys) (some_ : ∀ x ∈ xs, ∃ y, R x y) : List.Forall₂ R xs ys := by
  induction h with
  | nil => exact .nil
  | keep r _ ih => exact .cons r (ih fun x m => some_ x (by simp [m]))
  | skip no _ _ => obtain ⟨y, r⟩ := some_ _ (List.mem_cons_self ..); exact (no y r).elim

theorem forall₂_unique {α β : Type} {R : α → β → Prop} (one : ∀ {x a b}, R x a → R x b → a = b) {xs ys zs} (h : List.Forall₂ R xs ys) (k : List.Forall₂ R xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases k; rfl
  | cons r _ ih => cases k with | cons r' k => rw [one r r', ih k]

/-- The name of the API, if the release changed it. -/
def ServiceChanged (previous : Option descriptor.Catalog) (next : descriptor.Catalog) (change : Option ServiceChange) : Prop :=
  let before := previous.bind (·.service)
  (before = next.service → change = none) ∧ (before ≠ next.service → change = some ⟨before, next.service⟩)

theorem service_change (previous : Option descriptor.Catalog) (next : descriptor.Catalog) :
    ∃ out, policy.evolution.service_change previous next = .ok out ∧ ServiceChanged previous next out := by
  have copy (t : Option Str) : core.option.Option.clone alloc.string.CloneString t = .ok t := by cases t <;> rfl
  have before : (match previous with | none => .ok none | some c => core.option.Option.clone alloc.string.CloneString c.service) = Result.ok (previous.bind (·.service)) := by
    cases previous <;> simp [copy]
  obtain ⟨b, run, law⟩ := Comparison.same_text (previous.bind (·.service)) next.service
  refine ⟨if b then none else some ⟨previous.bind (·.service), next.service⟩, ?_, ?_⟩
  · cases previous <;> simp only [policy.evolution.service_change, bind_ok, copy, Option.bind] at run ⊢ <;> rw [run, bind_ok] <;> cases b <;> rfl
  · cases b with
    | true => exact ⟨fun _ => rfl, fun no => (no (law.mp rfl)).elim⟩
    | false => exact ⟨fun e => (Bool.false_ne_true (law.mpr e)).elim, fun _ => rfl⟩

/-- **`capability_diff`.** The change of the API's name, one entry for each
    role, in order, one for each method whose effect changed, and what was
    removed, edited and added among methods, keys and types. -/
structure Released (next : descriptor.Catalog) (previous : Option descriptor.Catalog) (roles : List policy.document.Role) (d : CapabilityDiff) : Prop where
  service : ServiceChanged previous next d.service
  roles : List.Forall₂ (RoleChanged next previous) roles d.roles.val
  effects : Kept (EffectChanged next.methods.val) (PreviousMethods previous) d.effects.val
  methods : methodKind.Changes (PreviousMethods previous) next.methods.val (d.methods.val.map methodEntry)
  keys : keyKind.Changes ((previous.map (·.keys.val)).getD []) next.keys.val (d.keys.val.map keyEntry)
  types : typeKind.Changes ((previous.map (·.resources.val)).getD []) next.resources.val (d.resources.val.map typeEntry)

private theorem read_inj {γ β : Type} {read : γ → β} (inj : ∀ a b, read a = read b → a = b) : ∀ {xs ys : List γ}, xs.map read = ys.map read → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    obtain ⟨e, h⟩ := List.cons.inj h
    rw [inj x y e, read_inj inj h]

theorem Released.unique {next previous roles a b} (h : Released next previous roles a) (k : Released next previous roles b) : a = b := by
  have e₁ : a.service = b.service := by
    by_cases e : previous.bind (·.service) = next.service
    · rw [h.service.1 e, k.service.1 e]
    · rw [h.service.2 e, k.service.2 e]
  have e₂ : a.roles = b.roles := Slice.val_inj (forall₂_unique (R := RoleChanged next previous) (fun h k => RoleChanged.unique h k) h.roles k.roles)
  have e₃ : a.effects = b.effects := Slice.val_inj (Kept.unique (R := EffectChanged _) (fun h k => h.unique k) h.effects k.effects)
  have e₄ : a.methods = b.methods := Slice.val_inj (read_inj (read := methodEntry) (fun x y e => by
    obtain ⟨_, _, _⟩ := x; obtain ⟨_, _, _⟩ := y
    simp only [methodEntry, Prod.mk.injEq] at e; obtain ⟨rfl, rfl, e⟩ := e; cases Slice.val_inj e; rfl) (h.methods.unique k.methods))
  have e₅ : a.keys = b.keys := Slice.val_inj (read_inj (read := keyEntry) (fun x y e => by
    obtain ⟨_, _, _⟩ := x; obtain ⟨_, _, _⟩ := y
    simp only [keyEntry, Prod.mk.injEq] at e; obtain ⟨rfl, rfl, e⟩ := e; cases Slice.val_inj e; rfl) (h.keys.unique k.keys))
  have e₆ : a.resources = b.resources := Slice.val_inj (read_inj (read := typeEntry) (fun x y e => by
    obtain ⟨_, _, _⟩ := x; obtain ⟨_, _, _⟩ := y
    simp only [typeEntry, Prod.mk.injEq] at e; obtain ⟨rfl, rfl, e⟩ := e; cases Slice.val_inj e; rfl) (h.types.unique k.types))
  obtain ⟨_, _, _, _, _, _⟩ := a; obtain ⟨_, _, _, _, _, _⟩ := b
  cases e₁; cases e₂; cases e₃; cases e₄; cases e₅; cases e₆; rfl

/-- What the comparison needs of a catalog. Every one that registration accepts has it. -/
structure Comparable (c : descriptor.Catalog) : Prop where
  service : ServiceBound c
  guards : ∀ m ∈ c.methods.val, Comparison.GuardRoom m.writer
  methods : c.methods.val.length < 2 ^ 63
  keys : c.keys.val.length < 2 ^ 63
  types : c.resources.val.length < 2 ^ 63

theorem comparable {c : descriptor.Catalog} (h : CatalogFacts c) : Comparable c where
  service := h.logical
  guards m hm w hw := Nat.lt_of_le_of_lt ((h.methods m hm).2.2.1 w hw).2.1 (by decide)
  methods := Nat.lt_of_le_of_lt h.count (by decide)
  keys := Nat.lt_of_le_of_lt (Nat.le_trans (collected_keys_bound h.keys).1 (key_limit h.count h.methods)) (by decide)
  types := by have := h.types.few; have : UScalarTy.Usize.size = 2 * 2 ^ 63 := by decide
              omega

theorem role_changes (next : descriptor.Catalog) (previous : Option descriptor.Catalog) (new : ServiceBound next) (old : ∀ c, previous = some c → ServiceBound c)
    (roles : Slice policy.document.Role) :
    ∃ out, policy.evolution.role_changes previous next roles = .ok out ∧ List.Forall₂ (RoleChanged next previous) roles.val out.val := by
  have prior (role) : ∃ out, (match previous with | none => .ok (alloc.vec.Vec.new Str) | some c => Catalog.role_keys c role) = Result.ok out ∧ PreviousKeys previous role out.val := by
    cases previous with
    | none => exact ⟨_, rfl, rfl⟩
    | some c => exact role_keys c (old c rfl) role
  have before : ∃ s : Slice descriptor.Method, policy.evolution.methods previous = .ok s ∧ s.val = PreviousMethods previous := by
    cases previous <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨methods, r₀, same₀⟩ := before
  have entry (x : policy.document.Role) (rest) (v : alloc.vec.Vec RoleChange) : ∃ change, RoleChanged next previous x change ∧
      role_changes_loop.body previous next ⟨x :: rest⟩ v = (alloc.vec.Vec.push v change >>= fun w => .ok (.cont (⟨rest⟩, w))) := by
    obtain ⟨before, r₁, l₁⟩ := prior x
    obtain ⟨after, r₂, l₂⟩ := role_keys next new x
    obtain ⟨was, r₃, l₃⟩ := opened methods before
    obtain ⟨now, r₄, l₄⟩ := opened next.methods after
    obtain ⟨gained, r₅, l₅⟩ := difference after before
    obtain ⟨lost, r₆, l₆⟩ := difference before after
    obtain ⟨opens, r₇, l₇⟩ := difference now was
    obtain ⟨closes, r₈, l₈⟩ := difference was now
    obtain ⟨found, r₉, l₉⟩ := issues next new x
    rw [same₀] at l₃
    refine ⟨⟨x.name, gained, lost, opens, closes, found⟩, ⟨rfl, _, _, _, _, l₁, l₂, l₅, l₆, l₃, l₄, l₇, l₈, l₉⟩, ?_⟩
    cases previous with
    | none =>
      cases r₁
      simp only [role_changes_loop.body, IteratorSliceIter.next_cons, bind_ok, alloc.vec.Vec.deref_eq, textClone, r₀, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉]
    | some c =>
      dsimp only at r₁
      simp only [role_changes_loop.body, IteratorSliceIter.next_cons, bind_ok, alloc.vec.Vec.deref_eq, textClone, r₁, r₀, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉]
  obtain ⟨v, more, run, same, _, kept⟩ := collect (R := RoleChanged next previous) id (body := fun p => role_changes_loop.body previous next p.1 p.2) (fun _ => rfl)
    roles.val (alloc.vec.Vec.new _) (fun x _ rest v => by
      obtain ⟨change, law, run⟩ := entry x rest v
      exact ⟨some change, fun y => ⟨fun h => congrArg some (law.unique h), fun h => Option.some.inj h ▸ law⟩, run⟩) (by simpa using roles.bound)
  refine ⟨v, run, ?_⟩
  rw [same]
  refine Kept.all (by simpa using kept) fun x _ => ?_
  obtain ⟨change, law, _⟩ := entry x [] (alloc.vec.Vec.new _)
  exact ⟨change, law⟩

theorem capability_diff (next : descriptor.Catalog) (previous : Option descriptor.Catalog) (new : Comparable next) (old : ∀ c, previous = some c → Comparable c)
    (roles : Slice policy.document.Role) :
    ∃ d, Catalog.capability_diff next previous roles = .ok d ∧ ∀ e, Released next previous roles.val e ↔ e = d := by
  have half {a b : Nat} (h : a < 2 ^ 63) (k : b < 2 ^ 63) : a + b < UScalarTy.Usize.size := Nat.lt_of_lt_of_le (Nat.add_lt_add h k) (by decide)
  have none_ {α : Type} : ([] : List α).length < 2 ^ 63 := Nat.two_pow_pos 63
  have before : ∃ ms : Slice descriptor.Method, policy.evolution.methods previous = .ok ms ∧ ms.val = PreviousMethods previous := by
    cases previous <;> exact ⟨_, rfl, rfl⟩
  have known : ∃ ks : Slice descriptor.Key, policy.evolution.keys previous = .ok ks ∧ ks.val = (previous.map (·.keys.val)).getD [] := by
    cases previous <;> exact ⟨_, rfl, rfl⟩
  have typed : ∃ rs : Slice descriptor.Resource, policy.evolution.resources previous = .ok rs ∧ rs.val = (previous.map (·.resources.val)).getD [] := by
    cases previous <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨ms, m₁, m₂⟩ := before
  obtain ⟨ks, k₁, k₂⟩ := known
  obtain ⟨rs, t₁, t₂⟩ := typed
  have guards : ∀ m ∈ ms.val, Comparison.GuardRoom m.writer := by
    rw [m₂]; cases previous with
    | none => exact fun _ h => (List.not_mem_nil h).elim
    | some c => exact (old c rfl).guards
  have m₃ : ms.val.length < 2 ^ 63 := by
    rw [m₂]; cases previous with
    | none => exact none_
    | some c => exact (old c rfl).methods
  have k₃ : ks.val.length < 2 ^ 63 := by
    rw [k₂]; cases previous with
    | none => exact none_
    | some c => exact (old c rfl).keys
  have t₃ : rs.val.length < 2 ^ 63 := by
    rw [t₂]; cases previous with
    | none => exact none_
    | some c => exact (old c rfl).types
  obtain ⟨service, r₁, l₁⟩ := service_change previous next
  obtain ⟨changes, r₂, l₂⟩ := role_changes next previous new.service (fun c e => (old c e).service) roles
  obtain ⟨effects, r₃, l₃⟩ := effect_changes ms next.methods
  obtain ⟨methods, r₄, l₄⟩ := method_changes ms next.methods guards new.guards (half m₃ new.methods)
  obtain ⟨keys, r₅, l₅⟩ := key_changes ks next.keys (half k₃ new.keys)
  obtain ⟨types, r₆, l₆⟩ := resource_changes rs next.resources (half t₃ new.types)
  have released : Released next previous roles.val ⟨service, changes, effects, methods, keys, types⟩ := ⟨l₁, l₂, m₂ ▸ l₃, m₂ ▸ l₄, k₂ ▸ l₅, t₂ ▸ l₆⟩
  refine ⟨_, ?_, fun e => ⟨fun h => h.unique released, fun h => h ▸ released⟩⟩
  simp only [Catalog.capability_diff, r₁, r₂, m₁, k₁, t₁, r₃, r₄, r₅, r₆, alloc.vec.Vec.deref_eq, bind_ok]

/-! ## In terms of permissions -/

/-- The role permits the key `id` in `c`. -/
def Permitted (c : descriptor.Catalog) (role : policy.document.Role) (id : Str) : Prop :=
  Usable c role ∧ ∃ k ∈ c.keys.val, k.permission.key = id ∧ ∃ s ∈ role.selectors.val, Selects s k.permission .Permit

theorem RoleKeys.mem {c role keys} (h : RoleKeys c role keys) (id : Str) : id ∈ keys ↔ Permitted c role id := by
  by_cases u : Usable c role
  · rw [(h.1 u).mem fun h k => h.2.trans k.2.symm]
    exact ⟨fun ⟨k, m, s, e⟩ => ⟨u, k, m, e.symm, s⟩, fun ⟨_, k, m, e, s⟩ => ⟨k, m, s, e.symm⟩⟩
  · rw [h.2 u]; exact ⟨fun m => (by cases m), fun h => (u h.1).elim⟩

/-- The previous release, if there is one, permits the key. -/
def PermittedBefore (previous : Option descriptor.Catalog) (role : policy.document.Role) (id : Str) : Prop := ∃ c, previous = some c ∧ Permitted c role id

/-- A review misses nothing and invents nothing: a key is gained when only the
    new release permits it, and lost when only the old one did. -/
theorem RoleChanged.keys {next previous role change} (h : RoleChanged next previous role change) (id : Str) :
    (id ∈ change.gained.val ↔ Permitted next role id ∧ ¬ PermittedBefore previous role id) ∧
    (id ∈ change.lost.val ↔ PermittedBefore previous role id ∧ ¬ Permitted next role id) := by
  obtain ⟨_, before, _, _, _, b, a, g, l, _⟩ := h
  have side {left right ys : List Str} (w : Without left right ys) : id ∈ ys ↔ id ∈ left ∧ id ∉ right := by
    rw [w.mem fun h k => h.2.trans k.2.symm]
    exact ⟨fun ⟨_, m, no, e⟩ => e ▸ ⟨m, no⟩, fun ⟨m, no⟩ => ⟨id, m, no, rfl⟩⟩
  have was : id ∈ before ↔ PermittedBefore previous role id := by
    cases previous with
    | none => rw [show before = [] from b]; exact ⟨fun m => (List.not_mem_nil m).elim, fun ⟨_, e, _⟩ => by cases e⟩
    | some c => exact (RoleKeys.mem b id).trans ⟨fun h => ⟨c, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  rw [side g, side l, was, a.mem]; exact ⟨Iff.rfl, Iff.rfl⟩

/-- **From descriptor bytes.** A release that registration accepts is compared
    in one way with the one before it, if any, with no further condition on
    them or on the roles. -/
theorem release_exact {new : Installation} {next} (n : Interpreted new (.Ok next)) {previous : Option descriptor.Catalog}
    (p : ∀ c, previous = some c → ∃ old : Installation, Interpreted old (.Ok c)) (roles : Slice policy.document.Role) :
    ∃ d, Catalog.capability_diff next previous roles = .ok d ∧ ∀ e, Released next previous roles.val e ↔ e = d :=
  capability_diff next previous (comparable (catalog_facts n).2.2.2) (fun c e => (p c e).elim fun _ h => comparable (catalog_facts h).2.2.2) roles

theorem expand_exact {i : Installation} {c} (h : Interpreted i (.Ok c)) (role : policy.document.Role) :
    Gives Eq (Catalog.expand_role c role) (Expanded c role) := expand_role c (catalog_facts h).2.2.2.logical role

#print axioms RoleChanged.keys
#print axioms release_exact
#print axioms expand_exact
end AuthzProof.Evolution
