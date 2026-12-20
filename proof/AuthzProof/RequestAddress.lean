module
public import AuthzProof.RequestPaths
public import AuthzProof.NameParse
public import AuthzProof.Pattern
public import AuthzProof.Text

/-! Every supplied name is resolved, placed and reported, whatever its bytes.

    A name's weight is its bytes and one separator for each segment. Resolving
    indirect prefixes replaces them with canonical names, which are short, so
    the result weighs little more than what was supplied. -/

@[expose] public section
-- The pinned Aeneas triples use Std.Do. The replacement vcgen expects Std.WP.
set_option linter.deprecated.syntax false
open Aeneas.Bounded authz Std.Do

namespace AuthzProof.RequestAddress
open Triple RequestPaths

/-- The bytes of the segments, counting one separator after each. -/
def weight (xs : List name.Text) : Nat := (xs.map fun t => t.val.length + 1).sum

@[simp, grind =] theorem weight_nil : weight [] = 0 := rfl
@[simp, grind =] theorem weight_cons (x xs) : weight (x :: xs) = x.val.length + 1 + weight xs := by
  simp [weight]
@[simp, grind =] theorem weight_append (xs ys) : weight (xs ++ ys) = weight xs + weight ys := by
  simp [weight]
@[grind! .] theorem length_le_weight (xs) : xs.length ≤ weight xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp; omega
theorem weight_take_succ {xs : List name.Text} {i : Nat} {t} (h : xs[i]? = some t) :
    weight (xs.take (i + 1)) = weight (xs.take i) + t.val.length + 1 := by
  rw [List.take_add_one, h, weight_append]; simp; omega
theorem weight_take_le (xs : List name.Text) (i : Nat) : weight (xs.take i) ≤ weight xs := by
  conv => rhs; rw [← List.take_append_drop i xs, weight_append]
  omega

/-- The weight of the longest name `Name` can hold. -/
def nameWeight : Nat := 65537

/-- Every name an alias resolves to is one the library could have parsed. -/
def Aliases (aliases : List alias.Alias) : Prop :=
  ∀ a ∈ aliases, ∀ n, a.resolved = some n → weight n.segments.val ≤ nameWeight

/-- Room for a supplied text, the names it may resolve to, and separators. -/
def Fits (n : Nat) : Prop := n + 2 * nameWeight < UScalarTy.Usize.size

theorem fits_iff (n : Nat) : Fits n ↔ n + 131074 < UScalarTy.Usize.size := Iff.rfl

theorem len_eq {α : Type} (a : Slice α) : (Slice.len a).val = a.val.length := Slice.len_val a
grind_pattern len_eq => Slice.len a
attribute [local grind =] Option.isNone_iff_eq_none

/-! ## Copies -/

theorem copied {α : Type} {r : Aeneas.Bounded.Result α} {a : α} (h : r = .ok a)
    {Q : PostCond α Triple.Shape} : ⦃Q.1 a⦄ r ⦃Q⦄ := by subst h; exact fun h => h

theorem atom_clone (a : domain.Atom) : domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]

theorem pattern_clone (p : domain.Pattern) : domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  have h : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => atom_clone a
  simp [domain.Pattern.Insts.CoreCloneClone.clone, h]

theorem permission_clone (p : descriptor.Permission) :
    descriptor.Permission.Insts.CoreCloneClone.clone p = .ok p := by
  simp only [descriptor.Permission.Insts.CoreCloneClone.clone, textClone,
    descriptor.AccessClass.Insts.CoreCloneClone.clone, core.clone.impls.CloneBool.clone, lift, bind_ok]

theorem target_clone (t : descriptor.Target) :
    descriptor.Target.Insts.CoreCloneClone.clone t = .ok t := by
  cases t <;> simp [descriptor.Target.Insts.CoreCloneClone.clone, textClone]

@[spec] theorem atom_clone_spec (a : domain.Atom) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 a⦄ domain.Atom.Insts.CoreCloneClone.clone a ⦃Q⦄ := copied (atom_clone a)
@[spec] theorem pattern_clone_spec (p : domain.Pattern) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 p⦄ domain.Pattern.Insts.CoreCloneClone.clone p ⦃Q⦄ := copied (pattern_clone p)
@[spec] theorem permission_clone_spec (p : descriptor.Permission) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 p⦄ descriptor.Permission.Insts.CoreCloneClone.clone p ⦃Q⦄ := copied (permission_clone p)
@[spec] theorem target_clone_spec (t : descriptor.Target) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 t⦄ descriptor.Target.Insts.CoreCloneClone.clone t ⦃Q⦄ := copied (target_clone t)
@[spec] theorem name_clone_spec (n : name.Name) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 n⦄ name.Name.Insts.CoreCloneClone.clone n ⦃Q⦄ := copied (nameClone n)
@[spec] theorem atoms_clone_spec (v : alloc.vec.Vec domain.Atom) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 v⦄ alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone v ⦃Q⦄ :=
  copied (alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => atom_clone a)
@[spec] theorem patterns_clone_spec (v : alloc.vec.Vec domain.Pattern) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 v⦄ alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone v ⦃Q⦄ :=
  copied (alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => pattern_clone a)
@[spec] theorem texts_clone_spec (v : alloc.vec.Vec name.Text) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 v⦄ alloc.vec.CloneVec.clone name.Text.Insts.CoreCloneClone v ⦃Q⦄ :=
  copied (alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => textClone a)

/-! ## Names -/

@[spec] theorem text_ne_spec (a b : name.Text) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 (!decide (a = b))⦄
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b ⦃Q⦄ := by
  apply copied
  rw [Primitives.trait_ne_exact]
  simp only [textEquality a b]

@[spec] theorem segments_spec (n : name.Name) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 n.segments⦄ name.Name.impl.segments n ⦃Q⦄ := copied (nameSegments n)
@[spec] theorem root_spec {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 ⟨alloc.vec.Vec.new _⟩⦄ name.Name.root ⦃Q⦄ := copied rfl
@[spec] theorem parent_spec (n : name.Name) : ⦃⌜True⌝⦄ name.Name.parent n
    ⦃⇓ p => ⌜weight p.segments.val ≤ weight n.segments.val⌝⦄ :=
  total_iff.mpr fun _ => ⟨_, nameParent n, weight_take_le _ _⟩
@[spec] theorem name_eq_spec (a b : name.Name) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 (decide (a.segments.val = b.segments.val))⦄
    name.Name.Insts.CoreCmpPartialEqName.eq a b ⦃Q⦄ := copied (nameEquality a b)
@[spec] theorem name_parse_spec (s : Slice Std.U8) :
    ⦃⌜True⌝⦄ name.Name.parse s ⦃⇓ _ => ⌜True⌝⦄ := by
  obtain ⟨r, h, _⟩ := NameParse.total utf8Test s
  exact total_iff.mpr fun _ => ⟨r, h, trivial⟩

@[spec] theorem matches_spec (p : domain.Pattern) (n : name.Name) :
    ⦃⌜True⌝⦄ domain.Pattern.matches p n ⦃⇓ b => ⌜b = true ↔ Hierarchy.Binds p n⌝⦄ :=
  total_iff.mpr fun _ => Hierarchy.pattern_matches p n

@[spec] theorem overlaps_spec (p q : domain.Pattern) :
    ⦃⌜True⌝⦄ domain.Pattern.overlaps p q ⦃⇓ _ => ⌜True⌝⦄ :=
  total_iff.mpr fun _ => have ⟨b, h, _⟩ := Hierarchy.pattern_overlaps p q; ⟨b, h, trivial⟩

@[spec] theorem pattern_parent_spec (p : domain.Pattern) :
    ⦃⌜True⌝⦄ descriptor.geometry.Pattern.parent p
    ⦃⇓ q => ⌜q.atoms.val.length ≤ p.atoms.val.length⌝⦄ :=
  total_iff.mpr fun _ => ⟨_, pattern_parent p, List.length_take_le' ..⟩

@[spec] theorem text_join_spec (a : name.Text) (s : Str) (b : name.Text) :
    ⦃⌜a.val.length + s.bytes.val.length + b.val.length < UScalarTy.Usize.size⌝⦄
    name.Text.join a s b
    ⦃⇓ r => ⌜r.val = a.val ++ s.bytes.val ++ b.val⌝⦄ :=
  total_iff.mpr fun h => Text.join a s b h

@[spec] theorem parts_spec (t : name.Text) :
    ⦃⌜t.val.length + 1 < UScalarTy.Usize.size⌝⦄ name.Text.parts t
    ⦃⇓ out => ⌜weight out.val = t.val.length + 1⌝⦄ := by
  refine total_iff.mpr fun room => total (P := True) ?_ trivial
  have walk := loop_total
    (body := fun (s : core.slice.iter.Iter Std.U8 × alloc.vec.Vec name.Text × alloc.vec.Vec Std.U8) =>
      name.Text.parts_loop.body s.1 s.2.1 s.2.2)
    (fun s => weight s.2.1.val + s.2.2.val.length + s.1.remaining.length = t.val.length)
    (fun s => s.1.remaining.length)
    (fun r => weight r.1.val + r.2.val.length = t.val.length)
    (by
      rintro ⟨it, parts, cur⟩ inv
      dsimp only at inv ⊢
      unfold name.Text.parts_loop.body
      mvcgen <;> grind)
    (⟨t.val⟩, alloc.vec.Vec.new _, alloc.vec.Vec.new _) (by simp) (Nat.lt_succ_self _)
  unfold name.Text.parts name.Text.parts_loop
  mvcgen [walk] <;> grind

/-! ## Indirect prefixes -/

@[spec] theorem names_segments_spec (n : name.Name) (segments : Slice name.Text) :
    ⦃⌜True⌝⦄ alias.names_segments n segments ⦃⇓ _ => ⌜True⌝⦄ := by
  have len := n.segments.bound
  have walk (same : n.segments.val.length = segments.val.length) := loop_total
    (body := fun i => alias.names_segments_loop.body segments n.segments i)
    (fun i => i.val ≤ n.segments.val.length) (fun i => n.segments.val.length - i.val)
    (fun _ => True)
    (by
      intro i hi
      unfold alias.names_segments_loop.body
      mvcgen <;> grind)
    ⟨0, by decide⟩ (by simp) (by simp only [LoopBound.steps]; grind)
  unfold alias.names_segments alias.names_segments_loop
  mvcgen [walk] <;> grind

@[spec] theorem find_spec (aliases : Slice alias.Alias) (written canonical : Slice name.Text) :
    ⦃⌜True⌝⦄ alias.find aliases written canonical
    ⦃⇓ r => ⌜∀ a, r = some a → a ∈ aliases.val⌝⦄ := by
  have walk := loop_total (body := fun it => alias.find_loop.body written canonical it)
    (fun it => ∀ a ∈ it.remaining, a ∈ aliases.val) (fun it => it.remaining.length)
    (fun r => ∀ a, r = some a → a ∈ aliases.val)
    (by
      intro it inv
      unfold alias.find_loop.body
      mvcgen <;> grind)
    ⟨aliases.val⟩ (fun _ h => h) (Nat.lt_succ_self _)
  exact walk

@[spec] theorem copy_segments_spec (segments : Slice name.Text) :
    ⦃⌜True⌝⦄ alias.copy_segments segments ⦃⇓ out => ⌜out.val = segments.val⌝⦄ := by
  have len := segments.bound
  have walk := loop_total
    (body := fun (s : core.slice.iter.Iter name.Text × alloc.vec.Vec name.Text) =>
      alias.copy_segments_loop.body s.1 s.2)
    (fun s => s.2.val ++ s.1.remaining = segments.val) (fun s => s.1.remaining.length)
    (fun out => out.val = segments.val)
    (by
      rintro ⟨it, copy⟩ inv
      dsimp only at inv ⊢
      have total := congrArg List.length inv
      unfold alias.copy_segments_loop.body
      mvcgen <;> grind)
    (⟨segments.val⟩, alloc.vec.Vec.new _) (by simp) (Nat.lt_succ_self _)
  exact walk

@[spec] theorem alias_step_spec (aliases : Slice alias.Alias) (written : Slice name.Text)
    (state : alias.Resolution) :
    ⦃⌜Aliases aliases.val ∧ state.missing = none⌝⦄ alias.step aliases written state
    ⦃⇓ r => ⌜(r.segments = state.segments ∨
        (r.missing = none ∧ weight r.segments.val ≤ nameWeight))⌝⦄ := by
  refine total_iff.mpr fun ⟨short, seen⟩ => total (P := True) ?_ trivial
  unfold Aliases at short
  unfold alias.step
  mvcgen <;> grind

/-- What is left to write out after resolving a name. -/
structure Resolved (supplied : List name.Text) (segments : List name.Text)
    (missing : Option Std.Usize) : Prop where
  small : weight segments ≤ nameWeight + weight supplied
  inside : ∀ i, missing = some i → i.val < segments.length

@[spec] theorem resolve_spec (aliases : Slice alias.Alias) (supplied : Slice name.Text) :
    ⦃⌜Aliases aliases.val ∧ Fits (weight supplied.val)⌝⦄ alias.resolve aliases supplied
    ⦃⇓ r => ⌜Resolved supplied.val r.segments.val r.missing⌝⦄ := by
  refine total_iff.mpr fun ⟨short, room⟩ => total (P := True) ?_ trivial
  rw [fits_iff] at room
  have len := supplied.bound
  have walk := loop_total
    (body := fun (s : alloc.vec.Vec name.Text × Bool × Bool × Option Std.Usize ×
        alloc.vec.Vec name.Text × Std.Usize) =>
      alias.resolve_loop.body aliases supplied s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
    (fun s => s.2.2.2.2.2.val ≤ supplied.val.length ∧ s.2.2.2.2.1.val.length = s.2.2.2.2.2.val ∧
      weight s.1.val ≤ nameWeight + weight (supplied.val.take s.2.2.2.2.2.val) ∧
      ∀ i, s.2.2.2.1 = some i → i.val < s.1.val.length)
    (fun s => supplied.val.length - s.2.2.2.2.2.val)
    (fun r => Resolved supplied.val r.1.val r.2.2.2)
    (by
      rintro ⟨v, b, b1, o, written, i⟩ ⟨hi, hw, small, inside⟩
      dsimp only at hi hw small inside ⊢
      have next := fun t => weight_take_succ (xs := supplied.val) (i := i.val) (t := t)
      have now := weight_take_le supplied.val i.val
      have later := weight_take_le supplied.val (i.val + 1)
      have wide : nameWeight = 65537 := rfl
      unfold alias.resolve_loop.body
      mvcgen <;> grind [Resolved])
    (alloc.vec.Vec.new _, false, true, none, alloc.vec.Vec.new _, ⟨0, by decide⟩) (by simp)
    (by simp only [LoopBound.steps]; grind)
  unfold alias.resolve alias.resolve_loop
  mvcgen [walk] <;> grind

@[spec] theorem alias_join_spec (segments : Slice name.Text) :
    ⦃⌜weight segments.val < UScalarTy.Usize.size⌝⦄ alias.join segments
    ⦃⇓ r => ⌜r.val.length ≤ weight segments.val⌝⦄ := by
  refine total_iff.mpr fun room => total (P := True) ?_ trivial
  have len := segments.bound
  have walk (first : name.Text) (empty : first.val = []) := loop_total
    (body := fun (s : name.Text × Std.Usize) => alias.join_loop.body segments s.1 s.2)
    (fun s => s.2.val ≤ segments.val.length ∧
      s.1.val.length + (if s.2.val = 0 then 0 else 1) ≤ weight (segments.val.take s.2.val))
    (fun s => segments.val.length - s.2.val)
    (fun r => r.val.length ≤ weight segments.val)
    (by
      rintro ⟨joined, i⟩ ⟨hi, small⟩
      dsimp only at hi small ⊢
      have next := fun t => weight_take_succ (xs := segments.val) (i := i.val) (t := t)
      have now := weight_take_le segments.val i.val
      have later := weight_take_le segments.val (i.val + 1)
      have zero : i.val = 0 → i = ⟨0, by decide⟩ := fun e => UScalar.val_inj e
      have one : (Str.ofBytes [47]).bytes.val.length = 1 := rfl
      unfold alias.join_loop.body
      mvcgen <;> grind)
    (first, ⟨0, by decide⟩) (by simp [empty])
    (by simp only [LoopBound.steps]; grind)
  unfold alias.join alias.join_loop
  mvcgen [walk]

/-! ## Placing a name in the binding's patterns -/

@[spec] theorem segment_spec (s : Slice Std.U8) :
    ⦃⌜True⌝⦄ name.valid_segment s ⦃⇓ b => ⌜b = true ↔ Segment s.val⌝⦄ :=
  total_iff.mpr fun _ => segmentTest s

@[spec] theorem allowed_spec (open_ : Slice name.Text) (t : name.Text) :
    ⦃⌜True⌝⦄ request.allowed open_ t ⦃⇓ _ => ⌜True⌝⦄ := by
  have walk := loop_total (body := fun it => request.allowed_loop.body t it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by
      intro it _
      unfold request.allowed_loop.body
      mvcgen <;> grind)
    ⟨open_.val⟩ trivial (Nat.lt_succ_self _)
  exact walk

@[spec] theorem restrict_spec (p : domain.Pattern) (parts open_ : Slice name.Text) :
    ⦃⌜True⌝⦄ request.restrict p parts open_ ⦃⇓ _ => ⌜True⌝⦄ := by
  have len := p.atoms.bound
  have walk (same : parts.val.length = p.atoms.val.length) := loop_total
    (body := fun (s : core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Atom) =>
      request.restrict_loop.body p.atoms open_ s.1 s.2)
    (fun s => s.2.val.length + s.1.remaining.length = p.atoms.val.length)
    (fun s => s.1.remaining.length) (fun _ => True)
    (by
      rintro ⟨it, atoms⟩ inv
      dsimp only at inv ⊢
      unfold request.restrict_loop.body
      mvcgen <;> grind)
    (⟨parts.val⟩, alloc.vec.Vec.new _) (by simpa using same) (Nat.lt_succ_self _)
  unfold request.restrict request.restrict_loop
  mvcgen [walk] <;> grind

@[spec] theorem widen_spec (p : domain.Pattern) (segments : Slice name.Text) (i : Std.Usize) :
    ⦃⌜True⌝⦄ request.widen p segments i ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.widen
  mvcgen <;> grind

@[spec] theorem root_parent_spec (ps : Slice domain.Pattern) :
    ⦃⌜True⌝⦄ request.root_parent ps ⦃⇓ _ => ⌜True⌝⦄ := by
  have walk := loop_total (body := fun it => request.root_parent_loop.body it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by
      intro it _
      unfold request.root_parent_loop.body
      mvcgen <;> grind)
    ⟨ps.val⟩ trivial (Nat.lt_succ_self _)
  exact walk

@[spec] theorem concrete_spec (ps : Slice domain.Pattern) (n : name.Name) :
    ⦃⌜True⌝⦄ request.concrete ps n ⦃⇓ _ => ⌜True⌝⦄ := by
  have walk := loop_total (body := fun it => request.concrete_loop.body n it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by
      intro it _
      unfold request.concrete_loop.body
      mvcgen <;> grind)
    ⟨ps.val⟩ trivial (Nat.lt_succ_self _)
  exact walk

@[spec] theorem locate_spec (b : descriptor.Binding) (supplied : name.Text) :
    ⦃⌜supplied.val.length + 1 < UScalarTy.Usize.size⌝⦄ request.locate b supplied
    ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun room => total (P := True) ?_ trivial
  have walk (parts) := loop_total
    (body := fun it => request.locate_loop.body b.wildcard_variables parts it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by
      intro it _
      unfold request.locate_loop.body
      mvcgen <;> grind)
    ⟨b.patterns.deref.val⟩ trivial (Nat.lt_succ_self _)
  unfold request.locate request.locate_loop
  mvcgen [walk] <;> grind

@[spec] theorem candidates_spec (b : descriptor.Binding) (segments : Slice name.Text)
    (missing : Std.Usize) :
    ⦃⌜missing.val < segments.val.length⌝⦄ request.candidates b segments missing
    ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun inside => total (P := True) ?_ trivial
  have len := segments.bound
  have count := b.patterns.bound
  have ranges (widened) := loop_total
    (body := fun (s : core.slice.iter.Iter domain.Pattern × alloc.vec.Vec domain.Pattern) =>
      request.candidates_loop0_loop0.body missing widened s.1 s.2)
    (fun s => s.2.val.length + s.1.remaining.length ≤ b.patterns.val.length)
    (fun s => s.1.remaining.length) (fun _ => True)
    (by
      rintro ⟨it, out⟩ inv
      dsimp only at inv ⊢
      unfold request.candidates_loop0_loop0.body
      mvcgen <;> grind)
    (⟨b.patterns.deref.val⟩, alloc.vec.Vec.new _) (by simp) (Nat.lt_succ_self _)
  have every (out : alloc.vec.Vec domain.Pattern) (none : out.val = []) := loop_total
    (body := fun (s : core.slice.iter.Iter domain.Pattern × alloc.vec.Vec domain.Pattern) =>
      request.candidates_loop0_loop1.body s.1 s.2)
    (fun s => s.2.val.length + s.1.remaining.length ≤ b.patterns.val.length)
    (fun s => s.1.remaining.length) (fun _ => True)
    (by
      rintro ⟨it, out⟩ inv
      dsimp only at inv ⊢
      unfold request.candidates_loop0_loop1.body
      mvcgen <;> grind)
    (⟨b.patterns.deref.val⟩, out) (by simp [none]) (Nat.lt_succ_self _)
  have walk := loop_total
    (body := fun (s : alloc.vec.Vec name.Text × Std.Usize) =>
      request.candidates_loop0.body b segments missing s.1 s.2)
    (fun s => s.2.val ≤ segments.val.length ∧ s.1.val.length = s.2.val)
    (fun s => segments.val.length - s.2.val) (fun _ => True)
    (by
      rintro ⟨widened, i⟩ ⟨hi, same⟩
      dsimp only at hi same ⊢
      unfold request.candidates_loop0.body request.candidates_loop0_loop0
        request.candidates_loop0_loop1
      mvcgen [ranges, every] <;> grind)
    (alloc.vec.Vec.new _, ⟨0, by decide⟩) (by simp)
    (by simp only [LoopBound.steps]; grind)
  exact walk

@[spec] theorem resolve_name_spec (b : descriptor.Binding) (supplied : name.Text)
    (aliases : Slice alias.Alias) :
    ⦃⌜Aliases aliases.val ∧ Fits (supplied.val.length + 1)⌝⦄
    request.resolve_name b supplied aliases ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun ⟨short, room⟩ => total (P := True) ?_ trivial
  have wide : nameWeight = 65537 := rfl
  have fits := room
  rw [fits_iff] at room
  unfold request.resolve_name
  mvcgen <;> grind [Resolved]

/-! ## The target a check is made against -/

@[spec] theorem parent_patterns_spec (ps : Slice domain.Pattern) :
    ⦃⌜True⌝⦄ request.parent_patterns ps ⦃⇓ out => ⌜out.val.length ≤ ps.val.length⌝⦄ := by
  have len := ps.bound
  have seen (out : alloc.vec.Vec domain.Pattern) (parent : domain.Pattern) := loop_total
    (body := fun j => request.parent_patterns_loop0_loop0.body out parent j)
    (fun j => j.val ≤ out.val.length) (fun j => out.val.length - j.val) (fun _ => True)
    (by
      intro j hj
      have len := out.bound
      unfold request.parent_patterns_loop0_loop0.body
      mvcgen
      all_goals first | grind | trace_state)
    ⟨0, by decide⟩ (by simp) (by simp only [LoopBound.steps]; grind [out.bound])
  have walk := loop_total
    (body := fun (s : alloc.vec.Vec domain.Pattern × Std.Usize) =>
      request.parent_patterns_loop0.body ps s.1 s.2)
    (fun s => s.2.val ≤ ps.val.length ∧ s.1.val.length ≤ s.2.val)
    (fun s => ps.val.length - s.2.val) (fun out => out.val.length ≤ ps.val.length)
    (by
      rintro ⟨out, i⟩ ⟨hi, few⟩
      dsimp only at hi few ⊢
      unfold request.parent_patterns_loop0.body request.parent_patterns_loop0_loop0
      mvcgen [seen] <;> grind)
    (alloc.vec.Vec.new _, ⟨0, by decide⟩) (by simp)
    (by simp only [LoopBound.steps]; grind)
  exact walk

@[spec] theorem parent_of_address_spec (a : request.Address) (ps : Slice domain.Pattern) :
    ⦃⌜True⌝⦄ request.parent_of_address a ps ⦃⇓ _ => ⌜True⌝⦄ := by
  have placed (parent : name.Name) := loop_total
    (body := fun it => request.parent_of_address_loop0.body parent it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by
      intro it _
      unfold request.parent_of_address_loop0.body
      mvcgen <;> grind)
    ⟨ps.val⟩ trivial (Nat.lt_succ_self _)
  have lifted (ranges : alloc.vec.Vec domain.Pattern) := loop_total
    (body := fun (s : core.slice.iter.Iter domain.Pattern × alloc.vec.Vec domain.Pattern) =>
      request.parent_of_address_loop1.body s.1 s.2)
    (fun s => s.2.val.length + s.1.remaining.length = ranges.val.length)
    (fun s => s.1.remaining.length) (fun _ => True)
    (by
      rintro ⟨it, out⟩ inv
      have len := ranges.bound
      dsimp only at inv ⊢
      unfold request.parent_of_address_loop1.body
      mvcgen <;> grind)
    (⟨ranges.val⟩, alloc.vec.Vec.new _) (by simp) (Nat.lt_succ_self _)
  unfold request.parent_of_address request.parent_of_address_loop0 request.parent_of_address_loop1
  mvcgen [placed, lifted]

@[spec] theorem target_address_spec (b : descriptor.Binding) (a : request.Address) :
    ⦃⌜True⌝⦄ request.target_address b a ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.target_address
  mvcgen

/-! ## A check -/

/-- A check reports the permission and the name it was made from. -/
def Made (p : descriptor.Permission) (supplied : List Std.U8) (c : request.Check) : Prop :=
  c.permission = p ∧ c.reported = p.key ∧ c.supplied.val = supplied

@[spec] theorem bind_one_spec (m : request.Message) (b : descriptor.Binding)
    (p : descriptor.Permission) (supplied : name.Text) (aliases : Slice alias.Alias) :
    ⦃⌜Aliases aliases.val ∧ Fits (supplied.val.length + 1)⌝⦄
    request.bind_one m b p supplied aliases ⦃⇓ c => ⌜Made p supplied.val c⌝⦄ := by
  refine total_iff.mpr fun ⟨short, room⟩ => total (P := True) ?_ trivial
  unfold request.bind_one
  mvcgen <;> grind [Made]

end AuthzProof.RequestAddress
