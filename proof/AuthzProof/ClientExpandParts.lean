module
public import AuthzProof.PolicyGeometry
public import AuthzProof.ProjectionClaims

/-! §4.1, §4.4. The checks a client makes on one claim of a context before it
    believes it: where the claim sits, which of its keys the client knows, and
    whether two claims could disagree about one target. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ClientExpand
open Triple Grants Hierarchy ContextProjectionGeometry

theorem yes {P : Prop} (h : P) : true = true ↔ P := ⟨fun _ => h, fun _ => rfl⟩
theorem no {P : Prop} (h : ¬ P) : false = true ↔ P := ⟨Bool.noConfusion, fun p => (h p).elim⟩

/-! ## Reading a slice by index -/

/-- A loop that walks a slice by index and stops at the first element with `P`. -/
theorem index_scan {α β : Type} (xs : Slice α) (body : Std.Usize → Result (ControlFlow Std.Usize β)) (P : α → Prop)
    (yes : α → β) (no : β) (stop : ∀ i : Std.Usize, ¬ i < Slice.len xs → body i = .ok (.done no))
    (turn : ∀ (i : Std.Usize) (x : α), i < Slice.len xs → x ∈ xs.val → Slice.index_usize xs i = .ok x →
      (P x ∧ body i = .ok (.done (yes x))) ∨
      (¬ P x ∧ body i = (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont j))) :
    ∃ r, loop body (⟨0, by decide⟩ : Std.Usize) = .ok r ∧
      ((∃ x, Scan.First P xs.val x ∧ r = yes x) ∨ ((∀ x ∈ xs.val, ¬ P x) ∧ r = no)) := by
  have fits := xs.bound
  refine total (loop_total (body := body)
    (fun i => i.val ≤ xs.val.length ∧ ∀ x ∈ xs.val.take i.val, ¬ P x) (fun i => xs.val.length - i.val)
    _ ?_ _ ⟨Nat.zero_le _, by simp⟩ (by change xs.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro i ⟨le, clear⟩
  refine total_iff.mpr fun _ => ?_
  by_cases more : i.val < xs.val.length
  · have h : i < Slice.len xs := by change i.val < (Slice.len xs).val; simpa using more
    rcases turn i xs.val[i.val] h (List.getElem_mem more) (Slice.index_usize_of_lt xs i more) with ⟨hit, run⟩ | ⟨miss, run⟩
    · refine ⟨_, run, .inl ⟨_, ⟨hit, xs.val.take i.val, xs.val.drop (i.val + 1), ?_, clear⟩, rfl⟩⟩
      rw [← List.drop_eq_getElem_cons more, List.take_append_drop]
    · have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
      rw [run, add, bind_ok]
      refine ⟨_, rfl, ⟨by dsimp only; omega, fun x m => ?_⟩, by dsimp only; omega⟩
      dsimp only at m
      rw [List.take_succ_eq_append_getElem more, List.mem_append, List.mem_singleton] at m
      exact m.elim (clear x) (fun e => e ▸ miss)
  · refine ⟨_, stop i (by change ¬ i.val < (Slice.len xs).val; simpa using more), .inr ⟨?_, rfl⟩⟩
    rwa [List.take_of_length_le (by omega)] at clear

/-- The loop that looks for an element. -/
theorem index_any {α : Type} (xs : Slice α) (body : Std.Usize → Result (ControlFlow Std.Usize Bool)) (P : α → Prop)
    (stop : ∀ i : Std.Usize, ¬ i < Slice.len xs → body i = .ok (.done false))
    (turn : ∀ (i : Std.Usize) (x : α), i < Slice.len xs → x ∈ xs.val → Slice.index_usize xs i = .ok x →
      ∃ b, (b = true ↔ P x) ∧ body i = if b then .ok (.done true)
        else (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont j)) :
    Tests (loop body (⟨0, by decide⟩ : Std.Usize)) (∃ x ∈ xs.val, P x) := by
  obtain ⟨r, run, law⟩ := index_scan xs body P (fun _ => true) false stop fun i x h m at_ => by
    obtain ⟨b, meaning, go⟩ := turn i x h m at_
    cases b with
    | true => exact .inl ⟨meaning.mp rfl, go⟩
    | false => exact .inr ⟨fun p => (Bool.noConfusion (meaning.mpr p)), go⟩
  refine ⟨r, run, ?_⟩
  rcases law with ⟨x, first, rfl⟩ | ⟨clear, rfl⟩
  · exact yes ⟨x, first.mem, first.1⟩
  · exact no fun ⟨x, m, p⟩ => clear x m p

/-- The loop that insists on every element. -/
theorem index_all {α : Type} (xs : Slice α) (body : Std.Usize → Result (ControlFlow Std.Usize Bool)) (P : α → Prop)
    (stop : ∀ i : Std.Usize, ¬ i < Slice.len xs → body i = .ok (.done true))
    (turn : ∀ (i : Std.Usize) (x : α), i < Slice.len xs → x ∈ xs.val → Slice.index_usize xs i = .ok x →
      ∃ b, (b = true ↔ P x) ∧ body i = if b then (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont j)
        else .ok (.done false)) :
    Tests (loop body (⟨0, by decide⟩ : Std.Usize)) (∀ x ∈ xs.val, P x) := by
  obtain ⟨r, run, law⟩ := index_scan xs body (fun x => ¬ P x) (fun _ => false) true stop fun i x h m at_ => by
    obtain ⟨b, meaning, go⟩ := turn i x h m at_
    cases b with
    | true => exact .inr ⟨fun no => no (meaning.mp rfl), go⟩
    | false => exact .inl ⟨fun p => (Bool.noConfusion (meaning.mpr p)), go⟩
  refine ⟨r, run, ?_⟩
  rcases law with ⟨x, first, rfl⟩ | ⟨clear, rfl⟩
  · exact no fun all => first.1 (all x first.mem)
  · exact yes fun x m => Classical.not_not.mp (clear x m)

/-! ## What the client knows about a key -/

/-- The descriptor entry a key names. -/
abbrev Entry (cat : descriptor.Catalog) (key : Str) : descriptor.Key → Prop :=
  Scan.First (fun k => k.permission.key = key) cat.keys.val

def Known (cat : descriptor.Catalog) (key : Str) : Prop := ∃ k ∈ cat.keys.val, k.permission.key = key

/-- The key can bind at this place: some pattern of it starts here. -/
def Fits (k : descriptor.Key) (n : name.Name) : Prop := ∃ p ∈ k.patterns.val, PrefixCompatible p n

theorem known_entry {cat key e} (h : Entry cat key e) : Known cat key := ⟨e, h.mem, h.1⟩

theorem key_exists (cat : descriptor.Catalog) (key : Str) : Tests (client.key_exists cat key) (Known cat key) := by
  obtain ⟨r, run, law⟩ := Lookup.key cat key
  refine ⟨r.isSome, by simp only [client.key_exists, alloc.string.String.deref, alloc.string.String.as_str, bind_ok, run]; rfl, ?_⟩
  cases r with
  | none => exact no fun ⟨k, m, e⟩ => law k m e
  | some e => exact yes (known_entry law)

theorem entry_fits (k : descriptor.Key) (n : name.Name) : Tests (descriptor.Key.prefix_compatible k n) (Fits k n) := by
  refine Scan.any (descriptor.Key.prefix_compatible_loop.body n) (fun p => PrefixCompatible p n) rfl ?_ k.patterns.val
  exact fun p _ => Tests.step (pattern_prefix_compatible p n)

/-- An unknown key says nothing about where it may sit. -/
theorem key_in_hierarchy (cat : descriptor.Catalog) (key : Str) (n : name.Name) :
    Tests (client.key_in_hierarchy cat key n) (∀ e, Entry cat key e → Fits e n) := by
  obtain ⟨r, run, law⟩ := Lookup.key cat key
  unfold client.key_in_hierarchy
  simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, run]
  cases r with
  | none => exact ⟨true, rfl, yes fun e h => (law e h.mem h.1).elim⟩
  | some e =>
    obtain ⟨b, go, meaning⟩ := entry_fits e n
    exact ⟨b, go, meaning.trans ⟨fun f e' h => Scan.First.unique (show Entry cat key e from law) h ▸ f, fun all => all e law⟩⟩

/-- The arm of a scope matches what the descriptors say of its name. -/
def Placed (cat : descriptor.Catalog) : context.Scope → Prop
  | .Root => True
  | .Resource n => IsResource cat n
  | .Collection n => IsCollection cat n

theorem scope_valid (cat : descriptor.Catalog) (s : context.Scope) : Tests (client.scope_valid cat s) (Placed cat s) := by
  cases s with
  | Root => exact ⟨true, rfl, by simp [Placed]⟩
  | Resource n => exact catalog_is_resource cat n
  | Collection n => exact is_collection cat n

theorem scope_name (s : context.Scope) : client.scope_name s = .ok (ScopeName s) := by
  cases s <;> simp [client.scope_name, ScopeName, nameRoot, nameClone]

def Beneath (scope hole : name.Name) : Prop :=
  scope.segments.val.length < hole.segments.val.length ∧ Covers scope hole

theorem hole_strictly_under (scope hole : name.Name) : Tests (client.hole_strictly_under scope hole) (Beneath scope hole) := by
  obtain ⟨b, run, law⟩ := prefixTest scope hole
  have cmp : Slice.len hole.segments > Slice.len scope.segments ↔ scope.segments.val.length < hole.segments.val.length := by
    change (Slice.len scope.segments).val < (Slice.len hole.segments).val ↔ _; rw [Slice.len_val, Slice.len_val]
  unfold client.hole_strictly_under
  simp only [nameSegments, bind_ok, cmp]
  by_cases h : scope.segments.val.length < hole.segments.val.length
  · exact ⟨b, by rw [ite_eq_left h]; exact run, by simp [Beneath, h, law]⟩
  · exact ⟨false, by rw [ite_eq_right h], by simp [Beneath, h]⟩

/-! ## One claim -/

theorem holes_structurally_valid (scope : name.Name) (holes : Slice context.Scope) :
    Tests (client.holes_structurally_valid scope holes (⟨0, by decide⟩ : Std.Usize)) (∀ h ∈ holes.val, Beneath scope (ScopeName h)) := by
  refine index_all holes _ _ (fun i h => by simp only [client.holes_structurally_valid_loop.body, h, ↓reduceIte]) fun i x h _ at_ => ?_
  obtain ⟨b, run, law⟩ := hole_strictly_under scope (ScopeName x)
  refine ⟨b, law, ?_⟩
  simp only [client.holes_structurally_valid_loop.body, h, ↓reduceIte, at_, bind_ok, scope_name, run]

theorem scope_arm_valid (cat : descriptor.Catalog) (scope : context.Scope) (holes : Slice context.Scope) :
    Tests (client.scope_arm_valid cat scope holes (⟨0, by decide⟩ : Std.Usize)) (Placed cat scope ∧ ∀ h ∈ holes.val, Placed cat h) := by
  obtain ⟨a, first, meaning⟩ := scope_valid cat scope
  obtain ⟨b, rest, law⟩ : Tests (client.scope_arm_valid_loop cat holes (⟨0, by decide⟩ : Std.Usize)) (∀ h ∈ holes.val, Placed cat h) := by
    refine index_all holes _ _ (fun i h => by simp only [client.scope_arm_valid_loop.body, h, ↓reduceIte]) fun i x h _ at_ => ?_
    obtain ⟨b, run, law⟩ := scope_valid cat x
    exact ⟨b, law, by simp only [client.scope_arm_valid_loop.body, h, ↓reduceIte, at_, bind_ok, run]⟩
  unfold client.scope_arm_valid
  rw [first, bind_ok]
  cases a with
  | true => exact ⟨b, rest, by rw [law]; exact ⟨fun h => ⟨meaning.mp rfl, h⟩, And.right⟩⟩
  | false => exact ⟨false, rfl, no fun h => Bool.noConfusion (meaning.mpr h.1)⟩

theorem any_known_key (cat : descriptor.Catalog) (keys : Slice Str) :
    Tests (client.any_known_key cat keys (⟨0, by decide⟩ : Std.Usize)) (∃ k ∈ keys.val, Known cat k) := by
  refine index_any keys _ _ (fun i h => by simp only [client.any_known_key_loop.body, h, ↓reduceIte]) fun i x h _ at_ => ?_
  obtain ⟨b, run, law⟩ := key_exists cat x
  exact ⟨b, law, by simp only [client.any_known_key_loop.body, h, ↓reduceIte, at_, bind_ok, run]⟩

/-- The key can bind at the claim's scope and at each of its holes. -/
def Sits (cat : descriptor.Catalog) (scope : name.Name) (holes : List context.Scope) (key : Str) : Prop :=
  ∀ e, Entry cat key e → Fits e scope ∧ ∀ h ∈ holes, Fits e (ScopeName h)

theorem key_reaches_holes (cat : descriptor.Catalog) (key : Str) (holes : Slice context.Scope) (scope : name.Name) :
    Tests (client.key_reaches_holes cat key holes scope (⟨0, by decide⟩ : Std.Usize)) (Sits cat scope holes.val key) := by
  obtain ⟨a, first, meaning⟩ := key_in_hierarchy cat key scope
  obtain ⟨b, rest, law⟩ : Tests (client.key_reaches_holes_loop cat key holes (⟨0, by decide⟩ : Std.Usize))
      (∀ h ∈ holes.val, ∀ e, Entry cat key e → Fits e (ScopeName h)) := by
    refine index_all holes _ _ (fun i h => by simp only [client.key_reaches_holes_loop.body, h, ↓reduceIte]) fun i x h _ at_ => ?_
    obtain ⟨b, run, law⟩ := key_in_hierarchy cat key (ScopeName x)
    exact ⟨b, law, by simp only [client.key_reaches_holes_loop.body, h, ↓reduceIte, at_, bind_ok, scope_name, run]⟩
  unfold client.key_reaches_holes
  rw [first, bind_ok]
  cases a with
  | true => exact ⟨b, rest, law.trans ⟨fun h e m => ⟨meaning.mp rfl e m, fun x mx => h x mx e m⟩, fun h x mx e m => (h e m).2 x mx⟩⟩
  | false => exact ⟨false, rfl, no fun h => Bool.noConfusion (meaning.mpr fun e m => (h e m).1)⟩

theorem keys_valid_for_group (cat : descriptor.Catalog) (scope : name.Name) (holes : Slice context.Scope) (keys : Slice Str) :
    Tests (client.keys_valid_for_group cat scope holes keys (⟨0, by decide⟩ : Std.Usize)) (∀ k ∈ keys.val, Sits cat scope holes.val k) := by
  refine index_all keys _ _ (fun i h => by simp only [client.keys_valid_for_group_loop.body, h, ↓reduceIte]) fun i x h _ at_ => ?_
  obtain ⟨a, knows, known⟩ := key_exists cat x
  obtain ⟨b, run, law⟩ := key_reaches_holes cat x holes scope
  simp only [client.keys_valid_for_group_loop.body, h, ↓reduceIte, at_, bind_ok, knows, run]
  cases a with
  | true => exact ⟨b, law, rfl⟩
  | false => exact ⟨true, yes fun e m => Bool.noConfusion (known.mpr (known_entry m)), rfl⟩

/-- **A claim a client may believe** (§4.1): at or below the anchor, with each
    hole strictly inside it. Known keys must be able to bind there. A
    grant-shaped claim only ever allows, and has no holes. -/
structure Sound (cat : descriptor.Catalog) (profile : context.Profile) (anchor : name.Name) (g : context.Group)
    (keys : List Str) : Prop where
  below : Covers anchor (ScopeName g.scope)
  plain : profile = .GrantShaped → g.kind = .Allow ∧ g.holes.val = []
  inside : ∀ h ∈ g.holes.val, Beneath (ScopeName g.scope) (ScopeName h)
  placed : (∃ k ∈ keys, Known cat k) → Placed cat g.scope ∧ ∀ h ∈ g.holes.val, Placed cat h
  sits : ∀ k ∈ keys, Sits cat (ScopeName g.scope) g.holes.val k

theorem kind_differs (a b : context.Kind) :
    Tests (core.cmp.PartialEq.ne.trait_default context.Kind.Insts.CoreCmpPartialEqKind a b) (a ≠ b) := by
  cases a <;> cases b <;> first | exact ⟨false, rfl, no (· rfl)⟩ | exact ⟨true, rfl, yes (by simp)⟩

theorem context_group_valid (cat : descriptor.Catalog) (profile : context.Profile) (anchor : name.Name) (g : context.Group)
    (keys : Slice Str) : Tests (client.context_group_valid cat profile anchor g keys) (Sound cat profile anchor g keys.val) := by
  obtain ⟨b1, r1, l1⟩ := prefixTest anchor (ScopeName g.scope)
  obtain ⟨b2, r2, l2⟩ := holes_structurally_valid (ScopeName g.scope) g.holes
  obtain ⟨b3, r3, l3⟩ := any_known_key cat keys
  obtain ⟨b4, r4, l4⟩ := scope_arm_valid cat g.scope g.holes
  obtain ⟨b5, r5, l5⟩ := keys_valid_for_group cat (ScopeName g.scope) g.holes keys
  obtain ⟨b6, r6, l6⟩ := ProjectionClaims.emptyTest g.holes
  have tail : Tests (do
      let b2 ← client.holes_structurally_valid (ScopeName g.scope) g.holes (⟨0, by decide⟩ : Std.Usize)
      if b2 then do
        let b3 ← client.any_known_key cat keys (⟨0, by decide⟩ : Std.Usize)
        if b3 then do
          let b4 ← client.scope_arm_valid cat g.scope g.holes (⟨0, by decide⟩ : Std.Usize)
          if b4 then client.keys_valid_for_group cat (ScopeName g.scope) g.holes keys (⟨0, by decide⟩ : Std.Usize)
          else .ok false
        else client.keys_valid_for_group cat (ScopeName g.scope) g.holes keys (⟨0, by decide⟩ : Std.Usize)
      else .ok false)
      ((∀ h ∈ g.holes.val, Beneath (ScopeName g.scope) (ScopeName h)) ∧
        ((∃ k ∈ keys.val, Known cat k) → Placed cat g.scope ∧ ∀ h ∈ g.holes.val, Placed cat h) ∧
        ∀ k ∈ keys.val, Sits cat (ScopeName g.scope) g.holes.val k) := by
    simp only [r2, r3, r4, r5, bind_ok, ← l2, ← l3, ← l4, ← l5]
    cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> exact ⟨_, rfl, by decide⟩
  obtain ⟨t, run, law⟩ := tail
  obtain ⟨b7, r7, l7⟩ := kind_differs g.kind .Allow
  unfold client.context_group_valid
  simp only [scope_name, r1, bind_ok, Vec.deref_eq, r6, r7]
  have whole : Sound cat profile anchor g keys.val ↔ Covers anchor (ScopeName g.scope) ∧
      (profile = .GrantShaped → g.kind = .Allow ∧ g.holes.val = []) ∧ t = true := by
    rw [law]; exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
  have l7 : b7 = false ↔ g.kind = .Allow := by cases b7 <;> simp_all
  rw [Tests, whole, ← l1, ← l6, ← l7]
  cases b1 with
  | false => exact ⟨false, rfl, no fun h => Bool.noConfusion h.1⟩
  | true =>
  cases profile with
  | ScopedClaims => exact ⟨t, run, by simp⟩
  | GrantShaped =>
    have same : context.Profile.Insts.CoreCmpPartialEqProfile.eq .GrantShaped .GrantShaped = .ok true := rfl
    simp only [same, bind_ok, ↓reduceIte]
    cases b7 with
    | true => exact ⟨false, rfl, no fun h => Bool.noConfusion (h.2.1 trivial).1⟩
    | false =>
    cases b6 with
    | false => exact ⟨false, rfl, no fun h => Bool.noConfusion (h.2.1 trivial).2⟩
    | true => exact ⟨t, run, by simp⟩

end AuthzProof.ClientExpand
