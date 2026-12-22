module
public import AuthzProof.Pattern
public import AuthzProof.Assignments
public import AuthzProof.CatalogFacts
public import AuthzProof.NameBytes

/-! §§3.3–3.6. A rule may be strictly below a boundary, at or
    above it, or in a different branch. As-written restrictions include
    equality, whereas the privacy test for crossing a boundary does not. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Grants
open Hierarchy

theorem reach : Expansion.Reachability := key_reaches

def Tests (x : Result Bool) (P : Prop) := ∃ b, x = .ok b ∧ (b = true ↔ P)

theorem Tests.same {x P Q} (t : Tests x P) (iff : P ↔ Q) : Tests x Q := by
  obtain ⟨b,run,spec⟩ := t;exact ⟨b,run,spec.trans iff⟩

theorem Tests.iff {x P} (t : Tests x P) : x = .ok true ↔ P := by
  obtain ⟨b,run,spec⟩ := t;rw [run,Result.ok.injEq,spec]

theorem Tests.pass {x P} (t : Tests x P) (h : P) : x = .ok true := t.iff.mpr h

theorem Tests.reject {x P} (t : Tests x P) (h : ¬ P) : x = .ok false := by
  obtain ⟨b,run,spec⟩ := t;rw [run,Bool.eq_false_iff.mpr (mt spec.mp h)]

theorem Tests.step {α : Type} {P : Prop} {x : Result Bool} {xs : List α} (t : Tests x P) :
    (P ∧ (x >>= fun b => if b then Result.ok (ControlFlow.done true)
      else Result.ok (ControlFlow.cont (⟨xs⟩ : core.slice.iter.Iter α))) = .ok (.done true)) ∨
    (¬ P ∧ (x >>= fun b => if b then Result.ok (ControlFlow.done true)
      else Result.ok (ControlFlow.cont (⟨xs⟩ : core.slice.iter.Iter α))) = .ok (.cont ⟨xs⟩)) := by
  obtain ⟨b,run,spec⟩ := t
  cases b
  · exact .inr ⟨mt spec.mpr Bool.false_ne_true,by rw [run];rfl⟩
  · exact .inl ⟨spec.mp rfl,by rw [run];rfl⟩

theorem in_domain (ps : Slice domain.Pattern) (s : name.Name) :
    Tests (domain.in_domain ps s) (∃ p ∈ ps.val, Binds p s) := by
  refine Scan.any (domain.in_domain_loop.body s) (fun p => Binds p s) rfl ?_ ps.val
  exact fun p _ => Tests.step (pattern_matches p s)

def ExtendsCollection (r : descriptor.Resource) (n : name.Name) :=
  ∃ p ∈ r.patterns.val, n.segments.val.length < p.atoms.val.length ∧ Reaches p n

def IsCollection (c : descriptor.Catalog) (n : name.Name) :=
  n.segments.val.length % 2 = 1 ∧ ∃ r ∈ c.resources.val, ExtendsCollection r n

theorem collection_at (r : descriptor.Resource) (n : name.Name) :
    Tests (descriptor.Resource.has_collection_at r n) (ExtendsCollection r n) := by
  refine Scan.any (descriptor.Resource.has_collection_at_loop.body n)
    (fun p => n.segments.val.length < p.atoms.val.length ∧ Reaches p n) rfl ?_ r.patterns.val
  intro p xs
  have lt : Slice.len n.segments < alloc.vec.Vec.len p.atoms ↔ n.segments.val.length < p.atoms.val.length := by
    rw [ShapeBound.below,Slice.len_val]
  obtain ⟨b,call,law⟩ := pattern_reaches p n
  simp only [descriptor.Resource.has_collection_at_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
    nameSegments,bind_ok,call,← law,← lt]
  by_cases h : Slice.len n.segments < alloc.vec.Vec.len p.atoms <;> cases b <;> simp [h]

theorem is_collection (c : descriptor.Catalog) (n : name.Name) :
    Tests (descriptor.Catalog.is_collection c n) (IsCollection c n) := by
  have scan := Scan.any (descriptor.Catalog.is_collection_loop.body n)
    (fun r => ExtendsCollection r n) rfl (fun r _ => Tests.step (collection_at r n)) c.resources.val
  let two : Std.Usize := ⟨2,by decide⟩
  have rem := UScalar.mod_of_ne_zero (Slice.len n.segments) two (by decide)
  have even : (⟨(Slice.len n.segments).val % two.val,Nat.lt_of_le_of_lt (Nat.mod_le ..) n.segments.len.bound⟩ :
      Std.Usize) = ⟨0,by decide⟩ ↔ n.segments.val.length % 2 = 0 := by
    have iff (a b : Std.Usize) : a = b ↔ a.val = b.val := ⟨congrArg _,fun h => UScalar.val_inj h⟩
    rw [iff];simp [two]
  unfold two at rem even
  simp only [descriptor.Catalog.is_collection,nameSegments,bind_ok,rem,IsCollection,Tests]
  by_cases parity : n.segments.val.length % 2 = 0
  · rw [ite_eq_left (even.mpr parity)];exact ⟨_,rfl,by simp [parity]⟩
  rw [ite_eq_right (mt even.mp parity),and_iff_right (by omega)]
  exact scan

theorem indexed_all (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (P : Nat → Prop) (n : Nat) (room : n < UScalarTy.Usize.size)
    (stop : ∀ i : Std.Usize, i.val = n → body i = .ok (.done true))
    (step : ∀ i j : Std.Usize, i.val < n → j.val = i.val + 1 →
      (P i.val ∧ body i = .ok (.cont j)) ∨ (¬ P i.val ∧ body i = .ok (.done false))) :
    Tests (iterate body UScalarTy.Usize.size ⟨0,by decide⟩) (∀ k < n, P k) := by
  suffices aux : ∀ (fuel : Nat) (i : Std.Usize), i.val ≤ n → n < i.val + fuel →
      Tests (iterate body fuel i) (∀ k, i.val ≤ k → k < n → P k) by
    exact (aux _ ⟨0,by decide⟩ (Nat.zero_le _) (by simpa using room)).same (by simp)
  intro fuel
  induction fuel with
  | zero => intro i le lt;omega
  | succ fuel ih =>
    intro i le cap
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · exact ⟨true,SchemaRules.iterate_done (stop i eq),by simp [eq];intros;omega⟩
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt room⟩
    rcases step i j lt rfl with ⟨yes,go⟩ | ⟨no,halt⟩
    · rw [SchemaRules.iterate_step go]
      refine (ih j lt (by dsimp [j];omega)).same ?_
      constructor
      · intro rest k ge h
        rcases Nat.eq_or_lt_of_le ge with rfl | gt
        · exact yes
        exact rest k gt h
      · exact fun h k ge lt => h k (Nat.le_of_succ_le ge) lt
    exact ⟨false,SchemaRules.iterate_done halt,iff_of_false Bool.false_ne_true
      (fun all => no (all _ (Nat.le_refl _) lt))⟩

def Agrees (p : domain.Pattern) (n : name.Name) (k : Nat) :=
  ∀ text, p.atoms.val[k]? = some (.Literal text) → n.segments.val[k]? = some text

def Beneath (level : domain.Pattern) (n : name.Name) :=
  level.atoms.val.length < n.segments.val.length ∧ ∀ k < level.atoms.val.length, Agrees level n k

def Under (p : domain.Pattern) (s : name.Name) :=
  p.atoms.val.length ≤ s.segments.val.length ∧ ∀ k < p.atoms.val.length, Agrees p s k

private theorem prefix_atoms (p : domain.Pattern) (s : name.Name)
    (long : p.atoms.val.length ≤ s.segments.val.length) :
    Tests (policy.expand.below_pattern_loop p.atoms s ⟨0,by decide⟩)
      (∀ k < p.atoms.val.length, Agrees p s k) := by
  refine indexed_all (policy.expand.below_pattern_loop.body p.atoms s) _ _ p.atoms.bound ?_ ?_
  · intro i eq
    have stop : ¬ i < alloc.vec.Vec.len p.atoms := mt ShapeBound.below.mp (by omega)
    simp [policy.expand.below_pattern_loop.body,stop]
  intro i j lt next
  have hi := Nat.lt_of_lt_of_le lt long
  have more : i < alloc.vec.Vec.len p.atoms := ShapeBound.below.mpr lt
  simp only [Agrees,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hi,
    Option.some.injEq,policy.expand.below_pattern_loop.body,more,ite_true,
    alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,Slice.index_usize_of_lt _ _ lt,
    nameSegments,Slice.index_usize_of_lt _ _ hi,bind_ok,stringNe,SchemaRules.advance_known i j next]
  cases p.atoms.val[i.val] with
  | Id _ => simp
  | Literal text =>
    by_cases eq : text = s.segments.val[i.val] <;> simp [eq,eq_comm]

theorem below (p : domain.Pattern) (s : name.Name) :
    Tests (policy.expand.below_pattern p s) (Beneath p s) := by
  have test : Slice.len s.segments ≤ alloc.vec.Vec.len p.atoms ↔ s.segments.val.length ≤ p.atoms.val.length := by
    change s.segments.len.val ≤ p.atoms.len.val ↔ _
    simp
  simp only [policy.expand.below_pattern,nameSegments,bind_ok,Beneath,Tests]
  by_cases lt : p.atoms.val.length < s.segments.val.length
  · rw [ite_eq_right (mt test.mp (Nat.not_le_of_gt lt)),and_iff_right lt]
    exact prefix_atoms p s (Nat.le_of_lt lt)
  rw [ite_eq_left (test.mpr (Nat.le_of_not_gt lt))]
  exact ⟨_,rfl,by simp [lt]⟩

theorem under (p : domain.Pattern) (s : name.Name) :
    Tests (policy.expand.as_written_pattern_covers p s) (Under p s) := by
  have test : Slice.len s.segments < alloc.vec.Vec.len p.atoms ↔ s.segments.val.length < p.atoms.val.length := by
    rw [ShapeBound.below,Slice.len_val]
  simp only [policy.expand.as_written_pattern_covers,nameSegments,bind_ok,Under,Tests]
  by_cases le : p.atoms.val.length ≤ s.segments.val.length
  · rw [ite_eq_right (mt test.mp (Nat.not_lt_of_ge le)),and_iff_right le]
    exact prefix_atoms p s le
  rw [ite_eq_left (test.mpr (Nat.lt_of_not_ge le))]
  exact ⟨_,rfl,by simp [le]⟩

def Crosses (p : policy.document.Policy) (key : Str) (scope : name.Name) : Prop :=
  ∃ b ∈ p.boundaries.val, b.key = key ∧ Beneath b.level scope

def MayBePrivate (p : policy.document.Policy) (key : Str) (scope : name.Name) : Prop :=
  ∃ b ∈ p.boundaries.val, b.key = key ∧ Reaches b.level scope

theorem crosses (p : policy.document.Policy) (key : Str) (scope : name.Name) :
    Tests (policy.expand.Policy.below_boundary p key scope) (Crosses p key scope) := by
  refine Scan.any (policy.expand.Policy.below_boundary_loop.body key scope)
    (fun b => b.key = key ∧ Beneath b.level scope) rfl ?_ p.boundaries.val
  intro b xs
  obtain ⟨v,run,iff⟩ := below b.level scope
  by_cases eq : b.key = key <;> cases v <;>
    simp [policy.expand.Policy.below_boundary_loop.body,Lookup.equal,eq,run,← iff]

theorem capable (p : policy.document.Policy) (key : Str) (scope : name.Name) :
    Tests (policy.expand.Policy.private_capable p key scope) (MayBePrivate p key scope) := by
  refine Scan.any (policy.expand.Policy.private_capable_loop.body key scope)
    (fun b => b.key = key ∧ Reaches b.level scope) rfl ?_ p.boundaries.val
  intro b xs
  obtain ⟨v,run,iff⟩ := pattern_reaches b.level scope
  by_cases eq : b.key = key <;> cases v <;>
    simp [policy.expand.Policy.private_capable_loop.body,Lookup.equal,eq,run,← iff]

#print axioms crosses
#print axioms is_collection
end AuthzProof.Grants
