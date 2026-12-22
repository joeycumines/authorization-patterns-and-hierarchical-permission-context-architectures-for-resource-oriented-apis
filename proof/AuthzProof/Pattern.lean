module
public import AuthzProof.Hierarchy
public import AuthzProof.Prefix

/-! Pattern geometry (§§3.3–3.6 and §4.2, rule 6). The structural laws
range over all translated values; open-domain laws distinguish valid
identifier spellings from arbitrary in-memory segment values. -/
@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter
namespace AuthzProof.Hierarchy

private theorem indexed_runs
    {α β : Type} (right : Vec β) (agrees : α → β → Prop)
    (body : Iter α × Std.Usize → Result (ControlFlow (Iter α × Std.Usize) Bool))
    (empty : ∀ i, body (⟨[]⟩, i) = .ok (.done true))
    (step : ∀ a tail i (hi : i.val < right.val.length)
        (fits : i.val + 1 < UScalarTy.Usize.size),
      (agrees a right.val[i.val] → body (⟨a :: tail⟩, i) =
        .ok (.cont (⟨tail⟩, ⟨i.val + 1, fits⟩))) ∧
      (¬ agrees a right.val[i.val] → body (⟨a :: tail⟩, i) = .ok (.done false)))
    (xs : List α) (i : Std.Usize) (fits : i.val + xs.length ≤ right.val.length) :
    ∃ n b, n ≤ xs.length + 1 ∧ Runs body (⟨xs⟩, i) n (.ok b) ∧
      (b = true ↔ ∀ j (hj : j < xs.length) (hr : i.val + j < right.val.length),
        agrees xs[j] right.val[i.val + j]) := by
  induction xs generalizing i with
  | nil => exact ⟨1, true, Nat.le_refl _, .done (empty i), by simp⟩
  | cons a tail ih =>
    have hi : i.val < right.val.length := by simp only [List.length_cons] at fits; omega
    have room : i.val + 1 < UScalarTy.Usize.size := by have := right.bound; omega
    by_cases head : agrees a right.val[i.val]
    · obtain ⟨n, b, bound, run, exact_tail⟩ :=
        ih ⟨i.val + 1, room⟩ (by dsimp; simp only [List.length_cons] at fits; omega)
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ((step a tail i hi room).1 head) run, ?_⟩
      rw [exact_tail]
      constructor
      · intro rest j hj hr
        cases j with
        | zero => exact head
        | succ j => simpa only [List.getElem_cons_succ, Nat.succ_add, Nat.add_zero, Nat.add_succ]
            using rest j (Nat.lt_of_succ_lt_succ hj) (by dsimp; omega)
      · intro all j hj hr
        simpa only [List.getElem_cons_succ, Nat.succ_add, Nat.add_zero, Nat.add_succ]
          using all (j + 1) (Nat.succ_lt_succ hj) (by dsimp at hr; omega)
    · refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _),
        .done ((step a tail i hi room).2 head), ?_⟩
      exact ⟨Bool.noConfusion, fun all => (head (all 0 (by simp) hi)).elim⟩

private def Accepts (value : Str) (atom : domain.Atom) : Prop :=
  ∀ text, atom = .Literal text → value = text

private theorem reaches_runs (p : domain.Pattern) (s : name.Name)
    (fits : s.segments.val.length ≤ p.atoms.val.length) :
    ∃ n b, n ≤ s.segments.val.length + 1 ∧
      Runs (fun (it, i) => domain.Pattern.reaches_loop.body p.atoms it i)
        (⟨s.segments.val⟩, ⟨0, by decide⟩) n (.ok b) ∧
      (b = true ↔ Reaches p s) := by
  obtain ⟨n, b, bound, run, meaning⟩ := indexed_runs p.atoms Accepts
    (fun (it, i) => domain.Pattern.reaches_loop.body p.atoms it i) (fun _ => rfl)
    (by
      intro a tail i hi room
      have add := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) room
      simp only [domain.Pattern.reaches_loop.body, IteratorSliceIter.next_cons, bind_ok,
        Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt _ _ hi]
      cases h : p.atoms.val[i.val] with
      | Id label => simp [Accepts, add]
      | Literal text =>
        simp [Accepts, stringNe, add])
    s.segments.val ⟨0, by decide⟩ (by simpa using fits)
  exact ⟨n, b, bound, run, by simpa [Reaches, Accepts, fits] using meaning⟩

theorem pattern_reaches (p : domain.Pattern) (s : name.Name) :
    ∃ b, domain.Pattern.reaches p s = .ok b ∧ (b = true ↔ Reaches p s) := by
  by_cases fits : s.segments.val.length ≤ p.atoms.val.length
  · obtain ⟨n, b, bound, run, meaning⟩ := reaches_runs p s fits
    have exec : domain.Pattern.reaches_loop ⟨s.segments.val⟩ p.atoms ⟨0, by decide⟩ =
        .ok b := run.iterate_eq bound
    exact ⟨b, by simpa only [domain.Pattern.reaches, nameSegments, bind_ok,
      ite_eq_right (show ¬ p.atoms.len < Slice.len s.segments from by change ¬p.atoms.len.val < (Slice.len s.segments).val; simpa using Nat.not_lt_of_ge fits),
      into_iter_eq_ok] using exec, meaning⟩
  · exact ⟨false, by simp only [domain.Pattern.reaches, nameSegments, bind_ok,
      ite_eq_left (show p.atoms.len < Slice.len s.segments from by change p.atoms.len.val < (Slice.len s.segments).val; simpa using Nat.lt_of_not_ge fits)],
      by simp [Reaches, fits]⟩

theorem pattern_matches (p : domain.Pattern) (s : name.Name) :
    ∃ b, domain.Pattern.matches p s = .ok b ∧ (b = true ↔ Binds p s) := by
  by_cases same : s.segments.val.length = p.atoms.val.length
  · obtain ⟨b, exec, meaning⟩ := pattern_reaches p s
    have lengths : p.atoms.len = Slice.len s.segments := UScalar.val_inj (by simpa using same.symm)
    exact ⟨b, by simp only [domain.Pattern.matches, nameSegments, bind_ok,
      ite_eq_left lengths, exec], by simpa [Binds, same] using meaning⟩
  · have lengths : p.atoms.len ≠ Slice.len s.segments :=
      fun eq => same (by simpa using congrArg UScalar.val eq.symm)
    exact ⟨false, by simp only [domain.Pattern.matches, nameSegments, bind_ok,
      ite_eq_right lengths], by simp [Binds, same]⟩

/-- Every position belonging to the scope is fixed by the pattern and
    agrees with the scope. An ID after the scope is immaterial. -/
def CoveredBy (p : domain.Pattern) (s : name.Name) : Prop :=
  Reaches p s ∧
    ∀ i (_ : i < s.segments.val.length) (hi : i < p.atoms.val.length),
      ∃ v, p.atoms.val[i]'hi = .Literal v

private theorem covered_by_runs (p : domain.Pattern) (s : name.Name)
    (fits : s.segments.val.length ≤ p.atoms.val.length)
    (remaining : Nat) (i : Std.Usize) (position : i.val + remaining = s.segments.val.length) :
    ∃ n b, n ≤ remaining + 1 ∧
      Runs (domain.Pattern.covered_by_loop.body p s) i n (.ok b) ∧
      (b = true ↔ ∀ j, i.val ≤ j → j < s.segments.val.length →
        ∀ (hj : j < p.atoms.val.length), ∃ v, p.atoms.val[j]'hj = .Literal v) := by
  induction remaining generalizing i with
  | zero =>
    have stop : ¬ i < Slice.len s.segments := by
      change ¬ i.val < (Slice.len s.segments).val
      rw [Slice.len_val]
      omega
    refine ⟨1, true, Nat.le_refl _, .done ?_, ⟨?_, fun _ => rfl⟩⟩
    · simp only [domain.Pattern.covered_by_loop.body, nameSegments, bind_ok, ite_eq_right stop]
    · intro _ j lower upper
      omega
  | succ remaining ih =>
    have loop_test : i < Slice.len s.segments := by
      change i.val < (Slice.len s.segments).val
      rw [Slice.len_val]
      omega
    have hi : i.val < p.atoms.val.length := by
      omega
    have room : i.val + 1 < UScalarTy.Usize.size := by have := p.atoms.bound; omega
    cases atom : p.atoms.val[i.val] with
    | Id label =>
      refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp only [domain.Pattern.covered_by_loop.body, nameSegments, bind_ok, ite_eq_left loop_test,
          Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt _ _ hi, atom]
      · refine ⟨Bool.noConfusion, fun all => ?_⟩
        obtain ⟨v, literal⟩ := all i.val (Nat.le_refl _) (by omega) hi
        rw [atom] at literal
        cases literal
    | Literal text =>
      have add := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) room
      obtain ⟨n, b, bound, run, exact_tail⟩ :=
        ih ⟨i.val + 1, room⟩ (by dsimp; omega)
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simp only [domain.Pattern.covered_by_loop.body, nameSegments, bind_ok, ite_eq_left loop_test,
          Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt _ _ hi, atom, add]
      · rw [exact_tail]
        constructor
        · intro rest j lower upper hj
          by_cases same : j = i.val
          · subst j
            exact ⟨text, atom⟩
          · exact rest j (by dsimp; omega) upper hj
        · intro all j lower upper hj
          exact all j (by dsimp at lower; omega) upper hj

theorem pattern_covered_by (p : domain.Pattern) (s : name.Name) :
    ∃ b, domain.Pattern.covered_by p s = .ok b ∧ (b = true ↔ CoveredBy p s) := by
  obtain ⟨b, exec, meaning⟩ := pattern_reaches p s
  cases b with
  | false =>
    have outside : ¬ Reaches p s := fun h => Bool.noConfusion (meaning.mpr h)
    exact ⟨false, by simp [domain.Pattern.covered_by, exec], by simp [CoveredBy, outside]⟩
  | true =>
    have reach := meaning.mp rfl
    obtain ⟨n, b, bound, run, meaning⟩ :=
      covered_by_runs p s reach.1 s.segments.val.length ⟨0, by decide⟩ (Nat.zero_add _)
    have enough : n ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val := by
      have := s.segments.bound
      change n ≤ UScalarTy.Usize.size - 0
      omega
    have scan : domain.Pattern.covered_by_loop p s ⟨0, by decide⟩ = .ok b :=
      run.iterate_eq enough
    exact ⟨b, by simp [domain.Pattern.covered_by, exec, scan],
      by simpa [CoveredBy, reach] using meaning⟩

private def CompatibleAtoms (a b : domain.Atom) : Prop :=
  match a, b with
  | .Literal u, .Literal v => u = v
  | _, _ => True

/-- Equal depth and no unequal pair of fixed segments. Variable labels
    do not constrain the possible ID; in particular they need not agree. -/
def Overlaps (p q : domain.Pattern) : Prop :=
  p.atoms.val.length = q.atoms.val.length ∧
    ∀ i (hp : i < p.atoms.val.length) (hq : i < q.atoms.val.length) u v,
      p.atoms.val[i]'hp = .Literal u → q.atoms.val[i]'hq = .Literal v → u = v

private theorem atoms_compatible (a b : domain.Atom) :
    CompatibleAtoms a b ↔ ∀ u v, a = .Literal u → b = .Literal v → u = v := by
  cases a <;> cases b <;> simp [CompatibleAtoms]

private theorem overlaps_runs (p q : domain.Pattern) (same : p.atoms.val.length = q.atoms.val.length) :
    ∃ n b, n ≤ p.atoms.val.length + 1 ∧
      Runs (fun (it, i) => domain.Pattern.overlaps_loop.body q.atoms it i)
        (⟨p.atoms.val⟩, ⟨0, by decide⟩) n (.ok b) ∧
      (b = true ↔ Overlaps p q) := by
  obtain ⟨n, b, bound, run, meaning⟩ := indexed_runs q.atoms CompatibleAtoms
    (fun (it, i) => domain.Pattern.overlaps_loop.body q.atoms it i) (fun _ => rfl)
    (by
      intro a tail i hi room
      have add := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) room
      simp only [domain.Pattern.overlaps_loop.body, IteratorSliceIter.next_cons, bind_ok,
        Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt _ _ hi]
      cases a with
      | Id label => simp [CompatibleAtoms, add]
      | Literal u =>
        cases q.atoms.val[i.val] with
        | Id label => simp [CompatibleAtoms, add]
        | Literal v =>
          simp [CompatibleAtoms, stringNe, add])
    p.atoms.val ⟨0, by decide⟩ (by simp [same])
  exact ⟨n, b, bound, run, by simpa [Overlaps, same, atoms_compatible] using meaning⟩

theorem pattern_overlaps (p q : domain.Pattern) :
    ∃ b, domain.Pattern.overlaps p q = .ok b ∧ (b = true ↔ Overlaps p q) := by
  by_cases same : p.atoms.val.length = q.atoms.val.length
  · obtain ⟨n, b, bound, run, meaning⟩ := overlaps_runs p q same
    have exec : domain.Pattern.overlaps_loop ⟨p.atoms.val⟩ q.atoms ⟨0, by decide⟩ =
        .ok b := run.iterate_eq bound
    have lengths : p.atoms.len = q.atoms.len := UScalar.val_inj (by simpa using same)
    exact ⟨b, by simpa only [domain.Pattern.overlaps, lengths, bne_self_eq_false,
      Bool.false_eq_true, ite_false, Vec.deref_eq, iter_eq_ok, bind_ok] using exec, meaning⟩
  · have lengths : p.atoms.len ≠ q.atoms.len :=
      fun eq => same (by simpa using congrArg UScalar.val eq)
    exact ⟨false, by simp [domain.Pattern.overlaps, bne_iff_ne.mpr lengths],
      by simp [Overlaps, same]⟩

private theorem any_runs {α : Type} (P : α → Prop)
    (body : Iter α → Result (ControlFlow (Iter α) Bool))
    (empty : body ⟨[]⟩ = .ok (.done false))
    (step : ∀ a tail, ∃ b : Bool, body ⟨a :: tail⟩ =
      .ok (if b then .done true else .cont ⟨tail⟩) ∧ (b = true ↔ P a))
    (xs : List α) :
    ∃ n b, n ≤ xs.length + 1 ∧ Runs body ⟨xs⟩ n (.ok b) ∧
      (b = true ↔ ∃ a ∈ xs, P a) := by
  induction xs with
  | nil => exact ⟨1, false, Nat.le_refl _, .done empty, by simp⟩
  | cons a tail ih =>
    obtain ⟨b, frame, meaning⟩ := step a tail
    cases b with
    | false =>
      obtain ⟨n, b, bound, run, exact_tail⟩ := ih
      have not_head : ¬ P a := fun h => Bool.noConfusion (meaning.mpr h)
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont frame run, ?_⟩
      simpa [List.mem_cons, or_and_right, exists_or, not_head] using exact_tail
    | true =>
      have head := meaning.mp rfl
      exact ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done frame,
        ⟨fun _ => ⟨a, List.mem_cons_self, head⟩, fun _ => rfl⟩⟩

theorem key_reaches (k : descriptor.Key) (s : name.Name) :
    ∃ b, descriptor.Key.reaches k s = .ok b ∧ (b = true ↔ ReachKey k s) := by
  obtain ⟨n, b, bound, run, meaning⟩ := any_runs (fun p => Reaches p s)
    (descriptor.Key.reaches_loop.body s) rfl
    (by
      intro p tail
      obtain ⟨b, exec, meaning⟩ := pattern_reaches p s
      exact ⟨b, by cases b <;> simp [descriptor.Key.reaches_loop.body, exec], meaning⟩)
    k.patterns.val
  have exec : descriptor.Key.reaches_loop ⟨k.patterns.val⟩ s = .ok b :=
    run.iterate_eq bound
  exact ⟨b, by simpa only [descriptor.Key.reaches, Vec.deref_eq, iter_eq_ok, bind_ok]
    using exec, meaning⟩

/-- The name is an endpoint (including a singleton) or an intermediate
    even-depth resource. Root is excluded separately by the catalog. -/
def HasResourceAt (r : descriptor.Resource) (s : name.Name) : Prop :=
  ∃ p ∈ r.patterns.val, Reaches p s ∧
    (s.segments.val.length = p.atoms.val.length ∨ s.segments.val.length % 2 = 0)

def IsResource (c : descriptor.Catalog) (s : name.Name) : Prop :=
  s.segments.val ≠ [] ∧ ∃ r ∈ c.resources.val, HasResourceAt r s

private theorem has_resource_at_runs (r : descriptor.Resource) (s : name.Name) :
    ∃ n b, n ≤ r.patterns.val.length + 1 ∧
      Runs (descriptor.Resource.has_resource_at_loop.body s (Slice.len s.segments))
        ⟨r.patterns.val⟩ n (.ok b) ∧ (b = true ↔ HasResourceAt r s) := by
  let depth := Slice.len s.segments
  let rem : Std.Usize := ⟨depth.val % 2, Nat.lt_of_le_of_lt (Nat.mod_le ..) depth.bound⟩
  have modulo : depth % (⟨2, by decide⟩ : Std.Usize) = Result.ok rem :=
    UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
  refine any_runs _ (descriptor.Resource.has_resource_at_loop.body s depth) rfl ?_ r.patterns.val
  intro p tail
  obtain ⟨b, exec, meaning⟩ := pattern_reaches p s
  cases b with
  | false =>
    have outside : ¬ Reaches p s := fun h => Bool.noConfusion (meaning.mpr h)
    exact ⟨false, by simp [descriptor.Resource.has_resource_at_loop.body, exec], by simp [outside]⟩
  | true =>
    have reach := meaning.mp rfl
    by_cases full : s.segments.val.length = p.atoms.val.length
    · have depth_eq : depth = p.atoms.len := UScalar.val_inj (by simpa [depth] using full)
      refine ⟨true, ?_, by simp [reach, full]⟩
      change (descriptor.Resource.has_resource_at_loop.body s depth ⟨p :: tail⟩) = _
      simp [descriptor.Resource.has_resource_at_loop.body, exec, depth_eq]
    · have short : depth ≠ p.atoms.len := fun eq => full (by simpa [depth] using congrArg UScalar.val eq)
      by_cases even : s.segments.val.length % 2 = 0
      · have rem_eq : rem = ⟨0, by decide⟩ := UScalar.val_inj (by simpa [rem,depth] using even)
        refine ⟨true, ?_, by simp [reach, even]⟩
        change (descriptor.Resource.has_resource_at_loop.body s depth ⟨p :: tail⟩) = _
        simp only [descriptor.Resource.has_resource_at_loop.body, IteratorSliceIter.next_cons,
          bind_ok, exec, ite_true, ite_eq_right short, modulo, ite_eq_left rem_eq]
      · have rem_ne : rem ≠ ⟨0, by decide⟩ :=
          fun eq => even (by simpa [rem,depth] using congrArg UScalar.val eq)
        refine ⟨false, ?_, by simp [reach, full, even]⟩
        change (descriptor.Resource.has_resource_at_loop.body s depth ⟨p :: tail⟩) = _
        simp only [descriptor.Resource.has_resource_at_loop.body, IteratorSliceIter.next_cons,
          bind_ok, exec, ite_true, ite_eq_right short, modulo, ite_eq_right rem_ne,
          Bool.false_eq_true, ite_false]

theorem resource_has_resource_at (r : descriptor.Resource) (s : name.Name) :
    ∃ b, descriptor.Resource.has_resource_at r s = .ok b ∧ (b = true ↔ HasResourceAt r s) := by
  obtain ⟨n, b, bound, run, meaning⟩ := has_resource_at_runs r s
  have exec : descriptor.Resource.has_resource_at_loop ⟨r.patterns.val⟩ s
      (Slice.len s.segments) = .ok b := run.iterate_eq bound
  exact ⟨b, by simpa only [descriptor.Resource.has_resource_at, nameSegments, bind_ok,
    Vec.deref_eq, iter_eq_ok] using exec, meaning⟩

theorem catalog_is_resource (c : descriptor.Catalog) (s : name.Name) :
    ∃ b, descriptor.Catalog.is_resource c s = .ok b ∧ (b = true ↔ IsResource c s) := by
  by_cases root : s.segments.val = []
  · exact ⟨false, by simp [descriptor.Catalog.is_resource, nameIsRoot, root],
      by simp [IsResource, root]⟩
  · obtain ⟨n, b, bound, run, meaning⟩ := any_runs (fun r => HasResourceAt r s)
      (descriptor.Catalog.is_resource_loop.body s) rfl
      (by
        intro r tail
        obtain ⟨b, exec, meaning⟩ := resource_has_resource_at r s
        exact ⟨b, by cases b <;> simp [descriptor.Catalog.is_resource_loop.body, exec], meaning⟩)
      c.resources.val
    have exec : descriptor.Catalog.is_resource_loop ⟨c.resources.val⟩ s = .ok b :=
      run.iterate_eq bound
    exact ⟨b, by simp [descriptor.Catalog.is_resource, nameIsRoot, root, exec],
      by simpa [IsResource, root] using meaning⟩

/-- A concrete match remains reachable at every segment prefix. -/
theorem pattern_reaches_of_match {p : domain.Pattern} {s t : name.Name}
    (matched : domain.Pattern.matches p t = .ok true) (ancestor : Covers s t) :
    domain.Pattern.reaches p s = .ok true := by
  obtain ⟨b, exec, meaning⟩ := pattern_matches p t
  have bound := meaning.mp (Result.ok.inj (exec.symm.trans matched))
  obtain ⟨b, exec, meaning⟩ := pattern_reaches p s
  exact exec.trans (congrArg Result.ok (meaning.mpr (bound.1.above ancestor)))

/-- When a key contains the normalized binding domain from §4.2 rule 6,
    every ancestor of a bound target reaches the key (§3.3). -/
theorem key_reaches_of_binding {binding : descriptor.Binding} {k : descriptor.Key}
    {s t : name.Name} (included : ∀ p ∈ binding.patterns.val, p ∈ k.patterns.val)
    (bound : ∃ p ∈ binding.patterns.val, Binds p t) (ancestor : Covers s t) :
    descriptor.Key.reaches k s = .ok true := by
  obtain ⟨p, member, binds⟩ := bound
  obtain ⟨b, exec, meaning⟩ := key_reaches k s
  exact exec.trans (congrArg Result.ok (meaning.mpr
    (reached_if_applicable ⟨p, included p member, binds⟩ ancestor)))

/-- Only segments in positions occupied by variables need this extra
    hypothesis to interpret a structural reach as an open-domain reach.
    Literal validity is a separate registration invariant. -/
def ValidPrefixIDs (p : domain.Pattern) (s : name.Name) : Prop :=
  ∀ i (hs : i < s.segments.val.length) (hp : i < p.atoms.val.length) label,
    p.atoms.val[i]'hp = .Id label → OpenID (s.segments.val[i]'hs).bytes.val

theorem reaches_with_valid_ids_iff_realizes (p : domain.Pattern) (s : name.Name) :
    Reaches p s ∧ ValidPrefixIDs p s ↔
      ∃ x : Path, Realizes p x ∧ s.segments.val.map NameFields.octets <+: x := by
  constructor
  · rintro ⟨reaches, valid⟩
    obtain ⟨id, hid, _⟩ := fresh_id []
    -- Assign the scope's segments first. A single legal spelling suffices
    -- for every remaining ID since different slots are independent.
    let x : Path := List.ofFn fun j : Fin p.atoms.val.length =>
      if hs : j.val < s.segments.val.length then (s.segments.val[j.val]'hs).bytes.val
      else match p.atoms.val[j.val] with
        | .Literal v => v.bytes.val
        | .Id _ => id
    have length : x.length = p.atoms.val.length := by simp [x]
    refine ⟨x, ⟨length.symm, ?_⟩, ?_⟩
    · intro i hp hx
      simp only [x, List.getElem_ofFn]
      split
      · rename_i hs
        cases atom : p.atoms.val[i]'hp with
        | Literal v => exact congrArg NameFields.octets (reaches.2 i hs hp v atom).symm
        | Id label => exact valid i hs hp label atom
      · cases p.atoms.val[i]'hp with
        | Literal _ => rfl
        | Id _ => exact hid
    · apply List.prefix_iff_getElem.mpr
      refine ⟨by simpa [length] using reaches.1, ?_⟩
      intro i hi
      have hs : i < s.segments.val.length := by simpa using hi
      simp only [x, NameFields.octets, List.getElem_map, List.getElem_ofFn, dite_eq_left hs]
  · rintro ⟨x, realizes, below⟩
    have describes (i : Nat) (hs : i < s.segments.val.length) (hp : i < p.atoms.val.length) :
        Describes (p.atoms.val[i]'hp) (s.segments.val[i]'hs).bytes.val := by
      have equal := below.getElem (by simpa using hs)
      rw [List.getElem_map, NameFields.octets] at equal
      rw [equal]
      exact realizes.2 i hp _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [← realizes.1] using below.length_le
    · intro i hs hp v atom
      have compatible := describes i hs hp
      rw [atom] at compatible
      exact NameParse.str_ext compatible.symm
    · intro i hs hp label atom
      have compatible := describes i hs hp
      rw [atom] at compatible
      exact compatible

theorem reaches_iff_realizes (p : domain.Pattern) (s : name.Name) (valid : ValidPrefixIDs p s) :
    Reaches p s ↔ ∃ x : Path, Realizes p x ∧ s.segments.val.map NameFields.octets <+: x :=
  ⟨fun reach => (reaches_with_valid_ids_iff_realizes p s).mp ⟨reach, valid⟩,
    fun exists_path => ((reaches_with_valid_ids_iff_realizes p s).mpr exists_path).1⟩

theorem pattern_reaches_iff_realizes (p : domain.Pattern) (s : name.Name)
    (valid : ValidPrefixIDs p s) :
    domain.Pattern.reaches p s = .ok true ↔
      ∃ x : Path, Realizes p x ∧ s.segments.val.map NameFields.octets <+: x := by
  obtain ⟨b, exec, meaning⟩ := pattern_reaches p s
  rw [exec, Result.ok.injEq, meaning, reaches_iff_realizes p s valid]

theorem pattern_matches_iff_realizes (p : domain.Pattern) (s : name.Name)
    (valid : ValidPrefixIDs p s) :
    domain.Pattern.matches p s = .ok true ↔ Realizes p (s.segments.val.map NameFields.octets) := by
  obtain ⟨b, exec, meaning⟩ := pattern_matches p s
  rw [exec, Result.ok.injEq, meaning]
  constructor
  · intro bound
    obtain ⟨x, realizes, below⟩ := (reaches_iff_realizes p s valid).mp bound.1
    have same := below.eq_of_length (by simpa only [List.length_map, ← realizes.1] using bound.2)
    exact same.symm ▸ realizes
  · intro realizes
    exact ⟨(reaches_iff_realizes p s valid).mpr ⟨_, realizes, List.prefix_rfl⟩,
      by simpa using realizes.1.symm⟩

theorem key_reaches_iff_realizes (k : descriptor.Key) (s : name.Name)
    (valid : ∀ p ∈ k.patterns.val, ValidPrefixIDs p s) :
    descriptor.Key.reaches k s = .ok true ↔
      ∃ x : Path, Domain k.patterns.val x ∧ s.segments.val.map NameFields.octets <+: x := by
  obtain ⟨b, exec, meaning⟩ := key_reaches k s
  rw [exec, Result.ok.injEq, meaning]
  constructor
  · rintro ⟨p, member, reach⟩
    obtain ⟨x, realizes, below⟩ := (reaches_iff_realizes p s (valid p member)).mp reach
    exact ⟨x, ⟨p, member, realizes⟩, below⟩
  · rintro ⟨x, ⟨p, member, realizes⟩, below⟩
    exact ⟨p, member, (reaches_iff_realizes p s (valid p member)).mpr ⟨x, realizes, below⟩⟩

section

private def octets (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide) :
    Str :=
  ⟨⟨bytes.map (UScalar.wrap .U8), by simpa using fits⟩⟩

private def teams : Str := octets [116, 101, 97, 109, 115]
private def widgets : Str := octets [119, 105, 100, 103, 101, 116, 115]
private def settings : Str := octets [115, 101, 116, 116, 105, 110, 103, 115]
private def idB : Str := octets [66]
private def idB2 : Str := octets [66, 50]
private def idW : Str := octets [119, 49]
private def teamVar : Str := octets [116, 101, 97, 109]
private def parentVar : Str := octets [112, 97, 114, 101, 110, 116]
private def widgetVar : Str := octets [119, 105, 100, 103, 101, 116]

private def root : name.Name := ⟨Str.ofBytes [], Vec.new Str⟩
private def teamB : name.Name := ⟨Str.ofBytes [116, 101, 97, 109, 115, 47, 66], ⟨[teams, idB], by decide⟩⟩
private def teamB2 : name.Name := ⟨Str.ofBytes [116, 101, 97, 109, 115, 47, 66, 50], ⟨[teams, idB2], by decide⟩⟩
private def widgetCollection : name.Name := ⟨Str.ofBytes [116, 101, 97, 109, 115, 47, 66, 47, 119, 105, 100, 103, 101, 116, 115], ⟨[teams, idB, widgets], by decide⟩⟩
private def widgetB : name.Name := ⟨Str.ofBytes [116, 101, 97, 109, 115, 47, 66, 47, 119, 105, 100, 103, 101, 116, 115, 47, 119, 49], ⟨[teams, idB, widgets, idW], by decide⟩⟩
private def settingsB : name.Name := ⟨Str.ofBytes [116, 101, 97, 109, 115, 47, 66, 47, 115, 101, 116, 116, 105, 110, 103, 115], ⟨[teams, idB, settings], by decide⟩⟩
private def rootPattern : domain.Pattern := ⟨Vec.new domain.Atom⟩
private def widgetPattern : domain.Pattern :=
  ⟨⟨[.Literal teams, .Id teamVar, .Literal widgets, .Id widgetVar], by decide⟩⟩
private def renamedWidgetPattern : domain.Pattern :=
  ⟨⟨[.Literal teams, .Id parentVar, .Literal widgets, .Id widgetVar], by decide⟩⟩
private def restrictedWidgetPattern : domain.Pattern :=
  ⟨⟨[.Literal teams, .Literal idB, .Literal widgets, .Id widgetVar], by decide⟩⟩
private def otherWidgetPattern : domain.Pattern :=
  ⟨⟨[.Literal teams, .Literal idB2, .Literal widgets, .Id widgetVar], by decide⟩⟩
private def settingsPattern : domain.Pattern :=
  ⟨⟨[.Literal teams, .Id teamVar, .Literal settings], by decide⟩⟩

example : domain.Pattern.reaches rootPattern root = .ok true := rfl
example : domain.Pattern.reaches rootPattern teamB = .ok false := rfl
example : domain.Pattern.reaches widgetPattern teamB = .ok true := rfl
example : domain.Pattern.reaches widgetPattern teamB2 = .ok true := rfl
example : domain.Pattern.reaches restrictedWidgetPattern teamB2 = .ok false := rfl
example : domain.Pattern.reaches widgetPattern settingsB = .ok false := rfl
example : domain.Pattern.matches widgetPattern widgetB = .ok true := rfl
example : domain.Pattern.matches widgetPattern teamB = .ok false := rfl
example : domain.Pattern.matches rootPattern root = .ok true := rfl

example : domain.Pattern.covered_by widgetPattern root = .ok true := rfl
example : domain.Pattern.covered_by widgetPattern teamB = .ok false := rfl
example : domain.Pattern.covered_by restrictedWidgetPattern teamB = .ok true := rfl
example : domain.Pattern.covered_by restrictedWidgetPattern teamB2 = .ok false := rfl
example : domain.Pattern.covered_by settingsPattern widgetB = .ok false := rfl

example : domain.Pattern.overlaps widgetPattern renamedWidgetPattern = .ok true := rfl
example : domain.Pattern.overlaps widgetPattern restrictedWidgetPattern = .ok true := rfl
example : domain.Pattern.overlaps restrictedWidgetPattern otherWidgetPattern = .ok false := rfl
example : domain.Pattern.overlaps widgetPattern settingsPattern = .ok false := rfl
example : domain.Pattern.overlaps rootPattern rootPattern = .ok true := rfl

private def widgetKey (patterns : Vec domain.Pattern) : descriptor.Key :=
  ⟨⟨octets [119, 105, 100, 103, 101, 116, 115, 46, 103, 101, 116], widgets,
    octets [103, 101, 116], .Read, false⟩, patterns⟩

example : descriptor.Key.reaches (widgetKey ⟨[rootPattern], by decide⟩) teamB = .ok false := rfl
example : descriptor.Key.reaches (widgetKey ⟨[], by decide⟩) root = .ok false := rfl
example : descriptor.Key.reaches (widgetKey ⟨[rootPattern, widgetPattern], by decide⟩)
    teamB = .ok true := rfl

private def widgetResource (patterns : Vec domain.Pattern) : descriptor.Resource :=
  ⟨widgets, octets [], widgetVar, octets [110, 97, 109, 101], widgets, widgets, patterns⟩

private def widgetCatalog (resources : Vec descriptor.Resource) : descriptor.Catalog :=
  ⟨octets [], none, resources, Vec.new _, Vec.new _,
    ⟨octets [], descriptor.extensions.AuthzExtensions.REFERENCE, false,
      Vec.new _, Vec.new _, Vec.new _, Vec.new _, Vec.new _⟩⟩

private def regularWidget := widgetResource ⟨[widgetPattern], by decide⟩
private def singletonSettings := widgetResource ⟨[settingsPattern], by decide⟩
private def catalog := widgetCatalog ⟨[singletonSettings, regularWidget], by decide⟩

example : descriptor.Resource.has_resource_at regularWidget root = .ok true := rfl
example : descriptor.Resource.has_resource_at regularWidget teamB = .ok true := rfl
example : descriptor.Resource.has_resource_at regularWidget widgetCollection = .ok false := rfl
example : descriptor.Resource.has_resource_at singletonSettings settingsB = .ok true := rfl
example : descriptor.Resource.has_resource_at singletonSettings widgetB = .ok false := rfl
example : descriptor.Resource.has_resource_at (widgetResource ⟨[], by decide⟩)
    teamB = .ok false := rfl
example : descriptor.Catalog.is_resource catalog root = .ok false := rfl
example : descriptor.Catalog.is_resource catalog widgetCollection = .ok false := rfl
example : descriptor.Catalog.is_resource catalog teamB = .ok true := rfl
example : descriptor.Catalog.is_resource catalog settingsB = .ok true := rfl
private theorem catalog_later_resource : descriptor.Catalog.is_resource catalog widgetB =
    .ok true := rfl
example : descriptor.Catalog.is_resource (widgetCatalog ⟨[], by decide⟩)
    widgetB = .ok false := rfl

#reduce descriptor.Catalog.is_resource catalog widgetB
#reduce descriptor.Catalog.is_resource catalog widgetCollection

#print axioms pattern_reaches
#print axioms pattern_matches
#print axioms pattern_covered_by
#print axioms pattern_overlaps
#print axioms key_reaches
#print axioms resource_has_resource_at
#print axioms catalog_is_resource
#print axioms pattern_reaches_of_match
#print axioms key_reaches_of_binding
#print axioms reaches_with_valid_ids_iff_realizes
#print axioms reaches_iff_realizes
#print axioms pattern_reaches_iff_realizes
#print axioms pattern_matches_iff_realizes
#print axioms key_reaches_iff_realizes
#print axioms catalog_later_resource

end

end AuthzProof.Hierarchy
