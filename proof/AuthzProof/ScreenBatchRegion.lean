module
public import AuthzProof.Screen

/-! §4.3. A supplied parent bounds the items only if it binds. If
there is no supplied parent, the service root qualifies only for
a method whose item bindings are all at the root or immediately below it. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
set_option linter.unusedSimpArgs false
namespace AuthzProof.Enforcement
open Gives Grants

def RootItemPattern (target : descriptor.Target) (p : domain.Pattern) : Prop :=
  match target with
  | .Root => True
  | .Parent _ => p.atoms.val = []
  | .Resource _ | .ParentOf _ => Hierarchy.above p.atoms.val = []

def RootItemBinding (b : descriptor.Binding) : Prop :=
  ∀ p ∈ b.patterns.val, RootItemPattern b.target p

private theorem binds_at_root (b : descriptor.Binding) :
    Tests (server.binds_at_root b) (RootItemBinding b) := by
  unfold server.binds_at_root server.binds_at_root_loop RootItemBinding
  simp only [alloc.vec.Vec.deref_eq, iter_eq_ok, bind_ok]
  refine Scan.all (server.binds_at_root_loop.body b.target) (RootItemPattern b.target) rfl ?_ b.patterns.val
  intro p ps
  have parent : domain.Pattern.parent p = .ok (ParentPattern p) := pattern_parent p
  have cells : (ParentPattern p).atoms.val = Hierarchy.above p.atoms.val := rfl
  cases b.target
  case Root => simp [RootItemPattern, server.binds_at_root_loop.body]
  case Parent =>
    by_cases root : p.atoms.val = [] <;>
      simp [RootItemPattern, server.binds_at_root_loop.body, empty, root]
  all_goals
    by_cases shallow : Hierarchy.above p.atoms.val = [] <;>
      simp [RootItemPattern, server.binds_at_root_loop.body, parent, empty, cells, shallow]

def RootItems (m : descriptor.Method) : Prop :=
  match m.address with
  | some a => a.binding.per_item = true ∧ RootItemBinding a.binding
  | none =>
    (∃ r ∈ m.requirements.val, r.binding.per_item = true) ∧
      ∀ r ∈ m.requirements.val, r.binding.per_item = true → RootItemBinding r.binding

private theorem root_items_scan (rs : List descriptor.Requirement) (seen : Bool) :
    Tests (server.items_at_root_loop ⟨rs⟩ seen)
      ((seen = true ∨ ∃ r ∈ rs, r.binding.per_item = true) ∧
        ∀ r ∈ rs, r.binding.per_item = true → RootItemBinding r.binding) := by
  let body := fun (it, seen) => server.items_at_root_loop.body it seen
  induction rs generalizing seen with
  | nil => exact ⟨seen, rfl, by simp⟩
  | cons r rs ih =>
    change Tests (iterate body (rs.length + 1 + 1) (⟨r::rs⟩, seen)) _
    cases each : r.binding.per_item with
    | false =>
      have go : body (⟨r::rs⟩, seen) = .ok (.cont (⟨rs⟩, seen)) := by
        simp [body, server.items_at_root_loop.body, each]
      rw [SchemaRules.iterate_step go]
      exact (ih seen).same (by simp [each])
    | true =>
      obtain ⟨b, run, spec⟩ := binds_at_root r.binding
      cases b with
      | false =>
        have stop : body (⟨r::rs⟩, seen) = .ok (.done false) := by
          simp [body, server.items_at_root_loop.body, each, run]
        exact ⟨false, SchemaRules.iterate_done stop, by simp [each, ← spec]⟩
      | true =>
        have go : body (⟨r::rs⟩, seen) = .ok (.cont (⟨rs⟩, true)) := by
          simp [body, server.items_at_root_loop.body, each, run]
        rw [SchemaRules.iterate_step go]
        exact (ih true).same (by simp [each, ← spec])

theorem items_at_root (m : descriptor.Method) :
    Tests (server.items_at_root m) (RootItems m) := by
  unfold server.items_at_root RootItems
  cases addr : m.address with
  | none =>
    simpa [alloc.vec.Vec.deref_eq, iter_eq_ok] using root_items_scan m.requirements.val false
  | some a =>
    cases each : a.binding.per_item
    · exact ⟨false, by simp [each], by simp [each]⟩
    · simpa [each] using binds_at_root a.binding

private theorem exact_atoms (xs : List Str) (out : Slice domain.Atom)
    (room : out.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ next, domain.Pattern.exactly_loop ⟨xs⟩ out = .ok next ∧
      next.val = out.val ++ xs.map .Literal := by
  let body := fun (it, atoms) => domain.Pattern.exactly_loop.body it atoms
  induction xs generalizing out with
  | nil => exact ⟨out, rfl, by simp⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    let next : Slice domain.Atom := ⟨out.val ++ [.Literal x], by simp; omega⟩
    have put : alloc.vec.Vec.push out (.Literal x) = .ok next :=
      alloc.vec.Vec.push_of_lt _ _ (by omega)
    have go : body (⟨x::xs⟩, out) = .ok (.cont (⟨xs⟩, next)) := by
      simp [body, domain.Pattern.exactly_loop.body, textClone, put]
    obtain ⟨done, run, atoms⟩ := ih next (by simp [next]; omega)
    refine ⟨done, ?_, by simp [atoms, next, List.append_assoc]⟩
    change iterate body (xs.length + 1 + 1) (⟨x::xs⟩, out) = _
    exact (SchemaRules.iterate_step go).trans run

theorem exactly (n : name.Name) :
    Gives Eq (domain.Pattern.exactly n) (fun p => p.atoms.val = n.segments.val.map .Literal) := by
  obtain ⟨atoms, run, contents⟩ := exact_atoms n.segments.val (alloc.vec.Vec.new _)
    (by simpa [alloc.vec.Vec.new] using n.segments.bound)
  have values : atoms.val = n.segments.val.map .Literal := by simpa [alloc.vec.Vec.new] using contents
  refine ⟨⟨atoms⟩, ⟨atoms⟩, ?_, rfl, ?_⟩
  · simp [domain.Pattern.exactly, nameSegments, into_iter_eq_ok, run]
  · rintro ⟨ps⟩
    refine ⟨fun h => congrArg domain.Pattern.mk (Slice.val_inj (h.trans values.symm)), ?_⟩
    intro h
    cases h
    exact values

private theorem pattern_copy (p : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  have copy : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => by
      cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]
  simp [domain.Pattern.Insts.CoreCloneClone.clone, copy]

/-- The service root as a pattern, fixed at depth zero. -/
def RootRegion : domain.Pattern := ⟨alloc.vec.Vec.new _⟩

/-- A malformed supplied parent cannot fall back to the service root. A parent whose name led where the caller may not see
    bounds the items as it would if the name had led nowhere. -/
def BatchRegion (m : descriptor.Method) (plan : request.Plan) (region : Option domain.Pattern) : Prop :=
  match plan.parent with
  | none => Pick (RootItems m) (· = some RootRegion) (· = none) region
  | some c =>
    match Absent c with
    | .Concrete n => ∃ p, p.atoms.val = n.segments.val.map .Literal ∧ region = some p
    | .Wildcard p => region = some p
    | _ => region = none

theorem batch_region (m : descriptor.Method) (plan : request.Plan) :
    Gives Eq (server.batch_region m plan) (BatchRegion m plan) := by
  unfold server.batch_region BatchRegion
  cases plan.parent with
  | none =>
    obtain ⟨b, run, spec⟩ := items_at_root m
    cases b <;> simp only [run, bind_ok, Bool.false_eq_true, ite_false, ite_true] <;>
      exact (ret rfl).same (by intro; simp [Pick, RootRegion, ← spec])
  | some c =>
    simp only [absent, bind_ok]
    cases Absent c
    case Concrete n =>
      obtain ⟨p, _, run, rfl, only⟩ := exactly n
      simp only [run, bind_ok]
      exact (ret rfl).same (by intro o; simp [only])
    case Wildcard p => simp only [pattern_copy, bind_ok]; exact ret rfl
    all_goals exact ret rfl

#print axioms batch_region
end AuthzProof.Enforcement
