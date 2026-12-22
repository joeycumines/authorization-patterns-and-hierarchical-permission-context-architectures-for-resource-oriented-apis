module
public import AuthzProof.ResumeState
public import AuthzProof.Demand

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives Grants

abbrev ResumeRoot : name.Name := ⟨Str.ofBytes [], Vec.new _⟩

def DirectParentParts (n : name.Name) : List Str :=
  n.segments.val.take (n.segments.val.length - if n.segments.val.length % 2 = 0 then 2 else 1)

def DirectParent (child parent : name.Name) : Prop :=
  Represented parent ∧ parent.segments.val = DirectParentParts child

def ParentSpelling (n : name.Name) (path : Str) : Prop :=
  path.bytes.val = spelling (DirectParentParts n)

theorem direct_parent {n : name.Name} (rep : Represented n) :
    ∃ parent, name.Name.parent n = .ok parent ∧ DirectParent n parent := nameParent n rep

theorem DirectParent.spelling {n p} (h : DirectParent n p) : ParentSpelling n p.path := by
  simp only [ParentSpelling, ← h.2]
  exact h.1

theorem name_ne (a b : name.Name) :
    core.cmp.PartialEq.ne.trait_default name.Name.Insts.CoreCmpPartialEqName a b =
      .ok (!decide (a.path = b.path)) := by
  change (name.Name.Insts.CoreCmpPartialEqName.eq a b >>= _) = _
  rw [nameEquality, bind_ok]
  rfl

def Authorizes (p : Pending) (key : Str) (target : name.Name) (facts : policy.Facts) : Prop :=
  Decision.Established p.rules.val key target ∨
    (¬ Decision.Refused p.rules.val key target p.errors ∧
      Demands.Supported p.rules.val key target p.predicates.val ∧
      Decision.Allows p.rules.val key target facts p.errors p.subject p.revision)

theorem authorized_exact (p : Pending) (key : Str) (target : name.Name) (facts : policy.Facts) :
    Tests (server.flow.authorized p key target facts) (Authorizes p key target facts) := by
  obtain ⟨view, preview, refused, established, _⟩ := Decision.screening p.rules key target p.errors
  obtain ⟨support, supported, supportSpec⟩ := Demands.supported p.rules key target p.predicates
  obtain ⟨d, decision, allowed, _⟩ := Decision.decision p.rules key target facts p.errors p.subject p.revision
  have permitted : policy.Decision.Insts.CoreCmpPartialEqDecision.eq d .Allow =
      .ok (match d with | .Allow => true | .Deny => false) := by cases d <;> rfl
  cases view <;> cases support <;> cases d <;>
    simp [Tests, server.flow.authorized, preview, supported, decision, Authorizes,
      ← refused, ← established, ← supportSpec, ← allowed, alloc.string.String.deref,
      alloc.string.String.as_str, alloc.vec.Vec.deref_eq, permitted]

def Passes (p : Pending) (key : Str) (row : server.Observation) : Prop :=
  ∃ facts, row.row = .Member facts ∧ Authorizes p key row.name facts

theorem passes_exact (p : Pending) (key : Str) (row : server.Observation) :
    Tests (server.flow.passes p key row) (Passes p key row) := by
  cases presence : row.row with
  | Member facts => simpa [server.flow.passes, Passes, presence] using authorized_exact p key row.name facts
  | _ => simp [Tests, server.flow.passes, Passes, presence]

def ReadCheck (p : Pending) (target : name.Name) (facts : policy.Facts)
    (req : Str × descriptor.Target) : Prop :=
  match req.2 with
  | .Root => Decision.Established p.rules.val req.1 ResumeRoot
  | .Resource _ => Authorizes p req.1 target facts
  | .Parent _ | .ParentOf _ => ∃ parent, DirectParent target parent ∧ Decision.Established p.rules.val req.1 parent

def ServedRead (p : Pending) (target : name.Name) (facts : policy.Facts)
    (read : List (Str × descriptor.Target)) : Prop :=
  read ≠ [] ∧ ∀ req ∈ read, ReadCheck p target facts req

theorem DirectParent.unique {n p q} (a : DirectParent n p) (b : DirectParent n q) : p = q := by
  have parts := a.2.trans b.2.symm
  have path : p.path = q.path := by
    have bytes := a.spelling.trans b.spelling.symm
    cases hp : p.path
    cases hq : q.path
    rw [hp, hq] at bytes
    simp only [Str.mk.injEq]
    exact Slice.val_inj bytes
  cases p
  cases q
  simp only [name.Name.mk.injEq]
  exact ⟨path, Slice.val_inj parts⟩

private theorem read_requirement (p : Pending) (target : name.Name) (facts : policy.Facts)
    (rep : Represented target) (key : Str) (t : descriptor.Target) :
    ∃ b, (b = true ↔ ReadCheck p target facts (key,t)) ∧
      ∀ read rest, server.flow.readable_loop.body read target facts ⟨(key,t)::rest⟩ p =
        .ok (if b then .cont (⟨rest⟩,p) else .done false) := by
  obtain ⟨parent, parentCall, parentSpec⟩ := direct_parent rep
  obtain ⟨r, rc, _, rs, _⟩ := Decision.screening p.rules key ResumeRoot p.errors
  obtain ⟨q, qc, _, qs, _⟩ := Decision.screening p.rules key parent p.errors
  obtain ⟨b, bc, bs⟩ := authorized_exact p key target facts
  have only (a : name.Name) : DirectParent target a ↔ a = parent :=
    ⟨fun h => h.unique parentSpec, fun h => h.symm ▸ parentSpec⟩
  have parentAllowed : (∃ a, DirectParent target a ∧ Decision.Established p.rules.val key a) ↔
      q = .Allowed := by
    simp [only, ← qs]
  cases t <;>
    simp only [ReadCheck, parentAllowed, ← rs, ← bs] <;>
    cases r <;> cases q <;> cases b <;>
    simp [server.flow.readable_loop.body, core.slice.iter.IteratorSliceIter.next_cons, nameRoot,
      alloc.string.String.deref, alloc.string.String.as_str, parentCall, rc, qc, bc]

theorem readable_exact (p : Pending) (target : name.Name) (facts : policy.Facts)
    (rep : Represented target) (read : Slice (Str × descriptor.Target)) :
    Tests (server.flow.readable read p target facts) (ServedRead p target facts read.val) := by
  let body (x : core.slice.iter.Iter (Str × descriptor.Target) × Pending) :=
    server.flow.readable_loop.body read target facts x.1 x.2
  have scan (xs : List (Str × descriptor.Target)) :
      Tests (iterate body (xs.length + 1) (⟨xs⟩,p))
        (read.val ≠ [] ∧ ∀ req ∈ xs, ReadCheck p target facts req) := by
    induction xs with
    | nil =>
      have stop : body (⟨[]⟩,p) = .ok (.done (!decide (read.val = []))) := by
        simp only [body, server.flow.readable_loop.body, core.slice.iter.IteratorSliceIter.next_nil,
          core.slice.Slice.is_empty, bind_ok]
        cases read.val <;> rfl
      rw [SchemaRules.iterate_done stop]
      exact ⟨_, rfl, by simp⟩
    | cons x xs ih =>
      rcases x with ⟨key,t⟩
      obtain ⟨b, spec, step⟩ := read_requirement p target facts rep key t
      cases b with
      | false =>
        have stop : body (⟨(key,t)::xs⟩,p) = .ok (.done false) := step read xs
        rw [List.length_cons, SchemaRules.iterate_done stop]
        exact ⟨false, rfl, by simp [← spec]⟩
      | true =>
        have step' : body (⟨(key,t)::xs⟩,p) = .ok (.cont (⟨xs⟩,p)) := step read xs
        rw [List.length_cons, SchemaRules.iterate_step step']
        simpa [← spec] using ih
  exact scan read.val

def CollisionStatus (t : Task) (p : Pending) (target : name.Name) (facts : policy.Facts) :
    server.Status → Prop :=
  Pick (∃ read ∈ t.reads.val, ServedRead p target facts read.val)
    (· = ⟨.Single .AlreadyExists, t.denial.domain, Vec.new _⟩) (· = t.denial)

theorem collision_exact (t : Task) (p : Pending) (target : name.Name) (facts : policy.Facts)
    (rep : Represented target) :
    Gives Eq (collision t p target facts) (CollisionStatus t p target facts) := by
  let body := collision_loop.body t.denial p target facts
  have scan (rs : List (Slice (Str × descriptor.Target))) :
      Gives Eq (iterate body (rs.length + 1) ⟨rs⟩)
        (Pick (∃ read ∈ rs, ServedRead p target facts read.val)
          (· = ⟨.Single .AlreadyExists, t.denial.domain, Vec.new _⟩) (· = t.denial)) := by
    induction rs with
    | nil =>
      have stop : body ⟨[]⟩ = .ok (.done t.denial) := by
        simp [body, collision_loop.body, core.slice.iter.IteratorSliceIter.next_nil, Handler.statusClone]
      rw [SchemaRules.iterate_done stop]
      exact (ret rfl).same (fun s => by simp [Pick])
    | cons read rs ih =>
      obtain ⟨b, run, spec⟩ := readable_exact p target facts rep read
      cases b with
      | false =>
        have cont : body ⟨read::rs⟩ = .ok (.cont ⟨rs⟩) := by
          simp [body, collision_loop.body, core.slice.iter.IteratorSliceIter.next_cons, run]
        rw [List.length_cons, SchemaRules.iterate_step cont]
        exact ih.same (fun s => by simp [Pick, ← spec])
      | true =>
        have stop : body ⟨read::rs⟩ = .ok (.done ⟨.Single .AlreadyExists, t.denial.domain, Vec.new _⟩) := by
          simp [body, collision_loop.body, core.slice.iter.IteratorSliceIter.next_cons, run,
            alloc.string.String.deref, alloc.string.String.as_str, (Handler.constructors t.denial.domain).2.1]
          exact Slice.val_inj rfl
        rw [List.length_cons, SchemaRules.iterate_done stop]
        exact (ret rfl).same (fun s => by simp [Pick, ← spec])
  exact scan t.reads.val

end AuthzProof.Enforcement
