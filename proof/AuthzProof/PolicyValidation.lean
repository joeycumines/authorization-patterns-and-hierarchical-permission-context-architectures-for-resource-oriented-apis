module
public import AuthzProof.Boundaries

/-! §§3.2–3.7. Validate the whole proposed document, including roles,
    membership edges and grants which are irrelevant to today's caller.
    The order of the checks determines the first reported fault. -/
@[expose] public section
open Aeneas.Bounded authz policy.document core.slice.iter
namespace AuthzProof.Grants
open Gives Hierarchy Expansion

/-- Representation facts about the Rust arguments, not well-formedness
    of the proposed policy. None of these facts implies a valid scope,
    active role, admissible site, or successful privacy check. -/
structure PolicyInput (p : Policy) : Prop extends ScopeNames p where
  credential : ∀ a ∈ p.bindings.val, Ceiling.Strings a.grant.ceiling
  sites : ∀ s ∈ p.ceilings.val, Ceiling.Strings s.ceiling
  levels : ∀ b ∈ p.boundaries.val, LiteralStorage b.level

def Inspect (rule : α → Checked Unit → Prop) (xs : List α) :=
  Goes (fun _ => rule) Accept () xs

inductive Inspected (xs : List α) : ControlFlow (Iter α) (Checked Unit) → Checked Unit → Prop
  | next : Inspected xs (.cont ⟨xs⟩) (.Ok ())
  | err {e} : Inspected xs (.done (.Err e)) (.Err e)

theorem inspect (body : Iter α → Result (ControlFlow (Iter α) (Checked Unit)))
    (rule : α → Checked Unit → Prop) (xs : List α)
    (stop : body ⟨[]⟩ = .ok (.done (.Ok ())))
    (step : ∀ x ∈ xs, ∀ rest, Gives (Inspected rest) (body ⟨x::rest⟩) (rule x)) :
    Gives Eq (loop body ⟨xs⟩) (Inspect rule xs) := by
  induction xs with
  | nil =>
    exact ⟨_,_,SchemaRules.iterate_done (n := 0) stop,rfl,
      fun _ => ⟨fun h => by cases h with | nil eq => exact eq,fun h => .nil h⟩⟩
  | cons x xs ih =>
    obtain ⟨_,_,run,view,only⟩ := step x List.mem_cons_self xs
    change Gives Eq (iterate body (xs.length+1+1) ⟨x::xs⟩) _
    cases view with
    | next =>
      rw [SchemaRules.iterate_step run]
      refine (ih (fun _ h => step _ (List.mem_cons_of_mem _ h))).same
        fun _ => ⟨?_,fun h => .on ((only _).mpr rfl) h⟩
      intro h;cases h with
      | err first => cases (only _).mp first
      | on _ rest => exact rest
    | err =>
      rw [SchemaRules.iterate_done run]
      refine ⟨_,_,rfl,rfl,fun _ => ⟨?_,fun h => h ▸ .err ((only _).mpr rfl)⟩⟩
      intro h;cases h with
      | err first => exact (only _).mp first
      | on first _ => cases (only _).mp first

def Site (c : descriptor.Catalog) (s : policy.ScopedCeiling) :=
  Then (Scope c s.scope) fun _ => Then (Ceiling.Meaning s.ceiling) fun _ => Accept ()

theorem sites (c : descriptor.Catalog) (sites : Slice policy.ScopedCeiling) (strings : ∀ s ∈ sites.val, Ceiling.Strings s.ceiling) :
    Gives Eq (policy.expand.validate_sites c sites) (Inspect (Site c) sites.val) := by
  refine inspect (policy.expand.validate_sites_loop.body c) _ _ rfl ?_
  intro s mem rest
  unfold policy.expand.validate_sites_loop.body Site
  refine known rfl (tries (scope_gives _ _) (fun _ _ => ?_) (fun _ => ⟨_,rfl,.err⟩))
  exact tries (Ceiling.validate s.ceiling (strings s mem)) (fun _ _ => ret Inspected.next)
    (fun _ => ⟨_,rfl,.err⟩)

/-- The API declares a Get or a List of the resource, so the permissions of those methods decide who can name it. -/
def ReadDeclared (c : descriptor.Catalog) (n : name.Name) : Prop :=
  ∃ m ∈ c.methods.val, ∃ a, m.address = some a ∧ (a.operation = .Get ∨ a.operation = .List) ∧
    ∃ r ∈ c.resources.val, r.resource_type = a.resource_type ∧ ∃ p ∈ r.patterns.val, Binds p n

theorem names_type (c : descriptor.Catalog) (id : Str) (n : name.Name) :
    Tests (policy.expand.names_type c id n) (∃ r ∈ c.resources.val, r.resource_type = id ∧ ∃ p ∈ r.patterns.val, Binds p n) := by
  refine Scan.any (policy.expand.names_type_loop.body id n)
    (fun r => r.resource_type = id ∧ ∃ p ∈ r.patterns.val, Binds p n) rfl ?_ c.resources.val
  intro r rs
  obtain ⟨b,run,iff⟩ := in_domain r.patterns n
  by_cases same : r.resource_type = id <;> cases b <;>
    simp [policy.expand.names_type_loop.body,Lookup.equal,same,run,← iff]

private theorem operation_is (a b : descriptor.Standard) :
    Tests (descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a b) (a = b) := by
  cases a <;> cases b <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

theorem has_served_read (c : descriptor.Catalog) (n : name.Name) :
    Tests (policy.expand.has_served_read c n) (ReadDeclared c n) := by
  refine Scan.any (policy.expand.has_served_read_loop.body c n)
    (fun m => ∃ a, m.address = some a ∧ (a.operation = .Get ∨ a.operation = .List) ∧
      ∃ r ∈ c.resources.val, r.resource_type = a.resource_type ∧ ∃ p ∈ r.patterns.val, Binds p n) rfl ?_ c.methods.val
  intro m ms
  cases at_ : m.address with
  | none => simp [policy.expand.has_served_read_loop.body,at_]
  | some a =>
    obtain ⟨b,run,iff⟩ := names_type c a.resource_type n
    obtain ⟨g,get,isGet⟩ := operation_is a.operation .Get
    obtain ⟨l,list,isList⟩ := operation_is a.operation .List
    cases g <;> cases l <;> cases b <;>
      simp [policy.expand.has_served_read_loop.body,at_,get,list,run,← iff,← isGet,← isList]

/-- §3.6. The deployment may say who can name a resource only where no Get or List of it decides that. -/
def VisibleSite (c : descriptor.Catalog) (e : VisibleParent) :=
  Pick (e.subject.bytes.val = []) (Reject .InvalidSubject) <|
  Check (IsResource c e.scope ∧ ¬ ReadDeclared c e.scope) .InvalidScope

theorem parents (p : Policy) (c : descriptor.Catalog) :
    Gives Eq (policy.expand.Policy.validate_visible_parents p c) (Inspect (VisibleSite c) p.visible_parents.val) := by
  refine inspect (policy.expand.Policy.validate_visible_parents_loop.body c) _ _ rfl ?_
  intro e _ rest
  unfold policy.expand.Policy.validate_visible_parents_loop.body VisibleSite Check
  refine known rfl (known (textIsEmpty _) (SchemaRules.pick_known (fun _ => ret Inspected.err) (fun _ => ?_)))
  refine known (nameIsRoot _) ?_
  by_cases root : e.scope.segments.val = []
  · rw [pick_false (fun h => h.1.1 root)]
    exact SchemaRules.becomes (ite_eq_left (decide_eq_true root)) (ret Inspected.err)
  refine SchemaRules.becomes (ite_eq_right (mt decide_eq_true_iff.mp root)) ?_
  obtain ⟨b,known_,there⟩ := catalog_is_resource c e.scope
  obtain ⟨d,read,served⟩ := has_served_read c e.scope
  cases b with
  | false =>
    rw [pick_false (fun h => Bool.false_ne_true (there.mpr h.1))]
    exact known known_ (ret Inspected.err)
  | true =>
    refine known known_ (known read ?_)
    cases d with
    | true => rw [pick_false (fun h => h.2 (served.mp rfl))];exact ret Inspected.err
    | false => rw [pick_true ⟨there.mp rfl,mt served.mpr Bool.false_ne_true⟩];exact ret Inspected.next

def LinkedPeople (p : Policy) :=
  ∀ link ∈ p.memberships.val, link.group.bytes.val ≠ [] ∧ link.subject.bytes.val ≠ []

theorem memberships (p : Policy) :
    Gives Eq (policy.expand.Policy.validate_memberships p) (Check (LinkedPeople p) .InvalidSubject) := by
  refine all_checked policy.expand.Policy.validate_memberships_loop.body _ _ _ rfl ?_
  intro x _ xs
  by_cases a : x.group.bytes.val = [] <;> by_cases b : x.subject.bytes.val = [] <;>
    simp [policy.expand.Policy.validate_memberships_loop.body,textIsEmpty,a,b]

def AsWrittenTypes (p : Policy) (c : descriptor.Catalog) :=
  ∀ id ∈ p.as_written_types.val, ∃ r ∈ c.resources.val, r.resource_type = id

private theorem declared_type (id : Str) (rs : List descriptor.Resource) (prior : Bool) :
    Tests (policy.expand.Policy.validate_as_written_loop0_loop0 ⟨rs⟩ id prior)
      (prior = true ∨ ∃ r ∈ rs, r.resource_type = id) := by
  induction rs generalizing prior with
  | nil => exact ⟨prior,rfl,by simp⟩
  | cons r rs ih =>
    let body := fun t : Iter descriptor.Resource × Bool =>
      policy.expand.Policy.validate_as_written_loop0_loop0.body id t.1 t.2
    change Tests (iterate body (rs.length+1+1) (⟨r::rs⟩,prior)) _
    let next := prior || decide (r.resource_type = id)
    have go : body (⟨r::rs⟩,prior) = .ok (.cont (⟨rs⟩,next)) := by
      by_cases eq : r.resource_type = id <;>
        simp [body,policy.expand.Policy.validate_as_written_loop0_loop0.body,next,eq,Lookup.equal]
    rw [SchemaRules.iterate_step go]
    exact (ih next).same (by simp [next,or_assoc])

theorem as_written_types (p : Policy) (c : descriptor.Catalog) :
    Gives Eq (policy.expand.Policy.validate_as_written p c)
      (Check (AsWrittenTypes p c) .InvalidResourceType) := by
  refine all_checked (policy.expand.Policy.validate_as_written_loop0.body c) _ _ _ rfl ?_
  intro id _ rest
  obtain ⟨b,run,spec⟩ := declared_type id c.resources.val false
  simp only [Bool.false_eq_true,false_or] at spec
  cases b <;> simp [policy.expand.Policy.validate_as_written_loop0.body,run,← spec]

theorem assignments_checked {p} (input : PolicyInput p) {c} (fit : Authoring.ServiceBound c) (direct : Bool) :
    Gives Eq (policy.expand.validate_loop0 ⟨p.bindings.val⟩ c p.roles p.bindings p.memberships
      p.boundaries p.visible_parents p.ceilings p.as_written_types direct)
      (Inspect (fun a => Then (CheckAssignment p c a direct) (fun _ => Accept ())) p.bindings.val) := by
  refine inspect (policy.expand.validate_loop0.body c p.roles p.bindings p.memberships p.boundaries
    p.visible_parents p.ceilings p.as_written_types direct) _ _ rfl ?_
  intro a mem rest
  unfold policy.expand.validate_loop0.body
  exact known rfl (tries (assignment_check input.toScopeNames fit a (input.assignments a mem)
    (input.credential a mem) direct) (fun _ _ => ret Inspected.next) (fun _ => ⟨_,rfl,.err⟩))

def Validation (c : descriptor.Catalog) (p : Policy) (direct : Bool) : Checked Unit → Prop :=
  Pick (262144 < p.bindings.val.length) (Reject .Capacity) <|
  Then (Roles.RolesMeaning c p) fun _ =>
  Then (Inspect (Site c) p.ceilings.val) fun _ =>
  Pick (direct = true ∧ p.boundaries.val ≠ []) (Reject .NotAdditive) <|
  Then (Check (∀ b ∈ p.boundaries.val, BoundaryValid c b) .InvalidPrivacy) fun _ =>
  Then (Inspect (VisibleSite c) p.visible_parents.val) fun _ =>
  Then (Check (LinkedPeople p) .InvalidSubject) fun _ =>
  Then (Check (AsWrittenTypes p c) .InvalidResourceType) fun _ =>
  Inspect (fun a => Then (CheckAssignment p c a direct) (fun _ => Accept ())) p.bindings.val

theorem validate {p} (input : PolicyInput p) {c} (fit : Authoring.ServiceBound c) (direct : Bool) :
    Gives Eq (policy.expand.validate c p direct) (Validation c p direct) := by
  have roles := of_iff (by obtain ⟨r,run,_⟩ := Roles.roles c fit p;exact ⟨r,run⟩) (Roles.roles_iff c fit p)
  unfold policy.expand.validate Validation
  refine pick_iff ShapeBound.below (fun _ => ret rfl) (fun _ => ?_)
  refine tries roles (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
  refine tries (sites c p.ceilings input.sites) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
  have bare : alloc.vec.Vec.is_empty p.boundaries = .ok (decide (p.boundaries.val = [])) := by
    cases h : p.boundaries.val <;> simp [alloc.vec.Vec.is_empty,h]
  cases direct with
  | false =>
    rw [pick_false (fun h => Bool.false_ne_true h.1)]
    refine tries (boundaries c p input.levels) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
    refine tries (parents p c) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
    refine tries (memberships p) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
    exact tries (as_written_types p c) (fun _ _ => known rfl (assignments_checked input fit false))
      (fun _ => ⟨_,rfl,rfl⟩)
  | true =>
    refine known bare ?_
    by_cases none_ : p.boundaries.val = []
    · rw [pick_false (fun h => h.2 none_)]
      refine SchemaRules.becomes (ite_eq_left (decide_eq_true none_)) ?_
      refine tries (boundaries c p input.levels) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
      refine tries (parents p c) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
      refine tries (memberships p) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
      exact tries (as_written_types p c) (fun _ _ => known rfl (assignments_checked input fit true))
        (fun _ => ⟨_,rfl,rfl⟩)
    · rw [pick_true ⟨rfl,none_⟩]
      exact SchemaRules.becomes (ite_eq_right (mt decide_eq_true_iff.mp none_)) (ret rfl)

theorem binding_limit {c p direct} (h : Validation c p direct (.Ok ())) : p.bindings.val.length ≤ 262144 := by
  rcases h with ⟨_,bad⟩ | ⟨le,_⟩
  · cases bad
  exact Nat.le_of_not_gt le

/-- §3.5. A direct projection never has a declared boundary. -/
theorem direct_open {c p} (h : Validation c p true (.Ok ())) : p.boundaries.val = [] := by
  rcases h with ⟨_,bad⟩ | ⟨_,h⟩
  · cases bad
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨_,_,⟨_,bad⟩ | ⟨open_,_⟩⟩ := SchemaRules.Then.ok h
  · cases bad
  · exact Classical.byContradiction fun h => open_ ⟨rfl,h⟩

/-- Each stored grant of a policy that was accepted passed its own check. -/
theorem checked_assignments {c p direct} (h : Validation c p direct (.Ok ())) :
    Inspect (fun a => Then (CheckAssignment p c a direct) (fun _ => Accept ())) p.bindings.val (.Ok ()) := by
  rcases h with ⟨_,bad⟩ | ⟨_,h⟩
  · cases bad
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨_,_,⟨_,bad⟩ | ⟨_,h⟩⟩ := SchemaRules.Then.ok h
  · cases bad
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  exact h

#print axioms validate
#print axioms direct_open
end AuthzProof.Grants
