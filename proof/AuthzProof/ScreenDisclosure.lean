module
public import AuthzProof.ScreenRanges

/-! §4.3. An unconditionally callable List can disclose a concrete miss.
A wildcard or indirect miss needs a proof across the candidate ranges. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
set_option linter.unusedSimpArgs false
namespace AuthzProof.Enforcement
open Grants Hierarchy

private abbrev RequirementScan :=
  Iter descriptor.Requirement × Bool →
    Result (ControlFlow (Iter descriptor.Requirement × Bool) Bool)

def Mandatory (P : descriptor.Requirement → Prop) (rs : List descriptor.Requirement)
    (seen : Bool) : Prop :=
  (seen = true ∨ ∃ r ∈ rs, r.condition = none) ∧ ∀ r ∈ rs, r.condition = none → P r

private theorem mandatory (body : RequirementScan) (P : descriptor.Requirement → Prop)
    (last : ∀ seen, body (⟨[]⟩, seen) = .ok (.done seen))
    (skip : ∀ r rs seen, r.condition ≠ none → body (⟨r::rs⟩, seen) = .ok (.cont (⟨rs⟩, seen)))
    (turn : ∀ r rs seen, r.condition = none →
      (P r ∧ body (⟨r::rs⟩, seen) = .ok (.cont (⟨rs⟩, true))) ∨
      (¬ P r ∧ body (⟨r::rs⟩, seen) = .ok (.done false)))
    (rs : List descriptor.Requirement) (seen : Bool) :
    Tests (loop body (⟨rs⟩, seen)) (Mandatory P rs seen) := by
  induction rs generalizing seen with
  | nil => exact ⟨seen, SchemaRules.iterate_done (last seen), by simp [Mandatory]⟩
  | cons r rs ih =>
    change Tests (iterate body (rs.length + 1 + 1) (⟨r::rs⟩, seen)) _
    by_cases plain : r.condition = none
    · rcases turn r rs seen plain with ⟨yes, go⟩ | ⟨no, stop⟩
      · rw [SchemaRules.iterate_step go]
        exact (ih true).same (by simp [Mandatory, plain, yes])
      exact ⟨false, SchemaRules.iterate_done stop, by simp [Mandatory, plain, no]⟩
    rw [SchemaRules.iterate_step (skip r rs seen plain)]
    exact (ih seen).same (by simp [Mandatory, plain])

private theorem root_target (t : descriptor.Target) :
    Tests (descriptor.Target.is_root t) (t = .Root) := by
  cases t <;> simp [Tests, descriptor.Target.is_root]

private theorem binding_target (b : descriptor.Binding) {t : descriptor.Target} (h : b.target = t) :
    descriptor.Binding.mk t b.patterns b.per_item b.wildcard_variables = b := by
  subst t
  rfl

private theorem patterns_overlap (ps : Slice domain.Pattern) (range : domain.Pattern) :
    Tests (domain.overlaps_any ps range) (∃ p ∈ ps.val, Overlaps p range) := by
  unfold domain.overlaps_any domain.overlaps_any_loop
  rw [into_iter_eq_ok, bind_ok]
  exact Scan.any (domain.overlaps_any_loop.body range) (fun p => Overlaps p range) rfl
    (fun p _ => Tests.step (pattern_overlaps p range)) ps.val

def RangeBinding (b : descriptor.Binding) (site : domain.Pattern) : Prop :=
  b.target = .Root ∨ ∃ ps, Domains b ps ∧ ∃ p ∈ ps.val, Overlaps p site

private theorem binds_range (b : descriptor.Binding) (site : domain.Pattern) :
    Tests (server.binds_range b site) (RangeBinding b site) := by
  obtain ⟨ps, _, run, rfl, only⟩ := domains b
  obtain ⟨root, test, iff⟩ := root_target b.target
  let body := server.binds_range_loop.body b site
  have scan : ∀ xs, Tests (loop body ⟨xs⟩) (root = true ∨ ∃ p ∈ xs, Overlaps p site) := by
    intro xs
    induction xs with
    | nil =>
      exact ⟨root, SchemaRules.iterate_done (by simp [body, server.binds_range_loop.body, test]), by simp⟩
    | cons p xs ih =>
      change Tests (iterate body (xs.length + 1 + 1) ⟨p::xs⟩) _
      obtain ⟨ok, check, overlap⟩ := pattern_overlaps p site
      cases ok with
      | true =>
        exact ⟨true, SchemaRules.iterate_done (by simp [body, server.binds_range_loop.body, check]),
          by simp [← overlap]⟩
      | false =>
        have go : body ⟨p::xs⟩ = .ok (.cont ⟨xs⟩) := by
          simp [body, server.binds_range_loop.body, check]
        rw [SchemaRules.iterate_step go]
        exact ih.same (by simp [← overlap])
  simp only [server.binds_range, run, bind_ok, alloc.vec.Vec.deref_eq, iter_eq_ok]
  exact (scan ps.val).same (by simp [RangeBinding, only, ← iff])

def ParentPattern (p : domain.Pattern) : domain.Pattern :=
  ⟨⟨above p.atoms.val, Nat.lt_of_le_of_lt (List.length_take_le' ..) p.atoms.bound⟩⟩

def RangeSite (t : descriptor.Target) (range : domain.Pattern) : domain.Pattern :=
  match t with
  | .Root => ⟨alloc.vec.Vec.new _⟩
  | .Resource _ => range
  | .Parent _ | .ParentOf _ => ParentPattern range

private theorem clone_pattern (p : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  have copy : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => by
      cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]
  simp [domain.Pattern.Insts.CoreCloneClone.clone, copy]

def RangeRead (rs : List policy.Rule) (bs : Slice policy.document.Boundary) (range : domain.Pattern)
    (r : descriptor.Requirement) : Prop :=
  let site := RangeSite r.binding.target range
  RangeBinding r.binding site ∧ RangeHeld rs bs r.permission.key site

private theorem observes_range (m : descriptor.Method) (range : domain.Pattern) (rs : Slice policy.Rule)
    (bs : Slice policy.document.Boundary) :
    Tests (server.observes_range m range rs bs) (Mandatory (RangeRead rs.val bs range) m.requirements.val false) := by
  let body : RequirementScan := fun (it, seen) => server.observes_range_loop.body range rs bs it seen
  refine mandatory body (RangeRead rs.val bs range) (fun seen => rfl) ?_ ?_ _ false
  · intro r xs seen conditional
    cases eq : r.condition <;> simp_all [body, server.observes_range_loop.body, core.option.Option.is_some]
  intro r xs seen plain
  let site := RangeSite r.binding.target range
  obtain ⟨b, bound, binds⟩ := binds_range r.binding site
  obtain ⟨a, total, holds⟩ := universal rs r.permission.key site
  obtain ⟨h, probe, priv⟩ := private_below bs r.permission.key site
  have turn : body (⟨r::xs⟩, seen) = .ok (if b && a && !h then
        .cont (⟨xs⟩, true) else .done false) := by
    simp only [body, server.observes_range_loop.body, IteratorSliceIter.next_cons, bind_ok,
      plain, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
    cases tgt : r.binding.target <;>
      simp only [site, RangeSite, tgt, ParentPattern, above] at bound total probe
    all_goals
      cases b <;> cases a <;> cases h <;>
        simp [binding_target r.binding tgt, bound, total, probe, clone_pattern, pattern_parent]
  change b = true ↔ RangeBinding r.binding (RangeSite r.binding.target range) at binds
  cases b <;> cases a <;> cases h <;> simp [turn, RangeRead, RangeHeld, ← binds, ← holds, ← priv, site]

def CoveringResource (c : descriptor.Catalog) (ty : Str) (range : domain.Pattern) : Prop :=
  ∃ r, Scan.First (fun r => r.resource_type = ty) c.resources.val r ∧
    ∃ p ∈ r.patterns.val, Overlaps p range

private theorem covering_resource (c : descriptor.Catalog) (ty : Str) (range : domain.Pattern) :
    Tests (server.reads_range_loop0 ⟨c.resources.val⟩ range ty) (CoveringResource c ty range) := by
  let body := server.reads_range_loop0.body range ty
  suffices scan : ∀ xs, Tests (loop body ⟨xs⟩)
      (∃ r, Scan.First (fun r => r.resource_type = ty) xs r ∧ ∃ p ∈ r.patterns.val, Overlaps p range) from
    scan c.resources.val
  intro xs
  induction xs with
  | nil => exact ⟨false, rfl, by simp [Scan.First]⟩
  | cons r rs ih =>
    change Tests (iterate body (rs.length + 1 + 1) ⟨r::rs⟩) _
    by_cases same : r.resource_type = ty
    · obtain ⟨yes, test, overlap⟩ := patterns_overlap r.patterns range
      have stop : body ⟨r::rs⟩ = .ok (.done yes) := by
        simp [body, server.reads_range_loop0.body, Lookup.equal, same, test, alloc.vec.Vec.deref_eq]
      exact ⟨yes, SchemaRules.iterate_done stop, by simp [Scan.First.cons, same, overlap]⟩
    have go : body ⟨r::rs⟩ = .ok (.cont ⟨rs⟩) := by
      simp [body, server.reads_range_loop0.body, Lookup.equal, same]
    rw [SchemaRules.iterate_step go]
    exact ih.same (by simp [Scan.First.cons, same])

def ReadsRange (c : descriptor.Catalog) (m : descriptor.Method) (range : domain.Pattern) : Prop :=
  ∃ a, m.address = some a ∧ (a.operation = .Get ∨ a.operation = .List) ∧
    AddressOnly m ∧ CoveringResource c a.resource_type range

private theorem reads_range (c : descriptor.Catalog) (m : descriptor.Method) (p : domain.Pattern) :
    Tests (server.reads_range c m p) (ReadsRange c m p) := by
  unfold server.reads_range ReadsRange
  cases addr : m.address with
  | none => exact ⟨false, rfl, by simp⟩
  | some a =>
    obtain ⟨g, get, gIff⟩ := served_read m a.resource_type .Get
    obtain ⟨l, list, lIff⟩ := served_read m a.resource_type .List
    simp [ReadAs, addr] at gIff lIff
    have reads : (a.operation = .Get ∨ a.operation = .List) ∧ AddressOnly m ↔ g = true ∨ l = true := by
      rw [gIff, lIff]; exact or_and_right
    have sameLoops : server.reads_range_loop1 ⟨c.resources.val⟩ p a.resource_type =
        server.reads_range_loop0 ⟨c.resources.val⟩ p a.resource_type := rfl
    have rule : (∃ a', some a = some a' ∧ (a'.operation = .Get ∨ a'.operation = .List) ∧
        AddressOnly m ∧ CoveringResource c a'.resource_type p) ↔
        (g = true ∨ l = true) ∧ CoveringResource c a.resource_type p := by
      constructor
      · rintro ⟨_, eq, op, served, overlap⟩
        cases Option.some.inj eq
        exact ⟨reads.mp ⟨op, served⟩, overlap⟩
      · rintro ⟨op, overlap⟩
        exact ⟨a, rfl, (reads.mpr op).1, (reads.mpr op).2, overlap⟩
    rw [rule]
    cases g <;> cases l <;>
      simp [get, list, alloc.string.String.deref, alloc.string.String.as_str, iter_eq_ok,
        alloc.vec.Vec.deref_eq, sameLoops]
    all_goals first | exact covering_resource c a.resource_type p | exact ⟨false, rfl, by simp⟩

def ObservableRange (c : descriptor.Catalog) (rs : List policy.Rule) (bs : Slice policy.document.Boundary)
    (range : domain.Pattern) : Prop :=
  ∃ m ∈ c.methods.val, ReadsRange c m range ∧ Mandatory (RangeRead rs bs range) m.requirements.val false

private theorem range_observable (c : descriptor.Catalog) (range : domain.Pattern)
    (rs : Slice policy.Rule) (bs : Slice policy.document.Boundary) :
    Tests (server.range_observable c range rs bs) (ObservableRange c rs.val bs range) := by
  unfold server.range_observable server.range_observable_loop ObservableRange
  simp only [descriptor.Catalog.impl.methods, alloc.vec.Vec.deref_eq, into_iter_eq_ok, bind_ok]
  refine Scan.any (server.range_observable_loop.body c range rs bs)
    (fun m => ReadsRange c m range ∧ Mandatory (RangeRead rs.val bs range) m.requirements.val false)
    rfl ?_ c.methods.val
  intro m xs
  obtain ⟨a, read, byRead⟩ := reads_range c m range
  obtain ⟨b, observe, byObs⟩ := observes_range m range rs bs
  cases a <;> cases b <;> simp [server.range_observable_loop.body, read, observe, ← byRead, ← byObs]

private theorem all_observable (c : descriptor.Catalog) (ps : Slice domain.Pattern)
    (rs : Slice policy.Rule) (bs : Slice policy.document.Boundary) :
    Tests (server.all_observable c ps rs bs)
      (Across ps.val (fun p => p.atoms.val = [] ∨ ObservableRange c rs.val bs p)) := by
  have scan := screen_all (server.all_observable_loop.body c ps rs bs)
    (fun p => p.atoms.val = [] ∨ ObservableRange c rs.val bs p)
    (!decide (ps.val = [])) (by simp [server.all_observable_loop.body, slice_empty])
    (by
      intro p xs
      obtain ⟨b, run, spec⟩ := range_observable c p rs bs
      by_cases root : p.atoms.val = [] <;> cases b <;>
        simp [server.all_observable_loop.body, empty, root, run, ← spec]) ps.val
  simpa [server.all_observable, server.all_observable_loop, into_iter_eq_ok] using
    scan.same (Q := Across ps.val (fun p => p.atoms.val = [] ∨ ObservableRange c rs.val bs p)) (by simp [Across])

/-- A decisive denial wins over an independent visibility proof. Where
    the invoked key does not settle the miss, a served read may prove it. -/
def DisclosesZero (c : descriptor.Catalog) (rs : List policy.Rule) (bs : Slice policy.document.Boundary)
    (errors : policy.ErrorPolicy) (key : Str) (ps : Slice domain.Pattern) : Prop :=
  ¬ Across ps.val (fun p => RangeDenied rs bs key p errors) ∧
    (Across ps.val (RangeHeld rs bs key) ∨
      Across ps.val (fun p => p.atoms.val = [] ∨ ObservableRange c rs bs p))

theorem may_disclose_zero (c : descriptor.Catalog) (rs : Slice policy.Rule)
    (bs : Slice policy.document.Boundary) (errors : policy.ErrorPolicy) (key : Str)
    (ps : Slice domain.Pattern) :
    Tests (server.may_disclose_zero c rs bs errors key ps) (DisclosesZero c rs.val bs errors key ps) := by
  obtain ⟨d, denies, byDeny⟩ := denied_everywhere rs bs key ps errors
  obtain ⟨h, holds, byHold⟩ := holds_everywhere rs bs key ps
  obtain ⟨o, observes, byRead⟩ := all_observable c ps rs bs
  cases d <;> cases h <;> cases o <;>
    simp [Tests, server.may_disclose_zero, DisclosesZero, denies, holds, observes, ← byDeny, ← byHold, ← byRead]

def ListSite (t : descriptor.Target) (parent : name.Name) :=
  match t with
  | .Root => (⟨Str.ofBytes [], alloc.vec.Vec.new _⟩ : name.Name)
  | _ => parent

def ListRequirement (rs : List policy.Rule) (parent : name.Name) (r : descriptor.Requirement) : Prop :=
  let site := ListSite r.binding.target parent
  (r.binding.target = .Root ∨ Grants.Targets r.binding site) ∧
    Decision.Established rs r.permission.key site

private theorem can_disclose_turn (rs : Slice policy.Rule) (errors : policy.ErrorPolicy) (parent : name.Name)
    (r : descriptor.Requirement) (xs : List descriptor.Requirement) (seen : Bool) (plain : r.condition = none) :
    let body := server.can_disclose_loop.body rs errors parent ⟨r::xs⟩ seen
    (ListRequirement rs.val parent r ∧ body = .ok (.cont (⟨xs⟩, true))) ∨
    (¬ ListRequirement rs.val parent r ∧ body = .ok (.done false)) := by
  let site := ListSite r.binding.target parent
  obtain ⟨ps, _, bindRun, rfl, only⟩ := domains r.binding
  obtain ⟨b, domainTest, spec⟩ := in_domain ps site
  obtain ⟨root, rootTest, atRoot⟩ := root_target r.binding.target
  obtain ⟨v, preview, _, established, _⟩ := Decision.screening rs r.permission.key site errors
  have targets : Grants.Targets r.binding site ↔ b = true := by
    simp [Grants.Targets, only, spec]
  have branch : server.can_disclose_loop.body rs errors parent ⟨r::xs⟩ seen =
      .ok (if (root || b) && policy.Preview.casesOn v false false true
        then .cont (⟨xs⟩, true) else .done false) := by
    simp only [server.can_disclose_loop.body, IteratorSliceIter.next_cons, bind_ok,
      plain, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
    cases tgt : r.binding.target <;>
      simp only [site, ListSite, tgt] at domainTest preview <;>
      cases root <;> simp [descriptor.Target.is_root, tgt] at rootTest
    all_goals
      cases b <;> cases v <;>
        simp [binding_target r.binding tgt, bindRun, domainTest, alloc.vec.Vec.deref_eq, preview,
          nameRoot, nameClone, descriptor.Target.is_root,
          alloc.string.String.deref, alloc.string.String.as_str]
  dsimp only
  cases root <;> cases b <;> cases v <;>
    simp [branch, ListRequirement, ← atRoot, ← established, targets, site]

def DisclosesAt (rs : List policy.Rule) (m : descriptor.Method) (n : name.Name) : Prop :=
  ∃ parent, Grants.Parent n parent ∧ Mandatory (ListRequirement rs parent) m.requirements.val false

theorem can_disclose (rs : Slice policy.Rule) (m : descriptor.Method) {n : name.Name}
    (hn : Canonical n) (errors : policy.ErrorPolicy) :
    Tests (server.can_disclose rs m n errors) (DisclosesAt rs.val m n) := by
  obtain ⟨parent, run, valid, parts⟩ := NameBytes.parent_closed hn
  have only (p : name.Name) : Grants.Parent n p ↔ p = parent := by
    refine ⟨fun h => (NameBytes.components_equal h.1 valid).mp (h.2.trans parts.symm), ?_⟩
    rintro rfl
    exact ⟨valid, parts⟩
  let body : RequirementScan := fun (it, seen) => server.can_disclose_loop.body rs errors parent it seen
  have scan := mandatory body (ListRequirement rs.val parent) (fun seen => rfl)
    (by
      intro r xs seen conditional
      cases eq : r.condition <;> simp_all [body, server.can_disclose_loop.body, core.option.Option.is_some])
    (can_disclose_turn rs errors parent) m.requirements.val false
  unfold server.can_disclose DisclosesAt
  by_cases reqs : m.requirements.val = []
  · exact ⟨false, by simp [empty, reqs], by simp [only, reqs, Mandatory]⟩
  simpa [empty, reqs, run, alloc.vec.Vec.deref_eq, iter_eq_ok, server.can_disclose_loop, only, body] using scan

/-- The method lists the collection that a row of this name would be in. -/
def ListsRow (c : descriptor.Catalog) (m : descriptor.Method) (n : name.Name) : Prop :=
  ∃ a, m.address = some a ∧ (ReadAs a.resource_type .List m ∧ AddressOnly m) ∧
    ∃ r, Scan.First (fun r => r.resource_type = a.resource_type) c.resources.val r ∧ ∃ p ∈ r.patterns.val, Hierarchy.Binds p n

private theorem lists (c : descriptor.Catalog) (m : descriptor.Method) (n : name.Name) :
    Tests (server.lists c m n) (ListsRow c m n) := by
  unfold server.lists ListsRow
  cases m.address with
  | none => exact ⟨false, rfl, by simp⟩
  | some a =>
    obtain ⟨b, run, read⟩ := served_read m a.resource_type .List
    simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, run, Option.some.injEq, exists_eq_left', ← read]
    cases b with
    | false => exact ⟨false, rfl, by simp⟩
    | true =>
      simp only [ite_true, true_and, alloc.vec.Vec.deref_eq, iter_eq_ok, bind_ok]
      generalize c.resources.val = rs
      induction rs with
      | nil =>
        change Tests (iterate (server.lists_loop.body n a.resource_type) (0 + 1) ⟨[]⟩) _
        exact ⟨false, SchemaRules.iterate_done rfl, by simp [Scan.First]⟩
      | cons r rs ih =>
        change Tests (iterate (server.lists_loop.body n a.resource_type) (rs.length + 1 + 1) ⟨r :: rs⟩) _
        by_cases hit : r.resource_type = a.resource_type
        · obtain ⟨d, test, inside⟩ := in_domain r.patterns n
          refine ⟨d, SchemaRules.iterate_done (by simp [server.lists_loop.body, Lookup.equal, hit, test]), inside.trans ?_⟩
          simp only [Scan.First.cons, hit, not_true, false_and, or_false, and_true, exists_eq_left]
        · rw [SchemaRules.iterate_step (x' := ⟨rs⟩) (by simp [server.lists_loop.body, Lookup.equal, hit])]
          exact ih.same (by simp only [Scan.First.cons, hit, not_false_eq_true, true_and, and_false, false_or])

/-- §4.3. The caller could list the collection the row would be in, and so may learn that it is not there. For a parent that is
    the collection of the parent's own type, whatever type the permission is for. -/
def ReportsMissing (srv : server.Server) (rs : List policy.Rule) (n : name.Name) : Prop :=
  ∃ m ∈ srv.store.catalog.methods.val, ListsRow srv.store.catalog m n ∧ DisclosesAt rs m n

theorem may_report_missing (srv : server.Server) (rs : Slice policy.Rule)
    {n : name.Name} (hn : Canonical n) :
    Tests (server.Server.may_report_missing srv rs n) (ReportsMissing srv rs.val n) := by
  unfold server.Server.may_report_missing server.Server.may_report_missing_loop ReportsMissing
  simp only [descriptor.Catalog.impl.methods, alloc.vec.Vec.deref_eq, into_iter_eq_ok, bind_ok]
  refine Scan.any (server.Server.may_report_missing_loop.body srv.store.catalog srv.errors rs n)
    (fun m => ListsRow srv.store.catalog m n ∧ DisclosesAt rs.val m n) rfl ?_ srv.store.catalog.methods.val
  intro m xs
  obtain ⟨a, test, read⟩ := lists srv.store.catalog m n
  obtain ⟨b, run, access⟩ := can_disclose rs m hn srv.errors
  cases a <;> cases b <;>
    simp [server.Server.may_report_missing_loop.body, test, run, ← read, ← access]

end AuthzProof.Enforcement
