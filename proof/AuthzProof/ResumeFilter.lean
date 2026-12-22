module
public import AuthzProof.ResumePolicy

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Grants Gives

def UnderSelectedParent (ps : Option (Vec name.Name)) (n : name.Name) : Prop :=
  match ps with
  | none => True
  | some parents => ∃ p ∈ parents.val, ParentSpelling n p.path

theorem selected_parent_exact (ps : Option (Vec name.Name)) {n : name.Name} (rep : Represented n) :
    Tests (selected_parent ps n) (UnderSelectedParent ps n) := by
  cases ps with
  | none => exact ⟨true,rfl,by simp [UnderSelectedParent]⟩
  | some ps =>
    obtain ⟨parent, parentCall, parsed⟩ := direct_parent rep
    have same (p : name.Name) : parent.path = p.path ↔ ParentSpelling n p.path := by
      constructor
      · intro h; exact h ▸ parsed.spelling
      · intro h
        have bytes := parsed.spelling.trans h.symm
        cases hp : parent.path
        cases hq : p.path
        rw [hp, hq] at bytes
        simp only [Str.mk.injEq]
        exact Slice.val_inj bytes
    unfold selected_parent UnderSelectedParent
    simp only [parentCall, bind_ok]
    refine Scan.any (selected_parent_loop.body parent) (fun p => ParentSpelling n p.path) rfl ?_ ps.val
    intro p rest
    by_cases matchName : parent.path = p.path <;>
      simp [selected_parent_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
        nameEquality, matchName, ← same]

def InRevision (p : Pending) (row : server.Observation) : Prop := row.revision = p.revision

def ParentCandidate (p : Pending) (range : domain.Pattern) (row : server.Observation) : Prop :=
  InRevision p row ∧ Hierarchy.Binds range row.name

def ItemCandidate (p : Pending) (ranges : Slice domain.Pattern) (row : server.Observation) : Prop :=
  InRevision p row ∧ ∃ range ∈ ranges.val, Hierarchy.Binds range row.name

def VisibleItem (p : Pending) (key : Str) (row : server.Observation) : Prop :=
  UnderSelectedParent p.parents row.name ∧ Passes p key row

/-- Each accepted row retains its position relative to the other accepted
rows. Rows are screened before paging and cannot be supplied out of range. -/
inductive SelectedRows (valid visible : server.Observation → Prop) :
    List server.Observation → List name.Name → Prop
  | nil : SelectedRows valid visible [] []
  | kept : valid row → visible row → SelectedRows valid visible xs ns →
      SelectedRows valid visible (row::xs) (row.name::ns)
  | dropped : valid row → ¬ visible row → SelectedRows valid visible xs ns →
      SelectedRows valid visible (row::xs) ns

theorem SelectedRows.valid {valid visible xs ns} (h : SelectedRows valid visible xs ns) :
    ∀ row ∈ xs, valid row := by
  induction h <;> simp_all

theorem SelectedRows.unique {valid visible xs a b} (x : SelectedRows valid visible xs a)
    (y : SelectedRows valid visible xs b) : a = b := by
  induction x generalizing b with
  | nil => cases y; rfl
  | kept _ yes _ ih =>
    cases y with
    | kept _ _ tail => rw [ih tail]
    | dropped _ no _ => exact (no yes).elim
  | dropped _ no _ ih =>
    cases y with
    | kept _ yes _ => exact (no yes).elim
    | dropped _ _ tail => exact ih tail

abbrev FilterReply := core.result.Result (Vec name.Name) server.Status
private abbrev FilterState := core.slice.iter.Iter server.Observation × Vec name.Name

def Filters (domain : Str) (valid visible : server.Observation → Prop) (rows : List server.Observation) :
    FilterReply → Prop
  | .Err e => e = Handler.unavailable domain ∧ ∃ row ∈ rows, ¬ valid row
  | .Ok names => SelectedRows valid visible rows names.val

private theorem filters_unique {domain valid visible rows a b}
    (x : Filters domain valid visible rows a) (y : Filters domain valid visible rows b) : a = b := by
  cases a <;> cases b <;> simp only [Filters] at x y
  · exact congrArg core.result.Result.Ok (Slice.val_inj (x.unique y))
  · obtain ⟨_, row, mem, bad⟩ := y
    exact (bad (x.valid row mem)).elim
  · obtain ⟨_, row, mem, bad⟩ := x
    exact (bad (y.valid row mem)).elim
  · rw [x.1, y.1]

private theorem bounded_filter (body : FilterState → Result (ControlFlow FilterState FilterReply))
    (domain : Str) (valid visible : server.Observation → Prop) (rows : Slice server.Observation)
    (stop : ∀ out, body (⟨[]⟩,out) = .ok (.done (.Ok out)))
    (turn : ∀ row ∈ rows.val, ∀ rest (out : Vec name.Name),
      valid row ∧ visible row → ∀ next, Vec.push out row.name = .ok next →
        body (⟨row::rest⟩,out) = .ok (.cont (⟨rest⟩,next)))
    (dropRow : ∀ row ∈ rows.val, ∀ rest out, valid row → ¬ visible row →
      body (⟨row::rest⟩,out) = .ok (.cont (⟨rest⟩,out)))
    (reject : ∀ row rest out, ¬ valid row → body (⟨row::rest⟩,out) = .ok (.done (.Err (Handler.unavailable domain)))) :
    Gives Eq (loop body (⟨rows.val⟩,Vec.new _)) (Filters domain valid visible rows.val) := by
  have scan (xs : List server.Observation) (sub : xs ⊆ rows.val) (prior : Vec name.Name)
      (fit : prior.val.length + xs.length < UScalarTy.Usize.size) :
      ∃ r, iterate body (xs.length + 1) (⟨xs⟩,prior) = .ok r ∧
        match r with
        | .Err e => Filters domain valid visible xs (.Err e)
        | .Ok out => ∃ names, out.val = prior.val ++ names ∧ SelectedRows valid visible xs names := by
    induction xs generalizing prior with
    | nil => exact ⟨_, SchemaRules.iterate_done (stop prior), [], by simp, .nil⟩
    | cons row xs ih =>
      have mem := sub List.mem_cons_self
      have tail : xs ⊆ rows.val := fun _ h => sub (.tail _ h)
      by_cases v : valid row
      · by_cases keep : visible row
        · let next : Vec name.Name := ⟨prior.val ++ [row.name], by simp at fit ⊢; omega⟩
          have push : Vec.push prior row.name = .ok next := Vec.push_eq_ok_iff.mpr rfl
          obtain ⟨r, later, h⟩ := ih tail next (by simp [next] at fit ⊢; omega)
          refine ⟨r, (SchemaRules.iterate_step (turn row mem xs prior ⟨v,keep⟩ next push)).trans later, ?_⟩
          cases r with
          | Ok out =>
            obtain ⟨ns,eq,good⟩ := h
            exact ⟨row.name::ns, by simp [eq,next], .kept v keep good⟩
          | Err s => obtain ⟨eq, bad, mem, no⟩ := h; exact ⟨eq,bad,.tail _ mem,no⟩
        · obtain ⟨r, later, h⟩ := ih tail prior (by simp at fit; omega)
          refine ⟨r, (SchemaRules.iterate_step (dropRow row mem xs prior v keep)).trans later, ?_⟩
          cases r with
          | Ok out => obtain ⟨ns,eq,good⟩ := h; exact ⟨ns,eq,.dropped v keep good⟩
          | Err s => obtain ⟨eq,bad,mem,no⟩ := h; exact ⟨eq,bad,.tail _ mem,no⟩
      · exact ⟨_, SchemaRules.iterate_done (reject row xs prior v), rfl, row, by simp, v⟩
  obtain ⟨r, call, law⟩ := scan rows.val (List.Subset.refl _) (Vec.new _) (by simpa using rows.bound)
  refine Gives.of_total ⟨r, call, ?_⟩ (fun _ _ x y => filters_unique x y)
  cases r with
  | Err _ => exact law
  | Ok out =>
    obtain ⟨ns,eq,good⟩ := law
    simpa only [Filters, eq, Vec.new_val, List.nil_append] using good

set_option linter.unusedSimpArgs false in
theorem filter_parents_exact (rows : Slice server.Observation) (range : domain.Pattern)
    (key : Str) (p : Pending) :
    Gives Eq (filter_parents rows range key p) (Filters p.domain (ParentCandidate p range) (Passes p key) rows.val) := by
  let body (x : FilterState) := filter_parents_loop.body range key p x.1 x.2
  change Gives Eq (loop body (⟨rows.val⟩,Vec.new _)) _
  apply bounded_filter body _ _ _ rows (fun _ => rfl)
  · intro row _ rest out h next push
    obtain ⟨b, matchCall, spec⟩ := Hierarchy.pattern_matches range row.name
    have yes := (passes_exact p key row).pass h.2
    have rev : row.revision = p.revision := h.1.1
    simp [body, filter_parents_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
      stringNe, rev, matchCall, spec.mpr h.1.2, yes, nameClone, push]
  · intro row _ rest out h no
    obtain ⟨b, matchCall, spec⟩ := Hierarchy.pattern_matches range row.name
    have refuse := (passes_exact p key row).reject no
    have rev : row.revision = p.revision := h.1
    simp [body, filter_parents_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
      stringNe, rev, matchCall, spec.mpr h.2, refuse]
  · intro row rest out no
    obtain ⟨b, matchCall, spec⟩ := Hierarchy.pattern_matches range row.name
    by_cases same : InRevision p row <;> cases b <;>
      simp_all [body, filter_parents_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
        stringNe, InRevision, ParentCandidate, alloc.string.String.deref, alloc.string.String.as_str, Handler.fault]

set_option linter.unusedSimpArgs false in
theorem filter_items_exact (rows : Slice server.Observation) (ranges : Slice domain.Pattern)
    (key : Str) (p : Pending) (rep : ∀ row ∈ rows.val, Represented row.name) :
    Gives Eq (filter_items rows ranges key p) (Filters p.domain (ItemCandidate p ranges) (VisibleItem p key) rows.val) := by
  let body (x : FilterState) := filter_items_loop.body ranges key p x.1 x.2
  change Gives Eq (loop body (⟨rows.val⟩,Vec.new _)) _
  apply bounded_filter body _ _ _ rows (fun _ => rfl)
  · intro row mem rest out h next push
    have inRange := (Grants.in_domain ranges row.name).pass h.1.2
    have inParent := (selected_parent_exact p.parents (rep row mem)).pass h.2.1
    have yes := (passes_exact p key row).pass h.2.2
    have rev : row.revision = p.revision := h.1.1
    simp [body, filter_items_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
      stringNe, rev, inRange, inParent, yes, nameClone, push]
  · intro row mem rest out h no
    have inRange := (Grants.in_domain ranges row.name).pass h.2
    obtain ⟨b, parent, belongs⟩ := selected_parent_exact p.parents (rep row mem)
    obtain ⟨c, allow, passed⟩ := passes_exact p key row
    cases b <;> cases c <;>
      simp_all [body, filter_items_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
        VisibleItem, stringNe, InRevision, ItemCandidate]
  · intro row rest out no
    by_cases same : row.revision = p.revision
    · have rangeNo : ¬ ∃ r ∈ ranges.val, Hierarchy.Binds r row.name := fun h => no ⟨same,h⟩
      simp [body, filter_items_loop.body, core.slice.iter.IteratorSliceIter.next_cons, stringNe, same,
        (Grants.in_domain ranges row.name).reject rangeNo,
        alloc.string.String.deref, alloc.string.String.as_str, Handler.fault]
    · simp [body, filter_items_loop.body, core.slice.iter.IteratorSliceIter.next_cons, stringNe, same,
        alloc.string.String.deref, alloc.string.String.as_str, Handler.fault]

end AuthzProof.Enforcement
