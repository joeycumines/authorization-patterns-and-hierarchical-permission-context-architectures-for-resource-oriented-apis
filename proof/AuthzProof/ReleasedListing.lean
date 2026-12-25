module
public import AuthzProof.Released
public import AuthzProof.PendingCoverage

/-! §4.3. **Nothing is listed without its permission.** A search is released with the names the host may list. Each of them
    came in evidence for this call, passed the filter's own check, and lies below a parent that passed too. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives Grants
open SchemaRules hiding Placed

/-- `n` is a parent the search may look under: the host reported it for a search check of this call, and the caller passed that check on it. -/
def Searched (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (E : List Evidence) (n : name.Name) : Prop :=
  ∃ c ∈ plan.operation.val, SearchCheck m c ∧ ∃ q, c.address = .Wildcard q ∧ Hierarchy.Binds q n ∧
    ∃ rows row, .Parents a.revision rows ∈ E ∧ row ∈ rows.val ∧ row.name = n ∧ Shown s a c.permission.key row

/-- `n` may be listed. If no check of the call searches a wildcard, the parent it names is the one to look under. -/
def Listed (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (E : List Evidence) (n : name.Name) : Prop :=
  ∃ filter ranges, m.item_filter = some filter ∧ Resources filter.resource_type s.store.catalog.resources.val (some ranges) ∧
    (∃ range ∈ ranges.val, Hierarchy.Binds range n) ∧
    (∃ rows row, .Items a.revision rows ∈ E ∧ row ∈ rows.val ∧ row.name = n ∧ Shown s a filter.key row) ∧
    ((∃ parent, Searched s a m plan E parent ∧ ParentSpelling n parent.path) ∨
      (∀ c ∈ plan.operation.val, ¬ SearchCheck m c) ∧ ∃ first, plan.operation.val[0]? = some first ∧ UnderSelectedParent (ConcreteParents first) n)

theorem Searched.more {s a m plan E F n} (h : Searched s a m plan E n) (sub : ∀ e ∈ E, e ∈ F) : Searched s a m plan F n := by
  obtain ⟨c, mc, search, q, addr, binds, rows, row, me, rest⟩ := h
  exact ⟨c, mc, search, q, addr, binds, rows, row, sub _ me, rest⟩
theorem Listed.more {s a m plan E F n} (h : Listed s a m plan E n) (sub : ∀ e ∈ E, e ∈ F) : Listed s a m plan F n := by
  obtain ⟨filter, key, is, look, range, ⟨rows, row, me, rest⟩, under⟩ := h
  exact ⟨filter, key, is, look, range, ⟨rows, row, sub _ me, rest⟩, under.imp_left fun ⟨p, h, sp⟩ => ⟨p, h.more sub, sp⟩⟩

theorem selected_rows {valid visible : server.Observation → Prop} {rows ns} (h : SelectedRows valid visible rows ns) : ∀ n ∈ ns, ∃ row ∈ rows, row.name = n ∧ valid row ∧ visible row := by
  induction h with
  | nil => nofun
  | kept v w _ ih =>
    intro n mn
    rcases List.mem_cons.mp mn with rfl | mn
    · exact ⟨_, List.mem_cons_self, rfl, v, w⟩
    · obtain ⟨row, mr, rest⟩ := ih n mn; exact ⟨row, List.mem_cons_of_mem _ mr, rest⟩
  | dropped _ _ _ ih => intro n mn; obtain ⟨row, mr, rest⟩ := ih n mn; exact ⟨row, List.mem_cons_of_mem _ mr, rest⟩

/-- What stays true while tasks are left out and evidence comes in is true at the release. -/
theorem kept_through {I : List Evidence → Pending → Prop} (skip : ∀ {E p} {i : Std.Usize}, I E p → NextCursor p p.cursor.val i.val → I E {p with cursor := i})
    (step : ∀ {E p e q} {i : Std.Usize}, I E p → AppliesEvidence p e (.Ok (),q) → i.val = q.cursor.val + 1 → I (E ++ [e]) {q with cursor := i})
    {p E reply rest} (h : Histories p E reply rest) {ready} (eq : reply = .Ok (.Ready ready)) {seen} (start : I seen p) :
    ∃ f F, I (seen ++ F) f ∧ Final f ready ∧ ∀ e ∈ F, e ∈ E := by
  induction h generalizing seen with
  | waiting => cases eq
  | @released p e ready' tail used =>
    cases eq
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, k, cursor, pre, over, gives⟩ := more
      exact ⟨_, [e], skip (step start used inc) cursor, ⟨over, pre, gives⟩, fun _ m => List.mem_cons.mpr (.inl (List.mem_singleton.mp m))⟩
    · cases more
  | refused => cases eq
  | @advanced p e next tail reply remaining used _ ih =>
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, k, cursor, _, _, rfl⟩ := more
      obtain ⟨f, F, h, fin, sub⟩ := ih eq (skip (step start used inc) cursor)
      exact ⟨f, e :: F, by rw [List.append_assoc] at h; exact h, fin, fun x mx => (List.mem_cons.mp mx).elim (fun e => List.mem_cons.mpr (.inl e)) fun mx => List.mem_cons_of_mem _ (sub x mx)⟩
    · cases more

/-- The launched call of a search: its checks first, the listing last. -/
structure Searching (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending) (filter : descriptor.Permission) (ranges : Patterns)
    (first : request.Check) (ts : List server.flow.Task) (diag : server.Status) : Prop where
  launched : Launched s a m plan p
  filters : m.item_filter = some filter
  known : Resources filter.resource_type s.store.catalog.resources.val (some ranges)
  starts : plan.operation.val[0]? = some first
  tasks : p.tasks.val = ts ++ [TaskFor (.FilterItems filter.key ranges) diag]
  checks : ∀ t ∈ ts, Ordinary m plan.operation t
  parents : p.parents = ConcreteParents first
  asked : p.verdict.refused ≠ true → ∀ c ∈ plan.operation.val, SearchCheck m c → ∃ t ∈ p.tasks.val, ∃ k q, t.work = .FilterParents k q

/-- What a search that is not refused holds once the evidence `E` is in. Until a search check has been answered, the parents are those of the launch. -/
structure Holding (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (origin : Pending) (E : List Evidence) (p : Pending) : Prop where
  parents : p.parents = origin.parents ∧ (∀ (j : Nat) t, j < p.cursor.val → p.tasks.val[j]? = some t → ∀ k q, t.work ≠ .FilterParents k q) ∨
    ∃ names, p.parents = some names ∧ ∀ n ∈ names.val, Searched s a m plan E n
  selected : ∀ n ∈ p.selected.val, Listed s a m plan E n

variable {s : server.Server} {a : server.Authority} {m : descriptor.Method} {plan : request.Plan} {origin : Pending}
  {filter : descriptor.Permission} {ranges : Patterns} {first : request.Check} {ts : List server.flow.Task} {diag : server.Status}

/-- A refused call looks for nothing to list. Any other keeps to what was allowed. -/
def Bounded (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (origin : Pending) (E : List Evidence) (p : Pending) : Prop :=
  Later origin p ∧ (p.verdict.refused ≠ true → Holding s a m plan origin E p)

theorem Bounded.skip (o : Searching s a m plan origin filter ranges first ts diag) {E p} {i : Std.Usize} (h : Bounded s a m plan origin E p) (next : NextCursor p p.cursor.val i.val) :
    Bounded s a m plan origin E {p with cursor := i} := by
  refine ⟨h.1.trans (.cursor p i), fun open_ => ?_⟩
  have held := h.2 open_
  refine ⟨held.parents.imp_left fun ⟨same, none_⟩ => ⟨same, fun j t lt at_ k q work => ?_⟩, held.selected⟩
  by_cases old : j < p.cursor.val
  · exact none_ j t old at_ k q work
  have skip := next.skipped j (Nat.le_of_not_lt old) lt t at_
  -- A search question belongs to no request, so it is never left out.
  have mt : t ∈ origin.tasks.val := by rw [← h.1.tasks]; exact List.mem_of_getElem? at_
  rw [o.tasks] at mt
  rcases List.mem_append.mp mt with mt | mt
  · have := o.checks t mt
    unfold Ordinary at this
    rw [work] at this
    unfold Skippable at skip
    rw [ite_eq_right open_, work] at skip
    exact skip.1 this.1
  · cases List.mem_singleton.mp mt; cases work

theorem Bounded.step (o : Searching s a m plan origin filter ranges first ts diag) {E p e q} {i : Std.Usize} (h : Bounded s a m plan origin E p)
    (used : AppliesEvidence p e (.Ok (),q)) (inc : i.val = q.cursor.val + 1) : Bounded s a m plan origin (E ++ [e]) {q with cursor := i} := by
  obtain ⟨later, h⟩ := h
  have frame := used.answered
  obtain ⟨t, at_, used⟩ := used
  have here := List.mem_of_getElem? at_
  have after := applied used here (later.sound o.launched.reasoned)
  refine ⟨(later.trans after).trans (.cursor q i), fun open_ => ?_⟩
  have live : origin.verdict.refused ≠ true := fun refused => open_ (after.refused (later.refused refused))
  have h := h fun refused => open_ (after.refused refused)
  have some_ : origin.tasks.val ≠ [] := by rw [← later.tasks]; exact List.ne_nil_of_mem here
  have sub : ∀ x ∈ E, x ∈ E ++ [e] := fun _ => List.mem_append_left _
  have new : e ∈ E ++ [e] := List.mem_append_right _ List.mem_cons_self
  have mt : t ∈ ts ++ [TaskFor (.FilterItems filter.key ranges) diag] := by rw [← o.tasks, ← later.tasks]; exact here
  have revision : p.revision = a.revision := later.revision.trans o.launched.revision
  -- The parents of the launch stay until a search check is answered.
  have parents (same : q.parents = p.parents) (plain : ∀ k r, t.work ≠ .FilterParents k r) :
      q.parents = origin.parents ∧ (∀ (j : Nat) t, j < i.val → q.tasks.val[j]? = some t → ∀ k q, t.work ≠ .FilterParents k q) ∨
        ∃ names, q.parents = some names ∧ ∀ n ∈ names.val, Searched s a m plan (E ++ [e]) n := by
    refine h.parents.imp (fun ⟨old, none_⟩ => ⟨same.trans old, fun j u lt au => ?_⟩) fun ⟨names, held, all⟩ => ⟨names, same.trans held, fun n mn => (all n mn).more sub⟩
    rw [after.tasks] at au
    rw [inc, frame.cursor] at lt
    by_cases e : j = p.cursor.val
    · subst e; cases at_.symm.trans au; exact plain
    · exact none_ j u (by omega) au
  rcases used.lists with ⟨⟨_, same, chosen⟩, plain⟩ | ⟨k, range, rows, names, work, rfl, sel, rfl⟩ | ⟨k, ranges', rows, names, work, rfl, sel, rfl⟩
  · exact ⟨parents same plain, fun n mn => (h.selected n (chosen ▸ mn)).more sub⟩
  · refine ⟨.inr ⟨names, rfl, fun n mn => ?_⟩, fun n mn => (h.selected n mn).more sub⟩
    obtain ⟨row, mr, rfl, ⟨rev, binds⟩, passes⟩ := selected_rows sel n mn
    rcases List.mem_append.mp mt with mt | mt
    · have := o.checks t mt
      unfold Ordinary at this
      rw [work] at this
      obtain ⟨_, c, mc, search, addr, rfl⟩ := this
      exact ⟨c, mc, search, range, addr, binds, rows, row, revision ▸ new, mr, rfl, shown_row o.launched some_ later rev passes⟩
    · cases List.mem_singleton.mp mt; cases work
  · refine ⟨parents rfl (by rw [work]; exact nofun), fun n mn => ?_⟩
    obtain ⟨row, mr, rfl, ⟨rev, range, mrange, binds⟩, under, passes⟩ := selected_rows sel n mn
    rcases List.mem_append.mp mt with mt | mt
    · have := (o.checks t mt).keeps.2 k ranges'; exact (this work).elim
    cases List.mem_singleton.mp mt; cases work
    refine ⟨filter, ranges, o.filters, o.known, ⟨range, mrange, binds⟩, ⟨rows, row, revision ▸ new, mr, rfl, shown_row o.launched some_ later rev passes⟩, ?_⟩
    rcases h.parents with ⟨same, none_⟩ | ⟨names, held, all⟩
    · refine .inr ⟨fun c mc search => ?_, first, o.starts, by rw [← o.parents, ← same]; exact under⟩
      -- The search question would have been asked before the listing.
      obtain ⟨t, mt, k, q', work⟩ := o.asked live c mc search
      obtain ⟨j, atj⟩ := List.mem_iff_getElem?.mp mt
      have all : p.tasks.val = origin.tasks.val := by rw [later.tasks]
      refine none_ j t ?_ (by rw [all]; exact atj) k q' work
      have place (x : Nat) (u) (h : (ts ++ [TaskFor (.FilterItems filter.key ranges) diag])[x]? = some u) : u ∈ ts ∧ x < ts.length ∨ x = ts.length := by
        by_cases lt : x < ts.length
        · rw [List.getElem?_append_left lt] at h; exact .inl ⟨List.mem_of_getElem? h, lt⟩
        · have := (List.getElem?_eq_some_iff.mp h).1
          rw [List.length_append] at this; simp at this; exact .inr (by omega)
      have j_ : j < ts.length := by
        rcases place j t (by rw [← o.tasks]; exact atj) with ⟨_, lt⟩ | e
        · exact lt
        · rw [o.tasks, e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at atj
          cases atj; cases work
      rcases place p.cursor.val _ (by rw [← o.tasks, ← all]; exact at_) with ⟨mem, _⟩ | e
      · exact ((o.checks _ mem).keeps.2 filter.key ranges rfl).elim
      · omega
    · obtain ⟨parent, mp, spelled⟩ : ∃ x ∈ names.val, ParentSpelling row.name x.path := by
        unfold UnderSelectedParent at under; rw [held] at under; exact under
      exact .inl ⟨parent, (all parent mp).more sub, spelled⟩

/-- **§4.3. Nothing is listed without its permission.** The names a released call may list are names the host reported for this call.
    The caller passed the listing's own check on each of them, and each lies below a parent the caller passed the search check on, or below the
    parent the call names when it searches just one. -/
theorem listed {reply E ready rest} (prep : Prepare s a m plan reply) (consumed : Consume Resumes E reply (.Ok (.Ready ready)) rest) :
    ∃ used, E = used ++ rest ∧ ∀ n ∈ ready.selected.val, Listed s a m plan used n := by
  obtain ⟨step, rfl⟩ : ∃ step, reply = .Ok step := by
    cases reply with
    | Ok step => exact ⟨step, rfl⟩
    | Err e => cases consumed.1
  obtain ⟨p, arr, adv⟩ := arranged prep
  -- Whichever way the call goes, its last state satisfies an invariant that the launch and every step keep.
  have go {I : List Evidence → Pending → Prop} (skip : ∀ {E p} {i : Std.Usize}, I E p → NextCursor p p.cursor.val i.val → I E {p with cursor := i})
      (one : ∀ {E p e q} {i : Std.Usize}, I E p → AppliesEvidence p e (.Ok (),q) → i.val = q.cursor.val + 1 → I (E ++ [e]) {q with cursor := i}) (start : I [] p) :
      ∃ used f F, E = used ++ rest ∧ I F f ∧ Final f ready ∧ ∀ e ∈ F, e ∈ used := by
    cases step with
    | Ready r =>
      obtain ⟨e, rest_⟩ := consumed
      cases e
      obtain ⟨i, cursor, pre, over, gives⟩ := adv
      exact ⟨[], _, [], rest_.symm, skip start cursor, ⟨over, pre, gives⟩, nofun⟩
    | Pending next =>
      obtain ⟨used, split, consumed⟩ := history_used consumed
      obtain ⟨i, cursor, _, _, rfl⟩ := adv
      obtain ⟨f, F, h, fin, sub⟩ := kept_through (I := I) (seen := []) skip one consumed rfl (skip start cursor)
      exact ⟨used, f, F, split, h, fin, sub⟩
  rcases arr.lists with plain | ⟨filter, ranges, first, ts, diag, is, known, starts, tasks, checks, parents⟩
  · obtain ⟨used, f, F, split, ⟨_, empty⟩, fin, _⟩ := go (I := fun _ q => Later p q ∧ q.selected.val = []) (fun ⟨later, empty⟩ _ => ⟨later.trans (.cursor ..), empty⟩)
      (fun {_ q e r i} ⟨later, empty⟩ used _ => by
        obtain ⟨t, at_, used⟩ := used
        have here := List.mem_of_getElem? at_
        refine ⟨(later.trans (applied used here (later.sound arr.launched.reasoned))).trans (.cursor r i), ?_⟩
        change r.selected.val = []
        rcases used.lists with ⟨⟨_, _, e⟩, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨k, ranges, _, _, work, _⟩
        · rw [e]; exact empty
        · exact empty
        · exact (plain t (later.tasks ▸ here) k ranges work).elim) ⟨.refl p, arr.selected⟩
    exact ⟨used, split, fun n mn => by rw [fin.gives.2.2.1, empty] at mn; cases mn⟩
  · have o : Searching s a m plan p filter ranges first ts diag := by
      refine ⟨arr.launched, is, known, starts, tasks, checks, parents, fun live c mc search => ?_⟩
      obtain ⟨_, _, other, q, addr⟩ := id search
      rcases arr.operation c mc with allowed | ⟨j, t, at_, asks⟩ | turned | ⟨seen, refused, _⟩
      · unfold MethodPreview at allowed; rw [addr] at allowed; exact (allowed.1 search).elim
      · unfold Asks at asks
        rw [addr] at asks
        exact ⟨t, List.mem_of_getElem? at_, _, q, asks.elim (fun h => (other h.1).elim) (·.2.1)⟩
      · exact (live turned.1).elim
      · refine (arr.clear c mc (.inr ?_)).elim
        unfold AddressBlocked; rw [Absent.plain seen, addr]
        unfold MethodPreview at refused; rw [addr] at refused
        exact .inr (.inr refused)
    obtain ⟨used, f, F, split, ⟨later, h⟩, fin, sub⟩ := go (I := Bounded s a m plan p) (fun h next => h.skip o next) (fun h used inc => h.step o used inc)
      ⟨.refl p, fun _ => ⟨.inl ⟨rfl, fun _ _ lt => by rw [arr.launched.start] at lt; exact (Nat.not_lt_zero _ lt).elim⟩, fun n mn => by rw [arr.selected] at mn; cases mn⟩⟩
    have open_ : f.verdict.refused ≠ true := fun refused => fin.granted ⟨refused, (later.sound arr.launched.reasoned).1 refused⟩
    exact ⟨used, split, fun n mn => ((h open_).selected n (fin.gives.2.2.1 ▸ mn)).more sub⟩

#print axioms listed
end AuthzProof.Released
