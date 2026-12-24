module
public import AuthzProof.Released

/-! §4.3. **Nothing is listed without its permission.** A search is released with the names the host may list. Each of them
    came in evidence for this call, passed the filter's own check, and lies below a parent that passed too. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives SchemaRules Grants

/-- `n` is a parent the search may look under: the host reported it for a search check of this call, and the caller passed that check on it. -/
def Searched (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (E : List Evidence) (n : name.Name) : Prop :=
  ∃ c ∈ plan.operation.val, SearchCheck m c ∧ ∃ q, c.address = .Wildcard q ∧ Hierarchy.Binds q n ∧
    ∃ rows row, .Parents a.revision rows ∈ E ∧ row ∈ rows.val ∧ row.name = n ∧ Shown s a c.permission.key row

/-- `n` may be listed. If no check of the call searches a wildcard, the parent it names is the one to look under. -/
def Listed (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (E : List Evidence) (n : name.Name) : Prop :=
  ∃ filter key, m.item_filter = some filter ∧ Scan.Lookup (fun k => k.permission.key = filter.key) s.store.catalog.keys.val (some key) ∧
    (∃ range ∈ key.patterns.val, Hierarchy.Binds range n) ∧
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

/-- The names a call holds, for whichever listing step it is at. -/
def Steady (p q : Pending) : Prop := q.parents = p.parents ∧ q.selected = p.selected

theorem steady_need {t row absent n p q} (h : ObservesNeed t row absent n p (.Ok (),q)) : Steady p q := by
  have denied {s hidden} (h : DenyingNeed p n s hidden (.Ok (),q)) : Steady p q := by
    unfold DenyingNeed at h
    cases item : n.item <;> rw [item] at h <;> dsimp only at h
    · cases h
    · rcases h with ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ | ⟨_, e⟩ <;> cases e <;> exact ⟨rfl, rfl⟩
  rcases h with ⟨_, e⟩ | ⟨_, _, _, ⟨_, _, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩
  · cases e; exact ⟨rfl, rfl⟩
  · exact denied h
  · unfold ExposesAbsence at h
    cases item : n.item <;> rw [item] at h <;> dsimp only at h <;> rcases h with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e <;> exact ⟨rfl, rfl⟩
  · exact denied h

theorem steady_needs {t row absent n ns p q} (h : Walk (fun _ => ObservesNeed t row absent) n ns p (.Ok (),q)) : Steady p q := by
  generalize eq : ((.Ok (),q) : ApplyResult) = out at h
  induction h with
  | nil => cases eq; exact ⟨rfl, rfl⟩
  | more _ step _ ih => exact ⟨(ih eq).1.trans (steady_need step).1, (ih eq).2.trans (steady_need step).2⟩
  | stop => cases eq

/-- Only the two listing questions change what is listed. -/
theorem listing_step {p t e q} (h : AppliesFor p t e (.Ok (),q)) : (Steady p q ∧ ∀ k r, t.work ≠ .FilterParents k r) ∨
    (∃ key range rows names, t.work = .FilterParents key range ∧ e = .Parents p.revision rows ∧ SelectedRows (ParentCandidate p range) (Passes p key) rows.val names.val ∧
      q.parents = some names ∧ q.selected = p.selected) ∨
    ∃ key ranges rows names, t.work = .FilterItems key ranges ∧ e = .Items p.revision rows ∧ SelectedRows (ItemCandidate p ranges) (VisibleItem p key) rows.val names.val ∧
      q.parents = p.parents ∧ q.selected = names := by
  unfold AppliesFor at h
  cases work : t.work <;> cases e <;> simp only [work] at h
  case Read.Row d row =>
    refine .inl ⟨?_, nofun⟩
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases h with ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩ | ⟨_, h⟩
      · cases h; exact ⟨rfl, rfl⟩
      · cases h; exact ⟨rfl, rfl⟩
      · cases h; exact ⟨rfl, rfl⟩
      · exact steady_needs h
    · cases h
  case HandlerPolicy.Policy | DeploymentPolicy.Policy =>
    rcases h with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩ <;> cases h; exact .inl ⟨⟨rfl, rfl⟩, nofun⟩
  case Resolve.Matches key range rev rows =>
    refine .inl ⟨?_, nofun⟩
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · generalize rows.val = xs at h
      rcases xs with _ | ⟨row, _ | ⟨second, more⟩⟩ <;> unfold ResolvesMatches at h
      · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; exact ⟨rfl, rfl⟩
      · rcases h with ⟨_, ⟨_, ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩ <;> cases h <;> exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := h; cases h
    · cases h
  case FilterParents.Parents =>
    rcases h with ⟨rfl, h⟩ | ⟨_, h⟩
    · obtain ⟨names, sel, rfl⟩ := filtered h; exact .inr (.inl ⟨_, _, _, names, rfl, rfl, sel, rfl, rfl⟩)
    · cases h
  case FilterItems.Items =>
    rcases h with ⟨rfl, h⟩ | ⟨_, h⟩
    · obtain ⟨names, sel, rfl⟩ := filtered h; exact .inr (.inr ⟨_, _, _, names, rfl, rfl, sel, rfl, rfl⟩)
    · cases h
  case Destination.Destination parent id ps item row =>
    refine .inl ⟨?_, nofun⟩
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · have placed {s} (h : InstallsDestination t p (item.getD FirstSlot) s (.Ok (),q)) : Steady p q := by
        obtain ⟨_, result, _, _, h⟩ := h
        cases result with
        | none => cases h
        | some e => cases h; exact ⟨rfl, rfl⟩
      cases present : row.row <;> rw [present] at h <;> dsimp only at h
      case Member =>
        obtain ⟨s, _, h⟩ := h
        unfold CollisionUpdate at h
        cases item with
        | none => cases h
        | some i => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; exact ⟨rfl, rfl⟩
      all_goals exact placed h
    · cases h
  case PartialBatch.Batch =>
    rcases h with ⟨_, r, statuses, h, eq⟩ | ⟨_, h⟩
    · cases eq; exact .inl ⟨⟨rfl, rfl⟩, nofun⟩
    · cases h
  all_goals cases h

/-- What stays true while tasks are left out and evidence comes in is true at the release. -/
theorem kept_through {I : List Evidence → Pending → Prop} (skip : ∀ {E p} {i : Std.Usize}, I E p → NextCursor p p.cursor.val i.val → I E {p with cursor := i})
    (step : ∀ {E p e q} {i : Std.Usize}, I E p → AppliesEvidence p e (.Ok (),q) → i.val = q.cursor.val + 1 → I (E ++ [e]) {q with cursor := i})
    {p E reply rest} (h : Histories p E reply rest) {ready} (eq : reply = .Ok (.Ready ready)) {seen} (start : I seen p) :
    ∃ f F, I (seen ++ F) f ∧ ready.selected = f.selected ∧ ∀ e ∈ F, e ∈ E := by
  induction h generalizing seen with
  | waiting => cases eq
  | @released p e ready' tail used =>
    cases eq
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, _, _, _, _, gives⟩ := more
      exact ⟨_, [e], step start used inc, gives.2.2.1, fun _ m => List.mem_cons.mpr (.inl (List.mem_singleton.mp m))⟩
    · cases more
  | refused => cases eq
  | @advanced p e next tail reply remaining used _ ih =>
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, k, cursor, _, _, rfl⟩ := more
      obtain ⟨f, F, h, sel, sub⟩ := ih eq (skip (step start used inc) cursor)
      exact ⟨f, e :: F, by rw [List.append_assoc] at h; exact h, sel, fun x mx => (List.mem_cons.mp mx).elim (fun e => List.mem_cons.mpr (.inl e)) fun mx => List.mem_cons_of_mem _ (sub x mx)⟩
    · cases more

/-- The launched call of a search: its checks first, the listing last. -/
structure Searching (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending) (filter : descriptor.Permission) (key : descriptor.Key)
    (first : request.Check) (ts : List server.flow.Task) (diag : server.Status) : Prop where
  launched : Launched s a m plan p
  filters : m.item_filter = some filter
  known : Scan.Lookup (fun k => k.permission.key = filter.key) s.store.catalog.keys.val (some key)
  starts : plan.operation.val[0]? = some first
  tasks : p.tasks.val = ts ++ [TaskFor (.FilterItems filter.key key.patterns) diag]
  checks : ∀ t ∈ ts, Ordinary m plan.operation t
  parents : p.parents = ConcreteParents first
  asked : ∀ c ∈ plan.operation.val, SearchCheck m c → ∃ t ∈ p.tasks.val, ∃ k q, t.work = .FilterParents k q

/-- What a search holds once the evidence `E` is in. Until a search check has been answered, the parents are those of the launch. -/
structure Holding (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (origin : Pending) (E : List Evidence) (p : Pending) : Prop where
  later : Later origin p
  parents : p.parents = origin.parents ∧ (∀ (j : Nat) t, j < p.cursor.val → p.tasks.val[j]? = some t → ∀ k q, t.work ≠ .FilterParents k q) ∨
    ∃ names, p.parents = some names ∧ ∀ n ∈ names.val, Searched s a m plan E n
  selected : ∀ n ∈ p.selected.val, Listed s a m plan E n

variable {s : server.Server} {a : server.Authority} {m : descriptor.Method} {plan : request.Plan} {origin : Pending}
  {filter : descriptor.Permission} {key : descriptor.Key} {first : request.Check} {ts : List server.flow.Task} {diag : server.Status}

theorem Holding.skip (o : Searching s a m plan origin filter key first ts diag) {E p} {i : Std.Usize} (h : Holding s a m plan origin E p) (next : NextCursor p p.cursor.val i.val) :
    Holding s a m plan origin E {p with cursor := i} := by
  refine ⟨h.later.trans (.cursor p i), h.parents.imp_left fun ⟨same, none_⟩ => ⟨same, fun j t lt at_ k q work => ?_⟩, h.selected⟩
  by_cases old : j < p.cursor.val
  · exact none_ j t old at_ k q work
  have skip := next.skipped j (Nat.le_of_not_lt old) lt t at_
  -- A search question belongs to no request, so it is never left out.
  have mt : t ∈ origin.tasks.val := by rw [← h.later.tasks]; exact List.mem_of_getElem? at_
  rw [o.tasks] at mt
  rcases List.mem_append.mp mt with mt | mt
  · have := o.checks t mt
    unfold Ordinary at this
    rw [work] at this
    unfold Skippable at skip
    rw [work] at skip
    exact skip.1 this.1
  · cases List.mem_singleton.mp mt; cases work

theorem Holding.step (o : Searching s a m plan origin filter key first ts diag) {E p e q} {i : Std.Usize} (h : Holding s a m plan origin E p)
    (used : AppliesEvidence p e (.Ok (),q)) (inc : i.val = q.cursor.val + 1) : Holding s a m plan origin (E ++ [e]) {q with cursor := i} := by
  have frame := used.frame
  obtain ⟨t, at_, used⟩ := used
  have here := List.mem_of_getElem? at_
  have after := applied used here
  have some_ : origin.tasks.val ≠ [] := by rw [← h.later.tasks]; exact List.ne_nil_of_mem here
  have sub : ∀ x ∈ E, x ∈ E ++ [e] := fun _ => List.mem_append_left _
  have new : e ∈ E ++ [e] := List.mem_append_right _ List.mem_cons_self
  have mt : t ∈ ts ++ [TaskFor (.FilterItems filter.key key.patterns) diag] := by rw [← o.tasks, ← h.later.tasks]; exact here
  have revision : p.revision = a.revision := h.later.revision.trans o.launched.revision
  refine ⟨(h.later.trans after).trans (.cursor q i), ?_, ?_⟩
  · rcases listing_step used with ⟨⟨same, _⟩, plain⟩ | ⟨k, range, rows, names, work, rfl, sel, held, _⟩ | ⟨k, ranges, rows, names, work, _, _, same, _⟩
    · refine h.parents.imp (fun ⟨old, none_⟩ => ⟨same.trans old, fun j u lt au => ?_⟩) fun ⟨names, held, all⟩ => ⟨names, same.trans held, fun n mn => (all n mn).more sub⟩
      change q.tasks.val[j]? = some u at au
      rw [after.tasks] at au
      change j < i.val at lt
      rw [inc, frame.cursor] at lt
      by_cases e : j = p.cursor.val
      · subst e; cases at_.symm.trans au; exact plain
      · exact none_ j u (by omega) au
    · refine .inr ⟨names, held, fun n mn => ?_⟩
      obtain ⟨row, mr, rfl, ⟨rev, binds⟩, passes⟩ := selected_rows sel n mn
      rcases List.mem_append.mp mt with mt | mt
      · have := o.checks t mt
        unfold Ordinary at this
        rw [work] at this
        obtain ⟨_, c, mc, search, addr, rfl⟩ := this
        exact ⟨c, mc, search, range, addr, binds, rows, row, revision ▸ new, mr, rfl, shown_row o.launched some_ h.later rev passes⟩
      · cases List.mem_singleton.mp mt; cases work
    · refine h.parents.imp (fun ⟨old, none_⟩ => ⟨same.trans old, fun j u lt au => ?_⟩) fun ⟨names, held, all⟩ => ⟨names, same.trans held, fun n mn => (all n mn).more sub⟩
      change q.tasks.val[j]? = some u at au
      rw [after.tasks] at au
      change j < i.val at lt
      rw [inc, frame.cursor] at lt
      by_cases e : j = p.cursor.val
      · subst e; cases at_.symm.trans au; rw [work]; exact nofun
      · exact none_ j u (by omega) au
  · intro n mn
    change n ∈ q.selected.val at mn
    rcases listing_step used with ⟨⟨_, same⟩, _⟩ | ⟨_, _, _, _, _, _, _, _, same⟩ | ⟨k, ranges, rows, names, work, rfl, sel, _, rfl⟩
    · rw [same] at mn; exact (h.selected n mn).more sub
    · rw [same] at mn; exact (h.selected n mn).more sub
    obtain ⟨row, mr, rfl, ⟨rev, range, mrange, binds⟩, under, passes⟩ := selected_rows sel n mn
    rcases List.mem_append.mp mt with mt | mt
    · have := (o.checks t mt).keeps.2 k ranges; exact (this work).elim
    cases List.mem_singleton.mp mt; cases work
    refine ⟨filter, key, o.filters, o.known, ⟨range, mrange, binds⟩, ⟨rows, row, revision ▸ new, mr, rfl, shown_row o.launched some_ h.later rev passes⟩, ?_⟩
    rcases h.parents with ⟨same, none_⟩ | ⟨names, held, all⟩
    · refine .inr ⟨fun c mc search => ?_, first, o.starts, by rw [← o.parents, ← same]; exact under⟩
      -- The search question would have been asked before the listing.
      obtain ⟨t, mt, k, q', work⟩ := o.asked c mc search
      obtain ⟨j, atj⟩ := List.mem_iff_getElem?.mp mt
      have all : p.tasks.val = origin.tasks.val := by rw [h.later.tasks]
      refine none_ j t ?_ (by rw [all]; exact atj) k q' work
      have place (x : Nat) (u) (h : (ts ++ [TaskFor (.FilterItems filter.key key.patterns) diag])[x]? = some u) : u ∈ ts ∧ x < ts.length ∨ x = ts.length := by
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
      · exact ((o.checks _ mem).keeps.2 filter.key key.patterns rfl).elim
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
      ∃ used f F, E = used ++ rest ∧ I F f ∧ ready.selected = f.selected ∧ ∀ e ∈ F, e ∈ used := by
    cases step with
    | Ready r =>
      obtain ⟨e, rest_⟩ := consumed
      cases e
      obtain ⟨_, _, _, _, gives⟩ := adv
      exact ⟨[], p, [], rest_.symm, start, gives.2.2.1, nofun⟩
    | Pending next =>
      obtain ⟨used, split, consumed⟩ := history_used consumed
      obtain ⟨i, cursor, _, _, rfl⟩ := adv
      obtain ⟨f, F, h, sel, sub⟩ := kept_through (I := I) (seen := []) skip one consumed rfl (skip start cursor)
      exact ⟨used, f, F, split, h, sel, sub⟩
  rcases arr.lists with plain | ⟨filter, key, first, ts, diag, is, known, starts, tasks, checks, parents⟩
  · obtain ⟨used, f, F, split, ⟨_, empty⟩, sel, _⟩ := go (I := fun _ q => q.tasks = p.tasks ∧ q.selected.val = []) (fun h _ => h)
      (fun {_ q e r _} ⟨same, empty⟩ used _ => by
        obtain ⟨t, at_, used⟩ := used
        have here := List.mem_of_getElem? at_
        refine ⟨(applied used here).tasks.trans same, ?_⟩
        change r.selected.val = []
        rcases listing_step used with ⟨⟨_, e⟩, _⟩ | ⟨_, _, _, _, _, _, _, _, e⟩ | ⟨k, ranges, _, _, work, _⟩
        · rw [e]; exact empty
        · rw [e]; exact empty
        · exact (plain t (same ▸ here) k ranges work).elim) ⟨rfl, arr.selected⟩
    exact ⟨used, split, fun n mn => by rw [sel, empty] at mn; cases mn⟩
  · have o : Searching s a m plan p filter key first ts diag := by
      refine ⟨arr.launched, is, known, starts, tasks, checks, parents, fun c mc search => ?_⟩
      obtain ⟨_, _, other, q, addr⟩ := id search
      have open_ : MethodPreview m c a.rules.val s.errors .Pending := by
        unfold MethodPreview; rw [addr]
        exact .inl ⟨search, fun campaign => arr.clear c mc (.inr (by
          unfold AddressBlocked; rw [addr]; exact .inr (.inr (by unfold MethodPreview; rw [addr]; exact .inl ⟨search, campaign⟩))))⟩
      obtain ⟨j, t, at_, asks⟩ := arr.operation c mc open_
      unfold Asks at asks
      rw [addr] at asks
      exact ⟨t, List.mem_of_getElem? at_, _, q, asks.2.elim (fun h => (other h.1).elim) (·.2)⟩
    obtain ⟨used, f, F, split, h, sel, sub⟩ := go (I := Holding s a m plan p) (fun h next => h.skip o next) (fun h used inc => h.step o used inc)
      ⟨.refl p, .inl ⟨rfl, fun _ _ lt => by rw [arr.launched.start] at lt; exact (Nat.not_lt_zero _ lt).elim⟩, fun n mn => by rw [arr.selected] at mn; cases mn⟩
    exact ⟨used, split, fun n mn => (h.selected n (sel ▸ mn)).more sub⟩

#print axioms listed
end AuthzProof.Released
