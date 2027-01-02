module
public import AuthzProof.ReleasedHistory
public import AuthzProof.Singular
public import AuthzProof.Batch

/-! §4.3. **A call that is refused says so.** Every cause that the call has recorded, or may still record, is worded as a denial of
    permission. So no other status is ever the reason for a refusal. -/

@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
namespace AuthzProof.Enforcement
open Gives Grants

/-- Whatever the call may be refused for is a denial of permission. In an atomic batch a refused item waits for the operation's own checks. -/
structure Worded (p : Pending) : Prop where
  first : ∀ c, p.verdict.first = some c → IsDenial (some c.denial)
  batch : ∀ s, p.batch_denial = some s → IsDenial (some s)
  after : ∀ o, p.refuse_after = some o → o = p.outer ∧ p.batch_denial ≠ none
  needs : ∀ t ∈ p.tasks.val, ∀ n ∈ t.needs.val, IsDenial (some n.denial) ∧ (n.item ≠ none → p.batch_denial ≠ none)
  primary : ∀ t ∈ p.tasks.val, IsDenial (some t.denial)

/-- Work that asks whether the caller may do something, or which resources the caller may see. -/
def Asking (t : Task) : Prop :=
  match t.work with
  | .Read _ | .Resolve _ _ | .FilterParents _ _ | .FilterItems _ _ => True
  | _ => False

theorem Worded.said {p : Pending} (h : Worded p) {st} (e : p.verdict.said = some st) : IsDenial (some st) := by
  unfold server.verdict.Verdict.said server.verdict.Verdict.reason at e
  split at e
  · obtain ⟨c, at_, rfl⟩ := Option.map_eq_some_iff.mp e; exact h.first c at_
  · cases e

theorem Worded.refuses_batch {p : Pending} (h : Worded p) {st} (e : BatchRefusal p st) : IsDenial (some st) := by
  rcases e with ⟨_, e⟩ | ⟨_, e⟩
  · unfold server.verdict.Verdict.reason at e
    obtain ⟨c, at_, rfl⟩ := Option.map_eq_some_iff.mp e; exact h.first c at_
  · exact h.batch st e

/-- A step that only asks about permission, and after which the call still refuses only in such words. -/
structure Says (p q : Pending) : Prop where
  batch : q.batch_denial = p.batch_denial
  outer : q.outer = p.outer
  longer : p.tasks.val.length ≤ q.tasks.val.length
  worded : Worded p → Worded q
  asks : (∀ t ∈ p.tasks.val, Asking t) → ∀ t ∈ q.tasks.val, Asking t

theorem Says.refl (p : Pending) : Says p p := ⟨rfl, rfl, Nat.le_refl _, id, id⟩
theorem Says.trans {p q r : Pending} (a : Says p q) (b : Says q r) : Says p r :=
  ⟨b.batch.trans a.batch, b.outer.trans a.outer, Nat.le_trans a.longer b.longer, fun h => b.worded (a.worded h), fun h => b.asks (a.asks h)⟩

theorem issued_denial {domain key word d} (h : Denial.Issued domain key word d) : IsDenial (some d) := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact ⟨_, _, _, rfl⟩

theorem check_denial {domain c d} (h : Denial.ForCheck domain c d) : IsDenial (some d) := issued_denial h.choose_spec.2

section
variable {p q : Pending}

/-- Nothing that words a refusal has changed. -/
theorem Says.same (verdict : q.verdict = p.verdict) (batch : q.batch_denial = p.batch_denial) (tasks : q.tasks = p.tasks)
    (after : q.refuse_after = p.refuse_after) (outer : q.outer = p.outer) : Says p q :=
  ⟨batch, outer, Nat.le_of_eq (by rw [tasks]), fun h => ⟨by rw [verdict]; exact h.first, by rw [batch]; exact h.batch, by rw [after, outer, batch]; exact h.after,
    by rw [tasks, batch]; exact h.needs, by rw [tasks]; exact h.primary⟩, fun h => by rw [tasks]; exact h⟩

private theorem recorded (p : Pending) (v : Verdict) (i : Std.Usize) : Says p (WithVerdict p v (some i)) := by
  unfold WithVerdict Shown
  dsimp only
  split <;> exact .same rfl rfl rfl rfl rfl

theorem Says.explained (p item group order) {d} (ok : IsDenial (some d)) : Says p (Explained p item group order d) := by
  cases item with
  | some i => exact recorded p _ i
  | none =>
    refine ⟨rfl, rfl, Nat.le_refl _, fun h => ⟨fun c e => ?_, h.batch, h.after, h.needs, h.primary⟩, id⟩
    change (p.verdict.with group order d).first = _ at e
    unfold Verdict.with at e
    split at e
    · cases e; exact ok
    · exact h.first c e

theorem Says.explained_if (p item group order) {d} (ok : IsDenial (some d)) (P : Prop) [Decidable P] : Says p (if P then Explained p item group order d else p) := by
  split
  · exact .explained p _ _ _ ok
  · exact .refl p

theorem Says.refused (p item) (of : item ≠ none → p.batch_denial ≠ none) : Says p (RefuseNow p item) := by
  cases item with
  | none => exact ⟨rfl, rfl, Nat.le_refl _, fun h => ⟨h.first, h.batch, h.after, h.needs, h.primary⟩, id⟩
  | some i =>
    have wait : Says p (Deferring p (some i)) := by
      unfold Deferring
      dsimp only
      split
      · exact .refl p
      · exact ⟨rfl, rfl, Nat.le_refl _, fun h => ⟨h.first, h.batch, fun o e => by cases e; exact ⟨rfl, of nofun⟩, h.needs, h.primary⟩, id⟩
    exact wait.trans (recorded _ _ i)

/-- What the call would say is the same. An item's refusal waits, as any other does. -/
theorem Says.decided (p) {v : Verdict} (item) (same : v.first = (VerdictOf p item).first) (of : item ≠ none → p.batch_denial ≠ none) : Says p (Decided p v item) := by
  cases item with
  | none =>
    rw [decided_call]
    exact ⟨rfl, rfl, Nat.le_refl _, fun h => ⟨fun c e => h.first c (same.symm.trans e), h.batch, h.after, h.needs, h.primary⟩, id⟩
  | some i =>
    have wait : Says p (if v.refused then Deferring p (some i) else p) := by
      split
      · unfold Deferring
        dsimp only
        split
        · exact .refl p
        · exact ⟨rfl, rfl, Nat.le_refl _, fun h => ⟨h.first, h.batch, fun o e => by cases e; exact ⟨rfl, of nofun⟩, h.needs, h.primary⟩, id⟩
      · exact .refl p
    exact wait.trans (recorded _ _ i)

theorem Says.denied (p item group order) {d} (ok : IsDenial (some d)) (of : item ≠ none → p.batch_denial ≠ none) :
    Says p (RefuseNow (Explained p item group order d) item) :=
  have first := Says.explained p item group order ok
  first.trans (.refused _ _ fun ne => by rw [first.batch]; exact of ne)

theorem Says.queued {ts : Tasks} (le : p.tasks.val.length ≤ ts.val.length) (new : ∀ t ∈ ts.val, t ∈ p.tasks.val ∨ (Worded p → ∀ n ∈ t.needs.val, IsDenial (some n.denial) ∧ (n.item ≠ none → p.batch_denial ≠ none)) ∧
    (Worded p → IsDenial (some t.denial)) ∧ Asking t) : Says p {p with tasks := ts} :=
  ⟨rfl, rfl, le, fun h => ⟨h.first, h.batch, h.after, fun t mt => (new t mt).elim (h.needs t) fun new => new.1 h,
    fun t mt => (new t mt).elim (h.primary t) fun new => new.2.1 h⟩, fun h t mt => (new t mt).elim (h t) (·.2.2)⟩

theorem Says.pushed {ts : Tasks} {t} (e : ts.val = p.tasks.val ++ [t]) (needs : ∀ n ∈ t.needs.val, IsDenial (some n.denial) ∧ (n.item ≠ none → p.batch_denial ≠ none))
    (primary : Worded p → IsDenial (some t.denial)) (asking : Asking t) : Says p {p with tasks := ts} :=
  .queued (by rw [e, List.length_append]; exact Nat.le_add_right _ _) fun x mx => by
    rw [e] at mx
    refine (List.mem_append.mp mx).imp_right fun mx => ?_
    cases List.mem_singleton.mp mx
    exact ⟨fun _ => needs, primary, asking⟩

private theorem read_denial {d} (ok : IsDenial (some d)) (w : Worded p) : IsDenial (some (ReadDenial p d)) := by
  unfold ReadDenial
  cases at_ : p.batch_denial with
  | none => exact ok
  | some d => 
    dsimp only
    split
    · exact ok
    · exact w.batch d at_

theorem Says.placed {n d out} (place : Placement p n d out) (ok : IsDenial (some d)) : Says p out.2 := by
  rcases place.2 with ⟨_, e⟩ | ⟨_, ts, e, eq⟩
  · exact e ▸ .refl p
  · exact eq ▸ .pushed e nofun (read_denial ok) trivial

/-- A need is put beside the others that wait for its row. -/
private theorem Says.attached {r : Pending} {k : Std.Usize} {t t' : Task} {need : Need} (first : Says p r) (at_ : r.tasks.val[k.val]? = some t)
    (denial : t'.denial = t.denial) (asking : Asking t') (add : t'.needs.val = t.needs.val ++ [need]) (ok : IsDenial (some need.denial))
    (of : need.item ≠ none → p.batch_denial ≠ none) : Says p {r with tasks := r.tasks.set k t'} := by
  refine first.trans (.queued (Nat.le_of_eq (by rw [Slice.set_val, List.length_set])) fun x mx => ?_)
  rw [Slice.set_val] at mx
  refine (List.mem_or_eq_of_mem_set mx).imp_right fun e => ?_
  subst e
  refine ⟨fun h n mn => ?_, fun h => denial ▸ h.primary t (List.mem_of_getElem? at_), asking⟩
  rw [add] at mn
  rcases List.mem_append.mp mn with mn | mn
  · exact h.needs t (List.mem_of_getElem? at_) n mn
  · cases List.mem_singleton.mp mn
    exact ⟨ok, fun ne => by rw [first.batch]; exact of ne⟩

theorem Says.read_row {a n need} (row : ReadRow a n need p q) (ok : IsDenial (some need.denial)) (of : need.item ≠ none → p.batch_denial ≠ none) : Says p q := by
  obtain ⟨_, place, t, at_, d, work, demand, _, needs, add, rfl⟩ := row
  exact (Says.placed place ok).attached at_ rfl trivial add ok of

theorem Says.presence {n d item addressed} (h : RequestsPresence p n d item addressed q) (ok : IsDenial (some d))
    (of : item ≠ none → p.batch_denial ≠ none) : Says p q := by
  obtain ⟨_, place, t, at_, needs, add, rfl⟩ := h
  obtain ⟨t', d, at', read, _⟩ := place.read
  cases at_.symm.trans at'
  exact (Says.placed place ok).attached at_ rfl (by unfold Asking; dsimp only; rw [read]; trivial) add ok of
end

/-! ## The rows that a call needs beside its checks -/

theorem primary_worded {domain m cs d} (h : PrimaryDenial domain m cs d) : IsDenial (some d) := by
  obtain ⟨_, _, _, denial, _⟩ := h; exact check_denial denial

theorem operation_worded {domain m cs d} (h : OperationDenial domain m cs d) : IsDenial (some d) := by
  rcases h with h | ⟨_, _, _, h⟩
  · exact primary_worded h
  · exact issued_denial h

/-- What the call asks about the resource that it is for. -/
theorem member_says {m n act diag} (h : Membership p m n act diag q) (ok : IsDenial (some diag)) : Says p q := by
  rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, _, place⟩ | ⟨_, h⟩⟩
  · exact .refl _
  · exact .placed place ok
  · exact .presence h ok nofun

theorem named_says {cat m U item address cs diag p q} (h : RequestsNamed cat m U item address cs diag p q) (ok : IsDenial (some diag))
    (of : item ≠ none → p.batch_denial ≠ none) : Says p q := by
  refine h.rel (R := fun p q => (item ≠ none → p.batch_denial ≠ none) → Says p q) (fun _ _ => .refl _) (fun f g of => ?_) (fun denial h of => ?_) of
  · have one := f of
    exact one.trans (g fun ne => by rw [one.batch]; exact of ne)
  · refine .presence h ?_ of
    rcases denial with rfl | ⟨_, denial⟩
    · exact ok
    · exact check_denial denial

theorem operation_says {cat m plan p q} (h : RequestsByOperation cat m plan p q) : Says p q := by
  obtain ⟨_, denial, h⟩ := h; exact named_says h (operation_worded denial) nofun

theorem parent_says {p cat plan diag q} (h : RequestsParent p cat plan diag q) (ok : IsDenial (some diag)) : Says p q := by
  unfold RequestsParent at h
  repeat' split at h
  all_goals first
    | exact h.elim (fun h => .presence h.2 ok nofun) (fun h => h.2 ▸ .refl _)
    | (subst h; exact .refl _)

theorem rows_say {s a m plan region diag p q} (h : RequestsResources s a m plan region diag p q) (ok : IsDenial (some diag))
    (of : p.batch_denial ≠ none) : Says p q := by
  rcases h with ⟨_, rfl⟩ | ⟨_, whole, _, r, op, t, items, last⟩
  · exact .refl _
  have first : Says p r := op.elim (fun h => operation_says h.2) (fun h => h.2 ▸ .refl _)
  refine (first.trans (?_ : Says r t)).trans (last.elim (fun h => parent_says h.2 ok) fun h => h.2 ▸ .refl _)
  suffices all : ∀ {n xs y x}, Pass (ItemRowTurn s.store.catalog m plan whole (OperationFallback p).isSome diag) (fun x y => y = x) n xs y x → y.batch_denial ≠ none → Says y x from
    all items (by rw [first.batch]; exact of)
  intro n xs y x h
  induction h with
  | endAt e => cases e; exact fun _ => .refl _
  | stop _ step => obtain ⟨_, _, bad⟩ := step; cases bad
  | more _ step _ ih =>
    obtain ⟨r, row, e⟩ := step
    cases e
    intro of
    have one := row.elim (fun h => named_says h.2 ok fun _ => of) (fun h => h.2 ▸ .refl _)
    exact one.trans (ih (by rw [one.batch]; exact of))

/-! ## The checks -/

theorem lacked_says {p item addressed q} (h : Lacks p item addressed q) (of : item ≠ none → p.batch_denial ≠ none) : Says p q := by
  refine Says.trans (q := MissNow p item) (.decided p item rfl of) ?_
  unfold Lacks at h
  generalize MissNow p item = r at h
  cases item with
  | none =>
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .same rfl rfl rfl rfl rfl
    · exact .same rfl rfl rfl rfl rfl
  | some i =>
    unfold AbsentAt AbsentItem at h
    cases hfb : OperationFallback r with
    | some fb => rw [hfb] at h; cases h; exact .same rfl rfl rfl rfl rfl
    | none => rw [hfb] at h; rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact .same rfl rfl rfl rfl rfl

theorem lost_says {p item addressed q} (h : Loses p item addressed q) (of : item ≠ none → p.batch_denial ≠ none) : Says p q := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact .refused _ _ of
  · exact lacked_says h of

theorem reads_says {s a c item i n addressed place role p q} (h : ReadsConcrete s a c item i n addressed place role p q) (of : item ≠ none → p.batch_denial ≠ none) :
    Says p q := by
  obtain ⟨d, denial, _, _, _, _, row⟩ := h
  have ok := check_denial denial
  have two (a b : Prop) [Decidable a] [Decidable b] : Says p (if b then Explained (if a then Explained p item UNDISCLOSED i d else p) item INDEPENDENT i d
        else if a then Explained p item UNDISCLOSED i d else p) :=
      (Says.explained_if p item UNDISCLOSED i ok a).trans (.explained_if _ item INDEPENDENT i ok b)
  exact (two _ _).trans (.read_row row ok fun ne => by rw [(two _ _).batch]; exact of ne)

theorem obliged_says {s a m c item i cs place p out} (h : ObligationFor s a m c item i cs place p out) (of : item ≠ none → p.batch_denial ≠ none) :
    Says p out.2 ∧ ∀ e, out.1 = .Err e → IsDenial (some e) := by
  obtain ⟨on, _, d, denial, work⟩ := h
  have ok := check_denial denial
  have stops {q : Pending} : ∀ e, (.Err d : core.result.Result Unit server.Status) = .Err e → IsDenial (some e) := fun e same => by cases same; exact ok
  cases addr : c.address <;> rw [addr] at work <;> dsimp only at work
  case Concrete n =>
    rcases work with ⟨_, rfl⟩ | ⟨_, w, reads, rfl⟩
    · exact ⟨.refl p, stops (q := p)⟩
    · exact ⟨reads_says reads of, nofun⟩
  case Wildcard range =>
    rcases work with ⟨_, _, _, primary, prime, _, _, w, ⟨ts, add, rfl⟩, rfl⟩ | ⟨_, ⟨_, w, ⟨ts, add, rfl⟩, rfl⟩ | ⟨_, rfl⟩⟩
    · have one (P : Prop) [Decidable P] := Says.explained_if p item UNDISCLOSED i ok P
      refine ⟨(one _).trans (.pushed add (fun n mn => ?_) (fun _ => ?_) trivial), nofun⟩
      · cases List.mem_singleton.mp (show n ∈ [_] from mn); exact ⟨ok, fun ne => by rw [(one _).batch]; exact of ne⟩
      · obtain ⟨_, _, _, denial, _⟩ := prime; exact check_denial denial
    · exact ⟨.pushed add nofun (fun _ => ok) trivial, nofun⟩
    · exact ⟨.refl p, stops (q := p)⟩
  all_goals subst work; exact ⟨.refl p, stops (q := p)⟩

theorem one_says {s a m c item i cs place p out} (h : ScheduleOne s a m c item i cs place p out) (of : item ≠ none → p.batch_denial ≠ none) :
    Says p out.2 ∧ ∀ e, out.1 = .Err e → IsDenial (some e) := by
  obtain ⟨addressed, _, r, ⟨d, denial, first⟩, view, _, h⟩ := h
  have start : Says p r := by
    have ok := check_denial denial
    dsimp only at first
    cases away : Absent c <;> rw [away] at first <;> dsimp only at first
    case Missing rs =>
      rcases first with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .explained_if p _ _ _ ok _
      · split
        · exact .denied p _ _ _ ok of
        · have first := Says.explained p item (if addressed then UNDISCLOSED else INDEPENDENT) i ok
          exact first.trans (.decided _ _ rfl fun ne => by rw [first.batch]; exact of ne)
    case Concrete parent =>
      rcases first with ⟨_, row⟩ | ⟨_, rfl⟩
      · exact reads_says row of
      · exact .refl _
    all_goals exact first ▸ .refl _
  have of' : item ≠ none → r.batch_denial ≠ none := fun ne => by rw [start.batch]; exact of ne
  rcases h with ⟨_, h⟩ | ⟨_, ⟨holds, u⟩, pursued, w, last, rfl⟩
  · cases view with
    | Pending => obtain ⟨says, stops⟩ := obliged_says h of'; exact ⟨start.trans says, stops⟩
    | _ => subst h; exact ⟨start, nofun⟩
  have more : Says r u := by
    rcases pursued with ⟨_, e⟩ | ⟨_, h⟩
    · cases e; exact .refl _
    cases view with
    | Pending => obtain ⟨r', h, e⟩ := h; cases e; exact (obliged_says h of').1
    | _ => cases h; exact .refl _
  refine ⟨(start.trans more).trans ?_, nofun⟩
  rcases last with ⟨_, rfl⟩ | ⟨_, lost⟩
  · exact .refl _
  · exact lost_says lost fun ne => by rw [more.batch]; exact of' ne

theorem scheduled_says {s a m target hidden cs item p out} (h : Scheduled s a m target hidden cs item p out) (of : item ≠ none → p.batch_denial ≠ none) : Says p out.2 := by
  obtain ⟨place, _, q, marks, h⟩ := h
  have first : Says p q := by
    rcases marks with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .decided _ _ rfl of
    · exact .refl _
  refine first.trans ?_
  replace of : item ≠ none → q.batch_denial ≠ none := fun ne => by rw [first.batch]; exact of ne
  suffices go : ∀ {n xs r out}, Walk (fun i c => ScheduleOne s a m c item i cs place) n xs r out → (item ≠ none → r.batch_denial ≠ none) → Says r out.2 from go h of
  intro n xs r out walk
  induction walk with
  | nil => exact fun _ => .refl _
  | more _ head _ ih => exact fun of => have one := (one_says head of).1; one.trans (ih fun ne => by rw [one.batch]; exact of ne)
  | stop _ head => exact fun of => (one_says head of).1

/-! ## The evidence -/

theorem need_says {row absent n p q} (h : ObservesNeed row absent n p q) (ok : IsDenial (some n.denial)) (of : n.item ≠ none → p.batch_denial ≠ none) : Says p q := by
  have first : Says p (Kept p n) := .explained_if p n.item n.group n.order ok (n.addressed = false ∧ n.group = INDEPENDENT)
  rcases h with ⟨_, ⟨_, h⟩ | ⟨_, rfl⟩⟩ | ⟨_, h⟩
  · exact lacked_says h of
  · exact .refl _
  rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, ⟨_, rfl⟩ | ⟨_, h⟩⟩ | ⟨_, rfl⟩⟩⟩
  · exact .refl _
  · exact lost_says h of
  · exact first
  · exact first.trans (lost_says h fun ne => by rw [first.batch]; exact of ne)
  · unfold Denies; split
    · have first := Says.explained p n.item n.group n.order ok
      exact first.trans (.decided _ _ rfl fun ne => by rw [first.batch]; exact of ne)
    · exact .denied p _ _ _ ok of

theorem walk_says {row absent k ns p q} (h : Through (fun _ => ObservesNeed row absent) k ns p q)
    (ok : ∀ n ∈ ns, IsDenial (some n.denial) ∧ (n.item ≠ none → p.batch_denial ≠ none)) : Says p q := by
  induction h with
  | nil => exact .refl _
  | cons _ step _ ih =>
    have one := need_says step (ok _ List.mem_cons_self).1 (ok _ List.mem_cons_self).2
    exact one.trans (ih fun n mn => ⟨(ok n (List.mem_cons_of_mem _ mn)).1, fun ne => by rw [one.batch]; exact (ok n (List.mem_cons_of_mem _ mn)).2 ne⟩)

theorem shared_says {item ns} : ∀ {p}, (∀ n ∈ ns, IsDenial (some n.denial)) → Says p (SharedDenials item p ns) := by
  unfold SharedDenials
  induction ns with
  | nil => exact fun _ => .refl _
  | cons n ns ih => exact fun ok => .trans (.explained_if _ _ _ _ (ok n List.mem_cons_self) _) (ih fun n mn => ok n (List.mem_cons_of_mem _ mn))

theorem explains_says {item n p q} (h : ExplainsShared item n p q) (w : Worded p) : Says p q := by
  obtain ⟨i, _, rfl⟩ := h
  split
  · rename_i t at_; exact shared_says fun n mn => (w.needs t (List.mem_of_getElem? at_) n mn).1
  · exact .refl _

theorem filled_says {t p n q} (h : Fills t p n (.Ok (),q)) : Says p q := by
  rcases h with ⟨_, ⟨_, eq⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩ <;> cases eq <;> exact .same rfl rfl rfl rfl rfl

theorem searched_says {t p key range rows q} (h : ResolvesMatches t p key range rows (.Ok (),q)) (w : Worded p)
    (needs : ∀ n ∈ t.needs.val, IsDenial (some n.denial) ∧ (n.item ≠ none → p.batch_denial ≠ none)) (primary : IsDenial (some t.denial)) : Says p q := by
  unfold ResolvesMatches at h
  cases at_ : t.needs.val with
  | nil => rw [at_] at h; cases h
  | cons n ns =>
    rw [at_] at h
    obtain ⟨ok, of⟩ := needs n (at_ ▸ List.mem_cons_self)
    dsimp only at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases h with ⟨_, h⟩ | ⟨_, bad⟩
      case inr => cases bad
      match rows, h with
      | [], ⟨_, h, eq⟩ => cases eq; exact lost_says h of
      | [_], .inl ⟨_, h⟩ => exact filled_says h
      | [_], .inr ⟨_, _, h, eq⟩ => cases eq; exact lost_says h of
      | _ :: _ :: _, ⟨alerts, _, _, h, eq⟩ => cases eq; exact .trans (q := {p with alerts}) (.same rfl rfl rfl rfl rfl) (lost_says h of)
    unfold KnownMatches at h
    match rows, h with
    | [], ⟨r, h, eq⟩ =>
      cases eq
      have first : Says p (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial) := by
        split
        · exact .refl p
        · exact .explained p _ _ _ ok
      have of' : n.item ≠ none → (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial).batch_denial ≠ none := fun ne => by rw [first.batch]; exact of ne
      rcases h with ⟨_, h⟩ | ⟨_, rfl⟩
      · exact first.trans (lost_says h of')
      · exact first.trans (.refused _ _ of')
    | [row], h =>
      rcases h with ⟨_, r, seen, h⟩ | ⟨_, bad⟩
      case inr => cases bad
      have seen : Says p r := by
        split at seen
        · exact explains_says seen w
        · exact seen ▸ .refl _
      rcases h with ⟨_, h⟩ | ⟨_, eq⟩
      · exact seen.trans (filled_says h)
      · cases eq
        exact seen.trans (.denied _ _ _ _ ok fun ne => by rw [seen.batch]; exact of ne)
    | _ :: _ :: _, h =>
      rcases h with ⟨_, r, ⟨alerts, _, h⟩, eq⟩ | ⟨_, bad⟩
      case inr => cases bad
      cases eq
      have start : Says p {p with alerts} := .same rfl rfl rfl rfl rfl
      split at h
      · obtain ⟨r, seen, rfl⟩ := h
        have more : Says {p with alerts} r := by
          have both : Worded r ∧ Says {p with alerts} r := seen.rel (R := fun a b => Worded a → Worded b ∧ Says a b) (fun _ w => ⟨w, .refl _⟩)
            (fun f g w => ⟨(g (f w).1).1, (f w).2.trans (g (f w).1).2⟩) (fun h w => have one := explains_says h w; ⟨one.worded w, one⟩) (start.worded w)
          exact both.2
        have all := start.trans more
        exact all.trans (.denied _ _ _ _ primary fun ne => by rw [all.batch]; exact of ne)
      · subst h
        exact start.trans (.denied _ _ _ _ ok of)

/-- No evidence makes the call refuse in other words. -/
theorem applied_says {p t e q} (h : AppliesFor p t e (.Ok (),q)) (here : t ∈ p.tasks.val) (w : Worded p) : Says p q := by
  unfold AppliesFor at h
  cases work : t.work <;> cases e <;> simp only [work] at h
  case Read.Row d row =>
    rcases h with ⟨_, r, walk, eq⟩ | ⟨_, h⟩
    · cases eq; exact walk_says walk (w.needs t here)
    · cases h
  case HandlerPolicy.Policy | DeploymentPolicy.Policy =>
    rw [PolicyReport.passed h |>.2.2.2]; exact .refl _
  case Resolve.Matches =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact searched_says h w (w.needs t here) (w.primary t here)
    · cases h
  case FilterParents.Parents | FilterItems.Items =>
    rcases h with ⟨_, r, _, h⟩ | ⟨_, h⟩
    · cases r <;> cases h; exact .same rfl rfl rfl rfl rfl
    · cases h
  case Destination.Destination =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    case inr => cases h
    rename_i row _
    cases present : row.row <;> rw [present] at h <;> dsimp only at h
    case Member =>
      obtain ⟨s, _, h⟩ := h
      unfold CollisionUpdate at h
      split at h
      · cases h
      · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; exact .same rfl rfl rfl rfl rfl
    all_goals
      obtain ⟨_, result, _, _, h⟩ := h
      cases result <;> cases h
      exact .same rfl rfl rfl rfl rfl
  case PartialBatch.Batch =>
    rcases h with ⟨_, r, statuses, records, eq⟩ | ⟨_, h⟩
    · cases eq; exact .same rfl rfl rfl rfl rfl
    · cases h
  all_goals cases h

/-! ## The queue -/

/-- Work that only follows a permitted call. No requirement waits for it. -/
def Trailing (t : Task) : Prop :=
  match t.work with
  | .Destination .. | .PartialBatch => t.needs.val = []
  | _ => False

private theorem none_trail (t : Task) (mt : t ∈ ([] : List Task)) : Trailing t := (List.not_mem_nil mt).elim

/-- **Permission is asked first.** Whatever else the host has to look up comes after the last question about permission. The operation's own questions are among
    the first ones. -/
def InOrder (p : Pending) : Prop :=
  ∃ ts ds, p.tasks.val = ts ++ ds ∧ (∀ t ∈ ts, Asking t) ∧ (∀ t ∈ ds, Trailing t) ∧ p.outer.val ≤ ts.length

/-- The step only adds work that follows. -/
structure Trails (p q : Pending) : Prop where
  batch : q.batch_denial = p.batch_denial
  outer : q.outer = p.outer
  worded : Worded p → Worded q
  tasks : ∃ ds, q.tasks.val = p.tasks.val ++ ds ∧ ∀ t ∈ ds, Trailing t

theorem Trails.refl (p : Pending) : Trails p p := ⟨rfl, rfl, id, [], (List.append_nil _).symm, none_trail⟩
theorem Trails.trans {p q r : Pending} (a : Trails p q) (b : Trails q r) : Trails p r := by
  obtain ⟨ds, e, all⟩ := a.tasks
  obtain ⟨es, e', all'⟩ := b.tasks
  exact ⟨b.batch.trans a.batch, b.outer.trans a.outer, fun h => b.worded (a.worded h), ds ++ es, by rw [e', e, List.append_assoc], fun t mt => (List.mem_append.mp mt).elim (all t) (all' t)⟩
theorem Trails.still {p q : Pending} (h : Says p q) (tasks : q.tasks = p.tasks) : Trails p q :=
  ⟨h.batch, h.outer, h.worded, [], by rw [tasks, List.append_nil], none_trail⟩
theorem Trails.pushed {p : Pending} {ts : Tasks} {t} (e : ts.val = p.tasks.val ++ [t]) (follow : Trailing t) (ok : Worded p → IsDenial (some t.denial)) :
    Trails p {p with tasks := ts} := by
  have free : t.needs.val = [] := by
    unfold Trailing at follow
    split at follow
    · exact follow
    · exact follow
    · exact follow.elim
  have new {x} (mx : x ∈ ts.val) : x ∈ p.tasks.val ∨ x = t := by
    rw [e] at mx; exact (List.mem_append.mp mx).imp_right List.mem_singleton.mp
  refine ⟨rfl, rfl, fun h => ⟨h.first, h.batch, h.after, fun x mx n mn => ?_, fun x mx => ?_⟩, [t], e, fun x mx => by cases List.mem_singleton.mp mx; exact follow⟩
  · rcases new mx with old | rfl
    · exact h.needs x old n mn
    · rw [free] at mn; cases mn
  · rcases new mx with old | rfl
    · exact h.primary x old
    · exact ok h
theorem Trails.inOrder {p q : Pending} (h : Trails p q) (o : InOrder p) : InOrder q := by
  obtain ⟨ts, ds, e, asks, follow, outer⟩ := o
  obtain ⟨es, e', more⟩ := h.tasks
  exact ⟨ts, ds ++ es, by rw [e', e, List.append_assoc], asks, fun t mt => (List.mem_append.mp mt).elim (follow t) (more t), by rw [h.outer]; exact outer⟩

private theorem mark_says (p : Pending) (i e) : Says p (MarkItem p i e) := .same rfl rfl rfl rfl rfl
private theorem invalid_says (p : Pending) (invalid : Bool) : Says p {p with invalid} := .same rfl rfl rfl rfl rfl

theorem collision_trails {p c ty parent name item diag moving out} (h : Collision p c ty parent name item diag moving out) (ok : IsDenial (some diag)) : Trails p out.2 := by
  obtain ⟨ps, _, h⟩ := h
  cases ps with
  | none => cases h; exact .refl p
  | some => obtain ⟨_, _, _, ⟨ts, e, rfl⟩, rfl⟩ := h; exact .pushed e rfl (read_denial ok)

private theorem creation_denial {domain m cs d} (h : CreationDiagnostic domain m cs d) : IsDenial (some d) := by
  obtain ⟨_, _, ⟨_, _, denial⟩ | ⟨_, denial⟩⟩ := h
  · exact check_denial denial
  · exact issued_denial denial

theorem destination_trails {p cat m target cs id item out} (h : Destination p cat m target cs id item out) : Trails p out.2 := by
  unfold Destination at h
  cases addr : m.address <;> rw [addr] at h <;> dsimp only at h
  · rcases h with ⟨c, _, n, _, src, _, ⟨_, h⟩ | ⟨_, _, _, _, denial, h⟩⟩ | ⟨_, h⟩
    · rcases h with ⟨_, _, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, denial, h⟩⟩
      · cases h; exact .still (.same rfl rfl rfl rfl rfl) rfl
      · cases h; exact .refl p
      · exact collision_trails h (check_denial denial)
    · exact collision_trails h (check_denial denial)
    · cases h; exact .refl p
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases target <;> dsimp only at h
      case Concrete => obtain ⟨_, denial, h⟩ := h; exact collision_trails h (creation_denial denial)
      all_goals obtain ⟨_, _, _, _, h⟩ := h; cases h; exact .refl p
    · cases h; exact .refl p

private theorem mark_trails (p : Pending) (i e) : Trails p (MarkItem p i e) := .still (mark_says p i e) rfl

private theorem settle_trails {p : Pending} {i : Std.Usize} {u : Update Pending} (h : Trails p u.2) : Trails p (Settle i u) := by
  unfold Settle
  split
  · exact h
  · exact h.trans (mark_trails ..)

theorem destinations_trail {c m n xs p q} (h : Pass (DestinationTurn c m) (fun q => (· = q)) n xs p q) : Trails p q := by
  induction h with
  | endAt e => cases e; exact .refl _
  | stop _ step => rcases step with ⟨_, _, _, bad⟩ | ⟨_, bad⟩ <;> cases bad
  | @more n it s t xs q i _ step _ ih =>
    refine .trans ?_ ih
    rcases step with ⟨_, r, h, e⟩ | ⟨_, e⟩ <;> cases e
    · unfold ItemDestination at h
      cases at_ : it.address <;> rw [at_] at h <;> dsimp only at h
      · rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, _, h, rfl⟩⟩
        · exact mark_trails ..
        · exact .refl _
        · exact settle_trails (destination_trails h)
      · obtain ⟨_, h, rfl⟩ := h
        exact settle_trails (destination_trails h)
    · exact .refl _

/-! ## The batch -/

/-- The operation's own checks are scheduled, and nothing is refused for an item. -/
structure Outermost (p : Pending) : Prop where
  worded : Worded p
  asks : ∀ t ∈ p.tasks.val, Asking t
  single : p.batch_denial = none
  outer : p.outer.val ≤ p.tasks.val.length

theorem items_say {s a m n xs p} {out : Decisions} (h : Pass (ScheduleItem s a m) (fun q => (· = (true,q))) n xs p out) (of : p.batch_denial ≠ none) : Says p out.2 := by
  induction h with
  | endAt e => cases e; exact .refl _
  | stop _ step =>
    obtain ⟨_, _, ⟨_, ⟨u, r⟩, sch, e⟩ | ⟨_, e⟩⟩ := step
    · have one := scheduled_says sch fun _ => of
      cases u with
      | Ok _ => cases e
      | Err d => dsimp only at e; split at e <;> cases e; exact one
    · cases e
  | @more n x p t xs out i at_ step _ ih =>
    have one : Says p t := by
      obtain ⟨_, _, ⟨_, ⟨u, r⟩, sch, e⟩ | ⟨_, e⟩⟩ := step
      · have one := scheduled_says sch fun _ => of
        cases u with
        | Ok _ => cases e; exact one
        | Err d => dsimp only at e; split at e <;> cases e; exact one.trans (mark_says r i _)
      · cases e; exact .refl _
    exact one.trans (ih (by rw [one.batch]; exact of))

/-- An item that cannot be bound may be reported as such: every permission that it would need holds everywhere under the batch's parent. -/
def Told (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (it : request.Item) : Prop :=
  ∃ region, BatchRegion m plan region ∧ ReportsUnbindable region it a.rules.val (Boundaries s)

/-- An empty batch may be reported as such: every permission that an item would need holds everywhere under the batch's parent. -/
def EmptyTold (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) : Prop :=
  ∃ blank, plan.blank = some blank ∧ Told s a m plan blank

private theorem looked {b : BatchSetup} {n xs v q} (h : Pass b.Turn b.Finish n xs v q) : (∃ w, q = b.deferred (b.frame w)) ∨ ∃ w, b.Finish w q := by
  induction h with
  | endAt fin => exact .inr ⟨_, fin⟩
  | stop _ step =>
    obtain ⟨_, _, _, _, _, _, ⟨_, e⟩ | ⟨_, _, _, _, _, _, _, _, _, e⟩⟩ := step
    · cases e; exact .inl ⟨_, rfl⟩
    · cases e
  | more _ _ _ ih => exact ih

theorem batch_order {p s a m plan q} (h : Batch p s a m plan q) (o : Outermost p) :
    Worded q ∧ InOrder q ∧ (plan.items.val = [] → (∃ x, q.refuse_after = some x ∧ x.val ≤ q.tasks.val.length) ∨ EmptyTold s a m plan) := by
  obtain ⟨key, _, denial, issued, mode, _, region, within, h⟩ := h
  dsimp only at h
  generalize setup : (⟨p, s, a, m, plan, key, denial, region, mode⟩ : BatchSetup) = b at h
  have start (v) : Worded (b.frame v) ∧ (∀ t ∈ (b.frame v).tasks.val, Asking t) ∧ (b.frame v).batch_denial ≠ none ∧ (b.frame v).outer = b.initial.tasks.len ∧
      (b.frame v).tasks = b.initial.tasks := by
    subst setup
    refine ⟨⟨o.worded.first, fun s e => by cases e; exact issued_denial issued, fun x e => ((o.worded.after x e).2 o.single).elim, fun t mt n mn => ⟨(o.worded.needs t mt n mn).1, fun _ => nofun⟩,
      o.worded.primary⟩, o.asks, nofun, rfl, rfl⟩
  have denied : IsDenial (some b.denial) := by subst setup; exact issued_denial issued
  have ordered {r : Pending} (asks : ∀ t ∈ r.tasks.val, Asking t) (outer : r.outer = b.initial.tasks.len) (le : b.initial.tasks.val.length ≤ r.tasks.val.length) : InOrder r :=
    ⟨r.tasks.val, [], (List.append_nil _).symm, asks, none_trail, by rw [outer, alloc.vec.Vec.len_val]; exact le⟩
  have stop {r : Pending} (w : Worded r) (asks : ∀ t ∈ r.tasks.val, Asking t) (outer : r.outer = b.initial.tasks.len) (le : b.initial.tasks.val.length ≤ r.tasks.val.length)
      (batch : r.batch_denial ≠ none) : Worded (b.deferred r) ∧ InOrder (b.deferred r) ∧ ∃ x, (b.deferred r).refuse_after = some x ∧ x.val ≤ (b.deferred r).tasks.val.length :=
    ⟨⟨w.first, w.batch, fun x e => by cases e; exact ⟨outer.symm, batch⟩, w.needs, w.primary⟩, ordered asks outer le, _, rfl, by rw [alloc.vec.Vec.len_val]; exact le⟩
  have first (v) := stop (start v).1 (start v).2.1 (start v).2.2.2.1 (Nat.le_of_eq (by rw [(start v).2.2.2.2])) (start v).2.2.1
  rcases h with ⟨none_, h⟩ | ⟨some_, h⟩
  · unfold EmptyBatch at h
    cases at_ : b.plan.blank <;> rw [at_] at h <;> dsimp only at h
    · rw [h]; exact ⟨(first _).1, (first _).2.1, fun _ => .inl (first _).2.2⟩
    · rcases h with ⟨told, r, op, last⟩ | ⟨_, h⟩
      · have says : Says (b.frame b.start) q := ((Says.same (p := b.frame b.start) (q := {b.frame b.start with invalid := true, unbound := true}) rfl rfl rfl rfl rfl).trans (operation_says op)).trans
          (last.elim (fun h => h.2 ▸ .refl _) fun h => parent_says h.2 denied)
        refine ⟨says.worded (start _).1, ordered (says.asks (start _).2.1) (says.outer.trans (start b.start).2.2.2.1) (by rw [← (start b.start).2.2.2.2]; exact says.longer), fun _ => .inr ?_⟩
        subst setup
        exact ⟨_, at_, region, within, told⟩
      · rw [h]; exact ⟨(first _).1, (first _).2.1, fun _ => .inl (first _).2.2⟩
  · have plan_ : b.plan = plan := by subst setup; rfl
    refine (?_ : Worded q ∧ InOrder q).imp_right fun x => ⟨x, fun none_ => (some_ none_).elim⟩
    rcases looked h with ⟨w, rfl⟩ | ⟨w, result, sch, fin⟩
    · exact ⟨(first w).1, (first w).2.1⟩
    have scheduled := items_say sch (start w).2.2.1
    have longer {r} (says : Says (b.frame w) r) : b.initial.tasks.val.length ≤ r.tasks.val.length := by rw [← (start w).2.2.2.2]; exact says.longer
    unfold BatchSetup.AfterScheduling at fin
    split at fin
    · obtain ⟨m0, masked, r', rows, r, place, last⟩ := fin
      have mSays : Says result.2 m0 := by
        rcases masked with ⟨_, h⟩ | ⟨_, rfl⟩
        · suffices ∀ {n xs x y}, Pass (BatchSetup.MaskUnboundTurn b.method (OperationFallback result.2)) (fun a b => b = a) n xs x y →
              Says x y from this h
          intro n xs x y hp
          induction hp with
          | endAt e => cases e; exact .refl _
          | stop _ step => obtain ⟨_, _, bad⟩ := step; cases bad
          | @more _ _ s0 t0 _ _ _ _ step _ ih =>
            obtain ⟨_, one, e⟩ := step
            cases e
            have s : Says s0 t0 := by
              rcases one with ⟨_, ⟨_, ho⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ | ⟨_, rfl⟩
              · cases hr : (VerdictOf s0 _).reason with
                | none => rw [hr] at ho; subst ho; exact .refl _
                | some d => rw [hr] at ho; subst ho; exact .same rfl rfl rfl rfl rfl
              · exact .same rfl rfl rfl rfl rfl
              · exact .refl _
              · exact .refl _
            exact s.trans ih
        · exact .refl _
      have says := (scheduled.trans mSays).trans (rows_say rows denied (by rw [mSays.batch, scheduled.batch]; exact (start w).2.2.1))
      have one : Trails r' r := by
        rcases place with ⟨_, place⟩ | ⟨_, rfl⟩
        · exact destinations_trail place
        · exact .refl _
      have two : Trails r q := by
        rcases last with ⟨_, ts, e, rfl⟩ | ⟨_, rfl⟩
        · exact .pushed e rfl fun _ => denied
        · exact .refl _
      have all := one.trans two
      exact ⟨all.worded (says.worded (start w).1), all.inOrder (ordered (says.asks (start w).2.1) (says.outer.trans (start w).2.2.2.1) (longer says))⟩
    · subst fin
      have last := stop (scheduled.worded (start w).1) (scheduled.asks (start w).2.1) (scheduled.outer.trans (start w).2.2.2.1) (longer scheduled) (by rw [scheduled.batch]; exact (start w).2.2.1)
      exact ⟨last.1, last.2.1⟩

/-! ## A call on one resource -/

theorem Outermost.order {p : Pending} (o : Outermost p) : InOrder p := ⟨p.tasks.val, [], (List.append_nil _).symm, o.asks, none_trail, o.outer⟩

theorem outermost_start {p : Pending} (tasks : p.tasks.val = []) (verdict : p.verdict.first = none) (batch : p.batch_denial = none) (after : p.refuse_after = none)
    (outer : p.outer.val = 0) : Outermost p :=
  have none_ {P : Task → Prop} : ∀ t ∈ p.tasks.val, P t := fun _ mt => by rw [tasks] at mt; cases mt
  ⟨⟨fun _ e => (by rw [verdict] at e; cases e), fun _ e => (by rw [batch] at e; cases e), fun _ e => (by rw [after] at e; cases e), none_, none_⟩, none_, batch, by rw [outer]; exact Nat.zero_le _⟩

theorem Outermost.says {p q : Pending} (o : Outermost p) (h : Says p q) : Outermost q :=
  ⟨h.worded o.worded, h.asks o.asks, h.batch.trans o.single, by rw [h.outer]; exact Nat.le_trans o.outer h.longer⟩

theorem singular_order {p cat m plan out} (h : Singular p cat m plan out) (o : Outermost p) : Worded out.2 ∧ InOrder out.2 := by
  have sole (e) : Says p (Sole p e) := .same rfl rfl rfl rfl rfl
  have fine {q} (h : Says p q) : Worded q ∧ InOrder q := ⟨(o.says h).worded, (o.says h).order⟩
  obtain ⟨first, _, lead, _, diag, prime, h⟩ := h
  have ok := primary_worded prime
  unfold AtTarget at h
  cases listing : m.item_filter <;> rw [listing] at h <;> dsimp only at h
  case some =>
    obtain ⟨key, _, h⟩ := h
    cases key with
    | none => cases h; exact fine (.refl p)
    | some k =>
      obtain ⟨ts, e, rfl⟩ := h
      exact fine ((Says.pushed e nofun (fun _ => ok) trivial).trans (.same rfl rfl rfl rfl rfl))
  case none =>
    have toward {e state target id out} (next : Says (Sole p e) state) (h : Destination state cat m target plan.operation id none out) : Worded out.2 ∧ InOrder out.2 :=
      have before := fine ((sole _).trans next)
      ⟨(destination_trails h).worded before.1, (destination_trails h).inOrder before.2⟩
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact toward (.refl _) h
    generalize plan.target.getD lead.address = target at h
    cases target <;> dsimp only at h
    case Concrete n =>
      rcases h with ⟨_, h⟩ | ⟨_, state, member, h⟩
      · cases h; exact fine (sole _)
      refine toward (e := Proposed n p.kind) ?_ h
      exact member_says member ok
    case Wildcard => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h <;> exact fine (sole _)
    all_goals cases h; exact fine (.same rfl rfl rfl rfl rfl)

/-- An error of the scheduling itself is a denial, or the server's own fault. -/
theorem scheduled_error {s a m target hidden cs item p e q} (h : Scheduled s a m target hidden cs item p (.Err e,q)) (of : item ≠ none → p.batch_denial ≠ none) :
    IsDenial (some e) := by
  obtain ⟨place, _, r, marks, h⟩ := h
  replace of : item ≠ none → r.batch_denial ≠ none := fun ne => by
    rcases marks with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [(Released.missed_firm p item).batch]; exact of ne
    · exact of ne
  suffices go : ∀ {n xs r out}, Walk (fun i c => ScheduleOne s a m c item i cs place) n xs r out → (item ≠ none → r.batch_denial ≠ none) →
      (.Err e,q) = out → IsDenial (some e) from go h of rfl
  intro n xs r out h of eq
  induction h with
  | nil => cases eq
  | more _ head _ ih => exact ih (fun ne => by rw [(one_says head of).1.batch]; exact of ne) eq
  | stop _ h => cases eq; exact (one_says h of).2 e rfl

private theorem collision_error {p c ty parent name item diag moving e q} (h : Collision p c ty parent name item diag moving (.Err e,q)) (ok : IsDenial (some diag)) : IsDenial (some e) := by
  obtain ⟨ps, _, h⟩ := h
  cases ps with
  | none => cases h; exact ok
  | some => obtain ⟨_, _, _, _, h⟩ := h; cases h

private theorem destination_error {p cat m target cs id item e q} (h : Destination p cat m target cs id item (.Err e,q)) : IsDenial (some e) := by
  unfold Destination at h
  cases addr : m.address <;> rw [addr] at h <;> dsimp only at h
  · rcases h with ⟨c, _, n, _, src, _, ⟨_, h⟩ | ⟨_, _, _, _, denial, h⟩⟩ | ⟨_, h⟩
    · rcases h with ⟨_, _, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, denial, h⟩⟩
      · cases h
      · cases h
      · exact collision_error h (check_denial denial)
    · exact collision_error h (check_denial denial)
    · cases h
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases target <;> dsimp only at h
      case Concrete => obtain ⟨_, denial, h⟩ := h; exact collision_error h (creation_denial denial)
      all_goals obtain ⟨_, _, _, denial, h⟩ := h; cases h; exact issued_denial denial
    · cases h

theorem singular_error {p cat m plan e q} (h : Singular p cat m plan (.Err e,q)) : IsDenial (some e) ∨ e = Handler.unavailable p.domain := by
  obtain ⟨_, _, lead, _, diag, prime, h⟩ := h
  unfold AtTarget at h
  cases listing : m.item_filter <;> rw [listing] at h <;> dsimp only at h
  case some =>
    obtain ⟨key, _, h⟩ := h
    cases key with
    | none => cases h; exact .inr rfl
    | some => obtain ⟨_, _, h⟩ := h; cases h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact .inl (destination_error h)
  generalize plan.target.getD lead.address = target at h
  cases target <;> dsimp only at h
  case Wildcard => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case Concrete n =>
    rcases h with ⟨_, h⟩ | ⟨_, state, _, h⟩
    · cases h
    · exact .inl (destination_error h)
  all_goals cases h

#print axioms batch_order
#print axioms singular_order
end AuthzProof.Enforcement
