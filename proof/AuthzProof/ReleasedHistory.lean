module
public import AuthzProof.CallHistory
public import AuthzProof.ReleasedSchedule

/-! §4.3. **Every task is answered before a call is released.** Evidence only ever adds to what a call knows: a
    request that failed stays failed, a call that stopped stays stopped. So a released call had an answer for each
    task, or the request the task belongs to had already failed. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives SchemaRules Grants

/-- Request `i` of a batch has an error. -/
def Failed (p : Pending) (i : Nat) : Prop := ∃ st, p.statuses.val[i]? = some (some st)
/-- A request without an error has no failing check on record. -/
def Clean (p : Pending) : Prop := ∀ i : Nat, p.statuses.val[i]? = some none → p.failed_at.val[i]? = some core.num.Usize.MAX
/-- The call is refused once its own checks are through. -/
def Stopped (p : Pending) : Prop := ∃ o, p.refuse_after = some o ∧ o.val ≤ p.tasks.val.length
def OuterFirst (p : Pending) : Prop := p.outer.val ≤ p.tasks.val.length
/-- An effect that changes nothing. -/
def Quiet (e : server.Effect) : Prop := e = .NoChange ∨ ∃ n, e = .Read n
def Harmless (p : Pending) : Prop := ∀ e ∈ p.effects.val, Quiet e

/-- `q` is `p` some evidence later. -/
structure Later (p q : Pending) : Prop where
  tasks : q.tasks = p.tasks
  rules : q.rules = p.rules
  predicates : q.predicates = p.predicates
  errors : q.errors = p.errors
  subject : q.subject = p.subject
  revision : q.revision = p.revision
  batch : q.batch_denial = p.batch_denial
  outer : q.outer = p.outer
  «partial» : q.partial = p.partial
  invalid : q.invalid = p.invalid
  kind : q.kind = p.kind
  allow : q.allow_missing = p.allow_missing
  slots : q.statuses.val.length = p.statuses.val.length
  proposals : q.effects.val.length = p.effects.val.length
  missing : p.missing = true → q.missing = true
  failed : ∀ i, Failed p i → Failed q i
  clean : Clean p → Clean q
  stopped : OuterFirst p → Stopped p → Stopped q
  harmless : NoDestination p.tasks → Harmless p → Harmless q

theorem Later.refl (p : Pending) : Later p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, id, fun _ => id, fun _ => id⟩
theorem Later.ordered {p q : Pending} (h : Later p q) (o : OuterFirst p) : OuterFirst q := by
  unfold OuterFirst at o ⊢; rw [h.outer, h.tasks]; exact o
theorem Later.trans {p q r : Pending} (a : Later p q) (b : Later q r) : Later p r :=
  ⟨b.tasks.trans a.tasks, b.rules.trans a.rules, b.predicates.trans a.predicates, b.errors.trans a.errors, b.subject.trans a.subject,
    b.revision.trans a.revision, b.batch.trans a.batch, b.outer.trans a.outer, b.partial.trans a.partial, b.invalid.trans a.invalid,
    b.kind.trans a.kind, b.allow.trans a.allow, b.slots.trans a.slots, b.proposals.trans a.proposals, fun h => b.missing (a.missing h), fun i h => b.failed i (a.failed i h),
    fun h => b.clean (a.clean h), fun o h => b.stopped (a.ordered o) (a.stopped o h), fun n h => b.harmless (a.tasks.symm ▸ n) (a.harmless n h)⟩

theorem Later.cursor (p : Pending) (i : Std.Usize) : Later p {p with cursor := i} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, id, fun _ => id, fun _ => id⟩

theorem set_failed {p : Pending} {i : Std.Usize} {st : server.Status} {j : Nat} (h : Failed p j) :
    ∃ s, (p.statuses.set i (some st)).val[j]? = some (some s) := by
  obtain ⟨s, at_⟩ := h
  rw [Slice.set_val]
  by_cases e : i.val = j
  · subst e; exact ⟨st, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1⟩
  · exact ⟨s, by rw [List.getElem?_set_ne e]; exact at_⟩

theorem set_open {p : Pending} {i : Std.Usize} {st : server.Status} {j : Nat} (h : (p.statuses.set i (some st)).val[j]? = some none) :
    i.val ≠ j ∧ p.statuses.val[j]? = some none := by
  rw [Slice.set_val] at h
  by_cases e : i.val = j
  · subst e
    have lt := (List.getElem?_eq_some_iff.mp h).1
    rw [List.length_set] at lt
    rw [List.getElem?_set_self lt] at h
    cases h
  · exact ⟨e, by rw [List.getElem?_set_ne e] at h; exact h⟩

theorem Later.finding (p : Pending) (i : Std.Usize) (s : server.Status) : Later p (WithFinding p i s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [WithFinding], rfl, id, fun _ => set_failed,
    fun c j h => c j (set_open h).2, fun _ => id, fun _ => id⟩
theorem Later.ordered_finding (p : Pending) (i o : Std.Usize) (s : server.Status) : Later p (WithOrderedFinding p i o s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [WithOrderedFinding, WithFinding], rfl, id, fun _ => set_failed,
    fun c j h => by
      change (p.failed_at.set i o).val[j]? = _
      rw [Slice.set_val, List.getElem?_set_ne (set_open h).1]; exact c j (set_open h).2, fun _ => id, fun _ => id⟩
theorem Later.effect (p : Pending) (i : Std.Usize) (e : server.Effect) (quiet : NoDestination p.tasks → Quiet e) : Later p (WithEffect p i e) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [WithEffect], id, fun _ => id, id, fun _ => id, fun n h x m => by
    change x ∈ (p.effects.set i e).val at m
    rw [Slice.set_val] at m
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact h x m
    · exact quiet n⟩
theorem Later.absent (p : Pending) : Later p {p with missing := true} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => id, id, fun _ => id, fun _ => id⟩
theorem Later.stop (p : Pending) : Later p {p with refuse_after := some p.outer} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, id, fun o _ => ⟨p.outer, rfl, o⟩, fun _ => id⟩
theorem Later.parents (p : Pending) (names) : Later p {p with parents := some names} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, id, fun _ => id, fun _ => id⟩
theorem Later.selected (p : Pending) (names) : Later p {p with selected := names} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, id, fun _ => id, fun _ => id⟩

/-! ## One piece of evidence -/

theorem denied {p n s hidden q} (h : DenyingNeed p n s hidden (.Ok (),q)) : Later p q := by
  unfold DenyingNeed at h
  cases item : n.item <;> rw [item] at h <;> dsimp only at h
  · cases h
  · rcases h with ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ | ⟨_, e⟩ <;> cases e
    · exact .ordered_finding ..
    · exact .refl p
    · exact .stop p

theorem exposed {p n q} (h : ExposesAbsence p n (.Ok (),q)) : Later p q := by
  unfold ExposesAbsence at h
  cases item : n.item <;> rw [item] at h <;> dsimp only at h <;> rcases h with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  · exact .effect _ _ _ fun _ => .inl rfl
  · exact .absent p
  · exact .refl p
  · exact .finding ..

theorem need_later {t row absent n p q} (h : ObservesNeed t row absent n p (.Ok (),q)) : Later p q := by
  rcases h with ⟨_, e⟩ | ⟨_, _, _, ⟨_, _, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩
  · cases e; exact .refl p
  · exact denied h
  · exact exposed h
  · exact denied h

/-- Each need of a row is looked at, in turn. -/
theorem needs_seen {t row absent n ns p q} (h : Walk (fun _ => ObservesNeed t row absent) n ns p (.Ok (),q)) :
    Later p q ∧ ∀ x ∈ ns, ∃ r r', Later p r ∧ Later r' q ∧ ObservesNeed t row absent x r (.Ok (),r') := by
  generalize eq : ((.Ok (),q) : ApplyResult) = out at h
  induction h with
  | nil => cases eq; exact ⟨.refl _, nofun⟩
  | @more i n x xs s u out at_ step _ ih =>
    obtain ⟨later, all⟩ := ih eq
    have first := need_later step
    refine ⟨first.trans later, fun y my => ?_⟩
    rcases List.mem_cons.mp my with rfl | my
    · exact ⟨s, u, .refl s, later, step⟩
    · obtain ⟨r, r', a, b, c⟩ := all y my; exact ⟨r, r', first.trans a, b, c⟩
  | stop => cases eq

theorem recorded {domain slots fs r out} (h : RecordsFailures domain slots fs (r,out)) :
    out.val.length = slots.val.length ∧ (∀ j : Nat, (∃ st, slots.val[j]? = some (some st)) → ∃ st, out.val[j]? = some (some st)) ∧
      ∀ j : Nat, out.val[j]? = some none → slots.val[j]? = some none := by
  generalize eq : ((r,out) : BatchUpdate) = o at h
  induction h with
  | nil => cases eq; exact ⟨rfl, fun _ h => h, fun _ h => h⟩
  | @accepted slots i s rest o free _ ih =>
    obtain ⟨len, keep, open_⟩ := ih eq
    refine ⟨len.trans (by simp), fun j ⟨st, at_⟩ => keep j ?_, fun j h => ?_⟩
    · rw [Slice.set_val]
      by_cases e : i.val = j
      · subst e; exact ⟨s, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1⟩
      · exact ⟨st, by rw [List.getElem?_set_ne e]; exact at_⟩
    · have was := open_ j h
      rw [Slice.set_val] at was
      by_cases e : i.val = j
      · subst e
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp free.1).1] at was; cases was
      · rwa [List.getElem?_set_ne e] at was
  | refused => cases eq; exact ⟨rfl, fun _ h => h, fun _ h => h⟩

theorem filtered {p valid visible rows update q} (h : FilterUpdate p valid visible rows update (.Ok (),q)) :
    ∃ names, SelectedRows valid visible rows names.val ∧ q = update names := by
  obtain ⟨r, f, e⟩ := h
  cases r with
  | Ok names => cases e; exact ⟨names, f, rfl⟩
  | Err _ => cases e

theorem applied {p t e q} (h : AppliesFor p t e (.Ok (),q)) (here : t ∈ p.tasks.val) : Later p q := by
  unfold AppliesFor at h
  cases work : t.work <;> cases e <;> simp only [work] at h
  case Read.Row d row =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases h with ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩ | ⟨_, h⟩
      · cases h; exact .refl p
      · cases h; exact .effect _ _ _ fun _ => .inl rfl
      · cases h; exact .absent p
      · exact (needs_seen h).1
    · cases h
  case HandlerPolicy.Policy | DeploymentPolicy.Policy =>
    rcases h with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩ <;> cases h; exact .refl p
  case Resolve.Matches key range rev rows =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · generalize rows.val = xs at h
      rcases xs with _ | ⟨row, _ | ⟨second, more⟩⟩ <;> unfold ResolvesMatches at h
      · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; exact .absent p
      · rcases h with ⟨_, ⟨_, ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩ <;> cases h
        · exact .effect _ _ _ fun _ => .inr ⟨_, rfl⟩
        · exact .refl p
      · obtain ⟨_, _, h⟩ := h; cases h
    · cases h
  case FilterParents.Parents =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨names, _, rfl⟩ := filtered h; exact .parents p names
    · cases h
  case FilterItems.Items =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨names, _, rfl⟩ := filtered h; exact .selected p names
    · cases h
  case Destination.Destination parent id ps item row =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · have placed {s} (h : InstallsDestination t p (item.getD FirstSlot) s (.Ok (),q)) : Later p q := by
        obtain ⟨_, result, _, _, h⟩ := h
        cases result with
        | none => cases h
        | some e => cases h; exact .effect _ _ _ fun none_ => (none_ t here _ _ _ _ work).elim
      cases present : row.row <;> rw [present] at h <;> dsimp only at h
      case Member =>
        obtain ⟨s, _, h⟩ := h
        unfold CollisionUpdate at h
        cases item with
        | none => cases h
        | some i => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; exact .finding ..
      all_goals exact placed h
    · cases h
  case PartialBatch.Batch =>
    rcases h with ⟨_, r, statuses, h, eq⟩ | ⟨_, h⟩
    · cases eq
      obtain ⟨len, keep, open_⟩ := recorded h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, len, rfl, id, keep, fun c j h => c j (open_ j h), fun _ => id, fun _ => id⟩
    · cases h
  all_goals cases h

/-! ## The whole history -/

/-- The task had its answer, or did not need one any more. -/
def Visited (p f : Pending) (E : List Evidence) (t : server.flow.Task) : Prop :=
  (∃ q, Later p q ∧ Later q f ∧ Skippable q t) ∨
    ∃ e ∈ E, ∃ q q', Later p q ∧ Later q' f ∧ AppliesFor q t e (.Ok (),q')

theorem Visited.after {p q f E E' t} (h : Visited q f E t) (l : Later p q) (sub : ∀ e ∈ E, e ∈ E') : Visited p f E' t := by
  rcases h with ⟨r, a, b, c⟩ | ⟨e, m, r, r', a, b, c⟩
  · exact .inl ⟨r, l.trans a, b, c⟩
  · exact .inr ⟨e, sub e m, r, r', l.trans a, b, c⟩

/-- The state a call was released from. -/
structure Final (f : Pending) (ready : Ready) : Prop where
  over : f.tasks.val.length ≤ f.cursor.val
  passed : Preflights f (.Ok ())
  gives : Releases f ready

theorem advanced {p ready} (h : Advances p (.Ok (.Ready ready))) (E : List Evidence) : ∃ f, Later p f ∧ Final f ready ∧
    ∀ (j : Nat) t, p.cursor.val ≤ j → p.tasks.val[j]? = some t → Visited p f E t := by
  obtain ⟨i, next, pre, over, gives⟩ := h
  refine ⟨_, .cursor p i, ⟨over, pre, gives⟩, fun j t from_ at_ => .inl ⟨p, .refl p, .cursor p i, ?_⟩⟩
  exact next.skipped j from_ (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 over) t at_

theorem through {p E reply rest} (h : Histories p E reply rest) {ready} (eq : reply = .Ok (.Ready ready)) : ∃ f, Later p f ∧ Final f ready ∧
    ∀ (j : Nat) t, p.cursor.val ≤ j → p.tasks.val[j]? = some t → Visited p f E t := by
  -- One piece of evidence answers the task at the cursor, and moves on.
  have turn {p q : Pending} {e : Evidence} {i : Std.Usize} {f E} (used : AppliesEvidence p e (.Ok (),q)) (inc : i.val = q.cursor.val + 1) (later : Later {q with cursor := i} f)
      (all : ∀ (j : Nat) t, i.val ≤ j → q.tasks.val[j]? = some t → Visited {q with cursor := i} f E t) : Later p f ∧
      ∀ (j : Nat) t, p.cursor.val ≤ j → p.tasks.val[j]? = some t → Visited p f (e :: E) t := by
    have frame := used.frame
    obtain ⟨t, at_, h⟩ := used
    have step := applied h (List.mem_of_getElem? at_)
    have moved := step.trans (.cursor q i)
    refine ⟨moved.trans later, fun j u from_ au => ?_⟩
    by_cases same : p.cursor.val = j
    · subst same; cases at_.symm.trans au
      exact .inr ⟨e, List.mem_cons_self, p, q, .refl p, (Later.cursor q i).trans later, h⟩
    · refine (all j u (by rw [inc, frame.cursor]; omega) (by rw [step.tasks]; exact au)).after moved fun _ m => List.mem_cons_of_mem _ m
  induction h with
  | waiting => cases eq
  | @released p e ready' tail used =>
    cases eq
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, adv⟩ := more
      obtain ⟨f, later, final, all⟩ := advanced adv tail
      exact ⟨f, (turn used inc later all).1, final, (turn used inc later all).2⟩
    · cases more
  | refused => cases eq
  | @advanced p e next tail reply remaining used _ ih =>
    obtain ⟨f, later, final, all⟩ := ih eq
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, k, cursor, _, _, rfl⟩ := more
      have on : Later {q with cursor := i} f := (Later.cursor {q with cursor := i} k).trans later
      have rest : ∀ (j : Nat) t, i.val ≤ j → q.tasks.val[j]? = some t → Visited {q with cursor := i} f tail t := fun j t from_ at_ => by
        by_cases lt : j < k.val
        · exact .inl ⟨_, .refl _, on, cursor.skipped j from_ lt t at_⟩
        · exact (all j t (Nat.le_of_not_lt lt) at_).after (.cursor {q with cursor := i} k) fun _ m => m
      exact ⟨f, (turn used inc on rest).1, final, (turn used inc on rest).2⟩
    · cases more

#print axioms through
end AuthzProof.Released
