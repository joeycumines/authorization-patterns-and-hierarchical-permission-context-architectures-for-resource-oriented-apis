module
public import AuthzProof.CallHistory
public import AuthzProof.ReleasedSchedule

/-! §4.3. **Every task is answered before a call is released.** Evidence only ever adds to what a call knows: a
    request that failed stays failed, a call that stopped stays stopped. So a released call had an answer for each
    task, or the request the task belongs to had already failed. -/

@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives Grants
open SchemaRules hiding Placed

/-- An effect that changes nothing. -/
def Quiet (e : server.Effect) : Prop := e = .NoChange ∨ ∃ n, e = .Read n
def Harmless (p : Pending) : Prop := ∀ e ∈ p.effects.val, Quiet e

/-- `q` is `p` some evidence later. -/
structure Later (p q : Pending) : Prop extends Firm p q where
  tasks : q.tasks = p.tasks
  rules : q.rules = p.rules
  predicates : q.predicates = p.predicates
  errors : q.errors = p.errors
  subject : q.subject = p.subject
  revision : q.revision = p.revision
  invalid : q.invalid = p.invalid
  kind : q.kind = p.kind
  allow : q.allow_missing = p.allow_missing
  missing : p.missing = true → q.missing = true
  harmless : NoDestination p.tasks → Harmless p → Harmless q

theorem Later.refl (p : Pending) : Later p p := ⟨.refl p, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id⟩
theorem Later.trans {p q r : Pending} (a : Later p q) (b : Later q r) : Later p r :=
  ⟨a.toFirm.trans b.toFirm, b.tasks.trans a.tasks, b.rules.trans a.rules, b.predicates.trans a.predicates, b.errors.trans a.errors, b.subject.trans a.subject,
    b.revision.trans a.revision, b.invalid.trans a.invalid, b.kind.trans a.kind, b.allow.trans a.allow, fun h => b.missing (a.missing h),
    fun n h => b.harmless (a.tasks.symm ▸ n) (a.harmless n h)⟩

/-- A step that touches no task, no verdict and nothing of the batch takes nothing back. -/
theorem Later.of_firm {p q : Pending} (f : Firm p q) (h : Judged p q) : Later p q := by
  have same := h.same
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> rw [same] <;> first | rfl | exact id

theorem Later.cursor (p : Pending) (i : Std.Usize) : Later p {p with cursor := i} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id⟩

theorem Later.finding (p : Pending) (i : Std.Usize) (s : server.Status) : Later p (WithFinding p i s) :=
  ⟨⟨rfl, rfl, rfl, by simp [WithFinding], rfl, rfl, Nat.le_refl _, fun _ => set_failed, fun _ => id, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl (by simp [WithFinding])⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id⟩
theorem Later.effect (p : Pending) (i : Std.Usize) (e : server.Effect) (quiet : NoDestination p.tasks → Quiet e) : Later p (WithEffect p i e) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, by simp [WithEffect], Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun n h x m => by
    change x ∈ (p.effects.set i e).val at m
    rw [Slice.set_val] at m
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact h x m
    · exact quiet n⟩
theorem Later.absent (p : Pending) : Later p {p with missing := true} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => id⟩
theorem Later.parents (p : Pending) (names) : Later p {p with parents := some names} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id⟩
theorem Later.selected (p : Pending) (names) : Later p {p with selected := names} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id⟩
theorem Later.alerted (p : Pending) (alerts) : Later p {p with alerts := alerts} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id⟩
theorem Later.explained (p item group order denial) : Later p (Explained p item group order denial) := .of_firm (explained_firm ..) (explained_judged ..)
theorem Later.refuse {p item} (cause : Caused p item) : Later p (RefuseNow p item) := .of_firm (refuse_firm cause) (refused_judged ..)

/-! ## One piece of evidence -/

/-- What an item says about the row it did not find. -/
theorem absent_failed {p : Pending} {i : Std.Usize} {q} (h : AbsentItem p i q) (lt : i.val < p.statuses.val.length) : Later p q ∧ Failed q i.val := by
  rcases h with ⟨⟨s, _, _, _, at_, _⟩, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨.refl _, s, Option.join_eq_some_iff.mp at_⟩
  · refine ⟨.finding _ _ _, Handler.absent p.domain, ?_⟩
    change (p.statuses.set i _).val[i.val]? = _
    rw [Slice.set_val]; exact List.getElem?_set_self lt

/-- **A lost row leaves nothing to release**, except where a delete may find nothing. -/
theorem lost {p item addressed q} (h : Loses p item addressed q) (at_ : Placed p item) (o : item ≠ none → OuterFirst p) :
    Later p q ∧ (Turned q item ∨ item = none ∧ (q.missing = true ∨ addressed = true ∧ p.kind = .Delete ∧ p.allow_missing = true ∧
      (NoDestination p.tasks → Harmless q))) := by
  rcases h with ⟨⟨_, c, first, _⟩, rfl⟩ | ⟨_, h⟩
  · have cause : Caused p item := by unfold Caused; rw [first]; nofun
    exact ⟨.refuse cause, .inl (refuse_turned cause at_ o)⟩
  cases item with
  | some i => have := absent_failed h (at_.status i rfl); exact ⟨this.1, .inl (.inl this.2)⟩
  | none =>
    rcases h with ⟨⟨own, delete, allow, one⟩, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨.effect _ _ _ fun _ => .inl rfl, .inr ⟨rfl, .inr ⟨own, delete, allow, fun _ e me => ?_⟩⟩⟩
      change e ∈ (p.effects.set FirstSlot _).val at me
      rw [Slice.set_val] at me
      obtain ⟨x, only⟩ := List.length_eq_one_iff.mp one
      rw [only] at me
      exact .inl (List.mem_singleton.mp me)
    · exact ⟨.absent p, .inr ⟨rfl, .inl rfl⟩⟩

/-- A requirement whose row was seen passed, or its call or request is refused, or the row was lost and the caller may know that. -/
theorem need_seen {row absent n p q} (h : ObservesNeed row absent n p q) (at_ : Placed p n.item) (o : n.item ≠ none → OuterFirst p) :
    Later p q ∧ (n.witness = true ∨ Passes p n.key row ∨ Turned q n.item ∨ n.item = none ∧ absent = true ∧ n.disclose = true ∧
      (q.missing = true ∨ n.addressed = true ∧ p.kind = .Delete ∧ p.allow_missing = true ∧ (NoDestination p.tasks → Harmless q))) := by
  have noted : Later p (Noted p n) := .explained ..
  rcases h with ⟨passes, rfl⟩ | ⟨_, ⟨⟨gone, tell, _⟩, ⟨only, rfl⟩ | ⟨_, h⟩⟩ | ⟨_, rfl⟩⟩
  · exact ⟨.refl _, .inr (.inl passes)⟩
  · exact ⟨.refl _, .inl only⟩
  · have first : Later p (if n.addressed = false ∧ n.group = INDEPENDENT then Noted p n else p) := by
      split
      · exact noted
      · exact .refl _
    unfold Absents at h
    generalize (if n.addressed = false ∧ n.group = INDEPENDENT then Noted p n else p) = r at first h
    obtain ⟨later, ends⟩ := lost h (first.placed at_) fun ne => first.ordered (o ne)
    refine ⟨first.trans later, .inr (.inr (ends.imp_right fun ⟨none_, rest⟩ => ⟨none_, gone, tell, rest.imp_right fun ⟨own, del, allow, quiet⟩ =>
      ⟨own, first.kind.symm.trans del, first.allow.symm.trans allow, fun no => quiet (by rw [first.tasks]; exact no)⟩⟩))⟩
  · unfold Denies
    split
    · exact ⟨noted, .inl ‹_›⟩
    · have := Released.denied at_ o n.group n.order n.denial
      exact ⟨noted.trans (.refuse (explained_caused at_ _ _ _)), .inr (.inr (.inl this.2))⟩

/-- Each need of a row is looked at, in turn. -/
theorem needs_seen {row absent n ns p q} (h : Through (fun _ => ObservesNeed row absent) n ns p q) (at_ : ∀ x ∈ ns, Placed p x.item)
    (o : ∀ x ∈ ns, x.item ≠ none → OuterFirst p) : Later p q ∧ ∀ x ∈ ns, ∃ r r', Later p r ∧ Later r' q ∧ ObservesNeed row absent x r r' := by
  induction h with
  | nil => exact ⟨.refl _, nofun⟩
  | cons _ step _ ih =>
    have first := (need_seen step (at_ _ List.mem_cons_self) (o _ List.mem_cons_self)).1
    obtain ⟨later, all⟩ := ih (fun x mx => first.placed (at_ x (List.mem_cons_of_mem _ mx))) fun x mx ne => first.ordered (o x (List.mem_cons_of_mem _ mx) ne)
    refine ⟨first.trans later, fun y my => ?_⟩
    rcases List.mem_cons.mp my with rfl | my
    · exact ⟨_, _, .refl _, later, step⟩
    · obtain ⟨r, r', a, b, c⟩ := all y my; exact ⟨r, r', first.trans a, b, c⟩

theorem unplaced (p : Pending) : Placed p none := ⟨nofun, nofun⟩

/-- A row that was read answers each requirement that waited for it. -/
theorem row_seen {t row p q} (h : ObservesRow t row p q) (sound : ∀ x ∈ t.needs.val, Sound p t x) :
    Later p q ∧ ∀ x ∈ t.needs.val, ∃ r r', Later p r ∧ Later r' q ∧ ObservesNeed row (AbsentRow row) x r r' := by
  obtain ⟨seen, walk, last⟩ := h
  obtain ⟨later, all⟩ := needs_seen walk (fun x mx => (sound x mx).place) fun x mx => (sound x mx).outer
  have rest : Later seen q := by
    rcases last with ⟨_, h⟩ | ⟨_, rfl⟩
    · exact (lost h (unplaced _) nofun).1
    · exact .refl _
  exact ⟨later.trans rest, fun x mx => by obtain ⟨r, r', a, b, c⟩ := all x mx; exact ⟨r, r', a, b.trans rest, c⟩⟩

theorem shared_later (item p ns) : Later p (SharedDenials item p ns) := by
  unfold SharedDenials
  induction ns generalizing p with
  | nil => exact .refl p
  | cons n ns ih =>
    refine .trans ?_ (ih _)
    dsimp only
    split
    · exact .explained ..
    · exact .refl p

theorem explains_later {item n p q} (h : ExplainsShared item n p q) : Later p q := by
  obtain ⟨i, _, rfl⟩ := h
  split
  · exact shared_later ..
  · exact .refl p

/-- **A search for one resource found it and it passed**, or the call or request is refused, or nothing was found and the caller may know that. -/
theorem searched {t : server.flow.Task} {p key range rows q n ns} (h : ResolvesMatches t p key range rows (.Ok (),q)) (only : t.needs.val = n :: ns)
    (work : t.work = .Resolve key range) (sound : Sound p t n) : Later p q ∧
    ((∃ row, rows = [row] ∧ ParentCandidate p range row ∧ Passes p key row) ∨ Turned q n.item ∨ n.item = none ∧ rows = [] ∧ n.disclose = true ∧
      (q.missing = true ∨ n.addressed = true ∧ p.kind = .Delete ∧ p.allow_missing = true ∧ (NoDestination p.tasks → Harmless q))) := by
  obtain ⟨at_, o, excuse⟩ := sound
  have refuse {r} (first : Later p r) (group order denial) : Later p (RefuseNow (Explained r n.item group order denial) n.item) ∧
      Turned (RefuseNow (Explained r n.item group order denial) n.item) n.item := by
    have := Released.denied (first.placed at_) (fun ne => first.ordered (o ne)) group order denial
    exact ⟨first.trans ((Later.explained ..).trans (.refuse (explained_caused (first.placed at_) _ _ _))), this.2⟩
  unfold ResolvesMatches at h
  rw [only] at h
  match rows, h with
  | [], ⟨r, h, eq⟩ =>
    cases eq
    have first : Later p (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial) := by
      split
      · exact .refl _
      · exact .explained ..
    rcases h with ⟨tell, h⟩ | ⟨shy, rfl⟩
    · generalize (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial) = r at first h
      obtain ⟨later, ends⟩ := lost h (first.placed at_) fun ne => first.ordered (o ne)
      exact ⟨first.trans later, .inr (ends.imp_right fun ⟨none_, rest⟩ => ⟨none_, rfl, tell, rest.imp_right fun ⟨own, del, allow, quiet⟩ =>
        ⟨own, first.kind.symm.trans del, first.allow.symm.trans allow, fun no => quiet (by rw [first.tasks]; exact no)⟩⟩)⟩
    · have cause : Caused (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial) n.item := by
        cases own : n.addressed with
        | true => rw [ite_eq_left rfl]; exact excuse ⟨_, _, work⟩ own (Bool.eq_false_iff.mpr shy)
        | false => rw [ite_eq_right Bool.false_ne_true]; exact explained_caused at_ _ _ _
      exact ⟨first.trans (.refuse cause), .inr (.inl (refuse_turned cause (first.placed at_) fun ne => first.ordered (o ne)))⟩
  | [row], h =>
    rcases h with ⟨fits, r, first, h⟩ | ⟨_, bad⟩
    case inr => cases bad
    have first : Later p r := by
      split at first
      · exact explains_later first
      · exact first ▸ .refl _
    rcases h with ⟨passes, h⟩ | ⟨_, eq⟩
    · refine ⟨?_, .inl ⟨row, rfl, fits row List.mem_cons_self, passes⟩⟩
      rcases h with ⟨_, ⟨_, eq⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩ <;> cases eq
      · exact first.trans (.effect _ _ _ fun _ => .inr ⟨_, rfl⟩)
      · exact first
    · cases eq
      have := refuse first (if n.addressed then MATCHED else INDEPENDENT) n.order n.denial
      exact ⟨this.1, .inr (.inl this.2)⟩
  | _ :: _ :: _, h =>
    rcases h with ⟨_, r, ⟨alerts, _, h⟩, eq⟩ | ⟨_, bad⟩
    case inr => cases bad
    cases eq
    have start : Later p {p with alerts} := .alerted p alerts
    split at h
    · obtain ⟨r, seen, rfl⟩ := h
      have := refuse (start.trans (seen.rel Later.refl .trans explains_later)) MATCHED FirstSlot t.denial
      exact ⟨this.1, .inr (.inl this.2)⟩
    · subst h
      have := refuse start INDEPENDENT n.order n.denial
      exact ⟨this.1, .inr (.inl this.2)⟩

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

theorem applied {p t e q} (h : AppliesFor p t e (.Ok (),q)) (here : t ∈ p.tasks.val) (reasoned : Reasoned p) : Later p q := by
  unfold AppliesFor at h
  cases work : t.work <;> cases e <;> simp only [work] at h
  case Read.Row d row =>
    rcases h with ⟨_, r, h, eq⟩ | ⟨_, h⟩
    · cases eq; exact (row_seen h (reasoned.2 t here)).1
    · cases h
  case HandlerPolicy.Policy | DeploymentPolicy.Policy =>
    rcases h with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩ <;> cases h; exact .refl p
  case Resolve.Matches key range rev rows =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases needs : t.needs.val with
      | nil => unfold ResolvesMatches at h; rw [needs] at h; cases h
      | cons n ns => exact (searched h needs work (reasoned.2 t here n (by rw [needs]; exact List.mem_cons_self))).1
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
      exact ⟨⟨rfl, rfl, rfl, len, rfl, rfl, Nat.le_refl _, keep, fun _ => id, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl len⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id⟩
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

theorem through {p E reply rest} (h : Histories p E reply rest) (reasoned : Reasoned p) {ready} (eq : reply = .Ok (.Ready ready)) : ∃ f, Later p f ∧ Final f ready ∧
    ∀ (j : Nat) t, p.cursor.val ≤ j → p.tasks.val[j]? = some t → Visited p f E t := by
  -- One piece of evidence answers the task at the cursor, and moves on.
  have turn {p q : Pending} (reasoned : Reasoned p) {e : Evidence} {i : Std.Usize} {f E} (used : AppliesEvidence p e (.Ok (),q)) (inc : i.val = q.cursor.val + 1) (later : Later {q with cursor := i} f)
      (all : ∀ (j : Nat) t, i.val ≤ j → q.tasks.val[j]? = some t → Visited {q with cursor := i} f E t) : Later p f ∧
      ∀ (j : Nat) t, p.cursor.val ≤ j → p.tasks.val[j]? = some t → Visited p f (e :: E) t := by
    have frame := used.answered
    obtain ⟨t, at_, h⟩ := used
    have step := applied h (List.mem_of_getElem? at_) reasoned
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
      exact ⟨f, (turn reasoned used inc later all).1, final, (turn reasoned used inc later all).2⟩
    · cases more
  | refused => cases eq
  | @advanced p e next tail reply remaining used _ ih =>
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, k, cursor, _, _, rfl⟩ := more
      obtain ⟨f, later, final, all⟩ := ih (by
        obtain ⟨t, at_, h⟩ := used
        exact ((applied h (List.mem_of_getElem? at_) reasoned).sound reasoned).moved rfl rfl rfl rfl rfl) eq
      have on : Later {q with cursor := i} f := (Later.cursor {q with cursor := i} k).trans later
      have rest : ∀ (j : Nat) t, i.val ≤ j → q.tasks.val[j]? = some t → Visited {q with cursor := i} f tail t := fun j t from_ at_ => by
        by_cases lt : j < k.val
        · exact .inl ⟨_, .refl _, on, cursor.skipped j from_ lt t at_⟩
        · exact (all j t (Nat.le_of_not_lt lt) at_).after (.cursor {q with cursor := i} k) fun _ m => m
      exact ⟨f, (turn reasoned used inc on rest).1, final, (turn reasoned used inc on rest).2⟩
    · cases more

#print axioms through
end AuthzProof.Released
