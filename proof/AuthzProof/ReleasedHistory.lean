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

/-- Only a batch with partial results is left to its handler. -/
def Handled (p : Pending) : Prop := p.partial = false → ∀ t ∈ p.tasks.val, t.work ≠ .PartialBatch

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
  spares : Handled p → Spares p q

theorem Later.refl (p : Pending) : Later p p := ⟨.refl p, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, fun _ => .refl p⟩
theorem Later.trans {p q r : Pending} (a : Later p q) (b : Later q r) : Later p r :=
  ⟨a.toFirm.trans b.toFirm, b.tasks.trans a.tasks, b.rules.trans a.rules, b.predicates.trans a.predicates, b.errors.trans a.errors, b.subject.trans a.subject,
    b.revision.trans a.revision, b.invalid.trans a.invalid, b.kind.trans a.kind, b.allow.trans a.allow, fun h => b.missing (a.missing h),
    fun n h => b.harmless (a.tasks.symm ▸ n) (a.harmless n h),
    fun h => (a.spares h).trans (b.spares fun m => by rw [a.tasks]; exact h (a.mode.symm.trans m))⟩

/-- A step that touches no task, no verdict and nothing of the batch takes nothing back. -/
theorem Later.of_firm {p q : Pending} (f : Firm p q) (s : Spares p q) (h : Judged p q) : Later p q := by
  have same := h.same
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun _ => s⟩ <;> rw [same] <;> first | rfl | exact id

theorem Later.cursor (p : Pending) (i : Std.Usize) : Later p {p with cursor := i} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun _ => id, id, fun h => h.moved rfl rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, fun _ => .same rfl rfl rfl⟩

theorem Later.finding (p : Pending) (i : Std.Usize) (s : server.Status) (plain : p.partial = false → Review (some s)) : Later p (WithFinding p i s) :=
  ⟨failed_firm p i s,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, fun _ => .set i s plain⟩
theorem Later.effect (p : Pending) (i : Std.Usize) (e : server.Effect) (quiet : NoDestination p.tasks → Quiet e) : Later p (WithEffect p i e) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, by simp [WithEffect], Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun _ => id, id, fun h => h.moved rfl rfl rfl rfl rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun n h x m => by
    change x ∈ (p.effects.set i e).val at m
    rw [Slice.set_val] at m
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact h x m
    · exact quiet n, fun _ => .same rfl rfl rfl⟩
theorem Later.absent (p : Pending) : Later p {p with missing := true} :=
  ⟨gone_firm p, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => id, fun _ => .same rfl rfl rfl⟩
theorem Later.parents (p : Pending) (names) : Later p {p with parents := some names} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun _ => id, id, fun h => h.moved rfl rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, fun _ => .same rfl rfl rfl⟩
theorem Later.selected (p : Pending) (names) : Later p {p with selected := names} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun _ => id, id, fun h => h.moved rfl rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, fun _ => .same rfl rfl rfl⟩
theorem Later.alerted (p : Pending) (alerts) : Later p {p with alerts := alerts} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun _ => id, id, fun h => h.moved rfl rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, fun _ => .same rfl rfl rfl⟩
theorem Later.explained (p item group order denial) : Later p (Explained p item group order denial) := .of_firm (explained_firm ..) (explained_spares ..) (explained_judged ..)
theorem Later.refuse {p item} (cause : Caused p item) : Later p (RefuseNow p item) := .of_firm (refuse_firm cause) (refused_spares ..) (refused_judged ..)

theorem Later.missed (p item) : Later p (MissNow p item) := .of_firm (missed_firm ..) (decided_spares ..) (decided_judged ..)
theorem Later.concealed {p item} (cause : Caused p item) : Later p (ConcealNow p item) := .of_firm (concealed_firm cause) (decided_spares ..) (decided_judged ..)

/-! ## One piece of evidence -/

/-- What a step that did not find a row leaves: the request it was for has failed, or the call reports the absence, or a delete may find nothing. -/
def Lost (p q : Pending) (item : Option Std.Usize) (addressed : Bool) : Prop :=
  (∃ i, item = some i ∧ Failed q i.val) ∨
    item = none ∧ q.verdict.absent = true ∧ (q.missing = true ∨ addressed = true ∧ p.kind = .Delete ∧ p.allow_missing = true ∧
      (NoDestination p.tasks → p.effects.val.length ≤ 1 → Harmless q))

theorem Lost.from {p r q item own} (h : Lost r q item own) (l : Later p r) : Lost p q item own :=
  h.imp_right (.imp_right (.imp_right (.imp_right fun ⟨own, del, allow, quiet⟩ =>
    ⟨own, l.kind.symm.trans del, l.allow.symm.trans allow, fun no few => quiet (by rw [l.tasks]; exact no) (by rw [l.proposals]; exact few)⟩)))

/-- What an item says about the row it did not find. -/
theorem absent_later {p : Pending} {i : Std.Usize} {q} (h : AbsentItem p i q) (lt : i.val < p.statuses.val.length) : Later p q ∧ Failed q i.val := by
  refine ⟨?_, absent_failed h lt⟩
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact .refl _
  · exact .finding _ _ _ fun _ => .inr rfl

/-- A row that is missing takes nothing back. -/
theorem lacked {p item addressed q} (h : Lacks p item addressed q) (at_ : Placed p item) : Later p q ∧ Lost p q item addressed := by
  have first : Later p (MissNow p item) := .missed ..
  suffices rest : Later (MissNow p item) q ∧ Lost (MissNow p item) q item addressed from ⟨first.trans rest.1, rest.2.from first⟩
  replace at_ := first.placed at_
  have gone : item = none → (MissNow p item).verdict.absent = true := fun e => by subst e; exact missed_absent p
  unfold Lacks at h
  generalize MissNow p item = p at h at_ gone
  cases item with
  | some i => have := absent_later h (at_.status i rfl); exact ⟨this.1, .inl ⟨i, rfl, this.2⟩⟩
  | none =>
    rcases h with ⟨⟨own, delete, allow⟩, rfl⟩ | ⟨_, rfl⟩
    · suffices still : Later p (Spared p) ∧ (p.effects.val.length ≤ 1 → Harmless (Spared p)) from
        ⟨still.1, .inr ⟨rfl, (still.1.astray True ⟨gone rfl, .inr trivial⟩).1, .inr ⟨own, delete, allow, fun _ => still.2⟩⟩⟩
      unfold Spared
      split
      · rename_i one
        refine ⟨.effect _ _ _ fun _ => .inl rfl, fun _ e me => ?_⟩
        change e ∈ (p.effects.set FirstSlot _).val at me
        rw [Slice.set_val] at me
        obtain ⟨x, only⟩ := List.length_eq_one_iff.mp one
        rw [only] at me
        exact .inl (List.mem_singleton.mp me)
      · refine ⟨.refl _, fun few e me => ?_⟩
        rw [List.eq_nil_of_length_eq_zero (by omega : p.effects.val.length = 0)] at me; cases me
    · exact ⟨.absent p, .inr ⟨rfl, gone rfl, .inl rfl⟩⟩

/-- **A lost row leaves nothing to release**, except where a delete may find nothing. -/
theorem lost {p item addressed q} (h : Loses p item addressed q) (at_ : Placed p item) (o : item ≠ none → OuterFirst p) :
    Later p q ∧ (Turned q item ∨ Lost p q item addressed) := by
  rcases h with ⟨⟨_, c, first, _⟩, rfl⟩ | ⟨_, h⟩
  · have cause : Caused p item := by unfold Caused; rw [first]; nofun
    exact ⟨.refuse cause, .inl (refuse_turned cause at_ o)⟩
  · exact (lacked h at_).imp_right .inr

/-- A requirement whose row was seen passed, or its call or request is refused, or the row was lost. The caller may know that, or the name counts as unknown. -/
theorem need_seen {row absent n p q} (h : ObservesNeed row absent n p q) (at_ : Placed p n.item) (o : n.item ≠ none → OuterFirst p) :
    Later p q ∧ (n.role = .Witness ∨ Passes p n.key row ∨ Turned q n.item ∨ (n.role = .Hidden ∨ absent = true ∧ n.disclose = true) ∧ Lost p q n.item n.addressed) := by
  have noted : Later p (Noted p n) := .explained ..
  have kept : Later p (Kept p n) := by
    unfold Kept; split
    · exact noted
    · exact .refl _
  rcases h with ⟨passes, rfl⟩ | ⟨_, ⟨veiled, h⟩ | ⟨_, ⟨⟨gone, tell, _⟩, h⟩ | ⟨_, rfl⟩⟩⟩
  · exact ⟨.refl _, .inr (.inl passes)⟩
  · obtain ⟨later, ends⟩ := lost h at_ o
    exact ⟨later, .inr (.inr (ends.imp_right (⟨.inl veiled, ·⟩)))⟩
  · rcases h with ⟨only, rfl⟩ | ⟨_, h⟩
    · exact ⟨kept, .inl only⟩
    obtain ⟨later, ends⟩ := lost h (kept.placed at_) fun ne => kept.ordered (o ne)
    exact ⟨kept.trans later, .inr (.inr (ends.imp_right fun lost => ⟨.inr ⟨gone, tell⟩, lost.from kept⟩))⟩
  · unfold Denies
    split
    · exact ⟨noted.trans (.concealed (explained_caused at_ _ _ _)), .inl ‹_›⟩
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
    · exact (lacked h (unplaced _)).1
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

theorem filled {t p n q} (h : Fills t p n (.Ok (),q)) : Later p q := by
  rcases h with ⟨_, ⟨_, eq⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩ <;> cases eq
  · exact .effect _ _ _ fun _ => .inr ⟨_, rfl⟩
  · exact .refl _

/-- **A search for one resource found it and it passed**, or the call or request is refused, or nothing was found. The caller may know that, or the
    name counts as unknown. -/
theorem searched {t : server.flow.Task} {p key range rows q n ns} (h : ResolvesMatches t p key range rows (.Ok (),q)) (only : t.needs.val = n :: ns)
    (work : t.work = .Resolve key range) (sound : Sound p t n) : Later p q ∧
    ((∃ row, rows = [row] ∧ ParentCandidate p range row ∧ Passes p key row) ∨ Turned q n.item ∨
      (n.role = .Hidden ∨ rows = [] ∧ n.disclose = true) ∧ Lost p q n.item n.addressed) := by
  obtain ⟨at_, o, excuse⟩ := sound
  have refuse {r} (first : Later p r) (group order denial) : Later p (RefuseNow (Explained r n.item group order denial) n.item) ∧
      Turned (RefuseNow (Explained r n.item group order denial) n.item) n.item := by
    have := Released.denied (first.placed at_) (fun ne => first.ordered (o ne)) group order denial
    exact ⟨first.trans ((Later.explained ..).trans (.refuse (explained_caused (first.placed at_) _ _ _))), this.2⟩
  unfold ResolvesMatches at h
  rw [only] at h
  rcases h with ⟨veiled, h⟩ | ⟨open_, h⟩
  · rcases h with ⟨fits, h⟩ | ⟨_, bad⟩
    case inr => cases bad
    have away {r} (first : Later p r) {q} (h : Loses r n.item n.addressed q) : Later p q ∧ (Turned q n.item ∨ (n.role = .Hidden ∨ rows = [] ∧ n.disclose = true) ∧ Lost p q n.item n.addressed) := by
      obtain ⟨later, ends⟩ := lost h (first.placed at_) fun ne => first.ordered (o ne)
      exact ⟨first.trans later, ends.imp_right fun lost => ⟨.inl veiled, lost.from first⟩⟩
    match rows, h with
    | [], ⟨_, h, eq⟩ => cases eq; exact (away (.refl p) h).imp_right .inr
    | [row], .inl ⟨passes, h⟩ => exact ⟨filled h, .inl ⟨row, rfl, fits row List.mem_cons_self, passes⟩⟩
    | [_], .inr ⟨_, _, h, eq⟩ => cases eq; exact (away (.refl p) h).imp_right .inr
    | _ :: _ :: _, ⟨alerts, _, _, h, eq⟩ => cases eq; exact (away (.alerted p alerts) h).imp_right .inr
  unfold KnownMatches at h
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
      exact ⟨first.trans later, .inr (ends.imp_right fun lost => ⟨.inr ⟨rfl, tell⟩, lost.from first⟩)⟩
    · have cause : Caused (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial) n.item := by
        cases own : n.addressed with
        | true => rw [ite_eq_left rfl]; exact excuse ⟨_, _, work⟩ open_ own (Bool.eq_false_iff.mpr shy)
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
    · exact ⟨first.trans (filled h), .inl ⟨row, rfl, fits row List.mem_cons_self, passes⟩⟩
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
    · cases eq; exact (row_seen h (reasoned.needs t here)).1
    · cases h
  case HandlerPolicy.Policy | DeploymentPolicy.Policy =>
    rcases h with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩ <;> cases h; exact .refl p
  case Resolve.Matches key range rev rows =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases needs : t.needs.val with
      | nil => unfold ResolvesMatches at h; rw [needs] at h; cases h
      | cons n ns => exact (searched h needs work (reasoned.needs t here n (by rw [needs]; exact List.mem_cons_self))).1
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
        | some i => rcases h with ⟨mode, h⟩ | ⟨_, h⟩ <;> cases h; exact .finding _ _ _ fun no => Bool.noConfusion (mode.symm.trans no)
      all_goals exact placed h
    · cases h
  case PartialBatch.Batch =>
    rcases h with ⟨_, r, statuses, h, eq⟩ | ⟨_, h⟩
    · cases eq
      obtain ⟨len, keep, open_⟩ := recorded h
      exact ⟨⟨rfl, rfl, rfl, len, rfl, rfl, Nat.le_refl _, keep, fun _ => id, id, fun _ => id, fun _ => id, id, fun h => h.moved rfl rfl rfl rfl len⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => id, fun h => ⟨rfl, fun m => (h m t here work).elim, fun m => (h m t here work).elim⟩⟩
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

/-- Nothing is reported yet, and the task at the cursor needs its answer. -/
def Waits (p : Pending) : Prop := Preflights p (.Ok ()) ∧ ∃ t, p.tasks.val[p.cursor.val]? = some t ∧ ¬ Skippable p t

/-- How a call stands after its evidence, in its last state `f`: released, waiting, or answered with an error. The error is one that the call reports
    once it has moved on as far as it can, or one that an answer brings. `waits` says that the call was waiting before. -/
def Ends (waits : Prop) (f : Pending) : Reply → Prop
  | .Ok (.Ready ready) => Final f ready
  | .Ok (.Pending next) => f = next ∧ (waits → Waits f)
  | .Err st =>
    (∃ s, Preflights f (.Err s) ∧ st = {s with alerts := f.alerts} ∧ (f.tasks.val.length ≤ f.cursor.val ∨ ∃ t, f.tasks.val[f.cursor.val]? = some t ∧ ¬ Skippable f t)) ∨
      (waits → Waits f) ∧ ∃ t e s q, f.tasks.val[f.cursor.val]? = some t ∧ AppliesFor f t e (.Err s,q) ∧ st = {s with alerts := q.alerts}

theorem Ends.mono {w w' : Prop} {f reply} (h : Ends w f reply) (sub : w' → w) : Ends w' f reply := by
  match reply, h with
  | .Ok (.Ready _), h => exact h
  | .Ok (.Pending _), h => exact ⟨h.1, h.2 ∘ sub⟩
  | .Err _, h => exact h.imp_right fun ⟨w, h⟩ => ⟨w ∘ sub, h⟩

theorem advanced {p reply} (h : Advances p reply) (E : List Evidence) : ∃ i : Std.Usize, Ends True {p with cursor := i} reply ∧
    ∀ (j : Nat) t, p.cursor.val ≤ j → j < i.val → p.tasks.val[j]? = some t → Visited p {p with cursor := i} E t := by
  obtain ⟨i, next, ends⟩ := h
  have stop : p.tasks.val.length ≤ i.val ∨ ∃ t, p.tasks.val[i.val]? = some t ∧ ¬ Skippable p t := next.stop.symm.imp_left (by omega)
  refine ⟨i, ?_, fun j t from_ lt at_ => .inl ⟨p, .refl p, .cursor p i, next.skipped j from_ lt t at_⟩⟩
  match reply, ends with
  | .Ok (.Ready _), ⟨pre, over, gives⟩ => exact ⟨over, pre, gives⟩
  | .Ok (.Pending _), ⟨pre, lt, eq⟩ => exact ⟨eq.symm, fun _ => ⟨pre, stop.resolve_left (Nat.not_le_of_lt lt)⟩⟩
  | .Err _, ⟨s, pre, eq⟩ => exact .inl ⟨s, pre, eq, stop⟩

/-- **Whatever a call answers in the end, each task that it moved past had its answer or needed none.** What no answer changes still holds. -/
theorem walked {I : Pending → Prop} (keep : ∀ {p t e q}, t ∈ p.tasks.val → AppliesFor p t e (.Ok (),q) → I p → I q) (move : ∀ {p} (i : Std.Usize), I p → I {p with cursor := i})
    {p E reply rest} (h : Histories p E reply rest) (reasoned : Reasoned p) (inv : I p) : ∃ f, Later p f ∧ Ends (Waits p) f reply ∧ I f ∧
      ∀ (j : Nat) t, p.cursor.val ≤ j → j < f.cursor.val → p.tasks.val[j]? = some t → Visited p f E t := by
  -- One piece of evidence answers the task at the cursor, and the call moves on.
  have turn {p q : Pending} (reasoned : Reasoned p) (inv : I p) {e : Evidence} {i : Std.Usize} {next E} (used : AppliesEvidence p e (.Ok (),q)) (inc : i.val = q.cursor.val + 1)
      (adv : Advances {q with cursor := i} next) : ∃ k : Std.Usize, Later p {q with cursor := k} ∧ Ends True {q with cursor := k} next ∧ I {q with cursor := k} ∧
        ∀ (j : Nat) t, p.cursor.val ≤ j → j < k.val → p.tasks.val[j]? = some t → Visited p {q with cursor := k} (e :: E) t := by
    have frame := used.answered
    obtain ⟨t, at_, h⟩ := used
    have step := applied h (List.mem_of_getElem? at_) reasoned
    obtain ⟨k, ends, all⟩ := advanced adv E
    refine ⟨k, step.trans (.cursor q k), ends, move k (keep (List.mem_of_getElem? at_) h inv), fun j u from_ lt au => ?_⟩
    by_cases same : p.cursor.val = j
    · subst same; cases at_.symm.trans au
      exact .inr ⟨e, List.mem_cons_self, p, q, .refl p, .cursor q k, h⟩
    · refine (all j u ?_ lt (by change q.tasks.val[j]? = _; rw [step.tasks]; exact au)).after (step.trans (.cursor q i)) fun _ m => List.mem_cons_of_mem _ m
      change i.val ≤ j
      rw [inc, frame.cursor]; omega
  induction h with
  | waiting => exact ⟨_, .refl _, ⟨rfl, id⟩, inv, fun j t from_ lt => absurd lt (Nat.not_lt.mpr from_)⟩
  | @released p e ready tail used =>
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, adv⟩ := more
      obtain ⟨k, later, ends, inv, all⟩ := turn (E := tail) reasoned inv used inc adv
      exact ⟨_, later, ends, inv, all⟩
    · cases more
  | @refused p e st tail used =>
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, adv⟩ := more
      obtain ⟨k, later, ends, inv, all⟩ := turn (E := tail) reasoned inv used inc adv
      exact ⟨_, later, ends.mono fun _ => trivial, inv, all⟩
    · cases more
      obtain ⟨t, at_, h⟩ := used
      exact ⟨p, .refl p, .inr ⟨id, t, e, _, q, at_, h, rfl⟩, inv, fun j t from_ lt => absurd lt (Nat.not_lt.mpr from_)⟩
  | @advanced p e next tail reply remaining used _ ih =>
    obtain ⟨⟨_ | _, q⟩, used, more⟩ := used
    · obtain ⟨i, inc, adv⟩ := more
      obtain ⟨k, first, ⟨rfl, waits⟩, inv, seen⟩ := turn (E := tail) reasoned inv used inc adv
      obtain ⟨f, later, ends, inv, all⟩ := ih (first.sound reasoned) inv
      refine ⟨f, first.trans later, ends.mono fun _ => waits trivial, inv, fun j t from_ lt at_ => ?_⟩
      by_cases below : j < k.val
      · rcases seen j t from_ below at_ with ⟨r, a, b, c⟩ | ⟨x, m, r, r', a, b, c⟩
        · exact .inl ⟨r, a, b.trans later, c⟩
        · exact .inr ⟨x, m, r, r', a, b.trans later, c⟩
      · exact (all j t (Nat.le_of_not_lt below) lt (by rw [first.tasks]; exact at_)).after first fun _ m => List.mem_cons_of_mem _ m
    · cases more

theorem through {p E ready rest} (h : Histories p E (.Ok (.Ready ready)) rest) (reasoned : Reasoned p) : ∃ f, Later p f ∧ Final f ready ∧
    ∀ (j : Nat) t, p.cursor.val ≤ j → p.tasks.val[j]? = some t → Visited p f E t := by
  obtain ⟨f, later, final, _, all⟩ := walked (I := fun _ => True) (fun _ _ => id) (fun _ => id) h reasoned trivial
  refine ⟨f, later, final, fun j t from_ at_ => all j t from_ (Nat.lt_of_lt_of_le ?_ final.over) at_⟩
  rw [later.tasks]; exact (List.getElem?_eq_some_iff.mp at_).1

#print axioms through
end AuthzProof.Released
