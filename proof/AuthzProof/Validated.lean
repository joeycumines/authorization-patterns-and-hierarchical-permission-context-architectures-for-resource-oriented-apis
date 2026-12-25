module
public import AuthzProof.Released

/-! §4.3. **No finding is revealed before every permission.** A caller learns that a request is malformed, that a resource is missing or taken, or that a
    batch failed, only once every question about permission is answered and none of the answers refuses the call. -/

@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives Grants
open SchemaRules hiding Placed

/-- An error that comes with the answer to a question about permission is the server's own fault. -/
theorem asked_error {p t e s q} (h : AppliesFor p t e (.Err s,q)) (asking : Asking t) : ∃ domain, s = Handler.unavailable domain := by
  have fault {domain} (e : s = Handler.unavailable domain) : ∃ domain, s = Handler.unavailable domain := ⟨_, e⟩
  unfold AppliesFor at h
  unfold Asking at asking
  cases work : t.work <;> rw [work] at asking <;> dsimp only at asking
  all_goals cases e <;> simp only [work] at h
  all_goals try solve | cases h; exact fault rfl
  all_goals rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> try solve | cases h; exact fault rfl
  case Read.Row => obtain ⟨_, _, h⟩ := h; cases h
  case Resolve.Matches =>
    refine fault (domain := p.domain) ?_
    unfold ResolvesMatches at h
    cases needs : t.needs.val with
    | nil => rw [needs] at h; cases h; rfl
    | cons n ns =>
      rw [needs] at h
      split at h
      · cases h; rfl
      · cases ‹_ = _›
        split at h
        · obtain ⟨_, _, h⟩ := h; cases h
        · rcases h with ⟨_, r, shared, ⟨_, ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩ <;> cases h
          · split at shared
            · rw [shared.judged.same]
            · rw [shared]
          · rfl
        · rcases h with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
          rfl
  all_goals
    obtain ⟨r, filters, h⟩ := h
    cases r <;> cases h
    exact fault filters.1

/-- Every refusal of the call is a denial, and whatever is not about permission comes last. -/
structure Ordered (p : Pending) : Prop where
  reasoned : Reasoned p
  worded : Worded p
  order : InOrder p

theorem Ordered.keep {p t e q} (here : t ∈ p.tasks.val) (h : AppliesFor p t e (.Ok (),q)) (o : Ordered p) : Ordered q := by
  have later := applied h here o.reasoned
  have says := applied_says h here o.worded
  obtain ⟨ts, ds, eq, asks, trail, outer⟩ := o.order
  exact ⟨later.sound o.reasoned, says.worded o.worded, ts, ds, by rw [later.tasks]; exact eq, asks, trail, by rw [says.outer]; exact outer⟩

theorem Ordered.move {p} (i : Std.Usize) (o : Ordered p) : Ordered {p with cursor := i} :=
  ⟨o.reasoned.moved rfl rfl rfl rfl rfl, ⟨o.worded.first, o.worded.batch, o.worded.after, o.worded.needs, o.worded.primary⟩, o.order⟩

/-- **How a call ends in an error**: it is refused, the host gave an answer that its question does not allow, or no question about permission is left
    and nothing refuses the call. -/
theorem past {f st} (o : Ordered f) (ends : Ends True f (.Err st)) :
    (∃ s, ((∃ d, FinalRefusal f d ∧ s = d) ∨ BatchRefusal f s) ∧ st = {s with alerts := f.alerts}) ∨
    (∃ domain alerts, st = {Handler.unavailable domain with alerts}) ∨
    (∀ item, Unrefused f item) ∧ ∀ (j : Nat) t, f.tasks.val[j]? = some t → Asking t → j < f.cursor.val := by
  refine Classical.byCases .inl fun allowed => .inr (Classical.byCases .inl fun sane => .inr ?_)
  obtain ⟨final, deferred, stop⟩ : (¬ ∃ s, FinalRefusal f s) ∧ (¬ ∃ s, DeferredRefusal f s) ∧
      (f.tasks.val.length ≤ f.cursor.val ∨ ∃ t, f.tasks.val[f.cursor.val]? = some t ∧ ¬ Asking t ∧ ¬ Skippable f t) := by
    rcases ends with ⟨s, pre, rfl, stop⟩ | ⟨waits, t, e, s, q, at_, h, rfl⟩
    · rcases pre with ⟨_, d, said, e⟩ | ⟨final, ⟨_, d, ⟨_, _, _, batch⟩, e⟩ | ⟨deferred, ⟨_, e⟩ | ⟨free, ⟨_, d, batch, e⟩ | ⟨_, _⟩⟩⟩⟩
      · cases e; exact (allowed ⟨_, .inl ⟨_, said, rfl⟩, rfl⟩).elim
      · cases e; exact (allowed ⟨_, .inr batch, rfl⟩).elim
      · cases e
      · cases e; exact (allowed ⟨_, .inr batch, rfl⟩).elim
      · refine ⟨final, deferred, stop.imp_right fun ⟨t, at_, live⟩ => ⟨t, at_, fun asking => free ⟨t, at_, ?_⟩, live⟩⟩
        unfold Asking at asking
        unfold PolicyWorkKind
        split at asking <;> first | exact asking.elim | simp_all
    · obtain ⟨pre, u, at', live⟩ := waits trivial
      cases at_.symm.trans at'
      rcases pre with ⟨_, _, _, e⟩ | ⟨final, ⟨_, _, _, e⟩ | ⟨deferred, _⟩⟩
      · cases e
      · cases e
      · exact ⟨final, deferred, .inr ⟨t, at_, fun asking => by obtain ⟨_, rfl⟩ := asked_error h asking; exact sane ⟨_, _, rfl⟩, live⟩⟩
  obtain ⟨ts, ds, eq, asks, trail, outer⟩ := o.order
  have quiet (t) (mt : t ∈ ds) : ¬ Asking t ∧ t.needs.val = [] := by
    have := trail t mt
    unfold Trailing at this
    unfold Asking
    split at this
    · rename_i w; rw [w]; exact ⟨id, this⟩
    · rename_i w; rw [w]; exact ⟨id, this⟩
    · exact this.elim
  have behind : ts.length ≤ f.cursor.val := by
    rcases stop with over | ⟨t, at_, asking, _⟩
    · rw [eq, List.length_append] at over; omega
    · refine Nat.le_of_not_lt fun lt => asking (asks t ?_)
      rw [eq, List.getElem?_append_left lt] at at_
      exact List.mem_of_getElem? at_
  have going : ¬ Stopped f := fun ⟨x, after, _⟩ => by
    obtain ⟨rfl, some_⟩ := o.worded.after x after
    obtain ⟨s, batch⟩ := BatchRefusal.some some_
    exact deferred ⟨s, _, after, Nat.le_trans outer behind, batch⟩
  refine ⟨fun item => ⟨fun ⟨refused, caused⟩ => ?_, fun _ => going⟩, fun j t at_ asking => ?_⟩
  · rcases stop with over | ⟨t, at_, asking, live⟩
    · obtain ⟨c, first⟩ := Option.ne_none_iff_exists'.mp caused
      refine final ⟨c.denial, over, ?_⟩
      unfold server.verdict.Verdict.said server.verdict.Verdict.reason
      rw [ite_eq_left refused]
      change f.verdict.first = _ at first
      rw [first]; rfl
    · refine live ?_
      unfold Skippable
      rw [ite_eq_left refused]
      rintro ⟨n, mn, _⟩
      rw [eq, List.getElem?_append_right behind] at at_
      rw [(quiet t (List.mem_of_getElem? at_)).2] at mn; exact List.not_mem_nil mn
  · refine Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun le => ?_) behind
    rw [eq, List.getElem?_append_right le] at at_
    exact (quiet t (List.mem_of_getElem? at_)).1 asking

/-- **§4.3. No finding is revealed before every permission.** Suppose that a call ends with INVALID_ARGUMENT, NOT_FOUND, ALREADY_EXISTS or ABORTED. Then
    every check of the call itself was granted, or its resource is not there and the caller may know that. Unless the call names what cannot exist,
    an empty batch is reported only to a caller who holds every permission an item would need everywhere under the parent, and without partial results
    the same holds of an item that names nothing. Every other check of every item was granted, or its resource is not there and the caller may know that. -/
theorem validated {s : server.Server} {a : server.Authority} {m plan reply E st rest} (prep : Prepare s a m plan reply)
    (consumed : Consume Resumes E reply (.Err st) rest) (found : Finding st) : ∃ used, E = used ++ rest ∧
    (∀ c ∈ plan.operation.val, Granted s a m used c ∨ Vanished s a used c) ∧
    (¬ Nowhere plan → (IsBatch m plan → plan.items.val = [] → EmptyTold s a m plan) ∧
      (¬ IsPartial m plan → (∀ it ∈ plan.items.val, Sited s.store.catalog m it) → ∀ it ∈ plan.items.val, ∀ c ∈ it.checks.val,
        Granted s a m used c ∨ Vanished s a used c ∨ c.address = .Unbound ∧ Told s a m plan it)) := by
  obtain ⟨p, arr, adv⟩ := (arranged_any prep).resolve_left fun ⟨_, e, silent⟩ => by subst e; cases consumed.1; exact silent found
  obtain ⟨used, split, consumed⟩ := consumed_used consumed
  have l := arr.launched
  obtain ⟨f, later, ends, ordered, all⟩ := carried Ordered.keep Ordered.move adv l.reasoned l.start ⟨l.reasoned, arr.worded, arr.order⟩ consumed
  obtain ⟨clear, behind⟩ := ((past ordered ends).resolve_left fun ⟨s, by_, e⟩ => by
    have found : Finding s := by subst e; exact found
    exact found.allowed (by_.elim (fun ⟨_, said, e⟩ => e ▸ ordered.worded.said said.2) ordered.worded.refuses_batch)).resolve_left fun ⟨_, _, e⟩ => by
      subst e; exact found
  have visited (j : Nat) t (at_ : p.tasks.val[j]? = some t) (asking : Asking t) := all j t (behind j t (by rw [later.tasks]; exact at_) asking) at_
  refine ⟨used, split, fun c mc => (operation_passes arr later (clear none) visited c mc).imp_right (·.1), fun here => ⟨fun is none_ => ?_, fun whole sited it mt c mc => ?_⟩⟩
  · rcases arr.empty is none_ with bad | stopped | told
    · exact (here bad).elim
    · have outer : OuterFirst p := by
        obtain ⟨ts, ds, eq, _, _, outer⟩ := arr.order
        unfold OuterFirst; rw [eq, List.length_append]; omega
      exact ((clear (some ⟨0, by decide⟩)).going nofun (later.stopped outer stopped)).elim
    · exact told
  · obtain ⟨i, lt, eq⟩ := List.getElem_of_mem mt
    have fits : i < UScalarTy.Usize.size := Nat.lt_of_lt_of_le lt (Nat.le_of_lt plan.items.bound)
    have at_ : plan.items.val[i]? = some it := by rw [List.getElem?_eq_getElem lt, eq]
    exact ((items_pass arr later (fun _ => clear _) (fun bad => here bad.2) (.inr sited) visited ⟨i, fits⟩ it at_).2 c mc).imp_right
      fun ⟨_, h⟩ => h.resolve_left whole

#print axioms validated
end AuthzProof.Released
