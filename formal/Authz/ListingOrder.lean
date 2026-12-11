import Authz.ClientSafety

namespace Authz

/-- Deduplication keeps the first representative of a given key. In particular,
it comes no later in the input than the witness supplied by the caller. -/
private theorem firstRepresentative [BEq β] [LawfulBEq β] (key : α → β)
    (before : List α) (w : α) (after : List α) :
    ∃ x ∈ (before ++ w :: after).eraseDupsBy (fun a b => key a == key b),
      key x = key w ∧ (x = w ∨ x ∈ before) := by
  match before with
  | [] => exact ⟨w, by simp [List.eraseDupsBy_cons], rfl, Or.inl rfl⟩
  | h :: tail =>
    rw [List.cons_append, List.eraseDupsBy_cons]
    by_cases hit : key h = key w
    · exact ⟨h, List.mem_cons_self, hit, Or.inr List.mem_cons_self⟩
    · let keep := fun a => (key a == key h) = false
      have keepW : keep w := by simp [keep, Ne.symm hit]
      obtain ⟨x, mem, same, origin⟩ := firstRepresentative key (tail.filter keep) w (after.filter keep)
      refine ⟨x, List.mem_cons_of_mem _ ?_, same, origin.imp_right (fun m => List.mem_cons_of_mem _ (List.mem_filter.mp m).1)⟩
      simpa [List.filter_append, List.filter_cons, keep, Ne.symm hit] using mem
termination_by before.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Refreshing an anchor in the same token can replace its claims or expiry,
but that anchor stays present when the client checks for supersession. -/
private theorem anchor_remains {s : ClientState} {keys : KeyDomains} {f : Frame} {ctx : ClientContext} (stored : f ∈ s.history)
    (selected : ctx ∈ f.selectContexts keys (fun _ => true)) :
    ∃ c ∈ latestMatching s.history keys (fun _ => true) f.reply.token, c.context.anchor = ctx.anchor := by
  unfold latestMatching
  let timed := TimedContext.mk ctx (ctx.expires.elim f.reply.expires (min f.reply.expires)) f.reply.profile
  have mem : timed ∈ s.history.flatMap (fun g => if g.reply.token == f.reply.token then
      (g.selectContexts keys (fun _ => true)).map (fun c =>
        TimedContext.mk c (c.expires.elim g.reply.expires (min g.reply.expires)) g.reply.profile) else []) := by
    exact List.mem_flatMap.mpr ⟨f, stored, by simp only [beq_self_eq_true, ↓reduceIte]; exact List.mem_map.mpr ⟨ctx, selected, rfl⟩⟩
  obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
  rw [eq]
  obtain ⟨x, keep, same, _⟩ := firstRepresentative (fun c : TimedContext => c.context.anchor) pre timed post
  exact ⟨x, keep, same⟩

theorem trace_bounds_frame_serial (s : ClientState) (events : List ClientEvent)
    (initial : ∀ f ∈ s.history, f.serial ≤ s.serial) :
    ∀ f ∈ (runTrace s events).history, f.serial ≤ (runTrace s events).serial := by
  induction events generalizing s with
  | nil => exact initial
  | cons e rest ih =>
    apply ih
    cases e with
    | elapse => exact initial
    | signIn => simp [ClientEvent.apply]
    | receive t r n p =>
      by_cases discard : snapshotAction s t r n p = .discard
      · simpa [ClientEvent.apply, acceptSnapshot, discard] using initial
      · simp only [ClientEvent.apply, acceptSnapshot, beq_iff_eq, discard, ↓reduceIte]
        intro f stored
        have served := Frame.mem_retain stored
        rcases List.mem_cons.mp served with rfl | past
        · exact Nat.le_refl _
        · split at past
          · exact False.elim (List.not_mem_nil past)
          · exact Nat.le_succ_of_le (initial f past)

theorem take_append_right {α} (l₁ l₂ : List α) (n : Nat) :
    (l₁ ++ l₂).take (l₁.length + n) = l₁ ++ l₂.take n := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_add]

/-- A finite prefix of a history keeps the retired-token invariant: before the
barrier every frame is recent, and after it every old-token frame is too old. -/
private theorem cover_take {xs : List Frame} {barrier : Frame} {old : String} {floor k : Nat}
    (serials : ∀ f ∈ xs, f.reply.token = old → f.serial < floor)
    (cover : (∀ f ∈ xs, f.reply.token ≠ old) ∨
      ∃ pre post, xs = pre ++ barrier :: post ∧ ∀ f ∈ pre, floor ≤ f.serial) :
    (∀ f ∈ xs.take k, f.reply.token ≠ old) ∨
      ∃ pre post, xs.take k = pre ++ barrier :: post ∧ ∀ f ∈ pre, floor ≤ f.serial := by
  rcases cover with gone | ⟨pre, post, rfl, recent⟩
  · exact Or.inl fun f mem same => gone f (List.mem_of_mem_take mem) same
  · by_cases hk : k ≤ pre.length
    · left
      intro f mem same
      rw [List.take_append_of_le_length hk] at mem
      have inPre : f ∈ pre := List.mem_of_mem_take mem
      have bound := recent f inPre
      have lt := serials f (List.mem_append_left _ inPre) same
      omega
    · right
      have hk' : pre.length < k := Nat.lt_of_not_le hk
      refine ⟨pre, post.take (k - pre.length - 1), ?_, recent⟩
      rw [show k = pre.length + (k - pre.length) by omega, take_append_right]
      rw [show k - pre.length = (k - pre.length - 1) + 1 by omega]
      simp

private def RetiredListing (floor : Nat) (old : String) (barrier : Frame) (s : ClientState) : Prop :=
  floor ≤ s.serial ∧
  (∀ f ∈ s.history, f.reply.token = old → f.serial < floor) ∧
  ((∀ f ∈ s.history, f.reply.token ≠ old) ∨
    ∃ pre post, s.history = pre ++ barrier :: post ∧ ∀ f ∈ pre, floor ≤ f.serial)

/-- The server may publish new revisions, merge the current revision, and
reset the subject. An accepted return to the retired token requires a separate
revision-order guarantee from the server. Discarded replies are harmless. -/
private def preservesRetirement (old : String) (s : ClientState) : ClientEvent → Prop
  | .receive t r n p => snapshotAction s t r n p = .discard ∨ r.token ≠ old
  | _ => True

private theorem retired_step {old floor barrier s} (safe : RetiredListing floor old barrier s)
    (event : ClientEvent) (order : preservesRetirement old s event) :
    RetiredListing floor old barrier (event.apply s) := by
  rcases safe with ⟨bound, serials, cover⟩
  cases event with
  | elapse => exact ⟨bound, serials, cover⟩
  | signIn => exact ⟨bound, by simp [ClientEvent.apply], Or.inl (by simp [ClientEvent.apply])⟩
  | receive t r n p =>
    by_cases discard : snapshotAction s t r n p = .discard
    · simpa [ClientEvent.apply, acceptSnapshot, discard] using (show RetiredListing floor old barrier s from ⟨bound, serials, cover⟩)
    · have other := order.resolve_left discard
      simp only [ClientEvent.apply, acceptSnapshot, beq_iff_eq, discard, ↓reduceIte, RetiredListing]
      have retained : ∀ f ∈ Frame.retain (({ serial := s.serial + 1, reply := r } : Frame) :: (if snapshotAction s t r n p = .reset then [] else s.history)),
          f.reply.token = old → f.serial < floor := by
        intro f mem same
        have inXs := Frame.mem_retain mem
        rcases List.mem_cons.mp inXs with rfl | past
        · exact False.elim (other same)
        · have inHistory : f ∈ s.history := by
            by_cases h : snapshotAction s t r n p = .reset
            · simp [h] at past
            · simpa [h] using past
          exact serials f inHistory same
      refine ⟨Nat.le_succ_of_le bound, retained, ?_⟩
      by_cases reset : snapshotAction s t r n p = .reset
      · refine Or.inl ?_
        intro f mem same
        have inXs : f ∈ [({ serial := s.serial + 1, reply := r } : Frame)] := by
          have h := Frame.mem_retain mem
          simpa [reset] using h
        rcases List.mem_cons.mp inXs with rfl | bad
        · exact other same
        · exact False.elim (List.not_mem_nil bad)
      · have xs_serials : ∀ f ∈ ({ serial := s.serial + 1, reply := r } : Frame) :: s.history,
            f.reply.token = old → f.serial < floor := by
          intro f mem same
          rcases List.mem_cons.mp mem with rfl | past
          · exact False.elim (other same)
          · exact serials f past same
        have xs_cover : (∀ f ∈ ({ serial := s.serial + 1, reply := r } : Frame) :: s.history, f.reply.token ≠ old) ∨
            ∃ pre post, (({ serial := s.serial + 1, reply := r } : Frame) :: s.history) = pre ++ barrier :: post ∧
              ∀ f ∈ pre, floor ≤ f.serial := by
          rcases cover with gone | ⟨pre, post, eq, recent⟩
          · exact Or.inl fun f mem same => by
              rcases List.mem_cons.mp mem with rfl | past
              · exact other same
              · exact gone f past same
          · exact Or.inr ⟨_ :: pre, post, congrArg (_ :: ·) eq, by
              intro f mem
              rcases List.mem_cons.mp mem with rfl | inPre
              · exact Nat.le_succ_of_le bound
              · exact recent f inPre⟩
        rw [Frame.retain, show (if snapshotAction s t r n p = .reset then ([] : List Frame) else s.history) = s.history from by simp [reset]]
        exact cover_take xs_serials xs_cover

/-- A retired token can appear in a late discarded reply. It must never be
accepted as a fresh revision after the barrier. -/
def ClientEvent.orderedAfter (old : String) (s : ClientState) : List ClientEvent → Prop
  | [] => True
  | e :: rest => preservesRetirement old s e ∧ orderedAfter old (e.apply s) rest

private theorem retired_trace {s old barrier floor} (safe : RetiredListing floor old barrier s)
    (events : List ClientEvent) (ordered : ClientEvent.orderedAfter old s events) :
    RetiredListing floor old barrier (runTrace s events) := by
  induction events generalizing s with
  | nil => exact safe
  | cons e rest ih => exact ih (retired_step safe e ordered.1) ordered.2

/-- After an accepted newer reply covers a region, no listing of that region
from the retired token can return at any later time on an ordered trace. -/
theorem usableRegions_no_resurrection (s : ClientState) (t r now profile keys key d)
    (known : keys.lookup key = some d) (old : String) (changed : r.token ≠ old)
    (serials : ∀ f ∈ s.history, f.serial ≤ s.serial)
    (accept : snapshotAction s t r now profile ≠ .discard)
    (ctx : ClientContext) (valid : ctx ∈ (Frame.mk (s.serial + 1) r).selectContexts keys (fun _ => true))
    (events : List ClientEvent) (ordered : ClientEvent.orderedAfter old (acceptSnapshot s t r now profile) events)
    (later maximum) (region : ListedRegion) (token : region.token = old)
    (hit : d.any (Pattern.reach · ctx.anchor) &&
      (ctx.anchor.isPrefixOf region.claim.path ||
        (region.claim.path.isPrefixOf ctx.anchor && Domain.nonemptyRegion d ctx.anchor region.claim.holes))) :
    region ∉ usableRegions (runTrace (acceptSnapshot s t r now profile) events) keys key later maximum := by
  let barrier := Frame.mk (s.serial + 1) r
  have start : RetiredListing (s.serial + 1) old barrier (acceptSnapshot s t r now profile) := by
    have hret : (acceptSnapshot s t r now profile).history =
        Frame.retain (({ serial := s.serial + 1, reply := r } : Frame) :: (if snapshotAction s t r now profile == .reset then [] else s.history)) := by
      simp [acceptSnapshot, accept]
    have pos := Frame.retainedCount_pos ({ serial := s.serial + 1, reply := r } : Frame) (if snapshotAction s t r now profile = .reset then [] else s.history)
    obtain ⟨k, hk⟩ : ∃ k, Frame.retainedCount (({ serial := s.serial + 1, reply := r } : Frame) :: (if snapshotAction s t r now profile = .reset then [] else s.history)) = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by omega)
    have hist : (acceptSnapshot s t r now profile).history =
        (({ serial := s.serial + 1, reply := r } : Frame) :: (if snapshotAction s t r now profile = .reset then [] else s.history)).take (k + 1) := by
      rw [hret]
      unfold Frame.retain
      simp only [beq_iff_eq]
      rw [hk]
    refine ⟨by simp [acceptSnapshot, accept], ?_, ?_⟩
    · intro f mem same
      rw [hist, List.take_succ_cons] at mem
      rcases List.mem_cons.mp mem with rfl | past
      · exact False.elim (changed same)
      · have inList : f ∈ (if snapshotAction s t r now profile = .reset then [] else s.history) := List.mem_of_mem_take past
        split at inList
        · exact False.elim (List.not_mem_nil inList)
        · have bounded := serials f inList
          omega
    · refine Or.inr ⟨[], (if snapshotAction s t r now profile = .reset then [] else s.history).take k, ?_, by simp⟩
      rw [hist, List.take_succ_cons]
      rfl
  let last := runTrace (acceptSnapshot s t r now profile) events
  obtain ⟨_, older, cover⟩ := retired_trace start events ordered
  intro listed
  simp only [usableRegions, known] at listed
  obtain ⟨f, member, entry⟩ := List.mem_flatMap.mp (dedup_subset listed)
  obtain ⟨claim, permitted, eq⟩ := List.mem_map.mp entry
  subst region
  have stored : f ∈ last.history := (List.mem_filter.mp (dedup_subset member)).1
  rcases cover with gone | ⟨pre, post, history, recent⟩
  · exact gone f stored token
  · have mem : ctx ∈ barrier.selectContexts keys (fun _ => true) := valid
    let nonempty := fun g : Frame => !(g.selectContexts keys (fun _ => true)).isEmpty
    have has : nonempty barrier = true := by simpa [nonempty, List.isEmpty_iff] using List.ne_nil_of_mem mem
    obtain ⟨newer, inList, tag, origin⟩ :=
      firstRepresentative (fun g : Frame => g.reply.token) (pre.filter nonempty) barrier (post.filter nonempty)
    have newerListed : newer ∈ listingFrames last keys := by
      unfold listingFrames
      rw [show last.history = _ from history, List.filter_append, List.filter_cons]
      simpa [nonempty, has] using inList
    have newerSerial : s.serial + 1 ≤ newer.serial := origin.elim (fun eq => eq ▸ Nat.le_refl _)
      (fun m => recent _ (List.mem_filter.mp m).1)
    have retiredSerial := older f stored token
    obtain ⟨c, seen, anchor⟩ := anchor_remains (s := last) (f := barrier)
      (by rw [show last.history = _ from history]; simp) mem
    have replaced : listingSuperseded last keys d f claim := by
      apply List.any_eq_true.mpr
      refine ⟨newer, newerListed, Bool.and_eq_true_iff.mpr ⟨by simpa using Nat.lt_of_lt_of_le retiredSerial newerSerial, ?_⟩⟩
      apply List.any_eq_true.mpr
      exact ⟨c, tag ▸ seen, by simpa [anchor] using hit⟩
    have denied := (List.mem_filter.mp permitted).2
    simp [show listingSuperseded last keys d f claim = true from replaced, last] at denied

end Authz
