module
public import AuthzProof.AdviceKeys
public import AuthzProof.AdviceRoot
public import AuthzProof.AdviceOffer
public import AuthzProof.ClientTruth
public import AuthzProof.PendingNames

/-! §4.4. Era-scoped snapshot slots, compaction equivalence, eviction exactness
    and non-resurrection, and floor tracking — proved universally of the client
    transition laws without `Coherent`. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ClientEra
open Client ClientLaws ClientHistory ClientExpand ClientTruth History Advice Triple Grants Hierarchy Freshness

/-! ## 1. Frontier invariant, era separation, merge converse, and floor tracking -/

/-- Whenever the newest retained frame occupies the slot immediately below
    `next_slot`, the client floor equals that frame's snapshot token. -/
def Frontier (c : client.Client) : Prop :=
  ∀ last, c.history.val.getLast? = some last →
    last.slot.val + 1 = c.next_slot.val → c.floor = some last.stamp.token

theorem Frontier.of_empty {c : client.Client} (h : c.history.val = []) : Frontier c := by
  intro last eq; simp [h] at eq

theorem Initializes.frontier {cat session retention c}
    (h : Initializes cat session retention (.Ok c)) : Frontier c := by
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, eq⟩⟩
  · cases bad
  · cases bad
  · cases eq; exact .of_empty rfl

theorem Frontier.drop {c : client.Client} (f : Frontier c) (k : Nat) :
    Frontier { c with history := ⟨c.history.val.drop k,
      Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩ } := by
  intro last eq gap
  by_cases le : k < c.history.val.length
  · have same : (c.history.val.drop k).getLast? = c.history.val.getLast? := by
      rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
        List.getElem?_drop, List.length_drop,
        show k + (c.history.val.length - k - 1) = c.history.val.length - 1 by omega]
    exact f last (same ▸ eq) gap
  · simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt le)] at eq

theorem Frontier.install_era {c r contexts discarded out}
    (h : Installs c r contexts discarded out) (era : EraScoped c.next_slot.val c.history.val)
    (f : Frontier c) :
    Frontier out.2 ∧ out.2.floor = some r.stamp.token := by
  obtain ⟨slot, nextSlot, _, nextEq, body⟩ := h
  by_cases emptyC : contexts.val = []
  · rw [ite_eq_left emptyC] at body; subst out
    refine ⟨fun last gl gap => ?_, rfl⟩
    dsimp only at gl gap
    by_cases reuse : ReusesTail c.next_slot.val c.floor c.history.val r.stamp.token
    · have hns : nextSlot.val = c.next_slot.val := by rw [nextEq, NextSlotAfter, ite_eq_left reuse]
      obtain ⟨hfl, _, _, _, _, _⟩ := reuse
      have : c.floor = some last.stamp.token := f last gl (by omega)
      rw [hfl] at this
      exact this
    · have hns : nextSlot.val = c.next_slot.val + 1 := by rw [nextEq, NextSlotAfter, ite_eq_right reuse]
      have lt := era.1 last (List.mem_of_getLast? gl)
      omega
  · rw [ite_eq_right emptyC] at body
    obtain ⟨history, contents, rfl⟩ := body
    refine ⟨fun last gl _ => ?_, rfl⟩
    change history.val.getLast? = some last at gl
    rw [contents, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at gl
    simp [StampedFrame] at gl
    subst gl; rfl

/-- Whether a `ClientHistory.Law` step is an accepted delivery of token `tok`. -/
def AcceptedToken : Input → ClientHistory.Output → Option Str
  | .receive _ r _, .delivered (.Accepted ..) => some r.stamp.token
  | _, _ => none

private theorem installs_accepted {c r contexts discarded out}
    (h : Installs c r contexts discarded out) :
    ∃ a disc, out.1 = .Accepted a disc := by
  obtain ⟨_, _, _, _, body⟩ := h
  by_cases e : contexts.val = []
  · rw [ite_eq_left e] at body; subst out; exact ⟨_, _, rfl⟩
  · rw [ite_eq_right e] at body; obtain ⟨_, _, rfl⟩ := body; exact ⟨_, _, rfl⟩

private theorem refusal_not_accepted {c reason a disc next} :
    Refusal c reason ≠ (client.Receipt.Accepted a disc, next) := by
  unfold Refusal; cases c.retention <;> exact nofun

private theorem refusal_fst_ne_accepted {c reason a disc} :
    (Refusal c reason).1 ≠ client.Receipt.Accepted a disc := by
  unfold Refusal; cases c.retention <;> exact nofun

theorem step_frontier_and_floor {c i out} (h : ClientHistory.Law c i out)
    (state : WellState c) (front : Frontier c) :
    Frontier out.2 ∧
      match AcceptedToken i out.1 with
      | some tok => out.2.floor = some tok
      | none => (∀ s, i = .signIn s → s.bytes.val ≠ [] → out.2.floor = none) ∧
                ((∀ s, i ≠ .signIn s) → out.2.floor = c.floor) := by
  have baseFront : Frontier (DeliveryBase c) := by
    cases mode : c.retention <;> simp only [DeliveryBase, mode] <;> exact front
  have baseFloor : (DeliveryBase c).floor = c.floor := by
    cases mode : c.retention <;> simp [DeliveryBase, mode]
  have refusalFront (b : client.Client) (reason) (fb : Frontier b) :
      Frontier (Refusal b reason).2 ∧ (Refusal b reason).2.floor = b.floor := by
    cases mode : b.retention with
    | Single =>
      simp only [Refusal, mode]
      exact ⟨.of_empty rfl, trivial⟩
    | Multi =>
      simp only [Refusal, mode]
      exact ⟨fb, trivial⟩
  cases i with
  | invalidate =>
    subst h
    exact ⟨.of_empty rfl, ⟨fun _ h => (by nomatch h), fun _ => rfl⟩⟩
  | evictExpired now =>
    obtain ⟨r, law, rfl⟩ := h
    exact ⟨by simp only [tag, law.2]; exact front.drop _, ⟨fun _ h => (by nomatch h), fun _ => by simp [tag, law.2]⟩⟩
  | retainSlots maxSlots =>
    obtain ⟨r, law, rfl⟩ := h
    exact ⟨by simp only [tag, law.2]; exact front.drop _, ⟨fun _ h => (by nomatch h), fun _ => by simp [tag, law.2]⟩⟩
  | dispatch anchors p =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law.effects with ⟨_, rfl⟩ | ⟨_, g, _, _, rfl, _⟩
    · exact ⟨front, ⟨fun _ h => (by nomatch h), fun _ => rfl⟩⟩
    · refine ⟨?_, ⟨fun _ h => (by nomatch h), fun _ => by cases m : c.retention <;> simp [tag, IssuedState, m]⟩⟩
      cases m : c.retention <;> simp only [tag, IssuedState, m] <;> exact front
  | root =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law.effects with ⟨_, rfl⟩ | ⟨_, g, _, _, rfl, _⟩
    · exact ⟨front, ⟨fun _ h => (by nomatch h), fun _ => rfl⟩⟩
    · refine ⟨?_, ⟨fun _ h => (by nomatch h), fun _ => by cases m : c.retention <;> simp [tag, IssuedState, m]⟩⟩
      cases m : c.retention <;> simp only [tag, IssuedState, m] <;> exact front
  | signIn s =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨empty, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨front, ⟨fun s' eq ne' => by cases eq; exact (ne' empty).elim, fun no => (no s rfl).elim⟩⟩
    · exact ⟨.of_empty rfl, ⟨fun _ _ _ => rfl, fun no => (no s rfl).elim⟩⟩
  | refresh cat etag =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact ⟨front, ⟨fun _ h => (by nomatch h), fun _ => rfl⟩⟩
    · exact ⟨.of_empty rfl, ⟨fun _ h => (by nomatch h), fun _ => rfl⟩⟩
    · exact ⟨front, ⟨fun _ h => (by nomatch h), fun _ => rfl⟩⟩
  | malformed t =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨rf, hfl⟩ := refusalFront (DeliveryBase c) .Malformed baseFront
      exact ⟨rf, ⟨fun _ h => (by nomatch h), fun _ => hfl.trans baseFloor⟩⟩
    · exact ⟨front, ⟨fun _ h => (by nomatch h), fun _ => rfl⟩⟩
  | receive t r now =>
    obtain ⟨d, law, rfl⟩ := h
    rcases law with ⟨_, en, _, law⟩ | ⟨_, rfl⟩
    · cases en with
      | Err reason =>
        have ld : d = Refusal (DeliveryBase c) reason := law
        rw [ld]
        obtain ⟨rf, hfl⟩ := refusalFront (DeliveryBase c) reason baseFront
        have hacc : AcceptedToken (.receive t r now) (tag .delivered (Refusal (DeliveryBase c) reason)).1 = none := by
          cases mode : (DeliveryBase c).retention <;> simp [Refusal, mode, tag, AcceptedToken]
        rw [hacc]
        exact ⟨rf, ⟨fun _ h => (by nomatch h), fun _ => hfl.trans baseFloor⟩⟩
      | Ok u =>
        rcases law with ⟨_, bad⟩ | ⟨_, contexts, discarded, _, _, law⟩
        · rw [bad]
          obtain ⟨rf, hfl⟩ := refusalFront (DeliveryBase c) .StaleFloor baseFront
          have hacc : AcceptedToken (.receive t r now) (tag .delivered (Refusal (DeliveryBase c) .StaleFloor)).1 = none := by
            cases mode : (DeliveryBase c).retention <;> simp [Refusal, mode, tag, AcceptedToken]
          rw [hacc]
          exact ⟨rf, ⟨fun _ h => (by nomatch h), fun _ => hfl.trans baseFloor⟩⟩
        · rcases law with ⟨_, rfl⟩ | ⟨_, ⟨_, law⟩ | ⟨_, law⟩⟩
          · exact ⟨.of_empty rfl, ⟨fun _ h => (by nomatch h), fun _ => baseFloor⟩⟩
          · obtain ⟨a, disc, eq⟩ := installs_accepted law
            obtain ⟨f', fl'⟩ := Frontier.install_era law (EraScoped.nil _) (.of_empty rfl)
            simpa [tag, AcceptedToken, eq] using And.intro f' fl'
          · obtain ⟨a, disc, eq⟩ := installs_accepted law
            obtain ⟨f', fl'⟩ := Frontier.install_era law state.deliveryBase.slots baseFront
            simpa [tag, AcceptedToken, eq] using And.intro f' fl'
    · exact ⟨front, ⟨fun _ h => (by nomatch h), fun _ => rfl⟩⟩

/-- `Frontier` holds after every finite `ClientHistory.Law` trace from any
    state satisfying `WellState` and `Frontier`. -/
theorem trace_frontier {c inputs outputs last} (tr : Trace ClientHistory.Law c inputs outputs last)
    (state : WellState c) (front : Frontier c) : Frontier last := by
  induction tr with
  | nil => exact front
  | cons step _ ih =>
    obtain ⟨next, _, _, _, _⟩ := step.preserves state
    exact ih next (step_frontier_and_floor step state front).1

/-- **Floor tracks latest delivery.** For every frame held in any reachable
    state, if the floor no longer matches that frame's token, its slot lies
    strictly below `next_slot - 1` (so no future delivery can merge into it). -/
theorem floor_tracks_latest_delivery {c : client.Client} (state : WellState c) (front : Frontier c)
    {fr : client.Frame} (mem : fr ∈ c.history.val) (ne : c.floor ≠ some fr.stamp.token) :
    fr.slot.val + 1 < c.next_slot.val := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  have lastIdx : c.history.val.length - 1 < c.history.val.length := by omega
  have gl : c.history.val.getLast? = some c.history.val[c.history.val.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem lastIdx]
  have leSlot := state.slots.2.1 i (c.history.val.length - 1) hi lastIdx (by omega)
  have ltNext := state.slots.1 _ (List.getElem_mem lastIdx)
  by_contra notLt
  have eqLast : c.history.val[i].slot = c.history.val[c.history.val.length - 1].slot :=
    UScalar.val_inj (by omega)
  have sameTok := state.slots.2.2 i (c.history.val.length - 1) hi lastIdx eqLast
  have eqGap : c.history.val[c.history.val.length - 1].slot.val + 1 = c.next_slot.val := by omega
  have := front _ gl eqGap
  exact ne (this.trans (congrArg some sameTok.symm))

/-- Every step either preserves `(slot, token)` pairs from existing frames, or
    (only on an accepted delivery) appends a new frame whose slot and token
    satisfy `SnapshotSlot` / `NextSlotAfter`. -/
private theorem step_preserves_slot_tok {c i out} (h : ClientHistory.Law c i out)
    (_state : WellState c) {s : Nat} {tok : Str}
    (atS : ∀ fr ∈ c.history.val, fr.slot.val = s → fr.stamp.token = tok)
    (notOther : ∀ other, AcceptedToken i out.1 = some other → other = tok) :
    ∀ fr ∈ out.2.history.val, fr.slot.val = s → fr.stamp.token = tok := by
  have fromCompact {h0 : List client.Frame} {slot : Std.U64} {inc : List client.Projected}
      (base : ∀ fr ∈ h0, fr.slot.val = s → fr.stamp.token = tok) :
      ∀ fr ∈ CompactHistory h0 slot inc, fr.slot.val = s → fr.stamp.token = tok := by
    intro fr m eq
    obtain ⟨orig, om, hs, ht, _, _⟩ := CompactHistory.from_orig m
    rw [ht]; exact base orig om (hs ▸ eq)
  have fromRefusal {b : client.Client} {reason}
      (base : ∀ fr ∈ b.history.val, fr.slot.val = s → fr.stamp.token = tok) :
      ∀ fr ∈ (Refusal b reason).2.history.val, fr.slot.val = s → fr.stamp.token = tok := by
    intro fr m
    cases mode : b.retention <;> simp [Refusal, mode] at m
    exact base fr m
  have baseAtS : ∀ fr ∈ (DeliveryBase c).history.val, fr.slot.val = s → fr.stamp.token = tok := by
    cases mode : c.retention <;> simpa [DeliveryBase, mode] using atS
  cases i with
  | invalidate => subst h; simp [Cleared]
  | evictExpired now =>
    obtain ⟨r, law, rfl⟩ := h
    intro fr m; exact atS fr (List.mem_of_mem_drop (by simpa [tag, law.2] using m))
  | retainSlots maxSlots =>
    obtain ⟨r, law, rfl⟩ := h
    intro fr m; exact atS fr (List.mem_of_mem_drop (by simpa [tag, law.2] using m))
  | dispatch anchors p =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law.effects with ⟨_, rfl⟩ | ⟨_, g, _, _, rfl, _⟩
    · exact atS
    · cases m : c.retention <;> simp only [tag, IssuedState, m] <;> exact atS
  | root =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law.effects with ⟨_, rfl⟩ | ⟨_, g, _, _, rfl, _⟩
    · exact atS
    · cases m : c.retention <;> simp only [tag, IssuedState, m] <;> exact atS
  | signIn ses =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact atS
    · intro fr m; simp [tag, Cleared] at m
  | refresh cat etag =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact atS
    · intro fr m; simp [tag, Cleared] at m
    · exact atS
  | malformed t =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact fromRefusal baseAtS
    · exact atS
  | receive t r now =>
    obtain ⟨d, law, rfl⟩ := h
    have stepInst {b : client.Client} {contexts disc}
        (inst : Installs b r contexts disc d)
        (hb : ∀ fr ∈ b.history.val, fr.slot.val = s → fr.stamp.token = tok) :
        ∀ fr ∈ d.2.history.val, fr.slot.val = s → fr.stamp.token = tok := by
      obtain ⟨a, dsc, eq⟩ := installs_accepted inst
      have sameTok : r.stamp.token = tok := notOther r.stamp.token (by simp [tag, AcceptedToken, eq])
      obtain ⟨slot, _, _, _, body⟩ := inst
      by_cases ec : contexts.val = []
      · rw [ite_eq_left ec] at body; subst d; exact hb
      · rw [ite_eq_right ec] at body
        obtain ⟨hist, hcontents, rfl⟩ := body
        intro fr m hs
        change fr ∈ hist.val at m
        rw [hcontents, List.mem_append, List.mem_singleton] at m
        rcases m with old | rfl
        · exact fromCompact hb fr old hs
        · exact sameTok
    rcases law with ⟨_, en, _, law⟩ | ⟨_, rfl⟩
    · cases en with
      | Err reason => cases law; exact fromRefusal baseAtS
      | Ok u =>
        rcases law with ⟨_, rfl⟩ | ⟨_, contexts, disc, _, _, law⟩
        · exact fromRefusal baseAtS
        · rcases law with ⟨_, rfl⟩ | ⟨_, ⟨_, inst⟩ | ⟨_, inst⟩⟩
          · intro fr m; cases m
          · exact stepInst inst (by simp [Cleared])
          · exact stepInst inst baseAtS
    · exact atS

/-- An accepted delivery of a different token strictly advances `next_slot`
    past `s + 1` (even when the reply is empty or follows evictions). -/
theorem accepted_other_advances_slot {c i out} (h : ClientHistory.Law c i out)
    (state : WellState c)
    {s : Nat} {tok : Str} (atS : ∀ fr ∈ c.history.val, fr.slot.val = s → fr.stamp.token = tok)
    (leS : s < c.next_slot.val)
    {other : Str} (acc : AcceptedToken i out.1 = some other) (diff : other ≠ tok) :
    s + 1 < out.2.next_slot.val := by
  have epoch := (h.preserves state).2.1
  by_cases already : s + 1 < c.next_slot.val
  · exact Nat.lt_of_lt_of_le already epoch.nextSlot
  have eqNext : s + 1 = c.next_slot.val := by omega
  cases i <;> simp [AcceptedToken] at acc
  rename_i t r now
  cases hout : out.1 with
  | sent _ | updated _ | invalidated | evicted _ => simp [hout] at acc
  | delivered receipt =>
    cases receipt with
    | Ignored | Unchanged | Cleared _ | Incomplete _ | Rejected _ => simp [hout] at acc
    | Accepted refresh discarded =>
      simp only [hout, Option.some.injEq] at acc
      subst acc
      obtain ⟨d, law, eq⟩ := h
      cases eq
      have stepInst {b : client.Client} {contexts disc}
          (inst : Installs b r contexts disc d)
          (hb : b.next_slot = c.next_slot)
          (hmatch : ∀ fr ∈ b.history.val, fr.slot.val = s → fr.stamp.token = tok) :
          s + 1 < d.2.next_slot.val := by
        obtain ⟨_, ns, _, hns, body⟩ := inst
        have nr : ¬ ReusesTail b.next_slot.val b.floor b.history.val r.stamp.token := by
          rintro ⟨_, _, last, gl, lastSlot, lastTok⟩
          have ls : last.slot.val = s := by rw [hb] at lastSlot; omega
          exact diff (lastTok.symm.trans (hmatch last (List.mem_of_getLast? gl) ls))
        have nsVal : ns.val = c.next_slot.val + 1 := by
          rw [hns, NextSlotAfter, ite_eq_right nr, hb]
        by_cases ec : contexts.val = []
        · rw [ite_eq_left ec] at body; subst d; dsimp only; omega
        · rw [ite_eq_right ec] at body; obtain ⟨_, _, rfl⟩ := body; dsimp only; omega
      rcases law with ⟨_, en, _, law⟩ | ⟨_, bad⟩
      · cases en with
        | Err reason =>
          exfalso
          have : d = Refusal (DeliveryBase c) reason := law
          have h1 : (Refusal (DeliveryBase c) reason).1 = .Accepted refresh discarded := by
            rw [← this]; simpa [tag] using hout
          exact refusal_fst_ne_accepted h1
        | Ok u =>
          rcases law with ⟨_, bad⟩ | ⟨_, contexts, discarded, _, _, law⟩
          · exfalso
            have h1 : (Refusal (DeliveryBase c) .StaleFloor).1 = .Accepted refresh discarded := by
              rw [← bad]; simpa [tag] using hout
            exact refusal_fst_ne_accepted h1
          · rcases law with ⟨_, bad⟩ | ⟨_, ⟨_, inst⟩ | ⟨_, inst⟩⟩
            · rw [bad] at hout; cases hout
            · exact stepInst inst (by cases m : c.retention <;> simp [Cleared, DeliveryBase, m])
                (by simp [Cleared])
            · exact stepInst inst (by cases m : c.retention <;> simp [DeliveryBase, m])
                (by cases m : c.retention <;> simpa [DeliveryBase, m] using atS)
      · rw [bad] at hout; cases hout

/-- **Intervening token strictly separates slots across empty replies and eviction.**
    If `s < c.next_slot.val` holds only frames of token `tok`, and a finite trace
    contains an accepted delivery with token `other ≠ tok` (empty or non-empty,
    with arbitrary evictions, sign-ins, refreshes, or other calls), then the
    final state has `s + 1 < last.next_slot.val`. -/
theorem intervening_token_separates {c inputs outputs last}
    (tr : Trace ClientHistory.Law c inputs outputs last)
    (state : WellState c)
    {s : Nat} {tok : Str} (atS : ∀ fr ∈ c.history.val, fr.slot.val = s → fr.stamp.token = tok)
    (leS : s < c.next_slot.val)
    (saw : ∃ (i : Input) (o : Turn) (other : Str), (i, o) ∈ List.zip inputs outputs ∧
      AcceptedToken i o.1 = some other ∧ other ≠ tok) :
    s + 1 < last.next_slot.val := by
  induction tr with
  | nil => obtain ⟨_, _, _, mem, _⟩ := saw; simp at mem
  | @cons cur i o rest os fin step more ih =>
    obtain ⟨nextS, epoch, _, _, _⟩ := step.preserves state
    obtain ⟨i0, o0, other, mem, acc, diff⟩ := saw
    simp only [List.zip_cons_cons, List.mem_cons] at mem
    rcases mem with eq | tail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact Nat.lt_of_lt_of_le (accepted_other_advances_slot step state atS leS acc diff)
        (epoch_progress more nextS).nextSlot
    · by_cases already : s + 1 < o.2.next_slot.val
      · exact Nat.lt_of_lt_of_le already (epoch_progress more nextS).nextSlot
      · have notOther : ∀ tok', AcceptedToken i o.1 = some tok' → tok' = tok := by
          intro tok' acc'
          by_contra ne
          exact already (accepted_other_advances_slot step state atS leS acc' ne)
        have keepAtS := step_preserves_slot_tok step state atS notOther
        exact ih nextS keepAtS (Nat.lt_of_lt_of_le leS epoch.nextSlot) ⟨i0, o0, other, tail, acc, diff⟩

/-- After `s + 1 < c.next_slot.val`, any subsequent `Installs` assigns a slot
    strictly greater than `s` (even if its token repeats an earlier era). -/
theorem slot_gt_of_gap {c : client.Client} {s : Nat} (gap : s + 1 < c.next_slot.val)
    (tok : Str) : s < SnapshotSlot c.next_slot.val c.floor c.history.val tok := by
  unfold SnapshotSlot
  cases c.floor with
  | none => dsimp only; omega
  | some fl =>
    cases c.history.val.getLast? with
    | none => dsimp only; omega
    | some last =>
      dsimp only
      split
      · rename_i cond; have := cond.2.2.1; omega
      · omega

/-- **Consecutive same-token merge converse.** `SnapshotSlot` reuses the tail
    frame's slot (keeping `next_slot` unchanged) if and only if the tail frame
    exists, carries token `tok`, sits at `next_slot - 1`, and `floor = some tok`. -/
theorem same_token_reuses_iff (c : client.Client) (tok : Str) :
    (SnapshotSlot c.next_slot.val c.floor c.history.val tok < c.next_slot.val ∧
      NextSlotAfter c.next_slot.val c.floor c.history.val tok = c.next_slot.val) ↔
    ReusesTail c.next_slot.val c.floor c.history.val tok := by
  constructor
  · rintro ⟨_, eq⟩
    unfold NextSlotAfter at eq
    by_contra nr
    rw [ite_eq_right nr] at eq; omega
  · intro re
    have ⟨hfl, nPos, last, gl, lastSlot, lastTok⟩ := re
    refine ⟨?_, by unfold NextSlotAfter; rw [ite_eq_left re]⟩
    unfold SnapshotSlot; rw [hfl, gl]; simp [nPos, lastSlot, lastTok]; omega

/-! ## 2. Lossless compaction equivalence -/

/-- Every claim in a frame lies at or below the anchor of its context. -/
def Anchored (h : List client.Frame) : Prop :=
  ∀ fr ∈ h, ∀ c ∈ fr.contexts.val, ∀ k ∈ c.claims.val, Covers c.anchor k.region.scope

theorem anchored_of_expands {cat sets profile raw p}
    (h : Expands cat sets profile raw (some p)) :
    ∀ k ∈ p.claims.val, Covers p.anchor k.region.scope := by
  intro k mk
  obtain ⟨g, mg, s, found, _, _, region⟩ := (expansion_origin h.2 mk).resolve_left (by simp)
  obtain ⟨chosen, each, _⟩ := h.2
  have sound : Sound cat profile raw.anchor g s.keys.val := by
    have walk : ∀ {gs' cs'}, List.Forall₂ (fun g' s' =>
        SetOf sets.val g' s' ∧ Sound cat profile raw.anchor g' s'.keys.val) gs' cs' →
        g ∈ gs' → SetOf sets.val g s →
        Sound cat profile raw.anchor g s.keys.val := by
      intro gs' cs' e
      induction e with
      | nil => intro m; cases m
      | cons one _ ih =>
        intro m fd
        rcases List.mem_cons.mp m with rfl | mem
        · cases Scan.First.unique fd one.1; exact one.2
        · exact ih mem fd
    exact walk each mg found
  rw [h.1, region]; exact sound.below

theorem history_anchored {c inputs outputs last}
    (tr : Trace ClientHistory.Law c inputs outputs last) (empty : c.history.val = []) :
    Anchored last.history.val := by
  refine fun fr mf =>
    held (P := fun fr => ∀ c ∈ fr.contexts.val, ∀ k ∈ c.claims.val, Covers c.anchor k.region.scope)
      tr (fun _ _ p cmp ctx mc k mk => p ctx (cmp.2.2.subset mc) k mk) (by simp [empty]) ?_ fr mf
  rintro i _ cat fr ⟨_, r, _, rfl, h⟩ ctx mc k mk
  obtain ⟨raw, _, proj⟩ := h.2.2.2.2 ctx mc
  exact anchored_of_expands (believed proj) k mk

/-- `Near f` is upward-closed under `Covers`: a covering anchor always speaks
    about everything a covered anchor speaks about. -/
theorem near_mono {f : client.AnchorFilter} {a b : name.Name}
    (cb : Canonical b) (cov : Covers a b) (h : Near f b) : Near f a := by
  have neB := Enforcement.nonempty_parts cb
  cases f with
  | Any => trivial
  | Target t =>
    cases t with
    | Concrete n => exact cov.trans h
    | Wildcard p => exact Reaches.above h cov neB
  | Scope s ps =>
    rcases h with bs | ⟨sb, q, mq, r⟩
    · exact .inl (cov.trans bs)
    · rcases List.prefix_or_prefix_of_prefix cov sb with a_s | s_a
      · exact .inl a_s
      · exact .inr ⟨s_a, q, mq, Reaches.above r cov neB⟩

theorem near_of_eq_path {f : client.AnchorFilter} {a b : name.Name}
    (ca : Canonical a) (cb : Canonical b) (eq : a.path = b.path) :
    Near f a ↔ Near f b := by
  have same := (nameEqualityTrue ca cb).mp (by rw [nameEquality, eq]; simp)
  rw [same]

private theorem compactFrame_some_meta {slot incoming fr fr'}
    (eq : CompactFrame slot incoming fr = some fr') :
    fr'.slot = fr.slot ∧ fr'.stamp = fr.stamp ∧ fr'.profile = fr.profile ∧
    fr'.contexts.val = CompactContexts fr.contexts.val (decide (fr.slot = slot)) incoming := by
  classical
  unfold CompactFrame at eq; dsimp only at eq
  split at eq
  · cases eq
  · cases eq; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem compactFrame_none_iff {slot incoming fr} :
    CompactFrame slot incoming fr = none ↔
      ∀ c ∈ fr.contexts.val, Superseded incoming (decide (fr.slot = slot)) c.anchor := by
  classical
  unfold CompactFrame CompactContexts; dsimp only
  split
  · rename_i hempty
    constructor
    · intro _ c mc
      by_contra h
      have : c ∈ fr.contexts.val.filter (fun x => decide (¬ Superseded incoming (decide (fr.slot = slot)) x.anchor)) :=
        List.mem_filter.mpr ⟨mc, by simp [h]⟩
      rw [hempty] at this; simp at this
    · intro _; rfl
  · rename_i hne
    constructor
    · intro bad; cases bad
    · intro all
      exfalso; apply hne
      rw [List.filter_eq_nil_iff]
      intro c mc; simp [all c mc]

private theorem compact_speaks_in_incoming {h : List client.Frame} {slot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame} {f : client.AnchorFilter}
    (hinc : newFr.contexts.val = incoming)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    (fr : client.Frame) (mf : fr ∈ h) (c : client.Projected) (mc : c ∈ fr.contexts.val)
    (sup : Superseded incoming (decide (fr.slot = slot)) c.anchor) (near : Near f c.anchor) :
    Speaks f newFr := by
  obtain ⟨p, mp, hsup⟩ := sup
  refine ⟨p, by rw [hinc]; exact mp, ?_⟩
  by_cases same : fr.slot = slot
  · simp [same] at hsup
    exact (near_of_eq_path (canonInc p mp) (canonH c (List.mem_flatMap.mpr ⟨fr, mf, mc⟩)) hsup).mpr near
  · simp [same] at hsup
    exact near_mono (canonH c (List.mem_flatMap.mpr ⟨fr, mf, mc⟩)) hsup near

private theorem winner_append_singleton {xs : List client.Frame} {g : client.Frame}
    {f : client.AnchorFilter} {w : Option Std.U64} :
    Winner (xs ++ [g]) f w ↔
      (Speaks f g ∧ w = some g.slot) ∨ (¬ Speaks f g ∧ Winner xs f w) := by
  by_cases sp : Speaks f g
  · simp only [sp, true_and, not_true_eq_false, false_and, or_false]
    have first : Winner (xs ++ [g]) f (some g.slot) :=
      ⟨g, ⟨sp, [], xs.reverse, by simp [List.reverse_append], by simp⟩, rfl⟩
    exact ⟨fun hw => hw.unique first, fun h => h ▸ first⟩
  · simp only [sp, false_and, not_false_eq_true, true_and, false_or]
    cases w with
    | none =>
      unfold Winner
      constructor
      · intro h g mg; exact h g (by simp [mg])
      · intro h g mg
        rcases List.mem_append.mp mg with m | m
        · exact h g m
        · cases List.mem_singleton.mp m; exact sp
    | some t =>
      unfold Winner
      constructor
      · rintro ⟨fr, ⟨frSp, bef, aft, eq, none_⟩, rfl⟩
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at eq
        cases bef with
        | nil => simp only [List.nil_append, List.cons.injEq] at eq; exact (sp (eq.1 ▸ frSp)).elim
        | cons hd tl =>
          simp only [List.cons_append, List.cons.injEq] at eq
          exact ⟨fr, ⟨frSp, tl, aft, eq.2, fun x mx => none_ x (List.mem_cons_of_mem _ mx)⟩, rfl⟩
      · rintro ⟨fr, ⟨frSp, bef, aft, eq, none_⟩, rfl⟩
        refine ⟨fr, ⟨frSp, g :: bef, aft, ?_, fun x mx => ?_⟩, rfl⟩
        · simp [List.reverse_append, eq]
        · rcases List.mem_cons.mp mx with rfl | m
          · exact sp
          · exact none_ x m

/-- Compaction preserves `Winner` exactly. -/
theorem compaction_winner {h : List client.Frame} {slot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (hinc : newFr.contexts.val = incoming)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    (f : client.AnchorFilter) (w : Option Std.U64) :
    Winner (CompactHistory h slot incoming ++ [newFr]) f w ↔ Winner (h ++ [newFr]) f w := by
  rw [winner_append_singleton, winner_append_singleton]
  by_cases sp : Speaks f newFr
  · simp [sp]
  simp only [sp, false_and, not_false_eq_true, true_and, false_or]
  have noSup {fr} (mf : fr ∈ h) {c} (mc : c ∈ fr.contexts.val) (near : Near f c.anchor) :
      ¬ Superseded incoming (decide (fr.slot = slot)) c.anchor := fun sup =>
    sp (compact_speaks_in_incoming hinc canonH canonInc fr mf c mc sup near)
  have speaksIff {fr} (mf : fr ∈ h) :
      (∃ fr', CompactFrame slot incoming fr = some fr' ∧ Speaks f fr') ↔ Speaks f fr := by
    classical
    constructor
    · rintro ⟨fr', eq, c, mc, near⟩
      obtain ⟨_, _, _, hc⟩ := compactFrame_some_meta eq
      rw [hc] at mc
      exact ⟨c, (List.mem_filter.mp mc).1, near⟩
    · rintro ⟨c, mc, near⟩
      have keep : c ∈ CompactContexts fr.contexts.val (decide (fr.slot = slot)) incoming :=
        List.mem_filter.mpr ⟨mc, by simp [noSup mf mc near]⟩
      cases eq : CompactFrame slot incoming fr with
      | none => exact (noSup mf mc near (compactFrame_none_iff.mp eq c mc)).elim
      | some fr' =>
        obtain ⟨_, _, _, hc⟩ := compactFrame_some_meta eq
        exact ⟨fr', rfl, c, by rw [hc]; exact keep, near⟩
  suffices ∀ (xs : List client.Frame), (∀ fr ∈ xs, fr ∈ h) →
      ∀ t, Winner (xs.filterMap (CompactFrame slot incoming)) f t ↔ Winner xs f t from
    this h (fun _ m => m) w
  intro xs sub t
  induction xs using List.reverseRecOn with
  | nil => simp [Winner]
  | append_singleton ys fr ih =>
    have subY : ∀ g ∈ ys, g ∈ h := fun g m => sub g (by simp [m])
    have mf : fr ∈ h := sub fr (by simp)
    rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases eq : CompactFrame slot incoming fr with
    | none =>
      have nsp : ¬ Speaks f fr := fun hs => by
        obtain ⟨fr', eq', _⟩ := (speaksIff mf).mpr hs; rw [eq] at eq'; cases eq'
      simp only [List.append_nil]
      rw [ih subY, winner_append_singleton]; simp [nsp]
    | some fr' =>
      have hmeta := compactFrame_some_meta eq
      have spEq : Speaks f fr' ↔ Speaks f fr :=
        ⟨fun hs => (speaksIff mf).mp ⟨fr', eq, hs⟩,
         fun hs => by obtain ⟨fr'', eq'', hs'⟩ := (speaksIff mf).mpr hs; rw [eq] at eq''; cases eq''; exact hs'⟩
      rw [winner_append_singleton, winner_append_singleton, hmeta.1, spEq, ih subY]

/-- Helper: filtering a split `cb ++ c :: ca` when `c` is kept and no element of
    `cb` matches predicate `Hit` splits the filtered list around `c`. -/
private theorem filter_split_first {α : Type} (keep : α → Bool) (Hit : α → Prop)
    {cb ca : List α} {c : α} (hc : keep c = true) (fc : ∀ x ∈ cb, ¬ Hit x) :
    (cb ++ c :: ca).filter keep = cb.filter keep ++ c :: ca.filter keep ∧
      ∀ x ∈ cb.filter keep, ¬ Hit x := by
  refine ⟨?_, fun x mx => fc x (List.mem_filter.mp mx).1⟩
  rw [List.filter_append, List.filter_cons, hc]; simp

/-- Helper: filtering a list preserves whether it contains an element with `Hit`
    when every element satisfying `Hit` is kept. -/
private theorem filter_exists_iff {α : Type} (keep : α → Bool) (Hit : α → Prop)
    {xs : List α} (kept : ∀ x ∈ xs, Hit x → keep x = true) :
    (∃ x ∈ xs.filter keep, Hit x) ↔ ∃ x ∈ xs, Hit x :=
  ⟨fun ⟨x, mx, hx⟩ => ⟨x, (List.mem_filter.mp mx).1, hx⟩,
   fun ⟨x, mx, hx⟩ => ⟨x, List.mem_filter.mpr ⟨mx, kept x mx hx⟩, hx⟩⟩

/-- Canonical characterization of the newest context at anchor path `p` in slot `t`
    satisfying `Near f`. -/
private def AtPath (xs : List client.Frame) (t : Std.U64) (f : client.AnchorFilter)
    (p : Str) (fr : client.Frame) (c : client.Projected) : Prop :=
  ∃ (bef aft : List client.Frame) (cb ca : List client.Projected),
    xs = bef ++ fr :: aft ∧ fr.slot = t ∧
    fr.contexts.val = cb ++ c :: ca ∧ c.anchor.path = p ∧ Near f c.anchor ∧
    (∀ x ∈ cb, ¬ (x.anchor.path = p ∧ Near f x.anchor)) ∧
    (∀ g ∈ aft, g.slot = t → ∀ x ∈ g.contexts.val, ¬ (x.anchor.path = p ∧ Near f x.anchor))

private theorem newest_at_iff {xs : List client.Frame} {t : Std.U64} {f : client.AnchorFilter}
    {P : client.Frame → Prop} {Q : client.Projected → Prop} :
    (∃ q fr c, Newest xs t f q ∧ xs[q.1]? = some fr ∧ fr.contexts.val[q.2]? = some c ∧ P fr ∧ Q c) ↔
    ∃ p fr c, AtPath xs t f p fr c ∧ P fr ∧ Q c := by
  constructor
  · rintro ⟨⟨i, j⟩, fr, c, ⟨p, ⟨fr', c', ei, ej, st, near, ep⟩, best⟩, ei', ej', pf, qc⟩
    cases ei.symm.trans ei'; cases ej.symm.trans ej'
    obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.mp ei
    obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.mp ej
    refine ⟨p, _, _, ⟨xs.take i, xs.drop (i + 1),
      xs[i].contexts.val.take j, xs[i].contexts.val.drop (j + 1),
      by rw [← List.drop_eq_getElem_cons li, List.take_append_drop], st,
      by rw [← List.drop_eq_getElem_cons lj, List.take_append_drop], ep, near, ?_, ?_⟩, pf, qc⟩
    · intro x mx ⟨xp, xn⟩
      obtain ⟨k, lk, rfl⟩ := List.getElem_of_mem mx
      have klt : k < j := by simp at lk; omega
      have ke : xs[i].contexts.val[k]? = some ((xs[i].contexts.val.take j)[k]) := by
        rw [List.getElem?_eq_getElem (by simp at lk; omega)]; simp
      rcases best (i, k) ⟨xs[i], _, List.getElem?_eq_getElem li, ke, st, xn, xp⟩ with heq | ah
      · cases heq; omega
      · unfold Ahead at ah; omega
    · intro g mg gs x mx ⟨xp, xn⟩
      obtain ⟨k, lk, rfl⟩ := List.getElem_of_mem mg
      obtain ⟨m, lm, rfl⟩ := List.getElem_of_mem mx
      have gi : i + 1 + k < xs.length := by simp at lk; omega
      have ge : xs[i + 1 + k]? = some ((xs.drop (i + 1))[k]) := by
        rw [List.getElem?_eq_getElem gi, List.getElem_drop]
      have xe : ((xs.drop (i + 1))[k]).contexts.val[m]? = some (((xs.drop (i + 1))[k]).contexts.val[m]) :=
        List.getElem?_eq_getElem lm
      rcases best (i + 1 + k, m) ⟨_, _, ge, xe, gs, xn, xp⟩ with heq | ah
      · have := congrArg Prod.fst heq; dsimp only at this; omega
      · unfold Ahead at ah; omega
  · rintro ⟨p, fr, c, ⟨bef, aft, cb, ca, eq, st, ceq, cp, near, firstC, lastF⟩, pf, qc⟩
    have li : bef.length < xs.length := by rw [eq]; simp
    have ei : xs[bef.length]? = some fr := by rw [eq, List.getElem?_append_right (Nat.le_refl _)]; simp
    have lj : cb.length < fr.contexts.val.length := by rw [ceq]; simp
    have ej : fr.contexts.val[cb.length]? = some c := by rw [ceq, List.getElem?_append_right (Nat.le_refl _)]; simp
    refine ⟨(bef.length, cb.length), fr, c, ⟨p, ⟨fr, c, ei, ej, st, near, cp⟩, ?_⟩, ei, ej, pf, qc⟩
    rintro ⟨a, b⟩ ⟨fr', c', ha, hb, st', near', cp'⟩
    dsimp only at ha hb
    rcases Nat.lt_trichotomy a bef.length with lt | rfl | gt
    · exact .inr (.inl lt)
    · cases ei.symm.trans ha
      rcases Nat.lt_trichotomy b cb.length with blt | rfl | bgt
      · exfalso
        have mem : c' ∈ cb := by rw [ceq, List.getElem?_append_left blt] at hb; exact List.mem_of_getElem? hb
        exact firstC c' mem ⟨cp', near'⟩
      · exact .inl rfl
      · exact .inr (.inr ⟨rfl, bgt⟩)
    · exfalso
      have memF : fr' ∈ aft := by
        rw [eq, List.getElem?_append_right (by omega)] at ha
        obtain ⟨d, hd⟩ : ∃ d, a - bef.length = d + 1 := ⟨a - bef.length - 1, by omega⟩
        rw [hd, List.getElem?_cons_succ] at ha
        exact List.mem_of_getElem? ha
      exact lastF fr' memF st' c' (List.mem_of_getElem? hb) ⟨cp', near'⟩

private theorem atPath_meta {xs t f p fr c} (h : AtPath xs t f p fr c) : fr.slot = t := by
  obtain ⟨_, _, _, _, _, st, _⟩ := h; exact st

private theorem atPath_append {xs : List client.Frame} {g : client.Frame}
    {t : Std.U64} {f : client.AnchorFilter} {p : Str} {fr : client.Frame} {c : client.Projected} :
    AtPath (xs ++ [g]) t f p fr c ↔
      (fr = g ∧ g.slot = t ∧ ∃ cb ca, g.contexts.val = cb ++ c :: ca ∧ c.anchor.path = p ∧ Near f c.anchor ∧
        ∀ x ∈ cb, ¬ (x.anchor.path = p ∧ Near f x.anchor)) ∨
      (AtPath xs t f p fr c ∧ (g.slot = t → ∀ x ∈ g.contexts.val, ¬ (x.anchor.path = p ∧ Near f x.anchor))) := by
  constructor
  · rintro ⟨bef, aft, cb, ca, eq, st, ceq, cp, near, fc, lf⟩
    cases aft using List.reverseRecOn with
    | nil =>
      have rev := congrArg List.reverse eq
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.cons.injEq] at rev
      obtain ⟨rfl, _⟩ := rev
      exact .inl ⟨rfl, st, cb, ca, ceq, cp, near, fc⟩
    | append_singleton mid lst =>
      have rev := congrArg List.reverse eq
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.append_assoc] at rev
      have hhead : g = lst := by simpa using congrArg List.head? rev
      have htail : xs.reverse = mid.reverse ++ fr :: bef.reverse := by simpa using congrArg List.tail rev
      subst hhead
      have eqX : bef ++ fr :: mid = xs := by
        have := congrArg List.reverse htail.symm
        simpa [List.reverse_append, List.append_assoc] using this
      exact .inr ⟨⟨bef, mid, cb, ca, eqX.symm, st, ceq, cp, near, fc, fun z mz => lf z (by simp [mz])⟩,
        fun gs x mx => lf g (by simp) gs x mx⟩
  · rintro (⟨rfl, st, cb, ca, ceq, cp, near, fc⟩ | ⟨⟨bef, aft, cb, ca, eq, st, ceq, cp, near, fc, lf⟩, noG⟩)
    · exact ⟨xs, [], cb, ca, by simp, st, ceq, cp, near, fc, by simp⟩
    · refine ⟨bef, aft ++ [g], cb, ca, by simp [eq], st, ceq, cp, near, fc, fun z mz gs x mx => ?_⟩
      rcases List.mem_append.mp mz with m | m
      · exact lf z m gs x mx
      · cases List.mem_singleton.mp m; exact noG gs x mx

/-- Helper: find the first element satisfying a predicate in a list. -/
private theorem first_split {α : Type} (Hit : α → Prop) {xs : List α}
    (hit : ∃ x ∈ xs, Hit x) :
    ∃ cb x0 ca, xs = cb ++ x0 :: ca ∧ Hit x0 ∧ ∀ z ∈ cb, ¬ Hit z := by
  classical
  induction xs with
  | nil => obtain ⟨_, m, _⟩ := hit; simp at m
  | cons hd tl iht =>
    by_cases hh : Hit hd
    · exact ⟨[], hd, tl, rfl, hh, by simp⟩
    · have hit' : ∃ x ∈ tl, Hit x := by
        obtain ⟨x, m, hx⟩ := hit
        exact ⟨x, (List.mem_cons.mp m).resolve_left (fun e => hh (e ▸ hx)), hx⟩
      obtain ⟨cb, x0, ca, ceq, hx0, fc⟩ := iht hit'
      exact ⟨hd :: cb, x0, ca, by rw [ceq]; rfl, hx0,
        fun z mz => (List.mem_cons.mp mz).elim (fun e => e ▸ hh) (fc z)⟩

/-- Generalized core lemma: compaction preserves `Newest` at `(t, f)` whenever
    every context at `(p, Near f)` in slot `t` is kept whenever some frame of `h`
    holds a context at `(p, Near f)` satisfying `Q`. -/
private theorem newest_eq_compacted_if {h : List client.Frame} {slot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (hinc : newFr.contexts.val = incoming)
    {t : Std.U64} {f : client.AnchorFilter}
    (P : client.Frame → Prop) (hP : ∀ a b, a.slot = b.slot → a.stamp = b.stamp → a.profile = b.profile → (P a ↔ P b))
    (Q : client.Projected → Prop)
    (keepPath : ∀ p : Str,
      (newFr.slot = t → ∀ x ∈ incoming, ¬ (x.anchor.path = p ∧ Near f x.anchor)) →
      (∃ fr0 ∈ h, fr0.slot = t ∧ ∃ c ∈ fr0.contexts.val, Q c ∧ c.anchor.path = p ∧ Near f c.anchor) →
      ∀ g ∈ h, g.slot = t → ∀ x ∈ g.contexts.val, x.anchor.path = p → Near f x.anchor →
        ¬ Superseded incoming (decide (g.slot = slot)) x.anchor) :
    (∃ q fr c, Newest (CompactHistory h slot incoming ++ [newFr]) t f q ∧
      (CompactHistory h slot incoming ++ [newFr])[q.1]? = some fr ∧
      fr.contexts.val[q.2]? = some c ∧ P fr ∧ Q c) ↔
    (∃ q fr c, Newest (h ++ [newFr]) t f q ∧
      (h ++ [newFr])[q.1]? = some fr ∧
      fr.contexts.val[q.2]? = some c ∧ P fr ∧ Q c) := by
  classical
  rw [newest_at_iff, newest_at_iff]
  have filter_iff : ∀ (xs : List client.Frame), (∀ g ∈ xs, g ∈ h) →
      ∀ (p : Str), (newFr.slot = t → ∀ x ∈ incoming, ¬ (x.anchor.path = p ∧ Near f x.anchor)) →
      ∀ c, Q c →
      ((∃ fr, AtPath (xs.filterMap (CompactFrame slot incoming)) t f p fr c ∧ P fr) ↔
      (∃ fr, AtPath xs t f p fr c ∧ P fr)) := by
    intro xs sub p noNew c qc
    induction xs using List.reverseRecOn with
    | nil => simp [AtPath]
    | append_singleton ys g ih =>
      have subY : ∀ z ∈ ys, z ∈ h := fun z m => sub z (by simp [m])
      have noDrop (g' : client.Frame) (mg' : g' ∈ ys ++ [g]) (gt : g'.slot = t)
          (x : client.Projected) (mx : x ∈ g'.contexts.val) (xp : x.anchor.path = p) (xn : Near f x.anchor)
          (ex : ∃ fr0 ∈ h, fr0.slot = t ∧ ∃ c0 ∈ fr0.contexts.val, Q c0 ∧ c0.anchor.path = p ∧ Near f c0.anchor) :
          ¬ Superseded incoming (decide (g'.slot = slot)) x.anchor :=
        keepPath p noNew ex g' (sub g' mg') gt x mx xp xn
      have mg : g ∈ h := sub g (by simp)
      rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      cases eq : CompactFrame slot incoming g with
      | none =>
        simp only [List.append_nil]
        have noHit (ex : ∃ fr0 ∈ h, fr0.slot = t ∧ ∃ c0 ∈ fr0.contexts.val, Q c0 ∧ c0.anchor.path = p ∧ Near f c0.anchor) :
            g.slot = t → ∀ x ∈ g.contexts.val, ¬ (x.anchor.path = p ∧ Near f x.anchor) :=
          fun gt x mx ⟨xp, xn⟩ => noDrop g (by simp) gt x mx xp xn ex (compactFrame_none_iff.mp eq x mx)
        rw [ih subY]
        constructor
        · rintro ⟨fr, hap, pf⟩
          obtain ⟨bef, aft, cb, ca, eqL, st, ceq, cp, cn, fc, lf⟩ := hap
          have ex : ∃ fr0 ∈ h, fr0.slot = t ∧ ∃ c0 ∈ fr0.contexts.val, Q c0 ∧ c0.anchor.path = p ∧ Near f c0.anchor := by
            have mf' : fr ∈ ys := by
              have : fr ∈ bef ++ fr :: aft := by simp
              rwa [← eqL] at this
            exact ⟨fr, subY fr mf', st, c, by rw [ceq]; simp, qc, cp, cn⟩
          exact ⟨fr, atPath_append.mpr (.inr ⟨⟨bef, aft, cb, ca, eqL, st, ceq, cp, cn, fc, lf⟩, noHit ex⟩), pf⟩
        · rintro ⟨fr, hap, pf⟩
          rcases atPath_append.mp hap with ⟨rfl, gt, cb, ca, ceq, cp, cn, _⟩ | ⟨hap, _⟩
          · have ex : ∃ fr0 ∈ h, fr0.slot = t ∧ ∃ c0 ∈ fr0.contexts.val, Q c0 ∧ c0.anchor.path = p ∧ Near f c0.anchor :=
              ⟨fr, mg, gt, c, by rw [ceq]; simp, qc, cp, cn⟩
            exact (noHit ex gt c (by rw [ceq]; simp) ⟨cp, cn⟩).elim
          · exact ⟨fr, hap, pf⟩
      | some g' =>
        have hmeta := compactFrame_some_meta eq
        have hPg : P g' ↔ P g := hP g' g hmeta.1 hmeta.2.1 hmeta.2.2.1
        have keptCtx (gt : g.slot = t)
            (ex : ∃ fr0 ∈ h, fr0.slot = t ∧ ∃ c0 ∈ fr0.contexts.val, Q c0 ∧ c0.anchor.path = p ∧ Near f c0.anchor) :
            ∀ x ∈ g.contexts.val, (x.anchor.path = p ∧ Near f x.anchor) →
              decide (¬ Superseded incoming (decide (g.slot = slot)) x.anchor) = true :=
          fun x mx ⟨xp, xn⟩ => by simp [noDrop g (by simp) gt x mx xp xn ex]
        have noG_iff (gt : g.slot = t)
            (ex : ∃ fr0 ∈ h, fr0.slot = t ∧ ∃ c0 ∈ fr0.contexts.val, Q c0 ∧ c0.anchor.path = p ∧ Near f c0.anchor) :
            (∀ x ∈ g'.contexts.val, ¬ (x.anchor.path = p ∧ Near f x.anchor)) ↔
            (∀ x ∈ g.contexts.val, ¬ (x.anchor.path = p ∧ Near f x.anchor)) := by
          have hx := filter_exists_iff (fun x : client.Projected => decide (¬ Superseded incoming (decide (g.slot = slot)) x.anchor))
            (fun x => x.anchor.path = p ∧ Near f x.anchor) (keptCtx gt ex)
          rw [hmeta.2.2.2]; unfold CompactContexts
          exact ⟨fun all x mx hh => by obtain ⟨y, my, hy⟩ := hx.mpr ⟨x, mx, hh⟩; exact all y my hy,
                 fun all x mx hh => by obtain ⟨y, my, hy⟩ := hx.mp ⟨x, mx, hh⟩; exact all y my hy⟩
        have head_iff :
            (g'.slot = t ∧ ∃ cb ca, g'.contexts.val = cb ++ c :: ca ∧ c.anchor.path = p ∧ Near f c.anchor ∧
              ∀ x ∈ cb, ¬ (x.anchor.path = p ∧ Near f x.anchor)) ↔
            (g.slot = t ∧ ∃ cb ca, g.contexts.val = cb ++ c :: ca ∧ c.anchor.path = p ∧ Near f c.anchor ∧
              ∀ x ∈ cb, ¬ (x.anchor.path = p ∧ Near f x.anchor)) := by
          rw [hmeta.1]
          refine and_congr_right fun gt => ?_
          rw [hmeta.2.2.2]; unfold CompactContexts
          constructor
          · rintro ⟨cb', ca', eq', cp, cn, fc'⟩
            have mc : c ∈ g.contexts.val := by
              have : c ∈ g.contexts.val.filter (fun x => decide (¬ Superseded incoming (decide (g.slot = slot)) x.anchor)) := by
                rw [eq']; simp
              exact (List.mem_filter.mp this).1
            have ex : ∃ fr0 ∈ h, fr0.slot = t ∧ ∃ c0 ∈ fr0.contexts.val, Q c0 ∧ c0.anchor.path = p ∧ Near f c0.anchor :=
              ⟨g, mg, gt, c, mc, qc, cp, cn⟩
            have hit : ∃ x ∈ g.contexts.val, x.anchor.path = p ∧ Near f x.anchor := ⟨c, mc, cp, cn⟩
            obtain ⟨cb, x0, ca, ceq, hx0, fc⟩ :=
              first_split (fun x : client.Projected => x.anchor.path = p ∧ Near f x.anchor) hit
            have hx0_keep := keptCtx gt ex x0 (by rw [ceq]; simp) hx0
            obtain ⟨fsplit, ffc⟩ := filter_split_first
              (fun x : client.Projected => decide (¬ Superseded incoming (decide (g.slot = slot)) x.anchor))
              (fun x => x.anchor.path = p ∧ Near f x.anchor) hx0_keep fc
            rw [ceq, fsplit] at eq'
            have mem_split : ∀ {l1 l2 r1 r2 : List client.Projected} {a b : client.Projected},
                l1 ++ a :: r1 = l2 ++ b :: r2 →
                (∀ x ∈ l1, ¬ (x.anchor.path = p ∧ Near f x.anchor)) →
                (∀ x ∈ l2, ¬ (x.anchor.path = p ∧ Near f x.anchor)) →
                (a.anchor.path = p ∧ Near f a.anchor) →
                (b.anchor.path = p ∧ Near f b.anchor) → a = b := by
              intro l1 l2 r1 r2 a b eqL h1 h2 ha hb
              induction l1 generalizing l2 with
              | nil =>
                cases l2 with
                | nil => simp at eqL; exact eqL.1
                | cons y ys => simp at eqL; exact (h2 a (by simp [eqL.1]) ha).elim
              | cons x xs ihs =>
                cases l2 with
                | nil => simp at eqL; exact (h1 b (by simp [← eqL.1]) hb).elim
                | cons y ys =>
                  simp at eqL
                  exact ihs eqL.2 (fun z m => h1 z (by simp [m])) (fun z m => h2 z (by simp [m]))
            have same : x0 = c := mem_split eq' ffc fc' hx0 ⟨cp, cn⟩
            subst same
            exact ⟨cb, ca, ceq, cp, cn, fc⟩
          · rintro ⟨cb, ca, ceq, cp, cn, fc⟩
            have ex : ∃ fr0 ∈ h, fr0.slot = t ∧ ∃ c0 ∈ fr0.contexts.val, Q c0 ∧ c0.anchor.path = p ∧ Near f c0.anchor :=
              ⟨g, mg, gt, c, by rw [ceq]; simp, qc, cp, cn⟩
            have hc_keep := keptCtx gt ex c (by rw [ceq]; simp) ⟨cp, cn⟩
            obtain ⟨fsplit, ffc⟩ := filter_split_first
              (fun x : client.Projected => decide (¬ Superseded incoming (decide (g.slot = slot)) x.anchor))
              (fun x => x.anchor.path = p ∧ Near f x.anchor) hc_keep fc
            exact ⟨_, _, by rw [ceq, fsplit], cp, cn, ffc⟩
        constructor
        · rintro ⟨fr, hap, pf⟩
          rcases atPath_append.mp hap with ⟨rfl, rest⟩ | ⟨hap, noG⟩
          · exact ⟨g, atPath_append.mpr (.inl ⟨rfl, head_iff.mp rest⟩), hPg.mp pf⟩
          · obtain ⟨fr', hap', pf'⟩ := (ih subY).mp ⟨fr, hap, pf⟩
            obtain ⟨bef, aft, cb, ca, eqL, st, ceq, cp, cn, fc, lf⟩ := hap'
            have ex : ∃ fr0 ∈ h, fr0.slot = t ∧ ∃ c0 ∈ fr0.contexts.val, Q c0 ∧ c0.anchor.path = p ∧ Near f c0.anchor :=
              ⟨fr', subY fr' (by rw [eqL]; simp), st, c, by rw [ceq]; simp, qc, cp, cn⟩
            exact ⟨fr', atPath_append.mpr (.inr ⟨⟨bef, aft, cb, ca, eqL, st, ceq, cp, cn, fc, lf⟩,
              fun gt => (noG_iff gt ex).mp (noG (hmeta.1.symm ▸ gt))⟩), pf'⟩
        · rintro ⟨fr, hap, pf⟩
          rcases atPath_append.mp hap with ⟨rfl, rest⟩ | ⟨hap, noG⟩
          · exact ⟨g', atPath_append.mpr (.inl ⟨rfl, head_iff.mpr rest⟩), hPg.mpr pf⟩
          · obtain ⟨bef, aft, cb, ca, eqL, st, ceq, cp, cn, fc, lf⟩ := hap
            have ex : ∃ fr0 ∈ h, fr0.slot = t ∧ ∃ c0 ∈ fr0.contexts.val, Q c0 ∧ c0.anchor.path = p ∧ Near f c0.anchor :=
              ⟨fr, subY fr (by rw [eqL]; simp), st, c, by rw [ceq]; simp, qc, cp, cn⟩
            obtain ⟨fr', hap', pf'⟩ := (ih subY).mpr ⟨fr, ⟨bef, aft, cb, ca, eqL, st, ceq, cp, cn, fc, lf⟩, pf⟩
            exact ⟨fr', atPath_append.mpr (.inr ⟨hap',
              fun gt => (noG_iff (hmeta.1 ▸ gt) ex).mpr (noG (hmeta.1 ▸ gt))⟩), pf'⟩
  constructor
  · rintro ⟨p, fr, c, hap, pf, qc⟩
    rcases atPath_append.mp hap with ⟨rfl, rest⟩ | ⟨hap, noNew⟩
    · exact ⟨p, fr, c, atPath_append.mpr (.inl ⟨rfl, rest⟩), pf, qc⟩
    · have noNew' : newFr.slot = t → ∀ x ∈ incoming, ¬ (x.anchor.path = p ∧ Near f x.anchor) :=
        fun st x mx => noNew st x (by rwa [hinc])
      obtain ⟨fr', hap', pf'⟩ := (filter_iff h (fun _ m => m) p noNew' c qc).mp ⟨fr, hap, pf⟩
      exact ⟨p, fr', c, atPath_append.mpr (.inr ⟨hap', noNew⟩), pf', qc⟩
  · rintro ⟨p, fr, c, hap, pf, qc⟩
    rcases atPath_append.mp hap with ⟨rfl, rest⟩ | ⟨hap, noNew⟩
    · exact ⟨p, fr, c, atPath_append.mpr (.inl ⟨rfl, rest⟩), pf, qc⟩
    · have noNew' : newFr.slot = t → ∀ x ∈ incoming, ¬ (x.anchor.path = p ∧ Near f x.anchor) :=
        fun st x mx => noNew st x (by rwa [hinc])
      obtain ⟨fr', hap', pf'⟩ := (filter_iff h (fun _ m => m) p noNew' c qc).mpr ⟨fr, hap, pf⟩
      exact ⟨p, fr', c, atPath_append.mpr (.inr ⟨hap', noNew⟩), pf', qc⟩

/-- Compaction preserves `AtPath` for every frame `fr` at the winning slot. -/
private theorem newest_eq_compacted {h : List client.Frame} {slot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    {t : Std.U64} {f : client.AnchorFilter}
    (won : Winner (h ++ [newFr]) f (some t))
    (P : client.Frame → Prop) (hP : ∀ a b, a.slot = b.slot → a.stamp = b.stamp → a.profile = b.profile → (P a ↔ P b))
    (Q : client.Projected → Prop) :
    (∃ q fr c, Newest (CompactHistory h slot incoming ++ [newFr]) t f q ∧
      (CompactHistory h slot incoming ++ [newFr])[q.1]? = some fr ∧
      fr.contexts.val[q.2]? = some c ∧ P fr ∧ Q c) ↔
    (∃ q fr c, Newest (h ++ [newFr]) t f q ∧
      (h ++ [newFr])[q.1]? = some fr ∧
      fr.contexts.val[q.2]? = some c ∧ P fr ∧ Q c) :=
  newest_eq_compacted_if hinc P hP Q fun p noNew _ g mg gt x mx xp xn sup => by
    by_cases same : g.slot = slot
    · simp [same] at sup
      obtain ⟨q, mq, qp⟩ := sup
      have qn : Near f q.anchor :=
        (near_of_eq_path (canonInc q mq) (canonH x (List.mem_flatMap.mpr ⟨g, mg, mx⟩)) qp).mpr xn
      exact noNew (by rw [hslot, ← same, gt]) q mq ⟨qp.trans xp, qn⟩
    · have spNew : Speaks f newFr :=
        compact_speaks_in_incoming hinc canonH canonInc g mg x mx sup xn
      have winNew : Winner (h ++ [newFr]) f (some newFr.slot) :=
        ⟨newFr, ⟨spNew, [], h.reverse, by simp, by simp⟩, rfl⟩
      exact same (gt.trans ((Option.some.inj (won.unique winNew)).trans hslot))

/-- Compaction preserves `Says` identically at the winning slot. -/
theorem compaction_says {h : List client.Frame} {slot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    {t : Std.U64} {f : client.AnchorFilter}
    (won : Winner (h ++ [newFr]) f (some t))
    (P : client.Frame → Prop) (hP : ∀ a b, a.slot = b.slot → a.stamp = b.stamp → a.profile = b.profile → (P a ↔ P b))
    (key : Str) (k : client.Claim) :
    Says P (CompactHistory h slot incoming ++ [newFr]) t f key k ↔
    Says P (h ++ [newFr]) t f key k := by
  simpa [Says, and_assoc] using
    newest_eq_compacted hslot hinc canonH canonInc won P hP (fun c => k ∈ c.claims.val ∧ k.key = key)

/-- Compaction preserves `Current` identically at the winning slot. -/
theorem compaction_current {h : List client.Frame} {slot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    {t : Std.U64} {f : client.AnchorFilter}
    (won : Winner (h ++ [newFr]) f (some t))
    (now : freshness.Timestamp) (maximum : context.Profile) :
    Current (CompactHistory h slot incoming ++ [newFr]) now maximum f t ↔
    Current (h ++ [newFr]) now maximum f t := by
  have liveCongr (a b : client.Frame) (_ : a.slot = b.slot) (hs : a.stamp = b.stamp) (hp : a.profile = b.profile) :
      Live now maximum a ↔ Live now maximum b := by
    unfold Live; rw [hs, hp]
  have step := newest_eq_compacted hslot hinc canonH canonInc won (Live now maximum) liveCongr (fun _ => True)
  constructor
  · rintro ⟨q, fr, hnew, ei, live⟩
    have hnew' := hnew
    obtain ⟨p, ⟨fr', c, ei', ej', _, _, _⟩, _⟩ := hnew
    cases ei.symm.trans ei'
    obtain ⟨q', fr'', _, new', ei2, _, live', _⟩ := step.mp ⟨q, fr, c, hnew', ei, ej', live, trivial⟩
    exact ⟨q', fr'', new', ei2, live'⟩
  · rintro ⟨q, fr, hnew, ei, live⟩
    have hnew' := hnew
    obtain ⟨p, ⟨fr', c, ei', ej', _, _, _⟩, _⟩ := hnew
    cases ei.symm.trans ei'
    obtain ⟨q', fr'', _, new', ei2, _, live', _⟩ := step.mpr ⟨q, fr, c, hnew', ei, ej', live, trivial⟩
    exact ⟨q', fr'', new', ei2, live'⟩

private theorem true_congr (a b : client.Frame) (_ : a.slot = b.slot) (_ : a.stamp = b.stamp) (_ : a.profile = b.profile) :
    True ↔ True := Iff.rfl

private theorem live_congr (now : freshness.Timestamp) (maximum : context.Profile)
    (a b : client.Frame) (_ : a.slot = b.slot) (hs : a.stamp = b.stamp) (hp : a.profile = b.profile) :
    Live now maximum a ↔ Live now maximum b := by unfold Live; rw [hs, hp]

/-- Compaction preserves `PointFinding` identically. -/
theorem compaction_point_finding {h : List client.Frame} {slot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    (cat : descriptor.Catalog) (key : Str) (n : name.Name)
    (now : freshness.Timestamp) (maximum : context.Profile) (out : Finding) :
    PointFinding cat (CompactHistory h slot incoming ++ [newFr]) key n now maximum out ↔
    PointFinding cat (h ++ [newFr]) key n now maximum out := by
  unfold PointFinding
  refine exists_congr fun ps => exists_congr fun w => and_congr_right fun _ => ?_
  rw [compaction_winner hinc canonH canonInc]
  refine and_congr_right fun won => ?_
  cases w with
  | none => exact Iff.rfl
  | some t =>
    have sA : ∀ k, Says (fun _ => True) (CompactHistory h slot incoming ++ [newFr]) t (.Target (.Concrete n)) key k ↔
        Says (fun _ => True) (h ++ [newFr]) t (.Target (.Concrete n)) key k :=
      compaction_says hslot hinc canonH canonInc won (fun _ => True) true_congr key
    have sL : ∀ k, Says (Live now maximum) (CompactHistory h slot incoming ++ [newFr]) t (.Target (.Concrete n)) key k ↔
        Says (Live now maximum) (h ++ [newFr]) t (.Target (.Concrete n)) key k :=
      compaction_says hslot hinc canonH canonInc won (Live now maximum) (live_congr now maximum) key
    have samePv : PointVerdict (Says (fun _ => True) (CompactHistory h slot incoming ++ [newFr]) t (.Target (.Concrete n)) key)
          (Says (Live now maximum) (CompactHistory h slot incoming ++ [newFr]) t (.Target (.Concrete n)) key) n =
        PointVerdict (Says (fun _ => True) (h ++ [newFr]) t (.Target (.Concrete n)) key)
          (Says (Live now maximum) (h ++ [newFr]) t (.Target (.Concrete n)) key) n := by
      have eA : Says (fun _ => True) (CompactHistory h slot incoming ++ [newFr]) t (.Target (.Concrete n)) key =
          Says (fun _ => True) (h ++ [newFr]) t (.Target (.Concrete n)) key := funext fun k => propext (sA k)
      have eL : Says (Live now maximum) (CompactHistory h slot incoming ++ [newFr]) t (.Target (.Concrete n)) key =
          Says (Live now maximum) (h ++ [newFr]) t (.Target (.Concrete n)) key := funext fun k => propext (sL k)
      exact congrArg₂ (fun A L => PointVerdict A L n) eA eL
    simp only [samePv]

/-- Compaction preserves `SweepFinding` identically. -/
theorem compaction_sweep_finding {h : List client.Frame} {slot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    (cat : descriptor.Catalog) (key : Str) (q : domain.Pattern)
    (now : freshness.Timestamp) (maximum : context.Profile) (out : Finding) :
    SweepFinding cat (CompactHistory h slot incoming ++ [newFr]) key q now maximum out ↔
    SweepFinding cat (h ++ [newFr]) key q now maximum out := by
  unfold SweepFinding
  refine exists_congr fun ps => exists_congr fun cs => exists_congr fun w => exists_congr fun fixed =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [compaction_winner hinc canonH canonInc]
  refine and_congr_right fun won => and_congr_right fun _ => ?_
  cases w with
  | none => exact Iff.rfl
  | some t =>
    have eA : Says (fun _ => True) (CompactHistory h slot incoming ++ [newFr]) t (.Target (.Wildcard q)) key =
        Says (fun _ => True) (h ++ [newFr]) t (.Target (.Wildcard q)) key :=
      funext fun k => propext (compaction_says hslot hinc canonH canonInc won (fun _ => True) true_congr key k)
    have eL : Says (Live now maximum) (CompactHistory h slot incoming ++ [newFr]) t (.Target (.Wildcard q)) key =
        Says (Live now maximum) (h ++ [newFr]) t (.Target (.Wildcard q)) key :=
      funext fun k => propext (compaction_says hslot hinc canonH canonInc won (Live now maximum) (live_congr now maximum) key k)
    simp only [eA, eL]

/-- Compaction preserves `Holds` identically. -/
theorem compaction_holds {h : List client.Frame} {slot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    (key : Str) (ps : List domain.Pattern) (scope : name.Name) (f : client.AnchorFilter)
    (now : freshness.Timestamp) (maximum : context.Profile) (t : Std.U64) :
    Advice.Holds (CompactHistory h slot incoming ++ [newFr]) key ps scope f now maximum t ↔
    Advice.Holds (h ++ [newFr]) key ps scope f now maximum t := by
  unfold Advice.Holds
  rw [compaction_winner hinc canonH canonInc]
  refine and_congr_right fun won => ?_
  have eA : Says (fun _ => True) (CompactHistory h slot incoming ++ [newFr]) t f key =
      Says (fun _ => True) (h ++ [newFr]) t f key :=
    funext fun k => propext (compaction_says hslot hinc canonH canonInc won (fun _ => True) true_congr key k)
  have eL : Says (Live now maximum) (CompactHistory h slot incoming ++ [newFr]) t f key =
      Says (Live now maximum) (h ++ [newFr]) t f key :=
    funext fun k => propext (compaction_says hslot hinc canonH canonInc won (Live now maximum) (live_congr now maximum) key k)
  rw [eA, eL]

/-- Compaction preserves `Advice.Usable` and `Advice.Listed` (`usable_methods_at`) identically. -/
theorem compaction_usable_and_listed {h : List client.Frame} {slot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    (cat : descriptor.Catalog) (scope : name.Name)
    (now : freshness.Timestamp) (maximum : context.Profile) (ceiling : policy.Ceiling) (m : descriptor.Method) :
    (Advice.Usable cat (CompactHistory h slot incoming ++ [newFr]) scope now maximum m ↔
     Advice.Usable cat (h ++ [newFr]) scope now maximum m) ∧
    (Listed cat (CompactHistory h slot incoming ++ [newFr]) scope now maximum ceiling m ↔
     Listed cat (h ++ [newFr]) scope now maximum ceiling m) := by
  have hu : Advice.Usable cat (CompactHistory h slot incoming ++ [newFr]) scope now maximum m ↔
      Advice.Usable cat (h ++ [newFr]) scope now maximum m := by
    unfold Advice.Usable Meets
    refine and_congr_right fun _ => exists_congr fun t => forall_congr' fun r => imp_congr_right fun _ =>
      imp_congr_right fun _ => and_congr_right fun _ => exists_congr fun ps =>
        and_congr_right fun _ => and_congr_right fun _ =>
          compaction_holds hslot hinc canonH canonInc r.permission.key ps.val scope (.Scope scope ps) now maximum t
  exact ⟨hu, and_congr_right fun _ => and_congr_right fun _ => hu⟩

/-- Compaction preserves `Finds`, `Evaluated`, and `OfferedUnder` (`offer`) identically. -/
theorem compaction_offered {h : List client.Frame} {slot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    (rawBound : (h ++ [newFr]).length < UScalarTy.Usize.size)
    (under : alias.Aliases) (cat : descriptor.Catalog)
    (now : freshness.Timestamp) (maximum : context.Profile)
    (call : request.Call) (ceiling : policy.Ceiling)
    (out : core.result.Result client.Offer client.Unavailable) :
    AdviceOffer.OfferedUnder under
      ⟨cat, ⟨CompactHistory h slot incoming ++ [newFr],
        Nat.lt_of_le_of_lt (by simp; exact CompactHistory.length_le ..) rawBound⟩, now, maximum⟩ call ceiling out ↔
    AdviceOffer.OfferedUnder under ⟨cat, ⟨h ++ [newFr], rawBound⟩, now, maximum⟩ call ceiling out := by
  let sCmp : client.Advice := ⟨cat, ⟨CompactHistory h slot incoming ++ [newFr],
    Nat.lt_of_le_of_lt (by simp; exact CompactHistory.length_le ..) rawBound⟩, now, maximum⟩
  let sRaw : client.Advice := ⟨cat, ⟨h ++ [newFr], rawBound⟩, now, maximum⟩
  have hPoint := compaction_point_finding hslot hinc canonH canonInc cat
  have hSweep := compaction_sweep_finding hslot hinc canonH canonInc cat
  have hFinds (m : descriptor.Method) (c : request.Check) (o : Option (List Finding)) :
      Finds sCmp m now c o ↔ Finds sRaw m now c o := by
    unfold Finds
    cases c.address with
    | Unbound | Unknown => exact Iff.rfl
    | Concrete n => exact exists_congr fun f => and_congr_left fun _ => hPoint c.permission.key n now maximum f
    | Wildcard p => exact or_congr_right (and_congr_right fun _ => exists_congr fun f => and_congr_left fun _ => hSweep c.permission.key p now maximum f)
    | Missing ps =>
      refine or_congr_right (and_congr_right fun _ => exists_congr fun fs => and_congr_left fun _ => ?_)
      have hR : Ranged cat sCmp.history.val c.permission.key now maximum =
          Ranged cat sRaw.history.val c.permission.key now maximum := by
        funext rng f; exact propext (exists_congr fun g => and_congr_left fun _ => hSweep c.permission.key rng now maximum g)
      rw [hR]
  have hEval (m : descriptor.Method) (cs : List request.Check) (v : client.Verdict) :
      Evaluated sCmp m cs ceiling now v ↔ Evaluated sRaw m cs ceiling now v := by
    unfold Evaluated Gives.Pick
    refine or_congr_right (and_congr_right fun _ => or_congr ?_ ?_)
    · exact and_congr_left fun _ => exists_congr fun c => and_congr_right fun _ => hFinds m c none
    · exact exists_congr fun found => and_congr_left fun _ => by
        have : (fun c fs => Finds sCmp m now c (some fs)) = (fun c fs => Finds sRaw m now c (some fs)) :=
          funext fun c => funext fun fs => propext (hFinds m c (some fs))
        rw [this]
  have hSingle (m : descriptor.Method) (p : request.Plan) (it : request.Item) (v : client.Verdict) :
      AdviceOffer.Single sCmp m p ceiling it v ↔ AdviceOffer.Single sRaw m p ceiling it v := by
    unfold AdviceOffer.Single Gives.Pick; exact or_congr_right (and_congr_right fun _ => or_congr_right (and_congr_right fun _ => hEval m _ v))
  have hWhole (m : descriptor.Method) (p : request.Plan) (v : client.Verdict) :
      AdviceOffer.Whole sCmp m p ceiling v ↔ AdviceOffer.Whole sRaw m p ceiling v := by
    unfold AdviceOffer.Whole Gives.Pick
    exact or_congr_right (and_congr_right fun _ => or_congr_right (and_congr_right fun _ =>
      exists_congr fun w => and_congr_left fun _ => hEval m _ w))
  have hItems (m : descriptor.Method) (p : request.Plan) (o : client.Offer) :
      AdviceOffer.Items sCmp m p ceiling o ↔ AdviceOffer.Items sRaw m p ceiling o := by
    unfold AdviceOffer.Items Gives.Pick
    refine exists_congr fun v => and_congr ?_ ?_
    · exact or_congr_right (and_congr_right fun _ => hEval m _ v)
    · refine or_congr_right (and_congr_right fun _ => or_congr_right (and_congr_right fun _ =>
        or_congr_right (and_congr_right fun _ => exists_congr fun vs => and_congr_left fun _ => ?_)))
      have : AdviceOffer.Single sCmp m p ceiling = AdviceOffer.Single sRaw m p ceiling :=
        funext fun it => funext fun w => propext (hSingle m p it w)
      rw [this]
  have hPlanned (m : descriptor.Method) (p : request.Plan) (o : client.Offer) :
      AdviceOffer.Planned sCmp m p ceiling o ↔ AdviceOffer.Planned sRaw m p ceiling o := by
    unfold AdviceOffer.Planned Gives.Pick
    exact or_congr (and_congr_right fun _ => hItems m p o)
      (and_congr_right fun _ => exists_congr fun v => and_congr_left fun _ => hWhole m p v)
  unfold AdviceOffer.OfferedUnder
  refine exists_congr fun found => and_congr_right fun _ => ?_
  cases found with
  | none => exact Iff.rfl
  | some m =>
    refine exists_congr fun w => and_congr_right fun _ => ?_
    cases w with
    | some _ => exact Iff.rfl
    | none =>
      unfold AdviceOffer.Answered AdviceOffer.Carried
      cases m.disposition <;> try exact Iff.rfl
      unfold Gives.Pick
      refine or_congr_right (and_congr_right fun _ => exists_congr fun plan => and_congr_right fun _ => ?_)
      cases plan with
      | none => exact Iff.rfl
      | some p => exact exists_congr fun o => and_congr_left fun _ => hPlanned m p o

private theorem later_iff_lt_of_era {n : Nat} {xs : List client.Frame} (era : EraScoped n xs)
    {t t' : Std.U64} (ht : ∃ fr ∈ xs, fr.slot = t) :
    Later xs t' t ↔ (∃ fr ∈ xs, fr.slot = t') ∧ t.val < t'.val := by
  constructor
  · rintro ⟨bef, fr, aft, eq, hfr, none_⟩
    refine ⟨⟨fr, by rw [eq]; simp, hfr⟩, ?_⟩
    obtain ⟨f0, m0, hf0⟩ := ht
    have f0InBef : f0 ∈ bef := by
      rw [eq] at m0
      exact (List.mem_append.mp m0).resolve_right (fun m => none_ f0 m hf0)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem f0InBef
    have fi : i < xs.length := by rw [eq]; simp; omega
    have fj : bef.length < xs.length := by rw [eq]; simp
    have hle := era.2.1 i bef.length fi fj (by omega)
    have e1 : xs[i] = bef[i] := by simp [eq, List.getElem_append_left hi]
    have e2 : xs[bef.length] = fr := by simp [eq]
    rw [e1, e2, hf0, hfr] at hle
    have hne : t ≠ t' := fun e => none_ fr List.mem_cons_self (hfr.trans e.symm)
    have : t.val ≠ t'.val := fun e => hne (UScalar.val_inj e)
    omega
  · rintro ⟨⟨fr, mf, hfr⟩, lt⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mf
    refine ⟨xs.take i, xs[i], xs.drop (i + 1),
      by rw [← List.drop_eq_getElem_cons hi, List.take_append_drop], hfr, ?_⟩
    intro g mg bad
    have gInDrop : g ∈ xs.drop i := by rwa [List.drop_eq_getElem_cons hi]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem gInDrop
    have idx : i + j < xs.length := by simp at hj; omega
    have hle := era.2.1 i (i + j) hi idx (by omega)
    have eqG : (xs.drop i)[j] = xs[i + j] := by rw [List.getElem_drop]
    rw [eqG] at bad; rw [hfr, bad] at hle; omega

private theorem reaches_mono {p : domain.Pattern} {a b : name.Name}
    (cb : Canonical b) (cov : Covers a b) (r : Reaches p b) : Reaches p a :=
  Reaches.above r cov (Enforcement.nonempty_parts cb)

private theorem within_mono_clip {ps : List domain.Pattern} {scope : name.Name} {holes : List name.Name}
    {a b : name.Name} (cov : Covers a b) (w : Within ps scope holes b) : Within ps scope holes a := by
  obtain ⟨p, mp, x, real, bd, cx, sx, out⟩ := w
  exact ⟨p, mp, x, real, bd, (name_path_mono.mp cov).trans cx, sx, out⟩

private theorem era_append_new {nextSlot slot : Std.U64} {h : List client.Frame} {newFr : client.Frame}
    (era : EraScoped nextSlot.val h) (hslot : newFr.slot = slot)
    (leSlot : ∀ fr ∈ h, fr.slot.val ≤ slot.val)
    (sameSlotTok : ∀ fr ∈ h, fr.slot = slot → fr.stamp.token = newFr.stamp.token)
    (slotLt : slot.val < nextSlot.val) :
    EraScoped nextSlot.val (h ++ [newFr]) := by
  refine ⟨fun fr m => ?_, fun i j hi hj le => ?_, fun i j hi hj eq => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact era.1 fr m
    · cases List.mem_singleton.mp m; rw [hslot]; exact slotLt
  · simp at hi hj
    by_cases li : i < h.length <;> by_cases lj : j < h.length
    · rw [List.getElem_append_left li, List.getElem_append_left lj]; exact era.2.1 i j li lj le
    · rw [List.getElem_append_left li, List.getElem_append_right (by omega)]
      simp [show j - h.length = 0 by omega, hslot]; exact leSlot h[i] (List.getElem_mem li)
    · omega
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp [show i - h.length = 0 by omega, show j - h.length = 0 by omega]
  · simp at hi hj
    by_cases li : i < h.length <;> by_cases lj : j < h.length
    · rw [List.getElem_append_left li, List.getElem_append_left lj] at eq ⊢; exact era.2.2 i j li lj eq
    · rw [List.getElem_append_left li, List.getElem_append_right (by omega)] at eq ⊢
      simp [show j - h.length = 0 by omega, hslot] at eq ⊢
      exact sameSlotTok h[i] (List.getElem_mem li) eq
    · rw [List.getElem_append_right (by omega), List.getElem_append_left lj] at eq ⊢
      simp [show i - h.length = 0 by omega, hslot] at eq ⊢
      exact (sameSlotTok h[j] (List.getElem_mem lj) eq.symm).symm
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp [show i - h.length = 0 by omega, show j - h.length = 0 by omega]

private theorem compaction_overtaken {h : List client.Frame} {slot nextSlot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (era : EraScoped nextSlot.val h) (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (leSlot : ∀ fr ∈ h, fr.slot.val ≤ slot.val)
    (sameSlotTok : ∀ fr ∈ h, fr.slot = slot → fr.stamp.token = newFr.stamp.token)
    (slotLt : slot.val < nextSlot.val)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    {t : Std.U64} (htCmp : ∃ fr ∈ CompactHistory h slot incoming ++ [newFr], fr.slot = t)
    (ps : List domain.Pattern) (k : client.Claim) :
    Overtaken (CompactHistory h slot incoming ++ [newFr]) t ps k ↔ Overtaken (h ++ [newFr]) t ps k := by
  have eraRaw := era_append_new era hslot leSlot sameSlotTok slotLt
  have eraCmp : EraScoped nextSlot.val (CompactHistory h slot incoming ++ [newFr]) :=
    era_append_new (era.compact slot incoming) hslot
      (fun fr m => by obtain ⟨o, mo, hs, _⟩ := CompactHistory.from_orig m; rw [hs]; exact leSlot o mo)
      (fun fr m eq => by obtain ⟨o, mo, hs, ht', _⟩ := CompactHistory.from_orig m; rw [ht']; exact sameSlotTok o mo (hs ▸ eq))
      slotLt
  have htRaw : ∃ fr ∈ h ++ [newFr], fr.slot = t := by
    obtain ⟨fr, m, eq⟩ := htCmp
    rcases List.mem_append.mp m with m' | m'
    · obtain ⟨o, mo, hs, _⟩ := CompactHistory.from_orig m'
      exact ⟨o, List.mem_append_left _ mo, hs.symm.trans eq⟩
    · cases List.mem_singleton.mp m'; exact ⟨newFr, by simp, eq⟩
  constructor
  · rintro ⟨t', late, fr, mf, hfr, c, mc, reach, within⟩
    have tLt := ((later_iff_lt_of_era eraCmp htCmp).mp late).2
    have memRaw : ∃ fr0 ∈ h ++ [newFr], fr0.slot = t' ∧ c ∈ fr0.contexts.val := by
      rcases List.mem_append.mp mf with m | m
      · obtain ⟨orig, om, hs, _, _, sub⟩ := CompactHistory.from_orig m
        exact ⟨orig, List.mem_append_left _ om, hs.symm.trans hfr, sub.subset mc⟩
      · cases List.mem_singleton.mp m; exact ⟨newFr, by simp, hfr, mc⟩
    obtain ⟨fr0, mf0, hfr0, mc0⟩ := memRaw
    exact ⟨t', (later_iff_lt_of_era eraRaw htRaw).mpr ⟨⟨fr0, mf0, hfr0⟩, tLt⟩, fr0, mf0, hfr0, c, mc0, reach, within⟩
  · rintro ⟨t', late, fr, mf, hfr, c, mc, reach, within⟩
    have tLt := ((later_iff_lt_of_era eraRaw htRaw).mp late).2
    have supOvertakes {p} (mp : p ∈ incoming) (hsup : if decide (fr.slot = slot) then p.anchor.path = c.anchor.path else Covers p.anchor c.anchor)
        (mfr : fr ∈ h) (mcfr : c ∈ fr.contexts.val) :
        Overtaken (CompactHistory h slot incoming ++ [newFr]) t ps k := by
      have tLtS : t.val < slot.val := Nat.lt_of_lt_of_le tLt (hfr ▸ leSlot fr mfr)
      refine ⟨slot, (later_iff_lt_of_era eraCmp htCmp).mpr ⟨⟨newFr, by simp, hslot⟩, tLtS⟩, newFr, by simp, hslot, p, by rw [hinc]; exact mp, ?_, ?_⟩
      · by_cases same : fr.slot = slot
        · simp [same] at hsup
          have eqN := (nameEqualityTrue (canonInc p mp) (canonH c (List.mem_flatMap.mpr ⟨fr, mfr, mcfr⟩))).mp (by rw [nameEquality, hsup]; simp)
          rwa [eqN]
        · simp [same] at hsup
          obtain ⟨pat, mpat, hr⟩ := reach
          exact ⟨pat, mpat, reaches_mono (canonH c (List.mem_flatMap.mpr ⟨fr, mfr, mcfr⟩)) hsup hr⟩
      · by_cases same : fr.slot = slot
        · simp [same] at hsup
          have eqN := (nameEqualityTrue (canonInc p mp) (canonH c (List.mem_flatMap.mpr ⟨fr, mfr, mcfr⟩))).mp (by rw [nameEquality, hsup]; simp)
          rwa [eqN]
        · simp [same] at hsup
          exact within_mono_clip hsup within
    rcases List.mem_append.mp mf with m | m
    · cases eq : CompactFrame slot incoming fr with
      | some fr' =>
        have hmeta := compactFrame_some_meta eq
        have mf' : fr' ∈ CompactHistory h slot incoming ++ [newFr] :=
          List.mem_append_left _ (List.mem_filterMap.mpr ⟨fr, m, eq⟩)
        by_cases kept : ¬ Superseded incoming (decide (fr.slot = slot)) c.anchor
        · have mc' : c ∈ fr'.contexts.val := by
            classical
            rw [hmeta.2.2.2]; exact List.mem_filter.mpr ⟨mc, by simp [kept]⟩
          exact ⟨t', (later_iff_lt_of_era eraCmp htCmp).mpr ⟨⟨fr', mf', hmeta.1.trans hfr⟩, tLt⟩,
            fr', mf', hmeta.1.trans hfr, c, mc', reach, within⟩
        · push Not at kept
          obtain ⟨p, mp, hsup⟩ := kept
          exact supOvertakes mp hsup m mc
      | none =>
        obtain ⟨p, mp, hsup⟩ := compactFrame_none_iff.mp eq c mc
        exact supOvertakes mp hsup m mc
    · cases List.mem_singleton.mp m
      exact ⟨t', (later_iff_lt_of_era eraCmp htCmp).mpr ⟨⟨newFr, by simp, hfr⟩, tLt⟩, newFr, by simp, hfr, c, mc, reach, within⟩

/-- A dropped context in an older slot `< slot` makes every claim anchored in it
    that has a legal target `Overtaken` by `newFr`. -/
private theorem dropped_claim_overtaken {h : List client.Frame} {slot nextSlot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (era : EraScoped nextSlot.val h) (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (leSlot : ∀ fr ∈ h, fr.slot.val ≤ slot.val)
    (sameSlotTok : ∀ fr ∈ h, fr.slot = slot → fr.stamp.token = newFr.stamp.token)
    (slotLt : slot.val < nextSlot.val)
    {fr : client.Frame} (mfr : fr ∈ h) (ltSlot : fr.slot.val < slot.val)
    {c : client.Projected} (_mc : c ∈ fr.contexts.val)
    (sup : Superseded incoming false c.anchor)
    {ps : List domain.Pattern} {k : client.Claim}
    (anch : Covers c.anchor k.region.scope)
    (target : ∃ p ∈ ps, ∃ y, Realizes p y ∧ BoundedPath y ∧ Inside k.region y) :
    Overtaken (h ++ [newFr]) fr.slot ps k := by
  have eraRaw := era_append_new era hslot leSlot sameSlotTok slotLt
  obtain ⟨p, mp, cov⟩ := sup
  obtain ⟨pat, mpat, y, real, bd, scY, holesY⟩ := target
  have pY : Region.namePath p.anchor <+: y :=
    ((name_path_mono.mp cov).trans (name_path_mono.mp anch)).trans scY
  have rp : Reaches pat p.anchor :=
    ((reaches_with_valid_ids_iff_realizes pat p.anchor).mpr ⟨y, real, pY, bd⟩).1
  exact ⟨slot, (later_iff_lt_of_era eraRaw ⟨fr, List.mem_append_left _ mfr, rfl⟩).mpr
    ⟨⟨newFr, by simp, hslot⟩, ltSlot⟩,
    newFr, by simp, hslot, p, by rw [hinc]; exact mp,
    ⟨pat, mpat, rp⟩, ⟨pat, mpat, y, real, bd, pY, scY, holesY⟩⟩

/-- Compaction preserves `Proved` (used by root `allowed_keys` and `discover`)
    when claims are anchored at their contexts (`Anchored`). -/
theorem compaction_proved {h : List client.Frame} {slot nextSlot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (era : EraScoped nextSlot.val h) (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (incNe : incoming ≠ [])
    (leSlot : ∀ fr ∈ h, fr.slot.val ≤ slot.val)
    (sameSlotTok : ∀ fr ∈ h, fr.slot = slot → fr.stamp.token = newFr.stamp.token)
    (slotLt : slot.val < nextSlot.val)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    (anch : Anchored (h ++ [newFr]))
    (key : Str) (ps : List domain.Pattern) (now : freshness.Timestamp)
    (maximum : context.Profile) (r : domain.Region) :
    Proved (CompactHistory h slot incoming ++ [newFr]) key ps now maximum r ↔
    Proved (h ++ [newFr]) key ps now maximum r := by
  let hCmp := CompactHistory h slot incoming ++ [newFr]
  let hRaw := h ++ [newFr]
  have eraRaw := era_append_new era hslot leSlot sameSlotTok slotLt
  have eraCmp : EraScoped nextSlot.val hCmp :=
    era_append_new (era.compact slot incoming) hslot
      (fun fr m => by obtain ⟨o, mo, hs, _⟩ := CompactHistory.from_orig m; rw [hs]; exact leSlot o mo)
      (fun fr m eq => by obtain ⟨o, mo, hs, ht', _⟩ := CompactHistory.from_orig m; rw [ht']; exact sameSlotTok o mo (hs ▸ eq))
      slotLt
  have slotSp : Speaks .Any newFr := by
    obtain ⟨p, mp⟩ := List.exists_mem_of_ne_nil incoming incNe
    exact ⟨p, by rw [hinc]; exact mp, trivial⟩
  have winSlotRaw : Winner hRaw .Any (some slot) :=
    ⟨newFr, ⟨slotSp, [], h.reverse, by simp [hRaw], by simp⟩, hslot⟩
  have notOvertaken_says {t : Std.U64} {k : client.Claim}
      (ltS : t.val < slot.val) (noOv : ¬ Overtaken hRaw t ps k)
      (P : client.Frame → Prop) (hP : ∀ a b, a.slot = b.slot → a.stamp = b.stamp → a.profile = b.profile → (P a ↔ P b))
      (l : client.Claim) (hits : ∃ p ∈ ps, ∃ y, Realizes p y ∧ BoundedPath y ∧ Inside k.region y ∧ Inside l.region y) :
      Says P hCmp t .Any key l ↔ Says P hRaw t .Any key l := by
    have toQ (xs : List client.Frame) :
        Says P xs t .Any key l ↔
        ∃ q fr c, Newest xs t .Any q ∧ xs[q.1]? = some fr ∧ fr.contexts.val[q.2]? = some c ∧
          P fr ∧ (l ∈ c.claims.val ∧ l.key = key) := by
      simp [Says]
    rw [toQ, toQ]
    refine newest_eq_compacted_if hinc P hP (fun c => l ∈ c.claims.val ∧ l.key = key) ?_
    rintro p _ ⟨fr0, mfr0, hfr0, c0, mc0, ⟨hl0, _⟩, cp0, _⟩ g mg gt x mx xp _ sup
    have ne : g.slot ≠ slot := fun e => by have := congrArg UScalar.val (gt.symm.trans e); omega
    simp [ne] at sup
    obtain ⟨p0, mp0, cov⟩ := sup
    have eqAnchor : x.anchor = c0.anchor :=
      (nameEqualityTrue (canonH x (List.mem_flatMap.mpr ⟨g, mg, mx⟩))
        (canonH c0 (List.mem_flatMap.mpr ⟨fr0, mfr0, mc0⟩))).mp (by rw [nameEquality, xp, cp0]; simp)
    rw [eqAnchor] at cov
    obtain ⟨pat, mpat, y, real, bd, ik, il⟩ := hits
    have anchL := anch fr0 (List.mem_append_left _ mfr0) c0 mc0 l hl0
    have p0Y : Region.namePath p0.anchor <+: y :=
      ((name_path_mono.mp cov).trans (name_path_mono.mp anchL)).trans il.1
    have rp0 : Reaches pat p0.anchor :=
      ((reaches_with_valid_ids_iff_realizes pat p0.anchor).mpr ⟨y, real, p0Y, bd⟩).1
    exact noOv ⟨slot,
      (later_iff_lt_of_era eraRaw ⟨fr0, List.mem_append_left _ mfr0, hfr0⟩).mpr ⟨⟨newFr, by simp, hslot⟩, ltS⟩,
      newFr, by simp [hRaw], hslot, p0, by rw [hinc]; exact mp0,
      ⟨pat, mpat, rp0⟩, ⟨pat, mpat, y, real, bd, p0Y, ik.1, ik.2⟩⟩
  have saysRaw_at_slot (P : client.Frame → Prop) (hP : ∀ a b, a.slot = b.slot → a.stamp = b.stamp → a.profile = b.profile → (P a ↔ P b))
      (l : client.Claim) : Says P hCmp slot .Any key l ↔ Says P hRaw slot .Any key l :=
    compaction_says hslot hinc canonH canonInc winSlotRaw P hP key l
  constructor
  · rintro ⟨t, k, said, ⟨kind, inter, noDeny, noOv⟩, rfl⟩
    have htCmp : ∃ fr ∈ hCmp, fr.slot = t := by
      obtain ⟨_, fr, _, ⟨_, ⟨fr', _, ei, _, hfr, _⟩, _⟩, _⟩ := said
      exact ⟨fr', List.mem_of_getElem? ei, hfr⟩
    have leS : t.val ≤ slot.val := by
      obtain ⟨fr, mf, hfr⟩ := htCmp
      rcases List.mem_append.mp mf with m | m
      · obtain ⟨o, mo, hs, _⟩ := CompactHistory.from_orig m; rw [← hfr, hs]; exact leSlot o mo
      · cases List.mem_singleton.mp m; rw [← hfr, hslot]
    have noOvRaw : ¬ Overtaken hRaw t ps k := fun ov =>
      noOv ((compaction_overtaken era hslot hinc leSlot sameSlotTok slotLt canonH canonInc htCmp ps k).mpr ov)
    by_cases eqS : t = slot
    · subst eqS
      refine ⟨t, k, (saysRaw_at_slot (Live now maximum) (live_congr now maximum) k).mp said,
        ⟨kind, inter, fun ⟨l, sl, lk, mt⟩ => noDeny ⟨l, (saysRaw_at_slot (fun _ => True) true_congr l).mpr sl, lk, mt⟩, noOvRaw⟩, rfl⟩
    · have ltS : t.val < slot.val := by have : t.val ≠ slot.val := fun e => eqS (UScalar.val_inj e); omega
      obtain ⟨pat, mpat, y, real, scY, bd, holesY⟩ := inter
      have kHits : ∃ p ∈ ps, ∃ y, Realizes p y ∧ BoundedPath y ∧ Inside k.region y ∧ Inside k.region y :=
        ⟨pat, mpat, y, real, bd, ⟨scY, holesY⟩, ⟨scY, holesY⟩⟩
      exact ⟨t, k, (notOvertaken_says ltS noOvRaw (Live now maximum) (live_congr now maximum) k kHits).mp said,
        ⟨kind, ⟨pat, mpat, y, real, scY, bd, holesY⟩, fun ⟨l, sl, lk, mt⟩ => noDeny ⟨l, (notOvertaken_says ltS noOvRaw (fun _ => True) true_congr l mt).mpr sl, lk, mt⟩, noOvRaw⟩, rfl⟩
  · rintro ⟨t, k, said, ⟨kind, inter, noDeny, noOv⟩, rfl⟩
    have htRaw : ∃ fr ∈ hRaw, fr.slot = t := by
      obtain ⟨_, fr, _, ⟨_, ⟨fr', _, ei, _, hfr, _⟩, _⟩, _⟩ := said
      exact ⟨fr', List.mem_of_getElem? ei, hfr⟩
    have leS : t.val ≤ slot.val := by
      obtain ⟨fr, mf, hfr⟩ := htRaw
      rcases List.mem_append.mp mf with m | m
      · rw [← hfr]; exact leSlot fr m
      · cases List.mem_singleton.mp m; rw [← hfr, hslot]
    by_cases eqS : t = slot
    · subst eqS
      have htCmp : ∃ fr ∈ hCmp, fr.slot = t := ⟨newFr, by simp [hCmp], hslot⟩
      have noOvCmp : ¬ Overtaken hCmp t ps k := fun ov =>
        noOv ((compaction_overtaken era hslot hinc leSlot sameSlotTok slotLt canonH canonInc htCmp ps k).mp ov)
      exact ⟨t, k, (saysRaw_at_slot (Live now maximum) (live_congr now maximum) k).mpr said,
        ⟨kind, inter, fun ⟨l, sl, lk, mt⟩ => noDeny ⟨l, (saysRaw_at_slot (fun _ => True) true_congr l).mp sl, lk, mt⟩, noOvCmp⟩, rfl⟩
    · have ltS : t.val < slot.val := by have : t.val ≠ slot.val := fun e => eqS (UScalar.val_inj e); omega
      obtain ⟨pat, mpat, y, real, scY, bd, holesY⟩ := inter
      have said' := said
      obtain ⟨⟨i, j⟩, fr, c, ⟨_, ⟨fr', c', ei, ej, st, _, _⟩, _⟩, ei', ej', _, mk, _⟩ := said
      cases ei.symm.trans ei'; cases ej.symm.trans ej'
      have mfRaw : fr ∈ hRaw := List.mem_of_getElem? ei
      have mcRaw : c ∈ fr.contexts.val := List.mem_of_getElem? ej
      have htCmp : ∃ fr' ∈ hCmp, fr'.slot = t := by
        rcases List.mem_append.mp mfRaw with m | m
        · have notSup : ¬ Superseded incoming false c.anchor := fun sup =>
            noOv (st ▸ dropped_claim_overtaken era hslot hinc leSlot sameSlotTok slotLt m (st ▸ ltS) mcRaw sup
              (anch fr mfRaw c mcRaw k mk) ⟨pat, mpat, y, real, bd, scY, holesY⟩)
          cases eq : CompactFrame slot incoming fr with
          | none => exact (notSup (by have := compactFrame_none_iff.mp eq c mcRaw; simp [show fr.slot ≠ slot from st ▸ eqS] at this; exact this)).elim
          | some fr' =>
            have hmeta := compactFrame_some_meta eq
            exact ⟨fr', List.mem_append_left _ (List.mem_filterMap.mpr ⟨fr, m, eq⟩), hmeta.1.trans st⟩
        · cases List.mem_singleton.mp m; exact (eqS (st.symm.trans hslot)).elim
      have noOvCmp : ¬ Overtaken hCmp t ps k := fun ov =>
        noOv ((compaction_overtaken era hslot hinc leSlot sameSlotTok slotLt canonH canonInc htCmp ps k).mp ov)
      have kHits : ∃ p ∈ ps, ∃ y, Realizes p y ∧ BoundedPath y ∧ Inside k.region y ∧ Inside k.region y :=
        ⟨pat, mpat, y, real, bd, ⟨scY, holesY⟩, ⟨scY, holesY⟩⟩
      exact ⟨t, k, (notOvertaken_says ltS noOv (Live now maximum) (live_congr now maximum) k kHits).mpr said',
        ⟨kind, ⟨pat, mpat, y, real, scY, bd, holesY⟩, fun ⟨l, sl, lk, mt⟩ => noDeny ⟨l, (notOvertaken_says ltS noOv (fun _ => True) true_congr l mt).mp sl, lk, mt⟩, noOvCmp⟩, rfl⟩

/-- Compaction preserves `KeyProved`, `KeyList`, `Keys` (`allowed_keys`),
    `Somewhere`, `Reachable`, and `Discoverable` (`discover`). -/
theorem compaction_keys_and_discoverable {h : List client.Frame} {slot nextSlot : Std.U64}
    {incoming : List client.Projected} {newFr : client.Frame}
    (era : EraScoped nextSlot.val h) (hslot : newFr.slot = slot) (hinc : newFr.contexts.val = incoming)
    (incNe : incoming ≠ [])
    (leSlot : ∀ fr ∈ h, fr.slot.val ≤ slot.val)
    (sameSlotTok : ∀ fr ∈ h, fr.slot = slot → fr.stamp.token = newFr.stamp.token)
    (slotLt : slot.val < nextSlot.val)
    (canonH : ∀ c ∈ Advice.Contexts h, Canonical c.anchor)
    (canonInc : ∀ c ∈ incoming, Canonical c.anchor)
    (anch : Anchored (h ++ [newFr]))
    (cat : descriptor.Catalog) (now : freshness.Timestamp) (maximum : context.Profile) :
    (∀ target out, Advice.Keys cat (CompactHistory h slot incoming ++ [newFr]) now maximum target out ↔
      Advice.Keys cat (h ++ [newFr]) now maximum target out) ∧
    (∀ ceiling m, Discoverable cat (CompactHistory h slot incoming ++ [newFr]) now maximum ceiling m ↔
      Discoverable cat (h ++ [newFr]) now maximum ceiling m) := by
  have hProved := compaction_proved era hslot hinc incNe leSlot sameSlotTok slotLt canonH canonInc anch
  have hKeyProved (target : name.Name) (e : descriptor.Key) :
      KeyProved (CompactHistory h slot incoming ++ [newFr]) now maximum target e ↔
      KeyProved (h ++ [newFr]) now maximum target e := by
    unfold KeyProved
    exact or_congr
      (and_congr_right fun _ => exists_congr fun r => hProved e.permission.key e.patterns.val now maximum r)
      (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun t =>
        compaction_holds hslot hinc canonH canonInc e.permission.key e.patterns.val target (.Scope target e.patterns) now maximum t)
  constructor
  · intro target out
    unfold Advice.Keys Gives.Pick
    refine or_congr_right (and_congr_right fun _ => exists_congr fun w => ?_)
    rw [compaction_winner hinc canonH canonInc]
    refine and_congr_right fun won => ?_
    cases w with
    | none => exact Iff.rfl
    | some t =>
      have hKL : KeyList cat (CompactHistory h slot incoming ++ [newFr]) now maximum target =
          KeyList cat (h ++ [newFr]) now maximum target := by
        funext ks; apply propext; unfold KeyList
        exact and_congr_right fun _ => forall_congr' fun k =>
          iff_congr Iff.rfl (exists_congr fun e => and_congr_right fun _ =>
            and_congr_left fun _ => hKeyProved target e)
      simp only [hKL, compaction_current hslot hinc canonH canonInc won now maximum]
  · intro ceiling m
    unfold Discoverable Reachable Somewhere
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun r => imp_congr_right fun _ => imp_congr_right fun _ =>
        exists_congr fun ps => and_congr_right fun _ => and_congr_right fun _ =>
          exists_congr fun reg => hProved r.permission.key ps now maximum reg

/-! ## 3. Eviction exactness and non-resurrection -/

/-- Any prefix drop that never splits a slot preserves winning slots that survive
    and maps evicted winning slots to `none` (never reviving an older slot). -/
theorem drop_whole_slots_winner {n : Nat} {h : List client.Frame} (_era : EraScoped n h)
    {k : Nat} (whole : ∀ a ∈ h.take k, ∀ b ∈ h.drop k, a.slot ≠ b.slot)
    (f : client.AnchorFilter) (t : Std.U64) (win : Winner h f (some t)) :
    ((∃ fr ∈ h.drop k, fr.slot = t) → Winner (h.drop k) f (some t)) ∧
    ((∀ fr ∈ h.drop k, fr.slot ≠ t) → Winner (h.drop k) f none) := by
  obtain ⟨fr, ⟨frSp, bef, aft, eq, none_⟩, rfl⟩ := win
  have hrev : h = aft.reverse ++ fr :: bef.reverse := by
    have := congrArg List.reverse eq; simpa using this
  constructor
  · rintro ⟨g, mg, gs⟩
    have aftGe : k ≤ aft.reverse.length := by
      by_contra lt
      have hidx : aft.reverse.length < k := Nat.lt_of_not_ge lt
      have frInTake : fr ∈ h.take k := by
        rw [List.mem_iff_getElem?]
        refine ⟨aft.reverse.length, ?_⟩
        rw [List.getElem?_take_of_lt hidx, hrev, List.getElem?_append_right (Nat.le_refl _)]; simp
      exact whole fr frInTake g mg gs.symm
    have kept : h.drop k = aft.reverse.drop k ++ fr :: bef.reverse := by
      rw [hrev, List.drop_append_of_le_length aftGe]
    refine ⟨fr, ⟨frSp, bef, (aft.reverse.drop k).reverse, ?_, none_⟩, rfl⟩
    rw [kept, List.reverse_append]; simp
  · intro gone g mg gs
    have kGt : aft.reverse.length < k := by
      by_contra le
      have frInDrop : fr ∈ h.drop k := by
        rw [hrev, List.drop_append_of_le_length (Nat.le_of_not_lt le)]; simp
      exact gone fr frInDrop rfl
    have gInBef : g ∈ bef.reverse := by
      have hd : k - aft.reverse.length = (k - aft.reverse.length - 1) + 1 := by omega
      have : h.drop k = bef.reverse.drop (k - aft.reverse.length - 1) := by
        rw [hrev, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hd, List.drop_succ_cons]
        exact congrArg (fun n => bef.reverse.drop n) (Nat.add_sub_cancel ..).symm
      rw [this] at mg
      exact List.mem_of_mem_drop mg
    exact none_ g (List.mem_reverse.mp gInBef) gs

private theorem expiredPrefixGo_firstLive (h : List client.Frame) (now : freshness.Timestamp) (i : Nat)
    (lt : expiredPrefixGo h now i < h.length) :
    ∃ fr ∈ h.drop (expiredPrefixGo h now i),
      fr.slot = (h[expiredPrefixGo h now i]'lt).slot ∧
      EarlierInstant now fr.stamp.expires := by
  unfold expiredPrefixGo at lt ⊢
  split at lt
  · rename_i hi
    split at lt
    · rename_i live
      simp only [hi, live, ↓reduceDIte, ↓reduceIte]
      have hsLe := slotStart_le h h[i].slot i
      have hiInDrop : h[i] ∈ h.drop (SlotStart h h[i].slot i) := by
        rw [List.mem_iff_getElem?]
        exact ⟨i - SlotStart h h[i].slot i, by
          rw [List.getElem?_drop, show SlotStart h h[i].slot i +
            (i - SlotStart h h[i].slot i) = i by omega, List.getElem?_eq_getElem hi]⟩
      have slotEq : (h[SlotStart h h[i].slot i]'lt).slot = h[i].slot := by
        by_cases eq : SlotStart h h[i].slot i = i
        · simp [eq]
        · exact slotStart_same h h[i].slot i
            (SlotStart h h[i].slot i) (Nat.le_refl _) (by omega)
            _ (List.getElem?_eq_getElem lt)
      exact ⟨h[i], hiInDrop, slotEq.symm, live⟩
    · rename_i exp
      simp only [hi, exp, ↓reduceDIte, ↓reduceIte]
      exact expiredPrefixGo_firstLive h now (i + 1) lt
  · omega
termination_by h.length - i

/-- **Eviction exactness and non-resurrection (`evict_expired`).** Every removed
    frame is expired, slots are dropped whole, the first surviving slot (if any)
    contains a live frame, all metadata (`floor`, `subject`, `loaded_etag`,
    `issued`, `invalid_through`, `next_slot`) is preserved, and evicted winners
    become `none` instead of reviving older slots. -/
theorem evict_expired_exact {c now removed next} (state : WellState c)
    (h : EvictsExpired c now (removed, next)) :
    (∀ fr ∈ c.history.val.take removed.val, ¬ EarlierInstant now fr.stamp.expires) ∧
    (∀ a ∈ c.history.val.take removed.val, ∀ b ∈ next.history.val, a.slot ≠ b.slot) ∧
    (∀ hlt : removed.val < c.history.val.length,
      ∃ fr ∈ next.history.val, fr.slot = (c.history.val[removed.val]'hlt).slot ∧
        EarlierInstant now fr.stamp.expires) ∧
    next.floor = c.floor ∧ next.subject = c.subject ∧ next.loaded_etag = c.loaded_etag ∧
    next.issued = c.issued ∧ next.invalid_through = c.invalid_through ∧
    next.next_slot = c.next_slot ∧
    (∀ f t, Winner c.history.val f (some t) →
      ((∃ fr ∈ next.history.val, fr.slot = t) → Winner next.history.val f (some t)) ∧
      ((∀ fr ∈ next.history.val, fr.slot ≠ t) → Winner next.history.val f none)) := by
  have remEq : removed.val = ExpiredPrefix c.history.val now := h.1
  have nextEq : next = { c with history := ⟨c.history.val.drop removed.val,
      Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩ } := h.2
  have histEq : next.history.val = c.history.val.drop removed.val := by rw [nextEq]
  have whole : ∀ a ∈ c.history.val.take removed.val, ∀ b ∈ c.history.val.drop removed.val, a.slot ≠ b.slot := by
    rw [remEq]; exact expired_prefix_whole_slots state.slots now
  refine ⟨by rw [remEq]; exact expired_prefix_all_expired c.history.val now,
    by rw [histEq]; exact whole,
    fun lt => by
      have lt' : ExpiredPrefix c.history.val now < c.history.val.length := remEq ▸ lt
      obtain ⟨fr, mf, eq, lv⟩ := expiredPrefixGo_firstLive c.history.val now 0 lt'
      exact ⟨fr, by rw [histEq, remEq]; exact mf, by
        have hidx : expiredPrefixGo c.history.val now 0 = removed.val := remEq.symm
        simpa [hidx] using eq, lv⟩,
    by rw [nextEq], by rw [nextEq], by rw [nextEq],
    by rw [nextEq], by rw [nextEq], by rw [nextEq],
    fun f t win => by rw [histEq]; exact drop_whole_slots_winner state.slots whole f t win⟩

private theorem retainSlotsPrefixGo_whole_slots {n : Nat} {h : List client.Frame} (era : EraScoped n h)
    (maxSlots : Nat) (z : maxSlots ≠ 0) (i distinct : Nat) (lastSlot : Option Std.U64) (hi : i ≤ h.length)
    (hnone : lastSlot = none → distinct = 0)
    (hlast : ∀ s, lastSlot = some s → ∀ m, i ≤ m → ∀ (hml : m < h.length), s.val ≤ (h[m]'hml).slot.val)
    (hprev : ∀ s, lastSlot = some s → ∃ m, i ≤ m ∧ ∃ (hml : m < h.length), (h[m]'hml).slot = s) :
    ∀ a ∈ h.take (retainSlotsPrefixGo h maxSlots i distinct lastSlot),
    ∀ b ∈ h.drop (retainSlotsPrefixGo h maxSlots i distinct lastSlot), a.slot ≠ b.slot := by
  cases i with
  | zero => simp [retainSlotsPrefixGo]
  | succ j =>
    unfold retainSlotsPrefixGo
    have hj : j < h.length := by omega
    rw [List.getElem?_eq_getElem hj]; dsimp only
    by_cases same : lastSlot = some h[j].slot
    · rw [ite_eq_left same]
      exact retainSlotsPrefixGo_whole_slots era maxSlots z j distinct lastSlot (by omega)
        (fun hn => by rw [hn] at same; cases same)
        (fun s hs m hm hml => by
          cases hs.symm.trans same
          by_cases mj : m = j
          · subst mj; exact Nat.le_refl _
          · exact hlast h[j].slot same m (by omega) hml)
        (fun s hs => by cases hs.symm.trans same; exact ⟨j, Nat.le_refl _, hj, rfl⟩)
    · rw [ite_eq_right same]
      by_cases full : distinct = maxSlots
      · rw [ite_eq_left full]
        intro a ma b mb eq
        obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ma
        obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem mb
        have la : ia < j + 1 := by simp at hia; omega
        have lb : j + 1 + ib < h.length := by simp at hib; omega
        have le1 : h[ia].slot.val ≤ h[j].slot.val := era.2.1 ia j (by omega) hj (by omega)
        cases lastSlot with
        | none => exact z (full.symm.trans (hnone rfl))
        | some s =>
          obtain ⟨ms, hms1, hms2, hmsEq⟩ := hprev s rfl
          have le2 : h[j].slot.val ≤ h[ms].slot.val := era.2.1 j ms hj hms2 (by omega)
          have neS : h[j].slot.val ≠ s.val := fun e => same (by rw [UScalar.val_inj e])
          have ltS : h[j].slot.val < s.val := by rw [hmsEq] at le2; omega
          have le3 : s.val ≤ h[j + 1 + ib].slot.val := hlast s rfl (j + 1 + ib) (by omega) lb
          have : (h.take (j + 1))[ia].slot.val = (h.drop (j + 1))[ib].slot.val := congrArg UScalar.val eq
          simp at this; omega
      · rw [ite_eq_right full]
        exact retainSlotsPrefixGo_whole_slots era maxSlots z j (distinct + 1) (some h[j].slot) (by omega)
          (fun hn => by cases hn)
          (fun s hs m hm hml => by
            cases Option.some.inj hs
            by_cases mj : m = j
            · subst mj; exact Nat.le_refl _
            · exact era.2.1 j m hj hml (by omega))
          (fun s hs => by cases Option.some.inj hs; exact ⟨j, Nat.le_refl _, hj, rfl⟩)
termination_by i

/-- Whole-slot boundary of `retainSlotsPrefixGo` under `EraScoped`. -/
theorem retain_slots_prefix_whole_slots {n : Nat} {h : List client.Frame} (era : EraScoped n h)
    (maxSlots : Nat) :
    ∀ a ∈ h.take (RetainSlotsPrefix h maxSlots), ∀ b ∈ h.drop (RetainSlotsPrefix h maxSlots), a.slot ≠ b.slot := by
  unfold RetainSlotsPrefix
  by_cases z : maxSlots = 0
  · simp [z]
  rw [ite_eq_right z]
  exact retainSlotsPrefixGo_whole_slots era maxSlots z h.length 0 none (Nat.le_refl _) (fun _ => rfl) (by simp) (by simp)

private theorem retainSlotsPrefixGo_count_exact {n : Nat} {h : List client.Frame} (era : EraScoped n h)
    (maxSlots i distinct : Nat) (lastSlot : Option Std.U64) (hi : i ≤ h.length) (dle : distinct ≤ maxSlots)
    (seen : List Std.U64) (hseenLen : seen.length = distinct) (hseenNd : seen.Nodup)
    (hnone : lastSlot = none → seen = [])
    (hseenMem : ∀ s, s ∈ seen ↔ ∃ m, i ≤ m ∧ ∃ (hml : m < h.length), (h[m]'hml).slot = s)
    (hlast : ∀ s, lastSlot = some s → ∀ m, i ≤ m → ∀ (hml : m < h.length), s.val ≤ (h[m]'hml).slot.val)
    (hprev : ∀ s, lastSlot = some s → ∃ m, i ≤ m ∧ ∃ (hml : m < h.length), (h[m]'hml).slot = s)
    (ts' : List Std.U64) (hrec : Recent (h.drop (retainSlotsPrefixGo h maxSlots i distinct lastSlot)) ts') :
    ts'.length ≤ maxSlots ∧ (0 < retainSlotsPrefixGo h maxSlots i distinct lastSlot → ts'.length = maxSlots) := by
  have ndTs : ts'.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hrec.order.imp fun {a b} lt e => by subst e; exact Later.irrefl lt
  have finish (k : Nat) (hge : i ≤ k) (hrec' : Recent (h.drop k) ts') :
      ts'.length ≤ maxSlots ∧ (k = i → distinct = maxSlots → ts'.length = maxSlots) := by
    have sub : ts' ⊆ seen := fun s hs => by
      obtain ⟨fr, mf, rfl⟩ := (hrec'.are s).mp hs
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem mf
      exact (hseenMem _).mpr ⟨k + m, by omega, by simp at hm; omega, by simp⟩
    have le := ndTs.length_le_of_subset sub
    refine ⟨by omega, fun hki hd => ?_⟩
    subst hki
    have subRev : seen ⊆ ts' := fun s hs => by
      obtain ⟨m, h1, h2, eq⟩ := (hseenMem s).mp hs
      exact (hrec'.are s).mpr ⟨h[m], by
        rw [List.mem_iff_getElem?]
        exact ⟨m - k, by rw [List.getElem?_drop, show k + (m - k) = m by omega, List.getElem?_eq_getElem h2]⟩, eq⟩
    have ge := hseenNd.length_le_of_subset subRev
    omega
  cases i with
  | zero =>
    simp only [retainSlotsPrefixGo] at hrec ⊢
    exact ⟨(finish 0 (Nat.zero_le _) hrec).1, fun h0 => by omega⟩
  | succ j =>
    unfold retainSlotsPrefixGo at hrec ⊢
    have hj : j < h.length := by omega
    rw [List.getElem?_eq_getElem hj] at hrec ⊢; dsimp only at hrec ⊢
    by_cases same : lastSlot = some h[j].slot
    · rw [ite_eq_left same] at hrec ⊢
      exact retainSlotsPrefixGo_count_exact era maxSlots j distinct lastSlot (by omega) dle seen hseenLen hseenNd
        (fun hn => by rw [hn] at same; cases same)
        (fun s => ⟨fun ms => let ⟨m, h1, h2, eq⟩ := (hseenMem s).mp ms; ⟨m, by omega, h2, eq⟩,
          fun ⟨m, h1, h2, eq⟩ => by
            by_cases mj : m = j
            · subst mj; obtain ⟨mp, hp1, hp2, peq⟩ := hprev h[m].slot same
              exact (hseenMem s).mpr ⟨mp, hp1, hp2, peq.trans eq⟩
            · exact (hseenMem s).mpr ⟨m, by omega, h2, eq⟩⟩)
        (fun s hs m h1 h2 => by
          cases hs.symm.trans same
          by_cases mj : m = j
          · subst mj; exact Nat.le_refl _
          · exact hlast _ same m (by omega) h2)
        (fun s hs => by cases hs.symm.trans same; exact ⟨j, Nat.le_refl _, hj, rfl⟩) ts' hrec
    · rw [ite_eq_right same] at hrec ⊢
      by_cases full : distinct = maxSlots
      · rw [ite_eq_left full] at hrec ⊢
        exact ⟨(finish (j + 1) (Nat.le_refl _) hrec).1, fun _ => (finish (j + 1) (Nat.le_refl _) hrec).2 rfl full⟩
      · rw [ite_eq_right full] at hrec ⊢
        have notSeen : h[j].slot ∉ seen := by
          intro ms
          cases lastSlot with
          | none => rw [hnone rfl] at ms; simp at ms
          | some s =>
            obtain ⟨m, h1, h2, eq⟩ := (hseenMem _).mp ms
            obtain ⟨mp, hp1, hp2, peq⟩ := hprev s rfl
            have l1 := era.2.1 j mp hj hp2 (by omega)
            have l2 := hlast s rfl m h1 h2
            rw [peq] at l1; rw [eq] at l2
            exact same (congrArg some (UScalar.val_inj (by omega)))
        exact retainSlotsPrefixGo_count_exact era maxSlots j (distinct + 1) (some h[j].slot) (by omega) (by omega)
          (h[j].slot :: seen) (by simp [hseenLen]) (List.nodup_cons.mpr ⟨notSeen, hseenNd⟩)
          (fun hn => by cases hn)
          (fun s => ⟨fun ms => (List.mem_cons.mp ms).elim (fun e => ⟨j, Nat.le_refl _, hj, e.symm⟩)
              (fun m => let ⟨i', h1, h2, eq⟩ := (hseenMem s).mp m; ⟨i', by omega, h2, eq⟩),
            fun ⟨m, h1, h2, eq⟩ => by
              by_cases mj : m = j
              · subst mj; exact List.mem_cons.mpr (.inl eq.symm)
              · exact List.mem_cons.mpr (.inr ((hseenMem s).mpr ⟨m, by omega, h2, eq⟩))⟩)
          (fun s hs m h1 h2 => by
            cases Option.some.inj hs
            by_cases mj : m = j
            · subst mj; exact Nat.le_refl _
            · exact era.2.1 j m hj h2 (by omega))
          (fun s hs => by cases Option.some.inj hs; exact ⟨j, Nat.le_refl _, hj, rfl⟩) ts' hrec
termination_by i

/-- **Eviction exactness and non-resurrection (`retain_slots`).** Whole oldest
    slots are dropped, at most `maxSlots` distinct slots remain (and exactly
    `maxSlots` whenever any frame was dropped), all metadata (`floor`, `subject`,
    `loaded_etag`, `issued`, `invalid_through`, `next_slot`) is preserved, and
    evicted winners become `none` instead of reviving older slots. -/
theorem retain_slots_exact {c maxSlots removed next} (state : WellState c)
    (h : RetainsSlots c maxSlots (removed, next)) :
    (∀ a ∈ c.history.val.take removed.val, ∀ b ∈ next.history.val, a.slot ≠ b.slot) ∧
    (maxSlots.val = 0 → next.history.val = []) ∧
    (∀ ts : List Std.U64, Recent next.history.val ts →
      ts.length ≤ maxSlots.val ∧ (0 < removed.val → ts.length = maxSlots.val)) ∧
    next.floor = c.floor ∧ next.subject = c.subject ∧ next.loaded_etag = c.loaded_etag ∧
    next.issued = c.issued ∧ next.invalid_through = c.invalid_through ∧
    next.next_slot = c.next_slot ∧
    (∀ f t, Winner c.history.val f (some t) →
      ((∃ fr ∈ next.history.val, fr.slot = t) → Winner next.history.val f (some t)) ∧
      ((∀ fr ∈ next.history.val, fr.slot ≠ t) → Winner next.history.val f none)) := by
  have remEq : removed.val = RetainSlotsPrefix c.history.val maxSlots.val := h.1
  have nextEq : next = { c with history := ⟨c.history.val.drop removed.val,
      Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩ } := h.2
  have histEq : next.history.val = c.history.val.drop removed.val := by rw [nextEq]
  have whole : ∀ a ∈ c.history.val.take removed.val, ∀ b ∈ c.history.val.drop removed.val, a.slot ≠ b.slot := by
    rw [remEq]; exact retain_slots_prefix_whole_slots state.slots maxSlots.val
  have countExact : ∀ ts : List Std.U64,
      Recent (c.history.val.drop (RetainSlotsPrefix c.history.val maxSlots.val)) ts →
      ts.length ≤ maxSlots.val ∧ (0 < RetainSlotsPrefix c.history.val maxSlots.val → ts.length = maxSlots.val) := by
    intro ts rec
    unfold RetainSlotsPrefix at rec ⊢
    by_cases z : maxSlots.val = 0
    · rw [ite_eq_left z, List.drop_length] at rec
      cases ts with
      | nil => exact ⟨Nat.zero_le _, fun _ => z.symm⟩
      | cons s _ => obtain ⟨_, m, _⟩ := (rec.are s).mp List.mem_cons_self; simp at m
    rw [ite_eq_right z] at rec ⊢
    exact retainSlotsPrefixGo_count_exact state.slots maxSlots.val c.history.val.length 0 none (Nat.le_refl _) (Nat.zero_le _) [] rfl .nil
      (fun _ => rfl) (fun _ => ⟨by simp, fun ⟨_, h1, h2, _⟩ => by omega⟩) (by simp) (by simp) ts rec
  refine ⟨by rw [histEq]; exact whole,
    fun hz => by rw [histEq, remEq, RetainSlotsPrefix, ite_eq_left hz, List.drop_length],
    fun ts rec => by
      have := countExact ts (by rwa [← remEq, ← histEq])
      rwa [← remEq] at this,
    by rw [nextEq], by rw [nextEq], by rw [nextEq],
    by rw [nextEq], by rw [nextEq], by rw [nextEq],
    fun f t win => by rw [histEq]; exact drop_whole_slots_winner state.slots whole f t win⟩

#print axioms trace_frontier
#print axioms floor_tracks_latest_delivery
#print axioms intervening_token_separates
#print axioms same_token_reuses_iff
#print axioms compaction_winner
#print axioms compaction_point_finding
#print axioms compaction_sweep_finding
#print axioms compaction_holds
#print axioms compaction_usable_and_listed
#print axioms compaction_offered
#print axioms compaction_proved
#print axioms compaction_keys_and_discoverable
#print axioms evict_expired_exact
#print axioms retain_slots_exact
end AuthzProof.ClientEra
