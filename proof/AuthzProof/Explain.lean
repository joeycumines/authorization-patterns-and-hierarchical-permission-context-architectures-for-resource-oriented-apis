module
public import AuthzProof.FlowState
public import AuthzProof.Verdict

/-! §4.3. The denials of one call. The operation has a verdict of its own, and so has each item of a batch.
    An item's refusal shows in its slot only in partial mode. An atomic batch never names an item. -/
@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Grants

/-- The same call in other words. A step after an `if` is written once in each branch. -/
theorem via {β γ : Type} {V : γ → β → Prop} {x y : Result γ} {P : β → Prop} (same : x = y) (h : Gives V y P) :
    Gives V x P := same ▸ h

abbrev FirstSlot : Std.Usize := ⟨0, by decide⟩

def DeniedSlot (s : Option server.Status) : Prop :=
  ∃ status message key resource, s = some status ∧ status.failure = .Single (.Denied message key resource)

theorem denied_slot (s : Option server.Status) : Tests (is_denial s) (DeniedSlot s) := by
  cases s with
  | none => exact ⟨false, rfl, by simp [DeniedSlot]⟩
  | some s =>
    obtain ⟨failure, domain, alerts⟩ := s
    cases failure with
    | AllFailed _ _ => exact ⟨false, rfl, by simp [DeniedSlot]⟩
    | Single refusal =>
      cases refusal <;> first | exact ⟨true, rfl, by simp [DeniedSlot]⟩ | exact ⟨false, rfl, by simp [DeniedSlot]⟩

def VerdictOf (p : Pending) : Option Std.Usize → Verdict
  | none => p.verdict
  | some i => (p.verdicts.val[i.val]?).getD NoVerdict

/-- What an operation's own hidden alias would have answered if it had led nowhere, for a partial batch whose items may
    not contradict it (§4.3). -/
def OperationFallback (p : Pending) : Option server.Status :=
  if p.partial then
    if p.verdict.concealed then p.verdict.reason
    else if p.op_hides_missing then some (Handler.absent p.domain)
    else none
  else none

theorem operation_fallback (p : Pending) :
    Pending.operation_fallback p = .ok (OperationFallback p) := by
  unfold Pending.operation_fallback OperationFallback
  cases p.partial with
  | false => rfl
  | true =>
    simp only [ite_true, verdict_is_concealed, bind_ok]
    cases p.verdict.concealed with
    | true =>
      simp only [ite_true, verdict_cause, bind_ok]
      cases p.verdict.reason with
      | none => rfl
      | some d => simp [Handler.statusClone]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases p.op_hides_missing with
      | false => rfl
      | true => simp [alloc.string.String.deref, alloc.string.String.as_str, Handler.missing]

/-- In partial mode a refused item shows its denial, or the operation's hidden-alias fallback if any. -/
def Shown (p : Pending) (i : Std.Usize) : Pending :=
  match p.partial, (VerdictOf p (some i)).said with
  | true, some denial => {p with statuses := p.statuses.set i (some ((OperationFallback p).getD denial))}
  | _, _ => p

def WithVerdict (p : Pending) (v : Verdict) : Option Std.Usize → Pending
  | none => {p with verdict := v}
  | some i => Shown {p with verdicts := p.verdicts.set i v} i

/-- A cause is known. Alone it refuses nothing. -/
def Explained (p : Pending) (item : Option Std.Usize) (group : Std.U8) (order : Std.Usize) (denial : server.Status) :
    Pending := WithVerdict p ((VerdictOf p item).with group order denial) item

/-- An atomic batch that refuses an item still finishes the operation's own checks first. -/
def Deferring (p : Pending) : Option Std.Usize → Pending
  | none => p
  | some _ => if p.partial then p else {p with refuse_after := some p.outer}

def RefuseNow (p : Pending) (item : Option Std.Usize) : Pending :=
  WithVerdict (Deferring p item) {VerdictOf p item with refused := true} item

/-- What was found may refuse the call or the item now. -/
def Decided (p : Pending) (v : Verdict) (item : Option Std.Usize) : Pending :=
  WithVerdict (if v.refused then Deferring p item else p) v item

def MissNow (p : Pending) (item : Option Std.Usize) : Pending := Decided p (VerdictOf p item).missed item
def ConcealNow (p : Pending) (item : Option Std.Usize) : Pending := Decided p (VerdictOf p item).veiled item

theorem shown_verdict (p : Pending) (i : Std.Usize) (item) : VerdictOf (Shown p i) item = VerdictOf p item := by
  unfold Shown; split <;> cases item <;> rfl

theorem deferring_verdict (p item x) : VerdictOf (Deferring p item) x = VerdictOf p x := by
  unfold Deferring; split
  · rfl
  · split <;> cases x <;> rfl

/-- Changing the verdict of one item leaves every other as it was. -/
theorem with_verdict_of (p : Pending) (v : Verdict) (item x) :
    VerdictOf (WithVerdict p v item) x = VerdictOf p x ∨ x = item ∧ VerdictOf (WithVerdict p v item) x = v := by
  cases item with
  | none => cases x with
    | none => exact .inr ⟨rfl, rfl⟩
    | some j => exact .inl rfl
  | some i =>
    unfold WithVerdict
    dsimp only
    rw [shown_verdict]
    cases x with
    | none => exact .inl rfl
    | some j =>
      by_cases same : i = j
      · subst same
        unfold VerdictOf
        dsimp only
        rw [Slice.set_val]
        by_cases lt : i.val < p.verdicts.val.length
        · right; rw [List.getElem?_set_self lt]; exact ⟨rfl, rfl⟩
        · left; rw [List.set_eq_of_length_le (Nat.le_of_not_lt lt)]
      · left
        unfold VerdictOf
        dsimp only
        rw [Slice.set_val, List.getElem?_set_ne (fun e => same (UScalar.val_inj e))]

theorem decided_of (p : Pending) (v : Verdict) (item x) :
    VerdictOf (Decided p v item) x = VerdictOf p x ∨ x = item ∧ VerdictOf (Decided p v item) x = v := by
  unfold Decided
  have := with_verdict_of (if v.refused then Deferring p item else p) v item x
  have same : VerdictOf (if v.refused then Deferring p item else p) x = VerdictOf p x := by
    split
    · exact deferring_verdict ..
    · rfl
  rwa [same] at this

theorem decided_call (p : Pending) (v : Verdict) : Decided p v none = {p with verdict := v} := by
  unfold Decided
  by_cases h : v.refused = true
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]; rfl

/-- What a call changes while it explains and refuses. -/
structure Judged (p q : Pending) : Prop where
  same : q = {p with
    verdict := q.verdict, verdicts := q.verdicts, statuses := q.statuses, refuse_after := q.refuse_after}
  verdicts : q.verdicts.val.length = p.verdicts.val.length
  statuses : q.statuses.val.length = p.statuses.val.length

theorem Judged.refl (p : Pending) : Judged p p := ⟨rfl, rfl, rfl⟩
theorem Judged.trans {p q r : Pending} (a : Judged p q) (b : Judged q r) : Judged p r :=
  ⟨by rw [b.same, a.same], b.verdicts.trans a.verdicts, b.statuses.trans a.statuses⟩

theorem shown_judged (p : Pending) (i : Std.Usize) : Judged p (Shown p i) := by
  unfold Shown; split
  · exact ⟨rfl, rfl, by simp⟩
  · exact .refl p

theorem with_verdict_judged (p : Pending) (v : Verdict) (item : Option Std.Usize) : Judged p (WithVerdict p v item) := by
  cases item with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some i => exact Judged.trans (q := {p with verdicts := p.verdicts.set i v}) ⟨rfl, by simp, rfl⟩ (shown_judged _ i)

theorem explained_judged (p item group order denial) : Judged p (Explained p item group order denial) :=
  with_verdict_judged ..

theorem deferring_judged (p item) : Judged p (Deferring p item) := by
  cases item with
  | none => exact .refl p
  | some i => unfold Deferring; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem refused_judged (p item) : Judged p (RefuseNow p item) := (deferring_judged ..).trans (with_verdict_judged ..)

theorem decided_judged (p v item) : Judged p (Decided p v item) := by
  refine Judged.trans ?_ (with_verdict_judged ..)
  split
  · exact deferring_judged ..
  · exact .refl p

/-- An item has a verdict, a status and an effect in its own slot. -/
structure Placed (p : Pending) (item : Option Std.Usize) : Prop where
  verdict : InSlot p.verdicts.val.length item
  status : InSlot p.statuses.val.length item
  effect : InSlot p.effects.val.length item

theorem Judged.placed {p q item} (h : Judged p q) (at_ : Placed p item) : Placed q item :=
  ⟨h.verdicts ▸ at_.verdict, h.statuses ▸ at_.status, by rw [h.same]; exact at_.effect⟩

theorem Aligned.placed {p item} (h : Aligned p) (slot : InSlot p.statuses.val.length item) : Placed p item :=
  ⟨h.order ▸ slot, slot, fun i e => h.effects.elim (fun none_ => absurd (slot i e) (by simp [none_])) fun same => same ▸ slot i e⟩

private theorem publish {p : Pending} {i : Std.Usize} (at_ : Placed p (some i)) :
    Pending.publish p i = .ok (Shown p i) := by
  have ltV := at_.verdict i rfl
  have ltS := at_.status i rfl
  unfold Pending.publish Shown VerdictOf
  cases p.partial with
  | false => rfl
  | true =>
    simp only [ite_true, Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt p.verdicts i ltV, bind_ok,
      verdict_refusal, List.getElem?_eq_getElem ltV, Option.getD_some]
    cases p.verdicts.val[i.val].said with
    | none => rfl
    | some denial =>
      simp only [operation_fallback, bind_ok]
      cases OperationFallback p <;>
        simp [Handler.statusClone, Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt p.statuses i ltS]

theorem explain {p : Pending} {item} (at_ : Placed p item) (group : Std.U8) (order : Std.Usize) (denial : server.Status) :
    Pending.explain p item group order denial = .ok (Explained p item group order denial) := by
  cases item with
  | none => simp [Pending.explain, verdict_add, Explained, WithVerdict, VerdictOf]
  | some i =>
    have lt := at_.verdict i rfl
    simp only [Pending.explain, Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt p.verdicts i lt,
      bind_ok, verdict_add, Explained, WithVerdict, VerdictOf, List.getElem?_eq_getElem lt, Option.getD_some]
    exact publish ⟨fun j h => by simpa using at_.verdict j h, at_.status, at_.effect⟩

theorem explain_if {p : Pending} {item} (at_ : Placed p item) (applies : Bool) (group : Std.U8) (order : Std.Usize)
    (denial : server.Status) : Pending.explain_if p applies item group order denial =
      .ok (if applies then Explained p item group order denial else p) := by
  cases applies
  · rfl
  · exact explain at_ ..

private theorem settle {p : Pending} {i : Std.Usize} (at_ : Placed p (some i)) (v : Verdict) :
    Pending.settle {p with verdicts := p.verdicts.set i v} i = .ok (Decided p v (some i)) := by
  have lt := at_.verdict i rfl
  have there (after) : Placed {p with verdicts := p.verdicts.set i v, refuse_after := after} (some i) :=
    ⟨fun j h => by simpa using at_.verdict j h, at_.status, at_.effect⟩
  have now : Slice.index_usize (p.verdicts.set i v) i = .ok v := by
    rw [Slice.index_usize_of_lt _ i (by simpa using lt)]
    simp
  have after : Pending.settle {p with verdicts := p.verdicts.set i v} i = Pending.publish {p with
      verdicts := p.verdicts.set i v
      refuse_after := if p.partial = true then p.refuse_after else if v.refused = true then some p.outer else p.refuse_after} i := by
    unfold Pending.settle
    cases p.partial <;> cases refuses : v.refused <;>
      simp only [refuses, Bool.false_eq_true, ite_true, ite_false, Vec.index_usize_eq, Vec.deref_eq, now, bind_ok, verdict_is_refused]
  rw [after, publish (there _)]
  unfold Decided WithVerdict Deferring
  cases part : p.partial <;> cases v.refused <;> simp [part]

theorem refuse {p : Pending} {item} (at_ : Placed p item) : Pending.refuse p item = .ok (RefuseNow p item) := by
  cases item with
  | none => simp [Pending.refuse, verdict_refuse, RefuseNow, Deferring, WithVerdict, VerdictOf]
  | some i =>
    have lt := at_.verdict i rfl
    have := settle at_ {VerdictOf p (some i) with refused := true}
    simp only [VerdictOf, List.getElem?_eq_getElem lt, Option.getD_some] at this
    simp only [Pending.refuse, Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt p.verdicts i lt, bind_ok, verdict_refuse, this]
    simp [Decided, RefuseNow, VerdictOf, List.getElem?_eq_getElem lt]

theorem mark_absent {p : Pending} {item} (at_ : Placed p item) : Pending.mark_absent p item = .ok (MissNow p item) := by
  cases item with
  | none => simp only [Pending.mark_absent, verdict_mark_absent, bind_ok, MissNow, decided_call, VerdictOf]
  | some i =>
    have lt := at_.verdict i rfl
    simp only [Pending.mark_absent, Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt p.verdicts i lt, bind_ok, verdict_mark_absent,
      settle at_, MissNow, VerdictOf, List.getElem?_eq_getElem lt, Option.getD_some]

theorem conceal {p : Pending} {item} (at_ : Placed p item) : Pending.conceal p item = .ok (ConcealNow p item) := by
  cases item with
  | none => simp only [Pending.conceal, verdict_conceal, bind_ok, ConcealNow, decided_call, VerdictOf]
  | some i =>
    have lt := at_.verdict i rfl
    simp only [Pending.conceal, Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt p.verdicts i lt, bind_ok, verdict_conceal,
      settle at_, ConcealNow, VerdictOf, List.getElem?_eq_getElem lt, Option.getD_some]

theorem undisclosed {p : Pending} {item} (at_ : Placed p item) :
    Tests (Pending.is_undisclosed p item) (Undisclosed (VerdictOf p item)) := by
  cases item with
  | none => exact is_undisclosed _
  | some i =>
    have lt := at_.verdict i rfl
    simp only [Pending.is_undisclosed, Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt p.verdicts i lt, bind_ok,
      VerdictOf, List.getElem?_eq_getElem lt, Option.getD_some]
    exact is_undisclosed _

/-! ## An absent row -/

/-- What a call changes while its checks are scheduled, beside its tasks. -/
structure Reported (p q : Pending) : Prop where
  same : q = {p with
    verdict := q.verdict, verdicts := q.verdicts, statuses := q.statuses, refuse_after := q.refuse_after,
    effects := q.effects, missing := q.missing}
  verdicts : q.verdicts.val.length = p.verdicts.val.length
  statuses : q.statuses.val.length = p.statuses.val.length
  effects : q.effects.val.length = p.effects.val.length

theorem Judged.reported {p q : Pending} (h : Judged p q) : Reported p q :=
  have same := h.same
  ⟨by rw [same], h.verdicts, h.statuses, by rw [same]⟩

theorem Reported.refl (p : Pending) : Reported p p := (Judged.refl p).reported
theorem Reported.trans {p q r : Pending} (a : Reported p q) (b : Reported q r) : Reported p r :=
  ⟨by rw [b.same, a.same], b.verdicts.trans a.verdicts, b.statuses.trans a.statuses, b.effects.trans a.effects⟩

theorem Reported.placed {p q item} (h : Reported p q) (at_ : Placed p item) : Placed q item :=
  ⟨h.verdicts ▸ at_.verdict, h.statuses ▸ at_.status, h.effects ▸ at_.effect⟩

/-- An item's own denial outlives a later absence. -/
def AbsentSlot (p : Pending) (i : Std.Usize) (q : Pending) : Prop :=
  Gives.Pick (DeniedSlot (p.statuses.val[i.val]?.join)) (· = p)
    (· = {p with statuses := p.statuses.set i (some (Handler.absent p.domain))}) q

/-- An item that deletes a row which may be gone has nothing to do (§4.3), unless an operation-level hidden alias
    already fixes its fallback. -/
def AbsentItem (p : Pending) (addressed : Bool) (i : Std.Usize) : Pending → Prop :=
  match OperationFallback p with
  | some fallback => (· = {p with statuses := p.statuses.set i (some fallback)})
  | none =>
    Gives.Pick (addressed = true ∧ (VerdictOf p (some i)).spares = true)
      (· = {p with effects := p.effects.set i .NoChange}) (AbsentSlot p i)

/-- The resource that the call deletes may be gone. -/
def Spares (p : Pending) : Prop := p.allow_missing = true ∧ p.kind = .Delete

/-- A delete that allows a missing resource does not fail for it. Any other call reports the absence, once every
    independent check has passed. -/
def AbsentCall (p : Pending) (addressed : Bool) : Pending → Prop :=
  Gives.Pick (addressed = true ∧ Spares p) (· = p) (· = {p with missing := true})

def AbsentAt (p : Pending) (addressed : Bool) : Option Std.Usize → Pending → Prop
  | some i => AbsentItem p addressed i
  | none => AbsentCall p addressed

/-- The caller may learn that a row is absent. -/
def Lacks (p : Pending) (item : Option Std.Usize) (addressed : Bool) : Pending → Prop :=
  AbsentAt (MissNow p item) addressed item

/-- **An absence is one fact.** If any requirement on the addressed row keeps it from the caller, no other
    requirement discloses it. An absence that may be told is not told beside a concealed name: that refuses. -/
def Loses (p : Pending) (item : Option Std.Usize) (addressed : Bool) : Pending → Prop :=
  Gives.Pick (addressed = true ∧ Undisclosed (VerdictOf p item)) (· = RefuseNow p item)
    (Lacks p item addressed)

theorem Lacks.reported {p item addressed q} (h : Lacks p item addressed q) : Reported p q := by
  refine (decided_judged ..).reported.trans (?_ : Reported (MissNow p item) q)
  unfold Lacks at h
  generalize MissNow p item = r at h ⊢
  cases item
  case none =>
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .refl _
    · exact ⟨rfl,rfl,rfl,rfl⟩
  case some =>
    unfold AbsentAt AbsentItem at h
    cases hfb : OperationFallback r with
    | some fallback =>
      rw [hfb] at h
      cases h
      exact ⟨rfl,rfl,by simp,rfl⟩
    | none =>
      rw [hfb] at h
      rcases h with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
      · exact ⟨rfl,rfl,rfl,by simp⟩
      · exact .refl _
      · exact ⟨rfl,rfl,by simp,rfl⟩

theorem Loses.reported {p item addressed q} (h : Loses p item addressed q) : Reported p q := by
  rcases h with ⟨_,rfl⟩ | ⟨_,h⟩
  · exact (refused_judged ..).reported
  · exact h.reported

private theorem record_item {p : Pending} {i : Std.Usize} (lt : i.val < p.statuses.val.length) :
    Gives Eq (do
      let s ← alloc.string.String.deref p.domain
      let s1 ← server.Status.not_found s
      let v ← server.flow.record_item p.statuses i s1
      Result.ok {p with statuses := v}) (AbsentSlot p i) := by
  have missing : server.Status.not_found p.domain = .ok (Handler.absent p.domain) := Handler.missing p.domain
  simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, missing, server.flow.record_item,
    Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt p.statuses i lt]
  obtain ⟨b, test, means⟩ := denied_slot p.statuses.val[i.val]
  cases cell : p.statuses.val[i.val] with
  | none =>
    simp only [Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt p.statuses i lt, bind_ok]
    exact (Gives.ret rfl).same fun out => by simp [AbsentSlot, Gives.Pick, DeniedSlot, List.getElem?_eq_getElem lt, cell]
  | some s =>
    rw [cell] at test means
    have code : (do let c ← server.Status.code s; server.Code.Insts.CoreCmpPartialEqCode.eq c .PermissionDenied) = .ok b := by
      rw [← test]
      obtain ⟨failure, _, _⟩ := s
      cases failure with
      | AllFailed _ _ => rfl
      | Single refusal => cases refusal <;> rfl
    simp only [← bind_assoc, code, bind_ok, Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt p.statuses i lt]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, bind_ok] <;>
      exact (Gives.ret rfl).same fun out => by simp [AbsentSlot, Gives.Pick, List.getElem?_eq_getElem lt, cell, ← means]

private theorem absent_item {p : Pending} {i : Std.Usize} (at_ : Placed p (some i)) (addressed : Bool) : Gives Eq (do
      let o ← Pending.operation_fallback p
      match o with
      | none =>
        if addressed then (do
          let v ← Vec.index (core.slice.index.SliceIndexUsizeSlice Verdict) p.verdicts i
          let b ← Verdict.impl.spares v
          if b then do
            let (_, back) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice server.Effect) p.effects i
            Result.ok {p with effects := back .NoChange}
          else do
            let s ← alloc.string.String.deref p.domain
            let s1 ← server.Status.not_found s
            let v ← server.flow.record_item p.statuses i s1
            Result.ok {p with statuses := v})
        else do
          let s ← alloc.string.String.deref p.domain
          let s1 ← server.Status.not_found s
          let v ← server.flow.record_item p.statuses i s1
          Result.ok {p with statuses := v}
      | some _ =>
        let (_, back) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option server.Status)) p.statuses i
        Result.ok {p with statuses := back o}) (AbsentItem p addressed i) := by
  have recorded := record_item (at_.status i rfl)
  have ltV := at_.verdict i rfl
  unfold AbsentItem
  simp only [operation_fallback, bind_ok]
  cases h : OperationFallback p with
  | some fallback =>
    simp only [Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt p.statuses i (at_.status i rfl), bind_ok]
    exact Gives.ret rfl
  | none =>
    cases addressed with
    | false => rw [Gives.pick_false (by simp)]; exact recorded
    | true =>
      simp only [ite_true, Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt p.verdicts i ltV, bind_ok, verdict_spares,
        true_and, VerdictOf, List.getElem?_eq_getElem ltV, Option.getD_some]
      refine Gives.pick (fun _ => ?_) fun _ => recorded
      simp only [Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt p.effects i (at_.effect i rfl), bind_ok]
      exact Gives.ret rfl

theorem delete_test (k : server.ReadKind) :
    Tests (server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq k .Delete) (k = .Delete) := by
  cases k <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

theorem spares (p : Pending) : Tests (Pending.spares p) (Spares p) := by
  obtain ⟨d, isDelete, deleting⟩ := delete_test p.kind
  unfold Pending.spares Spares
  cases p.allow_missing with
  | false => exact ⟨false, rfl, by simp⟩
  | true => exact ⟨d, by simp [isDelete], by simp [deleting]⟩

private theorem absent_call (p : Pending) (addressed : Bool) : Gives Eq (if addressed then (do
      let b ← Pending.spares p
      if b then Result.ok p else Result.ok {p with missing := true})
    else Result.ok {p with missing := true}) (AbsentCall p addressed) := by
  obtain ⟨b, run, means⟩ := spares p
  cases addressed <;> cases b <;> simp only [run, bind_ok, ite_true, ite_false, Bool.false_eq_true] <;>
    exact (Gives.ret rfl).same fun out => by simp [AbsentCall, Gives.Pick, ← means]

theorem lack {p : Pending} {item} (at_ : Placed p item) (addressed : Bool) :
    Gives Eq (Pending.lack p item addressed) (Lacks p item addressed) := by
  have marked := (decided_judged p (VerdictOf p item).missed item).placed at_
  unfold Pending.lack Lacks
  rw [mark_absent at_, bind_ok]
  cases item with
  | none => exact absent_call (MissNow p none) addressed
  | some i => exact absent_item marked addressed

theorem lose {p : Pending} {item} (at_ : Placed p item) (addressed : Bool) :
    Gives Eq (Pending.lose p item addressed) (Loses p item addressed) := by
  unfold Pending.lose Loses
  cases addressed with
  | false =>
    rw [Gives.pick_false (fun h => Bool.noConfusion h.1)]
    exact lack at_ false
  | true =>
    obtain ⟨u, test, means⟩ := undisclosed at_
    simp only [ite_true, test, bind_ok, true_and]
    refine Gives.pick_iff means (fun _ => ?_) (fun _ => lack at_ true)
    rw [refuse at_]; exact Gives.ret rfl

/-! ## Giving up on a demand -/

/-- Some requirement of this task is the operation's own, not an item's. -/
def ServesOperation (t : Task) : Prop := ∃ n ∈ t.needs.val, n.item = none

/-- What a host that cannot meet the demand reports: the operation's first cause so far if the demand serves the
    operation, else the demand's own denial. -/
def GivenUp (p : Pending) (t : Task) : server.Status → Prop :=
  Gives.Pick (ServesOperation t ∧ p.verdict.reason ≠ none)
    (fun status => ∃ d, p.verdict.reason = some d ∧ status = {d with alerts := p.alerts})
    (· = {t.denial with alerts := p.alerts})

theorem serves_operation (t : Task) : Tests (server.flow.serves_operation t) (ServesOperation t) := by
  unfold server.flow.serves_operation
  simp only [Vec.deref_eq, core.slice.Slice.iter, bind_ok]
  refine Scan.any (fun it => serves_operation_loop.body it) (fun n : Need => n.item = none) rfl (fun n xs => ?_) t.needs.val
  cases h : n.item <;> simp [serves_operation_loop.body, core.slice.iter.IteratorSliceIter.next_cons, h,
    core.option.Option.is_none]

theorem deny {p : Pending} {t : Task} (at_ : p.tasks.val[p.cursor.val]? = some t) :
    Gives Eq (Pending.deny p) (GivenUp p t) := by
  obtain ⟨b, run, serves⟩ := serves_operation t
  simp only [Pending.deny, SchemaRules.index_known at_, bind_ok, verdict_cause]
  unfold GivenUp
  cases h : p.verdict.reason with
  | none =>
    simp only [Handler.statusClone, bind_ok]
    exact (Gives.ret rfl).same (fun out => by simp [Gives.Pick])
  | some d =>
    cases b
    · have no : ¬ ServesOperation t := fun h => Bool.false_ne_true (serves.mpr h)
      simp only [run, bind_ok, Bool.false_eq_true, ite_false, Handler.statusClone]
      exact (Gives.ret rfl).same (fun out => by simp [Gives.Pick, no])
    · have yes := serves.mp rfl
      simp only [run, bind_ok, ite_true, Handler.statusClone]
      exact (Gives.ret rfl).same (fun out => by simp [Gives.Pick, yes])

#print axioms deny
#print axioms explain
#print axioms refuse
#print axioms lack
#print axioms lose
end AuthzProof.Enforcement
