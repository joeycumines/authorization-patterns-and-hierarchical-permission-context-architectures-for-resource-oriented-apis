module
public import AuthzProof.ClientReceiveEnvelope
public import AuthzProof.ClientReceiveProjection

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
namespace AuthzProof.Client
open Gives Grants ClientLaws

def SnapshotSlot (h : List client.Frame) (token : Str) : Nat :=
  match h.getLast? with
  | some last => if last.stamp.token = token then last.slot.val else h.length
  | none => 0

def StampedFrame (slot : Std.Usize) (r : context.Response) (contexts : Vec client.Projected) : client.Frame :=
  ⟨slot,r.stamp,r.profile,contexts⟩

def DescriptorAction (loaded : Option Str) (replyTag : Str) : client.RefreshAction :=
  match loaded with
  | none => .None
  | some tag => if tag = replyTag then .None else .RefreshDescriptors

def Installs (c : client.Client) (r : context.Response) (contexts : Vec client.Projected)
    (discarded : Std.Usize) (out : Delivery) : Prop :=
  ∃ (slot : Std.Usize) (history : Vec client.Frame), slot.val = SnapshotSlot c.history.val r.stamp.token ∧
    history.val = c.history.val ++ [StampedFrame slot r contexts] ∧
    out = (.Accepted (DescriptorAction c.loaded_etag r.stamp.descriptor_etag) discarded,
      { c with
        subject := some r.stamp.subject
        floor := some r.stamp.token
        loaded_etag := some (c.loaded_etag.getD r.stamp.descriptor_etag)
        history := history })

theorem snapshot_slot (c : client.Client) (token : Str) :
    ∃ slot : Std.Usize, client.Client.snapshot_slot c token = .ok slot ∧ slot.val = SnapshotSlot c.history.val token := by
  unfold client.Client.snapshot_slot SnapshotSlot
  have bound := c.history.bound
  cases eq : c.history.val with
  | nil =>
    have len : Vec.len c.history = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj (by rw [Vec.len_val, eq]; rfl)
    refine ⟨⟨0, by decide⟩, ?_, by simp⟩
    rw [len]
    rfl
  | cons x xs =>
    have lenVal : (Vec.len c.history).val = c.history.val.length := Vec.len_val c.history
    have pos : Vec.len c.history > (⟨0, by decide⟩ : Std.Usize) := by
      change 0 < (Vec.len c.history).val; rw [lenVal, eq]; simp
    have idx : c.history.val.length - 1 < c.history.val.length := by rw [eq]; simp
    let i : Std.Usize := ⟨c.history.val.length - 1, by omega⟩
    have sub : Vec.len c.history - (⟨1, by decide⟩ : Std.Usize) = Result.ok i :=
      UScalar.sub_eq_ok_iff.mpr (by rw [lenVal]; simp [i]; omega)
    have lastEq : c.history.val.getLast? = some c.history.val[c.history.val.length - 1] :=
      (List.getLast?_eq_getElem? (l := c.history.val)).trans (List.getElem?_eq_getElem idx)
    have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice client.Frame) c.history i =
        .ok c.history.val[c.history.val.length - 1] :=
      SchemaRules.index_known (List.getElem?_eq_getElem idx)
    rw [ite_eq_left pos, sub, bind_ok, at_, bind_ok, textEquality, bind_ok]
    have getLast : (x :: xs).getLast? = some c.history.val[c.history.val.length - 1] := by rw [← eq]; exact lastEq
    rw [getLast]
    by_cases same : c.history.val[c.history.val.length - 1].stamp.token = token
    · exact ⟨c.history.val[c.history.val.length - 1].slot, by simp [same], by simp [same]⟩
    · refine ⟨Vec.len c.history, by simp [same], ?_⟩
      dsimp only
      rw [ite_eq_right same, lenVal, eq]

theorem installs (c : client.Client) (r : context.Response) (contexts : Vec client.Projected)
    (discarded : Std.Usize) (room : c.history.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (client.Client.install c r contexts discarded) (Installs c r contexts discarded) := by
  obtain ⟨slot, slotRun, slotVal⟩ := snapshot_slot { c with subject := some r.stamp.subject, floor := some r.stamp.token } r.stamp.token
  have slotRun' : client.Client.snapshot_slot { c with subject := some r.stamp.subject, floor := some r.stamp.token } r.stamp.token = .ok slot := slotRun
  have slotVal' : slot.val = SnapshotSlot c.history.val r.stamp.token := slotVal
  let frames : Vec client.Frame := ⟨c.history.val ++ [StampedFrame slot r contexts],by simpa using room⟩
  have push : Vec.push c.history (StampedFrame slot r contexts) = .ok frames := Vec.push_eq_ok_iff.mpr rfl
  have stamp : context.Stamp.Insts.CoreCloneClone.clone r.stamp = .ok r.stamp := by
    simp [context.Stamp.Insts.CoreCloneClone.clone,textClone,freshness.Timestamp.Insts.CoreCloneClone.clone]
  have unique (s : Std.Usize) (w : Vec client.Frame) :
      (s.val = SnapshotSlot c.history.val r.stamp.token ∧ w.val = c.history.val ++ [StampedFrame s r contexts]) ↔
      (s = slot ∧ w = frames) := by
    constructor
    · rintro ⟨hs, hw⟩
      have es : s = slot := UScalar.val_inj (hs.trans slotVal'.symm)
      subst es
      exact ⟨rfl, Slice.val_inj (show w.val = frames.val from hw)⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨slotVal', rfl⟩
  simp only [client.Client.install, textClone,bind_ok,slotRun',stamp, show Vec.push c.history
    {slot := slot, stamp := r.stamp, profile := r.profile, contexts := contexts} = .ok frames from push]
  cases tag : c.loaded_etag with
  | none =>
    refine (ret rfl).same fun out => ?_
    simp only [Installs, tag, DescriptorAction, Option.getD_none]
    exact ⟨fun ⟨s, w, hs, hw, hx⟩ => by obtain ⟨rfl, rfl⟩ := (unique s w).mp ⟨hs, hw⟩; exact hx,
      fun hx => ⟨slot, frames, slotVal', rfl, hx⟩⟩
  | some loaded =>
    by_cases same : loaded = r.stamp.descriptor_etag <;> simp [stringNe, same] <;>
      refine (ret rfl).same fun out => ?_ <;>
      simp only [Installs, tag, DescriptorAction, same, ite_true, ite_false, Option.getD_some] <;>
      exact ⟨fun ⟨s, w, hs, hw, hx⟩ => by obtain ⟨rfl, rfl⟩ := (unique s w).mp ⟨hs, hw⟩; exact hx,
        fun hx => ⟨slot, frames, slotVal', rfl, hx⟩⟩

theorem replaces (c : client.Client) (r : context.Response) (contexts : Vec client.Projected) (discarded : Std.Usize) :
    Gives Eq (client.Client.replace_snapshot c r contexts discarded) (Installs (Cleared c) r contexts discarded) := by
  unfold client.Client.replace_snapshot
  exact known (invalidate c) (installs (Cleared c) r contexts discarded (by change 0 + 1 < UScalarTy.Usize.size; decide))

def CompleteDelivery (c : client.Client) (r : context.Response) (contexts : Vec client.Projected)
    (discarded : Std.Usize) : Delivery → Prop :=
  Pick (c.retention = .Single ∧ ¬ CompleteRoot r contexts)
    (· = (.Incomplete discarded,{c with history := Vec.new _}))
    (Pick (c.retention = .Single ∨ SwitchesSubject c.subject r.stamp.subject)
      (Installs (Cleared c) r contexts discarded) (Installs c r contexts discarded))

def PreparedDelivery (c : client.Client) (r : context.Response) (out : Delivery) : Prop :=
  ∃ (contexts : Vec client.Projected) (discarded : Std.Usize),
    ProjectedInOrder (ProjectsContext c.catalog r.key_sets r.profile) r.contexts.val contexts.val ∧
    discarded.val = r.discarded.val + (r.contexts.val.length - contexts.val.length) ∧
    CompleteDelivery c r contexts discarded out

def Delivers (c : client.Client) (t : client.Ticket) (r : context.Response) (now : freshness.Timestamp) : Delivery → Prop :=
  Pick (CurrentTicket c t)
    (fun out => ∃ en, Envelope r t.service t.maximum now en ∧
      match en with
      | .Err reason => out = Refusal (DeliveryBase c) reason
      | .Ok _ => Pick (c.retention = .Multi ∧
          ¬ FloorAllows (SwitchesSubject c.subject r.stamp.subject) c.floor t.floor r.stamp.token)
          (· = Refusal (DeliveryBase c) .StaleFloor) (PreparedDelivery (DeliveryBase c) r) out)
    (· = (.Ignored,c))

/-- Only a successful append to an existing Multi history needs spare
capacity. Clearing or replacing a history can never run out of index space. -/
def AppendRoom (c : client.Client) (t : client.Ticket)
    (r : context.Response) (now : freshness.Timestamp) : Prop :=
  CurrentTicket c t → c.retention = .Multi → Envelope r t.service t.maximum now (.Ok ()) →
  FloorAllows (SwitchesSubject c.subject r.stamp.subject) c.floor t.floor r.stamp.token →
  ¬ SwitchesSubject c.subject r.stamp.subject → c.history.val.length + 1 < UScalarTy.Usize.size

private theorem discarded_fits {r service maximum now}
    (ok : Envelope r service maximum now (.Ok ())) (contexts : Vec client.Projected)
    (length : contexts.val.length ≤ r.contexts.val.length) :
    ∃ d, (r.discarded + (⟨r.contexts.val.length - contexts.val.length,
      Nat.lt_of_le_of_lt (Nat.sub_le ..) r.contexts.bound⟩ : Std.Usize) : Result Std.Usize) = .ok d ∧
      d.val = r.discarded.val + (r.contexts.val.length - contexts.val.length) := by
  have total := ok.bounds
  have size : ReceiptLimit < UScalarTy.Usize.size := by decide
  have fit : r.discarded.val + (r.contexts.val.length - contexts.val.length) < UScalarTy.Usize.size := by omega
  exact ⟨⟨_,fit⟩,UScalar.add_eq_ok_iff.mpr rfl,rfl⟩

set_option maxHeartbeats 1500000 in
theorem receive (c : client.Client) (t : client.Ticket) (r : context.Response) (now : freshness.Timestamp)
    (arrived : Received r.contexts.val) (room : AppendRoom c t r now) :
    Gives Eq (client.Client.receive c t r now) (Delivers c t r now) := by
  by_cases valid : CurrentTicket c t
  case' neg =>
    simp only [client.Client.receive,ignores valid,bind_ok,Bool.false_eq_true,ite_false]
    exact (ret rfl).same (fun _ => by simp [Delivers,Pick,valid])
  obtain ⟨en,_,checked,rfl,enSpec⟩ := envelope r t.service t.maximum now
  have enOkay := (enSpec _).mpr rfl
  simp only [client.Client.receive,takes_current valid,bind_ok,ite_true,alloc.string.String.deref,
    alloc.string.String.as_str,checked]
  cases en
  case' Err reason =>
    simp only [reject]
    exact (ret rfl).same (fun _ => by simp [Delivers,Pick,valid,enSpec])
  have only (out : Delivery) : Delivers c t r now out ↔
      Pick (c.retention = .Multi ∧
        ¬ FloorAllows (SwitchesSubject c.subject r.stamp.subject) c.floor t.floor r.stamp.token)
        (· = Refusal (DeliveryBase c) .StaleFloor) (PreparedDelivery (DeliveryBase c) r) out := by
    simp [Delivers,Pick,valid,enSpec]
  obtain ⟨switched,changeSubject,changeSpec⟩ := subject_changed c.subject r.stamp.subject
  obtain ⟨floor,floorCall,floorSpec⟩ := multi_floor switched c.floor t.floor r.stamp.token
  have floorOkay : floor = true ↔ FloorAllows (SwitchesSubject c.subject r.stamp.subject) c.floor t.floor r.stamp.token := by
    simp only [← changeSpec,floorSpec]
  cases mode : c.retention <;>
    simp [DeliveryBase,mode,changeSubject,multi_test,floorCall,alloc.vec.Vec.deref_eq]
  case' Multi =>
    cases floor
    case' false =>
      simp only [Bool.false_eq_true,ite_false,reject]
      exact (ret rfl).same (fun out => by
        rw [only]
        simp [Pick,mode,← floorOkay,DeliveryBase])
    simp only [ite_true]
  all_goals
    obtain ⟨contexts,_,computed,rfl,contextsSpec⟩ := expanded_contexts c.catalog r.key_sets r.profile r.contexts arrived
    have kept := (contextsSpec _).mpr rfl
    have count := kept.length_le
    let n : Std.Usize := ⟨r.contexts.val.length-contexts.val.length,
      Nat.lt_of_le_of_lt (Nat.sub_le ..) r.contexts.bound⟩
    have sub : (Vec.len r.contexts - Vec.len contexts) = Result.ok n :=
      UScalar.sub_eq_ok_iff.mpr (by simpa [n] using Nat.sub_add_cancel count)
    obtain ⟨discarded,add,discardedSpec⟩ := discarded_fits enOkay contexts count
    change r.discarded + n = Result.ok discarded at add
    have value (j : Std.Usize) :
        j.val = r.discarded.val + (r.contexts.val.length-contexts.val.length) ↔ j = discarded :=
      ⟨fun h => UScalar.val_inj (h.trans discardedSpec.symm),fun h => h.symm ▸ discardedSpec⟩
    have prepared (out : Delivery) : PreparedDelivery (DeliveryBase c) r out ↔
        CompleteDelivery (DeliveryBase c) r contexts discarded out := by
      simp [PreparedDelivery, DeliveryBase, mode, contextsSpec, value]
    simp only [computed,bind_ok,sub,add,single_test,ite_true,ite_false,Bool.false_eq_true]
  case' Single =>
    obtain ⟨complete,finish,finishSpec⟩ := complete_root r contexts
    simp only [finish,bind_ok]
    cases complete
    · exact (ret rfl).same (fun out => by
        rw [only]
        simp only [Pick, prepared, ← floorOkay]
        simp [Pick,mode,CompleteDelivery,DeliveryBase,← finishSpec])
    · exact (replaces ({c with retention := .Single, invalid_through := c.issued}) r contexts discarded).same (fun out => by
        rw [only]
        simp only [Pick, prepared, ← floorOkay]
        simp [Pick,mode,CompleteDelivery,DeliveryBase,← finishSpec])
  · cases switched
    · have enough := room valid mode enOkay (floorOkay.mp rfl) (by simp [← changeSpec])
      exact (installs c r contexts discarded enough).same (fun out => by
        rw [only]
        simp only [Pick, prepared, ← floorOkay]
        simp [Pick,mode,CompleteDelivery,DeliveryBase,← changeSpec])
    · exact (replaces c r contexts discarded).same (fun out => by
        rw [only]
        simp only [Pick, prepared, ← floorOkay]
        simp [Pick,mode,CompleteDelivery,DeliveryBase,← changeSpec])

theorem ignore_reply {c : client.Client} {t : client.Ticket} (stale : ¬ CurrentTicket c t)
    (r : context.Response) (now : freshness.Timestamp) :
    client.Client.receive c t r now = .ok (.Ignored,c) := by
  simp only [client.Client.receive,ignores stale,bind_ok,Bool.false_eq_true,ite_false]

#print axioms receive
#print axioms ignore_reply
end AuthzProof.Client
