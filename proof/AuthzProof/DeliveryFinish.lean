module
public import AuthzProof.Chain

/-! Exact specification and state preservation for `Client::finish` across all five
    `Delivery` variants (`RawBytes`, `Typed`, `Malformed`, `TransportError`, `Cancelled`). -/

@[expose] public section
open Aeneas.Bounded authz
set_option autoImplicit false
set_option linter.deprecated.syntax false

namespace AuthzProof.DeliveryFinish
open Chain Client ClientLaws ClientDecoded ContextWire

private theorem wellState_refusal {c : client.Client} (reason : client.Rejection) (h : WellState c) :
    WellState (Refusal c reason).2 := by
  cases mode : c.retention
  · simp only [Refusal, mode]
    exact ⟨h.service, h.session, h.epoch, fun _ => h.singlePending mode, fun _ => Nat.zero_le _,
      h.identity, by simp [alloc.vec.Vec.new], .nil _⟩
  · simpa only [Refusal, mode] using h

private theorem deliveryBase_fields (c : client.Client) :
    (DeliveryBase c).history = c.history ∧ (DeliveryBase c).floor = c.floor ∧
      (DeliveryBase c).subject = c.subject ∧ (DeliveryBase c).loaded_etag = c.loaded_etag := by
  cases h : c.retention <;> simp [DeliveryBase, h]

private theorem finish_malformed (c : client.Client) (t : client.Ticket) (h : WellState c) :
    ∃ out, client.Client.receive_malformed c t = .ok out ∧ ReceivesMalformed c t out ∧ WellState out.2 := by
  obtain ⟨out, _, run, rfl, law⟩ := receive_malformed c t
  have hlaw : ReceivesMalformed c t out := (law out).mpr rfl
  refine ⟨out, run, hlaw, ?_⟩
  rcases hlaw with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact wellState_refusal .Malformed h.deliveryBase
  · exact h

private theorem finish_no_reply (c : client.Client) (t : client.Ticket) (h : WellState c) :
    ∃ out, (do
      let (b, self1) ← client.Client.take c t
      if b then Result.ok (client.Receipt.Unchanged, self1) else Result.ok (client.Receipt.Ignored, self1)) = .ok out ∧
      Gives.Pick (CurrentTicket c t) (· = (client.Receipt.Unchanged, DeliveryBase c))
        (· = (client.Receipt.Ignored, c)) out ∧
      WellState out.2 ∧
      out.2.history = c.history ∧ out.2.floor = c.floor ∧
      out.2.subject = c.subject ∧ out.2.loaded_etag = c.loaded_etag := by
  by_cases valid : CurrentTicket c t
  · refine ⟨(client.Receipt.Unchanged, DeliveryBase c), ?_, .inl ⟨valid, rfl⟩, h.deliveryBase, deliveryBase_fields c⟩
    simp only [takes_current valid, bind_ok, ite_true]
  · refine ⟨(client.Receipt.Ignored, c), ?_, .inr ⟨valid, rfl⟩, h, rfl, rfl, rfl, rfl⟩
    simp only [ignores valid, bind_ok, Bool.false_eq_true, ite_false]

/-- **`Client::finish` across all five `Delivery` outcomes.** -/
theorem finish (c : client.Client) (t : client.Ticket) (d : client.Delivery) (now : freshness.Timestamp)
    (state : WellState c)
    (pre : match d with
      | .RawBytes _ bytes => bytes.val.length ≤ Storage.userEnd ∧ ∀ r, AppendRoom c t r now
      | .Typed r => Received r.contexts.val ∧ AppendRoom c t r now
      | .Malformed | .TransportError | .Cancelled => True) :
    ∃ out, client.Client.finish c t d now = .ok out ∧ ClientFinished c t d now out ∧ WellState out.2 ∧
      ((d = .TransportError ∨ d = .Cancelled) →
        out.2.history = c.history ∧ out.2.floor = c.floor ∧
        out.2.subject = c.subject ∧ out.2.loaded_etag = c.loaded_etag) := by
  cases d with
  | TransportError =>
    obtain ⟨out, run, law, well, flds⟩ := finish_no_reply c t state
    exact ⟨out, run, law, well, fun _ => flds⟩
  | Cancelled =>
    obtain ⟨out, run, law, well, flds⟩ := finish_no_reply c t state
    exact ⟨out, run, law, well, fun _ => flds⟩
  | Malformed =>
    obtain ⟨out, run, law, well⟩ := finish_malformed c t state
    exact ⟨out, run, law, well, by rintro (h | h) <;> cases h⟩
  | Typed r =>
    obtain ⟨arrived, room⟩ := pre
    obtain ⟨out, _, run, rfl, law⟩ := receive c t r now arrived room
    have hlaw : Delivers c t r now out := (law out).mpr rfl
    exact ⟨out, run, hlaw, (hlaw.preserves state).1, by rintro (h | h) <;> cases h⟩
  | RawBytes enc bytes =>
    obtain ⟨_, room⟩ := pre
    have finish_dec (e : Encoding) (dec : Answer context.Response)
        (hstep : client.Client.finish c t (.RawBytes enc bytes) now =
          match dec with
          | .Ok response => client.Client.receive c t response now
          | .Err .UnknownProfile => do
              let (b, self1) ← client.Client.take c t
              if b then client.Client.reject self1 .WrongProfile else Result.ok (client.Receipt.Ignored, self1)
          | .Err _ => client.Client.receive_malformed c t)
        (hdec : e.read bytes.deref = .ok dec)
        (hdecode : (match enc with
          | .Protobuf => context.codec.Response.decode_protobuf bytes.deref
          | .ProtoJson => context.codec.Response.decode_protojson bytes.deref) = .ok dec) :
        ∃ out, client.Client.finish c t (.RawBytes enc bytes) now = .ok out ∧
          ClientFinished c t (.RawBytes enc bytes) now out ∧ WellState out.2 ∧
          ((.RawBytes enc bytes = client.Delivery.TransportError ∨ .RawBytes enc bytes = client.Delivery.Cancelled) →
            out.2.history = c.history ∧ out.2.floor = c.floor ∧
            out.2.subject = c.subject ∧ out.2.loaded_etag = c.loaded_etag) := by
      rw [hstep]
      cases dec with
      | Ok r =>
        have arrived : Received r.contexts.val := decoded_received e hdec
        obtain ⟨out, _, run, rfl, law⟩ := receive c t r now arrived (room r)
        have hlaw : Delivers c t r now out := (law out).mpr rfl
        exact ⟨out, run, ⟨.Ok r, hdecode, hlaw⟩, (hlaw.preserves state).1, by rintro (h | h) <;> cases h⟩
      | Err ce =>
        cases ce with
        | UnknownProfile =>
          by_cases valid : CurrentTicket c t
          · refine ⟨Refusal (DeliveryBase c) .WrongProfile, ?_, ⟨.Err .UnknownProfile, hdecode, .inl ⟨valid, rfl⟩⟩,
              wellState_refusal .WrongProfile state.deliveryBase, by rintro (h | h) <;> cases h⟩
            simp only [takes_current valid, bind_ok, ite_true, reject]
          · refine ⟨(client.Receipt.Ignored, c), ?_, ⟨.Err .UnknownProfile, hdecode, .inr ⟨valid, rfl⟩⟩,
              state, by rintro (h | h) <;> cases h⟩
            simp only [ignores valid, bind_ok, Bool.false_eq_true, ite_false]
        | Disabled | InvalidQuery | Fault | InvalidSnapshot | Unavailable | MalformedWire | TooLarge | InvalidUtf8 | InvalidContext =>
          obtain ⟨out, run, law, well⟩ := finish_malformed c t state
          exact ⟨out, run, ⟨.Err _, hdecode, law⟩, well, by rintro (h | h) <;> cases h⟩
    cases enc with
    | Protobuf =>
      obtain ⟨dec, hdec⟩ := read_total .binary bytes.deref
      refine finish_dec .binary dec ?_ hdec hdec
      unfold client.Client.finish; dsimp only; rw [show context.codec.Response.decode_protobuf bytes.deref = .ok dec from hdec, bind_ok]
      cases dec with | Ok _ => rfl | Err ce => cases ce <;> rfl
    | ProtoJson =>
      obtain ⟨dec, hdec⟩ := read_total .json bytes.deref
      refine finish_dec .json dec ?_ hdec hdec
      unfold client.Client.finish; dsimp only; rw [show context.codec.Response.decode_protojson bytes.deref = .ok dec from hdec, bind_ok]
      cases dec with | Ok _ => rfl | Err ce => cases ce <;> rfl

#print axioms finish
end AuthzProof.DeliveryFinish
