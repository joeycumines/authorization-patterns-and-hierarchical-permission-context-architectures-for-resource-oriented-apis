module
public import Generated
public import AuthzProof.Laws
public import AuthzProof.Prefix

/-! Advisory client state machine (§4.4): initialization, authoritative denial
    eviction preserving the freshness floor, ticket consumption and rejection,
    profile bounds, and closed kernel reductions. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Client

theorem dispatch_no_service (c : client.Client) (anchors : alloc.vec.Vec name.Name)
    (maximum : context.Profile) (h : c.catalog.service = none) :
    client.Client.dispatch c anchors maximum = .ok (.Err .NoService, c) := by
  unfold client.Client.dispatch
  have hs : descriptor.Catalog.impl.service c.catalog = .ok none := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, h]
  simp only [hs, bind_ok]

theorem dispatch_empty_anchors (c : client.Client) (anchors : alloc.vec.Vec name.Name)
    (maximum : context.Profile) (service : name.Text)
    (h : c.catalog.service = some service) (hempty : anchors.val = []) :
    client.Client.dispatch c anchors maximum = .ok (.Err .EmptyAnchors, c) := by
  unfold client.Client.dispatch
  have hs : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, h]
  have hve : alloc.vec.Vec.is_empty anchors = .ok true := by
    simp [alloc.vec.Vec.is_empty, hempty]
  simp only [hs, bind_ok, textClone, hve, ite_true]

theorem new_initializes (catalog : descriptor.Catalog) (session : name.Text)
    (retention : client.Retention) :
    ∃ c, client.Client.new catalog session retention = .ok c ∧
      c.catalog = catalog ∧ c.session = session ∧ c.retention = retention ∧
      c.generation.val = [] ∧ c.pending = false ∧ c.subject = none ∧
      c.floor = none ∧ c.loaded_etag = none ∧ c.history.val = [] := by
  unfold client.Client.new
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem note_authoritative_denial_clears_history_keeps_floor
    (c : client.Client) (scope : Option name.Name) :
    ∃ c', client.Client.note_authoritative_denial c scope = .ok c' ∧
      c'.history.val = [] ∧ c'.pending = false ∧ c'.floor = c.floor ∧
      c'.subject = c.subject ∧ c'.session = c.session := by
  unfold client.Client.note_authoritative_denial
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem consumed_ticket_rejected (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp)
    (hconsumed : t.consumed = true) :
    ∃ r c', client.Client.receive c t resp now = .ok (r, c') ∧
      r.accepted = false ∧ r.completed = false ∧ c' = c := by
  unfold client.Client.receive
  rw [hconsumed]
  exact ⟨_, c, rfl, rfl, rfl, rfl⟩

theorem profile_within_iff (p maxP : context.Profile) :
    ∃ b, client.profile_within p maxP = .ok b ∧
      (b = true ↔ p = .GrantShaped ∨ maxP = .ScopedClaims) := by
  cases p <;> cases maxP <;> simp [client.profile_within]

theorem timestamp_after_iff (expires now : freshness.Timestamp) :
    ∃ b, client.timestamp_after expires now = .ok b ∧
      (b = true ↔ now.seconds.val < expires.seconds.val ∨
        (now.seconds.val = expires.seconds.val ∧ now.nanos.val < expires.nanos.val)) := by
  unfold client.timestamp_after freshness.Timestamp.impl.seconds freshness.Timestamp.impl.nanos
  by_cases hsec : expires.seconds = now.seconds
  · have heq : now.seconds.val = expires.seconds.val := (congrArg IScalar.val hsec).symm
    have hlt_iff : (now.nanos < expires.nanos) ↔ now.nanos.val < expires.nanos.val := Iff.rfl
    by_cases hlt : now.nanos < expires.nanos
    · exact ⟨true, by simp [hsec, hlt], by simp [heq, hlt_iff.mp hlt]⟩
    · have hge : ¬ (now.nanos.val < expires.nanos.val) := fun h => hlt (hlt_iff.mpr h)
      exact ⟨false, by simp [hsec, hlt], by simp [heq, hge]⟩
  · have hne : now.seconds.val ≠ expires.seconds.val := fun h => hsec (IScalar.val_inj h.symm)
    have hlt_iff : (now.seconds < expires.seconds) ↔ now.seconds.val < expires.seconds.val := Iff.rfl
    by_cases hlt : now.seconds < expires.seconds
    · exact ⟨true, by simp [hsec, hlt], by simp [hlt_iff.mp hlt]⟩
    · have hge : ¬ (now.seconds.val < expires.seconds.val) := fun h => hlt (hlt_iff.mpr h)
      exact ⟨false, by simp [hsec, hlt], by simp [hge, hne]⟩

theorem empty_history_winning_token_none (c : client.Client) (f : client.AnchorFilter)
    (hempty : c.history.val = []) :
    client.Client.winning_token c f = .ok none := by
  unfold client.Client.winning_token client.Client.winning_token_loop
  have hlen : alloc.vec.Vec.len c.history = (⟨0, by decide⟩ : Std.Usize) := by
    apply UScalar.val_inj
    show c.history.val.length = 0
    simp [hempty]
  rw [hlen]
  have hbody : client.Client.winning_token_loop.body c.history f (⟨0, by decide⟩ : Std.Usize) =
      .ok (.done none) := by
    unfold client.Client.winning_token_loop.body
    rfl
  exact (Runs.done hbody).iterate_eq (by simp [LoopBound.steps]; decide)

section
private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def emptyCatalog : descriptor.Catalog :=
  ⟨none, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def t10 : freshness.Timestamp := ⟨⟨10, by decide⟩, ⟨0, by decide⟩⟩
private def unknownCall : request.Call := ⟨txt [115, 47, 77], .Protobuf ⟨[], by decide⟩⟩

private theorem client_new_offer_unknown_unrestricted :
    (do
      let c ← client.Client.new emptyCatalog (txt [115, 49]) .Multi
      client.Client.offer c unknownCall .Unrestricted t10) =
    .ok (.Ok (.Atomic .Defer)) := rfl

private theorem client_new_offer_unknown_read_only :
    (do
      let c ← client.Client.new emptyCatalog (txt [115, 49]) .Multi
      client.Client.offer c unknownCall (.Restricted ⟨[], by decide⟩) t10) =
    .ok (.Err .Effect) := rfl

private theorem client_sign_in_reduce :
    (do
      let c ← client.Client.new emptyCatalog (txt [115, 49]) .Multi
      let c1 ← client.Client.sign_in c (txt [115, 50])
      return (c1.pending, c1.subject, c1.floor, c1.history.val)) =
    .ok (false, none, none, []) := rfl

private theorem client_new_initial_reduce :
    (do
      let c ← client.Client.new emptyCatalog (txt [115, 49]) .Multi
      let keys ← client.Client.allowed_keys c ⟨⟨[], by decide⟩⟩ t10
      let methods ← client.Client.usable_methods c none .Unrestricted t10
      return (keys.val, methods.val)) =
    .ok ([], []) := rfl

#reduce client.Client.new emptyCatalog (txt [115, 49]) .Multi

#print axioms dispatch_no_service
#print axioms dispatch_empty_anchors
#print axioms new_initializes
#print axioms client_sign_in_reduce
#print axioms client_new_initial_reduce
#print axioms note_authoritative_denial_clears_history_keeps_floor
#print axioms consumed_ticket_rejected
#print axioms profile_within_iff
#print axioms timestamp_after_iff
#print axioms empty_history_winning_token_none
#print axioms client_new_offer_unknown_unrestricted
#print axioms client_new_offer_unknown_read_only
end

end AuthzProof.Client
