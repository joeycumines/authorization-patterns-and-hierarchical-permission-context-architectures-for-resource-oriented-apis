module
public import AuthzProof.AdviceListed
public import AuthzProof.AdviceAgreed

/-! §4.4, the stateless path. One reply about the service root is all the
    evidence, or none of it is. What it proves is what the server said, so an
    offer or listing made from it binds the server exactly as a kept history's
    does. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.AdviceSnapshot
open Advice AdviceTruth AdviceOffer AdviceEnforced AdviceAgreed ClientTruth ClientDecoded Client Gives Grants ClientLaws
open ProjectionServer Enforcement FromDescriptors History AdviceDelivered
open ServerHistory (Current)
open Binder (CallInput)

/-- The reply is this service's own, unexpired and within the Grant-Shaped profile. -/
def Accepts (cat : descriptor.Catalog) (r : context.Response) (now : freshness.Timestamp) : Prop :=
  ∃ service, cat.service = some service ∧ Envelope r service .GrantShaped now (.Ok ())

/-- **The snapshot one reply gives.** A reply that is not accepted leaves nothing. An accepted one counts what it
    dropped, and is kept, with any descriptor drift noted, only when it is all there is to say about the root. -/
def Taken (cat : descriptor.Catalog) (r : context.Response) (etag : Option Str) (now : freshness.Timestamp) (out : client.RootSnapshot) : Prop :=
  out.catalog = cat ∧ out.now = now ∧
    Pick (Accepts cat r now) (fun out => ∃ contexts : Vec client.Projected, ProjectedInOrder (ProjectsContext cat r.key_sets r.profile) r.contexts.val contexts.val ∧
        out.discarded.val = r.discarded.val + (r.contexts.val.length - contexts.val.length) ∧
        Pick (CompleteRoot r contexts) (fun out => out.history.val = [StampedFrame ⟨0, by decide⟩ r contexts] ∧ out.refresh = DescriptorAction etag r.stamp.descriptor_etag)
          (fun out => out.history.val = [] ∧ out.refresh = .None) out)
      (fun out => out.history.val = [] ∧ out.refresh = .None ∧ out.discarded.val = 0) out

theorem root_snapshot (cat : descriptor.Catalog) (r : context.Response) (etag : Option Str) (now : freshness.Timestamp) (arrived : Received r.contexts.val) :
    ∃ out, client.Catalog.root_snapshot cat r etag now = .ok out ∧ Taken cat r etag now out := by
  unfold client.Catalog.root_snapshot
  rw [ClientStart.api_service, bind_ok]
  cases svc : cat.service with
  | none =>
    refine ⟨_, rfl, rfl, rfl, .inr ⟨?_, rfl, rfl, rfl⟩⟩
    rintro ⟨s, e, _⟩; rw [svc] at e; cases e
  | some service =>
  obtain ⟨en, _, checked, rfl, law⟩ := envelope r service .GrantShaped now
  have law := (law _).mpr rfl
  simp only [checked, bind_ok]
  cases en with
  | Err e =>
    refine ⟨_, rfl, rfl, rfl, .inr ⟨?_, rfl, rfl, rfl⟩⟩
    rintro ⟨s, e', ok⟩
    rw [svc] at e'; cases e'
    obtain ⟨_, _, run, rfl, only⟩ := envelope r service .GrantShaped now
    cases (only _).mp law; cases (only _).mp ok
  | Ok u =>
  obtain ⟨contexts, _, computed, rfl, spec⟩ := expanded_contexts cat r.key_sets r.profile r.contexts arrived
  have kept := (spec _).mpr rfl
  have count := kept.length_le
  let n : Std.Usize := ⟨r.contexts.val.length - contexts.val.length, Nat.lt_of_le_of_lt (Nat.sub_le ..) r.contexts.bound⟩
  have sub : (Vec.len r.contexts - Vec.len contexts) = Result.ok n := UScalar.sub_eq_ok_iff.mpr (by simpa [n] using Nat.sub_add_cancel count)
  have total := law.bounds
  have size : ReceiptLimit < UScalarTy.Usize.size := by decide
  let d : Std.Usize := ⟨r.discarded.val + n.val, by change r.discarded.val + (r.contexts.val.length - contexts.val.length) < _; omega⟩
  have add : (r.discarded + n : Result Std.Usize) = .ok d := UScalar.add_eq_ok_iff.mpr rfl
  obtain ⟨whole, finish, is⟩ := complete_root r contexts
  have stamp : context.Stamp.Insts.CoreCloneClone.clone r.stamp = .ok r.stamp := by
    simp [context.Stamp.Insts.CoreCloneClone.clone, textClone, freshness.Timestamp.Insts.CoreCloneClone.clone]
  simp only [Vec.deref_eq, computed, bind_ok, sub, add, finish]
  cases whole with
  | false => exact ⟨_, rfl, rfl, rfl, .inl ⟨⟨service, svc, law⟩, contexts, kept, rfl, .inr ⟨fun h => Bool.noConfusion (is.mpr h), rfl, rfl⟩⟩⟩
  | true =>
    have push := alloc.vec.Vec.push_of_lt (Vec.new client.Frame) (StampedFrame ⟨0, by decide⟩ r contexts) (by simp [Vec.new]; decide)
    cases etag with
    | none =>
      simp only [↓reduceIte, bind_ok, stamp]
      exact ⟨_, by rw [show ({ slot := ⟨0, by decide⟩, stamp := r.stamp, profile := r.profile, contexts } : client.Frame) = StampedFrame ⟨0, by decide⟩ r contexts from rfl, push]; rfl,
        rfl, rfl, .inl ⟨⟨service, svc, law⟩, contexts, kept, rfl, .inl ⟨is.mp rfl, rfl, rfl⟩⟩⟩
    | some tag =>
      have told : DescriptorAction (some tag) r.stamp.descriptor_etag = if (!decide (r.stamp.descriptor_etag = tag)) = true then .RefreshDescriptors else .None := by
        unfold DescriptorAction; by_cases e : r.stamp.descriptor_etag = tag
        · simp [e]
        · simp [e, Ne.symm e]
      refine ⟨⟨cat, ⟨[StampedFrame ⟨0, by decide⟩ r contexts], by change 1 < _; decide⟩, now, DescriptorAction (some tag) r.stamp.descriptor_etag, d⟩, ?_, rfl, rfl,
        .inl ⟨⟨service, svc, law⟩, contexts, kept, rfl, .inl ⟨is.mp rfl, rfl, rfl⟩⟩⟩
      rw [told]
      simp only [↓reduceIte, alloc.string.String.as_str, bind_ok, str_ne]
      split <;> (simp only [bind_ok, stamp]; rw [show ({ slot := ⟨0, by decide⟩, stamp := r.stamp, profile := r.profile, contexts } : client.Frame) = StampedFrame ⟨0, by decide⟩ r contexts from rfl, push]; rfl)

/-- Every frame of the snapshot came with the reply. -/
theorem Taken.leaves {cat r etag now out} (h : Taken cat r etag now out) : ∀ fr ∈ out.history.val, Leaves cat r fr := by
  obtain ⟨_, _, ⟨⟨service, _, en⟩, contexts, kept, _, ⟨_, h, _⟩ | ⟨_, h, _⟩⟩ | ⟨_, h, _⟩⟩ := h <;> rw [h]
  · intro fr m; cases List.mem_singleton.mp m
    exact ⟨rfl, rfl, ⟨by have := en.bounds; omega, en.accepted.2.2.2.2.2⟩, kept⟩
  · exact fun _ m => absurd m List.not_mem_nil
  · exact fun _ m => absurd m List.not_mem_nil

theorem Taken.short {cat r etag now out} (h : Taken cat r etag now out) : out.history.val.length ≤ 1 := by
  obtain ⟨_, _, ⟨_, _, _, _, ⟨_, h, _⟩ | ⟨_, h, _⟩⟩ | ⟨_, h, _⟩⟩ := h <;> rw [h] <;> simp

/-- **What a posted root reply proves is what the server said.** -/
theorem Taken.informed {world : World} {cat r etag now out} (h : Taken cat r etag now out) (known : Described cat) (arrived : Received r.contexts.val)
    {b} (at_ : world r.stamp b) (served : Served b r) (room : InMemory out.history.val) :
    Described out.catalog ∧ Clean out.history.val ∧ (∀ fr ∈ out.history.val, Honest world fr) ∧ OneCaller out.history.val := by
  have leaves := h.leaves
  refine ⟨h.1.symm ▸ known, tidy_clean (fun fr m => leaves_tidy arrived (leaves fr m)) (Nat.le_trans h.short (by decide)) room,
    fun fr m => leaves_honest at_ served (leaves fr m), fun a ma b mb => ?_⟩
  rw [(leaves a ma).1, (leaves b mb).1]; exact ⟨rfl, rfl, fun _ => rfl⟩

/-- **§4.4, one reply, from bytes to verdict.** Decode a reply the server posted and ask for advice with no client at all.
    `offer_from_root` returns; its offer is §4.4's from that reply alone; and while the caller's rules are the ones the
    reply was answered from, every verdict in it is what the server does with the same call. -/
theorem stateless_offer {world : World} (coherent : Coherent world) (cat : descriptor.Catalog) (known : Described cat) (e : ContextWire.Encoding) (wire : Slice Std.U8) (posted : Posted world e wire) :
    ∃ r, e.read wire = .ok (.Ok r) ∧
      ∀ (now : freshness.Timestamp) (call : request.Call), ∃ snap, client.Catalog.root_snapshot cat r none now = .ok snap ∧ Taken cat r none now snap ∧
        (InMemory snap.history.val → ∀ (i : Installation) (s : server.Server) (caller : server.Caller) (revision : Str) (pin : server.Pin),
          Current i s → Invocation s caller → server.Server.pin s caller revision = .ok (.Ok pin) → CallInput i call (Vec.new _) →
          Unchanged world ⟨snap.catalog, snap.history, now, .GrantShaped⟩ s pin.authority →
          ∃ offer reply, client.Catalog.offer_from_root cat r call caller.credential now = .ok offer ∧
            Offered ⟨snap.catalog, snap.history, now, .GrantShaped⟩ call caller.credential offer ∧
            server.point.Pin.authorize_with_aliases pin call (Vec.new _) = .ok reply ∧
            ∀ o, offer = .Ok o → AdviceAgreed.Agrees cat call Hintless.Plainly (Vec.new _) s pin.authority reply o) := by
  obtain ⟨r, b, back, at_, served⟩ := posted_served posted
  have arrived := decoded_received _ back
  refine ⟨r, back, fun now call => ?_⟩
  obtain ⟨snap, took, law⟩ := root_snapshot cat r none now arrived
  refine ⟨snap, took, law, fun room i s caller revision pin current inv pinned input same => ?_⟩
  obtain ⟨known', clean, honest, one⟩ := law.informed known arrived at_ served room
  obtain ⟨out, run, offered⟩ := offer ⟨snap.catalog, snap.history, now, .GrantShaped⟩ known' clean call caller.credential
  obtain ⟨reply, answer, agrees⟩ := pinned_agrees (c := ⟨snap.catalog, snap.history, now, .GrantShaped⟩) known' current inv pinned input same (no_aliases _) (plain_judged known' call)
  refine ⟨out, reply, ?_, offered, answer, fun o e => ?_⟩
  · unfold client.Catalog.offer_from_root client.RootSnapshot.advice
    simp only [took, bind_ok, Vec.deref_eq, law.2.1]
    exact run
  · have := agrees o (offered_kept honest coherent one (e ▸ offered))
    rwa [show (⟨snap.catalog, snap.history, now, .GrantShaped⟩ : client.Advice).catalog = cat from law.1] at this

theorem paired_back {α β : Type} {R : α → β → Prop} {xs ys} (h : List.Forall₂ R xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | cons one _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, one⟩
    · obtain ⟨x, mx, r⟩ := ih y m; exact ⟨x, List.mem_cons_of_mem _ mx, r⟩

/-- Descriptors in memory have room for one more key. -/
theorem keys_room {cat : descriptor.Catalog} (live : Resident cat) : cat.keys.val.length + 1 < UScalarTy.Usize.size := by
  have : cat.keys.val.length ≤ Storage.userEnd := by
    unfold Resident Etag.StorageCost.live Etag.StorageCost.items at live; omega
  have : Storage.userEnd + 1 < UScalarTy.Usize.size := by decide
  omega

open Classical in
/-- **§§1.1, 4.4. The listings, from bytes.** Whatever a client was told over the wire, each listing returns exactly the
    methods, regions and keys its evidence proves; and the server rules behind that evidence grant every one of them. -/
theorem informed_listings {world : World} (coherent : Coherent world) {c : client.Client} (held : Informed world c) (room : InMemory c.history.val) (now : freshness.Timestamp) (maximum : context.Profile) :
    let s : client.Advice := ⟨c.catalog, c.history, now, maximum⟩
    (∀ scope ceiling, Canonical scope → ∃ out, client.Advice.usable_methods_at s scope ceiling = .ok out ∧
      ∀ rpc ∈ out.val, ∃ m ∈ c.catalog.methods.val, m.rpc = rpc ∧ Listed c.catalog c.history.val scope now maximum ceiling m ∧
        ∃ t, Proves world c.history.val now maximum t fun b => ∀ r ∈ m.requirements.val, r.condition = none → Open b r.permission.key scope) ∧
    (∀ ceiling, ∃ out, client.Advice.discover s ceiling = .ok out ∧
      ∀ u ∈ out.val, ∃ m ∈ c.catalog.methods.val, m.rpc = u.rpc ∧ Discoverable c.catalog c.history.val now maximum ceiling m ∧
        ∀ v ∈ u.requirements.val, ∀ region ∈ v.regions.val, ∃ t, Proves world c.history.val now maximum t fun b =>
          ∀ n, Region.InRegion region n → ContextLaws.CellVerdict b.rules v.key n .Allow) ∧
    (∀ target, Canonical target → ∃ out, client.Advice.allowed_keys s target = .ok out ∧ Keys c.catalog c.history.val now maximum target out ∧
      ∀ ks, out = some ks → ∀ key ∈ ks.val, ∃ t, Proves world c.history.val now maximum t fun b =>
        if target.segments.val = [] then ∃ r : domain.Region, (∀ n, Region.InRegion r n → ContextLaws.CellVerdict b.rules key n .Allow) ∧ Disclosed b.boundaries key r.scope
        else Open b key target) := by
  intro s
  refine ⟨fun scope ceiling cs => ?_, fun ceiling => ?_, fun target ct => ?_⟩
  · obtain ⟨out, run, eq⟩ := usable_methods s (held.clean room) scope cs ceiling
    refine ⟨out, run, fun rpc m => ?_⟩
    rw [eq] at m
    obtain ⟨d, md, rfl⟩ := List.mem_map.mp m
    obtain ⟨mem, listed⟩ := List.mem_filter.mp md
    have listed := of_decide_eq_true listed
    exact ⟨d, mem, rfl, listed, listed_open held.honest coherent held.one listed⟩
  · obtain ⟨out, run, rows⟩ := discover s (held.clean room) ceiling
    refine ⟨out, run, fun u mu => ?_⟩
    obtain ⟨d, md, name, each⟩ := paired_back rows u mu
    obtain ⟨mem, found⟩ := List.mem_filter.mp md
    refine ⟨d, mem, name.symm, of_decide_eq_true found, fun v mv => ?_⟩
    obtain ⟨r, _, cover⟩ := paired_back each v mv
    exact coverage_true held.honest cover
  · obtain ⟨out, run, law⟩ := allowed_keys s (held.clean room) target ct (keys_room held.known.resident)
    exact ⟨out, run, law, keys_true held.honest law⟩

#print axioms root_snapshot
#print axioms informed_listings
#print axioms stateless_offer
end AuthzProof.AdviceSnapshot
