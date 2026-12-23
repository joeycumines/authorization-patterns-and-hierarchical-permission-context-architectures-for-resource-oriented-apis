module
public import AuthzProof.ClientStart
public import AuthzProof.ClientLaws
public import AuthzProof.AdviceDelivered

/-! §§4.2, 4.4. Descriptors on the client: the tag they were loaded with, and
    installing a newer bundle in place. A bundle that cannot be read, or is for
    another service, changes nothing. Advice asked at a lower profile rests on
    the same evidence, less the replies above that profile. -/
@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ClientRefresh
open Gives SchemaRules Client Grants ClientStart ClientLaws

/-- A client told which descriptors it loaded reports drift from its first reply. -/
def Tagged (c : client.Client) (etag : Str) : Reply → Prop :=
  Pick (etag.bytes.val = []) (· = .Err .EmptyEtag) (· = .Ok { c with loaded_etag := some etag })

theorem with_etag (c : client.Client) (etag : Str) : Gives Eq (client.Client.with_etag c etag) (Tagged c etag) := by
  unfold client.Client.with_etag Tagged
  exact known (textIsEmpty etag) (pick_known (fun _ => ret rfl) fun _ => ret rfl)

def Lite : client.Features → Bool
  | .Core => true
  | .FieldGuards => false

/-- Newer descriptors replace the old, keeping the session, subject, floor and counter, or nothing changes. -/
def Reinstalls (c : client.Client) (bytes : Slice Std.U8) (service : Str) (tags : descriptor.extensions.AuthzExtensions) (features : client.Features) (etag : Str)
    (out : Update) : Prop :=
  Pick (etag.bytes.val = []) (· = (.Err .EmptyEtag, c)) (fun out =>
    ∃ answer, CatalogMeaning MethodReaders bytes service tags true (Lite features) answer ∧
      match answer with
      | .Err e => out = (.Err (.Descriptors e), c)
      | .Ok cat => Refreshes c cat etag out) out

theorem refresh_descriptors (c : client.Client) (bytes : Slice Std.U8) (service : Str) (tags features etag) :
    Gives Eq (client.Client.refresh_descriptors c bytes service tags features etag) (Reinstalls c bytes service tags features etag) := by
  unfold client.Client.refresh_descriptors Reinstalls
  refine known (textIsEmpty etag) (pick_known (fun _ => ret rfl) fun _ => ?_)
  cases features <;> refine known rfl (bind_fact (catalog_gives bytes service tags true _) (fun answer _ => ?_))
  all_goals cases answer with
    | Err _ => exact ret rfl
    | Ok cat => exact ClientLaws.refresh_catalog c cat etag

/-- **A client built from bytes holds descriptors read from those bytes**, and nothing else yet. -/
theorem started {bytes service tags features session retention} {c : client.Client}
    (run : client.Client.from_descriptors bytes service tags features session retention = .ok (.Ok c)) (live : Resident c.catalog) :
    AdviceOffer.Described c.catalog ∧ c.history.val = [] := by
  obtain ⟨answer, read, h⟩ := ((from_descriptors bytes service tags features session retention).iff _).mp run
  cases answer with
  | Err e => cases h
  | Ok cat =>
    rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, eq⟩⟩
    · cases bad
    · cases bad
    · cases eq; exact ⟨⟨⟨_, _, _, _, _, read⟩, live⟩, rfl⟩

/-- The descriptors a refresh installs were read from its bytes. -/
theorem refreshed {c next : client.Client} {bytes service tags features etag}
    (run : client.Client.refresh_descriptors c bytes service tags features etag = .ok (.Ok (), next)) (live : Resident next.catalog) :
    AdviceOffer.Described next.catalog ∧ next.history.val = [] ∧ next.session = c.session ∧ next.subject = c.subject ∧ next.floor = c.floor ∧ next.issued = c.issued := by
  rcases ((refresh_descriptors c bytes service tags features etag).iff _).mp run with ⟨_, bad⟩ | ⟨_, answer, read, h⟩
  · cases bad
  cases answer with
  | Err e => cases h
  | Ok cat =>
    rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, eq⟩ | ⟨_, bad⟩⟩
    · cases bad
    · cases eq; exact ⟨⟨⟨_, _, _, _, _, read⟩, live⟩, rfl, rfl, rfl, rfl, rfl⟩
    · cases bad

theorem with_profile (s : client.Advice) (maximum : context.Profile) : client.Advice.with_profile s maximum = .ok { s with maximum } := rfl

/-- **Asking at the lower profile only withdraws evidence**: a reply still live there was live at any other. -/
theorem lower_live {now p fr} (h : Advice.Live now .GrantShaped fr) : Advice.Live now p fr := ⟨h.1, fun _ => h.2 rfl⟩

theorem lower_proves {world h now p t Φ} (x : AdviceTruth.Proves world h now .GrantShaped t Φ) : AdviceTruth.Proves world h now p t Φ := by
  obtain ⟨fr, m, tok, live, rest⟩ := x; exact ⟨fr, m, tok, lower_live live, rest⟩

#print axioms refresh_descriptors
#print axioms refreshed
end AuthzProof.ClientRefresh
