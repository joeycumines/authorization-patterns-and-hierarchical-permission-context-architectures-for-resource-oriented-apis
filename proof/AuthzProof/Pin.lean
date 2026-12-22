module
public import AuthzProof.Effective
public import AuthzProof.ClientStart
public import AuthzProof.Status

/-! The immutable caller/policy pin (§§3.2, 3.3, 3.6, 3.8). Replacement
    removes stored assignments and membership links, not role definitions,
    as-written restrictions, or deployment ceilings. Both modes retain
    diagnostics on failure. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Gives Publication

def Detached (p : Policy) : Policy :=
  {p with bindings := alloc.vec.Vec.new _,memberships := alloc.vec.Vec.new _}

def SelectedPolicy (s : server.Server) (caller : server.Caller) :=
  match caller.grants with
  | .Replace _ => Detached s.store.policy
  | .Supplement _ => s.store.policy

def Domain (s : server.Server) := s.store.catalog.service.getD (Str.ofBytes [])

theorem server_domain (s : server.Server) : server.Server.domain s = .ok (Domain s) := by
  rw [server.Server.domain,ClientStart.api_service,bind_ok,Domain]
  cases s.store.catalog.service <;> rfl

theorem copy_ceiling (cred : policy.Ceiling) : policy.Ceiling.Insts.CoreCloneClone.clone cred = .ok cred := by
  cases cred with
  | Unrestricted => rfl
  | Restricted limits =>
    have copy : alloc.vec.CloneVec.clone policy.Limit.Insts.CoreCloneClone limits = .ok limits := by
      apply alloc.vec.CloneVec.clone_eq_self_iff.mpr
      rintro ⟨ty,cls⟩ _
      cases ty <;> cases cls <;> rfl
    rw [policy.Ceiling.Insts.CoreCloneClone.clone,copy];rfl

theorem copy_role (r : Role) : Role.Insts.CoreCloneClone.clone r = .ok r := by
  have copy : alloc.vec.CloneVec.clone policy.Selector.Insts.CoreCloneClone r.selectors = .ok r.selectors := by
    apply alloc.vec.CloneVec.clone_eq_self_iff.mpr
    rintro ⟨ty,action⟩ _
    cases ty <;> cases action with
    | Class cls => cases cls <;> rfl
    | Operation _ => rfl
  simp only [Role.Insts.CoreCloneClone.clone,textClone,bind_ok,copy]

theorem without_assignments (p : Policy) : Policy.without_assignments p = .ok (Detached p) := by
  have roles : alloc.vec.CloneVec.clone Role.Insts.CoreCloneClone p.roles = .ok p.roles :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun _ _ => copy_role _
  have bounds : alloc.vec.CloneVec.clone Boundary.Insts.CoreCloneClone p.boundaries = .ok p.boundaries := by
    apply alloc.vec.CloneVec.clone_eq_self_iff.mpr
    intro b _
    change Boundary.Insts.CoreCloneClone.clone b = _
    simp only [Boundary.Insts.CoreCloneClone.clone,bind_ok,textClone,CatalogReady.copyPattern]
  have parents : alloc.vec.CloneVec.clone VisibleParent.Insts.CoreCloneClone p.visible_parents =
      .ok p.visible_parents := by
    apply alloc.vec.CloneVec.clone_eq_self_iff.mpr
    intro e _
    change VisibleParent.Insts.CoreCloneClone.clone e = _
    simp only [VisibleParent.Insts.CoreCloneClone.clone,bind_ok,textClone,nameClone]
  have limits : alloc.vec.CloneVec.clone policy.ScopedCeiling.Insts.CoreCloneClone p.ceilings =
      .ok p.ceilings := by
    apply alloc.vec.CloneVec.clone_eq_self_iff.mpr
    intro site _
    change policy.ScopedCeiling.Insts.CoreCloneClone.clone site = _
    simp only [policy.ScopedCeiling.Insts.CoreCloneClone.clone,bind_ok,copy_ceiling,nameClone]
  simp only [Policy.without_assignments,roles,bounds,parents,limits,SchemaRules.strings_copy,bind_ok]
  rfl

structure CallerData (caller : server.Caller) : Prop where
  credential : Ceiling.Strings caller.credential
  grants : ∀ g ∈ (Storage.supplied caller).val, Supplied g

structure Invocation (s : server.Server) (caller : server.Caller) : Prop extends CallerData caller where
  supplied : Storage.Addressable 136 (Storage.supplied caller).val.length
  simultaneous : CoResident (SelectedPolicy s caller) s.store.catalog caller.principal caller.credential
    (Storage.supplied caller).val (StorePrivacy.direct s.store.projection)

def Resolution (s : server.Server) (caller : server.Caller) :=
  EffectiveOutput (SelectedPolicy s caller) s.store.catalog caller.principal caller.credential
    (Storage.supplied caller).val (StorePrivacy.direct s.store.projection)

theorem selected_names {s} (serving : Serving s) (caller : server.Caller) :
    ScopeNames (SelectedPolicy s caller) := by
  unfold SelectedPolicy
  cases caller.grants with
  | Replace _ => exact ⟨by simp [Detached],serving.store.input.parents⟩
  | Supplement _ => exact serving.store.input.toScopeNames

theorem resolution {s caller} (serving : Serving s) (inv : Invocation s caller) :
    Gives Eq (policy.expand.effective_grants s.store.catalog (SelectedPolicy s caller)
      caller.principal caller.credential (Storage.supplied caller) (StorePrivacy.direct s.store.projection)
      (alloc.vec.Vec.new _)) (Resolution s caller) := by
  refine effective_gives (selected_names serving caller) serving.store.catalog.logical
    ⟨?_,inv.supplied,?_,inv.simultaneous⟩ inv.credential inv.grants
  · unfold SelectedPolicy
    cases caller.grants with
    | Replace _ => simp [Detached]
    | Supplement _ => exact binding_limit serving.store.valid
  · refine ⟨by decide,0,?_⟩
    have live := serving.store.live
    unfold Resident Etag.StorageCost.live Etag.StorageCost.items at live
    omega

abbrev AuthorityReply := core.result.Result server.Authority server.Status
abbrev PinReply := core.result.Result server.Pin server.Status

def AuthorityFor (s : server.Server) (caller : server.Caller) (revision : Str)
    (out : AuthorityReply) :=
  ∃ reply, Resolution s caller reply ∧
    match reply.1 with
    | .Err _ => out = .Err ⟨.Single .ServerFault,Domain s,reply.2⟩
    | .Ok rules => out = .Ok ⟨rules,reply.2,caller.subject_context,caller.principal,caller.credential,revision⟩

theorem compile {s caller} (serving : Serving s) (inv : Invocation s caller) (revision : Str) :
    Gives Eq (server.Server.compile s caller revision) (AuthorityFor s caller revision) := by
  obtain ⟨⟨answer,alerts⟩,_,run,rfl,only⟩ := resolution serving inv
  conv => arg 3;ext;simp only [AuthorityFor,only,exists_eq_left]
  unfold server.Server.compile
  unfold SelectedPolicy Storage.supplied at run
  cases source : caller.grants <;> rw [source] at run <;> cases answer <;>
    simp only [without_assignments,alloc.vec.Vec.deref_eq,StorePrivacy.mode,bind_ok,run,
      server_domain,Handler.fault,alloc.string.String.from_str,textClone,copy_ceiling] <;> exact ret rfl

def Pinned (s : server.Server) (caller : server.Caller) (revision : Str) : PinReply → Prop :=
  Pick (revision.bytes.val = [])
    (· = .Err ⟨.Single .FailedPrecondition,Domain s,alloc.vec.Vec.new _⟩)
    (Then (AuthorityFor s caller revision) fun authority => (· = .Ok ⟨s,authority⟩))

theorem pin {s caller} (serving : Serving s) (inv : Invocation s caller) (revision : Str) :
    Gives Eq (server.Server.pin s caller revision) (Pinned s caller revision) := by
  unfold server.Server.pin Pinned
  exact known (textIsEmpty revision) (SchemaRules.pick_known
    (fun _ => known (server_domain _) (ret rfl))
    (fun _ => tries (compile serving inv revision) (fun _ _ => ret rfl) (fun _ => ⟨_,rfl,rfl⟩)))

theorem pinned_fields {s caller revision checked} (h : Pinned s caller revision (.Ok checked)) :
    revision.bytes.val ≠ [] ∧ checked.server = s ∧ checked.authority.revision = revision ∧
    checked.authority.subject = caller.subject_context ∧ checked.authority.principal = caller.principal ∧
    checked.authority.credential = caller.credential ∧
    Resolution s caller (.Ok checked.authority.rules,checked.authority.alerts) := by
  rcases h with ⟨_,bad⟩ | ⟨ne,h⟩
  · cases bad
  obtain ⟨_,⟨⟨_ | _,_⟩,effective,eq⟩,same⟩ := SchemaRules.Then.ok h
  · cases eq;cases same;exact ⟨ne,rfl,rfl,rfl,rfl,rfl,effective⟩
  cases eq

#print axioms pin
#print axioms pinned_fields
end AuthzProof.Grants
