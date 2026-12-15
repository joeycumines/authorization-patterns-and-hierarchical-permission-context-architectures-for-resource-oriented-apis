module
public import AuthzProof.Admission
public import AuthzProof.Construction
public import AuthzProof.Assignments

/-! Startup validation checks the physical bindings before scanning policy,
    and checks deployment handlers only after policy acceptance. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
open AuthzProof.Expansion (Checked UnsafeSite)
namespace AuthzProof.Registration

private theorem exists_unit (p : Unit → Prop) : (∃ u, p u) ↔ p () :=
  ⟨fun ⟨(), yes⟩ => yes, fun yes => ⟨(), yes⟩⟩

/-- An error identifies the first invalid entry's reason, with no later
    checks required to succeed. -/
def Entries (check : α → Checked Unit → Prop) (entries : List α) : Checked Unit → Prop
  | .Ok _ => ∀ x ∈ entries, check x (.Ok ())
  | .Err e => ∃ x, Scan.First (fun x => ¬ check x (.Ok ())) entries x ∧ check x (.Err e)

private theorem entries_exact (check : α → Checked Unit → Prop)
    (body : Iter α → Result (ControlFlow (Iter α) (Checked Unit)))
    (empty : body ⟨[]⟩ = .ok (.done (.Ok ())))
    (unique : ∀ x ⦃a b⦄, check x a → check x b → a = b)
    (step : ∀ x xs, ∃ r, check x r ∧
      body ⟨x :: xs⟩ = .ok (match r with | .Ok _ => .cont ⟨xs⟩ | .Err _ => .done r))
    (entries : List α) :
    Exact (loop body ⟨entries⟩) (Entries check entries) := by
  have passes (x : α) : (¬ ∃ e, check x (.Err e)) ↔ check x (.Ok ()) := by
    constructor
    · intro noError
      obtain ⟨r, spec, _⟩ := step x []
      cases r with
      | Ok u => cases u; exact spec
      | Err e => exact (noError ⟨e, spec⟩).elim
    · intro good
      rintro ⟨_, bad⟩
      cases unique x good bad
  obtain ⟨_, reply, budget, run, meaning⟩ := Authoring.entry_scan
    (fun x e => check x (.Err e)) body empty (by
      intro x xs
      obtain ⟨r, spec, effect⟩ := step x xs
      cases r with
      | Ok u => cases u; exact .inl ⟨(passes x).mpr spec, effect⟩
      | Err e => exact .inr ⟨e, spec, effect⟩) entries
  have badEntry : (fun x => ∃ e, check x (.Err e)) = (fun x => ¬ check x (.Ok ())) := by
    exact funext fun x => propext (by
      rw [← passes x]
      exact ⟨fun h no => no h, Classical.not_not.mp⟩)
  have meaning_iff (r : Checked Unit) :
      Authoring.EntryListMeaning (fun x e => check x (.Err e)) entries r ↔ Entries check entries r := by
    cases r with
    | Ok _ => simp only [Authoring.EntryListMeaning, Entries, passes]
    | Err _ => simp only [Authoring.EntryListMeaning, Entries, badEntry]
  exact .of_total ⟨reply, run.iterate_eq budget, (meaning_iff _).mp meaning⟩
    (fun _ _ a b => Authoring.list_unique
      (invalid := fun x e => check x (.Err e))
      (fun a b => core.result.Result.Err.inj (unique _ a b))
      ((meaning_iff _).mpr a) ((meaning_iff _).mpr b))

private theorem check_unique {e : policy.expand.PolicyError} {p : Prop} {a b : Checked Unit}
    (left : Check p e a) (right : Check p e b) : a = b := by
  cases a <;> cases b <;> simp_all [Check]

private theorem followed_unique {first : Checked Unit → Prop} {next : Unit → Checked Unit → Prop}
    (firstUnique : ∀ ⦃a b⦄, first a → first b → a = b)
    (nextUnique : ∀ x, first (.Ok x) → ∀ ⦃a b⦄, next x a → next x b → a = b)
    {a b : Checked Unit} (left : FollowedBy first next a) (right : FollowedBy first next b) :
    a = b := by
  rcases left with ⟨e, h, rfl⟩ | ⟨u, h, later⟩ <;>
    rcases right with ⟨e', h', rfl⟩ | ⟨u', h', later'⟩
  · exact firstUnique h h'
  · cases firstUnique h h'
  · cases firstUnique h h'
  · cases u; cases u'
    exact nextUnique () h later later'

def SiteCheck (valid : policy.Ceiling → Prop) (c : descriptor.Catalog)
    (site : policy.ScopedCeiling) : Checked Unit → Prop :=
  FollowedBy (Check (Admission.Site c site.scope) .InvalidScope)
    (fun _ => Check (valid site.ceiling) .InvalidResourceType)

def SitesMeaning (valid : policy.Ceiling → Prop) (c : descriptor.Catalog) (p : store.Policy) :
    Checked Unit → Prop :=
  Entries (SiteCheck valid c) p.ceilings.val

theorem sites_ok_iff {valid c p} :
    SitesMeaning valid c p (.Ok ()) ↔
      ∀ site ∈ p.ceilings.val, Admission.Site c site.scope ∧ valid site.ceiling := by
  simp [SitesMeaning, Entries, SiteCheck, Check]

theorem validate_sites {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (p : store.Policy) :
    Exact (policy.expand.Policy.validate_sites p c) (SitesMeaning valid c p) := by
  apply entries_exact _ (policy.expand.Policy.validate_sites_loop.body c) rfl
  · intro s a b ha hb
    unfold SiteCheck at ha hb
    exact followed_unique (fun {_ _} x y => check_unique x y)
      (fun _ _ {_ _} x y => check_unique x y) ha hb
  · intro s xs
    obtain ⟨scopeReply, scope, scopeSpec⟩ := (Admission.site resource s.scope).out
    simp only [policy.expand.Policy.validate_sites_loop.body, IteratorSliceIter.next_cons,
      bind_ok, scope]
    cases scopeReply with
    | Err e => exact ⟨.Err e, .inl ⟨e, scopeSpec, rfl⟩, rfl⟩
    | Ok u =>
      obtain ⟨reply, ceiling, ceilingSpec⟩ := (limit s.ceiling).out
      refine ⟨reply, .inr ⟨u, scopeSpec, ceilingSpec⟩, ?_⟩
      cases reply <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ceiling] <;> rfl

def RecipientOK : store.Recipient → Prop
  | .Subject id | .Group id => id.val ≠ []

def Safe (c : descriptor.Catalog) (p : store.Policy) (g : policy.Grant) : Prop :=
  ∀ k ∈ c.keys.val, ¬ UnsafeSite p g .Unrestricted k

def Direct : context.Projection → Bool
  | .Direct => true
  | .Indexed _ _ => false

def BindingCheck (valid : policy.Ceiling → Prop) (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) (binding : store.Assignment) : Checked Unit → Prop :=
  FollowedBy (Check (RecipientOK binding.recipient) .InvalidSubject) fun _ =>
  FollowedBy (Admission.Grant valid c p binding.grant (Direct mode) true) fun _ =>
    Check (Safe c p binding.grant) .BroaderThanCeiling

theorem binding_ok_iff {valid c p mode a} :
    BindingCheck valid c p mode a (.Ok ()) ↔
      RecipientOK a.recipient ∧ Admission.Grant valid c p a.grant (Direct mode) true (.Ok ()) ∧
        Safe c p a.grant := by
  simp [BindingCheck, Check, exists_unit]

def BindingsMeaning (valid : policy.Ceiling → Prop) (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) : Checked Unit → Prop :=
  Entries (BindingCheck valid c p mode) p.bindings.val

private abbrev bindingBody (c : descriptor.Catalog) (p : store.Policy) (mode : context.Projection) :=
  policy.expand.validate_loop.body c p.roles p.bindings p.memberships p.boundaries p.visible_parents
    p.ceilings p.as_written_types (Direct mode)

def PrivacyFree (c : descriptor.Catalog) (p : store.Policy) (mode : context.Projection) : Prop :=
  policy.expand.Policy.validate_boundaries p c = .ok (.Ok ()) ∧
  policy.expand.Policy.validate_visible_parents p c = .ok (.Ok ()) ∧
  policy.expand.Policy.validate_memberships p = .ok (.Ok ()) ∧
  policy.expand.Policy.validate_as_written p c = .ok (.Ok ()) ∧
  ∀ a : store.Assignment,
    a.grant.private = false ∧
    policy.expand.Policy.as_written_forbids_scope p c a.grant.scope = .ok false ∧
    policy.expand.Policy.check_assignment_privacy p c a (Direct mode) = .ok (.Ok ())

private theorem binding_step {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (mode : context.Projection)
    (hpf : ∀ a : store.Assignment,
      a.grant.private = false ∧
      policy.expand.Policy.as_written_forbids_scope p c a.grant.scope = .ok false ∧
      policy.expand.Policy.check_assignment_privacy p c a (Direct mode) = .ok (.Ok ()))
    (a : store.Assignment) (xs : List store.Assignment) :
    ∃ reply, BindingCheck valid c p mode a reply ∧
      bindingBody c p mode ⟨a :: xs⟩ = .ok
        (match reply with | .Ok _ => .cont ⟨xs⟩ | .Err _ => .done reply) := by
  obtain ⟨hpriv, haw, hcp⟩ := hpf a
  have hp : (⟨p.roles, p.bindings, p.memberships, p.boundaries, p.visible_parents,
      p.ceilings, p.as_written_types⟩ : store.Policy) = p := rfl
  simp only [bindingBody, policy.expand.validate_loop.body, IteratorSliceIter.next_cons, bind_ok, hp]
  unfold policy.expand.check_assignment
  by_cases validId : RecipientOK a.recipient
  · obtain ⟨checked, checkedEq, checkedSpec⟩ :=
      (Admission.check_grant limit resource bound p a.grant (Direct mode) true).out
    cases checked
    case Err e =>
      refine ⟨.Err e, .inr ⟨(), validId, .inl ⟨e, checkedSpec, rfl⟩⟩, ?_⟩
      cases h : a.recipient <;> simp [h, RecipientOK] at validId <;>
        cases hdir : Direct mode <;> rw [hdir] at checkedEq <;>
        simp [textIsEmpty, validId, hpriv, checkedEq,
          core.result.Result.Insts.CoreOpsTry.branch] <;> rfl
    case Ok u =>
      obtain ⟨result, expanded, expansion⟩ :=
        Expansion.total_of_reach reach p a.grant .Unrestricted c ⟨0, by decide⟩
      cases result
      case Ok rule =>
        refine ⟨.Ok (), .inr ⟨(), validId, .inr ⟨u, checkedSpec, fun k mem bad =>
          expansion.2.2 ⟨k, mem, bad⟩⟩⟩, ?_⟩
        cases h : a.recipient <;> simp [h, RecipientOK] at validId <;>
          cases hdir : Direct mode <;> rw [hdir] at checkedEq hcp <;>
          simp [textIsEmpty, validId, hpriv, checkedEq, expanded, haw, hcp,
            core.result.Result.Insts.CoreOpsTry.branch]
      case Err e =>
        obtain ⟨rfl, k, mem, conflict⟩ := expansion
        refine ⟨.Err .BroaderThanCeiling, .inr ⟨(), validId,
          .inr ⟨u, checkedSpec, (fun safe => safe k mem conflict), rfl⟩⟩, ?_⟩
        cases h : a.recipient <;> simp [h, RecipientOK] at validId <;>
          cases hdir : Direct mode <;> rw [hdir] at checkedEq <;>
          simp [textIsEmpty, validId, hpriv, checkedEq, expanded,
            core.result.Result.Insts.CoreOpsTry.branch] <;> rfl
  · refine ⟨.Err .InvalidSubject, .inl ⟨.InvalidSubject, ⟨validId, rfl⟩, rfl⟩, ?_⟩
    cases h : a.recipient <;> simp [h, RecipientOK] at validId <;>
      simp [textIsEmpty, validId, core.result.Result.Insts.CoreOpsTry.branch] <;> rfl

private theorem bindings {valid c} (limit : Admission.LimitLaw valid)
    (resource : Admission.ResourceLaw c) (bound : Authoring.ServiceBound c)
    (reach : Expansion.Reachability) (p : store.Policy) (mode : context.Projection)
    (hpf : ∀ a : store.Assignment,
      a.grant.private = false ∧
      policy.expand.Policy.as_written_forbids_scope p c a.grant.scope = .ok false ∧
      policy.expand.Policy.check_assignment_privacy p c a (Direct mode) = .ok (.Ok ())) :
    Exact (policy.expand.validate_loop ⟨p.bindings.val⟩ c p.roles p.bindings p.memberships
      p.boundaries p.visible_parents p.ceilings p.as_written_types (Direct mode))
      (BindingsMeaning valid c p mode) := by
  apply entries_exact _ (bindingBody c p mode) rfl
  · intro a r s hr hs
    unfold BindingCheck at hr hs
    exact followed_unique (fun {_ _} x y => check_unique x y) (fun _ _ {_ _} x y =>
      followed_unique (fun {_ _} =>
        (Admission.check_grant limit resource bound p a.grant (Direct mode) true).unique)
        (fun _ _ {_ _} f g => check_unique f g) x y) hr hs
  · exact binding_step limit resource bound reach p mode hpf

/-- §4.4 counts physical bindings, including duplicates and bindings for
    unrelated subjects, before examining the policy. -/
def Capacity (p : store.Policy) : Prop :=
  p.bindings.val.length ≤ 262144

structure Accepted (valid : policy.Ceiling → Prop) (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) : Prop where
  capacity : Capacity p
  roles : Roles.RolesMeaning c p (.Ok ())
  sites : ∀ site ∈ p.ceilings.val, Admission.Site c site.scope ∧ valid site.ceiling
  bindings : ∀ a ∈ p.bindings.val, RecipientOK a.recipient ∧
    Admission.Grant valid c p a.grant (Direct mode) true (.Ok ()) ∧ Safe c p a.grant

theorem Accepted.safe {valid c p mode} (h : Accepted valid c p mode)
    (a : store.Assignment) (mem : a ∈ p.bindings.val) : Safe c p a.grant :=
  (h.bindings a mem).2.2

theorem Accepted.additive {valid c p} (h : Accepted valid c p .Direct) (a : store.Assignment)
    (mem : a ∈ p.bindings.val) : Admission.Additive a.grant :=
  Admission.additive_guard (h.bindings a mem).2.1

theorem Accepted.role_names {valid c p mode} (h : Accepted valid c p mode)
    {a : store.Assignment} (mem : a ∈ p.bindings.val) {names : Slice name.Text}
    (chosen : a.grant.selection = .Roles names) :
    names.val ≠ [] ∧ ∀ id ∈ names.val, id.val ≠ [] ∧
      ∃ role ∈ p.roles.val, role.name = id ∧ Roles.Authored c role ∧
        ∀ other ∈ p.roles.val, other.name = id → other = role := by
  have refs := (Admission.grant_ok.mp (h.bindings a mem).2.1).2.2.1
  rw [chosen] at refs
  exact (Roles.names_ok_of_roles_ok h.roles).mp ((Roles.names_iff p names _).mpr refs)

def Meaning (valid : policy.Ceiling → Prop) (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) (reply : Checked Unit) : Prop :=
  letI : Decidable (Capacity p) := inferInstanceAs (Decidable (p.bindings.val.length ≤ 262144))
  if Capacity p then
    FollowedBy (Roles.RolesMeaning c p) (fun _ =>
      FollowedBy (SitesMeaning valid c p) (fun _ => BindingsMeaning valid c p mode)) reply
  else reply = .Err .Capacity

theorem accepted_iff {valid c p mode} :
    Meaning valid c p mode (.Ok ()) ↔ Accepted valid c p mode := by
  constructor
  · intro h
    by_cases capacity : Capacity p
    · simp only [Meaning, ite_eq_left capacity, followed_ok, exists_unit, BindingsMeaning,
        Entries, binding_ok_iff, sites_ok_iff] at h
      exact ⟨capacity, h.1, h.2.1, h.2.2⟩
    · simp [Meaning, capacity] at h
  · intro h
    simp only [Meaning, ite_eq_left h.capacity, followed_ok, exists_unit, BindingsMeaning,
      Entries, binding_ok_iff, sites_ok_iff]
    exact ⟨h.roles, h.sites, h.bindings⟩

theorem over_capacity {p : store.Policy} (above : ¬ Capacity p) (c : descriptor.Catalog)
    (mode : context.Projection) :
    policy.expand.validate c p mode = .ok (.Err .Capacity) := by
  have overflow : (⟨262144, by decide⟩ : Std.Usize) < alloc.vec.Vec.len p.bindings :=
    Nat.lt_of_not_ge above
  simp only [policy.expand.validate, ite_eq_left overflow]

theorem validate {valid c} (limit : Admission.LimitLaw valid) (resource : Admission.ResourceLaw c)
    (bound : Authoring.ServiceBound c) (reach : Expansion.Reachability) (p : store.Policy)
    (mode : context.Projection) (hpf : PrivacyFree c p mode) :
    Exact (policy.expand.validate c p mode) (Meaning valid c p mode) := by
  rcases hpf with ⟨hbnd, hvp, hmem, haw, hbinds⟩
  have within : ¬ (⟨262144, by decide⟩ : Std.Usize) < alloc.vec.Vec.len p.bindings ↔ Capacity p :=
    Nat.not_lt
  unfold Meaning
  by_cases capacity : Capacity p
  · simp only [ite_eq_left capacity, policy.expand.validate, ite_eq_right (within.mpr capacity)]
    have roles : Exact (policy.expand.Policy.validate_roles p c) (Roles.RolesMeaning c p) :=
      ⟨(Roles.roles c bound p).imp (fun _ h => h.1), Roles.roles_iff c bound p⟩
    refine Exact.chain roles (by intros; rfl) ?_
    intro u _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine Exact.chain (validate_sites limit resource p) (by intros; rfl) ?_
    intro v _
    simp only [bind_ok, hbnd, hvp, hmem, haw, core.result.Result.Insts.CoreOpsTry.branch,
      alloc.vec.Vec.deref_eq, iter_eq_ok]
    cases mode with
    | Direct => exact bindings limit resource bound reach p .Direct hbinds
    | Indexed profile budget => exact bindings limit resource bound reach p (.Indexed profile budget) hbinds
  · simp only [ite_eq_right capacity]
    exact .of_result (over_capacity capacity c mode) (fun _ => Iff.rfl)

def HandlerReady (h : server.Handlers) (m : descriptor.Method) : Prop :=
  ∀ id, m.disposition = .HandlerPolicy id → id ∈ h.policies.val

/-- A registration failure points to the first missing named policy in the
    roster. Rust returns only the reason, not the name or the method. -/
def HandlerMeaning (c : descriptor.Catalog) (p : store.Policy) (mode : context.Projection)
    (h : server.Handlers) (errors : policy.ErrorPolicy) (methods : List descriptor.Method) :
    Checked server.Server → Prop
  | .Ok s => s = ⟨c, p, mode, h, errors⟩ ∧ ∀ m ∈ methods, HandlerReady h m
  | .Err e => e = .MissingHandler ∧ ∃ m, Scan.First (fun m => ¬ HandlerReady h m) methods m

private theorem contains (values : Slice name.Text) (id : name.Text) :
    ∃ b, server.contains values id = .ok b ∧ (b = true ↔ id ∈ values.val) := by
  obtain ⟨b, run, found⟩ := Scan.any (server.contains_loop.body id) (· = id) rfl (by
    intro v rest
    by_cases same : v = id <;> simp [server.contains_loop.body, Lookup.equal, same]) values.val
  exact ⟨b, run, found.trans (by simp)⟩

private theorem handler_step (c : descriptor.Catalog) (p : store.Policy) (mode : context.Projection)
    (h : server.Handlers) (errors : policy.ErrorPolicy) (m : descriptor.Method)
    (xs : List descriptor.Method) :
    let run := server.Server.register_loop.body c p mode h errors ⟨m :: xs⟩
    (HandlerReady h m ∧ run = .ok (.cont ⟨xs⟩)) ∨
    (¬ HandlerReady h m ∧ run = .ok (.done (.Err .MissingHandler))) := by
  dsimp only
  cases disposition : m.disposition with
  | HandlerPolicy id =>
    obtain ⟨b, found, which⟩ := contains h.policies id
    have ready : HandlerReady h m ↔ b = true := by simp [HandlerReady, disposition, which]
    simp only [server.Server.register_loop.body, IteratorSliceIter.next_cons, bind_ok,
      disposition, alloc.vec.Vec.deref_eq, found, ready]
    cases b <;> simp
  | Requirements | Unimplemented | Undeclared =>
    exact .inl ⟨by simp [HandlerReady, disposition], by
      simp [server.Server.register_loop.body, disposition]⟩

private theorem handlers (c : descriptor.Catalog) (p : store.Policy) (mode : context.Projection)
    (h : server.Handlers) (errors : policy.ErrorPolicy) :
    Exact (server.Server.register_loop ⟨c.methods.val⟩ c p mode h errors)
      (HandlerMeaning c p mode h errors c.methods.val) := by
  let body := server.Server.register_loop.body c p mode h errors
  have scan (methods : List descriptor.Method) :
      ∃ n r, n ≤ methods.length + 1 ∧ Runs body ⟨methods⟩ n (.ok r) ∧
        HandlerMeaning c p mode h errors methods r := by
    induction methods with
    | nil => exact ⟨1, .Ok ⟨c, p, mode, h, errors⟩, Nat.le_refl _, .done rfl, rfl, by simp⟩
    | cons m xs ih =>
      rcases handler_step c p mode h errors m xs with ⟨ready, next⟩ | ⟨missing, stop⟩
      · obtain ⟨n, reply, budget, run, meaning⟩ := ih
        refine ⟨n + 1, reply, Nat.succ_le_succ budget, .cont next run, ?_⟩
        cases reply <;> simpa [HandlerMeaning, Scan.First.cons, ready] using meaning
      · exact ⟨1, .Err .MissingHandler, by simp, .done stop,
          rfl, m, Scan.First.cons.mpr (.inl ⟨rfl, missing⟩)⟩
  obtain ⟨_, reply, budget, run, spec⟩ := scan c.methods.val
  refine .of_total ⟨reply, run.iterate_eq budget, spec⟩ ?_
  intro a b ha hb
  cases a <;> cases b <;> simp only [HandlerMeaning] at ha hb
  · exact congrArg core.result.Result.Ok (ha.1.trans hb.1.symm)
  · obtain ⟨m, missing⟩ := hb.2
    exact (missing.1 (ha.2 m missing.mem)).elim
  · obtain ⟨m, missing⟩ := ha.2
    exact (missing.1 (hb.2 m missing.mem)).elim
  · exact congrArg core.result.Result.Err (ha.1.trans hb.1.symm)

def RegisterMeaning (valid : policy.Ceiling → Prop) (c : descriptor.Catalog) (p : store.Policy)
    (mode : context.Projection) (h : server.Handlers) (errors : policy.ErrorPolicy) :
    Checked server.Server → Prop :=
  FollowedBy (Meaning valid c p mode) (fun _ => HandlerMeaning c p mode h errors c.methods.val)

theorem register_accepted_iff {valid c p mode h errors s} :
    RegisterMeaning valid c p mode h errors (.Ok s) ↔
      Accepted valid c p mode ∧ s = ⟨c, p, mode, h, errors⟩ ∧
        ∀ m ∈ c.methods.val, HandlerReady h m := by
  simp [RegisterMeaning, HandlerMeaning, accepted_iff, exists_unit]

theorem register {valid c} (limit : Admission.LimitLaw valid) (resource : Admission.ResourceLaw c)
    (bound : Authoring.ServiceBound c) (reach : Expansion.Reachability) (p : store.Policy)
    (mode : context.Projection) (hpf : PrivacyFree c p mode)
    (h : server.Handlers) (errors : policy.ErrorPolicy) :
    Exact (server.Server.register c p mode h errors) (RegisterMeaning valid c p mode h errors) := by
  unfold server.Server.register RegisterMeaning
  exact Exact.chain (validate limit resource bound reach p mode hpf) (by intros; rfl)
    (fun _ _ => handlers c p mode h errors)

abbrev NoHandlers : server.Handlers :=
  ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    alloc.vec.Vec.new _⟩

def NewMeaning (valid : policy.Ceiling → Prop) (c : descriptor.Catalog) (p : store.Policy) :
    Checked server.Server → Prop :=
  RegisterMeaning valid c p .Direct NoHandlers .FailClosed

theorem new_accepted_iff {valid c p s} :
    NewMeaning valid c p (.Ok s) ↔
      Accepted valid c p .Direct ∧ s = ⟨c, p, .Direct, NoHandlers, .FailClosed⟩ ∧
        ∀ m ∈ c.methods.val, ∀ id, m.disposition ≠ .HandlerPolicy id := by
  simp [NewMeaning, register_accepted_iff, HandlerReady, alloc.vec.Vec.new]

theorem new {valid c} (limit : Admission.LimitLaw valid) (resource : Admission.ResourceLaw c)
    (bound : Authoring.ServiceBound c) (reach : Expansion.Reachability) (p : store.Policy)
    (hpf : PrivacyFree c p .Direct) :
    Exact (server.Server.new c p) (NewMeaning valid c p) := by
  rw [Construction.direct]
  exact register limit resource bound reach p .Direct hpf NoHandlers .FailClosed

section

private def vec (xs : List α) (fits : xs.length < UScalarTy.Usize.size := by decide) :
    Slice α := ⟨xs, fits⟩

private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def basePolicy : store.Policy := ⟨vec [], vec [], vec [], vec [], vec [], vec [], vec []⟩
private def root : name.Name := ⟨vec []⟩
private def collection : name.Text := txt [119, 105, 100, 103, 101, 116, 115] -- widgets
private def item : name.Name := ⟨vec [collection, txt [49]]⟩
private def collectionName : name.Name := ⟨vec [collection]⟩
private def service : name.Text := txt [97, 46, 105, 111] -- a.io
private def widgetType : name.Text := txt [97, 46, 105, 111, 47, 87, 105, 100, 103, 101, 116]
private def get : name.Text := txt [103, 101, 116]
private def reader : name.Text := txt [114]
private def widgetPattern : domain.Pattern := ⟨vec [.Literal collection, .Id (txt [119])]⟩
private def widget : descriptor.Resource :=
  ⟨txt [87, 105, 100, 103, 101, 116], service, txt [87, 105, 100, 103, 101, 116],
    txt [110, 97, 109, 101], widgetType, collection, vec [widgetPattern]⟩
private def widgetsGet : descriptor.Permission :=
  ⟨txt [119, 105, 100, 103, 101, 116, 115, 46, 103, 101, 116],
    widgetType, get, .Read, false⟩
private def catalog : descriptor.Catalog :=
  ⟨some service, vec [widget], vec [], vec [⟨widgetsGet, vec [widgetPattern]⟩],
    ⟨vec [], vec [], vec [], vec [], vec []⟩⟩
private def readRole : store.Role := ⟨reader, vec [⟨.Exact widgetType, .Operation get⟩]⟩
private def grant : policy.Grant :=
  ⟨root, .Roles (vec [reader]), .Permit, .Unrestricted, none, false, false, false⟩
private def binding : store.Assignment := ⟨.Subject (txt [97]), grant⟩
private def groupBinding : store.Assignment := ⟨.Group (txt [103]), grant⟩
private def authored : store.Policy :=
  {basePolicy with roles := vec [readRole], bindings := vec [binding, groupBinding]}

private def nothing : policy.Ceiling := .Restricted (vec [])
private def denyItem : policy.ScopedCeiling := ⟨item, nothing⟩
private def badScope : policy.ScopedCeiling := ⟨collectionName, .Unrestricted⟩
private def badCeiling : policy.Ceiling := .Restricted (vec [⟨.Exact (txt [87]), .Read⟩])
private def badBoth : policy.ScopedCeiling := ⟨collectionName, badCeiling⟩
private def indexed : context.Projection := .Indexed .ScopedClaims (some ⟨2, by decide⟩)

example : policy.expand.Policy.validate_sites
    {authored with ceilings := vec [denyItem, ⟨root, .Unrestricted⟩]} catalog = .ok (.Ok ()) := rfl
example : policy.expand.Policy.validate_sites
    {authored with ceilings := vec [denyItem, badBoth]} catalog = .ok (.Err .InvalidScope) := rfl
example : policy.expand.Policy.validate_sites
    {authored with ceilings := vec [⟨root, badCeiling⟩, badScope]} catalog =
      .ok (.Err .InvalidResourceType) := rfl

example : policy.expand.validate catalog authored .Direct = .ok (.Ok ()) := rfl
example : policy.expand.validate catalog
    {authored with roles := vec [readRole, readRole], ceilings := vec [badScope]} .Direct =
      .ok (.Err .InvalidRole) := rfl
example : policy.expand.validate catalog
    {authored with ceilings := vec [badScope], bindings := vec [⟨.Group (txt []), grant⟩]} .Direct =
      .ok (.Err .InvalidScope) := rfl
example : policy.expand.validate catalog
    {authored with bindings := vec [binding, ⟨.Group (txt []), {grant with scope := collectionName}⟩]}
    .Direct = .ok (.Err .InvalidSubject) := rfl
example : policy.expand.validate catalog
    {authored with bindings := vec [⟨.Subject (txt []), grant⟩]} .Direct =
      .ok (.Err .InvalidSubject) := rfl
example : policy.expand.validate catalog
    {authored with bindings := vec [{binding with grant := {grant with selection := .Roles (vec [txt [82]])}}]}
    .Direct = .ok (.Err .InvalidRole) := rfl

-- The unrestricted startup check fails on a surviving root permit even
-- in indexed mode. A same-scope ceiling attenuates instead.
example : policy.expand.validate catalog {authored with ceilings := vec [denyItem]} indexed =
    .ok (.Err .BroaderThanCeiling) := rfl
example : policy.expand.validate catalog {authored with ceilings := vec [denyItem, ⟨root, nothing⟩]}
    .Direct = .ok (.Ok ()) := rfl
example : policy.expand.validate catalog
    { authored with
      ceilings := vec [denyItem]
      bindings := vec [{binding with grant := {grant with scope := item}}] } .Direct =
        .ok (.Ok ()) := rfl
example : policy.expand.validate catalog
    { authored with
      ceilings := vec [denyItem]
      bindings := vec [{binding with grant := {grant with effect := .Forbid}}] } indexed =
        .ok (.Ok ()) := rfl
example : policy.expand.validate catalog
    {authored with bindings := vec [{binding with grant := {grant with predicate := some (txt [])}}]}
    .Direct = .ok (.Err .NotAdditive) := rfl
example : policy.expand.validate catalog
    {authored with bindings := vec [{binding with grant := {grant with predicate := some (txt [])}}]}
    indexed = .ok (.Err .InvalidPredicate) := rfl

-- A deliberately bad role distinguishes capacity rejection from starting
-- the policy scan. The entries count even though they are all identical.
private def capacityPolicy (n : Nat) (fits : n < UScalarTy.Usize.size) : store.Policy :=
  { authored with
    roles := vec [readRole, readRole]
    bindings := vec (List.replicate n binding) (by simpa only [List.length_replicate] using fits) }

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem at_capacity : policy.expand.validate catalog (capacityPolicy 262144 (by decide)) .Direct =
    .ok (.Err .InvalidRole) := rfl
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem above_capacity : policy.expand.validate catalog (capacityPolicy 262145 (by decide)) .Direct =
    .ok (.Err .Capacity) := rfl

private def route (rpc : name.Text) (disposition : descriptor.Disposition) : descriptor.Method :=
  ⟨rpc, txt [], disposition, .Unknown, vec [], none, none, none, false, none⟩
private def policyId : name.Text := txt [112]
private def namedCatalog : descriptor.Catalog :=
  {catalog with methods := vec [route (txt [65]) .Undeclared,
    route (txt [66]) (.HandlerPolicy policyId), route (txt [67]) .Unimplemented]}
private def installed : server.Handlers :=
  ⟨vec [policyId], vec [txt [102]], vec [txt [103]], vec [txt [98]], vec [txt [97]]⟩
private def wrongRoster : server.Handlers :=
  {installed with policies := vec [txt [80]], predicates := vec [policyId]}

private theorem registration_success : server.Server.register namedCatalog authored indexed installed .SkipErrors =
    .ok (.Ok ⟨namedCatalog, authored, indexed, installed, .SkipErrors⟩) := rfl
private theorem registration_missing : server.Server.register namedCatalog authored indexed wrongRoster .SkipErrors =
    .ok (.Err .MissingHandler) := rfl
example : server.Server.register namedCatalog {authored with ceilings := vec [denyItem]}
    indexed wrongRoster .SkipErrors = .ok (.Err .BroaderThanCeiling) := rfl
example : server.Server.new catalog authored =
    .ok (.Ok ⟨catalog, authored, .Direct, NoHandlers, .FailClosed⟩) := rfl
example : server.Server.new namedCatalog authored = .ok (.Err .MissingHandler) := rfl

-- §4.3 forbids serving a wildcard Get without a resolver. The typed
-- catalog below still passes registration with no wildcard handlers.
private def teamVar : name.Text := txt [116]
private def teams : name.Text := txt [116, 101, 97, 109, 115]
private def wildcardPattern : domain.Pattern :=
  ⟨vec ([.Literal teams, .Id teamVar] ++ widgetPattern.atoms.val)⟩
private def wildcardBinding : descriptor.Binding :=
  ⟨.Resource widget.name_field, vec [wildcardPattern], false, vec [teamVar]⟩
private def wildcardMethod : descriptor.Method :=
  ⟨txt [83, 47, 71, 101, 116, 87, 105, 100, 103, 101, 116], txt [], .Requirements, .ReadOnly,
    vec [⟨widgetsGet, wildcardBinding, none⟩], some ⟨.Get, widgetType, wildcardBinding⟩,
    none, none, false, none⟩
private def wildcardCatalog : descriptor.Catalog :=
  { catalog with
    resources := vec [{widget with patterns := vec [wildcardPattern]}]
    methods := vec [wildcardMethod]
    keys := vec [⟨widgetsGet, vec [wildcardPattern]⟩] }

example : server.Server.new wildcardCatalog basePolicy =
    .ok (.Ok ⟨wildcardCatalog, basePolicy, .Direct, NoHandlers, .FailClosed⟩) := rfl

-- §3.6 rejects a conditional private binding in indexed registration as well.
private def conditionalPrivate : store.Policy :=
  {authored with bindings := vec [{binding with grant :=
    {grant with «private» := true, predicate := some (txt [112])}}]}

example : server.Server.register catalog conditionalPrivate indexed installed .SkipErrors =
    .ok (.Err .InvalidPrivacy) := rfl

#reduce policy.expand.Policy.validate_sites {authored with ceilings := vec [denyItem, badBoth]} catalog
#reduce policy.expand.validate catalog {authored with ceilings := vec [denyItem]} .Direct
#reduce server.Server.new ⟨none, vec [], vec [], vec [], ⟨vec [], vec [], vec [], vec [], vec []⟩⟩
  basePolicy
#reduce server.Server.register namedCatalog authored indexed wrongRoster .SkipErrors

#print axioms at_capacity
#print axioms above_capacity
#print axioms registration_success
#print axioms registration_missing

end

#print axioms policy.expand.Policy.validate_sites
#print axioms policy.expand.validate
#print axioms server.Server.register
#print axioms server.Server.new
#print axioms validate_sites
#print axioms sites_ok_iff
#print axioms binding_ok_iff
#print axioms over_capacity
#print axioms validate
#print axioms accepted_iff
#print axioms Accepted.capacity
#print axioms Accepted.roles
#print axioms Accepted.safe
#print axioms Accepted.additive
#print axioms Accepted.role_names
#print axioms register
#print axioms register_accepted_iff
#print axioms new
#print axioms new_accepted_iff

end AuthzProof.Registration
