module
public import AuthzProof.BinderText
public import AuthzProof.FlowState
public import AuthzProof.RequestAddress

/-! A check retains the requested permission, target declaration, and
    supplied spelling. The selected address may be different from that spelling. -/

@[expose] public section
open Aeneas.Bounded authz
open scoped Classical

namespace AuthzProof.Binder
open Gives

abbrev NameRead := descriptor.Binding → Str → alias.Aliases → request.Located → Prop

def BindsName (resolve : NameRead) (b : descriptor.Binding) (p : descriptor.Permission) (text : Str)
    (aliases : alias.Aliases) (out : request.Check) : Prop :=
  ∃ source, resolve b text aliases source ∧
    ∃ address, PlanAddress.Targeted b source.address address ∧
    ∃ hidden, RequestAddress.AbsentTarget b address source.hidden hidden ∧
      out = ⟨p, b.target, p.key, text, source.indirect, source.missing, address, hidden⟩

def RootCheck (p : descriptor.Permission) : request.Check :=
  ⟨p, .Root, p.key, Str.ofBytes [], false, false, .Concrete PlanPlaces.RootName, none⟩

def PathOf (b : descriptor.Binding) (path : Str) : Prop :=
  b.target = .Resource path ∨ b.target = .Parent path ∨ b.target = .ParentOf path

def DirectCheck (resolve : NameRead) (m : request.Message) (b : descriptor.Binding)
    (p : descriptor.Permission) (aliases : alias.Aliases) (out : request.Check) : Prop :=
  match b.target with
  | .Root => out = RootCheck p
  | .Resource path | .Parent path | .ParentOf path =>
    ∃ text, RootText m path text ∧ BindsName resolve b p text aliases out

private theorem permission_clone (p : descriptor.Permission) :
    descriptor.Permission.Insts.CoreCloneClone.clone p = .ok p := by
  cases p with
  | mk key resource operation ac explicit =>
    cases ac <;> simp [descriptor.Permission.Insts.CoreCloneClone.clone,
      descriptor.AccessClass.Insts.CoreCloneClone.clone, textClone, core.clone.impls.CloneBool.clone, lift]

private theorem target_clone (t : descriptor.Target) :
    descriptor.Target.Insts.CoreCloneClone.clone t = .ok t := by
  cases t <;> simp [descriptor.Target.Insts.CoreCloneClone.clone, textClone]

theorem bind_one (resolve : NameRead) (m : request.Message) (b : descriptor.Binding)
    (p : descriptor.Permission) (text : Str) (aliases : alias.Aliases) :
    (Gives Eq (request.resolve_name b text aliases) (resolve b text aliases)) →
    (∀ n, resolve b text aliases n → RequestAddress.Honest n) →
    Gives Eq (request.bind_one m b p text aliases) (BindsName resolve b p text aliases) := by
  intro locates canonical
  unfold request.bind_one BindsName
  refine SchemaRules.bind_fact locates (fun source seen => ?_)
  have real := canonical source seen
  obtain ⟨address, projected, meaning, _⟩ := PlanAddress.target_address_exact b source.address real.1
  obtain ⟨hidden, turned, unmet, _⟩ := RequestAddress.absent_target_exact b address real.2
  simp only [projected, bind_ok, permission_clone, target_clone, textClone]
  refine Enforcement.via (y := .ok ⟨p, b.target, p.key, text, source.indirect, source.missing, address, hidden⟩) ?_ ?_
  · cases h : source.hidden with
    | none => rw [h] at turned; cases turned; rfl
    | some absent =>
      rw [h] at turned
      obtain ⟨a, run, _⟩ := PlanAddress.target_address_exact b absent (real.2 absent h)
      simp only [run, bind_ok] at turned ⊢
      rw [turned]; rfl
  refine (ret rfl).same fun out => ?_
  constructor
  · rintro ⟨want, aimed, absent, kept, rfl⟩
    obtain rfl := PlanAddress.Targeted.unique aimed meaning
    rw [kept.unique unmet]
  · rintro rfl
    exact ⟨address, meaning, hidden, unmet, rfl⟩

theorem check_input {resolve : NameRead} {b p text aliases out}
    (made : BindsName resolve b p text aliases out)
    (textValid : Utf8Valid text.bytes.val) (textRoom : text.bytes.val.length ≤ Storage.userEnd)
    (keyRoom : p.key.bytes.val.length ≤ Storage.userEnd)
    (real : ∀ source, resolve b text aliases source → RequestAddress.Honest source) :
    Enforcement.CheckInput out := by
  obtain ⟨source, seen, address, aimed, hidden, unmet, rfl⟩ := made
  obtain ⟨found, _, meaning, valid⟩ := PlanAddress.target_address_exact b source.address (real source seen).1
  obtain ⟨other, _, law, honest⟩ := RequestAddress.absent_target_exact b address (real source seen).2
  have same := PlanAddress.Targeted.unique meaning aimed
  refine ⟨textValid, textRoom, keyRoom, fun n eq => ?_, fun p eq => ?_, fun n eq => ?_, fun ps eq => ?_⟩
  · exact (show PlanAddress.Real (.Concrete n) from (same.trans eq) ▸ valid)
  · exact (show PlanAddress.Real (.Wildcard p) from (same.trans eq) ▸ valid)
  · exact (show PlanAddress.Real (.Concrete n) from honest _ ((law.unique unmet).trans eq))
  · obtain ⟨ranges, at_⟩ := (show PlanAddress.Targeted b source.address (.Missing ps) from eq ▸ aimed).missing
    exact (real source seen).gone ranges at_

theorem requirement_key_live {c : descriptor.Catalog} (live : Resident c)
    {m : descriptor.Method} (inCatalog : m ∈ c.methods.val) {r : descriptor.Requirement}
    (inMethod : r ∈ m.requirements.val) :
    r.permission.key.bytes.val.length ≤ Storage.userEnd := by
  open Etag.StorageCost in
  have key : r.permission.key.bytes.val.length ≤ req r := by unfold req perm text; omega
  have reqRoom := Etag.item_le inMethod Etag.StorageCost.req
  have methodRoom : Etag.StorageCost.items Etag.StorageCost.req m.requirements.val ≤ Etag.StorageCost.method m := by
    unfold Etag.StorageCost.method
    omega
  have methodCost := Etag.item_le inCatalog Etag.StorageCost.method
  have catalogRoom : Etag.StorageCost.items Etag.StorageCost.method c.methods.val ≤ Storage.userEnd :=
    Nat.le_trans (Nat.le_add_left ..) live
  omega

theorem collect_permission (resolve : NameRead) (m : request.Message) (b : descriptor.Binding)
    (p : descriptor.Permission) (aliases : alias.Aliases)
    (read : ∀ path, PathOf b path →
      Gives Eq (request.row_string_or_empty m ⟨0, by decide⟩ path) (RootText m path))
    (resolveName : ∀ path, PathOf b path → ∀ text, RootText m path text →
      Gives Eq (request.resolve_name b text aliases) (resolve b text aliases))
    (canonical : ∀ text n, resolve b text aliases n → RequestAddress.Honest n) :
    Gives Eq (request.collect_permission m b p aliases) (DirectCheck resolve m b p aliases) := by
  unfold DirectCheck
  cases h : b.target with
  | Root =>
    simp only [request.collect_permission, h, permission_clone, textClone, alloc.string.String.new, bind_ok, nameRoot]
    exact ret rfl
  | Resource path =>
    simp only [request.collect_permission, h]
    exact SchemaRules.bind_fact (read path (.inl h))
      (fun t ht => bind_one resolve m b p t aliases (resolveName path (.inl h) t ht) (canonical t))
  | Parent path =>
    simp only [request.collect_permission, h]
    exact SchemaRules.bind_fact (read path (.inr (.inl h)))
      (fun t ht => bind_one resolve m b p t aliases (resolveName path (.inr (.inl h)) t ht) (canonical t))
  | ParentOf path =>
    simp only [request.collect_permission, h]
    exact SchemaRules.bind_fact (read path (.inr (.inr h)))
      (fun t ht => bind_one resolve m b p t aliases (resolveName path (.inr (.inr h)) t ht) (canonical t))

theorem direct_check_input {resolve m b p aliases out}
    (sound : Readable m) (made : DirectCheck resolve m b p aliases out)
    (key : p.key.bytes.val.length ≤ Storage.userEnd)
    (canonical : ∀ text n, resolve b text aliases n → RequestAddress.Honest n) :
    Enforcement.CheckInput out := by
  unfold DirectCheck at made
  cases target : b.target
  · simp only [target] at made
    subst out
    refine ⟨.nil, Nat.zero_le _, key, ?_, nofun, nofun, nofun⟩
    intro n eq
    cases eq
    exact Or.inl ⟨rfl, rfl⟩
  all_goals
    simp only [target] at made
    obtain ⟨t, seen, checked⟩ := made
    obtain ⟨utf, size⟩ := path_text_input sound seen
    exact check_input checked utf (Nat.le_trans size (by decide)) key (canonical t)

#print axioms bind_one
#print axioms collect_permission
#print axioms check_input
#print axioms direct_check_input

end AuthzProof.Binder
