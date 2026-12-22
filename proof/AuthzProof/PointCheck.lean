module
public import AuthzProof.Demand
public import AuthzProof.Denial
public import AuthzProof.Pin
public import AuthzProof.PointFinish

/-! §1.2, §4.3. A handler supplies a canonical name, not an RPC or
    a request body. Missing or out-of-domain addresses do not license
    disclosing that name. The pin's operator alerts survive every exit. -/
@[expose] public section
open Aeneas.Bounded authz server.point
namespace AuthzProof.PointCheck
open Gives Grants Demands

def Refusal (pin : server.Pin) (k word : Str) (s : server.Status) :=
  ∃ base, Denial.Issued (Domain pin.server) k word base ∧
    s = {base with alerts := pin.authority.alerts}

def Empty (n : name.Name) : Demand := ⟨n,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

def Enabled (pin : server.Pin) (k : Str) (target : name.Name) :=
  Supported pin.authority.rules.val k target pin.server.handlers.predicates.val

def Needs (pin : server.Pin) (k : Str) (n : name.Name) (s : server.Status) (o : Point) :=
  let a := pin.authority
  ∃ d, Requires a.subject a.revision k (Empty n) a.rules.val d ∧
    o = .NeedsFacts ⟨d,s,a.revision,a.subject,a.rules,pin.server.errors⟩

def AtName (pin : server.Pin) (k : Str) (n : name.Name) (o : Point) :=
  let a := pin.authority
  ∃ s, Refusal pin k n.path s ∧
    Pick (Decision.Refused a.rules.val k n pin.server.errors) (· = Point.Denied s)
      (Pick (Decision.Established a.rules.val k n) (· = Point.Allowed a.alerts)
        (Pick (Enabled pin k n) (Needs pin k n s) (· = Point.Denied s))) o

def Unbound (pin : server.Pin) (k : Str) (o : Point) :=
  ∃ s, Refusal pin k pb%"" s ∧ o = .Denied s

def Answer (pin : server.Pin) (key : Str) (target : Option name.Name) (o : Point) :=
  ∃ found, Scan.Lookup (fun k => k.permission.key = key) pin.server.store.catalog.keys.val found ∧
    match found with
    | none => o = .UnknownKey pin.authority.alerts
    | some k => match target with
      | none => Unbound pin k.permission.key o
      | some n => Pick (∃ p ∈ k.patterns.val, Hierarchy.Binds p n)
          (AtName pin k.permission.key n) (Unbound pin k.permission.key) o

theorem refusal (pin : server.Pin) (k word : Str)
    (key : k.bytes.val.length ≤ Storage.userEnd)
    (size : word.bytes.val.length ≤ Storage.userEnd) (text : Utf8Valid word.bytes.val) :
    Gives Eq (Pin.refusal pin k word) (Refusal pin k word) := by
  unfold Pin.refusal Refusal
  refine known (server_domain _) (SchemaRules.bind_fact (Denial.denied _ _ _ text key size)
    (fun _ _ => ?_))
  exact known (Handler.alerts_clone _) (ret rfl)

theorem rules_copy (rs : Slice policy.Rule) :
    alloc.vec.CloneVec.clone policy.Rule.Insts.CoreCloneClone rs = .ok rs :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun r _ => Evidence.rule_clone r)

private theorem needed (pin : server.Pin) (k : Str) (n : name.Name) (s : server.Status) :
    Gives Eq (do
      let start ← Demand.new n
      let d ← Demand.include start pin.authority k
      let rev ← alloc.string.String.clone pin.authority.revision
      let sub ← alloc.string.String.clone pin.authority.subject
      let rs ← alloc.vec.CloneVec.clone policy.Rule.Insts.CoreCloneClone pin.authority.rules
      pure (Point.NeedsFacts ⟨d,s,rev,sub,rs,pin.server.errors⟩)) (Needs pin k n s) := by
  have start : Demand.new n = .ok (Empty n) := by simp [Demand.new,nameClone,Empty]
  have cap := pin.authority.rules.bound
  unfold Needs
  refine known start (SchemaRules.bind_fact
    (demands _ (Empty n) k (by simpa [Empty] using cap) (by simpa [Empty] using cap)) (fun _ _ => ?_))
  exact known (textClone _) (known (textClone _) (known (rules_copy _) (ret rfl)))

theorem check (pin : server.Pin) (key : Str) (target : Option name.Name)
    (live : Resident pin.server.store.catalog) (canonical : ∀ n, target = some n → Canonical n) :
    Gives Eq (Pin.check pin key target) (Answer pin key target) := by
  obtain ⟨found,call,spec⟩ := Lookup.key pin.server.store.catalog key
  have only (w) : Scan.Lookup (fun k => k.permission.key = key) pin.server.store.catalog.keys.val w ↔
      w = found := ⟨fun h => h.unique spec,fun h => h.symm ▸ spec⟩
  unfold Pin.check Answer
  conv => arg 3; ext; simp only [only,exists_eq_left]
  refine known call ?_
  cases found with
  | none => exact known (Handler.alerts_clone _) (ret rfl)
  | some k =>
    have size : k.permission.key.bytes.val.length ≤ Storage.userEnd := by
      rw [Scan.Lookup] at spec
      have h := Etag.item_le spec.mem Etag.StorageCost.key
      unfold Resident Etag.StorageCost.live at live
      rw [Etag.StorageCost.key,Etag.StorageCost.perm,Etag.StorageCost.text] at h
      omega
    have unbound : Gives Eq (do
        let s ← alloc.string.String.deref k.permission.key
        let e ← Pin.refusal pin s (Str.ofBytes [])
        pure (Point.Denied e)) (Unbound pin k.permission.key) := by
      unfold Unbound
      exact known rfl (SchemaRules.bind_fact (refusal pin _ _ size (by decide) .nil)
        (fun _ _ => ret rfl))
    cases target with
    | none => exact unbound
    | some n =>
      obtain ⟨limit,valid,_⟩ := NameBytes.limits (canonical n rfl)
      obtain ⟨inside,test,domain⟩ := in_domain k.patterns n
      refine known test (pick_iff domain (fun _ => ?_) (fun _ => unbound))
      unfold AtName
      refine known rfl (known (NameBytes.views n).1 (SchemaRules.bind_fact
        (refusal pin _ _ size (Nat.le_trans limit (by decide)) valid) (fun s _ => ?_)))
      obtain ⟨v,run,deny,allow,_⟩ := Decision.screening pin.authority.rules k.permission.key n pin.server.errors
      refine known run ?_
      cases v with
      | Refuse =>
        rw [pick_true (deny.mp rfl)];exact ret rfl
      | Allowed =>
        rw [pick_false (mt deny.mpr (by simp)),pick_true (allow.mp rfl)]
        exact known (Handler.alerts_clone _) (ret rfl)
      | Pending =>
        rw [pick_false (mt deny.mpr (by simp)),pick_false (mt allow.mpr (by simp))]
        obtain ⟨_,run,spec⟩ := supported pin.authority.rules k.permission.key n pin.server.handlers.predicates
        exact known run (pick_iff spec (fun _ => needed _ _ _ _) (fun _ => ret rfl))

#print axioms check
end AuthzProof.PointCheck
