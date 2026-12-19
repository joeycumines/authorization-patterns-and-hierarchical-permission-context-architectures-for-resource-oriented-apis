module
public import AuthzProof.ServerComposition
public import AuthzProof.ServerScans
public import AuthzProof.NameParse
public import AuthzProof.NameBytes
public import AuthzProof.Authoring

/-! Sufficient structural size bounds for every capacity premise used by
    denial/read construction along the authorization flow. Text/pattern/key
    budgets are a coarse constant far below the machine-word limit; the
    operation-length room is kept as a separate runtime premise (`MethodRoom`,
    `CatalogRoom`) because descriptor field-guard expansion can grow
    exponentially through acyclic message DAGs. Deriving the structural text
    bounds from descriptor and request parsing is a separate obligation. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ServerCapacity
open AuthzProof
open AuthzProof.ServerComposition
open AuthzProof.ServerScans
open AuthzProof.ServerHelpers
open AuthzProof.ReadFinish
open AuthzProof.Denial
open AuthzProof.Diagnostic
open AuthzProof.NameParse

def flowBound : Nat := 1073741824

private theorem usize_eq : UScalarTy.Usize.size = 18446744073709551616 := rfl

private theorem prefix_len : permPrefix.val.length = 12 := rfl
private theorem sep_len : resourceSep.bytes.val.length = 22 := rfl
private theorem tail_len : resourceTail.val.length = 26 := rfl
private theorem denied_len : deniedSuffix.val.length = 43 := rfl
private theorem bound_lt : flowBound < UScalarTy.Usize.size := by
  rw [usize_eq]; unfold flowBound; omega

private theorem small_room (extra x : Nat) (hx : x ≤ flowBound) (hextra : extra ≤ flowBound) :
    extra + x < UScalarTy.Usize.size ∧
      extra + x * 2 < UScalarTy.Usize.size ∧
      extra + x * 2 + 2 < UScalarTy.Usize.size := by
  rw [usize_eq]
  unfold flowBound at hx hextra
  omega

def CheckBound (c : request.Check) : Prop :=
  c.supplied.val.length ≤ flowBound ∧ c.permission.key.val.length ≤ flowBound ∧
    c.reported.val.length ≤ flowBound

def PlanBound (plan : request.Plan) (key : name.Text) : Prop :=
  (∀ c ∈ plan.operation.val, CheckBound c) ∧
  (∀ item ∈ plan.items.val, ∀ c ∈ item.checks.val, CheckBound c) ∧
  plan.operation.val.length + 1 < UScalarTy.Usize.size ∧
  key.val.length ≤ flowBound ∧
  (∀ check, plan.parent = some check → CheckBound check)

private theorem check_cap_of_bound {c : request.Check} (h : CheckBound c) : CheckCap c := by
  rcases h with ⟨hs, _, hr⟩
  unfold CheckCap
  rw [prefix_len, sep_len, tail_len, usize_eq]
  unfold flowBound at hs hr
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem key_status_cap_of_bound {key : name.Text} (hk : key.val.length ≤ flowBound) :
    KeyStatusCap key := by
  unfold KeyStatusCap
  rw [prefix_len, sep_len, tail_len, denied_len]
  rw [usize_eq]; unfold flowBound at hk; omega

private theorem batch_denial_cap_of_bound {plan : request.Plan} {key : name.Text}
    (hk : key.val.length ≤ flowBound)
    (hparent : ∀ check, plan.parent = some check → CheckBound check) :
    BatchDenialCap plan key := by
  unfold BatchDenialCap
  rw [prefix_len, sep_len, tail_len, usize_eq]
  unfold flowBound at hk
  refine ⟨by omega, ?_⟩
  intro check hp
  have hs := (hparent check hp).1
  unfold flowBound at hs
  exact ⟨by omega, by omega⟩

private theorem checking_resource_len {check : request.Check} {resource : name.Text}
    (hb : CheckBound check) (hspec : CheckDenialResourceSpec check resource) :
    resource.val.length ≤ 2 * flowBound := by
  rcases hb with ⟨hs, _⟩
  rcases hspec with ⟨_, hlen⟩ | ⟨_, path, parent, bytes, _, _, hparse, hparent, hbytes, hres⟩
  · omega
  · have hspells : Spells check.supplied.val path :=
      (NameParse.success utf8Test check.supplied path).mp hparse
    have hcanon : Canonical path := Or.inr ⟨check.supplied.val, hspells⟩
    obtain ⟨parent', hp, hcanonParent⟩ := Denial.canonicalParent path hcanon
    have hpeq : parent' = parent :=
      Result.ok.inj (hp.symm.trans hparent)
    subst parent
    have hlenparent := (NameBytes.length hcanonParent hbytes).2.1
    rw [hres]; unfold flowBound; omega

private theorem room_for_of_bound {key : name.Text} {resource : name.Text}
    (hres : resource.val.length ≤ 2 * flowBound)
    (hk : key.val.length ≤ flowBound) : RoomFor resource key := by
  constructor
  · intro _; rw [prefix_len, denied_len, usize_eq]
    unfold flowBound at hk; omega
  · intro _; rw [prefix_len, sep_len, tail_len, usize_eq]
    unfold flowBound at hk hres; omega

private theorem plan_room_of_bound {plan : request.Plan}
    (hcaps : ∀ c ∈ plan.operation.val, CheckBound c) : PlanRoom plan := by
  intro c hc resource hspec d hd
  have hcb := hcaps c hc
  have hdb := hcaps d hd
  have hres := checking_resource_len hcb hspec
  exact room_for_of_bound hres hdb.2.1

private theorem item_denial_cap_of_bound {item : request.Item} {key : name.Text}
    (hitem : ∀ c ∈ item.checks.val, CheckBound c)
    (hk : key.val.length ≤ flowBound) : ItemDenialCap item key := by
  refine ⟨fun c hc => check_cap_of_bound (hitem c hc), ?_⟩
  rw [prefix_len, sep_len, tail_len, usize_eq]
  unfold flowBound at hk
  omega

def shapeMemberCount (sh : guards.Shape) : Nat :=
  (sh.messages.val.map (fun ms => ms.val.length)).sum

def MethodBound (method : descriptor.Method) : Prop :=
  (∀ r ∈ method.requirements.val, r.permission.key.val.length ≤ flowBound) ∧
  (match method.writer with
   | none => True
   | some writer =>
      ∀ ms ∈ writer.shape.messages.val, ∀ member ∈ ms.val,
        match member.guard with
        | none => True
        | some permission => permission.key.val.length ≤ flowBound)

def MethodRoom (method : descriptor.Method) : Prop :=
  match method.writer with
  | none => method.requirements.val.length + 1 < UScalarTy.Usize.size
  | some writer =>
      method.requirements.val.length + 2 * shapeMemberCount writer.shape + 1 <
        UScalarTy.Usize.size

def CatalogBound (c : descriptor.Catalog) : Prop :=
  Authoring.ServiceBound c ∧ ∀ method ∈ c.methods.val, MethodBound method

def CatalogRoom (c : descriptor.Catalog) : Prop :=
  ∀ method ∈ c.methods.val, MethodRoom method

private theorem methodKeySpecState_bound (reqs : List descriptor.Requirement)
    (fallback chosen : name.Text) (hasFallback hasChosen : Bool)
    (hreqs : ∀ r ∈ reqs, r.permission.key.val.length ≤ flowBound)
    (hfb : fallback.val.length ≤ flowBound)
    (hch : chosen.val.length ≤ flowBound) :
    let st := methodKeySpecState reqs fallback chosen hasFallback hasChosen
    st.1.val.length ≤ flowBound ∧ st.2.2.1.val.length ≤ flowBound := by
  induction reqs generalizing fallback chosen hasFallback hasChosen with
  | nil => simp [methodKeySpecState, hfb, hch]
  | cons r rs ih =>
    have hr : r.permission.key.val.length ≤ flowBound :=
      hreqs r List.mem_cons_self
    have htail : ∀ x ∈ rs, x.permission.key.val.length ≤ flowBound :=
      fun x hx => hreqs x (List.mem_cons_of_mem r hx)
    have hfb1 : (if hasFallback then fallback else r.permission.key).val.length ≤
        flowBound := by
      cases hasFallback <;> simp [hfb, hr]
    have hch1 : (if hasChosen then chosen
        else if r.condition.isNone then r.permission.key else chosen).val.length ≤
        flowBound := by
      cases hasChosen <;> cases r.condition <;> simp [hch, hr]
    have h := ih (if hasFallback then fallback else r.permission.key)
      (if hasChosen then chosen
        else if r.condition.isNone then r.permission.key else chosen) true
      (if hasChosen then true else decide (r.condition = none)) htail hfb1 hch1
    simpa [methodKeySpecState] using h

theorem methodKeySpec_bound (method : descriptor.Method)
    (h : MethodBound method) : (methodKeySpec method).val.length ≤ flowBound := by
  have hstate := methodKeySpecState_bound method.requirements.val emptyText emptyText
    false false h.1 (by decide) (by decide)
  dsimp only at hstate
  unfold methodKeySpec
  generalize methodKeySpecState method.requirements.val emptyText emptyText false false = st at hstate ⊢
  rcases st with ⟨fb, hfb, ch, hc⟩
  rcases hstate with ⟨h1, h2⟩
  have hempty : emptyText.val.length = 0 := rfl
  cases hc <;> cases hfb <;> simp [h1, h2, hempty]

theorem flowCap_of_planBound {plan : request.Plan} {key : name.Text}
    (h : PlanBound plan key) : FlowCap plan key := by
  rcases h with ⟨hop, hitems, hopLen, hkey, hparent⟩
  refine ⟨?_, plan_room_of_bound hop, ?_, ?_, ?_, ?_⟩
  · intro c hc; exact check_cap_of_bound (hop c hc)
  · exact batch_denial_cap_of_bound hkey hparent
  · intro item hit; exact item_denial_cap_of_bound (hitems item hit) hkey
  · exact hopLen
  · exact key_status_cap_of_bound hkey

end AuthzProof.ServerCapacity
