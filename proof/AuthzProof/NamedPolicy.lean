module
public import AuthzProof.Denial
public import AuthzProof.Status

/-! §4.3. A policy that a host's handler decides can refuse for a permission that it checked on the same pin, and can
    show the spelling that the request used. The host supplies neither text: the key comes from the status of that
    check, and the spelling was taken from the request. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.NamedPolicy
open Gives

/-- The name a refusal shows, before it is made safe to show. -/
def Shown (resource : Option server.named.ReportSpelling) : Str :=
  match resource with
  | none => pb%""
  | some spelling => spelling.text

/-- A denial of a permission by this service. Every other status is no reason for one. -/
def Reason (domain : Str) (point : server.Status) : Prop :=
  (Handler.publicFields point).code = .PermissionDenied ∧ point.domain = domain ∧
    (Handler.publicFields point).permission.bytes.val ≠ []

/-- What the call is answered when the policy refuses it. -/
def Refusal (domain : Str) (permission : Option server.Status) (resource : Option server.named.ReportSpelling) :
    server.Status → Prop :=
  match permission with
  | none => Denial.Issued domain pb%"" (Shown resource)
  | some point => Pick (Reason domain point) (Denial.Issued domain (Handler.publicFields point).permission (Shown resource))
      (· = Handler.unavailable domain)

/-- Both texts are Rust strings that are live now. -/
structure Represented (permission : Option server.Status) (resource : Option server.named.ReportSpelling) : Prop where
  shown : ∀ r, resource = some r → Utf8Valid r.text.bytes.val
  key : ∀ point, permission = some point → (Handler.publicFields point).permission.bytes.val.length ≤ Storage.userEnd

theorem denial_exact (domain : Str) (permission : Option server.Status) (resource : Option server.named.ReportSpelling)
    (rep : Represented permission resource) :
    Gives Eq (server.named.denial domain permission resource) (Refusal domain permission resource) := by
  have valid : Utf8Valid (Shown resource).bytes.val := by
    cases resource with
    | none => exact .nil
    | some r => exact rep.shown r rfl
  unfold Refusal
  cases permission with
  | none =>
    have start : server.named.denial domain none resource = server.Status.denied domain pb%"" (Shown resource) := by
      cases resource <;> rfl
    rw [start]
    exact Denial.denied domain _ _ valid (by decide)
  | some point =>
    obtain ⟨code, _, _, named, key, _⟩ := Handler.status_views point
    have domainOf : (Handler.publicFields point).domain = point.domain := by
      obtain ⟨failure, _, _⟩ := point
      cases failure with
      | Single r => cases r <;> rfl
      | AllFailed _ _ => rfl
    have start : server.named.denial domain (some point) resource = (do
        let c ← server.Status.code point
        let b ← core.cmp.PartialEq.ne.trait_default server.Code.Insts.CoreCmpPartialEqCode c .PermissionDenied
        if b then server.Status.fault domain
        else
          let s ← server.Status.impl.domain point
          let b1 ← core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString s domain
          if b1 then server.Status.fault domain
          else
            let s1 ← server.Status.permission point
            let b2 ← core.str.Str.is_empty s1
            if b2 then server.Status.fault domain
            else server.Status.denied domain s1 (Shown resource)) := by
      cases resource <;> rfl
    have denies : ∃ b, core.cmp.PartialEq.ne.trait_default server.Code.Insts.CoreCmpPartialEqCode
        (Handler.publicFields point).code .PermissionDenied = .ok b ∧ (b = false ↔ (Handler.publicFields point).code = .PermissionDenied) := by
      cases (Handler.publicFields point).code <;> first | exact ⟨false, rfl, by simp⟩ | exact ⟨true, rfl, by simp⟩
    obtain ⟨b, test, means⟩ := denies
    have size := rep.key point rfl
    rw [start]
    have blankTest : core.str.Str.is_empty (Handler.publicFields point).permission =
        .ok (decide ((Handler.publicFields point).permission.bytes.val = [])) := textIsEmpty _
    simp only [code, named, key, domainOf, bind_ok, test, stringNe, blankTest, Handler.fault]
    have no (h : ¬ Reason domain point) : Gives Eq (Result.ok (Handler.unavailable domain) : Result server.Status)
        (Pick (Reason domain point) (Denial.Issued domain (Handler.publicFields point).permission (Shown resource))
          (· = Handler.unavailable domain)) := (ret rfl).same fun out => by rw [pick_false h]
    cases b with
    | true => exact no fun h => Bool.noConfusion (means.mpr h.1)
    | false =>
      have is := means.mp rfl
      by_cases ours : point.domain = domain
      case neg => simpa only [ours, decide_false, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] using no fun h => ours h.2.1
      by_cases blank : (Handler.publicFields point).permission.bytes.val = []
      case pos => simpa only [ours, blank, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, bind_ok] using no fun h => h.2.2 blank
      simp only [ours, blank, decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ite_false]
      exact (Denial.denied domain _ _ valid size).same fun out => by rw [pick_true ⟨is, ours, blank⟩]

#print axioms denial_exact
end AuthzProof.NamedPolicy
