module
public import AuthzProof.FlowState

/-! Capacity for an RPC on a successful pin. A grant contributes one
    rule, not one rule per selected permission. The last grant can add
    at most a catalog's worth of alerts to the preceding live key cells. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Enforcement
open Grants Publication

structure AuthorityFits (a : server.Authority) : Prop where
  rules : a.rules.val.length ≤ Storage.userEnd
  alerts : a.alerts.val.length ≤ AlertMax

private theorem session_slots {p c who cred own direct stored grants final}
    (mem : CoResident p c who cred own grants direct)
    (keys : c.keys.val.length ≤ Storage.userEnd)
    (start : Stored p (p.ceilings.val ++ own) c who cred (.Ok stored))
    (history : Session p (p.ceilings.val ++ own) c who cred direct (alloc.vec.Vec.new _,stored) grants (.Ok final)) :
    final.2.val.length = stored.val.length + grants.length ∧
      final.1.val.length ≤ Storage.userEnd + Storage.userEnd := by
  suffices aux : ∀ {pre xs state}, grants = pre ++ xs →
      Session p (p.ceilings.val ++ own) c who cred direct (alloc.vec.Vec.new _,stored) pre (.Ok state) →
      state.1.val.length ≤ KeyCells state.2 →
      state.1.val.length ≤ Storage.userEnd + Storage.userEnd →
      Session p (p.ceilings.val ++ own) c who cred direct state xs (.Ok final) →
      final.2.val.length = state.2.val.length + xs.length ∧
        final.1.val.length ≤ Storage.userEnd + Storage.userEnd from
    aux (pre := []) rfl (.nil rfl) (Nat.zero_le _) (Nat.zero_le _) history
  intro pre xs
  induction xs generalizing pre with
  | nil =>
    intro state _ _ _ cap history
    cases history with
    | nil same => cases same;exact ⟨rfl,cap⟩
  | cons g xs ih =>
    intro state eq seen small _ history
    cases history with
    | @on _ next _ _ _ step tail =>
      have cells := (mem stored start pre g xs eq state seen).count
      obtain ⟨len,growth⟩ := grows step
      have cap : next.1.val.length ≤ Storage.userEnd + Storage.userEnd := by
        obtain ⟨_,_,h⟩ := checkpoint_ok step
        obtain ⟨rule,expanded,hidden,_,notes,report,gate⟩ := expands_ok h
        have same := (established gate).1
        have marked := Storage.key_count expanded.2.1
        have size := report_bound report
        change notes.val.length ≤ state.1.val.length + rule.keys.val.length at size
        rw [same];omega
      obtain ⟨count,bound⟩ := ih (pre := pre ++ [g]) (by simp [eq]) (session_snoc seen step)
        (by omega) cap tail
      exact ⟨by rw [List.length_cons];omega,bound⟩

theorem resolution_fits {s caller} {a : server.Authority} (ready : Serving s) (inv : Invocation s caller)
    (checked : Resolution s caller (.Ok a.rules,a.alerts)) : AuthorityFits a := by
  obtain ⟨⟨_,_⟩ | _,read,same⟩ := checked
  case Err => cases same
  simp only [ToOutput,Prod.mk.injEq,core.result.Result.Ok.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  obtain ⟨_, prior, assigned, dynamic⟩ := read.ok
  have small : (SelectedPolicy s caller).bindings.val.length ≤ 262144 := by
    unfold SelectedPolicy
    cases caller.grants with
    | Replace _ => simp [Detached]
    | Supplement _ => exact binding_limit ready.store.valid
  have size := Nat.le_trans (stored_bound assigned) small
  have keys : s.store.catalog.keys.val.length ≤ Storage.userEnd := by
    have live := ready.store.live
    unfold Resident Etag.StorageCost.live Etag.StorageCost.items at live
    omega
  obtain ⟨count,cap⟩ := session_slots inv.simultaneous keys assigned dynamic
  have hi : Storage.userEnd + Storage.userEnd + 1 < UScalarTy.Usize.size := by decide
  obtain ⟨_,_,bound⟩ := inv.supplied
  constructor
  · simp only at count
    unfold Storage.userEnd at *
    omega
  · simp only at cap
    unfold AlertMax
    omega

theorem pinned_fits {s caller pin revision} (ready : Serving s) (inv : Invocation s caller)
    (checked : Pinned s caller revision (.Ok pin)) : AuthorityFits pin.authority :=
  resolution_fits ready inv (pinned_fields checked).2.2.2.2.2.2

#print axioms pinned_fits
end AuthzProof.Enforcement
