module
public import AuthzProof.SettledCall
public import AuthzProof.ValidatedCall

/-! §4.3. **Two calls that differ only in what the caller may not see get the same answer.** Take one call on one resource, where some requirement keeps
    from the caller that the addressed name is missing. Give it two histories of evidence, neither of which answers every question about permission in the
    caller's favour: nothing is found, several rows are found, the row refuses the caller at once, or it passes one requirement and fails another. Both end
    in the same words. -/

@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives SchemaRules Grants Binder

variable {s : server.Server} {a : server.Authority} {m : descriptor.Method} {plan : request.Plan}

/-- The call is on one resource, and some requirement keeps from the caller that the addressed name is missing. None before it is on a parent derived from
    the name: what such a parent says is not about the name itself. -/
def Shielded (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (k : Std.Usize) (c : request.Check) : Prop :=
  ¬ IsBatch m plan ∧ plan.operation.val[k.val]? = some c ∧ Concealed s a m s.errors c ∧
    ∀ (j : Nat) x, j < k.val → plan.operation.val[j]? = some x → ¬ Concealed s a m s.errors x ∧ ¬ Derived x

/-- The evidence `E` leaves some permission of the call ungranted, and the caller may not be told that this is because the resource is missing. -/
def Withheld (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (E : List Evidence) : Prop :=
  ∃ c ∈ plan.operation.val, ¬ Granted s a m E c ∧ ¬ Vanished s a E c

/-- More evidence takes no permission away. -/
theorem Granted.more {E E' : List Evidence} {c} (h : Granted s a m E c) (sub : ∀ e ∈ E, e ∈ E') : Granted s a m E' c := by
  obtain ⟨permits, h⟩ := h
  refine ⟨permits, ?_⟩
  cases addr : c.address <;> rw [addr] at h <;> dsimp only at h ⊢
  case Concrete => exact h.imp_right fun ⟨row, me, rest⟩ => ⟨row, sub _ me, rest⟩
  case Wildcard => exact h.imp_right (·.imp (fun ⟨r, rows, row, me, rest⟩ => ⟨r, rows, row, sub _ me, rest⟩) fun ⟨r, rows, me⟩ => ⟨r, rows, sub _ me⟩)

theorem Withheld.sub {E E' : List Evidence} (h : Withheld s a m plan E') (sub : ∀ e ∈ E, e ∈ E') : Withheld s a m plan E := by
  obtain ⟨c, mc, ungranted, untold⟩ := h
  refine ⟨c, mc, fun h => ungranted (h.more sub), fun ⟨permits, h⟩ => untold ⟨permits, h.imp_right fun h => ?_⟩⟩
  cases addr : c.address <;> rw [addr] at h <;> dsimp only at h ⊢
  case Concrete => exact ⟨h.1, h.2.imp fun row ⟨me, rest⟩ => ⟨sub _ me, rest⟩⟩
  case Wildcard => exact ⟨h.1, h.2.1, h.2.2.imp fun rows ⟨me, rest⟩ => ⟨sub _ me, rest⟩⟩
  case Missing => exact h

/-- The call is not waiting for evidence. -/
def Over : Reply → Prop
  | .Ok (.Pending _) => False
  | _ => True

/-- The host gave an answer that its question does not allow, such as a row of another name. -/
def Faulty (out : Reply) : Prop := ∃ domain alerts, out = .Err {Handler.unavailable domain with alerts}

/-- How a shielded call ends: in the denial `d`, by the host's own fault, or with nothing that refuses it and every question about permission answered. -/
theorem shielded_ends {p k d reply E out} (arr : Arranged s a m plan p) (adv : Advances p reply) (settled : Enforcement.Settled p ⟨UNDISCLOSED, k, d⟩)
    (alone : Single p) (consumed : Consume Resumes E reply out []) (over : Over out) : (∃ alerts, out = .Err {d with alerts}) ∨ Faulty out ∨
      ∃ f, Later p f ∧ Unrefused f none ∧ f.verdict.first ≠ none ∧ ∀ (j : Nat) t, p.tasks.val[j]? = some t → Asking t → Visited p f E t := by
  have l := arr.launched
  obtain ⟨f, later, ends, ⟨⟨ordered, settled⟩, single'⟩, all⟩ := carried (I := fun q => (Ordered q ∧ Enforcement.Settled q ⟨UNDISCLOSED, k, d⟩) ∧ Single q)
    (fun here h ⟨⟨o, z⟩, one⟩ => have keeps := applied_keeps h here z; ⟨⟨o.keep here h, z.keeps keeps⟩, one.keeps keeps⟩)
    (fun i ⟨⟨o, z⟩, one⟩ => ⟨⟨o.move i, z.first, z.own, z.ahead⟩, one.batch, one.slots⟩) adv l.reasoned l.start
    ⟨⟨⟨l.reasoned, arr.worded, arr.order⟩, settled⟩, alone⟩ consumed
  have there {j : Nat} {t} (at_ : p.tasks.val[j]? = some t) : f.tasks.val[j]? = some t := by rw [later.tasks]; exact at_
  rcases out with (ready | next) | st
  case Ok.Pending => exact over.elim
  case Ok.Ready =>
    have fin : Final f ready := ends
    exact .inr (.inr ⟨f, later, fin.unrefused nofun, by rw [settled.first]; exact nofun, fun j t at_ _ => all j t (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (there at_)).1 fin.over) at_⟩)
  rcases past ordered ends with ⟨_, ⟨_, ⟨_, said⟩, rfl⟩ | batch, rfl⟩ | ⟨domain, alerts, rfl⟩ | ⟨clear, behind⟩
  · refine .inl ⟨f.alerts, ?_⟩
    unfold server.verdict.Verdict.said server.verdict.Verdict.reason at said
    rw [settled.first] at said
    split at said
    · cases said; rfl
    · cases said
  · rcases batch with ⟨_, said⟩ | ⟨_, batch⟩
    · refine .inl ⟨f.alerts, ?_⟩
      unfold server.verdict.Verdict.reason at said
      rw [settled.first] at said
      cases said; rfl
    · rw [single'.batch] at batch; cases batch
  · exact .inr (.inl ⟨_, _, rfl⟩)
  · exact .inr (.inr ⟨f, later, clear none, by rw [settled.first]; exact nofun, fun j t at_ asking => all j t (behind j t (there at_) asking) at_⟩)

/-- **What is withheld is refused in words fixed beforehand.** The denial `d` names what the caller wrote and the requirement's own key. It depends on the
    request and the rules, and on no evidence. -/
theorem one_refusal {p k c} (marked : MarkedPlan m plan) (prep : Prepare s a m plan (.Ok (.Pending p))) (shielded : Shielded s a m plan k c) : ∃ d, Denial.ForCheck (Domain s) c d ∧
    ∀ {E out rest}, Consume Resumes E (.Ok (.Pending p)) out rest → Over out → Withheld s a m plan E → Faulty out ∨ ∃ alerts, out = .Err {d with alerts} := by
  obtain ⟨single, at_, kept, sole⟩ := shielded
  obtain ⟨p₀, arr, adv⟩ := (arranged_any prep marked).resolve_left fun ⟨_, e, _⟩ => by cases e
  obtain ⟨d, denial, firm, alone⟩ := begun_settles arr.begun single at_ kept sole
  refine ⟨d, denial, fun {E out rest} consumed over held => ?_⟩
  obtain ⟨used, split, consumed⟩ := consumed_used consumed
  obtain ⟨x, mx, ungranted, untold⟩ : Withheld s a m plan used := held.sub fun e me => by rw [split]; exact List.mem_append_left _ me
  rcases shielded_ends arr adv firm alone consumed over with said | bad | ⟨f, later, clear, _, visited⟩
  · exact .inr said
  · exact .inl bad
  · exact ((operation_passes arr later clear visited x mx).elim ungranted fun h => untold h.1).elim

/-- The same reply, but for the notices that only the operator gets. -/
def Alike (x y : Reply) : Prop := x = y ∨ ∃ st alerts, x = .Err st ∧ y = .Err {st with alerts}

open Authorization (Bound) in
/-- The law for any answer the specification allows. -/
theorem unseen_answer {call aliases reply k c} (marks : ∀ m ∈ s.store.catalog.methods.val, ∀ plan, Bound s.store.catalog m call aliases (some plan) → MarkedPlan m plan)
    (answer : Answer Bound call aliases ⟨s, a⟩ reply)
    (look : Scan.Lookup (fun m => m.rpc = call.rpc) s.store.catalog.methods.val (some m)) (declared : m.disposition = .Requirements)
    (shielded : ∀ plan, Bound s.store.catalog m call aliases (some plan) → Shielded s a m plan k c)
    {E out rest E' out' rest'} (told : Consume Resumes E reply out rest) (told' : Consume Resumes E' reply out' rest') (over : Over out) (over' : Over out')
    (held : ∀ plan, Bound s.store.catalog m call aliases (some plan) → Withheld s a m plan E ∧ Withheld s a m plan E') :
    Faulty out ∨ Faulty out' ∨ Alike out out' := by
  match reply, told, told' with
  | .Ok (.Ready _), ⟨e, _⟩, ⟨e', _⟩ | .Err _, ⟨e, _⟩, ⟨e', _⟩ => exact .inr (.inr (.inl (e.trans e'.symm)))
  | .Ok (.Pending p), told, told' =>
    obtain ⟨r, routed, eq⟩ := answer
    obtain rfl : r = .Ok (.Pending p) := by cases r <;> cases eq; rfl
    rcases routed with ⟨_, found, look', routed⟩ | ⟨_, bad⟩
    case inr => cases bad
    cases look'.unique look
    dsimp only at routed
    unfold Route at routed
    rw [declared] at routed
    obtain ⟨_, _, ⟨_, _, _, bad⟩ | ⟨_, bound, binds, prep⟩⟩ := routed
    · cases bad
    cases bound with
    | none => obtain ⟨_, _, bad⟩ := prep; cases bad
    | some plan =>
      obtain ⟨d, _, words⟩ := one_refusal (marks m (Scan.First.mem (P := fun m : descriptor.Method => m.rpc = call.rpc) look) plan binds) prep (shielded plan binds)
      rcases words told over (held plan binds).1 with bad | ⟨alerts, rfl⟩
      · exact .inl bad
      rcases words told' over' (held plan binds).2 with bad | ⟨alerts', rfl⟩
      · exact .inr (.inl bad)
      exact .inr (.inr (.inr ⟨_, alerts', rfl, rfl⟩))

open Publication FromDescriptors Authorization in
/-- **§4.3. What the caller may not see makes no difference to the answer.** Install any descriptors and policy, pin any caller, and send any bytes that
    call one resource by a name whose absence some requirement keeps from the caller. Resume the answer with any two histories of evidence that each leave
    some permission ungranted. The public functions give the same reply to both, but for the notices to the operator, unless the host itself answered
    what it was not asked. -/
theorem unseen_call {i : Installation} {caller : server.Caller} (inputs : Inputs i caller) {revision : Str} {call : request.Call} {aliases : Mappings}
    (input : CallInput i call aliases) {pin reply} (run : PublicCall i caller revision call aliases = .ok (.served pin reply)) {k c}
    (look : Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val (some m)) (declared : m.disposition = .Requirements)
    (shielded : ∀ plan, Bound pin.server.store.catalog m call aliases (some plan) → Shielded pin.server pin.authority m plan k c)
    {observations out rest observations' out' rest'} (rep : HistoryRepresentation observations) (rep' : HistoryRepresentation observations')
    (told : ObservationCalls observations reply out rest) (told' : ObservationCalls observations' reply out' rest') (over : Over out) (over' : Over out')
    (held : ∀ plan, Bound pin.server.store.catalog m call aliases (some plan) →
      Withheld pin.server pin.authority m plan observations ∧ Withheld pin.server pin.authority m plan observations') :
    Faulty out ∨ Faulty out' ∨ Alike out out' := by
  obtain ⟨known, answer, consumed⟩ := answered_by inputs input run rep told
  obtain ⟨_, _, consumed'⟩ := answered_by inputs input run rep' told'
  exact unseen_answer (fun _ mm _ => bound_marked known mm) answer look declared shielded consumed consumed' over over' held

#print axioms unseen_call
end AuthzProof.Released
