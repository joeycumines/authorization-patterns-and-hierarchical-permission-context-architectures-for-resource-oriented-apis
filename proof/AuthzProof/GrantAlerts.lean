module
public import AuthzProof.Publication

/-! §§3.3, 3.6. A supplied rule may have to be withheld from a context
    even when it is not declared private. Emit the operator's diagnostic
    before a deployment restriction can reject the grant. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Gives Expansion

def Reportable (p : Policy) (r : policy.Rule) (key : Str) :=
  r.may_error = true ∨ r.predicate ≠ none ∨ ¬ MayBePrivate p key r.scope

def PrivateAlert (r : policy.Rule) (key : Str) : policy.Alert :=
  ⟨key,r.scope,.PrivateRule⟩

open Classical in
def Report (p : Policy) (r : policy.Rule) (before after : Alerts) :=
  after.val = before.val ++
    (r.keys.val.filter (fun key => decide (r.hidden = true ∧ Reportable p r key))).map (PrivateAlert r)

theorem report_bound {p r before after} (h : Report p r before after) :
    after.val.length ≤ before.val.length + r.keys.val.length := by
  rw [h,List.length_append,List.length_map]
  exact Nat.add_le_add_left (List.length_filter_le ..) _

theorem report_private (p : Policy) (r : policy.Rule) (before : Alerts)
    (room : before.val.length + r.keys.val.length < UScalarTy.Usize.size) :
    Gives Eq (policy.expand.report_private p r before) (Report p r before) := by
  classical
  cases marked : r.hidden with
  | false =>
    refine ⟨before,_,by simp [policy.expand.report_private,marked],rfl,fun t => ?_⟩
    have quiet : r.keys.val.filter (fun key => decide (r.hidden = true ∧ Reportable p r key)) = [] :=
      List.filter_eq_nil_iff.mpr (by simp [marked])
    rw [Report,quiet,List.map_nil,List.append_nil]
    exact ⟨fun h => Slice.val_inj h,fun e => e ▸ rfl⟩
  | true =>
  suffices told : Gives Eq (policy.expand.report_private p r before) (fun after => after.val = before.val ++
      (r.keys.val.filter (fun key => decide (Reportable p r key))).map (PrivateAlert r)) from
    told.same fun after => by simp [Report,marked]
  let body := fun t : core.slice.iter.Iter Str × Alerts =>
    policy.expand.report_private_loop.body p r.scope r.predicate r.may_error t.1 t.2
  suffices aux : ∀ (keys : List Str) (v : Alerts), v.val.length + keys.length < UScalarTy.Usize.size →
      ∃ w, loop body (⟨keys⟩,v) = .ok w ∧
        w.val = v.val ++ (keys.filter fun key => decide (Reportable p r key)).map (PrivateAlert r) by
    obtain ⟨w,run,eq⟩ := aux _ _ room
    refine ⟨w,_,?_,rfl,fun t => ⟨fun h => Slice.val_inj (h.trans eq.symm),fun e => e.symm ▸ eq⟩⟩
    simp only [policy.expand.report_private,marked,ite_true]
    exact run
  intro keys
  induction keys with
  | nil => exact fun v _ => ⟨v,rfl,by simp⟩
  | cons key keys ih =>
    intro v cap
    rw [List.length_cons] at cap
    obtain ⟨b,call,iff⟩ := capable p key r.scope
    by_cases warn : Reportable p r key
    · let mid : Alerts := ⟨v.val ++ [PrivateAlert r key],by simp;omega⟩
      have push : alloc.vec.Vec.push v (PrivateAlert r key) = .ok mid := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      have go : body (⟨key::keys⟩,v) = .ok (.cont (⟨keys⟩,mid)) := by
        unfold PrivateAlert at push
        unfold Reportable at warn
        cases pred : r.predicate <;> cases risk : r.may_error <;> cases b <;>
          simp [body,policy.expand.report_private_loop.body,core.option.Option.is_some,
            textClone,nameClone,pred,risk,call,push,← iff] at warn ⊢
      obtain ⟨out,run,eq⟩ := ih mid (by simp [mid];omega)
      exact ⟨out,(SchemaRules.iterate_step go).trans run,by simp [eq,mid,warn]⟩
    have go : body (⟨key::keys⟩,v) = .ok (.cont (⟨keys⟩,v)) := by
      unfold Reportable at warn
      cases pred : r.predicate <;> cases risk : r.may_error <;> cases b <;>
        simp [body,policy.expand.report_private_loop.body,core.option.Option.is_some,
          pred,risk,call,← iff] at warn ⊢
    obtain ⟨out,run,eq⟩ := ih v (by omega)
    exact ⟨out,(SchemaRules.iterate_step go).trans run,by simp [eq,warn]⟩

abbrev Acc := Alerts × Rules
abbrev Output := Checked Rules × Alerts
abbrev Outcome := core.result.Result Acc (Fault × Alerts)

inductive Observed : Output → Outcome → Prop
  | success {rules notes} : Observed (.Ok rules,notes) (.Ok (notes,rules))
  | failure {err notes} : Observed (.Err err,notes) (.Err (err,notes))

def Checkpoint (notes : Alerts) (test : Checked α → Prop) (next : α → Outcome → Prop)
    (out : Outcome) :=
  ∃ checked, test checked ∧
    match checked with
    | .Ok value => next value out
    | .Err err => out = .Err (err,notes)

theorem checkpoint_ok {notes test} {next : α → Outcome → Prop} {final}
    (h : Checkpoint notes test next (.Ok final)) :
    ∃ x, test (.Ok x) ∧ next x (.Ok final) := by
  obtain ⟨_ | _,checked,h⟩ := h
  · exact ⟨_,checked,h⟩
  cases h

theorem checking {x : Result (Checked α)} {test : Checked α → Prop} {notes : Alerts}
    {next : α → Outcome → Prop} {V : β → Outcome → Prop} {g : Checked α → Result β}
    (run : Gives Eq x test)
    (on : ∀ v, test (.Ok v) → Gives V (g (.Ok v)) (next v))
    (off : ∀ e, ∃ c, g (.Err e) = .ok c ∧ V c (.Err (e,notes))) :
    Gives V (x >>= g) (Checkpoint notes test next) := by
  refine SchemaRules.bind_fact run (fun r h => ?_)
  cases r with
  | Ok v => exact on v h
  | Err e =>
    obtain ⟨_,exec,view⟩ := off e
    rw [exec];exact ret view

def RecordRule (v : Rules) (r : policy.Rule) (alerts : Alerts) (out : Outcome) :=
  ∃ w : Rules, w.val = v.val ++ [r] ∧ out = .Ok (alerts,w)

def Stop (err : Fault) (alerts : Alerts) (out : Outcome) := out = .Err (err,alerts)

def SessionGate (c : descriptor.Catalog) (p : Policy) (who : Str) (direct : Bool)
    (g : policy.Grant) (v : Rules) (r : policy.Rule) (notes : Alerts) :=
  Pick (direct = true ∧ r.hidden = true) (Stop .InvalidPrivacy notes) <|
  Pick (direct = true ∧ NotAdditive g) (Stop .NotAdditive notes) <|
  Pick (g.private = true ∧ g.effect = .Permit ∧ ¬ Nameable p c who g.scope) (Stop .InvalidPrivacy notes) <|
  Checkpoint notes (Privacy p r.keys g False direct) fun _ => RecordRule v r notes

def SessionStep (p : Policy) (c : descriptor.Catalog) (who : Str) (cred : policy.Ceiling) (direct : Bool)
    (state : Acc) (g : policy.Grant) :=
  Checkpoint state.1 (GrantCheck c p g false false) fun _ =>
  Checkpoint state.1 (Expansion.Meaning p g cred c state.2.len) fun rule out =>
    ∃ hidden, Marks p c who g true hidden ∧
      let r := {rule with hidden}
      ∃ notes, Report p r state.1 notes ∧ SessionGate c p who direct g state.2 r notes out

theorem recorded {v : Rules} {r : policy.Rule} {alerts : Alerts} {rest : List policy.Grant}
    {g : Rules → Result (ControlFlow (core.slice.iter.Iter policy.Grant × Acc) Output)}
    (room : v.val.length + 1 < UScalarTy.Usize.size)
    (next : ∀ w, g w = .ok (.cont (⟨rest⟩,alerts,w))) :
    Gives (Turned Observed rest) (alloc.vec.Vec.push v r >>= g) (RecordRule v r alerts) := by
  let w : Rules := ⟨v.val ++ [r],by simpa using room⟩
  have push : alloc.vec.Vec.push v r = .ok w := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
  refine ⟨_,_,by rw [push];exact next w,Turned.on,fun o => ⟨?_,fun e => ⟨w,rfl,e⟩⟩⟩
  rintro ⟨t,eq,same⟩
  rw [show t = w from Slice.val_inj eq] at same;exact same

#print axioms report_private
end AuthzProof.Grants
