module
public import AuthzProof.GrantVisibility

/-! §§3.3, 3.6. Assigned rules retain subject-specific privacy marks
    without changing the decision key set or its origin. The roster
    includes only bindings belonging to this principal. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Gives Expansion Assignments

abbrev Rules := Slice policy.Rule
abbrev Keys := Slice Str
abbrev Alerts := Slice policy.Alert
abbrev Fault := policy.expand.PolicyError

def Accept (v : α) (o : Checked α) := o = .Ok v
def Reject (e : Fault) (o : Checked α) := o = .Err e

def Append (v : Slice α) (x : α) (o : Checked (Slice α)) :=
  ∃ w, (w : Slice α).val = v.val ++ [x] ∧ o = .Ok w

theorem append {v : Slice α} {x : α} {g : Slice α → Result β} {V : β → Checked (Slice α) → Prop}
    (room : v.val.length+1 < UScalarTy.Usize.size)
    (next : ∀ w, ∃ c, g w = .ok c ∧ V c (.Ok w)) :
    Gives V (alloc.vec.Vec.push v x >>= g) (Append v x) := by
  let w : Slice α := ⟨v.val ++ [x],by simpa using room⟩
  have push : alloc.vec.Vec.push v x = .ok w := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
  obtain ⟨c,run,view⟩ := next w
  refine ⟨c,_,by rw [push];exact run,view,fun _ => ⟨?_,fun e => ⟨w,rfl,e⟩⟩⟩
  rintro ⟨t,eq,same⟩;rw [show t = w from Slice.val_inj eq] at same;exact same

theorem expand_gives (p : Policy) (sites : Slice policy.ScopedCeiling) (c : descriptor.Catalog) (g : policy.Grant) (cred : policy.Ceiling)
    (id : Std.Usize) :
    Gives Eq (policy.expand.Policy.expand p c g cred sites id) (Expansion.Meaning p sites.val g cred c id) :=
  of_iff (by obtain ⟨r,run,_⟩ := total_of_reach reach p sites g cred c id;exact ⟨r,run⟩)
    (exact_of_reach reach p sites g cred c id)

/-- Whether the principal may not learn that this rule exists. -/
def Marks (p : Policy) (c : descriptor.Catalog) (principal : Str) (g : policy.Grant) (direct hidden : Bool) : Prop :=
  hidden = true ↔ Hidden p c principal g (direct = true)

theorem marks {p} (valid : ScopeNames p) (c : descriptor.Catalog) (principal : Str)
    (g : policy.Grant) (hg : Canonical g.scope) (direct : Bool) :
    Gives Eq (policy.expand.Policy.is_private_for_subject p c principal g direct) (Marks p c principal g direct) := by
  obtain ⟨b,run,law⟩ := hidden valid c principal g hg direct
  exact ⟨b,b,run,rfl,fun x => ⟨fun h => Bool.eq_iff_iff.mpr (h.trans law.symm),fun e => e.symm ▸ law⟩⟩

def Direct : Recipient → Bool
  | .Subject _ => true
  | .Group _ => false

def StoredStep (p : Policy) (sites : List policy.ScopedCeiling) (c : descriptor.Catalog) (principal : Str) (cred : policy.Ceiling)
    (v : Rules) (a : Assignment) : Checked Rules → Prop :=
  Pick (Member p principal a.recipient)
    (Then (Expansion.Meaning p sites a.grant cred c v.len) fun rule o =>
      ∃ hidden, Marks p c principal a.grant (Direct a.recipient) hidden ∧
        Append v {rule with hidden} o)
    (Accept v)

def Stored (p : Policy) (sites : List policy.ScopedCeiling) (c : descriptor.Catalog) (principal : Str) (cred : policy.Ceiling) :=
  Goes (StoredStep p sites c principal cred) Accept (alloc.vec.Vec.new _) p.bindings.val

theorem stored_grows {p sites c who cred v a w} (step : StoredStep p sites c who cred v a (.Ok w)) :
    w.val.length ≤ v.val.length+1 := by
  rcases step with ⟨_,step⟩ | ⟨_,eq⟩
  · obtain ⟨_,_,_,_,_,eq,same⟩ := SchemaRules.Then.ok step
    cases same;simp [eq]
  cases eq;omega

theorem stored_bound {p sites c who cred rules} (h : Stored p sites c who cred (.Ok rules)) :
    rules.val.length ≤ p.bindings.val.length := by
  have inv : ∀ {xs v}, Goes (StoredStep p sites c who cred) Accept v xs (.Ok rules) →
      rules.val.length ≤ v.val.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro v h;cases h with | nil eq => cases eq;simp
    | cons x xs ih =>
      intro v h
      cases h with
      | on step tail =>
        have := stored_grows step
        have rest := ih tail
        rw [List.length_cons];omega
  simpa using inv h

/-! ## What the operator is told

A fault stops the expansion and no rule is given out, but the operator still learns what to repair. -/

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

/-- A grant that reaches over a ceiling is reported for each of its permissions that does. -/
def OverCeiling (g : policy.Grant) (k : descriptor.Key) : policy.Alert := ⟨k.permission.key,g.scope,.BroaderThanCeiling⟩

open Classical in
noncomputable def Overreach (p : Policy) (sites : List policy.ScopedCeiling) (c : descriptor.Catalog) (g : policy.Grant) (cred : policy.Ceiling) : List policy.Alert :=
  (c.keys.val.filter fun k => decide (UnsafeSite p sites g cred k)).map (OverCeiling g)

/-- The next rule, or the fault with the reason for it. -/
def Expands (p : Policy) (sites : List policy.ScopedCeiling) (c : descriptor.Catalog) (g : policy.Grant) (cred : policy.Ceiling) (state : Acc)
    (next : policy.Rule → Outcome → Prop) (out : Outcome) :=
  ∃ result, Expansion.Meaning p sites g cred c state.2.len result ∧
    match result with
    | .Ok rule => next rule out
    | .Err err => ∃ notes : Alerts, notes.val = state.1.val ++ Overreach p sites c g cred ∧ out = .Err (err,notes)

theorem expands_ok {p sites c g cred state} {next : policy.Rule → Outcome → Prop} {final}
    (h : Expands p sites c g cred state next (.Ok final)) :
    ∃ r, Expansion.Meaning p sites g cred c state.2.len (.Ok r) ∧ next r (.Ok final) := by
  obtain ⟨_ | _,made,h⟩ := h
  · exact ⟨_,made,h⟩
  obtain ⟨_,_,h⟩ := h
  cases h

open Classical in
private theorem over_ceiling (p : Policy) (sites : Slice policy.ScopedCeiling) (g : policy.Grant) (cred : policy.Ceiling) (keys : List descriptor.Key) (notes : Alerts)
    (room : notes.val.length + keys.length < UScalarTy.Usize.size) :
    ∃ after : Alerts, policy.expand.expanded_loop ⟨keys⟩ p g cred sites notes = .ok after ∧
      after.val = notes.val ++ (keys.filter fun k => decide (UnsafeSite p sites.val g cred k)).map (OverCeiling g) := by
  let body := fun t : core.slice.iter.Iter descriptor.Key × Alerts => policy.expand.expanded_loop.body p g cred sites t.1 t.2
  change ∃ after : Alerts, loop body (⟨keys⟩,notes) = .ok after ∧ _
  induction keys generalizing notes with
  | nil => exact ⟨notes,rfl,by simp⟩
  | cons k keys ih =>
    rw [List.length_cons] at room
    obtain ⟨b,bindable,domain⟩ := reach k g.scope
    obtain ⟨s,selected,action⟩ := Selection.grant p g k.permission
    by_cases bad : UnsafeSite p sites.val g cred k
    · let mid : Alerts := ⟨notes.val ++ [OverCeiling g k],by simp;omega⟩
      have push : alloc.vec.Vec.push notes (OverCeiling g k) = .ok mid := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      have go : body (⟨k::keys⟩,notes) = .ok (.cont (⟨keys⟩,mid)) := by
        have yes := domain.mpr bad.1.1
        have chosen := action.mpr bad.1.2
        rcases attenuation reach sites g k cred with ⟨_,refused⟩ | ⟨no,_⟩ | ⟨_,no,_⟩
        · unfold OverCeiling at push
          simp [body,policy.expand.expanded_loop.body,bindable,selected,yes,chosen,refused,textClone,nameClone,push]
        · exact (no (.inr bad.2.1)).elim
        · exact (no bad.2).elim
      obtain ⟨out,run,eq⟩ := ih mid (by simp [mid];omega)
      exact ⟨out,(SchemaRules.iterate_step go).trans run,by simp [eq,mid,bad]⟩
    have go : body (⟨k::keys⟩,notes) = .ok (.cont (⟨keys⟩,notes)) := by
      cases b with
      | false => simp [body,policy.expand.expanded_loop.body,bindable]
      | true =>
      cases s with
      | false => simp [body,policy.expand.expanded_loop.body,bindable,selected]
      | true =>
        rcases attenuation reach sites g k cred with ⟨over,_⟩ | ⟨_,drop⟩ | ⟨_,_,keep⟩
        · exact (bad ⟨⟨domain.mp rfl,action.mp rfl⟩,over⟩).elim
        · simp [body,policy.expand.expanded_loop.body,bindable,selected,drop]
        · simp [body,policy.expand.expanded_loop.body,bindable,selected,keep]
    obtain ⟨out,run,eq⟩ := ih notes (by omega)
    exact ⟨out,(SchemaRules.iterate_step go).trans run,by simp [eq,bad]⟩

/-- Go on from the rule, or stop with what the operator is told. -/
theorem expanding {p c g cred} {sites : Slice policy.ScopedCeiling} {state : Acc} (room : state.1.val.length + c.keys.val.length < UScalarTy.Usize.size)
    {next : policy.Rule → Outcome → Prop} {V : β → Outcome → Prop} {f : Checked policy.Rule × Alerts → Result β}
    (on : ∀ r, Expansion.Meaning p sites.val g cred c state.2.len (.Ok r) → Gives V (f (.Ok r,state.1)) (next r))
    (off : ∀ e notes, ∃ b, f (.Err e,notes) = .ok b ∧ V b (.Err (e,notes))) :
    Gives V (policy.expand.expanded c p g cred sites state.2.len state.1 >>= f) (Expands p sites.val c g cred state next) := by
  unfold policy.expand.expanded
  obtain ⟨r,_,run,rfl,only⟩ := expand_gives p sites c g cred state.2.len
  conv => arg 3; ext; simp only [Expands,only,exists_eq_left]
  rw [run,bind_ok]
  cases r with
  | Ok r => exact on r ((only _).mpr rfl)
  | Err e =>
    obtain ⟨after,told,eq⟩ := over_ceiling p sites g cred c.keys.val state.1 room
    obtain ⟨b,exec,view⟩ := off e after
    refine ⟨b,_,?_,view,fun out => ⟨?_,fun same => ⟨after,by rw [eq,Overreach],same⟩⟩⟩
    · change (policy.expand.expanded_loop ⟨c.keys.val⟩ p g cred sites state.1 >>= fun alerts1 => .ok (.Err e,alerts1)) >>= f = _
      rw [told];exact exec
    · rintro ⟨notes,eq',same⟩
      rw [show notes = after from Slice.val_inj (eq'.trans eq.symm)] at same;exact same

def AssignedStep (p : Policy) (sites : List policy.ScopedCeiling) (c : descriptor.Catalog) (principal : Str) (cred : policy.Ceiling)
    (state : Acc) (a : Assignment) : Outcome → Prop :=
  Pick (Member p principal a.recipient)
    (Expands p sites c a.grant cred state fun rule out =>
      ∃ hidden, Marks p c principal a.grant (Direct a.recipient) hidden ∧
        RecordRule state.2 {rule with hidden} state.1 out)
    (· = .Ok state)

/-- The stored rules, or the first fault in the stored grants with the reason for it. -/
def Assigned (p : Policy) (sites : List policy.ScopedCeiling) (c : descriptor.Catalog) (principal : Str) (cred : policy.Ceiling) (state : Acc) (xs : List Assignment) :
    Outcome → Prop :=
  Goes (AssignedStep p sites c principal cred) (fun st o => o = .Ok st) state xs

theorem assigned_step_ok {p sites c who cred state a w} (h : AssignedStep p sites c who cred state a (.Ok w)) :
    w.1 = state.1 ∧ StoredStep p sites c who cred state.2 a (.Ok w.2) := by
  rcases h with ⟨ours,h⟩ | ⟨other,same⟩
  · obtain ⟨r,made,hidden,marks,rules,eq,same⟩ := expands_ok h
    cases same
    exact ⟨rfl,.inl ⟨ours,.inl ⟨_,made,hidden,marks,rules,eq,rfl⟩⟩⟩
  · cases same;exact ⟨rfl,.inr ⟨other,rfl⟩⟩

theorem assigned_ok {p sites c who cred state xs w} (h : Assigned p sites c who cred state xs (.Ok w)) :
    w.1 = state.1 ∧ Goes (StoredStep p sites c who cred) Accept state.2 xs (.Ok w.2) := by
  induction xs generalizing state with
  | nil => cases h with | nil eq => cases eq;exact ⟨rfl,.nil rfl⟩
  | cons x xs ih =>
    cases h with
    | on step rest =>
      obtain ⟨same,one⟩ := assigned_step_ok step
      obtain ⟨last,more⟩ := ih rest
      exact ⟨last.trans same,.on one more⟩

theorem assigned_err {p sites c who cred state xs e} (h : Assigned p sites c who cred state xs (.Err e)) :
    Goes (StoredStep p sites c who cred) Accept state.2 xs (.Err e.1) := by
  induction xs generalizing state with
  | nil => cases h with | nil eq => cases eq
  | cons x xs ih =>
    cases h with
    | on step rest => exact .on (assigned_step_ok step).2 (ih rest)
    | err step =>
      refine .err ?_
      rcases step with ⟨ours,r,made,h⟩ | ⟨_,bad⟩
      · cases r with
        | Ok r => obtain ⟨_,_,_,_,bad⟩ := h;cases bad
        | Err e' =>
          obtain ⟨notes,_,same⟩ := h
          cases same
          exact .inl ⟨ours,.inr ⟨_,made,rfl⟩⟩
      · cases bad

theorem recorded {α : Type} {v : Rules} {r : policy.Rule} {alerts : Alerts} {rest : List α}
    {g : Rules → Result (ControlFlow (core.slice.iter.Iter α × Acc) Output)}
    (room : v.val.length + 1 < UScalarTy.Usize.size)
    (next : ∀ w, g w = .ok (.cont (⟨rest⟩,alerts,w))) :
    Gives (Turned Observed rest) (alloc.vec.Vec.push v r >>= g) (RecordRule v r alerts) := by
  let w : Rules := ⟨v.val ++ [r],by simpa using room⟩
  have push : alloc.vec.Vec.push v r = .ok w := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
  refine ⟨_,_,by rw [push];exact next w,Turned.on,fun o => ⟨?_,fun e => ⟨w,rfl,e⟩⟩⟩
  rintro ⟨t,eq,same⟩
  rw [show t = w from Slice.val_inj eq] at same;exact same

private abbrev assignedBody (c : descriptor.Catalog) (p : Policy) (sites : Slice policy.ScopedCeiling) (principal : Str) (cred : policy.Ceiling)
    (t : core.slice.iter.Iter Assignment × Acc) :=
  policy.expand.assigned_loop.body c p.roles p.bindings p.memberships p.boundaries p.visible_parents
    p.ceilings p.as_written_types principal cred sites t.1 t.2.1 t.2.2

theorem assigned_gives {p} (valid : ScopeNames p) (sites : Slice policy.ScopedCeiling) (c : descriptor.Catalog)
    (principal : Str) (cred : policy.Ceiling) (notes : Alerts) (room : notes.val.length + c.keys.val.length < UScalarTy.Usize.size) :
    Gives Observed (policy.expand.assigned c p principal cred sites notes)
      (Assigned p sites.val c principal cred (notes,alloc.vec.Vec.new _) p.bindings.val) := by
  refine each (body := assignedBody c p sites principal cred) (V := Observed) (step := AssignedStep p sites.val c principal cred)
    (stop := fun st o => o = .Ok st) (fun xs v => v.2.val.length + xs.length < UScalarTy.Usize.size ∧ v.1 = notes ∧ xs ⊆ p.bindings.val)
    (fun _ _ => ret (.done .success)) (fun a xs v h => ⟨?_,?_⟩) p.bindings.val (notes,alloc.vec.Vec.new _)
    ⟨by simpa using p.bindings.bound,rfl,fun _ h => h⟩
  · have cap := h.1
    rw [List.length_cons] at cap
    have hg := valid.assignments a (h.2.2 List.mem_cons_self)
    unfold assignedBody policy.expand.assigned_loop.body AssignedStep
    obtain ⟨_,call,spec⟩ := member p principal a.recipient
    refine known rfl (known call (pick_iff spec (fun _ => ?_) (fun _ => ret .on)))
    refine expanding (by rw [h.2.1];exact room) (fun rule _ => ?_) (fun _ _ => ⟨_,rfl,.err .failure⟩)
    cases a.recipient <;> refine known rfl (known rfl (SchemaRules.bind_fact
      (marks valid c principal a.grant hg _) (fun _ _ => ?_)))
    all_goals exact recorded (v := v.2) (by omega) fun _ => rfl
  · intro w step
    have cap := h.1
    rw [List.length_cons] at cap
    obtain ⟨same,one⟩ := assigned_step_ok step
    have := stored_grows one
    exact ⟨by omega,same.trans h.2.1,fun _ mem => h.2.2 (List.mem_cons_of_mem _ mem)⟩

#print axioms assigned_gives
end AuthzProof.Grants
