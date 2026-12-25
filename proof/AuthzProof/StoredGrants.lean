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

theorem expand_gives (p : Policy) (c : descriptor.Catalog) (g : policy.Grant) (cred : policy.Ceiling)
    (id : Std.Usize) :
    Gives Eq (policy.expand.Policy.expand p c g cred id) (Expansion.Meaning p g cred c id) :=
  of_iff (by obtain ⟨r,run,_⟩ := total_of_reach reach p g cred c id;exact ⟨r,run⟩)
    (exact_of_reach reach p g cred c id)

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

def StoredStep (p : Policy) (c : descriptor.Catalog) (principal : Str) (cred : policy.Ceiling)
    (v : Rules) (a : Assignment) : Checked Rules → Prop :=
  Pick (Member p principal a.recipient)
    (Then (Expansion.Meaning p a.grant cred c v.len) fun rule o =>
      ∃ hidden, Marks p c principal a.grant (Direct a.recipient) hidden ∧
        Append v {rule with hidden} o)
    (Accept v)

def Stored (p : Policy) (c : descriptor.Catalog) (principal : Str) (cred : policy.Ceiling) :=
  Goes (StoredStep p c principal cred) Accept (alloc.vec.Vec.new _) p.bindings.val

theorem stored_grows {p c who cred v a w} (step : StoredStep p c who cred v a (.Ok w)) :
    w.val.length ≤ v.val.length+1 := by
  rcases step with ⟨_,step⟩ | ⟨_,eq⟩
  · obtain ⟨_,_,_,_,_,eq,same⟩ := SchemaRules.Then.ok step
    cases same;simp [eq]
  cases eq;omega

theorem stored_bound {p c who cred rules} (h : Stored p c who cred (.Ok rules)) :
    rules.val.length ≤ p.bindings.val.length := by
  have inv : ∀ {xs v}, Goes (StoredStep p c who cred) Accept v xs (.Ok rules) →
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

private abbrev assignedBody (c : descriptor.Catalog) (p : Policy) (principal : Str) (cred : policy.Ceiling)
    (t : core.slice.iter.Iter Assignment × Rules) :=
  policy.expand.assigned_loop.body c p.roles p.bindings p.memberships p.boundaries p.visible_parents
    p.ceilings p.as_written_types principal cred t.1 t.2

theorem assigned_gives {p} (valid : ScopeNames p) (c : descriptor.Catalog)
    (principal : Str) (cred : policy.Ceiling) :
    Gives Eq (policy.expand.assigned c p principal cred) (Stored p c principal cred) := by
  refine each (body := assignedBody c p principal cred) (V := Eq) (step := StoredStep p c principal cred)
    (stop := Accept) (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size ∧ xs ⊆ p.bindings.val)
    (fun _ _ => ret (.done rfl)) (fun a xs v h => ⟨?_,?_⟩) p.bindings.val (alloc.vec.Vec.new _)
    ⟨by simpa using p.bindings.bound,fun _ h => h⟩
  · have cap := h.1
    rw [List.length_cons] at cap
    have hg := valid.assignments a (h.2 List.mem_cons_self)
    unfold assignedBody policy.expand.assigned_loop.body StoredStep
    obtain ⟨_,call,spec⟩ := member p principal a.recipient
    refine known rfl (known call (pick_iff spec (fun _ => ?_) (fun _ => ret .on)))
    refine tries (expand_gives p c a.grant cred _) (fun rule _ => ?_) (fun _ => ⟨_,rfl,.err rfl⟩)
    cases a.recipient <;> refine known rfl (SchemaRules.bind_fact
      (marks valid c principal a.grant hg _) (fun _ _ => ?_))
    all_goals exact append (v := v) (by omega) fun _ => ⟨_,rfl,.on⟩
  · intro w step
    have cap := h.1
    rw [List.length_cons] at cap
    have := stored_grows step
    exact ⟨by omega,fun _ mem => h.2 (List.mem_cons_of_mem _ mem)⟩

#print axioms assigned_gives
end AuthzProof.Grants
