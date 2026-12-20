module
public import AuthzProof.GrantVisibility
public import AuthzProof.Roles
public import AuthzProof.Service
public import AuthzProof.Ceiling

/-! `effective_grants` returns exactly the caller's `Rules`, and an error exactly when `Faulty` (§3). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open core.slice.iter (Iter)
open scoped Classical
set_option linter.deprecated.syntax false
namespace AuthzProof.Grants
open Triple RequestTree
open Scan (First)
open Hierarchy Selection Expansion Assignments
open Answer (Seeks seek seek_any lawful)
attribute [local spec 1] RequestTree.any

/-! ## Ceilings -/

private theorem joined_ascii (parts : List (List Std.U8)) (h : ∀ part ∈ parts, ∀ b ∈ part, b.val < 128) :
    ∀ b ∈ List.intercalate [Service.dot] parts, b.val < 128 := by
  induction parts with
  | nil => simp
  | cons part rest ih =>
    rw [List.forall_mem_cons] at h
    cases rest with
    | nil => simpa using h.1
    | cons next tail =>
      intro b hb
      rw [List.intercalate_cons_cons] at hb
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact h.1 b hb
        · rw [List.mem_singleton.mp hb]; decide
      · exact ih h.2 b hb

theorem dns_text (s : name.Text) (h : Service.Dns s) : Utf8Valid s.val := by
  apply Utf8Valid.of_ascii
  intro b hb
  rw [← List.intercalate_splitOn Service.dot (xs := s.val)] at hb
  refine joined_ascii _ (fun part hp x hx => ?_) b hb
  rcases (h.2 part hp).1.chars x hx with alnum | eq
  · unfold Service.AsciiAlnum at alnum; omega
  · rw [eq]; decide

theorem ceiling_spec (c : policy.Ceiling) : ⦃⌜True⌝⦄ policy.expand.Ceiling.validate c
    ⦃⇓? r => ⌜match r with | .Ok _ => Ceiling.Valid Service.Dns c | .Err _ => ¬ Ceiling.Valid Service.Dns c⌝⦄ :=
  partial_iff.mpr fun _ r e => by
    obtain ⟨r', e', yes, no⟩ := Ceiling.validate Service.Dns Service.dns (fun _ h => h.bound) dns_text c
    cases e'.symm.trans e
    cases r with
    | Ok u => exact yes.mp rfl
    | Err x => exact fun v => nomatch yes.mpr v

/-! ## The keys a grant selects -/

theorem key_clone_spec (t : name.Text) : ⦃⌜True⌝⦄ name.Text.Insts.CoreCloneClone.clone t ⦃⇓? r => ⌜r = t⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases (textClone t).symm.trans e; rfl

theorem selected_spec (p : store.Policy) (c : descriptor.Catalog) (g) : ⦃⌜True⌝⦄ policy.expand.Policy.selected_keys p c g
    ⦃⇓? v => ⌜∀ t, t ∈ v.val ↔ ∃ k ∈ c.keys.val, k.permission.key = t ∧ Selected p g k.permission⌝⦄ := by
  have walk := loop_partial (body := fun (x : Iter descriptor.Key × alloc.vec.Vec name.Text) =>
      policy.expand.Policy.selected_keys_loop.body p g x.1 x.2)
    (fun x => ∃ before, c.keys.val = before ++ x.1.remaining ∧
      ∀ t, t ∈ x.2.val ↔ ∃ k ∈ before, k.permission.key = t ∧ Selected p g k.permission)
    (fun v => ∀ t, t ∈ v.val ↔ ∃ k ∈ c.keys.val, k.permission.key = t ∧ Selected p g k.permission)
    (by
      rintro ⟨it, v⟩ ⟨before, all, mem⟩
      dsimp only at all mem ⊢
      unfold policy.expand.Policy.selected_keys_loop.body
      returned [matches_spec, key_clone_spec]
      all_goals first
        | (have e := Answer.Next.last ‹_› ‹_›
           rw [all, e, List.append_nil]; exact mem)
        | (have e := Answer.Next.more ‹_› ‹_›
           refine ⟨before ++ [_], by rw [all, e]; exact (List.append_assoc _ [_] _).symm, fun t => ?_⟩
           have := mem t
           simp only [*, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
           grind))
  unfold policy.expand.Policy.selected_keys policy.expand.Policy.selected_keys_loop descriptor.Catalog.impl.keys
  simp only [core.slice.iter.iter_eq_ok, core.slice.iter.into_iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
  exact walk _ ⟨[], rfl, by simp [alloc.vec.Vec.new]⟩

/-! ## What the subject may not learn -/

section
variable (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text)
    (regular : ∀ m ∈ c.methods.val, ∀ r ∈ m.requirements.val, Alternation.Regular r.binding.patterns.val)
include regular

theorem private_spec (g : policy.Grant) (direct : Bool) (key) : ⦃⌜True⌝⦄
    policy.expand.Policy.is_private_for_subject_and_key p c subject g direct key
    ⦃⇓? b => ⌜b = true ↔ Hidden p c subject g (direct = true) key⌝⦄ := by
  have named := nameable_spec p c subject regular
  unfold policy.expand.Policy.is_private_for_subject_and_key policy.expand.Policy.is_private_rule_for_key
    policy.expand.names_own_scope Hidden
  returned [crosses_spec, effect_spec, named]
  all_goals grind

theorem hidden_spec (caller : server.Caller) (same : caller.principal = subject) (g) (direct : Bool) (keys : Slice name.Text) :
    ⦃⌜True⌝⦄ policy.expand.hidden_keys c p caller g direct keys
    ⦃⇓? v => ⌜v.val = keys.val.filter fun k => decide (Hidden p c subject g (direct = true) k)⌝⦄ := by
  subst same
  have secret := private_spec p c caller.principal regular
  have walk := loop_partial (body := fun (x : Iter name.Text × alloc.vec.Vec name.Text) =>
      policy.expand.hidden_keys_loop.body c p caller g direct x.1 x.2)
    (fun x => ∃ before, keys.val = before ++ x.1.remaining ∧
      x.2.val = before.filter fun k => decide (Hidden p c caller.principal g (direct = true) k))
    (fun v => v.val = keys.val.filter fun k => decide (Hidden p c caller.principal g (direct = true) k))
    (by
      rintro ⟨it, v⟩ ⟨before, all, mem⟩
      dsimp only at all mem ⊢
      unfold policy.expand.hidden_keys_loop.body
      returned [secret, key_clone_spec]
      all_goals first
        | (have e := Answer.Next.last ‹_› ‹_›
           rw [all, e, List.append_nil]; exact mem)
        | (have e := Answer.Next.more ‹_› ‹_›
           refine ⟨before ++ [_], by rw [all, e]; exact (List.append_assoc _ [_] _).symm, ?_⟩
           simp_all [List.filter_append, List.filter_cons]))
  unfold policy.expand.hidden_keys policy.expand.hidden_keys_loop
  simp only [core.slice.iter.into_iter_eq_ok, bind_ok]
  exact walk _ ⟨[], rfl, by simp [alloc.vec.Vec.new]⟩
end

/-! ## Faults -/

theorem scope_spec (c n) : ⦃⌜True⌝⦄ policy.expand.Catalog.scope c n
    ⦃⇓? r => ⌜match r with
      | .Ok _ => ¬ (n.segments.val ≠ [] ∧ ¬ IsResource c n)
      | .Err _ => n.segments.val ≠ [] ∧ ¬ IsResource c n⌝⦄ := by
  unfold policy.expand.Catalog.scope
  returned [root_spec, is_resource_spec] <;> simp_all

theorem names_spec (p : store.Policy) (ns) : ⦃⌜True⌝⦄ policy.expand.Policy.validate_names p ns
    ⦃⇓? r => ⌜match r with
      | .Ok _ => ns.val ≠ [] ∧ ∀ n ∈ ns.val, Roles.Defined p n
      | .Err _ => ¬ (ns.val ≠ [] ∧ ∀ n ∈ ns.val, Roles.Defined p n)⌝⦄ :=
  partial_iff.mpr fun _ r e => by
    obtain ⟨r', e', means⟩ := Roles.names p ns
    cases e'.symm.trans e
    cases r with
    | Ok u => exact (Roles.names_meaning_ok p ns).mp means
    | Err x =>
      intro good
      have := (Roles.names_iff p ns _).mpr ((Roles.names_meaning_ok p ns).mpr good)
      cases this.symm.trans e

theorem selectors_spec (c : descriptor.Catalog) (bound : Authoring.ServiceBound c) (ss : Slice policy.Selector) :
    ⦃⌜True⌝⦄ policy.expand.Catalog.selectors c ss false
    ⦃⇓? r => ⌜match r with
      | .Ok _ => ss.val ≠ [] ∧ ∀ s ∈ ss.val, Authoring.ValidResource c s.resource ∧
          ∀ op, s.action = .Operation op → Authoring.LowerCamel op
      | .Err _ => ¬ (ss.val ≠ [] ∧ ∀ s ∈ ss.val, Authoring.ValidResource c s.resource ∧
          ∀ op, s.action = .Operation op → Authoring.LowerCamel op)⌝⦄ :=
  partial_iff.mpr fun _ r e => by
    obtain ⟨r', e', means⟩ := Authoring.selectors_total c bound ss false
    cases e'.symm.trans e
    have one : ∀ s : policy.Selector, (¬ ∃ x, Authoring.SelectorError c false s x) ↔
        Authoring.ValidResource c s.resource ∧ ∀ op, s.action = .Operation op → Authoring.LowerCamel op := by
      intro s
      constructor
      · intro no
        have valid : Authoring.ValidResource c s.resource := Classical.byContradiction fun h => no ⟨.InvalidResourceType, h⟩
        refine ⟨valid, fun op act => Classical.byContradiction fun h => no ⟨.InvalidOperation, valid, ?_⟩⟩
        simp [Authoring.InvalidAction, act, h]
      · rintro ⟨valid, camel⟩ ⟨x, bad⟩
        cases x <;> simp only [Authoring.SelectorError] at bad
        · exact bad valid
        · have := bad.2
          unfold Authoring.InvalidAction at this
          split at this <;> simp_all
    unfold Authoring.SelectorMeaning at means
    cases all : ss.val with
    | nil => simp_all
    | cons s rest =>
      simp only [all] at means
      cases r with
      | Ok u => exact ⟨by simp, fun s hs => (one s).mp (means s hs)⟩
      | Err x =>
        obtain ⟨s', first, _⟩ := means
        exact fun good => (one s').mpr (good.2 s' first.mem) first.1

/-- What `check_grant` refuses, beside what privacy refuses. -/
def Crooked (p : store.Policy) (c : descriptor.Catalog) (additive : Prop) (g : policy.Grant) : Prop :=
  (g.scope.segments.val ≠ [] ∧ ¬ IsResource c g.scope) ∨ ¬ Ceiling.Valid Service.Dns g.ceiling ∨
  ¬ Selectable p c g.selection ∨ (∃ t, g.predicate = some t ∧ t.val = []) ∨
  (additive ∧ (g.effect = .Forbid ∨ g.predicate ≠ none ∨ g.may_error = true))

theorem empty_text_spec (t : name.Text) : ⦃⌜True⌝⦄ name.Text.is_empty t ⦃⇓? b => ⌜b = true ↔ t.val = []⌝⦄ :=
  partial_iff.mpr fun _ _ e => by unfold name.Text.is_empty at e; cases e; simp

/-- The order of the checks, whatever each of them asks. -/
theorem check_order (p : store.Policy) (c : descriptor.Catalog) (g) (direct : Bool) {A B S : Prop}
    (scope : ⦃⌜True⌝⦄ policy.expand.Catalog.scope c g.scope ⦃⇓? r => ⌜match r with | .Ok _ => ¬ A | .Err _ => A⌝⦄)
    (ceiling : ⦃⌜True⌝⦄ policy.expand.Ceiling.validate g.ceiling ⦃⇓? r => ⌜match r with | .Ok _ => B | .Err _ => ¬ B⌝⦄)
    (roles : ∀ ns, ⦃⌜True⌝⦄ policy.expand.Policy.validate_names p ns
      ⦃⇓? r => ⌜∀ v, g.selection = .Roles v → ns = v → match r with | .Ok _ => S | .Err _ => ¬ S⌝⦄)
    (selectors : ∀ ss, ⦃⌜True⌝⦄ policy.expand.Catalog.selectors c ss false
      ⦃⇓? r => ⌜∀ v, g.selection = .Selectors v → ss = v → match r with | .Ok _ => S | .Err _ => ¬ S⌝⦄) :
    ⦃⌜True⌝⦄ policy.expand.check_grant c p g direct false
    ⦃⇓? r => ⌜match r with
      | .Ok _ => ¬ (A ∨ ¬ B ∨ ¬ S ∨ (∃ t, g.predicate = some t ∧ t.val = []) ∨
          (direct = true ∧ (g.effect = .Forbid ∨ g.predicate ≠ none ∨ g.may_error = true)))
      | .Err _ => A ∨ ¬ B ∨ ¬ S ∨ (∃ t, g.predicate = some t ∧ t.val = []) ∨
          (direct = true ∧ (g.effect = .Forbid ∨ g.predicate ≠ none ∨ g.may_error = true))⌝⦄ := by
  unfold policy.expand.check_grant
  returned [scope, ceiling, roles, selectors, effect_spec, empty_text_spec]
  all_goals clear roles selectors scope ceiling
  all_goals repeat' (rename core.result.Result Unit _ => r; cases r)
  all_goals dsimp only at *
  all_goals try contradiction
  all_goals try (rename ∀ v, g.selection = _ → _ => pick; replace pick := pick _ (by assumption) rfl)
  all_goals grind [is_some_eq]

theorem check_spec (p : store.Policy) (c : descriptor.Catalog) (bound : Authoring.ServiceBound c) (g) (direct : Bool) :
    ⦃⌜True⌝⦄ policy.expand.check_grant c p g direct false
    ⦃⇓? r => ⌜match r with | .Ok _ => ¬ Crooked p c (direct = true) g | .Err _ => Crooked p c (direct = true) g⌝⦄ :=
  check_order p c g direct (scope_spec c g.scope) (ceiling_spec g.ceiling)
    (fun ns => partial_iff.mpr fun _ r e v sel same => by
      have := of_ok (names_spec p ns) trivial e
      subst same; unfold Selectable; rw [sel]; exact this)
    (fun ss => partial_iff.mpr fun _ r e v sel same => by
      have := of_ok (selectors_spec c bound ss) trivial e
      subst same; unfold Selectable; rw [sel]; exact this)

/-- With no key left to judge by name, only the keys a private rule selects can spoil it. -/
theorem privacy_spec (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text) (g) (direct : Bool)
    (kept : ¬ (g.private = true ∧ g.effect = .Permit ∧ ¬ Nameable p c subject g.scope)) : ⦃⌜True⌝⦄
    policy.expand.Policy.check_grant_privacy p c g false direct
    ⦃⇓? r => ⌜match r with
      | .Ok _ => ¬ Improper p c subject (direct = true) g | .Err _ => Improper p c subject (direct = true) g⌝⦄ := by
  let Bar : name.Text → Prop := fun k => (g.private = true ∨ Crosses p k g.scope) ∧
    (direct = true ∨ g.predicate ≠ none ∨ g.may_error = true ∨ ¬ MayBePrivate p k g.scope)
  have flat : Improper p c subject (direct = true) g ↔
      ∃ t, (∃ k ∈ c.keys.val, k.permission.key = t ∧ Selected p g k.permission) ∧ Bar t := by
    constructor
    · rintro (bad | ⟨k, hk, s, a, b⟩)
      · exact (kept bad).elim
      · exact ⟨_, ⟨k, hk, rfl, s⟩, a, b⟩
    · rintro ⟨_, ⟨k, hk, rfl, s⟩, a, b⟩; exact .inr ⟨k, hk, s, a, b⟩
  have walk : ∀ conditional xs, ⦃⌜True⌝⦄ loop (fun it => policy.expand.Policy.check_grant_privacy_loop.body p g.scope
      g.private false direct conditional it) ⟨xs⟩
      ⦃⇓? r => ⌜(conditional = true ↔ g.predicate ≠ none ∨ g.may_error = true) →
        ((∀ t ∈ xs, ¬ Bar t) ∧ r = .Ok ()) ∨ ∃ t, First Bar xs t ∧ ∃ e, r = .Err e⌝⦄ := by
    intro conditional xs
    refine partial_iff.mpr fun _ r run cond => ?_
    refine of_ok (seek Bar (last := fun r => r = .Ok ()) (hit := fun _ r => ∃ e, r = .Err e) ?_ ⟨xs⟩) trivial run
    intro it; unfold policy.expand.Policy.check_grant_privacy_loop.body
    returned [beneath_boundary_spec, capable_spec, effect_spec]
    all_goals first
      | exact .inl ⟨Answer.Next.last ‹_› ‹_›, rfl⟩
      | (refine .inr ⟨_, _, Answer.Next.more ‹_› ‹_›, ?_, _, rfl⟩; grind)
      | (refine ⟨_, Answer.Next.more ‹_› ‹_›, ?_⟩; grind)
  unfold policy.expand.Policy.check_grant_privacy policy.expand.Policy.check_grant_privacy_loop
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
  have keys := selected_spec p c g
  returned [keys, walk]
  all_goals
    rename ∀ t : name.Text, _ => mem
    intro told
    rcases told (by cases hp : g.predicate <;> simp_all [core.option.Option.is_some]) with ⟨no, rfl⟩ | ⟨t, first, e, rfl⟩
    · exact fun bad => by obtain ⟨t, ht, bar⟩ := flat.mp bad; exact no t ((mem t).mpr ht) bar
    · exact flat.mpr ⟨t, (mem t).mp first.mem, first.1⟩

/-! ## Rules -/

theorem expand_spec (p : store.Policy) (c : descriptor.Catalog) (g cred id) : ⦃⌜True⌝⦄ policy.expand.Policy.expand p c g cred id
    ⦃⇓? r => ⌜Expansion.Meaning p g cred c id r⌝⦄ :=
  partial_iff.mpr fun _ _ e => (exact_of_reach key_reaches p g cred c id _).mp e

theorem Compiled.nil {p c caller} : Compiled p c caller [] [] := ⟨rfl, by simp⟩

theorem Compiled.push {p c caller gs rs g d r} (h : Compiled p c caller gs rs) (one : Issued p c caller rs.length g d r) :
    Compiled p c caller (gs ++ [(g, d)]) (rs ++ [r]) := by
  refine ⟨by simp [h.1], fun i g' d' at' => ?_⟩
  rcases Nat.lt_trichotomy i gs.length with lt | rfl | gt
  · rw [List.getElem?_append_left lt] at at'
    obtain ⟨r', e, ok⟩ := h.2 i g' d' at'
    exact ⟨r', by rw [List.getElem?_append_left (h.1 ▸ lt)]; exact e, ok⟩
  · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at at'
    obtain ⟨rfl, rfl⟩ := at'
    exact ⟨r, by rw [← h.1]; simp, h.1 ▸ one⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at at'; cases at'

/-- A rule as expanded, once its hidden keys are filled in. -/
theorem Issued.of_expanded {p c} {caller : server.Caller} {g : policy.Grant} {d : Prop} {id : Std.Usize} {r : policy.Rule}
    {hidden : alloc.vec.Vec name.Text} (h : Expanded p g caller.credential c.keys.val id r)
    (secret : hidden.val = r.keys.val.filter fun k => decide (Hidden p c caller.principal g d k)) :
    Issued p c caller id.val g d { r with hidden := hidden } := by
  obtain ⟨⟨a, b, e, f, _, s, fin⟩, keys, _⟩ := h
  exact ⟨a, b, e, f, fin, by rw [← s], keys, secret⟩

section
variable (p : store.Policy) (c : descriptor.Catalog)
    (regular : ∀ m ∈ c.methods.val, ∀ r ∈ m.requirements.val, Alternation.Regular r.binding.patterns.val)
include regular

/-- The stored part of what a caller holds. -/
noncomputable def stored (p : store.Policy) (who : name.Text) (xs : List store.Assignment) : List (policy.Grant × Prop) :=
  (xs.filter fun a => decide (Member p who a.recipient)).map fun a => (a.grant, ∃ s, a.recipient = .Subject s)

omit regular in
theorem stored_hit {who xs a} (h : Member p who a.recipient) :
    stored p who (xs ++ [a]) = stored p who xs ++ [(a.grant, ∃ s, a.recipient = .Subject s)] := by
  simp [stored, List.filter_append, h]
omit regular in
theorem stored_miss {who xs a} (h : ¬ Member p who a.recipient) : stored p who (xs ++ [a]) = stored p who xs := by
  simp [stored, List.filter_append, h]

omit regular in
theorem pushed {caller : server.Caller} {g gs} {rules rules' : alloc.vec.Vec policy.Rule} {rule : policy.Rule}
    {hidden : alloc.vec.Vec name.Text} {d : Prop}
    (mean : Expansion.Meaning p g caller.credential c (alloc.vec.Vec.len rules) (.Ok rule))
    (secret : hidden.val = rule.keys.val.filter fun k => decide (Hidden p c caller.principal g d k))
    (push : rules'.val = rules.val ++ [{ rule with hidden := hidden }]) (made : Compiled p c caller gs rules.val) :
    (¬ ∃ k ∈ c.keys.val, UnsafeSite p g caller.credential k) ∧ Compiled p c caller (gs ++ [(g, d)]) rules'.val :=
  ⟨mean.2.2, push ▸ made.push (Issued.of_expanded mean secret)⟩

theorem assigned_spec (caller : server.Caller) : ⦃⌜True⌝⦄ policy.expand.assigned c p caller
    ⦃⇓? r => ⌜match r with
      | .Ok rules => (∀ a ∈ p.bindings.val, ¬ Bad p c caller a) ∧
          Compiled p c caller (stored p caller.principal p.bindings.val) rules.val
      | .Err _ => ∃ a ∈ p.bindings.val, Bad p c caller a⌝⦄ := by
  have secret := hidden_spec p c caller.principal regular caller rfl
  obtain ⟨roles, bindings, memberships, boundaries, parents, ceilings, written⟩ := p
  dsimp only at secret ⊢
  have walk := loop_partial (body := fun (x : Iter store.Assignment × alloc.vec.Vec policy.Rule) =>
      policy.expand.assigned_loop.body c roles bindings memberships boundaries parents ceilings
        written caller x.1 x.2)
    (fun x => ∃ before, bindings.val = before ++ x.1.remaining ∧ (∀ a ∈ before, ¬ Bad ⟨roles, bindings, memberships, boundaries, parents, ceilings, written⟩ c caller a) ∧
      Compiled ⟨roles, bindings, memberships, boundaries, parents, ceilings, written⟩ c caller (stored ⟨roles, bindings, memberships, boundaries, parents, ceilings, written⟩ caller.principal before) x.2.val)
    (fun r => match r with
      | .Ok rules => (∀ a ∈ bindings.val, ¬ Bad ⟨roles, bindings, memberships, boundaries, parents, ceilings, written⟩ c caller a) ∧
          Compiled ⟨roles, bindings, memberships, boundaries, parents, ceilings, written⟩ c caller (stored ⟨roles, bindings, memberships, boundaries, parents, ceilings, written⟩ caller.principal bindings.val) rules.val
      | .Err _ => ∃ a ∈ bindings.val, Bad ⟨roles, bindings, memberships, boundaries, parents, ceilings, written⟩ c caller a)
    (by
      rintro ⟨it, rules⟩ ⟨before, all, fine, made⟩
      dsimp only at all fine made ⊢
      unfold policy.expand.assigned_loop.body
      have own := member_spec ⟨roles, bindings, memberships, boundaries, parents, ceilings, written⟩ caller.principal
      have made' := fun g i => expand_spec ⟨roles, bindings, memberships, boundaries, parents, ceilings, written⟩ c g caller.credential i
      have secret' := fun g d k => secret g d k
      returned [own, made', secret']
      all_goals first
        | (have e := Answer.Next.last ‹_› ‹_›
           rw [e, List.append_nil] at all
           exact all ▸ ⟨fine, made⟩)
        | (have e := Answer.Next.more ‹_› ‹_›
           rw [e] at all
           have here : (_ : store.Assignment) ∈ bindings.val := all ▸ List.mem_append_right _ (List.mem_cons_self ..)
           first
           | (have miss := mt (‹_ ↔ Member _ caller.principal _›).mpr ‹_›
              refine ⟨before ++ [_], by rw [all]; exact (List.append_assoc _ [_] _).symm, ?_, ?_⟩
              · simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
                exact ⟨fine, fun bad => miss bad.1⟩
              · rw [stored_miss _ miss]; exact made)
           | (have hit := (‹_ ↔ Member _ caller.principal _›).mp ‹_›
              cases ‹core.result.Result policy.Rule policy.expand.PolicyError› with
              | Err x =>
                first
                | (rename core.ops.control_flow.ControlFlow.Break _ = .Continue _ => q; cases q; done)
                | (rename core.ops.control_flow.ControlFlow.Break _ = .Break _ => q; cases q
                   rename Expansion.Meaning .. => mean
                   exact ⟨_, here, hit, mean.2⟩)
              | Ok rule =>
                first
                | (rename core.ops.control_flow.ControlFlow.Continue _ = .Break _ => q; cases q; done)
                | (rename core.ops.control_flow.ControlFlow.Continue _ = .Continue _ => q; cases q
                   obtain ⟨safe, grown⟩ := pushed _ c ‹_› ‹_› ‹_› made
                   refine ⟨before ++ [_], by rw [all]; exact (List.append_assoc _ [_] _).symm, ?_, ?_⟩
                   · simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
                     exact ⟨fine, fun bad => safe bad.2⟩
                   · rw [stored_hit _ hit]
                     refine Eq.mp (congrArg (fun d => Compiled _ c caller (_ ++ [(_, d)]) _) (propext ?_)) grown
                     rename store.Assignment.recipient _ = _ => to
                     simp [to]))))
  unfold policy.expand.assigned policy.expand.assigned_loop
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
  exact walk _ ⟨[], rfl, by simp, Compiled.nil⟩

omit regular in
theorem unfit_iff {caller : server.Caller} {additive : Prop} {g : policy.Grant} : Unfit p c caller additive g ↔
    (additive ∧ g.private = true) ∨ Crooked p c additive g ∨ Improper p c caller.principal additive g ∨
      ∃ k ∈ c.keys.val, UnsafeSite p g caller.credential k := by
  unfold Unfit Crooked
  by_cases additive <;> simp_all <;> grind

/-- The grants a caller arrives with, after the stored ones. -/
theorem provided_spec (bound : Authoring.ServiceBound c) (caller : server.Caller) (direct : Bool)
    (rules : alloc.vec.Vec policy.Rule) (made : Compiled p c caller (stored p caller.principal p.bindings.val) rules.val) :
    ⦃⌜True⌝⦄ policy.expand.effective_grants_loop ⟨caller.grants.val⟩ c p caller.principal caller.subject_context
      caller.credential caller.grants direct rules
    ⦃⇓? r => ⌜match r with
      | .Ok out => (∀ g ∈ caller.grants.val, ¬ Unfit p c caller (direct = true) g) ∧ Rules p c caller out.val
      | .Err _ => ∃ g ∈ caller.grants.val, Unfit p c caller (direct = true) g⌝⦄ := by
  have secret : ∀ g (d : Bool) keys, ⦃⌜True⌝⦄ policy.expand.hidden_keys c p
      ⟨caller.principal, caller.subject_context, caller.credential, caller.grants⟩ g d keys
      ⦃⇓? v => ⌜v.val = keys.val.filter fun k => decide (Hidden p c caller.principal g (d = true) k)⌝⦄ :=
    hidden_spec p c caller.principal regular caller rfl
  have named := nameable_spec p c caller.principal regular
  have sound := check_spec p c bound
  have proper : ∀ g direct, ⦃⌜True⌝⦄ policy.expand.Policy.check_grant_privacy p c g false direct
      ⦃⇓? r => ⌜¬ (g.private = true ∧ g.effect = .Permit ∧ ¬ Nameable p c caller.principal g.scope) → match r with
        | .Ok _ => ¬ Improper p c caller.principal (direct = true) g
        | .Err _ => Improper p c caller.principal (direct = true) g⌝⦄ := fun g direct =>
    partial_iff.mpr fun _ _ e kept => of_ok (privacy_spec p c caller.principal g direct kept) trivial e
  have hidden_permit : ∀ g, g.private = true ∧ g.effect = .Permit ∧ ¬ Nameable p c caller.principal g.scope →
      Improper p c caller.principal (direct = true) g := fun _ bad => .inl bad
  have made' := fun g i => expand_spec p c g caller.credential i
  refine loop_partial (fun x => ∃ before, caller.grants.val = before ++ x.1.remaining ∧
      (∀ g ∈ before, ¬ Unfit p c caller (direct = true) g) ∧
      Compiled p c caller (stored p caller.principal p.bindings.val ++ before.map fun g => (g, True)) x.2.val) _ ?_ _
    ⟨[], rfl, by simp, by simpa using made⟩
  rintro ⟨it, rules⟩ ⟨before, all, fine, made⟩
  dsimp only at all fine made ⊢
  unfold policy.expand.effective_grants_loop.body
  returned [sound, named, effect_spec, proper, made', secret]
  all_goals first
    | (have e := Answer.Next.last ‹_› ‹_›
       rw [e, List.append_nil] at all
       refine ⟨fun g h => fine g (all ▸ h), ?_⟩
       change Compiled p c caller (stored p caller.principal p.bindings.val ++ caller.grants.val.map fun g => (g, True)) _
       rw [all]; exact made)
    | (have e := Answer.Next.more ‹_› ‹_›
       rw [e] at all
       have here : (_ : policy.Grant) ∈ caller.grants.val := all ▸ List.mem_append_right _ (List.mem_cons_self ..)
       repeat' (rename core.result.Result _ policy.expand.PolicyError => r; cases r)
       all_goals try dsimp only at *
       all_goals try contradiction
       all_goals try
         (rename (¬ (_ ∧ _ ∧ _)) → _ => told
          replace told := told (by simp_all)
          dsimp only at told)
       all_goals first
         | (rename Expansion.Meaning p _ _ c _ (.Ok _) => mean
            rename core.ops.control_flow.ControlFlow.Continue _ = .Continue (_ : policy.Rule) => q
            cases q
            obtain ⟨safe, grown⟩ := pushed p c mean ‹_› ‹_› made
            refine ⟨before ++ [_], by rw [all]; exact (List.append_assoc _ [_] _).symm, ?_, ?_⟩
            · simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
              refine ⟨fine, fun bad => ?_⟩
              have := (unfit_iff p c).mp bad
              grind
            · rw [List.map_append, ← List.append_assoc]
              exact Eq.mp (congrArg (fun d => Compiled p c caller (_ ++ [(_, d)]) _) (propext (by simp))) grown)
         | (refine ⟨_, here, (unfit_iff p c).mpr ?_⟩
            first
            | (rename Expansion.Meaning p _ _ c _ (.Err _) => mean
               exact .inr (.inr (.inr mean.2)))
            | grind))

theorem effective_spec (bound : Authoring.ServiceBound c) (caller : server.Caller) (mode : context.Projection) :
    ⦃⌜True⌝⦄ policy.expand.effective_grants c p caller mode
    ⦃⇓? r => ⌜match r with
      | .Ok rules => ¬ Faulty p c caller mode ∧ Rules p c caller rules.val
      | .Err _ => Faulty p c caller mode⌝⦄ := by
  have stored := assigned_spec p c regular caller
  have rest : ∀ direct rules, ⦃⌜True⌝⦄ policy.expand.effective_grants_loop ⟨caller.grants.val⟩ c p caller.principal
      caller.subject_context caller.credential caller.grants direct rules
      ⦃⇓? r => ⌜Compiled p c caller (Grants.stored p caller.principal p.bindings.val) rules.val → match r with
        | .Ok out => (∀ g ∈ caller.grants.val, ¬ Unfit p c caller (direct = true) g) ∧ Rules p c caller out.val
        | .Err _ => ∃ g ∈ caller.grants.val, Unfit p c caller (direct = true) g⌝⦄ := fun direct rules =>
    partial_iff.mpr fun _ _ e made => of_ok (provided_spec p c regular bound caller direct rules made) trivial e
  unfold policy.expand.effective_grants
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq]
  returned [empty_text_spec, ceiling_spec, stored, rest]
  all_goals repeat' (rename core.result.Result _ policy.expand.PolicyError => r; cases r)
  all_goals try dsimp only at *
  all_goals try contradiction
  all_goals grind [Faulty]
end

end AuthzProof.Grants
