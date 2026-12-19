module
public import AuthzProof.AnswerStatus
public import AuthzProof.ServerScanTotals

/-! What the server asks of one check is what the contract asks. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false
namespace AuthzProof.Answer
open Triple RequestTree
open Scan (First)
open CheckPreview Selectors Hierarchy Decision
attribute [local spec 1] RequestTree.any

/-! ## Scans -/

section
variable {α β : Type} (P : α → Prop)

/-- One step of a search: the end, a hit that stops it, or a miss that goes on. -/
def Seeks (it : Iter α) (last : β → Prop) (hit : α → β → Prop) : ControlFlow (Iter α) β → Prop
  | .done b => (it.remaining = [] ∧ last b) ∨ ∃ x rest, it.remaining = x :: rest ∧ P x ∧ hit x b
  | .cont it' => ∃ x, it.remaining = x :: it'.remaining ∧ ¬ P x

theorem seek {body : Iter α → Aeneas.Bounded.Result (ControlFlow (Iter α) β)} {last hit}
    (step : ∀ it, ⦃⌜True⌝⦄ body it ⦃⇓? r => ⌜Seeks P it last hit r⌝⦄) (it : Iter α) :
    ⦃⌜True⌝⦄ loop body it
    ⦃⇓? b => ⌜((∀ x ∈ it.remaining, ¬ P x) ∧ last b) ∨ ∃ x, First P it.remaining x ∧ hit x b⌝⦄ := by
  refine loop_partial (fun i => ∃ before, it.remaining = before ++ i.remaining ∧ ∀ x ∈ before, ¬ P x) _ ?_ it
    ⟨[], rfl, by simp⟩
  rintro i ⟨before, e, miss⟩
  refine partial_iff.mpr fun _ r h => ?_
  have s := of_ok (step i) trivial h
  cases r with
  | cont i' =>
    obtain ⟨x, h, no⟩ := s
    exact ⟨before ++ [x], by simp [e, h], by simpa [or_imp, forall_and] using ⟨miss, no⟩⟩
  | done b =>
    rcases s with ⟨h, l⟩ | ⟨x, rest, h, p, l⟩
    · exact .inl ⟨by simpa [e, h] using miss, l⟩
    · exact .inr ⟨x, ⟨p, before, rest, by rw [e, h], miss⟩, l⟩

/-- A search for one element. -/
theorem seek_any {body : Iter α → Aeneas.Bounded.Result (ControlFlow (Iter α) Bool)}
    (step : ∀ it, ⦃⌜True⌝⦄ body it ⦃⇓? r => ⌜Seeks P it (· = false) (fun _ b => b = true) r⌝⦄) (xs : List α) :
    ⦃⌜True⌝⦄ loop body ⟨xs⟩ ⦃⇓? b => ⌜b = true ↔ ∃ x ∈ xs, P x⌝⦄ := by
  refine partial_iff.mpr fun _ b e => ?_
  rcases of_ok (seek P step ⟨xs⟩) trivial e with ⟨no, rfl⟩ | ⟨x, h, rfl⟩
  · simpa using no
  · simpa using ⟨x, h.mem, h.1⟩

/-- A search for a counterexample. -/
theorem seek_all {body : Iter α → Aeneas.Bounded.Result (ControlFlow (Iter α) Bool)} {last : Bool → Prop}
    (step : ∀ it, ⦃⌜True⌝⦄ body it ⦃⇓? r => ⌜Seeks (fun x => ¬ P x) it last (fun _ b => b = false) r⌝⦄)
    (xs : List α) : ⦃⌜True⌝⦄ loop body ⟨xs⟩
    ⦃⇓? b => ⌜((∀ x ∈ xs, P x) ∧ last b) ∨ ((∃ x ∈ xs, ¬ P x) ∧ b = false)⌝⦄ := by
  refine partial_iff.mpr fun _ b e => ?_
  rcases of_ok (seek _ step ⟨xs⟩) trivial e with ⟨no, l⟩ | ⟨x, h, l⟩
  · exact .inl ⟨by simpa using no, l⟩
  · exact .inr ⟨⟨x, h.mem, h.1⟩, l⟩

/-- What a stage that may refuse returned. -/
def Tells (refusal : server.Status → Prop) : Option server.Status → Prop
  | some st => refusal st
  | none => ∀ st, ¬ refusal st

/-- A search for the first element to refuse. -/
theorem seek_denial {body : Iter α → Aeneas.Bounded.Result (ControlFlow (Iter α) (Option server.Status))}
    {D : α → server.Status → Prop}
    (step : ∀ it, ⦃⌜True⌝⦄ body it ⦃⇓? r => ⌜Seeks P it (· = none) (fun x b => ∃ st, b = some st ∧ D x st) r⌝⦄)
    (xs : List α) : ⦃⌜True⌝⦄ loop body ⟨xs⟩ ⦃⇓? o => ⌜Tells (fun st => ∃ x, First P xs x ∧ D x st) o⌝⦄ := by
  refine partial_iff.mpr fun _ b e => ?_
  rcases of_ok (seek _ step ⟨xs⟩) trivial e with ⟨no, rfl⟩ | ⟨x, h, st, rfl, d⟩
  · rintro st ⟨x, h, _⟩; exact no x h.mem h.1
  · exact ⟨x, h, d⟩
end

/-- Close a scan's step: the end, then a hit or a miss at the next element. -/
macro "stepped" : tactic => `(tactic| all_goals first
  | exact .inl ⟨Next.last ‹_› ‹_›, by first | rfl | assumption | simp_all⟩
  | (refine .inr ⟨_, _, Next.more ‹_› ‹_›, ?_, ?_⟩ <;> grind)
  | (refine ⟨_, Next.more ‹_› ‹_›, ?_⟩ <;> grind))

/-! ## Ranges and private rules -/

theorem pattern_same {p q : domain.Pattern} (h : p.atoms.val = q.atoms.val) : p = q := by
  obtain ⟨a⟩ := p; obtain ⟨b⟩ := q; cases Slice.val_inj h; rfl

theorem overlaps_spec (p q) : ⦃⌜True⌝⦄ domain.Pattern.overlaps p q ⦃⇓? b => ⌜b = true ↔ Overlaps p q⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    obtain ⟨b, h, s⟩ := pattern_overlaps p q; cases h.symm.trans e; exact s

theorem atom_overlaps_spec (a b) : ⦃⌜True⌝⦄ policy.expand.atom_overlaps a b
    ⦃⇓? r => ⌜r = true ↔ ∀ v w, a = .Literal v → b = .Literal w → v = w⌝⦄ := by
  unfold policy.expand.atom_overlaps
  returned <;> simp_all

theorem patterns_overlap_spec (p q) : ⦃⌜True⌝⦄ policy.expand.patterns_overlap p q
    ⦃⇓? b => ⌜b = true ↔ Case.Meets p q⌝⦄ := by
  have walk := loop_partial (body := fun i => policy.expand.patterns_overlap_loop.body p q i)
    (fun i => ∀ j < i.val, ∀ v w, p.atoms.val[j]? = some (.Literal v) → q.atoms.val[j]? = some (.Literal w) → v = w)
    (fun b => b = true ↔ Case.Meets p q)
    (by
      intro i ok
      unfold policy.expand.patterns_overlap_loop.body
      returned [atom_overlaps_spec] <;> grind [Case.Meets])
  unfold policy.expand.patterns_overlap policy.expand.patterns_overlap_loop
  returned [walk] <;> grind

theorem takeWhile_length {p : α → Bool} {xs : List α} {i : Nat} (h : ∀ j < i, ∃ x, xs[j]? = some x ∧ p x = true)
    (stop : ∀ x, xs[i]? = some x → p x = false) : (xs.takeWhile p).length = i := by
  induction xs generalizing i with
  | nil => cases i with
    | zero => rfl
    | succ n => simpa using h 0 (Nat.succ_pos n)
  | cons x xs ih =>
    cases i with
    | zero => simp [stop x rfl]
    | succ n =>
      have hx : p x = true := by simpa using h 0 (Nat.succ_pos n)
      rw [List.takeWhile_cons, if_pos hx, List.length_cons,
        ih (fun j hj => by simpa using h (j + 1) (Nat.succ_lt_succ hj)) (fun y hy => stop y (by simpa using hy))]

theorem fixed_spec (p) : ⦃⌜True⌝⦄ domain.Pattern.fixed p
    ⦃⇓? i => ⌜i.val = (p.atoms.val.takeWhile Case.literal).length⌝⦄ := by
  have walk := loop_partial (body := fun i => domain.Pattern.fixed_loop.body p i)
    (fun i => ∀ j < i.val, ∃ x, p.atoms.val[j]? = some x ∧ Case.literal x = true)
    (fun i => i.val = (p.atoms.val.takeWhile Case.literal).length)
    (by
      intro i ok
      unfold domain.Pattern.fixed_loop.body
      returned
      all_goals first
        | (refine (takeWhile_length ok ?_).symm; grind [Case.literal])
        | (intro j hj
           by_cases e : j = i.val
           · subst e; exact ⟨_, ‹_›, by simp_all [Case.literal]⟩
           · exact ok j (by omega)))
  unfold domain.Pattern.fixed domain.Pattern.fixed_loop
  returned [walk] <;> grind

section
variable (k : Case) {B : Slice store.Boundary} (hB : B.val = k.boundaries)
include hB

theorem private_spec (key region) : ⦃⌜True⌝⦄ policy.expand.private_below B key region
    ⦃⇓? b => ⌜b = true ↔ k.Private key region⌝⦄ := by
  have walk := seek_any (fun b : store.Boundary => b.key = key ∧
      (region.atoms.val.takeWhile Case.literal).length < b.level.atoms.val.length ∧ Case.Meets b.level region)
    (body := fun it => policy.expand.private_below_loop.body key region it)
    (by
      intro it
      unfold policy.expand.private_below_loop.body
      returned [fixed_spec, patterns_overlap_spec]
      stepped)
    B.val
  unfold policy.expand.private_below policy.expand.private_below_loop
  returned [walk]
  exact fun h => by simpa only [Case.Private, ← hB] using h

omit hB in
theorem universal_spec (key region) : ⦃⌜True⌝⦄ server.universal k.rules key region
    ⦃⇓? b => ⌜b = true ↔ k.Universal key region⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    obtain ⟨b, h, s⟩ := universal_exact k.rules key region; cases h.symm.trans e; exact s

omit hB in
theorem campaign_spec (key region) : ⦃⌜True⌝⦄ server.campaign_forbid_covers k.rules key region k.errors
    ⦃⇓? b => ⌜b = true ↔ k.Forbidden key region⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    obtain ⟨b, h, s⟩ := campaign_forbid_covers_exact k.rules key region k.errors; cases h.symm.trans e; exact s

omit hB in
theorem search_spec (m c) : ⦃⌜True⌝⦄ server.search_filter_check m c ⦃⇓? b => ⌜b = true ↔ SearchFilterP m c⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    obtain ⟨b, h, s⟩ := search_filter_check_exact m c; cases h.symm.trans e; exact s

omit hB in
theorem is_resource_spec (t) : ⦃⌜True⌝⦄ descriptor.Target.is_resource t ⦃⇓? b => ⌜b = true ↔ TargetIsResource t⌝⦄ := by
  unfold descriptor.Target.is_resource
  returned <;> simp_all [TargetIsResource]

omit hB in
theorem is_root_spec (t) : ⦃⌜True⌝⦄ descriptor.Target.is_root t ⦃⇓? b => ⌜b = true ↔ t = .Root⌝⦄ := by
  unfold descriptor.Target.is_root
  returned <;> simp_all

omit hB in
theorem target_unique {key n p q} (hp : TargetPreviewSemantics k.rules key n k.errors p)
    (hq : TargetPreviewSemantics k.rules key n k.errors q) : p = q := by
  have apart : Refused k.rules.val key n k.errors → ¬ Established k.rules.val key n := by
    rintro (no | ⟨r, hr, d⟩) ⟨⟨s, hs, c⟩, clear⟩
    · exact no ⟨s, hs, by grind [Certain, Possible]⟩
    · exact clear ⟨r, hr, d.1⟩
  simp only [TargetPreviewSemantics] at hp hq
  grind

omit hB in
theorem view_unique {k : Case} {c p q} (hp : k.View c p) (hq : k.View c q) : p = q := by
  simp only [Case.View, MethodPreviewSemantics] at hp hq
  cases h : c.address <;> simp only [h] at hp hq
  · exact hp.trans hq.symm
  · exact target_unique k hp hq
  · grind
  · exact hp.trans hq.symm

omit hB in
theorem view_spec (c) : ⦃⌜True⌝⦄ server.method_check_preview k.method c k.rules k.errors
    ⦃⇓? p => ⌜∀ q, k.View c q ↔ p = q⌝⦄ :=
  partial_iff.mpr fun _ _ e q => by
    obtain ⟨p, h, s⟩ := method_check_preview_exact k.method c k.rules k.errors
    cases h.symm.trans e
    exact ⟨view_unique s, fun h => h ▸ s⟩

theorem withheld_spec (c) : ⦃⌜True⌝⦄ server.is_withheld k.method c B ⦃⇓? b => ⌜b = true ↔ k.Withheld c⌝⦄ := by
  have closed := private_spec k hB
  unfold server.is_withheld
  returned [search_spec, is_resource_spec, closed]
  all_goals simp_all [Case.Withheld]

/-! ## Denials -/

omit hB in
theorem permits_spec (c : request.Check) : ⦃⌜True⌝⦄ policy.Ceiling.permits k.caller.credential c.permission
    ⦃⇓? b => ⌜b = true ↔ ¬ k.Excluded c⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    obtain ⟨b, h, s⟩ := permits textEquality k.caller.credential c.permission
    cases h.symm.trans e; simpa [Case.Excluded] using s

omit hB in
theorem denial_spec (c) : ⦃⌜True⌝⦄ server.check_denial k.domain c ⦃⇓? st => ⌜k.CheckDenial c st⌝⦄ :=
  check_denial_spec k.domain c

omit hB in
theorem credential_spec (cs : Slice request.Check) : ⦃⌜True⌝⦄ server.first_credential_denial cs k.caller k.domain
    ⦃⇓? o => ⌜Tells (k.FirstDenial k.Excluded cs.val) o⌝⦄ := by
  have may := permits_spec k
  have deny := denial_spec k
  have walk := seek_denial k.Excluded (D := k.CheckDenial)
    (body := fun it => server.first_credential_denial_loop.body k.caller k.domain it)
    (by
      intro it
      unfold server.first_credential_denial_loop.body
      returned [may, deny]
      stepped)
    cs.val
  unfold server.first_credential_denial server.first_credential_denial_loop
  returned [walk]

omit hB in
/-- The server rebuilds a check around its own address. -/
theorem same_check (c : request.Check) : { c with address := c.address } = c := rfl

omit hB in
theorem unbound_refused {c} (h : c.address = .Unbound) : k.Refused c := .inr (by simp [Case.View, MethodPreviewSemantics, h])

omit hB in
theorem refused_iff {c} {b : Bool} {p} (hb : b = true ↔ k.Withheld c) (hp : ∀ q, k.View c q ↔ p = q) :
    k.Refused c ↔ b = true ∨ p = .Refuse := by rw [Case.Refused, hb, hp]

omit hB in
theorem bound_of {c : request.Check} {a} (h : c.address = a) (n : a ≠ .Unbound) : ¬ Case.Unbound c := fun u => n (h.symm.trans u)

/-- Close a step of a scan for a refused check. -/
macro "refusing" : tactic => `(tactic| (
  all_goals try simp only [← ‹request.Check.address _ = request.Address.Concrete _›] at *
  all_goals try simp only [← ‹request.Check.address _ = request.Address.Wildcard _›] at *
  all_goals try simp only [← ‹request.Check.address _ = request.Address.Missing _›] at *
  all_goals try simp only [same_check] at *
  all_goals first
    | exact .inl ⟨Next.last ‹_› ‹_›, rfl⟩
    | exact .inr ⟨_, _, Next.more ‹_› ‹_›, unbound_refused _ ‹_›, _, rfl, ‹_›⟩
    | exact ⟨_, Next.more ‹_› ‹_›, fun h => h.1 ‹request.Check.address _ = request.Address.Unbound›⟩
    | (have seen := refused_iff _ ‹_› ‹_›
       first
       | (refine .inr ⟨_, _, Next.more ‹_› ‹_›, ?_, _, rfl, ‹_›⟩; simp_all; done)
       | (refine ⟨_, Next.more ‹_› ‹_›, ?_⟩; simp_all; done))
    | (refine .inr ⟨_, _, Next.more ‹_› ‹_›, ?_, _, rfl, ‹_›⟩; simp_all [Case.Refused]; done)
    | (refine ⟨_, Next.more ‹_› ‹_›, ?_⟩; simp_all; done)))

theorem static_spec (cs : Slice request.Check) :
    ⦃⌜True⌝⦄ server.first_static_denial k.method cs k.rules B k.errors k.domain
    ⦃⇓? o => ⌜Tells (k.FirstDenial k.Refused cs.val) o⌝⦄ := by
  have held := withheld_spec k hB
  have view := view_spec k
  have deny := denial_spec k
  have walk := seek_denial k.Refused (D := k.CheckDenial)
    (body := fun it => server.first_static_denial_loop.body k.method k.rules B k.errors k.domain it)
    (by
      intro it
      unfold server.first_static_denial_loop.body
      returned [held, view, deny]
      all_goals clear held view deny
      refusing)
    cs.val
  unfold server.first_static_denial server.first_static_denial_loop
  returned [walk]

theorem bound_spec (cs : Slice request.Check) :
    ⦃⌜True⌝⦄ server.first_bound_denial k.method cs k.rules B k.errors k.domain
    ⦃⇓? o => ⌜Tells (k.FirstDenial (fun c => ¬ Case.Unbound c ∧ k.Refused c) cs.val) o⌝⦄ := by
  have held := withheld_spec k hB
  have view := view_spec k
  have deny := denial_spec k
  have walk := seek_denial (fun c => ¬ Case.Unbound c ∧ k.Refused c) (D := k.CheckDenial)
    (body := fun it => server.first_bound_denial_loop.body k.method k.rules B k.errors k.domain it)
    (by
      intro it
      unfold server.first_bound_denial_loop.body
      returned [held, view, deny]
      all_goals clear held view deny
      all_goals try exact ⟨_, Next.more ‹_› ‹_›, fun h => h.1 ‹request.Check.address _ = request.Address.Unbound›⟩
      all_goals try have bound := bound_of ‹request.Check.address _ = _› (by simp)
      refusing)
    cs.val
  unfold server.first_bound_denial server.first_bound_denial_loop
  returned [walk]

omit hB in
theorem pending_spec (cs : Slice request.Check) (start : Std.Usize) :
    ⦃⌜True⌝⦄ server.pending_index_after k.method cs start k.rules k.errors
    ⦃⇓? o => ⌜match o with
      | some i => start.val ≤ i.val ∧ (∃ c, cs.val[i.val]? = some c ∧ k.Open c) ∧
          ∀ j, start.val ≤ j → j < i.val → ∀ c, cs.val[j]? = some c → ¬ k.Open c
      | none => ∀ j, start.val ≤ j → ∀ c, cs.val[j]? = some c → ¬ k.Open c⌝⦄ := by
  have view := view_spec k
  have walk := loop_partial (body := fun i => server.pending_index_after_loop.body k.method cs k.rules k.errors i)
    (fun i => start.val ≤ i.val ∧ ∀ j, start.val ≤ j → j < i.val → ∀ c, cs.val[j]? = some c → ¬ k.Open c)
    (fun o => match o with
      | some i => start.val ≤ i.val ∧ (∃ c, cs.val[i.val]? = some c ∧ k.Open c) ∧
          ∀ j, start.val ≤ j → j < i.val → ∀ c, cs.val[j]? = some c → ¬ k.Open c
      | none => ∀ j, start.val ≤ j → ∀ c, cs.val[j]? = some c → ¬ k.Open c)
    (by
      rintro i ⟨low, past⟩
      unfold server.pending_index_after_loop.body
      returned [view]
      all_goals clear view
      all_goals first
        | exact ⟨low, ⟨_, ‹_›, by simp_all [Case.Open]⟩, past⟩
        | (refine ⟨by omega, fun j a b c h => ?_⟩
           by_cases e : j = i.val
           · subst e; simp_all [Case.Open]
           · exact past j a (by omega) c h)
        | exact fun j a c h => past j a (by have := (List.getElem?_eq_some_iff.mp h).1; grind) c h)
    start ⟨Nat.le_refl _, by omega⟩
  unfold server.pending_index_after server.pending_index_after_loop
  returned [walk]
end

end AuthzProof.Answer
