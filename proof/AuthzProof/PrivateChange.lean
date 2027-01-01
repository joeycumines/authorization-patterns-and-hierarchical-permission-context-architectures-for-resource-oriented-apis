module
public import AuthzProof.PrivateUnseen
public import AuthzProof.RuleSites
public import AuthzProof.Resolver

/-! §3.6. Adding, changing or removing a private grant changes nothing that any caller is told at an anchor strictly
    above the privacy boundary of the permissions it carries: not the claims or their order, not their holes, not the
    keys they speak of, not the anchors and not whether descendants were omitted. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false

namespace AuthzProof.PrivateChange
open Gives Grants Hierarchy Selection Expansion Assignments Proposition Resolver Publication Enforcement ServerHistory
open ContextLaws PrivateUnseen ProjectionServer PlanNames ProjectionContext FreshnessComplete

/-! ## A valid policy hides a rule only where a boundary covers it -/

theorem kept_open {sites g cred k} (h : Kept sites g cred k) : Kept sites g .Unrestricted k :=
  h.imp_right fun ⟨a, _, b, c⟩ => ⟨a, trivial, b, c⟩

theorem unsafe_open {p sites g cred k} (h : UnsafeSite p sites g cred k) : UnsafeSite p sites g .Unrestricted k :=
  ⟨h.1, ⟨h.2.1.1, trivial, h.2.1.2.2⟩, h.2.2⟩

/-- What a policy write established about each stored grant. -/
def Sound (p : policy.document.Policy) (c : descriptor.Catalog) (direct : Bool) : Prop :=
  ∀ a ∈ p.bindings.val, (¬ ∃ k ∈ c.keys.val, UnsafeSite p p.ceilings.val a.grant .Unrestricted k) ∧
    ∀ k ∈ c.keys.val, Included p p.ceilings.val a.grant .Unrestricted k →
      Disclosable p a.grant (¬ VisibleTo p c a ∧ ¬ (Direct a.recipient = true ∧ a.grant.effect = .Permit)) direct k.permission.key

theorem sound {c p direct} (h : Validation c p direct (.Ok ())) : Sound p c direct := by
  intro a m
  obtain ⟨_, checked, _⟩ := SchemaRules.Then.ok (RuleSites.inspected (checked_assignments h) a m)
  rcases checked with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, checked⟩⟩
  · cases bad
  · cases bad
  obtain ⟨_, _, checked⟩ := SchemaRules.Then.ok checked
  obtain ⟨rule, made, privacy⟩ := SchemaRules.Then.ok checked
  have made : Expanded p p.ceilings.val a.grant .Unrestricted c.keys.val _ rule := made
  refine ⟨made.2.2, fun k mk inc => ?_⟩
  rcases privacy with ⟨_, bad⟩ | ⟨_, ⟨all, _⟩ | ⟨_, bad⟩⟩
  · cases bad
  · exact all _ ((made.2.1.membership _).mpr ⟨k, mk, rfl, inc⟩)
  · cases bad

theorem hidden_covered {p c who direct} {a : policy.document.Assignment} {k : descriptor.Key} (valid : Sound p c direct)
    (m : a ∈ p.bindings.val) (mk : k ∈ c.keys.val) (inc : Included p p.ceilings.val a.grant .Unrestricted k) (ours : Member p who a.recipient)
    (h : Hidden p c who a.grant (Direct a.recipient = true)) :
    direct = false ∧ (a.grant.predicate = none ∧ a.grant.may_error = false) ∧ MayBePrivate p k.permission.key a.grant.scope := by
  refine (valid a m).2 k mk inc ?_
  rcases h with h | ⟨own, blind⟩
  · exact .inl h
  refine .inr ⟨fun seen => ?_, own⟩
  unfold VisibleTo at seen
  cases e : a.recipient with
  | Subject id =>
    rw [e] at seen ours
    exact blind ((show id = who from ours) ▸ seen)
  | Group g =>
    rw [e] at seen ours
    obtain ⟨l, ml, eg, es⟩ := ours
    exact seen ⟨l, ml, eg, es ▸ blind⟩

/-- The boundaries a projection consults. -/
def Consulted (p : policy.document.Policy) (direct : Bool) : Slice policy.document.Boundary :=
  if direct = true then alloc.vec.Vec.new _ else p.boundaries

theorem stored_bounded {p own c who cred direct rules} (valid : Sound p c direct) (h : Stored p (p.ceilings.val ++ own) c who cred (.Ok rules)) :
    Bounded (Consulted p direct) rules.val := by
  have inv : ∀ {xs v}, Goes (StoredStep p (p.ceilings.val ++ own) c who cred) Accept v xs (.Ok rules) → xs ⊆ p.bindings.val →
      Bounded (Consulted p direct) v.val → Bounded (Consulted p direct) rules.val := by
    intro xs
    induction xs with
    | nil => intro v h _ held; cases h with | nil eq => cases eq; exact held
    | cons a xs ih =>
      intro v h sub held
      cases h with
      | on step tail =>
        refine ih tail (fun _ m => sub (List.mem_cons_of_mem _ m)) ?_
        rcases step with ⟨ours, step⟩ | ⟨_, eq⟩
        · obtain ⟨rule, made, hidden, marks, _, eq, same⟩ := SchemaRules.Then.ok step
          cases same
          have made : Expanded _ _ _ _ _ _ rule := made
          intro r m
          rw [eq] at m
          rcases List.mem_append.mp m with m | m
          · exact held r m
          rw [List.mem_singleton.mp m]
          intro mark key mk
          obtain ⟨k, mc, rfl, inc⟩ := (made.2.1.membership key).mp mk
          obtain ⟨rfl, ⟨e1, e2⟩, b, mb, eb, reach⟩ := hidden_covered valid (sub List.mem_cons_self) mc ⟨inc.1, kept_open (inc.2.fewer (List.subset_append_left _ _))⟩
            ours (marks.mp mark)
          obtain ⟨m1, _, m3, m4, _⟩ := made.1
          exact ⟨⟨m3.trans e1, m4.trans e2⟩, b, mb, eb, show Reaches b.level rule.scope from m1.symm ▸ reach⟩
        · cases eq; exact held
  exact inv h (fun _ m => m) (by intro r m; simp at m)

theorem alerts_empty {p sites c who cred direct grants mid final} (quiet : final.1.val = [])
    (h : Session p sites c who cred direct mid grants (.Ok final)) : mid.1.val = [] := by
  induction grants generalizing mid with
  | nil => cases h with | nil eq => cases eq; exact quiet
  | cons g grants ih =>
    cases h with
    | on step tail =>
      obtain ⟨_, _, h⟩ := checkpoint_ok step
      obtain ⟨_, _, _, _, _, told, gate⟩ := expands_ok h
      have e := ih tail
      rw [(established gate).1, told] at e
      exact (List.append_eq_nil_iff.mp e).1

/-- A supplied grant is hidden without cover only if the operator is told. -/
theorem session_bounded {p sites c who cred direct grants start final} (held : Bounded (Consulted p direct) (start : Acc).2.val)
    (quiet : final.1.val = []) (h : Session p sites c who cred direct start grants (.Ok final)) :
    Bounded (Consulted p direct) final.2.val := by
  induction grants generalizing start with
  | nil => cases h with | nil eq => cases eq; exact held
  | cons g grants ih =>
    cases h with
    | on step tail =>
      have silent := alerts_empty quiet tail
      refine ih ?_ tail
      obtain ⟨_, _, h⟩ := checkpoint_ok step
      obtain ⟨rule, _, hidden, _, notes, told, gate⟩ := expands_ok h
      obtain ⟨en, er⟩ := established gate
      rw [en, told] at silent
      have none_ := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp silent).2
      intro r m
      rw [er] at m
      rcases List.mem_append.mp m with m | m
      · exact held r m
      rw [List.mem_singleton.mp m]
      intro mark key mk
      have covered : ¬ Reportable p {rule with hidden} key := fun bad =>
        List.not_mem_nil (none_ ▸ List.mem_filter.mpr ⟨mk, by simpa using ⟨mark, bad⟩⟩ : key ∈ [])
      simp only [Reportable, not_or, not_not, Bool.not_eq_true] at covered
      obtain ⟨e1, e2, b, mb, eb, reach⟩ := covered
      cases direct with
      | true =>
        rcases gate with ⟨_, bad⟩ | ⟨no, _⟩
        · cases bad
        · exact absurd ⟨rfl, mark⟩ no
      | false => exact ⟨⟨e2, e1⟩, b, mb, eb, reach⟩

/-- **A served caller's private rules are covered**, unless the operator is told otherwise. -/
theorem resolution_bounded {s caller} {rules alerts} (ready : Serving s) (h : Resolution s caller (.Ok rules, alerts))
    (quiet : alerts.val = []) : Bounded (Limits s) rules.val := by
  have same : Limits s = Consulted (SelectedPolicy s caller) (StorePrivacy.direct s.store.projection) := by
    unfold Limits Consulted SelectedPolicy
    cases s.store.projection <;> cases caller.grants <;> rfl
  obtain ⟨⟨notes, out⟩ | _, read, eq⟩ := h
  case Err => cases eq
  simp only [ToOutput, Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨_, prior, assigned, dynamic⟩ := read.ok
  rw [same]
  refine session_bounded (stored_bounded ?_ assigned) quiet dynamic
  unfold SelectedPolicy
  cases caller.grants with
  | Replace _ => intro a m; simp [Detached] at m
  | Supplement _ => exact sound ready.store.valid

/-! ## Two policies that differ only in private grants -/

/-- The servers differ only in their stored grants. -/
structure Beside (s t : server.Server) : Prop where
  catalog : t.store.catalog = s.store.catalog
  etag : t.descriptor_etag = s.descriptor_etag
  domain : t.domain = s.domain
  projection : t.store.projection = s.store.projection
  policy : t.store.policy = { s.store.policy with bindings := t.store.policy.bindings }

/-- Each grant that only one of the servers holds carries, within this caller's ceilings, only permissions whose privacy
    boundary lies beneath the anchor. -/
def Concealed (s t : server.Server) (caller : server.Caller) (anchor : name.Name) : Prop :=
  ∀ a : policy.document.Assignment, (a ∈ s.store.policy.bindings.val ↔ a ∉ t.store.policy.bindings.val) →
    ∀ k ∈ s.store.catalog.keys.val, Included s.store.policy (Sites s caller) a.grant caller.credential k → Overhead (Limits s) k.permission.key anchor

theorem roster_mem {p who i xs sources} (h : Roster p who i xs sources) (g : policy.Grant) :
    (∃ id, (id, g) ∈ sources) ↔ ∃ a ∈ xs, Member p who a.recipient ∧ a.grant = g := by
  induction h with
  | nil => simp
  | includeBinding _ hit _ ih =>
    constructor
    · rintro ⟨id, m⟩
      rcases List.mem_cons.mp m with e | m
      · cases e; exact ⟨_, List.mem_cons_self, hit, rfl⟩
      · obtain ⟨a, ma, h⟩ := ih.mp ⟨id, m⟩
        exact ⟨a, List.mem_cons_of_mem _ ma, h⟩
    · rintro ⟨a, ma, ours, rfl⟩
      rcases List.mem_cons.mp ma with rfl | ma
      · exact ⟨_, List.mem_cons_self⟩
      · obtain ⟨id, m⟩ := ih.mpr ⟨a, ma, ours, rfl⟩
        exact ⟨id, List.mem_cons_of_mem _ m⟩
  | skipBinding miss _ ih =>
    rw [ih]
    constructor
    · rintro ⟨a, ma, h⟩; exact ⟨a, List.mem_cons_of_mem _ ma, h⟩
    · rintro ⟨a, ma, ours, h⟩
      rcases List.mem_cons.mp ma with rfl | ma
      · exact absurd ours miss
      · exact ⟨a, ma, ours, h⟩

theorem numbered_mem {i gs sources} (h : Numbered i gs sources) (g : policy.Grant) :
    (∃ id, (id, g) ∈ sources) ↔ g ∈ gs := by
  induction h with
  | nil => simp
  | cons _ _ ih =>
    constructor
    · rintro ⟨id, m⟩
      rcases List.mem_cons.mp m with e | m
      · cases e; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.mp ⟨id, m⟩)
    · intro m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, List.mem_cons_self⟩
      · obtain ⟨id, m⟩ := ih.mpr m
        exact ⟨id, List.mem_cons_of_mem _ m⟩

theorem compiled_from {p at_ c cred sources rules} (h : Compilation p at_ c cred sources rules) {r} (m : r ∈ rules) :
    ∃ id g, (id, g) ∈ sources ∧ Expanded p at_ g cred c.keys.val id r := by
  induction h with
  | nil => cases m
  | cons made _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, _, List.mem_cons_self, made⟩
    · obtain ⟨id, g, m, e⟩ := ih m
      exact ⟨id, g, List.mem_cons_of_mem _ m, e⟩

theorem compiled_to {p at_ c cred sources rules} (h : Compilation p at_ c cred sources rules) {id g} (m : (id, g) ∈ sources) :
    ∃ r ∈ rules, Expanded p at_ g cred c.keys.val id r := by
  induction h with
  | nil => cases m
  | cons made _ ih =>
    rcases List.mem_cons.mp m with e | m
    · cases e; exact ⟨_, List.mem_cons_self, made⟩
    · obtain ⟨r, m, e⟩ := ih m
      exact ⟨r, List.mem_cons_of_mem _ m, e⟩

/-- The grants the caller's rules come from. -/
def Roots (s : server.Server) (caller : server.Caller) (g : policy.Grant) : Prop :=
  (∃ a ∈ (SelectedPolicy s caller).bindings.val, Member (SelectedPolicy s caller) caller.principal a.recipient ∧ a.grant = g) ∨
    g ∈ (Storage.supplied caller).val

theorem rule_from {s caller rules alerts} (h : Resolution s caller (.Ok rules, alerts)) {r} (m : r ∈ rules.val) :
    ∃ id g, Roots s caller g ∧
      Expanded (SelectedPolicy s caller) (Sites s caller) g caller.credential s.store.catalog.keys.val id (unmarked r) := by
  obtain ⟨sources, ⟨stored, provided, roster, numbered, rfl⟩, compiled⟩ := compilation h
  obtain ⟨id, g, mg, e⟩ := compiled_from compiled (List.mem_map_of_mem m)
  refine ⟨id, g, ?_, e⟩
  rcases List.mem_append.mp mg with mg | mg
  · exact .inl ((roster_mem roster g).mp ⟨id, mg⟩)
  · exact .inr ((numbered_mem numbered g).mp ⟨id, mg⟩)

theorem rule_to {s caller rules alerts} (h : Resolution s caller (.Ok rules, alerts)) {g} (m : Roots s caller g) :
    ∃ id, ∃ r ∈ rules.val,
      Expanded (SelectedPolicy s caller) (Sites s caller) g caller.credential s.store.catalog.keys.val id (unmarked r) := by
  obtain ⟨sources, ⟨stored, provided, roster, numbered, rfl⟩, compiled⟩ := compilation h
  have found : ∃ id, (id, g) ∈ stored ++ provided := by
    rcases m with m | m
    · obtain ⟨id, m⟩ := (roster_mem roster g).mpr m; exact ⟨id, List.mem_append_left _ m⟩
    · obtain ⟨id, m⟩ := (numbered_mem numbered g).mpr m; exact ⟨id, List.mem_append_right _ m⟩
  obtain ⟨id, m⟩ := found
  obtain ⟨_, mr, e⟩ := compiled_to compiled m
  obtain ⟨r, m, rfl⟩ := List.mem_map.mp mr
  exact ⟨id, r, m, e⟩

theorem Beside.symm {s t} (h : Beside s t) : Beside t s :=
  ⟨h.catalog.symm, h.etag.symm, h.domain.symm, h.projection.symm, by rw [h.policy]⟩

theorem Beside.limits {s t} (h : Beside s t) : Limits t = Limits s := by
  unfold Limits; rw [h.projection, h.policy]

theorem Beside.sites {s t} (h : Beside s t) (caller : server.Caller) : Sites t caller = Sites s caller := by
  unfold Sites; rw [h.policy]

theorem Beside.selected {s t} (h : Beside s t) (caller : server.Caller) (at_ g cred k) :
    Included (SelectedPolicy t caller) at_ g cred k ↔ Included (SelectedPolicy s caller) at_ g cred k := by
  unfold SelectedPolicy; rw [h.policy]; cases caller.grants <;> exact Iff.rfl

theorem Concealed.symm {s t caller anchor} (h : Beside s t) (c : Concealed s t caller anchor) : Concealed t s caller anchor := by
  intro a only k mk inc
  rw [h.limits]
  rw [h.catalog] at mk
  rw [h.sites, h.policy] at inc
  exact c a (by tauto) k mk inc

private theorem repeats {s t : server.Server} (beside : Beside s t) {caller : server.Caller} {ra rb aa ab}
    (ha : Resolution s caller (.Ok ra, aa)) (hb : Resolution t caller (.Ok rb, ab)) {anchor}
    (concealed : Concealed s t caller anchor) {key : Str} (low : ¬ Overhead (Limits s) key anchor) :
    Repeats key ra.val rb.val := by
  intro r m mk
  obtain ⟨id, g, root, made⟩ := rule_from ha m
  obtain ⟨k, mc, rfl, inc⟩ := (made.2.1.membership key).mp (show key ∈ (unmarked r).keys.val from mk)
  have root' : Roots t caller g := by
    rcases root with ⟨a, ma, ours, rfl⟩ | supplied
    · left
      refine ⟨a, ?_, ?_, rfl⟩
      · by_contra gone
        unfold SelectedPolicy at ma inc gone
        cases e : caller.grants with
        | Replace _ => rw [e] at ma; simp [Detached] at ma
        | Supplement _ =>
          rw [e] at ma inc gone
          exact low (concealed a ⟨fun _ => gone, fun _ => ma⟩ k mc inc)
      · unfold SelectedPolicy at ours ⊢
        rw [beside.policy]
        cases e : caller.grants <;> rw [e] at ours <;> exact ours
    · exact .inr supplied
  obtain ⟨_, q, mq, made'⟩ := rule_to hb root'
  rw [beside.catalog, beside.sites] at made'
  obtain ⟨a1, a2, a3, a4, _, _, a7⟩ := made.1
  obtain ⟨b1, b2, b3, b4, _, _, b7⟩ := made'.1
  refine ⟨q, mq, (made'.2.1.membership _).mpr ⟨k, mc, rfl, (beside.selected caller _ g _ k).mpr inc⟩, b1.trans a1.symm,
    b2.trans a2.symm, b3.trans a3.symm, b4.trans a4.symm, Bool.eq_iff_iff.mpr (b7.trans a7.symm)⟩

/-- Rules compiled by the two servers differ only in what cannot be told from the anchor. -/
theorem unaffected {s t : server.Server} (beside : Beside s t) {caller : server.Caller} {ra rb aa ab}
    (ha : Resolution s caller (.Ok ra, aa)) (hb : Resolution t caller (.Ok rb, ab)) {anchor}
    (concealed : Concealed s t caller anchor) :
    Unaffected s.store.catalog (Limits s) ra.val rb.val anchor := by
  intro k _
  by_cases low : Overhead (Limits s) k.permission.key anchor
  · exact .inl low
  · exact .inr ⟨repeats beside ha hb concealed low,
      repeats beside.symm hb ha (concealed.symm beside) (by rwa [beside.limits])⟩

/-! ## What the caller is told -/

/-- One caller's replies to one query from the two servers. Both refuse it alike, or both answer it with one context for
    each of the same anchors, and at an anchor above the changed permissions' boundaries the contexts say the same. -/
def Told (s t : server.Server) (caller : server.Caller) : QueryReply → QueryReply → Prop
  | .Ok x, .Ok y => x.basis = y.basis ∧ x.proof_expiry = y.proof_expiry ∧ x.response.stamp = y.response.stamp ∧
      x.response.profile = y.response.profile ∧ x.response.discarded = y.response.discarded ∧
      List.Forall₂ (fun c d => c.anchor = d.anchor ∧ c.requested_anchors = d.requested_anchors ∧
        (Concealed s t caller c.anchor → Unmoved x.response.key_sets.val y.response.key_sets.val c d))
        x.response.contexts.val y.response.contexts.val
  | .Err e, .Err f => e.kind = f.kind
  | _, _ => False

private theorem opened {s : server.Server} {a : server.Authority} {q snapshot aliases basis proofs now x}
    (run : server.Server.project s a q snapshot aliases basis proofs now = .ok x) :
    ∃ r, context.project s.store.catalog a.rules q snapshot s.descriptor_etag a.subject aliases s.store.projection (Limits s) basis proofs now = .ok r ∧
      match r with
      | .Ok r => ∃ out, x = .Ok out ∧ out.response = r.1 ∧ out.alerts = a.alerts ∧ out.basis = basis ∧
          out.proof_expiry = snapshot.proof_expiry
      | .Err e => x = .Err ⟨e, a.alerts⟩ := by
  have limits : server.Server.boundaries s = .ok (Limits s) := by
    unfold server.Server.boundaries Limits
    cases s.store.projection <;> rfl
  have alerts : alloc.vec.CloneVec.clone policy.Alert.Insts.CoreCloneClone a.alerts = .ok a.alerts :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => by
      simp [policy.Alert.Insts.CoreCloneClone.clone, textClone, nameClone, policy.AlertKind.Insts.CoreCloneClone.clone]
  unfold server.Server.project at run
  simp only [alerts, limits, alloc.vec.Vec.deref_eq, bind_ok] at run
  obtain ⟨r, go, run⟩ := ShapeBound.bind_ok_iff.mp run
  refine ⟨r, go, ?_⟩
  cases r with
  | Ok r =>
    cases run; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | Err e => cases run; rfl

/-- The projection of two authorities compiled for one caller, by the two servers, where neither reuses a shared proof. -/
theorem project_unseen {s t : server.Server} (rs : Serving s) (rt : Serving t) (beside : Beside s t) {caller : server.Caller}
    (is_ : Invocation s caller) (it : Invocation t caller) {a b : server.Authority}
    (ha : Resolution s caller (.Ok a.rules, a.alerts)) (hb : Resolution t caller (.Ok b.rules, b.alerts))
    (subject : a.subject = b.subject) (quietA : a.alerts.val = [])
    (quietB : b.alerts.val = []) (q : context.Query) (snapshot : context.Snapshot) (aliases : Slice alias.Alias)
    (targets : Targets (.Verified aliases)) (askedA : Presentable s a.rules.val.length q)
    (askedB : Presentable t b.rules.val.length q) {basis : Str} {proofs : Slice server.cache.SharedProof} {now : freshness.Timestamp}
    (fresh : ∀ anchor p, ¬ ContextReuse.Stands basis proofs.val now anchor p) {x y}
    (runA : server.Server.project s a q snapshot aliases basis proofs now = .ok x)
    (runB : server.Server.project t b q snapshot aliases basis proofs now = .ok y) : Told s t caller x y := by
  obtain ⟨r, goA, meansA⟩ := opened runA
  obtain ⟨r', goB, meansB⟩ := opened runB
  rw [beside.catalog, beside.etag, beside.projection, beside.limits, ← subject] at goB
  have small {s : server.Server} {rules : Slice policy.Rule} (h : rules.val.length ≤ Storage.userEnd) :
      512 * rules.val.length + 70000 < UScalarTy.Usize.size := by
    have : 512 * Storage.userEnd + 70000 < UScalarTy.Usize.size := by decide
    omega
  have ua := resolution_usable rs is_ ha
  have ub := resolution_usable rt it hb
  have roomB := askedB.room
  rw [beside.catalog] at roomB
  have same := project_same (distinct_keys rs.store.catalog) q snapshot s.descriptor_etag a.subject aliases s.store.projection
    askedA.anchors targets ⟨ua.scopes, small (s := s) ua.fits.rules, askedA.room, resolution_bounded rs ha quietA⟩
    ⟨ub.scopes, small (s := s) ub.fits.rules, roomB, beside.limits ▸ resolution_bounded rt hb quietB⟩ fresh goA goB
  cases r with
  | Err e => cases r' with
    | Err f => rw [meansA, meansB]; exact same
    | Ok _ => exact same.elim
  | Ok r => cases r' with
    | Err _ => exact same.elim
    | Ok r' =>
      obtain ⟨x, rfl, rx, _, p1, p2⟩ := meansA
      obtain ⟨y, rfl, ry, _, q1, q2⟩ := meansB
      obtain ⟨r, _⟩ := r
      obtain ⟨r', _⟩ := r'
      cases rx
      cases ry
      obtain ⟨e1, e2, e3, all⟩ := same
      exact ⟨p1.trans q1.symm, p2.trans q2.symm, e1, e2, e3,
        all.imp fun c d h => ⟨h.1, h.2.1, fun con => h.2.2 (unaffected beside ha hb con)⟩⟩

/-- What compiling the caller's grants for a query yields. -/
abbrev compiled (caller : server.Caller) (session : Str) (rules : Slice policy.Rule) (alerts : Slice policy.Alert) : server.Authority :=
  ⟨rules, alerts, caller.subject_context, caller.principal, caller.credential, session, pb%""⟩

/-- A plain query rests on no basis, so it reuses nothing. -/
private theorem unshared {proofs : List server.cache.SharedProof} {now} (anchor p) : ¬ ContextReuse.Stands (Str.ofBytes []) proofs now anchor p :=
  fun h => ContextReuse.stands_basis h rfl

private theorem asked {s : server.Server} (ready : Serving s) {caller} (inv : Invocation s caller) {q snapshot x}
    (run : server.Server.query_permission_contexts s caller q snapshot = .ok x) :
    ∃ reply, Resolution s caller reply ∧
      match reply.1 with
      | .Ok rules => ∃ session, server.Server.project s (compiled caller session rules reply.2) q snapshot Plain (Str.ofBytes [])
          (Array.to_slice (Std.Array.empty _)) snapshot.proof_expiry = .ok x
      | .Err _ => ∃ v, context.validate_query s.store.catalog q Plain = .ok v ∧
          x = .Err ⟨match v with | .Ok _ => .Fault | .Err e => e, reply.2⟩ := by
  obtain ⟨out, _, go, rfl, only⟩ := compile ready inv pb%""
  obtain ⟨reply, resolved, means⟩ := (only out).mpr rfl
  refine ⟨reply, resolved, ?_⟩
  unfold server.Server.query_permission_contexts at run
  simp only [go, bind_ok] at run
  obtain ⟨rules | _, alerts⟩ := reply
  · obtain ⟨session, _, same⟩ := means
    cases same; exact ⟨session, run⟩
  · dsimp only at means ⊢
    subst means
    simp only [lift, bind_ok] at run
    obtain ⟨v, r, run⟩ := ShapeBound.bind_ok_iff.mp run
    refine ⟨v, r, ?_⟩
    cases v <;> cases run <;> rfl

/-- **What a private grant would tell.** Two servers differ only in stored grants. One caller asks both the same, and
    both answer with no notice to the operator. At every anchor strictly above the privacy boundary of each permission
    the differing grants carry, the answers are the same. -/
theorem private_unseen {s t : server.Server} (rs : Serving s) (rt : Serving t) (beside : Beside s t) {caller : server.Caller}
    (is_ : Invocation s caller) (it : Invocation t caller) (q : context.Query) (snapshot : context.Snapshot)
    (askedS : ∀ rules alerts, Resolution s caller (.Ok rules, alerts) → Presentable s rules.val.length q)
    (askedT : ∀ rules alerts, Resolution t caller (.Ok rules, alerts) → Presentable t rules.val.length q) {x y}
    (runS : server.Server.query_permission_contexts s caller q snapshot = .ok (.Ok x))
    (runT : server.Server.query_permission_contexts t caller q snapshot = .ok (.Ok y))
    (quietS : x.alerts.val = []) (quietT : y.alerts.val = []) : Told s t caller (.Ok x) (.Ok y) := by
  obtain ⟨⟨rules | _, alerts⟩, ra, goS⟩ := asked rs is_ runS
  case Err => obtain ⟨_, _, bad⟩ := goS; cases bad
  obtain ⟨⟨rules' | _, alerts'⟩, rb, goT⟩ := asked rt it runT
  case Err => obtain ⟨_, _, bad⟩ := goT; cases bad
  obtain ⟨own, goS⟩ := goS
  obtain ⟨own', goT⟩ := goT
  have told {s : server.Server} {a : server.Authority} {basis proofs now} {out : server.QueryOutput}
      (go : server.Server.project s a q snapshot Plain basis proofs now = .ok (.Ok out)) : out.alerts = a.alerts := by
    obtain ⟨r, _, h⟩ := opened go
    cases r with
    | Ok _ => obtain ⟨o, e, _, h, _⟩ := h; cases e; exact h
    | Err _ => cases h
  exact project_unseen rs rt beside is_ it (a := compiled caller own rules alerts) (b := compiled caller own' rules' alerts') ra rb rfl
    (told goS ▸ quietS) (told goT ▸ quietT) q snapshot Plain plain_targets (askedS _ _ ra) (askedT _ _ rb) unshared goS goT

/-- With no supplied grants and no ceiling of the session's own, compiling fails only on a malformed credential, and there is
    nothing to report. -/
theorem stored_only {s caller reply} (ready : Serving s) (none_ : (Storage.supplied caller).val = []) (open_ : caller.sites.val = [])
    (h : Resolution s caller reply) : reply.2.val = [] ∧ ((∃ rules, reply.1 = .Ok rules) ↔ Ceiling.Valid caller.credential) := by
  obtain ⟨out, read, rfl⟩ := h
  rw [none_, open_] at read
  unfold Effective at read
  rw [List.append_nil] at read
  obtain ⟨checked, valid, read⟩ := read
  cases checked with
  | Err e =>
    cases read
    refine ⟨rfl, ⟨fun ⟨_, h⟩ => (nomatch h), fun ok => ?_⟩⟩
    rcases valid with ⟨_, bad⟩ | ⟨no, _⟩
    · cases bad
    · exact absurd ok no
  | Ok _ =>
    have ok : Ceiling.Valid caller.credential := by
      rcases valid with ⟨ok, _⟩ | ⟨_, bad⟩
      · exact ok
      · cases bad
    obtain ⟨_, seated, read⟩ := read
    cases seated with | nil eq => ?_
    cases eq
    obtain ⟨stored, compiled, read⟩ := read
    cases stored with
    | Ok rules =>
      have quiet := (assigned_ok compiled).1
      dsimp only at read
      cases read with | nil eq => cases eq; exact ⟨congrArg Slice.val quiet, ⟨fun _ => ok, fun _ => ⟨_, rfl⟩⟩⟩
    | Err e =>
      exfalso
      have clean : ∀ a ∈ (SelectedPolicy s caller).bindings.val,
          ¬ ∃ k ∈ s.store.catalog.keys.val, UnsafeSite (SelectedPolicy s caller) (SelectedPolicy s caller).ceilings.val a.grant .Unrestricted k := by
        unfold SelectedPolicy
        cases caller.grants with
        | Replace _ => intro a m; simp [Detached] at m
        | Supplement _ => exact fun a m => (sound ready.store.valid a m).1
      have never : ∀ {xs v}, xs ⊆ (SelectedPolicy s caller).bindings.val →
          ¬ Goes (StoredStep (SelectedPolicy s caller) (SelectedPolicy s caller).ceilings.val s.store.catalog caller.principal caller.credential) Accept v xs (.Err e.1) := by
        intro xs
        induction xs with
        | nil => intro v _ h; cases h with | nil eq => cases eq
        | cons a xs ih =>
          intro v sub h
          cases h with
          | on _ tail => exact ih (fun _ m => sub (List.mem_cons_of_mem _ m)) tail
          | err step =>
            rcases step with ⟨_, ⟨_, _, _, _, _, _, bad⟩ | ⟨_, ⟨_, k, mk, no⟩, _⟩⟩ | ⟨_, bad⟩
            · cases bad
            · exact clean a (sub List.mem_cons_self) ⟨k, mk, unsafe_open no⟩
            · cases bad
      exact never (fun _ m => m) (assigned_err compiled)

/-- **The same for every caller whose rules are all stored**, whatever the reply: a refusal is the same refusal. A session
    that brings a scoped ceiling below a private permit is refused instead, as §3.3 demands, and so learns that the permit is there. -/
theorem stored_unseen {s t : server.Server} (rs : Serving s) (rt : Serving t) (beside : Beside s t) {caller : server.Caller}
    (none_ : (Storage.supplied caller).val = []) (open_ : caller.sites.val = []) (is_ : Invocation s caller) (it : Invocation t caller) (q : context.Query)
    (snapshot : context.Snapshot)
    (askedS : ∀ rules alerts, Resolution s caller (.Ok rules, alerts) → Presentable s rules.val.length q)
    (askedT : ∀ rules alerts, Resolution t caller (.Ok rules, alerts) → Presentable t rules.val.length q) {x y}
    (runS : server.Server.query_permission_contexts s caller q snapshot = .ok x)
    (runT : server.Server.query_permission_contexts t caller q snapshot = .ok y) : Told s t caller x y := by
  obtain ⟨⟨first, alerts⟩, ra, goS⟩ := asked rs is_ runS
  obtain ⟨⟨second, alerts'⟩, rb, goT⟩ := asked rt it runT
  obtain ⟨quietS, okS⟩ := stored_only rs none_ open_ ra
  obtain ⟨quietT, okT⟩ := stored_only rt none_ open_ rb
  dsimp only at goS goT quietS quietT okS okT
  cases first with
  | Ok rules =>
    obtain ⟨rules', rfl⟩ := okT.mpr (okS.mp ⟨_, rfl⟩)
    obtain ⟨own, goS⟩ := goS
    obtain ⟨own', goT⟩ := goT
    exact project_unseen rs rt beside is_ it (a := compiled caller own rules alerts) (b := compiled caller own' rules' alerts') ra rb rfl
      quietS quietT q snapshot Plain plain_targets (askedS _ _ ra) (askedT _ _ rb) unshared goS goT
  | Err e =>
    cases second with
    | Ok rules' => obtain ⟨_, bad⟩ := okS.mpr (okT.mp ⟨_, rfl⟩); cases bad
    | Err f =>
      obtain ⟨v, run, rfl⟩ := goS
      obtain ⟨w, run', rfl⟩ := goT
      rw [beside.catalog, run] at run'
      cases run'
      exact rfl

#print axioms private_unseen
#print axioms stored_unseen
end AuthzProof.PrivateChange
