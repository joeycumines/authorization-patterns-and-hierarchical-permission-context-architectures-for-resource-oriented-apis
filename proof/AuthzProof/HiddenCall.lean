module
public import AuthzProof.UnseenCall
public import AuthzProof.AliasVeils
public import AuthzProof.CreatingMethods

/-! §4.3. **A call through a name that leads where the caller may not see is answered as a call through an unknown name.** Take one call on one resource and
    two sets of aliases. In the first, the call's names lead nowhere, and some requirement keeps that from the caller. In the second, the same names may
    lead to targets that the caller may not see. Unless the host's evidence grants every permission of the second call, both calls end in the same words. -/

@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives SchemaRules Grants Binder
open AliasViews (Veil)

variable {s : server.Server} {a : server.Authority} {m : descriptor.Method} {plan : request.Plan}

/-! ## How a prepared call ends -/

private theorem obligation_ok {c : request.Check} {item i cs place p e q rules errors} (h : ObligationFor s a m c item i cs place p (.Err e, q))
    (plain : c.hidden = none) (view : PreviewAt m c c.address rules errors .Pending) : False := by
  obtain ⟨_, _, _, _, h⟩ := h
  cases at_ : c.address <;> rw [at_] at h view <;> dsimp only at h
  case Concrete =>
    rcases h with ⟨no, _⟩ | ⟨_, _, _, h⟩
    · exact no.1 plain
    · cases h
  case Wildcard =>
    rcases h with ⟨_, _, _, _, _, _, _, _, _, h⟩ | ⟨no, ⟨_, _, _, h⟩ | ⟨no', _⟩⟩
    · cases h
    · cases h
    · exact view.elim (fun h => no' h.1) fun h => no h.2
  all_goals cases (show policy.Preview.Pending = .Refuse from view)

/-- Checks are always scheduled. What could stop one was found by the screening. -/
theorem schedules {target hidden cs item p e q} (h : Scheduled s a m target hidden cs item p (.Err e, q)) : False := by
  obtain ⟨place, _, r, _, h⟩ := h
  suffices go : ∀ {n xs r out}, Walk (fun i c => ScheduleOne s a m c item i cs place) n xs r out → (.Err e, q) = out → False from go h rfl
  intro n xs r out h eq
  induction h with
  | nil => cases eq
  | more _ _ _ ih => exact ih eq
  | stop _ h =>
    cases eq
    obtain ⟨_, _, r, _, view, seen, ⟨plain, h⟩ | ⟨_, _, _, _, _, h⟩⟩ := h
    · cases view <;> dsimp only at h
      case Pending => exact obligation_ok h plain seen
      all_goals cases h
    · cases h

/-- The catalog has the type that a creating method creates, and the method is no stream. -/
def Typed (cat : descriptor.Catalog) (m : descriptor.Method) : Prop :=
  ∀ addr, m.address = some addr → addr.operation = .Create ∨ addr.operation = .BatchCreate →
    m.server_streaming = false ∧ ∃ r ∈ cat.resources.val, r.resource_type = addr.resource_type

private theorem collision_ok {p cat ty parent id item diag how e q} (h : Collision p cat ty parent id item diag how (.Err e, q))
    (some_ : ∃ ps, Resources ty cat.resources.val (some ps)) : False := by
  obtain ⟨ps, found, h⟩ := h
  obtain ⟨_, found'⟩ := some_
  obtain ⟨r, look, eq⟩ := found
  obtain ⟨r', look', eq'⟩ := found'
  cases look.unique look'
  cases eq.trans eq'.symm
  obtain ⟨_, _, _, _, h⟩ := h
  cases h

/-- What a call creates has a place. A stream may be about anything, but then no shape says where it creates. -/
private theorem destination_ok {p cat target cs id item e q} (typed : Typed cat m) (place : m.server_streaming = true ∨ ∃ n, target = .Concrete n)
    (h : Destination p cat m target cs id item (.Err e, q)) : False := by
  unfold Destination at h
  cases addr : m.address <;> rw [addr] at h <;> dsimp only at h
  · rcases h with ⟨c, first, n, _, src, _, h⟩ | ⟨_, h⟩
    · obtain ⟨_, _, _, _, ps, there, _⟩ := first.1
      rcases h with ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩
      · rcases h with ⟨_, _, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩⟩
        · cases h
        · cases h
        · exact collision_ok h ⟨ps, there⟩
      · exact collision_ok h ⟨ps, there⟩
    · cases h
  · rcases h with ⟨creates, h⟩ | ⟨_, h⟩
    case inr => cases h
    obtain ⟨unary, r, mr, eq⟩ := typed _ addr creates
    obtain ⟨n, rfl⟩ := place.resolve_left (by rw [unary]; nofun)
    obtain ⟨_, _, h⟩ := h
    refine collision_ok h ?_
    cases found : cat.resources.val.find? (fun x => decide (x.resource_type = r.resource_type)) with
    | none => exact ((List.find?_eq_none.mp found) r mr (by simp)).elim
    | some x =>
      obtain ⟨hit, before, after, split, earlier⟩ := List.find?_eq_some_iff_append.mp found
      exact ⟨x.patterns, some x, ⟨(of_decide_eq_true hit).trans eq, before, after, split, fun y my => by simpa [eq] using earlier y my⟩, rfl⟩

/-- A call on one resource has a target, unless the catalog lacks the type that its method lists. -/
theorem aimed {p cat e q} (typed : Typed cat m) (h : Singular p cat m plan (.Err e, q)) : e = Handler.unavailable p.domain := by
  obtain ⟨_, _, lead, _, diag, _, h⟩ := h
  unfold AtTarget at h
  cases listing : m.item_filter <;> rw [listing] at h <;> dsimp only at h
  case some =>
    obtain ⟨key, _, h⟩ := h
    cases key with
    | none => cases h; rfl
    | some => obtain ⟨_, _, h⟩ := h; cases h
  rcases h with ⟨streams, h⟩ | ⟨_, h⟩
  · exact (destination_ok typed (.inl streams) h).elim
  generalize plan.target.getD lead.address = target at h
  cases target <;> dsimp only at h
  case Wildcard => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case Concrete n =>
    rcases h with ⟨_, h⟩ | ⟨_, state, _, h⟩
    · cases h
    exact (destination_ok typed (.inr ⟨n, rfl⟩) h).elim
  all_goals cases h

/-- **How a call with something to withhold ends.** The screening refuses it. Or it ends in the denial of the requirement that withholds, by the host's own
    fault, or with every permission granted. -/
theorem shielded_call {reply k c ps} (typed : Typed s.store.catalog m) (marked : MarkedPlan m plan) (prep : Prepare s a m plan reply) (shielded : Shielded s a m plan k c)
    (away : Absent c = .Missing ps) (pinned : a.revision.bytes.val ≠ []) :
    (∃ e, Screening s m plan.operation a (Domain s) false (some e) ∧ reply = .Err e) ∨
    Screening s m plan.operation a (Domain s) false none ∧ ∃ d, Denial.ForCheck (Domain s) c d ∧ ∀ {E out}, Consume Resumes E reply out [] → Over out →
      (∃ alerts, out = .Err {d with alerts}) ∨ Faulty out ∨ ∀ x ∈ plan.operation.val, Granted s a m E x := by
  obtain ⟨single, at_, kept, sole⟩ := shielded
  have mc := List.mem_of_getElem? at_
  have shy : ¬ DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps := by have := kept.2; rwa [away] at this
  rcases arranged_any prep marked with ⟨e, rfl, _, early⟩ | ⟨p, arr, adv⟩
  · rcases early with ⟨_, none_⟩ | refused | ⟨passed, _, _, _, q, sch | ⟨sch, r, aim⟩⟩
    · rw [none_] at mc; cases mc
    · exact .inl ⟨e, refused, rfl⟩
    · exact (schedules sch).elim
    · rcases aim with aim | ⟨_, unpinned⟩
      case inr => exact (pinned unpinned).elim
      obtain ⟨d, denial, _⟩ := scheduled_settles sch rfl rfl at_ kept sole
      refine .inr ⟨passed, d, denial, fun {E out} consumed _ => .inr (.inl ?_)⟩
      obtain ⟨_, _, aim⟩ := aim
      rcases aim with ⟨batch, _⟩ | ⟨_, _, _, ⟨_, bad⟩ | ⟨_, one⟩⟩
      · exact (single batch).elim
      · cases bad
      · rw [aimed typed one] at consumed; exact ⟨_, _, consumed.1⟩
  obtain ⟨d, denial, firm, alone⟩ := begun_settles arr.begun single at_ kept sole
  refine .inr ⟨arr.begun.1, d, denial, fun {E out} consumed over => ?_⟩
  rcases shielded_ends arr adv firm alone consumed over with said | bad | ⟨f, later, clear, caused, visited⟩
  · exact .inl said
  · exact .inr (.inl bad)
  have passes := operation_passes arr later clear visited
  refine .inr (.inr fun x mx => (passes x mx).elim id fun gone => ?_)
  by_cases plain : c.hidden = none
  · have there : c.address = .Missing ps := (Absent.plain plain).symm.trans away
    rcases passes c mc with ⟨_, yes⟩ | ⟨⟨_, yes⟩, _⟩
    · rw [there] at yes; exact yes.elim
    · rw [there] at yes; exact (yes.elim (· plain) shy).elim
  · have veiled := later.veiled (arr.veiled c mc ⟨plain, ps, away, shy⟩)
    exact (clear.granted ⟨veiled.2 gone.2.1, caused⟩).elim

/-! ## What two views of a check share -/

section
variable {c k : request.Check} (r : PlanPairs.Alike True Veil c k)
include r

theorem veil_absent : Absent k = Absent c := by
  have open_ := Absent.plain (r.shown trivial)
  rcases r.address with ⟨plain, same⟩ | ⟨kept, _⟩
  · rw [Absent.plain plain, open_, same]
  · rw [open_, Absent, kept]; rfl

/-- Where a name that leads nowhere reads as a wildcard, nothing is hidden. -/
theorem veil_wildcard {q} (at_ : Absent c = .Wildcard q) : k.hidden = none ∧ k.address = c.address := by
  rw [Absent.plain (r.shown trivial)] at at_
  rcases r.address with ⟨plain, same⟩ | ⟨_, no⟩
  · exact ⟨plain, same.symm⟩
  · exact (no q at_).elim

private theorem veil_key : k.permission.key = c.permission.key := by rw [r.permission]

private theorem veil_search {q} (at_ : Absent c = .Wildcard q) : SearchCheck m k ↔ SearchCheck m c := by
  unfold SearchCheck; rw [(veil_wildcard r at_).2, veil_key r, r.target]

private theorem veil_preview {rules errors view} : PreviewAt m k (Absent c) rules errors view ↔ PreviewAt m c (Absent c) rules errors view := by
  cases at_ : Absent c <;> unfold PreviewAt <;> dsimp only
  case Concrete => rw [veil_key r]
  case Wildcard => cases view <;> dsimp only <;> rw [veil_search r at_, veil_key r, r.target]
  all_goals exact Iff.rfl

theorem veil_blocked {item} : CheckBlocked s m a item k ↔ CheckBlocked s m a item c := by
  have view := fun view => veil_preview (m := m) r (rules := a.rules.val) (errors := s.errors) (view := view)
  unfold CheckBlocked AddressBlocked
  rw [veil_absent r, r.permission]
  cases at_ : Absent c <;> rw [at_] at view <;> dsimp only
  case Concrete => rw [view, view]
  case Wildcard => unfold Enforcement.Withheld; dsimp only; rw [view, veil_search r at_, r.target, r.permission]

theorem veil_addressed : Enforcement.Addressed m k ↔ Enforcement.Addressed m c := by unfold Enforcement.Addressed; rw [r.target]

theorem veil_concealed {errors} : Concealed s a m errors k ↔ Concealed s a m errors c := by
  have view := fun view => veil_preview (m := m) r (rules := a.rules.val) (errors := errors) (view := view)
  unfold Concealed
  rw [veil_absent r, veil_addressed r, veil_key r, r.target]
  cases at_ : Absent c <;> rw [at_] at view <;> dsimp only
  case Concrete => rw [view]
  case Wildcard => rw [view, (veil_wildcard r at_).1, r.shown trivial]

theorem veil_derived : Derived k ↔ Derived c := by unfold Derived; rw [r.target]

theorem veil_denial {domain d} : Denial.ForCheck domain k d ↔ Denial.ForCheck domain c d := by
  unfold Denial.ForCheck Denial.PublicName; rw [r.reported trivial, r.indirect trivial, r.target, r.supplied]
end

theorem denial_one {domain c d e} (h : Denial.ForCheck domain c d) (g : Denial.ForCheck domain c e) : d = e := by
  obtain ⟨w, named, x, render, t, text, rfl⟩ := h
  obtain ⟨w', named', x', render', t', text', rfl⟩ := g
  have same : w = w' := by
    unfold Denial.PublicName at named named'
    cases sought : c.indirect <;> cases on : c.target <;> rw [sought, on] at named named' <;> dsimp only at named named'
    case false.ParentOf =>
      rcases named with ⟨n, p, sp, cp, up, rfl⟩ | ⟨⟨_, bad⟩, rfl⟩ <;> rcases named' with ⟨n', p', sp', cp', up', rfl⟩ | ⟨⟨_, bad'⟩, rfl⟩
      · cases core.result.Result.Ok.inj (NameParse.Meaning.unique sp sp')
        rw [(NameBytes.components_equal cp cp').mp (up.trans up'.symm)]
      · cases NameParse.Meaning.unique (a := .Ok _) (b := .Err _) sp bad'
      · cases NameParse.Meaning.unique (a := .Ok _) (b := .Err _) sp' bad
      · rfl
    all_goals exact named.trans named'.symm
  subst same
  cases NameParse.str_ext (render.unique render')
  cases NameParse.str_ext (text.trans text'.symm)
  rfl

/-! ## The two plans -/

section
variable {p q : request.Plan} (pair : PlanPairs.Paired True Veil p q)

/-- The first check that `P` picks is the same one in both plans, if `P` cannot tell the two views of a check apart. -/
private theorem first_across {P : request.Check → Prop} {xs ys : List request.Check} (h : List.Forall₂ (PlanPairs.Alike True Veil) xs ys)
    (same : ∀ c k, PlanPairs.Alike True Veil c k → (P k ↔ P c)) {k} (first : Scan.First P ys k) : ∃ c, PlanPairs.Alike True Veil c k ∧ Scan.First P xs c := by
  induction h with
  | nil => cases first.mem
  | cons r _ ih =>
    rcases Scan.First.cons.mp first with ⟨rfl, hit⟩ | ⟨no, rest⟩
    · exact ⟨_, r, Scan.First.cons.mpr (.inl ⟨rfl, (same _ _ r).mp hit⟩)⟩
    · obtain ⟨c, r', first⟩ := ih rest
      exact ⟨c, r', Scan.First.cons.mpr (.inr ⟨fun yes => no ((same _ _ r).mpr yes), first⟩)⟩

include pair

/-- The screening says the same of both. -/
theorem screened_alike {domain item x y} (h : Screening s m p.operation a domain item x) (g : Screening s m q.operation a domain item y) : x = y := by
  have across {k} (first : Scan.First (CheckBlocked s m a item) q.operation.val k) := first_across pair.operation (fun _ _ r => veil_blocked (s := s) (a := a) (m := m) r) first
  have clear {c} (first : Scan.First (CheckBlocked s m a item) p.operation.val c) (none_ : ∀ k ∈ q.operation.val, ¬ CheckBlocked s m a item k) : False := by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem first.mem
    have lt' : i < q.operation.val.length := by rw [← pair.operation.length_eq]; exact lt
    have r := PlanPairs.each_at pair.operation (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem lt')
    exact none_ _ (List.getElem_mem lt') ((veil_blocked r).mpr first.1)
  cases x <;> cases y
  · rfl
  · obtain ⟨k, first, _⟩ := g
    obtain ⟨c, _, first⟩ := across first
    exact (h c first.mem first.1).elim
  · obtain ⟨c, first, _⟩ := h; exact (clear first g).elim
  · obtain ⟨c, first, d⟩ := h
    obtain ⟨k, first', d'⟩ := g
    obtain ⟨c', r, first'⟩ := across first'
    cases first.unique first'
    rw [denial_one d ((veil_denial r).mp d')]

theorem batch_alike : IsBatch m q ↔ IsBatch m p := by
  unfold IsBatch
  have : q.items.val = [] ↔ p.items.val = [] := by rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, pair.items.length_eq]
  rw [ne_eq, this]

/-- What one plan withholds, the other does, for the same reason. -/
theorem shielded_alike {k c} (h : Shielded s a m p k c) : ∃ c', PlanPairs.Alike True Veil c c' ∧ Shielded s a m q k c' := by
  obtain ⟨single, at_, kept, sole⟩ := h
  have lt : k.val < q.operation.val.length := by rw [← pair.operation.length_eq]; exact (List.getElem?_eq_some_iff.mp at_).1
  have r := PlanPairs.each_at pair.operation at_ (List.getElem?_eq_getElem lt)
  refine ⟨_, r, mt (batch_alike pair).mp single, List.getElem?_eq_getElem lt, (veil_concealed r).mpr kept, fun j x lt' atj => ?_⟩
  have ltp : j < p.operation.val.length := by rw [pair.operation.length_eq]; exact (List.getElem?_eq_some_iff.mp atj).1
  have r' := PlanPairs.each_at pair.operation (List.getElem?_eq_getElem ltp) atj
  have ⟨open_, own⟩ := sole j _ lt' (List.getElem?_eq_getElem ltp)
  exact ⟨mt (veil_concealed r').mp open_, mt (veil_derived r').mp own⟩

/-- **Two plans that differ only in where hidden names lead end in the same words**, unless the evidence grants every permission of the one that hides. -/
theorem plans_alike {reply reply' k c ps} (typed : Typed s.store.catalog m) (marked : MarkedPlan m p) (marked' : MarkedPlan m q)
    (prep : Prepare s a m p reply) (prep' : Prepare s a m q reply') (shielded : Shielded s a m p k c) (away : c.address = .Missing ps) (pinned : a.revision.bytes.val ≠ [])
    {E out E' out'} (consumed : Consume Resumes E reply out []) (consumed' : Consume Resumes E' reply' out' []) (over : Over out) (over' : Over out') :
    Faulty out ∨ Faulty out' ∨ Alike out out' ∨ ∀ x ∈ q.operation.val, Granted s a m E' x := by
  obtain ⟨c', r, shielded'⟩ := shielded_alike pair shielded
  have away_ : Absent c = .Missing ps := (Absent.plain (r.shown trivial)).trans away
  have ends := shielded_call typed marked prep shielded away_ pinned
  have ends' := shielded_call typed marked' prep' shielded' ((veil_absent r).trans away_) pinned
  rcases ends with ⟨e, screen, rfl⟩ | ⟨screen, d, denial, ends⟩ <;> rcases ends' with ⟨e', screen', rfl⟩ | ⟨screen', d', denial', ends'⟩
  · cases screened_alike pair screen screen'
    exact .inr (.inr (.inl (.inl (consumed.1.trans consumed'.1.symm))))
  · cases screened_alike pair screen screen'
  · cases screened_alike pair screen screen'
  cases denial_one denial ((veil_denial r).mp denial')
  rcases ends' consumed' over' with ⟨alerts', said'⟩ | bad | all
  · rcases ends consumed over with ⟨alerts, said⟩ | bad | all
    · exact .inr (.inr (.inl (.inr ⟨_, alerts', said, said'⟩)))
    · exact .inl bad
    · have ⟨_, no⟩ := all c (List.mem_of_getElem? shielded.2.1)
      rw [away] at no; exact no.elim
  · exact .inr (.inl bad)
  · exact .inr (.inr (.inr all))
end

/-! ## The call -/

/-- The operator's notices are added to an error that no evidence was asked for. -/
private theorem enforced_same {status : Reply → Prop} {reply E out} (h : Enforced a status reply) (consumed : Consume Resumes E reply out []) (over : Over out) :
    ∃ r out₀, status r ∧ Consume Resumes E r out₀ [] ∧ Over out₀ ∧ (out = out₀ ∨ ∃ e, out₀ = .Err e ∧ out = .Err {e with alerts := a.alerts}) := by
  obtain ⟨r, holds, eq⟩ := h
  cases r with
  | Ok step => cases eq; exact ⟨_, out, holds, consumed, over, .inl rfl⟩
  | Err e => cases eq; exact ⟨_, .Err e, holds, ⟨rfl, consumed.2⟩, trivial, .inr ⟨e, rfl, consumed.1⟩⟩

private theorem same_words {out out' x y : Reply} (h : out = x ∨ ∃ e, x = .Err e ∧ out = .Err {e with alerts := a.alerts})
    (h' : out' = y ∨ ∃ e, y = .Err e ∧ out' = .Err {e with alerts := a.alerts}) :
    (Faulty x → Faulty out) ∧ (Faulty y → Faulty out') ∧ (Alike x y → Alike out out') := by
  have fault {out x : Reply} (h : out = x ∨ ∃ e, x = .Err e ∧ out = .Err {e with alerts := a.alerts}) : Faulty x → Faulty out := by
    rcases h with rfl | ⟨e, rfl, rfl⟩
    · exact id
    · rintro ⟨d, _, eq⟩; cases eq; exact ⟨d, _, rfl⟩
  refine ⟨fault h, fault h', fun alike => ?_⟩
  rcases h with rfl | ⟨e, rfl, rfl⟩ <;> rcases h' with rfl | ⟨e', rfl, rfl⟩
  · exact alike
  · rcases alike with rfl | ⟨st, alerts, rfl, eq⟩
    · exact .inr ⟨e', _, rfl, rfl⟩
    · cases eq; exact .inr ⟨st, _, rfl, rfl⟩
  · rcases alike with rfl | ⟨st, alerts, eq, rfl⟩
    · exact .inr ⟨_, e.alerts, rfl, rfl⟩
    · cases eq; exact .inr ⟨_, alerts, rfl, rfl⟩
  · rcases alike with eq | ⟨st, alerts, eq, eq'⟩
    · cases eq; exact .inl rfl
    · cases eq; cases eq'; exact .inl rfl

private theorem refused_one {d k r r'} (h : Refused d k r) (g : Refused d k r') : r = r' := by
  obtain ⟨_, ⟨x, render, t, text, rfl⟩, rfl⟩ := h
  obtain ⟨_, ⟨x', render', t', text', rfl⟩, rfl⟩ := g
  cases NameParse.str_ext (render.unique render')
  cases NameParse.str_ext (text.trans text'.symm)
  rfl

/-- Every name that this call supplies says the same under both sets of aliases, except for where the caller may not see it lead. -/
def Unseen (cat : descriptor.Catalog) (call : request.Call) (unknown hidden : Mappings) : Prop :=
  ∀ m ∈ cat.methods.val, m.rpc = call.rpc → ∀ msg, ReadsBody JsonBody cat.schema m call msg → PlanPairs.Speaks (AliasViews.Unshown unknown hidden) msg m

/-- The aliases of a host: each name and each target is one that `name::Name` can hold. -/
structure WellNamed (aliases : Mappings) : Prop where
  targets : PlanNames.Targets (.Verified aliases)
  names : ∀ x ∈ aliases.val, Canonical (Alias.Spelling x)

open Authorization (Bound) in
/-- The law for any answer the specification allows. -/
theorem hidden_answer {call unknown hidden reply reply'} (known : AdviceOffer.Described s.store.catalog) (typed : ∀ m ∈ s.store.catalog.methods.val, Typed s.store.catalog m)
    (marks : ∀ m ∈ s.store.catalog.methods.val, ∀ aliases plan, Bound s.store.catalog m call aliases (some plan) → MarkedPlan m plan)
    (mine : WellNamed unknown) (theirs : WellNamed hidden) (same : Unseen s.store.catalog call unknown hidden)
    (answer : Answer Bound call unknown ⟨s, a⟩ reply) (answer' : Answer Bound call hidden ⟨s, a⟩ reply')
    (look : Scan.Lookup (fun m => m.rpc = call.rpc) s.store.catalog.methods.val (some m)) (declared : m.disposition = .Requirements) (pinned : a.revision.bytes.val ≠ [])
    (shielded : ∀ plan, Bound s.store.catalog m call unknown (some plan) → ∃ k c ps, Shielded s a m plan k c ∧ c.address = .Missing ps)
    {E out E' out'} (consumed : Consume Resumes E reply out []) (consumed' : Consume Resumes E' reply' out' []) (over : Over out) (over' : Over out') :
    Faulty out ∨ Faulty out' ∨ Alike out out' ∨ ∃ plan, Bound s.store.catalog m call hidden (some plan) ∧ ∀ x ∈ plan.operation.val, Granted s a m E' x := by
  have mm := Scan.First.mem (P := fun m : descriptor.Method => m.rpc = call.rpc) look
  obtain ⟨r, x, holds, told, still, as_⟩ := enforced_same answer consumed over
  obtain ⟨r', y, holds', told', still', as'⟩ := enforced_same answer' consumed' over'
  have ⟨bad, bad', alike⟩ := same_words as_ as'
  suffices done : Faulty x ∨ Faulty y ∨ Alike x y ∨ ∃ plan, Bound s.store.catalog m call hidden (some plan) ∧ ∀ x ∈ plan.operation.val, Granted s a m E' x from
    done.imp bad (·.imp bad' (·.imp_left alike))
  have level {r r' : Reply} (e : r = r') (told : Consume Resumes E r x []) (told' : Consume Resumes E' r' y []) (halts : ∃ st, r = .Err st) : Alike x y := by
    obtain ⟨st, rfl⟩ := halts; subst e; exact .inl (told.1.trans told'.1.symm)
  rcases holds with ⟨_, found, look₁, holds⟩ | ⟨_, rfl⟩
  case inr => exact .inl ⟨_, _, told.1⟩
  rcases holds' with ⟨_, found', look₂, holds'⟩ | ⟨_, rfl⟩
  case inr => exact .inr (.inl ⟨_, _, told'.1⟩)
  cases look₁.unique look
  cases look₂.unique look
  dsimp only at holds holds'
  unfold Route at holds holds'
  rw [declared] at holds holds'
  obtain ⟨key, prime, holds⟩ := holds
  obtain ⟨key', prime', holds'⟩ := holds'
  cases PlanPairs.primary_unique prime prime'
  have halts {r key} (h : Refused (Domain s) key r) : ∃ st, r = .Err st := by obtain ⟨st, _, rfl⟩ := h; exact ⟨st, rfl⟩
  rcases holds with ⟨empty, refused⟩ | ⟨some_, bound, binds, prep⟩
  · rcases holds' with ⟨_, refused'⟩ | ⟨some_, _⟩
    · exact .inr (.inr (.inl (level (refused_one refused refused') told told' (halts refused))))
    · exact (some_ empty).elim
  rcases holds' with ⟨empty, _⟩ | ⟨_, bound', binds', prep'⟩
  · exact (some_ empty).elim
  cases bound with
  | none =>
    cases bound' with
    | none => exact .inr (.inr (.inl (level (refused_one prep prep') told told' (halts prep))))
    | some q => obtain ⟨msg, reads, _⟩ := binds'; exact (binds msg reads).elim
  | some p =>
    cases bound' with
    | none => obtain ⟨msg, reads, _⟩ := binds; exact (binds' msg reads).elim
    | some q =>
      have := known.indexed
      have pair := AdviceAgreed.bodies_pair (AliasViews.veil_views mine.targets theirs.targets mine.names theirs.names) known mm (fun msg reads =>
        have spoken := same m mm look.1 msg reads
        have text := AdviceAgreed.speaks_text reads
        ⟨fun path t h => ⟨text.text path t h, spoken.text path t h⟩, fun b c i path vs h t mt => ⟨text.item b c i path vs h t mt, spoken.item b c i path vs h t mt⟩⟩) binds binds'
      obtain ⟨k, c, ps, shield, away⟩ := shielded p binds
      exact (plans_alike pair (typed m mm) (marks m mm _ p binds) (marks m mm _ q binds') prep prep' shield away pinned told told' still still').imp id (·.imp id (·.imp id fun all => ⟨q, binds', all⟩))

open Publication FromDescriptors Authorization in
/-- The server of a pin was built from the installed descriptors, and a revision was pinned. -/
theorem pinned_by {i : Installation} {caller : server.Caller} (inputs : Inputs i caller) {revision : Str} {call : request.Call} {aliases : Mappings}
    (input : CallInput i call aliases) {pin reply} (run : PublicCall i caller revision call aliases = .ok (.served pin reply)) :
    AdviceOffer.Described pin.server.store.catalog ∧ pin.authority.revision.bytes.val ≠ [] := by
  obtain ⟨initial, run', served, _⟩ := authorize_exact inputs revision input
  cases Result.ok.inj (run.symm.trans run')
  rcases (served _).mpr rfl with ⟨_, _, bad⟩ | ⟨c, desc, ⟨_, _, bad⟩ | ⟨_, created, ⟨_, _, bad⟩ | ⟨_, installed, ⟨_, _, bad⟩ | ⟨_, pinned, _, _, e⟩⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  · cases bad
  cases e
  have fields := pinned_fields pinned
  have ready := serving (started (catalog_facts desc).2.2.2 (inputs.live c desc) inputs.policy created) installed
  refine ⟨⟨⟨i.bytes, i.service, i.extensions, false, false, ?_⟩, ?_⟩, by rw [fields.2.2.1]; exact fields.1⟩
  all_goals rw [fields.2.1]
  · exact (invocation inputs desc created installed).1
  · exact ready.store.live

open FromDescriptors in
/-- What a caller is pinned to does not depend on the call. -/
theorem one_pin {α β : Type} {i : Installation} {caller : server.Caller} {revision : Str} {f : server.Pin → Result α} {g : server.Pin → Result β} {pin pin' x y}
    (h : run i caller revision f = .ok (.served pin x)) (h' : run i caller revision g = .ok (.served pin' y)) : pin = pin' := by
  unfold run at h h'
  cases e : descriptor.register.Catalog.interpret_with i.bytes i.service i.extensions with
  | ok c =>
    simp only [e, bind_ok] at h h'
    cases c with
    | Err => cases h
    | Ok c =>
      dsimp only at h h'
      cases e : store.Store.new c i.policy i.mode with
      | ok db =>
        simp only [e, bind_ok] at h h'
        cases db with
        | Err => cases h
        | Ok db =>
          dsimp only at h h'
          cases e : server.Server.register db i.handlers i.errors with
          | ok s =>
            simp only [e, bind_ok] at h h'
            cases s with
            | Err => cases h
            | Ok s =>
              dsimp only at h h'
              cases e : server.Server.pin s caller revision with
              | ok p =>
                simp only [e, bind_ok] at h h'
                cases p with
                | Err => cases h
                | Ok p =>
                  dsimp only at h h'
                  cases u : f p <;> cases w : g p <;> rw [u] at h <;> rw [w] at h' <;> first | (cases h; done) | (cases h'; done) | (cases h; cases h'; rfl)
              | _ => simp only [e] at h; cases h
          | _ => simp only [e] at h; cases h
      | _ => simp only [e] at h; cases h
  | _ => simp only [e] at h; cases h

open Publication FromDescriptors Authorization in
/-- **§4.3. A name that leads where the caller may not see is answered as an unknown one.** Install any descriptors and policy, and pin any caller. Send any
    bytes that call one resource, once with aliases under which the names lead nowhere and once with aliases under which they lead to targets that the caller
    may not see. Say that some requirement keeps from the caller that the addressed name leads nowhere. Resume both answers with any evidence, which need
    not be the same. The public functions give the same reply to both, but for the notices to the operator, unless the evidence grants every permission of the
    second call or the host answered what it was not asked. By `swapped_unseen`, the two lists may differ in this: the first has `Missing` where the second
    leads to a target that the caller may not see. -/
theorem hidden_call {i : Installation} {caller : server.Caller} (inputs : Inputs i caller) {revision : Str} {call : request.Call} {unknown hidden : Mappings}
    (input : CallInput i call unknown) (input' : CallInput i call hidden) (names : ∀ x ∈ unknown.val, Canonical (Alias.Spelling x)) (names' : ∀ x ∈ hidden.val, Canonical (Alias.Spelling x))
    {pin reply} (run : PublicCall i caller revision call unknown = .ok (.served pin reply)) {pin' reply'} (run' : PublicCall i caller revision call hidden = .ok (.served pin' reply'))
    (same : Unseen pin.server.store.catalog call unknown hidden)
    (look : Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val (some m)) (declared : m.disposition = .Requirements)
    (shielded : ∀ plan, Bound pin.server.store.catalog m call unknown (some plan) → ∃ k c ps, Shielded pin.server pin.authority m plan k c ∧ c.address = .Missing ps)
    {observations out rest observations' out' rest'} (rep : HistoryRepresentation observations) (rep' : HistoryRepresentation observations')
    (told : ObservationCalls observations reply out rest) (told' : ObservationCalls observations' reply' out' rest') (over : Over out) (over' : Over out') :
    Faulty out ∨ Faulty out' ∨ Alike out out' ∨
      ∃ plan, Bound pin.server.store.catalog m call hidden (some plan) ∧ ∀ x ∈ plan.operation.val, Granted pin.server pin.authority m observations' x := by
  cases one_pin run run'
  obtain ⟨known, answer, consumed⟩ := answered_by inputs input run rep told
  obtain ⟨_, answer', consumed'⟩ := answered_by inputs input' run' rep' told'
  obtain ⟨described, pinned⟩ := pinned_by inputs input run
  obtain ⟨_, _, consumed⟩ := consumed_used consumed
  obtain ⟨used', split, consumed'⟩ := consumed_used consumed'
  refine (hidden_answer described (fun m mm a at_ creates => have ⟨shape, typed⟩ := SchemaRules.catalog_creates known m mm; ⟨(shape a at_ creates).1, typed a at_ creates⟩) (fun _ mm _ _ => bound_marked known mm) ⟨input.targets, names⟩ ⟨input'.targets, names'⟩
    same answer answer' look declared pinned shielded consumed consumed' over over').imp id (·.imp id (·.imp id ?_))
  rintro ⟨plan, binds, all⟩
  exact ⟨plan, binds, fun x mx => (all x mx).more fun e me => by rw [split]; exact List.mem_append_left _ me⟩

/-- A host that lists a hidden alias as missing says the same of every name, except for where it leads. -/
theorem swapped_unseen {cat : descriptor.Catalog} {call : request.Call} {unknown hidden : Mappings} (swap : AliasViews.Swapped unknown.val hidden.val) (own : AliasViews.AsWritten hidden.val) :
    Unseen cat call unknown hidden := fun _ _ _ _ _ =>
  ⟨fun _ _ _ => AliasViews.swapped_unshown swap own _, fun _ _ _ _ _ _ _ _ => AliasViews.swapped_unshown swap own _⟩

#print axioms hidden_call
#print axioms swapped_unseen
end AuthzProof.Released
