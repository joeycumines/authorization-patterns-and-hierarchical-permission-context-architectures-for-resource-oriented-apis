module
public import AuthzProof.AdviceDelivered
public import AuthzProof.Prepare

/-! §§1.4, 4.3, 4.4. **What the client was told is what the server does.** A client verdict
    says what some rules decide. Here the server screens and schedules the same checks
    under those rules: a check the client was allowed raises no refusal and leaves no work,
    and one it was refused ends the call before any read. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.AdviceEnforced
open Advice AdviceTruth ContextLaws ContextWire ClientExpand Hierarchy Grants
open PlanNames (leading)

variable {rules : List policy.Rule} {key : Str}

/-! ## One name -/

theorem allow_established {n} (v : CellVerdict rules key n .Allow) : Decision.Established rules key n := by
  obtain ⟨⟨r, m, hit, permit, plain, safe⟩, none_⟩ := v
  exact ⟨⟨r, m, ⟨hit, permit⟩, plain, safe⟩, fun ⟨f, mf, hit, forbid⟩ => none_ ⟨f, mf, hit, forbid⟩⟩

theorem deny_refused {n} (v : CellVerdict rules key n .Deny) (errors : policy.ErrorPolicy) : Decision.Refused rules key n errors := by
  rcases v with ⟨f, mf, hit, forbid, ⟨plain, safe⟩, _⟩ | none_
  · exact .inr ⟨f, mf, ⟨hit, forbid⟩, plain, .inl safe⟩
  · exact .inl fun ⟨r, m, hit, permit⟩ => none_ ⟨r, m, hit, permit⟩

/-! ## Every name a wildcard stands for -/

/-- Any bounded path is some name's. -/
theorem path_name {x : Hierarchy.Path} (small : BoundedPath x) : ∃ n : name.Name, Region.namePath n = x := by
  have few : ∀ s ∈ x, s.length < UScalarTy.Usize.size := fun s m => by
    have : s.length ≤ PathBytes x := part_le m
    exact Nat.lt_of_le_of_lt (Nat.le_trans this small.2) (by decide)
  let segs : List Str := x.pmap (fun s h => ⟨⟨s, h⟩⟩) few
  refine ⟨⟨⟨Vec.new _⟩, ⟨segs, by simp only [segs, List.length_pmap]; exact Nat.lt_of_le_of_lt small.1 (by decide)⟩⟩, ?_⟩
  change (x.pmap _ few).map NameFields.octets = x
  rw [List.map_pmap]; exact (List.pmap_eq_map ..).trans (List.map_id _)

/-- A wildcard no longer than a name can be stands for some name. -/
theorem shown_stands {q : domain.Pattern} (h : PlanNames.Shown q) (few : q.atoms.val.length ≤ 256) (some_ : q.atoms.val ≠ []) : ∃ n, Stands q n := by
  obtain ⟨segs, each, small⟩ := h
  have len := each.length_eq
  have nonempty : segs ≠ [] := by rintro rfl; exact some_ (List.eq_nil_of_length_eq_zero len)
  have own : ∀ s ∈ segs, Segment s.bytes.val ∧ Utf8Valid s.bytes.val := fun s ms => by
    obtain ⟨_, _, one⟩ := ProjectionServer.behind each s ms; exact one.2
  have fits : segs.length < UScalarTy.Usize.size := by rw [← len]; exact Nat.lt_of_le_of_lt few (by decide)
  let joined := PlanNames.join_exact ⟨segs, fits⟩ (Nat.lt_of_le_of_lt small (by decide)) fun s ms => (own s ms).2
  obtain ⟨path, _, spelled, text⟩ := joined
  have size := PlanNames.spelling_weight segs
  rw [ite_eq_right nonempty] at size
  refine ⟨⟨path, ⟨segs, fits⟩⟩, .inr ⟨path.bytes.val, ?_, text, nonempty, len ▸ few, fun s ms => (own s ms).1, rfl, spelled⟩, ?_⟩
  · rw [spelled]; change (spelling segs).length ≤ _; omega
  · refine ⟨by simpa [Region.namePath] using len, fun i hi hj => ?_⟩
    have := (List.forall₂_iff_get.mp each).2 i hi (by omega)
    simpa [Region.namePath] using this.1

theorem leading_literal {atoms : List domain.Atom} {i} (h : i < (leading atoms).length) (hi : i < atoms.length) : ∃ v, atoms[i] = .Literal v := by
  induction atoms generalizing i with
  | nil => cases hi
  | cons a atoms ih =>
    cases a with
    | Id _ => simp [leading] at h
    | Literal w =>
      cases i with
      | zero => exact ⟨w, rfl⟩
      | succ i => exact ih (by simpa [leading] using h) (by simpa using hi)

/-- A scope above some name of the wildcard is one the wildcard reaches. -/
theorem scope_reaches {q : domain.Pattern} {scope n : name.Name} (real : Realizes q (Region.namePath n)) (small : BoundedPath (Region.namePath n))
    (above : Covers scope n) : Reaches q scope :=
  ((reaches_with_valid_ids_iff_realizes q scope).mpr ⟨_, real, name_path_mono.mp above, small⟩).1

theorem throughout_universal {q : domain.Pattern} {bs} (canon : ∀ r ∈ rules, Canonical r.scope) (h : Throughout ⟨rules, bs⟩ key q)
    (some_ : ∃ n, Stands q n) : Enforcement.Universal rules key q := by
  obtain ⟨all, ⟨f, short, ⟨⟨r, m, ⟨above, selects⟩, permit, plain, safe⟩, _⟩⟩, _⟩ := h.2 some_
  obtain ⟨n, stands⟩ := some_
  have under := above.trans (short.trans (leading_under stands.2))
  refine ⟨⟨r, m, selects, permit, safe, plain, scope_reaches stands.2 (ProjectionMeaning.path_bounded stands.1) under, fun i hs hi => ?_⟩, ?_⟩
  · exact leading_literal (Nat.lt_of_lt_of_le hs (above.trans short).length_le) hi
  · rintro b mb ⟨selects, forbid, reaches⟩
    obtain ⟨x, real, below, small⟩ := (reaches_iff_realizes q b.scope (ProjectionClaims.canonical_ids (canon b mb) q)).mp reaches
    obtain ⟨n, rfl⟩ := path_name small
    exact (all n real small).2 ⟨b, mb, ⟨name_path_mono.mpr below, selects⟩, forbid⟩

/-- A scope fixed throughout the wildcard is above each of its names. -/
theorem covered_above {q : domain.Pattern} {scope n : name.Name} (h : CoveredBy q scope) (real : Realizes q (Region.namePath n)) : Covers scope n := by
  obtain ⟨⟨_, _, ⟨le, same⟩, _⟩, fixed⟩ := h
  have len : q.atoms.val.length = n.segments.val.length := by simpa [Region.namePath] using real.1
  refine List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp; omega) fun i hs hn => ?_)
  have hq : i < q.atoms.val.length := by omega
  obtain ⟨v, lit⟩ := fixed i hs hq
  have at_ := real.2 i hq (by simp [Region.namePath]; omega)
  rw [lit] at at_
  have bytes : v.bytes.val = (n.segments.val[i]'(by omega)).bytes.val := by simpa [Describes, Region.namePath, NameFields.octets] using at_
  rw [← same i hs hq v lit, List.getElem_take]
  exact ContextWire.string_ext bytes

theorem deny_partial {q : domain.Pattern} {n} (real : Realizes q (Region.namePath n)) (small : BoundedPath (Region.namePath n))
    (v : CellVerdict rules key n .Deny) : ¬ Enforcement.Universal rules key q := by
  rintro ⟨⟨r, m, selects, permit, _, _, over⟩, clear⟩
  rcases v with ⟨f, mf, ⟨above, sel⟩, forbid, _⟩ | none_
  · exact clear f mf ⟨sel, forbid, scope_reaches real small above⟩
  · exact none_ ⟨r, m, ⟨covered_above over real, selects⟩, permit⟩

/-! ## One check -/

theorem direct_uniform {m c q} (h : Direct m c) (a : c.address = .Wildcard q) :
    ¬ Enforcement.SearchCheck m c ∧ ¬ Enforcement.ResourceTarget c.target := by
  refine ⟨fun ⟨filter, ⟨r, first, _, same⟩, _⟩ => h.wildcard q a (.inl ⟨filter, r, ?_, same⟩), fun ⟨f, t⟩ => h.wildcard q a (.inr ⟨f, t⟩)⟩
  rw [← List.head?_eq_getElem?]; exact first

/-- What the client's ALLOW establishes about one check, under these rules and this credential. A
    name the server resolved to nothing leaves ranges, none of them empty, and cannot be the
    parent of a filtered search, which is refused outright. -/
structure Cleared (rules : List policy.Rule) (bs : Slice policy.document.Boundary) (credential : policy.Ceiling) (m : descriptor.Method) (c : request.Check) : Prop where
  granted : Granted ⟨rules, bs⟩ c
  direct : Direct m c
  some_ : ∀ q, c.address = .Wildcard q → ∃ n, Stands q n
  ranges : ∀ qs, c.address = .Missing qs → m.item_filter = none ∧ qs.val ≠ [] ∧ ∀ q ∈ qs.val, ∃ n, Stands q n
  within : Selectors.Permits credential c.permission

/-- A cleared check leaves nothing to ask the policy, and is refused only where its name resolved to nothing. -/
theorem cleared_preview {m c bs credential} (errors : policy.ErrorPolicy) (canon : ∀ r ∈ rules, Canonical r.scope) (ok : Cleared rules bs credential m c) :
    Enforcement.MethodPreview m c rules errors .Allowed ∨ (∃ qs, c.address = .Missing qs) ∧ Enforcement.MethodPreview m c rules errors .Refuse := by
  have g := ok.granted
  unfold Granted at g
  unfold Enforcement.MethodPreview
  cases a : c.address with
  | Unbound | Unknown => rw [a] at g; exact g.elim
  | Missing ps => exact .inr ⟨⟨ps, rfl⟩, rfl⟩
  | Concrete n => rw [a] at g; exact .inl (allow_established g)
  | Wildcard q => rw [a] at g; exact .inl ⟨(direct_uniform ok.direct a).1, (direct_uniform ok.direct a).2, throughout_universal canon g (ok.some_ q a)⟩

/-- A range the rules allow throughout is not one they deny throughout. -/
theorem held_open {bs key} {q : domain.Pattern} (canon : ∀ r ∈ rules, Canonical r.scope) (h : Throughout ⟨rules, bs⟩ key q) (some_ : ∃ n, Stands q n) (errors : policy.ErrorPolicy) :
    Enforcement.RangeHeld rules bs key q ∧ ¬ Enforcement.RangeDenied rules bs key q errors := by
  have all := throughout_universal canon h some_
  refine ⟨⟨all, (h.2 some_).2.2⟩, ?_⟩
  have calm : ∀ r ∈ rules, ¬ Enforcement.Settles key q errors r := by
    rintro r m ⟨selects, forbid, _, _, over⟩
    obtain ⟨n, stands⟩ := some_
    exact all.2 r m ⟨selects, forbid, scope_reaches stands.2 (ProjectionMeaning.path_bounded stands.1) (covered_above over stands.2)⟩
  obtain ⟨r, m, selects, permit, _, _, reaches, _⟩ := all.1
  rintro (⟨f, mf, _, bad⟩ | ⟨_, ⟨f, mf, bad⟩ | none_⟩)
  · exact calm f mf bad
  · exact calm f mf bad
  · exact none_ r m ⟨permit, selects, reaches⟩

theorem preview_one {m c errors v w} (a : Enforcement.MethodPreview m c rules errors v) (b : Enforcement.MethodPreview m c rules errors w)
    (size : rules.length < UScalarTy.Usize.size) : v = w := by
  obtain ⟨x, _, _, rfl, only⟩ := Enforcement.method_check_preview m c ⟨rules, size⟩ errors
  exact ((only v).mp a).trans ((only w).mp b).symm

/-- What this server decides this caller's calls from. -/
def Of (s : server.Server) (a : server.Authority) : ClientTruth.Basis := ⟨a.rules.val, Enforcement.Boundaries s⟩

/-- A check these rules, boundaries and credential clear. -/
abbrev Clears (s : server.Server) (m : descriptor.Method) (a : server.Authority) (c : request.Check) : Prop :=
  Cleared a.rules.val (Enforcement.Boundaries s) a.credential m c

/-- **A check the client was allowed passes the server's screen.** -/
theorem granted_open {s : server.Server} {m : descriptor.Method} {a : server.Authority} {c item} (canon : ∀ r ∈ a.rules.val, Canonical r.scope)
    (ok : Clears s m a c) : ¬ Enforcement.CheckBlocked s m a item c := by
  have view := cleared_preview s.errors canon ok
  have only {v} (plain : ∀ qs, c.address ≠ .Missing qs) (h : Enforcement.MethodPreview m c a.rules.val s.errors v) : v = .Allowed :=
    preview_one h (view.resolve_right fun ⟨⟨qs, e⟩, _⟩ => plain qs e) a.rules.bound
  have g := ok.granted
  rintro (no | blocked)
  · exact no ok.within
  unfold Enforcement.AddressBlocked at blocked
  unfold Granted at g
  cases at_ : c.address with
  | Unbound | Unknown => rw [at_] at g; exact g
  | Missing ps =>
    simp only [at_] at blocked g
    obtain ⟨plain, ne, each⟩ := ok.ranges ps at_
    refine blocked.elim (fun no => no plain) fun no => no ⟨?_, .inl ⟨ne, fun q mq => (held_open canon (g q mq) (each q mq) s.errors).1⟩⟩
    rintro ⟨_, denied⟩
    obtain ⟨q, mq⟩ := List.exists_mem_of_ne_nil _ ne
    exact (held_open canon (g q mq) (each q mq) s.errors).2 (denied q mq)
  | Concrete n =>
    simp only [at_] at blocked
    rcases blocked with h | ⟨h, _⟩ <;> cases only (fun qs e => by rw [at_] at e; cases e) h
  | Wildcard q =>
    simp only [at_] at blocked
    rcases blocked with ⟨res, _⟩ | h | h
    · exact (direct_uniform ok.direct at_).2 res
    · unfold Enforcement.Withheld at h; rw [at_] at h g
      exact (g.2 (ok.some_ q at_)).2.2 h.2.2
    · cases only (fun qs e => by rw [at_] at e; cases e) h

/-- **A check the client was refused is one the server's screen refuses.** -/
theorem refused_blocked {s : server.Server} {m : descriptor.Method} {a : server.Authority} {c item}
    (r : AdviceTruth.Refused (Of s a) c) (direct : Direct m c) : Enforcement.CheckBlocked s m a item c := by
  refine .inr ?_
  unfold AdviceTruth.Refused at r
  unfold Enforcement.AddressBlocked
  cases at_ : c.address with
  | Unbound | Unknown | Missing _ => rw [at_] at r; exact r.elim
  | Concrete n =>
    rw [at_] at r
    refine .inl ?_
    unfold Enforcement.MethodPreview; rw [at_]
    exact deny_refused r s.errors
  | Wildcard q =>
    rw [at_] at r
    obtain ⟨n, real, small, v⟩ := r
    refine .inr (.inr ?_)
    unfold Enforcement.MethodPreview; rw [at_]
    exact .inr ⟨(direct_uniform direct at_).1, (direct_uniform direct at_).2, deny_partial real small v⟩

/-! ## The checks of a call -/

/-- When no check is left open, scheduling them adds no work. -/
theorem nothing_scheduled {s : server.Server} {a : server.Authority} {m : descriptor.Method} {cs : Enforcement.Checks} {item p out}
    (all : ∀ c ∈ cs.val, ¬ Enforcement.MethodPreview m c a.rules.val p.errors .Pending) (h : Enforcement.Scheduled s a m cs item p out) :
    out = (.Ok (), p) := by
  unfold Enforcement.Scheduled at h
  have still {i c t} (mc : c ∈ cs.val) (one : Enforcement.ScheduleOne s a m cs item i c p t) : t = (.Ok (), p) := by
    rcases one with ⟨pending, _⟩ | ⟨_, rfl⟩
    · exact (all c mc pending).elim
    · rfl
  have walk : ∀ (xs : List request.Check) n, (∀ c ∈ xs, c ∈ cs.val) →
      Enforcement.Walk (Enforcement.ScheduleOne s a m cs item) n xs p out → out = (.Ok (), p) := by
    intro xs
    induction xs with
    | nil => intro n _ h; cases h; rfl
    | cons c xs ih =>
      intro n sub h
      cases h with
      | more _ one rest => cases still (sub c List.mem_cons_self) one; exact ih _ (fun c m => sub c (List.mem_cons_of_mem _ m)) rest
      | stop _ one => cases still (sub c List.mem_cons_self) one
  exact walk cs.val 0 (fun _ m => m) h

theorem cleared_settled {s : server.Server} {a : server.Authority} {m : descriptor.Method} {c} (errors : policy.ErrorPolicy) (canon : ∀ r ∈ a.rules.val, Canonical r.scope)
    (ok : Clears s m a c) : ¬ Enforcement.MethodPreview m c a.rules.val errors .Pending := fun pending => by
  rcases cleared_preview errors canon ok with h | ⟨_, h⟩ <;> cases preview_one pending h a.rules.bound

/-- **An allowed call meets no policy refusal and leaves no policy work.** The server goes straight from
    the checks to the effects, exactly as if it had none to make. -/
theorem allowed_prepare {s : server.Server} {a : server.Authority} {m : descriptor.Method} {p : request.Plan} {out}
    (canon : ∀ r ∈ a.rules.val, Canonical r.scope) (some_ : Enforcement.IsBatch m p ∨ p.operation.val ≠ []) (all : ∀ c ∈ p.operation.val, Clears s m a c)
    (h : Enforcement.Prepare s a m p out) :
    ∃ k, Enforcement.Kind m p.operation k ∧ ∃ invalid : Bool, (invalid = true ↔ Enforcement.IsMalformed p) ∧
      ∃ allow : Bool, (allow = true ↔ Enforcement.Idempotent m p) ∧
        (Enforcement.Outer s a k invalid allow).tasks.val = [] ∧
        Enforcement.AfterOuter s a m p (Enforcement.Outer s a k invalid allow) out := by
  obtain ⟨k, kind, invalid, bad, allow, idem, ⟨⟨alone, none_⟩, _⟩ | ⟨_, refusal, screened, rest⟩⟩ := h
  · exact (some_.elim alone fun some_ => some_ none_).elim
  refine ⟨k, kind, invalid, bad, allow, idem, rfl, ?_⟩
  cases refusal with
  | some e =>
    obtain ⟨c, first, _⟩ := screened
    exact (granted_open canon (all c first.mem) first.1).elim
  | none =>
    obtain ⟨q, scheduled, next⟩ := rest
    cases nothing_scheduled (fun c mc => cleared_settled _ canon (all c mc)) scheduled
    exact next

/-- **A refused call is refused.** Before any read, with the status of the first check that fails. -/
theorem refused_prepare {s : server.Server} {a : server.Authority} {m : descriptor.Method} {p : request.Plan} {out c}
    (mc : c ∈ p.operation.val) (blocked : Enforcement.CheckBlocked s m a false c) (h : Enforcement.Prepare s a m p out) :
    ∃ status, out = .Err status ∧ ∃ first, Scan.First (Enforcement.CheckBlocked s m a false) p.operation.val first ∧
      Denial.ForCheck (Grants.Domain s) first status := by
  obtain ⟨_, _, _, _, _, _, ⟨⟨_, none_⟩, _⟩ | ⟨_, refusal, screened, rest⟩⟩ := h
  · rw [none_] at mc; exact absurd mc List.not_mem_nil
  cases refusal with
  | some e => exact ⟨e, rest, screened⟩
  | none => exact (screened c mc blocked).elim

#print axioms allowed_prepare
#print axioms refused_prepare
end AuthzProof.AdviceEnforced
