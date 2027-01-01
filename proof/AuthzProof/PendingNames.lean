module
public import AuthzProof.PendingDemand
public import AuthzProof.NameBytes

/-! §4.3. Before any row is fetched, a handler learns which registered facts
    rows of the current obligation may need. The list is exact, holds no name
    twice, and leaves out nothing that a row can later ask for. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
namespace AuthzProof.Enforcement
open Gives Grants
open server.point (Demand)
open core.slice.iter (Iter)

/-- The registered facts of the rules picked out, each once. -/
structure Lists (p : Pending) (picks : policy.Rule → Prop) (out : List Str) : Prop where
  once : out.Nodup
  names : ∀ x, x ∈ out ↔ x ∈ p.predicates.val ∧ ∃ r ∈ p.rules.val, picks r ∧ r.predicate = some x

theorem Lists.none (p : Pending) : Lists p (fun _ => False) [] := ⟨by simp, by simp⟩

theorem Lists.same {p a b out} (h : Lists p a out) (eq : ∀ r, a r ↔ b r) : Lists p b out := by
  have : a = b := funext fun r => propext (eq r)
  exact this ▸ h

/-- What each collector does with a rule that applies. -/
private def keep (v : Vec Str) (r : policy.Rule) (iter : Iter policy.Rule) (out : Vec Str) :
    Result (ControlFlow (Iter policy.Rule × Vec Str) (Vec Str)) :=
  match r.predicate with
  | none => Result.ok (.cont (iter, out))
  | some x => do
    let b ← core.slice.Slice.contains alloc.string.PartialEqString (Vec.deref v) x
    if b then do
      let c ← core.slice.Slice.contains alloc.string.PartialEqString (Vec.deref out) x
      if c then Result.ok (.cont (iter, out)) else do
        let s ← alloc.string.String.clone x
        let next ← Vec.push out s
        Result.ok (.cont (iter, next))
    else Result.ok (.cont (iter, out))

private theorem gather (p : Pending) (body : Iter policy.Rule → Vec Str → Result (ControlFlow (Iter policy.Rule × Vec Str) (Vec Str)))
    (picks : policy.Rule → Prop) (stop : ∀ out, body ⟨[]⟩ out = .ok (.done out))
    (step : ∀ r xs out, (picks r ∧ body ⟨r :: xs⟩ out = keep p.predicates r ⟨xs⟩ out) ∨ (¬ picks r ∧ body ⟨r :: xs⟩ out = .ok (.cont (⟨xs⟩, out))))
    {before} (out : Vec Str) (h : Lists p before out.val) :
    ∃ w, loop (fun x : Iter policy.Rule × Vec Str => body x.1 x.2) (⟨p.rules.val⟩, out) = .ok w ∧ Lists p (fun r => before r ∨ picks r) w.val := by
  have scan : ∀ (xs : List policy.Rule) (out : Vec Str), out.val.Nodup → (∀ x ∈ out.val, x ∈ p.predicates.val) →
      ∃ w, loop (fun x : Iter policy.Rule × Vec Str => body x.1 x.2) (⟨xs⟩, out) = .ok w ∧ w.val.Nodup ∧
        ∀ x, x ∈ w.val ↔ x ∈ out.val ∨ (x ∈ p.predicates.val ∧ ∃ r ∈ xs, picks r ∧ r.predicate = some x) := by
    intro xs
    induction xs with
    | nil => intro out once _; exact ⟨out, SchemaRules.iterate_done (stop out), once, by simp⟩
    | cons r xs ih =>
      intro out once known_
      have pass (go : body ⟨r :: xs⟩ out = .ok (.cont (⟨xs⟩, out)))
          (adds : ∀ x, x ∈ p.predicates.val → picks r → r.predicate = some x → x ∈ out.val) :
          ∃ w, loop (fun x : Iter policy.Rule × Vec Str => body x.1 x.2) (⟨r :: xs⟩, out) = .ok w ∧ w.val.Nodup ∧
            ∀ x, x ∈ w.val ↔ x ∈ out.val ∨ (x ∈ p.predicates.val ∧ ∃ r' ∈ r :: xs, picks r' ∧ r'.predicate = some x) := by
        obtain ⟨w, run, nd, names⟩ := ih out once known_
        refine ⟨w, (SchemaRules.iterate_step go).trans run, nd, fun x => (names x).trans ⟨?_, ?_⟩⟩
        · rintro (h | ⟨reg, r', m, h⟩)
          · exact .inl h
          · exact .inr ⟨reg, r', List.mem_cons_of_mem _ m, h⟩
        · rintro (h | ⟨reg, r', m, h⟩)
          · exact .inl h
          rcases List.mem_cons.mp m with rfl | m
          · exact .inl (adds x reg h.1 h.2)
          · exact .inr ⟨reg, r', m, h⟩
      rcases step r xs out with ⟨yes, go⟩ | ⟨no_, go⟩
      case inr => exact pass go fun _ _ y _ => (no_ y).elim
      unfold keep at go
      cases e : r.predicate with
      | none => rw [e] at go; exact pass go fun _ _ _ h => by rw [e] at h; cases h
      | some x =>
        rw [e] at go
        simp only [containsString, Vec.deref_eq, bind_ok, textClone] at go
        by_cases reg : x ∈ p.predicates.val
        case neg =>
          refine pass (by simpa [reg] using go) fun y ry _ h => ?_
          rw [e] at h; cases h; exact (reg ry).elim
        by_cases old : x ∈ out.val
        · refine pass (by simpa [reg, old] using go) fun y _ _ h => ?_
          rw [e] at h; cases h; exact old
        have nd' : (out.val ++ [x]).Nodup := List.nodup_append.mpr ⟨once, by simp, fun a ha b hb same => old (by
          cases List.mem_singleton.mp hb; exact same ▸ ha)⟩
        have sub : ∀ y ∈ out.val ++ [x], y ∈ p.predicates.val := fun y m => by
          rcases List.mem_append.mp m with m | m
          · exact known_ y m
          · cases List.mem_singleton.mp m; exact reg
        have fits : out.val.length + 1 < UScalarTy.Usize.size := by
          have := List.Nodup.length_le_of_subset nd' sub
          have := p.predicates.bound
          simp only [List.length_append, List.length_singleton] at *
          omega
        have push := Vec.push_of_lt out x fits
        obtain ⟨w, run, nd, names⟩ := ih ⟨out.val ++ [x], by simpa using fits⟩ nd' sub
        refine ⟨w, (SchemaRules.iterate_step (go.trans (by simp [reg, old, push]))).trans run, nd, fun y => (names y).trans ⟨?_, ?_⟩⟩
        · rintro (h | ⟨ry, r', m, h⟩)
          · rcases List.mem_append.mp h with h | h
            · exact .inl h
            · cases List.mem_singleton.mp h; exact .inr ⟨reg, r, List.mem_cons_self, yes, e⟩
          · exact .inr ⟨ry, r', List.mem_cons_of_mem _ m, h⟩
        · rintro (h | ⟨ry, r', m, h⟩)
          · exact .inl (List.mem_append_left _ h)
          rcases List.mem_cons.mp m with rfl | m
          · have := e.symm.trans h.2; cases this; exact .inl (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          · exact .inr ⟨ry, r', m, h⟩
  obtain ⟨w, run, nd, names⟩ := scan p.rules.val out h.once fun x m => ((h.names x).mp m).1
  refine ⟨w, run, nd, fun x => ?_⟩
  rw [names, h.names]
  constructor
  · rintro (⟨reg, r, m, b, e⟩ | ⟨reg, r, m, b, e⟩)
    · exact ⟨reg, r, m, .inl b, e⟩
    · exact ⟨reg, r, m, .inr b, e⟩
  · rintro ⟨reg, r, m, b | b, e⟩
    · exact .inl ⟨reg, r, m, b, e⟩
    · exact .inr ⟨reg, r, m, b, e⟩

/-- One lies at or above the other. -/
def Touches (scope parent : name.Name) : Prop := Covers scope parent ∨ Covers parent scope

theorem touches (scope parent : name.Name) : Tests (scope_touches_parent scope parent) (Touches scope parent) := by
  obtain ⟨a, ra, la⟩ := prefixTest scope parent
  obtain ⟨b, rb, lb⟩ := prefixTest parent scope
  unfold scope_touches_parent Touches
  rw [← la, ← lb]
  cases a
  · exact ⟨b, by simp [ra, rb], by simp⟩
  · exact ⟨true, by simp [ra], by simp⟩

def TouchesAny (parents : Option (Vec name.Name)) (scope : name.Name) : Prop :=
  ∀ ps, parents = some ps → ∃ parent ∈ ps.val, Touches scope parent

theorem touches_any (parents : Option (Vec name.Name)) (scope : name.Name) : Tests (scope_touches_parents parents scope) (TouchesAny parents scope) := by
  cases parents with
  | none => exact ⟨true, rfl, by simp [TouchesAny]⟩
  | some ps =>
    have := Scan.any (scope_touches_parents_loop.body scope) (Touches scope) rfl (fun q _ => Tests.step (touches scope q)) ps.val
    exact Tests.same this (by simp [TouchesAny])

theorem reach_any (ps : Slice domain.Pattern) (scope : name.Name) : Tests (patterns_reach ps scope) (∃ q ∈ ps.val, Hierarchy.Reaches q scope) :=
  Scan.any (patterns_reach_loop.body scope) (Hierarchy.Reaches · scope) rfl (fun q _ => Tests.step (Hierarchy.pattern_reaches q scope)) ps.val

/-- A row chosen here could lie at or below the scope. -/
def Meets (ps : List domain.Pattern) (parent : name.Name) (id : Str) (scope : name.Name) : Prop :=
  Touches scope parent ∧ ∃ q ∈ ps, Hierarchy.Reaches q scope ∧ (scope.segments.val.length < q.atoms.val.length ∨ ChosenID id scope)

theorem meets (ps : Slice domain.Pattern) (parent : name.Name) (id : Str) (scope : name.Name) :
    Tests (destination_scope_reaches ps parent id scope) (Meets ps.val parent id scope) := by
  obtain ⟨a, ra, la⟩ := touches scope parent
  have any := Scan.any (destination_scope_reaches_loop.body id scope)
    (fun q => Hierarchy.Reaches q scope ∧ (scope.segments.val.length < q.atoms.val.length ∨ ChosenID id scope)) rfl (fun q xs => by
      obtain ⟨b, rb, lb⟩ := Hierarchy.pattern_reaches q scope
      obtain ⟨c, rc, lc⟩ := matches_id_exact id scope
      have short : (Slice.len scope.segments < Vec.len q.atoms) ↔ scope.segments.val.length < q.atoms.val.length := by
        change (Slice.len scope.segments).val < (Vec.len q.atoms).val ↔ _
        rw [Slice.len_val, Vec.len_val]
      rw [← lb, ← lc, ← short]
      by_cases s : Slice.len scope.segments < Vec.len q.atoms <;> cases b <;> cases c <;>
        simp [destination_scope_reaches_loop.body, rb, rc, s, nameSegments]) ps.val
  unfold destination_scope_reaches Meets
  rw [← la, ra, bind_ok]
  cases a with
  | false => exact ⟨false, rfl, by simp⟩
  | true => exact Tests.same any (by simp)

private theorem picks (r : policy.Rule) (k : Str) : policy.Rule.selects r k = .ok (decide (k ∈ r.keys.val)) := Decision.ruleLaws.selects r k

private theorem by_pattern (p : Pending) (key : Str) (c : domain.Pattern) :
    ∃ w, collect_pattern_predicates p key c (Vec.new Str) = .ok w ∧ Lists p (fun r => key ∈ r.keys.val ∧ Hierarchy.Reaches c r.scope) w.val := by
  obtain ⟨w, run, l⟩ := gather p (collect_pattern_predicates_loop.body p.predicates key c) (fun r => key ∈ r.keys.val ∧ Hierarchy.Reaches c r.scope)
    (fun _ => rfl) (fun r xs out => by
      obtain ⟨b, rb, lb⟩ := Hierarchy.pattern_reaches c r.scope
      rw [← lb]
      by_cases k : key ∈ r.keys.val <;> cases b <;>
        simp [collect_pattern_predicates_loop.body, picks, k, rb, alloc.string.String.deref, alloc.string.String.as_str, keep] <;>
        cases r.predicate <;> rfl) (Vec.new Str) (Lists.none p)
  exact ⟨w, run, l.same fun r => by simp⟩

private theorem by_item (p : Pending) (key : Str) (ps : Slice domain.Pattern) :
    ∃ w, collect_items_predicates p key ps (Vec.new Str) = .ok w ∧
      Lists p (fun r => key ∈ r.keys.val ∧ TouchesAny p.parents r.scope ∧ ∃ q ∈ ps.val, Hierarchy.Reaches q r.scope) w.val := by
  obtain ⟨w, run, l⟩ := gather p (collect_items_predicates_loop.body p.predicates p.parents key ps)
    (fun r => key ∈ r.keys.val ∧ TouchesAny p.parents r.scope ∧ ∃ q ∈ ps.val, Hierarchy.Reaches q r.scope)
    (fun _ => rfl) (fun r xs out => by
      obtain ⟨b, rb, lb⟩ := reach_any ps r.scope
      obtain ⟨c, rc, lc⟩ := touches_any p.parents r.scope
      rw [← lb, ← lc]
      by_cases k : key ∈ r.keys.val <;> cases b <;> cases c <;>
        simp [collect_items_predicates_loop.body, picks, k, rb, rc, alloc.string.String.deref, alloc.string.String.as_str, keep] <;>
        cases r.predicate <;> rfl) (Vec.new Str) (Lists.none p)
  exact ⟨w, run, l.same fun r => by simp⟩

private theorem by_key (p : Pending) (key : Str) (parent : name.Name) (id : Str) (ps : Slice domain.Pattern) {before} (out : Vec Str) (h : Lists p before out.val) :
    ∃ w, collect_destination_key_predicates p key parent id ps out = .ok w ∧
      Lists p (fun r => before r ∨ key ∈ r.keys.val ∧ Meets ps.val parent id r.scope) w.val :=
  gather p (collect_destination_key_predicates_loop.body p.predicates key parent id ps) (fun r => key ∈ r.keys.val ∧ Meets ps.val parent id r.scope)
    (fun _ => rfl) (fun r xs out => by
      obtain ⟨b, rb, lb⟩ := meets ps parent id r.scope
      rw [← lb]
      by_cases k : key ∈ r.keys.val <;> cases b <;>
        simp [collect_destination_key_predicates_loop.body, picks, k, rb, alloc.string.String.deref, alloc.string.String.as_str, keep] <;>
        cases r.predicate <;> rfl) out h

/-- The part of a read settled before the row is known. -/
def Above (p : Pending) (parent : name.Name) (req : Str × descriptor.Target) : Prop :=
  match req.2 with
  | .Resource _ => True
  | .Root => Decision.Established p.rules.val req.1 ResumeRoot
  | .Parent _ | .ParentOf _ => Decision.Established p.rules.val req.1 parent

def OnRow (req : Str × descriptor.Target) : Prop := ∃ f, req.2 = .Resource f

private theorem static_step (p : Pending) (parent : name.Name) (req : Str × descriptor.Target) :
    (Above p parent req ∧ ¬ OnRow req ∧ ∀ rest b, destination_read_static_loop.body p parent ⟨req :: rest⟩ b = .ok (.cont (⟨rest⟩, b))) ∨
    (Above p parent req ∧ OnRow req ∧ ∀ rest b, destination_read_static_loop.body p parent ⟨req :: rest⟩ b = .ok (.cont (⟨rest⟩, true))) ∨
    (¬ Above p parent req ∧ ∀ rest b, destination_read_static_loop.body p parent ⟨req :: rest⟩ b = .ok (.done .Refused)) := by
  obtain ⟨key, target⟩ := req
  obtain ⟨r, rc, _, rs, _⟩ := Decision.screening p.rules key ResumeRoot p.errors
  obtain ⟨q, qc, _, qs, _⟩ := Decision.screening p.rules key parent p.errors
  unfold Above OnRow
  cases target with
  | Resource f => exact .inr (.inl ⟨trivial, ⟨f, rfl⟩, fun _ _ => rfl⟩)
  | Root =>
    dsimp only; rw [← rs]
    cases r <;> simp [destination_read_static_loop.body, nameRoot, rc, alloc.string.String.deref, alloc.string.String.as_str]
  | Parent _ | ParentOf _ =>
    dsimp only; rw [← qs]
    cases q <;> simp [destination_read_static_loop.body, qc, alloc.string.String.deref, alloc.string.String.as_str]

/-- No row is needed to know this read is served. -/
def ReadCertain (p : Pending) (parent : name.Name) (read : List (Str × descriptor.Target)) : Prop :=
  read ≠ [] ∧ ∀ req ∈ read, Above p parent req ∧ ¬ OnRow req

/-- Only the row can say whether this read is served. -/
def ReadWaits (p : Pending) (parent : name.Name) (read : List (Str × descriptor.Target)) : Prop :=
  (∀ req ∈ read, Above p parent req) ∧ ∃ req ∈ read, OnRow req

private theorem static_read (p : Pending) (parent : name.Name) (read : Slice (Str × descriptor.Target)) :
    ∃ v, destination_read_static p read parent = .ok v ∧ (v = .Allowed ↔ ReadCertain p parent read.val) ∧ (v = .Pending ↔ ReadWaits p parent read.val) := by
  have scan : ∀ (xs : List (Str × descriptor.Target)) (b : Bool), ∃ v,
      loop (fun x : Iter (Str × descriptor.Target) × Bool => destination_read_static_loop.body p parent x.1 x.2) (⟨xs⟩, b) = .ok v ∧
      (v = .Allowed ↔ b = false ∧ ∀ req ∈ xs, Above p parent req ∧ ¬ OnRow req) ∧
      (v = .Pending ↔ (∀ req ∈ xs, Above p parent req) ∧ (b = true ∨ ∃ req ∈ xs, OnRow req)) := by
    intro xs
    induction xs with
    | nil =>
      intro b
      cases b
      · exact ⟨.Allowed, SchemaRules.iterate_done rfl, by simp, by simp⟩
      · exact ⟨.Pending, SchemaRules.iterate_done rfl, by simp, by simp⟩
    | cons req xs ih =>
      intro b
      rcases static_step p parent req with ⟨sure, off, step⟩ | ⟨sure, on_, step⟩ | ⟨unsure, step⟩
      · obtain ⟨v, run, a, q⟩ := ih b
        exact ⟨v, (SchemaRules.iterate_step (step xs b)).trans run, a.trans (by simp [sure, off]), q.trans (by simp [sure, off])⟩
      · obtain ⟨v, run, a, q⟩ := ih true
        exact ⟨v, (SchemaRules.iterate_step (step xs b)).trans run, a.trans (by simp [on_]), q.trans (by simp [sure, on_])⟩
      · exact ⟨.Refused, SchemaRules.iterate_done (step xs b), by simp [unsure], by simp [unsure]⟩
  unfold destination_read_static ReadCertain ReadWaits
  cases e : read.val with
  | nil => exact ⟨.Refused, by simp [core.slice.Slice.is_empty, e], by simp, by simp⟩
  | cons x xs =>
    obtain ⟨v, run, a, q⟩ := scan read.val false
    rw [e] at a q
    refine ⟨v, ?_, a.trans (by simp), q.trans (by simp)⟩
    simp only [core.slice.Slice.is_empty, e, List.isEmpty_cons, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact run

private theorem by_read (p : Pending) (parent : name.Name) (id : Str) (ps : Slice domain.Pattern) (read : Slice (Str × descriptor.Target)) {before} (out : Vec Str) (h : Lists p before out.val) :
    ∃ w, collect_destination_read_predicates p read parent id ps out = .ok w ∧
      Lists p (fun r => before r ∨ (∃ k f, (k, .Resource f) ∈ read.val ∧ k ∈ r.keys.val) ∧ Meets ps.val parent id r.scope) w.val := by
  suffices scan : ∀ (xs : List (Str × descriptor.Target)) {before} (out : Vec Str), Lists p before out.val → ∃ w,
      loop (fun x : Iter (Str × descriptor.Target) × Vec Str => collect_destination_read_predicates_loop.body p parent id ps x.1 x.2) (⟨xs⟩, out) = .ok w ∧
      Lists p (fun r => before r ∨ (∃ k f, (k, .Resource f) ∈ xs ∧ k ∈ r.keys.val) ∧ Meets ps.val parent id r.scope) w.val from scan _ out h
  intro xs
  induction xs with
  | nil => intro _ out h; exact ⟨out, SchemaRules.iterate_done rfl, h.same fun r => by simp⟩
  | cons req xs ih =>
    intro before out h
    obtain ⟨key, target⟩ := req
    have skip (no_ : ∀ f, target ≠ .Resource f) (step : collect_destination_read_predicates_loop.body p parent id ps ⟨(key, target) :: xs⟩ out = .ok (.cont (⟨xs⟩, out))) : ∃ w,
        loop (fun x : Iter (Str × descriptor.Target) × Vec Str => collect_destination_read_predicates_loop.body p parent id ps x.1 x.2) (⟨(key, target) :: xs⟩, out) = .ok w ∧
        Lists p (fun r => before r ∨ (∃ k f, (k, .Resource f) ∈ (key, target) :: xs ∧ k ∈ r.keys.val) ∧ Meets ps.val parent id r.scope) w.val := by
      obtain ⟨w, run, l⟩ := ih out h
      refine ⟨w, (SchemaRules.iterate_step step).trans run, l.same fun r => or_congr_right (and_congr_left fun _ => exists_congr fun k => exists_congr fun f => and_congr_left fun _ => ?_)⟩
      simp only [List.mem_cons, Prod.mk.injEq]
      exact ⟨.inr, fun h => h.resolve_left fun e => no_ f e.2.symm⟩
    cases target with
    | Root => exact skip nofun rfl
    | Parent _ => exact skip nofun rfl
    | ParentOf _ => exact skip nofun rfl
    | Resource f =>
      obtain ⟨mid, add, lm⟩ := by_key p key parent id ps out h
      obtain ⟨w, run, l⟩ := ih mid lm
      have step : collect_destination_read_predicates_loop.body p parent id ps ⟨(key, .Resource f) :: xs⟩ out = .ok (.cont (⟨xs⟩, mid)) := by
        simp [collect_destination_read_predicates_loop.body, add]
      refine ⟨w, (SchemaRules.iterate_step step).trans run, l.same fun r => ?_⟩
      rw [or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (⟨k, m⟩ | ⟨⟨k, f', mem, k'⟩, m⟩)
        · exact ⟨⟨key, f, List.mem_cons_self, k⟩, m⟩
        · exact ⟨⟨k, f', List.mem_cons_of_mem _ mem, k'⟩, m⟩
      · rintro ⟨⟨k, f', mem, k'⟩, m⟩
        rcases List.mem_cons.mp mem with e | mem
        · cases e; exact .inl ⟨k', m⟩
        · exact .inr ⟨⟨k, f', mem, k'⟩, m⟩

/-- A rule that could bear on whether a chosen destination is readable. -/
def DestinationPicks (p : Pending) (reads : List (Vec (Str × descriptor.Target))) (parent : name.Name) (id : Str) (ps : List domain.Pattern) (r : policy.Rule) : Prop :=
  ¬ (∃ read ∈ reads, ReadCertain p parent read.val) ∧
    ∃ read ∈ reads, ReadWaits p parent read.val ∧ (∃ k f, (k, .Resource f) ∈ read.val ∧ k ∈ r.keys.val) ∧ Meets ps parent id r.scope

private theorem by_destination (p : Pending) (reads : Slice (Vec (Str × descriptor.Target))) (parent : name.Name) (id : Str) (ps : Slice domain.Pattern) :
    ∃ w, collect_destination_predicates p reads parent id ps = .ok w ∧ Lists p (DestinationPicks p reads.val parent id ps.val) w.val := by
  have any : Tests (any_destination_read_allowed p reads parent) (∃ read ∈ reads.val, ReadCertain p parent read.val) := by
    refine Scan.any (any_destination_read_allowed_loop.body p parent) _ rfl (fun read xs => ?_) reads.val
    obtain ⟨v, run, sure, _⟩ := static_read p parent read
    by_cases e : v = .Allowed
    · exact .inl ⟨sure.mp e, by simp [any_destination_read_allowed_loop.body, run, visibility_eq, e]⟩
    · exact .inr ⟨fun h => e (sure.mpr h), by simp [any_destination_read_allowed_loop.body, run, visibility_eq, e]⟩
  obtain ⟨b, run, law⟩ := any
  unfold collect_destination_predicates
  rw [run, bind_ok]
  cases b with
  | true => exact ⟨_, rfl, (Lists.none p).same fun r => ⟨False.elim, fun h => h.1 (law.mp rfl)⟩⟩
  | false =>
    have none_ : ¬ ∃ read ∈ reads.val, ReadCertain p parent read.val := fun h => Bool.noConfusion (law.mpr h)
    suffices scan : ∀ (xs : List (Vec (Str × descriptor.Target))) {before} (out : Vec Str), Lists p before out.val → ∃ w,
        loop (fun x : Iter (Vec (Str × descriptor.Target)) × Vec Str => collect_destination_predicates_loop.body p parent id ps x.1 x.2) (⟨xs⟩, out) = .ok w ∧
        Lists p (fun r => before r ∨ ∃ read ∈ xs, ReadWaits p parent read.val ∧ (∃ k f, (k, .Resource f) ∈ read.val ∧ k ∈ r.keys.val) ∧ Meets ps.val parent id r.scope) w.val by
      obtain ⟨w, go, l⟩ := scan reads.val (Vec.new Str) (Lists.none p)
      exact ⟨w, go, l.same fun r => by simp [DestinationPicks, none_]⟩
    intro xs
    induction xs with
    | nil => intro _ out h; exact ⟨out, SchemaRules.iterate_done rfl, h.same fun r => by simp⟩
    | cons read xs ih =>
      intro before out h
      obtain ⟨v, see, _, open_⟩ := static_read p parent read
      by_cases e : v = .Pending
      · obtain ⟨mid, add, lm⟩ := by_read p parent id ps read out h
        obtain ⟨w, go, l⟩ := ih mid lm
        have step : collect_destination_predicates_loop.body p parent id ps ⟨read :: xs⟩ out = .ok (.cont (⟨xs⟩, mid)) := by
          simp [collect_destination_predicates_loop.body, see, visibility_eq, e, add]
        refine ⟨w, (SchemaRules.iterate_step step).trans go, l.same fun r => ?_⟩
        have o := open_.mp e
        simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, o, true_and, or_assoc]
      · obtain ⟨w, go, l⟩ := ih out h
        have step : collect_destination_predicates_loop.body p parent id ps ⟨read :: xs⟩ out = .ok (.cont (⟨xs⟩, out)) := by
          simp [collect_destination_predicates_loop.body, see, visibility_eq, e]
        refine ⟨w, (SchemaRules.iterate_step step).trans go, l.same fun r => ?_⟩
        have o : ¬ ReadWaits p parent read.val := fun h => e (open_.mpr h)
        simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, o, false_and, false_or]

/-- The rules whose facts could matter to some row of this obligation. -/
def Bears (p : Pending) (task : Task) (r : policy.Rule) : Prop :=
  match task.work with
  | .Resolve key c | .FilterParents key c => key ∈ r.keys.val ∧ Hierarchy.Reaches c r.scope
  | .FilterItems key ps => key ∈ r.keys.val ∧ TouchesAny p.parents r.scope ∧ ∃ q ∈ ps.val, Hierarchy.Reaches q r.scope
  | .Destination parent id ps _ => DestinationPicks p task.reads.val parent id ps.val r
  | _ => False

/-- **What a pending call announces**: the registered facts of the rules that bear on its rows, or the ones a fixed row already asked for. -/
def Announced (p : Pending) (out : List Str) : Prop :=
  match p.tasks.val[p.cursor.val]? with
  | none => out = []
  | some task => match task.work with
    | .Read asked => out = asked.predicates.val
    | _ => Lists p (Bears p task) out

theorem predicates (p : Pending) : ∃ out, Pending.impl.predicates p = .ok out ∧ Announced p out.val := by
  unfold Pending.impl.predicates Announced
  by_cases lt : p.cursor.val < p.tasks.val.length
  case neg =>
    have h : p.cursor ≥ Vec.len p.tasks := by change (Vec.len p.tasks).val ≤ p.cursor.val; rw [Vec.len_val]; omega
    rw [List.getElem?_eq_none (by omega)]
    exact ⟨Vec.new Str, by simp only [h, ↓reduceIte], rfl⟩
  have h : ¬ p.cursor ≥ Vec.len p.tasks := by change ¬ (Vec.len p.tasks).val ≤ p.cursor.val; rw [Vec.len_val]; omega
  have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice Task) p.tasks p.cursor = .ok p.tasks.val[p.cursor.val] :=
    SchemaRules.index_known (List.getElem?_eq_getElem lt)
  rw [List.getElem?_eq_getElem lt]
  simp only [h, ↓reduceIte, at_, bind_ok]
  generalize p.tasks.val[p.cursor.val] = task
  unfold Bears
  cases w : task.work with
  | BatchAliases => exact ⟨_, rfl, Lists.none p⟩
  | PartialBatch => exact ⟨_, rfl, Lists.none p⟩
  | HandlerPolicy _ => exact ⟨_, rfl, Lists.none p⟩
  | DeploymentPolicy _ => exact ⟨_, rfl, Lists.none p⟩
  | Resolve key c => exact by_pattern p key c
  | FilterParents key c => exact by_pattern p key c
  | FilterItems key ps => exact by_item p key ps
  | Destination parent id ps item => exact by_destination p task.reads parent id ps
  | Read asked =>
    have copy : alloc.slice.Slice.to_vec alloc.string.CloneString asked.predicates = .ok asked.predicates :=
      alloc.slice.Slice.to_vec_eq_self_iff.mpr (fun _ _ => rfl)
    exact ⟨asked.predicates, by simp only [Demand.impl.predicates, Vec.deref_eq, bind_ok]; exact copy, rfl⟩

/-! ## Nothing asked for later is missing -/

theorem path_names {a b : name.Name} (ha : Canonical a) (hb : Canonical b) (same : a.path = b.path) : a = b := by
  have parse {n : name.Name} {xs} (s : Spells xs n) : name.Name.from_bytes n.path.bytes = .ok (.Ok n) :=
    (NameParse.success ..).mpr (by rw [s.2.2.2.2.2.1]; exact s)
  have hollow {n : name.Name} (e : n.path.bytes.val = []) : name.Name.from_bytes n.path.bytes = .ok (.Err .InvalidSegment) := by
    rw [show n.path.bytes = ⟨[], by decide⟩ from Slice.val_inj e]; rfl
  rcases ha with ⟨ra, pa⟩ | ⟨_, sa⟩ <;> rcases hb with ⟨rb, pb⟩ | ⟨_, sb⟩
  · exact NameParse.path_ext (congrArg _ same) (by rw [ra, rb])
  · have := (parse sb).symm.trans (hollow (same ▸ pa)); cases this
  · have := (parse sa).symm.trans (hollow (same ▸ pb)); cases this
  · have := (parse sa).symm.trans (same ▸ parse sb); cases this; rfl

theorem nonempty_parts {t : name.Name} (h : Canonical t) : Hierarchy.NonemptySegments t := fun part m =>
  ((NameBytes.limits h).2.2.2 part m).1.1

theorem touching {a b t : name.Name} (ha : Covers a t) (hb : Covers b t) : Touches a b :=
  List.prefix_or_prefix_of_prefix ha hb

/-- **Announced in full.** Every fact a row's demand names was announced before the row was fetched. -/
theorem announced_covers (p : Pending) (fits : RulesFit p) (task : Task) (current : p.tasks.val[p.cursor.val]? = some task)
    (parents : ∀ ps, p.parents = some ps → ∀ q ∈ ps.val, Canonical q)
    (chosen : ∀ q id ps i, task.work = .Destination q id ps i → Canonical q)
    (t : name.Name) (canonical : Canonical t) {d : Demand} (asked : Pending.demand_for p t = .ok (some d)) :
    ∃ out, Pending.impl.predicates p = .ok out ∧ ∀ x ∈ d.predicates.val, x ∈ out.val := by
  obtain ⟨out, run, says_⟩ := predicates p
  refine ⟨out, run, ?_⟩
  obtain ⟨w, go, law⟩ := demand_for p fits t (represented canonical)
  cases Result.ok.inj (go.symm.trans asked)
  unfold Demanded at law
  unfold Announced at says_
  rw [current] at law says_
  dsimp only at law says_
  obtain ⟨cand, d', e, law⟩ := law.resolve_right fun h => nomatch h.2
  cases e
  have above {q : name.Name} (cq : Canonical q) (sp : ParentSpelling t q.path) : Covers q t ∧ ∀ a, DirectParent t a → a = q := by
    have eq a (h : DirectParent t a) : a = q := by
      have ca : Canonical a := NameBytes.canonicalPrefix canonical h.1 (by unfold Covers; rw [h.2]; exact List.take_prefix ..)
      refine path_names ca cq ?_
      have bytes := h.spelling.trans sp.symm
      cases hp : a.path; cases hq : q.path
      rw [hp, hq] at bytes; exact congrArg Str.mk (Slice.val_inj bytes)
    obtain ⟨a, _, h⟩ := direct_parent (represented canonical)
    refine ⟨?_, eq⟩
    rw [← eq a h]; unfold Covers; rw [h.2]; exact List.take_prefix ..
  have reach {r k} {c : domain.Pattern} (m : Matches r k t) (b : Hierarchy.Binds c t) : Hierarchy.Reaches c r.scope := b.1.above m.1 (nonempty_parts canonical)
  unfold Bears at says_
  unfold Turns at law
  unfold Candidate at cand
  intro x mx
  generalize w : task.work = work at cand law says_
  cases work <;> dsimp only at cand law says_
  case Read => rw [says_, ← law]; exact mx
  case Resolve key c =>
    obtain ⟨k, ⟨rfl, u⟩, r, mr, hit, e⟩ := (law.names x).mp mx
    exact (says_.names x).mpr ⟨u.2.2 r mr hit x e, r, mr, ⟨hit.2, reach hit cand⟩, e⟩
  case FilterParents key c =>
    obtain ⟨k, ⟨rfl, u⟩, r, mr, hit, e⟩ := (law.names x).mp mx
    exact (says_.names x).mpr ⟨u.2.2 r mr hit x e, r, mr, ⟨hit.2, reach hit cand⟩, e⟩
  case FilterItems key ps =>
    obtain ⟨k, ⟨under, rfl, u⟩, r, mr, hit, e⟩ := (law.names x).mp mx
    obtain ⟨c, mc, b⟩ := cand
    refine (says_.names x).mpr ⟨u.2.2 r mr hit x e, r, mr, ⟨hit.2, fun qs eq => ?_, c, mc, reach hit b⟩, e⟩
    rw [eq] at under
    obtain ⟨q, mq, sp⟩ := under
    exact ⟨q, mq, touching hit.1 (above (parents qs eq q mq) sp).1⟩
  case Destination parent id ps item =>
    obtain ⟨sp, ⟨c, mc, b⟩, idok⟩ := cand
    obtain ⟨inside, same⟩ := above (chosen parent id ps item w) sp
    obtain ⟨k, ⟨unsure, read, mread, open_, ⟨f, mf⟩, u⟩, r, mr, hit, e⟩ := (law.names x).mp mx
    have settled {req} (off : ¬ OnRow req) : SureAt p t req ↔ Above p parent req := by
      unfold SureAt Above
      obtain ⟨a, _, h⟩ := direct_parent (represented canonical)
      cases q : req.2 with
      | Root => exact Iff.rfl
      | Resource f => exact (off ⟨f, q⟩).elim
      | Parent _ | ParentOf _ =>
        dsimp only
        exact ⟨fun ⟨a, h, e⟩ => same a h ▸ e, fun e => ⟨a, h, same a h ▸ e⟩⟩
    refine (says_.names x).mpr ⟨u.2.2 r mr hit x e, r, mr, ⟨?_, read, mread, ⟨fun req mreq => ?_, _, mf, f, rfl⟩, ⟨k, f, mf, hit.2⟩, touching hit.1 inside, c, mc, reach hit b, ?_⟩, e⟩
    · rintro ⟨read, m, ne, all⟩
      exact unsure ⟨read, m, ne, fun req mr => (settled (all req mr).2).mpr (all req mr).1⟩
    · by_cases on_ : OnRow req
      · obtain ⟨f, q⟩ := on_; unfold Above; rw [q]; trivial
      · refine (settled on_).mp ((open_.2.1 req mreq).resolve_right fun o => on_ ?_)
        unfold OpenAt at o
        cases q : req.2 <;> rw [q] at o <;> first | exact o.elim | exact ⟨_, q⟩
    · by_cases short : r.scope.segments.val.length < c.atoms.val.length
      · exact .inl short
      · right
        have full : r.scope.segments.val = t.segments.val := hit.1.eq_of_length_le (by have := b.2; omega)
        unfold ChosenID at idok ⊢
        rw [full]; exact idok

#print axioms predicates
#print axioms announced_covers
end AuthzProof.Enforcement
