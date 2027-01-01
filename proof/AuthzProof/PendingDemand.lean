module
public import AuthzProof.ReadQueue
public import AuthzProof.ResumeFilter
public import AuthzProof.ResumeDestination

/-! §4.3. Before it fetches a candidate row, a handler asks which facts about
    that row matter. It is told every one that still can: with those alone
    answered, no other fact changes what the row is allowed. A row the
    obligation could not mean asks for nothing. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
namespace AuthzProof.Enforcement
open Gives Grants
open server.point (Demand)

/-- The policy has not settled the key at this name, and everything it still needs is registered. -/
def Undecided (p : Pending) (key : Str) (t : name.Name) : Prop :=
  ¬ Decision.Refused p.rules.val key t p.errors ∧ ¬ Decision.Established p.rules.val key t ∧ Demands.Supported p.rules.val key t p.predicates.val

/-- The demand names each fact these keys rest on at the name, once. -/
structure Gathers (p : Pending) (keys : Str → Prop) (t : name.Name) (d : Demand) : Prop where
  here : d.target = t
  names : ∀ x, x ∈ d.predicates.val ↔ ∃ k, keys k ∧ ∃ r ∈ p.rules.val, Matches r k t ∧ r.predicate = some x
  slots : ∀ e ∈ d.evaluations.val, ∃ k, keys k ∧ ∃ r ∈ p.rules.val, Matches r k t ∧ r.may_error = true ∧ e = ⟨p.subject, p.revision, t, r⟩
  every : ∀ k, keys k → ∀ r ∈ p.rules.val, Matches r k t → r.may_error = true → ∃ e ∈ d.evaluations.val, e.rule.source = r.source
  namesOnce : Drawn (p.rules.val.filterMap (·.predicate)) d.predicates.val
  slotsOnce : Drawn (p.rules.val.map (·.source)) (d.evaluations.val.map (·.rule.source))

theorem Gathers.none (p : Pending) (t : name.Name) : Gathers p (fun _ => False) t (PointCheck.Empty t) :=
  ⟨rfl, by simp [PointCheck.Empty], by simp [PointCheck.Empty], fun _ h => h.elim, ⟨by simp [PointCheck.Empty], by simp [PointCheck.Empty]⟩,
    ⟨by simp [PointCheck.Empty], by simp [PointCheck.Empty]⟩⟩

theorem Gathers.same {p keys keys' t d} (g : Gathers p keys t d) (eq : ∀ k, keys k ↔ keys' k) : Gathers p keys' t d := by
  have : keys = keys' := funext fun k => propext (eq k)
  exact this ▸ g

/-- What going through the rules once for one key adds. -/
theorem required {sub rev k rs} {d w : Demand} (h : Demands.Requires sub rev k d rs w) : w.target = d.target ∧
    (∀ x, x ∈ w.predicates.val ↔ x ∈ d.predicates.val ∨ ∃ r ∈ rs, Matches r k d.target ∧ r.predicate = some x) ∧
    (∀ e ∈ w.evaluations.val, e ∈ d.evaluations.val ∨ ∃ r ∈ rs, Matches r k d.target ∧ r.may_error = true ∧ e = ⟨sub, rev, d.target, r⟩) ∧
    (∀ e ∈ d.evaluations.val, e ∈ w.evaluations.val) ∧
    (∀ r ∈ rs, Matches r k d.target → r.may_error = true → ∃ e ∈ w.evaluations.val, e.rule.source = r.source) := by
  induction h with
  | nil => simp
  | @cons d r rs mid w step _ ih =>
    obtain ⟨tgt, names, slots, old, every⟩ := ih
    rcases step with ⟨hit, at_, ps, es⟩ | ⟨miss, rfl⟩
    case inr =>
      refine ⟨tgt, fun x => (names x).trans (or_congr_right ?_), fun e m => (slots e m).imp id ?_, old, fun r' m => ?_⟩
      · constructor
        · rintro ⟨r', m, h⟩; exact ⟨r', List.mem_cons_of_mem _ m, h⟩
        · rintro ⟨r', m, h⟩
          rcases List.mem_cons.mp m with rfl | m
          · exact (miss h.1).elim
          · exact ⟨r', m, h⟩
      · rintro ⟨r', m, h⟩; exact ⟨r', List.mem_cons_of_mem _ m, h⟩
      · intro h
        rcases List.mem_cons.mp m with rfl | m
        · exact (miss h).elim
        · exact every r' m h
    rw [at_] at tgt names slots every
    have head : ∀ x, x ∈ mid.predicates.val ↔ x ∈ d.predicates.val ∨ r.predicate = some x := by
      intro x
      unfold Demands.Names at ps
      cases e : r.predicate with
      | none => rw [e] at ps; rw [ps]; simp
      | some y =>
        rw [e] at ps; dsimp only at ps
        split at ps
        · rename_i has
          rw [ps]; exact ⟨.inl, fun h => h.elim id fun h => by cases h; exact has⟩
        · rw [ps]; simp [eq_comm]
    have slot : (∀ e ∈ mid.evaluations.val, e ∈ d.evaluations.val ∨ r.may_error = true ∧ e = ⟨sub, rev, d.target, r⟩) ∧
        (∀ e ∈ d.evaluations.val, e ∈ mid.evaluations.val) ∧ (r.may_error = true → ∃ e ∈ mid.evaluations.val, e.rule.source = r.source) := by
      rcases es with ⟨⟨may, _⟩, eq⟩ | ⟨old, eq⟩
      · rw [eq]
        exact ⟨fun e m => by simpa [may] using m, fun e m => List.mem_append_left _ m, fun _ => ⟨_, by simp; exact .inr rfl, rfl⟩⟩
      · rw [eq]
        refine ⟨fun e m => .inl m, fun e m => m, fun may => ?_⟩
        by_cases s : Demands.Seen d r.source
        · exact s
        · exact (old ⟨may, s⟩).elim
    refine ⟨tgt, fun x => ?_, fun e m => ?_, fun e m => old e (slot.2.1 e m), fun r' m h may => ?_⟩
    · rw [names, head]
      constructor
      · rintro ((h | h) | ⟨r', m, h⟩)
        · exact .inl h
        · exact .inr ⟨r, List.mem_cons_self, hit, h⟩
        · exact .inr ⟨r', List.mem_cons_of_mem _ m, h⟩
      · rintro (h | ⟨r', m, h⟩)
        · exact .inl (.inl h)
        rcases List.mem_cons.mp m with rfl | m
        · exact .inl (.inr h.2)
        · exact .inr ⟨r', m, h⟩
    · rcases slots e m with m | ⟨r', m, h⟩
      · exact (slot.1 e m).imp id fun ⟨may, eq⟩ => ⟨r, List.mem_cons_self, hit, may, eq⟩
      · exact .inr ⟨r', List.mem_cons_of_mem _ m, h⟩
    · rcases List.mem_cons.mp m with rfl | m
      · obtain ⟨e, me, s⟩ := slot.2.2 may; exact ⟨e, old e me, s⟩
      · exact every r' m h may

/-- Twice the number of rules is still a machine length. -/
abbrev RulesFit (p : Pending) : Prop := p.rules.val.length + p.rules.val.length < UScalarTy.Usize.size

theorem include_key {p : Pending} (fits : RulesFit p) {keys t d} (g : Gathers p keys t d) (key : Str) :
    ∃ w, Pending.include_key_demand p d key t = .ok w ∧ Gathers p (fun k => keys k ∨ (k = key ∧ Undecided p k t)) t w := by
  obtain ⟨v, view, refused, sure, open_⟩ := Decision.screening p.rules key t p.errors
  obtain ⟨b, run, law⟩ := Demands.supported p.rules key t p.predicates
  have keep (no_ : ¬ Undecided p key t) : Gathers p (fun k => keys k ∨ (k = key ∧ Undecided p k t)) t d :=
    g.same fun k => ⟨.inl, fun h => h.elim id fun ⟨e, u⟩ => (no_ (e ▸ u)).elim⟩
  unfold Pending.include_key_demand
  simp only [alloc.string.String.deref, alloc.string.String.as_str, Vec.deref_eq, bind_ok, view]
  cases v with
  | Refuse => exact ⟨d, by simp, keep fun u => u.1 (refused.mp rfl)⟩
  | Allowed => exact ⟨d, by simp, keep fun u => u.2.1 (sure.mp rfl)⟩
  | Pending =>
  cases b with
  | false => exact ⟨d, by simp [run], keep fun u => Bool.noConfusion (law.mpr u.2.2)⟩
  | true =>
    have undecided : Undecided p key t := ⟨(open_.mp rfl).1, (open_.mp rfl).2, law.mp rfl⟩
    have b1 := g.namesOnce.bound; have b2 := g.slotsOnce.bound
    have b3 := List.length_filterMap_le (fun r : policy.Rule => r.predicate) p.rules.val
    rw [List.length_map, List.length_map] at b2
    obtain ⟨w, _, go, rfl, only⟩ := Demands.demands_rules p.rules p.subject p.revision d key (by omega) (by omega)
    have req := (only _).mpr rfl
    obtain ⟨at_, names, slots, old, every⟩ := required req
    rw [g.here] at at_ names slots every
    have drawn : ∀ rs, rs ⊆ p.rules.val → ∀ v : Demand, Drawn (p.rules.val.filterMap (·.predicate)) v.predicates.val ∧
        Drawn (p.rules.val.map (·.source)) (v.evaluations.val.map (·.rule.source)) → Demands.Requires p.subject p.revision key v rs w →
        Drawn (p.rules.val.filterMap (·.predicate)) w.predicates.val ∧ Drawn (p.rules.val.map (·.source)) (w.evaluations.val.map (·.rule.source)) := by
      let a : server.Authority := ⟨p.rules, Vec.new _, p.subject, p.subject, .Unrestricted, p.subject, p.revision⟩
      intro rs
      induction rs with
      | nil => intro _ v ok h; cases h; exact ok
      | cons r rs ih =>
        intro sub v ok h
        cases h with
        | cons step tail =>
          have next := Collected.step (a := a) ⟨ok.1, ok.2⟩ (sub List.mem_cons_self) step
          exact ih (fun _ m => sub (List.mem_cons_of_mem _ m)) _ ⟨next.names, next.slots⟩ tail
    have once := drawn _ (List.Subset.refl _) d ⟨g.namesOnce, g.slotsOnce⟩ req
    refine ⟨w, by simp [run, go], at_, fun x => ?_, fun e m => ?_, fun k => ?_, once.1, once.2⟩
    · rw [names, g.names]
      constructor
      · rintro (⟨k, h, r⟩ | r)
        · exact ⟨k, .inl h, r⟩
        · exact ⟨key, .inr ⟨rfl, undecided⟩, r⟩
      · rintro ⟨k, h | ⟨rfl, _⟩, r⟩
        · exact .inl ⟨k, h, r⟩
        · exact .inr r
    · rcases slots e m with m | r
      · obtain ⟨k, h, r⟩ := g.slots e m; exact ⟨k, .inl h, r⟩
      · exact ⟨key, .inr ⟨rfl, undecided⟩, r⟩
    · rintro (h | ⟨rfl, _⟩) r m hit may
      · obtain ⟨e, me, s⟩ := g.every k h r m hit may; exact ⟨e, old e me, s⟩
      · exact every r m hit may

theorem key_demand {p : Pending} (fits : RulesFit p) (key : Str) (t : name.Name) :
    ∃ d, Pending.key_demand p key t = .ok d ∧ Gathers p (fun k => k = key ∧ Undecided p k t) t d := by
  obtain ⟨d, run, g⟩ := include_key fits (Gathers.none p t) key
  exact ⟨d, by simp [Pending.key_demand, Demand.new, nameClone]; exact run, g.same fun k => by simp⟩

/-! ## The facts asked for are enough -/

/-- Two reports that say the same about everything the demand names. -/
def SameAnswers (d : Demand) (f g : policy.Facts) : Prop :=
  (∀ x ∈ d.predicates.val, ∀ v, AuthzProof.Agrees f.predicates.val x v ↔ AuthzProof.Agrees g.predicates.val x v) ∧
    ∀ e ∈ d.evaluations.val, ∀ q scope effect v, AuthzProof.Evidence.Reported q e.rule.source scope effect f v ↔ AuthzProof.Evidence.Reported q e.rule.source scope effect g v

theorem observed_same {p keys t d f g k r} (gather : Gathers p keys t d) (same : SameAnswers d f g) (mk : keys k) (mr : r ∈ p.rules.val) (hit : Matches r k t)
    (e : policy.Evidence) : AuthzProof.Evidence.Observed ⟨k, t, p.subject, p.revision⟩ r f e ↔ AuthzProof.Evidence.Observed ⟨k, t, p.subject, p.revision⟩ r g e := by
  have ev (v) : r.may_error = true → (AuthzProof.Evidence.Reported ⟨k, t, p.subject, p.revision⟩ r.source r.scope r.effect f v ↔
      AuthzProof.Evidence.Reported ⟨k, t, p.subject, p.revision⟩ r.source r.scope r.effect g v) := fun may => by
    obtain ⟨e, me, s⟩ := gather.every k mk r mr hit may
    rw [← s]; exact same.2 e me _ _ _ v
  have pr (v) : AuthzProof.Evidence.PredicateProven r f v ↔ AuthzProof.Evidence.PredicateProven r g v := by
    unfold AuthzProof.Evidence.PredicateProven
    refine or_congr_right (exists_congr fun x => and_congr_right fun px => same.1 x ?_ v)
    exact (gather.names x).mpr ⟨k, mk, r, mr, hit, px⟩
  have ok : AuthzProof.Evidence.EvaluationProven ⟨k, t, p.subject, p.revision⟩ r f ↔ AuthzProof.Evidence.EvaluationProven ⟨k, t, p.subject, p.revision⟩ r g := by
    unfold AuthzProof.Evidence.EvaluationProven
    cases may : r.may_error with
    | false => simp
    | true => simp [ev _ may]
  cases e with
  | Satisfied => exact and_congr ok (pr _)
  | Unsatisfied => exact and_congr ok (pr _)
  | Error => exact and_congr_right fun may => ev _ may
  | Unresolved =>
    exact or_congr (and_congr_right fun may => forall_congr' fun v => not_congr (ev v may)) (and_congr ok (forall_congr' fun v => not_congr (pr v)))

/-- **Nothing else matters.** Reports that agree on the demand give the key the same answer at that name. -/
theorem demand_enough {p keys t d f g} (gather : Gathers p keys t d) (same : SameAnswers d f g) {k} (mk : Undecided p k t → keys k) :
    Authorizes p k t f ↔ Authorizes p k t g := by
  unfold Authorizes
  by_cases sure : Decision.Established p.rules.val k t
  · simp only [sure, true_or]
  simp only [sure, false_or]
  refine and_congr_right fun open_ => and_congr_right fun ready => ?_
  have mk := mk ⟨open_, sure, ready⟩
  unfold Decision.Allows
  refine and_congr (exists_congr fun r => and_congr_right fun mr => ?_) (forall_congr' fun r => forall_congr' fun mr => not_congr ?_)
  · unfold Decision.Grants Decision.Positive
    exact and_congr_right fun hit => and_congr_right fun _ => observed_same gather same mk mr hit _
  · unfold Decision.Blocks Decision.Negative Decision.Failed
    exact and_congr_right fun hit => and_congr_right fun _ => and_congr (not_congr (observed_same gather same mk mr hit _))
      (not_congr (and_congr_right fun _ => observed_same gather same mk mr hit _))

/-! ## Rows that could be the one -/

/-- The part of a served read that these rules settle on their own. -/
def SureAt (p : Pending) (t : name.Name) (req : Str × descriptor.Target) : Prop :=
  match req.2 with
  | .Root => Decision.Established p.rules.val req.1 ResumeRoot
  | .Resource _ => Decision.Established p.rules.val req.1 t
  | .Parent _ | .ParentOf _ => ∃ parent, DirectParent t parent ∧ Decision.Established p.rules.val req.1 parent

/-- The part that facts about this row could still settle. -/
def OpenAt (p : Pending) (t : name.Name) (req : Str × descriptor.Target) : Prop :=
  match req.2 with
  | .Resource _ => Undecided p req.1 t
  | _ => False

theorem open_not_sure {p t req} (o : OpenAt p t req) : ¬ SureAt p t req := by
  unfold OpenAt at o; unfold SureAt
  cases e : req.2 <;> rw [e] at o <;> first | exact o.elim | exact o.2.1

/-- The row is readable whatever the facts are. -/
def ReadSure (p : Pending) (t : name.Name) (read : List (Str × descriptor.Target)) : Prop :=
  read ≠ [] ∧ ∀ req ∈ read, SureAt p t req

/-- Facts could make the row readable, and are needed to. -/
def ReadOpen (p : Pending) (t : name.Name) (read : List (Str × descriptor.Target)) : Prop :=
  read ≠ [] ∧ (∀ req ∈ read, SureAt p t req ∨ OpenAt p t req) ∧ ∃ req ∈ read, OpenAt p t req

private theorem visibility_step (p : Pending) (t : name.Name) (rep : Represented t) (req : Str × descriptor.Target) :
    (SureAt p t req ∧ ∀ rest b, read_visibility_loop.body p t ⟨req :: rest⟩ b = .ok (.cont (⟨rest⟩, b))) ∨
    (OpenAt p t req ∧ ∀ rest b, read_visibility_loop.body p t ⟨req :: rest⟩ b = .ok (.cont (⟨rest⟩, true))) ∨
    (¬ SureAt p t req ∧ ¬ OpenAt p t req ∧ ∀ rest b, read_visibility_loop.body p t ⟨req :: rest⟩ b = .ok (.done .Refused)) := by
  obtain ⟨key, target⟩ := req
  obtain ⟨parent, go, is⟩ := direct_parent rep
  obtain ⟨r, rc, _, rs, _⟩ := Decision.screening p.rules key ResumeRoot p.errors
  obtain ⟨q, qc, _, qs, _⟩ := Decision.screening p.rules key parent p.errors
  obtain ⟨v, vc, vr, vs, vo⟩ := Decision.screening p.rules key t p.errors
  obtain ⟨b, bc, bs⟩ := Demands.supported p.rules key t p.predicates
  have above : (∃ a, DirectParent t a ∧ Decision.Established p.rules.val key a) ↔ Decision.Established p.rules.val key parent :=
    ⟨fun ⟨a, h, e⟩ => h.unique is ▸ e, fun e => ⟨parent, is, e⟩⟩
  cases target with
  | Root =>
    unfold SureAt OpenAt; dsimp only; rw [← rs]
    cases r <;> simp [read_visibility_loop.body, nameRoot, rc, alloc.string.String.deref, alloc.string.String.as_str]
  | Parent _ | ParentOf _ =>
    unfold SureAt OpenAt; dsimp only; rw [above, ← qs]
    cases q <;> simp [read_visibility_loop.body, go, qc, alloc.string.String.deref, alloc.string.String.as_str]
  | Resource _ =>
    unfold SureAt OpenAt Undecided; dsimp only; rw [← bs, ← vs, ← vr]
    cases v <;> cases b <;> simp [read_visibility_loop.body, vc, bc, alloc.string.String.deref, alloc.string.String.as_str]

theorem visibility (p : Pending) (t : name.Name) (rep : Represented t) (read : Slice (Str × descriptor.Target)) :
    ∃ v, read_visibility p read t = .ok v ∧ (v = .Allowed ↔ ReadSure p t read.val) ∧ (v = .Pending ↔ ReadOpen p t read.val) := by
  have scan : ∀ (xs : List (Str × descriptor.Target)) (b : Bool), ∃ v,
      loop (fun x : core.slice.iter.Iter (Str × descriptor.Target) × Bool => read_visibility_loop.body p t x.1 x.2) (⟨xs⟩, b) = .ok v ∧
      (v = .Allowed ↔ b = false ∧ ∀ req ∈ xs, SureAt p t req) ∧
      (v = .Pending ↔ (∀ req ∈ xs, SureAt p t req ∨ OpenAt p t req) ∧ (b = true ∨ ∃ req ∈ xs, OpenAt p t req)) := by
    intro xs
    induction xs with
    | nil =>
      intro b
      change ∃ v, iterate _ 1 _ = _ ∧ _
      cases b
      · exact ⟨.Allowed, SchemaRules.iterate_done rfl, by simp, by simp⟩
      · exact ⟨.Pending, SchemaRules.iterate_done rfl, by simp, by simp⟩
    | cons req xs ih =>
      intro b
      change ∃ v, iterate _ (xs.length + 1 + 1) _ = _ ∧ _
      rcases visibility_step p t rep req with ⟨sure, step⟩ | ⟨open_, step⟩ | ⟨unsure, shut, step⟩
      · obtain ⟨v, run, a, q⟩ := ih b
        have not_open : ¬ OpenAt p t req := fun o => open_not_sure o sure
        exact ⟨v, (SchemaRules.iterate_step (step xs b)).trans run, a.trans (by simp [sure]), q.trans (by simp [sure, not_open])⟩
      · obtain ⟨v, run, a, q⟩ := ih true
        exact ⟨v, (SchemaRules.iterate_step (step xs b)).trans run, a.trans (by simp [open_not_sure open_]), q.trans (by simp [open_])⟩
      · exact ⟨.Refused, SchemaRules.iterate_done (step xs b), by simp [unsure], by simp [unsure, shut]⟩
  unfold read_visibility ReadSure ReadOpen
  cases e : read.val with
  | nil => exact ⟨.Refused, by simp [core.slice.Slice.is_empty, e], by simp, by simp⟩
  | cons x xs =>
    obtain ⟨v, run, a, q⟩ := scan read.val false
    rw [e] at a q
    refine ⟨v, ?_, a.trans (by simp), q.trans (by simp)⟩
    simp only [core.slice.Slice.is_empty, e, List.isEmpty_cons, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact run

/-- One read asks about each of its keys that is still open. -/
theorem include_read {p : Pending} (fits : RulesFit p) {keys t d} (g : Gathers p keys t d) (read : Slice (Str × descriptor.Target)) :
    ∃ w, Pending.include_read_demand p d read t = .ok w ∧
      Gathers p (fun k => keys k ∨ ((∃ f, (k, .Resource f) ∈ read.val) ∧ Undecided p k t)) t w := by
  suffices scan : ∀ (xs : List (Str × descriptor.Target)) {keys d}, Gathers p keys t d → ∃ w,
      loop (fun x : core.slice.iter.Iter (Str × descriptor.Target) × Demand => Pending.include_read_demand_loop.body p t x.1 x.2) (⟨xs⟩, d) = .ok w ∧
      Gathers p (fun k => keys k ∨ ((∃ f, (k, .Resource f) ∈ xs) ∧ Undecided p k t)) t w from scan _ g
  intro xs
  induction xs with
  | nil => intro keys d g; exact ⟨d, SchemaRules.iterate_done rfl, g.same fun k => by simp⟩
  | cons req xs ih =>
    intro keys d g
    obtain ⟨key, target⟩ := req
    have skip (no_ : ∀ f, target ≠ .Resource f) (step : Pending.include_read_demand_loop.body p t ⟨(key, target) :: xs⟩ d = .ok (.cont (⟨xs⟩, d))) : ∃ w,
        loop (fun x : core.slice.iter.Iter (Str × descriptor.Target) × Demand => Pending.include_read_demand_loop.body p t x.1 x.2) (⟨(key, target) :: xs⟩, d) = .ok w ∧
        Gathers p (fun k => keys k ∨ ((∃ f, (k, .Resource f) ∈ (key, target) :: xs) ∧ Undecided p k t)) t w := by
      obtain ⟨w, run, g'⟩ := ih g
      refine ⟨w, (SchemaRules.iterate_step step).trans run, g'.same fun k => ?_⟩
      refine or_congr_right (and_congr_left fun _ => exists_congr fun f => ?_)
      simp only [List.mem_cons, Prod.mk.injEq]
      exact ⟨.inr, fun h => h.resolve_left fun e => no_ f e.2.symm⟩
    cases target with
    | Root => exact skip nofun rfl
    | Parent _ => exact skip nofun rfl
    | ParentOf _ => exact skip nofun rfl
    | Resource f =>
      obtain ⟨mid, add, gm⟩ := include_key fits g key
      obtain ⟨w, run, g'⟩ := ih gm
      have step : Pending.include_read_demand_loop.body p t ⟨(key, .Resource f) :: xs⟩ d = .ok (.cont (⟨xs⟩, mid)) := by
        simp [Pending.include_read_demand_loop.body, add]
      refine ⟨w, (SchemaRules.iterate_step step).trans run, g'.same fun k => ?_⟩
      rw [or_assoc]
      refine or_congr_right ?_
      constructor
      · rintro (⟨rfl, u⟩ | ⟨⟨f, m⟩, u⟩)
        · exact ⟨⟨f, List.mem_cons_self⟩, u⟩
        · exact ⟨⟨f, List.mem_cons_of_mem _ m⟩, u⟩
      · rintro ⟨⟨f', m⟩, u⟩
        rcases List.mem_cons.mp m with e | m
        · cases e; exact .inl ⟨rfl, u⟩
        · exact .inr ⟨⟨f', m⟩, u⟩

/-- What a chosen destination still turns on: nothing if some read of it is sure, else each open key of each open read. -/
def DestinationKeys (p : Pending) (t : name.Name) (reads : List (Vec (Str × descriptor.Target))) (k : Str) : Prop :=
  ¬ (∃ read ∈ reads, ReadSure p t read.val) ∧ ∃ read ∈ reads, ReadOpen p t read.val ∧ (∃ f, (k, .Resource f) ∈ read.val) ∧ Undecided p k t

open Classical in
theorem visibility_eq (a b : ReadVisibility) : ReadVisibility.Insts.CoreCmpPartialEqReadVisibility.eq a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;> first | (rw [decide_eq_true rfl]; rfl) | (rw [decide_eq_false nofun]; rfl)

theorem destination_demand {p : Pending} (fits : RulesFit p) (t : name.Name) (rep : Represented t) (reads : Slice (Vec (Str × descriptor.Target))) :
    ∃ d, Pending.destination_demand p reads t = .ok d ∧ Gathers p (DestinationKeys p t reads.val) t d := by
  have any : Tests (any_read_allowed p reads t) (∃ read ∈ reads.val, ReadSure p t read.val) := by
    refine Scan.any (any_read_allowed_loop.body p t) _ rfl (fun read xs => ?_) reads.val
    obtain ⟨v, run, sure, _⟩ := visibility p t rep read
    by_cases e : v = .Allowed
    · exact .inl ⟨sure.mp e, by simp [any_read_allowed_loop.body, run, visibility_eq, e]⟩
    · exact .inr ⟨fun h => e (sure.mpr h), by simp [any_read_allowed_loop.body, run, visibility_eq, e]⟩
  have fresh : Demand.new t = .ok (PointCheck.Empty t) := by simp [Demand.new, PointCheck.Empty, nameClone]
  obtain ⟨b, run, law⟩ := any
  unfold Pending.destination_demand
  rw [run, bind_ok]
  cases b with
  | true =>
    refine ⟨_, fresh, (Gathers.none p t).same fun k => ⟨False.elim, fun h => h.1 (law.mp rfl)⟩⟩
  | false =>
    have none_ : ¬ ∃ read ∈ reads.val, ReadSure p t read.val := fun h => Bool.noConfusion (law.mpr h)
    suffices scan : ∀ (xs : List (Vec (Str × descriptor.Target))) {keys d}, Gathers p keys t d → ∃ w,
        loop (fun x : core.slice.iter.Iter (Vec (Str × descriptor.Target)) × Demand => Pending.destination_demand_loop.body p t x.1 x.2) (⟨xs⟩, d) = .ok w ∧
        Gathers p (fun k => keys k ∨ ∃ read ∈ xs, ReadOpen p t read.val ∧ (∃ f, (k, .Resource f) ∈ read.val) ∧ Undecided p k t) t w by
      obtain ⟨w, go, g⟩ := scan reads.val (Gathers.none p t)
      simp only [Bool.false_eq_true, ↓reduceIte, fresh, bind_ok]
      exact ⟨w, go, g.same fun k => by simp [DestinationKeys, none_]⟩
    intro xs
    induction xs with
    | nil => intro keys d g; exact ⟨d, SchemaRules.iterate_done rfl, g.same fun k => by simp⟩
    | cons read xs ih =>
      intro keys d g
      obtain ⟨v, see, _, open_⟩ := visibility p t rep read
      by_cases e : v = .Pending
      · obtain ⟨mid, add, gm⟩ := include_read fits g read
        obtain ⟨w, go, g'⟩ := ih gm
        have step : Pending.destination_demand_loop.body p t ⟨read :: xs⟩ d = .ok (.cont (⟨xs⟩, mid)) := by
          simp [Pending.destination_demand_loop.body, see, visibility_eq, e, add]
        refine ⟨w, (SchemaRules.iterate_step step).trans go, g'.same fun k => ?_⟩
        have o := open_.mp e
        simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, o, true_and, or_assoc]
      · obtain ⟨w, go, g'⟩ := ih g
        have step : Pending.destination_demand_loop.body p t ⟨read :: xs⟩ d = .ok (.cont (⟨xs⟩, d)) := by
          simp [Pending.destination_demand_loop.body, see, visibility_eq, e]
        refine ⟨w, (SchemaRules.iterate_step step).trans go, g'.same fun k => ?_⟩
        have o : ¬ ReadOpen p t read.val := fun h => e (open_.mpr h)
        simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, o, false_and, false_or]

/-- **The destination's readability turns on nothing else.** -/
theorem destination_enough {p t d f g} {reads : List (Vec (Str × descriptor.Target))} (gather : Gathers p (DestinationKeys p t reads) t d) (same : SameAnswers d f g) :
    (∃ read ∈ reads, ServedRead p t f read.val) ↔ ∃ read ∈ reads, ServedRead p t g read.val := by
  have certain {read : List (Str × descriptor.Target)} (s : ReadSure p t read) (h : policy.Facts) : ServedRead p t h read := by
    refine ⟨s.1, fun req m => ?_⟩
    have := s.2 req m
    unfold SureAt at this; unfold ReadCheck
    cases e : req.2 <;> rw [e] at this <;> first | exact this | exact .inl this
  by_cases sure : ∃ read ∈ reads, ReadSure p t read.val
  · obtain ⟨read, m, s⟩ := sure
    exact ⟨fun _ => ⟨read, m, certain s g⟩, fun _ => ⟨read, m, certain s f⟩⟩
  have keep {f g} (same : SameAnswers d f g) : (∃ read ∈ reads, ServedRead p t f read.val) → ∃ read ∈ reads, ServedRead p t g read.val := by
    rintro ⟨read, m, ne, all⟩
    have each : ∀ req ∈ read.val, SureAt p t req ∨ OpenAt p t req := fun req mr => by
      have := all req mr
      unfold ReadCheck at this; unfold SureAt OpenAt Undecided
      cases e : req.2 <;> rw [e] at this <;> dsimp only at this ⊢
      case Resource => exact (Classical.em _).imp id fun no_ => (this.resolve_left no_) |> fun h => ⟨h.1, no_, h.2.1⟩
      all_goals exact .inl this
    have open_ : ReadOpen p t read.val := by
      refine ⟨ne, each, Classical.byContradiction fun none_ => sure ⟨read, m, ne, fun req mr => (each req mr).resolve_right fun o => none_ ⟨req, mr, o⟩⟩⟩
    refine ⟨read, m, ne, fun req mr => ?_⟩
    have := all req mr
    unfold ReadCheck at this ⊢
    cases e : req.2 <;> rw [e] at this <;> dsimp only at this ⊢
    case Resource field =>
      refine (demand_enough gather same fun u => ⟨sure, read, m, open_, ⟨field, ?_⟩, u⟩).mp this
      rw [← e]; exact mr
    all_goals exact this
  exact ⟨keep same, keep ⟨fun x m v => (same.1 x m v).symm, fun e m q s ef v => (same.2 e m q s ef v).symm⟩⟩

theorem demand_copy (d : Demand) : Demand.Insts.CoreCloneClone.clone d = .ok d := by
  have names : alloc.vec.CloneVec.clone alloc.string.CloneString d.predicates = .ok d.predicates :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun s _ => textClone s)
  have slots : alloc.vec.CloneVec.clone policy.Evaluation.Insts.CoreCloneClone d.evaluations = .ok d.evaluations :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun e _ => AuthzProof.Evidence.evaluation_clone e)
  simp only [Demand.Insts.CoreCloneClone.clone, nameClone, bind_ok, names, slots]

/-- The row could be the one this obligation is about. -/
def Candidate (work : server.Obligation) (t : name.Name) : Prop :=
  match work with
  | .Read d => t.path = d.target.path
  | .Resolve _ c | .FilterParents _ c => Hierarchy.Binds c t
  | .FilterItems _ ps => ∃ range ∈ ps.val, Hierarchy.Binds range t
  | .Destination parent id ps _ => ParentSpelling t parent.path ∧ (∃ range ∈ ps.val, Hierarchy.Binds range t) ∧ ChosenID id t
  | .BatchAliases | .PartialBatch | .HandlerPolicy _ | .DeploymentPolicy _ => False

/-- The keys whose answer at the row still turns on its facts. -/
def Turns (p : Pending) (task : Task) (t : name.Name) (k : Str) : Prop :=
  match task.work with
  | .Resolve key _ | .FilterParents key _ => k = key ∧ Undecided p k t
  | .FilterItems key _ => UnderSelectedParent p.parents t ∧ k = key ∧ Undecided p k t
  | .Destination _ _ _ _ => DestinationKeys p t task.reads.val k
  | _ => False

/-- **What a pending call says of a row**: nothing of a row it could not mean, else every fact that still matters. -/
def Demanded (p : Pending) (t : name.Name) (out : Option Demand) : Prop :=
  match p.tasks.val[p.cursor.val]? with
  | none => out = none
  | some task => Pick (Candidate task.work t) (fun out => ∃ d, out = some d ∧ match task.work with
      | .Read asked => d = asked
      | _ => Gathers p (Turns p task t) t d) (· = none) out

theorem demand_for (p : Pending) (fits : RulesFit p) (t : name.Name) (rep : Represented t) :
    ∃ out, Pending.demand_for p t = .ok out ∧ Demanded p t out := by
  unfold Pending.demand_for Demanded
  by_cases lt : p.cursor.val < p.tasks.val.length
  case neg =>
    have h : p.cursor ≥ Vec.len p.tasks := by change (Vec.len p.tasks).val ≤ p.cursor.val; rw [Vec.len_val]; omega
    rw [List.getElem?_eq_none (by omega)]
    exact ⟨none, by simp only [h, ↓reduceIte], rfl⟩
  have h : ¬ p.cursor ≥ Vec.len p.tasks := by change ¬ (Vec.len p.tasks).val ≤ p.cursor.val; rw [Vec.len_val]; omega
  have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice Task) p.tasks p.cursor = .ok p.tasks.val[p.cursor.val] :=
    SchemaRules.index_known (List.getElem?_eq_getElem lt)
  rw [List.getElem?_eq_getElem lt]
  simp only [h, ↓reduceIte, at_, bind_ok]
  generalize p.tasks.val[p.cursor.val] = task
  have fresh : Demand.new t = .ok (PointCheck.Empty t) := by simp [Demand.new, PointCheck.Empty, nameClone]
  have single (key : Str) (c : domain.Pattern) : ∃ out, (do
      let b ← domain.Pattern.matches c t
      if b then do
        let d ← Pending.key_demand p key t
        Result.ok (some d)
      else Result.ok none) = .ok out ∧
      Pick (Hierarchy.Binds c t) (fun out => ∃ d, out = some d ∧ Gathers p (fun k => k = key ∧ Undecided p k t) t d) (· = none) out := by
    obtain ⟨b, run, law⟩ := Hierarchy.pattern_matches c t
    obtain ⟨d, go, g⟩ := key_demand fits key t
    cases b with
    | true => exact ⟨some d, by simp [run, go], .inl ⟨law.mp rfl, d, rfl, g⟩⟩
    | false => exact ⟨none, by simp [run], .inr ⟨fun h => Bool.noConfusion (law.mpr h), rfl⟩⟩
  unfold Turns
  cases w : task.work with
  | BatchAliases => exact ⟨none, rfl, .inr ⟨id, rfl⟩⟩
  | PartialBatch => exact ⟨none, rfl, .inr ⟨id, rfl⟩⟩
  | HandlerPolicy _ => exact ⟨none, rfl, .inr ⟨id, rfl⟩⟩
  | DeploymentPolicy _ => exact ⟨none, rfl, .inr ⟨id, rfl⟩⟩
  | Resolve key c => exact single key c
  | FilterParents key c => exact single key c
  | Read asked =>
    have copy : Demand.Insts.CoreCloneClone.clone asked = .ok asked := demand_copy asked
    by_cases e : t.path = asked.target.path
    · exact ⟨some asked, by simp [name_ne, e, copy], .inl ⟨e, asked, rfl, rfl⟩⟩
    · exact ⟨none, by simp [name_ne, e], .inr ⟨e, rfl⟩⟩
  | FilterItems key ps =>
    obtain ⟨b, run, law⟩ := Grants.in_domain ps t
    obtain ⟨c, under, chosen⟩ := selected_parent_exact p.parents rep
    obtain ⟨d, go, g⟩ := key_demand fits key t
    cases b with
    | false => exact ⟨none, by simp [run], .inr ⟨fun h => Bool.noConfusion (law.mpr h), rfl⟩⟩
    | true =>
    cases c with
    | true => exact ⟨some d, by simp [run, under, go], .inl ⟨law.mp rfl, d, rfl, g.same fun k => by simp [chosen.mp rfl]⟩⟩
    | false =>
      exact ⟨some (PointCheck.Empty t), by simp [run, under, fresh], .inl ⟨law.mp rfl, _, rfl,
        (Gathers.none p t).same fun k => ⟨False.elim, fun h => Bool.noConfusion (chosen.mpr h.1)⟩⟩⟩
  | Destination parent id ps item =>
    obtain ⟨above, pc, is⟩ := direct_parent rep
    have spelled : above.path = parent.path ↔ ParentSpelling t parent.path :=
      ⟨fun e => e ▸ is.spelling, fun e => by
        have bytes := is.spelling.trans e.symm
        cases hp : above.path; cases hq : parent.path
        rw [hp, hq] at bytes; exact congrArg Str.mk (Slice.val_inj bytes)⟩
    obtain ⟨b, run, law⟩ := Grants.in_domain ps t
    obtain ⟨c, idc, ids⟩ := matches_id_exact id t
    obtain ⟨d, go, g⟩ := destination_demand fits t rep task.reads
    unfold Candidate; dsimp only
    rw [← spelled, ← law, ← ids]
    by_cases e : above.path = parent.path
    · cases b <;> cases c
      · exact ⟨none, by simp [pc, name_ne, run], .inr ⟨by simp, rfl⟩⟩
      · exact ⟨none, by simp [pc, name_ne, run], .inr ⟨by simp, rfl⟩⟩
      · exact ⟨none, by simp [pc, name_ne, run, idc, alloc.string.String.deref, alloc.string.String.as_str], .inr ⟨by simp, rfl⟩⟩
      · exact ⟨some d, by simp [pc, name_ne, e, run, idc, go, alloc.string.String.deref, alloc.string.String.as_str], .inl ⟨⟨e, rfl, rfl⟩, d, rfl, g⟩⟩
    · exact ⟨none, by simp [pc, name_ne, e], .inr ⟨fun h => e h.1, rfl⟩⟩

#print axioms destination_enough
#print axioms demand_for
end AuthzProof.Enforcement
