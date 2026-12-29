module
public import AuthzProof.AdviceTarget
public import AuthzProof.Selectors

/-! §4.4, "Evaluating a request". The verdict on a call's checks, exactly: what
    each check finds, and how the findings combine. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter
set_option linter.deprecated.syntax false

namespace AuthzProof.Advice
open Triple Grants Hierarchy ClientExpand Gives
open PlanNames (leading)

instance : DecidableEq client.Verdict := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse nofun

/-! ## Combining findings -/

/-- A finding no other can change. -/
def Settles (v : client.Verdict) : Prop := v = .DenyPolicy ∨ v = .DenyCeiling ∨ v = .Defer

/-- Every ALLOW was proved at one and the same snapshot. -/
def Shared (fs : List Finding) : Prop := ∃ t, ∀ f ∈ fs, f.1 = .Allow → f.2 = some t

/-- Refusals win in order; then a missing proof; then an open condition; ALLOW needs one shared snapshot. -/
def Combined (fs : List Finding) (v : client.Verdict) : Prop :=
  Pick (fs = []) (· = .Defer) (Pick (∃ f ∈ fs, Settles f.1) (fun v => ∃ f, Scan.First (fun f => Settles f.1) fs f ∧ v = f.1)
    (Pick (∃ f ∈ fs, f.1 = .Unloaded) (· = .Unloaded)
      (Pick (∃ f ∈ fs, f.1 = .Conditional) (· = .Conditional)
        (Pick (Shared fs) (· = .Allow) (· = .Unloaded))))) v

/-- **ALLOW needs every target allowed, and all at one snapshot.** -/
theorem Combined.allow {fs} (h : Combined fs .Allow) : fs ≠ [] ∧ ∃ t, ∀ f ∈ fs, f = (.Allow, some t) := by
  rcases h with ⟨_, bad⟩ | ⟨some_, ⟨_, f, first, bad⟩ | ⟨calm, ⟨_, bad⟩ | ⟨fine, ⟨_, bad⟩ | ⟨sure, ⟨⟨t, same⟩, _⟩ | ⟨_, bad⟩⟩⟩⟩⟩
  · cases bad
  · have this : Settles f.1 := first.1; rw [← bad] at this; rcases this with h | h | h <;> cases h
  · cases bad
  · cases bad
  · have all : ∀ f ∈ fs, f.1 = .Allow := fun f m => by
      rcases e : f.1 with _ | _ | _ | _ | _ | _
      · rfl
      · exact (calm ⟨f, m, .inl e⟩).elim
      · exact (calm ⟨f, m, .inr (.inl e)⟩).elim
      · exact (sure ⟨f, m, e⟩).elim
      · exact (fine ⟨f, m, e⟩).elim
      · exact (calm ⟨f, m, .inr (.inr e)⟩).elim
    exact ⟨some_, t, fun f m => Prod.ext (all f m) (same f m (all f m))⟩
  · cases bad

/-- A policy refusal is some target's own. -/
theorem Combined.deny {fs} (h : Combined fs .DenyPolicy) : ∃ f ∈ fs, f.1 = .DenyPolicy := by
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, f, first, eq⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, bad⟩⟩⟩⟩⟩
  · cases bad
  · exact ⟨f, first.mem, eq.symm⟩
  · cases bad
  · cases bad
  · cases bad
  · cases bad

theorem verdict_is (a b : client.Verdict) : client.Verdict.Insts.CoreCmpPartialEqVerdict.eq a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl

theorem immediate (fs : Slice Finding) : ∃ r, client.combine_targets_immediate fs (⟨0, by decide⟩ : Std.Usize) = .ok r ∧
    ((∃ f, Scan.First (fun f => Settles f.1) fs.val f ∧ r = some f.1) ∨ ((∀ f ∈ fs.val, ¬ Settles f.1) ∧ r = none)) := by
  refine index_scan fs (client.combine_targets_immediate_loop.body fs) (fun f => Settles f.1) (fun f => some f.1) none
    (fun i h => by simp only [client.combine_targets_immediate_loop.body, h, ↓reduceIte]) fun i f h _ at_ => ?_
  obtain ⟨v, t⟩ := f
  cases v <;> simp [client.combine_targets_immediate_loop.body, h, at_, Settles]

theorem shared_push {fs f} : Shared (fs ++ [f]) ↔ Shared fs ∧ (f.1 = .Allow → ∃ t, f.2 = some t ∧ ∀ g ∈ fs, g.1 = .Allow → g.2 = some t) := by
  constructor
  · rintro ⟨t, h⟩
    exact ⟨⟨t, fun g m => h g (List.mem_append_left _ m)⟩, fun a => ⟨t, h f (by simp) a, fun g m => h g (List.mem_append_left _ m)⟩⟩
  · rintro ⟨⟨t, h⟩, one⟩
    by_cases a : f.1 = .Allow
    · obtain ⟨t', e, all⟩ := one a
      refine ⟨t', fun g m b => ?_⟩
      rcases List.mem_append.mp m with m | m
      · exact all g m b
      · cases List.mem_singleton.mp m; exact e
    · refine ⟨t, fun g m b => ?_⟩
      rcases List.mem_append.mp m with m | m
      · exact h g m b
      · cases List.mem_singleton.mp m; exact (a b).elim

/-- The scan's state after `fs`: the shared slot, if every ALLOW so far carries the same one. -/
structure Scanned (fs : List Finding) (slot : Option Std.Usize) (unloaded mismatched conditional : Bool) : Prop where
  open_ : conditional = true ↔ ∃ f ∈ fs, f.1 = .Conditional
  missing : unloaded = true ↔ ∃ f ∈ fs, f.1 = .Unloaded
  split : mismatched = true ↔ ¬ Shared fs
  held : ∀ t, slot = some t → ∃ f ∈ fs, f.1 = .Allow ∧ f.2 = some t
  first : slot = none → ∀ f ∈ fs, f.1 = .Allow → f.2 = none

theorem Scanned.start : Scanned [] none false false false :=
  ⟨by simp, by simp, by simp [Shared]; exact ⟨⟨0, by decide⟩⟩, nofun, by simp⟩

theorem Scanned.next {fs slot u m c} (s : Scanned fs slot u m c) (f : Finding) :
    ∃ b slot', (if f.1 = .Allow then (match f.2, slot with
        | none, _ => (true, slot) | some x, none => (false, some x) | some x, some y => (!decide (y = x), slot))
      else (false, slot)) = (b, slot') ∧
      Scanned (fs ++ [f]) slot' (if f.1 = .Unloaded then true else u) (if b then true else m) (if f.1 = .Conditional then true else c) := by
  obtain ⟨v, t⟩ := f
  have cond : (if v = .Conditional then true else c) = true ↔ ∃ f ∈ fs ++ [(v, t)], f.1 = .Conditional := by
    by_cases e : v = .Conditional <;> simp [e, s.open_, or_and_right, exists_or]
  have un : (if v = .Unloaded then true else u) = true ↔ ∃ f ∈ fs ++ [(v, t)], f.1 = .Unloaded := by
    by_cases e : v = .Unloaded <;> simp [e, s.missing, or_and_right, exists_or]
  by_cases a : v = .Allow
  case neg =>
    refine ⟨false, slot, by simp [a], cond, un, ?_, fun t' e => ?_, fun e f mem b => ?_⟩
    · have : Shared (fs ++ [(v, t)]) ↔ Shared fs := by rw [shared_push]; simp [a]
      simp [this, s.split]
    · obtain ⟨f, mem, h⟩ := s.held t' e; exact ⟨f, List.mem_append_left _ mem, h⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact s.first e f mem b
      · cases List.mem_singleton.mp mem; exact (a b).elim
  subst a
  have keep : ∀ t', slot = some t' → ∃ f ∈ fs ++ [(client.Verdict.Allow, t)], f.1 = .Allow ∧ f.2 = some t' := fun t' e => by
    obtain ⟨f, mem, h⟩ := s.held t' e; exact ⟨f, List.mem_append_left _ mem, h⟩
  cases t with
  | none =>
    refine ⟨true, slot, rfl, cond, un, ?_, keep, fun e f mem b => ?_⟩
    · have : ¬ Shared (fs ++ [(client.Verdict.Allow, none)]) := by rw [shared_push]; rintro ⟨_, h⟩; obtain ⟨_, bad, _⟩ := h rfl; cases bad
      simp [this]
    · rcases List.mem_append.mp mem with mem | mem
      · exact s.first e f mem b
      · cases List.mem_singleton.mp mem; rfl
  | some x =>
  cases slot with
  | none =>
    refine ⟨false, some x, rfl, cond, un, ?_, fun t' e => ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, e⟩, nofun⟩
    have : Shared (fs ++ [(client.Verdict.Allow, some x)]) ↔ Shared fs := by
      rw [shared_push]
      refine ⟨And.left, fun h => ⟨h, fun _ => ⟨x, rfl, fun g mem b => ?_⟩⟩⟩
      obtain ⟨t, all⟩ := h
      have := all g mem b; rw [s.first rfl g mem b] at this; cases this
    simp [this, s.split]
  | some y =>
    refine ⟨!decide (y = x), some y, rfl, cond, un, ?_, keep, nofun⟩
    obtain ⟨g, mg, ag, tg⟩ := s.held y rfl
    have : Shared (fs ++ [(client.Verdict.Allow, some x)]) ↔ Shared fs ∧ y = x := by
      rw [shared_push]
      refine and_congr_right fun ⟨t, all⟩ => ⟨fun h => ?_, fun e _ => ⟨x, rfl, fun g' mem b => ?_⟩⟩
      · obtain ⟨t', e, each⟩ := h rfl
        have := each g mg ag; rw [tg] at this; cases this; cases e; rfl
      · have h1 := all g mg ag; rw [tg] at h1; cases h1; rw [all g' mem b, e]
    rw [this, not_and_or]
    by_cases e : y = x <;> simp [e, s.split]

theorem target_allowed {fs : Slice Finding} {i : Std.Usize} {f : Finding} (at_ : Slice.index_usize fs i = .ok f) (slot : Option Std.Usize) :
    client.combine_target_allowed fs i slot = .ok (if f.1 = .Allow then (match f.2, slot with
        | none, _ => (true, slot) | some x, none => (false, some x) | some x, some y => (!decide (y = x), slot))
      else (false, slot)) := by
  obtain ⟨v, t⟩ := f
  have ne : core.cmp.PartialEq.ne.trait_default client.Verdict.Insts.CoreCmpPartialEqVerdict v .Allow = .ok (!decide (v = .Allow)) := by
    cases v <;> rfl
  simp only [client.combine_target_allowed, at_, bind_ok, ne]
  by_cases a : v = .Allow
  · cases t <;> cases slot <;> simp [a]
    rename_i x y
    by_cases e : y = x <;> simp [e]
  · simp [a]

theorem scan_all (fs : Vec Finding) :
    ∃ r, client.Advice.combine_targets_loop fs none false false false (⟨0, by decide⟩ : Std.Usize) = .ok r ∧ Scanned fs.val r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  have fits := fs.bound
  unfold client.Advice.combine_targets_loop
  refine total (loop_total (body := fun s : Option Std.Usize × Bool × Bool × Bool × Std.Usize =>
      client.Advice.combine_targets_loop.body fs s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun s => s.2.2.2.2.val ≤ fs.val.length ∧ Scanned (fs.val.take s.2.2.2.2.val) s.1 s.2.1 s.2.2.1 s.2.2.2.1)
    (fun s => fs.val.length - s.2.2.2.2.val) (fun r => Scanned fs.val r.1 r.2.1 r.2.2.1 r.2.2.2) ?_
    (none, false, false, false, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, by simpa using Scanned.start⟩ (by change fs.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨slot, u, m, c, i⟩ ⟨le, s⟩
  dsimp only at le s
  refine total_iff.mpr fun _ => ?_
  unfold client.Advice.combine_targets_loop.body
  dsimp only
  by_cases lt : i.val < fs.val.length
  case neg =>
    have h : ¬ i < alloc.vec.Vec.len fs := by change ¬ i.val < (alloc.vec.Vec.len fs).val; rwa [alloc.vec.Vec.len_val]
    refine ⟨.done (slot, u, m, c), by simp only [h, ↓reduceIte], ?_⟩
    rw [List.take_of_length_le (by omega)] at s; exact s
  have h : i < alloc.vec.Vec.len fs := by change i.val < (alloc.vec.Vec.len fs).val; rwa [alloc.vec.Vec.len_val]
  have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice Finding) fs i = .ok fs.val[i.val] :=
    SchemaRules.index_known (List.getElem?_eq_getElem lt)
  have at' : Slice.index_usize (Vec.deref fs) i = .ok fs.val[i.val] := Slice.index_usize_of_lt fs i lt
  obtain ⟨b, slot', eq, s'⟩ := s.next fs.val[i.val]
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
  refine ⟨.cont (slot', (if fs.val[i.val].1 = .Unloaded then true else u), (if b then true else m),
    (if fs.val[i.val].1 = .Conditional then true else c), ⟨i.val + 1, by omega⟩), ?_, ⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
  · simp only [h, ↓reduceIte, target_allowed at', eq, bind_ok, at_, verdict_is]
    cases b <;> cases fs.val[i.val].1 <;> simp [add]
  · dsimp only
    rw [List.take_add_one, List.getElem?_eq_getElem lt]
    exact s'

theorem combine_targets (s : client.Advice) (fs : Vec Finding) : ∃ v, client.Advice.combine_targets s fs = .ok v ∧ Combined fs.val v := by
  unfold client.Advice.combine_targets
  by_cases e : fs.val = []
  · have b : alloc.vec.Vec.is_empty fs = .ok true := by simp [alloc.vec.Vec.is_empty, e]
    exact ⟨_, by simp only [b, bind_ok, ↓reduceIte], .inl ⟨e, rfl⟩⟩
  have b : alloc.vec.Vec.is_empty fs = .ok false := by
    cases h : fs.val with
    | nil => exact (e h).elim
    | cons => simp [alloc.vec.Vec.is_empty, h]
  obtain ⟨r, run, law⟩ := immediate fs
  simp only [b, bind_ok, Bool.false_eq_true, ↓reduceIte, Vec.deref_eq, run]
  rcases law with ⟨f, first, rfl⟩ | ⟨calm, rfl⟩
  · exact ⟨_, rfl, .inr ⟨e, .inl ⟨⟨f, first.mem, first.1⟩, f, first, rfl⟩⟩⟩
  obtain ⟨⟨slot, u, m, c⟩, run, s⟩ := scan_all fs
  have calm : ¬ ∃ f ∈ fs.val, Settles f.1 := fun ⟨f, mem, h⟩ => calm f mem h
  simp only [run, bind_ok]
  cases u with
  | true => exact ⟨_, rfl, .inr ⟨e, .inr ⟨calm, .inl ⟨s.missing.mp rfl, rfl⟩⟩⟩⟩
  | false =>
  have fine : ¬ ∃ f ∈ fs.val, f.1 = .Unloaded := fun h => Bool.noConfusion (s.missing.mpr h)
  cases c with
  | true => exact ⟨_, rfl, .inr ⟨e, .inr ⟨calm, .inr ⟨fine, .inl ⟨s.open_.mp rfl, rfl⟩⟩⟩⟩⟩
  | false =>
  have sure : ¬ ∃ f ∈ fs.val, f.1 = .Conditional := fun h => Bool.noConfusion (s.open_.mpr h)
  cases m with
  | true => exact ⟨_, rfl, .inr ⟨e, .inr ⟨calm, .inr ⟨fine, .inr ⟨sure, .inr ⟨s.split.mp rfl, rfl⟩⟩⟩⟩⟩⟩
  | false =>
  have shared : Shared fs.val := Classical.not_not.mp fun h => Bool.noConfusion (s.split.mpr h)
  cases slot with
  | some t => exact ⟨_, rfl, .inr ⟨e, .inr ⟨calm, .inr ⟨fine, .inr ⟨sure, .inl ⟨shared, rfl⟩⟩⟩⟩⟩⟩
  | none =>
    exfalso
    obtain ⟨t, same⟩ := shared
    obtain ⟨f, mem⟩ := List.exists_mem_of_ne_nil _ e
    rcases v : f.1 with _ | _ | _ | _ | _ | _
    · have := same f mem v; rw [s.first rfl f mem v] at this; cases this
    · exact calm ⟨f, mem, .inl v⟩
    · exact calm ⟨f, mem, .inr (.inl v)⟩
    · exact sure ⟨f, mem, v⟩
    · exact fine ⟨f, mem, v⟩
    · exact calm ⟨f, mem, .inr (.inr v)⟩

/-! ## What one check finds -/

/-- The check names items to filter, or the resource a wildcard would stand in for: the server decides those. -/
def Shorthand (m : descriptor.Method) (c : request.Check) : Prop :=
  (m.item_filter ≠ none ∧ ∃ r, m.requirements.val[0]? = some r ∧ r.permission.key = c.permission.key) ∨ ∃ field, c.target = .Resource field

theorem wildcard_shorthand (m : descriptor.Method) (c : request.Check) : Tests (client.Advice.wildcard_shorthand m c) (Shorthand m c) := by
  let b : Bool := match c.target with | .Resource _ => true | _ => false
  have law : b = true ↔ ∃ field, c.target = .Resource field := by
    dsimp only [b]; cases c.target <;> simp
  unfold client.Advice.wildcard_shorthand Shorthand
  cases f : m.item_filter with
  | none =>
    refine ⟨b, ?_, by simp [law]⟩
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_ok, b]
    cases c.target <;> rfl
  | some p =>
  cases rs : m.requirements.val with
  | nil =>
    have e : alloc.vec.Vec.is_empty m.requirements = .ok true := by simp [alloc.vec.Vec.is_empty, rs]
    refine ⟨b, ?_, by simp [law]⟩
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, e, bind_ok, b]
    cases c.target <;> rfl
  | cons r rest =>
    have e : alloc.vec.Vec.is_empty m.requirements = .ok false := by simp [alloc.vec.Vec.is_empty, rs]
    have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.Requirement) m.requirements (⟨0, by decide⟩ : Std.Usize) = .ok r :=
      SchemaRules.index_known (by rw [rs]; rfl)
    refine ⟨decide (r.permission.key = c.permission.key) || b, ?_, by simp [law]⟩
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, e, bind_ok, Bool.false_eq_true, at_, textEquality r.permission.key c.permission.key, b]
    cases decide (r.permission.key = c.permission.key) <;> cases c.target <;> rfl

/-- One of the supplied name's segments is `-`. -/
def Dashed (c : request.Check) : Prop := [(⟨45, by decide⟩ : Std.U8)] ∈ c.supplied.bytes.val.splitOn Slash

/-- What the client can present as a check: parsed text and patterns, small enough to spell. -/
structure Askable (c : request.Check) : Prop where
  text : Utf8Valid c.supplied.bytes.val
  small : ∀ ps, c.address = .Missing ps → c.supplied.bytes.val.length ≤ 65536
  wild : ∀ p, c.address = .Wildcard p → PlanNames.weight (leading p.atoms.val) < UScalarTy.Usize.size
  ranges : ∀ ps, c.address = .Missing ps → ∀ p ∈ ps.val, PlanNames.weight (leading p.atoms.val) < UScalarTy.Usize.size

theorem has_wildcard (c : request.Check) (text : Utf8Valid c.supplied.bytes.val) (small : c.supplied.bytes.val.length ≤ 65536) :
    Tests (request.Check.has_wildcard c) (Dashed c) := by
  obtain ⟨parts, run, eq, _⟩ := PlanNames.parts_exact c.supplied text small
  unfold request.Check.has_wildcard
  simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, run, Vec.deref_eq, textFrom, containsString]
  refine ⟨_, rfl, ?_⟩
  rw [decide_eq_true_iff, Dashed, ← eq, List.mem_map]
  constructor
  · exact fun m => ⟨_, m, rfl⟩
  · rintro ⟨s, m, e⟩
    have : s = Str.ofBytes [45] := by obtain ⟨s⟩ := s; exact congrArg Str.mk (Slice.val_inj e)
    exact this ▸ m

/-- An unresolved name only ever gives ALLOW, over every name it could stand for; else its proof is missing. -/
def Ranged (cat : descriptor.Catalog) (h : List client.Frame) (key : Str) (now : freshness.Timestamp) (maximum : context.Profile)
    (range : domain.Pattern) (f : Finding) : Prop :=
  ∃ g, SweepFinding cat h key range now maximum g ∧ f = (if g.1 = .Allow then .Allow else .Unloaded, g.2)

/-- What one check of a call finds; `none` leaves the call to the server. -/
def Finds (s : client.Advice) (m : descriptor.Method) (now : freshness.Timestamp) (c : request.Check) : Option (List Finding) → Prop :=
  match c.address with
  | .Unbound => (· = none)
  | .Unknown => (· = some [(.Unloaded, none)])
  | .Concrete n => fun out => ∃ f, PointFinding s.catalog s.history.val c.permission.key n now s.maximum f ∧ out = some [f]
  | .Wildcard p => Pick (Shorthand m c) (· = none) fun out =>
      ∃ f, SweepFinding s.catalog s.history.val c.permission.key p now s.maximum f ∧ out = some [f]
  | .Missing ps => Pick (Shorthand m c ∧ Dashed c) (· = none) fun out =>
      ∃ fs, List.Forall₂ (Ranged s.catalog s.history.val c.permission.key now s.maximum) ps.val fs ∧ out = some fs

theorem each_push {α β : Type} {R : α → β → Prop} {xs ys x y} (h : List.Forall₂ R xs ys) (one : R x y) : List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons one .nil
  | cons a _ ih => exact .cons a ih

/-- How many findings a check can add. -/
def width (c : request.Check) : Nat := match c.address with | .Missing ps => ps.val.length | _ => 1

theorem push_candidates (s : client.Advice) (clean : Clean s.history.val) (key : Str) (ps : Slice domain.Pattern) (now : freshness.Timestamp)
    (acc : Vec Finding) (small : ∀ p ∈ ps.val, PlanNames.weight (leading p.atoms.val) < UScalarTy.Usize.size)
    (room : acc.val.length + ps.val.length < UScalarTy.Usize.size) :
    ∃ r, client.Advice.push_candidates s key ps now acc = .ok r ∧
      ∃ fs, List.Forall₂ (Ranged s.catalog s.history.val key now s.maximum) ps.val fs ∧ r.val = acc.val ++ fs := by
  have walk : ∀ (qs : List domain.Pattern) (acc : Vec Finding), (∀ p ∈ qs, PlanNames.weight (leading p.atoms.val) < UScalarTy.Usize.size) →
      acc.val.length + qs.length < UScalarTy.Usize.size →
      ∃ n r, n ≤ qs.length + 1 ∧ Runs (fun s' : core.slice.iter.Iter domain.Pattern × Vec Finding =>
        client.Advice.push_candidates_loop.body s.catalog s.history s.now s.maximum key now s'.1 s'.2) (⟨qs⟩, acc) n (.ok r) ∧
        ∃ fs, List.Forall₂ (Ranged s.catalog s.history.val key now s.maximum) qs fs ∧ r.val = acc.val ++ fs := by
    intro qs
    induction qs with
    | nil => exact fun acc _ _ => ⟨1, acc, Nat.le_refl _, .done rfl, [], .nil, by simp⟩
    | cons q qs ih =>
      intro acc small room
      simp only [List.length_cons] at room
      obtain ⟨g, run, law⟩ := evaluate_wildcard s clean key q (small q List.mem_cons_self) now s.maximum
      let f : Finding := (if g.1 = .Allow then .Allow else .Unloaded, g.2)
      let next : Vec Finding := ⟨acc.val ++ [f], by simp; omega⟩
      have push : Vec.push acc f = .ok next := Vec.push_eq_ok_iff.mpr rfl
      obtain ⟨n, r, le, go, fs, each, eq⟩ := ih next (fun p m => small p (List.mem_cons_of_mem _ m)) (by simp [next]; omega)
      refine ⟨n + 1, r, by simp; omega, .cont ?_ go, f :: fs, .cons ⟨g, law, rfl⟩ each, by rw [eq]; simp [next]⟩
      obtain ⟨v, t⟩ := g
      have run : client.Advice.evaluate_target { catalog := s.catalog, history := s.history, now := s.now, maximum := s.maximum } key
        (.Wildcard q) now s.maximum = .ok (v, t) := run
      simp only [client.Advice.push_candidates_loop.body, IteratorSliceIter.next_cons, bind_ok, Alternation.pattern_same, run, verdict_is]
      by_cases a : v = .Allow
      · subst a; have push : Vec.push acc (client.Verdict.Allow, t) = .ok next := push; simp [push]
      · have push : Vec.push acc (client.Verdict.Unloaded, t) = .ok next := by simpa [f, a] using push
        simp [a, push]
  obtain ⟨n, r, le, go, law⟩ := walk ps.val acc small room
  exact ⟨r, go.iterate_eq le, law⟩

/-- **§4.4, the checks of a call.** The ceiling is tested first. Any check only the server
    can decide defers the call; otherwise the verdict combines what every check finds. -/
def Evaluated (s : client.Advice) (m : descriptor.Method) (checks : List request.Check) (ceiling : policy.Ceiling) (now : freshness.Timestamp) :
    client.Verdict → Prop :=
  Pick (∃ c ∈ checks, ¬ Selectors.Permits ceiling c.permission) (· = .DenyCeiling)
    (fun v => ((∃ c ∈ checks, Finds s m now c none) ∧ v = .Defer) ∨
      ∃ found, List.Forall₂ (fun c fs => Finds s m now c (some fs)) checks found ∧ Combined found.flatten v)

theorem ceiling_denies (checks : Slice request.Check) (ceiling : policy.Ceiling) :
    Tests (client.ceiling_denies checks ceiling (⟨0, by decide⟩ : Std.Usize)) (∃ c ∈ checks.val, ¬ Selectors.Permits ceiling c.permission) := by
  refine index_any checks _ _ (fun i h => by simp only [client.ceiling_denies_loop.body, h, ↓reduceIte]) fun i c h _ at_ => ?_
  obtain ⟨b, run, law⟩ := Selectors.permits textEquality ceiling c.permission
  refine ⟨!b, by rw [← law]; cases b <;> simp, ?_⟩
  simp only [client.ceiling_denies_loop.body, h, ↓reduceIte, at_, bind_ok, run]
  cases b <;> simp

theorem evaluate_checks (s : client.Advice) (clean : Clean s.history.val) (m : descriptor.Method) (checks : Slice request.Check)
    (ceiling : policy.Ceiling) (now : freshness.Timestamp) (ask : ∀ c ∈ checks.val, Askable c)
    (room : (checks.val.map width).sum < UScalarTy.Usize.size) :
    ∃ v, client.Advice.evaluate_checks s m checks ceiling now = .ok v ∧ Evaluated s m checks.val ceiling now v := by
  obtain ⟨b, run, law⟩ := ceiling_denies checks ceiling
  unfold client.Advice.evaluate_checks
  simp only [run, bind_ok]
  cases b with
  | true => exact ⟨_, rfl, .inl ⟨law.mp rfl, rfl⟩⟩
  | false =>
  have free : ¬ ∃ c ∈ checks.val, ¬ Selectors.Permits ceiling c.permission := fun h => Bool.noConfusion (law.mpr h)
  suffices ∃ v, client.Advice.evaluate_checks_loop s.catalog s.history s.now s.maximum m checks now (Vec.new _) (⟨0, by decide⟩ : Std.Usize) = .ok v ∧
      (((∃ c ∈ checks.val, Finds s m now c none) ∧ v = .Defer) ∨
        ∃ found, List.Forall₂ (fun c fs => Finds s m now c (some fs)) checks.val found ∧ Combined found.flatten v) from
    this.imp fun v h => ⟨h.1, .inr ⟨free, h.2⟩⟩
  have fits := checks.bound
  unfold client.Advice.evaluate_checks_loop
  refine total (loop_total (body := fun s' : Vec Finding × Std.Usize =>
      client.Advice.evaluate_checks_loop.body s.catalog s.history s.now s.maximum m checks now s'.1 s'.2)
    (fun s' => s'.2.val ≤ checks.val.length ∧ s'.1.val.length = ((checks.val.take s'.2.val).map width).sum ∧
      ∃ found, List.Forall₂ (fun c fs => Finds s m now c (some fs)) (checks.val.take s'.2.val) found ∧ s'.1.val = found.flatten)
    (fun s' => checks.val.length - s'.2.val) (fun v => ((∃ c ∈ checks.val, Finds s m now c none) ∧ v = .Defer) ∨
        ∃ found, List.Forall₂ (fun c fs => Finds s m now c (some fs)) checks.val found ∧ Combined found.flatten v) ?_ (Vec.new _, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, by simp, [], by simp, by simp⟩ (by change checks.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨acc, i⟩ ⟨le, size, found, each, eq⟩
  dsimp only at le size each eq
  refine total_iff.mpr fun _ => ?_
  by_cases lt : i.val < checks.val.length
  case neg =>
    have h : ¬ i < Slice.len checks := by change ¬ i.val < (Slice.len checks).val; rwa [Slice.len_val]
    obtain ⟨v, run, comb⟩ := combine_targets s acc
    have run : client.Advice.combine_targets { catalog := s.catalog, history := s.history, now := s.now, maximum := s.maximum } acc = .ok v := run
    refine ⟨.done v, by simp only [client.Advice.evaluate_checks_loop.body, h, ↓reduceIte, run, bind_ok], .inr ⟨found, ?_, eq ▸ comb⟩⟩
    rwa [List.take_of_length_le (by omega)] at each
  have h : i < Slice.len checks := by change i.val < (Slice.len checks).val; rwa [Slice.len_val]
  have mem := List.getElem_mem lt
  have at_ : Slice.index_usize checks i = .ok checks.val[i.val] := Slice.index_usize_of_lt checks i lt
  have taken : checks.val.take (i.val + 1) = checks.val.take i.val ++ [checks.val[i.val]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem lt]; rfl
  have bound : ((checks.val.take i.val).map width).sum + width checks.val[i.val] ≤ (checks.val.map width).sum := by
    conv_rhs => rw [← List.take_append_drop (i.val + 1) checks.val, taken]
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega
  have ask := ask _ mem
  generalize checks.val[i.val] = c at mem at_ taken bound ask
  let j : Std.Usize := ⟨i.val + 1, by omega⟩
  have less : checks.val.length - j.val < checks.val.length - i.val := by change _ - (i.val + 1) < _; omega
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_eq_ok_iff.mpr rfl
  have done_ (g : Finds s m now c none) : ((∃ c ∈ checks.val, Finds s m now c none) ∧ client.Verdict.Defer = .Defer) ∨
      ∃ found, List.Forall₂ (fun c fs => Finds s m now c (some fs)) checks.val found ∧ Combined found.flatten .Defer := .inl ⟨⟨c, mem, g⟩, rfl⟩
  have go (r : Vec Finding) (fs : List Finding) (f : Finds s m now c (some fs)) (w : fs.length = width c) (e : r.val = acc.val ++ fs) :
      i.val + 1 ≤ checks.val.length ∧ r.val.length = ((checks.val.take (i.val + 1)).map width).sum ∧
        ∃ found, List.Forall₂ (fun c fs => Finds s m now c (some fs)) (checks.val.take (i.val + 1)) found ∧ r.val = found.flatten := by
    refine ⟨lt, by rw [e, taken]; simp [size, w], found ++ [fs], ?_, by rw [e, eq]; simp⟩
    rw [taken]; exact each_push each f
  have one (f : Finding) (w : width c = 1) : ∃ r, Vec.push acc f = .ok r ∧ r.val = acc.val ++ [f] :=
    ⟨⟨acc.val ++ [f], by simp; omega⟩, Vec.push_eq_ok_iff.mpr rfl, rfl⟩
  obtain ⟨sh, rs, ls⟩ := wildcard_shorthand m c
  unfold client.Advice.evaluate_checks_loop.body
  simp only [h, ↓reduceIte, at_, bind_ok]
  cases a : c.address with
  | Unbound => exact ⟨.done .Defer, rfl, done_ (by unfold Finds; rw [a])⟩
  | Unknown =>
    obtain ⟨r, push, e⟩ := one (.Unloaded, none) (by simp [width, a])
    exact ⟨.cont (r, j), by simp only [push, bind_ok, add], go r [_] (by unfold Finds; rw [a]) (by simp [width, a]) e, less⟩
  | Concrete n =>
    obtain ⟨f, run, law⟩ := evaluate_point s clean c.permission.key n now s.maximum
    have run : client.Advice.evaluate_key { catalog := s.catalog, history := s.history, now := s.now, maximum := s.maximum } c.permission.key n now s.maximum = .ok f := by
      unfold client.Advice.evaluate_key; rw [nameClone, bind_ok]; exact run
    obtain ⟨r, push, e⟩ := one f (by simp [width, a])
    exact ⟨.cont (r, j), by simp only [run, push, bind_ok, add], go r [f] (by unfold Finds; rw [a]; exact ⟨f, law, rfl⟩) (by simp [width, a]) e, less⟩
  | Wildcard p =>
    simp only [rs, bind_ok]
    cases sh with
    | true => exact ⟨.done .Defer, rfl, done_ (by unfold Finds; rw [a]; exact .inl ⟨ls.mp rfl, rfl⟩)⟩
    | false =>
    obtain ⟨f, run, law⟩ := evaluate_wildcard s clean c.permission.key p (ask.wild p a) now s.maximum
    have run : client.Advice.evaluate_target { catalog := s.catalog, history := s.history, now := s.now, maximum := s.maximum } c.permission.key (.Wildcard p) now s.maximum = .ok f := run
    obtain ⟨r, push, e⟩ := one f (by simp [width, a])
    exact ⟨.cont (r, j), by simp only [Bool.false_eq_true, ↓reduceIte, Alternation.pattern_same, run, push, bind_ok, add],
      go r [f] (by unfold Finds; rw [a]; exact .inr ⟨fun h => Bool.noConfusion (ls.mpr h), f, law, rfl⟩) (by simp [width, a]) e, less⟩
  | Missing ps =>
    have w : width c = ps.val.length := by simp [width, a]
    obtain ⟨r, run, fs, law, e⟩ := push_candidates s clean c.permission.key ps now acc (ask.ranges ps a) (by omega)
    have run : client.Advice.push_candidates { catalog := s.catalog, history := s.history, now := s.now, maximum := s.maximum } c.permission.key ps now acc = .ok r := run
    obtain ⟨d, rd, ld⟩ := has_wildcard c ask.text (ask.small _ a)
    simp only [rs, bind_ok, Vec.deref_eq]
    have keep (no : ¬ (Shorthand m c ∧ Dashed c)) := go r fs (by unfold Finds; rw [a]; exact .inr ⟨no, fs, law, rfl⟩) (by rw [w, law.length_eq]) e
    cases sh with
    | false =>
      exact ⟨.cont (r, j), by simp only [Bool.false_eq_true, ↓reduceIte, run, bind_ok, add], keep fun h => Bool.noConfusion (ls.mpr h.1), less⟩
    | true =>
    cases d with
    | true => exact ⟨.done .Defer, by simp only [↓reduceIte, rd, bind_ok], done_ (by unfold Finds; rw [a]; exact .inl ⟨⟨ls.mp rfl, ld.mp rfl⟩, rfl⟩)⟩
    | false =>
      exact ⟨.cont (r, j), by simp only [Bool.false_eq_true, ↓reduceIte, rd, run, bind_ok, add], keep fun h => Bool.noConfusion (ld.mpr h.2), less⟩

#print axioms combine_targets
#print axioms evaluate_checks
end AuthzProof.Advice
