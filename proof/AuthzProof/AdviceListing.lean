module
public import AuthzProof.AdviceScope

/-! §4.4, "usable methods at a chosen scope": the listing, exactly. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.Advice
open Triple Grants Hierarchy ClientExpand Gives AdviceOffer
open SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter core.slice.iter

/-- A loop over a list that keeps something of each element with `P`, in order. -/
theorem collect {α β : Type} (body : core.slice.iter.Iter α × Vec β → Result (ControlFlow (core.slice.iter.Iter α × Vec β) (Vec β)))
    (P : α → Prop) [DecidablePred P] (f : α → β) (xs : Slice α)
    (stop : ∀ out, body (⟨[]⟩, out) = .ok (.done out))
    (turn : ∀ x ∈ xs.val, ∀ rest out, out.val.length < xs.val.length →
      ∃ out', body (⟨x :: rest⟩, out) = .ok (.cont (⟨rest⟩, out')) ∧ out'.val = out.val ++ if P x then [f x] else []) :
    ∃ out, loop body (⟨xs.val⟩, Vec.new β) = .ok out ∧ out.val = (xs.val.filter fun x => decide (P x)).map f := by
  refine total (loop_total (body := body)
    (fun s => ∃ done, xs.val = done ++ s.1.remaining ∧ s.2.val = (done.filter fun x => decide (P x)).map f) (fun s => s.1.remaining.length)
    (fun out => out.val = (xs.val.filter fun x => decide (P x)).map f) ?_ (⟨xs.val⟩, Vec.new β) ⟨[], by simp, by simp [Vec.new]⟩
    (by change xs.val.length < xs.val.length + 1; omega)) trivial
  rintro ⟨⟨rest⟩, out⟩ ⟨done, split, eq⟩
  dsimp only at split eq
  refine total_iff.mpr fun _ => ?_
  cases rest with
  | nil => refine ⟨_, stop out, ?_⟩; dsimp only; rw [eq, split, List.append_nil]
  | cons x rest =>
    have small : out.val.length < xs.val.length := by
      have := List.length_filter_le (fun x => decide (P x)) done
      rw [eq, split]; simp only [List.length_map, List.length_append, List.length_cons]; omega
    obtain ⟨out', run, add⟩ := turn x (by rw [split]; simp) rest out small
    refine ⟨_, run, ⟨done ++ [x], by simp [split], ?_⟩, by simp⟩
    dsimp only
    rw [add, eq, List.filter_append, List.map_append]
    by_cases p : P x <;> simp [p]

/-- One requirement holds over the whole scope: its key can bind there, and the snapshot proves it. -/
def Meets (cat : descriptor.Catalog) (h : List client.Frame) (scope : name.Name) (now : freshness.Timestamp) (maximum : context.Profile)
    (r : descriptor.Requirement) (t : Std.Usize) : Prop :=
  (∃ ps, Domains r.binding ps ∧ ∃ p ∈ ps.val, Reaches p scope) ∧
    ∃ ps : Slice domain.Pattern, Patterns cat r.permission.key ps.val ∧ ps.val ≠ [] ∧ Holds h r.permission.key ps.val scope (.Scope scope ps) now maximum t

theorem Meets.unique {cat h scope now maximum r t t'} (a : Meets cat h scope now maximum r t) (b : Meets cat h scope now maximum r t') : t = t' := by
  obtain ⟨_, ps, ha, _, xa⟩ := a; obtain ⟨_, qs, hb, _, xb⟩ := b
  cases Slice.val_inj (ha.unique hb); exact xa.unique xb

/-- The method can be used throughout the scope: some requirement always applies, and one snapshot meets every such one. -/
def Usable (cat : descriptor.Catalog) (h : List client.Frame) (scope : name.Name) (now : freshness.Timestamp) (maximum : context.Profile) (m : descriptor.Method) : Prop :=
  (∃ r ∈ m.requirements.val, r.condition = none) ∧ ∃ t, ∀ r ∈ m.requirements.val, r.condition = none → Meets cat h scope now maximum r t

theorem requirement_binds (scope : name.Name) (ps : Vec domain.Pattern) :
    Tests (client.Advice.method_usable_at_scope_loop0_loop0 scope ps (⟨0, by decide⟩ : Std.Usize)) (∃ p ∈ ps.val, Reaches p scope) := by
  refine index_any ps _ _ (fun i h => ?_) fun i p h _ at_ => ?_
  · have h : ¬ i < Vec.len ps := h
    simp only [client.Advice.method_usable_at_scope_loop0_loop0.body, h, ↓reduceIte]
  · have h : i < Vec.len ps := h
    obtain ⟨b, run, law⟩ := pattern_reaches p scope
    exact ⟨b, law, by simp only [client.Advice.method_usable_at_scope_loop0_loop0.body, h, ↓reduceIte, alloc.vec.Vec.index_usize_eq, Vec.deref_eq, at_, bind_ok, run]⟩

theorem method_usable (s : client.Advice) (clean : Clean s.history.val) (m : descriptor.Method) (scope : name.Name) (cs : Canonical scope) (now : freshness.Timestamp) :
    Tests (client.Advice.method_usable_at_scope s m scope now) (Usable s.catalog s.history.val scope now s.maximum m) := by
  have fits := m.requirements.bound
  let M := Meets s.catalog s.history.val scope now s.maximum
  unfold client.Advice.method_usable_at_scope client.Advice.method_usable_at_scope_loop0
  refine total (loop_total (body := fun x : Option Std.Usize × Bool × Std.Usize =>
      client.Advice.method_usable_at_scope_loop0.body s.catalog s.history s.now s.maximum m scope now x.1 x.2.1 x.2.2)
    (fun x => x.2.2.val ≤ m.requirements.val.length ∧ (x.2.1 = true ↔ ∃ r ∈ m.requirements.val.take x.2.2.val, r.condition = none) ∧
      (∀ t, x.1 = some t → x.2.1 = true) ∧ ∀ r ∈ m.requirements.val.take x.2.2.val, r.condition = none → ∃ t, x.1 = some t ∧ M r t)
    (fun x => m.requirements.val.length - x.2.2.val) (fun b => b = true ↔ Usable s.catalog s.history.val scope now s.maximum m) ?_
    (none, false, ⟨0, by decide⟩) ⟨Nat.zero_le _, by simp, nofun, by simp⟩
    (by change m.requirements.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨shared, checked, i⟩ ⟨le, seen, tied, each⟩
  dsimp only at le seen tied each
  refine total_iff.mpr fun _ => ?_
  unfold client.Advice.method_usable_at_scope_loop0.body
  dsimp only
  by_cases lt : i.val < m.requirements.val.length
  case neg =>
    have h : ¬ i < Vec.len m.requirements := by change ¬ i.val < (Vec.len m.requirements).val; rwa [Vec.len_val]
    refine ⟨.done checked, by simp only [h, ↓reduceIte], ?_⟩
    rw [List.take_of_length_le (by omega)] at seen each
    refine seen.trans ⟨fun ⟨r, mr, free⟩ => ?_, And.left⟩
    obtain ⟨t, e, _⟩ := each r mr free
    refine ⟨⟨r, mr, free⟩, t, fun r' mr' free' => ?_⟩
    obtain ⟨t', e', law⟩ := each r' mr' free'
    cases e.symm.trans e'; exact law
  have h : i < Vec.len m.requirements := by change i.val < (Vec.len m.requirements).val; rwa [Vec.len_val]
  have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.Requirement) m.requirements i = .ok m.requirements.val[i.val] :=
    SchemaRules.index_known (List.getElem?_eq_getElem lt)
  have mem : m.requirements.val[i.val] ∈ m.requirements.val := List.getElem_mem lt
  have next : m.requirements.val.take (i.val + 1) = m.requirements.val.take i.val ++ [m.requirements.val[i.val]] := List.take_succ_eq_append_getElem lt
  have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
  generalize m.requirements.val[i.val] = r at at_ mem next
  simp only [h, ↓reduceIte, at_, bind_ok, add, core.option.Option.is_some]
  cases cond : r.condition with
  | some c =>
    refine ⟨.cont (shared, checked, ⟨i.val + 1, by omega⟩), by simp, ⟨by dsimp only; omega, ?_, tied, ?_⟩, by dsimp only; omega⟩
    · dsimp only; rw [next, seen]; simp [cond]
    · dsimp only; rw [next]; intro r' mr' free
      rcases List.mem_append.mp mr' with mr' | mr'
      · exact each r' mr' free
      · cases List.mem_singleton.mp mr'; rw [cond] at free; cases free
  | none =>
  have refuse (bad : ∀ t, ¬ M r t) : (false = true ↔ Usable s.catalog s.history.val scope now s.maximum m) :=
    no fun ⟨_, t, all⟩ => bad t (all r mem cond)
  obtain ⟨o, look, known⟩ := Lookup.key s.catalog r.permission.key
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, alloc.string.String.deref, alloc.string.String.as_str, bind_ok, look, core.option.Option.is_none]
  cases o with
  | none =>
    refine ⟨.done false, by simp, refuse fun t => ?_⟩
    rintro ⟨_, ps, ⟨e, hit, _⟩ | ⟨_, e⟩, ne, _⟩
    · exact known e hit.mem hit.1
    · exact ne e
  | some e =>
  obtain ⟨ts, _, targets, rfl, dom⟩ := Grants.domains r.binding
  obtain ⟨b, bind_, binds⟩ := requirement_binds scope ts
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, targets, bind_, bind_ok]
  cases b with
  | false =>
    refine ⟨.done false, by simp, refuse fun t => ?_⟩
    rintro ⟨⟨qs, dq, q, mq, reach⟩, _⟩
    cases (dom qs).mp dq
    exact Bool.noConfusion (binds.mpr ⟨q, mq, reach⟩)
  | true =>
  obtain ⟨ps, pat, pats⟩ := target_patterns s.catalog r.permission.key
  have empty : core.slice.Slice.is_empty ps = .ok ps.val.isEmpty := rfl
  simp only [↓reduceIte, pat, bind_ok, empty]
  by_cases ne : ps.val = []
  · refine ⟨.done false, by simp [ne], refuse fun t => ?_⟩
    rintro ⟨_, qs, hq, some_, _⟩
    exact some_ ((hq.unique pats).trans ne)
  have full : ps.val.isEmpty = false := by cases e : ps.val with | nil => exact (ne e).elim | cons => rfl
  obtain ⟨out, go, token⟩ := scope_slot s clean r.permission.key scope cs ps now
  simp only [full, Bool.false_eq_true, ↓reduceIte, go, bind_ok]
  have proves (t) : M r t ↔ out = some t := by
    refine Iff.trans ⟨?_, ?_⟩ (token t).symm
    · rintro ⟨_, qs, hq, _, holds⟩; cases Slice.val_inj (hq.unique pats); exact holds
    · exact fun holds => ⟨⟨ts, (dom ts).mpr rfl, binds.mp rfl⟩, ps, pats, ne, holds⟩
  have push (t : Std.Usize) (fits : shared = none ∨ shared = some t) (own : M r t) :
      ∀ r' ∈ m.requirements.val.take (i.val + 1), r'.condition = none → ∃ t', some t = some t' ∧ M r' t' := by
    rw [next]; intro r' mr' free
    rcases List.mem_append.mp mr' with mr' | mr'
    · obtain ⟨t', e', law⟩ := each r' mr' free
      rcases fits with e | e <;> rw [e] at e' <;> cases e'
      exact ⟨t, rfl, law⟩
    · cases List.mem_singleton.mp mr'; exact ⟨t, rfl, own⟩
  have more : true = true ↔ ∃ r' ∈ m.requirements.val.take (i.val + 1), r'.condition = none := yes ⟨r, by rw [next]; simp, cond⟩
  cases out with
  | none => exact ⟨.done false, rfl, refuse fun t h => by cases (proves t).mp h⟩
  | some t =>
  have own := (proves t).mpr rfl
  cases shared with
  | none => exact ⟨.cont (some t, true, ⟨i.val + 1, by omega⟩), rfl, ⟨by dsimp only; omega, more, fun _ _ => rfl, push t (.inl rfl) own⟩, by dsimp only; omega⟩
  | some prior =>
    by_cases same : prior = t
    · subst same
      exact ⟨.cont (some prior, true, ⟨i.val + 1, by omega⟩), by simp, ⟨by dsimp only; omega, more, fun _ _ => rfl, push prior (.inr rfl) own⟩, by dsimp only; omega⟩
    · have ne : (prior != t) = true := bne_iff_ne.mpr same
      refine ⟨.done false, by simp [ne], no ?_⟩
      rintro ⟨_, t', all⟩
      obtain ⟨r', mr', free⟩ := seen.mp (tied prior rfl)
      obtain ⟨t'', e, law⟩ := each r' mr' free
      cases e
      exact same ((law.unique (all r' (List.mem_of_mem_take mr') free)).trans ((all r mem cond).unique own))

/-- A listed method declares requirements, the ceiling leaves it available, and the evidence meets it throughout the scope. -/
def Listed (cat : descriptor.Catalog) (h : List client.Frame) (scope : name.Name) (now : freshness.Timestamp) (maximum : context.Profile) (ceiling : policy.Ceiling)
    (m : descriptor.Method) : Prop :=
  m.disposition = .Requirements ∧ Barred m ceiling none ∧ Usable cat h scope now maximum m

open Classical in
/-- **The listing is exact**: the methods the evidence proves throughout the scope, all of them, in catalog order. -/
theorem usable_methods (s : client.Advice) (clean : Clean s.history.val) (scope : name.Name) (cs : Canonical scope) (ceiling : policy.Ceiling) :
    ∃ out, client.Advice.usable_methods_at s scope ceiling = .ok out ∧
      out.val = (s.catalog.methods.val.filter fun m => decide (Listed s.catalog s.history.val scope s.now s.maximum ceiling m)).map (·.rpc) := by
  unfold client.Advice.usable_methods_at client.Advice.usable_methods_at_loop
  simp only [descriptor.Catalog.impl.methods, Vec.deref_eq, into_iter_eq_ok, bind_ok]
  refine collect (fun x => client.Advice.usable_methods_at_loop.body s.catalog s.history s.now s.maximum scope ceiling x.1 x.2)
    (Listed s.catalog s.history.val scope s.now s.maximum ceiling) (·.rpc) s.catalog.methods (fun out => rfl) fun m _ rest out small => ?_
  have fits := s.catalog.methods.bound
  have copy : { m with disposition := .Requirements } = m ↔ m.disposition = .Requirements := by
    constructor
    · intro e; rw [← e]
    · intro e; cases m; cases e; rfl
  simp only [client.Advice.usable_methods_at_loop.body, IteratorSliceIter.next_cons, bind_ok]
  cases d : m.disposition with
  | HandlerPolicy _ | Unimplemented | Undeclared =>
    exact ⟨out, by simp, by simp [Listed, d]⟩
  | Requirements =>
  obtain ⟨w, avail, bar⟩ := availability m ceiling
  obtain ⟨b, run, law⟩ := method_usable s clean m scope cs s.now
  simp only [↓reduceIte, copy.mpr d, avail, bind_ok]
  cases w with
  | some u =>
    refine ⟨out, rfl, ?_⟩
    have : ¬ Barred m ceiling none := fun h => by
      unfold Barred at h bar; rw [d] at h bar
      rcases h with ⟨_, h⟩ | ⟨nc, ⟨_, h⟩ | ⟨ne, _⟩⟩
      · cases h
      · cases h
      · rcases bar with ⟨c, _⟩ | ⟨_, ⟨e, _⟩ | ⟨_, h⟩⟩
        · exact nc c
        · exact ne e
        · cases h
    simp [Listed, this]
  | none =>
  simp only [answer, run, bind_ok]
  cases b with
  | false =>
    have : ¬ Usable s.catalog s.history.val scope s.now s.maximum m := fun h => Bool.noConfusion (law.mpr h)
    exact ⟨out, rfl, by simp [Listed, this]⟩
  | true =>
    refine ⟨⟨out.val ++ [m.rpc], by simp; omega⟩, ?_, by simp [Listed, d, bar, law.mp rfl]⟩
    simp only [↓reduceIte, textClone, bind_ok, alloc.vec.Vec.push_of_lt out m.rpc (by omega)]

#print axioms method_usable
#print axioms usable_methods
end AuthzProof.Advice
