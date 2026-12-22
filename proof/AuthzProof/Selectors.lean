module
public import AuthzProof.Laws

/-! Pointwise selector and credential-ceiling laws (§§3.2–3.3, 3.7), and
    static availability (§4.4) over the translated method representation. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Selectors

/-- A wildcard covers every type; a named type must agree in full. -/
def TypeMatches (resource : policy.ResourceType) (actual : Str) : Prop :=
  match resource with
  | .Any => True
  | .Exact expected => expected = actual

def Selects (s : policy.Selector) (perm : descriptor.Permission) (effect : policy.Effect) : Prop :=
  TypeMatches s.resource perm.resource_type ∧
    match s.action with
    | .Class cls => cls = perm.class ∧ (perm.explicit_only = false ∨ effect = .Forbid)
    | .Operation op => op = perm.operation

def LimitMatches (entry : policy.Limit) (perm : descriptor.Permission) : Prop :=
  entry.class = perm.class ∧ TypeMatches entry.resource perm.resource_type

def Permits (ceiling : policy.Ceiling) (perm : descriptor.Permission) : Prop :=
  match ceiling with
  | .Unrestricted => True
  | .Restricted entries => ∃ entry ∈ entries.val, LimitMatches entry perm

def ReadOnly (ceiling : policy.Ceiling) : Prop :=
  match ceiling with
  | .Unrestricted => False
  | .Restricted entries => ∀ entry ∈ entries.val, entry.class = .Read

theorem access_class_eq (a b : descriptor.AccessClass) :
    ∃ result, descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq a b = .ok result ∧
      (result = true ↔ a = b) := by
  cases a <;> cases b <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

theorem access_class_ne (a b : descriptor.AccessClass) :
    ∃ result, core.cmp.PartialEq.ne.trait_default
      descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass a b = .ok result ∧
      (result = true ↔ a ≠ b) := by
  cases a <;> cases b <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

theorem effect_eq (a b : policy.Effect) :
    ∃ result, policy.Effect.Insts.CoreCmpPartialEqEffect.eq a b = .ok result ∧
      (result = true ↔ a = b) := by
  cases a <;> cases b <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

theorem effect_ne (a b : policy.Effect) :
    ∃ result, core.cmp.PartialEq.ne.trait_default
      policy.Effect.Insts.CoreCmpPartialEqEffect a b = .ok result ∧
      (result = true ↔ a ≠ b) := by
  cases a <;> cases b <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

theorem method_effect_eq (a b : descriptor.MethodEffect) :
    ∃ result, descriptor.MethodEffect.Insts.CoreCmpPartialEqMethodEffect.eq a b = .ok result ∧
      (result = true ↔ a = b) := by
  cases a <;> cases b <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

theorem method_effect_ne (a b : descriptor.MethodEffect) :
    ∃ result, core.cmp.PartialEq.ne.trait_default
      descriptor.MethodEffect.Insts.CoreCmpPartialEqMethodEffect a b = .ok result ∧
      (result = true ↔ a ≠ b) := by
  cases a <;> cases b <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

private theorem ok_true_iff {computation : Result Bool} {p : Prop}
    (h : ∃ b, computation = .ok b ∧ (b = true ↔ p)) : computation = .ok true ↔ p := by
  obtain ⟨b, h, spec⟩ := h
  rw [h, Result.ok.injEq]
  exact spec

private theorem ok_false_iff {computation : Result Bool} {p : Prop}
    (h : ∃ b, computation = .ok b ∧ (b = true ↔ p)) : computation = .ok false ↔ ¬ p := by
  obtain ⟨b, h, spec⟩ := h
  cases b <;> simp_all

theorem resource_matches (eq : TextEquality) (resource : policy.ResourceType) (actual : Str) :
    ∃ b, policy.ResourceType.matches resource actual = .ok b ∧
      (b = true ↔ TypeMatches resource actual) := by
  cases resource with
  | Any => exact ⟨true, rfl, by simp [TypeMatches]⟩
  | Exact expected => exact ⟨_, eq expected actual, decide_eq_true_iff⟩

theorem selects (eq : TextEquality) (s : policy.Selector) (perm : descriptor.Permission)
    (effect : policy.Effect) :
    ∃ b, policy.Selector.selects s perm effect = .ok b ∧ (b = true ↔ Selects s perm effect) := by
  obtain ⟨b, hType, typeSpec⟩ := resource_matches eq s.resource perm.resource_type
  cases b with
  | false => exact ⟨false, by simp [policy.Selector.selects, hType], by simp [Selects, ← typeSpec]⟩
  | true =>
    obtain ⟨resource, action⟩ := s
    cases action with
    | Operation op =>
      refine ⟨decide (op = perm.operation), ?_, ?_⟩
      · simpa [policy.Selector.selects, hType] using eq op perm.operation
      · simp [Selects, ← typeSpec]
    | Class cls =>
      obtain ⟨b, hClass, classSpec⟩ := access_class_eq cls perm.class
      obtain ⟨e, hEffect, effectSpec⟩ := effect_eq effect .Forbid
      refine ⟨if b then if perm.explicit_only then e else true else false, ?_, ?_⟩
      · simp [policy.Selector.selects, hType, hClass]
        cases b <;> cases perm.explicit_only <;> simp [hEffect]
      · cases b <;> cases flag : perm.explicit_only <;>
          simp [Selects, ← typeSpec, ← classSpec, effectSpec, flag]

/-- All six classes use constructor equality; even a forbid does not select
    a different class. A permit of the same class excludes explicit-only operations. -/
theorem selects_class_iff (eq : TextEquality) (resource : policy.ResourceType)
    (cls : descriptor.AccessClass) (perm : descriptor.Permission) (effect : policy.Effect) :
    policy.Selector.selects ⟨resource, .Class cls⟩ perm effect = .ok true ↔
      TypeMatches resource perm.resource_type ∧ cls = perm.class ∧
        (perm.explicit_only = false ∨ effect = .Forbid) :=
  ok_true_iff (selects eq _ _ _)

/-- The operation arm is independent of class and of the explicit-only marker. -/
theorem selects_operation_iff (eq : TextEquality) (resource : policy.ResourceType)
    (op : Str) (perm : descriptor.Permission) (effect : policy.Effect) :
    policy.Selector.selects ⟨resource, .Operation op⟩ perm effect = .ok true ↔
      TypeMatches resource perm.resource_type ∧ op = perm.operation :=
  ok_true_iff (selects eq _ _ _)

open core.slice.iter

private theorem exists_mem_cons {p : α → Prop} (x : α) (xs : List α) :
    (∃ y ∈ x :: xs, p y) ↔ p x ∨ ∃ y ∈ xs, p y := by
  constructor
  · rintro ⟨y, hy, hp⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl hp
    · exact Or.inr ⟨y, hy, hp⟩
  · rintro (hp | ⟨y, hy, hp⟩)
    · exact ⟨x, List.mem_cons_self, hp⟩
    · exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

private theorem permits_runs (eq : TextEquality) (perm : descriptor.Permission)
    (entries : List policy.Limit) :
    ∃ n b, n ≤ entries.length + 1 ∧
      Runs (policy.Ceiling.permits_loop.body perm) ⟨entries⟩ n (.ok b) ∧
      (b = true ↔ ∃ entry ∈ entries, LimitMatches entry perm) := by
  induction entries with
  | nil => exact ⟨1, false, Nat.le_refl _, .done rfl, by simp⟩
  | cons entry entries ih =>
    obtain ⟨b, classEq, classSpec⟩ := access_class_eq entry.class perm.class
    obtain ⟨t, typeEq, typeSpec⟩ := resource_matches eq entry.resource perm.resource_type
    have step : policy.Ceiling.permits_loop.body perm ⟨entry :: entries⟩ =
        .ok (if b && t then .done true else .cont ⟨entries⟩) := by
      cases b <;> cases t <;> simp [policy.Ceiling.permits_loop.body, classEq, typeEq]
    have hit : (b && t) = true ↔ LimitMatches entry perm := by
      simp [LimitMatches, classSpec, typeSpec]
    cases h : b && t with
    | true =>
      refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simpa [h] using step
      · simp [← hit, h]
    | false =>
      obtain ⟨n, result, bound, run, spec⟩ := ih
      refine ⟨n + 1, result, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simpa [h] using step
      · simp [← hit, h, spec]

theorem permits (eq : TextEquality) (ceiling : policy.Ceiling) (perm : descriptor.Permission) :
    ∃ b, policy.Ceiling.permits ceiling perm = .ok b ∧ (b = true ↔ Permits ceiling perm) := by
  cases ceiling with
  | Unrestricted => exact ⟨true, rfl, by simp [Permits]⟩
  | Restricted entries =>
    obtain ⟨n, b, bound, run, spec⟩ := permits_runs eq perm entries.val
    exact ⟨b, run.iterate_eq bound, spec⟩

private theorem read_only_runs (entries : List policy.Limit) :
    ∃ n b, n ≤ entries.length + 1 ∧
      Runs policy.Ceiling.read_only_loop.body ⟨entries⟩ n (.ok b) ∧
      (b = true ↔ ∀ entry ∈ entries, entry.class = .Read) := by
  induction entries with
  | nil => exact ⟨1, true, Nat.le_refl _, .done rfl, by simp⟩
  | cons entry entries ih =>
    obtain ⟨b, classNe, classSpec⟩ := access_class_ne entry.class .Read
    have step : policy.Ceiling.read_only_loop.body ⟨entry :: entries⟩ =
        .ok (if b then .done false else .cont ⟨entries⟩) := by
      cases b <;> simp [policy.Ceiling.read_only_loop.body, classNe]
    cases b with
    | true =>
      exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done step,
        by simp [classSpec.mp rfl]⟩
    | false =>
      obtain ⟨n, result, bound, run, spec⟩ := ih
      have isRead : entry.class = .Read :=
        Classical.byContradiction fun ne => Bool.noConfusion (classSpec.mpr ne)
      exact ⟨n + 1, result, Nat.succ_le_succ bound, .cont step run, by simp [spec, isRead]⟩

theorem read_only (ceiling : policy.Ceiling) :
    ∃ b, policy.Ceiling.read_only ceiling = .ok b ∧ (b = true ↔ ReadOnly ceiling) := by
  cases ceiling with
  | Unrestricted => exact ⟨false, rfl, by simp [ReadOnly]⟩
  | Restricted entries =>
    obtain ⟨n, b, bound, run, spec⟩ := read_only_runs entries.val
    exact ⟨b, run.iterate_eq bound, spec⟩

theorem permits_single_class_iff (eq : TextEquality) (entry : policy.Limit)
    (perm : descriptor.Permission) :
    policy.Ceiling.permits (.Restricted ⟨[entry], by exact (show 1 < _ by decide)⟩) perm = .ok true ↔
      entry.class = perm.class ∧ TypeMatches entry.resource perm.resource_type := by
  simpa [Permits, LimitMatches] using
    (ok_true_iff (permits eq (.Restricted ⟨[entry], by exact (show 1 < _ by decide)⟩) perm))

theorem empty_read_only : policy.Ceiling.read_only (.Restricted (alloc.vec.Vec.new _)) =
    .ok true := rfl

theorem unrestricted_not_read_only : policy.Ceiling.read_only .Unrestricted = .ok false := rfl

/-- Emptiness is characterized over all permission values, irrespective of
    which permissions a particular registered service declares. -/
theorem deny_all_iff_empty (eq : TextEquality) (ceiling : policy.Ceiling) :
    (∀ perm, policy.Ceiling.permits ceiling perm = .ok false) ↔
      ceiling = .Restricted (alloc.vec.Vec.new _) := by
  constructor
  · intro denies
    let empty : Str := Str.ofBytes []
    cases ceiling with
    | Unrestricted => cases denies ⟨empty, empty, empty, .Read, false⟩
    | Restricted entries =>
      cases h : entries.val with
      | nil => exact congrArg policy.Ceiling.Restricted (Slice.val_inj h)
      | cons head tail =>
        let resource : Str := match head.resource with
          | .Any => empty
          | .Exact named => named
        let perm : descriptor.Permission := ⟨empty, resource, empty, head.class, false⟩
        have matchHead : TypeMatches head.resource resource := by
          cases ht : head.resource <;> simp [TypeMatches, resource, ht]
        have admitted : Permits (.Restricted entries) perm :=
          ⟨head, h.symm ▸ List.mem_cons_self, rfl, matchHead⟩
        exact ((ok_false_iff (permits eq _ perm)).mp (denies perm) admitted).elim
  · rintro rfl perm
    rfl

theorem deny_all_and_read_only_iff_empty (eq : TextEquality) (ceiling : policy.Ceiling) :
    ((∀ perm, policy.Ceiling.permits ceiling perm = .ok false) ∧
      policy.Ceiling.read_only ceiling = .ok true) ↔
      ceiling = .Restricted (alloc.vec.Vec.new _) := by
  constructor
  · exact fun h => (deny_all_iff_empty eq ceiling).mp h.1
  · intro h
    exact ⟨(deny_all_iff_empty eq ceiling).mpr h, h.symm ▸ empty_read_only⟩

def OutsideCeiling (requirements : List descriptor.Requirement) (ceiling : policy.Ceiling) : Prop :=
  ∃ req ∈ requirements, req.condition = none ∧ ¬ Permits ceiling req.permission

def CeilingExcluded (method : descriptor.Method) (ceiling : policy.Ceiling) : Prop :=
  method.disposition = .Requirements ∧ OutsideCeiling method.requirements.val ceiling

def EffectExcluded (effect : descriptor.MethodEffect) (ceiling : policy.Ceiling) : Prop :=
  ReadOnly ceiling ∧ effect ≠ .ReadOnly

def UnknownOrUnsafe (method : descriptor.Method) (ceiling : policy.Ceiling) : Prop :=
  ReadOnly ceiling ∧ (method.disposition = .Undeclared ∨ method.effect ≠ .ReadOnly)

def Excluded (method : descriptor.Method) (ceiling : policy.Ceiling) : Prop :=
  method.disposition = .Unimplemented ∨ CeilingExcluded method ceiling ∨
    UnknownOrUnsafe method ceiling

/-- The first applicable reason wins: unimplemented, ceiling, then effect. -/
def ExclusionReason (method : descriptor.Method) (ceiling : policy.Ceiling) :
    client.Unavailable → Prop
  | .Unimplemented => method.disposition = .Unimplemented
  | .Ceiling => CeilingExcluded method ceiling
  | .Effect => method.disposition ≠ .Unimplemented ∧ ¬ CeilingExcluded method ceiling ∧
      UnknownOrUnsafe method ceiling

private def Screened (outside blockedEffect : Prop)
    (outcome : core.result.Result Unit client.Unavailable) : Prop :=
  ∀ reason, outcome = .Err reason ↔
    match reason with
    | .Unimplemented => False
    | .Ceiling => outside
    | .Effect => ¬ outside ∧ blockedEffect

private theorem unconditional_runs (eq : TextEquality) (method : descriptor.Method)
    (ceiling : policy.Ceiling) :
    ∀ k (r : Std.Usize), method.requirements.val.length - r.val = k →
      ∃ n b, n ≤ k + 1 ∧
        Runs (client.unconditional_ceiling_denies_loop.body method ceiling) r n (.ok b) ∧
        (b = true ↔ OutsideCeiling (method.requirements.val.drop r.val) ceiling) := by
  intro k
  induction k with
  | zero =>
    intro r hk
    have hge : method.requirements.val.length ≤ r.val := by omega
    have hlt : ¬ (r < alloc.vec.Vec.len method.requirements) := by
      show ¬ (r.val < method.requirements.len.val)
      rw [alloc.vec.Vec.len_val]; omega
    have hdrop : method.requirements.val.drop r.val = [] := List.drop_eq_nil_of_le hge
    refine ⟨1, false, Nat.le_refl _, .done ?_, ?_⟩
    · simp [client.unconditional_ceiling_denies_loop.body, hlt]
    · simp [OutsideCeiling, hdrop]
  | succ k ih =>
    intro r hk
    have hltNat : r.val < method.requirements.val.length := by omega
    have hlt : r < alloc.vec.Vec.len method.requirements := by
      change r.val < method.requirements.len.val
      simpa using hltNat
    have hroom : r.val + 1 < UScalarTy.Usize.size := by
      have := method.requirements.bound
      omega
    let r1 : Std.Usize := ⟨r.val + 1, hroom⟩
    have hadd := UScalar.add_of_lt r (⟨1, by decide⟩ : Std.Usize) hroom
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.Requirement)
        method.requirements r = .ok (method.requirements.val[r.val]'hltNat) := by
      rw [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt _ _ hltNat
    let req := method.requirements.val[r.val]'hltNat
    have hdrop : method.requirements.val.drop r.val = req :: method.requirements.val.drop r1.val :=
      List.drop_eq_getElem_cons hltNat
    obtain ⟨b, permitEq, permitSpec⟩ := permits eq ceiling req.permission
    by_cases passes : req.condition = none → Permits ceiling req.permission
    · obtain ⟨n, res, bound, run, spec⟩ := ih r1 (by simp [r1]; omega)
      have step : client.unconditional_ceiling_denies_loop.body method ceiling r = .ok (.cont r1) := by
        by_cases unconditional : req.condition = none
        · simp [client.unconditional_ceiling_denies_loop.body, hlt, hidx, req, unconditional,
            permitEq, permitSpec.mpr (passes unconditional), hadd, r1]
        · have conditional : core.option.Option.is_none req.condition = false := by
            cases h : req.condition <;> simp_all
          simp [client.unconditional_ceiling_denies_loop.body, hlt, hidx, req, conditional, hadd, r1]
      refine ⟨n + 1, res, Nat.succ_le_succ bound, .cont step run, ?_⟩
      have headPasses : ¬ (req.condition = none ∧ ¬ Permits ceiling req.permission) :=
        fun ⟨unconditional, denied⟩ => denied (passes unconditional)
      simpa [hdrop, OutsideCeiling, exists_mem_cons, headPasses] using spec
    · have unconditional : req.condition = none :=
        Classical.byContradiction fun h => passes (fun h' => (h h').elim)
      have denied : ¬ Permits ceiling req.permission := fun h => passes (fun _ => h)
      have isFalse : b = false := by cases b <;> simp_all
      refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [client.unconditional_ceiling_denies_loop.body, hlt, hidx, req, unconditional,
          permitEq, isFalse]
      · simp [hdrop, OutsideCeiling, unconditional, denied]

private theorem unconditional_spec (eq : TextEquality) (method : descriptor.Method)
    (ceiling : policy.Ceiling) :
    ∃ b, client.unconditional_ceiling_denies method ceiling (⟨0, by decide⟩ : Std.Usize) = .ok b ∧
      (b = true ↔ OutsideCeiling method.requirements.val ceiling) := by
  obtain ⟨n, b, bound, run, spec⟩ :=
    unconditional_runs eq method ceiling method.requirements.val.length ⟨0, by decide⟩ (by simp)
  have hloop : client.unconditional_ceiling_denies_loop method ceiling ⟨0, by decide⟩ = .ok b := by
    unfold client.unconditional_ceiling_denies_loop
    have hbound : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      have := method.requirements.bound
      simp [LoopBound.steps]
      omega
    exact run.iterate_eq hbound
  exact ⟨b, hloop, by simpa using spec⟩

private theorem availability_witness (eq : TextEquality) (method : descriptor.Method)
    (ceiling : policy.Ceiling) :
    ∃ outcome, client.Method.availability method ceiling = .ok outcome ∧
      ∀ reason, outcome = .Err reason ↔ ExclusionReason method ceiling reason := by
  obtain ⟨ro, readEq, readSpec⟩ := read_only ceiling
  obtain ⟨other, effectNe, effectSpec⟩ := method_effect_ne method.effect .ReadOnly
  cases h : method.disposition with
  | Unimplemented =>
    refine ⟨.Err .Unimplemented, by simp [client.Method.availability, h], ?_⟩
    intro reason
    cases reason <;> simp [ExclusionReason, CeilingExcluded, h]
  | Requirements =>
    obtain ⟨denied, deniedEq, deniedSpec⟩ := unconditional_spec eq method ceiling
    cases denied with
    | true =>
      refine ⟨.Err .Ceiling, by simp [client.Method.availability, h, deniedEq], ?_⟩
      intro reason
      cases reason <;> simp [ExclusionReason, CeilingExcluded, h, deniedSpec.mp rfl]
    | false =>
      have notOutside : ¬ OutsideCeiling method.requirements.val ceiling := by
        intro hc; exact Bool.false_ne_true (deniedSpec.mpr hc)
      cases ro with
      | false =>
        refine ⟨.Ok (), by simp [client.Method.availability, h, deniedEq, readEq], ?_⟩
        intro reason
        cases reason <;> simp [ExclusionReason, CeilingExcluded, UnknownOrUnsafe, h, notOutside, ← readSpec]
      | true =>
        cases other with
        | false =>
          refine ⟨.Ok (), by simp [client.Method.availability, h, deniedEq, readEq, effectNe], ?_⟩
          intro reason
          cases reason <;> simp [ExclusionReason, CeilingExcluded, UnknownOrUnsafe, h, notOutside, ← effectSpec]
        | true =>
          refine ⟨.Err .Effect, by simp [client.Method.availability, h, deniedEq, readEq, effectNe], ?_⟩
          intro reason
          cases reason <;> simp [ExclusionReason, CeilingExcluded, UnknownOrUnsafe, h, notOutside, ← readSpec, ← effectSpec]
  | Undeclared =>
    cases ro with
    | false =>
      refine ⟨.Ok (), by simp [client.Method.availability, h, readEq], ?_⟩
      intro reason
      cases reason <;> simp [ExclusionReason, CeilingExcluded, UnknownOrUnsafe, h, ← readSpec]
    | true =>
      refine ⟨.Err .Effect, by cases other <;>
        simp [client.Method.availability, h, readEq, effectNe], ?_⟩
      intro reason
      cases reason <;> simp [ExclusionReason, CeilingExcluded, UnknownOrUnsafe, h, ← readSpec]
  | HandlerPolicy _ =>
    cases ro with
    | false =>
      refine ⟨.Ok (), by simp [client.Method.availability, h, readEq], ?_⟩
      intro reason
      cases reason <;> simp [ExclusionReason, CeilingExcluded, UnknownOrUnsafe, h, ← readSpec]
    | true =>
      cases other with
      | false =>
        refine ⟨.Ok (), by simp [client.Method.availability, h, readEq, effectNe], ?_⟩
        intro reason
        cases reason <;> simp [ExclusionReason, CeilingExcluded, UnknownOrUnsafe, h, ← effectSpec]
      | true =>
        refine ⟨.Err .Effect, by simp [client.Method.availability, h, readEq, effectNe], ?_⟩
        intro reason
        cases reason <;> simp [ExclusionReason, CeilingExcluded, UnknownOrUnsafe, h, ← readSpec, ← effectSpec]

private theorem exclusion_reason_iff (method : descriptor.Method) (ceiling : policy.Ceiling) :
    (∃ reason, ExclusionReason method ceiling reason) ↔ Excluded method ceiling := by
  constructor
  · rintro ⟨reason, h⟩
    cases reason with
    | Unimplemented => exact Or.inl h
    | Ceiling => exact Or.inr (Or.inl h)
    | Effect => exact Or.inr (Or.inr h.2.2)
  · rintro (unimplemented | outside | effect)
    · exact ⟨.Unimplemented, unimplemented⟩
    · exact ⟨.Ceiling, outside⟩
    · by_cases unimplemented : method.disposition = .Unimplemented
      · exact ⟨.Unimplemented, unimplemented⟩
      · by_cases outside : CeilingExcluded method ceiling
        · exact ⟨.Ceiling, outside⟩
        · exact ⟨.Effect, unimplemented, outside, effect⟩

/-- The outer result always succeeds. Its inner result gives availability or
    exactly one static exclusion reason, without any request or policy state. -/
theorem availability (eq : TextEquality) (method : descriptor.Method) (ceiling : policy.Ceiling) :
    ∃ outcome, client.Method.availability method ceiling = .ok outcome ∧
      (outcome = .Ok () ↔ ¬ Excluded method ceiling) ∧
      (∀ reason, outcome = .Err reason ↔ ExclusionReason method ceiling reason) := by
  obtain ⟨outcome, result, reasonSpec⟩ := availability_witness eq method ceiling
  refine ⟨outcome, result, ?_, reasonSpec⟩
  rw [← exclusion_reason_iff]
  cases outcome with
  | Ok value =>
    cases value
    constructor
    · rintro _ ⟨reason, h⟩
      cases (reasonSpec reason).mpr h
    · intro _
      rfl
  | Err reason =>
    constructor
    · intro h
      cases h
    · intro h
      exact (h ⟨reason, (reasonSpec reason).mp rfl⟩).elim

theorem availability_reason (eq : TextEquality) (method : descriptor.Method)
    (ceiling : policy.Ceiling) (reason : client.Unavailable) :
    client.Method.availability method ceiling = .ok (.Err reason) ↔
      ExclusionReason method ceiling reason := by
  obtain ⟨outcome, result, _, reasonSpec⟩ := availability eq method ceiling
  rw [result, Result.ok.injEq, reasonSpec]

theorem availability_excluded (eq : TextEquality) (method : descriptor.Method)
    (ceiling : policy.Ceiling) :
    (∃ reason, client.Method.availability method ceiling = .ok (.Err reason)) ↔
      Excluded method ceiling := by
  simpa only [availability_reason eq method ceiling] using exclusion_reason_iff method ceiling

theorem availability_available (eq : TextEquality) (method : descriptor.Method)
    (ceiling : policy.Ceiling) :
    client.Method.availability method ceiling = .ok (.Ok ()) ↔ ¬ Excluded method ceiling := by
  obtain ⟨outcome, result, available, _⟩ := availability eq method ceiling
  rw [result, Result.ok.injEq, available]

section

-- Closed controls use the fixed type strings a.io/Widget and b.io/Widget.
private def widget : Str :=
  (Str.ofBytes [97, 46, 105, 111, 47, 87, 105, 100, 103, 101, 116])

private def otherWidget : Str :=
  (Str.ofBytes [98, 46, 105, 111, 47, 87, 105, 100, 103, 101, 116])

private def expunge : descriptor.Permission :=
  { key := (Str.ofBytes [119, 105, 100, 103, 101, 116, 115, 46, 101, 120, 112, 117, 110, 103, 101])
    resource_type := widget
    operation := (Str.ofBytes [101, 120, 112, 117, 110, 103, 101])
    «class» := .Delete
    explicit_only := true }

private def emptyRestriction : policy.Ceiling := .Restricted (alloc.vec.Vec.new _)

private def deleteOther : policy.Ceiling := .Restricted ⟨[⟨.Exact otherWidget, .Delete⟩], by decide⟩

private def deleteEither : policy.Ceiling :=
  .Restricted ⟨[⟨.Exact otherWidget, .Delete⟩, ⟨.Exact widget, .Delete⟩], by decide⟩

example : policy.ResourceType.matches (.Exact widget) widget = .ok true := rfl
example : policy.ResourceType.matches (.Exact widget) otherWidget = .ok false := rfl
example : policy.Selector.selects ⟨.Any, .Class .Delete⟩ expunge .Permit = .ok false := rfl
example : policy.Selector.selects ⟨.Any, .Class .Delete⟩ expunge .Forbid = .ok true := rfl
example : policy.Selector.selects ⟨.Any, .Class .Admin⟩ expunge .Forbid = .ok false := rfl
example :
    policy.Selector.selects ⟨.Exact widget, .Operation expunge.operation⟩ expunge .Permit =
      .ok true := rfl
example :
    policy.Selector.selects
      ⟨.Exact widget, .Operation (Str.ofBytes [100, 101, 108, 101, 116, 101])⟩
      expunge .Permit = .ok false := rfl

example : emptyRestriction.permits expunge = .ok false := rfl
example : policy.Ceiling.permits .Unrestricted expunge = .ok true := rfl
example : deleteOther.permits expunge = .ok false := rfl
example : deleteEither.permits expunge = .ok true := rfl
example : policy.Ceiling.read_only (.Restricted ⟨[⟨.Any, .Read⟩], by decide⟩) = .ok true := rfl
example :
    policy.Ceiling.read_only (.Restricted ⟨[⟨.Any, .Read⟩, ⟨.Exact widget, .Delete⟩], by decide⟩) =
      .ok false := rfl

private def method (disposition : descriptor.Disposition) (effect : descriptor.MethodEffect)
    (requirements : alloc.vec.Vec descriptor.Requirement) : descriptor.Method :=
  { rpc := (Str.ofBytes [69, 120, 112, 117, 110, 103, 101, 87, 105, 100, 103, 101, 116])
    input := Str.ofBytes []
    disposition, effect, requirements
    address := none
    batch := none
    item_filter := none
    server_streaming := false
    writer := none }

private def unconditional : descriptor.Requirement :=
  ⟨expunge, ⟨.Root, alloc.vec.Vec.new _, false, alloc.vec.Vec.new _⟩, none⟩

private def conditional : descriptor.Requirement :=
  { unconditional with condition := some (Str.ofBytes [102, 111, 114, 99, 101]) }

private def destructive : descriptor.Method :=
  method .Requirements .Destructive ⟨[unconditional], by decide⟩

private def conditionalDestructive : descriptor.Method :=
  method .Requirements .Destructive ⟨[conditional], by decide⟩

-- The same inadmissible permission is skipped when conditional. Its method's
-- effect still counts, and unimplemented takes precedence over both checks.
example : client.Method.availability destructive deleteOther = .ok (.Err .Ceiling) := rfl
example : client.Method.availability conditionalDestructive deleteOther = .ok (.Ok ()) := rfl
example : client.Method.availability destructive .Unrestricted = .ok (.Ok ()) := rfl
example : client.Method.availability destructive emptyRestriction = .ok (.Err .Ceiling) := rfl
example :
    client.Method.availability conditionalDestructive emptyRestriction = .ok (.Err .Effect) := rfl
example :
    client.Method.availability { destructive with requirements := ⟨[conditional, unconditional], by decide⟩ }
      emptyRestriction = .ok (.Err .Ceiling) := rfl
example :
    client.Method.availability { destructive with disposition := .Unimplemented }
      emptyRestriction = .ok (.Err .Unimplemented) := rfl
example :
    client.Method.availability (method (.HandlerPolicy widget) .Unknown (alloc.vec.Vec.new _))
      emptyRestriction = .ok (.Err .Effect) := rfl

-- No effect override can make an undeclared method eligible.
example :
    client.Method.availability (method .Undeclared .Unknown (alloc.vec.Vec.new _))
      emptyRestriction = .ok (.Err .Effect) := rfl
example :
    client.Method.availability (method .Undeclared .ReadOnly (alloc.vec.Vec.new _))
      emptyRestriction = .ok (.Err .Effect) := rfl

#reduce policy.ResourceType.matches (.Exact widget) otherWidget
#reduce policy.Selector.selects ⟨.Any, .Class .Delete⟩ expunge .Permit
#reduce policy.Selector.selects ⟨.Any, .Class .Delete⟩ expunge .Forbid
#reduce deleteEither.permits expunge
#reduce emptyRestriction.read_only
#reduce client.Method.availability conditionalDestructive deleteOther
#reduce client.Method.availability destructive emptyRestriction
#reduce client.Method.availability conditionalDestructive emptyRestriction

end

#print axioms policy.ResourceType.matches
#print axioms policy.Selector.selects
#print axioms policy.Ceiling.permits
#print axioms policy.Ceiling.read_only
#print axioms client.Method.availability
#print axioms access_class_eq
#print axioms access_class_ne
#print axioms effect_eq
#print axioms effect_ne
#print axioms method_effect_eq
#print axioms method_effect_ne
#print axioms resource_matches
#print axioms selects
#print axioms selects_class_iff
#print axioms selects_operation_iff
#print axioms permits
#print axioms permits_single_class_iff
#print axioms read_only
#print axioms empty_read_only
#print axioms unrestricted_not_read_only
#print axioms deny_all_iff_empty
#print axioms deny_all_and_read_only_iff_empty
#print axioms availability
#print axioms availability_reason
#print axioms availability_excluded
#print axioms availability_available

end AuthzProof.Selectors
