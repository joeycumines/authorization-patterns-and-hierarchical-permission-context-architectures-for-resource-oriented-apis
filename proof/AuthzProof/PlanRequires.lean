module
public import AuthzProof.GuardsEnforced

/-! §4.3. **Every declared permission is in the plan.** A method declares its permissions with a place in the request to find the
    resource. For each one that applies to the message, the plan checks it on what the message names there, and in a batch on what each
    request names. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.PlanRequires
open Gives Binder GuardsEnforced
open scoped Classical

abbrev First : Std.Usize := ⟨0, by decide⟩

/-- Permission `r` is asked wherever it applies. `call` says it of a check of the call itself, `item` of a check of one request. When a
    permission of each request has no request to apply to, the call is checked for it, on nothing. -/
def Requires (m : request.Message) (d : descriptor.Method) (aliases : alias.Aliases) (r : descriptor.Requirement) (call : request.Check → Prop)
    (item : Std.Usize → request.Check → Prop) : Prop :=
  if r.binding.per_item then
    ∃ container count, SchemaRules.ContainerName r.binding container ∧ PositionsFor m d container count ∧
      (count.val = 0 → RequirementActive m d r First → call (UnboundCheck r)) ∧
      ∀ i : Std.Usize, i.val < count.val → RequirementActive m d r i →
        match SchemaRules.TargetPath r.binding.target with
        | none => item i (RootCheck r.permission)
        | some path => ∃ values, ItemValuesOf m d r.binding container i path values ∧ values.val ≠ [] ∧
            ∀ t ∈ values.val, ∃ c, BindsName AddressRead r.binding r.permission t aliases c ∧ item i c
  else RequirementActive m d r First → ∃ c, DirectCheck AddressRead m r.binding r.permission aliases c ∧ call c

theorem Requires.mono {m d aliases r} {call call' : request.Check → Prop} {item item' : Std.Usize → request.Check → Prop} (h : Requires m d aliases r call item)
    (f : ∀ c, call c → call' c) (g : r.binding.per_item = true → ∀ i c, item i c → item' i c) : Requires m d aliases r call' item' := by
  unfold Requires at h ⊢
  split at h
  · rename_i per
    rw [ite_eq_left per]
    obtain ⟨container, count, named, counted, none_, all⟩ := h
    refine ⟨container, count, named, counted, fun e on => f _ (none_ e on), fun i lt on => ?_⟩
    have := all i lt on
    split at this
    · exact g per _ _ this
    · obtain ⟨values, read, some_, each⟩ := this
      exact ⟨values, read, some_, fun t mt => let ⟨c, b, k⟩ := each t mt; ⟨c, b, g per _ _ k⟩⟩
  · rename_i one
    rw [ite_eq_right one]
    exact fun on => let ⟨c, b, k⟩ := h on; ⟨c, b, f _ k⟩

/-- Permission `r` is checked in the lists of checks `a`. -/
def Placed (m : request.Message) (d : descriptor.Method) (aliases : alias.Aliases) (r : descriptor.Requirement) (a : ChecksAndItems) : Prop :=
  Requires m d aliases r (fun c => Within c a.1.val) (fun i c => Checks true i.val c a.1.val a.2.val)

theorem Placed.kept {m d aliases r a b} (h : Placed m d aliases r a) (k : Kept a b) : Placed m d aliases r b :=
  h.mono (fun c w => k false 0 c w) fun _ i c w => k true i.val c w

/-- An item always gives a name to check, if only the empty one. -/
theorem values_some {m d b container i path values} (h : ItemValuesOf m d b container i path values) : values.val ≠ [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩ := h
  have pick {p : Prop} [Decidable p] {xs : List Str} {y : Str} (or : xs = [] → p) : (if p then xs ++ [y] else xs) ≠ [] := by
    split
    · simp
    · rename_i no; exact fun none_ => no (or none_)
  rw [e]; exact pick .inr

theorem slots_kept {relation : Str → request.Check → Prop} {texts : List Str} {i : Std.Usize} {ops : alloc.vec.Vec request.Check} {before after : alloc.vec.Vec request.Item}
    (h : SlotChecks relation texts i before.val after.val) : Kept (ops, before) (ops, after) ∧ ∀ t ∈ texts, ∃ c, relation t c ∧ Checks true i.val c ops.val after.val := by
  obtain ⟨it, here, added, checks, bound, grew, eq⟩ := h
  constructor
  · refine kept_grown (fun _ => id) fun j c w => ?_
    dsimp only at w ⊢
    rw [eq]; exact set_kept here (fun w => by change Within c checks.val; rw [grew]; exact w.append) w
  · have every : ∀ t ∈ texts, ∃ c ∈ added, relation t c := by
      clear grew
      induction bound with
      | none => nofun
      | next yes _ ih =>
        intro t mt
        rcases List.mem_cons.mp mt with rfl | mt
        · exact ⟨_, List.mem_cons_self, yes⟩
        · obtain ⟨c, mc, h⟩ := ih t mt; exact ⟨c, List.mem_cons_of_mem _ mc, h⟩
    intro t mt
    obtain ⟨c, mc, yes⟩ := every t mt
    refine ⟨c, yes, { it with checks }, ?_, c, ?_, rfl⟩
    · rw [eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]
    · change c ∈ checks.val; rw [grew]; exact List.mem_append_right _ mc

theorem reserved_kept {ops : alloc.vec.Vec request.Check} {xs ys : alloc.vec.Vec request.Item} {i : Std.Usize} (h : Reserved xs.val i (true, ys)) : Kept (ops, xs) (ops, ys) :=
  kept_grown (fun _ => id) fun _ _ ⟨it, at_, w⟩ => ⟨it, padded_kept h at_, w⟩

/-- One request: what the permission asks of it. -/
def OnItem (m : request.Message) (d : descriptor.Method) (r : descriptor.Requirement) (container : Str) (aliases : alias.Aliases) (a : ChecksAndItems) (i : Std.Usize) : Prop :=
  RequirementActive m d r i → match SchemaRules.TargetPath r.binding.target with
    | none => Checks true i.val (RootCheck r.permission) a.1.val a.2.val
    | some path => ∃ values, ItemValuesOf m d r.binding container i path values ∧ values.val ≠ [] ∧
        ∀ t ∈ values.val, ∃ c, BindsName AddressRead r.binding r.permission t aliases c ∧ Checks true i.val c a.1.val a.2.val

theorem OnItem.kept {m d r container aliases a b i} (h : OnItem m d r container aliases a i) (k : Kept a b) : OnItem m d r container aliases b i := fun on => by
  have := h on
  split at this
  · exact k _ _ _ this
  · obtain ⟨values, read, some_, each⟩ := this
    exact ⟨values, read, some_, fun t mt => let ⟨c, b, w⟩ := each t mt; ⟨c, b, k _ _ _ w⟩⟩

theorem item_checked {m d r container aliases i ops} {before after : alloc.vec.Vec request.Item} (h : ItemChecksOf m d r container i aliases before.val after.val) :
    Kept (ops, before) (ops, after) ∧ OnItem m d r container aliases (ops, after) i := by
  unfold ItemChecksOf at h
  unfold OnItem
  generalize SchemaRules.TargetPath r.binding.target = path at h ⊢
  cases path <;> dsimp only at h ⊢
  · obtain ⟨it, here, checks, grew, eq⟩ := h
    refine ⟨kept_grown (fun _ => id) fun j c w => ?_, fun _ => ?_⟩
    · dsimp only at w ⊢
      rw [eq]; exact set_kept here (fun w => by change Within c checks.val; rw [grew]; exact w.append) w
    · refine ⟨{ it with checks }, ?_, RootCheck r.permission, ?_, rfl⟩
      · rw [eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]
      · change _ ∈ checks.val; rw [grew]; exact List.mem_append_right _ List.mem_cons_self
  · obtain ⟨values, read, slots⟩ := h
    obtain ⟨kept, all⟩ := slots_kept (ops := ops) slots
    exact ⟨kept, fun _ => ⟨values, read, values_some read, all⟩⟩

theorem items_checked {m d r container aliases count i ops xs ys} (h : CollectItemsOf m d r container aliases count i xs ys) :
    ∀ {before after : alloc.vec.Vec request.Item}, before.val = xs → after.val = ys → Kept (ops, before) (ops, after) ∧
      ∀ j : Std.Usize, i.val ≤ j.val → j.val < count.val → OnItem m d r container aliases (ops, after) j := by
  induction h with
  | done stop =>
    intro before after e e'
    cases Slice.val_inj (e.trans e'.symm)
    exact ⟨.refl, fun j a b => (stop (Nat.lt_of_le_of_lt a b)).elim⟩
  | @step i next items padded filled out go inc res act actIff upd _ ih =>
    intro before after e e'
    subst e
    obtain ⟨rest, all⟩ := ih (before := filled) (after := after) rfl e'
    have here : Kept (ops, padded) (ops, filled) ∧ OnItem m d r container aliases (ops, filled) i := by
      split at upd
      · exact item_checked upd
      · rename_i no; subst upd; exact ⟨.refl, fun on => (no (actIff.mpr on)).elim⟩
    refine ⟨((reserved_kept res).trans here.1).trans rest, fun j a b => ?_⟩
    by_cases e : i = j
    · subst e; exact here.2.kept rest
    · refine all j ?_ b
      have : i.val ≠ j.val := fun h => e (UScalar.val_inj h)
      omega

theorem collected {m d r aliases a b} (h : CollectRequirementOf m d r aliases a b) : Kept a b ∧ Placed m d aliases r b := by
  unfold CollectRequirementOf at h
  unfold Placed Requires
  split at h
  · rename_i per
    rw [ite_eq_left per]
    obtain ⟨container, count, named, counted, h⟩ := h
    split at h
    · rename_i zero
      have none_ (i : Std.Usize) (lt : i.val < count.val) : False := by omega
      rcases h with ⟨_, ops, items⟩ | ⟨off, e⟩
      · refine ⟨kept_grown (fun _ w => by rw [ops]; exact w.append) fun _ _ w => by rw [items]; exact w, container, count, named, counted, fun _ _ => ?_, fun i lt => (none_ i lt).elim⟩
        rw [ops]; exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
      · subst e; exact ⟨.refl, container, count, named, counted, fun _ on => (off on).elim, fun i lt => (none_ i lt).elim⟩
    · rename_i more
      obtain ⟨ops, h⟩ := h
      obtain ⟨kept, all⟩ := items_checked (ops := b.1) h rfl rfl
      refine ⟨?_, container, count, named, counted, fun zero => (more zero).elim, fun i lt on => all i (Nat.zero_le _) lt on⟩
      have : a = (b.1, a.2) := by rw [ops]
      rw [this]; exact kept
  · rename_i one
    rw [ite_eq_right one]
    rcases h with ⟨_, c, binds, ops, items⟩ | ⟨off, e⟩
    · refine ⟨kept_grown (fun _ w => by rw [ops]; exact w.append) fun _ _ w => by rw [items]; exact w, fun _ => ⟨c, binds, ?_⟩⟩
      rw [ops]; exact ⟨c, List.mem_append_right _ List.mem_cons_self, rfl⟩
    · subst e; exact ⟨.refl, fun on => (off on).elim⟩

theorem all_collected {m d aliases rs a b} (h : Binder.Collected (fun r before after => CollectRequirementOf m d r aliases before after) rs a b) :
    Kept a b ∧ ∀ r ∈ rs, Placed m d aliases r b := by
  induction h with
  | ready => exact ⟨.refl, nofun⟩
  | check one _ ih =>
    obtain ⟨kept, here⟩ := collected one
    refine ⟨kept.trans ih.1, fun r mr => ?_⟩
    rcases List.mem_cons.mp mr with rfl | mr
    · exact here.kept ih.1
    · exact ih.2 r mr

/-- **Every declared permission that applies is checked.** A batch that names no request has nothing for the permissions of its requests
    to apply to; those of the call itself are checked all the same. -/
theorem plan_requires {m d aliases plan} (h : FullPlan d m aliases plan) (r) (mr : r ∈ d.requirements.val) (some_item : r.binding.per_item = true → ¬ IsEmptyBatch m d) :
    Placed m d aliases r (plan.operation, plan.items) := by
  obtain ⟨first, out, reqs, applied, call, kept⟩ := finished h
  have written : Kept first (out.2.1, out.2.2.1) := by
    unfold WriterAppliedOf at applied
    split at applied
    · subst applied; exact .refl
    · obtain ⟨_, _, loop⟩ := applied; exact (writer_loop loop).1
  have here := ((all_collected reqs).2 r mr).kept written
  by_cases per : r.binding.per_item = true
  · exact here.kept (kept (some_item per))
  · exact here.mono call fun yes => (per yes).elim

#print axioms plan_requires
end AuthzProof.PlanRequires
