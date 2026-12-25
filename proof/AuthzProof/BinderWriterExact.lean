module
public import AuthzProof.BinderWriterInput
public import AuthzProof.BinderWriterLaw
public import AuthzProof.BinderWriteNames
public import AuthzProof.BinderWriteTrace
public import AuthzProof.GuardsSelect

/-! Exact writer application (§4.5):
    `writer_names_exact`, `writer_item_count_exact`, `apply_writer_guards_exact`,
    `apply_writer_names_exact`, `apply_writer_step_exact`, `apply_writer_exact`,
    and the `Binder.WriterLaw` instance `writer_law`. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Gives

/-! ## Clone and guard-count helpers -/

private theorem atom_clone (a : domain.Atom) : domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]

private theorem pattern_clone (p : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  have atoms : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => atom_clone a
  simp [domain.Pattern.Insts.CoreCloneClone.clone, atoms]

private theorem patterns_clone (ps : alloc.vec.Vec domain.Pattern) :
    alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone ps = .ok ps :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr fun p _ => pattern_clone p

private theorem strings_clone (ss : alloc.vec.Vec Str) :
    alloc.vec.CloneVec.clone alloc.string.CloneString ss = .ok ss :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr fun s _ => textClone s

theorem firsts_length_le : ∀ (ps : List descriptor.Permission),
    (GuardRules.firsts ps).length ≤ ps.length
  | [] => Nat.le_refl 0
  | _ :: ps =>
    Nat.succ_le_succ (Nat.le_trans (List.length_filter_le ..) (firsts_length_le ps))

theorem firsts_mem : ∀ {ps : List descriptor.Permission} {g},
    g ∈ GuardRules.firsts ps → g ∈ ps
  | [], _, h => by cases h
  | _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (firsts_mem (List.mem_filter.mp h').1)

private theorem filterMap_zipIdx_guards (i : Nat) :
    ∀ (xs : List descriptor.WriteField) (k : Nat),
      ((xs.zipIdx k).filterMap (fun p =>
        (if p.1.excluded then none else some ((i, p.2), p.1)).bind fun q =>
          q.2.guard.map fun g => (q.1, g))).length ≤
      (xs.filterMap (·.guard)).length
  | [], _ => Nat.le_refl 0
  | x :: xs, k => by
    simp only [List.zipIdx_cons, List.filterMap_cons]
    have ih := filterMap_zipIdx_guards i xs (k + 1)
    cases he : x.excluded <;> cases hg : x.guard <;>
      simp only [hg, Bool.false_eq_true, ite_false, ite_true, Option.bind_none, Option.bind_some,
        Option.map_none, Option.map_some, List.length_cons] <;>
      omega

private theorem declared_zipIdx_le :
    ∀ (ms : List GuardsTotal.Members) (k : Nat),
      ((ms.zipIdx k).flatMap fun (members, i) =>
        (members.val.zipIdx.filterMap fun (m, at_) =>
          if m.excluded then none else some ((i, at_), m)).filterMap
          fun (at_, m) => m.guard.map fun g => (at_, g)).length ≤
      (SchemaRules.AllGuards ms).length
  | [], _ => Nat.le_refl 0
  | m :: ms, k => by
    simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, SchemaRules.AllGuards]
    have head_le : (((m.val.zipIdx.filterMap fun (f, at_) =>
        if f.excluded then none else some ((k, at_), f)).filterMap
        fun (at_, f) => f.guard.map fun g => (at_, g)).length) ≤
        (m.val.filterMap (·.guard)).length := by
      have hfm : ∀ (ys : List (descriptor.WriteField × Nat)),
          ((ys.filterMap fun (f, at_) =>
            if f.excluded then none else some ((k, at_), f)).filterMap
            fun (at_, f) => f.guard.map fun g => (at_, g)) =
          ys.filterMap fun p =>
            (if p.1.excluded then none else some ((k, p.2), p.1)).bind fun q =>
              q.2.guard.map fun g => (q.1, g) := by
        intro ys
        induction ys with
        | nil => rfl
        | cons y ys ih =>
          rcases y with ⟨yf, yn⟩
          simp only [List.filterMap_cons]
          cases he : yf.excluded
          · cases hg : yf.guard <;>
              simp [hg, ih]
          · simp [ih]
      rw [hfm]
      exact filterMap_zipIdx_guards k m.val 0
    have tail_le := declared_zipIdx_le ms (k + 1)
    exact Nat.add_le_add head_le tail_le

theorem declared_length_le (ms : List GuardsTotal.Members) :
    (GuardRules.declared ms).length ≤ (SchemaRules.AllGuards ms).length := by
  have heq : GuardRules.declared ms =
      (ms.zipIdx 0).flatMap fun (members, i) =>
        (members.val.zipIdx.filterMap fun (m, at_) =>
          if m.excluded then none else some ((i, at_), m)).filterMap
          fun (at_, m) => m.guard.map fun g => (at_, g) := by
    unfold GuardRules.declared GuardRules.writable
    simp only [List.filterMap_flatMap]
  rw [heq]
  exact declared_zipIdx_le ms 0

theorem triggered_guards_le {w : descriptor.Writer} {s : GuardRules.Asked} {r : guards.Writes}
    (h : GuardRules.Triggered w s r) :
    r.guards.val.length ≤ (SchemaRules.AllGuards w.shape.messages.val).length := by
  rw [h.guards]
  calc (GuardRules.firsts _).length
      ≤ (((GuardRules.declared w.shape.messages.val).filter _).map (·.2)).length := firsts_length_le _
    _ = ((GuardRules.declared w.shape.messages.val).filter _).length := List.length_map _
    _ ≤ (GuardRules.declared w.shape.messages.val).length := List.length_filter_le ..
    _ ≤ (SchemaRules.AllGuards w.shape.messages.val).length := declared_length_le _

theorem triggered_guards_mem {w : descriptor.Writer} {s : GuardRules.Asked} {r : guards.Writes}
    (h : GuardRules.Triggered w s r) :
    ∀ g ∈ r.guards.val, ∃ ms ∈ w.shape.messages.val, ∃ f ∈ ms.val, f.guard = some g := by
  intro g hg
  rw [h.guards] at hg
  have h1 := firsts_mem hg
  obtain ⟨⟨⟨i, j⟩, g'⟩, hmem, rfl⟩ := List.mem_map.mp h1
  have hdecl := (List.mem_filter.mp hmem).1
  unfold GuardRules.declared at hdecl
  obtain ⟨⟨⟨i', j'⟩, f⟩, hw, hfg⟩ := List.mem_filterMap.mp hdecl
  obtain ⟨hhold, _⟩ := GuardRules.mem_writable_iff.mp hw
  obtain ⟨ms, hms, hf⟩ := hhold
  cases hg_eq : f.guard with
  | none => simp [hg_eq] at hfg
  | some g0 =>
    simp [hg_eq] at hfg
    cases hfg.2
    exact ⟨ms, List.mem_of_getElem? hms, f, List.mem_of_getElem? hf, hg_eq⟩

/-! ## Writer preconditions -/

structure WriterReady (m : request.Message) (d : descriptor.Method) (aliases : alias.Aliases) (cap : Nat) : Prop where
  sound : BindingReads.Sound m
  targets : PlanNames.Targets aliases
  batchItems : ∀ cfg, d.batch = some cfg →
    Utf8Valid cfg.items.bytes.val ∧ cfg.items.bytes.val.length + 2 < UScalarTy.Usize.size
  batchCap : Standard d .BatchUpdate → 1 ≤ cap
  primaryKey : ∀ key, Enforcement.Primary d key → key.bytes.val.length ≤ Storage.userEnd
  writer : ∀ w, d.writer = some w →
    GuardsTotal.Grounded w.shape.messages.val ∧
    BindingReads.Named w ∧
    Utf8Valid w.body.bytes.val ∧
    w.body.bytes.val.length + w.body.bytes.val.length + 12 < UScalarTy.Usize.size ∧
    w.body.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax ∧
    (∀ p, PathOf w.binding p →
      Utf8Valid p.bytes.val ∧
      p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length + max 8 w.body.bytes.val.length + 10 < UScalarTy.Usize.size ∧
      p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) ∧
    w.binding.wildcard_variables.val.length + 256 < UScalarTy.Usize.size ∧
    (∀ ms ∈ w.shape.messages.val, ∀ f ∈ ms.val, ∀ g, f.guard = some g →
      g.key.bytes.val.length ≤ Storage.userEnd) ∧
    (w.binding.per_item = true → ∀ c, WriterContainerOf w.body c →
      ∀ n, PositionsFor m d c n → n.val ≤ cap)

/-! ## `writer_names` and `writer_item_count` -/

def WriterNamesOf (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (i : Std.Usize) :
    alloc.vec.Vec Str → Prop :=
  WriterNames m w i (WriterContainerOf w.body) (fun c idx p out => ItemValuesOf m d w.binding c idx p out)

theorem writer_names_exact (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (i : Std.Usize)
    (sound : BindingReads.Sound m)
    (bodyValid : Utf8Valid w.body.bytes.val)
    (bodyRoom : w.body.bytes.val.length + 10 < UScalarTy.Usize.size)
    (paths : ∀ p, PathOf w.binding p →
      Utf8Valid p.bytes.val ∧
      p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length + max 8 w.body.bytes.val.length + 10 < UScalarTy.Usize.size ∧
      p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    Gives Eq (request.writer_names m d w i) (WriterNamesOf m d w i) := by
  have _ := bodyRoom
  have read := sound_readable sound
  refine writer_names m d w i (WriterContainerOf w.body)
    (fun c idx p out => ItemValuesOf m d w.binding c idx p out)
    (writer_container_exact w.body)
    (fun c hc p hp => ?_)
    (fun p hp => ?_)
  · obtain ⟨cv, cl⟩ := hc.input bodyValid
    obtain ⟨pv, _, psr, pbr, plive⟩ := paths p hp
    exact item_values_exact m d w.binding c i p read pv cv (by omega) psr (by omega) plive
  · obtain ⟨pv, pr, _, _, _⟩ := paths p hp
    exact read_text m _ p read.tree read.tree.root read.room pv (by omega)

theorem WriterNamesOf.count {m d w i out} (h : WriterNamesOf m d w i out) :
    out.val.length ≤ if w.binding.per_item then 2 else 1 := by
  unfold WriterNamesOf WriterNames at h
  cases ht : w.binding.target <;> simp only [ht] at h
  · rw [h]; cases w.binding.per_item <;> simp
  all_goals
    cases hp : w.binding.per_item with
    | true =>
      simp only [hp, ite_true] at h ⊢
      obtain ⟨_, _, hv⟩ := h
      exact hv.count.2
    | false =>
      simp only [hp, Bool.false_eq_true, ite_false] at h ⊢
      obtain ⟨_, _, eq⟩ := h
      rw [eq]; simp

theorem WriterNamesOf.input {m d w i out} (sound : BindingReads.Sound m)
    (h : WriterNamesOf m d w i out) :
    ∀ t ∈ out.val, Utf8Valid t.bytes.val ∧ t.bytes.val.length ≤ Storage.userEnd := by
  have read := sound_readable sound
  unfold WriterNamesOf WriterNames at h
  intro t ht
  cases htg : w.binding.target <;> simp only [htg] at h
  · rw [h] at ht; cases List.mem_singleton.mp ht
    exact ⟨.nil, Nat.zero_le _⟩
  all_goals
    cases hp : w.binding.per_item with
    | true =>
      simp only [hp, ite_true] at h
      obtain ⟨_, _, hv⟩ := h
      obtain ⟨uv, ul⟩ := hv.input read t ht
      exact ⟨uv, Nat.le_trans ul (by decide)⟩
    | false =>
      simp only [hp, Bool.false_eq_true, ite_false] at h
      obtain ⟨_, ht_root, eq⟩ := h
      rw [eq] at ht; cases List.mem_singleton.mp ht
      obtain ⟨uv, ul⟩ := path_text_input read ht_root
      exact ⟨uv, Nat.le_trans ul (by decide)⟩

def WriterCountOf (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) : Std.Usize → Prop :=
  WriterCount m d w (WriterContainerOf w.body)

theorem writer_item_count_exact (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer)
    (sound : BindingReads.Sound m)
    (bodyValid : Utf8Valid w.body.bytes.val)
    (bodyRoom : w.body.bytes.val.length + 10 < UScalarTy.Usize.size) :
    Gives Eq (request.writer_item_count m d w) (WriterCountOf m d w) :=
  writer_item_count m d w (sound_readable sound) (WriterContainerOf w.body)
    (writer_container_exact w.body)
    (fun c hc => by
      obtain ⟨cv, cl⟩ := hc.input bodyValid
      exact ⟨cv, by omega⟩)

/-! ## `apply_writer_guards` and `apply_writer_names` -/

def ParentBinding (b : descriptor.Binding) (path : Str) : descriptor.Binding :=
  { b with target := .ParentOf path }

def NeedsParentCheck (w : descriptor.Writer) (upsert : Bool) : Prop :=
  upsert = true ∧ (w.operation = .Update ∨ w.operation = .Replace)

def GuardStepOf (w : descriptor.Writer) (i : Std.Usize) (upsert : Bool)
    (g : descriptor.Permission) (supplied : Str) (aliases : alias.Aliases)
    (before after : ChecksAndItems) : Prop :=
  ∃ c mid,
    BindsName AddressRead w.binding g supplied aliases c ∧
    Appended w.binding.per_item i c before.1.val before.2.val mid ∧
    if NeedsParentCheck w upsert then
      match w.binding.target with
      | .Resource path =>
        ∃ pc, BindsName AddressRead (ParentBinding w.binding path) g supplied aliases pc ∧
          Appended w.binding.per_item i pc mid.1.val mid.2.val after
      | .Root | .Parent _ | .ParentOf _ => after = mid
    else after = mid

theorem GuardStepOf.unique {w i upsert g supplied aliases before a b}
    (h : GuardStepOf w i upsert g supplied aliases before a)
    (j : GuardStepOf w i upsert g supplied aliases before b) : a = b := by
  have app_unique : ∀ per idx c op xs a1 a2,
      Appended per idx c op xs a1 → Appended per idx c op xs a2 → a1 = a2 := by
    intro per idx c op xs a1 a2 h1 h2
    unfold Appended at h1 h2
    cases per with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h1 h2
      exact Prod.ext (Slice.val_inj (h1.1.trans h2.1.symm)) (Slice.val_inj (h1.2.trans h2.2.symm))
    | true =>
      simp only [ite_true] at h1 h2
      obtain ⟨p1, it1, ⟨_, hp1⟩, hi1, ho1, cs1, hcs1, he1⟩ := h1
      obtain ⟨p2, it2, ⟨_, hp2⟩, hi2, ho2, cs2, hcs2, he2⟩ := h2
      cases Slice.val_inj (hp1.trans hp2.symm)
      cases hi1.symm.trans hi2
      cases Slice.val_inj (hcs1.trans hcs2.symm)
      exact Prod.ext (Slice.val_inj (ho1.trans ho2.symm)) (Slice.val_inj (he1.trans he2.symm))
  have bind_unique : ∀ bd c1 c2,
      BindsName AddressRead bd g supplied aliases c1 →
      BindsName AddressRead bd g supplied aliases c2 → c1 = c2 := by
    rintro bd c1 c2 ⟨s1, hs1, a1, ha1, h1, hh1, rfl⟩ ⟨s2, hs2, a2, ha2, h2, hh2, rfl⟩
    cases RequestAddress.ResolvedName.unique hs1 hs2
    cases PlanAddress.Targeted.unique ha1 ha2
    cases hh1.unique hh2
    rfl
  obtain ⟨ca, ma, hca, hma, hra⟩ := h
  obtain ⟨cb, mb, hcb, hmb, hrb⟩ := j
  cases bind_unique _ _ _ hca hcb
  cases app_unique _ _ _ _ _ _ _ hma hmb
  by_cases hn : NeedsParentCheck w upsert
  · simp only [hn, ite_true] at hra hrb
    cases ht : w.binding.target with
    | Resource path =>
      simp only [ht] at hra hrb
      obtain ⟨pa, hpa, hara⟩ := hra
      obtain ⟨pb, hpb, harb⟩ := hrb
      cases bind_unique _ _ _ hpa hpb
      exact app_unique _ _ _ _ _ _ _ hara harb
    | Root | Parent _ | ParentOf _ =>
      simp only [ht] at hra hrb; exact hra.trans hrb.symm
  · simp only [hn, ite_false] at hra hrb
    exact hra.trans hrb.symm

inductive GuardStepsOf (w : descriptor.Writer) (i : Std.Usize) (upsert : Bool)
    (supplied : Str) (aliases : alias.Aliases) :
    List descriptor.Permission → ChecksAndItems → ChecksAndItems → Prop
  | nil : GuardStepsOf w i upsert supplied aliases [] s s
  | cons : GuardStepOf w i upsert g supplied aliases s mid →
      GuardStepsOf w i upsert supplied aliases gs mid out →
      GuardStepsOf w i upsert supplied aliases (g :: gs) s out

theorem GuardStepsOf.unique {w i upsert supplied aliases gs s a b}
    (h : GuardStepsOf w i upsert supplied aliases gs s a)
    (j : GuardStepsOf w i upsert supplied aliases gs s b) : a = b := by
  induction h with
  | nil => cases j; rfl
  | cons hstep _ ih =>
    cases j with
    | cons jstep jtail =>
      cases hstep.unique jstep
      exact ih jtail

/-! ### Invariant preserved across each guard/name step -/

private theorem appended_preserves_check_state {perItem : Bool} {i : Std.Usize} {c : request.Check}
    {opMax itemMax : Nat} {op : alloc.vec.Vec request.Check} {xs : alloc.vec.Vec request.Item}
    {after : ChecksAndItems}
    (h : Appended perItem i c op.val xs.val after)
    (hc : Enforcement.CheckInput c)
    (hcount : perItem = true → i.val + 1 ≤ xs.val.length ∨ i.val + 1 ≤ max xs.val.length (i.val + 1))
    (hopRoom : perItem = false → op.val.length + 1 ≤ opMax)
    (hitemRoom : perItem = true → (xs.val.getD i.val EmptyItem).checks.val.length + 1 ≤ itemMax)
    (h_op_len : op.val.length ≤ opMax)
    (h_it_len : ∀ it ∈ xs.val, it.checks.val.length ≤ itemMax)
    (h_op : ∀ x ∈ op.val, Enforcement.CheckInput x)
    (h_its : ∀ it ∈ xs.val, ∀ x ∈ it.checks.val, Enforcement.CheckInput x)
    (h_un : ∀ it ∈ xs.val, it.address = none)
    (h_id : ∀ it ∈ xs.val, it.chosen_id.bytes.val = []) :
    after.1.val.length ≤ opMax ∧
    (∀ it ∈ after.2.val, it.checks.val.length ≤ itemMax) ∧
    (∀ x ∈ after.1.val, Enforcement.CheckInput x) ∧
    (∀ it ∈ after.2.val, ∀ x ∈ it.checks.val, Enforcement.CheckInput x) ∧
    (∀ it ∈ after.2.val, it.address = none) ∧
    (∀ it ∈ after.2.val, it.chosen_id.bytes.val = []) ∧
    (perItem = false → after.2 = xs ∧ after.1.val.length = op.val.length + 1) ∧
    (perItem = true → after.1 = op ∧ after.2.val.length = max xs.val.length (i.val + 1) ∧
      ∀ k, k ≠ i.val →
        (k < xs.val.length → after.2.val[k]? = xs.val[k]?) ∧
        (k ≥ xs.val.length → ∀ it, after.2.val[k]? = some it → it = EmptyItem)) := by
  have _ := hcount
  unfold Appended at h
  cases perItem with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨hop, hxs⟩ := h
    have hxs_eq : after.2 = xs := Slice.val_inj hxs
    refine ⟨by rw [hop, List.length_append, List.length_singleton]; exact hopRoom rfl,
      by rw [hxs]; exact h_it_len,
      fun x hx => by
        rw [hop] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact h_op x h1
        · cases List.mem_singleton.mp h2; exact hc,
      by rw [hxs]; exact h_its,
      by rw [hxs]; exact h_un,
      by rw [hxs]; exact h_id,
      fun _ => ⟨hxs_eq, by rw [hop, List.length_append, List.length_singleton]⟩,
      fun e => by cases e⟩
  | true =>
    simp only [ite_true] at h
    obtain ⟨padded, it, ⟨_, hpad⟩, hit, hop, cs, hcs, hset⟩ := h
    have hpad_len : padded.val.length = max xs.val.length (i.val + 1) := by
      rw [hpad, List.length_append, List.length_replicate]; omega
    have h_it_getD : it = xs.val.getD i.val EmptyItem := by
      by_cases lt : i.val < xs.val.length
      · rw [hpad, List.getElem?_append_left lt] at hit
        simp [List.getD_eq_getElem?_getD, hit]
      · rw [hpad, List.getElem?_append_right (by omega), List.getElem?_replicate,
          ite_eq_left (by omega : i.val - xs.val.length < i.val + 1 - xs.val.length)] at hit
        have hnone : xs.val[i.val]? = none := List.getElem?_eq_none (by omega)
        simp [List.getD_eq_getElem?_getD, hnone, Option.some.inj hit]
    have hit_mem_or : it ∈ xs.val ∨ it = EmptyItem := by
      by_cases lt : i.val < xs.val.length
      · rw [hpad, List.getElem?_append_left lt] at hit
        exact Or.inl (List.mem_of_getElem? hit)
      · rw [hpad, List.getElem?_append_right (by omega), List.getElem?_replicate,
          ite_eq_left (by omega : i.val - xs.val.length < i.val + 1 - xs.val.length)] at hit
        exact Or.inr (Option.some.inj hit).symm
    have hpad_prop : ∀ P : request.Item → Prop,
        (∀ x ∈ xs.val, P x) → P EmptyItem → ∀ x ∈ padded.val, P x := by
      intro P hxs he x hx
      rw [hpad] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hxs x h1
      · rw [List.eq_of_mem_replicate h2]; exact he
    have hset_mem : ∀ x ∈ after.2.val, x ∈ padded.val ∨ x = { it with checks := cs } := by
      intro x hx
      rw [hset] at hx
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
      by_cases ek : k = i.val
      · subst k
        rw [List.getElem_set_self] at hkx
        exact Or.inr hkx.symm
      · rw [List.getElem_set_ne (Ne.symm ek)] at hkx
        exact Or.inl (hkx ▸ List.getElem_mem (by rw [List.length_set] at hk; exact hk))
    have hcs_len : cs.val.length ≤ itemMax := by
      rw [hcs, List.length_append, List.length_singleton, h_it_getD]
      exact hitemRoom rfl
    have h_it_cs : ∀ x ∈ cs.val, Enforcement.CheckInput x := by
      intro x hx
      rw [hcs] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · rcases hit_mem_or with hm | rfl
        · exact h_its it hm x h1
        · simp [EmptyItem] at h1
      · cases List.mem_singleton.mp h2; exact hc
    have h_it_un : it.address = none := by
      rcases hit_mem_or with hm | rfl
      · exact h_un it hm
      · rfl
    have h_it_id : it.chosen_id.bytes.val = [] := by
      rcases hit_mem_or with hm | rfl
      · exact h_id it hm
      · rfl
    refine ⟨by rw [hop]; exact h_op_len,
      fun x hx => by
        rcases hset_mem x hx with hp | rfl
        · exact hpad_prop _ h_it_len (by simp [EmptyItem]) x hp
        · exact hcs_len,
      by rw [hop]; exact h_op,
      fun x hx c' hc' => by
        rcases hset_mem x hx with hp | rfl
        · exact hpad_prop (fun z => ∀ y ∈ z.checks.val, Enforcement.CheckInput y)
            h_its (by simp [EmptyItem]) x hp c' hc'
        · exact h_it_cs c' hc',
      fun x hx => by
        rcases hset_mem x hx with hp | rfl
        · exact hpad_prop _ h_un rfl x hp
        · exact h_it_un,
      fun x hx => by
        rcases hset_mem x hx with hp | rfl
        · exact hpad_prop _ h_id rfl x hp
        · exact h_it_id,
      (fun e => by cases e),
      fun _ => ⟨Slice.val_inj hop, by rw [hset, List.length_set, hpad_len], fun k hne => by
        constructor
        · intro lt
          rw [hset, List.getElem?_set_ne (Ne.symm hne), hpad, List.getElem?_append_left lt]
        · intro ge x hx
          rw [hset, List.getElem?_set_ne (Ne.symm hne), hpad, List.getElem?_append_right ge,
            List.getElem?_replicate] at hx
          split at hx
          · exact (Option.some.inj hx).symm
          · cases hx⟩⟩

private theorem apply_writer_guards_loop_runs
    (m : request.Message) (w : descriptor.Writer) (i : Std.Usize) (upsert : Bool)
    (guards : Slice descriptor.Permission) (supplied : Str) (aliases : alias.Aliases)
    (targets : PlanNames.Targets aliases)
    (supValid : Utf8Valid supplied.bytes.val)
    (wcRoom : w.binding.wildcard_variables.val.length + 256 < UScalarTy.Usize.size)
    (slotRoom : w.binding.per_item = true → i.val + 1 < UScalarTy.Usize.size) :
    ∀ (k : Nat) (j : Std.Usize) (op : alloc.vec.Vec request.Check) (xs : alloc.vec.Vec request.Item),
      j.val ≤ guards.val.length → guards.val.length - j.val = k →
      (w.binding.per_item = false → op.val.length + 2 * k < UScalarTy.Usize.size) →
      (w.binding.per_item = true → (xs.val.getD i.val EmptyItem).checks.val.length + 2 * k < UScalarTy.Usize.size) →
      ∃ n out, n ≤ k + 1 ∧
        Runs (fun (s : descriptor.Writer × alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × alias.Aliases × Std.Usize) =>
          request.apply_writer_guards_loop.body m i upsert guards supplied s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
          (w, op, xs, aliases, j) n (.ok out) ∧
        GuardStepsOf w i upsert supplied aliases (guards.val.drop j.val) (op, xs) out ∧
        (w.binding.per_item = false → out.2 = xs ∧ out.1.val.length ≤ op.val.length + 2 * k) ∧
        (w.binding.per_item = true → out.1 = op ∧ out.2.val.length ≤ max xs.val.length (i.val + 1) ∧
          (out.2.val.getD i.val EmptyItem).checks.val.length ≤
            (xs.val.getD i.val EmptyItem).checks.val.length + 2 * k ∧
          ∀ (r : Nat), r ≠ i.val →
            (r < xs.val.length → out.2.val[r]? = xs.val[r]?) ∧
            (r ≥ xs.val.length → ∀ it, out.2.val[r]? = some it → it = EmptyItem)) := by
  have append_step_bound : ∀ (c : request.Check) (op0 : alloc.vec.Vec request.Check) (xs0 : alloc.vec.Vec request.Item)
      (mid : ChecksAndItems),
      Appended w.binding.per_item i c op0.val xs0.val mid →
      (w.binding.per_item = false → mid.2 = xs0 ∧ mid.1.val.length = op0.val.length + 1) ∧
      (w.binding.per_item = true → mid.1 = op0 ∧ mid.2.val.length = max xs0.val.length (i.val + 1) ∧
        (mid.2.val.getD i.val EmptyItem).checks.val.length =
          (xs0.val.getD i.val EmptyItem).checks.val.length + 1 ∧
        ∀ (r : Nat), r ≠ i.val →
          (r < xs0.val.length → mid.2.val[r]? = xs0.val[r]?) ∧
          (r ≥ xs0.val.length → ∀ it, mid.2.val[r]? = some it → it = EmptyItem)) := by
    intro c op0 xs0 mid ha
    unfold Appended at ha
    cases hp : w.binding.per_item with
    | false =>
      simp only [hp, Bool.false_eq_true, ite_false] at ha
      exact ⟨fun _ => ⟨Slice.val_inj ha.2, by rw [ha.1, List.length_append, List.length_singleton]⟩,
        fun e => by cases e⟩
    | true =>
      simp only [hp, ite_true] at ha
      obtain ⟨padded, it, ⟨_, hpad⟩, hit, hop, cs, hcs, hset⟩ := ha
      have hpad_len : padded.val.length = max xs0.val.length (i.val + 1) := by
        rw [hpad, List.length_append, List.length_replicate]; omega
      have hlt_i : i.val < padded.val.length := (List.getElem?_eq_some_iff.mp hit).1
      have h_it_getD : it = xs0.val.getD i.val EmptyItem := by
        by_cases lt : i.val < xs0.val.length
        · rw [hpad, List.getElem?_append_left lt] at hit
          simp [List.getD_eq_getElem?_getD, hit]
        · rw [hpad, List.getElem?_append_right (by omega), List.getElem?_replicate,
            ite_eq_left (by omega : i.val - xs0.val.length < i.val + 1 - xs0.val.length)] at hit
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : xs0.val.length ≤ i.val),
            Option.some.inj hit]
      refine ⟨(fun e => by cases e), fun _ => ⟨Slice.val_inj hop, by rw [hset, List.length_set, hpad_len], ?_, ?_⟩⟩
      · have hget : mid.2.val[i.val]? = some { it with checks := cs } := by
          rw [hset, List.getElem?_set_self hlt_i]
        simp [List.getD_eq_getElem?_getD, hget, hcs, h_it_getD]
      · intro r hne
        constructor
        · intro lt
          rw [hset, List.getElem?_set_ne (Ne.symm hne), hpad, List.getElem?_append_left lt]
        · intro ge x hx
          rw [hset, List.getElem?_set_ne (Ne.symm hne), hpad, List.getElem?_append_right ge,
            List.getElem?_replicate] at hx
          split at hx
          · exact (Option.some.inj hx).symm
          · cases hx
  have getD_checks_room : ∀ (xs0 : alloc.vec.Vec request.Item) (it : request.Item),
      xs0.val[i.val]? = some it →
      (xs0.val.getD i.val EmptyItem).checks.val.length + 1 < UScalarTy.Usize.size →
      it.checks.val.length + 1 < UScalarTy.Usize.size := by
    intro xs0 it hget hr
    simpa [List.getD_eq_getElem?_getD, hget] using hr
  have push_check_total : ∀ (w' : descriptor.Writer) (c : request.Check)
      (op0 : alloc.vec.Vec request.Check) (xs0 : alloc.vec.Vec request.Item),
      w'.binding.per_item = w.binding.per_item →
      (w.binding.per_item = false → op0.val.length + 1 < UScalarTy.Usize.size) →
      (w.binding.per_item = true → (xs0.val.getD i.val EmptyItem).checks.val.length + 1 < UScalarTy.Usize.size) →
      ∃ out, request.push_writer_check w' i c op0 xs0 = .ok out ∧
        Appended w'.binding.per_item i c op0.val xs0.val out := by
    intro w' c op0 xs0 hpe hof hof_t
    cases hp : w.binding.per_item with
    | false =>
      have hp' : w'.binding.per_item = false := hpe.trans hp
      obtain ⟨out, hpush, hval⟩ := Triple.total (Triple.push_spec op0 c) (hof hp)
      have hrun : request.push_writer_check w' i c op0 xs0 = .ok (out, xs0) := by
        unfold request.push_writer_check
        simp only [hp', Bool.false_eq_true, ite_false, hpush, bind_ok]
      exact ⟨(out, xs0), hrun, by unfold Appended; simp only [hp', Bool.false_eq_true, ite_false]; exact ⟨hval, trivial⟩⟩
    | true =>
      have hp' : w'.binding.per_item = true := hpe.trans hp
      obtain ⟨out, _, hr, rfl, hlaw⟩ := push_writer_check w' i c op0 xs0
        (fun e => by rw [hp'] at e; cases e) (fun _ => slotRoom hp)
        (fun it hget => getD_checks_room xs0 it hget (hof_t hp))
      exact ⟨out, hr, (hlaw out).mpr rfl⟩
  intro k
  induction k with
  | zero =>
    intro j op xs hj hk opR itR
    have not_lt : ¬ j < guards.len := by
      change ¬ j.val < guards.len.val; rw [guards.len_val]; omega
    refine ⟨1, (op, xs), Nat.le_refl _, .done ?_,
      by rw [List.drop_eq_nil_of_le (by omega)]; exact .nil,
      (fun _ => ⟨rfl, Nat.le_add_right ..⟩),
      fun _ => ⟨rfl, Nat.le_max_left .., Nat.le_add_right .., fun r _ => ⟨fun _ => rfl, fun ge it h => by
        cases (List.getElem?_eq_none ge).symm.trans h⟩⟩⟩
    simp only [request.apply_writer_guards_loop.body, ite_eq_right not_lt]
  | succ k ih =>
    intro j op xs hj hk opR itR
    have lt : j.val < guards.val.length := by omega
    have j_lt : j < guards.len := by change j.val < guards.len.val; rw [guards.len_val]; exact lt
    let g := guards.val[j.val]
    have atJ : guards.val[j.val]? = some g := List.getElem?_eq_getElem lt
    have hload : Slice.index_usize guards j = .ok g := Slice.index_usize_of_lt guards j lt
    obtain ⟨c, _, hc_run, rfl, hc_law⟩ := bind_one AddressRead m w.binding g supplied aliases
      (resolve w.binding supplied aliases supValid targets wcRoom)
      (fun _ => address_real)
    have hc := (hc_law c).mpr rfl
    obtain ⟨mid, hm_run, hmid⟩ := push_check_total w c op xs rfl
      (fun hp => by have := opR hp; omega)
      (fun hp => by have := itR hp; omega)
    obtain ⟨hmid_f, hmid_t⟩ := append_step_bound c op xs mid hmid
    have j1_room : j.val + 1 < UScalarTy.Usize.size := by have := guards.bound; omega
    have inc : (j + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨j.val + 1, j1_room⟩ :=
      UScalar.add_of_lt j (⟨1, by decide⟩ : Std.Usize) j1_room
    have parent_runs : ∃ (mid2 : ChecksAndItems),
        request.apply_writer_guards_loop.body m i upsert guards supplied w op xs aliases j =
          .ok (.cont (w, mid2.1, mid2.2, aliases, ⟨j.val + 1, j1_room⟩)) ∧
        (if NeedsParentCheck w upsert then
          match w.binding.target with
          | .Resource path =>
            ∃ pc, BindsName AddressRead (ParentBinding w.binding path) g supplied aliases pc ∧
              Appended w.binding.per_item i pc mid.1.val mid.2.val mid2
          | .Root | .Parent _ | .ParentOf _ => mid2 = mid
        else mid2 = mid) ∧
        (w.binding.per_item = false → mid2.2 = mid.2 ∧ mid2.1.val.length ≤ mid.1.val.length + 1) ∧
        (w.binding.per_item = true → mid2.1 = mid.1 ∧ mid2.2.val.length ≤ max mid.2.val.length (i.val + 1) ∧
          (mid2.2.val.getD i.val EmptyItem).checks.val.length ≤
            (mid.2.val.getD i.val EmptyItem).checks.val.length + 1 ∧
          ∀ (r : Nat), r ≠ i.val →
            (r < mid.2.val.length → mid2.2.val[r]? = mid.2.val[r]?) ∧
            (r ≥ mid.2.val.length → ∀ it, mid2.2.val[r]? = some it → it = EmptyItem)) := by
      have no_parent : ∀ (hno : ¬ (NeedsParentCheck w upsert ∧ ∃ path, w.binding.target = .Resource path)),
          (if NeedsParentCheck w upsert then
            match w.binding.target with
            | .Resource path =>
              ∃ pc, BindsName AddressRead (ParentBinding w.binding path) g supplied aliases pc ∧
                Appended w.binding.per_item i pc mid.1.val mid.2.val mid
            | .Root | .Parent _ | .ParentOf _ => mid = mid
          else mid = mid) := by
        intro hno
        by_cases hn : NeedsParentCheck w upsert
        · simp only [hn, ite_true]
          cases ht : w.binding.target with
          | Resource path => exact (hno ⟨hn, path, ht⟩).elim
          | Root | Parent _ | ParentOf _ => exact trivial
        · simp only [hn, ite_false]
      have stay_id : (w.binding.per_item = false → mid.2 = mid.2 ∧ mid.1.val.length ≤ mid.1.val.length + 1) ∧
          (w.binding.per_item = true → mid.1 = mid.1 ∧ mid.2.val.length ≤ max mid.2.val.length (i.val + 1) ∧
            (mid.2.val.getD i.val EmptyItem).checks.val.length ≤
              (mid.2.val.getD i.val EmptyItem).checks.val.length + 1 ∧
            ∀ (r : Nat), r ≠ i.val →
              (r < mid.2.val.length → mid.2.val[r]? = mid.2.val[r]?) ∧
              (r ≥ mid.2.val.length → ∀ it, mid.2.val[r]? = some it → it = EmptyItem)) :=
        ⟨fun _ => ⟨rfl, Nat.le_succ _⟩, fun _ => ⟨rfl, Nat.le_max_left .., Nat.le_succ _,
          fun r _ => ⟨fun _ => rfl, fun ge it h => by cases (List.getElem?_eq_none ge).symm.trans h⟩⟩⟩
      cases upsert with
      | false =>
        refine ⟨mid, ?_, no_parent (by simp [NeedsParentCheck]), stay_id.1, stay_id.2⟩
        simp only [request.apply_writer_guards_loop.body, ite_eq_left j_lt, hload, bind_ok, hc_run, hm_run,
          Bool.false_eq_true, ite_false, inc]
      | true =>
        cases hop : w.operation with
        | Create =>
          refine ⟨mid, ?_, no_parent (by simp [NeedsParentCheck, hop]), stay_id.1, stay_id.2⟩
          simp only [request.apply_writer_guards_loop.body, ite_eq_left j_lt, hload, bind_ok, hc_run, hm_run,
            ite_true, hop, Bool.false_eq_true, ite_false, inc]
          rw [← hop]
        | Update | Replace =>
          cases ht : w.binding.target with
          | Root | Parent _ | ParentOf _ =>
            have h := no_parent (fun ⟨_, _, heq⟩ => by rw [ht] at heq; cases heq)
            rw [ht] at h
            refine ⟨mid, ?_, h, stay_id.1, stay_id.2⟩
            simp only [request.apply_writer_guards_loop.body, ite_eq_left j_lt, hload, bind_ok, hc_run, hm_run,
              ite_true, hop, ht, inc]
            have hbw : descriptor.Binding.mk w.binding.target w.binding.patterns
                w.binding.per_item w.binding.wildcard_variables = w.binding := rfl
            rw [← ht, hbw]
            have hwo : descriptor.Writer.mk w.operation w.body w.binding w.shape w.upsert_declared = w := rfl
            rw [← hop, hwo]
          | Resource path =>
            let pb := ParentBinding w.binding path
            obtain ⟨pc, _, hpc_run, rfl, hpc_law⟩ := bind_one AddressRead m pb g supplied aliases
              (resolve pb supplied aliases supValid targets wcRoom)
              (fun _ => address_real)
            have hpc := (hpc_law pc).mpr rfl
            obtain ⟨mid2, hm2_run, hmid2⟩ := push_check_total { w with operation := w.operation } pc mid.1 mid.2 rfl
              (fun hp => by have := (hmid_f hp).2; have := opR hp; omega)
              (fun hp => by have := (hmid_t hp).2.2.1; have := itR hp; omega)
            obtain ⟨hmid2_f, hmid2_t⟩ := append_step_bound pc mid.1 mid.2 mid2 hmid2
            refine ⟨mid2, ?_, ?_,
              fun hp => ⟨(hmid2_f hp).1, by have := (hmid2_f hp).2; omega⟩,
              fun hp => ⟨(hmid2_t hp).1, Nat.le_of_eq (hmid2_t hp).2.1,
                by have := (hmid2_t hp).2.2.1; omega, (hmid2_t hp).2.2.2⟩⟩
            · simp only [request.apply_writer_guards_loop.body, ite_eq_left j_lt, hload, bind_ok, hc_run, hm_run,
                ite_true, hop, ht, textClone, patterns_clone, strings_clone]
              have hpb_lit : descriptor.Binding.mk (descriptor.Target.ParentOf path) w.binding.patterns
                  w.binding.per_item w.binding.wildcard_variables = pb := by
                change _ = { w.binding with target := descriptor.Target.ParentOf path }
                clear ht; cases w.binding; rfl
              have hbw : descriptor.Binding.mk (descriptor.Target.Resource path) w.binding.patterns
                  w.binding.per_item w.binding.wildcard_variables = w.binding := by
                cases wb : w.binding with
                | mk t ps pi wc => simp only [wb] at ht; cases ht; rfl
              rw [hpb_lit, hpc_run, bind_ok,
                show descriptor.Writer.mk _ w.body w.binding w.shape w.upsert_declared = w by rw [← hop],
                hm2_run, bind_ok, inc, bind_ok, hbw,
                show descriptor.Writer.mk _ w.body w.binding w.shape w.upsert_declared = w by rw [← hop]]
            · rw [show NeedsParentCheck w true = true by simp [NeedsParentCheck, hop]]
              simp only [ite_true]
              exact ⟨pc, hpc, hmid2⟩
    obtain ⟨mid2, step, hparent_law, hm2_f, hm2_t⟩ := parent_runs
    obtain ⟨n, out, hn, hrun, htail, ho_f, ho_t⟩ := ih ⟨j.val + 1, j1_room⟩ mid2.1 mid2.2
      (by change j.val + 1 ≤ _; omega)
      (by change guards.val.length - (j.val + 1) = k; omega)
      (fun hp => by have := (hmid_f hp).2; have := (hm2_f hp).2; have := opR hp; omega)
      (fun hp => by have := (hmid_t hp).2.2.1; have := (hm2_t hp).2.2.1; have := itR hp; omega)
    refine ⟨n + 1, out, Nat.succ_le_succ hn, .cont step hrun, ?_, ?_, ?_⟩
    · rw [List.drop_eq_getElem_cons lt]
      exact .cons ⟨c, mid, hc, hmid, hparent_law⟩ htail
    · intro hp
      exact ⟨(ho_f hp).1.trans ((hm2_f hp).1.trans (hmid_f hp).1),
        by have := (ho_f hp).2; have := (hm2_f hp).2; have := (hmid_f hp).2; omega⟩
    · intro hp
      have h1 := hmid_t hp; have h2 := hm2_t hp; have h3 := ho_t hp
      refine ⟨h3.1.trans (h2.1.trans h1.1),
        by omega,
        by omega,
        fun r hne => ?_⟩
      constructor
      · intro rlt
        have rlt1 : r < mid.2.val.length := by rw [h1.2.1]; exact Nat.lt_of_lt_of_le rlt (Nat.le_max_left ..)
        have rlt2 : r < mid2.2.val.length := by
          by_cases hm2_ge : r < mid2.2.val.length
          · exact hm2_ge
          · have h_eq := (h2.2.2.2 r hne).1 rlt1
            rw [List.getElem?_eq_none (Nat.le_of_not_gt hm2_ge), List.getElem?_eq_getElem rlt1] at h_eq
            cases h_eq
        exact ((h3.2.2.2 r hne).1 rlt2).trans (((h2.2.2.2 r hne).1 rlt1).trans ((h1.2.2.2 r hne).1 rlt))
      · intro rge it' hit'
        by_cases hm2_lt : r < mid2.2.val.length
        · have heq := ((h3.2.2.2 r hne).1 hm2_lt).symm.trans hit'
          by_cases hm1_lt : r < mid.2.val.length
          · exact (h1.2.2.2 r hne).2 rge it' (((h2.2.2.2 r hne).1 hm1_lt).symm.trans heq)
          · exact (h2.2.2.2 r hne).2 (Nat.le_of_not_gt hm1_lt) it' heq
        · exact (h3.2.2.2 r hne).2 (Nat.le_of_not_gt hm2_lt) it' hit'

theorem apply_writer_guards_exact
    (m : request.Message) (w : descriptor.Writer) (i : Std.Usize) (upsert : Bool)
    (guards : Slice descriptor.Permission) (supplied : Str)
    (op : alloc.vec.Vec request.Check) (xs : alloc.vec.Vec request.Item)
    (aliases : alias.Aliases)
    (targets : PlanNames.Targets aliases)
    (supValid : Utf8Valid supplied.bytes.val)
    (wcRoom : w.binding.wildcard_variables.val.length + 256 < UScalarTy.Usize.size)
    (slotRoom : w.binding.per_item = true → i.val + 1 < UScalarTy.Usize.size)
    (opRoom : w.binding.per_item = false → op.val.length + 2 * guards.val.length < UScalarTy.Usize.size)
    (itemRoom : w.binding.per_item = true →
      (xs.val.getD i.val EmptyItem).checks.val.length + 2 * guards.val.length < UScalarTy.Usize.size) :
    Gives Eq (request.apply_writer_guards m w i upsert guards supplied op xs aliases)
      (GuardStepsOf w i upsert supplied aliases guards.val (op, xs)) := by
  refine of_total ?_ (fun _ _ => GuardStepsOf.unique)
  obtain ⟨n, out, hn, hrun, hsteps, _, _⟩ := apply_writer_guards_loop_runs m w i upsert guards supplied aliases
    targets supValid wcRoom slotRoom guards.val.length ⟨0, by decide⟩ op xs (Nat.zero_le _) (by simp) opRoom itemRoom
  have budget : n ≤ LoopBound.steps (w, op, xs, aliases, (⟨0, by decide⟩ : Std.Usize)) := by
    simp only [LoopBound.steps]; have := guards.bound; omega
  have call : request.apply_writer_guards_loop m w i upsert guards supplied op xs aliases ⟨0, by decide⟩ =
      .ok out := hrun.iterate_eq budget
  exact ⟨out, call, by simpa using hsteps⟩

private theorem guard_steps_bound
    {w : descriptor.Writer} {i : Std.Usize} {upsert : Bool} {supplied : Str} {aliases : alias.Aliases}
    {gs : List descriptor.Permission} {before after : ChecksAndItems}
    (h : GuardStepsOf w i upsert supplied aliases gs before after)
    {opMax itemMax : Nat}
    (supValid : Utf8Valid supplied.bytes.val)
    (supRoom : supplied.bytes.val.length ≤ Storage.userEnd)
    (gkeys : ∀ g ∈ gs, g.key.bytes.val.length ≤ Storage.userEnd)
    (h_op_len : before.1.val.length ≤ opMax)
    (h_it_len : ∀ it ∈ before.2.val, it.checks.val.length ≤ itemMax)
    (h_op : ∀ x ∈ before.1.val, Enforcement.CheckInput x)
    (h_its : ∀ it ∈ before.2.val, ∀ x ∈ it.checks.val, Enforcement.CheckInput x)
    (h_un : ∀ it ∈ before.2.val, it.address = none)
    (h_id : ∀ it ∈ before.2.val, it.chosen_id.bytes.val = [])
    (hopR : w.binding.per_item = false → before.1.val.length + 2 * gs.length ≤ opMax)
    (hitR : w.binding.per_item = true →
      (before.2.val.getD i.val EmptyItem).checks.val.length + 2 * gs.length ≤ itemMax) :
    after.1.val.length ≤ opMax ∧
    (∀ it ∈ after.2.val, it.checks.val.length ≤ itemMax) ∧
    (∀ x ∈ after.1.val, Enforcement.CheckInput x) ∧
    (∀ it ∈ after.2.val, ∀ x ∈ it.checks.val, Enforcement.CheckInput x) ∧
    (∀ it ∈ after.2.val, it.address = none) ∧
    (∀ it ∈ after.2.val, it.chosen_id.bytes.val = []) ∧
    (w.binding.per_item = false → after.2 = before.2 ∧ after.1.val.length ≤ before.1.val.length + 2 * gs.length) ∧
    (w.binding.per_item = true → after.1 = before.1 ∧ after.2.val.length ≤ max before.2.val.length (i.val + 1) ∧
      (after.2.val.getD i.val EmptyItem).checks.val.length ≤
        (before.2.val.getD i.val EmptyItem).checks.val.length + 2 * gs.length ∧
      ∀ (r : Nat), r ≠ i.val →
        (r < before.2.val.length → after.2.val[r]? = before.2.val[r]?) ∧
        (r ≥ before.2.val.length → ∀ it, after.2.val[r]? = some it → it = EmptyItem)) := by
  induction h with
  | @nil s =>
    exact ⟨h_op_len, h_it_len, h_op, h_its, h_un, h_id,
      fun _ => ⟨rfl, by simp⟩,
      fun _ => ⟨rfl, Nat.le_max_left .., by simp, fun r _ => ⟨fun _ => rfl, fun ge it h => by
        cases (List.getElem?_eq_none ge).symm.trans h⟩⟩⟩
  | @cons g s mid gs out hstep _ ih =>
    obtain ⟨c, mid1, hc, hmid1, hpar⟩ := hstep
    have hgk : g.key.bytes.val.length ≤ Storage.userEnd := gkeys g List.mem_cons_self
    have hc_in : Enforcement.CheckInput c :=
      check_input hc supValid supRoom hgk (fun _ => address_real)
    have h1 := appended_preserves_check_state hmid1 hc_in (fun _ => Or.inr (Nat.le_max_right ..))
      (fun hp => by have := hopR hp; simp only [List.length_cons] at this; omega)
      (fun hp => by have := hitR hp; simp only [List.length_cons] at this; omega)
      h_op_len h_it_len h_op h_its h_un h_id
    have hmid1_getD : w.binding.per_item = true →
        (mid1.2.val.getD i.val EmptyItem).checks.val.length =
          (s.2.val.getD i.val EmptyItem).checks.val.length + 1 := by
      intro hp
      unfold Appended at hmid1
      simp only [hp, ite_true] at hmid1
      obtain ⟨pad, it, ⟨_, hpad⟩, hit, _, cs, hcs, hset⟩ := hmid1
      have hlt_i : i.val < pad.val.length := (List.getElem?_eq_some_iff.mp hit).1
      have h_it_getD : it = s.2.val.getD i.val EmptyItem := by
        by_cases lt : i.val < s.2.val.length
        · rw [hpad, List.getElem?_append_left lt] at hit; simp [List.getD_eq_getElem?_getD, hit]
        · rw [hpad, List.getElem?_append_right (by omega), List.getElem?_replicate,
            ite_eq_left (by omega : i.val - s.2.val.length < i.val + 1 - s.2.val.length)] at hit
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : s.2.val.length ≤ i.val),
            Option.some.inj hit]
      have hget : mid1.2.val[i.val]? = some { it with checks := cs } := by
        rw [hset, List.getElem?_set_self hlt_i]
      simp [List.getD_eq_getElem?_getD, hget, hcs, h_it_getD]
    have h2 : mid.1.val.length ≤ opMax ∧
        (∀ it ∈ mid.2.val, it.checks.val.length ≤ itemMax) ∧
        (∀ x ∈ mid.1.val, Enforcement.CheckInput x) ∧
        (∀ it ∈ mid.2.val, ∀ x ∈ it.checks.val, Enforcement.CheckInput x) ∧
        (∀ it ∈ mid.2.val, it.address = none) ∧
        (∀ it ∈ mid.2.val, it.chosen_id.bytes.val = []) ∧
        (w.binding.per_item = false → mid.2 = mid1.2 ∧ mid.1.val.length ≤ mid1.1.val.length + 1) ∧
        (w.binding.per_item = true → mid.1 = mid1.1 ∧ mid.2.val.length ≤ max mid1.2.val.length (i.val + 1) ∧
          (mid.2.val.getD i.val EmptyItem).checks.val.length ≤
            (mid1.2.val.getD i.val EmptyItem).checks.val.length + 1 ∧
          ∀ (r : Nat), r ≠ i.val →
            (r < mid1.2.val.length → mid.2.val[r]? = mid1.2.val[r]?) ∧
            (r ≥ mid1.2.val.length → ∀ it, mid.2.val[r]? = some it → it = EmptyItem)) := by
      have stay : mid = mid1 →
          mid.1.val.length ≤ opMax ∧
          (∀ it ∈ mid.2.val, it.checks.val.length ≤ itemMax) ∧
          (∀ x ∈ mid.1.val, Enforcement.CheckInput x) ∧
          (∀ it ∈ mid.2.val, ∀ x ∈ it.checks.val, Enforcement.CheckInput x) ∧
          (∀ it ∈ mid.2.val, it.address = none) ∧
          (∀ it ∈ mid.2.val, it.chosen_id.bytes.val = []) ∧
          (w.binding.per_item = false → mid.2 = mid1.2 ∧ mid.1.val.length ≤ mid1.1.val.length + 1) ∧
          (w.binding.per_item = true → mid.1 = mid1.1 ∧ mid.2.val.length ≤ max mid1.2.val.length (i.val + 1) ∧
            (mid.2.val.getD i.val EmptyItem).checks.val.length ≤
              (mid1.2.val.getD i.val EmptyItem).checks.val.length + 1 ∧
            ∀ (r : Nat), r ≠ i.val →
              (r < mid1.2.val.length → mid.2.val[r]? = mid1.2.val[r]?) ∧
              (r ≥ mid1.2.val.length → ∀ it, mid.2.val[r]? = some it → it = EmptyItem)) := by
        intro eq; subst mid
        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
          fun _ => ⟨rfl, Nat.le_succ _⟩,
          fun _ => ⟨rfl, Nat.le_max_left .., Nat.le_succ _, fun r _ => ⟨fun _ => rfl, fun ge it h => by
            cases (List.getElem?_eq_none ge).symm.trans h⟩⟩⟩
      by_cases hn : NeedsParentCheck w upsert
      · simp only [hn, ite_true] at hpar
        cases ht : w.binding.target with
        | Root | Parent _ | ParentOf _ => simp only [ht] at hpar; exact stay hpar
        | Resource path =>
          simp only [ht] at hpar
          obtain ⟨pc, hpc, hmid2⟩ := hpar
          have hpc_in : Enforcement.CheckInput pc :=
            check_input hpc supValid supRoom hgk (fun _ => address_real)
          have hstep2 := appended_preserves_check_state hmid2 hpc_in (fun _ => Or.inr (Nat.le_max_right ..))
            (fun hp => by have := (h1.2.2.2.2.2.2.1 hp).2; have := hopR hp; simp only [List.length_cons] at this; omega)
            (fun hp => by have := hmid1_getD hp; have := hitR hp; simp only [List.length_cons] at this; omega)
            h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1
          have hmid2_getD : w.binding.per_item = true →
              (mid.2.val.getD i.val EmptyItem).checks.val.length =
                (mid1.2.val.getD i.val EmptyItem).checks.val.length + 1 := by
            intro hp
            unfold Appended at hmid2
            simp only [hp, ite_true] at hmid2
            obtain ⟨pad, it, ⟨_, hpad⟩, hit, _, cs, hcs, hset⟩ := hmid2
            have hlt_i : i.val < pad.val.length := (List.getElem?_eq_some_iff.mp hit).1
            have h_it_getD : it = mid1.2.val.getD i.val EmptyItem := by
              by_cases lt : i.val < mid1.2.val.length
              · rw [hpad, List.getElem?_append_left lt] at hit; simp [List.getD_eq_getElem?_getD, hit]
              · rw [hpad, List.getElem?_append_right (by omega), List.getElem?_replicate,
                  ite_eq_left (by omega : i.val - mid1.2.val.length < i.val + 1 - mid1.2.val.length)] at hit
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : mid1.2.val.length ≤ i.val),
                  Option.some.inj hit]
            have hget : mid.2.val[i.val]? = some { it with checks := cs } := by
              rw [hset, List.getElem?_set_self hlt_i]
            simp [List.getD_eq_getElem?_getD, hget, hcs, h_it_getD]
          exact ⟨hstep2.1, hstep2.2.1, hstep2.2.2.1, hstep2.2.2.2.1, hstep2.2.2.2.2.1,
            hstep2.2.2.2.2.2.1,
            fun hp => ⟨(hstep2.2.2.2.2.2.2.1 hp).1, Nat.le_of_eq (hstep2.2.2.2.2.2.2.1 hp).2⟩,
            fun hp => ⟨(hstep2.2.2.2.2.2.2.2 hp).1, Nat.le_of_eq (hstep2.2.2.2.2.2.2.2 hp).2.1,
              Nat.le_of_eq (hmid2_getD hp), (hstep2.2.2.2.2.2.2.2 hp).2.2⟩⟩
      · simp only [hn, ite_false] at hpar; exact stay hpar
    have htail := ih (fun g' hg' => gkeys g' (List.mem_cons_of_mem _ hg'))
      h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1
      (fun hp => by have := (h1.2.2.2.2.2.2.1 hp).2; have := (h2.2.2.2.2.2.2.1 hp).2; have := hopR hp; simp only [List.length_cons] at this; omega)
      (fun hp => by have := hmid1_getD hp; have := (h2.2.2.2.2.2.2.2 hp).2.2.1; have := hitR hp; simp only [List.length_cons] at this; omega)
    refine ⟨htail.1, htail.2.1, htail.2.2.1, htail.2.2.2.1, htail.2.2.2.2.1, htail.2.2.2.2.2.1,
      ?_, ?_⟩
    · intro hp
      refine ⟨(htail.2.2.2.2.2.2.1 hp).1.trans ((h2.2.2.2.2.2.2.1 hp).1.trans (h1.2.2.2.2.2.2.1 hp).1), ?_⟩
      have := (htail.2.2.2.2.2.2.1 hp).2; have := (h2.2.2.2.2.2.2.1 hp).2; have := (h1.2.2.2.2.2.2.1 hp).2
      simp only [List.length_cons]; omega
    · intro hp
      have ha := h1.2.2.2.2.2.2.2 hp; have hb := h2.2.2.2.2.2.2.2 hp; have hc' := htail.2.2.2.2.2.2.2 hp
      refine ⟨hc'.1.trans (hb.1.trans ha.1), by omega, by
        have := hmid1_getD hp; have := hb.2.2.1; have := hc'.2.2.1; simp only [List.length_cons]; omega,
        fun r hne => ?_⟩
      constructor
      · intro rlt
        have rlt1 : r < mid1.2.val.length := by rw [ha.2.1]; exact Nat.lt_of_lt_of_le rlt (Nat.le_max_left ..)
        have rlt2 : r < mid.2.val.length := by
          by_cases lt2 : r < mid.2.val.length
          · exact lt2
          · have h_rlt : r < mid1.2.val.length := rlt1
            have h_eq := (hb.2.2.2 r hne).1 h_rlt
            rw [List.getElem?_eq_none (Nat.le_of_not_gt lt2), List.getElem?_eq_getElem h_rlt] at h_eq
            cases h_eq
        exact ((hc'.2.2.2 r hne).1 rlt2).trans (((hb.2.2.2 r hne).1 rlt1).trans ((ha.2.2 r hne).1 rlt))
      · intro rge it' hit'
        by_cases lt2 : r < mid.2.val.length
        · have heq := ((hc'.2.2.2 r hne).1 lt2).symm.trans hit'
          by_cases lt1 : r < mid1.2.val.length
          · exact (ha.2.2 r hne).2 rge it' (((hb.2.2.2 r hne).1 lt1).symm.trans heq)
          · exact (hb.2.2.2 r hne).2 (Nat.le_of_not_gt lt1) it' heq
        · exact (hc'.2.2.2 r hne).2 (Nat.le_of_not_gt lt2) it' hit'

inductive NameStepsOf (w : descriptor.Writer) (i : Std.Usize) (upsert : Bool)
    (gs : List descriptor.Permission) (aliases : alias.Aliases) :
    List Str → ChecksAndItems → ChecksAndItems → Prop
  | nil : NameStepsOf w i upsert gs aliases [] s s
  | cons : GuardStepsOf w i upsert n aliases gs s mid →
      NameStepsOf w i upsert gs aliases ns mid out →
      NameStepsOf w i upsert gs aliases (n :: ns) s out

theorem NameStepsOf.unique {w i upsert gs aliases ns s a b}
    (h : NameStepsOf w i upsert gs aliases ns s a)
    (j : NameStepsOf w i upsert gs aliases ns s b) : a = b := by
  induction h with
  | nil => cases j; rfl
  | cons hs _ ih =>
    cases j with
    | cons js jt =>
      cases hs.unique js
      exact ih jt

private theorem name_steps_bound
    {w : descriptor.Writer} {i : Std.Usize} {upsert : Bool}
    {gs : List descriptor.Permission} {ns : List Str} {aliases : alias.Aliases}
    {before after : ChecksAndItems}
    (h : NameStepsOf w i upsert gs aliases ns before after)
    {opMax itemMax : Nat}
    (nvalid : ∀ n ∈ ns, Utf8Valid n.bytes.val ∧ n.bytes.val.length ≤ Storage.userEnd)
    (gkeys : ∀ g ∈ gs, g.key.bytes.val.length ≤ Storage.userEnd)
    (h_op_len : before.1.val.length ≤ opMax)
    (h_it_len : ∀ it ∈ before.2.val, it.checks.val.length ≤ itemMax)
    (h_op : ∀ x ∈ before.1.val, Enforcement.CheckInput x)
    (h_its : ∀ it ∈ before.2.val, ∀ x ∈ it.checks.val, Enforcement.CheckInput x)
    (h_un : ∀ it ∈ before.2.val, it.address = none)
    (h_id : ∀ it ∈ before.2.val, it.chosen_id.bytes.val = [])
    (hopR : w.binding.per_item = false → before.1.val.length + ns.length * (2 * gs.length) ≤ opMax)
    (hitR : w.binding.per_item = true →
      (before.2.val.getD i.val EmptyItem).checks.val.length + ns.length * (2 * gs.length) ≤ itemMax) :
    after.1.val.length ≤ opMax ∧
    (∀ it ∈ after.2.val, it.checks.val.length ≤ itemMax) ∧
    (∀ x ∈ after.1.val, Enforcement.CheckInput x) ∧
    (∀ it ∈ after.2.val, ∀ x ∈ it.checks.val, Enforcement.CheckInput x) ∧
    (∀ it ∈ after.2.val, it.address = none) ∧
    (∀ it ∈ after.2.val, it.chosen_id.bytes.val = []) ∧
    (w.binding.per_item = false → after.2 = before.2 ∧
      after.1.val.length ≤ before.1.val.length + ns.length * (2 * gs.length)) ∧
    (w.binding.per_item = true → after.1 = before.1 ∧ after.2.val.length ≤ max before.2.val.length (i.val + 1) ∧
      (after.2.val.getD i.val EmptyItem).checks.val.length ≤
        (before.2.val.getD i.val EmptyItem).checks.val.length + ns.length * (2 * gs.length) ∧
      ∀ (r : Nat), r ≠ i.val →
        (r < before.2.val.length → after.2.val[r]? = before.2.val[r]?) ∧
        (r ≥ before.2.val.length → ∀ it, after.2.val[r]? = some it → it = EmptyItem)) := by
  induction h with
  | nil =>
    exact ⟨h_op_len, h_it_len, h_op, h_its, h_un, h_id,
      fun _ => ⟨rfl, by simp⟩,
      fun _ => ⟨rfl, Nat.le_max_left .., by simp, fun r _ => ⟨fun _ => rfl, fun ge it h => by
        cases (List.getElem?_eq_none ge).symm.trans h⟩⟩⟩
  | @cons n s mid ns out hs _ ih =>
    have ⟨nv, nr⟩ := nvalid n List.mem_cons_self
    have h1 := guard_steps_bound hs nv nr gkeys h_op_len h_it_len h_op h_its h_un h_id
      (fun hp => by
        have h_or := hopR hp
        change s.1.val.length + (ns.length + 1) * (2 * gs.length) ≤ opMax at h_or
        rw [Nat.succ_mul] at h_or
        omega)
      (fun hp => by
        have h_ir := hitR hp
        change (s.2.val.getD i.val EmptyItem).checks.val.length + (ns.length + 1) * (2 * gs.length) ≤ itemMax at h_ir
        rw [Nat.succ_mul] at h_ir
        omega)
    have h2 := ih (fun n' hn' => nvalid n' (List.mem_cons_of_mem _ hn'))
      h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1
      (fun hp => by
        have h_m1 := (h1.2.2.2.2.2.2.1 hp).2
        have h_or := hopR hp
        change s.1.val.length + (ns.length + 1) * (2 * gs.length) ≤ opMax at h_or
        rw [Nat.succ_mul] at h_or
        omega)
      (fun hp => by
        have h_m1 := (h1.2.2.2.2.2.2.2 hp).2.2.1
        have h_ir := hitR hp
        change (s.2.val.getD i.val EmptyItem).checks.val.length + (ns.length + 1) * (2 * gs.length) ≤ itemMax at h_ir
        rw [Nat.succ_mul] at h_ir
        omega)
    refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, ?_, ?_⟩
    · intro hp
      refine ⟨(h2.2.2.2.2.2.2.1 hp).1.trans (h1.2.2.2.2.2.2.1 hp).1, ?_⟩
      have h_o2 := (h2.2.2.2.2.2.2.1 hp).2
      have h_o1 := (h1.2.2.2.2.2.2.1 hp).2
      change out.1.val.length ≤ s.1.val.length + (ns.length + 1) * (2 * gs.length)
      rw [Nat.succ_mul]; omega
    · intro hp
      have ha := h1.2.2.2.2.2.2.2 hp; have hb := h2.2.2.2.2.2.2.2 hp
      refine ⟨hb.1.trans ha.1, by have := ha.2.1; have := hb.2.1; omega, by
        have h_a1 := ha.2.2.1; have h_b1 := hb.2.2.1
        change (out.2.val.getD i.val EmptyItem).checks.val.length ≤
          (s.2.val.getD i.val EmptyItem).checks.val.length + (ns.length + 1) * (2 * gs.length)
        rw [Nat.succ_mul]; omega,
        fun r hne => ?_⟩
      constructor
      · intro rlt
        have rlt1 : r < mid.2.val.length := by
          by_cases lt1 : r < mid.2.val.length
          · exact lt1
          · have h_eq := (ha.2.2.2 r hne).1 rlt
            rw [List.getElem?_eq_none (Nat.le_of_not_gt lt1), List.getElem?_eq_getElem rlt] at h_eq
            cases h_eq
        exact ((hb.2.2.2 r hne).1 rlt1).trans ((ha.2.2.2 r hne).1 rlt)
      · intro rge it' hit'
        by_cases lt1 : r < mid.2.val.length
        · exact (ha.2.2.2 r hne).2 rge it' (((hb.2.2.2 r hne).1 lt1).symm.trans hit')
        · exact (hb.2.2.2 r hne).2 (Nat.le_of_not_gt lt1) it' hit'

theorem apply_writer_names_exact
    (m : request.Message) (w : descriptor.Writer) (i : Std.Usize) (upsert : Bool)
    (guards : Slice descriptor.Permission) (names : Slice Str)
    (op : alloc.vec.Vec request.Check) (xs : alloc.vec.Vec request.Item)
    (aliases : alias.Aliases)
    (targets : PlanNames.Targets aliases)
    (nvalid : ∀ n ∈ names.val, Utf8Valid n.bytes.val)
    (wcRoom : w.binding.wildcard_variables.val.length + 256 < UScalarTy.Usize.size)
    (slotRoom : w.binding.per_item = true → i.val + 1 < UScalarTy.Usize.size)
    (opRoom : w.binding.per_item = false →
      op.val.length + names.val.length * (2 * guards.val.length) < UScalarTy.Usize.size)
    (itemRoom : w.binding.per_item = true →
      (xs.val.getD i.val EmptyItem).checks.val.length +
        names.val.length * (2 * guards.val.length) < UScalarTy.Usize.size) :
    Gives Eq (request.apply_writer_names m w i upsert guards names op xs aliases)
      (NameStepsOf w i upsert guards.val aliases names.val (op, xs)) := by
  have walk : ∀ (ns : List Str) (op0 : alloc.vec.Vec request.Check) (xs0 : alloc.vec.Vec request.Item),
      (∀ n ∈ ns, Utf8Valid n.bytes.val) →
      (w.binding.per_item = false → op0.val.length + ns.length * (2 * guards.val.length) < UScalarTy.Usize.size) →
      (w.binding.per_item = true →
        (xs0.val.getD i.val EmptyItem).checks.val.length +
          ns.length * (2 * guards.val.length) < UScalarTy.Usize.size) →
      ∃ ticks out, ticks ≤ ns.length + 1 ∧
        Runs (fun (s : core.slice.iter.Iter Str × alloc.vec.Vec request.Check × alloc.vec.Vec request.Item) =>
          request.apply_writer_names_loop.body m w i upsert guards aliases s.1 s.2.1 s.2.2)
          (⟨ns⟩, op0, xs0) ticks (.ok out) ∧
        NameStepsOf w i upsert guards.val aliases ns (op0, xs0) out := by
    intro ns
    induction ns with
    | nil =>
      intro op0 xs0 _ _ _
      exact ⟨1, (op0, xs0), Nat.le_refl _, .done rfl, .nil⟩
    | cons n ns ih =>
      intro op0 xs0 hnv hop0 hit0
      obtain ⟨k, mid, hk, hgrun, hgs, hmf, hmt⟩ := apply_writer_guards_loop_runs m w i upsert guards n aliases
        targets (hnv n List.mem_cons_self) wcRoom slotRoom guards.val.length ⟨0, by decide⟩ op0 xs0
        (Nat.zero_le _) (by simp)
        (fun hp => by
          have h0 := hop0 hp
          change op0.val.length + (ns.length + 1) * (2 * guards.val.length) < UScalarTy.Usize.size at h0
          rw [Nat.succ_mul] at h0; omega)
        (fun hp => by
          have h0 := hit0 hp
          change (xs0.val.getD i.val EmptyItem).checks.val.length + (ns.length + 1) * (2 * guards.val.length) < UScalarTy.Usize.size at h0
          rw [Nat.succ_mul] at h0; omega)
      have budget : k ≤ LoopBound.steps (w, op0, xs0, aliases, (⟨0, by decide⟩ : Std.Usize)) := by
        simp only [LoopBound.steps]; have := guards.bound; omega
      have hcall : request.apply_writer_guards m w i upsert guards n op0 xs0 aliases = .ok mid :=
        hgrun.iterate_eq budget
      obtain ⟨ticks, out, ht, hrun, htail⟩ := ih mid.1 mid.2
        (fun n' hn' => hnv n' (List.mem_cons_of_mem _ hn'))
        (fun hp => by
          have hm := (hmf hp).2; have h0 := hop0 hp
          change op0.val.length + (ns.length + 1) * (2 * guards.val.length) < UScalarTy.Usize.size at h0
          rw [Nat.succ_mul] at h0; omega)
        (fun hp => by
          have hm := (hmt hp).2.2.1; have h0 := hit0 hp
          change (xs0.val.getD i.val EmptyItem).checks.val.length + (ns.length + 1) * (2 * guards.val.length) < UScalarTy.Usize.size at h0
          rw [Nat.succ_mul] at h0; omega)
      refine ⟨ticks + 1, out, Nat.succ_le_succ ht, .cont ?_ hrun, .cons (by simpa using hgs) htail⟩
      simp only [request.apply_writer_names_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, hcall]
  refine of_total ?_ (fun _ _ => NameStepsOf.unique)
  obtain ⟨ticks, out, ht, hrun, hsteps⟩ := walk names.val op xs nvalid opRoom itemRoom
  have budget : ticks ≤ LoopBound.steps ((⟨names.val⟩ : core.slice.iter.Iter Str), op, xs) := by
    simp only [LoopBound.steps]; exact ht
  have call : request.apply_writer_names_loop ⟨names.val⟩ m w i upsert guards op xs aliases = .ok out :=
    hrun.iterate_eq budget
  exact ⟨out, call, hsteps⟩

/-! ## `apply_writer_step`, `apply_writer`, and `writer_law` -/

/-- What one write triggers, under its own mask and the mask its batch shares. -/
def TriggeredBy (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (s : guards.Selection)
    (r : guards.Writes) : Prop :=
  ∃ shared, HoistedMaskOf m d shared ∧ GuardRules.Triggered w (s.asked shared) r

theorem TriggeredBy.unique {m d w s a b} (h : TriggeredBy m d w s a) (j : TriggeredBy m d w s b) : a = b := by
  obtain ⟨_, ha, h⟩ := h; obtain ⟨_, hb, j⟩ := j
  cases hoisted_mask_unique ha hb
  exact h.unique j

def WriterStepOf (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (i : Std.Usize)
    (aliases : alias.Aliases) (before : ChecksAndItems × alloc.vec.Vec request.WriteSelection)
    (out : WriterOutput) : Prop :=
  ∃ s r names mid,
    WriterSelectionOf m d w i s ∧
    TriggeredBy m d w s r ∧
    out.1 = r.invalid ∧
    out.2.2.2.val = before.2.val ++ [Entry w i s r] ∧
    WriterNamesOf m d w i names ∧
    NameStepsOf w i s.upsert r.guards.val aliases names.val before.1 mid ∧
    out.2.1 = mid.1 ∧
    (if s.upsert = true ∧ Standard d .BatchUpdate then
      ∃ padded it, Reserved mid.2.val i (true, padded) ∧ padded.val[i.val]? = some it ∧
        ∃ cs, Reported d it.checks.val cs.val ∧ out.2.2.1.val = padded.val.set i.val { it with checks := cs }
    else out.2.2.1 = mid.2)

theorem apply_writer_step_exact
    (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer) (i : Std.Usize)
    (op : alloc.vec.Vec request.Check) (xs : alloc.vec.Vec request.Item)
    (sels : alloc.vec.Vec request.WriteSelection)
    (aliases : alias.Aliases) (cap : Nat)
    {shared : Option (alloc.vec.Vec Str)} (hoisted : HoistedMaskOf m d shared)
    {b : guards.BatchMask} (read : guards.Writer.read_batch_mask w shared = .ok b)
    (writer : d.writer = some w)
    (ready : WriterReady m d aliases cap)
    (selRoom : sels.val.length + 1 < UScalarTy.Usize.size)
    (slotRoom : w.binding.per_item = true ∨ Standard d .BatchUpdate → i.val + 1 < UScalarTy.Usize.size)
    (opRoom : w.binding.per_item = false →
      op.val.length + 2 * WriterGuards d < UScalarTy.Usize.size)
    (itemRoom : w.binding.per_item = true →
      (xs.val.getD i.val EmptyItem).checks.val.length + 4 * WriterGuards d < UScalarTy.Usize.size) :
    Gives Eq (request.apply_writer_step m d b i op xs sels aliases)
      (WriterStepOf m d w i aliases ((op, xs), sels)) := by
  obtain ⟨hground, hnamed, hbv, hbr, hbl, hpaths, hwc, hgkeys, hcb⟩ := ready.writer w writer
  have hvg : WriterGuards d = (SchemaRules.AllGuards w.shape.messages.val).length := by
    simp [WriterGuards, writer]
  have step_unique : ∀ a b,
      WriterStepOf m d w i aliases ((op, xs), sels) a →
      WriterStepOf m d w i aliases ((op, xs), sels) b → a = b := by
    rintro a b ⟨sa, ra, na, ma, hsa, hra, hia, hwa, hna, hstepa, hopa, hita⟩
      ⟨sb, rb, nb, mb, hsb, hrb, hib, hwb, hnb, hstepb, hopb, hitb⟩
    cases WriterSelectionOf.unique hsa hsb
    cases TriggeredBy.unique hra hrb
    have hneq : na = nb := Gives.unique
      (writer_names_exact m d w i ready.sound hbv (by omega) hpaths) hna hnb
    cases hneq
    cases NameStepsOf.unique hstepa hstepb
    have h1 : a.1 = b.1 := hia.trans hib.symm
    have h2 : a.2.1 = b.2.1 := hopa.trans hopb.symm
    have h4 : a.2.2.2 = b.2.2.2 := Slice.val_inj (hwa.trans hwb.symm)
    have h3 : a.2.2.1 = b.2.2.1 := by
      by_cases hc : sa.upsert = true ∧ Standard d .BatchUpdate
      · simp only [hc] at hita hitb
        obtain ⟨pa, ia, ⟨_, hpa⟩, hia', csa, hcsa, hea⟩ := hita
        obtain ⟨pb, ib, ⟨_, hpb⟩, hib', csb, hcsb, heb⟩ := hitb
        cases Slice.val_inj (hpa.trans hpb.symm)
        cases hia'.symm.trans hib'
        have hcs_eq : csa.val = csb.val := by
          unfold Reported at hcsa hcsb
          by_cases hind : Indirect ia.checks.val
          · rw [pick_true hind] at hcsa hcsb
            obtain ⟨ka, hka, eqa⟩ := hcsa
            obtain ⟨kb, hkb, eqb⟩ := hcsb
            cases Gives.unique (Enforcement.primary d) hka hkb
            exact eqa.trans eqb.symm
          · rw [pick_false hind] at hcsa hcsb
            exact hcsa.trans hcsb.symm
        cases Slice.val_inj hcs_eq
        exact Slice.val_inj (hea.trans heb.symm)
      · simp only [hc, ite_false] at hita hitb
        exact hita.trans hitb.symm
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  refine of_total ?_ step_unique
  obtain ⟨s, _, hs_run, rfl, hs_law⟩ := writer_selection_exact m d w i ready.sound hnamed hbv hbr hbl
  have hs := (hs_law s).mpr rfl
  obtain ⟨_, r, hread, hr_run, hr⟩ := GuardsSelect.select_exact w shared s hground
    (fun _ h => hoisted_mask_short ready.sound (h ▸ hoisted)) (hs.fitting ready.sound hnamed)
  cases read.symm.trans hread
  have hguards_le : r.guards.val.length ≤ WriterGuards d := by
    rw [hvg]; exact triggered_guards_le hr
  obtain ⟨names, _, hn_run, rfl, hn_law⟩ := writer_names_exact m d w i ready.sound hbv (by omega) hpaths
  have hn := (hn_law names).mpr rfl
  have hnc := hn.count
  have hnin : ∀ t ∈ names.val, Utf8Valid t.bytes.val := fun t ht => (hn.input ready.sound t ht).1
  obtain ⟨mid, _, hm_run, rfl, hm_law⟩ := apply_writer_names_exact m w i s.upsert r.guards names op xs aliases
    ready.targets hnin hwc (fun hp => slotRoom (Or.inl hp))
    (fun hp => by
      have hc : names.val.length ≤ 1 := by simpa [hp] using hnc
      have := opRoom hp
      have := Nat.mul_le_mul hc (Nat.mul_le_mul_left 2 hguards_le)
      omega)
    (fun hp => by
      have hc : names.val.length ≤ 2 := by simpa [hp] using hnc
      have := itemRoom hp
      have := Nat.mul_le_mul hc (Nat.mul_le_mul_left 2 hguards_le)
      omega)
  have hmid := (hm_law mid).mpr rfl
  obtain ⟨sels1, hsels_run, hsels_val⟩ := Triple.total (Triple.push_spec sels (Entry w i s r)) selRoom
  have tail_runs : ∃ (outItems : alloc.vec.Vec request.Item),
      (if s.upsert then do
        let b ← descriptor.Method.is_standard d .BatchUpdate
        if b then do
          let (_, items2) ← request.ensure_item mid.2 i
          let (it, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Item) items2 i
          let v ← request.report_update d it.checks
          Result.ok (back { it with checks := v })
        else Result.ok mid.2
      else Result.ok mid.2) = .ok outItems ∧
      (if s.upsert = true ∧ Standard d .BatchUpdate then
        ∃ padded it, Reserved mid.2.val i (true, padded) ∧ padded.val[i.val]? = some it ∧
          ∃ cs, Reported d it.checks.val cs.val ∧ outItems.val = padded.val.set i.val { it with checks := cs }
      else outItems = mid.2) := by
    cases hup : s.upsert with
    | false => exact ⟨mid.2, rfl, by simp⟩
    | true =>
      obtain ⟨std, _, hstd_run, rfl, hstd_law⟩ := standard d .BatchUpdate
      have hstd_iff := (hstd_law std).mpr rfl
      cases std with
      | false =>
        have hno : ¬ Standard d .BatchUpdate := mt hstd_iff.mpr Bool.false_ne_true
        exact ⟨mid.2, by simp [hstd_run], by simp [hno]⟩
      | true =>
        have hyes : Standard d .BatchUpdate := hstd_iff.mp rfl
        obtain ⟨⟨flag, padded⟩, _, hres_run, rfl, hres_law⟩ := reserve mid.2 i (slotRoom (Or.inr hyes))
        have hres := (hres_law (flag, padded)).mpr rfl
        have hflag : flag = true := hres.1
        subst flag
        have inside := Reserved.inside hres
        let it := padded.val[i.val]
        have atI : padded.val[i.val]? = some it := List.getElem?_eq_getElem inside
        obtain ⟨⟨orig, put⟩, hmut, hfound, hback⟩ := Triple.total (Triple.vec_index_mut_spec padded i) inside
        have horig : orig = it := Option.some.inj (hfound.symm.trans atI)
        subst orig
        obtain ⟨cs, _, hrep_run, rfl, hrep_law⟩ := report_update d it.checks
        have hrep := (hrep_law cs.val).mpr rfl
        refine ⟨put { it with checks := cs }, by simp only [hstd_run, hres_run, hmut, hrep_run, bind_ok, ite_true], ?_⟩
        simp only [true_and, hyes, ite_true]
        exact ⟨padded, it, hres, atI, cs, hrep, hback _⟩
  obtain ⟨outItems, htail_run, htail_law⟩ := tail_runs
  refine ⟨(r.invalid, mid.1, outItems, sels1), ?_,
    s, r, names, mid, hs, ⟨shared, hoisted, hr⟩, rfl, hsels_val, hn, hmid, rfl, htail_law⟩
  unfold request.apply_writer_step
  rw [writer]
  dsimp only
  rw [hs_run, bind_ok, hr_run, bind_ok]
  have hsels' : sels.push (Entry w i s r) = Result.ok sels1 := hsels_run
  cases hp : w.binding.per_item <;> cases hop : w.operation <;> cases hup : s.upsert <;>
    simp only [Entry, hp, hop, hup, ite_true, Bool.false_eq_true, ite_false, textClone, bind_ok,
      alloc.vec.Vec.deref_eq] at hsels' hm_run htail_run ⊢ <;>
    rw [hsels', bind_ok, hn_run, bind_ok, hm_run, bind_ok]
  all_goals
    first
    | rw [Result.ok.inj htail_run]
    | (obtain ⟨std, hstd, hrest⟩ := Follow.passed htail_run
       rw [hstd, bind_ok]
       cases std with
       | false =>
         simp only [Bool.false_eq_true, ite_false] at hrest ⊢
         rw [Result.ok.inj hrest]
       | true =>
         simp only [ite_true] at hrest ⊢
         obtain ⟨⟨fl, pad⟩, hres, hrest2⟩ := Follow.passed hrest
         obtain ⟨⟨orig, put⟩, hmut, hrest3⟩ := Follow.passed hrest2
         obtain ⟨cs, hrep, hfin⟩ := Follow.passed hrest3
         rw [hres, bind_ok, hmut, bind_ok, hrep, bind_ok, Result.ok.inj hfin])

def WriterMarkOf (perItem : Bool) (i : Std.Usize) (stepBad prevBad : Bool)
    (items : alloc.vec.Vec request.Item) (outBad : Bool) (outItems : alloc.vec.Vec request.Item) : Prop :=
  if stepBad then
    if perItem then
      ∃ padded it, Reserved items.val i (true, padded) ∧ padded.val[i.val]? = some it ∧
        outItems.val = padded.val.set i.val { it with invalid := true } ∧ outBad = prevBad
    else outItems = items ∧ outBad = true
  else outItems = items ∧ outBad = prevBad

theorem WriterMarkOf.unique {perItem i stepBad prevBad items b1 i1 b2 i2}
    (h : WriterMarkOf perItem i stepBad prevBad items b1 i1)
    (j : WriterMarkOf perItem i stepBad prevBad items b2 i2) : b1 = b2 ∧ i1 = i2 := by
  unfold WriterMarkOf at h j
  cases stepBad with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h j
    exact ⟨h.2.trans j.2.symm, h.1.trans j.1.symm⟩
  | true =>
    simp only [ite_true] at h j
    cases perItem with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h j
      exact ⟨h.2.trans j.2.symm, h.1.trans j.1.symm⟩
    | true =>
      simp only [ite_true] at h j
      obtain ⟨p1, it1, ⟨_, hp1⟩, hi1, ho1, hb1⟩ := h
      obtain ⟨p2, it2, ⟨_, hp2⟩, hi2, ho2, hb2⟩ := j
      cases Slice.val_inj (hp1.trans hp2.symm)
      cases hi1.symm.trans hi2
      exact ⟨hb1.trans hb2.symm, Slice.val_inj (ho1.trans ho2.symm)⟩

inductive WriterLoopOf (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer)
    (aliases : alias.Aliases) (count : Nat) :
    Nat → ChecksAndItems × alloc.vec.Vec request.WriteSelection → Bool → WriterOutput → Prop
  | done : count ≤ i → WriterLoopOf m d w aliases count i (ci, sels) bad (bad, ci.1, ci.2, sels)
  | step (i : Std.Usize) (lt : i.val < count) :
      WriterStepOf m d w i aliases (ci, sels) (sb, op1, it1, sels1) →
      WriterMarkOf w.binding.per_item i sb bad it1 bad2 it2 →
      WriterLoopOf m d w aliases count (i.val + 1) ((op1, it2), sels1) bad2 out →
      WriterLoopOf m d w aliases count i.val (ci, sels) bad out

theorem WriterLoopOf.unique {m d w aliases count i st bad a b}
    (h : WriterLoopOf m d w aliases count i st bad a)
    (j : WriterLoopOf m d w aliases count i st bad b)
    (step_one : ∀ (idx : Std.Usize) s x y, idx.val < count →
      WriterStepOf m d w idx aliases s x → WriterStepOf m d w idx aliases s y → x = y) :
    a = b := by
  revert b
  induction h with
  | done hle =>
    intro b j
    cases j with
    | done => rfl
    | step idx lt => omega
  | @step ci sels sb op1 it1 sels1 bad bad2 it2 out idx lt hs hm _ ih =>
    intro b j
    generalize hk : idx.val = k at j
    cases j with
    | done hle => omega
    | step idx' lt' js jm jt =>
      have heq : idx = idx' := UScalar.val_inj hk
      subst idx'
      cases step_one idx _ _ _ lt hs js
      obtain ⟨rfl, rfl⟩ := hm.unique jm
      exact ih jt

def WriterAppliedOf (m : request.Message) (d : descriptor.Method) (aliases : alias.Aliases)
    (state : ChecksAndItems) (out : WriterOutput) : Prop :=
  match d.writer with
  | none => out = (false, state.1, state.2, alloc.vec.Vec.new _)
  | some w =>
    ∃ count, WriterCountOf m d w count ∧
      WriterLoopOf m d w aliases count.val 0 (state, alloc.vec.Vec.new _) false out

private theorem writer_mark_runs (perItem : Bool) (i : Std.Usize) (sb prevBad : Bool)
    (items : alloc.vec.Vec request.Item)
    (slotRoom : perItem = true → i.val + 1 < UScalarTy.Usize.size) :
    ∃ (outItems : alloc.vec.Vec request.Item) (outBad : Bool),
      (if sb then do
        let (v1, b2) ← if perItem then do
          let (_, items3) ← request.ensure_item items i
          let (it, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Item) items3 i
          Result.ok (back { it with invalid := true }, prevBad)
        else Result.ok (items, true)
        Result.ok (v1, b2)
      else Result.ok (items, prevBad)) = .ok (outItems, outBad) ∧
      WriterMarkOf perItem i sb prevBad items outBad outItems := by
  cases sb with
  | false => exact ⟨items, prevBad, rfl, by simp [WriterMarkOf]⟩
  | true =>
    cases perItem with
    | false => exact ⟨items, true, rfl, by simp [WriterMarkOf]⟩
    | true =>
      obtain ⟨⟨flag, padded⟩, _, hres_run, rfl, hres_law⟩ := reserve items i (slotRoom rfl)
      have hres := (hres_law (flag, padded)).mpr rfl
      have hflag : flag = true := hres.1
      subst flag
      have inside := Reserved.inside hres
      let it := padded.val[i.val]
      have atI : padded.val[i.val]? = some it := List.getElem?_eq_getElem inside
      obtain ⟨⟨orig, put⟩, hmut, hfound, hback⟩ := Triple.total (Triple.vec_index_mut_spec padded i) inside
      have horig : orig = it := Option.some.inj (hfound.symm.trans atI)
      subst orig
      exact ⟨put { it with invalid := true }, prevBad, by simp only [hres_run, hmut, bind_ok, ite_true],
        by simp only [WriterMarkOf, ite_true]; exact ⟨padded, it, hres, atI, hback _, trivial⟩⟩

private theorem writer_mark_preserves
    {perItem : Bool} {i : Std.Usize} {sb prevBad : Bool} {items outItems : alloc.vec.Vec request.Item}
    {outBad : Bool} (h : WriterMarkOf perItem i sb prevBad items outBad outItems) :
    outItems.val.length ≤ max items.val.length (i.val + 1) ∧
    (∀ P : request.Item → Prop, P EmptyItem →
      (∀ x ∈ items.val, P x) →
      (∀ x, P x → P { x with invalid := true }) →
      ∀ y ∈ outItems.val, P y) ∧
    (∀ r, r ≠ i.val →
      (r < items.val.length → outItems.val[r]? = items.val[r]?) ∧
      (r ≥ items.val.length → ∀ it, outItems.val[r]? = some it → it = EmptyItem)) ∧
    ((outItems.val.getD i.val EmptyItem).checks = (items.val.getD i.val EmptyItem).checks) := by
  unfold WriterMarkOf at h
  have stay : outItems = items →
      outItems.val.length ≤ max items.val.length (i.val + 1) ∧
      (∀ P : request.Item → Prop, P EmptyItem →
        (∀ x ∈ items.val, P x) →
        (∀ x, P x → P { x with invalid := true }) →
        ∀ y ∈ outItems.val, P y) ∧
      (∀ r, r ≠ i.val →
        (r < items.val.length → outItems.val[r]? = items.val[r]?) ∧
        (r ≥ items.val.length → ∀ it, outItems.val[r]? = some it → it = EmptyItem)) ∧
      ((outItems.val.getD i.val EmptyItem).checks = (items.val.getD i.val EmptyItem).checks) := fun eq => by
    rw [eq]
    exact ⟨Nat.le_max_left .., fun _ _ hall _ _ hy => hall _ hy,
      fun r _ => ⟨fun _ => rfl, fun ge it h' => by cases (List.getElem?_eq_none ge).symm.trans h'⟩, rfl⟩
  cases sb with
  | false => simp only [Bool.false_eq_true, ite_false] at h; exact stay h.1
  | true =>
    simp only [ite_true] at h
    cases perItem with
    | false => simp only [Bool.false_eq_true, ite_false] at h; exact stay h.1
    | true =>
      simp only [ite_true] at h
      obtain ⟨padded, it, ⟨_, hpad⟩, hit, hset, _⟩ := h
      have hpad_len : padded.val.length = max items.val.length (i.val + 1) := by
        rw [hpad, List.length_append, List.length_replicate]; omega
      have hlt_i : i.val < padded.val.length := (List.getElem?_eq_some_iff.mp hit).1
      have h_it_getD : it = items.val.getD i.val EmptyItem := by
        by_cases lt : i.val < items.val.length
        · rw [hpad, List.getElem?_append_left lt] at hit; simp [List.getD_eq_getElem?_getD, hit]
        · rw [hpad, List.getElem?_append_right (by omega), List.getElem?_replicate,
            ite_eq_left (by omega : i.val - items.val.length < i.val + 1 - items.val.length)] at hit
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : items.val.length ≤ i.val),
            Option.some.inj hit]
      refine ⟨by rw [hset, List.length_set, hpad_len]; exact Nat.le_refl _, ?_, ?_, ?_⟩
      · intro P hE hall hinv y hy
        rw [hset] at hy
        obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
        have hPpad : ∀ z ∈ padded.val, P z := fun z hz => by
          rw [hpad] at hz
          rcases List.mem_append.mp hz with h1 | h2
          · exact hall z h1
          · rw [List.eq_of_mem_replicate h2]; exact hE
        by_cases ek : k = i.val
        · subst k; rw [List.getElem_set_self] at hky
          exact hky ▸ hinv it (hPpad it (List.mem_of_getElem? hit))
        · rw [List.getElem_set_ne (Ne.symm ek)] at hky
          exact hPpad _ (hky ▸ List.getElem_mem (by rw [List.length_set] at hk; exact hk))
      · intro r hne
        constructor
        · intro lt
          rw [hset, List.getElem?_set_ne (Ne.symm hne), hpad, List.getElem?_append_left lt]
        · intro ge x hx
          rw [hset, List.getElem?_set_ne (Ne.symm hne), hpad, List.getElem?_append_right ge,
            List.getElem?_replicate] at hx
          split at hx
          · exact (Option.some.inj hx).symm
          · cases hx
      · have hget : outItems.val[i.val]? = some { it with invalid := true } := by
          rw [hset, List.getElem?_set_self hlt_i]
        simp [List.getD_eq_getElem?_getD, hget, h_it_getD]

private theorem writer_step_preserves
    {m : request.Message} {d : descriptor.Method} {w : descriptor.Writer} {i : Std.Usize}
    {aliases : alias.Aliases} {cap : Nat}
    {before : ChecksAndItems × alloc.vec.Vec request.WriteSelection} {out : WriterOutput}
    (writer : d.writer = some w) (ready : WriterReady m d aliases cap)
    (hstep : WriterStepOf m d w i aliases before out)
    (h_op_len : before.1.1.val.length ≤ d.requirements.val.length + 2 * WriterGuards d)
    (h_op_base : w.binding.per_item = false → before.1.1.val.length ≤ d.requirements.val.length)
    (h_it_len : ∀ it ∈ before.1.2.val, it.checks.val.length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d)
    (h_it_base : w.binding.per_item = true →
      (before.1.2.val.getD i.val EmptyItem).checks.val.length ≤ 2 * d.requirements.val.length)
    (h_op : ∀ x ∈ before.1.1.val, Enforcement.CheckInput x)
    (h_its : ∀ it ∈ before.1.2.val, ∀ x ∈ it.checks.val, Enforcement.CheckInput x)
    (h_un : ∀ it ∈ before.1.2.val, it.address = none)
    (h_id : ∀ it ∈ before.1.2.val, it.chosen_id.bytes.val = []) :
    out.2.1.val.length ≤ d.requirements.val.length + 2 * WriterGuards d ∧
    (∀ it ∈ out.2.2.1.val, it.checks.val.length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d) ∧
    (∀ x ∈ out.2.1.val, Enforcement.CheckInput x) ∧
    (∀ it ∈ out.2.2.1.val, ∀ x ∈ it.checks.val, Enforcement.CheckInput x) ∧
    (∀ it ∈ out.2.2.1.val, it.address = none) ∧
    (∀ it ∈ out.2.2.1.val, it.chosen_id.bytes.val = []) ∧
    (w.binding.per_item = false →
      out.2.2.1.val.length ≤ if Standard d .BatchUpdate then max before.1.2.val.length (i.val + 1) else before.1.2.val.length) ∧
    (w.binding.per_item = true → out.2.1 = before.1.1 ∧
      out.2.2.1.val.length ≤ max before.1.2.val.length (i.val + 1) ∧
      ∀ (r : Nat), r ≠ i.val →
        (r < before.1.2.val.length → out.2.2.1.val[r]? = before.1.2.val[r]?) ∧
        (r ≥ before.1.2.val.length → ∀ it, out.2.2.1.val[r]? = some it → it = EmptyItem)) ∧
    out.2.2.2.val.length = before.2.val.length + 1 := by
  obtain ⟨s, r, names, mid, _, ⟨_, _, hr⟩, _, hws, hn, hns, hop, hrep_branch⟩ := hstep
  obtain ⟨_, _, _, _, _, _, _, hgkeys, _⟩ := ready.writer w writer
  have hvg : WriterGuards d = (SchemaRules.AllGuards w.shape.messages.val).length := by
    simp [WriterGuards, writer]
  have hgl : r.guards.val.length ≤ WriterGuards d := by
    rw [hvg]; exact triggered_guards_le hr
  have hgkeys' : ∀ g ∈ r.guards.val, g.key.bytes.val.length ≤ Storage.userEnd := by
    intro g hg
    obtain ⟨ms, hms, f, hf, hfg⟩ := triggered_guards_mem hr g hg
    exact hgkeys ms hms f hf g hfg
  have hnc := hn.count
  have hnin := hn.input ready.sound
  have hm := name_steps_bound hns hnin hgkeys' h_op_len h_it_len h_op h_its h_un h_id
    (fun hp => by
      have hc : names.val.length ≤ 1 := by simpa [hp] using hnc
      have := h_op_base hp
      have := Nat.mul_le_mul hc (Nat.mul_le_mul_left 2 hgl)
      omega)
    (fun hp => by
      have hc : names.val.length ≤ 2 := by simpa [hp] using hnc
      have h_b := h_it_base hp
      have := Nat.mul_le_mul hc (Nat.mul_le_mul_left 2 hgl)
      omega)
  have hsel_len : out.2.2.2.val.length = before.2.val.length + 1 := by
    rw [hws, List.length_append, List.length_singleton]
  have hmid_after : out.2.2.1.val.length ≤ max mid.2.val.length (i.val + 1) ∧
      (∀ it ∈ out.2.2.1.val, it.checks.val.length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d) ∧
      (∀ it ∈ out.2.2.1.val, ∀ x ∈ it.checks.val, Enforcement.CheckInput x) ∧
      (∀ it ∈ out.2.2.1.val, it.address = none) ∧
      (∀ it ∈ out.2.2.1.val, it.chosen_id.bytes.val = []) ∧
      (∀ r, r ≠ i.val →
        (r < mid.2.val.length → out.2.2.1.val[r]? = mid.2.val[r]?) ∧
        (r ≥ mid.2.val.length → ∀ it, out.2.2.1.val[r]? = some it → it = EmptyItem)) := by
    by_cases hbu : s.upsert = true ∧ Standard d .BatchUpdate
    · simp only [hbu] at hrep_branch
      obtain ⟨padded, it, ⟨_, hpad⟩, hit, cs, hcs, hset⟩ := hrep_branch
      have hpad_len : padded.val.length = max mid.2.val.length (i.val + 1) := by
        rw [hpad, List.length_append, List.length_replicate]; omega
      have hcs_len : cs.val.length = it.checks.val.length := by
        rcases hcs with ⟨_, key, _, eq⟩ | ⟨_, eq⟩
        · rw [eq, List.length_map]
        · rw [eq]
      have hcs_in : ∀ x ∈ it.checks.val, Enforcement.CheckInput x := by
        by_cases lt : i.val < mid.2.val.length
        · rw [hpad, List.getElem?_append_left lt] at hit
          exact hm.2.2.2.1 it (List.mem_of_getElem? hit)
        · rw [hpad, List.getElem?_append_right (by omega), List.getElem?_replicate,
            ite_eq_left (by omega : i.val - mid.2.val.length < i.val + 1 - mid.2.val.length)] at hit
          rw [← Option.some.inj hit]; simp [EmptyItem]
      have hcs_in' : ∀ x ∈ cs.val, Enforcement.CheckInput x := by
        rcases hcs with ⟨_, key, hprim, eq⟩ | ⟨_, eq⟩
        · intro x hx; rw [eq] at hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          have hyi := hcs_in y hy
          exact ⟨hyi.text, hyi.bytes, ready.primaryKey key hprim, hyi.name, hyi.wild, hyi.absent, hyi.gone⟩
        · rw [eq]; exact hcs_in
      have hpad_mem : ∀ P : request.Item → Prop, (∀ x ∈ mid.2.val, P x) → P EmptyItem →
          ∀ x ∈ padded.val, P x := fun P hm' he x hx => by
        rw [hpad] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hm' x h1
        · rw [List.eq_of_mem_replicate h2]; exact he
      have hset_mem : ∀ x ∈ out.2.2.1.val, x ∈ padded.val ∨ x = { it with checks := cs } := by
        intro x hx; rw [hset] at hx
        obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
        by_cases ek : k = i.val
        · subst k; rw [List.getElem_set_self] at hkx; exact Or.inr hkx.symm
        · rw [List.getElem_set_ne (Ne.symm ek)] at hkx
          exact Or.inl (hkx ▸ List.getElem_mem (by rw [List.length_set] at hk; exact hk))
      refine ⟨by rw [hset, List.length_set, hpad_len]; exact Nat.le_refl _,
        fun x hx => by
          rcases hset_mem x hx with hp | rfl
          · exact hpad_mem _ hm.2.1 (by simp [EmptyItem]) x hp
          · rw [hcs_len]; exact hpad_mem _ hm.2.1 (by simp [EmptyItem]) it (List.mem_of_getElem? hit),
        fun x hx c hc => by
          rcases hset_mem x hx with hp | rfl
          · exact hpad_mem (fun z => ∀ y ∈ z.checks.val, Enforcement.CheckInput y)
              hm.2.2.2.1 (by simp [EmptyItem]) x hp c hc
          · exact hcs_in' c hc,
        fun x hx => by
          rcases hset_mem x hx with hp | rfl
          · exact hpad_mem _ hm.2.2.2.2.1 rfl x hp
          · exact hpad_mem _ hm.2.2.2.2.1 rfl it (List.mem_of_getElem? hit),
        fun x hx => by
          rcases hset_mem x hx with hp | rfl
          · exact hpad_mem _ hm.2.2.2.2.2.1 rfl x hp
          · exact hpad_mem _ hm.2.2.2.2.2.1 rfl it (List.mem_of_getElem? hit),
        fun r hne => ⟨fun lt => by
            rw [hset, List.getElem?_set_ne (Ne.symm hne), hpad, List.getElem?_append_left lt],
          fun ge x hx => by
            rw [hset, List.getElem?_set_ne (Ne.symm hne), hpad, List.getElem?_append_right ge,
              List.getElem?_replicate] at hx
            split at hx
            · exact (Option.some.inj hx).symm
            · cases hx⟩⟩
    · simp only [hbu, ite_false] at hrep_branch
      rw [hrep_branch]
      exact ⟨Nat.le_max_left .., hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
        fun r _ => ⟨fun _ => rfl, fun ge it h => by cases (List.getElem?_eq_none ge).symm.trans h⟩⟩
  refine ⟨by rw [hop]; exact hm.1, hmid_after.2.1, by rw [hop]; exact hm.2.2.1,
    hmid_after.2.2.1, hmid_after.2.2.2.1, hmid_after.2.2.2.2.1, ?_, ?_, hsel_len⟩
  · intro hp
    have hmeq : mid.2 = before.1.2 := (hm.2.2.2.2.2.2.1 hp).1
    by_cases hbu : s.upsert = true ∧ Standard d .BatchUpdate
    · simp only [hbu.2, ite_true]
      rw [← hmeq]; exact hmid_after.1
    · simp only [hbu, ite_false] at hrep_branch
      rw [hrep_branch, hmeq]
      by_cases hstd : Standard d .BatchUpdate
      · simp only [hstd, ite_true]; exact Nat.le_max_left ..
      · simp only [hstd, ite_false]; exact Nat.le_refl _
  · intro hp
    have hmt := hm.2.2.2.2.2.2.2 hp
    refine ⟨hop.trans hmt.1, by omega, fun r hne => ?_⟩
    constructor
    · intro rlt
      have rlt1 : r < mid.2.val.length := by
        by_cases lt1 : r < mid.2.val.length
        · exact lt1
        · have := (hmt.2.2.2 r hne).1 rlt
          rw [List.getElem?_eq_none (Nat.le_of_not_gt lt1), List.getElem?_eq_getElem rlt] at this
          cases this
      exact ((hmid_after.2.2.2.2.2 r hne).1 rlt1).trans ((hmt.2.2.2 r hne).1 rlt)
    · intro rge it' hit'
      by_cases lt1 : r < mid.2.val.length
      · exact (hmt.2.2.2 r hne).2 rge it' (((hmid_after.2.2.2.2.2 r hne).1 lt1).symm.trans hit')
      · exact (hmid_after.2.2.2.2.2 r hne).2 (Nat.le_of_not_gt lt1) it' hit'

private theorem writer_step_and_mark
    {m : request.Message} {d : descriptor.Method} {w : descriptor.Writer} {i : Std.Usize}
    {aliases : alias.Aliases} {cap : Nat} {count : Nat}
    {op : alloc.vec.Vec request.Check} {xs : alloc.vec.Vec request.Item}
    {sels : alloc.vec.Vec request.WriteSelection} {bad : Bool}
    {sb : Bool} {op1 : alloc.vec.Vec request.Check} {it1 : alloc.vec.Vec request.Item}
    {sels1 : alloc.vec.Vec request.WriteSelection} {bad2 : Bool} {it2 : alloc.vec.Vec request.Item}
    (hw : d.writer = some w) (ready : WriterReady m d aliases cap)
    (_hcount_le : count ≤ max 1 cap)
    (hcount_pi : w.binding.per_item = true → count ≤ cap)
    (hcount_ni : w.binding.per_item = false → count = 1)
    (lt : i.val < count)
    (hstep : WriterStepOf m d w i aliases ((op, xs), sels) (sb, op1, it1, sels1))
    (hmark : WriterMarkOf w.binding.per_item i sb bad it1 bad2 it2)
    (hxs : xs.val.length ≤ cap)
    (hop : op.val.length ≤ d.requirements.val.length + 2 * WriterGuards d)
    (hopb : w.binding.per_item = false → op.val.length ≤ d.requirements.val.length)
    (hit : ∀ it ∈ xs.val, it.checks.val.length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d)
    (hitb : w.binding.per_item = true → ∀ r, r ≥ i.val → ∀ it, xs.val[r]? = some it →
      it.checks.val.length ≤ 2 * d.requirements.val.length)
    (hopin : ∀ c ∈ op.val, Enforcement.CheckInput c)
    (hitsin : ∀ it ∈ xs.val, ∀ c ∈ it.checks.val, Enforcement.CheckInput c)
    (hun : ∀ it ∈ xs.val, it.address = none)
    (hid : ∀ it ∈ xs.val, it.chosen_id.bytes.val = []) :
    it2.val.length ≤ cap ∧
    op1.val.length ≤ d.requirements.val.length + 2 * WriterGuards d ∧
    (∀ it ∈ it2.val, it.checks.val.length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d) ∧
    (w.binding.per_item = true → ∀ r, r ≥ i.val + 1 → ∀ it, it2.val[r]? = some it →
      it.checks.val.length ≤ 2 * d.requirements.val.length) ∧
    (∀ c ∈ op1.val, Enforcement.CheckInput c) ∧
    (∀ it ∈ it2.val, ∀ c ∈ it.checks.val, Enforcement.CheckInput c) ∧
    (∀ it ∈ it2.val, it.address = none) ∧
    (∀ it ∈ it2.val, it.chosen_id.bytes.val = []) ∧
    sels1.val.length = sels.val.length + 1 := by
  have hidx_base : w.binding.per_item = true →
      (xs.val.getD i.val EmptyItem).checks.val.length ≤ 2 * d.requirements.val.length := by
    intro hp
    cases hget : xs.val[i.val]? with
    | none => simp [List.getD_eq_getElem?_getD, hget, EmptyItem]
    | some it => simpa [List.getD_eq_getElem?_getD, hget] using hitb hp i.val (Nat.le_refl _) it hget
  have hpres := writer_step_preserves hw ready hstep hop hopb hit hidx_base hopin hitsin hun hid
  have hmp := writer_mark_preserves hmark
  refine ⟨?_, hpres.1, ?_, ?_, hpres.2.2.1, ?_, ?_, ?_, hpres.2.2.2.2.2.2.2.2⟩
  · cases hp : w.binding.per_item with
    | false =>
      have hm_eq : it2 = it1 := by
        unfold WriterMarkOf at hmark; cases sb <;> simp [hp] at hmark ⊢ <;> exact hmark.1
      rw [hm_eq]
      have h1 := hpres.2.2.2.2.2.2.1 hp
      have hc1 : count = 1 := hcount_ni hp
      have hi0 : i.val = 0 := by omega
      by_cases hbu : Standard d .BatchUpdate
      · simp only [hbu, ite_true] at h1
        have := ready.batchCap hbu
        have hmx : max xs.val.length (i.val + 1) ≤ cap := Nat.max_le.mpr ⟨hxs, by omega⟩
        exact Nat.le_trans h1 hmx
      · simp only [hbu, ite_false] at h1
        exact Nat.le_trans h1 hxs
    | true =>
      have h1 := (hpres.2.2.2.2.2.2.2.1 hp).2.1
      have hit1 : it1.val.length ≤ cap :=
        Nat.le_trans h1 (Nat.max_le.mpr ⟨hxs, Nat.le_trans (Nat.succ_le_of_lt lt) (hcount_pi hp)⟩)
      exact Nat.le_trans hmp.1 (Nat.max_le.mpr ⟨hit1, Nat.le_trans (Nat.succ_le_of_lt lt) (hcount_pi hp)⟩)
  · exact hmp.2.1 (fun x => x.checks.val.length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d)
      (by simp [EmptyItem]) hpres.2.1 (fun _ hx => hx)
  · intro hp r hr it' hit'
    have hne : r ≠ i.val := by omega
    have h1 := (hpres.2.2.2.2.2.2.2.1 hp).2.2 r hne
    have h2 := hmp.2.2.1 r hne
    by_cases lt1 : r < it1.val.length
    · have hit1 := (h2.1 lt1).symm.trans hit'
      by_cases lt0 : r < xs.val.length
      · exact hitb hp r (by omega) it' ((h1.1 lt0).symm.trans hit1)
      · rw [h1.2 (Nat.le_of_not_gt lt0) it' hit1]; simp [EmptyItem]
    · rw [h2.2 (Nat.le_of_not_gt lt1) it' hit']; simp [EmptyItem]
  · exact hmp.2.1 (fun x => ∀ c ∈ x.checks.val, Enforcement.CheckInput c)
      (by simp [EmptyItem]) hpres.2.2.2.1 (fun _ hx => hx)
  · exact hmp.2.1 (fun x => x.address = none) rfl hpres.2.2.2.2.1 (fun _ hx => hx)
  · exact hmp.2.1 (fun x => x.chosen_id.bytes.val = []) rfl hpres.2.2.2.2.2.1 (fun _ hx => hx)

theorem apply_writer_exact
    (m : request.Message) (d : descriptor.Method) (aliases : alias.Aliases) (cap : Nat)
    (shared : Option (alloc.vec.Vec Str)) (state : ChecksAndItems)
    (hoisted : HoistedMaskOf m d shared)
    (room : WriterRoom d cap)
    (before : BeforeWriter d cap state)
    (ready : WriterReady m d aliases cap) :
    Gives Eq (request.apply_writer m d shared state.1 state.2 (alloc.vec.Vec.new _) aliases)
      (WriterAppliedOf m d aliases state) := by
  unfold request.apply_writer WriterAppliedOf
  cases hw : d.writer with
  | none => exact ret rfl
  | some w =>
    have hcb := (ready.writer w hw).2.2.2.2.2.2.2.2
    obtain ⟨hground, _, hbv, hbr, _, hpaths, _, _, _⟩ := ready.writer w hw
    obtain ⟨batch, hread, _⟩ := Triple.total (GuardsTotal.read_batch_mask_spec w shared)
      ⟨hground, fun _ h => hoisted_mask_short ready.sound (h ▸ hoisted)⟩
    obtain ⟨count, _, hc_run, rfl, hc_law⟩ := writer_item_count_exact m d w ready.sound hbv (by omega)
    have hcount := (hc_law count).mpr rfl
    have hcount_pi : w.binding.per_item = true → count.val ≤ cap := by
      intro hp
      simp only [WriterCountOf, WriterCount, hp, ite_true] at hcount
      obtain ⟨c, hc, hpos⟩ := hcount
      exact hcb hp c hc count hpos
    have hcount_ni : w.binding.per_item = false → count.val = 1 := by
      intro hp
      simp only [WriterCountOf, WriterCount, hp, Bool.false_eq_true, ite_false] at hcount
      rw [hcount]
    have hcount_le : count.val ≤ max 1 cap := by
      cases hp : w.binding.per_item with
      | false => rw [hcount_ni hp]; exact Nat.le_max_left ..
      | true => exact Nat.le_trans (hcount_pi hp) (Nat.le_max_right ..)
    have hcap_room : cap + 2 < UScalarTy.Usize.size := room.slots
    have hchk_room : 2 * d.requirements.val.length + 4 * WriterGuards d + 2 < UScalarTy.Usize.size := room.checks
    let body := fun (s : alloc.vec.Vec request.Check × alloc.vec.Vec request.Item ×
        alloc.vec.Vec request.WriteSelection × Bool × Std.Usize) =>
      request.apply_writer_loop.body m d.rpc d.input d.disposition d.effect d.requirements
        d.address d.batch d.item_filter d.server_streaming (some w) aliases
        count w.binding.per_item batch s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
    have hd_eta : (⟨d.rpc, d.input, d.disposition, d.effect, d.requirements,
        d.address, d.batch, d.item_filter, d.server_streaming, some w⟩ : descriptor.Method) = d := by
      rw [← hw]
    have walk : ∀ (k : Nat) (idx : Std.Usize) (op : alloc.vec.Vec request.Check)
        (xs : alloc.vec.Vec request.Item) (sels : alloc.vec.Vec request.WriteSelection) (bad : Bool),
        idx.val ≤ count.val → count.val - idx.val = k →
        sels.val.length = idx.val →
        xs.val.length ≤ cap →
        op.val.length ≤ d.requirements.val.length + 2 * WriterGuards d →
        (w.binding.per_item = false → idx.val = 0 → op.val.length ≤ d.requirements.val.length) →
        (∀ it ∈ xs.val, it.checks.val.length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d) →
        (w.binding.per_item = true → ∀ r, r ≥ idx.val → ∀ it, xs.val[r]? = some it →
          it.checks.val.length ≤ 2 * d.requirements.val.length) →
        (∀ c ∈ op.val, Enforcement.CheckInput c) →
        (∀ it ∈ xs.val, ∀ c ∈ it.checks.val, Enforcement.CheckInput c) →
        (∀ it ∈ xs.val, it.address = none) →
        (∀ it ∈ xs.val, it.chosen_id.bytes.val = []) →
        ∃ ticks out, ticks ≤ k + 1 ∧
          Runs body (op, xs, sels, bad, idx) ticks (.ok out) ∧
          WriterLoopOf m d w aliases count.val idx.val ((op, xs), sels) bad out := by
      intro k
      induction k with
      | zero =>
        intro idx op xs sels bad hle hk _ _ _ _ _ _ _ _ _ _
        have not_lt : ¬ idx < count := by change ¬ idx.val < count.val; omega
        refine ⟨1, (bad, op, xs, sels), Nat.le_refl _, .done ?_, .done (by omega)⟩
        simp only [body, request.apply_writer_loop.body, ite_eq_right not_lt]
      | succ k ih =>
        intro idx op xs sels bad hle hk hsels hxs_le hop_le hop_base hit_le hit_base hop hits hun hid
        have lt : idx.val < count.val := by omega
        have idx_lt : idx < count := lt
        have hidx_zero : w.binding.per_item = false → idx.val = 0 := fun hp => by
          have := hcount_ni hp; omega
        have hidx_room : w.binding.per_item = true ∨ Standard d .BatchUpdate → idx.val + 1 < UScalarTy.Usize.size := by
          intro h
          rcases h with hp | hbu
          · have := hcount_pi hp; omega
          · cases hp : w.binding.per_item with
            | false => have := hidx_zero hp; omega
            | true => have := hcount_pi hp; omega
        have hit_idx_base : w.binding.per_item = true →
            (xs.val.getD idx.val EmptyItem).checks.val.length ≤ 2 * d.requirements.val.length := by
          intro hp
          cases hget : xs.val[idx.val]? with
          | none => simp [List.getD_eq_getElem?_getD, hget, EmptyItem]
          | some it =>
            simpa [List.getD_eq_getElem?_getD, hget] using hit_base hp idx.val (Nat.le_refl _) it hget
        obtain ⟨⟨sb, op1, it1, sels1⟩, _, hstep_run, rfl, hstep_law⟩ :=
          apply_writer_step_exact m d w idx op xs sels aliases cap hoisted hread hw ready
            (by omega) hidx_room
            (fun hp => by have := hop_base hp (hidx_zero hp); omega)
            (fun hp => by have := hit_idx_base hp; omega)
        have hstep := (hstep_law (sb, op1, it1, sels1)).mpr rfl
        obtain ⟨it2, bad2, hmark_run, hmark⟩ := writer_mark_runs w.binding.per_item idx sb bad it1
          (fun hp => hidx_room (Or.inl hp))
        have hidx1_room : idx.val + 1 < UScalarTy.Usize.size := by have := count.bound; omega
        have inc : (idx + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨idx.val + 1, hidx1_room⟩ :=
          UScalar.add_of_lt idx (⟨1, by decide⟩ : Std.Usize) hidx1_room
        have hsm := writer_step_and_mark hw ready hcount_le hcount_pi hcount_ni lt hstep hmark
          hxs_le hop_le (fun hp => hop_base hp (hidx_zero hp)) hit_le hit_base
          hop hits hun hid
        have hstep_body : body (op, xs, sels, bad, idx) = .ok (.cont (op1, it2, sels1, bad2, ⟨idx.val + 1, hidx1_room⟩)) := by
          simp only [body, request.apply_writer_loop.body, ite_eq_left idx_lt, hd_eta, hstep_run, bind_ok]
          cases sb with
          | false =>
            simp only [Bool.false_eq_true, ite_false] at hmark_run ⊢
            cases hmark_run; simp [inc]
          | true =>
            simp only [ite_true] at hmark_run ⊢
            cases hp : w.binding.per_item with
            | false =>
              simp only [hp, Bool.false_eq_true, ite_false, bind_ok] at hmark_run ⊢
              cases hmark_run; simp [inc]
            | true =>
              simp only [hp, ite_true, bind_ok] at hmark_run ⊢
              obtain ⟨⟨_, padded⟩, hres, hrest⟩ := Follow.passed hmark_run
              obtain ⟨⟨orig, put⟩, hmut, hrest2⟩ := Follow.passed hrest
              cases hrest2
              rw [hres, bind_ok]
              simp only [alloc.vec.Vec.index_mut_usize_eq] at hmut ⊢
              rw [hmut, bind_ok, inc, bind_ok]
        obtain ⟨ticks, out, ht, hrun, hloop⟩ := ih ⟨idx.val + 1, hidx1_room⟩ op1 it2 sels1 bad2
          (by change idx.val + 1 ≤ _; omega)
          (by change count.val - (idx.val + 1) = k; omega)
          (by rw [hsm.2.2.2.2.2.2.2.2, hsels])
          hsm.1 hsm.2.1 (fun hp h0 => absurd h0 (by change idx.val + 1 ≠ 0; omega))
          hsm.2.2.1 hsm.2.2.2.1
          hsm.2.2.2.2.1 hsm.2.2.2.2.2.1 hsm.2.2.2.2.2.2.1 hsm.2.2.2.2.2.2.2.1
        exact ⟨ticks + 1, out, Nat.succ_le_succ ht, .cont hstep_body hrun, .step idx lt hstep hmark hloop⟩
    have hstep_unique : ∀ (idx : Std.Usize) s x y, idx.val < count.val →
        WriterStepOf m d w idx aliases s x →
        WriterStepOf m d w idx aliases s y → x = y := by
      intro idx s x y lt hx hy
      obtain ⟨sa, ra, na, ma, hsa, hra, hia, hwa, hna, hstepa, hopa, hita⟩ := hx
      obtain ⟨sb, rb, nb, mb, hsb, hrb, hib, hwb, hnb, hstepb, hopb, hitb⟩ := hy
      cases WriterSelectionOf.unique hsa hsb
      cases TriggeredBy.unique hra hrb
      cases Gives.unique (writer_names_exact m d w idx ready.sound hbv (by omega) hpaths) hna hnb
      cases NameStepsOf.unique hstepa hstepb
      have h1 : x.1 = y.1 := hia.trans hib.symm
      have h2 : x.2.1 = y.2.1 := hopa.trans hopb.symm
      have h4 : x.2.2.2 = y.2.2.2 := Slice.val_inj (hwa.trans hwb.symm)
      have h3 : x.2.2.1 = y.2.2.1 := by
        by_cases hc : sa.upsert = true ∧ Standard d .BatchUpdate
        · simp only [hc] at hita hitb
          obtain ⟨pa, ia, ⟨_, hpa⟩, hia', csa, hcsa, hea⟩ := hita
          obtain ⟨pb, ib, ⟨_, hpb⟩, hib', csb, hcsb, heb⟩ := hitb
          cases Slice.val_inj (hpa.trans hpb.symm)
          cases hia'.symm.trans hib'
          have hcs_eq : csa.val = csb.val := by
            unfold Reported at hcsa hcsb
            by_cases hind : Indirect ia.checks.val
            · rw [pick_true hind] at hcsa hcsb
              obtain ⟨ka, hka, eqa⟩ := hcsa
              obtain ⟨kb, hkb, eqb⟩ := hcsb
              cases Gives.unique (Enforcement.primary d) hka hkb
              exact eqa.trans eqb.symm
            · rw [pick_false hind] at hcsa hcsb
              exact hcsa.trans hcsb.symm
          cases Slice.val_inj hcs_eq
          exact Slice.val_inj (hea.trans heb.symm)
        · simp only [hc, ite_false] at hita hitb
          exact hita.trans hitb.symm
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    obtain ⟨ticks, out, ht, hrun, hloop⟩ := walk count.val ⟨0, by decide⟩ state.1 state.2
      (alloc.vec.Vec.new _) false (Nat.zero_le _) (by simp) rfl before.checks.count
      (Nat.le_trans before.checks.opCount (Nat.le_add_right ..)) (fun _ _ => before.checks.opCount)
      (fun it hit => Nat.le_trans (before.checks.itemCount it hit) (Nat.le_add_right ..))
      (fun _ _ _ it hit => before.checks.itemCount it (List.mem_of_getElem? hit))
      before.checks.operation before.checks.items before.checks.unnamed before.checks.noIDs
    have budget : ticks ≤ LoopBound.steps (state.1, state.2, alloc.vec.Vec.new request.WriteSelection, false, (⟨0, by decide⟩ : Std.Usize)) := by
      simp only [LoopBound.steps]; have := count.bound; omega
    have call : request.apply_writer_loop m d.rpc d.input d.disposition d.effect d.requirements
        d.address d.batch d.item_filter d.server_streaming (some w) state.1 state.2
        (alloc.vec.Vec.new _) aliases count w.binding.per_item batch false ⟨0, by decide⟩ =
        .ok out := hrun.iterate_eq budget
    refine of_total ⟨out, by dsimp only; rw [hc_run, bind_ok, hread, bind_ok]; exact call, count, hcount, hloop⟩ ?_
    rintro a b ⟨ca, hca, hla⟩ ⟨cb, hcb, hlb⟩
    have hcab : ca = cb := Gives.unique (writer_item_count_exact m d w ready.sound hbv (by omega)) hca hcb
    subst cb
    have hcc : ca = count := Gives.unique (writer_item_count_exact m d w ready.sound hbv (by omega)) hca hcount
    subst ca
    exact hla.unique hlb hstep_unique

theorem writer_law (m : request.Message) (d : descriptor.Method) (aliases : alias.Aliases) (cap : Nat)
    (ready : WriterReady m d aliases cap) :
    WriterLaw m d aliases cap (WriterAppliedOf m d aliases) where
  apply shared state hoisted room before := apply_writer_exact m d aliases cap shared state hoisted room before ready
  bounds state out before applied := by
    unfold WriterAppliedOf at applied
    cases hw : d.writer with
    | none =>
      simp only [hw] at applied
      subst out
      refine ⟨⟨before.checks.count, Nat.le_trans before.checks.opCount (Nat.le_add_right ..),
        fun it hit => Nat.le_trans (before.checks.itemCount it hit) (Nat.le_add_right ..),
        before.checks.operation, before.checks.items, before.checks.unnamed, before.checks.noIDs⟩,
        by simp⟩
    | some w =>
      simp only [hw] at applied
      obtain ⟨count, hcount, hloop⟩ := applied
      have hcb := (ready.writer w hw).2.2.2.2.2.2.2.2
      have hcount_pi : w.binding.per_item = true → count.val ≤ cap := by
        intro hp
        simp only [WriterCountOf, WriterCount, hp, ite_true] at hcount
        obtain ⟨c, hc, hpos⟩ := hcount
        exact hcb hp c hc count hpos
      have hcount_ni : w.binding.per_item = false → count.val = 1 := by
        intro hp
        simp only [WriterCountOf, WriterCount, hp, Bool.false_eq_true, ite_false] at hcount
        rw [hcount]
      have hcount_le : count.val ≤ max 1 cap := by
        cases hp : w.binding.per_item with
        | false => rw [hcount_ni hp]; exact Nat.le_max_left ..
        | true => exact Nat.le_trans (hcount_pi hp) (Nat.le_max_right ..)
      have loop_bounds : ∀ (idx : Nat) (st : ChecksAndItems × alloc.vec.Vec request.WriteSelection) (bad : Bool) (res : WriterOutput),
          WriterLoopOf m d w aliases count.val idx st bad res →
          idx ≤ count.val →
          st.2.val.length = idx →
          st.1.2.val.length ≤ cap →
          st.1.1.val.length ≤ d.requirements.val.length + 2 * WriterGuards d →
          (w.binding.per_item = false → idx = 0 → st.1.1.val.length ≤ d.requirements.val.length) →
          (∀ it ∈ st.1.2.val, it.checks.val.length ≤ 2 * d.requirements.val.length + 4 * WriterGuards d) →
          (w.binding.per_item = true → ∀ r, r ≥ idx → ∀ it, st.1.2.val[r]? = some it →
            it.checks.val.length ≤ 2 * d.requirements.val.length) →
          (∀ c ∈ st.1.1.val, Enforcement.CheckInput c) →
          (∀ it ∈ st.1.2.val, ∀ c ∈ it.checks.val, Enforcement.CheckInput c) →
          (∀ it ∈ st.1.2.val, it.address = none) →
          (∀ it ∈ st.1.2.val, it.chosen_id.bytes.val = []) →
          AfterWriter d cap res := by
        intro idx st bad res hl
        induction hl with
        | done hle =>
          intro hidx hsels hxs hop _ hit _ hopin hitsin hun hid
          exact ⟨⟨hxs, hop, hit, hopin, hitsin, hun, hid⟩, by
            dsimp only at hsels ⊢
            rw [hsels]
            exact Nat.le_trans hidx hcount_le⟩
        | step i lt hs hm _ ih =>
          intro hidx hsels hxs hop hopb hit hitb hopin hitsin hun hid
          have h0 : w.binding.per_item = false → i.val = 0 := fun hp => by
            have := hcount_ni hp; omega
          have hsm := writer_step_and_mark hw ready hcount_le hcount_pi hcount_ni lt hs hm
            hxs hop (fun hp => hopb hp (h0 hp)) hit hitb
            hopin hitsin hun hid
          exact ih (by omega) (by change _ = _; dsimp only at hsels ⊢; rw [hsm.2.2.2.2.2.2.2.2, hsels]) hsm.1 hsm.2.1
            (fun hp hz => absurd hz (Nat.succ_ne_zero _))
            hsm.2.2.1 hsm.2.2.2.1
            hsm.2.2.2.2.1 hsm.2.2.2.2.2.1 hsm.2.2.2.2.2.2.1 hsm.2.2.2.2.2.2.2.1
      exact loop_bounds 0 (state, alloc.vec.Vec.new _) false out hloop (Nat.zero_le _) rfl
        before.checks.count (Nat.le_trans before.checks.opCount (Nat.le_add_right ..))
        (fun _ _ => before.checks.opCount)
        (fun it hit => Nat.le_trans (before.checks.itemCount it hit) (Nat.le_add_right ..))
        (fun _ _ _ it hit => before.checks.itemCount it (List.mem_of_getElem? hit))
        before.checks.operation before.checks.items before.checks.unnamed before.checks.noIDs

#print axioms writer_names_exact
#print axioms writer_item_count_exact
#print axioms apply_writer_guards_exact
#print axioms apply_writer_names_exact
#print axioms apply_writer_step_exact
#print axioms apply_writer_exact
#print axioms writer_law

end AuthzProof.Binder


