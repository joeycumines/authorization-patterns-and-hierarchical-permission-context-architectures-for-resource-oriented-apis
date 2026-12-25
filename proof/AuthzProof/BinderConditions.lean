module
public import AuthzProof.BinderWriterInput
public import AuthzProof.BinderItemChecks
public import AuthzProof.BinderRequirements
public import AuthzProof.BinderWriteNames

/-! Exact `Gives Eq` contracts for:
    - requirement conditions (`item_rows_for_path`, `condition_true`,
      `condition_active`, `requirement_active`),
    - per-item check binding and requirement collection (`bind_item_checks`,
      `collect_requirement`),
    - per-item address binding (`item_address`, `name_items`,
      `bind_item_addresses`),
    - hoisted-field conflict checking (`same_value`, `same_values`,
      `all_texts_in`, `masks_agree`, `hoisted_values_agree`,
      `hoisted_conflict`).

    Also proves length bounds, `Enforcement.CheckInput` / `Canonical`
    preservation, and item metadata preservation (`address`, `chosen_id`,
    `invalid`). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Gives RequestPaths BindingReads

/-! ## Small helpers -/

private theorem str_eq_of_bytes {a b : Str} (h : a.bytes.val = b.bytes.val) : a = b := by
  cases a; cases b
  exact congrArg Str.mk (Slice.val_inj h)

private theorem bool_gives {f : Result Bool} {P : Prop} {b : Bool}
    (run : f = .ok b) (meaning : b = true ↔ P) :
    Gives Eq f (fun b' => b' = true ↔ P) :=
  of_total ⟨b, run, meaning⟩ fun _ _ hx hy => Bool.eq_iff_iff.mpr (hx.trans hy.symm)

private theorem permission_clone (p : descriptor.Permission) :
    descriptor.Permission.Insts.CoreCloneClone.clone p = .ok p := by
  cases p with
  | mk key resource operation ac explicit =>
    cases ac <;> simp [descriptor.Permission.Insts.CoreCloneClone.clone,
      descriptor.AccessClass.Insts.CoreCloneClone.clone, textClone,
      core.clone.impls.CloneBool.clone, lift]

private theorem target_clone (t : descriptor.Target) :
    descriptor.Target.Insts.CoreCloneClone.clone t = .ok t := by
  cases t <;> simp [descriptor.Target.Insts.CoreCloneClone.clone, textClone]

theorem containerAt_unique {bs : List Std.U8} {start : Nat} {a b : Option Str}
    (h : SchemaRules.ContainerAt bs start a) (j : SchemaRules.ContainerAt bs start b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some tb =>
      obtain ⟨k, hk, hbk, _, _⟩ := j
      exact (h k hk hbk).elim
  | some ta =>
    cases b with
    | none =>
      obtain ⟨k, hk, hbk, _, _⟩ := h
      exact (j k hk hbk).elim
    | some tb =>
      obtain ⟨i, hi, hbi, hfi, ea⟩ := h
      obtain ⟨k, hk, hbk, hfk, eb⟩ := j
      have eq : i = k := by
        rcases Nat.lt_trichotomy i k with lt | eq | gt
        · exact (hfk i hi lt hbi).elim
        · exact eq
        · exact (hfi k hk gt hbk).elim
      subst k
      exact congrArg some (str_eq_of_bytes (ea.trans eb.symm))

private theorem containerAt_input {path container : Str}
    (valid : Utf8Valid path.bytes.val)
    (h : SchemaRules.ContainerAt path.bytes.val 0 (some container)) :
    Utf8Valid container.bytes.val ∧ container.bytes.val.length ≤ path.bytes.val.length := by
  obtain ⟨j, _, hbr, _, eq⟩ := h
  have hj_lt : j < path.bytes.val.length := (List.getElem?_eq_some_iff.mp hbr.1).1
  have hbd : Utf8Boundary path.bytes.val j :=
    (valid.boundary_iff j).mpr ⟨Nat.le_of_lt hj_lt, by
      rw [List.drop_eq_getElem_cons hj_lt, (List.getElem?_eq_some_iff.mp hbr.1).2]; rfl⟩
  exact ⟨eq ▸ hbd.2.1, by rw [eq, List.length_take]; omega⟩

private theorem containerName_input {b : descriptor.Binding} {c : Str}
    (pathOk : ∀ p, PathOf b p → Utf8Valid p.bytes.val ∧ p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size)
    (h : SchemaRules.ContainerName b c) :
    Utf8Valid c.bytes.val ∧ c.bytes.val.length + 2 < UScalarTy.Usize.size := by
  have requestsOk : Utf8Valid (pb%"requests").bytes.val ∧ (pb%"requests").bytes.val.length + 2 < UScalarTy.Usize.size :=
    ⟨Utf8Valid.of_ascii (by decide), by decide⟩
  unfold SchemaRules.ContainerName at h
  cases ht : b.target with
  | Root =>
    simp only [SchemaRules.TargetPath, ht] at h
    subst c; exact requestsOk
  | Resource p | Parent p | ParentOf p =>
    simp only [SchemaRules.TargetPath, ht] at h
    obtain ⟨part, hpart, rfl⟩ := h
    have hp : PathOf b p := by simp [PathOf, ht]
    have ⟨pv, pr⟩ := pathOk p hp
    cases part with
    | none => exact requestsOk
    | some s =>
      have ⟨sv, sl⟩ := containerAt_input pv hpart
      exact ⟨sv, by simp only [Option.getD_some]; omega⟩

private theorem containerName_room {b : descriptor.Binding} {p c : Str}
    (ht : SchemaRules.TargetPath b.target = some p)
    (pRoom : p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size)
    (h : SchemaRules.ContainerName b c) :
    p.bytes.val.length + c.bytes.val.length + 2 < UScalarTy.Usize.size := by
  unfold SchemaRules.ContainerName at h
  rw [ht] at h
  obtain ⟨part, hpart, rfl⟩ := h
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  cases part with
  | none =>
    change p.bytes.val.length + 8 + 2 < UScalarTy.Usize.size
    omega
  | some s =>
    obtain ⟨j, _, _, _, eq⟩ := hpart
    have sl : s.bytes.val.length ≤ p.bytes.val.length := by rw [eq, List.length_take]; omega
    change p.bytes.val.length + s.bytes.val.length + 2 < UScalarTy.Usize.size
    omega

private theorem same_slot {α : Type} {xs : List α} {i : Nat} {x : α}
    (atI : xs[i]? = some x) : xs.set i x = xs := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atI
  rw [← eq, List.set_getElem_self]

private theorem root_canonical : Canonical PlanPlaces.RootName :=
  .inl ⟨rfl, rfl⟩

private theorem root_check_input {p : descriptor.Permission}
    (keyRoom : p.key.bytes.val.length ≤ Storage.userEnd) :
    Enforcement.CheckInput (RootCheck p) := by
  refine ⟨.nil, Nat.zero_le _, keyRoom, ?_, nofun, nofun, nofun⟩
  intro n eq
  cases eq
  exact root_canonical

private theorem unbound_check_input {p : descriptor.Permission} {t : descriptor.Target}
    (keyRoom : p.key.bytes.val.length ≤ Storage.userEnd) :
    Enforcement.CheckInput
      ({ permission := p, target := t, reported := p.key, supplied := Str.ofBytes [],
         indirect := false, missing := false, address := .Unbound, hidden := none } : request.Check) := by
  refine ⟨.nil, Nat.zero_le _, keyRoom, ?_, nofun, nofun, nofun⟩
  intro n eq
  cases eq

private theorem itemAddress_real_of_binds {b : descriptor.Binding} {p : descriptor.Permission}
    {text : Str} {aliases : alias.Aliases} {c : request.Check}
    (h : BindsName AddressRead b p text aliases c) : PlanAddress.Real c.address := by
  obtain ⟨source, seen, addr, aimed, _, _, rfl⟩ := h
  obtain ⟨found, _, meaning, valid⟩ :=
    PlanAddress.target_address_exact b source.address (address_real seen).1
  have eq : found = addr := PlanAddress.Targeted.unique meaning aimed
  exact eq ▸ valid

/-! ## 1. `item_rows_for_path` -/

inductive ItemRowsWalk (m : request.Message) : List Str → List Std.Usize → List Std.Usize → Prop
  | empty : ItemRowsWalk m [] rows rows
  | last {seg rows} : ItemRowsWalk m [seg] rows rows
  | step {seg next rest rows out} :
      ItemRowsWalk m (next :: rest) (rows.flatMap (visit m seg.bytes.val false)) out →
      ItemRowsWalk m (seg :: next :: rest) rows out

theorem ItemRowsWalk.unique {m : request.Message} {segs rows a b}
    (h : ItemRowsWalk m segs rows a) (j : ItemRowsWalk m segs rows b) : a = b := by
  induction h with
  | empty => cases j; rfl
  | last => cases j; rfl
  | step _ ih =>
    cases j with
    | step tail => exact ih tail

private theorem item_rows_for_path_loop_runs (m : request.Message) (segments : Slice Str)
    (tree : Tree m) (rowsRoom : m.rows.val.length + 1 < UScalarTy.Usize.size) :
    ∀ (k : Nat) (cur : alloc.vec.Vec Std.Usize) (i : Std.Usize),
      i.val ≤ segments.val.length → (i.val = 0 ∨ i.val < segments.val.length) →
      segments.val.length - i.val = k → Rows m cur.val →
      ∃ n out, n ≤ k + 1 ∧
        Runs (fun (s : alloc.vec.Vec Std.Usize × Std.Usize) =>
          request.item_rows_for_path_loop.body m segments s.1 s.2) (cur, i) n (.ok out) ∧
        ItemRowsWalk m (segments.val.drop i.val) cur.val out.val ∧ Rows m out.val := by
  intro k
  induction k with
  | zero =>
    intro cur i hi hpos hk rows
    have iz : i.val = 0 := by rcases hpos with h0 | hlt; exact h0; omega
    have i1_room : i.val + 1 < UScalarTy.Usize.size := by rw [iz]; decide
    have inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨i.val + 1, i1_room⟩ :=
      UScalar.add_of_lt i ⟨1, by decide⟩ i1_room
    have not_lt : ¬ (⟨i.val + 1, i1_room⟩ : Std.Usize) < segments.len := by
      change ¬ i.val + 1 < segments.len.val; rw [segments.len_val]; omega
    have hdone : request.item_rows_for_path_loop.body m segments cur i = .ok (.done cur) := by
      simp only [request.item_rows_for_path_loop.body, inc, bind_ok, ite_eq_right not_lt]
    refine ⟨1, cur, Nat.le_refl _, .done hdone, ?_, rows⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .empty
  | succ k ih =>
    intro cur i hi _ hk rows
    have lt : i.val < segments.val.length := by omega
    have i1_room : i.val + 1 < UScalarTy.Usize.size := by
      have := segments.bound; omega
    have inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨i.val + 1, i1_room⟩ :=
      UScalar.add_of_lt i ⟨1, by decide⟩ i1_room
    by_cases more : i.val + 1 < segments.val.length
    · have lt1 : (⟨i.val + 1, i1_room⟩ : Std.Usize) < segments.len := by
        change i.val + 1 < segments.len.val; rw [segments.len_val]; exact more
      let seg := segments.val[i.val]
      have idxSeg : Slice.index_usize segments i = .ok seg := Slice.index_usize_of_lt segments i lt
      obtain ⟨next, hstep_run, hnext_eq, hnext_rows⟩ :=
        Triple.total (RequestPaths.step_rows_spec m cur.deref seg.bytes false) ⟨tree, rows, rowsRoom⟩
      have hbody : request.item_rows_for_path_loop.body m segments cur i =
          .ok (.cont (next, ⟨i.val + 1, i1_room⟩)) := by
        simp only [request.item_rows_for_path_loop.body, inc, bind_ok, ite_eq_left lt1, idxSeg,
          show alloc.string.String.as_bytes seg = .ok seg.bytes from rfl, hstep_run]
      obtain ⟨n, out, hn, hrun, hwalk, hrows⟩ := ih next ⟨i.val + 1, i1_room⟩
        (by change i.val + 1 ≤ _; omega) (.inr more)
        (by change segments.val.length - (i.val + 1) = k; omega) hnext_rows
      refine ⟨n + 1, out, Nat.succ_le_succ hn, .cont hbody hrun, ?_, hrows⟩
      rw [List.drop_eq_getElem_cons lt, List.drop_eq_getElem_cons more]
      rw [List.drop_eq_getElem_cons more] at hwalk
      have hne : next.val = cur.val.flatMap (visit m seg.bytes.val false) := hnext_eq
      rw [hne] at hwalk
      exact .step hwalk
    · have not_lt : ¬ (⟨i.val + 1, i1_room⟩ : Std.Usize) < segments.len := by
        change ¬ i.val + 1 < segments.len.val; rw [segments.len_val]; exact more
      have hdone : request.item_rows_for_path_loop.body m segments cur i = .ok (.done cur) := by
        simp only [request.item_rows_for_path_loop.body, inc, bind_ok, ite_eq_right not_lt]
      refine ⟨1, cur, Nat.succ_le_succ (Nat.zero_le _), .done hdone, ?_, rows⟩
      rw [List.drop_eq_getElem_cons lt, List.drop_eq_nil_of_le (by omega)]
      exact .last

theorem item_rows_for_path_exact (m : request.Message) (start : Std.Usize) (segments : Slice Str)
    (tree : Tree m) (inside : start.val < m.rows.val.length)
    (rowsRoom : m.rows.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (request.item_rows_for_path m start segments)
      (fun out => ItemRowsWalk m segments.val [start] out.val ∧ Rows m out.val) := by
  obtain ⟨first, hpush, hfirst⟩ := Triple.total (Triple.push_spec (alloc.vec.Vec.new Std.Usize) start) (by decide)
  have hfirst' : first.val = [start] := by simpa using hfirst
  have hrows : Rows m first.val := hfirst' ▸ Rows.one inside
  obtain ⟨n, out, hn, hrun, hwalk, hrows_out⟩ :=
    item_rows_for_path_loop_runs m segments tree rowsRoom
      segments.val.length first ⟨0, by decide⟩ (Nat.zero_le _) (.inl rfl) (by simp) hrows
  have budget : n ≤ LoopBound.steps (first, (⟨0, by decide⟩ : Std.Usize)) := by
    simp only [LoopBound.steps]
    have := segments.bound
    omega
  have hcall : request.item_rows_for_path m start segments = .ok out := by
    unfold request.item_rows_for_path request.item_rows_for_path_loop
    rw [hpush, bind_ok]
    exact hrun.iterate_eq budget
  refine of_total ⟨out, hcall, by simpa [hfirst'] using hwalk, hrows_out⟩ ?_
  rintro a b ⟨ha, _⟩ ⟨hb, _⟩
  exact Slice.val_inj (ha.unique hb)

/-! ## 2. `condition_true`, `condition_active`, `requirement_active` -/

def RowConditionTrue (m : request.Message) (fieldName : List Std.U8) (rowIdx : Std.Usize) : Prop :=
  TrueField ((m.rows.val[rowIdx.val]?).bind (fun row => named row fieldName))

def ConditionTrue (m : request.Message) (start : Std.Usize) (path : Str) : Prop :=
  ∃ segments rows, PathLabels path segments ∧ ItemRowsWalk m segments [start] rows ∧
    ∃ last, segments.getLast? = some last ∧ ∃ r ∈ rows, RowConditionTrue m last.bytes.val r

private theorem word_ne_zero_iff (w : Std.U64) :
    (w != (⟨0, by decide⟩ : Std.U64)) = true ↔ w.val ≠ 0 :=
  bne_iff_ne.trans (not_congr ⟨fun e => e ▸ rfl, fun e => UScalar.val_inj e⟩)

private theorem condition_true_loop_runs (m : request.Message) (segments : alloc.vec.Vec Str)
    (last : Str) (nonempty : 0 < segments.val.length)
    (atLast : segments.val[segments.val.length - 1]? = some last) :
    ∀ (xs : List Std.Usize), Rows m xs →
      ∃ n b, n ≤ xs.length + 1 ∧
        Runs (fun (it : core.slice.iter.Iter Std.Usize) =>
          request.condition_true_loop.body m segments it) ⟨xs⟩ n (.ok b) ∧
        (b = true ↔ ∃ r ∈ xs, RowConditionTrue m last.bytes.val r) := by
  let idx : Std.Usize := ⟨segments.val.length - 1, by have := segments.bound; omega⟩
  have hsub : (segments.len - (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok idx :=
    UScalar.sub_eq_ok_iff.mpr (by rw [segments.len_val]; dsimp [idx]; omega)
  have hatIdx : segments.val[idx.val]? = some last := atLast
  intro xs
  induction xs with
  | nil =>
    intro _
    exact ⟨1, false, Nat.le_refl _, .done rfl, by simp⟩
  | cons r rs ih =>
    intro hrows
    have hr_lt : r.val < m.rows.val.length := hrows.inside r List.mem_cons_self
    let row := m.rows.val[r.val]'hr_lt
    have atRow : m.rows.val[r.val]? = some row := List.getElem?_eq_getElem hr_lt
    obtain ⟨o, hfind, hspec⟩ := Triple.total (field_spec row last.bytes) trivial
    subst o
    have htail_rows : Rows m rs := hrows.sublist (List.sublist_cons_self r rs)
    have step_prefix :
        request.condition_true_loop.body m segments ⟨r :: rs⟩ =
        (match named row last.bytes.val with
        | none => Result.ok (ControlFlow.cont (⟨rs⟩ : core.slice.iter.Iter Std.Usize))
        | some field =>
          if field.values.len = (⟨1, by decide⟩ : Std.Usize) then
            do
              let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Value) field.values ⟨0, by decide⟩
              match v with
              | .Bytes _ => Result.ok (ControlFlow.cont (⟨rs⟩ : core.slice.iter.Iter Std.Usize))
              | .Word value =>
                if value != (⟨0, by decide⟩ : Std.U64) then Result.ok (ControlFlow.done true)
                else Result.ok (ControlFlow.cont (⟨rs⟩ : core.slice.iter.Iter Std.Usize))
              | .Message _ => Result.ok (ControlFlow.cont (⟨rs⟩ : core.slice.iter.Iter Std.Usize))
          else Result.ok (ControlFlow.cont (⟨rs⟩ : core.slice.iter.Iter Std.Usize))) := by
      unfold request.condition_true_loop.body
      simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
        SchemaRules.index_known atRow, hsub, SchemaRules.index_known hatIdx,
        show alloc.string.String.as_bytes last = .ok last.bytes from rfl, hfind]
      rfl
    have cont_case (hno : ¬ RowConditionTrue m last.bytes.val r)
        (hstep : request.condition_true_loop.body m segments ⟨r :: rs⟩ = .ok (.cont ⟨rs⟩)) :
        ∃ n b, n ≤ (r :: rs).length + 1 ∧
          Runs (fun it => request.condition_true_loop.body m segments it) ⟨r :: rs⟩ n (.ok b) ∧
          (b = true ↔ ∃ x ∈ r :: rs, RowConditionTrue m last.bytes.val x) := by
      obtain ⟨n, b, hn, hrun, hiff⟩ := ih htail_rows
      refine ⟨n + 1, b, Nat.succ_le_succ hn, .cont hstep hrun, hiff.trans ?_⟩
      constructor
      · rintro ⟨x, hx, hxt⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
      · rintro ⟨x, hx, hxt⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (hno hxt).elim
        · exact ⟨x, hx, hxt⟩
    cases hf : named row last.bytes.val with
    | none =>
      refine cont_case (by simp [RowConditionTrue, TrueField, atRow, hf]) ?_
      change _ = _
      rw [step_prefix, hf]
    | some field =>
      by_cases one : field.values.val.length = 1
      · obtain ⟨v, hv⟩ : ∃ v, field.values.val = [v] := by
          rcases h : field.values.val with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> simp_all
        have len_eq : field.values.len = ⟨1, by decide⟩ := UScalar.val_inj (field.values.len_val.trans one)
        have at0 : field.values.val[(⟨0, by decide⟩ : Std.Usize).val]? = some v := by rw [hv]; rfl
        cases v with
        | Bytes _ =>
          refine cont_case (by simp [RowConditionTrue, TrueField, atRow, hf, hv]) ?_
          rw [step_prefix, hf]; simp only [len_eq, ite_true, SchemaRules.index_known at0, bind_ok]
        | Message _ =>
          refine cont_case (by simp [RowConditionTrue, TrueField, atRow, hf, hv]) ?_
          rw [step_prefix, hf]; simp only [len_eq, ite_true, SchemaRules.index_known at0, bind_ok]
        | Word w =>
          by_cases hz : w.val ≠ 0
          · have hnz : (w != (⟨0, by decide⟩ : Std.U64)) = true := (word_ne_zero_iff w).mpr hz
            have hstep : request.condition_true_loop.body m segments ⟨r :: rs⟩ = .ok (.done true) := by
              rw [step_prefix, hf]; simp only [len_eq, ite_true, SchemaRules.index_known at0, bind_ok, hnz]
            exact ⟨1, true, by simp, .done hstep,
              ⟨fun _ => ⟨r, List.mem_cons_self, field, w, by simp [atRow, hf], hv, hz⟩, fun _ => rfl⟩⟩
          · have hzero : (w != (⟨0, by decide⟩ : Std.U64)) = false :=
              Bool.eq_false_iff.mpr (mt (word_ne_zero_iff w).mp hz)
            refine cont_case (by simp [RowConditionTrue, TrueField, atRow, hf, hv, hz]) ?_
            rw [step_prefix, hf]; simp only [len_eq, ite_true, SchemaRules.index_known at0, bind_ok, hzero,
              Bool.false_eq_true, ite_false]
      · have ne : field.values.len ≠ ⟨1, by decide⟩ :=
          fun e => one (field.values.len_val.symm.trans (congrArg UScalar.val e))
        refine cont_case ?_ ?_
        · rintro ⟨f', w', eq, shape, _⟩
          simp only [atRow, Option.bind_some, hf, Option.some.injEq] at eq
          subst eq
          exact one (by rw [shape]; rfl)
        · rw [step_prefix, hf]; simp only [ite_eq_right ne]

theorem condition_true_exact (m : request.Message) (start : Std.Usize) (path : Str)
    (tree : Tree m) (inside : start.val < m.rows.val.length)
    (rowsRoom : m.rows.val.length + 1 < UScalarTy.Usize.size)
    (valid : Utf8Valid path.bytes.val) (room : path.bytes.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (request.condition_true m start path) (fun b => b = true ↔ ConditionTrue m start path) := by
  obtain ⟨segments, hsplit, hlabels, _, _⟩ := RequestSegments.split path valid room
  have pathLabels : PathLabels path segments.val := hlabels
  have nonempty : segments.val ≠ [] := by
    intro eq; rw [eq] at hlabels
    exact List.splitOn_ne_nil _ _ (List.map_eq_nil_iff.mp hlabels.symm)
  have segPos : 0 < segments.val.length := List.length_pos_iff.mpr nonempty
  have hasLast : segments.val.getLast?.isSome = true := by
    cases eq : segments.val with | nil => exact (nonempty eq).elim | cons _ _ => rfl
  obtain ⟨last, hlast⟩ := Option.isSome_iff_exists.mp hasLast
  have atLast : segments.val[segments.val.length - 1]? = some last := by
    rwa [← List.getLast?_eq_getElem?]
  obtain ⟨rows, _, hrows_run, rfl, hrows_law⟩ :=
    item_rows_for_path_exact m start segments tree inside rowsRoom
  have ⟨hwalk, hrows⟩ := (hrows_law rows).mpr rfl
  obtain ⟨n, b, hn, hrun, hiff⟩ := condition_true_loop_runs m segments last segPos atLast rows.val hrows
  have budget : n ≤ LoopBound.steps (⟨rows.val⟩ : core.slice.iter.Iter Std.Usize) := by
    simp only [LoopBound.steps]; exact hn
  have go : alloc.vec.Vec.is_empty segments = .ok false := by
    rw [Enforcement.empty, decide_eq_false_iff_not.mpr nonempty]
  have hcall : request.condition_true m start path = .ok b := by
    unfold request.condition_true request.condition_true_loop
    simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, hsplit, go,
      Bool.false_eq_true, ite_false, alloc.vec.Vec.deref_eq]
    rw [hrows_run, bind_ok, show core.slice.Slice.iter rows = .ok ⟨rows.val⟩ from rfl, bind_ok]
    exact hrun.iterate_eq budget
  refine bool_gives hcall (hiff.trans ?_)
  constructor
  · intro h
    exact ⟨segments.val, rows.val, pathLabels, hwalk, last, hlast, h⟩
  · rintro ⟨segs', rows', pl', wk', last', hl', hit⟩
    cases labels_unique pl' pathLabels
    cases wk'.unique hwalk
    cases Option.some.inj (hl'.symm.trans hlast)
    exact hit

def ItemConditionTrue (m : request.Message) (path container : Str) (index : Std.Usize) : Prop :=
  ∃ row itemPath, ItemAt m container index (some row) ∧
    ItemFieldOf path container itemPath ∧
    ConditionTrue m row itemPath

def ConditionActive (m : request.Message) (d : descriptor.Method) (path : Str) (index : Std.Usize) : Prop :=
  (SchemaRules.ContainerAt path.bytes.val 0 none ∧ ConditionTrue m ⟨0, by decide⟩ path) ∨
  ∃ container, SchemaRules.ContainerAt path.bytes.val 0 (some container) ∧
    ((∃ top, HoistedFieldOf d path (some top) ∧ ConditionTrue m ⟨0, by decide⟩ top) ∨
      ItemConditionTrue m path container index)

theorem condition_active_exact (m : request.Message) (d : descriptor.Method) (path : Str) (index : Std.Usize)
    (sound : Readable m) (pathValid : Utf8Valid path.bytes.val)
    (selfRoom : path.bytes.val.length + path.bytes.val.length + 2 < UScalarTy.Usize.size)
    (live : path.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    Gives Eq (request.condition_active m d path index)
      (fun b => b = true ↔ ConditionActive m d path index) := by
  obtain ⟨part, _, hpart_run, rfl, hpart_law⟩ := SchemaRules.container_gives path
  have hpart := (hpart_law part).mpr rfl
  cases part with
  | none =>
    obtain ⟨b, _, hb_run, rfl, hb_law⟩ :=
      condition_true_exact m ⟨0, by decide⟩ path sound.tree sound.tree.root sound.room pathValid (by omega)
    have hb := (hb_law b).mpr rfl
    have hcall : request.condition_active m d path index = .ok b := by
      unfold request.condition_active
      simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, hpart_run,
        core.option.Option.is_none, hb_run]
      rfl
    refine bool_gives hcall (hb.trans ?_)
    constructor
    · intro h; exact .inl ⟨hpart, h⟩
    · rintro (⟨_, h⟩ | ⟨c, hc, _⟩)
      · exact h
      · cases containerAt_unique hpart hc
  | some container =>
    have ⟨cValid, cLen⟩ := containerAt_input pathValid hpart
    have cRoom : container.bytes.val.length + 2 < UScalarTy.Usize.size := by omega
    have pcRoom : path.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size := by omega
    have item_tail :
        ∃ bi, (do
          let o3 ← request.item_row m container index
          match o3 with
          | none => Result.ok false
          | some row =>
            let item_path ← request.item_field path container
            request.condition_true m row item_path) = .ok bi ∧
          (bi = true ↔ ItemConditionTrue m path container index) := by
      obtain ⟨ro, _, hro_run, rfl, hro_law⟩ := Binder.item_at m sound.tree container index cValid cRoom
      have hro := (hro_law ro).mpr rfl
      cases ro with
      | none =>
        refine ⟨false, by simp only [hro_run, bind_ok], ?_⟩
        constructor
        · intro h; cases h
        · rintro ⟨row, _, hrow, _⟩
          obtain ⟨sa, ⟨la, hla, ca⟩, ea⟩ := hro
          obtain ⟨sb, ⟨lb, hlb, cb⟩, eb⟩ := hrow
          cases labels_unique hla hlb
          cases ca.unique cb
          exact absurd (ea.trans eb.symm) (by simp)
      | some row =>
        have rowIn : row.val < m.rows.val.length := ItemAt.inside sound.tree hro
        obtain ⟨itemPath, _, hip_run, rfl, hip_law⟩ := item_field_exact path container pcRoom live
        have hip := (hip_law itemPath).mpr rfl
        have ⟨ipValid, ipLen⟩ := hip.input pathValid
        obtain ⟨bi, _, hbi_run, rfl, hbi_law⟩ :=
          condition_true_exact m row itemPath sound.tree rowIn sound.room ipValid (by omega)
        have hbi := (hbi_law bi).mpr rfl
        refine ⟨bi, by simp only [hro_run, bind_ok, hip_run, hbi_run], hbi.trans ?_⟩
        constructor
        · intro h; exact ⟨row, itemPath, hro, hip, h⟩
        · rintro ⟨row', ip', hro', hip', h⟩
          obtain ⟨sa, ⟨la, hla, ca⟩, ea⟩ := hro
          obtain ⟨sb, ⟨lb, hlb, cb⟩, eb⟩ := hro'
          cases labels_unique hla hlb
          cases ca.unique cb
          cases Option.some.inj (ea.trans eb.symm)
          cases hip.unique hip'
          exact h
    obtain ⟨hoist, _, hhoist_run, rfl, hhoist_law⟩ := hoisted_field_exact d path selfRoom live
    have hhoist := (hhoist_law hoist).mpr rfl
    have isNoneFalse : core.option.Option.is_none (some container) = false := rfl
    cases hoist with
    | none =>
      obtain ⟨bi, hbi_run, hbi⟩ := item_tail
      have hcall : request.condition_active m d path index = .ok bi := by
        unfold request.condition_active
        simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, hpart_run,
          isNoneFalse, Bool.false_eq_true, ite_false, hhoist_run]
        exact hbi_run
      refine bool_gives hcall (hbi.trans ?_)
      constructor
      · intro h; exact .inr ⟨container, hpart, .inr h⟩
      · rintro (⟨hn, _⟩ | ⟨c, hc, h⟩)
        · cases containerAt_unique hpart hn
        · cases Option.some.inj (containerAt_unique hpart hc)
          rcases h with ⟨top, htop, _⟩ | h
          · cases hhoist.unique htop
          · exact h
    | some top =>
      have ⟨tValid, tLen⟩ := hhoist.input pathValid
      obtain ⟨bt, _, hbt_run, rfl, hbt_law⟩ :=
        condition_true_exact m ⟨0, by decide⟩ top sound.tree sound.tree.root sound.room tValid (by omega)
      have hbt := (hbt_law bt).mpr rfl
      cases bt with
      | true =>
        have hcall : request.condition_active m d path index = .ok true := by
          unfold request.condition_active
          simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, hpart_run,
            isNoneFalse, Bool.false_eq_true, ite_false, hhoist_run, hbt_run, ite_true]
        exact bool_gives hcall ⟨fun _ => .inr ⟨container, hpart, .inl ⟨top, hhoist, hbt.mp rfl⟩⟩, fun _ => rfl⟩
      | false =>
        obtain ⟨bi, hbi_run, hbi⟩ := item_tail
        have hcall : request.condition_active m d path index = .ok bi := by
          unfold request.condition_active
          simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, hpart_run,
            isNoneFalse, Bool.false_eq_true, ite_false, hhoist_run, hbt_run, ite_false]
          exact hbi_run
        refine bool_gives hcall (hbi.trans ?_)
        constructor
        · intro h; exact .inr ⟨container, hpart, .inr h⟩
        · rintro (⟨hn, _⟩ | ⟨c, hc, h⟩)
          · cases containerAt_unique hpart hn
          · cases Option.some.inj (containerAt_unique hpart hc)
            rcases h with ⟨top', htop', ht⟩ | h
            · cases Option.some.inj (hhoist.unique htop')
              exact absurd (hbt.mpr ht) Bool.false_ne_true
            · exact h

def RequirementActive (m : request.Message) (d : descriptor.Method) (r : descriptor.Requirement)
    (index : Std.Usize) : Prop :=
  match r.condition with
  | none => True
  | some cond => ConditionActive m d cond index

theorem requirement_active_exact (m : request.Message) (d : descriptor.Method)
    (r : descriptor.Requirement) (index : Std.Usize)
    (sound : Readable m)
    (condOk : ∀ cond, r.condition = some cond →
      Utf8Valid cond.bytes.val ∧
      cond.bytes.val.length + cond.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      cond.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax) :
    Gives Eq (request.requirement_active m d r index)
      (fun b => b = true ↔ RequirementActive m d r index) := by
  unfold request.requirement_active RequirementActive
  cases hc : r.condition with
  | none => exact bool_gives rfl (by simp)
  | some cond =>
    have ⟨cv, cr, cl⟩ := condOk cond hc
    exact condition_active_exact m d cond index sound cv cr cl

/-! ## 3. `bind_item_checks` -/

def ItemChecksOf (m : request.Message) (d : descriptor.Method) (r : descriptor.Requirement)
    (container : Str) (index : Std.Usize) (aliases : alias.Aliases)
    (before after : List request.Item) : Prop :=
  match SchemaRules.TargetPath r.binding.target with
  | none =>
    ∃ it, before[index.val]? = some it ∧ ∃ checks,
      checks.val = it.checks.val ++ [RootCheck r.permission] ∧
      after = before.set index.val { it with checks }
  | some path =>
    ∃ values, ItemValuesOf m d r.binding container index path values ∧
      SlotChecks (fun t => BindsName AddressRead r.binding r.permission t aliases)
        values.val index before after

theorem bind_item_checks_exact (m : request.Message) (d : descriptor.Method)
    (r : descriptor.Requirement) (container : Str) (index : Std.Usize)
    (items : alloc.vec.Vec request.Item) (aliases : alias.Aliases)
    {it : request.Item} (atSlot : items.val[index.val]? = some it)
    (sound : Readable m)
    (checksRoom : it.checks.val.length + 2 < UScalarTy.Usize.size)
    (containerValid : Utf8Valid container.bytes.val)
    (containerRoom : container.bytes.val.length + 2 < UScalarTy.Usize.size)
    (pathOk : ∀ p, PathOf r.binding p →
      Utf8Valid p.bytes.val ∧
      p.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax)
    (targets : PlanNames.Targets aliases)
    (wildRoom : r.binding.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    Gives Eq (request.bind_item_checks m d r container index items aliases)
      (fun out => ItemChecksOf m d r container index aliases items.val out.val) := by
  unfold request.bind_item_checks ItemChecksOf
  rw [SchemaRules.target_path, bind_ok]
  cases ht : r.binding.target with
  | Root =>
    simp only [SchemaRules.TargetPath]
    have lt := (List.getElem?_eq_some_iff.mp atSlot).1
    obtain ⟨⟨seen, put⟩, hidx, hfound, hback⟩ := Triple.total (Triple.vec_index_mut_spec items index) lt
    have same : seen = it := Option.some.inj (hfound.symm.trans atSlot)
    subst seen
    obtain ⟨checks, hpush, hchecks⟩ := Triple.total (Triple.push_spec it.checks (RootCheck r.permission)) (by omega)
    have hdir : request.collect_permission m r.binding r.permission aliases = .ok (RootCheck r.permission) := by
      simp only [request.collect_permission, ht, permission_clone, textClone, alloc.string.String.new,
        bind_ok, nameRoot, RootCheck]
      rfl
    simp only [hidx, bind_ok, hdir, hpush]
    refine of_total ⟨put { it with checks }, rfl, it, atSlot, checks, hchecks, hback _⟩ ?_
    rintro a b ⟨ia, hia, ca, hca, ea⟩ ⟨ib, hib, cb, hcb, eb⟩
    cases Option.some.inj (hia.symm.trans hib)
    cases Slice.val_inj (hca.trans hcb.symm)
    exact Slice.val_inj (ea.trans eb.symm)
  | Resource path | Parent path | ParentOf path =>
    simp only [SchemaRules.TargetPath]
    have hp : PathOf r.binding path := by simp [PathOf, ht]
    have ⟨pv, pcRoom, psRoom, plive⟩ := pathOk path hp
    obtain ⟨values, _, hvals_run, rfl, hvals_law⟩ :=
      item_values_exact m d r.binding container index path sound pv containerValid pcRoom psRoom containerRoom plive
    have hvals := (hvals_law values).mpr rfl
    have ⟨_, vle⟩ := hvals.count
    have vInputs := hvals.input sound
    have bound : ∀ text ∈ values.val,
        Gives Eq (request.bind_one m r.binding r.permission text aliases)
          (BindsName AddressRead r.binding r.permission text aliases) := fun text hmem =>
      bind_one AddressRead m r.binding r.permission text aliases
        (resolve r.binding text aliases (vInputs text hmem).1 targets wildRoom)
        (fun _ => address_real)
    have hbi := bind_item_names m r.binding r.permission aliases index items values.val atSlot
        (by omega) AddressRead bound
    have ⟨out, _, hout_run, outEq, hout_law⟩ := hbi
    subst outEq
    have hout := (hout_law out).mpr rfl
    rw [ht] at hout_run
    rw [hvals_run, bind_ok, alloc.vec.Vec.deref_eq,
      show core.slice.Slice.iter values = .ok ⟨values.val⟩ from rfl, bind_ok]
    exact ⟨out, out, hout_run, rfl, fun z =>
      ⟨fun ⟨vz, hvz, hz⟩ => by cases hvals.unique hvz; exact (hout_law z).mp hz,
       fun eq => eq ▸ ⟨values, hvals, hout⟩⟩⟩

structure ItemFresh (it : request.Item) : Prop where
  address : it.address = none
  chosen : it.chosen_id.bytes.val = []
  valid : it.invalid = false
  checks : ∀ c ∈ it.checks.val, Enforcement.CheckInput c

theorem emptyItem_fresh : ItemFresh EmptyItem :=
  ⟨rfl, rfl, rfl, by simp [EmptyItem]⟩

theorem itemChecksOf_preserves {m d r container index aliases before after}
    (keyRoom : r.permission.key.bytes.val.length ≤ Storage.userEnd)
    (sound : Readable m)
    (h : ItemChecksOf m d r container index aliases before after) :
    after.length = before.length ∧
    (∀ k, k ≠ index.val → after[k]? = before[k]?) ∧
    (∃ it it', before[index.val]? = some it ∧ after[index.val]? = some it' ∧
      it'.address = it.address ∧ it'.chosen_id = it.chosen_id ∧ it'.invalid = it.invalid ∧
      it.checks.val.length ≤ it'.checks.val.length ∧
      it'.checks.val.length ≤ it.checks.val.length + 2 ∧
      (∀ c ∈ it'.checks.val, c ∈ it.checks.val ∨ Enforcement.CheckInput c)) := by
  unfold ItemChecksOf at h
  cases ht : SchemaRules.TargetPath r.binding.target with
  | none =>
    rw [ht] at h
    obtain ⟨it, atI, checks, hchecks, rfl⟩ := h
    have lt := (List.getElem?_eq_some_iff.mp atI).1
    refine ⟨List.length_set .., fun k hk => List.getElem?_set_ne (Ne.symm hk),
      it, { it with checks }, atI, List.getElem?_set_self lt, rfl, rfl, rfl,
      by rw [hchecks, List.length_append, List.length_singleton]; omega,
      by rw [hchecks, List.length_append, List.length_singleton]; omega, ?_⟩
    intro c hc
    rw [hchecks] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact .inl h1
    · rw [List.mem_singleton.mp h2]; exact .inr (root_check_input keyRoom)
  | some path =>
    rw [ht] at h
    obtain ⟨values, hvals, it, atI, added, checks, hbound, hchecks, rfl⟩ := h
    have lt := (List.getElem?_eq_some_iff.mp atI).1
    have hlen_eq : ∀ {q : Str → request.Check → Prop} {ts cs}, BoundNames q ts cs → cs.length = ts.length := by
      intro q ts cs hb
      induction hb with
      | none => rfl
      | next _ _ ih => simp [ih]
    have hadded_len : added.length ≤ 2 := by rw [hlen_eq hbound]; exact hvals.count.2
    have hadded_in : ∀ {ts cs}, BoundNames (fun t => BindsName AddressRead r.binding r.permission t aliases) ts cs →
        (∀ t ∈ ts, Utf8Valid t.bytes.val ∧ t.bytes.val.length ≤ 16777216) →
        ∀ c ∈ cs, Enforcement.CheckInput c := by
      intro ts cs hb hts
      induction hb with
      | none => intro _ h; cases h
      | next h1 _ ih =>
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · have ⟨tv, tl⟩ := hts _ List.mem_cons_self
          exact check_input h1 tv (Nat.le_trans tl (by decide)) keyRoom (fun _ => address_real)
        · exact ih (fun t ht => hts t (List.mem_cons_of_mem _ ht)) c hc
    refine ⟨List.length_set .., fun k hk => List.getElem?_set_ne (Ne.symm hk),
      it, { it with checks }, atI, List.getElem?_set_self lt, rfl, rfl, rfl,
      by rw [hchecks, List.length_append]; omega,
      by rw [hchecks, List.length_append]; omega, ?_⟩
    intro c hc
    rw [hchecks] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact .inl h1
    · exact .inr (hadded_in hbound (hvals.input sound) c h2)

/-! ## 4. `collect_requirement` -/

inductive CollectItemsOf (m : request.Message) (d : descriptor.Method) (r : descriptor.Requirement)
    (container : Str) (aliases : alias.Aliases) (count : Std.Usize) :
    Std.Usize → List request.Item → List request.Item → Prop
  | done {i items} (stop : ¬ i < count) :
      CollectItemsOf m d r container aliases count i items items
  | step {i i1 items items1 items2 out} (go : i < count)
      (inc : i1.val = i.val + 1)
      (res : Reserved items i (true, items1))
      (act : Prop) (actIff : act ↔ RequirementActive m d r i)
      (upd : if act then ItemChecksOf m d r container i aliases items1.val items2.val
             else items2 = items1)
      (rest : CollectItemsOf m d r container aliases count i1 items2.val out) :
      CollectItemsOf m d r container aliases count i items out

private theorem collect_requirement_loop_runs (m : request.Message) (d : descriptor.Method)
    (r : descriptor.Requirement) (container : Str) (aliases : alias.Aliases)
    (count : Std.Usize) (cap : Nat)
    (sound : Readable m)
    (countCap : count.val ≤ cap) (capRoom : cap + 1 < UScalarTy.Usize.size)
    (containerValid : Utf8Valid container.bytes.val)
    (containerRoom : container.bytes.val.length + 2 < UScalarTy.Usize.size)
    (pathOk : ∀ p, PathOf r.binding p →
      Utf8Valid p.bytes.val ∧
      p.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax)
    (condOk : ∀ cond, r.condition = some cond →
      Utf8Valid cond.bytes.val ∧
      cond.bytes.val.length + cond.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      cond.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax)
    (targets : PlanNames.Targets aliases)
    (wildRoom : r.binding.wildcard_variables.val.length + 256 < UScalarTy.Usize.size)
    (keyRoom : r.permission.key.bytes.val.length ≤ Storage.userEnd) :
    ∀ (k : Nat) (items : alloc.vec.Vec request.Item) (i : Std.Usize),
      i.val ≤ count.val → count.val - i.val = k →
      items.val.length ≤ cap →
      (∀ j, i.val ≤ j → ∀ it, items.val[j]? = some it → it.checks.val.length + 2 < UScalarTy.Usize.size) →
      ∃ n out, n ≤ k + 1 ∧
        Runs (fun (s : alloc.vec.Vec request.Item × Std.Usize) =>
          request.collect_requirement_loop.body m d r.permission r.binding.target
            r.binding.patterns r.binding.per_item r.binding.wildcard_variables r.condition
            aliases container count s.1 s.2) (items, i) n (.ok out) ∧
        CollectItemsOf m d r container aliases count i items.val out.val ∧
        (∀ out', CollectItemsOf m d r container aliases count i items.val out' → out' = out.val) := by
  have reqEq : descriptor.Requirement.mk r.permission
      (descriptor.Binding.mk r.binding.target r.binding.patterns r.binding.per_item r.binding.wildcard_variables)
      r.condition = r := by
    cases r with | mk _ b _ => cases b; rfl
  intro k
  induction k with
  | zero =>
    intro items i hi hk _ _
    have stop : ¬ i < count := by change ¬ i.val < count.val; omega
    refine ⟨1, items, Nat.le_refl _, .done (by simp [request.collect_requirement_loop.body, stop]),
      .done stop, ?_⟩
    intro out' h
    cases h with
    | done _ => rfl
    | step go _ _ _ _ _ _ => exact (stop go).elim
  | succ k ih =>
    intro items i hi hk hlen hroom
    have go : i < count := by change i.val < count.val; omega
    have i1_room : i.val + 1 < UScalarTy.Usize.size := by omega
    let i1 : Std.Usize := ⟨i.val + 1, i1_room⟩
    have inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok i1 :=
      UScalar.add_of_lt i ⟨1, by decide⟩ i1_room
    obtain ⟨⟨flag, items1⟩, _, hres_run, rfl, hres_law⟩ := reserve items i i1_room
    have hres := (hres_law (flag, items1)).mpr rfl
    have hflag : flag = true := hres.1
    subst hflag
    have hlen1 : items1.val.length ≤ cap := by
      rw [hres.2, List.length_append, List.length_replicate]; omega
    have hin1 : i.val < items1.val.length := Reserved.inside hres
    let it := items1.val[i.val]'hin1
    have atI : items1.val[i.val]? = some it := List.getElem?_eq_getElem hin1
    have hslot_room : ∀ j, i.val ≤ j → ∀ x, items1.val[j]? = some x → x.checks.val.length + 2 < UScalarTy.Usize.size := by
      intro j hj x hx
      by_cases hlt : j < items.val.length
      · rw [hres.2, List.getElem?_append_left hlt] at hx
        exact hroom j hj x hx
      · rw [hres.2, List.getElem?_append_right (by omega), List.getElem?_replicate] at hx
        split at hx
        · cases Option.some.inj hx; change 0 + 2 < UScalarTy.Usize.size; decide
        · cases hx
    obtain ⟨b1, _, hact_run, rfl, hact_law⟩ := requirement_active_exact m d r i sound condOk
    have hact := (hact_law b1).mpr rfl
    have step_after : ∃ items2,
        (if b1 then request.bind_item_checks m d r container i items1 aliases else Result.ok items1) = .ok items2 ∧
        (if b1 = true then ItemChecksOf m d r container i aliases items1.val items2.val else items2 = items1) ∧
        (∀ items2', (if b1 = true then ItemChecksOf m d r container i aliases items1.val items2'.val else items2' = items1) → items2' = items2) ∧
        items2.val.length ≤ cap ∧
        (∀ j, i1.val ≤ j → ∀ x, items2.val[j]? = some x → x.checks.val.length + 2 < UScalarTy.Usize.size) := by
      cases b1 with
      | false =>
        exact ⟨items1, rfl, rfl, fun _ h => h, hlen1,
          fun j hj x hx => hslot_room j (by dsimp [i1] at hj; omega) x hx⟩
      | true =>
        obtain ⟨items2, _, hbc_run, rfl, hbc_law⟩ :=
          bind_item_checks_exact m d r container i items1 aliases atI sound
            (hslot_room i.val (Nat.le_refl _) it atI)
            containerValid containerRoom pathOk targets wildRoom
        have hbc := (hbc_law items2).mpr rfl
        have ⟨hlen_eq, hother, _⟩ := itemChecksOf_preserves keyRoom sound hbc
        refine ⟨items2, hbc_run, hbc, ?_, by omega, ?_⟩
        · intro items2' h'
          exact Gives.unique
            (bind_item_checks_exact m d r container i items1 aliases atI sound
              (hslot_room i.val (Nat.le_refl _) it atI)
              containerValid containerRoom pathOk targets wildRoom)
            h' hbc
        · intro j hj x hx
          have hne : j ≠ i.val := by dsimp [i1] at hj; omega
          rw [hother j hne] at hx
          exact hslot_room j (by dsimp [i1] at hj; omega) x hx
    obtain ⟨items2, hupd_run, hupd, hupd_uniq, hlen2, hroom2⟩ := step_after
    have hbody : request.collect_requirement_loop.body m d r.permission r.binding.target
        r.binding.patterns r.binding.per_item r.binding.wildcard_variables r.condition
        aliases container count items i = .ok (.cont (items2, i1)) := by
      unfold request.collect_requirement_loop.body
      simp only [ite_eq_left go, hres_run, bind_ok, reqEq, hact_run, inc]
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hupd_run ⊢
        cases hupd_run; rfl
      | true =>
        simp only [ite_true] at hupd_run ⊢
        rw [hupd_run, bind_ok]
    obtain ⟨n, out, hn, hrun, hcol, hcol_uniq⟩ := ih items2 i1
      (by dsimp [i1]; omega) (by dsimp [i1]; omega) hlen2 hroom2
    have hupd_cl : @ite Prop (b1 = true) (Classical.propDecidable (b1 = true))
        (ItemChecksOf m d r container i aliases items1.val items2.val) (items2 = items1) := by
      by_cases hb : b1 = true
      · rw [ite_eq_left hb]; rw [ite_eq_left hb] at hupd; exact hupd
      · rw [ite_eq_right hb]; rw [ite_eq_right hb] at hupd; exact hupd
    refine ⟨n + 1, out, Nat.succ_le_succ hn, .cont hbody hrun,
      .step go rfl hres (b1 = true) hact hupd_cl hcol, ?_⟩
    intro out' h'
    cases h' with
    | done stop => exact (stop go).elim
    | @step _ i1' _ items1' items2' _ _ inc' res' act' actIff' upd' rest' =>
      have hi1_eq : i1' = i1 := UScalar.val_inj (inc'.trans rfl)
      subst hi1_eq
      have hres_eq := (hres_law (true, items1')).mp res'
      cases (Prod.mk.inj hres_eq).2
      have hact_eq : act' ↔ b1 = true := actIff'.trans hact.symm
      have hupd'' : if b1 = true then ItemChecksOf m d r container i aliases items1.val items2'.val else items2' = items1 := by
        by_cases hb : b1 = true
        · rw [ite_eq_left hb]; rw [ite_eq_left (hact_eq.mpr hb)] at upd'; exact upd'
        · rw [ite_eq_right hb]; rw [ite_eq_right (mt hact_eq.mp hb)] at upd'; exact upd'
      cases hupd_uniq items2' hupd''
      exact hcol_uniq out' rest'

def UnboundCheck (r : descriptor.Requirement) : request.Check :=
  { permission := r.permission, target := r.binding.target, reported := r.permission.key,
    supplied := Str.ofBytes [], indirect := false, missing := false, address := .Unbound, hidden := none }

def CollectRequirementOf (m : request.Message) (d : descriptor.Method) (r : descriptor.Requirement)
    (aliases : alias.Aliases) (before after : ChecksAndItems) : Prop :=
  if r.binding.per_item then
    ∃ container count,
      SchemaRules.ContainerName r.binding container ∧
      PositionsFor m d container count ∧
      if count.val = 0 then
        Pick (RequirementActive m d r ⟨0, by decide⟩)
          (fun o => o.1.val = before.1.val ++ [UnboundCheck r] ∧ o.2 = before.2)
          (· = before) after
      else
        after.1 = before.1 ∧
        CollectItemsOf m d r container aliases count ⟨0, by decide⟩ before.2.val after.2.val
  else
    OperationAdds (RequirementActive m d r ⟨0, by decide⟩)
      (DirectCheck AddressRead m r.binding r.permission aliases) before after

theorem collect_requirement_exact (m : request.Message) (d : descriptor.Method)
    (r : descriptor.Requirement) (before : ChecksAndItems) (aliases : alias.Aliases)
    (cap : Nat)
    (sound : Readable m)
    (opRoom : before.1.val.length + 1 < UScalarTy.Usize.size)
    (capRoom : cap + 1 < UScalarTy.Usize.size)
    (itemsCap : before.2.val.length ≤ cap)
    (posCap : ∀ container count, SchemaRules.ContainerName r.binding container →
      PositionsFor m d container count → count.val ≤ cap)
    (checksRoom : ∀ (j : Nat) (it : request.Item), before.2.val[j]? = some it → it.checks.val.length + 2 < UScalarTy.Usize.size)
    (pathOk : ∀ p, PathOf r.binding p →
      Utf8Valid p.bytes.val ∧
      p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax)
    (condOk : ∀ cond, r.condition = some cond →
      Utf8Valid cond.bytes.val ∧
      cond.bytes.val.length + cond.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      cond.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax)
    (targets : PlanNames.Targets aliases)
    (wildRoom : r.binding.wildcard_variables.val.length + 256 < UScalarTy.Usize.size)
    (keyRoom : r.permission.key.bytes.val.length ≤ Storage.userEnd) :
    Gives Eq (request.collect_requirement m d r before.1 before.2 aliases)
      (CollectRequirementOf m d r aliases before) := by
  unfold CollectRequirementOf
  cases hper : r.binding.per_item with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact requirement_operation m d r before aliases hper
      (requirement_active_exact m d r ⟨0, by decide⟩ sound condOk)
      (fun _ => direct m sound r.binding r.permission aliases
        (fun p hp => ⟨(pathOk p hp).1, by have := (pathOk p hp).2.1; omega⟩)
        targets wildRoom)
      (fun _ => opRoom)
  | true =>
    simp only [ite_true]
    unfold request.collect_requirement
    simp only [hper, ite_true]
    obtain ⟨container, _, hcont_run, rfl, hcont_law⟩ := SchemaRules.binding_container r.binding
    have hcont := (hcont_law container).mpr rfl
    have ⟨cValid, cRoom⟩ := containerName_input (fun p hp => ⟨(pathOk p hp).1, (pathOk p hp).2.1⟩) hcont
    have pathOkC : ∀ p, PathOf r.binding p →
        Utf8Valid p.bytes.val ∧
        p.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size ∧
        p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
        p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax := by
      intro p hp
      have ⟨pv, ps, pl⟩ := pathOk p hp
      have ht : SchemaRules.TargetPath r.binding.target = some p := by
        rcases hp with e | e | e <;> simp [SchemaRules.TargetPath, e]
      exact ⟨pv, containerName_room ht ps hcont, ps, pl⟩
    obtain ⟨count, _, hcount_run, rfl, hcount_law⟩ := positions_for m d sound container cValid cRoom
    have hcount := (hcount_law count).mpr rfl
    have hcntCap : count.val ≤ cap := posCap container count hcont hcount
    have only_cont : ∀ c, SchemaRules.ContainerName r.binding c → c = container :=
      fun c hc => Gives.unique (SchemaRules.binding_container r.binding) hc hcont
    have only_cnt : ∀ k, PositionsFor m d container k → k = count :=
      fun k hk => Gives.unique (positions_for m d sound container cValid cRoom) hk hcount
    rw [hcont_run, bind_ok, hcount_run, bind_ok]
    by_cases hz : count.val = 0
    · have hc0 : count = ⟨0, by decide⟩ := UScalar.val_inj hz
      simp only [hc0, ite_true]
      obtain ⟨b, _, hact_run, rfl, hact_law⟩ := requirement_active_exact m d r ⟨0, by decide⟩ sound condOk
      have hact := (hact_law b).mpr rfl
      rw [hact_run, bind_ok]
      cases b with
      | false =>
        have hno : ¬ RequirementActive m d r ⟨0, by decide⟩ := mt hact.mpr Bool.false_ne_true
        refine of_total ⟨before, rfl, container, count, hcont, hcount, by simp [hz, pick_false hno]⟩ ?_
        rintro a z ⟨ca, ka, hca, hka, ha⟩ ⟨cz, kz, hcz, hkz, hz'⟩
        cases only_cont ca hca; cases only_cont cz hcz
        cases only_cnt ka hka; cases only_cnt kz hkz
        simp only [hz, ite_true, pick_false hno] at ha hz'
        exact ha.trans hz'.symm
      | true =>
        have hyes : RequirementActive m d r ⟨0, by decide⟩ := hact.mp rfl
        obtain ⟨op1, hpush, hop1⟩ := Triple.total (Triple.push_spec before.1 (UnboundCheck r)) opRoom
        have hrun : (do
            let p ← descriptor.Permission.Insts.CoreCloneClone.clone r.permission
            let t ← descriptor.Target.Insts.CoreCloneClone.clone r.binding.target
            let s ← alloc.string.String.clone r.permission.key
            let s1 ← alloc.string.String.new
            let operation1 ← alloc.vec.Vec.push before.1
              ({ permission := p, target := t, reported := s, supplied := s1,
                 indirect := false, missing := false, address := .Unbound, hidden := none } : request.Check)
            Result.ok (operation1, before.2)) = .ok (op1, before.2) := by
          simp only [permission_clone, target_clone, textClone, alloc.string.String.new, bind_ok]
          change (alloc.vec.Vec.push before.1 (UnboundCheck r) >>= _) = _
          rw [hpush, bind_ok]
        refine of_total ⟨(op1, before.2), hrun, container, count, hcont, hcount,
          by simp [hz, pick_true hyes, hop1]⟩ ?_
        rintro a z ⟨ca, ka, hca, hka, ha⟩ ⟨cz, kz, hcz, hkz, hz'⟩
        cases only_cont ca hca; cases only_cont cz hcz
        cases only_cnt ka hka; cases only_cnt kz hkz
        simp only [hz, ite_true, pick_true hyes] at ha hz'
        exact Prod.ext (Slice.val_inj (ha.1.trans hz'.1.symm)) (ha.2.trans hz'.2.symm)
    · have hne : count ≠ ⟨0, by decide⟩ := fun e => hz (congrArg UScalar.val e)
      simp only [ite_eq_right hne]
      obtain ⟨n, itemsOut, hn, hrun, hcol, hcol_uniq⟩ :=
        collect_requirement_loop_runs m d r container aliases count cap sound hcntCap capRoom
          cValid cRoom pathOkC condOk targets wildRoom keyRoom
          count.val before.2 ⟨0, by decide⟩ (Nat.zero_le _) (by simp) itemsCap
          (fun j _ it hit => checksRoom j it hit)
      have budget : n ≤ LoopBound.steps (before.2, (⟨0, by decide⟩ : Std.Usize)) := by
        simp only [LoopBound.steps]; omega
      have hcall : request.collect_requirement_loop m d r.permission r.binding.target
          r.binding.patterns r.binding.per_item r.binding.wildcard_variables r.condition
          before.2 aliases container count ⟨0, by decide⟩ = .ok itemsOut :=
        hrun.iterate_eq budget
      rw [hper] at hcall
      refine of_total ⟨(before.1, itemsOut), by rw [hcall]; rfl,
        container, count, hcont, hcount, by simp [hz, hcol]⟩ ?_
      rintro a z ⟨ca, ka, hca, hka, ha⟩ ⟨cz, kz, hcz, hkz, hz'⟩
      cases only_cont ca hca; cases only_cont cz hcz
      cases only_cnt ka hka; cases only_cnt kz hkz
      simp only [hz, ite_false] at ha hz'
      exact Prod.ext (ha.1.trans hz'.1.symm) (Slice.val_inj ((hcol_uniq _ ha.2).trans (hcol_uniq _ hz'.2).symm))

theorem collectItemsOf_preserves {m d r container aliases count i before after} {cap : Nat}
    (keyRoom : r.permission.key.bytes.val.length ≤ Storage.userEnd)
    (sound : Readable m)
    (h : CollectItemsOf m d r container aliases count i before after)
    (hcap : before.length ≤ cap) (hcount : count.val ≤ cap)
    (hfresh : ∀ it ∈ before, ItemFresh it) :
    after.length ≤ cap ∧
    (∀ it ∈ after, ItemFresh it) ∧
    (∀ k, (∀ it, after[k]? = some it →
      it.checks.val.length ≤ (before[k]?.elim 0 (·.checks.val.length)) +
        if i.val ≤ k ∧ k < count.val then 2 else 0)) := by
  induction h with
  | @done i items stop =>
    refine ⟨hcap, hfresh, fun k it hit => ?_⟩
    have hno : ¬ (i.val ≤ k ∧ k < count.val) := by
      rintro ⟨h1, h2⟩
      exact stop (show i.val < count.val by omega)
    simp [hit, hno]
  | @step i i1 items items1 items2 out go inc res act _ upd rest ih =>
    have goVal : i.val < count.val := go
    have hlen1 : items1.val.length ≤ cap := by
      rw [res.2, List.length_append, List.length_replicate]; omega
    have hfresh1 : ∀ it ∈ items1.val, ItemFresh it := by
      intro it hit
      rw [res.2] at hit
      rcases List.mem_append.mp hit with h1 | h2
      · exact hfresh it h1
      · rw [List.eq_of_mem_replicate h2]; exact emptyItem_fresh
    have hstep : items2.val.length ≤ cap ∧ (∀ it ∈ items2.val, ItemFresh it) ∧
        ∀ k (it : request.Item), items2.val[k]? = some it →
          it.checks.val.length ≤ (items[k]?.elim 0 (fun x => x.checks.val.length)) +
            if k = i.val then 2 else 0 := by
      by_cases ha : act
      · rw [ite_eq_left ha] at upd
        have ⟨hlen_eq, hother, itOld, itNew, atOld, atNew, haddr, hch, hinv, _, hgrow, hcin⟩ :=
          itemChecksOf_preserves keyRoom sound upd
        have hbase : ∀ (k : Nat) (x : request.Item), items1.val[k]? = some x → x.checks.val.length = items[k]?.elim 0 (fun (y : request.Item) => y.checks.val.length) := by
          intro k x hx
          by_cases hlt : k < items.length
          · rw [res.2, List.getElem?_append_left hlt] at hx; simp [hx]
          · rw [res.2, List.getElem?_append_right (by omega), List.getElem?_replicate] at hx
            split at hx
            · cases Option.some.inj hx; rw [List.getElem?_eq_none (by omega)]; rfl
            · cases hx
        refine ⟨by omega, ?_, ?_⟩
        · intro x hx
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
          by_cases ke : k = i.val
          · subst k
            have hx_eq : x = itNew := Option.some.inj (hk.symm.trans atNew)
            subst x
            have hold : ItemFresh itOld := hfresh1 itOld (List.mem_of_getElem? atOld)
            refine ⟨haddr.trans hold.address, (congrArg (fun s : Str => s.bytes.val) hch).trans hold.chosen,
              hinv.trans hold.valid, fun c hc => ?_⟩
            rcases hcin c hc with h1 | h2
            · exact hold.checks c h1
            · exact h2
          · rw [hother k ke] at hk
            exact hfresh1 x (List.mem_of_getElem? hk)
        · intro k x hx
          by_cases ke : k = i.val
          · subst k
            have hx_eq : x = itNew := Option.some.inj (hx.symm.trans atNew)
            subst x
            simp only [ite_true]
            have := hbase i.val itOld atOld
            omega
          · rw [hother k ke] at hx
            simp only [ite_eq_right ke, Nat.add_zero]
            exact Nat.le_of_eq (hbase k x hx)
      · rw [ite_eq_right ha] at upd
        subst items2
        refine ⟨hlen1, hfresh1, fun k x hx => ?_⟩
        have hb : x.checks.val.length = items[k]?.elim 0 (fun (y : request.Item) => y.checks.val.length) := by
          by_cases hlt : k < items.length
          · rw [res.2, List.getElem?_append_left hlt] at hx; simp [hx]
          · rw [res.2, List.getElem?_append_right (by omega), List.getElem?_replicate] at hx
            split at hx
            · cases Option.some.inj hx; rw [List.getElem?_eq_none (by omega)]; rfl
            · cases hx
        omega
    obtain ⟨hout_cap, hout_fresh, hout_chk⟩ := ih hstep.1 hstep.2.1
    refine ⟨hout_cap, hout_fresh, fun k it hit => ?_⟩
    have h1 := hout_chk k it hit
    by_cases hk : k < items2.val.length
    · let mid := items2.val[k]'hk
      have hmid : items2.val[k]? = some mid := List.getElem?_eq_getElem hk
      have h2 := hstep.2.2 k mid hmid
      simp only [hmid, Option.elim_some] at h1
      by_cases hke : k = i.val
      · subst k
        have hnot : ¬ (i1.val ≤ i.val ∧ i.val < count.val) := by omega
        have hyes : i.val ≤ i.val ∧ i.val < count.val := ⟨Nat.le_refl _, goVal⟩
        rw [ite_eq_right hnot, Nat.add_zero] at h1
        rw [ite_eq_left hyes]
        rw [ite_eq_left rfl] at h2
        omega
      · rw [ite_eq_right hke, Nat.add_zero] at h2
        by_cases hrange : i.val ≤ k ∧ k < count.val
        · have hrange1 : i1.val ≤ k ∧ k < count.val := by omega
          rw [ite_eq_left hrange1] at h1; rw [ite_eq_left hrange]; omega
        · have hrange1 : ¬ (i1.val ≤ k ∧ k < count.val) := by omega
          rw [ite_eq_right hrange1] at h1; rw [ite_eq_right hrange]; omega
    · rw [List.getElem?_eq_none (by omega), Option.elim_none] at h1
      by_cases hrange : i.val ≤ k ∧ k < count.val
      · by_cases hrange1 : i1.val ≤ k ∧ k < count.val
        · rw [ite_eq_left hrange1] at h1; rw [ite_eq_left hrange]; omega
        · rw [ite_eq_right hrange1] at h1; rw [ite_eq_left hrange]; omega
      · have hrange1 : ¬ (i1.val ≤ k ∧ k < count.val) := by omega
        rw [ite_eq_right hrange1] at h1; rw [ite_eq_right hrange]; omega

theorem collectRequirementOf_preserves {m d r aliases before after} {cap : Nat}
    (keyRoom : r.permission.key.bytes.val.length ≤ Storage.userEnd)
    (sound : Readable m)
    (h : CollectRequirementOf m d r aliases before after)
    (hcap : before.2.val.length ≤ cap)
    (posCap : ∀ container count, SchemaRules.ContainerName r.binding container →
      PositionsFor m d container count → count.val ≤ cap)
    (hfresh : ∀ it ∈ before.2.val, ItemFresh it)
    (hop : ∀ c ∈ before.1.val, Enforcement.CheckInput c) :
    after.1.val.length ≤ before.1.val.length + 1 ∧
    (∀ c ∈ after.1.val, Enforcement.CheckInput c) ∧
    after.2.val.length ≤ cap ∧
    (∀ it ∈ after.2.val, ItemFresh it) ∧
    (∀ (k : Nat) (it : request.Item), after.2.val[k]? = some it →
      it.checks.val.length ≤ (before.2.val[k]?.elim 0 (fun (x : request.Item) => x.checks.val.length)) + 2) := by
  unfold CollectRequirementOf at h
  cases hper : r.binding.per_item with
  | false =>
    rw [hper] at h
    simp only [Bool.false_eq_true, ite_false] at h
    rcases h with ⟨_, c, hdirect, hop1, hitems⟩ | ⟨_, heq⟩
    · refine ⟨by rw [hop1, List.length_append, List.length_singleton]; exact Nat.le_refl _, ?_,
        hitems ▸ hcap, hitems ▸ hfresh, fun k it hit => ?_⟩
      · intro x hx
        rw [hop1] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hop x h1
        · rw [List.mem_singleton.mp h2]
          exact direct_check_input sound hdirect keyRoom (fun _ _ => address_real)
      · rw [hitems] at hit; simp [hit]
    · subst heq
      exact ⟨by omega, hop, hcap, hfresh, fun k it hit => by simp [hit]⟩
  | true =>
    rw [hper] at h
    simp only [ite_true] at h
    obtain ⟨container, count, hcont, hcount, hrest⟩ := h
    by_cases hz : count.val = 0
    · rw [ite_eq_left hz] at hrest
      rcases hrest with ⟨_, hop1, hitems⟩ | ⟨_, heq⟩
      · refine ⟨by rw [hop1, List.length_append, List.length_singleton]; exact Nat.le_refl _, ?_,
          hitems ▸ hcap, hitems ▸ hfresh, fun k it hit => ?_⟩
        · intro x hx
          rw [hop1] at hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hop x h1
          · rw [List.mem_singleton.mp h2]; exact unbound_check_input keyRoom
        · rw [hitems] at hit; simp [hit]
      · subst heq
        exact ⟨by omega, hop, hcap, hfresh, fun k it hit => by simp [hit]⟩
    · rw [ite_eq_right hz] at hrest
      obtain ⟨hop_eq, hcol⟩ := hrest
      have ⟨hcap', hfresh', hchk⟩ := collectItemsOf_preserves keyRoom sound hcol hcap
        (posCap container count hcont hcount) hfresh
      refine ⟨by rw [hop_eq]; omega, hop_eq ▸ hop, hcap', hfresh', fun k it hit => ?_⟩
      have := hchk k it hit
      split at this <;> omega

/-! ## 5. `item_address`, `name_items`, `bind_item_addresses` -/

/-- The place that an item names, and whether the caller may not see what that name led to. -/
def ItemAddressOf (m : request.Message) (d : descriptor.Method) (b : descriptor.Binding)
    (container : Str) (index : Std.Usize) (aliases : alias.Aliases) (out : request.Address × Bool) : Prop :=
  match SchemaRules.TargetPath b.target with
  | none => out = (.Concrete PlanPlaces.RootName, false)
  | some path =>
    ∃ req0 values own c,
      d.requirements.val[0]? = some req0 ∧
      ItemValuesOf m d b container index path values ∧
      values.val.getLast? = some own ∧
      BindsName AddressRead b req0.permission own aliases c ∧
      out = (c.address, c.hidden.isSome)

theorem itemAddressOf_real {m d b container index aliases out}
    (h : ItemAddressOf m d b container index aliases out) : PlanAddress.Real out.1 := by
  unfold ItemAddressOf at h
  cases ht : SchemaRules.TargetPath b.target with
  | none => rw [ht] at h; subst out; exact root_canonical
  | some path =>
    rw [ht] at h
    obtain ⟨_, _, _, _, _, _, _, hbind, rfl⟩ := h
    exact itemAddress_real_of_binds hbind

theorem item_address_exact (m : request.Message) (d : descriptor.Method) (b : descriptor.Binding)
    (container : Str) (index : Std.Usize) (aliases : alias.Aliases)
    (sound : Readable m)
    (hasReq : 0 < d.requirements.val.length)
    (containerValid : Utf8Valid container.bytes.val)
    (containerRoom : container.bytes.val.length + 2 < UScalarTy.Usize.size)
    (pathOk : ∀ p, PathOf b p →
      Utf8Valid p.bytes.val ∧
      p.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax)
    (targets : PlanNames.Targets aliases)
    (wildRoom : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    Gives Eq (request.item_address m d b container index aliases)
      (ItemAddressOf m d b container index aliases) := by
  unfold request.item_address ItemAddressOf
  rw [SchemaRules.target_path, bind_ok]
  cases ht : b.target with
  | Root =>
    simp only [SchemaRules.TargetPath, nameRoot, bind_ok]
    exact ret rfl
  | Resource path | Parent path | ParentOf path =>
    simp only [SchemaRules.TargetPath]
    have hp : PathOf b path := by simp [PathOf, ht]
    have ⟨pv, pcRoom, psRoom, plive⟩ := pathOk path hp
    let req0 := d.requirements.val[0]'hasReq
    have atReq : d.requirements.val[(⟨0, by decide⟩ : Std.Usize).val]? = some req0 :=
      List.getElem?_eq_getElem hasReq
    rw [SchemaRules.index_known atReq, bind_ok]
    obtain ⟨values, _, hvals_run, rfl, hvals_law⟩ :=
      item_values_exact m d b container index path sound pv containerValid pcRoom psRoom containerRoom plive
    have hvals := (hvals_law values).mpr rfl
    have ⟨vpos, _⟩ := hvals.count
    let idx : Std.Usize := ⟨values.val.length - 1, by have := values.bound; omega⟩
    have hsub : (values.len - (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok idx :=
      UScalar.sub_eq_ok_iff.mpr (by rw [values.len_val]; dsimp [idx]; omega)
    have hasLast : values.val.getLast?.isSome = true := by
      cases eq : values.val with
      | nil => simp [eq] at vpos
      | cons _ _ => rfl
    obtain ⟨own, hlast⟩ := Option.isSome_iff_exists.mp hasLast
    have atOwn : values.val[idx.val]? = some own := by
      change values.val[values.val.length - 1]? = some own
      rwa [← List.getLast?_eq_getElem?]
    have ownIn : own ∈ values.val := List.mem_of_getElem? atOwn
    have ownValid := (hvals.input sound own ownIn).1
    have hbo := bind_one AddressRead m b req0.permission own aliases
        (resolve b own aliases ownValid targets wildRoom)
        (fun _ => address_real)
    have ⟨c, _, hc_run, cEq, hc_law⟩ := hbo
    subst cEq
    have hc := (hc_law c).mpr rfl
    simp only [hvals_run, bind_ok, hsub, SchemaRules.index_known atOwn, hc_run]
    refine of_total ⟨(c.address, c.hidden.isSome), rfl, req0, values, own, c, atReq, hvals, hlast, hc, rfl⟩ ?_
    rintro a z ⟨ra, va, oa, ca, hra, hva, hoa, hca, rfl⟩ ⟨rz, vz, oz, cz, hrz, hvz, hoz, hcz, rfl⟩
    have hra' : ra = req0 := Option.some.inj (hra.symm.trans atReq)
    have hrz' : rz = req0 := Option.some.inj (hrz.symm.trans atReq)
    subst hra'; subst hrz'
    have hva' : va = values := hva.unique hvals
    have hvz' : vz = values := hvz.unique hvals
    subst hva'; subst hvz'
    have hoa' : oa = own := Option.some.inj (hoa.symm.trans hlast)
    have hoz' : oz = own := Option.some.inj (hoz.symm.trans hlast)
    subst hoa'; subst hoz'
    rw [Gives.unique hbo hca hcz]

inductive NamedItemsOf (m : request.Message) (d : descriptor.Method) (b : descriptor.Binding)
    (container : Str) (aliases : alias.Aliases) (count : Std.Usize) :
    Std.Usize → List request.Item → List request.Item → Prop
  | done {i items} (stop : ¬ i < count) :
      NamedItemsOf m d b container aliases count i items items
  | step {i i1 items padded out addr it} (go : i < count)
      (inc : i1.val = i.val + 1)
      (haddr : ItemAddressOf m d b container i aliases addr)
      (res : Reserved items i (true, padded))
      (atSlot : padded.val[i.val]? = some it)
      (rest : NamedItemsOf m d b container aliases count i1
        (padded.val.set i.val { it with address := some addr.1, hidden := addr.2 }) out) :
      NamedItemsOf m d b container aliases count i items out

private theorem name_items_loop_runs (m : request.Message) (d : descriptor.Method)
    (b : descriptor.Binding) (container : Str) (aliases : alias.Aliases) (count : Std.Usize)
    (sound : Readable m) (hasReq : 0 < d.requirements.val.length)
    (countRoom : count.val < UScalarTy.Usize.size)
    (containerValid : Utf8Valid container.bytes.val)
    (containerRoom : container.bytes.val.length + 2 < UScalarTy.Usize.size)
    (pathOk : ∀ p, PathOf b p →
      Utf8Valid p.bytes.val ∧
      p.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax)
    (targets : PlanNames.Targets aliases)
    (wildRoom : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    ∀ (k : Nat) (items : alloc.vec.Vec request.Item) (i : Std.Usize),
      i.val ≤ count.val → count.val - i.val = k →
      ∃ n out, n ≤ k + 1 ∧
        Runs (fun (s : alloc.vec.Vec request.Item × Std.Usize) =>
          request.name_items_loop.body m d b container aliases count s.1 s.2) (items, i) n (.ok out) ∧
        NamedItemsOf m d b container aliases count i items.val out.val ∧
        (∀ out', NamedItemsOf m d b container aliases count i items.val out' → out' = out.val) := by
  intro k
  induction k with
  | zero =>
    intro items i hi hk
    have stop : ¬ i < count := by change ¬ i.val < count.val; omega
    refine ⟨1, items, Nat.le_refl _, .done (by simp [request.name_items_loop.body, stop]),
      .done stop, ?_⟩
    intro out' h
    cases h with
    | done _ => rfl
    | step go _ _ _ _ _ => exact (stop go).elim
  | succ k ih =>
    intro items i hi hk
    have go : i < count := by change i.val < count.val; omega
    have i1_room : i.val + 1 < UScalarTy.Usize.size := by omega
    let i1 : Std.Usize := ⟨i.val + 1, i1_room⟩
    have inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok i1 :=
      UScalar.add_of_lt i ⟨1, by decide⟩ i1_room
    have addrGives := item_address_exact m d b container i aliases sound hasReq
      containerValid containerRoom pathOk targets wildRoom
    have ⟨addr, _, haddr_run, addrEq, haddr_law⟩ := addrGives
    subst addrEq
    have haddr := (haddr_law addr).mpr rfl
    obtain ⟨⟨flag, padded⟩, _, hres_run, rfl, hres_law⟩ := reserve items i i1_room
    have hres := (hres_law (flag, padded)).mpr rfl
    have hflag : flag = true := hres.1
    subst hflag
    have hin : i.val < padded.val.length := Reserved.inside hres
    let it := padded.val[i.val]'hin
    have atI : padded.val[i.val]? = some it := List.getElem?_eq_getElem hin
    obtain ⟨⟨seen, put⟩, hidx, hfound, hback⟩ := Triple.total (Triple.vec_index_mut_spec padded i) hin
    have same : seen = it := Option.some.inj (hfound.symm.trans atI)
    subst seen
    let placed : request.Item := { it with address := some addr.1 }
    have hplaced_val : (put placed).val = padded.val.set i.val placed := hback _
    have hin1 : i.val < (put placed).val.length := by rw [hplaced_val, List.length_set]; exact hin
    obtain ⟨⟨seen, put1⟩, hidx1, hfound1, hback1⟩ := Triple.total (Triple.vec_index_mut_spec (put placed) i) hin1
    have same1 : seen = placed := by
      rw [hplaced_val, List.getElem?_set_self hin] at hfound1
      exact (Option.some.inj hfound1).symm
    subst seen
    let items1 := put1 { placed with hidden := addr.2 }
    have hitems1_val : items1.val = padded.val.set i.val { it with address := some addr.1, hidden := addr.2 } :=
      (hback1 _).trans (by rw [hplaced_val, List.set_set])
    have hname : request.name_item items i addr.1 addr.2 = .ok items1 := by
      unfold request.name_item
      simp only [hres_run, bind_ok, hidx]
      change (alloc.vec.Vec.index_mut _ (put placed) i >>= _) = _
      rw [hidx1]
      rfl
    have hbody : request.name_items_loop.body m d b container aliases count items i = .ok (.cont (items1, i1)) := by
      unfold request.name_items_loop.body
      simp only [ite_eq_left go, haddr_run, bind_ok, hname, inc]
    obtain ⟨n, out, hn, hrun, hnamed, huniq⟩ := ih items1 i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
    refine ⟨n + 1, out, Nat.succ_le_succ hn, .cont hbody hrun,
      .step go rfl haddr hres atI (hitems1_val ▸ hnamed), ?_⟩
    intro out' h'
    cases h' with
    | done stop => exact (stop go).elim
    | step _ inc' haddr' res' atSlot' rest' =>
      have hi1_eq : _ = i1 := UScalar.val_inj (inc'.trans rfl)
      cases hi1_eq
      cases Gives.unique addrGives haddr' haddr
      have hres_eq : (_, _) = (true, padded) := (hres_law _).mp res'
      cases Prod.mk.inj hres_eq |>.2
      cases Option.some.inj (atSlot'.symm.trans atI)
      rw [← hitems1_val] at rest'
      exact huniq out' rest'

def NameItemsOf (m : request.Message) (d : descriptor.Method) (b : descriptor.Binding)
    (container : Str) (aliases : alias.Aliases) (before after : List request.Item) : Prop :=
  ∃ count, PositionsFor m d container count ∧
    NamedItemsOf m d b container aliases count ⟨0, by decide⟩ before after

theorem name_items_exact (m : request.Message) (d : descriptor.Method)
    (b : descriptor.Binding) (container : Str) (items : alloc.vec.Vec request.Item)
    (aliases : alias.Aliases)
    (sound : Readable m) (hasReq : 0 < d.requirements.val.length)
    (containerValid : Utf8Valid container.bytes.val)
    (containerRoom : container.bytes.val.length + 2 < UScalarTy.Usize.size)
    (pathOk : ∀ p, PathOf b p →
      Utf8Valid p.bytes.val ∧
      p.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax)
    (targets : PlanNames.Targets aliases)
    (wildRoom : b.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    Gives Eq (request.name_items m d b container items aliases)
      (fun out => NameItemsOf m d b container aliases items.val out.val) := by
  unfold request.name_items NameItemsOf
  refine SchemaRules.bind_fact (positions_for m d sound container containerValid containerRoom) fun count hcount => ?_
  obtain ⟨n, out, hn, hrun, hnamed, huniq⟩ :=
    name_items_loop_runs m d b container aliases count sound hasReq count.bound
      containerValid containerRoom pathOk targets wildRoom count.val items ⟨0, by decide⟩ (Nat.zero_le _) (by simp)
  have budget : n ≤ LoopBound.steps (items, (⟨0, by decide⟩ : Std.Usize)) := by
    simp only [LoopBound.steps]; have := count.bound; omega
  have hcall : request.name_items_loop m d b container items aliases count ⟨0, by decide⟩ = .ok out :=
    hrun.iterate_eq budget
  exact ⟨out, out, hcall, rfl, fun z =>
    ⟨fun hz => Slice.val_inj ((huniq _ hz).trans (huniq _ hnamed).symm),
     fun eq => eq ▸ hnamed⟩⟩

private theorem list_sum_map_replicate_zero {n : Nat} :
    ((List.replicate n EmptyItem).map (fun it => it.checks.val.length)).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, EmptyItem]

private theorem list_sum_map_set_same (xs : List request.Item) (i : Nat) (it : request.Item)
    (addr : request.Address × Bool) (atSlot : xs[i]? = some it) :
    ((xs.set i { it with address := some addr.1, hidden := addr.2 }).map (fun x => x.checks.val.length)).sum =
      (xs.map (fun x => x.checks.val.length)).sum := by
  rw [List.map_set]
  have hsame : (xs.map (fun x => x.checks.val.length)).set i it.checks.val.length =
      xs.map (fun x => x.checks.val.length) :=
    same_slot (by rw [List.getElem?_map, atSlot]; rfl)
  exact congrArg List.sum hsame

theorem namedItemsOf_preserves {m d b container aliases count i before after}
    (h : NamedItemsOf m d b container aliases count i before after)
    (hcanon : ∀ it ∈ before, ∀ n, it.address = some (.Concrete n) → Canonical n)
    (hchecks : ∀ it ∈ before, ∀ c ∈ it.checks.val, Enforcement.CheckInput c)
    (hchosen : ∀ it ∈ before, it.chosen_id.bytes.val = []) :
    after.length = max before.length (if i.val < count.val then count.val else 0) ∧
    (∀ it ∈ after, ∀ n, it.address = some (.Concrete n) → Canonical n) ∧
    (∀ it ∈ after, ∀ c ∈ it.checks.val, Enforcement.CheckInput c) ∧
    (∀ it ∈ after, it.chosen_id.bytes.val = []) ∧
    (∀ K, (∀ it ∈ before, it.checks.val.length ≤ K) → ∀ it ∈ after, it.checks.val.length ≤ K) ∧
    (after.map (fun it => it.checks.val.length)).sum = (before.map (fun it => it.checks.val.length)).sum := by
  induction h with
  | @done i items stop =>
    have hno : ¬ i.val < count.val := stop
    rw [ite_eq_right hno]
    exact ⟨by omega, hcanon, hchecks, hchosen, fun _ hk => hk, rfl⟩
  | @step i i1 items padded out addr it go inc haddr res atSlot rest ih =>
    have hcanon1 : ∀ x ∈ padded.val, ∀ n, x.address = some (.Concrete n) → Canonical n := by
      intro x hx; rw [res.2] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hcanon x h1
      · rw [List.eq_of_mem_replicate h2]; intro _ e; cases e
    have hchecks1 : ∀ x ∈ padded.val, ∀ c ∈ x.checks.val, Enforcement.CheckInput c := by
      intro x hx; rw [res.2] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hchecks x h1
      · rw [List.eq_of_mem_replicate h2]; simp [EmptyItem]
    have hchosen1 : ∀ x ∈ padded.val, x.chosen_id.bytes.val = [] := by
      intro x hx; rw [res.2] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hchosen x h1
      · rw [List.eq_of_mem_replicate h2]; rfl
    have hit_mem : it ∈ padded.val := List.mem_of_getElem? atSlot
    have hreal : PlanAddress.Real addr.1 := itemAddressOf_real haddr
    have hmem_set : ∀ x ∈ padded.val.set i.val { it with address := some addr.1, hidden := addr.2 },
        x ∈ padded.val ∨ x = { it with address := some addr.1, hidden := addr.2 } := by
      intro x hx
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      by_cases ke : k = i.val
      · subst k
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atSlot).1] at hk
        exact .inr (Option.some.inj hk.symm)
      · rw [List.getElem?_set_ne (Ne.symm ke)] at hk
        exact .inl (List.mem_of_getElem? hk)
    have hsum1 : (padded.val.map (fun x => x.checks.val.length)).sum =
        (items.map (fun x => x.checks.val.length)).sum := by
      rw [res.2, List.map_append, List.sum_append, list_sum_map_replicate_zero, Nat.add_zero]
    have hsum2 : ((padded.val.set i.val { it with address := some addr.1, hidden := addr.2 }).map (fun x => x.checks.val.length)).sum =
        (padded.val.map (fun x => x.checks.val.length)).sum :=
      list_sum_map_set_same padded.val i.val it addr atSlot
    obtain ⟨hlen, hca, hch, hci, hmax, hsum⟩ := ih
      (fun x hx n e => (hmem_set x hx).elim (fun hm => hcanon1 x hm n e)
        (fun he => by
          subst he
          have at_ : addr.1 = .Concrete n := Option.some.inj e
          rw [at_] at hreal; exact hreal))
      (fun x hx => (hmem_set x hx).elim (hchecks1 x)
        (fun he => by subst he; exact hchecks1 it hit_mem))
      (fun x hx => (hmem_set x hx).elim (hchosen1 x)
        (fun he => by subst he; exact hchosen1 it hit_mem))
    refine ⟨?_, hca, hch, hci, ?_, hsum.trans (hsum2.trans hsum1)⟩
    · have goVal : i.val < count.val := go
      rw [hlen, List.length_set, res.2, List.length_append, List.length_replicate, ite_eq_left goVal]
      by_cases h1 : i1.val < count.val
      · rw [ite_eq_left h1]; omega
      · rw [ite_eq_right h1]; omega
    · intro K hK
      have hK1 : ∀ x ∈ padded.val, x.checks.val.length ≤ K := by
        intro x hx; rw [res.2] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hK x h1
        · rw [List.eq_of_mem_replicate h2]; simp [EmptyItem]
      have hK2 : ∀ x ∈ padded.val.set i.val { it with address := some addr.1, hidden := addr.2 }, x.checks.val.length ≤ K :=
        fun x hx => (hmem_set x hx).elim (hK1 x) (fun he => by subst he; exact hK1 it hit_mem)
      exact hmax K hK2

def BindItemAddressesOf (m : request.Message) (d : descriptor.Method)
    (aliases : alias.Aliases) (before after : List request.Item) : Prop :=
  match d.address with
  | none => after = before
  | some addr =>
    if addr.binding.per_item ∧ d.requirements.val ≠ [] then
      ∃ container, SchemaRules.ContainerName addr.binding container ∧
        NameItemsOf m d addr.binding container aliases before after
    else after = before

theorem bind_item_addresses_exact (m : request.Message) (d : descriptor.Method)
    (items : alloc.vec.Vec request.Item) (aliases : alias.Aliases)
    (sound : Readable m)
    (pathOk : ∀ addr p, d.address = some addr → PathOf addr.binding p →
      Utf8Valid p.bytes.val ∧
      p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
      p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax)
    (targets : PlanNames.Targets aliases)
    (wildRoom : ∀ addr, d.address = some addr → addr.binding.wildcard_variables.val.length + 256 < UScalarTy.Usize.size) :
    Gives Eq (request.bind_item_addresses m d items aliases)
      (fun out => BindItemAddressesOf m d aliases items.val out.val) := by
  unfold request.bind_item_addresses BindItemAddressesOf
  cases haddr : d.address with
  | none =>
    exact (ret rfl).same fun out => ⟨fun h => Slice.val_inj h, fun h => congrArg Slice.val h⟩
  | some addr =>
    cases hper : addr.binding.per_item with
    | false =>
      simp only [hper]
      exact (ret rfl).same fun out => ⟨fun h => Slice.val_inj h, fun h => congrArg Slice.val h⟩
    | true =>
      have hemp : alloc.vec.Vec.is_empty d.requirements = .ok (decide (d.requirements.val = [])) :=
        Enforcement.empty d.requirements
      by_cases hnil : d.requirements.val = []
      · simp only [hper, hemp, hnil, decide_true, ite_true]
        exact (ret rfl).same fun out => ⟨fun h => Slice.val_inj h, fun h => congrArg Slice.val h⟩
      · have hasReq : 0 < d.requirements.val.length := List.length_pos_iff.mpr hnil
        simp only [hper, hemp, ite_true, true_and, ne_eq, hnil, not_false_eq_true]
        obtain ⟨container, _, hcont_run, rfl, hcont_law⟩ := SchemaRules.binding_container addr.binding
        have hcont := (hcont_law container).mpr rfl
        have ⟨cValid, cRoom⟩ := containerName_input
          (fun p hp => ⟨(pathOk addr p haddr hp).1, (pathOk addr p haddr hp).2.1⟩) hcont
        have pathOkC : ∀ p, PathOf addr.binding p →
            Utf8Valid p.bytes.val ∧
            p.bytes.val.length + container.bytes.val.length + 2 < UScalarTy.Usize.size ∧
            p.bytes.val.length + p.bytes.val.length + 2 < UScalarTy.Usize.size ∧
            p.bytes.val.length ≤ Aeneas.Bounded.Capacity.isizeMax := by
          intro p hp
          have ⟨pv, ps, pl⟩ := pathOk addr p haddr hp
          have ht : SchemaRules.TargetPath addr.binding.target = some p := by
            rcases hp with e | e | e <;> simp [SchemaRules.TargetPath, e]
          exact ⟨pv, containerName_room ht ps hcont, ps, pl⟩
        have hni := name_items_exact m d addr.binding container items aliases sound hasReq
            cValid cRoom pathOkC targets (wildRoom addr haddr)
        have ⟨out, _, hout_run, outEq, hout_law⟩ := hni
        subst outEq
        have hout := (hout_law out).mpr rfl
        have hcall : (if decide False = true then Result.ok items
            else do
              let c ← addr.binding.container
              request.name_items m d addr.binding c items aliases) = .ok out := by
          change (do
              let c ← addr.binding.container
              request.name_items m d addr.binding c items aliases) = .ok out
          rw [hcont_run, bind_ok, hout_run]
        refine of_total ⟨out, hcall, container, hcont, hout⟩ ?_
        rintro a z ⟨ca, hca, ha⟩ ⟨cz, hcz, hz⟩
        have hca' : ca = container := Gives.unique (SchemaRules.binding_container addr.binding) hca hcont
        have hcz' : cz = container := Gives.unique (SchemaRules.binding_container addr.binding) hcz hcont
        subst hca'; subst hcz'
        exact Gives.unique hni ha hz

theorem bindItemAddressesOf_preserves {m d aliases before after}
    (h : BindItemAddressesOf m d aliases before after)
    (hcanon : ∀ it ∈ before, ∀ n, it.address = some (.Concrete n) → Canonical n)
    (hchecks : ∀ it ∈ before, ∀ c ∈ it.checks.val, Enforcement.CheckInput c)
    (hchosen : ∀ it ∈ before, it.chosen_id.bytes.val = []) :
    (∀ it ∈ after, ∀ n, it.address = some (.Concrete n) → Canonical n) ∧
    (∀ it ∈ after, ∀ c ∈ it.checks.val, Enforcement.CheckInput c) ∧
    (∀ it ∈ after, it.chosen_id.bytes.val = []) ∧
    (∀ K, (∀ it ∈ before, it.checks.val.length ≤ K) → ∀ it ∈ after, it.checks.val.length ≤ K) ∧
    (after.map (fun it => it.checks.val.length)).sum = (before.map (fun it => it.checks.val.length)).sum := by
  unfold BindItemAddressesOf at h
  cases hd : d.address with
  | none => rw [hd] at h; subst h; exact ⟨hcanon, hchecks, hchosen, fun _ hk => hk, rfl⟩
  | some addr =>
    simp only [hd] at h
    by_cases hc : addr.binding.per_item = true ∧ d.requirements.val ≠ []
    · rw [ite_eq_left hc] at h
      obtain ⟨_, _, _, _, hnamed⟩ := h
      exact (namedItemsOf_preserves hnamed hcanon hchecks hchosen).2
    · rw [ite_eq_right hc] at h
      subst h; exact ⟨hcanon, hchecks, hchosen, fun _ hk => hk, rfl⟩

/-! ## 6. Hoisted-field conflict checking -/

def SameValue (left right : request.Value) : Prop :=
  match left, right with
  | .Bytes a, .Bytes b => a.val = b.val
  | .Word a, .Word b => a = b
  | .Message _, .Message _ => True
  | _, _ => False

theorem same_value_exact (left right : request.Value) :
    Gives Eq (request.same_value left right) (fun b => b = true ↔ SameValue left right) := by
  unfold request.same_value SameValue
  cases left <;> cases right
  · exact bool_gives (equalBytes _ _) decide_eq_true_iff
  · exact bool_gives rfl (by simp)
  · exact bool_gives rfl (by simp)
  · exact bool_gives rfl (by simp)
  · exact bool_gives rfl decide_eq_true_iff
  · exact bool_gives rfl (by simp)
  · exact bool_gives rfl (by simp)
  · exact bool_gives rfl (by simp)
  · exact bool_gives rfl (by simp)

inductive SameValues : List request.Value → List request.Value → Prop
  | nil : SameValues [] []
  | cons {x y xs ys} : SameValue x y → SameValues xs ys → SameValues (x :: xs) (y :: ys)

theorem SameValues.length_eq {xs ys} (h : SameValues xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem same_values_loop_runs (left right : Slice request.Value)
    (hlen : left.val.length = right.val.length) :
    ∀ (k : Nat) (i : Std.Usize), i.val ≤ left.val.length → left.val.length - i.val = k →
      ∃ n b, n ≤ k + 1 ∧
        Runs (request.same_values_loop.body left right) i n (.ok b) ∧
        (b = true ↔ SameValues (left.val.drop i.val) (right.val.drop i.val)) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have not_lt : ¬ i < left.len := by change ¬ i.val < left.len.val; rw [left.len_val]; omega
    refine ⟨1, true, Nat.le_refl _, .done (by simp [request.same_values_loop.body, not_lt]), ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    exact ⟨fun _ => .nil, fun _ => rfl⟩
  | succ k ih =>
    intro i hi hk
    have ltL : i.val < left.val.length := by omega
    have ltR : i.val < right.val.length := by omega
    have i_lt : i < left.len := by change i.val < left.len.val; rw [left.len_val]; exact ltL
    let v := left.val[i.val]'ltL
    let v1 := right.val[i.val]'ltR
    obtain ⟨b, _, hrun_sv, rfl, hsv_law⟩ := same_value_exact v v1
    have hsv := (hsv_law b).mpr rfl
    have idxL : Slice.index_usize left i = .ok v := Slice.index_usize_of_lt left i ltL
    have idxR : Slice.index_usize right i = .ok v1 := Slice.index_usize_of_lt right i ltR
    rw [List.drop_eq_getElem_cons ltL, List.drop_eq_getElem_cons ltR]
    cases b with
    | false =>
      have hstep : request.same_values_loop.body left right i = .ok (.done false) := by
        simp only [request.same_values_loop.body, ite_eq_left i_lt, idxL, bind_ok, idxR,
          hrun_sv, Bool.false_eq_true, ite_false]
      refine ⟨1, false, by simp, .done hstep, ?_⟩
      constructor
      · intro h; cases h
      · intro h; cases h with | cons h1 _ => exact absurd (hsv.mpr h1) Bool.false_ne_true
    | true =>
      have i1_room : i.val + 1 < UScalarTy.Usize.size := by have := left.bound; omega
      have inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨i.val + 1, i1_room⟩ :=
        UScalar.add_of_lt i ⟨1, by decide⟩ i1_room
      have hstep : request.same_values_loop.body left right i = .ok (.cont ⟨i.val + 1, i1_room⟩) := by
        simp only [request.same_values_loop.body, ite_eq_left i_lt, idxL, bind_ok, idxR,
          hrun_sv, ite_true, inc]
      obtain ⟨n, b', hn, hrun, hiff⟩ := ih ⟨i.val + 1, i1_room⟩
        (by change i.val + 1 ≤ _; omega) (by change left.val.length - (i.val + 1) = k; omega)
      refine ⟨n + 1, b', Nat.succ_le_succ hn, .cont hstep hrun, hiff.trans ?_⟩
      exact ⟨fun h => .cons (hsv.mp rfl) h, fun h => by cases h with | cons _ ht => exact ht⟩

theorem same_values_exact (left right : Slice request.Value) :
    Gives Eq (request.same_values left right)
      (fun b => b = true ↔ SameValues left.val right.val) := by
  unfold request.same_values
  by_cases hlen : left.val.length = right.val.length
  · have leq : left.len = right.len := UScalar.val_inj (by rw [left.len_val, right.len_val, hlen])
    obtain ⟨n, b, hn, hrun, hiff⟩ :=
      same_values_loop_runs left right hlen left.val.length ⟨0, by decide⟩ (Nat.zero_le _) (by simp)
    have budget : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      simp only [LoopBound.steps]; have := left.bound; omega
    have hcall : request.same_values_loop left right ⟨0, by decide⟩ = .ok b := hrun.iterate_eq budget
    refine bool_gives ?_ (by simpa using hiff)
    simp only [leq, bne_self_eq_false, Bool.false_eq_true, ite_false, hcall]
  · have lne : left.len ≠ right.len := fun e => hlen (by have := congrArg UScalar.val e; rwa [left.len_val, right.len_val] at this)
    have hne : (left.len != right.len) = true := bne_iff_ne.mpr lne
    refine bool_gives (b := false) (by dsimp only; rw [hne]; rfl) ?_
    constructor
    · intro h; cases h
    · intro h; exact absurd h.length_eq hlen

private theorem all_texts_in_loop_runs (left right : Slice Str) :
    ∀ (k : Nat) (i : Std.Usize), i.val ≤ left.val.length → left.val.length - i.val = k →
      ∃ n b, n ≤ k + 1 ∧
        Runs (request.all_texts_in_loop.body left right) i n (.ok b) ∧
        (b = true ↔ ∀ s ∈ left.val.drop i.val, s ∈ right.val) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have not_lt : ¬ i < left.len := by change ¬ i.val < left.len.val; rw [left.len_val]; omega
    refine ⟨1, true, Nat.le_refl _, .done (by simp [request.all_texts_in_loop.body, not_lt]), ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    intro i hi hk
    have lt : i.val < left.val.length := by omega
    have i_lt : i < left.len := by change i.val < left.len.val; rw [left.len_val]; exact lt
    let s := left.val[i.val]'lt
    have idx : Slice.index_usize left i = .ok s := Slice.index_usize_of_lt left i lt
    have hcont := containsString right s
    rw [List.drop_eq_getElem_cons lt]
    by_cases hm : s ∈ right.val
    · have i1_room : i.val + 1 < UScalarTy.Usize.size := by have := left.bound; omega
      have inc : (i + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok ⟨i.val + 1, i1_room⟩ :=
        UScalar.add_of_lt i ⟨1, by decide⟩ i1_room
      have hstep : request.all_texts_in_loop.body left right i = .ok (.cont ⟨i.val + 1, i1_room⟩) := by
        simp only [request.all_texts_in_loop.body, ite_eq_left i_lt, idx, bind_ok, hcont,
          decide_eq_true hm, ite_true, inc]
      obtain ⟨n, b, hn, hrun, hiff⟩ := ih ⟨i.val + 1, i1_room⟩
        (by change i.val + 1 ≤ _; omega) (by change left.val.length - (i.val + 1) = k; omega)
      refine ⟨n + 1, b, Nat.succ_le_succ hn, .cont hstep hrun, hiff.trans ?_⟩
      exact ⟨fun h x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hm) (h x),
        fun h x hx => h x (List.mem_cons_of_mem _ hx)⟩
    · have hstep : request.all_texts_in_loop.body left right i = .ok (.done false) := by
        simp only [request.all_texts_in_loop.body, ite_eq_left i_lt, idx, bind_ok, hcont,
          decide_eq_false hm, Bool.false_eq_true, ite_false]
      refine ⟨1, false, by simp, .done hstep, ?_⟩
      constructor
      · intro h; cases h
      · intro h; exact absurd (h s List.mem_cons_self) hm

theorem all_texts_in_exact (left right : Slice Str) :
    Gives Eq (request.all_texts_in left right)
      (fun b => b = true ↔ ∀ s ∈ left.val, s ∈ right.val) := by
  obtain ⟨n, b, hn, hrun, hiff⟩ :=
    all_texts_in_loop_runs left right left.val.length ⟨0, by decide⟩ (Nat.zero_le _) (by simp)
  have budget : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    simp only [LoopBound.steps]; have := left.bound; omega
  exact bool_gives (hrun.iterate_eq budget) (by simpa using hiff)

def MasksAgree (left right : List Str) : Prop :=
  (∀ s ∈ left, s ∈ right) ∧ (∀ s ∈ right, s ∈ left)

theorem masks_agree_exact (left right : Slice Str) :
    Gives Eq (request.masks_agree left right)
      (fun b => b = true ↔ MasksAgree left.val right.val) := by
  obtain ⟨b1, _, h1_run, rfl, h1_law⟩ := all_texts_in_exact left right
  have h1 := (h1_law b1).mpr rfl
  cases b1 with
  | false =>
    refine bool_gives (b := false) (by unfold request.masks_agree; rw [h1_run, bind_ok]; rfl) ?_
    constructor
    · intro h; cases h
    · intro h; exact absurd (h1.mpr h.1) Bool.false_ne_true
  | true =>
    obtain ⟨b2, _, h2_run, rfl, h2_law⟩ := all_texts_in_exact right left
    have h2 := (h2_law b2).mpr rfl
    refine bool_gives (b := b2) (by unfold request.masks_agree; rw [h1_run, bind_ok]; simpa only [ite_true] using h2_run) ?_
    exact h2.trans ⟨fun h => ⟨h1.mp rfl, h⟩, fun h => h.2⟩

def HoistedValuesAgree (m : request.Message) (top own : request.Field) : Prop :=
  ∃ o o1, MaskFromFieldOf m top o ∧ MaskFromFieldOf m own o1 ∧
    match o, o1 with
    | some left, some right => MasksAgree left.val right.val
    | _, _ => SameValues top.values.val own.values.val

theorem hoisted_values_agree_exact (m : request.Message) (top own : request.Field)
    (sound : Sound m) (htop : Held m top) (hown : Held m own) :
    Gives Eq (request.hoisted_values_agree m top own)
      (fun b => b = true ↔ HoistedValuesAgree m top own) := by
  obtain ⟨o, _, ho_run, rfl, ho_law⟩ := mask_from_field_exact m top sound htop
  have ho := (ho_law o).mpr rfl
  obtain ⟨o1, _, ho1_run, rfl, ho1_law⟩ := mask_from_field_exact m own sound hown
  have ho1 := (ho1_law o1).mpr rfl
  have same_case (hcase : match o, o1 with | some _, some _ => False | _, _ => True) :
      Gives Eq (request.hoisted_values_agree m top own)
        (fun b => b = true ↔ HoistedValuesAgree m top own) := by
    obtain ⟨bs, _, hbs_run, rfl, hbs_law⟩ := same_values_exact top.values.deref own.values.deref
    have hbs := (hbs_law bs).mpr rfl
    have hcall : request.hoisted_values_agree m top own = .ok bs := by
      unfold request.hoisted_values_agree
      rw [ho_run, bind_ok, ho1_run, bind_ok]
      cases o <;> cases o1 <;> first | exact hbs_run | exact hcase.elim
    refine bool_gives hcall (hbs.trans ?_)
    constructor
    · intro h
      refine ⟨o, o1, ho, ho1, ?_⟩
      cases o <;> cases o1 <;> first | exact h | exact hcase.elim
    · rintro ⟨a, b, ha, hb, h⟩
      cases MaskFromFieldOf.unique ho ha
      cases MaskFromFieldOf.unique ho1 hb
      cases o <;> cases o1 <;> first | exact h | exact hcase.elim
  cases o with
  | none => exact same_case trivial
  | some left =>
    cases o1 with
    | none => exact same_case trivial
    | some right =>
      obtain ⟨bm, _, hbm_run, rfl, hbm_law⟩ := masks_agree_exact left.deref right.deref
      have hbm := (hbm_law bm).mpr rfl
      have hcall : request.hoisted_values_agree m top own = .ok bm := by
        unfold request.hoisted_values_agree
        simp only [ho_run, bind_ok, ho1_run, hbm_run]
      refine bool_gives hcall (hbm.trans ?_)
      constructor
      · intro h; exact ⟨some left, some right, ho, ho1, h⟩
      · rintro ⟨a, b, ha, hb, h⟩
        cases MaskFromFieldOf.unique ho ha
        cases MaskFromFieldOf.unique ho1 hb
        exact h

def FieldHoistedConflict (m : request.Message) (row : Std.Usize) (name : Str) : Prop :=
  ∃ top own,
    m.rows.val[0]?.bind (fun r => named r name.bytes.val) = some top ∧
    m.rows.val[row.val]?.bind (fun r => named r name.bytes.val) = some own ∧
    top.populated = true ∧ own.populated = true ∧
    ¬ HoistedValuesAgree m top own

private theorem hoisted_conflict_loop_runs (m : request.Message) (row : Std.Usize)
    (sound : Sound m) (hunder : Under m row) :
    ∀ (xs : List Str),
      ∃ n b, n ≤ xs.length + 1 ∧
        Runs (fun it => request.hoisted_conflict_loop.body m row it) ⟨xs⟩ n (.ok b) ∧
        (b = true ↔ ∃ name ∈ xs, FieldHoistedConflict m row name) := by
  have rootLt : 0 < m.rows.val.length := sound.tree.root
  let rootRow := m.rows.val[0]'rootLt
  have atRoot : m.rows.val[(⟨0, by decide⟩ : Std.Usize).val]? = some rootRow :=
    List.getElem?_eq_getElem rootLt
  have rowLt : row.val < m.rows.val.length := hunder.inside sound
  let itemRow := m.rows.val[row.val]'rowLt
  have atRow : m.rows.val[row.val]? = some itemRow := List.getElem?_eq_getElem rowLt
  intro xs
  induction xs with
  | nil => exact ⟨1, false, Nat.le_refl _, .done rfl, by simp⟩
  | cons nm rest ih =>
    obtain ⟨o1, hf1_run, hf1_spec⟩ := Triple.total (field_spec rootRow nm.bytes) trivial
    subst o1
    have cont_case (hno : ¬ FieldHoistedConflict m row nm)
        (hstep : request.hoisted_conflict_loop.body m row ⟨nm :: rest⟩ = .ok (.cont ⟨rest⟩)) :
        ∃ n b, n ≤ (nm :: rest).length + 1 ∧
          Runs (fun it => request.hoisted_conflict_loop.body m row it) ⟨nm :: rest⟩ n (.ok b) ∧
          (b = true ↔ ∃ name ∈ nm :: rest, FieldHoistedConflict m row name) := by
      obtain ⟨n, b, hn, hrun, hiff⟩ := ih
      refine ⟨n + 1, b, Nat.succ_le_succ hn, .cont hstep hrun, hiff.trans ?_⟩
      constructor
      · rintro ⟨x, hx, hxc⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hxc⟩
      · rintro ⟨x, hx, hxc⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (hno hxc).elim
        · exact ⟨x, hx, hxc⟩
    cases hf1 : named rootRow nm.bytes.val with
    | none =>
      refine cont_case (by simp [FieldHoistedConflict, show m.rows.val[0]? = some rootRow from atRoot, hf1]) ?_
      simp only [request.hoisted_conflict_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
        bind_ok, SchemaRules.index_known atRoot,
        show alloc.string.String.as_bytes nm = .ok nm.bytes from rfl, hf1_run, hf1]
    | some top =>
      obtain ⟨o2, hf2_run, hf2_spec⟩ := Triple.total (field_spec itemRow nm.bytes) trivial
      subst o2
      cases hf2 : named itemRow nm.bytes.val with
      | none =>
        refine cont_case (by simp [FieldHoistedConflict, atRow, hf2]) ?_
        simp only [request.hoisted_conflict_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
          bind_ok, SchemaRules.index_known atRoot, SchemaRules.index_known atRow,
          show alloc.string.String.as_bytes nm = .ok nm.bytes from rfl, hf1_run, hf1, hf2_run, hf2]
      | some own =>
        cases hpt : top.populated with
        | false =>
          refine cont_case ?_ ?_
          · rintro ⟨t', o', ht', ho', hpop, _, _⟩
            simp only [show m.rows.val[0]? = some rootRow from atRoot, Option.bind_some, hf1,
              Option.some.injEq] at ht'
            subst ht'; simp [hpt] at hpop
          · simp only [request.hoisted_conflict_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
              bind_ok, SchemaRules.index_known atRoot, SchemaRules.index_known atRow,
              show alloc.string.String.as_bytes nm = .ok nm.bytes from rfl, hf1_run, hf1, hf2_run, hf2,
              hpt, Bool.false_eq_true, ite_false]
        | true =>
          cases hpo : own.populated with
          | false =>
            refine cont_case ?_ ?_
            · rintro ⟨t', o', ht', ho', _, hpop, _⟩
              simp only [atRow, Option.bind_some, hf2, Option.some.injEq] at ho'
              subst ho'; simp [hpo] at hpop
            · simp only [request.hoisted_conflict_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
                bind_ok, SchemaRules.index_known atRoot, SchemaRules.index_known atRow,
                show alloc.string.String.as_bytes nm = .ok nm.bytes from rfl, hf1_run, hf1, hf2_run, hf2,
                hpt, ite_true, hpo, Bool.false_eq_true, ite_false]
          | true =>
            have heldTop : Held m top := sound.get_root atRoot hf1
            have heldOwn : Held m own := sound.get atRow hf2 hunder
            obtain ⟨ba, _, hba_run, rfl, hba_law⟩ := hoisted_values_agree_exact m top own sound heldTop heldOwn
            have hba := (hba_law ba).mpr rfl
            cases ba with
            | true =>
              refine cont_case ?_ ?_
              · rintro ⟨t', o', ht', ho', _, _, hneg⟩
                simp only [show m.rows.val[0]? = some rootRow from atRoot, Option.bind_some, hf1,
                  Option.some.injEq] at ht'
                simp only [atRow, Option.bind_some, hf2, Option.some.injEq] at ho'
                subst ht'; subst ho'
                exact hneg (hba.mp rfl)
              · simp only [request.hoisted_conflict_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
                  bind_ok, SchemaRules.index_known atRoot, SchemaRules.index_known atRow,
                  show alloc.string.String.as_bytes nm = .ok nm.bytes from rfl, hf1_run, hf1, hf2_run, hf2,
                  hpt, ite_true, hpo, hba_run]
            | false =>
              have hstep : request.hoisted_conflict_loop.body m row ⟨nm :: rest⟩ = .ok (.done true) := by
                simp only [request.hoisted_conflict_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
                  bind_ok, SchemaRules.index_known atRoot, SchemaRules.index_known atRow,
                  show alloc.string.String.as_bytes nm = .ok nm.bytes from rfl, hf1_run, hf1, hf2_run, hf2,
                  hpt, ite_true, hpo, hba_run, Bool.false_eq_true, ite_false]
              refine ⟨1, true, by simp, .done hstep, ?_⟩
              exact ⟨fun _ => ⟨nm, List.mem_cons_self, top, own,
                by simp [show m.rows.val[0]? = some rootRow from atRoot, hf1],
                by simp [atRow, hf2], hpt, hpo, mt hba.mpr Bool.false_ne_true⟩, fun _ => rfl⟩

def HoistedConflict (m : request.Message) (batch : descriptor.Batch) (index : Std.Usize) : Prop :=
  ∃ row, ItemAt m batch.items index (some row) ∧
    ∃ name ∈ batch.hoisted.val, FieldHoistedConflict m row name

theorem hoisted_conflict_exact (m : request.Message) (batch : descriptor.Batch) (index : Std.Usize)
    (sound : Sound m)
    (batchValid : Utf8Valid batch.items.bytes.val)
    (batchRoom : batch.items.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.hoisted_conflict m batch index)
      (fun b => b = true ↔ HoistedConflict m batch index) := by
  obtain ⟨ro, _, hro_run, rfl, hro_law⟩ := Binder.item_at m sound.tree batch.items index batchValid batchRoom
  have hro := (hro_law ro).mpr rfl
  cases ro with
  | none =>
    refine bool_gives (b := false) (by unfold request.hoisted_conflict; rw [hro_run, bind_ok]) ?_
    constructor
    · intro h; cases h
    · rintro ⟨row, hrow, _⟩
      obtain ⟨sa, ⟨la, hla, ca⟩, ea⟩ := hro
      obtain ⟨sb, ⟨lb, hlb, cb⟩, eb⟩ := hrow
      cases labels_unique hla hlb
      cases ca.unique cb
      exact absurd (ea.trans eb.symm) (by simp)
  | some row =>
    have hunder : Under m row := ItemAt.under hro
    obtain ⟨n, b, hn, hrun, hiff⟩ := hoisted_conflict_loop_runs m row sound hunder batch.hoisted.val
    have budget : n ≤ LoopBound.steps (⟨batch.hoisted.val⟩ : core.slice.iter.Iter Str) := by
      simp only [LoopBound.steps]; exact hn
    have hcall : request.hoisted_conflict m batch index = .ok b := by
      unfold request.hoisted_conflict request.hoisted_conflict_loop
      simp only [hro_run, bind_ok, alloc.vec.Vec.deref_eq,
        show core.slice.Slice.iter batch.hoisted = .ok ⟨batch.hoisted.val⟩ from rfl]
      exact hrun.iterate_eq budget
    refine bool_gives hcall (hiff.trans ?_)
    constructor
    · intro h; exact ⟨row, hro, h⟩
    · rintro ⟨row', hrow', h⟩
      obtain ⟨sa, ⟨la, hla, ca⟩, ea⟩ := hro
      obtain ⟨sb, ⟨lb, hlb, cb⟩, eb⟩ := hrow'
      cases labels_unique hla hlb
      cases ca.unique cb
      cases Option.some.inj (ea.trans eb.symm)
      exact h

/-! ## Axiom checks -/

#print axioms item_rows_for_path_exact
#print axioms condition_true_exact
#print axioms condition_active_exact
#print axioms requirement_active_exact
#print axioms bind_item_checks_exact
#print axioms itemChecksOf_preserves
#print axioms collect_requirement_exact
#print axioms collectRequirementOf_preserves
#print axioms item_address_exact
#print axioms name_items_exact
#print axioms bind_item_addresses_exact
#print axioms bindItemAddressesOf_preserves
#print axioms same_value_exact
#print axioms same_values_exact
#print axioms all_texts_in_exact
#print axioms masks_agree_exact
#print axioms hoisted_values_agree_exact
#print axioms hoisted_conflict_exact

end AuthzProof.Binder
