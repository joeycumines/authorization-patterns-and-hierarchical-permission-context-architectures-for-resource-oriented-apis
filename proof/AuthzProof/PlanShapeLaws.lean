module
public import AuthzProof.RequestShape
public import AuthzProof.RequestInnerLaws

/-! Structural bounds for a successfully bound Plan. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open AuthzProof
open AuthzProof.RequestTotalLaws
open AuthzProof.RequestInnerLaws
open AuthzProof.RequestShape
open AuthzProof.ServerCapacity
open AuthzProof.Diagnostic

namespace AuthzProof.PlanShapeLaws

set_option maxHeartbeats 3000000

def OperationGood (op : alloc.vec.Vec request.Check) : Prop :=
  ∀ c ∈ op.val, CheckBound c

def ItemGood (item : request.Item) : Prop :=
  ∀ c ∈ item.checks.val, CheckBound c

def ItemsGood (items : alloc.vec.Vec request.Item) : Prop :=
  ∀ item ∈ items.val, ItemGood item

def PermListKeysBound (permissions : List descriptor.Permission) : Prop :=
  ∀ p ∈ permissions, p.key.val.length ≤ flowBound

def FieldsGuardKeysBound (fields : Slice guards.Field) : Prop :=
  ∀ f ∈ fields.val, ∀ p, f.guard = some p → p.key.val.length ≤ flowBound

structure MethodShape (method : descriptor.Method) : Prop where
  bound : ServerCapacity.MethodBound method
  room : ServerCapacity.MethodRoom method

private abbrev ItemLoopState := alloc.vec.Vec request.Item × alloc.vec.Vec (Option request.Address) × Std.Usize
private abbrev ItemLoopValue := alloc.vec.Vec request.Item × alloc.vec.Vec (Option request.Address)

/-- Generic success-preserving postcondition for a `loop` computation. -/
theorem runs_ok_post {α β : Type} (body : α → Result (ControlFlow α β))
    (Inv : α → Prop) (Post : α → β → Prop)
    (hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y)
    (hcont : ∀ x y, Inv x → body x = .ok (ControlFlow.cont y) → Inv y) :
    ∀ (n : Nat) (s : α) (y : β), Runs body s n (.ok y) → Inv s →
      ∃ z, Inv z ∧ body z = .ok (.done y) ∧ Post z y
  | 0, s, y, run, _ => nomatch run
  | n + 1, s, y, run, hs => by
    cases run with
    | done hbody => exact ⟨s, hs, hbody, hdone s y hs hbody⟩
    | cont hbody rest =>
      rename_i x'
      exact runs_ok_post body Inv Post hdone hcont n x' y rest
        (hcont s x' hs hbody)

theorem loop_ok_post {α β : Type} [LoopBound α]
    (body : α → Result (ControlFlow α β))
    (Inv : α → Prop) (Post : α → β → Prop)
    (hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y)
    (hcont : ∀ x y, Inv x → body x = .ok (ControlFlow.cont y) → Inv y)
    {x y} (hloop : loop body x = .ok y) (hx : Inv x) :
    ∃ z, Inv z ∧ body z = .ok (.done y) ∧ Post z y := by
  have hiter : iterate body (LoopBound.steps x) x = .ok y := by
    simpa [loop] using hloop
  obtain ⟨n, hn, run⟩ := iterate_sound (r := .ok y) hiter (by simp)
  exact runs_ok_post body Inv Post hdone hcont n x y run hx

theorem bind_ok_decomp {α β : Type} {r : Result α} {k : α → Result β} {v : β}
    (h : Aeneas.Bounded.bind r k = .ok v) : ∃ x, r = .ok x ∧ k x = .ok v := by
  cases r with
  | ok x => exact ⟨x, rfl, h⟩
  | fail e => simp [Aeneas.Bounded.bind] at h
  | exhausted => simp [Aeneas.Bounded.bind] at h

theorem mem_list_set {α : Type} {l : List α} {i : Nat} {x y : α}
    (h : y ∈ l.set i x) : y = x ∨ y ∈ l := by
  rw [List.mem_iff_getElem] at h
  obtain ⟨j, hj, hget⟩ := h
  rw [List.length_set] at hj
  rw [List.getElem_set (by rw [List.length_set]; exact hj)] at hget
  by_cases hij : i = j
  · rw [show (if i = j then x else l[j]) = x from by simp [hij]] at hget
    exact .inl hget.symm
  · rw [show (if i = j then x else l[j]) = l[j] from by simp [hij]] at hget
    exact .inr (List.mem_iff_getElem.mpr ⟨j, hj, hget⟩)

theorem itemsGood_set (items : alloc.vec.Vec request.Item)
    (index : Std.Usize) (item : request.Item) (hgood : ItemsGood items)
    (hitem : ItemGood item) :
    ItemsGood (Slice.set items index item) := by
  intro it hit
  change it ∈ items.val.set index.val item at hit
  rcases mem_list_set hit with rfl | hold
  · exact hitem
  · exact hgood it hold

theorem itemsGood_push (items : alloc.vec.Vec request.Item) (item : request.Item)
    (out : alloc.vec.Vec request.Item) (hgood : ItemsGood items) (hitem : ItemGood item)
    (hpush : alloc.vec.Vec.push items item = .ok out) :
    ItemsGood out := by
  rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
  intro it hit
  rw [hpush] at hit
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hit
  rcases hit with hit | rfl
  · exact hgood it hit
  · exact hitem

theorem operationGood_push (op : alloc.vec.Vec request.Check) (check : request.Check)
    (out : alloc.vec.Vec request.Check) (hgood : OperationGood op) (hcheck : CheckBound check)
    (hpush : alloc.vec.Vec.push op check = .ok out) :
    OperationGood out := by
  rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
  intro c hc
  rw [hpush] at hc
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with hc | rfl
  · exact hgood c hc
  · exact hcheck

theorem check_push_good (old : alloc.vec.Vec request.Check) (check : request.Check)
    (out : alloc.vec.Vec request.Check) (hgood : OperationGood old)
    (hcheck : CheckBound check)
    (hpush : alloc.vec.Vec.push old check = .ok out) :
    CheckBound check ∧ OperationGood out ∧ out.val.length = old.val.length + 1 := by
  have hg := operationGood_push old check out hgood hcheck hpush
  rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
  refine ⟨hcheck, hg, ?_⟩
  rw [hpush]
  simp

theorem checkBound_of_collect_permission
    (message : request.Message) (binding : descriptor.Binding)
    (permission : descriptor.Permission) (aliases : Slice alias.Alias)
    (B : Nat) (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hkey : permission.key.val.length ≤ flowBound)
    {check : request.Check}
    (h : request.collect_permission message binding permission aliases = .ok check) :
    CheckBound check := by
  have hb := collect_permission_check_bound message binding permission aliases B hmsg h
  unfold CheckBound
  refine ⟨?_, ?_⟩
  · have hs : check.supplied.val.length ≤ B := hb.2
    omega
  · rw [hb.1]
    exact hkey

theorem checkBound_of_bind_one
    (message : request.Message) (binding : descriptor.Binding)
    (permission : descriptor.Permission) (supplied : name.Text)
    (aliases : Slice alias.Alias) (hB : supplied.val.length ≤ flowBound)
    (hkey : permission.key.val.length ≤ flowBound)
    {check : request.Check}
    (h : request.bind_one message binding permission supplied aliases = .ok check) :
    CheckBound check := by
  have hp := bind_one_props message binding permission supplied aliases check h
  unfold CheckBound
  rw [hp.1, hp.2]
  exact ⟨hB, hkey⟩


-- ---------------------------------------------------------------------------
-- Basic vector/update and check-preservation helpers

theorem vec_index_mem {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    x ∈ v.val := by
  rcases Slice.index_usize_eq_ok_iff.mp h with ⟨hlt, hx⟩
  rw [← hx]
  exact List.getElem_mem hlt

theorem vec_index_mut_back {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = .ok (x, back)) :
    ∃ hlt : i.val < v.val.length, x = v.val[i.val]'hlt ∧
      ∀ y, (back y).val = v.val.set i.val y := by
  have h' : Slice.index_mut_usize v i = .ok (x, back) := h
  rcases Slice.index_mut_usize_eq_ok_iff.mp h' with ⟨hlt, hx, hback⟩
  refine ⟨hlt, hx.symm, fun y => ?_⟩
  rw [hback]
  simp [Slice.set]

theorem itemsGood_back (items : alloc.vec.Vec request.Item) (index : Std.Usize)
    (back : request.Item → alloc.vec.Vec request.Item) (item : request.Item)
    (hgood : ItemsGood items) (hitem : ItemGood item)
    (hback : ∀ y, (back y).val = items.val.set index.val y) :
    ItemsGood (back item) := by
  intro it hit
  rw [hback] at hit
  rcases mem_list_set hit with rfl | hold
  · exact hitem
  · exact hgood it hold

theorem itemGood_address_update (items : alloc.vec.Vec request.Item) (index : Std.Usize)
    (back : request.Item → alloc.vec.Vec request.Item) (item : request.Item)
    (addr : request.Address)
    (hgood : ItemsGood items) (hitem : ItemGood item)
    (hback : ∀ y, (back y).val = items.val.set index.val y) :
    ItemsGood (back { item with address := addr }) := by
  apply itemsGood_back items index back { item with address := addr } hgood _ hback
  intro c hc
  exact hitem c hc

theorem itemGood_push_checks (item : request.Item) (check : request.Check)
    (outChecks : alloc.vec.Vec request.Check) (hgood : ItemGood item)
    (hcheck : CheckBound check)
    (hpush : alloc.vec.Vec.push item.checks check = .ok outChecks) :
    ItemGood { item with checks := outChecks } := by
  intro c hc
  change c ∈ outChecks.val at hc
  rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
  rw [hpush] at hc
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with hc | rfl
  · exact hgood c hc
  · exact hcheck

private theorem str_ofBytes_nil_val :
    (Str.ofBytes []).bytes.val = [] := by
  simp [Str.ofBytes]

private theorem text_from_empty_bound' (B : Nat) {text : name.Text}
    (h : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []) = .ok text) :
    text.val.length ≤ B := by
  rw [AuthzProof.textFrom] at h
  injection h with hEq
  rw [← hEq, str_ofBytes_nil_val]
  simp

private theorem row_string_or_empty_from_bound
    (message : request.Message) (row : Std.Usize) (path : name.Text)
    (B : Nat) (hmsg : MessageBytesBound B message) {empty : name.Text}
    (hempty : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []) = .ok empty)
    {text : name.Text}
    (h : (do
      let r ← request.row_string message row path
      match r with
      | core.result.Result.Ok value => Result.ok value
      | core.result.Result.Err _ => Result.ok empty) = .ok text) :
    text.val.length ≤ B := by
  obtain ⟨r, hr, h1⟩ := bind_ok_decomp h
  cases r with
  | Ok value =>
    injection h1 with hv
    subst hv
    exact row_string_bound message row path B hmsg hr
  | Err e =>
    injection h1 with hv
    subst hv
    exact text_from_empty_bound' B hempty

private theorem writer_item_row_bound
    (message : request.Message) (container path : name.Text) (index : Std.Usize)
    (B : Nat) (hmsg : MessageBytesBound B message) {empty : name.Text}
    (hempty : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []) = .ok empty)
    {text : name.Text}
    (h : (do
      let o ← request.item_row message container index
      match o with
      | none => Result.ok empty
      | some row =>
        do
        let item_path ← request.item_field path container
        let r ← request.row_string message row item_path
        match r with
        | core.result.Result.Ok value => Result.ok value
        | core.result.Result.Err _ => Result.ok empty) = .ok text) :
    text.val.length ≤ B := by
  obtain ⟨o, ho, h1⟩ := bind_ok_decomp h
  cases o with
  | none =>
    injection h1 with hv
    subst hv
    exact text_from_empty_bound' B hempty
  | some row =>
    obtain ⟨item_path, hip, h2⟩ := bind_ok_decomp h1
    exact row_string_or_empty_from_bound message row item_path B hmsg hempty h2

theorem writer_target_supplied_bound (message : request.Message)
    (writer : guards.Writer) (index : Std.Usize) (B : Nat)
    (hmsg : MessageBytesBound B message) {text : name.Text}
    (h : request.writer_target_supplied message writer index = .ok text) :
    text.val.length ≤ B := by
  unfold request.writer_target_supplied at h
  obtain ⟨empty, hempty, h1⟩ := bind_ok_decomp h
  cases ht : writer.binding.target with
  | Root =>
    simp only [ht] at h1
    injection h1 with hv
    subst hv
    exact text_from_empty_bound' B hempty
  | Resource path =>
    simp only [ht] at h1
    by_cases hp : writer.binding.per_item = true
    · rw [ite_eq_left hp] at h1
      obtain ⟨container, hcont, h2⟩ := bind_ok_decomp h1
      exact writer_item_row_bound message container path index B hmsg hempty h2
    · rw [ite_eq_right hp] at h1
      exact row_string_or_empty_from_bound message (⟨0, by decide⟩ : Std.Usize) path B hmsg hempty h1
  | Parent path =>
    simp only [ht] at h1
    by_cases hp : writer.binding.per_item = true
    · rw [ite_eq_left hp] at h1
      obtain ⟨container, hcont, h2⟩ := bind_ok_decomp h1
      exact writer_item_row_bound message container path index B hmsg hempty h2
    · rw [ite_eq_right hp] at h1
      exact row_string_or_empty_from_bound message (⟨0, by decide⟩ : Std.Usize) path B hmsg hempty h1
  | ParentOf path =>
    simp only [ht] at h1
    by_cases hp : writer.binding.per_item = true
    · rw [ite_eq_left hp] at h1
      obtain ⟨container, hcont, h2⟩ := bind_ok_decomp h1
      exact writer_item_row_bound message container path index B hmsg hempty h2
    · rw [ite_eq_right hp] at h1
      exact row_string_or_empty_from_bound message (⟨0, by decide⟩ : Std.Usize) path B hmsg hempty h1

theorem ensure_item_preserves (items : alloc.vec.Vec request.Item)
    (index : Std.Usize) (hgood : ItemsGood items)
    {out : Bool × alloc.vec.Vec request.Item}
    (h : request.ensure_item items index = .ok out) :
    out.1 = true ∧ ItemsGood out.2 := by
  unfold request.ensure_item at h
  dsimp only at h
  obtain ⟨items1, hloop, hres⟩ := bind_ok_decomp h
  injection hres with hpair
  cases hpair
  refine ⟨rfl, ?_⟩
  let Inv : alloc.vec.Vec request.Item × Std.Usize → Prop := fun s => ItemsGood s.1
  let Post : alloc.vec.Vec request.Item × Std.Usize → alloc.vec.Vec request.Item → Prop :=
    fun _ out => ItemsGood out
  let body : alloc.vec.Vec request.Item × Std.Usize →
      Result (ControlFlow (alloc.vec.Vec request.Item × Std.Usize)
        (alloc.vec.Vec request.Item)) :=
    fun s => request.ensure_item_loop.body index s.1 s.2
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y := by
    intro s y hs hbody
    dsimp [body] at hbody
    unfold request.ensure_item_loop.body at hbody
    by_cases hle : s.2 ≤ index
    · rw [ite_eq_left hle] at hbody
      obtain ⟨items2, hpush, hrest⟩ := bind_ok_decomp hbody
      obtain ⟨cur2, hadd, hfinal⟩ := bind_ok_decomp hrest
      injection hfinal with hEq
      cases hEq
    · rw [ite_eq_right hle] at hbody
      injection hbody with hEq
      cases hEq
      exact hs
  have hcont : ∀ x y, Inv x → body x = .ok (ControlFlow.cont y) → Inv y := by
    intro s y hs hbody
    dsimp [body] at hbody
    unfold request.ensure_item_loop.body at hbody
    by_cases hle : s.2 ≤ index
    · rw [ite_eq_left hle] at hbody
      obtain ⟨items2, hpush, hrest⟩ := bind_ok_decomp hbody
      obtain ⟨cur2, hadd, hfinal⟩ := bind_ok_decomp hrest
      injection hfinal with hEq
      cases hEq
      have hnew : ItemGood
          ({ checks := alloc.vec.Vec.new request.Check,
             address := request.Address.Unbound, invalid := false } : request.Item) := by
        intro c hc
        simp at hc
      exact itemsGood_push s.1 _ items2 hs hnew hpush
    · rw [ite_eq_right hle] at hbody
      injection hbody with hEq
      cases hEq
  unfold request.ensure_item_loop at hloop
  change loop body (items, items.len) = .ok items1 at hloop
  have hres := loop_ok_post (body := body) (Inv := Inv) (Post := Post)
    (hdone := hdone) (hcont := hcont) (hloop := hloop) (hx := hgood)
  rcases hres with ⟨z, hz, hzbody, hpost⟩
  exact hpost


private theorem update_item_checks_good
    (items1 : alloc.vec.Vec request.Item) (index : Std.Usize)
    (check2 : request.Check) (parent_items1 : alloc.vec.Vec (Option request.Address))
    {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (hgood : ItemsGood items1) (hcheck : CheckBound check2)
    (h : (do
      let (i3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Item) items1 index
      let v ← alloc.vec.Vec.push i3.checks check2
      let items2 := index_mut_back { i3 with checks := v }
      Result.ok (items2, parent_items1)) = .ok (outItems, outParents)) :
    ItemsGood outItems := by
  obtain ⟨⟨i3, back⟩, hmut, h'⟩ := bind_ok_decomp h
  obtain ⟨v, hpush, hfinal⟩ := bind_ok_decomp h'
  dsimp only at hfinal
  injection hfinal with hpair
  injection hpair with hout _
  subst hout
  obtain ⟨hi3lt, hi3x, hback⟩ := vec_index_mut_back hmut
  have hi3mem : i3 ∈ items1.val := by
    rw [hi3x]
    exact List.getElem_mem hi3lt
  have hi3good : ItemGood i3 := hgood i3 hi3mem
  have hnew : ItemGood { i3 with checks := v } :=
    itemGood_push_checks i3 check2 v hi3good hcheck hpush
  exact itemsGood_back items1 index back { i3 with checks := v } hgood hnew hback

private theorem bind_item_check_tail_preserves
    (items : alloc.vec.Vec request.Item) (index : Std.Usize)
    (check1 : request.Check)
    (parent_items1 : alloc.vec.Vec (Option request.Address))
    {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (hcheck : CheckBound check1) (hgood : ItemsGood items)
    (h : (do
      let i1 := alloc.vec.Vec.len items
      if index < i1 then do
        let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Item) items index
        let b ← i2.address.is_unbound
        let (items1, check2) ←
          if b then do
            let a ← request.Address.Insts.CoreCloneClone.clone check1.address
            let (i3, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Item) items index
            let items2 := index_mut_back { i3 with address := a }
            Result.ok (items2, check1)
          else Result.ok (items, check1)
        let (i3, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Item) items1 index
        let v ← alloc.vec.Vec.push i3.checks check2
        let items2 := index_mut_back { i3 with checks := v }
        Result.ok (items2, parent_items1)
      else Result.ok (items, parent_items1)) = .ok (outItems, outParents)) :
    ItemsGood outItems := by
  by_cases hitems : index < alloc.vec.Vec.len items
  · rw [ite_eq_left hitems] at h
    dsimp only at h
    obtain ⟨i2, hi2, h⟩ := bind_ok_decomp h
    obtain ⟨b, hb, h⟩ := bind_ok_decomp h
    by_cases hbtrue : b = true
    · rw [ite_eq_left hbtrue] at h
      obtain ⟨a, ha, h⟩ := bind_ok_decomp h
      obtain ⟨⟨i3, back1⟩, hmut1, h⟩ := bind_ok_decomp h
      obtain ⟨pout, hpc, h⟩ := bind_ok_decomp h
      injection hpc with hpair
      cases hpair
      dsimp only at h
      obtain ⟨hi3lt, hi3x, hback1⟩ := vec_index_mut_back hmut1
      have hi3mem : i3 ∈ items.val := by
        rw [hi3x]
        exact List.getElem_mem hi3lt
      have hi3good : ItemGood i3 := hgood i3 hi3mem
      have hupd : ItemGood { i3 with address := a } := by
        intro c hc
        exact hi3good c hc
      have hgood1 : ItemsGood (back1 { i3 with address := a }) :=
        itemsGood_back items index back1 { i3 with address := a } hgood hupd hback1
      exact update_item_checks_good (back1 { i3 with address := a }) index check1
        parent_items1 hgood1 hcheck h
    · rw [ite_eq_right hbtrue] at h
      obtain ⟨pout, hpc, h⟩ := bind_ok_decomp h
      injection hpc with hpair
      cases hpair
      dsimp only at h
      exact update_item_checks_good items index check1 parent_items1 hgood hcheck h
  · rw [ite_eq_right hitems] at h
    injection h with hpair
    injection hpair with hout _
    subst hout
    exact hgood

theorem bind_item_check_preserves
    (message : request.Message) (method : descriptor.Method)
    (requirement : descriptor.Requirement) (container path : name.Text)
    (index : Std.Usize) (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (B : Nat)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hkey : requirement.permission.key.val.length ≤ flowBound)
    (hitems : ItemsGood items) {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (h : request.bind_item_check message method requirement container path index
      items parent_items aliases = .ok (outItems, outParents)) :
    ItemsGood outItems := by
  unfold request.bind_item_check at h
  obtain ⟨supplied, hsup, h1⟩ := bind_ok_decomp h
  obtain ⟨check, hcheck, h2⟩ := bind_ok_decomp h1
  have hsupFlow : supplied.val.length ≤ flowBound := by
    exact Nat.le_trans (binding_supplied_bound message method requirement.binding
      container index path B hmsg hsup) hB
  have hcheckBound : CheckBound check :=
    checkBound_of_bind_one message requirement.binding requirement.permission
      supplied aliases hsupFlow hkey hcheck
  by_cases hp : index < alloc.vec.Vec.len parent_items
  · rw [ite_eq_left hp] at h2
    dsimp only at h2
    obtain ⟨a, ha, h2⟩ := bind_ok_decomp h2
    obtain ⟨⟨old, backP⟩, hmutP, h2⟩ := bind_ok_decomp h2
    obtain ⟨pout, hpc, h2⟩ := bind_ok_decomp h2
    injection hpc with hpair
    cases hpair
    dsimp only at h2
    exact bind_item_check_tail_preserves items index check
      (backP (some a)) hcheckBound hitems h2
  · rw [ite_eq_right hp] at h2
    dsimp only at h2
    obtain ⟨pout, hpc, h2⟩ := bind_ok_decomp h2
    injection hpc with hpair
    cases hpair
    dsimp only at h2
    exact bind_item_check_tail_preserves items index check
      parent_items hcheckBound hitems h2


theorem push_writer_check_preserves
    (writer : guards.Writer) (is_per_item_req : Bool) (index : Std.Usize)
    (check : request.Check) (operation : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (hcheck : CheckBound check)
    (hgoodOp : OperationGood operation) (hgoodItems : ItemsGood items)
    {operation' : alloc.vec.Vec request.Check} {items' : alloc.vec.Vec request.Item}
    {parent' : alloc.vec.Vec (Option request.Address)}
    (h : request.push_writer_check writer is_per_item_req index check operation
      items parent_items = .ok (operation', items', parent')) :
    OperationGood operation' ∧ ItemsGood items' ∧
      (writer.binding.per_item = true → operation' = operation) ∧
      operation'.val.length ≤ operation.val.length + 1 := by
  unfold request.push_writer_check at h
  by_cases hpi : writer.binding.per_item = true
  · rw [ite_eq_left hpi] at h
    dsimp only at h
    obtain ⟨er, hens, h⟩ := bind_ok_decomp h
    obtain ⟨_, hgoodEns⟩ := ensure_item_preserves items index hgoodItems hens
    by_cases hp : index < alloc.vec.Vec.len parent_items
    · rw [ite_eq_left hp] at h
      obtain ⟨a, ha, h⟩ := bind_ok_decomp h
      obtain ⟨⟨pold, bp⟩, hmutp, h⟩ := bind_ok_decomp h
      obtain ⟨pp, hpp, h⟩ := bind_ok_decomp h
      injection hpp with hpair
      cases hpair
      dsimp only at h
      obtain ⟨⟨i1, b1⟩, hmut1, h⟩ := bind_ok_decomp h
      obtain ⟨v, hpush, hfinal⟩ := bind_ok_decomp h
      dsimp only at hfinal
      injection hfinal with htriple
      injection htriple with hop hrest
      injection hrest with hitemsEq hpar
      subst hop
      subst hitemsEq
      obtain ⟨hi1lt, hi1x, hback1⟩ := vec_index_mut_back hmut1
      have hi1mem : i1 ∈ er.2.val := by
        rw [hi1x]
        exact List.getElem_mem hi1lt
      have hi1good : ItemGood i1 := hgoodEns i1 hi1mem
      have hnew : ItemGood ({ checks := v, address := i1.address, invalid := i1.invalid } : request.Item) := by
        intro c hc
        change c ∈ v.val at hc
        rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
        rw [hpush] at hc
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with hc | rfl
        · exact hi1good c hc
        · exact hcheck
      have hgood' : ItemsGood (b1 ({ checks := v, address := i1.address, invalid := i1.invalid } : request.Item)) :=
        itemsGood_back er.2 index b1 ({ checks := v, address := i1.address, invalid := i1.invalid } : request.Item) hgoodEns hnew hback1
      refine ⟨hgoodOp, hgood', ?_, ?_⟩
      · intro _; rfl
      · simp
    · rw [ite_eq_right hp] at h
      obtain ⟨pp, hpp, h⟩ := bind_ok_decomp h
      injection hpp with hpair
      cases hpair
      dsimp only at h
      obtain ⟨⟨i1, b1⟩, hmut1, h⟩ := bind_ok_decomp h
      obtain ⟨v, hpush, hfinal⟩ := bind_ok_decomp h
      dsimp only at hfinal
      injection hfinal with htriple
      injection htriple with hop hrest
      injection hrest with hitemsEq hpar
      subst hop
      subst hitemsEq
      obtain ⟨hi1lt, hi1x, hback1⟩ := vec_index_mut_back hmut1
      have hi1mem : i1 ∈ er.2.val := by
        rw [hi1x]
        exact List.getElem_mem hi1lt
      have hi1good : ItemGood i1 := hgoodEns i1 hi1mem
      have hnew : ItemGood ({ checks := v, address := i1.address, invalid := i1.invalid } : request.Item) := by
        intro c hc
        change c ∈ v.val at hc
        rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
        rw [hpush] at hc
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with hc | rfl
        · exact hi1good c hc
        · exact hcheck
      have hgood' : ItemsGood (b1 ({ checks := v, address := i1.address, invalid := i1.invalid } : request.Item)) :=
        itemsGood_back er.2 index b1 ({ checks := v, address := i1.address, invalid := i1.invalid } : request.Item) hgoodEns hnew hback1
      refine ⟨hgoodOp, hgood', ?_, ?_⟩
      · intro _; rfl
      · simp
  · rw [ite_eq_right hpi] at h
    by_cases hi : is_per_item_req = true
    · rw [ite_eq_left hi] at h
      dsimp only at h
      obtain ⟨er, hens, h⟩ := bind_ok_decomp h
      obtain ⟨_, hgoodEns⟩ := ensure_item_preserves items index hgoodItems hens
      obtain ⟨⟨i1, b1⟩, hmut1, h⟩ := bind_ok_decomp h
      obtain ⟨v, hpush, hfinal⟩ := bind_ok_decomp h
      dsimp only at hfinal
      injection hfinal with htriple
      injection htriple with hop hrest
      injection hrest with hitemsEq hpar
      subst hop
      subst hitemsEq
      obtain ⟨hi1lt, hi1x, hback1⟩ := vec_index_mut_back hmut1
      have hi1mem : i1 ∈ er.2.val := by
        rw [hi1x]
        exact List.getElem_mem hi1lt
      have hi1good : ItemGood i1 := hgoodEns i1 hi1mem
      have hnew : ItemGood ({ checks := v, address := i1.address, invalid := i1.invalid } : request.Item) := by
        intro c hc
        change c ∈ v.val at hc
        rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
        rw [hpush] at hc
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with hc | rfl
        · exact hi1good c hc
        · exact hcheck
      have hgood' : ItemsGood (b1 ({ checks := v, address := i1.address, invalid := i1.invalid } : request.Item)) :=
        itemsGood_back er.2 index b1 ({ checks := v, address := i1.address, invalid := i1.invalid } : request.Item) hgoodEns hnew hback1
      refine ⟨hgoodOp, hgood', ?_, ?_⟩
      · intro _; rfl
      · simp
    · rw [ite_eq_right hi] at h
      obtain ⟨operation1, hpushOp, hfinal⟩ := bind_ok_decomp h
      injection hfinal with htriple
      injection htriple with hop hrest
      injection hrest with hitemsEq hpar
      subst hop
      subst hitemsEq
      have hgOp : OperationGood operation1 := by
        rw [alloc.vec.Vec.push_eq_ok_iff] at hpushOp
        intro c hc
        rw [hpushOp] at hc
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with hc | rfl
        · exact hgoodOp c hc
        · exact hcheck
      refine ⟨hgOp, hgoodItems, ?_, ?_⟩
      · intro hb; exact False.elim (hpi hb)
      · rw [alloc.vec.Vec.push_eq_ok_iff] at hpushOp
        rw [hpushOp]
        simp


private theorem address_parent_branch_check
    (check : request.Check) (parent_items : alloc.vec.Vec (Option request.Address))
    (index : Std.Usize) {parentsOut : alloc.vec.Vec (Option request.Address)}
    {checkOut : request.Check}
    (h : (if index < alloc.vec.Vec.len parent_items then do
      let a ← request.Address.Insts.CoreCloneClone.clone check.address
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option request.Address))
          parent_items index
      let parents2 := index_mut_back (some a)
      Result.ok (parents2, check)
    else Result.ok (parent_items, check)) = .ok (parentsOut, checkOut)) :
    checkOut = check := by
  by_cases hp : index < alloc.vec.Vec.len parent_items
  · rw [ite_eq_left hp] at h
    obtain ⟨a, ha, h⟩ := bind_ok_decomp h
    obtain ⟨⟨old, back⟩, hmut, h⟩ := bind_ok_decomp h
    dsimp only at h
    injection h with hpair
    injection hpair with _ hck
    exact hck.symm
  · rw [ite_eq_right hp] at h
    injection h with hpair
    injection hpair with _ hck
    exact hck.symm

private theorem item_checks_branch_preserves
    (items0 : alloc.vec.Vec request.Item) (index : Std.Usize)
    (check : request.Check) {itemsOut : alloc.vec.Vec request.Item}
    (hgood : ItemsGood items0) (hcheck : CheckBound check)
    (h : (if index < alloc.vec.Vec.len items0 then do
      let (i3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Item) items0 index
      let v ← alloc.vec.Vec.push i3.checks check
      Result.ok (index_mut_back { i3 with checks := v })
    else Result.ok items0) = .ok itemsOut) :
    ItemsGood itemsOut := by
  by_cases hp : index < alloc.vec.Vec.len items0
  · rw [ite_eq_left hp] at h
    obtain ⟨⟨i3, back⟩, hmut, h'⟩ := bind_ok_decomp h
    obtain ⟨v, hpush, hfinal⟩ := bind_ok_decomp h'
    injection hfinal with hEq
    subst itemsOut
    obtain ⟨hi3lt, hi3x, hback⟩ := vec_index_mut_back hmut
    have hi3mem : i3 ∈ items0.val := by
      rw [hi3x]
      exact List.getElem_mem hi3lt
    have hi3good : ItemGood i3 := hgood i3 hi3mem
    have hnew : ItemGood { i3 with checks := v } :=
      itemGood_push_checks i3 check v hi3good hcheck hpush
    exact itemsGood_back items0 index back { i3 with checks := v } hgood hnew hback
  · rw [ite_eq_right hp] at h
    injection h with hEq
    subst itemsOut
    exact hgood

private theorem loop0_pass_cont_good
    (items1 : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address)) (index : Std.Usize)
    {y : ItemLoopState}
    (hgood : ItemsGood items1)
    (h : (do
      let i1 ← index + (⟨1, by decide⟩ : Std.Usize)
      Result.ok (ControlFlow.cont (items1, parent_items, i1) :
        ControlFlow ItemLoopState ItemLoopValue)) =
        Result.ok (ControlFlow.cont y : ControlFlow ItemLoopState ItemLoopValue)) :
    ItemsGood y.1 := by
  obtain ⟨i1, hadd, hfinal⟩ := bind_ok_decomp h
  injection hfinal with hy
  injection hy with htuple
  rw [← htuple]
  simpa using hgood

private theorem loop0_items_tail_good
    (items1 : alloc.vec.Vec request.Item)
    (parentRes : alloc.vec.Vec (Option request.Address)) (index : Std.Usize)
    (check : request.Check)
    {y : ItemLoopState}
    (hgood : ItemsGood items1) (hcheck : CheckBound check)
    (h : (if index < alloc.vec.Vec.len items1 then do
      let (i3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Item) items1 index
      let v3 ← alloc.vec.Vec.push i3.checks check
      let i1 ← index + (⟨1, by decide⟩ : Std.Usize)
      Result.ok (ControlFlow.cont (index_mut_back { i3 with checks := v3 }, parentRes, i1) :
        ControlFlow ItemLoopState ItemLoopValue)
    else do
      let i1 ← index + (⟨1, by decide⟩ : Std.Usize)
      Result.ok (ControlFlow.cont (items1, parentRes, i1) :
        ControlFlow ItemLoopState ItemLoopValue)) =
        Result.ok (ControlFlow.cont y : ControlFlow ItemLoopState ItemLoopValue)) :
    ItemsGood y.1 := by
  by_cases hp : index < alloc.vec.Vec.len items1
  · rw [ite_eq_left hp] at h
    obtain ⟨⟨i3, back⟩, hmut, h⟩ := bind_ok_decomp h
    obtain ⟨v3, hpush, h⟩ := bind_ok_decomp h
    obtain ⟨i1, hadd, hfinal⟩ := bind_ok_decomp h
    injection hfinal with hy
    injection hy with htuple
    rw [← htuple]
    obtain ⟨hi3lt, hi3x, hback⟩ := vec_index_mut_back hmut
    have hi3mem : i3 ∈ items1.val := by
      rw [hi3x]
      exact List.getElem_mem hi3lt
    have hi3good : ItemGood i3 := hgood i3 hi3mem
    have hnew : ItemGood { i3 with checks := v3 } :=
      itemGood_push_checks i3 check v3 hi3good hcheck hpush
    exact itemsGood_back items1 index back { i3 with checks := v3 } hgood hnew hback
  · rw [ite_eq_right hp] at h
    obtain ⟨i1, hadd, hfinal⟩ := bind_ok_decomp h
    injection hfinal with hy
    injection hy with htuple
    rw [← htuple]
    simpa using hgood

private theorem cont_done_absurd {α β : Type} {x : α} {y : β}
    (h : Result.ok (ControlFlow.cont x : ControlFlow α β) =
      Result.ok (ControlFlow.done y)) : False := by
  injection h with hflow
  cases hflow

private theorem loop0_pass_done_absurd
    (items1 : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address)) (index : Std.Usize)
    {y : ItemLoopValue}
    (h : (do
      let i1 ← index + (⟨1, by decide⟩ : Std.Usize)
      Result.ok (ControlFlow.cont (items1, parent_items, i1) :
        ControlFlow ItemLoopState ItemLoopValue)) =
        Result.ok (ControlFlow.done y : ControlFlow ItemLoopState ItemLoopValue)) :
    False := by
  obtain ⟨i1, hadd, hfinal⟩ := bind_ok_decomp h
  exact cont_done_absurd hfinal

private theorem loop0_items_tail_done_absurd
    (items1 : alloc.vec.Vec request.Item)
    (parentRes : alloc.vec.Vec (Option request.Address)) (index : Std.Usize)
    (check : request.Check) {y : ItemLoopValue}
    (h : (if index < alloc.vec.Vec.len items1 then do
      let (i3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Item) items1 index
      let v3 ← alloc.vec.Vec.push i3.checks check
      let i1 ← index + (⟨1, by decide⟩ : Std.Usize)
      Result.ok (ControlFlow.cont (index_mut_back { i3 with checks := v3 }, parentRes, i1) :
        ControlFlow ItemLoopState ItemLoopValue)
    else do
      let i1 ← index + (⟨1, by decide⟩ : Std.Usize)
      Result.ok (ControlFlow.cont (items1, parentRes, i1) :
        ControlFlow ItemLoopState ItemLoopValue)) =
        Result.ok (ControlFlow.done y : ControlFlow ItemLoopState ItemLoopValue)) :
    False := by
  by_cases hp : index < alloc.vec.Vec.len items1
  · rw [ite_eq_left hp] at h
    obtain ⟨⟨i3, back⟩, hmut, h⟩ := bind_ok_decomp h
    obtain ⟨v3, hpush, h⟩ := bind_ok_decomp h
    obtain ⟨i1, hadd, hfinal⟩ := bind_ok_decomp h
    exact cont_done_absurd hfinal
  · rw [ite_eq_right hp] at h
    obtain ⟨i1, hadd, hfinal⟩ := bind_ok_decomp h
    exact cont_done_absurd hfinal

private theorem collect_requirement_loop0_body_good
    (message : request.Message) (method : descriptor.Method)
    (p : descriptor.Permission) (t : descriptor.Target)
    (v : alloc.vec.Vec domain.Pattern) (b : Bool)
    (v1 : alloc.vec.Vec name.Text) (o : Option name.Text)
    (aliases : Slice alias.Alias) (count : Std.Usize)
    (B : Nat) (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hkey : p.key.val.length ≤ flowBound)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address)) (i : Std.Usize)
    (hgood : ItemsGood items) (y : ItemLoopState)
    (hbody : request.collect_requirement_loop0.body message method p t v b v1 o aliases count
      items parent_items i = .ok (ControlFlow.cont y)) :
    ItemsGood y.1 := by
  unfold request.collect_requirement_loop0.body at hbody
  by_cases hlt : i < count
  · rw [ite_eq_left hlt] at hbody
    dsimp only at hbody
    obtain ⟨er, hens, hbody⟩ := bind_ok_decomp hbody
    obtain ⟨_, hgoodItems1⟩ := ensure_item_preserves items i hgood hens
    cases o with
    | none =>
      simp only [bind_ok] at hbody
      rw [ite_eq_left trivial] at hbody
      obtain ⟨check, hcheck, hbody⟩ := bind_ok_decomp hbody
      have hcheckBound : CheckBound check :=
        checkBound_of_collect_permission message
          { target := t, patterns := v, per_item := b, wildcard_variables := v1 }
          p aliases B hmsg hB hkey hcheck
      by_cases hpar : i < alloc.vec.Vec.len parent_items
      · rw [ite_eq_left hpar] at hbody
        obtain ⟨a, ha, hbody⟩ := bind_ok_decomp hbody
        obtain ⟨⟨pold, backP⟩, hmutP, hbody⟩ := bind_ok_decomp hbody
        dsimp only at hbody
        exact loop0_items_tail_good er.2 (backP (some a)) i check hgoodItems1 hcheckBound hbody
      · rw [ite_eq_right hpar] at hbody
        exact loop0_items_tail_good er.2 parent_items i check hgoodItems1 hcheckBound hbody
    | some condition =>
      obtain ⟨active, hactEq, hbody⟩ := bind_ok_decomp hbody
      by_cases hact : active = true
      · rw [ite_eq_left hact] at hbody
        obtain ⟨check, hcheck, hbody⟩ := bind_ok_decomp hbody
        have hcheckBound : CheckBound check :=
          checkBound_of_collect_permission message
            { target := t, patterns := v, per_item := b, wildcard_variables := v1 }
            p aliases B hmsg hB hkey hcheck
        by_cases hpar : i < alloc.vec.Vec.len parent_items
        · rw [ite_eq_left hpar] at hbody
          obtain ⟨a, ha, hbody⟩ := bind_ok_decomp hbody
          obtain ⟨⟨pold, backP⟩, hmutP, hbody⟩ := bind_ok_decomp hbody
          dsimp only at hbody
          exact loop0_items_tail_good er.2 (backP (some a)) i check hgoodItems1 hcheckBound hbody
        · rw [ite_eq_right hpar] at hbody
          exact loop0_items_tail_good er.2 parent_items i check hgoodItems1 hcheckBound hbody
      · rw [ite_eq_right hact] at hbody
        exact loop0_pass_cont_good er.2 parent_items i hgoodItems1 hbody
  · rw [ite_eq_right hlt] at hbody
    simp at hbody

theorem collect_requirement_loop0_preserves
    (message : request.Message) (method : descriptor.Method)
    (p : descriptor.Permission) (t : descriptor.Target)
    (v : alloc.vec.Vec domain.Pattern) (b : Bool)
    (v1 : alloc.vec.Vec name.Text) (o : Option name.Text)
    (aliases : Slice alias.Alias) (count : Std.Usize)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address)) (i : Std.Usize)
    (B : Nat) (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hkey : p.key.val.length ≤ flowBound)
    (hitems : ItemsGood items)
    {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (h : request.collect_requirement_loop0 message method p t v b v1 o items
      parent_items aliases count i = .ok (outItems, outParents)) :
    ItemsGood outItems := by
  let State := alloc.vec.Vec request.Item × alloc.vec.Vec (Option request.Address) × Std.Usize
  let ResultTy := alloc.vec.Vec request.Item × alloc.vec.Vec (Option request.Address)
  let body : State → Result (ControlFlow State ResultTy) :=
    fun s => request.collect_requirement_loop0.body message method p t v b v1 o
      aliases count s.1 s.2.1 s.2.2
  let Inv : State → Prop := fun s => ItemsGood s.1
  let Post : State → ResultTy → Prop := fun _ out => ItemsGood out.1
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y := by
    intro s y hs hbody
    dsimp [body] at hbody
    unfold request.collect_requirement_loop0.body at hbody
    by_cases hlt : s.2.2 < count
    · rw [ite_eq_left hlt] at hbody
      dsimp only at hbody
      obtain ⟨er, hens, hbody⟩ := bind_ok_decomp hbody
      cases o with
      | none =>
        simp only [bind_ok] at hbody
        rw [ite_eq_left trivial] at hbody
        obtain ⟨check, hcheck, hbody⟩ := bind_ok_decomp hbody
        by_cases hpar : s.2.2 < alloc.vec.Vec.len s.2.1
        · rw [ite_eq_left hpar] at hbody
          obtain ⟨a, ha, hbody⟩ := bind_ok_decomp hbody
          obtain ⟨⟨pold, backP⟩, hmutP, hbody⟩ := bind_ok_decomp hbody
          dsimp only at hbody
          exact False.elim (loop0_items_tail_done_absurd er.2 (backP (some a))
            s.2.2 check hbody)
        · rw [ite_eq_right hpar] at hbody
          exact False.elim (loop0_items_tail_done_absurd er.2 s.2.1
            s.2.2 check hbody)
      | some condition =>
        obtain ⟨active, hactEq, hbody⟩ := bind_ok_decomp hbody
        by_cases hact : active = true
        · rw [ite_eq_left hact] at hbody
          obtain ⟨check, hcheck, hbody⟩ := bind_ok_decomp hbody
          by_cases hpar : s.2.2 < alloc.vec.Vec.len s.2.1
          · rw [ite_eq_left hpar] at hbody
            obtain ⟨a, ha, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨⟨pold, backP⟩, hmutP, hbody⟩ := bind_ok_decomp hbody
            dsimp only at hbody
            exact False.elim (loop0_items_tail_done_absurd er.2 (backP (some a))
              s.2.2 check hbody)
          · rw [ite_eq_right hpar] at hbody
            exact False.elim (loop0_items_tail_done_absurd er.2 s.2.1
              s.2.2 check hbody)
        · rw [ite_eq_right hact] at hbody
          exact False.elim (loop0_pass_done_absurd er.2 s.2.1 s.2.2 hbody)
    · rw [ite_eq_right hlt] at hbody
      injection hbody with hy
      injection hy with hpair
      rw [← hpair]
      exact hs
  have hcont : ∀ x y, Inv x → body x = .ok (ControlFlow.cont y) → Inv y := by
    intro s y hs hbody
    dsimp [body] at hbody
    exact collect_requirement_loop0_body_good message method p t v b v1 o aliases
      count B hmsg hB hkey s.1 s.2.1 s.2.2 hs y hbody
  have hloop : loop body (items, parent_items, i) = .ok (outItems, outParents) := by
    unfold request.collect_requirement_loop0 at h
    exact h
  rcases loop_ok_post (body := body) (Inv := Inv) (Post := Post)
      (hdone := hdone) (hcont := hcont) (hloop := hloop) (hx := hitems) with
    ⟨z, hz, hzbody, hpost⟩
  exact hpost


private theorem collect_item_loop_body_good
    (message : request.Message) (method : descriptor.Method)
    (p : descriptor.Permission) (t : descriptor.Target)
    (v : alloc.vec.Vec domain.Pattern) (b : Bool)
    (v1 : alloc.vec.Vec name.Text) (o : Option name.Text)
    (aliases : Slice alias.Alias) (path container : name.Text)
    (count : Std.Usize) (B : Nat)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hkey : p.key.val.length ≤ flowBound)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address)) (i : Std.Usize)
    (hgood : ItemsGood items) (y : ItemLoopState)
    (hbody : request.collect_requirement_loop1.body message method p t v b v1 o
      aliases path container count items parent_items i = .ok (ControlFlow.cont y)) :
    ItemsGood y.1 := by
  unfold request.collect_requirement_loop1.body at hbody
  by_cases hlt : i < count
  · rw [ite_eq_left hlt] at hbody
    dsimp only at hbody
    obtain ⟨er, hens, hbody⟩ := bind_ok_decomp hbody
    obtain ⟨_, hgoodItems1⟩ := ensure_item_preserves items i hgood hens
    cases o with
    | none =>
      simp only [bind_ok] at hbody
      rw [ite_eq_left trivial] at hbody
      obtain ⟨pout, hbind, hbody⟩ := bind_ok_decomp hbody
      have hgoodP : ItemsGood pout.fst :=
        bind_item_check_preserves message method
          { permission := p, binding := { target := t, patterns := v, per_item := b, wildcard_variables := v1 }, condition := none }
          container path i er.2 parent_items aliases B hmsg hB hkey hgoodItems1 hbind
      exact loop0_pass_cont_good pout.fst pout.snd i hgoodP hbody
    | some condition =>
      obtain ⟨active, hactEq, hbody⟩ := bind_ok_decomp hbody
      by_cases hact : active = true
      · rw [ite_eq_left hact] at hbody
        obtain ⟨pout, hbind, hbody⟩ := bind_ok_decomp hbody
        have hgoodP : ItemsGood pout.fst :=
          bind_item_check_preserves message method
            { permission := p, binding := { target := t, patterns := v, per_item := b, wildcard_variables := v1 }, condition := some condition }
            container path i er.2 parent_items aliases B hmsg hB hkey hgoodItems1 hbind
        exact loop0_pass_cont_good pout.fst pout.snd i hgoodP hbody
      · rw [ite_eq_right hact] at hbody
        exact loop0_pass_cont_good er.2 parent_items i hgoodItems1 hbody
  · rw [ite_eq_right hlt] at hbody
    simp at hbody

private theorem collect_item_loop_done_absurd
    (message : request.Message) (method : descriptor.Method)
    (p : descriptor.Permission) (t : descriptor.Target)
    (v : alloc.vec.Vec domain.Pattern) (b : Bool)
    (v1 : alloc.vec.Vec name.Text) (o : Option name.Text)
    (aliases : Slice alias.Alias) (path container : name.Text)
    (count : Std.Usize) (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address)) (i : Std.Usize)
    (hlt : i < count) {y : ItemLoopValue}
    (hbody : request.collect_requirement_loop1.body message method p t v b v1 o
      aliases path container count items parent_items i = .ok (ControlFlow.done y)) :
    False := by
  unfold request.collect_requirement_loop1.body at hbody
  rw [ite_eq_left hlt] at hbody
  dsimp only at hbody
  obtain ⟨er, hens, hbody⟩ := bind_ok_decomp hbody
  cases o with
  | none =>
    simp only [bind_ok] at hbody
    rw [ite_eq_left trivial] at hbody
    obtain ⟨pout, hbind, hbody⟩ := bind_ok_decomp hbody
    exact loop0_pass_done_absurd pout.fst pout.snd i hbody
  | some condition =>
    obtain ⟨active, hactEq, hbody⟩ := bind_ok_decomp hbody
    by_cases hact : active = true
    · rw [ite_eq_left hact] at hbody
      obtain ⟨pout, hbind, hbody⟩ := bind_ok_decomp hbody
      exact loop0_pass_done_absurd pout.fst pout.snd i hbody
    · rw [ite_eq_right hact] at hbody
      exact loop0_pass_done_absurd er.2 parent_items i hbody

theorem collect_requirement_loop1_preserves
    (message : request.Message) (method : descriptor.Method)
    (p : descriptor.Permission) (t : descriptor.Target)
    (v : alloc.vec.Vec domain.Pattern) (b : Bool)
    (v1 : alloc.vec.Vec name.Text) (o : Option name.Text)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (path container : name.Text)
    (count : Std.Usize) (i : Std.Usize) (B : Nat)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hkey : p.key.val.length ≤ flowBound)
    (hitems : ItemsGood items)
    {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (h : request.collect_requirement_loop1 message method p t v b v1 o items
      parent_items aliases path container count i = .ok (outItems, outParents)) :
    ItemsGood outItems := by
  let State := ItemLoopState
  let ResultTy := ItemLoopValue
  let body : State → Result (ControlFlow State ResultTy) :=
    fun s => request.collect_requirement_loop1.body message method p t v b v1 o
      aliases path container count s.1 s.2.1 s.2.2
  let Inv : State → Prop := fun s => ItemsGood s.1
  let Post : State → ResultTy → Prop := fun _ out => ItemsGood out.1
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y := by
    intro s y hs hbody
    dsimp [body] at hbody
    unfold request.collect_requirement_loop1.body at hbody
    by_cases hlt : s.2.2 < count
    · exact False.elim (collect_item_loop_done_absurd message method p t v b v1 o
        aliases path container count s.1 s.2.1 s.2.2 hlt hbody)
    · rw [ite_eq_right hlt] at hbody
      injection hbody with hy
      injection hy with hpair
      rw [← hpair]
      exact hs
  have hcont : ∀ x y, Inv x → body x = .ok (ControlFlow.cont y) → Inv y := by
    intro s y hs hbody
    dsimp [body] at hbody
    exact collect_item_loop_body_good message method p t v b v1 o aliases path container
      count B hmsg hB hkey s.1 s.2.1 s.2.2 hs y hbody
  have hloop : loop body (items, parent_items, i) = .ok (outItems, outParents) := by
    unfold request.collect_requirement_loop1 at h
    exact h
  rcases loop_ok_post (body := body) (Inv := Inv) (Post := Post)
      (hdone := hdone) (hcont := hcont) (hloop := hloop) (hx := hitems) with
    ⟨z, hz, hzbody, hpost⟩
  exact hpost


theorem collect_requirement_loop2_preserves
    (message : request.Message) (method : descriptor.Method)
    (p : descriptor.Permission) (t : descriptor.Target)
    (v : alloc.vec.Vec domain.Pattern) (b : Bool)
    (v1 : alloc.vec.Vec name.Text) (o : Option name.Text)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (path container : name.Text)
    (count : Std.Usize) (i : Std.Usize) (B : Nat)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hkey : p.key.val.length ≤ flowBound) (hitems : ItemsGood items)
    {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (h : request.collect_requirement_loop2 message method p t v b v1 o items
      parent_items aliases path container count i = .ok (outItems, outParents)) :
    ItemsGood outItems := by
  rw [show request.collect_requirement_loop2 message method p t v b v1 o items
      parent_items aliases path container count i =
      request.collect_requirement_loop1 message method p t v b v1 o items
      parent_items aliases path container count i from rfl] at h
  exact collect_requirement_loop1_preserves message method p t v b v1 o items
    parent_items aliases path container count i B hmsg hB hkey hitems h

theorem collect_requirement_loop3_preserves
    (message : request.Message) (method : descriptor.Method)
    (p : descriptor.Permission) (t : descriptor.Target)
    (v : alloc.vec.Vec domain.Pattern) (b : Bool)
    (v1 : alloc.vec.Vec name.Text) (o : Option name.Text)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (path container : name.Text)
    (count : Std.Usize) (i : Std.Usize) (B : Nat)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hkey : p.key.val.length ≤ flowBound) (hitems : ItemsGood items)
    {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (h : request.collect_requirement_loop3 message method p t v b v1 o items
      parent_items aliases path container count i = .ok (outItems, outParents)) :
    ItemsGood outItems := by
  rw [show request.collect_requirement_loop3 message method p t v b v1 o items
      parent_items aliases path container count i =
      request.collect_requirement_loop1 message method p t v b v1 o items
      parent_items aliases path container count i from rfl] at h
  exact collect_requirement_loop1_preserves message method p t v b v1 o items
    parent_items aliases path container count i B hmsg hB hkey hitems h

private theorem collect_nonper_decide_preserves
    (message : request.Message) (requirement : descriptor.Requirement)
    (operation : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (B : Nat)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hkey : requirement.permission.key.val.length ≤ flowBound)
    (hgoodOp : OperationGood operation) (hgoodItems : ItemsGood items)
    (active : Bool)
    {operation' : alloc.vec.Vec request.Check}
    {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (h : (if active then do
      let c ← request.collect_permission message requirement.binding requirement.permission aliases
      let operation1 ← alloc.vec.Vec.push operation c
      Result.ok (operation1, items, parent_items)
    else Result.ok (operation, items, parent_items)) =
        Result.ok (operation', outItems, outParents)) :
    OperationGood operation' ∧ ItemsGood outItems ∧
      operation'.val.length ≤ operation.val.length + 1 := by
  by_cases hb : active = true
  · rw [ite_eq_left hb] at h
    obtain ⟨c, hc, h⟩ := bind_ok_decomp h
    obtain ⟨operation1, hpush, hfinal⟩ := bind_ok_decomp h
    injection hfinal with htriple
    injection htriple with hop hrest
    injection hrest with hitems hparents
    subst hop
    subst hitems
    have hcBound : CheckBound c :=
      checkBound_of_collect_permission message requirement.binding
        requirement.permission aliases B hmsg hB hkey hc
    have hopGood : OperationGood operation1 := by
      rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
      intro x hx
      rw [hpush] at hx
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with hx | rfl
      · exact hgoodOp x hx
      · exact hcBound
    refine ⟨hopGood, hgoodItems, ?_⟩
    rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
    rw [hpush]
    simp
  · rw [ite_eq_right hb] at h
    injection h with htriple
    injection htriple with hop hrest
    injection hrest with hitems hparents
    subst hop
    subst hitems
    refine ⟨hgoodOp, hgoodItems, ?_⟩
    simp

private theorem collect_nonper_branch_preserves
    (message : request.Message) (requirement : descriptor.Requirement)
    (operation : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (B : Nat)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hkey : requirement.permission.key.val.length ≤ flowBound)
    (hgoodOp : OperationGood operation) (hgoodItems : ItemsGood items)
    {operation' : alloc.vec.Vec request.Check}
    {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (h : (do
      let active ←
        match requirement.condition with
        | none => Result.ok true
        | some condition =>
            request.condition_true message (⟨0, by decide⟩ : Std.Usize) condition
      if active then do
        let c ← request.collect_permission message requirement.binding requirement.permission aliases
        let operation1 ← alloc.vec.Vec.push operation c
        Result.ok (operation1, items, parent_items)
      else Result.ok (operation, items, parent_items)) =
        Result.ok (operation', outItems, outParents)) :
    OperationGood operation' ∧ ItemsGood outItems ∧
      operation'.val.length ≤ operation.val.length + 1 := by
  dsimp only at h
  cases hc : requirement.condition with
  | none =>
    simp only [hc, bind_ok] at h
    rw [ite_eq_left trivial] at h
    exact collect_nonper_decide_preserves message requirement operation items parent_items
      aliases B hmsg hB hkey hgoodOp hgoodItems true (by simpa using h)
  | some condition =>
    simp only [hc] at h
    obtain ⟨active, hact, h⟩ := bind_ok_decomp h
    exact collect_nonper_decide_preserves message requirement operation items parent_items
      aliases B hmsg hB hkey hgoodOp hgoodItems active h

private theorem per_item_final_good
    (operation : alloc.vec.Vec request.Check)
    {r : Result ItemLoopValue}
    (hgoodOp : OperationGood operation)
    (hloopGood : ∀ (items1 : alloc.vec.Vec request.Item)
      (parents1 : alloc.vec.Vec (Option request.Address)),
      r = .ok (items1, parents1) → ItemsGood items1)
    {operation' : alloc.vec.Vec request.Check}
    {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (h : (do
      let __x ← r
      Result.ok (operation, __x.fst, __x.snd)) =
        Result.ok (operation', outItems, outParents)) :
    OperationGood operation' ∧ ItemsGood outItems ∧
      operation'.val.length ≤ operation.val.length + 1 := by
  obtain ⟨⟨items1, parents1⟩, hp, hfinal⟩ := bind_ok_decomp h
  dsimp only at hfinal
  injection hfinal with htriple
  injection htriple with hop hrest
  injection hrest with hitems hparents
  subst hop
  subst hitems
  exact ⟨hgoodOp, hloopGood items1 parents1 hp, by simp⟩

theorem collect_requirement_preserves
    (message : request.Message) (method : descriptor.Method)
    (requirement : descriptor.Requirement)
    (operation : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (B : Nat)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hkey : requirement.permission.key.val.length ≤ flowBound)
    (hgoodOp : OperationGood operation) (hgoodItems : ItemsGood items)
    {operation' : alloc.vec.Vec request.Check}
    {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (h : request.collect_requirement message method requirement operation items
      parent_items aliases = .ok (operation', outItems, outParents)) :
    OperationGood operation' ∧ ItemsGood outItems ∧
      operation'.val.length ≤ operation.val.length + 1 := by
  unfold request.collect_requirement at h
  cases ht : requirement.binding.target with
  | Root =>
    simp only [ht] at h
    by_cases hpi : requirement.binding.per_item = true
    · rw [ite_eq_left hpi] at h
      obtain ⟨o, ho, h⟩ := bind_ok_decomp h
      cases o with
      | none =>
        obtain ⟨container, hcont, h⟩ := bind_ok_decomp h
        obtain ⟨count, hcount, h⟩ := bind_ok_decomp h
        exact per_item_final_good operation hgoodOp
          (fun items1 parents1 hloop =>
            collect_requirement_loop0_preserves message method requirement.permission
              descriptor.Target.Root requirement.binding.patterns requirement.binding.per_item
              requirement.binding.wildcard_variables requirement.condition aliases count items
              parent_items (⟨0, by decide⟩ : Std.Usize) B hmsg hB hkey hgoodItems hloop)
          h
      | some value =>
        obtain ⟨container, hcont, h⟩ := bind_ok_decomp h
        obtain ⟨count, hcount, h⟩ := bind_ok_decomp h
        exact per_item_final_good operation hgoodOp
          (fun items1 parents1 hloop =>
            collect_requirement_loop0_preserves message method requirement.permission
              descriptor.Target.Root requirement.binding.patterns requirement.binding.per_item
              requirement.binding.wildcard_variables requirement.condition aliases count items
              parent_items (⟨0, by decide⟩ : Std.Usize) B hmsg hB hkey hgoodItems hloop)
          h
    · rw [ite_eq_right hpi] at h
      exact collect_nonper_branch_preserves message requirement operation items parent_items
        aliases B hmsg hB hkey hgoodOp hgoodItems h
  | Resource path =>
    simp only [ht] at h
    obtain ⟨path1, hpath1, h⟩ := bind_ok_decomp h
    by_cases hpi : requirement.binding.per_item = true
    · rw [ite_eq_left hpi] at h
      obtain ⟨o, ho, h⟩ := bind_ok_decomp h
      cases o with
      | none =>
        obtain ⟨container, hcont, h⟩ := bind_ok_decomp h
        obtain ⟨count, hcount, h⟩ := bind_ok_decomp h
        exact per_item_final_good operation hgoodOp
          (fun items1 parents1 hloop =>
            collect_requirement_loop1_preserves message method requirement.permission
              (descriptor.Target.Resource path) requirement.binding.patterns requirement.binding.per_item
              requirement.binding.wildcard_variables requirement.condition items parent_items aliases
              path1 container count (⟨0, by decide⟩ : Std.Usize) B hmsg hB hkey hgoodItems hloop)
          h
      | some value =>
        obtain ⟨container, hcont, h⟩ := bind_ok_decomp h
        obtain ⟨count, hcount, h⟩ := bind_ok_decomp h
        exact per_item_final_good operation hgoodOp
          (fun items1 parents1 hloop =>
            collect_requirement_loop1_preserves message method requirement.permission
              (descriptor.Target.Resource path) requirement.binding.patterns requirement.binding.per_item
              requirement.binding.wildcard_variables requirement.condition items parent_items aliases
              path1 container count (⟨0, by decide⟩ : Std.Usize) B hmsg hB hkey hgoodItems hloop)
          h
    · rw [ite_eq_right hpi] at h
      exact collect_nonper_branch_preserves message requirement operation items parent_items
        aliases B hmsg hB hkey hgoodOp hgoodItems h
  | Parent path =>
    simp only [ht] at h
    obtain ⟨path1, hpath1, h⟩ := bind_ok_decomp h
    by_cases hpi : requirement.binding.per_item = true
    · rw [ite_eq_left hpi] at h
      obtain ⟨o, ho, h⟩ := bind_ok_decomp h
      cases o with
      | none =>
        obtain ⟨container, hcont, h⟩ := bind_ok_decomp h
        obtain ⟨count, hcount, h⟩ := bind_ok_decomp h
        exact per_item_final_good operation hgoodOp
          (fun items1 parents1 hloop =>
            collect_requirement_loop2_preserves message method requirement.permission
              (descriptor.Target.Parent path) requirement.binding.patterns requirement.binding.per_item
              requirement.binding.wildcard_variables requirement.condition items parent_items aliases
              path1 container count (⟨0, by decide⟩ : Std.Usize) B hmsg hB hkey hgoodItems hloop)
          h
      | some value =>
        obtain ⟨container, hcont, h⟩ := bind_ok_decomp h
        obtain ⟨count, hcount, h⟩ := bind_ok_decomp h
        exact per_item_final_good operation hgoodOp
          (fun items1 parents1 hloop =>
            collect_requirement_loop2_preserves message method requirement.permission
              (descriptor.Target.Parent path) requirement.binding.patterns requirement.binding.per_item
              requirement.binding.wildcard_variables requirement.condition items parent_items aliases
              path1 container count (⟨0, by decide⟩ : Std.Usize) B hmsg hB hkey hgoodItems hloop)
          h
    · rw [ite_eq_right hpi] at h
      exact collect_nonper_branch_preserves message requirement operation items parent_items
        aliases B hmsg hB hkey hgoodOp hgoodItems h
  | ParentOf path =>
    simp only [ht] at h
    obtain ⟨path1, hpath1, h⟩ := bind_ok_decomp h
    by_cases hpi : requirement.binding.per_item = true
    · rw [ite_eq_left hpi] at h
      obtain ⟨o, ho, h⟩ := bind_ok_decomp h
      cases o with
      | none =>
        obtain ⟨container, hcont, h⟩ := bind_ok_decomp h
        obtain ⟨count, hcount, h⟩ := bind_ok_decomp h
        exact per_item_final_good operation hgoodOp
          (fun items1 parents1 hloop =>
            collect_requirement_loop3_preserves message method requirement.permission
              (descriptor.Target.ParentOf path) requirement.binding.patterns requirement.binding.per_item
              requirement.binding.wildcard_variables requirement.condition items parent_items aliases
              path1 container count (⟨0, by decide⟩ : Std.Usize) B hmsg hB hkey hgoodItems hloop)
          h
      | some value =>
        obtain ⟨container, hcont, h⟩ := bind_ok_decomp h
        obtain ⟨count, hcount, h⟩ := bind_ok_decomp h
        exact per_item_final_good operation hgoodOp
          (fun items1 parents1 hloop =>
            collect_requirement_loop3_preserves message method requirement.permission
              (descriptor.Target.ParentOf path) requirement.binding.patterns requirement.binding.per_item
              requirement.binding.wildcard_variables requirement.condition items parent_items aliases
              path1 container count (⟨0, by decide⟩ : Std.Usize) B hmsg hB hkey hgoodItems hloop)
          h
    · rw [ite_eq_right hpi] at h
      exact collect_nonper_branch_preserves message requirement operation items parent_items
        aliases B hmsg hB hkey hgoodOp hgoodItems h


private theorem permission_clone_eq {permission p : descriptor.Permission}
    (h : descriptor.Permission.Insts.CoreCloneClone.clone permission = .ok p) :
    p = permission := by
  rw [RequestShape.permission_clone_id] at h
  exact (Result.ok.inj h).symm

private theorem maybe_push_guard_props
    (fields : Slice guards.Field) (paths : Slice name.Text)
    (index : Std.Usize) (guards1 : alloc.vec.Vec descriptor.Permission)
    (hkeys : FieldsGuardKeysBound fields)
    (_hidx : index.val < fields.val.length)
    {guards2 : alloc.vec.Vec descriptor.Permission}
    (h : guards.maybe_push_guard fields index paths guards1 = .ok guards2)
    (hgood : PermListKeysBound guards1.val) :
    PermListKeysBound guards2.val ∧ guards2.val.length ≤ guards1.val.length + 1 := by
  unfold guards.maybe_push_guard at h
  obtain ⟨f, hf, h⟩ := bind_ok_decomp h
  have hfmem : f ∈ fields.val := by
    rcases Slice.index_usize_eq_ok_iff.mp hf with ⟨_, hx⟩
    rw [← hx]
    exact List.getElem_mem (by
      rcases Slice.index_usize_eq_ok_iff.mp hf with ⟨hlt, _⟩
      exact hlt)
  by_cases hout : f.output_only = true
  · rw [ite_eq_left hout] at h
    injection h with hEq
    subst hEq
    exact ⟨hgood, by simp⟩
  · rw [ite_eq_right hout] at h
    obtain ⟨b, hb, h⟩ := bind_ok_decomp h
    by_cases hbtrue : b = true
    · rw [ite_eq_left hbtrue] at h
      cases hg : f.guard with
      | none =>
        rw [hg] at h
        injection h with hEq
        subst hEq
        exact ⟨hgood, by simp⟩
      | some permission =>
        rw [hg] at h
        obtain ⟨b1, hb1, h⟩ := bind_ok_decomp h
        by_cases hb1true : b1 = true
        · rw [ite_eq_left hb1true] at h
          obtain ⟨b2, hb2, h⟩ := bind_ok_decomp h
          by_cases hb2true : b2 = true
          · rw [ite_eq_left hb2true] at h
            injection h with hEq
            subst hEq
            exact ⟨hgood, by simp⟩
          · rw [ite_eq_right hb2true] at h
            obtain ⟨p, hp, hpush⟩ := bind_ok_decomp h
            have hpeq : p = permission := permission_clone_eq hp
            rw [hpeq] at hpush
            rw [alloc.vec.Vec.push_eq_ok_iff] at hpush
            refine ⟨?_, ?_⟩
            · intro q hq
              rw [hpush] at hq
              simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
              rcases hq with hq | hqEq
              · exact hgood q hq
              · rw [hqEq]
                exact hkeys f hfmem _ hg
            · rw [hpush]
              simp
        · rw [ite_eq_right hb1true] at h
          injection h with hEq
          subst hEq
          exact ⟨hgood, by simp⟩
    · rw [ite_eq_right hbtrue] at h
      injection h with hEq
      subst hEq
      exact ⟨hgood, by simp⟩

private theorem triggered_guards_props
    (fields : Slice guards.Field) (paths : Slice name.Text)
    (hkeys : FieldsGuardKeysBound fields)
    {out : alloc.vec.Vec descriptor.Permission}
    (h : guards.triggered_guards fields paths = .ok out) :
    PermListKeysBound out.val ∧ out.val.length ≤ fields.val.length := by
  unfold guards.triggered_guards at h
  unfold guards.triggered_guards_loop at h
  let State := alloc.vec.Vec descriptor.Permission × Std.Usize
  let body : State → Result (ControlFlow State (alloc.vec.Vec descriptor.Permission)) :=
    fun s => guards.triggered_guards_loop.body fields paths s.1 s.2
  let Inv : State → Prop := fun s =>
    PermListKeysBound s.1.val ∧ s.1.val.length ≤ s.2.val ∧ s.2.val ≤ fields.val.length
  let Post : State → alloc.vec.Vec descriptor.Permission → Prop :=
    fun _ out => PermListKeysBound out.val ∧ out.val.length ≤ fields.val.length
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y := by
    intro s y hs hbody
    dsimp [body] at hbody
    unfold guards.triggered_guards_loop.body at hbody
    dsimp only at hbody
    by_cases hlt : s.2 < Slice.len fields
    · rw [ite_eq_left hlt] at hbody
      obtain ⟨guards2, hpush, hrest⟩ := bind_ok_decomp hbody
      obtain ⟨i2, hadd, hfinal⟩ := bind_ok_decomp hrest
      injection hfinal with hEq
      cases hEq
    · rw [ite_eq_right hlt] at hbody
      injection hbody with hEq
      injection hEq with hEq2
      subst y
      refine ⟨hs.1, ?_⟩
      have hle : s.2.val ≤ fields.val.length := hs.2.2
      have hnot : ¬ s.2.val < fields.val.length := hlt
      have hge : fields.val.length ≤ s.2.val := Nat.le_of_not_gt hnot
      have heq : s.2.val = fields.val.length := Nat.le_antisymm hle hge
      omega
  have hcont : ∀ x y, Inv x → body x = .ok (.cont y) → Inv y := by
    intro s y hs hbody
    dsimp [body] at hbody
    unfold guards.triggered_guards_loop.body at hbody
    dsimp only at hbody
    by_cases hlt : s.2 < Slice.len fields
    · rw [ite_eq_left hlt] at hbody
      obtain ⟨guards2, hmp, hrest⟩ := bind_ok_decomp hbody
      obtain ⟨i2, hadd, hfinal⟩ := bind_ok_decomp hrest
      injection hfinal with hEq
      injection hEq with hy
      subst y
      have hidx : s.2.val < fields.val.length := hlt
      have hsafe : s.2.val + 1 < UScalarTy.Usize.size := by
        have hb := fields.bound
        omega
      have hi2val : i2.val = s.2.val + 1 := by
        have hadd' := hadd
        rw [UScalar.add_of_lt s.2 (⟨1, by decide⟩ : Std.Usize) hsafe] at hadd'
        injection hadd' with hEq2
        rw [← hEq2]
      obtain ⟨hkeys2, hlen2⟩ := maybe_push_guard_props fields paths s.2 s.1 hkeys hidx hmp hs.1
      refine ⟨hkeys2, ?_, ?_⟩
      · dsimp only
        rw [hi2val]
        omega
      · dsimp only
        rw [hi2val]
        omega
    · rw [ite_eq_right hlt] at hbody
      injection hbody with hEq
      cases hEq
  have hloop : loop body (alloc.vec.Vec.new descriptor.Permission,
      (⟨0, by decide⟩ : Std.Usize)) = .ok out := by
    simpa [body] using h
  have hinit : Inv (alloc.vec.Vec.new descriptor.Permission, (⟨0, by decide⟩ : Std.Usize)) := by
    refine ⟨?_, by simp, by simp⟩
    intro p hp
    simp at hp
  rcases loop_ok_post (body := body) (Inv := Inv) (Post := Post)
      (hdone := hdone) (hcont := hcont) (hloop := hloop) (hx := hinit) with
    ⟨z, hz, hzbody, hpost⟩
  exact hpost


private theorem select_trigger_goal
    (writer : guards.Writer) (hkeys : FieldsGuardKeysBound writer.fields)
    (normalized_paths : alloc.vec.Vec name.Text) (invalid : Bool)
    {writes : guards.Writes}
    (h : (do
      let guards1 ← guards.triggered_guards writer.fields normalized_paths
      Result.ok ({ paths := normalized_paths, guards := guards1, invalid := invalid } : guards.Writes)) =
        .ok writes) :
    PermListKeysBound writes.guards.val ∧
      writes.guards.val.length ≤ writer.fields.val.length := by
  obtain ⟨guards1, htrig, hfinal⟩ := bind_ok_decomp h
  injection hfinal with hEq
  cases hEq
  exact triggered_guards_props writer.fields normalized_paths hkeys htrig

private theorem writer_select_shape (writer : guards.Writer) (selection : guards.Selection)
    (hkeys : FieldsGuardKeysBound writer.fields)
    {writes : guards.Writes}
    (h : guards.Writer.select writer selection = .ok writes) :
    PermListKeysBound writes.guards.val ∧
      writes.guards.val.length ≤ writer.fields.val.length := by
  unfold guards.Writer.select at h
  dsimp only at h
  simp only [bind_ok] at h
  repeat'
    first
    | split at h
    | exact select_trigger_goal writer hkeys _ _ h
    | (obtain ⟨x, hx, h⟩ := bind_ok_decomp h)

private theorem tuple5_eq {α β γ δ ε : Type} {a1 a2 : α} {b1 b2 : β}
    {c1 c2 : γ} {d1 d2 : δ} {e1 e2 : ε}
    (h : (a1, b1, c1, d1, e1) = (a2, b2, c2, d2, e2)) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 ∧ e1 = e2 := by
  injection h with h1 hrest
  injection hrest with h2 hrest
  injection hrest with h3 hrest
  injection hrest with h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem push_writer_check_noop
    (writer : guards.Writer) (is_per_item_req : Bool) (index : Std.Usize)
    (check : request.Check) (operation : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (hcheck : CheckBound check)
    (hgoodOp : OperationGood operation) (hgoodItems : ItemsGood items)
    (hpi : writer.binding.per_item = true)
    {operation' : alloc.vec.Vec request.Check} {items' : alloc.vec.Vec request.Item}
    {parent' : alloc.vec.Vec (Option request.Address)}
    (h : request.push_writer_check writer is_per_item_req index check operation
      items parent_items = .ok (operation', items', parent')) :
    OperationGood operation' ∧ ItemsGood items' ∧ operation' = operation ∧
      operation'.val.length ≤ operation.val.length + 1 := by
  rcases push_writer_check_preserves writer is_per_item_req index check operation items
      parent_items hcheck hgoodOp hgoodItems h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3 hpi, h4⟩

private theorem writer_guard_upsert_preserves
    (message : request.Message) (writer : guards.Writer)
    (p : descriptor.Permission) (supplied : name.Text) (aliases : Slice alias.Alias)
    (is_per_item_req : Bool) (index : Std.Usize) (upsert : Bool)
    (operation1 : alloc.vec.Vec request.Check)
    (items1 : alloc.vec.Vec request.Item)
    (parent_items1 : alloc.vec.Vec (Option request.Address))
    (hsupply : supplied.val.length ≤ flowBound)
    (hkeyP : p.key.val.length ≤ flowBound)
    (hgoodOp : OperationGood operation1) (hgoodItems : ItemsGood items1)
    {w : guards.Write} {b : descriptor.Binding}
    {operation2 : alloc.vec.Vec request.Check}
    {items2 : alloc.vec.Vec request.Item}
    {parents2 : alloc.vec.Vec (Option request.Address)}
    (h : (if upsert then do
      let (w1, b1) ←
        match writer.operation with
        | guards.Write.Create => Result.ok (guards.Write.Create, false)
        | guards.Write.Update => Result.ok (guards.Write.Update, true)
        | guards.Write.Replace => Result.ok (guards.Write.Replace, true)
      let (b2, v, v1, v2) ←
        if b1 then do
          let (t, v3, v4, v5) ←
            match writer.binding.target with
            | descriptor.Target.Root =>
                Result.ok (descriptor.Target.Root, operation1, items1, parent_items1)
            | descriptor.Target.Resource path => do
                let t1 ← name.Text.Insts.CoreCloneClone.clone path
                let v6 ← alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone writer.binding.patterns
                let v7 ← alloc.vec.CloneVec.clone name.Text.Insts.CoreCloneClone writer.binding.wildcard_variables
                let parent_check ← request.bind_one message { writer.binding with target := descriptor.Target.ParentOf t1, patterns := v6, wildcard_variables := v7 } p supplied aliases
                let (operation3, items3, parent_items3) ← request.push_writer_check { writer with operation := w1 } is_per_item_req index parent_check operation1 items1 parent_items1
                Result.ok (writer.binding.target, operation3, items3, parent_items3)
            | descriptor.Target.Parent _ =>
                Result.ok (writer.binding.target, operation1, items1, parent_items1)
            | descriptor.Target.ParentOf _ =>
                Result.ok (writer.binding.target, operation1, items1, parent_items1)
          Result.ok ({ writer.binding with target := t }, v3, v4, v5)
        else Result.ok (writer.binding, operation1, items1, parent_items1)
      Result.ok (w1, b2, v, v1, v2)
    else Result.ok (writer.operation, writer.binding, operation1, items1, parent_items1))
      = .ok (w, b, operation2, items2, parents2)) :
    OperationGood operation2 ∧ ItemsGood items2 ∧
      operation2.val.length ≤ operation1.val.length + 1 ∧
      (writer.binding.per_item = true → operation2 = operation1) ∧
      b.per_item = writer.binding.per_item := by
  by_cases hu : upsert = true
  · rw [ite_eq_left hu] at h
    cases wo : writer.operation with
    | Create =>
      simp only [wo, bind_ok] at h
      injection h with hEq
      rcases tuple5_eq hEq with ⟨_, hb, hop, hit, _⟩
      subst hop
      subst hit
      subst hb
      refine ⟨hgoodOp, hgoodItems, ?_, ?_, ?_⟩
      · simp
      · intro _; rfl
      · rfl
    | Update =>
      simp only [wo, bind_ok] at h
      cases ht : writer.binding.target with
      | Root =>
        simp only [ht] at h
        injection h with hEq
        rcases tuple5_eq hEq with ⟨_, hb, hop, hit, _⟩
        subst hop; subst hit; subst hb
        refine ⟨hgoodOp, hgoodItems, ?_, ?_, ?_⟩
        · simp
        · intro _; rfl
        · rfl
      | Resource path =>
        simp only [ht] at h
        obtain ⟨t1, ht1, h⟩ := bind_ok_decomp h
        obtain ⟨v6, hv6, h⟩ := bind_ok_decomp h
        obtain ⟨v7, hv7, h⟩ := bind_ok_decomp h
        obtain ⟨parent_check, hpc, h⟩ := bind_ok_decomp h
        obtain ⟨⟨op3, it3, par3⟩, hpush, h⟩ := bind_ok_decomp h
        injection h with hEq
        rcases tuple5_eq hEq with ⟨_, hb, hop, hit, _⟩
        subst hop; subst hit; subst hb
        have hpcBound : CheckBound parent_check :=
          checkBound_of_bind_one message
            { writer.binding with target := descriptor.Target.ParentOf t1, patterns := v6, wildcard_variables := v7 }
            p supplied aliases hsupply hkeyP hpc
        obtain ⟨hopGood, hitGood, hopNoop, hopLen⟩ :=
          push_writer_check_preserves { writer with operation := guards.Write.Update }
            is_per_item_req index parent_check operation1 items1 parent_items1
            hpcBound hgoodOp hgoodItems hpush
        refine ⟨hopGood, hitGood, ?_, ?_, ?_⟩
        · simpa using hopLen
        · intro hp
          have hp' : ({ writer with operation := guards.Write.Update } : guards.Writer).binding.per_item = true := hp
          simpa using hopNoop hp'
        · rfl
      | Parent a =>
        simp only [ht] at h
        injection h with hEq
        rcases tuple5_eq hEq with ⟨_, hb, hop, hit, _⟩
        subst hop; subst hit; subst hb
        refine ⟨hgoodOp, hgoodItems, ?_, ?_, ?_⟩
        · simp
        · intro _; rfl
        · rfl
      | ParentOf a =>
        simp only [ht] at h
        injection h with hEq
        rcases tuple5_eq hEq with ⟨_, hb, hop, hit, _⟩
        subst hop; subst hit; subst hb
        refine ⟨hgoodOp, hgoodItems, ?_, ?_, ?_⟩
        · simp
        · intro _; rfl
        · rfl
    | Replace =>
      simp only [wo, bind_ok] at h
      cases ht : writer.binding.target with
      | Root =>
        simp only [ht] at h
        injection h with hEq
        rcases tuple5_eq hEq with ⟨_, hb, hop, hit, _⟩
        subst hop; subst hit; subst hb
        refine ⟨hgoodOp, hgoodItems, ?_, ?_, ?_⟩
        · simp
        · intro _; rfl
        · rfl
      | Resource path =>
        simp only [ht] at h
        obtain ⟨t1, ht1, h⟩ := bind_ok_decomp h
        obtain ⟨v6, hv6, h⟩ := bind_ok_decomp h
        obtain ⟨v7, hv7, h⟩ := bind_ok_decomp h
        obtain ⟨parent_check, hpc, h⟩ := bind_ok_decomp h
        obtain ⟨⟨op3, it3, par3⟩, hpush, h⟩ := bind_ok_decomp h
        injection h with hEq
        rcases tuple5_eq hEq with ⟨_, hb, hop, hit, _⟩
        subst hop; subst hit; subst hb
        have hpcBound : CheckBound parent_check :=
          checkBound_of_bind_one message
            { writer.binding with target := descriptor.Target.ParentOf t1, patterns := v6, wildcard_variables := v7 }
            p supplied aliases hsupply hkeyP hpc
        obtain ⟨hopGood, hitGood, hopNoop, hopLen⟩ :=
          push_writer_check_preserves { writer with operation := guards.Write.Replace }
            is_per_item_req index parent_check operation1 items1 parent_items1
            hpcBound hgoodOp hgoodItems hpush
        refine ⟨hopGood, hitGood, ?_, ?_, ?_⟩
        · simpa using hopLen
        · intro hp
          have hp' : ({ writer with operation := guards.Write.Replace } : guards.Writer).binding.per_item = true := hp
          simpa using hopNoop hp'
        · rfl
      | Parent a =>
        simp only [ht] at h
        injection h with hEq
        rcases tuple5_eq hEq with ⟨_, hb, hop, hit, _⟩
        subst hop; subst hit; subst hb
        refine ⟨hgoodOp, hgoodItems, ?_, ?_, ?_⟩
        · simp
        · intro _; rfl
        · rfl
      | ParentOf a =>
        simp only [ht] at h
        injection h with hEq
        rcases tuple5_eq hEq with ⟨_, hb, hop, hit, _⟩
        subst hop; subst hit; subst hb
        refine ⟨hgoodOp, hgoodItems, ?_, ?_, ?_⟩
        · simp
        · intro _; rfl
        · rfl
  · rw [ite_eq_right hu] at h
    injection h with hEq
    rcases tuple5_eq hEq with ⟨_, hb, hop, hit, _⟩
    subst hop; subst hit; subst hb
    refine ⟨hgoodOp, hgoodItems, ?_, ?_, ?_⟩
    · simp
    · intro _; rfl
    · rfl


private theorem done_after_cont_absurd {α β : Type} {x : α} {y : β}
    (h : Result.ok (ControlFlow.cont x : ControlFlow α β) =
      Result.ok (ControlFlow.done y)) : False := by
  injection h with hEq
  cases hEq

private abbrev WriterOut := alloc.vec.Vec request.Check ×
  alloc.vec.Vec request.Item × alloc.vec.Vec (Option request.Address)

private abbrev WriterState5 := guards.Writer × alloc.vec.Vec request.Check ×
  alloc.vec.Vec request.Item × alloc.vec.Vec (Option request.Address) × Std.Usize

private theorem writer_guard_finish_inv
    (writer0 : guards.Writer) (operation0 : alloc.vec.Vec request.Check)
    (guards1 : Slice descriptor.Permission) (j : Std.Usize)
    (hjlt : j.val < guards1.val.length)
    {writer : guards.Writer} {operation : alloc.vec.Vec request.Check}
    {items : alloc.vec.Vec request.Item}
    {parent_items : alloc.vec.Vec (Option request.Address)}
    (hpi : writer.binding.per_item = writer0.binding.per_item)
    (hgoodOp : OperationGood operation) (hgoodItems : ItemsGood items)
    (hlenNext : operation.val.length ≤ operation0.val.length + 2 * (j.val + 1))
    (hnoop : writer.binding.per_item = true → operation = operation0)
    {y : WriterState5}
    (h : (do
      let j1 ← j + (⟨1, by decide⟩ : Std.Usize)
      Result.ok (ControlFlow.cont (writer, operation, items, parent_items, j1) :
        ControlFlow WriterState5 WriterOut)) =
        Result.ok (ControlFlow.cont y : ControlFlow WriterState5 WriterOut)) :
    OperationGood y.2.1 ∧ ItemsGood y.2.2.1 ∧
      y.1.binding.per_item = writer0.binding.per_item ∧
      y.2.1.val.length ≤ operation0.val.length + 2 * y.2.2.2.2.val ∧
      (y.1.binding.per_item = true → y.2.1 = operation0) ∧
      y.2.2.2.2.val ≤ guards1.val.length := by
  obtain ⟨j1, hj, hfinal⟩ := bind_ok_decomp h
  injection hfinal with hEq
  injection hEq with hy
  subst y
  have hj1val : j1.val = j.val + 1 := by
    have hj' := hj
    have hsafe : j.val + 1 < UScalarTy.Usize.size := by
      have hb := guards1.bound
      omega
    rw [UScalar.add_of_lt j (⟨1, by decide⟩ : Std.Usize) hsafe] at hj'
    injection hj' with hE
    rw [← hE]
  refine ⟨hgoodOp, hgoodItems, hpi, ?_, ?_, ?_⟩
  · change operation.val.length ≤ operation0.val.length + 2 * j1.val
    rw [hj1val]
    exact hlenNext
  · intro hp
    have hp' : writer.binding.per_item = true := by simpa using hp
    exact hnoop hp' 
  · change j1.val ≤ guards1.val.length
    rw [hj1val]
    omega

private theorem apply_writer_guards_loop_preserves
    (message : request.Message) (writer0 : guards.Writer) (index : Std.Usize)
    (upsert : Bool) (guards1 : Slice descriptor.Permission) (supplied : name.Text)
    (operation0 : alloc.vec.Vec request.Check)
    (items0 : alloc.vec.Vec request.Item)
    (parent_items0 : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (is_per_item_req : Bool) (j : Std.Usize)
    (hj0 : j.val ≤ guards1.val.length)
    (hkeys : PermListKeysBound guards1.val)
    (hsupply : supplied.val.length ≤ flowBound)
    (hgoodOp : OperationGood operation0) (hgoodItems : ItemsGood items0)
    {operation' : alloc.vec.Vec request.Check}
    {items' : alloc.vec.Vec request.Item}
    {parents' : alloc.vec.Vec (Option request.Address)}
    (h : request.apply_writer_guards_loop message writer0 index upsert guards1 supplied
      operation0 items0 parent_items0 aliases is_per_item_req j =
      .ok (operation', items', parents')) :
    OperationGood operation' ∧ ItemsGood items' ∧
      operation'.val.length ≤ operation0.val.length + 2 * guards1.val.length ∧
      (writer0.binding.per_item = true → operation' = operation0) := by
  let State := WriterState5
  let ResultTy := WriterOut
  let body : State → Result (ControlFlow State ResultTy) :=
    fun s => request.apply_writer_guards_loop.body message index upsert guards1 supplied
      aliases is_per_item_req s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  let Inv : State → Prop := fun s =>
    OperationGood s.2.1 ∧ ItemsGood s.2.2.1 ∧
      s.1.binding.per_item = writer0.binding.per_item ∧
      s.2.1.val.length ≤ operation0.val.length + 2 * s.2.2.2.2.val ∧
      (s.1.binding.per_item = true → s.2.1 = operation0) ∧
      s.2.2.2.2.val ≤ guards1.val.length
  let Post : State → ResultTy → Prop := fun _ out =>
    OperationGood out.1 ∧ ItemsGood out.2.1 ∧
      out.1.val.length ≤ operation0.val.length + 2 * guards1.val.length ∧
      (writer0.binding.per_item = true → out.1 = operation0)
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y := by
    intro s y hs hbody
    dsimp [body] at hbody
    unfold request.apply_writer_guards_loop.body at hbody
    by_cases hlt : s.2.2.2.2 < Slice.len guards1
    · rw [ite_eq_left hlt] at hbody
      dsimp only at hbody
      repeat'
        first
        | split at hbody
        | (simp only [bind_ok] at hbody
           obtain ⟨j1, hj, hfin⟩ := bind_ok_decomp hbody
           injection hfin with hEq
           cases hEq)
        | (obtain ⟨x, hx, hbody⟩ := bind_ok_decomp hbody)
    · rw [ite_eq_right hlt] at hbody
      injection hbody with hEq
      injection hEq with hy
      subst y
      rcases hs with ⟨hop, hit, hpi, hlen, hnoop, hjle⟩
      have hnot : ¬ s.2.2.2.2.val < guards1.val.length := hlt
      have hjeq : s.2.2.2.2.val = guards1.val.length :=
        Nat.le_antisymm hjle (Nat.le_of_not_gt hnot)
      change OperationGood s.2.1 ∧ ItemsGood s.2.2.1 ∧
        s.2.1.val.length ≤ operation0.val.length + 2 * guards1.val.length ∧
        (writer0.binding.per_item = true → s.2.1 = operation0)
      refine ⟨hop, hit, ?_, ?_⟩
      · rw [← hjeq]; exact hlen
      · intro hp0
        apply hnoop
        rw [hpi]
        exact hp0
  have hcont : ∀ x y, Inv x → body x = .ok (.cont y) → Inv y := by
    intro s y hs hbody
    dsimp [body] at hbody
    unfold request.apply_writer_guards_loop.body at hbody
    by_cases hlt : s.2.2.2.2 < Slice.len guards1
    · rw [ite_eq_left hlt] at hbody
      dsimp only at hbody
      obtain ⟨p, hp, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨check, hcheck, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨⟨op1, it1, par1⟩, hpush, hbody⟩ := bind_ok_decomp hbody
      have hpmem : p ∈ guards1.val := by
        rcases Slice.index_usize_eq_ok_iff.mp hp with ⟨hltp, hxp⟩
        rw [← hxp]
        exact List.getElem_mem hltp
      have hkeyP : p.key.val.length ≤ flowBound := hkeys p hpmem
      have hcheckBound : CheckBound check :=
        checkBound_of_bind_one message s.1.binding p supplied aliases
          hsupply hkeyP hcheck
      rcases hs with ⟨hstateOp, hstateItems, hpiState, hlenState, hnoopState, hjle⟩
      obtain ⟨hop1, hit1, hnoop1, hlen1⟩ :=
        push_writer_check_preserves s.1 is_per_item_req index check s.2.1 s.2.2.1
          s.2.2.2.1 hcheckBound hstateOp hstateItems hpush
      have hidx : s.2.2.2.2.val < guards1.val.length := hlt
      by_cases hu : upsert = true
      · rw [ite_eq_left hu] at hbody
        cases wo : s.1.operation with
        | Create =>
          simp only [wo, bind_ok] at hbody
          refine writer_guard_finish_inv writer0 operation0 guards1 s.2.2.2.2 hidx
            (by simpa using hpiState) hop1 hit1 ?_ ?_ hbody
          · omega
          · intro hpNew
            have hpOld : s.1.binding.per_item = true := by simpa using hpNew
            exact (hnoop1 hpOld).trans (hnoopState hpOld)
        | Update =>
          simp only [wo, bind_ok] at hbody
          cases ht : s.1.binding.target with
          | Root =>
            simp only [ht] at hbody
            refine writer_guard_finish_inv writer0 operation0 guards1 s.2.2.2.2 hidx
              (by simpa using hpiState) hop1 hit1 ?_ ?_ hbody
            · omega
            · intro hpNew
              have hpOld : s.1.binding.per_item = true := by simpa using hpNew
              exact (hnoop1 hpOld).trans (hnoopState hpOld)
          | Resource path =>
            simp only [ht] at hbody
            obtain ⟨t1, ht1, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨v6, hv6, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨v7, hv7, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨parent_check, hpc, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨⟨op3, it3, par3⟩, hpush2, hbody⟩ := bind_ok_decomp hbody
            have hpcBound : CheckBound parent_check :=
              checkBound_of_bind_one message
                { s.1.binding with target := descriptor.Target.ParentOf t1, patterns := v6, wildcard_variables := v7 }
                p supplied aliases hsupply hkeyP hpc
            obtain ⟨hop3, hit3, hnoop3, hlen3⟩ :=
              push_writer_check_preserves { s.1 with operation := guards.Write.Update }
                is_per_item_req index parent_check op1 it1 par1 hpcBound hop1 hit1 hpush2
            refine writer_guard_finish_inv writer0 operation0 guards1 s.2.2.2.2 hidx
              (by simpa using hpiState) hop3 hit3 ?_ ?_ hbody
            · omega
            · intro hpNew
              have hpOld : s.1.binding.per_item = true := by simpa using hpNew
              have hpWriter : ({ s.1 with operation := guards.Write.Update } : guards.Writer).binding.per_item = true := by simpa using hpOld
              exact (hnoop3 hpWriter).trans ((hnoop1 hpOld).trans (hnoopState hpOld))
          | Parent a =>
            simp only [ht] at hbody
            refine writer_guard_finish_inv writer0 operation0 guards1 s.2.2.2.2 hidx
              (by simpa using hpiState) hop1 hit1 ?_ ?_ hbody
            · omega
            · intro hpNew
              have hpOld : s.1.binding.per_item = true := by simpa using hpNew
              exact (hnoop1 hpOld).trans (hnoopState hpOld)
          | ParentOf a =>
            simp only [ht] at hbody
            refine writer_guard_finish_inv writer0 operation0 guards1 s.2.2.2.2 hidx
              (by simpa using hpiState) hop1 hit1 ?_ ?_ hbody
            · omega
            · intro hpNew
              have hpOld : s.1.binding.per_item = true := by simpa using hpNew
              exact (hnoop1 hpOld).trans (hnoopState hpOld)
        | Replace =>
          simp only [wo, bind_ok] at hbody
          cases ht : s.1.binding.target with
          | Root =>
            simp only [ht] at hbody
            refine writer_guard_finish_inv writer0 operation0 guards1 s.2.2.2.2 hidx
              (by simpa using hpiState) hop1 hit1 ?_ ?_ hbody
            · omega
            · intro hpNew
              have hpOld : s.1.binding.per_item = true := by simpa using hpNew
              exact (hnoop1 hpOld).trans (hnoopState hpOld)
          | Resource path =>
            simp only [ht] at hbody
            obtain ⟨t1, ht1, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨v6, hv6, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨v7, hv7, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨parent_check, hpc, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨⟨op3, it3, par3⟩, hpush2, hbody⟩ := bind_ok_decomp hbody
            have hpcBound : CheckBound parent_check :=
              checkBound_of_bind_one message
                { s.1.binding with target := descriptor.Target.ParentOf t1, patterns := v6, wildcard_variables := v7 }
                p supplied aliases hsupply hkeyP hpc
            obtain ⟨hop3, hit3, hnoop3, hlen3⟩ :=
              push_writer_check_preserves { s.1 with operation := guards.Write.Replace }
                is_per_item_req index parent_check op1 it1 par1 hpcBound hop1 hit1 hpush2
            refine writer_guard_finish_inv writer0 operation0 guards1 s.2.2.2.2 hidx
              (by simpa using hpiState) hop3 hit3 ?_ ?_ hbody
            · omega
            · intro hpNew
              have hpOld : s.1.binding.per_item = true := by simpa using hpNew
              have hpWriter : ({ s.1 with operation := guards.Write.Replace } : guards.Writer).binding.per_item = true := by simpa using hpOld
              exact (hnoop3 hpWriter).trans ((hnoop1 hpOld).trans (hnoopState hpOld))
          | Parent a =>
            simp only [ht] at hbody
            refine writer_guard_finish_inv writer0 operation0 guards1 s.2.2.2.2 hidx
              (by simpa using hpiState) hop1 hit1 ?_ ?_ hbody
            · omega
            · intro hpNew
              have hpOld : s.1.binding.per_item = true := by simpa using hpNew
              exact (hnoop1 hpOld).trans (hnoopState hpOld)
          | ParentOf a =>
            simp only [ht] at hbody
            refine writer_guard_finish_inv writer0 operation0 guards1 s.2.2.2.2 hidx
              (by simpa using hpiState) hop1 hit1 ?_ ?_ hbody
            · omega
            · intro hpNew
              have hpOld : s.1.binding.per_item = true := by simpa using hpNew
              exact (hnoop1 hpOld).trans (hnoopState hpOld)
      · rw [ite_eq_right hu] at hbody
        simp only [bind_ok] at hbody
        refine writer_guard_finish_inv writer0 operation0 guards1 s.2.2.2.2 hidx
          (by simpa using hpiState) hop1 hit1 ?_ ?_ hbody
        · omega
        · intro hpNew
          have hpOld : s.1.binding.per_item = true := by simpa using hpNew
          exact (hnoop1 hpOld).trans (hnoopState hpOld)
    · rw [ite_eq_right hlt] at hbody
      injection hbody with hEq
      cases hEq
  have hloop : loop body (writer0, operation0, items0, parent_items0, j) =
      .ok (operation', items', parents') := by
    unfold request.apply_writer_guards_loop at h
    exact h
  have hinit : Inv (writer0, operation0, items0, parent_items0, j) := by
    refine ⟨hgoodOp, hgoodItems, rfl, ?_, ?_, hj0⟩
    · dsimp only
      omega
    · intro _; rfl
  rcases loop_ok_post (body := body) (Inv := Inv) (Post := Post)
      (hdone := hdone) (hcont := hcont) (hloop := hloop) (hx := hinit) with
    ⟨z, hz, hzbody, hpost⟩
  exact hpost


private theorem apply_writer_guards_loop_solver
    (message : request.Message)
    (writer : guards.Writer) (index : Std.Usize) (upsert : Bool)
    (guards1 : Slice descriptor.Permission) (supplied : name.Text)
    (operation : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias)
    (hkeys : PermListKeysBound guards1.val)
    (hsupply : supplied.val.length ≤ flowBound)
    (hgoodOp : OperationGood operation) (hgoodItems : ItemsGood items)
    (is_per_item_req : Bool)
    {operation' : alloc.vec.Vec request.Check}
    {items' : alloc.vec.Vec request.Item}
    {parents' : alloc.vec.Vec (Option request.Address)}
    (h : request.apply_writer_guards_loop message writer index upsert guards1 supplied
      operation items parent_items aliases is_per_item_req (⟨0, by decide⟩ : Std.Usize) =
      .ok (operation', items', parents')) :
    OperationGood operation' ∧ ItemsGood items' ∧
      operation'.val.length ≤ operation.val.length + 2 * guards1.val.length ∧
      (writer.binding.per_item = true → operation' = operation) := by
  exact apply_writer_guards_loop_preserves message writer index upsert guards1 supplied
    operation items parent_items aliases is_per_item_req (⟨0, by decide⟩ : Std.Usize)
    (by simp) hkeys hsupply hgoodOp hgoodItems h

private theorem apply_writer_guards_preserves
    (message : request.Message) (method : descriptor.Method)
    (writer : guards.Writer) (index : Std.Usize) (upsert : Bool)
    (guards1 : Slice descriptor.Permission) (supplied : name.Text)
    (operation : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias)
    (hkeys : PermListKeysBound guards1.val)
    (hsupply : supplied.val.length ≤ flowBound)
    (hgoodOp : OperationGood operation) (hgoodItems : ItemsGood items)
    {operation' : alloc.vec.Vec request.Check}
    {items' : alloc.vec.Vec request.Item}
    {parents' : alloc.vec.Vec (Option request.Address)}
    (h : request.apply_writer_guards message method writer index upsert guards1 supplied
      operation items parent_items aliases = .ok (operation', items', parents')) :
    OperationGood operation' ∧ ItemsGood items' ∧
      operation'.val.length ≤ operation.val.length + 2 * guards1.val.length ∧
      (writer.binding.per_item = true → operation' = operation) := by
  unfold request.apply_writer_guards at h
  dsimp only at h
  simp only [bind_ok] at h
  repeat'
    first
    | split at h
    | exact apply_writer_guards_loop_solver message writer index upsert guards1
        supplied operation items parent_items aliases hkeys hsupply hgoodOp hgoodItems _ h
    | (obtain ⟨x, hx, h⟩ := bind_ok_decomp h)

private abbrev StepResult := Bool × alloc.vec.Vec request.Check ×
  alloc.vec.Vec request.Item × alloc.vec.Vec (Option request.Address)

private theorem apply_writer_step_preserves
    (message : request.Message) (method : descriptor.Method) (index : Std.Usize)
    (operation : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (B : Nat)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hbound : ServerCapacity.MethodBound method)
    (hgoodOp : OperationGood operation) (hgoodItems : ItemsGood items)
    {invalid : Bool} {operation' : alloc.vec.Vec request.Check}
    {items' : alloc.vec.Vec request.Item}
    {parents' : alloc.vec.Vec (Option request.Address)}
    (h : request.apply_writer_step message method index operation items
      parent_items aliases = .ok (invalid, operation', items', parents')) :
    OperationGood operation' ∧ ItemsGood items' ∧
      (match method.writer with
       | none => operation' = operation
       | some writer =>
          (writer.binding.per_item = true → operation' = operation) ∧
          (writer.binding.per_item = false →
            operation'.val.length ≤ operation.val.length + 2 * writer.fields.val.length)) := by
  unfold request.apply_writer_step at h
  cases hw : method.writer with
  | none =>
    simp only [hw] at h
    injection h with hEq
    cases hEq
    refine ⟨hgoodOp, hgoodItems, rfl⟩
  | some writer =>
    simp only [hw] at h
    obtain ⟨selection, hsel, h⟩ := bind_ok_decomp h
    obtain ⟨writes, hwrites, h⟩ := bind_ok_decomp h
    obtain ⟨supplied, hsup, h⟩ := bind_ok_decomp h
    obtain ⟨out, hguards, hfinal⟩ := bind_ok_decomp h
    rcases out with ⟨op1, it1, par1⟩
    dsimp only at hfinal
    injection hfinal with hEq
    cases hEq
    have hfieldKeys : FieldsGuardKeysBound writer.fields := by
      intro f hf q hq
      have hbound' := hbound.2
      rw [hw] at hbound'
      have hf' := hbound' f hf
      rw [hq] at hf'
      exact hf' 
    obtain ⟨hwriteKeys, hwriteLen⟩ :=
      writer_select_shape writer selection hfieldKeys hwrites
    have hsupply : supplied.val.length ≤ flowBound := by
      exact Nat.le_trans (writer_target_supplied_bound message writer index B hmsg hsup) hB
    obtain ⟨hopGood, hitGood, hlen, hnoop⟩ :=
      apply_writer_guards_preserves message method writer index selection.upsert
        (alloc.vec.Vec.deref writes.guards) supplied operation items parent_items
        aliases hwriteKeys hsupply hgoodOp hgoodItems hguards
    refine ⟨hopGood, hitGood, ?_, ?_⟩
    · exact hnoop
    · intro hpFalse
      have hlen' : operation'.val.length ≤ operation.val.length + 2 * writes.guards.val.length := hlen
      have hlen'' : 2 * writes.guards.val.length ≤ 2 * writer.fields.val.length := by omega
      omega


private abbrev WriterLoopState := alloc.vec.Vec request.Check × alloc.vec.Vec request.Item ×
  alloc.vec.Vec (Option request.Address) × Bool × Std.Usize

private abbrev WriterLoopOut := Bool × alloc.vec.Vec request.Check ×
  alloc.vec.Vec request.Item × alloc.vec.Vec (Option request.Address)

private theorem apply_writer_preserves
    (message : request.Message) (method : descriptor.Method)
    (operation : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (B : Nat)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hbound : ServerCapacity.MethodBound method)
    (hgoodOp : OperationGood operation) (hgoodItems : ItemsGood items)
    {invalid : Bool} {operation' : alloc.vec.Vec request.Check}
    {items' : alloc.vec.Vec request.Item}
    {parents' : alloc.vec.Vec (Option request.Address)}
    (h : request.apply_writer message method operation items parent_items aliases =
      .ok (invalid, operation', items', parents')) :
    OperationGood operation' ∧ ItemsGood items' ∧
      (match method.writer with
       | none => operation' = operation
       | some writer =>
          operation'.val.length ≤ operation.val.length + 2 * writer.fields.val.length ∧
          (writer.binding.per_item = true → operation' = operation)) := by
  unfold request.apply_writer at h
  cases hw : method.writer with
  | none =>
    simp only [hw] at h
    injection h with hEq
    cases hEq
    exact ⟨hgoodOp, hgoodItems, rfl⟩
  | some writer =>
    simp only [hw] at h
    obtain ⟨count, hcount, h⟩ := bind_ok_decomp h
    cases hp : writer.binding.per_item with
    | true =>
      let State := WriterLoopState
      let Out := WriterLoopOut
      let body : State → Result (ControlFlow State Out) :=
        fun s => request.apply_writer_loop.body message method.rpc method.input
          method.disposition method.effect method.requirements method.address method.batch
          method.item_filter method.server_streaming method.writer aliases count
          s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
      let Inv : State → Prop := fun s =>
        OperationGood s.1 ∧ ItemsGood s.2.1 ∧ s.1 = operation
      let Post : State → Out → Prop := fun _ out =>
        OperationGood out.2.1 ∧ ItemsGood out.2.2.1 ∧ out.2.1 = operation
      have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y := by
        intro s y hs hbody
        dsimp [body] at hbody
        unfold request.apply_writer_loop.body at hbody
        by_cases hlt : s.2.2.2.2 < count
        · rw [ite_eq_left hlt] at hbody
          dsimp only at hbody
          obtain ⟨step, hstep, hbody⟩ := bind_ok_decomp hbody
          rcases step with ⟨b1, op1, it1, par1⟩
          by_cases hb1 : b1 = true
          · rw [ite_eq_left hb1] at hbody
            simp only [bind_ok] at hbody
            obtain ⟨_, _, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            cases hEq
          · rw [ite_eq_right hb1] at hbody
            simp only [bind_ok] at hbody
            obtain ⟨_, _, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            cases hEq
        · rw [ite_eq_right hlt] at hbody
          injection hbody with hEq
          injection hEq with hy
          subst y
          rcases hs with ⟨hop, hit, hopEq⟩
          change OperationGood s.1 ∧ ItemsGood s.2.1 ∧ s.1 = operation
          exact ⟨hop, hit, hopEq⟩
      have hcont : ∀ x y, Inv x → body x = .ok (.cont y) → Inv y := by
        intro s y hs hbody
        dsimp [body] at hbody
        unfold request.apply_writer_loop.body at hbody
        by_cases hlt : s.2.2.2.2 < count
        · rw [ite_eq_left hlt] at hbody
          dsimp only at hbody
          obtain ⟨step, hstep, hbody⟩ := bind_ok_decomp hbody
          rcases step with ⟨b1, op1, it1, par1⟩
          have hstepProps := apply_writer_step_preserves message method s.2.2.2.2
            s.1 s.2.1 s.2.2.1 aliases B hmsg hB hbound hs.1 hs.2.1 hstep
          simp only [hw] at hstepProps
          obtain ⟨hop1, hit1, hnoop, _⟩ := hstepProps
          have hopEq : op1 = operation := by
            rcases hs with ⟨_, _, hopEq0⟩
            have htrue : writer.binding.per_item = true := hp
            exact (hnoop htrue).trans hopEq0
          by_cases hb1 : b1 = true
          · rw [ite_eq_left hb1] at hbody
            simp only [bind_ok] at hbody
            obtain ⟨_, _, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            injection hEq with hy
            subst y
            change OperationGood op1 ∧ ItemsGood it1 ∧ op1 = operation
            exact ⟨hop1, hit1, hopEq⟩
          · rw [ite_eq_right hb1] at hbody
            simp only [bind_ok] at hbody
            obtain ⟨_, _, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            injection hEq with hy
            subst y
            change OperationGood op1 ∧ ItemsGood it1 ∧ op1 = operation
            exact ⟨hop1, hit1, hopEq⟩
        · rw [ite_eq_right hlt] at hbody
          injection hbody with hEq
          cases hEq
      have hloop : loop body (operation, items, parent_items, false,
          (⟨0, by decide⟩ : Std.Usize)) = .ok (invalid, operation', items', parents') := by
        unfold request.apply_writer_loop at h
        rw [← hw] at h
        exact h
      have hinit : Inv (operation, items, parent_items, false, (⟨0, by decide⟩ : Std.Usize)) :=
        ⟨hgoodOp, hgoodItems, rfl⟩
      rcases loop_ok_post (body := body) (Inv := Inv) (Post := Post)
          (hdone := hdone) (hcont := hcont) (hloop := hloop) (hx := hinit) with
        ⟨z, hz, hzbody, hpost⟩
      rcases hpost with ⟨hop', hit', hopEq⟩
      dsimp only at hop' hit' hopEq
      refine ⟨hop', hit', ?_, ?_⟩
      · rw [hopEq]
        omega
      · intro _; exact hopEq
    | false =>
      have hcountVal : count.val = 1 := by
        unfold request.writer_item_count at hcount
        have hnot : ¬ writer.binding.per_item = true := by simp [hp]
        rw [ite_eq_right hnot] at hcount
        injection hcount with hEq
        rw [← hEq]
      let State := WriterLoopState
      let Out := WriterLoopOut
      let body : State → Result (ControlFlow State Out) :=
        fun s => request.apply_writer_loop.body message method.rpc method.input
          method.disposition method.effect method.requirements method.address method.batch
          method.item_filter method.server_streaming method.writer aliases count
          s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
      let Inv : State → Prop := fun s =>
        OperationGood s.1 ∧ ItemsGood s.2.1 ∧ s.2.2.2.2.val ≤ 1 ∧
          s.1.val.length ≤ operation.val.length +
            2 * (if s.2.2.2.2.val = 0 then 0 else writer.fields.val.length)
      let Post : State → Out → Prop := fun _ out =>
        OperationGood out.2.1 ∧ ItemsGood out.2.2.1 ∧
          out.2.1.val.length ≤ operation.val.length + 2 * writer.fields.val.length
      have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y := by
        intro s y hs hbody
        dsimp [body] at hbody
        unfold request.apply_writer_loop.body at hbody
        by_cases hlt : s.2.2.2.2 < count
        · rw [ite_eq_left hlt] at hbody
          dsimp only at hbody
          obtain ⟨step, hstep, hbody⟩ := bind_ok_decomp hbody
          rcases step with ⟨b1, op1, it1, par1⟩
          by_cases hb1 : b1 = true
          · rw [ite_eq_left hb1] at hbody
            simp only [bind_ok] at hbody
            obtain ⟨_, _, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            cases hEq
          · rw [ite_eq_right hb1] at hbody
            simp only [bind_ok] at hbody
            obtain ⟨_, _, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            cases hEq
        · rw [ite_eq_right hlt] at hbody
          injection hbody with hEq
          injection hEq with hy
          subst y
          rcases hs with ⟨hop, hit, hjle, hlen⟩
          have hnot : ¬ s.2.2.2.2.val < count.val := hlt
          have hidx : s.2.2.2.2.val = 1 := by
            rw [hcountVal] at hnot
            omega
          simp only [hidx, Nat.reduceEqDiff, ite_false] at hlen
          change OperationGood s.1 ∧ ItemsGood s.2.1 ∧
            s.1.val.length ≤ operation.val.length + 2 * writer.fields.val.length
          exact ⟨hop, hit, hlen⟩
      have hcont : ∀ x y, Inv x → body x = .ok (.cont y) → Inv y := by
        intro s y hs hbody
        dsimp [body] at hbody
        unfold request.apply_writer_loop.body at hbody
        by_cases hlt : s.2.2.2.2 < count
        · rw [ite_eq_left hlt] at hbody
          dsimp only at hbody
          obtain ⟨step, hstep, hbody⟩ := bind_ok_decomp hbody
          rcases step with ⟨b1, op1, it1, par1⟩
          rcases hs with ⟨hop0, hit0, hjle, hlen0⟩
          have hstepProps := apply_writer_step_preserves message method s.2.2.2.2
            s.1 s.2.1 s.2.2.1 aliases B hmsg hB hbound hop0 hit0 hstep
          simp only [hw] at hstepProps
          obtain ⟨hop1, hit1, _, hlen1⟩ := hstepProps
          have hidxlt : s.2.2.2.2.val < count.val := hlt
          rw [hcountVal] at hidxlt
          have hidx0 : s.2.2.2.2.val = 0 := by omega
          simp only [hidx0, ite_true] at hlen0
          have hlen1' : op1.val.length ≤ s.1.val.length + 2 * writer.fields.val.length :=
            hlen1 hp
          have finish : ∀ (invalid1 : Bool) (idx1 : Std.Usize),
              ((s.2.2.2.2 + (⟨1, by decide⟩ : Std.Usize)) = Result.ok idx1) →
                Inv (op1, it1, par1, invalid1, idx1) := by
            intro invalid1 idx1 hadd
            have hidx1 : idx1.val = s.2.2.2.2.val + 1 := by
              have hsafe : s.2.2.2.2.val + 1 < UScalarTy.Usize.size := by
                have hb := s.2.2.2.2.bound
                have hcv : count.val < UScalarTy.Usize.size := count.bound
                omega
              have hadd' := hadd
              rw [UScalar.add_of_lt s.2.2.2.2 (⟨1, by decide⟩ : Std.Usize) hsafe] at hadd'
              injection hadd' with hEq2
              rw [← hEq2]
            change OperationGood op1 ∧ ItemsGood it1 ∧ idx1.val ≤ 1 ∧
              op1.val.length ≤ operation.val.length +
                2 * (if idx1.val = 0 then 0 else writer.fields.val.length)
            refine ⟨hop1, hit1, ?_, ?_⟩
            · rw [hidx1, hidx0]
              omega
            · rw [hidx1, hidx0]
              simp only [Nat.reduceEqDiff, ite_false]
              omega
          by_cases hb1 : b1 = true
          · rw [ite_eq_left hb1] at hbody
            simp only [bind_ok] at hbody
            obtain ⟨idx1, hadd, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            injection hEq with hy
            subst y
            exact finish _ idx1 hadd
          · rw [ite_eq_right hb1] at hbody
            simp only [bind_ok] at hbody
            obtain ⟨idx1, hadd, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            injection hEq with hy
            subst y
            exact finish _ idx1 hadd
        · rw [ite_eq_right hlt] at hbody
          injection hbody with hEq
          cases hEq
      have hloop : loop body (operation, items, parent_items, false,
          (⟨0, by decide⟩ : Std.Usize)) = .ok (invalid, operation', items', parents') := by
        unfold request.apply_writer_loop at h
        rw [← hw] at h
        exact h
      have hinit : Inv (operation, items, parent_items, false, (⟨0, by decide⟩ : Std.Usize)) := by
        refine ⟨hgoodOp, hgoodItems, by simp, ?_⟩
        simp
      rcases loop_ok_post (body := body) (Inv := Inv) (Post := Post)
          (hdone := hdone) (hcont := hcont) (hloop := hloop) (hx := hinit) with
        ⟨z, hz, hzbody, hpost⟩
      rcases hpost with ⟨hop', hit', hlen'⟩
      exact ⟨hop', hit', hlen', by intro hb; rw [hp] at hb; cases hb⟩


private abbrev BindLoopState := alloc.vec.Vec request.Check × alloc.vec.Vec request.Item ×
  alloc.vec.Vec (Option request.Address) × Std.Usize

theorem bind_message_with_aliases_loop_preserves
    (message : request.Message) (method : descriptor.Method) (aliases : Slice alias.Alias)
    (operation : alloc.vec.Vec request.Check)
    (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (i : Std.Usize) (B : Nat)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hbound : ServerCapacity.MethodBound method)
    (hgoodOp : OperationGood operation) (hgoodItems : ItemsGood items)
    (hlen0 : operation.val.length ≤ i.val)
    (hi : i.val ≤ method.requirements.val.length)
    {rpc input : name.Text} {disp : descriptor.Disposition}
    {effect : descriptor.MethodEffect}
    {reqs : alloc.vec.Vec descriptor.Requirement}
    {address : Option descriptor.Address} {batch : Option descriptor.Batch}
    {itemFilter : Option descriptor.Permission} {streaming : Bool}
    {writer : Option guards.Writer}
    {outOp : alloc.vec.Vec request.Check} {outItems : alloc.vec.Vec request.Item}
    {outParents : alloc.vec.Vec (Option request.Address)}
    (h : request.bind_message_with_aliases_loop method message aliases operation items
      parent_items i = .ok (rpc, input, disp, effect, reqs, address, batch, itemFilter,
      streaming, writer, outOp, outItems, outParents)) :
    rpc = method.rpc ∧ input = method.input ∧ disp = method.disposition ∧
      effect = method.effect ∧ reqs = method.requirements ∧ address = method.address ∧
      batch = method.batch ∧ itemFilter = method.item_filter ∧
      streaming = method.server_streaming ∧ writer = method.writer ∧
      OperationGood outOp ∧ ItemsGood outItems ∧
      outOp.val.length ≤ method.requirements.val.length := by
  let State := BindLoopState
  let body : State → Result (ControlFlow State
      (name.Text × name.Text × descriptor.Disposition × descriptor.MethodEffect ×
        alloc.vec.Vec descriptor.Requirement × Option descriptor.Address ×
        Option descriptor.Batch × Option descriptor.Permission × Bool ×
        Option guards.Writer × alloc.vec.Vec request.Check ×
        alloc.vec.Vec request.Item × alloc.vec.Vec (Option request.Address))) :=
    fun s => request.bind_message_with_aliases_loop.body method message aliases
      s.1 s.2.1 s.2.2.1 s.2.2.2
  let Inv : State → Prop := fun s =>
    OperationGood s.1 ∧ ItemsGood s.2.1 ∧
      s.1.val.length ≤ s.2.2.2.val ∧ s.2.2.2.val ≤ method.requirements.val.length
  let Post : State → (name.Text × name.Text × descriptor.Disposition × descriptor.MethodEffect ×
        alloc.vec.Vec descriptor.Requirement × Option descriptor.Address ×
        Option descriptor.Batch × Option descriptor.Permission × Bool ×
        Option guards.Writer × alloc.vec.Vec request.Check ×
        alloc.vec.Vec request.Item × alloc.vec.Vec (Option request.Address)) → Prop :=
    fun _ out => out.1 = method.rpc ∧ out.2.1 = method.input ∧
      out.2.2.1 = method.disposition ∧ out.2.2.2.1 = method.effect ∧
      out.2.2.2.2.1 = method.requirements ∧ out.2.2.2.2.2.1 = method.address ∧
      out.2.2.2.2.2.2.1 = method.batch ∧ out.2.2.2.2.2.2.2.1 = method.item_filter ∧
      out.2.2.2.2.2.2.2.2.1 = method.server_streaming ∧
      out.2.2.2.2.2.2.2.2.2.1 = method.writer ∧
      OperationGood out.2.2.2.2.2.2.2.2.2.2.1 ∧
      ItemsGood out.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      out.2.2.2.2.2.2.2.2.2.2.1.val.length ≤ method.requirements.val.length
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y := by
    intro s y hs hbody
    dsimp [body] at hbody
    unfold request.bind_message_with_aliases_loop.body at hbody
    dsimp only at hbody
    by_cases hlt : s.2.2.2 < method.requirements.len
    · rw [ite_eq_left hlt] at hbody
      obtain ⟨r, hr, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨coll, hcoll, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨i2, hadd, hfinal⟩ := bind_ok_decomp hbody
      injection hfinal with hEq
      cases hEq
    · rw [ite_eq_right hlt] at hbody
      injection hbody with hEq
      injection hEq with hy
      subst y
      dsimp only [Post]
      rcases hs with ⟨hop, hit, hlen, hjle⟩
      have hnot : ¬ s.2.2.2.val < method.requirements.val.length := hlt
      have hjeq : s.2.2.2.val = method.requirements.val.length :=
        Nat.le_antisymm hjle (Nat.le_of_not_gt hnot)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hop, hit, ?_⟩
      rw [← hjeq]
      exact hlen
  have hcont : ∀ x y, Inv x → body x = .ok (.cont y) → Inv y := by
    intro s y hs hbody
    dsimp [body] at hbody
    unfold request.bind_message_with_aliases_loop.body at hbody
    dsimp only at hbody
    by_cases hlt : s.2.2.2 < method.requirements.len
    · rw [ite_eq_left hlt] at hbody
      obtain ⟨r, hr, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨coll, hcoll, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨i2, hadd, hfinal⟩ := bind_ok_decomp hbody
      injection hfinal with hEq
      injection hEq with hy
      subst y
      rcases coll with ⟨op1, it1, par1⟩
      have hrmem : r ∈ method.requirements.val :=
        vec_index_mem method.requirements s.2.2.2 hr
      have hkey : r.permission.key.val.length ≤ flowBound := hbound.1 r hrmem
      rcases hs with ⟨hop, hit, hlen, hjle⟩
      obtain ⟨hop1, hit1, hlen1⟩ :=
        collect_requirement_preserves message method r s.1 s.2.1 s.2.2.1 aliases B
          hmsg hB hkey hop hit hcoll
      have hidx : s.2.2.2.val < method.requirements.val.length := hlt
      have hsafe : s.2.2.2.val + 1 < UScalarTy.Usize.size := by
        have hb := method.requirements.bound
        omega
      have hi2val : i2.val = s.2.2.2.val + 1 := by
        have hadd' := hadd
        rw [UScalar.add_of_lt s.2.2.2 (⟨1, by decide⟩ : Std.Usize) hsafe] at hadd'
        injection hadd' with hEq2
        rw [← hEq2]
      refine ⟨hop1, hit1, ?_, ?_⟩
      · change op1.val.length ≤ i2.val
        rw [hi2val]
        omega
      · change i2.val ≤ method.requirements.val.length
        rw [hi2val]
        omega
    · rw [ite_eq_right hlt] at hbody
      injection hbody with hEq
      cases hEq
  have hloop : loop body (operation, items, parent_items, i) =
      .ok (rpc, input, disp, effect, reqs, address, batch, itemFilter,
      streaming, writer, outOp, outItems, outParents) := by
    unfold request.bind_message_with_aliases_loop at h
    exact h
  have hinit : Inv (operation, items, parent_items, i) :=
    ⟨hgoodOp, hgoodItems, hlen0, hi⟩
  rcases loop_ok_post (body := body) (Inv := Inv) (Post := Post)
      (hdone := hdone) (hcont := hcont) (hloop := hloop) (hx := hinit) with
    ⟨z, hz, hzbody, hpost⟩
  dsimp only [Post] at hpost
  exact hpost


private theorem prefix_metric_le {α : Type} (f : α → Nat) {l1 l2 : List α}
    (h : l1 <+: l2) :
    (l1.map f).sum + l1.length ≤ (l2.map f).sum + l2.length := by
  rcases h with ⟨tail, rfl⟩
  simp only [List.map_append, List.sum_append, List.length_append]
  omega

private theorem atom_clone_id (a : domain.Atom) :
    domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a with
  | Literal text =>
    simp only [domain.Atom.Insts.CoreCloneClone.clone, AuthzProof.textClone, bind_ok]
  | Id label =>
    simp only [domain.Atom.Insts.CoreCloneClone.clone, AuthzProof.textClone, bind_ok]

private theorem pattern_parent_atoms (p q : domain.Pattern)
    (h : descriptor.geometry.Pattern.parent p = .ok q) :
    q.atoms.val = p.atoms.val.dropLast.dropLast := by
  have hc : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun a _ => atom_clone_id a)
  let out : domain.Pattern := ⟨⟨p.atoms.val.dropLast.dropLast, by
    change (List.dropLast (List.dropLast p.atoms.val)).length < UScalarTy.Usize.size
    rw [List.length_dropLast, List.length_dropLast]
    have hb := p.atoms.bound
    omega⟩⟩
  have finish (hout : descriptor.geometry.Pattern.parent p = .ok out) :
      q.atoms.val = p.atoms.val.dropLast.dropLast := by
    have hq : out = q := Result.ok.inj (hout.symm.trans h)
    rw [← hq]
  cases h1 : p.atoms.val.getLast? with
  | none =>
    cases h2 : p.atoms.val.dropLast.getLast? with
    | none =>
      exact finish (by simp [descriptor.geometry.Pattern.parent, hc, bind_ok,
        alloc.vec.Vec.pop, h1, h2, out])
    | some a =>
      cases a <;>
        exact finish (by simp [descriptor.geometry.Pattern.parent, hc, bind_ok,
          alloc.vec.Vec.pop, h1, h2, out])
  | some a =>
    cases a with
    | Literal x =>
      cases h2 : p.atoms.val.dropLast.getLast? with
      | none =>
        exact finish (by simp [descriptor.geometry.Pattern.parent, hc, bind_ok,
          alloc.vec.Vec.pop, h1, h2, out])
      | some b =>
        cases b <;>
          exact finish (by simp [descriptor.geometry.Pattern.parent, hc, bind_ok,
            alloc.vec.Vec.pop, h1, h2, out])
    | Id x =>
      exact finish (by simp [descriptor.geometry.Pattern.parent, hc, bind_ok,
        alloc.vec.Vec.pop, h1, out])

theorem pattern_parent_bound {p q : domain.Pattern}
    (h : descriptor.geometry.Pattern.parent p = .ok q)
    (hp : PatternBound p) : PatternBound q := by
  have hq := pattern_parent_atoms p q h
  unfold PatternBound at hp ⊢
  rw [hq]
  have hpre : p.atoms.val.dropLast.dropLast <+: p.atoms.val :=
    (List.dropLast_prefix p.atoms.val.dropLast).trans (List.dropLast_prefix p.atoms.val)
  exact Nat.le_trans (prefix_metric_le atomTextLen hpre) hp


theorem text_parts_cost_bound (supplied : name.Text)
    {partsOut : alloc.vec.Vec name.Text}
    (h : name.Text.parts supplied = .ok partsOut) :
    (partsOut.val.map (fun p => p.val.length)).sum + partsOut.val.length ≤
      supplied.val.length + 1 := by
  unfold name.Text.parts at h
  obtain ⟨s, hs, h⟩ := bind_ok_decomp h
  obtain ⟨iter, hiter, h⟩ := bind_ok_decomp h
  have hsEq : s = supplied := by
    exact Result.ok.inj (hs.symm.trans (AuthzProof.textAsBytes supplied))
  rw [hsEq] at hiter
  have hiterEq : iter = ⟨supplied.val⟩ := by
    have hi : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter supplied =
        .ok ⟨supplied.val⟩ := core.slice.iter.into_iter_eq_ok supplied
    exact Result.ok.inj (hiter.symm.trans hi)
  obtain ⟨p, hloopRaw, hpush⟩ := bind_ok_decomp h
  rcases p with ⟨parts0, part0⟩
  dsimp only at hpush
  let State := core.slice.iter.Iter Std.U8 ×
    alloc.vec.Vec name.Text × alloc.vec.Vec Std.U8
  let body : State → Result (ControlFlow State
      (alloc.vec.Vec name.Text × alloc.vec.Vec Std.U8)) :=
    fun st => name.Text.parts_loop.body st.1 st.2.1 st.2.2
  let Inv : State → Prop := fun st =>
    ∃ rest, st.1 = ⟨rest⟩ ∧
      (st.2.1.val.map (fun p => p.val.length)).sum + st.2.1.val.length +
        st.2.2.val.length + rest.length = supplied.val.length
  let Post : State → (alloc.vec.Vec name.Text × alloc.vec.Vec Std.U8) → Prop :=
    fun _ out =>
      (out.1.val.map (fun p => p.val.length)).sum + out.1.val.length +
        out.2.val.length = supplied.val.length
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y := by
    intro st y hs hbody
    rcases st with ⟨it, parts, part⟩
    rcases hs with ⟨rest, hitEq, hcost⟩
    dsimp only at hitEq hcost
    dsimp [body] at hbody
    unfold name.Text.parts_loop.body at hbody
    obtain ⟨nextRes, hnext, hbody⟩ := bind_ok_decomp hbody
    rcases nextRes with ⟨opt, iter1⟩
    dsimp only at hbody
    rw [hitEq] at hnext
    cases rest with
    | nil =>
      simp only [IteratorSliceIter.next_nil] at hnext
      injection hnext with hpair
      injection hpair with hopt hit'
      subst opt
      subst iter1
      dsimp only at hbody
      injection hbody with hEq
      injection hEq with hy
      subst y
      dsimp [Post]
      simpa using hcost
    | cons byte tail =>
      simp only [IteratorSliceIter.next_cons] at hnext
      injection hnext with hpair
      injection hpair with hopt hit'
      subst opt
      subst iter1
      dsimp only at hbody
      simp only [List.length_cons] at hcost
      by_cases hslash : byte = (⟨47, by decide⟩ : Std.U8)
      · rw [ite_eq_left hslash] at hbody
        obtain ⟨parts1, hpush1, hfinal⟩ := bind_ok_decomp hbody
        injection hfinal with hEq
        cases hEq
      · rw [ite_eq_right hslash] at hbody
        obtain ⟨part1, hpush1, hfinal⟩ := bind_ok_decomp hbody
        injection hfinal with hEq
        cases hEq
  have hcont : ∀ x y, Inv x → body x = .ok (.cont y) → Inv y := by
    intro st y hs hbody
    rcases st with ⟨it, parts, part⟩
    rcases hs with ⟨rest, hitEq, hcost⟩
    dsimp only at hitEq hcost
    dsimp [body] at hbody
    unfold name.Text.parts_loop.body at hbody
    obtain ⟨nextRes, hnext, hbody⟩ := bind_ok_decomp hbody
    rcases nextRes with ⟨opt, iter1⟩
    dsimp only at hbody
    rw [hitEq] at hnext
    cases rest with
    | nil =>
      simp only [IteratorSliceIter.next_nil] at hnext
      injection hnext with hpair
      injection hpair with hopt hit'
      subst opt
      subst iter1
      dsimp only at hbody
      simp at hbody
    | cons byte tail =>
      simp only [IteratorSliceIter.next_cons] at hnext
      injection hnext with hpair
      injection hpair with hopt hit'
      subst opt
      subst iter1
      dsimp only at hbody
      simp only [List.length_cons] at hcost
      by_cases hslash : byte = (⟨47, by decide⟩ : Std.U8)
      · rw [ite_eq_left hslash] at hbody
        obtain ⟨parts1, hpush1, hfinal⟩ := bind_ok_decomp hbody
        injection hfinal with hfinalEq
        injection hfinalEq with hy
        subst y
        refine ⟨tail, rfl, ?_⟩
        rw [alloc.vec.Vec.push_eq_ok_iff] at hpush1
        dsimp only
        rw [hpush1, alloc.vec.Vec.new_val]
        simp only [List.map_append, List.sum_append, List.length_append,
          List.length_cons, List.length_nil, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil]
        omega
      · rw [ite_eq_right hslash] at hbody
        obtain ⟨part1, hpush1, hfinal⟩ := bind_ok_decomp hbody
        injection hfinal with hfinalEq
        injection hfinalEq with hy
        subst y
        refine ⟨tail, rfl, ?_⟩
        rw [alloc.vec.Vec.push_eq_ok_iff] at hpush1
        dsimp only
        rw [hpush1]
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
  have hloop : loop body (⟨supplied.val⟩, alloc.vec.Vec.new name.Text,
      alloc.vec.Vec.new Std.U8) = .ok (parts0, part0) := by
    rw [hiterEq] at hloopRaw
    unfold name.Text.parts_loop at hloopRaw
    change loop body (⟨supplied.val⟩, alloc.vec.Vec.new name.Text,
      alloc.vec.Vec.new Std.U8) = .ok (parts0, part0) at hloopRaw
    exact hloopRaw
  have hinit : Inv (⟨supplied.val⟩, alloc.vec.Vec.new name.Text,
      alloc.vec.Vec.new Std.U8) := by
    refine ⟨supplied.val, rfl, ?_⟩
    simp
  rcases loop_ok_post (body := body) (Inv := Inv) (Post := Post)
      (hdone := hdone) (hcont := hcont) (hloop := hloop) (hx := hinit) with
    ⟨z, hz, hzbody, hpost⟩
  dsimp [Post] at hpost
  have hpushEq : partsOut.val = parts0.val ++ [part0] :=
    alloc.vec.Vec.push_eq_ok_iff.mp hpush
  rw [hpushEq]
  simp only [List.map_append, List.sum_append, List.length_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil]
  omega


def AtomCost (atoms : alloc.vec.Vec domain.Atom) : Nat :=
  (atoms.val.map atomTextLen).sum + atoms.val.length

def PartListCost (parts : List name.Text) : Nat :=
  (parts.map (fun t => t.val.length + 1)).sum

private theorem atomCost_push {atoms atoms1 : alloc.vec.Vec domain.Atom}
    {a : domain.Atom} (h : alloc.vec.Vec.push atoms a = .ok atoms1) :
    AtomCost atoms1 = AtomCost atoms + atomTextLen a + 1 := by
  rw [alloc.vec.Vec.push_eq_ok_iff] at h
  unfold AtomCost
  rw [h]
  simp only [List.map_append, List.sum_append, List.length_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil]
  omega

private theorem partListCost_cons (t : name.Text) (ts : List name.Text) :
    PartListCost (t :: ts) = (t.val.length + 1) + PartListCost ts := by
  unfold PartListCost
  simp only [List.map_cons, List.sum_cons]

private theorem text_clone_eq {a b : name.Text}
    (h : name.Text.Insts.CoreCloneClone.clone a = .ok b) : b = a := by
  rw [AuthzProof.textClone] at h
  exact (Result.ok.inj h).symm

private theorem text_ne_exact (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (! decide (a = b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  simp only [AuthzProof.textEquality a b, bind_ok]
  cases decide (a = b) <;> rfl

private abbrev RestrictState := core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Atom

theorem restrict_loop_bound
    (pattern : domain.Pattern) (parts variables : Slice name.Text)
    (hpartCost : PartListCost parts.val ≤ flowBound)
    {out : Option domain.Pattern}
    (h : request.restrict_loop (⟨parts.val⟩ : core.slice.iter.Iter name.Text)
      pattern.atoms variables (alloc.vec.Vec.new domain.Atom) = .ok out)
    {p : domain.Pattern} (hp : out = some p) : PatternBound p := by
  let State := RestrictState
  let body : State → Result (ControlFlow State (Option domain.Pattern)) :=
    fun s => request.restrict_loop.body pattern.atoms variables s.1 s.2
  let Inv : State → Prop := fun s =>
    ∃ rest, s.1 = ⟨rest⟩ ∧
      AtomCost s.2 + PartListCost rest ≤ PartListCost parts.val
  let Post : State → Option domain.Pattern → Prop := fun _ out =>
    match out with
    | none => True
    | some q => PatternBound q
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y := by
    intro st y hs hbody
    rcases st with ⟨it, atoms⟩
    rcases hs with ⟨rest, hitEq, hcostle⟩
    dsimp only at hitEq hcostle
    dsimp [body] at hbody
    unfold request.restrict_loop.body at hbody
    obtain ⟨nextRes, hnext, hbody⟩ := bind_ok_decomp hbody
    rcases nextRes with ⟨opt, iter1⟩
    dsimp only at hbody
    rw [hitEq] at hnext
    cases rest with
    | nil =>
      simp only [IteratorSliceIter.next_nil] at hnext
      injection hnext with hpair
      injection hpair with hopt hit'
      subst opt
      subst iter1
      dsimp only at hbody
      injection hbody with hEq
      injection hEq with hy
      subst y
      dsimp [Post]
      unfold PatternBound
      unfold AtomCost at hcostle
      simp only [PartListCost, List.map_nil, List.sum_nil] at hcostle
      exact Nat.le_trans hcostle hpartCost
    | cons part tail =>
      simp only [IteratorSliceIter.next_cons] at hnext
      injection hnext with hpair
      injection hpair with hopt hit'
      subst opt
      subst iter1
      dsimp only at hbody
      obtain ⟨atom, hatom, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨s, hs, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨b, hb, hbody⟩ := bind_ok_decomp hbody
      by_cases hbtrue : b = true
      · rw [ite_eq_left hbtrue] at hbody
        cases atom with
        | Literal val =>
          dsimp only at hbody
          injection hbody with hEq
          injection hEq with hy
          subst y
          dsimp [Post]
        | Id vname =>
          dsimp only at hbody
          obtain ⟨b1, hb1, hbody⟩ := bind_ok_decomp hbody
          by_cases hb1true : b1 = true
          · rw [ite_eq_left hb1true] at hbody
            obtain ⟨a, ha, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨atoms1, hpush, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            cases hEq
          · rw [ite_eq_right hb1true] at hbody
            injection hbody with hEq
            injection hEq with hy
            subst y
            dsimp [Post]
      · rw [ite_eq_right hbtrue] at hbody
        obtain ⟨s1, hs1, hbody⟩ := bind_ok_decomp hbody
        obtain ⟨b1, hb1, hbody⟩ := bind_ok_decomp hbody
        by_cases hb1true : b1 = true
        · rw [ite_eq_left hb1true] at hbody
          cases atom with
          | Literal literal =>
            dsimp only at hbody
            obtain ⟨b2, hb2, hbody⟩ := bind_ok_decomp hbody
            by_cases hb2true : b2 = true
            · rw [ite_eq_left hb2true] at hbody
              injection hbody with hEq
              injection hEq with hy
              subst y
              dsimp [Post]
            · rw [ite_eq_right hb2true] at hbody
              obtain ⟨t, ht, hbody⟩ := bind_ok_decomp hbody
              obtain ⟨atoms1, hpush, hfinal⟩ := bind_ok_decomp hbody
              injection hfinal with hEq
              cases hEq
          | Id label =>
            dsimp only at hbody
            obtain ⟨t, ht, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨atoms1, hpush, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            cases hEq
        · rw [ite_eq_right hb1true] at hbody
          injection hbody with hEq
          injection hEq with hy
          subst y
          dsimp [Post]
  have hcont : ∀ x y, Inv x → body x = .ok (.cont y) → Inv y := by
    intro st y hs hbody
    rcases st with ⟨it, atoms⟩
    rcases hs with ⟨rest, hitEq, hcostle⟩
    dsimp only at hitEq hcostle
    dsimp [body] at hbody
    unfold request.restrict_loop.body at hbody
    obtain ⟨nextRes, hnext, hbody⟩ := bind_ok_decomp hbody
    rcases nextRes with ⟨opt, iter1⟩
    dsimp only at hbody
    rw [hitEq] at hnext
    cases rest with
    | nil =>
      simp only [IteratorSliceIter.next_nil] at hnext
      injection hnext with hpair
      injection hpair with hopt hit'
      subst opt
      subst iter1
      dsimp only at hbody
      simp at hbody
    | cons part tail =>
      simp only [IteratorSliceIter.next_cons] at hnext
      injection hnext with hpair
      injection hpair with hopt hit'
      subst opt
      subst iter1
      dsimp only at hbody
      simp only [partListCost_cons] at hcostle
      obtain ⟨atom, hatom, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨s, hs, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨b, hb, hbody⟩ := bind_ok_decomp hbody
      by_cases hbtrue : b = true
      · rw [ite_eq_left hbtrue] at hbody
        cases atom with
        | Literal val =>
          dsimp only at hbody
          simp at hbody
        | Id vname =>
          dsimp only at hbody
          obtain ⟨b1, hb1, hbody⟩ := bind_ok_decomp hbody
          by_cases hb1true : b1 = true
          · rw [ite_eq_left hb1true] at hbody
            obtain ⟨a, ha, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨atoms1, hpush, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            injection hEq with hy
            subst y
            have hclone := atom_clone_id (domain.Atom.Id vname)
            have haEq : a = domain.Atom.Id vname :=
              (Result.ok.inj (hclone.symm.trans ha)).symm
            have hsval : s.val = [(⟨45, by decide⟩ : Std.U8)] := by
              have hlift : lift (Array.to_slice (Array.make (⟨1, by decide⟩ : Std.Usize)
                  [(⟨45, by decide⟩ : Std.U8)])) = .ok s := by
                simpa [lift] using hs
              have := AuthzProof.Primitives.array_make_to_slice (⟨1, by decide⟩ : Std.Usize)
                [(⟨45, by decide⟩ : Std.U8)] (by decide)
              have hsEq : s = Array.to_slice (Array.make (⟨1, by decide⟩ : Std.Usize)
                  [(⟨45, by decide⟩ : Std.U8)]) := by
                injection hlift with hEq2
                exact hEq2.symm
              rw [hsEq]
              simpa using this
            have hbEq : part.val = s.val := by
              rw [AuthzProof.textIs] at hb
              have hdec : decide (part.val = s.val) = true := by
                have h := Result.ok.inj hb
                rw [hbtrue] at h
                exact h
              exact of_decide_eq_true hdec
            refine ⟨tail, rfl, ?_⟩
            change AtomCost atoms1 + PartListCost tail ≤ PartListCost parts.val
            have hAtomCost := atomCost_push hpush
            rw [haEq] at hAtomCost
            have hAtomCost' : AtomCost atoms1 = AtomCost atoms + 1 + 1 := by
              have h1 : atomTextLen (domain.Atom.Id vname) = 1 := rfl
              simpa only [h1] using hAtomCost
            rw [hAtomCost']
            have hpartLen : part.val.length + 1 = 2 := by
              rw [hbEq, hsval]
              rfl
            omega
          · rw [ite_eq_right hb1true] at hbody
            simp at hbody
      · rw [ite_eq_right hbtrue] at hbody
        obtain ⟨s1, hs1, hbody⟩ := bind_ok_decomp hbody
        obtain ⟨b1, hb1, hbody⟩ := bind_ok_decomp hbody
        by_cases hb1true : b1 = true
        · rw [ite_eq_left hb1true] at hbody
          cases atom with
          | Literal literal =>
            dsimp only at hbody
            obtain ⟨b2, hb2, hbody⟩ := bind_ok_decomp hbody
            by_cases hb2true : b2 = true
            · rw [ite_eq_left hb2true] at hbody
              simp at hbody
            · rw [ite_eq_right hb2true] at hbody
              obtain ⟨t, ht, hbody⟩ := bind_ok_decomp hbody
              obtain ⟨atoms1, hpush, hfinal⟩ := bind_ok_decomp hbody
              injection hfinal with hEq
              injection hEq with hy
              subst y
              have htEq : t = part := text_clone_eq ht
              have haEq : domain.Atom.Literal t = domain.Atom.Literal part := by rw [htEq]
              refine ⟨tail, rfl, ?_⟩
              change AtomCost atoms1 + PartListCost tail ≤ PartListCost parts.val
              have hAtomCost := atomCost_push hpush
              rw [haEq] at hAtomCost
              have hPartBound : atomTextLen (domain.Atom.Literal part) = part.val.length := rfl
              rw [hAtomCost, hPartBound]
              omega
          | Id label =>
            dsimp only at hbody
            obtain ⟨t, ht, hbody⟩ := bind_ok_decomp hbody
            obtain ⟨atoms1, hpush, hfinal⟩ := bind_ok_decomp hbody
            injection hfinal with hEq
            injection hEq with hy
            subst y
            have htEq : t = part := text_clone_eq ht
            have hAtomCost := atomCost_push hpush
            have haEq : domain.Atom.Literal t = domain.Atom.Literal part := by rw [htEq]
            rw [haEq] at hAtomCost
            refine ⟨tail, rfl, ?_⟩
            change AtomCost atoms1 + PartListCost tail ≤ PartListCost parts.val
            rw [hAtomCost]
            have hPartBound : atomTextLen (domain.Atom.Literal part) = part.val.length := rfl
            rw [hPartBound]
            omega
        · rw [ite_eq_right hb1true] at hbody
          simp at hbody
  have hloop : loop body ((⟨parts.val⟩ : core.slice.iter.Iter name.Text),
      alloc.vec.Vec.new domain.Atom) = .ok out := by
    unfold request.restrict_loop at h
    exact h
  have hinit : Inv ((⟨parts.val⟩ : core.slice.iter.Iter name.Text),
      alloc.vec.Vec.new domain.Atom) := by
    refine ⟨parts.val, rfl, ?_⟩
    simp [AtomCost, alloc.vec.Vec.new_val]
  rcases loop_ok_post (body := body) (Inv := Inv) (Post := Post)
      (hdone := hdone) (hcont := hcont) (hloop := hloop) (hx := hinit) with
    ⟨z, hz, hzbody, hpost⟩
  subst out
  dsimp only [Post] at hpost
  exact hpost


theorem restrict_some_pattern_bound
    (pattern : domain.Pattern) (parts variables : Slice name.Text)
    (hpartCost : PartListCost parts.val ≤ flowBound)
    {out : Option domain.Pattern}
    (h : request.restrict pattern parts variables = .ok out)
    {p : domain.Pattern} (hp : out = some p) : PatternBound p := by
  unfold request.restrict at h
  dsimp only at h
  by_cases hne : (Slice.len parts != alloc.vec.Vec.len pattern.atoms) = true
  · rw [ite_eq_left hne] at h
    injection h with hout
    rw [← hout] at hp
    cases hp
  · rw [ite_eq_right hne] at h
    obtain ⟨iter, hiter, h⟩ := bind_ok_decomp h
    have hiterEq : iter = ⟨parts.val⟩ := by
      have hi : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter parts =
          .ok ⟨parts.val⟩ := core.slice.iter.into_iter_eq_ok parts
      exact Result.ok.inj (hiter.symm.trans hi)
    rw [hiterEq] at h
    exact restrict_loop_bound pattern parts variables hpartCost h hp


def AddressGood (a : request.Address) : Prop :=
  (∀ p, a = .Wildcard p → PatternBound p) ∧
  (∀ path, a = .Concrete path → Canonical path)

private theorem addressGood_unbound : AddressGood request.Address.Unbound := by
  constructor
  · intro p hp; cases hp
  · intro path hp; cases hp

private theorem addressGood_concrete_root : AddressGood (request.Address.Concrete ⟨alloc.vec.Vec.new name.Text⟩) := by
  constructor
  · intro p hp; cases hp
  · intro path hp
    injection hp with hpath
    rw [← hpath]
    exact Or.inl rfl

private theorem root_parent_loop_good
    (iter : core.slice.iter.Iter domain.Pattern) {addr : request.Address}
    (h : request.root_parent_loop iter = .ok addr) : AddressGood addr := by
  let body := request.root_parent_loop.body
  have hdone : ∀ x y, True → body x = .ok (.done y) → AddressGood y := by
    intro x y _ hbody
    unfold body at hbody
    unfold request.root_parent_loop.body at hbody
    obtain ⟨nextRes, hnext, hbody⟩ := bind_ok_decomp hbody
    rcases nextRes with ⟨opt, iter1⟩
    dsimp only at hbody
    cases opt with
    | none =>
      dsimp only at hbody
      injection hbody with hEq
      injection hEq with hy
      subst y
      exact addressGood_unbound
    | some pattern =>
      obtain ⟨b, hb, hbody⟩ := bind_ok_decomp hbody
      by_cases hbtrue : b = true
      · rw [ite_eq_left hbtrue] at hbody
        obtain ⟨n, hn, hbody⟩ := bind_ok_decomp hbody
        injection hbody with hEq
        injection hEq with hy
        subst y
        have hnEq : n = ⟨alloc.vec.Vec.new name.Text⟩ := by
          have hroot := AuthzProof.nameRoot
          exact (Result.ok.inj (hroot.symm.trans hn)).symm
        rw [hnEq]
        exact addressGood_concrete_root
      · rw [ite_eq_right hbtrue] at hbody
        injection hbody with hEq
        cases hEq
  have hcont : ∀ x y, True → body x = .ok (.cont y) → True := by
    intro _ _ _ _; exact trivial
  have hloop : loop body iter = .ok addr := by
    unfold request.root_parent_loop at h
    exact h
  rcases loop_ok_post (body := body) (Inv := fun _ => True)
      (Post := fun _ addr => AddressGood addr) hdone hcont hloop trivial with
    ⟨z, hz, hzbody, hpost⟩
  exact hpost

theorem root_parent_good (patterns : Slice domain.Pattern)
    {addr : request.Address} (h : request.root_parent patterns = .ok addr) :
    AddressGood addr := by
  unfold request.root_parent at h
  obtain ⟨iter, hiter, hloop⟩ := bind_ok_decomp h
  have hiterEq : iter = ⟨patterns.val⟩ := by
    have hi : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter patterns =
        .ok ⟨patterns.val⟩ := core.slice.iter.into_iter_eq_ok patterns
    exact Result.ok.inj (hiter.symm.trans hi)
  rw [hiterEq] at hloop
  exact root_parent_loop_good ⟨patterns.val⟩ hloop

private theorem concrete_loop_good (name1 : name.Name) (hcanon : Canonical name1)
    (iter : core.slice.iter.Iter domain.Pattern) {addr : request.Address}
    (h : request.concrete_loop iter name1 = .ok addr) : AddressGood addr := by
  let body := fun it => request.concrete_loop.body name1 it
  have hdone : ∀ x y, True → body x = .ok (.done y) → AddressGood y := by
    intro x y _ hbody
    dsimp [body] at hbody
    unfold request.concrete_loop.body at hbody
    obtain ⟨nextRes, hnext, hbody⟩ := bind_ok_decomp hbody
    rcases nextRes with ⟨opt, iter1⟩
    dsimp only at hbody
    cases opt with
    | none =>
      dsimp only at hbody
      injection hbody with hEq
      injection hEq with hy
      subst y
      exact addressGood_unbound
    | some pattern =>
      obtain ⟨b, hb, hbody⟩ := bind_ok_decomp hbody
      by_cases hbtrue : b = true
      · rw [ite_eq_left hbtrue] at hbody
        injection hbody with hEq
        injection hEq with hy
        subst y
        constructor
        · intro p hp; cases hp
        · intro path hp
          injection hp with hpath
          rw [← hpath]
          exact hcanon
      · rw [ite_eq_right hbtrue] at hbody
        injection hbody with hEq
        cases hEq
  have hcont : ∀ x y, True → body x = .ok (.cont y) → True := by
    intro _ _ _ _; exact trivial
  have hloop : loop body iter = .ok addr := by
    unfold request.concrete_loop at h
    exact h
  rcases loop_ok_post (body := body) (Inv := fun _ => True)
      (Post := fun _ addr => AddressGood addr) hdone hcont hloop trivial with
    ⟨z, hz, hzbody, hpost⟩
  exact hpost

theorem concrete_good (patterns : Slice domain.Pattern) (name1 : name.Name)
    (hcanon : Canonical name1) {addr : request.Address}
    (h : request.concrete patterns name1 = .ok addr) : AddressGood addr := by
  unfold request.concrete at h
  obtain ⟨iter, hiter, hloop⟩ := bind_ok_decomp h
  have hiterEq : iter = ⟨patterns.val⟩ := by
    have hi : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter patterns =
        .ok ⟨patterns.val⟩ := core.slice.iter.into_iter_eq_ok patterns
    exact Result.ok.inj (hiter.symm.trans hi)
  rw [hiterEq] at hloop
  exact concrete_loop_good name1 hcanon ⟨patterns.val⟩ hloop

private theorem parent_of_address_loop_good (parent : name.Name)
    (hcanon : Canonical parent)
    (iter : core.slice.iter.Iter domain.Pattern) {addr : request.Address}
    (h : request.parent_of_address_loop iter parent = .ok addr) : AddressGood addr := by
  let body := fun it => request.parent_of_address_loop.body parent it
  have hdone : ∀ x y, True → body x = .ok (.done y) → AddressGood y := by
    intro x y _ hbody
    dsimp [body] at hbody
    unfold request.parent_of_address_loop.body at hbody
    obtain ⟨nextRes, hnext, hbody⟩ := bind_ok_decomp hbody
    rcases nextRes with ⟨opt, iter1⟩
    dsimp only at hbody
    cases opt with
    | none =>
      dsimp only at hbody
      injection hbody with hEq
      injection hEq with hy
      subst y
      exact addressGood_unbound
    | some pattern =>
      obtain ⟨b, hb, hbody⟩ := bind_ok_decomp hbody
      by_cases hbtrue : b = true
      · rw [ite_eq_left hbtrue] at hbody
        injection hbody with hEq
        injection hEq with hy
        subst y
        constructor
        · intro p hp; cases hp
        · intro path hp
          injection hp with hpath
          rw [← hpath]
          exact hcanon
      · rw [ite_eq_right hbtrue] at hbody
        injection hbody with hEq
        cases hEq
  have hcont : ∀ x y, True → body x = .ok (.cont y) → True := by
    intro _ _ _ _; exact trivial
  have hloop : loop body iter = .ok addr := by
    unfold request.parent_of_address_loop at h
    exact h
  rcases loop_ok_post (body := body) (Inv := fun _ => True)
      (Post := fun _ addr => AddressGood addr) hdone hcont hloop trivial with
    ⟨z, hz, hzbody, hpost⟩
  exact hpost

theorem parent_of_address_good (address : request.Address)
    (patterns : Slice domain.Pattern) (hgood : AddressGood address)
    {out : request.Address}
    (h : request.parent_of_address address patterns = .ok out) : AddressGood out := by
  unfold request.parent_of_address at h
  cases address with
  | Unbound =>
    simp only at h
    injection h with hEq
    subst out
    exact addressGood_unbound
  | Concrete name1 =>
    obtain ⟨parent, hparent, hloop⟩ := bind_ok_decomp h
    obtain ⟨iter, hiter, hloop⟩ := bind_ok_decomp hloop
    have hcanon : Canonical name1 := hgood.2 name1 rfl
    obtain ⟨parent', hp', hcanonP⟩ := Denial.canonicalParent name1 hcanon
    have hparentEq : parent' = parent := Result.ok.inj (hp'.symm.trans hparent)
    rw [← hparentEq] at hloop
    have hiterEq : iter = ⟨patterns.val⟩ := by
      have hi : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter patterns =
          .ok ⟨patterns.val⟩ := core.slice.iter.into_iter_eq_ok patterns
      exact Result.ok.inj (hiter.symm.trans hi)
    rw [hiterEq] at hloop
    exact parent_of_address_loop_good parent' hcanonP ⟨patterns.val⟩ hloop
  | Wildcard pattern =>
    obtain ⟨parent, hparent, h⟩ := bind_ok_decomp h
    obtain ⟨b, hb, h⟩ := bind_ok_decomp h
    by_cases hbtrue : b = true
    · rw [ite_eq_left hbtrue] at h
      injection h with hEq
      subst out
      exact addressGood_unbound
    · rw [ite_eq_right hbtrue] at h
      injection h with hEq
      subst out
      have hpatBound : PatternBound pattern := hgood.1 pattern rfl
      have hparentBound : PatternBound parent := pattern_parent_bound hparent hpatBound
      constructor
      · intro q hq
        injection hq with hqEq
        subst q
        exact hparentBound
      · intro path hp; cases hp


private theorem partListCost_eq (parts : List name.Text) :
    PartListCost parts = (parts.map (fun p => p.val.length)).sum + parts.length := by
  induction parts with
  | nil => rfl
  | cons a as ih =>
    unfold PartListCost at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]
    omega

private theorem locate_loop_good
    (iter : core.slice.iter.Iter domain.Pattern)
    (variables : alloc.vec.Vec name.Text) (parts : alloc.vec.Vec name.Text)
    (hpartCost : PartListCost parts.val ≤ flowBound)
    {addr : request.Address}
    (h : request.locate_loop iter variables parts = .ok addr) : AddressGood addr := by
  let body := fun it => request.locate_loop.body variables parts it
  have hdone : ∀ x y, True → body x = .ok (.done y) → AddressGood y := by
    intro x y _ hbody
    dsimp [body] at hbody
    unfold request.locate_loop.body at hbody
    obtain ⟨nextRes, hnext, hbody⟩ := bind_ok_decomp hbody
    rcases nextRes with ⟨opt, iter1⟩
    dsimp only at hbody
    cases opt with
    | none =>
      dsimp only at hbody
      injection hbody with hEq
      injection hEq with hy
      subst y
      exact addressGood_unbound
    | some pattern =>
      dsimp only at hbody
      obtain ⟨o1, ho1, hbody⟩ := bind_ok_decomp hbody
      cases o1 with
      | none =>
        injection hbody with hEq
        cases hEq
      | some range =>
        injection hbody with hEq
        injection hEq with hy
        subst y
        have hrangeBound : PatternBound range :=
          restrict_some_pattern_bound pattern parts variables hpartCost ho1 rfl
        constructor
        · intro q hq
          injection hq with hqEq
          subst q
          exact hrangeBound
        · intro path hp; cases hp
  have hcont : ∀ x y, True → body x = .ok (.cont y) → True := by
    intro _ _ _ _; exact trivial
  have hloop : loop body iter = .ok addr := by
    unfold request.locate_loop at h
    exact h
  rcases loop_ok_post (body := body) (Inv := fun _ => True)
      (Post := fun _ addr => AddressGood addr) hdone hcont hloop trivial with
    ⟨z, hz, hzbody, hpost⟩
  exact hpost

theorem locate_good (binding : descriptor.Binding) (supplied : name.Text)
    {addr : request.Address} (h : request.locate binding supplied = .ok addr) :
    AddressGood addr := by
  unfold request.locate at h
  obtain ⟨s, hs, h⟩ := bind_ok_decomp h
  have hsEq : s = supplied := by
    exact Result.ok.inj (hs.symm.trans (AuthzProof.textAsBytes supplied))
  rw [hsEq] at h
  dsimp only at h
  by_cases hbig : Slice.len supplied > (⟨65536, by decide⟩ : Std.Usize)
  · rw [ite_eq_left hbig] at h
    injection h with hEq
    subst addr
    exact addressGood_unbound
  · rw [ite_eq_right hbig] at h
    obtain ⟨b, hb, h⟩ := bind_ok_decomp h
    by_cases hbtrue : b = true
    · rw [ite_eq_left hbtrue] at h
      cases ht : binding.target with
      | Root =>
        simp only [ht] at h
        injection h with hEq
        subst addr
        exact addressGood_unbound
      | Resource path =>
        simp only [ht] at h
        injection h with hEq
        subst addr
        exact addressGood_unbound
      | Parent path =>
        simp only [ht] at h
        exact root_parent_good binding.patterns h
      | ParentOf path =>
        simp only [ht] at h
        injection h with hEq
        subst addr
        exact addressGood_unbound
    · rw [ite_eq_right hbtrue] at h
      obtain ⟨r, hr, h⟩ := bind_ok_decomp h
      cases r with
      | Ok name1 =>
        dsimp only at h
        have hcanon : Canonical name1 :=
          (AuthzProof.NameParse.output_bounds AuthzProof.utf8Test supplied name1 hr).1
        exact concrete_good binding.patterns name1 hcanon h
      | Err e =>
        dsimp only at h
        obtain ⟨parts, hparts, h⟩ := bind_ok_decomp h
        obtain ⟨iter, hiter, h⟩ := bind_ok_decomp h
        have hiterEq : iter = ⟨binding.patterns.val⟩ := by
          have hi : core.slice.Slice.iter binding.patterns =
              .ok ⟨binding.patterns.val⟩ := core.slice.iter.iter_eq_ok binding.patterns
          exact Result.ok.inj (hiter.symm.trans hi)
        rw [hiterEq] at h
        have hlenLe : supplied.val.length ≤ 65536 := by
          have hnot : ¬ supplied.val.length > 65536 := hbig
          omega
        have hpartBound := text_parts_cost_bound supplied hparts
        have hpartCost : PartListCost parts.val ≤ flowBound := by
          rw [partListCost_eq]
          unfold flowBound
          omega
        exact locate_loop_good ⟨binding.patterns.val⟩ binding.wildcard_variables parts
          hpartCost h


private theorem bind_one_final_check
    (permission : descriptor.Permission) (target : descriptor.Target)
    (supplied : name.Text) (located : request.Address) (check : request.Check)
    (h : (do
      let p ← descriptor.Permission.Insts.CoreCloneClone.clone permission
      let t1 ← descriptor.Target.Insts.CoreCloneClone.clone target
      Result.ok ({ permission := p, target := t1, supplied := supplied, address := located } : request.Check)) = .ok check) :
    check.address = located := by
  obtain ⟨p, hp, h⟩ := bind_ok_decomp h
  obtain ⟨t1, ht1, hfinal⟩ := bind_ok_decomp h
  have hEq := Result.ok.inj hfinal
  rw [← hEq]

private theorem bind_one_after_effective_good
    (binding : descriptor.Binding) (permission : descriptor.Permission)
    (effective effective1 : name.Text) {check : request.Check}
    (h : (match binding.target with
        | descriptor.Target.Root => do
            let n ← name.Name.root
            let p ← descriptor.Permission.Insts.CoreCloneClone.clone permission
            let t1 ← descriptor.Target.Insts.CoreCloneClone.clone descriptor.Target.Root
            Result.ok ({ permission := p, target := t1, supplied := effective, address := request.Address.Concrete n } : request.Check)
        | descriptor.Target.Resource _ => do
            let located1 ← request.locate binding effective1
            let p ← descriptor.Permission.Insts.CoreCloneClone.clone permission
            let t1 ← descriptor.Target.Insts.CoreCloneClone.clone binding.target
            Result.ok ({ permission := p, target := t1, supplied := effective, address := located1 } : request.Check)
        | descriptor.Target.Parent _ => do
            let located1 ← request.locate binding effective1
            let p ← descriptor.Permission.Insts.CoreCloneClone.clone permission
            let t1 ← descriptor.Target.Insts.CoreCloneClone.clone binding.target
            Result.ok ({ permission := p, target := t1, supplied := effective, address := located1 } : request.Check)
        | descriptor.Target.ParentOf _ => do
            let s1 := alloc.vec.Vec.deref binding.patterns
            let patterns ← request.parent_patterns s1
            let a ← request.locate binding effective1
            let s2 := alloc.vec.Vec.deref patterns
            let located1 ← request.parent_of_address a s2
            let p ← descriptor.Permission.Insts.CoreCloneClone.clone permission
            let t1 ← descriptor.Target.Insts.CoreCloneClone.clone binding.target
            Result.ok ({ permission := p, target := t1, supplied := effective, address := located1 } : request.Check))
      = .ok check) : AddressGood check.address := by
  cases ht : binding.target with
  | Root =>
    simp only [ht] at h
    obtain ⟨n, hn, h⟩ := bind_ok_decomp h
    have hnEq : n = ⟨alloc.vec.Vec.new name.Text⟩ := by
      have hroot := AuthzProof.nameRoot
      exact (Result.ok.inj (hroot.symm.trans hn)).symm
    have haddr : check.address = request.Address.Concrete n :=
      bind_one_final_check permission descriptor.Target.Root effective
        (request.Address.Concrete n) check h
    rw [haddr, hnEq]
    exact addressGood_concrete_root
  | Resource path =>
    simp only [ht] at h
    obtain ⟨located1, hloc, h⟩ := bind_ok_decomp h
    have haddr : check.address = located1 :=
      bind_one_final_check permission (descriptor.Target.Resource path) effective
        located1 check h
    rw [haddr]
    exact locate_good binding effective1 hloc
  | Parent path =>
    simp only [ht] at h
    obtain ⟨located1, hloc, h⟩ := bind_ok_decomp h
    have haddr : check.address = located1 :=
      bind_one_final_check permission (descriptor.Target.Parent path) effective
        located1 check h
    rw [haddr]
    exact locate_good binding effective1 hloc
  | ParentOf path =>
    simp only [ht] at h
    obtain ⟨patterns, hpats, h⟩ := bind_ok_decomp h
    obtain ⟨a, hloc, h⟩ := bind_ok_decomp h
    obtain ⟨located1, hpa, h⟩ := bind_ok_decomp h
    have hgoodA : AddressGood a := locate_good binding effective1 hloc
    have hgood : AddressGood located1 :=
      parent_of_address_good a patterns hgoodA hpa
    have haddr : check.address = located1 :=
      bind_one_final_check permission (descriptor.Target.ParentOf path) effective
        located1 check h
    rw [haddr]
    exact hgood

theorem bind_one_good (message : request.Message)
    (binding : descriptor.Binding) (permission : descriptor.Permission)
    (supplied : name.Text) (aliases : Slice alias.Alias)
    {check : request.Check}
    (h : request.bind_one message binding permission supplied aliases = .ok check) :
    AddressGood check.address := by
  unfold request.bind_one at h
  obtain ⟨effective, heff, h⟩ := bind_ok_decomp h
  obtain ⟨s, hs, h⟩ := bind_ok_decomp h
  obtain ⟨o, ho, h⟩ := bind_ok_decomp h
  cases o with
  | none =>
    dsimp only at h
    simp only [bind_ok] at h
    exact bind_one_after_effective_good binding permission effective effective h
  | some found =>
    dsimp only at h
    cases hr : found.resolved with
    | none =>
      simp only [hr] at h
      simp only [bind_ok] at h
      exact bind_one_after_effective_good binding permission effective effective h
    | some canonical =>
      simp only [hr] at h
      obtain ⟨v, hv, h⟩ := bind_ok_decomp h
      obtain ⟨r, hrp, h⟩ := bind_ok_decomp h
      cases r with
      | Ok text =>
        simp only [bind_ok] at h
        exact bind_one_after_effective_good binding permission effective text h
      | Err error =>
        simp only [bind_ok] at h
        exact bind_one_after_effective_good binding permission effective effective h

theorem collect_permission_good (message : request.Message)
    (binding : descriptor.Binding) (permission : descriptor.Permission)
    (aliases : Slice alias.Alias) {check : request.Check}
    (h : request.collect_permission message binding permission aliases = .ok check) :
    AddressGood check.address := by
  unfold request.collect_permission at h
  cases ht : binding.target with
  | Root =>
    simp only [ht] at h
    obtain ⟨p, hp, h⟩ := bind_ok_decomp h
    obtain ⟨t, ht', h⟩ := bind_ok_decomp h
    obtain ⟨n, hn, h⟩ := bind_ok_decomp h
    have haddr : check.address = request.Address.Concrete n := by
      have hrec := Result.ok.inj h
      rw [← hrec]
    rw [haddr]
    have hnEq : n = ⟨alloc.vec.Vec.new name.Text⟩ := by
      have hroot := AuthzProof.nameRoot
      exact (Result.ok.inj (hroot.symm.trans hn)).symm
    rw [hnEq]
    exact addressGood_concrete_root
  | Resource path =>
    simp only [ht] at h
    obtain ⟨supplied, hsup, h⟩ := bind_ok_decomp h
    exact bind_one_good message binding permission supplied aliases h
  | Parent path =>
    simp only [ht] at h
    obtain ⟨supplied, hsup, h⟩ := bind_ok_decomp h
    exact bind_one_good message binding permission supplied aliases h
  | ParentOf path =>
    simp only [ht] at h
    obtain ⟨supplied, hsup, h⟩ := bind_ok_decomp h
    exact bind_one_good message binding permission supplied aliases h


def PlanParentGood (parent : Option request.Address) : Prop :=
  (∀ pattern, parent = some (.Wildcard pattern) → PatternBound pattern) ∧
  (∀ path, parent = some (.Concrete path) → Canonical path)

private theorem planParentGood_none : PlanParentGood none := by
  constructor <;> intro x hx <;> cases hx

private theorem planParentGood_some {a : request.Address} (h : AddressGood a) :
    PlanParentGood (some a) := by
  constructor
  · intro pattern hp
    injection hp with hEq
    exact h.1 pattern hEq
  · intro path hp
    injection hp with hEq
    exact h.2 path hEq

private theorem plan_final_bound
    (operation1 : alloc.vec.Vec request.Check)
    (items1 : alloc.vec.Vec request.Item)
    (parent : Option request.Address)
    («partial» allow_missing validate_only invalid : Bool)
    (plan : request.Plan) (key : name.Text)
    (hop : OperationGood operation1) (hit : ItemsGood items1)
    (hopLen : operation1.val.length + 1 < UScalarTy.Usize.size)
    (hkeyLen : key.val.length ≤ flowBound)
    (hparent : PlanParentGood parent)
    (h : Result.ok ({ operation := operation1, items := items1, parent := parent, «partial» := «partial», allow_missing := allow_missing, validate_only := validate_only, invalid := invalid } : request.Plan) = .ok plan) :
    PlanBound plan key := by
  have hrec := Result.ok.inj h
  rw [← hrec]
  exact ⟨hop, hit, hopLen, hkeyLen, hparent.1, hparent.2⟩

private theorem empty_operationGood : OperationGood (alloc.vec.Vec.new request.Check) := by
  intro c hc
  simp at hc

private theorem empty_itemsGood : ItemsGood (alloc.vec.Vec.new request.Item) := by
  intro item hitem
  simp at hitem

theorem bind_message_with_aliases_planBound
    (method : descriptor.Method) (message : request.Message)
    (aliases : Slice alias.Alias) (B : Nat) (plan : request.Plan)
    (key : name.Text)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hbound : ServerCapacity.MethodBound method)
    (hroom : ServerCapacity.MethodRoom method)
    (hkey : server.method_key method = .ok key ∨
      key = ServerHelpers.methodKeySpec method)
    (h : request.bind_message_with_aliases method message aliases = .ok plan) :
    PlanBound plan key := by
  have hkeyLen : key.val.length ≤ flowBound := by
    cases hkey with
    | inl he =>
      have hExact := ServerHelpers.method_key_exact method
      have hEq : ServerHelpers.methodKeySpec method = key :=
        Result.ok.inj (hExact.symm.trans he)
      rw [← hEq]
      exact ServerCapacity.methodKeySpec_bound method hbound
    | inr hk =>
      rw [hk]
      exact ServerCapacity.methodKeySpec_bound method hbound
  unfold request.bind_message_with_aliases at h
  obtain ⟨loopRes, hloop, h⟩ := bind_ok_decomp h
  rcases loopRes with ⟨rpc, input, disp, effect, reqs, address, batch, itemFilter,
    streaming, writer, operation, items, parent_items⟩
  have hloopProps := bind_message_with_aliases_loop_preserves message method aliases
    (alloc.vec.Vec.new request.Check) (alloc.vec.Vec.new request.Item)
    (alloc.vec.Vec.new (Option request.Address)) (⟨0, by decide⟩ : Std.Usize) B
    hmsg hB hbound empty_operationGood empty_itemsGood (by simp) (by simp) hloop
  rcases hloopProps with ⟨hrpc, hinput, hdisp, heffect, hreqs, haddr, hbatch,
    hfilter, hstream, hwriter, hopGood, hitGood, hopLen⟩
  rw [hrpc, hinput, hdisp, heffect, hreqs, haddr, hbatch, hfilter, hstream, hwriter] at h
  obtain ⟨awRes, haw, h⟩ := bind_ok_decomp h
  rcases awRes with ⟨b1, operation1, items1, parent_items1⟩
  have hawProps := apply_writer_preserves message method operation items parent_items
    aliases B hmsg hB hbound hopGood hitGood haw
  rcases hawProps with ⟨hopGood1, hitGood1, hwriterProps⟩
  have hopLenBound : operation1.val.length + 1 < UScalarTy.Usize.size := by
    cases hw : method.writer with
    | none =>
      simp only [hw] at hwriterProps
      have hroom' := hroom
      unfold ServerCapacity.MethodRoom at hroom'
      simp only [hw] at hroom'
      rw [hwriterProps]
      omega
    | some writer1 =>
      simp only [hw] at hwriterProps
      obtain ⟨hlenW, _⟩ := hwriterProps
      have hroom' := hroom
      unfold ServerCapacity.MethodRoom at hroom'
      simp only [hw] at hroom'
      omega
  cases hb : method.batch with
  | none =>
    simp only [hb] at h
    try simp only [bind_ok] at h
    repeat'
      first
      | split at h
      | exact plan_final_bound operation1 items1 none _ _ _ _ plan key
          hopGood1 hitGood1 hopLenBound hkeyLen planParentGood_none h
      | (obtain ⟨x, hx, h⟩ := bind_ok_decomp h)
  | some batch =>
    simp only [hb] at h
    cases hbp : batch.parent with
    | none =>
      simp only [hbp] at h
      try simp only [bind_ok] at h
      repeat'
        first
        | split at h
        | exact plan_final_bound operation1 items1 none _ _ _ _ plan key
            hopGood1 hitGood1 hopLenBound hkeyLen planParentGood_none h
        | (obtain ⟨x, hx, h⟩ := bind_ok_decomp h)
    | some binding =>
      simp only [hbp] at h
      obtain ⟨b2res, hb2, h⟩ := bind_ok_decomp h
      by_cases hb2true : b2res = true
      · rw [ite_eq_left hb2true] at h
        simp only [bind_ok] at h
        repeat'
          first
          | split at h
          | exact plan_final_bound operation1 items1 none _ _ _ _ plan key
              hopGood1 hitGood1 hopLenBound hkeyLen planParentGood_none h
          | (obtain ⟨x, hx, h⟩ := bind_ok_decomp h)
      · rw [ite_eq_right hb2true] at h
        obtain ⟨r, hr, h⟩ := bind_ok_decomp h
        obtain ⟨check, hcheck, h⟩ := bind_ok_decomp h
        obtain ⟨parentAddr, hpaddr, h⟩ := bind_ok_decomp h
        have hrmem : r ∈ method.requirements.val :=
          vec_index_mem method.requirements (⟨0, by decide⟩ : Std.Usize) hr
        have hcheckGood : AddressGood check.address :=
          collect_permission_good message binding r.permission aliases hcheck
        have hparEq : parentAddr = some check.address := by
          injection hpaddr with hpa
          exact hpa.symm
        rw [hparEq] at h
        try simp only [bind_ok] at h
        repeat'
          first
          | split at h
          | exact plan_final_bound operation1 items1 (some check.address) _ _ _ _ plan key
              hopGood1 hitGood1 hopLenBound hkeyLen (planParentGood_some hcheckGood) h
          | (obtain ⟨x, hx, h⟩ := bind_ok_decomp h)


private theorem parent_patterns_inner_returns_parent
    (out : alloc.vec.Vec domain.Pattern) (parent : domain.Pattern)
    (j : Std.Usize) {res : domain.Pattern × Bool}
    (h : request.parent_patterns_loop0_loop0 out parent j = .ok res) :
    res.1 = parent := by
  let body := fun j1 => request.parent_patterns_loop0_loop0.body out parent j1
  have hdone : ∀ x y, True → body x = .ok (.done y) → y.1 = parent := by
    intro j0 y _ hbody
    dsimp [body] at hbody
    unfold request.parent_patterns_loop0_loop0.body at hbody
    dsimp only at hbody
    by_cases hlt : j0 < alloc.vec.Vec.len out
    · rw [ite_eq_left hlt] at hbody
      obtain ⟨p, hp, hbody⟩ := bind_ok_decomp hbody
      by_cases heq : alloc.vec.Vec.len p.atoms = alloc.vec.Vec.len parent.atoms
      · rw [ite_eq_left heq] at hbody
        obtain ⟨b, hb, hbody⟩ := bind_ok_decomp hbody
        by_cases hbtrue : b = true
        · rw [ite_eq_left hbtrue] at hbody
          injection hbody with hEq
          injection hEq with hy
          cases hy
          rfl
        · rw [ite_eq_right hbtrue] at hbody
          obtain ⟨j1, hadd, hfinal⟩ := bind_ok_decomp hbody
          injection hfinal with hEq
          cases hEq
      · rw [ite_eq_right heq] at hbody
        obtain ⟨j1, hadd, hfinal⟩ := bind_ok_decomp hbody
        injection hfinal with hEq
        cases hEq
    · rw [ite_eq_right hlt] at hbody
      injection hbody with hEq
      injection hEq with hy
      cases hy
      rfl
  have hcont : ∀ x y, True → body x = .ok (.cont y) → True := by
    intro _ _ _ _; exact trivial
  have hloop : loop body j = .ok res := by
    unfold request.parent_patterns_loop0_loop0 at h
    exact h
  rcases loop_ok_post (body := body) (Inv := fun _ => True)
      (Post := fun _ res => res.1 = parent) hdone hcont hloop trivial with
    ⟨z, hz, hzbody, hpost⟩
  exact hpost

theorem parent_patterns_bound
    (patterns : Slice domain.Pattern)
    (hboundIn : ∀ p ∈ patterns.val, PatternBound p)
    {out : alloc.vec.Vec domain.Pattern}
    (h : request.parent_patterns patterns = .ok out) :
    ∀ q ∈ out.val, PatternBound q := by
  let State := alloc.vec.Vec domain.Pattern × Std.Usize
  let body : State → Result (ControlFlow State (alloc.vec.Vec domain.Pattern)) :=
    fun s => request.parent_patterns_loop0.body patterns s.1 s.2
  let Inv : State → Prop := fun s =>
    (∀ q ∈ s.1.val, PatternBound q) ∧ s.2.val ≤ patterns.val.length
  let Post : State → alloc.vec.Vec domain.Pattern → Prop := fun _ out =>
    ∀ q ∈ out.val, PatternBound q
  have hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post x y := by
    intro s y hs hbody
    rcases s with ⟨out0, i0⟩
    rcases hs with ⟨hgood, hle⟩
    dsimp [body] at hbody
    unfold request.parent_patterns_loop0.body at hbody
    dsimp only at hbody
    by_cases hlt : i0 < Slice.len patterns
    · rw [ite_eq_left hlt] at hbody
      obtain ⟨p, hp, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨parent, hparent, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨seenRes, hseen, hbody⟩ := bind_ok_decomp hbody
      rcases seenRes with ⟨parent1, seen⟩
      dsimp only at hbody
      by_cases hseenTrue : seen = true
      · rw [ite_eq_left hseenTrue] at hbody
        obtain ⟨out1, hout, hbody⟩ := bind_ok_decomp hbody
        obtain ⟨i1, hadd, hfinal⟩ := bind_ok_decomp hbody
        injection hfinal with hEq
        cases hEq
      · rw [ite_eq_right hseenTrue] at hbody
        obtain ⟨out1, hout, hbody⟩ := bind_ok_decomp hbody
        obtain ⟨i1, hadd, hfinal⟩ := bind_ok_decomp hbody
        injection hfinal with hEq
        cases hEq
    · rw [ite_eq_right hlt] at hbody
      injection hbody with hEq
      injection hEq with hy
      subst y
      exact hgood
  have hcont : ∀ x y, Inv x → body x = .ok (.cont y) → Inv y := by
    intro s y hs hbody
    rcases s with ⟨out0, i0⟩
    rcases hs with ⟨hgood, hle⟩
    dsimp [body] at hbody
    unfold request.parent_patterns_loop0.body at hbody
    dsimp only at hbody
    by_cases hlt : i0 < Slice.len patterns
    · rw [ite_eq_left hlt] at hbody
      obtain ⟨p, hp, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨parent, hparent, hbody⟩ := bind_ok_decomp hbody
      obtain ⟨seenRes, hseen, hbody⟩ := bind_ok_decomp hbody
      rcases seenRes with ⟨parent1, seen⟩
      dsimp only at hbody
      have hpmem : p ∈ patterns.val := by
        rcases Slice.index_usize_eq_ok_iff.mp hp with ⟨hltp, hxp⟩
        rw [← hxp]
        exact List.getElem_mem hltp
      have hparentBound : PatternBound parent := pattern_parent_bound hparent (hboundIn p hpmem)
      have hseenParent : parent1 = parent :=
        parent_patterns_inner_returns_parent out0 parent (⟨0, by decide⟩ : Std.Usize) hseen
      have hidx : i0.val < patterns.val.length := hlt
      have hsafe : i0.val + 1 < UScalarTy.Usize.size := by
        have hb := patterns.bound
        omega
      by_cases hseenTrue : seen = true
      · rw [ite_eq_left hseenTrue] at hbody
        obtain ⟨out1, hout, hbody⟩ := bind_ok_decomp hbody
        obtain ⟨i1, hadd, hfinal⟩ := bind_ok_decomp hbody
        injection hfinal with hEq
        injection hEq with hy
        subst y
        injection hout with houtEq
        subst out1
        have hi1val : i1.val = i0.val + 1 := by
          have hadd' := hadd
          rw [UScalar.add_of_lt i0 (⟨1, by decide⟩ : Std.Usize) hsafe] at hadd'
          injection hadd' with hEq2
          rw [← hEq2]
        refine ⟨hgood, ?_⟩
        change i1.val ≤ patterns.val.length
        rw [hi1val]
        omega
      · rw [ite_eq_right hseenTrue] at hbody
        obtain ⟨out1, hout, hbody⟩ := bind_ok_decomp hbody
        obtain ⟨i1, hadd, hfinal⟩ := bind_ok_decomp hbody
        injection hfinal with hEq
        injection hEq with hy
        subst y
        rw [alloc.vec.Vec.push_eq_ok_iff] at hout
        have hgoodNew : ∀ q ∈ out1.val, PatternBound q := by
          intro q hq
          rw [hout] at hq
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
          rcases hq with hq | rfl
          · exact hgood q hq
          · rw [hseenParent]
            exact hparentBound
        have hi1val : i1.val = i0.val + 1 := by
          have hadd' := hadd
          rw [UScalar.add_of_lt i0 (⟨1, by decide⟩ : Std.Usize) hsafe] at hadd'
          injection hadd' with hEq2
          rw [← hEq2]
        refine ⟨hgoodNew, ?_⟩
        change i1.val ≤ patterns.val.length
        rw [hi1val]
        omega
    · rw [ite_eq_right hlt] at hbody
      injection hbody with hEq
      cases hEq
  have hloop : loop body (alloc.vec.Vec.new domain.Pattern, (⟨0, by decide⟩ : Std.Usize)) =
      .ok out := by
    unfold request.parent_patterns at h
    unfold request.parent_patterns_loop0 at h
    exact h
  have hinit : Inv (alloc.vec.Vec.new domain.Pattern, (⟨0, by decide⟩ : Std.Usize)) := by
    refine ⟨?_, by simp⟩
    intro q hq
    simp at hq
  rcases loop_ok_post (body := body) (Inv := Inv) (Post := Post)
      (hdone := hdone) (hcont := hcont) (hloop := hloop) (hx := hinit) with
    ⟨z, hz, hzbody, hpost⟩
  exact hpost


theorem bind_with_aliases_planBound_binary
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : alloc.vec.Vec Std.U8) (aliases : Slice alias.Alias)
    (B : Nat) (plan : request.Plan) (key : name.Text)
    (hmsg : ∀ message : request.Message,
      request.binary.decode schema method bytes = .ok (.Ok message) →
        MessageBytesBound B message)
    (hB : B ≤ flowBound)
    (hbound : ServerCapacity.MethodBound method)
    (hroom : ServerCapacity.MethodRoom method)
    (hkey : server.method_key method = .ok key ∨
      key = ServerHelpers.methodKeySpec method)
    (h : request.bind_with_aliases schema method (.Protobuf bytes) aliases =
      .ok (.Ok plan)) :
    PlanBound plan key := by
  unfold request.bind_with_aliases at h
  simp only [alloc.vec.Vec.deref_eq] at h
  obtain ⟨r, hdec, h⟩ := bind_ok_decomp h
  cases r with
  | Ok message =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨p, hbind, hfinal⟩ := bind_ok_decomp h
    injection hfinal with hEq
    have hpeq : p = plan := core.result.Result.Ok.inj hEq
    rw [hpeq] at hbind
    exact bind_message_with_aliases_planBound method message aliases B plan key
      (hmsg message hdec) hB hbound hroom hkey hbind
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    injection h with hEq
    cases hEq

theorem bind_with_aliases_planBound_json
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : alloc.vec.Vec Std.U8) (aliases : Slice alias.Alias)
    (B : Nat) (plan : request.Plan) (key : name.Text)
    (hmsg : ∀ message : request.Message,
      request.json.decode schema method bytes = .ok (.Ok message) →
        MessageBytesBound B message)
    (hB : B ≤ flowBound)
    (hbound : ServerCapacity.MethodBound method)
    (hroom : ServerCapacity.MethodRoom method)
    (hkey : server.method_key method = .ok key ∨
      key = ServerHelpers.methodKeySpec method)
    (h : request.bind_with_aliases schema method (.ProtoJson bytes) aliases =
      .ok (.Ok plan)) :
    PlanBound plan key := by
  unfold request.bind_with_aliases at h
  simp only [alloc.vec.Vec.deref_eq] at h
  obtain ⟨r, hdec, h⟩ := bind_ok_decomp h
  cases r with
  | Ok message =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨p, hbind, hfinal⟩ := bind_ok_decomp h
    injection hfinal with hEq
    have hpeq : p = plan := core.result.Result.Ok.inj hEq
    rw [hpeq] at hbind
    exact bind_message_with_aliases_planBound method message aliases B plan key
      (hmsg message hdec) hB hbound hroom hkey hbind
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    injection h with hEq
    cases hEq

theorem bind_with_aliases_planBound
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (body : request.Body) (aliases : Slice alias.Alias)
    (B : Nat) (plan : request.Plan) (key : name.Text)
    (hBinaryMsg : ∀ (bytes : alloc.vec.Vec Std.U8) (message : request.Message),
      request.binary.decode schema method bytes = .ok (.Ok message) →
        MessageBytesBound B message)
    (hJSONMsg : ∀ (bytes : alloc.vec.Vec Std.U8) (message : request.Message),
      request.json.decode schema method bytes = .ok (.Ok message) →
        MessageBytesBound B message)
    (hB : B ≤ flowBound)
    (hbound : ServerCapacity.MethodBound method)
    (hroom : ServerCapacity.MethodRoom method)
    (hkey : server.method_key method = .ok key ∨
      key = ServerHelpers.methodKeySpec method)
    (h : request.bind_with_aliases schema method body aliases = .ok (.Ok plan)) :
    PlanBound plan key := by
  cases body with
  | Protobuf bytes =>
    exact bind_with_aliases_planBound_binary schema method bytes aliases B plan key
      (fun message hdec => hBinaryMsg bytes message hdec) hB hbound hroom hkey h
  | ProtoJson bytes =>
    exact bind_with_aliases_planBound_json schema method bytes aliases B plan key
      (fun message hdec => hJSONMsg bytes message hdec) hB hbound hroom hkey h

theorem bind_message_with_aliases_planBound_of_shape
    (method : descriptor.Method) (message : request.Message)
    (aliases : Slice alias.Alias) (B : Nat) (plan : request.Plan)
    (key : name.Text)
    (hmsg : MessageBytesBound B message) (hB : B ≤ flowBound)
    (hshape : MethodShape method)
    (hkey : server.method_key method = .ok key ∨
      key = ServerHelpers.methodKeySpec method)
    (h : request.bind_message_with_aliases method message aliases = .ok plan) :
    PlanBound plan key :=
  bind_message_with_aliases_planBound method message aliases B plan key
    hmsg hB hshape.bound hshape.room hkey h

end AuthzProof.PlanShapeLaws
