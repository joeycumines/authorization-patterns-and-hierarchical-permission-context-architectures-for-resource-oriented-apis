module
public import AuthzProof.ServerCapacity
public import AuthzProof.Binary
public import AuthzProof.ProtoJson

/-! Totality laws for request binding (`request.bind_message_with_aliases`,
`request.bind_with_aliases`), request decoders and their helpers. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.RequestTotalLaws

set_option maxHeartbeats 2000000

@[simp] theorem usize_size : UScalarTy.Usize.size = 18446744073709551616 := rfl

/-- A first-order computation is total when it returns an `ok` value. -/
def Total {α : Type} (r : Result α) : Prop := ∃ a, r = .ok a

theorem total_ok {α : Type} (a : α) : Total (.ok a) := ⟨a, rfl⟩

theorem total_bind {α β : Type} {r : Result α} {k : α → Result β}
    (hr : Total r) (hk : ∀ a, Total (k a)) : Total (r >>= k) := by
  rcases hr with ⟨a, rfl⟩
  exact hk a

theorem option_total {α β : Type} {o : Option β} (noneVal : Result α) (someFn : β → Result α)
    (hnone : Total noneVal) (hsome : ∀ x, Total (someFn x)) :
    Total (match o with | none => noneVal | some x => someFn x) := by
  cases o with
  | none => exact hnone
  | some x => exact hsome x

/-- A loop with a rank function that strictly decreases on every continuation
    is total, provided the rank fits the backend's loop budget for every state
    in the invariant. -/
theorem loop_total_of_invariant {α β : Type} [LoopBound α]
    (body : α → Result (ControlFlow α β)) (Inv : α → Prop) (rank : α → Nat)
    (hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y)
    (hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x)
    (hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow)
    (hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x) :
    ∀ x, Inv x → Total (loop body x) := by
  have hrun : ∀ n, ∀ x, Inv x → rank x = n →
      ∃ m y, m ≤ rank x + 1 ∧ Runs body x m (.ok y) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hrankx
      obtain ⟨flow, hflow⟩ := hbody x hx
      cases flow with
      | done y =>
        exact ⟨1, y, by omega, .done hflow⟩
      | cont y =>
        have hy : Inv y := hInv x hx y hflow
        have hlt : rank y < rank x := hrank x y hx hflow
        obtain ⟨m, z, hm, run⟩ := ih (rank y) (by omega) y hy rfl
        exact ⟨m + 1, z, by omega, .cont hflow run⟩
  intro x hx
  obtain ⟨m, y, hm, run⟩ := hrun (rank x) x hx rfl
  refine ⟨y, ?_⟩
  have hle : m ≤ LoopBound.steps x := Nat.le_trans hm (hfit x hx)
  simpa [loop] using run.iterate_eq hle

/-- Rank-decreasing loop theorem with a postcondition on the final value. -/
theorem loop_total_of_invariant_post {α β : Type} [LoopBound α]
    (body : α → Result (ControlFlow α β)) (Inv : α → Prop) (rank : α → Nat)
    (Post : β → Prop)
    (hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y)
    (hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x)
    (hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow)
    (hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x)
    (hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post y) :
    ∀ x, Inv x → ∃ y, loop body x = .ok y ∧ Post y := by
  have hrun : ∀ n, ∀ x, Inv x → rank x = n →
      ∃ m y, m ≤ rank x + 1 ∧ Runs body x m (.ok y) ∧ Post y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hrankx
      obtain ⟨flow, hflow⟩ := hbody x hx
      cases flow with
      | done y =>
        exact ⟨1, y, by omega, .done hflow, hdone x y hx hflow⟩
      | cont y =>
        have hy : Inv y := hInv x hx y hflow
        have hlt : rank y < rank x := hrank x y hx hflow
        obtain ⟨m, z, hm, run, post⟩ := ih (rank y) (by omega) y hy rfl
        exact ⟨m + 1, z, by omega, .cont hflow run, post⟩
  intro x hx
  obtain ⟨m, y, hm, run, post⟩ := hrun (rank x) x hx rfl
  refine ⟨y, ?_, post⟩
  have hle : m ≤ LoopBound.steps x := Nat.le_trans hm (hfit x hx)
  simpa [loop] using run.iterate_eq hle

/-- Generic totality for a generated increasing index loop over a slice of
    length bounded by `limit`, provided `LoopBound.steps` uses that index. -/
theorem loop_total_index {α β : Type} [LoopBound α]
    (body : α → Result (ControlFlow α β)) (idx : α → Std.Usize) (limit : Std.Usize)
    (hsteps : ∀ x, LoopBound.steps x = UScalarTy.Usize.size - (idx x).val)
    (hlimit : limit.val < UScalarTy.Usize.size)
    (Inv : α → Prop)
    (hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow)
    (hcont : ∀ x y, Inv x → body x = .ok (.cont y) →
      Inv y ∧ (idx y).val = (idx x).val + 1 ∧ (idx x).val < limit.val)
    (hstart : ∀ x, Inv x → (idx x).val ≤ limit.val) :
    ∀ x, Inv x → Total (loop body x) := by
  let Inv' : α → Prop := fun x => Inv x ∧ (idx x).val ≤ limit.val
  let rank : α → Nat := fun x => limit.val - (idx x).val
  have hInv' : ∀ x, Inv' x → ∀ y, body x = .ok (.cont y) → Inv' y := by
    intro x hx y hc
    obtain ⟨hy, hidx, _⟩ := hcont x y hx.1 hc
    refine ⟨hy, ?_⟩
    omega
  have hfit : ∀ x, Inv' x → rank x + 1 ≤ LoopBound.steps x := by
    intro x hx
    rw [hsteps x, usize_size]
    have hxle := hx.2
    have hlim : limit.val < 18446744073709551616 := by simpa [usize_size] using hlimit
    dsimp [rank]
    omega
  have hbody' : ∀ x, Inv' x → ∃ flow, body x = .ok flow := fun x hx => hbody x hx.1
  have hrank : ∀ x y, Inv' x → body x = .ok (.cont y) → rank y < rank x := by
    intro x y hx hc
    obtain ⟨hy, hidx, hlt⟩ := hcont x y hx.1 hc
    dsimp [rank]
    omega
  intro x hx
  exact loop_total_of_invariant body Inv' rank hInv' hfit hbody' hrank x
    ⟨hx, hstart x hx⟩


/-- Index-loop totality with a postcondition. -/
theorem loop_total_index_post {α β : Type} [LoopBound α]
    (body : α → Result (ControlFlow α β)) (idx : α → Std.Usize) (limit : Std.Usize)
    (hsteps : ∀ x, LoopBound.steps x = UScalarTy.Usize.size - (idx x).val)
    (hlimit : limit.val < UScalarTy.Usize.size)
    (Inv : α → Prop)
    (hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow)
    (hcont : ∀ x y, Inv x → body x = .ok (.cont y) →
      Inv y ∧ (idx y).val = (idx x).val + 1 ∧ (idx x).val < limit.val)
    (hstart : ∀ x, Inv x → (idx x).val ≤ limit.val)
    (Post : β → Prop)
    (hdone : ∀ x y, Inv x → body x = .ok (.done y) → Post y) :
    ∀ x, Inv x → ∃ y, loop body x = .ok y ∧ Post y := by
  let Inv' : α → Prop := fun x => Inv x ∧ (idx x).val ≤ limit.val
  let rank : α → Nat := fun x => limit.val - (idx x).val
  have hInv' : ∀ x, Inv' x → ∀ y, body x = .ok (.cont y) → Inv' y := by
    intro x hx y hc
    obtain ⟨hy, hidx, _⟩ := hcont x y hx.1 hc
    refine ⟨hy, ?_⟩
    omega
  have hfit : ∀ x, Inv' x → rank x + 1 ≤ LoopBound.steps x := by
    intro x hx
    rw [hsteps x, usize_size]
    have hxle := hx.2
    have hlim : limit.val < 18446744073709551616 := by simpa [usize_size] using hlimit
    dsimp [rank]
    omega
  have hbody' : ∀ x, Inv' x → ∃ flow, body x = .ok flow := fun x hx => hbody x hx.1
  have hrank : ∀ x y, Inv' x → body x = .ok (.cont y) → rank y < rank x := by
    intro x y hx hc
    obtain ⟨hy, hidx, hlt⟩ := hcont x y hx.1 hc
    dsimp [rank]
    omega
  have hdone' : ∀ x y, Inv' x → body x = .ok (.done y) → Post y :=
    fun x y hx => hdone x y hx.1
  intro x hx
  exact loop_total_of_invariant_post body Inv' rank Post hInv' hfit hbody' hrank hdone' x
    ⟨hx, hstart x hx⟩

theorem bind_message_with_aliases_loop_total_shape
    (method : descriptor.Method) (message : request.Message) (aliases : Slice alias.Alias)
    (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address)) (i : Std.Usize)
    (hCollect : ∀ (r : descriptor.Requirement) (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.collect_requirement message method r operation items parent_items aliases))
    (hi : i.val ≤ method.requirements.val.length) :
    ∃ (res : name.Text × name.Text × descriptor.Disposition × descriptor.MethodEffect ×
        alloc.vec.Vec descriptor.Requirement × Option descriptor.Address × Option descriptor.Batch ×
        Option descriptor.Permission × Bool × Option guards.Writer ×
        alloc.vec.Vec request.Check × alloc.vec.Vec request.Item ×
        alloc.vec.Vec (Option request.Address)),
      request.bind_message_with_aliases_loop method message aliases operation items parent_items i = .ok res ∧
      ∃ (op : alloc.vec.Vec request.Check) (it : alloc.vec.Vec request.Item)
        (par : alloc.vec.Vec (Option request.Address)),
        res = (method.rpc, method.input, method.disposition, method.effect,
          method.requirements, method.address, method.batch, method.item_filter,
          method.server_streaming, method.writer, op, it, par) := by
  let stateTy := alloc.vec.Vec request.Check × alloc.vec.Vec request.Item ×
      alloc.vec.Vec (Option request.Address) × Std.Usize
  let resultTy := name.Text × name.Text × descriptor.Disposition × descriptor.MethodEffect ×
        alloc.vec.Vec descriptor.Requirement × Option descriptor.Address × Option descriptor.Batch ×
        Option descriptor.Permission × Bool × Option guards.Writer ×
        alloc.vec.Vec request.Check × alloc.vec.Vec request.Item ×
        alloc.vec.Vec (Option request.Address)
  let body : stateTy → Result (ControlFlow stateTy resultTy) :=
    fun state => request.bind_message_with_aliases_loop.body method message aliases
      state.1 state.2.1 state.2.2.1 state.2.2.2
  let Inv : stateTy → Prop := fun state => state.2.2.2.val ≤ method.requirements.val.length
  let Post : resultTy → Prop := fun res =>
    ∃ (op : alloc.vec.Vec request.Check) (it : alloc.vec.Vec request.Item)
      (par : alloc.vec.Vec (Option request.Address)),
      res = (method.rpc, method.input, method.disposition, method.effect,
        method.requirements, method.address, method.batch, method.item_filter,
        method.server_streaming, method.writer, op, it, par)
  have htotal := loop_total_index_post body (fun state => state.2.2.2) method.requirements.len
    (by intro x; simp [LoopBound.steps])
    (by simpa [usize_size] using method.requirements.bound)
    Inv
    (by
      intro x hx
      dsimp [body]
      unfold request.bind_message_with_aliases_loop.body
      dsimp only
      by_cases hlt : x.2.2.2 < method.requirements.len
      case pos =>
        rw [ite_eq_left hlt]
        have hltv : x.2.2.2.val < method.requirements.val.length := hlt
        have hidx : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice descriptor.Requirement)
            method.requirements x.2.2.2 =
            .ok (method.requirements.val[x.2.2.2.val]'hltv) := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
            (Slice.index_usize_of_lt method.requirements.deref x.2.2.2 hltv)
        rw [hidx]
        simp only [bind_ok]
        obtain ⟨res, hres⟩ := hCollect
          ((method.requirements.val)[x.2.2.2.val]'hltv) x.1 x.2.1 x.2.2.1
        rw [hres]
        simp only [bind_ok]
        have hroom : x.2.2.2.val + 1 < UScalarTy.Usize.size := by
          have hlen := method.requirements.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x.2.2.2 (⟨1, by decide⟩ : Std.Usize) hroom]
        exact ⟨_, rfl⟩
      case neg =>
        rw [ite_eq_right hlt]
        exact ⟨_, rfl⟩)
    (by
      intro x y hx hbodyEq
      by_cases hlt : x.2.2.2 < method.requirements.len
      case neg =>
        dsimp [body] at hbodyEq
        unfold request.bind_message_with_aliases_loop.body at hbodyEq
        dsimp only at hbodyEq
        rw [ite_eq_right hlt] at hbodyEq
        simp at hbodyEq
      case pos =>
        dsimp [body] at hbodyEq
        unfold request.bind_message_with_aliases_loop.body at hbodyEq
        dsimp only at hbodyEq
        rw [ite_eq_left hlt] at hbodyEq
        have hltv : x.2.2.2.val < method.requirements.val.length := hlt
        have hidx : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice descriptor.Requirement)
            method.requirements x.2.2.2 =
            .ok (method.requirements.val[x.2.2.2.val]'hltv) := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
            (Slice.index_usize_of_lt method.requirements.deref x.2.2.2 hltv)
        rw [hidx] at hbodyEq
        simp only [bind_ok] at hbodyEq
        obtain ⟨res, hres⟩ := hCollect
          ((method.requirements.val)[x.2.2.2.val]'hltv) x.1 x.2.1 x.2.2.1
        rw [hres] at hbodyEq
        simp only [bind_ok] at hbodyEq
        have hroom : x.2.2.2.val + 1 < UScalarTy.Usize.size := by
          have hlen := method.requirements.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x.2.2.2 (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
        simp only [bind_ok] at hbodyEq
        injection hbodyEq with hcontEq
        injection hcontEq with htuple
        have hyidx : y.2.2.2.val = x.2.2.2.val + 1 := by
          cases htuple
          simp
        have hyval : y.2.2.2.val ≤ method.requirements.val.length := by
          have hlen : method.requirements.val.length < 18446744073709551616 := by
            simpa [usize_size] using method.requirements.bound
          omega
        exact ⟨hyval, hyidx, hlt⟩)
    (by intro x hx; exact hx)
    Post
    (by
      intro x y hx hdoneEq
      dsimp [body] at hdoneEq
      unfold request.bind_message_with_aliases_loop.body at hdoneEq
      dsimp only at hdoneEq
      by_cases hlt : x.2.2.2 < method.requirements.len
      case pos =>
        rw [ite_eq_left hlt] at hdoneEq
        have hltv : x.2.2.2.val < method.requirements.val.length := hlt
        have hidx : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice descriptor.Requirement)
            method.requirements x.2.2.2 =
            .ok (method.requirements.val[x.2.2.2.val]'hltv) := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
            (Slice.index_usize_of_lt method.requirements.deref x.2.2.2 hltv)
        rw [hidx] at hdoneEq
        simp only [bind_ok] at hdoneEq
        obtain ⟨res, hres⟩ := hCollect
          ((method.requirements.val)[x.2.2.2.val]'hltv) x.1 x.2.1 x.2.2.1
        rw [hres] at hdoneEq
        simp only [bind_ok] at hdoneEq
        have hroom : x.2.2.2.val + 1 < UScalarTy.Usize.size := by
          have hlen := method.requirements.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x.2.2.2 (⟨1, by decide⟩ : Std.Usize) hroom] at hdoneEq
        simp only [bind_ok] at hdoneEq
        injection hdoneEq with heq
        cases heq
      case neg =>
        rw [ite_eq_right hlt] at hdoneEq
        simp only [Result.ok.injEq] at hdoneEq
        refine ⟨x.1, x.2.1, x.2.2.1, ?_⟩
        cases hdoneEq
        rfl)
  obtain ⟨res, hloop, hpost⟩ := htotal (operation, items, parent_items, i) hi
  exact ⟨res, by simpa [body, request.bind_message_with_aliases_loop] using hloop, hpost⟩


/-- `bind_message_with_aliases` is total whenever its requirement loop,
writer application, batch checks, batch-parent permission collection and flags
are total. The loop is discharged from `collect_requirement` totality above. -/
theorem bind_message_with_aliases_total_of_uniform
    (method : descriptor.Method) (message : request.Message) (aliases : Slice alias.Alias)
    (hCollect : ∃ F : descriptor.Requirement → alloc.vec.Vec request.Check →
        alloc.vec.Vec request.Item → alloc.vec.Vec (Option request.Address) →
        alloc.vec.Vec request.Check × alloc.vec.Vec request.Item ×
          alloc.vec.Vec (Option request.Address),
      ∀ r operation items parent_items,
        request.collect_requirement message method r operation items parent_items aliases =
          .ok (F r operation items parent_items))
    (hApplyWriter : ∃ F : alloc.vec.Vec request.Check → alloc.vec.Vec request.Item →
        alloc.vec.Vec (Option request.Address) →
        Bool × alloc.vec.Vec request.Check × alloc.vec.Vec request.Item ×
          alloc.vec.Vec (Option request.Address),
      ∀ operation items parent_items,
        request.apply_writer message method operation items parent_items aliases =
          .ok (F operation items parent_items))
    (hCollectPermission : ∃ F : descriptor.Binding → descriptor.Permission → request.Check,
      ∀ binding permission,
        request.collect_permission message binding permission aliases =
          .ok (F binding permission))
    (hBatchHoisted : ∃ F : descriptor.Method → Bool,
      ∀ m, request.batch_hoisted_conflict message m = .ok (F m))
    (hBatchInvalid : ∃ F : descriptor.Method → Bool,
      ∀ m, request.batch_items_invalid message m = .ok (F m))
    (hHoistedAllow : ∃ F : descriptor.Method → Option Bool,
      ∀ m, request.hoisted_allow_missing message m = .ok (F m))
    (hBatchPartial : ∃ F : descriptor.Method → Bool,
      ∀ m, request.batch_partial m message = .ok (F m))
    (hFlag : ∃ F : Slice Std.U8 → Bool,
      ∀ bytes, request.flag message bytes = .ok (F bytes)) :
    Total (request.bind_message_with_aliases method message aliases) := by
  obtain ⟨collectRes, hCollectEq⟩ := hCollect
  obtain ⟨applyRes, hApplyEq⟩ := hApplyWriter
  obtain ⟨collectPermRes, hCollectPermEq⟩ := hCollectPermission
  obtain ⟨batchHoistedRes, hBatchHoistedEq⟩ := hBatchHoisted
  obtain ⟨batchInvalidRes, hBatchInvalidEq⟩ := hBatchInvalid
  obtain ⟨hoistedAllowRes, hHoistedAllowEq⟩ := hHoistedAllow
  obtain ⟨batchPartialRes, hBatchPartialEq⟩ := hBatchPartial
  obtain ⟨flagRes, hFlagEq⟩ := hFlag
  unfold Total
  unfold request.bind_message_with_aliases
  have hCollectPoint : ∀ (r : descriptor.Requirement) (operation : alloc.vec.Vec request.Check)
      (items : alloc.vec.Vec request.Item)
      (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.collect_requirement message method r operation items parent_items aliases) :=
    fun r op it par => ⟨collectRes r op it par, hCollectEq r op it par⟩
  obtain ⟨res, hloopEq, op, it, par, hres⟩ :=
    bind_message_with_aliases_loop_total_shape method message aliases
      (alloc.vec.Vec.new request.Check) (alloc.vec.Vec.new request.Item)
      (alloc.vec.Vec.new (Option request.Address)) ⟨0, by decide⟩ hCollectPoint (by simp)
  rw [hres] at hloopEq
  rw [hloopEq]
  simp only [bind_ok, lift, alloc.vec.Vec.is_empty, alloc.vec.Vec.index,
    core.slice.index.SliceIndexUsizeSlice, Slice.index_usize,
    hApplyEq, hCollectPermEq, hBatchHoistedEq,
    hBatchInvalidEq, hHoistedAllowEq, hBatchPartialEq, hFlagEq]
  repeat (first
    | split
    | exact ⟨_, rfl⟩
    | simp only [bind_ok, lift])
  all_goals simp_all

/-- Pointwise-total wrapper of `bind_message_with_aliases_total_of_uniform`. -/
theorem bind_message_with_aliases_total
    (method : descriptor.Method) (message : request.Message) (aliases : Slice alias.Alias)
    (hCollect : ∀ (r : descriptor.Requirement) (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.collect_requirement message method r operation items parent_items aliases))
    (hApplyWriter : ∀ (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.apply_writer message method operation items parent_items aliases))
    (hCollectPermission : ∀ (binding : descriptor.Binding)
        (permission : descriptor.Permission),
      Total (request.collect_permission message binding permission aliases))
    (hBatchHoisted : ∀ (m : descriptor.Method),
      Total (request.batch_hoisted_conflict message m))
    (hBatchInvalid : ∀ (m : descriptor.Method),
      Total (request.batch_items_invalid message m))
    (hHoistedAllow : ∀ (m : descriptor.Method),
      Total (request.hoisted_allow_missing message m))
    (hBatchPartial : ∀ (m : descriptor.Method),
      Total (request.batch_partial m message))
    (hFlag : ∀ (bytes : Slice Std.U8), Total (request.flag message bytes)) :
    Total (request.bind_message_with_aliases method message aliases) := by
  classical
  refine bind_message_with_aliases_total_of_uniform method message aliases
    ⟨fun r op it par => Classical.choose (hCollect r op it par),
      fun r op it par => Classical.choose_spec (hCollect r op it par)⟩
    ⟨fun op it par => Classical.choose (hApplyWriter op it par),
      fun op it par => Classical.choose_spec (hApplyWriter op it par)⟩
    ⟨fun binding permission => Classical.choose (hCollectPermission binding permission),
      fun binding permission => Classical.choose_spec (hCollectPermission binding permission)⟩
    ⟨fun m => Classical.choose (hBatchHoisted m),
      fun m => Classical.choose_spec (hBatchHoisted m)⟩
    ⟨fun m => Classical.choose (hBatchInvalid m),
      fun m => Classical.choose_spec (hBatchInvalid m)⟩
    ⟨fun m => Classical.choose (hHoistedAllow m),
      fun m => Classical.choose_spec (hHoistedAllow m)⟩
    ⟨fun m => Classical.choose (hBatchPartial m),
      fun m => Classical.choose_spec (hBatchPartial m)⟩
    ⟨fun bytes => Classical.choose (hFlag bytes),
      fun bytes => Classical.choose_spec (hFlag bytes)⟩

/-- Totality of `bind_message_with_aliases_loop` (shape-erased). -/
theorem bind_message_with_aliases_loop_total
    (method : descriptor.Method) (message : request.Message) (aliases : Slice alias.Alias)
    (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address)) (i : Std.Usize)
    (hCollect : ∀ (r : descriptor.Requirement) (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.collect_requirement message method r operation items parent_items aliases))
    (hi : i.val ≤ method.requirements.val.length) :
    Total (request.bind_message_with_aliases_loop method message aliases operation items parent_items i) := by
  obtain ⟨res, hres, _⟩ :=
    bind_message_with_aliases_loop_total_shape method message aliases operation items parent_items i
      hCollect hi
  exact ⟨res, hres⟩

/-- `bind_with_aliases` is total whenever the binary and ProtoJSON decoders
    have total outer computations and binding total for every decoded message.
    The inner decoder `Result` may still be `.Err`; those branches return
    `.ok (.Err e)`. -/
theorem bind_with_aliases_total
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (body : request.Body) (aliases : Slice alias.Alias)
    (hBinary : ∀ bytes : Slice Std.U8,
      Total (request.binary.decode schema method bytes))
    (hJson : ∀ bytes : Slice Std.U8,
      Total (request.json.decode schema method bytes))
    (hBind : ∀ message : request.Message,
      Total (request.bind_message_with_aliases method message aliases)) :
    Total (request.bind_with_aliases schema method body aliases) := by
  unfold Total
  cases body with
  | Protobuf bytes =>
    unfold request.bind_with_aliases
    dsimp only
    simp only [alloc.vec.Vec.deref_eq]
    obtain ⟨r, hr⟩ := hBinary bytes
    rw [hr]
    simp only [bind_ok]
    cases r with
    | Ok message =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨plan, hplan⟩ := hBind message
      rw [hplan]
      exact ⟨_, rfl⟩
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
  | ProtoJson bytes =>
    unfold request.bind_with_aliases
    dsimp only
    simp only [alloc.vec.Vec.deref_eq]
    obtain ⟨r, hr⟩ := hJson bytes
    rw [hr]
    simp only [bind_ok]
    cases r with
    | Ok message =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨plan, hplan⟩ := hBind message
      rw [hplan]
      exact ⟨_, rfl⟩
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]

theorem bind_with_aliases_binary_ok
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (aliases : Slice alias.Alias)
    (message : request.Message) (plan : request.Plan)
    (hdec : request.binary.decode schema method bytes = .ok (.Ok message))
    (hbind : request.bind_message_with_aliases method message aliases = .ok plan) :
    request.bind_with_aliases schema method (.Protobuf bytes) aliases = .ok (.Ok plan) := by
  simp [request.bind_with_aliases, hdec, hbind, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.deref_eq]

theorem bind_with_aliases_binary_error
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (aliases : Slice alias.Alias)
    (e : request.DecodeError)
    (hdec : request.binary.decode schema method bytes = .ok (.Err e)) :
    request.bind_with_aliases schema method (.Protobuf bytes) aliases = .ok (.Err e) := by
  simp [request.bind_with_aliases, hdec, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, alloc.vec.Vec.deref_eq]

theorem bind_with_aliases_json_ok
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (aliases : Slice alias.Alias)
    (message : request.Message) (plan : request.Plan)
    (hdec : request.json.decode schema method bytes = .ok (.Ok message))
    (hbind : request.bind_message_with_aliases method message aliases = .ok plan) :
    request.bind_with_aliases schema method (.ProtoJson bytes) aliases = .ok (.Ok plan) := by
  simp [request.bind_with_aliases, hdec, hbind, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.deref_eq]

theorem bind_with_aliases_json_error
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (aliases : Slice alias.Alias)
    (e : request.DecodeError)
    (hdec : request.json.decode schema method bytes = .ok (.Err e)) :
    request.bind_with_aliases schema method (.ProtoJson bytes) aliases = .ok (.Err e) := by
  simp [request.bind_with_aliases, hdec, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, alloc.vec.Vec.deref_eq]

#print axioms bind_message_with_aliases_loop_total_shape
#print axioms bind_message_with_aliases_loop_total
#print axioms bind_message_with_aliases_total_of_uniform
#print axioms bind_message_with_aliases_total
#print axioms bind_with_aliases_total
#print axioms bind_with_aliases_binary_ok
#print axioms bind_with_aliases_binary_error
#print axioms bind_with_aliases_json_ok
#print axioms bind_with_aliases_json_error

-- ---------------------------------------------------------------------------
-- Decoder schema lookup loops

theorem binary_message_id_loop_total
    (schema : descriptor.schema.Schema) (name1 : name.Text) :
    ∀ i : Std.Usize, i.val ≤ schema.messages.val.length →
      Total (request.binary.message_id_loop schema name1 i) := by
  apply loop_total_index
    (fun i => request.binary.message_id_loop.body schema name1 i)
    (fun i => i) schema.messages.len
  · intro x; simp [LoopBound.steps]
  · simpa [usize_size] using schema.messages.bound
  · intro x hx
    unfold request.binary.message_id_loop.body
    dsimp only
    by_cases hlt : x < schema.messages.len
    case pos =>
      rw [ite_eq_left hlt]
      have hltv : x.val < schema.messages.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
          schema.messages x = .ok (schema.messages.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt schema.messages.deref x hltv)
      rw [hidx]
      simp only [bind_ok]
      rw [textEquality (schema.messages.val[x.val]'hltv).name name1]
      simp only [bind_ok]
      by_cases hb : (schema.messages.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb]; simp
      · rw [decide_eq_false hb]; simp only [Bool.false_eq_true, ite_false]
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := schema.messages.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom]
        exact ⟨_, rfl⟩
    case neg =>
      rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩
  · intro x y hx hbodyEq
    by_cases hlt : x < schema.messages.len
    case neg =>
      unfold request.binary.message_id_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_right hlt] at hbodyEq
      simp at hbodyEq
    case pos =>
      unfold request.binary.message_id_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_left hlt] at hbodyEq
      have hltv : x.val < schema.messages.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
          schema.messages x = .ok (schema.messages.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt schema.messages.deref x hltv)
      rw [hidx] at hbodyEq
      simp only [bind_ok] at hbodyEq
      rw [textEquality (schema.messages.val[x.val]'hltv).name name1] at hbodyEq
      simp only [bind_ok] at hbodyEq
      by_cases hb : (schema.messages.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb] at hbodyEq
        simp at hbodyEq
      · rw [decide_eq_false hb] at hbodyEq
        simp only [Bool.false_eq_true, ite_false] at hbodyEq
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := schema.messages.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
        simp only [bind_ok] at hbodyEq
        injection hbodyEq with hcontEq
        injection hcontEq with hy
        refine ⟨?_, ?_, hlt⟩
        · rw [← hy]
          change x.val + 1 ≤ schema.messages.val.length
          omega
        · rw [← hy]
  · intro x hx; exact hx

theorem binary_message_id_total
    (schema : descriptor.schema.Schema) (name1 : name.Text) :
    Total (request.binary.message_id schema name1) := by
  have h := binary_message_id_loop_total schema name1 ⟨0, by decide⟩ (by simp)
  simpa [request.binary.message_id] using h

theorem json_message_id_loop_total
    (schema : descriptor.schema.Schema) (name1 : name.Text) :
    ∀ i : Std.Usize, i.val ≤ schema.messages.val.length →
      Total (request.json.message_id_loop schema name1 i) := by
  apply loop_total_index
    (fun i => request.json.message_id_loop.body schema name1 i)
    (fun i => i) schema.messages.len
  · intro x; simp [LoopBound.steps]
  · simpa [usize_size] using schema.messages.bound
  · intro x hx
    unfold request.json.message_id_loop.body
    dsimp only
    by_cases hlt : x < schema.messages.len
    case pos =>
      rw [ite_eq_left hlt]
      have hltv : x.val < schema.messages.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
          schema.messages x = .ok (schema.messages.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt schema.messages.deref x hltv)
      rw [hidx]
      simp only [bind_ok]
      rw [textEquality (schema.messages.val[x.val]'hltv).name name1]
      simp only [bind_ok]
      by_cases hb : (schema.messages.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb]; simp
      · rw [decide_eq_false hb]; simp only [Bool.false_eq_true, ite_false]
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := schema.messages.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom]
        exact ⟨_, rfl⟩
    case neg =>
      rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩
  · intro x y hx hbodyEq
    by_cases hlt : x < schema.messages.len
    case neg =>
      unfold request.json.message_id_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_right hlt] at hbodyEq
      simp at hbodyEq
    case pos =>
      unfold request.json.message_id_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_left hlt] at hbodyEq
      have hltv : x.val < schema.messages.val.length := hlt
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Message)
          schema.messages x = .ok (schema.messages.val[x.val]'hltv) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt schema.messages.deref x hltv)
      rw [hidx] at hbodyEq
      simp only [bind_ok] at hbodyEq
      rw [textEquality (schema.messages.val[x.val]'hltv).name name1] at hbodyEq
      simp only [bind_ok] at hbodyEq
      by_cases hb : (schema.messages.val[x.val]'hltv).name = name1
      · rw [decide_eq_true hb] at hbodyEq
        simp at hbodyEq
      · rw [decide_eq_false hb] at hbodyEq
        simp only [Bool.false_eq_true, ite_false] at hbodyEq
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := schema.messages.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
        simp only [bind_ok] at hbodyEq
        injection hbodyEq with hcontEq
        injection hcontEq with hy
        refine ⟨?_, ?_, hlt⟩
        · rw [← hy]
          change x.val + 1 ≤ schema.messages.val.length
          omega
        · rw [← hy]
  · intro x hx; exact hx

theorem json_message_id_total
    (schema : descriptor.schema.Schema) (name1 : name.Text) :
    Total (request.json.message_id schema name1) := by
  have h := json_message_id_loop_total schema name1 ⟨0, by decide⟩ (by simp)
  simpa [request.json.message_id] using h

theorem binary_row_empty_total : Total (request.binary.Row.empty) := ⟨_, rfl⟩

-- ---------------------------------------------------------------------------
-- Outer decoder totality and malformed/rejection branches

theorem binary_decode_too_large
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (big : 4194304 < bytes.val.length) :
    request.binary.decode schema method bytes = .ok (.Err .TooLarge) :=
  AuthzProof.Binary.decode_oversized schema method bytes big

theorem binary_decode_message_id_error
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (e : request.DecodeError)
    (small : bytes.val.length ≤ 4194304)
    (hmid : request.binary.message_id schema method.input = .ok (.Err e)) :
    request.binary.decode schema method bytes = .ok (.Err e) := by
  unfold request.binary.decode
  dsimp only
  have hnot : ¬ (Slice.len bytes > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (bytes.val.length > 4194304)
    omega
  rw [ite_eq_right hnot]
  rw [hmid]
  simp only [bind_ok]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

theorem binary_decode_small_total
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (small : bytes.val.length ≤ 4194304)
    (hloop : ∀ (decoder : request.binary.Decoder) (offset : Std.Usize),
      Total (request.binary.decode_loop schema method.rpc method.input method.disposition
        method.effect method.requirements method.address method.batch method.item_filter
        method.server_streaming method.writer bytes decoder offset)) :
    Total (request.binary.decode schema method bytes) := by
  unfold Total
  unfold request.binary.decode
  dsimp only
  have hnot : ¬ (Slice.len bytes > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (bytes.val.length > 4194304)
    omega
  rw [ite_eq_right hnot]
  obtain ⟨inner, hmid⟩ := binary_message_id_total schema method.input
  rw [hmid]
  simp only [bind_ok]
  cases inner with
  | Err e =>
    refine ⟨.Err e, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  | Ok id =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      request.binary.Row.empty, alloc.vec.Vec.push]
    exact hloop _ _

theorem binary_decode_total
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8)
    (hloop : ∀ (decoder : request.binary.Decoder) (offset : Std.Usize),
      Total (request.binary.decode_loop schema method.rpc method.input method.disposition
        method.effect method.requirements method.address method.batch method.item_filter
        method.server_streaming method.writer bytes decoder offset)) :
    Total (request.binary.decode schema method bytes) := by
  by_cases big : 4194304 < bytes.val.length
  · refine ⟨.Err .TooLarge, ?_⟩
    exact binary_decode_too_large schema method bytes big
  · have small : bytes.val.length ≤ 4194304 := by omega
    exact binary_decode_small_total schema method bytes small hloop

theorem json_decode_parse_reduce_error
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (e : json.Error) (de : request.DecodeError)
    (hparse : json.parse bytes false = .ok (.Err e))
    (hmap : request.json.map_json_error e = .ok de) :
    request.json.decode schema method bytes = .ok (.Err de) := by
  unfold request.json.decode
  rw [hparse]
  simp only [bind_ok]
  rw [hmap]
  simp only [bind_ok]

theorem json_decode_message_id_error
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (doc : json.Document)
    (e : request.DecodeError)
    (hparse : json.parse bytes false = .ok (.Ok doc))
    (hmid : request.json.message_id schema method.input = .ok (.Err e)) :
    request.json.decode schema method bytes = .ok (.Err e) := by
  unfold request.json.decode
  rw [hparse]
  simp only [bind_ok]
  rw [hmid]
  simp only [bind_ok]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

theorem json_decode_total
    (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8)
    (hparse : Total (json.parse bytes false))
    (hloop : ∀ (v1 : alloc.vec.Vec json.Value) (i : Std.Usize)
        (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
        (idx : Std.Usize),
      Total (request.json.decode_loop schema method.rpc method.input method.disposition
        method.effect method.requirements method.address method.batch method.item_filter
        method.server_streaming method.writer v1 i rows work idx)) :
    Total (request.json.decode schema method bytes) := by
  unfold Total
  unfold request.json.decode
  obtain ⟨parsed, hparsed⟩ := hparse
  rw [hparsed]
  simp only [bind_ok]
  cases parsed with
  | Err e =>
    dsimp only
    obtain ⟨de, hde, _⟩ := AuthzProof.ProtoJson.map_json_error_total e
    rw [hde]
    simp only [bind_ok]
    exact ⟨.Err de, rfl⟩
  | Ok doc =>
    dsimp only
    obtain ⟨mid, hmid⟩ := json_message_id_total schema method.input
    rw [hmid]
    simp only [bind_ok]
    cases mid with
    | Err e =>
      refine ⟨.Err e, ?_⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
    | Ok id =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        alloc.vec.Vec.push]
      exact hloop _ _ _ _ _

#print axioms binary_message_id_total
#print axioms json_message_id_total
#print axioms binary_decode_small_total
#print axioms binary_decode_total
#print axioms json_decode_parse_reduce_error
#print axioms json_decode_message_id_error
#print axioms json_decode_total

-- ---------------------------------------------------------------------------
-- Generic iterator-loop totality and simple request scans

theorem loop_total_iter {α β γ : Type} [LoopBound α]
    (body : α → Result (ControlFlow α β)) (it : α → core.slice.iter.Iter γ)
    (hsteps : ∀ x, LoopBound.steps x = (it x).remaining.length + 1)
    (hbody : ∀ x, ∃ flow, body x = .ok flow)
    (hadvance : ∀ x y, body x = .ok (.cont y) →
      ∃ z, (it x).remaining = z :: (it y).remaining) :
    ∀ x, Total (loop body x) := by
  let rank : α → Nat := fun x => (it x).remaining.length
  have hmain := loop_total_of_invariant body (fun _ => True) rank
    (fun _ _ _ _ => trivial)
    (fun x _ => by rw [hsteps x]; dsimp [rank]; omega)
    (fun x _ => hbody x)
    (fun x y _ hcont => by
      obtain ⟨z, hz⟩ := hadvance x y hcont
      dsimp [rank]
      rw [hz]
      simp)
  intro x
  exact hmain x trivial

theorem row_field_loop_total (iter : core.slice.iter.Iter request.Field)
    (name1 : Slice Std.U8) :
    Total (request.Row.field_loop iter name1) := by
  apply loop_total_iter
    (fun it => request.Row.field_loop.body name1 it) (fun it => it)
  · intro x; simp [LoopBound.steps]
  · intro it
    obtain ⟨xs⟩ := it
    cases xs with
    | nil =>
      refine ⟨ControlFlow.done none, ?_⟩
      simp [request.Row.field_loop.body]
    | cons f fs =>
      unfold request.Row.field_loop.body
      simp only [IteratorSliceIter.next_cons, bind_ok, alloc.vec.Vec.is_empty]
      by_cases hemp : f.values.val.isEmpty
      · simp only [hemp, ite_true]
        exact ⟨_, rfl⟩
      · simp only [hemp]
        rw [textIs]
        simp only [bind_ok]
        by_cases hname : f.name.val = name1.val
        · simp only [decide_eq_true hname, ite_true]
          exact ⟨_, rfl⟩
        · simp only [decide_eq_false hname, Bool.false_eq_true, ite_false]
          exact ⟨_, rfl⟩
  · intro x y hcont
    obtain ⟨xs⟩ := x
    obtain ⟨ys⟩ := y
    cases xs with
    | nil =>
      unfold request.Row.field_loop.body at hcont
      simp at hcont
    | cons f fs =>
      unfold request.Row.field_loop.body at hcont
      simp only [IteratorSliceIter.next_cons, bind_ok, alloc.vec.Vec.is_empty,
        textIs] at hcont
      by_cases hemp : f.values.val.isEmpty
      · simp only [hemp, ite_true] at hcont
        cases hcont
        exact ⟨f, rfl⟩
      · simp only [hemp] at hcont
        by_cases hname : f.name.val = name1.val
        · simp only [decide_eq_true hname, ite_true] at hcont
          simp at hcont
        · simp only [decide_eq_false hname, Bool.false_eq_true, ite_false] at hcont
          cases hcont
          exact ⟨f, rfl⟩

theorem row_field_total (self : request.Row) (name1 : Slice Std.U8) :
    Total (request.Row.field self name1) := by
  unfold request.Row.field
  simp only [alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok]
  exact row_field_loop_total _ _

noncomputable def rowFieldOut (self : request.Row) (name1 : Slice Std.U8) :
    Option request.Field :=
  Classical.choose (row_field_total self name1)

@[simp] theorem row_field_eq (self : request.Row) (name1 : Slice Std.U8) :
    request.Row.field self name1 = .ok (rowFieldOut self name1) :=
  Classical.choose_spec (row_field_total self name1)

theorem vec_index_zero_of_nonempty {α : Type} (v : alloc.vec.Vec α)
    (h : v.val ≠ []) :
    ∃ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v
      (⟨0, by decide⟩ : Std.Usize) = .ok x := by
  have hpos : 0 < v.val.length := List.length_pos_iff.mpr h
  refine ⟨v.val[0]'hpos, ?_⟩
  simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
    (Slice.index_usize_of_lt v.deref (⟨0, by decide⟩ : Std.Usize) hpos)

theorem text_parse_total (bytes : Slice Std.U8) :
    Total (name.Text.parse bytes) := by
  rcases AuthzProof.Utf8.parse_total bytes with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

theorem parse_text_opt_total (bytes : Slice Std.U8) :
    Total (request.parse_text_opt bytes) := by
  unfold request.parse_text_opt
  obtain ⟨r, hr⟩ := text_parse_total bytes
  rw [hr]
  simp only [bind_ok]
  cases r with
  | Ok value => exact ⟨some value, rfl⟩
  | Err e => exact ⟨none, rfl⟩

theorem field_text_total (field : request.Field) :
    Total (request.field_text field) := by
  unfold Total
  unfold request.field_text
  dsimp only
  by_cases hlen : field.values.val.length = 1
  case pos =>
    have hi : alloc.vec.Vec.len field.values = (⟨1, by decide⟩ : Std.Usize) :=
      UScalar.val_inj (by simpa [alloc.vec.Vec.len] using hlen)
    have hb : (alloc.vec.Vec.len field.values != (⟨1, by decide⟩ : Std.Usize)) = false := by
      simp [hi]
    simp only [hb, Bool.false_eq_true, ite_false]
    have hpos : 0 < field.values.val.length := by omega
    have hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice request.Value) field.values
        (⟨0, by decide⟩ : Std.Usize) = .ok (field.values.val[0]'hpos) := by
      simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
        (Slice.index_usize_of_lt field.values.deref (⟨0, by decide⟩ : Std.Usize) hpos)
    rw [hidx]
    simp only [bind_ok]
    cases field.values.val[0]'hpos with
    | Bytes bytes =>
      dsimp only
      simp only [alloc.vec.Vec.deref_eq]
      obtain ⟨res, hres⟩ := parse_text_opt_total bytes
      rw [hres]
      exact ⟨res, rfl⟩
    | Word w => exact ⟨none, rfl⟩
    | Message m => exact ⟨none, rfl⟩
  case neg =>
    have hb : (alloc.vec.Vec.len field.values != (⟨1, by decide⟩ : Std.Usize)) = true := by
      simp only [bne_iff_ne]
      intro heq
      apply hlen
      have := congrArg UScalar.val heq
      simpa [alloc.vec.Vec.len] using this
    simp only [hb, ite_true]
    exact ⟨none, rfl⟩

noncomputable def fieldTextOut (field : request.Field) : Option name.Text :=
  Classical.choose (field_text_total field)

@[simp] theorem field_text_eq (field : request.Field) :
    request.field_text field = .ok (fieldTextOut field) :=
  Classical.choose_spec (field_text_total field)

theorem flag_total (message : request.Message) (name1 : Slice Std.U8)
    (hrows : message.rows.val ≠ []) :
    Total (request.flag message name1) := by
  unfold Total
  unfold request.flag
  obtain ⟨r, hr⟩ := vec_index_zero_of_nonempty message.rows hrows
  rw [hr]
  simp only [bind_ok]
  obtain ⟨o, ho⟩ := row_field_total r name1
  rw [ho]
  simp only [bind_ok]
  cases o with
  | none => exact ⟨false, rfl⟩
  | some field =>
    dsimp only
    by_cases hlen : field.values.val.length = 1
    case pos =>
      have hi : alloc.vec.Vec.len field.values = (⟨1, by decide⟩ : Std.Usize) :=
        UScalar.val_inj (by simpa [alloc.vec.Vec.len] using hlen)
      rw [ite_eq_left hi]
      have hpos : 0 < field.values.val.length := by omega
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice request.Value) field.values
          (⟨0, by decide⟩ : Std.Usize) = .ok (field.values.val[0]'hpos) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt field.values.deref (⟨0, by decide⟩ : Std.Usize) hpos)
      rw [hidx]
      simp only [bind_ok]
      cases field.values.val[0]'hpos with
      | Bytes bytes => exact ⟨false, rfl⟩
      | Word value => exact ⟨value != (⟨0, by decide⟩ : Std.U64), rfl⟩
      | Message m => exact ⟨false, rfl⟩
    case neg =>
      have hi : alloc.vec.Vec.len field.values ≠ (⟨1, by decide⟩ : Std.Usize) := by
        intro heq
        apply hlen
        have := congrArg UScalar.val heq
        simpa [alloc.vec.Vec.len] using this
      rw [ite_eq_right hi]
      exact ⟨false, rfl⟩

theorem header_bool_total (message : request.Message) (name1 : Slice Std.U8)
    (hrows : message.rows.val ≠ []) :
    Total (request.header_bool message name1) := by
  unfold Total
  unfold request.header_bool
  obtain ⟨r, hr⟩ := vec_index_zero_of_nonempty message.rows hrows
  rw [hr]
  simp only [bind_ok]
  obtain ⟨o, ho⟩ := row_field_total r name1
  rw [ho]
  simp only [bind_ok]
  cases o with
  | none => exact ⟨none, rfl⟩
  | some value =>
    dsimp only
    by_cases hlen : value.values.val.length = 1
    case pos =>
      have hi : alloc.vec.Vec.len value.values = (⟨1, by decide⟩ : Std.Usize) :=
        UScalar.val_inj (by simpa [alloc.vec.Vec.len] using hlen)
      have hb : (alloc.vec.Vec.len value.values != (⟨1, by decide⟩ : Std.Usize)) = false := by
        simp [hi]
      simp only [hb, Bool.false_eq_true, ite_false]
      have hpos : 0 < value.values.val.length := by omega
      have hidx : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice request.Value) value.values
          (⟨0, by decide⟩ : Std.Usize) = .ok (value.values.val[0]'hpos) := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
          (Slice.index_usize_of_lt value.values.deref (⟨0, by decide⟩ : Std.Usize) hpos)
      rw [hidx]
      simp only [bind_ok]
      cases value.values.val[0]'hpos with
      | Bytes bytes => exact ⟨none, rfl⟩
      | Word word => exact ⟨some (word != (⟨0, by decide⟩ : Std.U64)), rfl⟩
      | Message m => exact ⟨none, rfl⟩
    case neg =>
      have hb : (alloc.vec.Vec.len value.values != (⟨1, by decide⟩ : Std.Usize)) = true := by
        simp only [bne_iff_ne]
        intro heq
        apply hlen
        have := congrArg UScalar.val heq
        simpa [alloc.vec.Vec.len] using this
      simp only [hb, ite_true]
      exact ⟨none, rfl⟩

theorem top_parent_text_total (message : request.Message)
    (hrows : message.rows.val ≠ []) :
    Total (request.top_parent_text message) := by
  unfold Total
  unfold request.top_parent_text
  obtain ⟨r, hr⟩ := vec_index_zero_of_nonempty message.rows hrows
  rw [hr]
  simp only [bind_ok, lift, row_field_eq]
  split
  · exact ⟨none, rfl⟩
  · rename_i field _h
    exact field_text_total field

theorem batch_top_parent_text_total (message : request.Message) (has_parent : Bool)
    (hrows : message.rows.val ≠ []) :
    Total (request.batch_top_parent_text message has_parent) := by
  unfold Total
  unfold request.batch_top_parent_text
  cases has_parent with
  | false => exact ⟨none, rfl⟩
  | true =>
    simp only [ite_true]
    obtain ⟨r, hr⟩ := vec_index_zero_of_nonempty message.rows hrows
    rw [hr]
    simp only [bind_ok, lift, row_field_eq]
    split
    · exact ⟨none, rfl⟩
    · rename_i field _h
      exact field_text_total field

theorem batch_partial_total (method : descriptor.Method) (message : request.Message)
    (hrows : message.rows.val ≠ []) :
    Total (request.batch_partial method message) := by
  unfold Total
  unfold request.batch_partial
  cases method.batch with
  | none => exact ⟨false, rfl⟩
  | some batch =>
    dsimp only
    cases batch.partial with
    | Never => exact ⟨false, rfl⟩
    | Always => exact ⟨true, rfl⟩
    | RequestSelected =>
      dsimp only
      obtain ⟨r, hr⟩ := vec_index_zero_of_nonempty message.rows hrows
      rw [hr]
      simp only [bind_ok, lift, row_field_eq]
      split
      · exact ⟨false, rfl⟩
      · rename_i field _h
        by_cases hlen : field.values.val.length = 1
        case pos =>
          have hi : alloc.vec.Vec.len field.values = (⟨1, by decide⟩ : Std.Usize) :=
            UScalar.val_inj (by simpa [alloc.vec.Vec.len] using hlen)
          rw [ite_eq_left hi]
          have hpos : 0 < field.values.val.length := by omega
          have hidx : alloc.vec.Vec.index
              (core.slice.index.SliceIndexUsizeSlice request.Value) field.values
              (⟨0, by decide⟩ : Std.Usize) = .ok (field.values.val[0]'hpos) := by
            simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
              (Slice.index_usize_of_lt field.values.deref (⟨0, by decide⟩ : Std.Usize) hpos)
          rw [hidx]
          simp only [bind_ok]
          cases field.values.val[0]'hpos with
          | Bytes bytes => exact ⟨false, rfl⟩
          | Word value => exact ⟨value != (⟨0, by decide⟩ : Std.U64), rfl⟩
          | Message m => exact ⟨false, rfl⟩
        case neg =>
          have hi : alloc.vec.Vec.len field.values ≠ (⟨1, by decide⟩ : Std.Usize) := by
            intro heq
            apply hlen
            have := congrArg UScalar.val heq
            simpa [alloc.vec.Vec.len] using this
          rw [ite_eq_right hi]
          exact ⟨false, rfl⟩

theorem batch_container_total (method : descriptor.Method) :
    Total (request.batch_container method) := by
  unfold Total
  unfold request.batch_container
  cases method.batch with
  | none => exact ⟨none, rfl⟩
  | some batch =>
    dsimp only
    have h := AuthzProof.textClone batch.items
    rw [h]
    simp only [bind_ok]
    exact ⟨some batch.items, rfl⟩

theorem has_hoisted_name_loop_total (names : Slice name.Text) (target : Slice Std.U8) :
    ∀ i : Std.Usize, i.val ≤ names.val.length →
      Total (request.has_hoisted_name_loop names target i) := by
  apply loop_total_index
    (fun i => request.has_hoisted_name_loop.body names target i)
    (fun i => i) names.len
  · intro x; simp [LoopBound.steps]
  · simpa [usize_size] using names.bound
  · intro x hx
    unfold request.has_hoisted_name_loop.body
    dsimp only
    by_cases hlt : x < names.len
    case pos =>
      rw [ite_eq_left hlt]
      have hltv : x.val < names.val.length := hlt
      have hidx : Slice.index_usize names x = .ok (names.val[x.val]'hltv) :=
        Slice.index_usize_of_lt names x hltv
      rw [hidx]
      simp only [bind_ok]
      rw [textIs (names.val[x.val]'hltv) target]
      simp only [bind_ok]
      by_cases hb : (names.val[x.val]'hltv).val = target.val
      · rw [decide_eq_true hb]; simp
      · rw [decide_eq_false hb]; simp only [Bool.false_eq_true, ite_false]
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := names.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom]
        exact ⟨_, rfl⟩
    case neg =>
      rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩
  · intro x y hx hbodyEq
    by_cases hlt : x < names.len
    case neg =>
      unfold request.has_hoisted_name_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_right hlt] at hbodyEq
      simp at hbodyEq
    case pos =>
      unfold request.has_hoisted_name_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_left hlt] at hbodyEq
      have hltv : x.val < names.val.length := hlt
      have hidx : Slice.index_usize names x = .ok (names.val[x.val]'hltv) :=
        Slice.index_usize_of_lt names x hltv
      rw [hidx] at hbodyEq
      simp only [bind_ok] at hbodyEq
      rw [textIs (names.val[x.val]'hltv) target] at hbodyEq
      simp only [bind_ok] at hbodyEq
      by_cases hb : (names.val[x.val]'hltv).val = target.val
      · rw [decide_eq_true hb] at hbodyEq
        simp at hbodyEq
      · rw [decide_eq_false hb] at hbodyEq
        simp only [Bool.false_eq_true, ite_false] at hbodyEq
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hlen := names.bound
          rw [usize_size] at hlen ⊢
          omega
        rw [UScalar.add_of_lt x (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
        simp only [bind_ok] at hbodyEq
        injection hbodyEq with hcontEq
        injection hcontEq with hy
        refine ⟨?_, ?_, hlt⟩
        · rw [← hy]
          change x.val + 1 ≤ names.val.length
          omega
        · rw [← hy]
  · intro x hx; exact hx

theorem has_hoisted_name_total (names : Slice name.Text) (target : Slice Std.U8) :
    Total (request.has_hoisted_name names target) := by
  have h := has_hoisted_name_loop_total names target ⟨0, by decide⟩ (by simp)
  simpa [request.has_hoisted_name] using h

noncomputable def hasHoistedNameOut (names : Slice name.Text) (target : Slice Std.U8) : Bool :=
  Classical.choose (has_hoisted_name_total names target)

@[simp] theorem has_hoisted_name_eq (names : Slice name.Text) (target : Slice Std.U8) :
    request.has_hoisted_name names target = .ok (hasHoistedNameOut names target) :=
  Classical.choose_spec (has_hoisted_name_total names target)

noncomputable def headerBoolOut (message : request.Message)
    (hrows : message.rows.val ≠ []) (bytes : Slice Std.U8) : Option Bool :=
  Classical.choose (header_bool_total message bytes hrows)

@[simp] theorem header_bool_eq (message : request.Message)
    (hrows : message.rows.val ≠ []) (bytes : Slice Std.U8) :
    request.header_bool message bytes = .ok (headerBoolOut message hrows bytes) :=
  Classical.choose_spec (header_bool_total message bytes hrows)

theorem hoisted_allow_missing_total (message : request.Message) (method : descriptor.Method)
    (hrows : message.rows.val ≠ []) :
    Total (request.hoisted_allow_missing message method) := by
  unfold Total
  unfold request.hoisted_allow_missing
  cases method.batch with
  | none => exact ⟨none, rfl⟩
  | some batch =>
    dsimp only
    simp only [alloc.vec.Vec.deref_eq, lift, bind_ok, has_hoisted_name_eq]
    split
    · exact header_bool_total message _ hrows
    · exact ⟨none, rfl⟩

-- ---------------------------------------------------------------------------
-- Decomposition laws for `apply_writer` and `collect_permission`

theorem apply_writer_loop_total
    (message : request.Message) (t t1 : name.Text) (d : descriptor.Disposition)
    (me : descriptor.MethodEffect) (v : alloc.vec.Vec descriptor.Requirement)
    (o : Option descriptor.Address) (o1 : Option descriptor.Batch)
    (o2 : Option descriptor.Permission) (b : Bool) (o3 : Option guards.Writer)
    (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias) (count : Std.Usize) (invalid : Bool)
    (index : Std.Usize)
    (hStep : ∀ (index : Std.Usize) (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.apply_writer_step message
        { rpc := t, input := t1, disposition := d, effect := me, requirements := v,
          address := o, batch := o1, item_filter := o2, server_streaming := b, writer := o3 }
        index operation items parent_items aliases))
    (hi : index.val ≤ count.val) :
    Total (request.apply_writer_loop message t t1 d me v o o1 o2 b o3
      operation items parent_items aliases count invalid index) := by
  let stateTy := alloc.vec.Vec request.Check × alloc.vec.Vec request.Item ×
      alloc.vec.Vec (Option request.Address) × Bool × Std.Usize
  let body : stateTy → Result (ControlFlow stateTy
      (Bool × alloc.vec.Vec request.Check × alloc.vec.Vec request.Item ×
        alloc.vec.Vec (Option request.Address))) :=
    fun x => request.apply_writer_loop.body message t t1 d me v o o1 o2 b o3 aliases
      count x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  let Inv : stateTy → Prop := fun x => x.2.2.2.2.val ≤ count.val
  have htotal := loop_total_index body (fun x => x.2.2.2.2) count
    (by intro x; simp [LoopBound.steps])
    (by simpa [usize_size] using count.bound)
    Inv
    (by
      intro x hx
      dsimp [body]
      unfold request.apply_writer_loop.body
      dsimp only
      by_cases hlt : x.2.2.2.2 < count
      case pos =>
        rw [ite_eq_left hlt]
        have hltv : x.2.2.2.2.val < count.val := hlt
        obtain ⟨res, hres⟩ := hStep x.2.2.2.2 x.1 x.2.1 x.2.2.1
        rw [hres]
        rcases res with ⟨b1, operation1, items1, parent_items1⟩
        simp only [bind_ok]
        have hroom : x.2.2.2.2.val + 1 < UScalarTy.Usize.size := by
          have hlen := count.bound
          rw [usize_size] at hlen ⊢
          omega
        cases b1 with
        | true =>
          rw [UScalar.add_of_lt x.2.2.2.2 (⟨1, by decide⟩ : Std.Usize) hroom]
          exact ⟨_, rfl⟩
        | false =>
          rw [UScalar.add_of_lt x.2.2.2.2 (⟨1, by decide⟩ : Std.Usize) hroom]
          exact ⟨_, rfl⟩
      case neg =>
        rw [ite_eq_right hlt]
        exact ⟨_, rfl⟩)
    (by
      intro x y hx hbodyEq
      by_cases hlt : x.2.2.2.2 < count
      case neg =>
        dsimp [body] at hbodyEq
        unfold request.apply_writer_loop.body at hbodyEq
        dsimp only at hbodyEq
        rw [ite_eq_right hlt] at hbodyEq
        simp at hbodyEq
      case pos =>
        dsimp [body] at hbodyEq
        unfold request.apply_writer_loop.body at hbodyEq
        dsimp only at hbodyEq
        rw [ite_eq_left hlt] at hbodyEq
        have hltv : x.2.2.2.2.val < count.val := hlt
        obtain ⟨res, hres⟩ := hStep x.2.2.2.2 x.1 x.2.1 x.2.2.1
        rw [hres] at hbodyEq
        rcases res with ⟨b1, operation1, items1, parent_items1⟩
        simp only [bind_ok] at hbodyEq
        have hroom : x.2.2.2.2.val + 1 < UScalarTy.Usize.size := by
          have hlen := count.bound
          rw [usize_size] at hlen ⊢
          omega
        cases b1 with
        | true =>
          rw [UScalar.add_of_lt x.2.2.2.2 (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
          simp only [bind_ok] at hbodyEq
          injection hbodyEq with hcontEq
          injection hcontEq with htuple
          have hyval : y.2.2.2.2.val = x.2.2.2.2.val + 1 := by
            cases htuple
            simp
          refine ⟨?_, hyval, hlt⟩
          change y.2.2.2.2.val ≤ count.val
          omega
        | false =>
          rw [UScalar.add_of_lt x.2.2.2.2 (⟨1, by decide⟩ : Std.Usize) hroom] at hbodyEq
          simp only [bind_ok] at hbodyEq
          injection hbodyEq with hcontEq
          injection hcontEq with htuple
          have hyval : y.2.2.2.2.val = x.2.2.2.2.val + 1 := by
            cases htuple
            simp
          refine ⟨?_, hyval, hlt⟩
          change y.2.2.2.2.val ≤ count.val
          omega)
    (by intro x hx; exact hx)
  refine htotal (operation, items, parent_items, invalid, index) ?_
  exact hi

theorem apply_writer_total
    (message : request.Message) (method : descriptor.Method)
    (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
    (parent_items : alloc.vec.Vec (Option request.Address))
    (aliases : Slice alias.Alias)
    (hCount : ∀ writer : guards.Writer,
      Total (request.writer_item_count message writer))
    (hStep : ∀ (index : Std.Usize) (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.apply_writer_step message method index operation items parent_items aliases)) :
    Total (request.apply_writer message method operation items parent_items aliases) := by
  unfold request.apply_writer
  cases hw : method.writer with
  | none =>
    dsimp only
    exact total_ok (false, operation, items, parent_items)
  | some writer =>
    dsimp only
    obtain ⟨count, hcount⟩ := hCount writer
    rw [hcount]
    simp only [bind_ok]
    apply apply_writer_loop_total message method.rpc method.input method.disposition
      method.effect method.requirements method.address method.batch method.item_filter
      method.server_streaming (some writer) operation items parent_items aliases count false
      ⟨0, by decide⟩
    · intro index operation items parent_items
      have hmeq :
          ({ rpc := method.rpc, input := method.input, disposition := method.disposition,
             effect := method.effect, requirements := method.requirements,
             address := method.address, batch := method.batch,
             item_filter := method.item_filter, server_streaming := method.server_streaming,
             writer := some writer } : descriptor.Method) = method := by
        cases method
        simp_all
      rw [hmeq]
      exact hStep index operation items parent_items
    · simp

theorem permission_clone_total (permission : descriptor.Permission) :
    Total (descriptor.Permission.Insts.CoreCloneClone.clone permission) := by
  unfold Total
  unfold descriptor.Permission.Insts.CoreCloneClone.clone
  simp only [AuthzProof.textClone, descriptor.AccessClass.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneBool.clone, lift, bind_ok]
  exact ⟨_, rfl⟩

theorem text_from_total (s : Str) :
    Total (name.Text.Insts.CoreConvertFromShared0Str.from s) := by
  unfold Total
  unfold name.Text.Insts.CoreConvertFromShared0Str.from
  have hbytes : core.str.Str.as_bytes s = .ok s.bytes := rfl
  rw [hbytes]
  simp only [bind_ok]
  have hcopy : alloc.slice.Slice.to_vec core.clone.CloneU8 s.bytes = .ok s.bytes :=
    alloc.slice.Slice.to_vec_eq_self_iff.mpr (fun x _ => by simp)
  rw [hcopy]
  simp only [bind_ok]
  exact ⟨s.bytes, rfl⟩

theorem collect_permission_total
    (message : request.Message) (binding : descriptor.Binding)
    (permission : descriptor.Permission) (aliases : Slice alias.Alias)
    (hRow : ∀ (start : Std.Usize) (path : name.Text),
      Total (request.row_string_or_empty message start path))
    (hBind : ∀ (b : descriptor.Binding) (p : descriptor.Permission)
        (supplied : name.Text),
      Total (request.bind_one message b p supplied aliases)) :
    Total (request.collect_permission message binding permission aliases) := by
  unfold request.collect_permission
  cases binding.target with
  | Root =>
    dsimp only
    obtain ⟨p, hp⟩ := permission_clone_total permission
    rw [hp]
    simp only [bind_ok]
    obtain ⟨t, ht⟩ := text_from_total (Str.ofBytes [])
    rw [ht]
    simp only [bind_ok]
    rw [AuthzProof.nameRoot]
    simp only [bind_ok]
    exact ⟨_, rfl⟩
  | Resource path =>
    dsimp only
    obtain ⟨supplied, hsupplied⟩ := hRow (⟨0, by decide⟩ : Std.Usize) path
    rw [hsupplied]
    simp only [bind_ok]
    exact hBind binding permission supplied
  | Parent path =>
    dsimp only
    obtain ⟨supplied, hsupplied⟩ := hRow (⟨0, by decide⟩ : Std.Usize) path
    rw [hsupplied]
    simp only [bind_ok]
    exact hBind binding permission supplied
  | ParentOf path =>
    dsimp only
    obtain ⟨supplied, hsupplied⟩ := hRow (⟨0, by decide⟩ : Std.Usize) path
    rw [hsupplied]
    simp only [bind_ok]
    exact hBind binding permission supplied

theorem bind_message_with_aliases_total_rows_nonempty
    (method : descriptor.Method) (message : request.Message) (aliases : Slice alias.Alias)
    (hrows : message.rows.val ≠ [])
    (hCollect : ∀ (r : descriptor.Requirement) (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.collect_requirement message method r operation items parent_items aliases))
    (hApplyWriter : ∀ (operation : alloc.vec.Vec request.Check)
        (items : alloc.vec.Vec request.Item)
        (parent_items : alloc.vec.Vec (Option request.Address)),
      Total (request.apply_writer message method operation items parent_items aliases))
    (hCollectPermission : ∀ (binding : descriptor.Binding)
        (permission : descriptor.Permission),
      Total (request.collect_permission message binding permission aliases))
    (hBatchHoisted : ∀ (m : descriptor.Method),
      Total (request.batch_hoisted_conflict message m))
    (hBatchInvalid : ∀ (m : descriptor.Method),
      Total (request.batch_items_invalid message m)) :
    Total (request.bind_message_with_aliases method message aliases) := by
  exact bind_message_with_aliases_total method message aliases hCollect hApplyWriter
    hCollectPermission hBatchHoisted hBatchInvalid
    (fun m => hoisted_allow_missing_total message m hrows)
    (fun m => batch_partial_total m message hrows)
    (fun bytes => flag_total message bytes hrows)

#print axioms permission_clone_total
#print axioms text_from_total
#print axioms collect_permission_total
#print axioms header_bool_total
#print axioms field_text_total
#print axioms flag_total
#print axioms top_parent_text_total
#print axioms batch_top_parent_text_total
#print axioms batch_partial_total
#print axioms batch_container_total
#print axioms has_hoisted_name_total
#print axioms hoisted_allow_missing_total
#print axioms apply_writer_loop_total
#print axioms apply_writer_total
#print axioms bind_message_with_aliases_total_rows_nonempty

end AuthzProof.RequestTotalLaws
