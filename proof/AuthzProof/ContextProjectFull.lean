module
public import AuthzProof.ContextProjectComplete
public import AuthzProof.FlowSupport
public import AuthzProof.ServerCapacity
public import AuthzProof.ServerInvariants

/-! Universal exactness and termination laws for permission-context projection,
    query dispatch and the protobuf response boundary.  This file adds laws
    about the unedited generated definitions; it contains no executable
    replacement for the Rust algorithms. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open alloc.vec (Vec)
namespace AuthzProof.ContextProjectFull
open AuthzProof
open AuthzProof.ContextExtraLaws
open AuthzProof.ContextProjectComplete

end AuthzProof.ContextProjectFull
-- ------------------------------------------------------------------
-- Basic exact helpers: name equality, alias lookup, membership

def NameEqB (a b : name.Name) : Bool := decide (a.segments.val = b.segments.val)

theorem nameEqB_true_iff (a b : name.Name) : NameEqB a b = true ↔ a = b := by
  unfold NameEqB
  constructor
  · intro h
    have hval : a.segments.val = b.segments.val := of_decide_eq_true h
    cases a; cases b
    exact congrArg name.Name.mk (Slice.val_inj hval)
  · intro h; subst h; simp

theorem name_eq_decide (a b : name.Name) :
    name.Name.Insts.CoreCmpPartialEqName.eq a b = .ok (NameEqB a b) := by
  rw [AuthzProof.nameEquality]
  rfl

def aliasFindPure (aliases : List alias.Alias) (supplied : name.Name) : Option alias.Alias :=
  match aliases with
  | [] => none
  | a :: rest =>
      if NameEqB a.supplied supplied then some a else aliasFindPure rest supplied

private theorem alias_find_loop_runs (aliases : Slice alias.Alias) (supplied : name.Name) :
    ∀ (rest : List alias.Alias) (i : Std.Usize),
      aliases.val.drop i.val = rest →
      ∃ n, n ≤ rest.length + 1 ∧
        Runs (fun k => alias.find_loop.body aliases supplied k) i n
          (.ok (aliasFindPure rest supplied)) := by
  intro rest
  induction rest with
  | nil =>
    intro i hdrop
    have hle : aliases.val.length ≤ i.val := List.drop_eq_nil_iff.mp hdrop
    have hnot : ¬ i < Slice.len aliases := by
      show ¬ i.val < aliases.val.length; omega
    refine ⟨1, Nat.le_refl _, .done ?_⟩
    simp [alias.find_loop.body, hnot, aliasFindPure]
  | cons a tail ih =>
    intro i hdrop
    have hlt : i.val < aliases.val.length := by
      have hl := congrArg List.length hdrop; simp at hl; omega
    have hcond : i < Slice.len aliases := hlt
    have hidx : Slice.index_usize aliases i = .ok a := by
      apply Slice.index_usize_eq_ok_iff.mpr
      refine ⟨hlt, ?_⟩
      have h := hdrop
      rw [List.drop_eq_getElem_cons hlt] at h
      simp only [List.cons.injEq] at h
      exact h.1
    have htail : aliases.val.drop (i.val + 1) = tail := by
      have h := hdrop
      rw [List.drop_eq_getElem_cons hlt] at h
      simp only [List.cons.injEq] at h
      exact h.2
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := aliases.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hroom⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hroom
    have hb := name_eq_decide a.supplied supplied
    by_cases same : NameEqB a.supplied supplied = true
    · have hbody : alias.find_loop.body aliases supplied i = .ok (.done (some a)) := by
        simp only [alias.find_loop.body, hcond, ite_true, bind_ok, hidx, hb, same, ite_true]
      refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
      rw [hbody, aliasFindPure]; simp [same]
    · have hfalse : NameEqB a.supplied supplied = false := by
        cases h : NameEqB a.supplied supplied <;> simp_all
      have hbody : alias.find_loop.body aliases supplied i = .ok (.cont j) := by
        simp only [alias.find_loop.body, hcond, ite_true, bind_ok, hidx, hb, hfalse,
          Bool.false_eq_true, ite_false, hnext]
      obtain ⟨n, bound, run⟩ := ih j htail
      have hpure : aliasFindPure (a :: tail) supplied = aliasFindPure tail supplied := by
        simp [aliasFindPure, hfalse]
      rw [hpure]
      exact ⟨n + 1, Nat.succ_le_succ bound, .cont hbody run⟩

theorem alias_find_eq (aliases : Slice alias.Alias) (supplied : name.Name) :
    alias.find aliases supplied = .ok (aliasFindPure aliases.val supplied) := by
  obtain ⟨n, bound, run⟩ := alias_find_loop_runs aliases supplied aliases.val
    (⟨0, by decide⟩) (by simp)
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := aliases.bound
    have hb : n ≤ aliases.val.length + 1 := by simpa using bound
    omega
  have exec : alias.find_loop aliases supplied (⟨0, by decide⟩) =
      .ok (aliasFindPure aliases.val supplied) := by
    unfold alias.find_loop loop
    exact run.iterate_eq steps
  simpa [alias.find] using exec

def containsNamePure (list : List name.Name) (value : name.Name) : Bool :=
  list.any (fun x => NameEqB x value)

theorem containsNamePure_true_iff (list : List name.Name) (value : name.Name) :
    containsNamePure list value = true ↔ ∃ x ∈ list, x = value := by
  unfold containsNamePure
  rw [List.any_eq_true]
  unfold NameEqB
  constructor
  · rintro ⟨x, hx, hdec⟩
    exact ⟨x, hx, nameEqB_true_iff x value |>.mp hdec⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩

private theorem contains_name_loop_runs (_list : Slice name.Name) (value : name.Name) :
    ∀ (rest : List name.Name) (it : Iter name.Name),
      rest = it.remaining →
      ∃ n, n ≤ rest.length + 1 ∧
        Runs (fun it => context.contains_name_loop.body value it) it n
          (.ok (containsNamePure rest value)) := by
  intro rest
  induction rest with
  | nil =>
    intro it h
    cases it with
    | mk rem =>
      simp at h; subst h
      have hbody : context.contains_name_loop.body value ⟨[]⟩ = .ok (.done false) := by
        simp [context.contains_name_loop.body]
      refine ⟨1, Nat.le_refl _, .done ?_⟩
      simpa [containsNamePure] using hbody
  | cons a tail ih =>
    intro it h
    cases it with
    | mk rem =>
      simp at h; subst h
      have hb := name_eq_decide a value
      by_cases same : NameEqB a value = true
      · have hbody : context.contains_name_loop.body value ⟨a :: tail⟩ =
            .ok (.done true) := by
          simp only [context.contains_name_loop.body, IteratorSliceIter.next_cons, bind_ok,
            hb, same, ite_true]
        refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), .done ?_⟩
        rw [hbody]
        simp [containsNamePure, same]
      · have hfalse : NameEqB a value = false := by
          cases h : NameEqB a value <;> simp_all
        have hbody : context.contains_name_loop.body value ⟨a :: tail⟩ =
            .ok (.cont ⟨tail⟩) := by
          simp only [context.contains_name_loop.body, IteratorSliceIter.next_cons, bind_ok,
            hb, hfalse, Bool.false_eq_true, ite_false]
        obtain ⟨n, bound, run⟩ := ih ⟨tail⟩ rfl
        have hpure : containsNamePure (a :: tail) value = containsNamePure tail value := by
          simp [containsNamePure, List.any_cons, hfalse]
        rw [hpure]
        exact ⟨n + 1, Nat.succ_le_succ bound, .cont hbody run⟩

theorem contains_name_eq (list : Slice name.Name) (value : name.Name) :
    context.contains_name list value = .ok (containsNamePure list.val value) := by
  obtain ⟨n, bound, run⟩ := contains_name_loop_runs list value list.val ⟨list.val⟩ rfl
  have steps : n ≤ LoopBound.steps (⟨list.val⟩ : Iter name.Name) := by
    show n ≤ list.val.length + 1
    exact bound
  have exec : context.contains_name_loop ⟨list.val⟩ value =
      .ok (containsNamePure list.val value) := by
    unfold context.contains_name_loop loop
    exact run.iterate_eq steps
  simpa [context.contains_name] using exec

-- ------------------------------------------------------------------
-- Sorted name insertion and resolved-anchor sorting

private theorem loop_done_of_done {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (y : α)
    (h : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

private theorem loop_fail_of_fail {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (e : Error)
    (h : body x = .fail e) (hpos : 0 < LoopBound.steps x) :
    loop body x = .fail e := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

private theorem loop_exhausted_of_exhausted {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ)
    (h : body x = .exhausted) (hpos : 0 < LoopBound.steps x) :
    loop body x = .exhausted := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

private theorem loop_cont_step {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x x' : σ)
    (h : body x = .ok (.cont x'))
    (hsteps : LoopBound.steps x = LoopBound.steps x' + 1) :
    loop body x = loop body x' := by
  unfold loop
  rw [hsteps]
  simp [iterate, h]

def insertNameSemAux (cmp : name.Name → name.Name → Result Ordering)
    (orig : List name.Name) (value : name.Name)
    (out : List name.Name) (inserted : Bool) : List name.Name → Result (List name.Name)
  | [] =>
      if inserted then .ok out
      else if out.length + 1 < UScalarTy.Usize.size then .ok (out ++ [value])
      else .fail .maximumSizeExceeded
  | x :: rest =>
      match cmp x value with
      | .ok .eq => .ok orig
      | .ok .lt =>
          if out.length + 1 < UScalarTy.Usize.size then
            insertNameSemAux cmp orig value (out ++ [x]) inserted rest
          else .fail .maximumSizeExceeded
      | .ok .gt =>
          if inserted then
            if out.length + 1 < UScalarTy.Usize.size then
              insertNameSemAux cmp orig value (out ++ [x]) true rest
            else .fail .maximumSizeExceeded
          else
            if out.length + 2 < UScalarTy.Usize.size then
              insertNameSemAux cmp orig value (out ++ [value] ++ [x]) true rest
            else .fail .maximumSizeExceeded
      | .fail e => .fail e
      | .exhausted => .exhausted

def insertNameSpec (cmp : name.Name → name.Name → Result Ordering)
    (list : List name.Name) (value : name.Name) : Result (List name.Name) :=
  insertNameSemAux cmp list value [] false list

private theorem insert_name_state_pos (out : Vec name.Name) (inserted : Bool) (i : Std.Usize) :
    0 < LoopBound.steps ((out, inserted, i) : Vec name.Name × Bool × Std.Usize) := by
  show 0 < UScalarTy.Usize.size - i.val
  have := i.bound
  omega

private theorem insert_name_state_steps {out out' : Vec name.Name}
    {inserted inserted' : Bool} {i j : Std.Usize} (hj : j.val = i.val + 1) :
    LoopBound.steps ((out, inserted, i) : Vec name.Name × Bool × Std.Usize) =
      LoopBound.steps ((out', inserted', j) : Vec name.Name × Bool × Std.Usize) + 1 := by
  show UScalarTy.Usize.size - i.val = (UScalarTy.Usize.size - j.val) + 1
  have : j.val ≤ UScalarTy.Usize.size := Nat.le_of_lt j.bound
  omega

private theorem insert_name_loop_ok_iff (list : Vec name.Name) (value : name.Name) :
    ∀ (rest : List name.Name) (i : Std.Usize) (out : Vec name.Name) (inserted : Bool),
      list.val.drop i.val = rest →
      ∀ v : Vec name.Name,
        context.insert_sorted_name_loop list value out inserted i = .ok v ↔
        ∃ xs : List name.Name,
          insertNameSemAux context.name_order list.val value out.val inserted rest = .ok xs ∧
          v.val = xs := by
  intro rest
  induction rest with
  | nil =>
    intro i out inserted hdrop v
    have hle : list.val.length ≤ i.val := List.drop_eq_nil_iff.mp hdrop
    have hnot : ¬ i < alloc.vec.Vec.len list := by
      show ¬ i.val < list.val.length; omega
    have hpos := insert_name_state_pos out inserted i
    by_cases hi : inserted
    · have hbody : context.insert_sorted_name_loop.body list value out inserted i =
          .ok (.done out) := by
        simp only [context.insert_sorted_name_loop.body, hnot, ite_false, hi, ite_true]
      have hloop := loop_done_of_done
        (fun state : Vec name.Name × Bool × Std.Usize =>
          context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
        (out, inserted, i) out hbody hpos
      have hloop' : context.insert_sorted_name_loop list value out inserted i = .ok out := by
        simpa [context.insert_sorted_name_loop] using hloop
      rw [hloop']
      simp only [Result.ok.injEq, insertNameSemAux, hi, ite_true]
      constructor
      · intro h; subst h; exact ⟨out.val, rfl, rfl⟩
      · rintro ⟨xs, hxs, hv⟩; subst xs; exact Slice.val_inj hv.symm
    · have hfalse : inserted = false := by cases inserted <;> simp_all
      by_cases fits : out.val.length + 1 < UScalarTy.Usize.size
      · have hpush := alloc.vec.Vec.push_of_lt out value fits
        have hbody : context.insert_sorted_name_loop.body list value out inserted i =
            .ok (.done ⟨out.val ++ [value], by simpa using fits⟩) := by
          simp only [context.insert_sorted_name_loop.body, hnot, ite_false, hfalse,
            Bool.false_eq_true, ite_false, AuthzProof.nameClone, bind_ok, hpush]
        have hloop := loop_done_of_done
          (fun state : Vec name.Name × Bool × Std.Usize =>
            context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
          (out, inserted, i) ⟨out.val ++ [value], by simpa using fits⟩ hbody hpos
        have hloop' : context.insert_sorted_name_loop list value out inserted i =
            .ok ⟨out.val ++ [value], by simpa using fits⟩ := by
          simpa [context.insert_sorted_name_loop] using hloop
        rw [hloop']
        simp only [Result.ok.injEq, insertNameSemAux, hfalse, Bool.false_eq_true,
          ite_false, fits, ite_true]
        constructor
        · intro h; subst h
          exact ⟨out.val ++ [value], rfl, rfl⟩
        · rintro ⟨xs, hxs, hv⟩; subst xs
          exact Slice.val_inj hv.symm
      · have hfail : alloc.vec.Vec.push out value = .fail .maximumSizeExceeded := by
          rw [alloc.vec.Vec.push_eq_fail_iff]
          exact ⟨Nat.le_of_not_gt (by simpa using fits), rfl⟩
        have hbody : context.insert_sorted_name_loop.body list value out inserted i =
            .fail .maximumSizeExceeded := by
          simp only [context.insert_sorted_name_loop.body, hnot, ite_false, hfalse,
            Bool.false_eq_true, ite_false, AuthzProof.nameClone, bind_ok, bind_fail, hfail]
        have hloop := loop_fail_of_fail
          (fun state : Vec name.Name × Bool × Std.Usize =>
            context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
          (out, inserted, i) .maximumSizeExceeded hbody hpos
        have hloop' : context.insert_sorted_name_loop list value out inserted i =
            .fail .maximumSizeExceeded := by
          simpa [context.insert_sorted_name_loop] using hloop
        rw [hloop']
        simp only [insertNameSemAux, hfalse, Bool.false_eq_true, ite_false,
          fits, ite_false]
        constructor
        · intro h; cases h
        · rintro ⟨xs, hxs, _⟩; cases hxs
  | cons x tail ih =>
    intro i out inserted hdrop v
    have hlt : i.val < list.val.length := by
      have hl := congrArg List.length hdrop; simp at hl; omega
    have hcond : i < alloc.vec.Vec.len list := hlt
    have hx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice name.Name) list i = .ok x := by
      apply Slice.index_usize_eq_ok_iff.mpr
      refine ⟨hlt, ?_⟩
      have h := hdrop
      rw [List.drop_eq_getElem_cons hlt] at h
      simp only [List.cons.injEq] at h
      exact h.1
    have htail : list.val.drop (i.val + 1) = tail := by
      have h := hdrop
      rw [List.drop_eq_getElem_cons hlt] at h
      simp only [List.cons.injEq] at h
      exact h.2
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := list.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hroom⟩
    have hj : j.val = i.val + 1 := rfl
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hroom
    have hpos := insert_name_state_pos out inserted i
    have hstepso := insert_name_state_steps (out := out) (inserted := inserted)
      (i := i) (j := j) (out' := out) (inserted' := inserted) hj
    have hcloneX := AuthzProof.nameClone x
    cases horde : context.name_order x value with
    | fail e =>
      have hbody : context.insert_sorted_name_loop.body list value out inserted i = .fail e := by
        simp only [context.insert_sorted_name_loop.body, hcond, ite_true, bind_ok,
          bind_fail, hx, horde]
      have hloop := loop_fail_of_fail
        (fun state : Vec name.Name × Bool × Std.Usize =>
          context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
        (out, inserted, i) e hbody hpos
      have hloop' : context.insert_sorted_name_loop list value out inserted i = .fail e := by
        simpa [context.insert_sorted_name_loop] using hloop
      rw [hloop']
      simp only [insertNameSemAux, horde]
      constructor
      · intro h; cases h
      · rintro ⟨xs, hxs, _⟩; cases hxs
    | exhausted =>
      have hbody : context.insert_sorted_name_loop.body list value out inserted i = .exhausted := by
        simp only [context.insert_sorted_name_loop.body, hcond, ite_true, bind_ok,
          bind_exhausted, hx, horde]
      have hloop := loop_exhausted_of_exhausted
        (fun state : Vec name.Name × Bool × Std.Usize =>
          context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
        (out, inserted, i) hbody hpos
      have hloop' : context.insert_sorted_name_loop list value out inserted i = .exhausted := by
        simpa [context.insert_sorted_name_loop] using hloop
      rw [hloop']
      simp only [insertNameSemAux, horde]
      constructor
      · intro h; cases h
      · rintro ⟨xs, hxs, _⟩; cases hxs
    | ok ord =>
      cases ord with
      | eq =>
        have hbody : context.insert_sorted_name_loop.body list value out inserted i =
            .ok (.done list) := by
          simp only [context.insert_sorted_name_loop.body, hcond, ite_true, bind_ok, hx,
            horde, ite_true]
        have hloop := loop_done_of_done
          (fun state : Vec name.Name × Bool × Std.Usize =>
            context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
          (out, inserted, i) list hbody hpos
        have hloop' : context.insert_sorted_name_loop list value out inserted i = .ok list := by
          simpa [context.insert_sorted_name_loop] using hloop
        rw [hloop']
        simp only [Result.ok.injEq, insertNameSemAux, horde]
        constructor
        · intro h; subst h
          exact ⟨list.val, rfl, rfl⟩
        · rintro ⟨xs, hxs, hv⟩; subst xs
          exact Slice.val_inj hv.symm
      | lt =>
        by_cases fits : out.val.length + 1 < UScalarTy.Usize.size
        · have hpush := alloc.vec.Vec.push_of_lt out x fits
          let out1 : Vec name.Name := ⟨out.val ++ [x], by simpa using fits⟩
          have hbody : context.insert_sorted_name_loop.body list value out inserted i =
              .ok (.cont (out1, inserted, j)) := by
            simp only [context.insert_sorted_name_loop.body, hcond, ite_true, bind_ok, hx,
              horde, Bool.false_eq_true, ite_false]
            by_cases hi : inserted
            · simp only [hi, ite_true, bind_ok, hcloneX, hpush, hnext]
              rfl
            · have hif : inserted = false := by cases inserted <;> simp_all
              simp only [hif, Bool.false_eq_true, ite_false, bind_ok, hcloneX, hpush, hnext]
              rfl
          have hbody' := hbody
          have hcont : context.insert_sorted_name_loop list value out inserted i =
              context.insert_sorted_name_loop list value out1 inserted j := by
            have hloop := loop_cont_step
              (fun state : Vec name.Name × Bool × Std.Usize =>
                context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
              (out, inserted, i) (out1, inserted, j) hbody'
              (by
                have := insert_name_state_steps (out := out) (inserted := inserted)
                  (i := i) (j := j) (out' := out1) (inserted' := inserted) hj
                exact this)
            simpa [context.insert_sorted_name_loop] using hloop
          have ih' := ih j out1 inserted htail v
          have hpure : insertNameSemAux context.name_order list.val value out.val inserted
              (x :: tail) =
              insertNameSemAux context.name_order list.val value out1.val inserted tail := by
            simp only [insertNameSemAux, horde, fits, ite_true, out1]
          rw [hcont, ih', hpure]
        · have hfail : alloc.vec.Vec.push out x = .fail .maximumSizeExceeded := by
            rw [alloc.vec.Vec.push_eq_fail_iff]
            exact ⟨Nat.le_of_not_gt (by simpa using fits), rfl⟩
          have hbody : context.insert_sorted_name_loop.body list value out inserted i =
              .fail .maximumSizeExceeded := by
            simp only [context.insert_sorted_name_loop.body, hcond, ite_true, bind_ok, hx,
              horde, Bool.false_eq_true, ite_false]
            by_cases hi : inserted
            · simp only [hi, ite_true, bind_ok, hcloneX, hfail, bind_fail]
            · have hif : inserted = false := by cases inserted <;> simp_all
              simp only [hif, Bool.false_eq_true, ite_false, bind_ok, hcloneX, hfail, bind_fail]
          have hloop := loop_fail_of_fail
            (fun state : Vec name.Name × Bool × Std.Usize =>
              context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
            (out, inserted, i) .maximumSizeExceeded hbody hpos
          have hloop' : context.insert_sorted_name_loop list value out inserted i =
              .fail .maximumSizeExceeded := by
            simpa [context.insert_sorted_name_loop] using hloop
          rw [hloop']
          simp only [insertNameSemAux, horde, fits, ite_false]
          constructor
          · intro h; cases h
          · rintro ⟨xs, hxs, _⟩; cases hxs
      | gt =>
        by_cases hi : inserted
        · by_cases fits : out.val.length + 1 < UScalarTy.Usize.size
          · have hpush := alloc.vec.Vec.push_of_lt out x fits
            let out1 : Vec name.Name := ⟨out.val ++ [x], by simpa using fits⟩
            have hbody : context.insert_sorted_name_loop.body list value out inserted i =
                .ok (.cont (out1, true, j)) := by
              simp only [context.insert_sorted_name_loop.body, hcond, ite_true, bind_ok, hx,
                horde, Bool.false_eq_true, ite_false,
                hi, ite_true, bind_ok, hcloneX, hpush, hnext]
              rfl
            have hcont : context.insert_sorted_name_loop list value out inserted i =
                context.insert_sorted_name_loop list value out1 true j := by
              have hloop := loop_cont_step
                (fun state : Vec name.Name × Bool × Std.Usize =>
                  context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
                (out, inserted, i) (out1, true, j) hbody
                (insert_name_state_steps (out := out) (inserted := inserted)
                  (i := i) (j := j) (out' := out1) (inserted' := true) hj)
              simpa [context.insert_sorted_name_loop] using hloop
            have ih' := ih j out1 true htail v
            have hpure : insertNameSemAux context.name_order list.val value out.val true
                (x :: tail) =
                insertNameSemAux context.name_order list.val value out1.val true tail := by
              simp only [insertNameSemAux, horde, fits, ite_true, out1]
            rw [hcont, ih']
            rw [hi]
            rw [hpure]
          · have hfail : alloc.vec.Vec.push out x = .fail .maximumSizeExceeded := by
              rw [alloc.vec.Vec.push_eq_fail_iff]
              exact ⟨Nat.le_of_not_gt (by simpa using fits), rfl⟩
            have hbody : context.insert_sorted_name_loop.body list value out inserted i =
                .fail .maximumSizeExceeded := by
              simp only [context.insert_sorted_name_loop.body, hcond, ite_true, bind_ok, hx,
                horde, Bool.false_eq_true, ite_false,
                hi, ite_true, bind_ok, hcloneX, hfail, bind_fail]
            have hloop := loop_fail_of_fail
              (fun state : Vec name.Name × Bool × Std.Usize =>
                context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
              (out, inserted, i) .maximumSizeExceeded hbody hpos
            have hloop' : context.insert_sorted_name_loop list value out inserted i =
                .fail .maximumSizeExceeded := by
              simpa [context.insert_sorted_name_loop] using hloop
            rw [hloop']
            simp only [insertNameSemAux, horde, hi, ite_true, fits, ite_false]
            constructor
            · intro h; cases h
            · rintro ⟨xs, hxs, _⟩; cases hxs
        · have hif : inserted = false := by cases inserted <;> simp_all
          by_cases fits2 : out.val.length + 2 < UScalarTy.Usize.size
          · have hfit1 : out.val.length + 1 < UScalarTy.Usize.size := by omega
            have hpushVal := alloc.vec.Vec.push_of_lt out value hfit1
            let outV : Vec name.Name := ⟨out.val ++ [value], by simpa using hfit1⟩
            have hfit2 : outV.val.length + 1 < UScalarTy.Usize.size := by
              simp only [outV, List.length_append, List.length_singleton]; omega
            have hpushX : alloc.vec.Vec.push outV x =
                .ok ⟨outV.val ++ [x], by simpa using hfit2⟩ :=
              alloc.vec.Vec.push_of_lt outV x hfit2
            have hcloneV := AuthzProof.nameClone value
            let out1 : Vec name.Name := ⟨out.val ++ [value, x], by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega⟩
            have hvalEq : outV.val ++ [x] = out.val ++ [value, x] := by
              simp [outV, List.append_assoc]
            have hbody : context.insert_sorted_name_loop.body list value out inserted i =
                .ok (.cont (out1, true, j)) := by
              simp only [context.insert_sorted_name_loop.body, hcond, ite_true, bind_ok, hx,
                horde, Bool.false_eq_true, ite_false,
                hif, ite_false, bind_ok, hcloneV, hcloneX, hpushVal, hpushX, hnext, outV,
                hvalEq]
              rfl
            have hcont : context.insert_sorted_name_loop list value out inserted i =
                context.insert_sorted_name_loop list value out1 true j := by
              have hloop := loop_cont_step
                (fun state : Vec name.Name × Bool × Std.Usize =>
                  context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
                (out, inserted, i) (out1, true, j) hbody
                (insert_name_state_steps (out := out) (inserted := inserted)
                  (i := i) (j := j) (out' := out1) (inserted' := true) hj)
              simpa [context.insert_sorted_name_loop] using hloop
            have ih' := ih j out1 true htail v
            have hpure : insertNameSemAux context.name_order list.val value out.val false
                (x :: tail) =
                insertNameSemAux context.name_order list.val value out1.val true tail := by
              simp only [insertNameSemAux, horde, Bool.false_eq_true, ite_false,
                fits2, ite_true, out1, List.append_assoc, List.cons_append,
                List.nil_append]
            rw [hcont, ih']
            rw [hif]
            rw [hpure]
          · have hfail : context.insert_sorted_name_loop.body list value out inserted i =
                .fail .maximumSizeExceeded := by
              by_cases fits1 : out.val.length + 1 < UScalarTy.Usize.size
              · have hpushVal := alloc.vec.Vec.push_of_lt out value fits1
                let outV : Vec name.Name := ⟨out.val ++ [value], by simpa using fits1⟩
                have houtVlen : outV.val.length + 1 = out.val.length + 2 := by simp [outV]
                have hfailX : alloc.vec.Vec.push outV x = .fail .maximumSizeExceeded := by
                  rw [alloc.vec.Vec.push_eq_fail_iff]
                  refine ⟨?_, rfl⟩
                  rw [houtVlen]
                  exact Nat.le_of_not_gt fits2
                have hcloneV := AuthzProof.nameClone value
                simp only [context.insert_sorted_name_loop.body, hcond, ite_true, bind_ok, hx,
                  horde, Bool.false_eq_true, ite_false,
                  hif, ite_false, bind_ok, hcloneV, hpushVal, outV, hcloneX, hfailX,
                  bind_fail]
              · have hfailOut : alloc.vec.Vec.push out value = .fail .maximumSizeExceeded := by
                  rw [alloc.vec.Vec.push_eq_fail_iff]
                  exact ⟨Nat.le_of_not_gt (by simpa using fits1), rfl⟩
                have hcloneV := AuthzProof.nameClone value
                simp only [context.insert_sorted_name_loop.body, hcond, ite_true, bind_ok, hx,
                  horde, Bool.false_eq_true, ite_false,
                  hif, ite_false, bind_ok, hcloneV, hfailOut, bind_fail]
            have hloop := loop_fail_of_fail
              (fun state : Vec name.Name × Bool × Std.Usize =>
                context.insert_sorted_name_loop.body list value state.1 state.2.1 state.2.2)
              (out, inserted, i) .maximumSizeExceeded hfail hpos
            have hloop' : context.insert_sorted_name_loop list value out inserted i =
                .fail .maximumSizeExceeded := by
              simpa [context.insert_sorted_name_loop] using hloop
            rw [hloop']
            simp only [insertNameSemAux, horde, hif, Bool.false_eq_true, ite_false,
              fits2, ite_false]
            constructor
            · intro h; cases h
            · rintro ⟨xs, hxs, _⟩; cases hxs

theorem insert_sorted_name_ok_iff (list : Vec name.Name) (value : name.Name)
    (v : Vec name.Name) :
    context.insert_sorted_name list value = .ok v ↔
      ∃ xs : List name.Name,
        insertNameSpec context.name_order list.val value = .ok xs ∧ v.val = xs := by
  have h := insert_name_loop_ok_iff list value list.val (⟨0, by decide⟩)
    (alloc.vec.Vec.new name.Name) false (by simp) v
  simpa [context.insert_sorted_name, insertNameSpec] using h

-- ------------------------------------------------------------------
-- Resolved-anchor insertion and sorting

abbrev ResolvedSem := name.Name × List name.Name

def pairSem (p : name.Name × Vec name.Name) : ResolvedSem := (p.1, p.2.val)

private theorem vecNameClone (v : Vec name.Name) :
    alloc.vec.CloneVec.clone name.Name.Insts.CoreCloneClone v = .ok v :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun x _ => AuthzProof.nameClone x)

private theorem pairSem_injective : Function.Injective pairSem := by
  intro a b h
  rcases a with ⟨an, av⟩
  rcases b with ⟨bn, bv⟩
  simp only [pairSem, Prod.mk.injEq] at h
  rcases h with ⟨han, hv⟩
  subst han
  exact congrArg (fun v => (an, v)) (Slice.val_inj hv)

private theorem pairSem_map_injective {xs ys : List (name.Name × Vec name.Name)}
    (h : xs.map pairSem = ys.map pairSem) : xs = ys :=
  (List.map_inj_right (f := pairSem) (fun _ _ hh => pairSem_injective hh)).mp h

private theorem pairSem_map_append (xs : List (name.Name × Vec name.Name))
    (a b : List (name.Name × Vec name.Name)) :
    ((xs ++ a ++ b).map pairSem) = xs.map pairSem ++ a.map pairSem ++ b.map pairSem := by
  simp [List.map_append]

def insertResolvedLoopSem (cmp : name.Name → name.Name → Result Ordering)
    (item : ResolvedSem) :
    List ResolvedSem → List ResolvedSem → Bool → Result (List ResolvedSem × Bool)
  | [], out, inserted => .ok (out, inserted)
  | (n, v) :: rest, out, inserted =>
      if inserted then
        if out.length + 1 < UScalarTy.Usize.size then
          insertResolvedLoopSem cmp item rest (out ++ [(n, v)]) true
        else .fail .maximumSizeExceeded
      else
        match cmp n item.1 with
        | .ok .gt =>
            if out.length + 2 < UScalarTy.Usize.size then
              insertResolvedLoopSem cmp item rest (out ++ [item, (n, v)]) true
            else .fail .maximumSizeExceeded
        | .ok .lt =>
            if out.length + 1 < UScalarTy.Usize.size then
              insertResolvedLoopSem cmp item rest (out ++ [(n, v)]) false
            else .fail .maximumSizeExceeded
        | .ok .eq =>
            if out.length + 1 < UScalarTy.Usize.size then
              insertResolvedLoopSem cmp item rest (out ++ [(n, v)]) false
            else .fail .maximumSizeExceeded
        | .fail e => .fail e
        | .exhausted => .exhausted

def insertResolvedSpec (cmp : name.Name → name.Name → Result Ordering)
    (item : ResolvedSem) (sorted : List ResolvedSem) : Result (List ResolvedSem) :=
  match insertResolvedLoopSem cmp item sorted [] false with
  | .ok (out, inserted) =>
      if inserted then .ok out
      else if out.length + 1 < UScalarTy.Usize.size then .ok (out ++ [item])
      else .fail .maximumSizeExceeded
  | .fail e => .fail e
  | .exhausted => .exhausted

private theorem insert_resolved_state_pos (out : Vec (name.Name × Vec name.Name))
    (inserted : Bool) (i : Std.Usize) (item : name.Name × Vec name.Name) :
    0 < LoopBound.steps ((item, out, inserted, i) :
      (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize) := by
  show 0 < UScalarTy.Usize.size - i.val
  have := i.bound
  omega

private theorem insert_resolved_state_steps
    {it : name.Name × Vec name.Name} {out out' : Vec (name.Name × Vec name.Name)}
    {inserted inserted' : Bool} {i j : Std.Usize} (hj : j.val = i.val + 1) :
    LoopBound.steps ((it, out, inserted, i) :
      (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize) =
    LoopBound.steps ((it, out', inserted', j) :
      (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize) + 1 := by
  show UScalarTy.Usize.size - i.val = (UScalarTy.Usize.size - j.val) + 1
  have : j.val ≤ UScalarTy.Usize.size := Nat.le_of_lt j.bound
  omega

private theorem insert_resolved_loop_ok_iff
    (sorted : Vec (name.Name × Vec name.Name))
    (item : name.Name × Vec name.Name) :
    ∀ (rest : List (name.Name × Vec name.Name)) (i : Std.Usize)
      (out : Vec (name.Name × Vec name.Name)) (inserted : Bool),
      sorted.val.drop i.val = rest →
      ∀ (resItem : name.Name × Vec name.Name) (resOut : Vec (name.Name × Vec name.Name))
        (resIns : Bool),
        context.insert_resolved_anchor_loop sorted item out inserted i =
          .ok (resItem, resOut, resIns) ↔
        resItem = item ∧
        ∃ outSem : List ResolvedSem,
          insertResolvedLoopSem context.name_order (pairSem item)
            (rest.map pairSem) (out.val.map pairSem) inserted = .ok (outSem, resIns) ∧
          resOut.val.map pairSem = outSem := by
  intro rest
  induction rest with
  | nil =>
    intro i out inserted hdrop resItem resOut resIns
    have hle : sorted.val.length ≤ i.val := List.drop_eq_nil_iff.mp hdrop
    have hnot : ¬ i < alloc.vec.Vec.len sorted := by
      show ¬ i.val < sorted.val.length; omega
    have hpos := insert_resolved_state_pos out inserted i item
    have hbody : context.insert_resolved_anchor_loop.body sorted item out inserted i =
        .ok (.done (item, out, inserted)) := by
      simp only [context.insert_resolved_anchor_loop.body, hnot, ite_false]
    have hloop := loop_done_of_done
      (fun state : (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize =>
        context.insert_resolved_anchor_loop.body sorted state.1 state.2.1 state.2.2.1 state.2.2.2)
      (item, out, inserted, i) (item, out, inserted) hbody hpos
    have hloop' : context.insert_resolved_anchor_loop sorted item out inserted i =
        .ok (item, out, inserted) := by
      simpa [context.insert_resolved_anchor_loop] using hloop
    rw [hloop']
    constructor
    · intro h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hitem, hout, hins⟩
      subst hitem; subst hout; subst hins
      exact ⟨rfl, out.val.map pairSem, rfl, rfl⟩
    · rintro ⟨hitem, outSem, hsem, hmap⟩
      change Result.ok (out.val.map pairSem, inserted) = Result.ok (outSem, resIns) at hsem
      simp only [Result.ok.injEq, Prod.mk.injEq] at hsem
      rcases hsem with ⟨houtSem, hins⟩
      subst houtSem; subst resIns
      have hout : resOut = out := Slice.val_inj (pairSem_map_injective hmap)
      subst hout; subst resItem
      rfl
  | cons p tail ih =>
    rcases p with ⟨n, v⟩
    intro i out inserted hdrop resItem resOut resIns
    have hlt : i.val < sorted.val.length := by
      have hl := congrArg List.length hdrop; simp at hl; omega
    have hcond : i < alloc.vec.Vec.len sorted := hlt
    have hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice (name.Name × Vec name.Name)) sorted i =
        .ok (n, v) := by
      apply Slice.index_usize_eq_ok_iff.mpr
      refine ⟨hlt, ?_⟩
      have h := hdrop
      rw [List.drop_eq_getElem_cons hlt] at h
      simp only [List.cons.injEq] at h
      exact h.1
    have htail : sorted.val.drop (i.val + 1) = tail := by
      have h := hdrop
      rw [List.drop_eq_getElem_cons hlt] at h
      simp only [List.cons.injEq] at h
      exact h.2
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := sorted.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hroom⟩
    have hj : j.val = i.val + 1 := rfl
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hroom
    have hpos := insert_resolved_state_pos out inserted i item
    have hcloneN := AuthzProof.nameClone n
    have hcloneV := vecNameClone v
    have helement : pairSem (n, v) = (n, v.val) := rfl
    have hpairItem : pairSem item = (item.1, item.2.val) := rfl
    by_cases hi : inserted
    · by_cases fits : out.val.length + 1 < UScalarTy.Usize.size
      · let out1 : Vec (name.Name × Vec name.Name) :=
          ⟨out.val ++ [(n, v)], by simpa using fits⟩
        have hpush := alloc.vec.Vec.push_of_lt out (n, v) fits
        have hbody : context.insert_resolved_anchor_loop.body sorted item out inserted i =
            .ok (.cont (item, out1, true, j)) := by
          simp only [context.insert_resolved_anchor_loop.body, hcond, ite_true, bind_ok, hidx,
            hi, ite_true, hcloneN, hcloneV, hpush, hnext]
          rfl
        have hcont : context.insert_resolved_anchor_loop sorted item out inserted i =
            context.insert_resolved_anchor_loop sorted item out1 true j := by
          have hloop := loop_cont_step
            (fun state : (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize =>
              context.insert_resolved_anchor_loop.body sorted state.1 state.2.1 state.2.2.1 state.2.2.2)
            (item, out, inserted, i) (item, out1, true, j) hbody
            (insert_resolved_state_steps (it := item) (out := out) (out' := out1)
              (inserted := inserted) (inserted' := true) (i := i) (j := j) hj)
          simpa [context.insert_resolved_anchor_loop] using hloop
        have ih' := ih j out1 true htail resItem resOut resIns
        have hmap : out1.val.map pairSem = out.val.map pairSem ++ [(n, v.val)] := by
          simp [out1, pairSem, List.map_append]
        have hsplit : ((n, v) :: tail).map pairSem =
            pairSem (n, v) :: tail.map pairSem := by simp
        rw [hcont, ih']
        simp only [hsplit, insertResolvedLoopSem, hi, ite_true, List.length_map, fits, ite_true,
          helement]
        rw [hmap]
      · have hfail : alloc.vec.Vec.push out (n, v) = .fail .maximumSizeExceeded := by
          rw [alloc.vec.Vec.push_eq_fail_iff]
          exact ⟨Nat.le_of_not_gt (by simpa using fits), rfl⟩
        have hbody : context.insert_resolved_anchor_loop.body sorted item out inserted i =
            .fail .maximumSizeExceeded := by
          simp only [context.insert_resolved_anchor_loop.body, hcond, ite_true, bind_ok, hidx,
            hi, ite_true, hcloneN, hcloneV, hfail, bind_fail]
        have hloop := loop_fail_of_fail
          (fun state : (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize =>
            context.insert_resolved_anchor_loop.body sorted state.1 state.2.1 state.2.2.1 state.2.2.2)
          (item, out, inserted, i) .maximumSizeExceeded hbody hpos
        have hloop' : context.insert_resolved_anchor_loop sorted item out inserted i =
            .fail .maximumSizeExceeded := by
          simpa [context.insert_resolved_anchor_loop] using hloop
        rw [hloop']
        have hsplit : ((n, v) :: tail).map pairSem =
            pairSem (n, v) :: tail.map pairSem := by simp
        rw [hsplit]
        simp only [insertResolvedLoopSem, hi, ite_true, List.length_map, fits, ite_false,
          helement]
        constructor
        · intro h; cases h
        · rintro ⟨_, outSem, hsem, _⟩; cases hsem
    · have hfalse : inserted = false := by cases inserted <;> simp_all
      cases horde : context.name_order n item.1 with
      | fail e =>
        have hbody : context.insert_resolved_anchor_loop.body sorted item out inserted i =
            .fail e := by
          simp only [context.insert_resolved_anchor_loop.body, hcond, ite_true, bind_ok, hidx,
            hfalse, Bool.false_eq_true, ite_false, horde, bind_fail]
        have hloop := loop_fail_of_fail
          (fun state : (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize =>
            context.insert_resolved_anchor_loop.body sorted state.1 state.2.1 state.2.2.1 state.2.2.2)
          (item, out, inserted, i) e hbody hpos
        have hloop' : context.insert_resolved_anchor_loop sorted item out inserted i = .fail e := by
          simpa [context.insert_resolved_anchor_loop] using hloop
        rw [hloop']
        have hsplit : ((n, v) :: tail).map pairSem =
            pairSem (n, v) :: tail.map pairSem := by simp
        rw [hsplit]
        simp only [insertResolvedLoopSem, hfalse, Bool.false_eq_true, ite_false, horde,
          helement, hpairItem]
        constructor
        · intro h; cases h
        · rintro ⟨_, outSem, hsem, _⟩; cases hsem
      | exhausted =>
        have hbody : context.insert_resolved_anchor_loop.body sorted item out inserted i =
            .exhausted := by
          simp only [context.insert_resolved_anchor_loop.body, hcond, ite_true, bind_ok, hidx,
            hfalse, Bool.false_eq_true, ite_false, horde, bind_exhausted]
        have hloop := loop_exhausted_of_exhausted
          (fun state : (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize =>
            context.insert_resolved_anchor_loop.body sorted state.1 state.2.1 state.2.2.1 state.2.2.2)
          (item, out, inserted, i) hbody hpos
        have hloop' : context.insert_resolved_anchor_loop sorted item out inserted i = .exhausted := by
          simpa [context.insert_resolved_anchor_loop] using hloop
        rw [hloop']
        have hsplit : ((n, v) :: tail).map pairSem =
            pairSem (n, v) :: tail.map pairSem := by simp
        rw [hsplit]
        simp only [insertResolvedLoopSem, hfalse, Bool.false_eq_true, ite_false, horde,
          helement, hpairItem]
        constructor
        · intro h; cases h
        · rintro ⟨_, outSem, hsem, _⟩; cases hsem
      | ok ord =>
        cases ord with
        | eq =>
          by_cases fits : out.val.length + 1 < UScalarTy.Usize.size
          · let out1 : Vec (name.Name × Vec name.Name) :=
              ⟨out.val ++ [(n, v)], by simpa using fits⟩
            have hpush := alloc.vec.Vec.push_of_lt out (n, v) fits
            have hbody : context.insert_resolved_anchor_loop.body sorted item out inserted i =
                .ok (.cont (item, out1, false, j)) := by
              simp only [context.insert_resolved_anchor_loop.body, hcond, ite_true, bind_ok,
                hidx, hfalse, Bool.false_eq_true, ite_false, horde, hcloneN, hcloneV, hpush,
                hnext]
              rfl
            have hcont : context.insert_resolved_anchor_loop sorted item out inserted i =
                context.insert_resolved_anchor_loop sorted item out1 false j := by
              have hloop := loop_cont_step
                (fun state : (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize =>
                  context.insert_resolved_anchor_loop.body sorted state.1 state.2.1 state.2.2.1 state.2.2.2)
                (item, out, inserted, i) (item, out1, false, j) hbody
                (insert_resolved_state_steps (it := item) (out := out) (out' := out1)
                  (inserted := inserted) (inserted' := false) (i := i) (j := j) hj)
              simpa [context.insert_resolved_anchor_loop] using hloop
            have ih' := ih j out1 false htail resItem resOut resIns
            rw [hcont, ih']
            have hsplit : ((n, v) :: tail).map pairSem =
                pairSem (n, v) :: tail.map pairSem := by simp
            rw [hsplit]
            have hmap : out1.val.map pairSem = out.val.map pairSem ++ [(n, v.val)] := by
              simp [out1, pairSem, List.map_append]
            simp only [insertResolvedLoopSem, hfalse, Bool.false_eq_true, ite_false, horde,
              List.length_map, fits, ite_true, helement, hpairItem]
            rw [hmap]
          · have hfail : alloc.vec.Vec.push out (n, v) = .fail .maximumSizeExceeded := by
              rw [alloc.vec.Vec.push_eq_fail_iff]
              exact ⟨Nat.le_of_not_gt (by simpa using fits), rfl⟩
            have hbody : context.insert_resolved_anchor_loop.body sorted item out inserted i =
                .fail .maximumSizeExceeded := by
              simp only [context.insert_resolved_anchor_loop.body, hcond, ite_true, bind_ok,
                hidx, hfalse, Bool.false_eq_true, ite_false, horde, hcloneN, hcloneV, hfail,
                bind_fail]
            have hloop := loop_fail_of_fail
              (fun state : (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize =>
                context.insert_resolved_anchor_loop.body sorted state.1 state.2.1 state.2.2.1 state.2.2.2)
              (item, out, inserted, i) .maximumSizeExceeded hbody hpos
            have hloop' : context.insert_resolved_anchor_loop sorted item out inserted i =
                .fail .maximumSizeExceeded := by
              simpa [context.insert_resolved_anchor_loop] using hloop
            rw [hloop']
            have hsplit : ((n, v) :: tail).map pairSem =
                pairSem (n, v) :: tail.map pairSem := by simp
            rw [hsplit]
            simp only [insertResolvedLoopSem, hfalse, Bool.false_eq_true, ite_false, horde,
              List.length_map, fits, ite_false, helement, hpairItem]
            constructor
            · intro h; cases h
            · rintro ⟨_, outSem, hsem, _⟩; cases hsem
        | lt =>
          by_cases fits : out.val.length + 1 < UScalarTy.Usize.size
          · let out1 : Vec (name.Name × Vec name.Name) :=
              ⟨out.val ++ [(n, v)], by simpa using fits⟩
            have hpush := alloc.vec.Vec.push_of_lt out (n, v) fits
            have hbody : context.insert_resolved_anchor_loop.body sorted item out inserted i =
                .ok (.cont (item, out1, false, j)) := by
              simp only [context.insert_resolved_anchor_loop.body, hcond, ite_true, bind_ok,
                hidx, hfalse, Bool.false_eq_true, ite_false, horde, hcloneN, hcloneV, hpush,
                hnext]
              rfl
            have hcont : context.insert_resolved_anchor_loop sorted item out inserted i =
                context.insert_resolved_anchor_loop sorted item out1 false j := by
              have hloop := loop_cont_step
                (fun state : (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize =>
                  context.insert_resolved_anchor_loop.body sorted state.1 state.2.1 state.2.2.1 state.2.2.2)
                (item, out, inserted, i) (item, out1, false, j) hbody
                (insert_resolved_state_steps (it := item) (out := out) (out' := out1)
                  (inserted := inserted) (inserted' := false) (i := i) (j := j) hj)
              simpa [context.insert_resolved_anchor_loop] using hloop
            have ih' := ih j out1 false htail resItem resOut resIns
            rw [hcont, ih']
            have hsplit : ((n, v) :: tail).map pairSem =
                pairSem (n, v) :: tail.map pairSem := by simp
            rw [hsplit]
            have hmap : out1.val.map pairSem = out.val.map pairSem ++ [(n, v.val)] := by
              simp [out1, pairSem, List.map_append]
            simp only [insertResolvedLoopSem, hfalse, Bool.false_eq_true, ite_false, horde,
              List.length_map, fits, ite_true, helement, hpairItem]
            rw [hmap]
          · have hfail : alloc.vec.Vec.push out (n, v) = .fail .maximumSizeExceeded := by
              rw [alloc.vec.Vec.push_eq_fail_iff]
              exact ⟨Nat.le_of_not_gt (by simpa using fits), rfl⟩
            have hbody : context.insert_resolved_anchor_loop.body sorted item out inserted i =
                .fail .maximumSizeExceeded := by
              simp only [context.insert_resolved_anchor_loop.body, hcond, ite_true, bind_ok,
                hidx, hfalse, Bool.false_eq_true, ite_false, horde, hcloneN, hcloneV, hfail,
                bind_fail]
            have hloop := loop_fail_of_fail
              (fun state : (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize =>
                context.insert_resolved_anchor_loop.body sorted state.1 state.2.1 state.2.2.1 state.2.2.2)
              (item, out, inserted, i) .maximumSizeExceeded hbody hpos
            have hloop' : context.insert_resolved_anchor_loop sorted item out inserted i =
                .fail .maximumSizeExceeded := by
              simpa [context.insert_resolved_anchor_loop] using hloop
            rw [hloop']
            have hsplit : ((n, v) :: tail).map pairSem =
                pairSem (n, v) :: tail.map pairSem := by simp
            rw [hsplit]
            simp only [insertResolvedLoopSem, hfalse, Bool.false_eq_true, ite_false, horde,
              List.length_map, fits, ite_false, helement, hpairItem]
            constructor
            · intro h; cases h
            · rintro ⟨_, outSem, hsem, _⟩; cases hsem
        | gt =>
          by_cases fits2 : out.val.length + 2 < UScalarTy.Usize.size
          · have hfit1 : out.val.length + 1 < UScalarTy.Usize.size := by omega
            have hpushVal := alloc.vec.Vec.push_of_lt out item hfit1
            let outV : Vec (name.Name × Vec name.Name) :=
              ⟨out.val ++ [item], by simpa using hfit1⟩
            have hfit2 : outV.val.length + 1 < UScalarTy.Usize.size := by
              simp only [outV, List.length_append, List.length_singleton]; omega
            have hpushX : alloc.vec.Vec.push outV (n, v) =
                .ok ⟨outV.val ++ [(n, v)], by simpa using hfit2⟩ :=
              alloc.vec.Vec.push_of_lt outV (n, v) hfit2
            let out1 : Vec (name.Name × Vec name.Name) :=
              ⟨outV.val ++ [(n, v)], by simpa using hfit2⟩
            have hcloneI1 := AuthzProof.nameClone item.1
            have hcloneI2 := vecNameClone item.2
            have hbody : context.insert_resolved_anchor_loop.body sorted item out inserted i =
                .ok (.cont (item, out1, true, j)) := by
              simp only [context.insert_resolved_anchor_loop.body, hcond, ite_true, bind_ok,
                hidx, hfalse, Bool.false_eq_true, ite_false, horde, hcloneN, hcloneV,
                hcloneI1, hcloneI2, hpushVal, outV, hpushX, hnext]
              rfl
            have hcont : context.insert_resolved_anchor_loop sorted item out inserted i =
                context.insert_resolved_anchor_loop sorted item out1 true j := by
              have hloop := loop_cont_step
                (fun state : (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize =>
                  context.insert_resolved_anchor_loop.body sorted state.1 state.2.1 state.2.2.1 state.2.2.2)
                (item, out, inserted, i) (item, out1, true, j) hbody
                (insert_resolved_state_steps (it := item) (out := out) (out' := out1)
                  (inserted := inserted) (inserted' := true) (i := i) (j := j) hj)
              simpa [context.insert_resolved_anchor_loop] using hloop
            have ih' := ih j out1 true htail resItem resOut resIns
            rw [hcont, ih']
            have hsplit : ((n, v) :: tail).map pairSem =
                pairSem (n, v) :: tail.map pairSem := by simp
            rw [hsplit]
            have hmap : out1.val.map pairSem =
                out.val.map pairSem ++ [(item.1, item.2.val), (n, v.val)] := by
              simp [out1, outV, pairSem, List.map_append, List.append_assoc]
            simp only [insertResolvedLoopSem, hfalse, Bool.false_eq_true, ite_false, horde,
              List.length_map, fits2, ite_true, helement, hpairItem]
            rw [hmap]
          · have hbody : context.insert_resolved_anchor_loop.body sorted item out inserted i =
                .fail .maximumSizeExceeded := by
              by_cases fits1 : out.val.length + 1 < UScalarTy.Usize.size
              · have hpushVal := alloc.vec.Vec.push_of_lt out item fits1
                let outV : Vec (name.Name × Vec name.Name) :=
                  ⟨out.val ++ [item], by simpa using fits1⟩
                have houtVlen : outV.val.length + 1 = out.val.length + 2 := by simp [outV]
                have hfailX : alloc.vec.Vec.push outV (n, v) = .fail .maximumSizeExceeded := by
                  rw [alloc.vec.Vec.push_eq_fail_iff]
                  refine ⟨?_, rfl⟩
                  rw [houtVlen]
                  exact Nat.le_of_not_gt fits2
                have hcloneI1 := AuthzProof.nameClone item.1
                have hcloneI2 := vecNameClone item.2
                simp only [context.insert_resolved_anchor_loop.body, hcond, ite_true, bind_ok,
                  hidx, hfalse, Bool.false_eq_true, ite_false, horde, hcloneN, hcloneV,
                  hcloneI1, hcloneI2, hpushVal, outV, hfailX, bind_fail]
              · have hfailOut : alloc.vec.Vec.push out item = .fail .maximumSizeExceeded := by
                  rw [alloc.vec.Vec.push_eq_fail_iff]
                  exact ⟨Nat.le_of_not_gt (by simpa using fits1), rfl⟩
                have hcloneI1 := AuthzProof.nameClone item.1
                have hcloneI2 := vecNameClone item.2
                simp only [context.insert_resolved_anchor_loop.body, hcond, ite_true, bind_ok,
                  hidx, hfalse, Bool.false_eq_true, ite_false, horde, hcloneN, hcloneV,
                  hcloneI1, hcloneI2, hfailOut, bind_fail]
            have hloop := loop_fail_of_fail
              (fun state : (name.Name × Vec name.Name) × Vec (name.Name × Vec name.Name) × Bool × Std.Usize =>
                context.insert_resolved_anchor_loop.body sorted state.1 state.2.1 state.2.2.1 state.2.2.2)
              (item, out, inserted, i) .maximumSizeExceeded hbody hpos
            have hloop' : context.insert_resolved_anchor_loop sorted item out inserted i =
                .fail .maximumSizeExceeded := by
              simpa [context.insert_resolved_anchor_loop] using hloop
            rw [hloop']
            have hsplit : ((n, v) :: tail).map pairSem =
                pairSem (n, v) :: tail.map pairSem := by simp
            rw [hsplit]
            simp only [insertResolvedLoopSem, hfalse, Bool.false_eq_true, ite_false, horde,
              List.length_map, fits2, ite_false, helement, hpairItem]
            constructor
            · intro h; cases h
            · rintro ⟨_, outSem, hsem, _⟩; cases hsem


private theorem insertResolvedLoopSem_lift (item : name.Name × Vec name.Name) :
    ∀ (rest : List (name.Name × Vec name.Name)) (out : Vec (name.Name × Vec name.Name))
      (inserted : Bool) (outSem : List ResolvedSem) (ins : Bool),
      insertResolvedLoopSem context.name_order (pairSem item) (rest.map pairSem)
          (out.val.map pairSem) inserted = .ok (outSem, ins) →
      ∃ pre : List (name.Name × Vec name.Name),
        pre.map pairSem = outSem ∧ pre.length = outSem.length ∧
        pre.length < UScalarTy.Usize.size := by
  intro rest
  induction rest with
  | nil =>
    intro out inserted outSem ins h
    change Result.ok (out.val.map pairSem, inserted) = Result.ok (outSem, ins) at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hout, hins⟩
    subst hout; subst ins
    exact ⟨out.val, rfl, by simp, out.bound⟩
  | cons p tail ih =>
    rcases p with ⟨n, v⟩
    intro out inserted outSem ins h
    have helement : pairSem (n, v) = (n, v.val) := rfl
    have hpairItem : pairSem item = (item.1, item.2.val) := rfl
    have hsplit : ((n, v) :: tail).map pairSem =
        pairSem (n, v) :: tail.map pairSem := by simp
    rw [hsplit] at h
    simp only [insertResolvedLoopSem, helement, hpairItem, List.length_map] at h
    cases inserted with
    | true =>
      simp only [ite_true] at h
      by_cases fits : out.val.length + 1 < UScalarTy.Usize.size
      · simp only [fits, ite_true] at h
        let out1 : Vec (name.Name × Vec name.Name) :=
          ⟨out.val ++ [(n, v)], by simpa using fits⟩
        have hm : out1.val.map pairSem = out.val.map pairSem ++ [(n, v.val)] := by
          simp [out1, List.map_append, helement]
        rw [← hm] at h
        exact ih out1 true outSem ins h
      · simp only [fits, ite_false] at h
        cases h
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      cases horde : context.name_order n item.1 with
      | fail e => simp only [horde] at h; cases h
      | exhausted => simp only [horde] at h; cases h
      | ok ord =>
        cases ord with
        | eq =>
          simp only [horde] at h
          by_cases fits : out.val.length + 1 < UScalarTy.Usize.size
          · simp only [fits, ite_true] at h
            let out1 : Vec (name.Name × Vec name.Name) :=
              ⟨out.val ++ [(n, v)], by simpa using fits⟩
            have hm : out1.val.map pairSem = out.val.map pairSem ++ [(n, v.val)] := by
              simp [out1, List.map_append, helement]
            rw [← hm] at h
            exact ih out1 false outSem ins h
          · simp only [fits, ite_false] at h
            cases h
        | lt =>
          simp only [horde] at h
          by_cases fits : out.val.length + 1 < UScalarTy.Usize.size
          · simp only [fits, ite_true] at h
            let out1 : Vec (name.Name × Vec name.Name) :=
              ⟨out.val ++ [(n, v)], by simpa using fits⟩
            have hm : out1.val.map pairSem = out.val.map pairSem ++ [(n, v.val)] := by
              simp [out1, List.map_append, helement]
            rw [← hm] at h
            exact ih out1 false outSem ins h
          · simp only [fits, ite_false] at h
            cases h
        | gt =>
          simp only [horde] at h
          by_cases fits2 : out.val.length + 2 < UScalarTy.Usize.size
          · simp only [fits2, ite_true] at h
            let out1 : Vec (name.Name × Vec name.Name) :=
              ⟨out.val ++ [item, (n, v)], by
                simp only [List.length_append, List.length_cons, List.length_nil]
                omega⟩
            have hm : out1.val.map pairSem =
                out.val.map pairSem ++ [(item.1, item.2.val), (n, v.val)] := by
              simp [out1, List.map_append, helement, hpairItem]
            rw [← hm] at h
            exact ih out1 true outSem ins h
          · simp only [fits2, ite_false] at h
            cases h

private theorem insertResolvedSpec_ok_exists_iff
    (item : name.Name × Vec name.Name) (sorted : List (name.Name × Vec name.Name)) :
    (∃ xs : List ResolvedSem,
        insertResolvedSpec context.name_order (pairSem item) (sorted.map pairSem) = .ok xs) ↔
      ∃ (out : List ResolvedSem) (ins : Bool),
        insertResolvedLoopSem context.name_order (pairSem item) (sorted.map pairSem) [] false =
          .ok (out, ins) ∧
        (ins = true ∨ out.length + 1 < UScalarTy.Usize.size) := by
  unfold insertResolvedSpec
  cases h : insertResolvedLoopSem context.name_order (pairSem item) (sorted.map pairSem) [] false with
  | fail e => simp
  | exhausted => simp
  | ok pair =>
    rcases pair with ⟨out, ins⟩
    cases ins
    · simp only [Bool.false_eq_true, ite_false]
      by_cases fits : out.length + 1 < UScalarTy.Usize.size
      · simp [fits]
      · simp [fits]
    · simp

theorem insert_resolved_anchor_ok_iff
    (sorted : Vec (name.Name × Vec name.Name)) (item : name.Name × Vec name.Name)
    (res : Vec (name.Name × Vec name.Name)) :
    context.insert_resolved_anchor sorted item = .ok res ↔
      ∃ xs : List ResolvedSem,
        insertResolvedSpec context.name_order (pairSem item) (sorted.val.map pairSem) = .ok xs ∧
        res.val.map pairSem = xs := by
  have hloopiff := insert_resolved_loop_ok_iff sorted item
  unfold context.insert_resolved_anchor
  cases hl : context.insert_resolved_anchor_loop sorted item
      (alloc.vec.Vec.new (name.Name × Vec name.Name)) false (⟨0, by decide⟩) with
  | fail e =>
    simp only [bind_fail]
    constructor
    · intro h; cases h
    · rintro ⟨xs, hspec, _⟩
      obtain ⟨outSem, ins, hpure, hcond⟩ :=
        (insertResolvedSpec_ok_exists_iff item sorted.val).mp ⟨xs, hspec⟩
      obtain ⟨pre, hmap, hlen, hbound⟩ :=
        insertResolvedLoopSem_lift item sorted.val
          (alloc.vec.Vec.new (name.Name × Vec name.Name)) false outSem ins (by
            simpa using hpure)
      let outVec : Vec (name.Name × Vec name.Name) := ⟨pre, hbound⟩
      have hloopback := (hloopiff sorted.val (⟨0, by decide⟩)
        (alloc.vec.Vec.new (name.Name × Vec name.Name)) false (by simp)
        item outVec ins).mpr ⟨rfl, outSem, by simpa using hpure, hmap⟩
      rw [hl] at hloopback
      cases hloopback
  | exhausted =>
    simp only [bind_exhausted]
    constructor
    · intro h; cases h
    · rintro ⟨xs, hspec, _⟩
      obtain ⟨outSem, ins, hpure, hcond⟩ :=
        (insertResolvedSpec_ok_exists_iff item sorted.val).mp ⟨xs, hspec⟩
      obtain ⟨pre, hmap, hlen, hbound⟩ :=
        insertResolvedLoopSem_lift item sorted.val
          (alloc.vec.Vec.new (name.Name × Vec name.Name)) false outSem ins (by
            simpa using hpure)
      let outVec : Vec (name.Name × Vec name.Name) := ⟨pre, hbound⟩
      have hloopback := (hloopiff sorted.val (⟨0, by decide⟩)
        (alloc.vec.Vec.new (name.Name × Vec name.Name)) false (by simp)
        item outVec ins).mpr ⟨rfl, outSem, by simpa using hpure, hmap⟩
      rw [hl] at hloopback
      cases hloopback
  | ok triple =>
    rcases triple with ⟨ri, ro, rins⟩
    have hrel := (hloopiff sorted.val (⟨0, by decide⟩)
      (alloc.vec.Vec.new (name.Name × Vec name.Name)) false (by simp)
      ri ro rins).mp hl
    rcases hrel with ⟨hri, outSem, hpure, hromap⟩
    subst ri
    simp only [bind_ok]
    have hpure0 : insertResolvedLoopSem context.name_order (pairSem item)
        (sorted.val.map pairSem) [] false = .ok (outSem, rins) := by
      simpa [alloc.vec.Vec.new] using hpure
    cases rins
    · -- not inserted
      simp only [Bool.false_eq_true, ite_false]
      have hpure' : insertResolvedSpec context.name_order (pairSem item)
          (sorted.val.map pairSem) =
          (if (outSem.length + 1 < UScalarTy.Usize.size) then
            Result.ok (outSem ++ [pairSem item]) else .fail .maximumSizeExceeded) := by
        unfold insertResolvedSpec
        rw [hpure0]
        rfl
      by_cases fits : ro.val.length + 1 < UScalarTy.Usize.size
      · have hfitSem : outSem.length + 1 < UScalarTy.Usize.size := by
          rw [← hromap, List.length_map]; exact fits
        have hpush := alloc.vec.Vec.push_of_lt ro item fits
        let pushed : Vec (name.Name × Vec name.Name) :=
          ⟨ro.val ++ [item], by simpa using fits⟩
        have hpush' : alloc.vec.Vec.push ro item = .ok pushed := hpush
        simp only [hpush', Result.ok.injEq, hpure', hfitSem, ite_true]
        constructor
        · intro h; subst h
          refine ⟨outSem ++ [pairSem item], rfl, ?_⟩
          have hmapPush : pushed.val.map pairSem =
              ro.val.map pairSem ++ [pairSem item] := by
            simp [pushed, List.map_append]
          rw [hmapPush, hromap]
        · rintro ⟨xs, hxs, hmaptarget⟩
          have hxs' : xs = outSem ++ [pairSem item] := hxs.symm
          subst hxs'
          have hmaptarget' : res.val.map pairSem =
              pushed.val.map pairSem := by
            rw [hmaptarget]
            have hmapPush : pushed.val.map pairSem =
                ro.val.map pairSem ++ [pairSem item] := by
              simp [pushed, List.map_append]
            rw [hmapPush, hromap]
          exact Slice.val_inj (pairSem_map_injective hmaptarget'.symm)
      · have hfail : alloc.vec.Vec.push ro item = .fail .maximumSizeExceeded := by
          rw [alloc.vec.Vec.push_eq_fail_iff]
          exact ⟨Nat.le_of_not_gt (by simpa using fits), rfl⟩
        have hfitSem : ¬ outSem.length + 1 < UScalarTy.Usize.size := by
          rw [← hromap, List.length_map]; exact fits
        simp only [hfail, hpure', hfitSem, ite_false]
        constructor
        · intro h; cases h
        · rintro ⟨xs, hxs, _⟩; cases hxs
    · -- inserted
      simp only [ite_true]
      have hpureTrue : insertResolvedSpec context.name_order (pairSem item)
          (sorted.val.map pairSem) = .ok outSem := by
        unfold insertResolvedSpec
        rw [hpure0]
        rfl
      rw [hpureTrue]
      simp only [Result.ok.injEq]
      constructor
      · intro h
        refine ⟨outSem, rfl, ?_⟩
        rw [← h]
        exact hromap
      · rintro ⟨xs, hxs, hmaptarget⟩
        subst xs
        exact Slice.val_inj (pairSem_map_injective (hmaptarget.trans hromap.symm).symm)

private theorem insert_resolved_anchor_exists_of_spec_ok
    (sorted : Vec (name.Name × Vec name.Name)) (item : name.Name × Vec name.Name)
    (xs : List ResolvedSem)
    (hspec : insertResolvedSpec context.name_order (pairSem item)
      (sorted.val.map pairSem) = .ok xs) :
    ∃ res : Vec (name.Name × Vec name.Name),
      context.insert_resolved_anchor sorted item = .ok res ∧ res.val.map pairSem = xs := by
  obtain ⟨outSem, ins, hpure, hcond⟩ :=
    (insertResolvedSpec_ok_exists_iff item sorted.val).mp ⟨xs, hspec⟩
  have hpure0 : insertResolvedLoopSem context.name_order (pairSem item)
      (sorted.val.map pairSem) [] false = .ok (outSem, ins) := by
    simpa [alloc.vec.Vec.new] using hpure
  obtain ⟨pre, hmap, hlen, hbound⟩ :=
    insertResolvedLoopSem_lift item sorted.val
      (alloc.vec.Vec.new (name.Name × Vec name.Name)) false outSem ins (by
        simpa [alloc.vec.Vec.new] using hpure0)
  let outVec : Vec (name.Name × Vec name.Name) := ⟨pre, hbound⟩
  have hmapVec : outVec.val.map pairSem = outSem := hmap
  have hloopiff := insert_resolved_loop_ok_iff sorted item
  have hloop : context.insert_resolved_anchor_loop sorted item
      (alloc.vec.Vec.new (name.Name × Vec name.Name)) false (⟨0, by decide⟩) =
      .ok (item, outVec, ins) := (hloopiff sorted.val (⟨0, by decide⟩)
        (alloc.vec.Vec.new (name.Name × Vec name.Name)) false (by simp)
        item outVec ins).mpr ⟨rfl, outSem, hpure0, hmapVec⟩
  cases ins
  · have hfit : outSem.length + 1 < UScalarTy.Usize.size := by
      rcases hcond with h | h
      · cases h
      · exact h
    have hspec' : xs = outSem ++ [pairSem item] := by
      unfold insertResolvedSpec at hspec
      rw [hpure0] at hspec
      simp only [Bool.false_eq_true, ite_false, hfit, ite_true] at hspec
      exact (Result.ok.inj hspec).symm
    have hlenOut : outVec.val.length + 1 < UScalarTy.Usize.size := by
      have houtLen : outVec.val.length = outSem.length := hlen
      omega
    have hpush := alloc.vec.Vec.push_of_lt outVec item hlenOut
    let pushed : Vec (name.Name × Vec name.Name) :=
      ⟨outVec.val ++ [item], by simpa using hlenOut⟩
    have hpush' : alloc.vec.Vec.push outVec item = .ok pushed := hpush
    have hres : context.insert_resolved_anchor sorted item = .ok pushed := by
      unfold context.insert_resolved_anchor
      rw [hloop]
      simp only [bind_ok, Bool.false_eq_true, ite_false, hpush']
    refine ⟨pushed, hres, ?_⟩
    have hmapPush : pushed.val.map pairSem =
        outVec.val.map pairSem ++ [pairSem item] := by
      simp [pushed, List.map_append]
    rw [hmapPush, hmapVec, ← hspec']
  · have hspec' : xs = outSem := by
      unfold insertResolvedSpec at hspec
      rw [hpure0] at hspec
      simp only [ite_true] at hspec
      exact (Result.ok.inj hspec).symm
    have hres : context.insert_resolved_anchor sorted item = .ok outVec := by
      unfold context.insert_resolved_anchor
      rw [hloop]
      simp only [bind_ok, ite_true]
    refine ⟨outVec, hres, ?_⟩
    rw [hmapVec, ← hspec']

def sortResolvedSemAux (cmp : name.Name → name.Name → Result Ordering)
    (rest : List ResolvedSem) (sorted : List ResolvedSem) : Result (List ResolvedSem) :=
  match rest with
  | [] => .ok sorted
  | item :: tail =>
      match insertResolvedSpec cmp item sorted with
      | .ok sorted1 => sortResolvedSemAux cmp tail sorted1
      | .fail e => .fail e
      | .exhausted => .exhausted

def sortResolvedSpec (cmp : name.Name → name.Name → Result Ordering)
    (items : List ResolvedSem) : Result (List ResolvedSem) :=
  sortResolvedSemAux cmp items []

private theorem sortResolvedSemAux_ok_head (cmp : name.Name → name.Name → Result Ordering)
    (item : ResolvedSem) (tail sorted xs : List ResolvedSem)
    (h : sortResolvedSemAux cmp (item :: tail) sorted = .ok xs) :
    ∃ sorted1, insertResolvedSpec cmp item sorted = .ok sorted1 := by
  unfold sortResolvedSemAux at h
  cases hi : insertResolvedSpec cmp item sorted with
  | ok sorted1 => exact ⟨sorted1, rfl⟩
  | fail e => rw [hi] at h; cases h
  | exhausted => rw [hi] at h; cases h

private theorem sort_resolved_state_pos (sorted : Vec (name.Name × Vec name.Name)) (i : Std.Usize) :
    0 < LoopBound.steps ((sorted, i) : Vec (name.Name × Vec name.Name) × Std.Usize) := by
  show 0 < UScalarTy.Usize.size - i.val
  have := i.bound
  omega

private theorem sort_resolved_state_steps
    {sorted sorted' : Vec (name.Name × Vec name.Name)} {i j : Std.Usize}
    (hj : j.val = i.val + 1) :
    LoopBound.steps ((sorted, i) : Vec (name.Name × Vec name.Name) × Std.Usize) =
      LoopBound.steps ((sorted', j) : Vec (name.Name × Vec name.Name) × Std.Usize) + 1 := by
  show UScalarTy.Usize.size - i.val = (UScalarTy.Usize.size - j.val) + 1
  have : j.val ≤ UScalarTy.Usize.size := Nat.le_of_lt j.bound
  omega

private theorem sort_resolved_loop_ok_iff
    (items : Vec (name.Name × Vec name.Name)) :
    ∀ (rest : List (name.Name × Vec name.Name)) (i : Std.Usize)
      (sorted : Vec (name.Name × Vec name.Name)),
      items.val.drop i.val = rest →
      ∀ res : Vec (name.Name × Vec name.Name),
        context.sort_resolved_anchors_loop items sorted i = .ok res ↔
        ∃ xs : List ResolvedSem,
          sortResolvedSemAux context.name_order (rest.map pairSem)
            (sorted.val.map pairSem) = .ok xs ∧
          res.val.map pairSem = xs := by
  intro rest
  induction rest with
  | nil =>
    intro i sorted hdrop res
    have hle : items.val.length ≤ i.val := List.drop_eq_nil_iff.mp hdrop
    have hnot : ¬ i < alloc.vec.Vec.len items := by
      show ¬ i.val < items.val.length; omega
    have hpos := sort_resolved_state_pos sorted i
    have hbody : context.sort_resolved_anchors_loop.body items sorted i =
        .ok (.done sorted) := by
      simp only [context.sort_resolved_anchors_loop.body, hnot, ite_false]
    have hloop := loop_done_of_done
      (fun state : Vec (name.Name × Vec name.Name) × Std.Usize =>
        context.sort_resolved_anchors_loop.body items state.1 state.2)
      (sorted, i) sorted hbody hpos
    have hloop' : context.sort_resolved_anchors_loop items sorted i = .ok sorted := by
      simpa [context.sort_resolved_anchors_loop] using hloop
    rw [hloop']
    constructor
    · intro h
      injection h with hEq
      subst hEq
      refine ⟨sorted.val.map pairSem, ?_, rfl⟩
      simp only [List.map_nil, sortResolvedSemAux]
    · rintro ⟨xs, hxs, hmap⟩
      simp only [List.map_nil, sortResolvedSemAux, Result.ok.injEq] at hxs
      subst hxs
      exact congrArg Result.ok (Slice.val_inj (pairSem_map_injective hmap)).symm
  | cons p tail ih =>
    rcases p with ⟨n, v⟩
    intro i sorted hdrop res
    have hlt : i.val < items.val.length := by
      have hl := congrArg List.length hdrop; simp at hl; omega
    have hcond : i < alloc.vec.Vec.len items := hlt
    have hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice (name.Name × Vec name.Name)) items i =
        .ok (n, v) := by
      apply Slice.index_usize_eq_ok_iff.mpr
      refine ⟨hlt, ?_⟩
      have h := hdrop
      rw [List.drop_eq_getElem_cons hlt] at h
      simp only [List.cons.injEq] at h
      exact h.1
    have htail : items.val.drop (i.val + 1) = tail := by
      have h := hdrop
      rw [List.drop_eq_getElem_cons hlt] at h
      simp only [List.cons.injEq] at h
      exact h.2
    have hroom : i.val + 1 < UScalarTy.Usize.size := by
      have := items.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hroom⟩
    have hj : j.val = i.val + 1 := rfl
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hroom
    have hpos := sort_resolved_state_pos sorted i
    have hcloneN := AuthzProof.nameClone n
    have hcloneV := vecNameClone v
    cases hins : context.insert_resolved_anchor sorted (n, v) with
    | fail e =>
      have hbody : context.sort_resolved_anchors_loop.body items sorted i = .fail e := by
        simp only [context.sort_resolved_anchors_loop.body, hcond, ite_true, bind_ok,
          hidx, hcloneN, hcloneV, hins, bind_fail]
      have hloop := loop_fail_of_fail
        (fun state : Vec (name.Name × Vec name.Name) × Std.Usize =>
          context.sort_resolved_anchors_loop.body items state.1 state.2)
        (sorted, i) e hbody hpos
      have hloop' : context.sort_resolved_anchors_loop items sorted i = .fail e := by
        simpa [context.sort_resolved_anchors_loop] using hloop
      rw [hloop']
      constructor
      · intro h; cases h
      · rintro ⟨xs, hspec, _⟩
        simp only [List.map_cons, sortResolvedSemAux] at hspec
        obtain ⟨sorted1, hinspec⟩ :=
          sortResolvedSemAux_ok_head context.name_order (pairSem (n, v))
            (tail.map pairSem) (sorted.val.map pairSem) xs hspec
        obtain ⟨res1, hres1, _⟩ :=
          insert_resolved_anchor_exists_of_spec_ok sorted (n, v) sorted1 hinspec
        rw [hins] at hres1
        cases hres1
    | exhausted =>
      have hbody : context.sort_resolved_anchors_loop.body items sorted i = .exhausted := by
        simp only [context.sort_resolved_anchors_loop.body, hcond, ite_true, bind_ok,
          hidx, hcloneN, hcloneV, hins, bind_exhausted]
      have hloop := loop_exhausted_of_exhausted
        (fun state : Vec (name.Name × Vec name.Name) × Std.Usize =>
          context.sort_resolved_anchors_loop.body items state.1 state.2)
        (sorted, i) hbody hpos
      have hloop' : context.sort_resolved_anchors_loop items sorted i = .exhausted := by
        simpa [context.sort_resolved_anchors_loop] using hloop
      rw [hloop']
      constructor
      · intro h; cases h
      · rintro ⟨xs, hspec, _⟩
        simp only [List.map_cons, sortResolvedSemAux] at hspec
        obtain ⟨sorted1, hinspec⟩ :=
          sortResolvedSemAux_ok_head context.name_order (pairSem (n, v))
            (tail.map pairSem) (sorted.val.map pairSem) xs hspec
        obtain ⟨res1, hres1, _⟩ :=
          insert_resolved_anchor_exists_of_spec_ok sorted (n, v) sorted1 hinspec
        rw [hins] at hres1
        cases hres1
    | ok sorted1 =>
      have hbody : context.sort_resolved_anchors_loop.body items sorted i =
          .ok (.cont (sorted1, j)) := by
        simp only [context.sort_resolved_anchors_loop.body, hcond, ite_true, bind_ok,
          hidx, hcloneN, hcloneV, hins, hnext]
      have hcont : context.sort_resolved_anchors_loop items sorted i =
          context.sort_resolved_anchors_loop items sorted1 j := by
        have hloop := loop_cont_step
          (fun state : Vec (name.Name × Vec name.Name) × Std.Usize =>
            context.sort_resolved_anchors_loop.body items state.1 state.2)
          (sorted, i) (sorted1, j) hbody
          (sort_resolved_state_steps (sorted := sorted) (sorted' := sorted1)
            (i := i) (j := j) hj)
        simpa [context.sort_resolved_anchors_loop] using hloop
      have ih' := ih j sorted1 htail res
      have hpairEq : pairSem (n, v) = (n, v.val) := rfl
      have hspecEq := (insert_resolved_anchor_ok_iff sorted (n, v) sorted1).mp hins
      rcases hspecEq with ⟨xs1, hspec1, hmap1⟩
      rw [hcont, ih']
      have hsplit : ((n, v) :: tail).map pairSem =
          pairSem (n, v) :: tail.map pairSem := by simp
      rw [hsplit]
      have hsort : sortResolvedSemAux context.name_order
          (pairSem (n, v) :: tail.map pairSem) (sorted.val.map pairSem) =
          sortResolvedSemAux context.name_order (tail.map pairSem)
            (sorted1.val.map pairSem) := by
        simp only [sortResolvedSemAux, hspec1, hmap1]
      rw [hsort]

theorem sort_resolved_anchors_ok_iff
    (items res : Vec (name.Name × Vec name.Name)) :
    context.sort_resolved_anchors items = .ok res ↔
      ∃ xs : List ResolvedSem,
        sortResolvedSpec context.name_order (items.val.map pairSem) = .ok xs ∧
        res.val.map pairSem = xs := by
  have h := sort_resolved_loop_ok_iff items items.val (⟨0, by decide⟩)
    (alloc.vec.Vec.new (name.Name × Vec name.Name)) (by simp) res
  simpa [context.sort_resolved_anchors, sortResolvedSpec, alloc.vec.Vec.new] using h

-- ------------------------------------------------------------------
-- Resolution helper meanings

def ResourceFlag (catalog : descriptor.Catalog) (n : name.Name) : Bool :=
  match descriptor.Catalog.is_resource catalog n with
  | .ok b => b
  | _ => false

theorem is_resource_eq_flag (catalog : descriptor.Catalog) (n : name.Name) :
    descriptor.Catalog.is_resource catalog n = .ok (ResourceFlag catalog n) := by
  obtain ⟨b, hb, _⟩ := AuthzProof.Hierarchy.catalog_is_resource catalog n
  have hflag : ResourceFlag catalog n = b := by
    unfold ResourceFlag
    rw [hb]
  rw [hb, hflag]

theorem resourceFlag_true_iff (catalog : descriptor.Catalog) (n : name.Name) :
    ResourceFlag catalog n = true ↔ AuthzProof.Hierarchy.IsResource catalog n := by
  obtain ⟨b, hb, hiff⟩ := AuthzProof.Hierarchy.catalog_is_resource catalog n
  have hflag : ResourceFlag catalog n = b := by
    unfold ResourceFlag
    rw [hb]
  rw [hflag]
  exact hiff

def ValidCanonicalFlag (catalog : descriptor.Catalog) (n : name.Name) : Bool :=
  decide (n.segments.val = []) || ResourceFlag catalog n

theorem valid_canonical_eq_flag (catalog : descriptor.Catalog) (n : name.Name) :
    alias.valid_canonical catalog n = .ok (ValidCanonicalFlag catalog n) := by
  unfold alias.valid_canonical
  rw [AuthzProof.nameIsRoot]
  by_cases root : n.segments.val = []
  · have hdec : decide (n.segments.val = []) = true := by simp [root]
    simp only [bind_ok, hdec, ite_true, ValidCanonicalFlag, Bool.true_or]
  · have hroot : decide (n.segments.val = []) = false := by simp [root]
    simp only [bind_ok, hroot, Bool.false_eq_true, ite_false, is_resource_eq_flag,
      ValidCanonicalFlag, Bool.false_or]

theorem validCanonicalFlag_true_iff (catalog : descriptor.Catalog) (n : name.Name) :
    ValidCanonicalFlag catalog n = true ↔
      n.segments.val = [] ∨ AuthzProof.Hierarchy.IsResource catalog n := by
  unfold ValidCanonicalFlag
  rw [Bool.or_eq_true, decide_eq_true_eq, resourceFlag_true_iff]

private theorem insertNameSemAux_bound (cmp : name.Name → name.Name → Result Ordering)
    (orig : List name.Name) (value : name.Name) (horig : orig.length < UScalarTy.Usize.size) :
    ∀ (rest : List name.Name) (out : List name.Name) (inserted : Bool),
      out.length < UScalarTy.Usize.size →
      ∀ xs, insertNameSemAux cmp orig value out inserted rest = .ok xs →
        xs.length < UScalarTy.Usize.size := by
  intro rest
  induction rest with
  | nil =>
    intro out inserted hout xs h
    unfold insertNameSemAux at h
    by_cases hi : inserted
    · simp only [hi, ite_true, Result.ok.injEq] at h
      subst h; exact hout
    · have hfalse : inserted = false := by cases inserted <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ite_false] at h
      by_cases fits : out.length + 1 < UScalarTy.Usize.size
      · simp only [fits, ite_true, Result.ok.injEq] at h
        subst h; simp only [List.length_append, List.length_singleton]; omega
      · simp only [fits, ite_false] at h; cases h
  | cons x tail ih =>
    intro out inserted hout xs h
    unfold insertNameSemAux at h
    cases horde : cmp x value with
    | fail e => rw [horde] at h; simp at h
    | exhausted => rw [horde] at h; simp at h
    | ok ord =>
      cases ord with
      | eq =>
        rw [horde] at h; simp only [Result.ok.injEq] at h
        subst h; exact horig
      | lt =>
        rw [horde] at h
        by_cases fits : out.length + 1 < UScalarTy.Usize.size
        · simp only [fits, ite_true] at h
          exact ih (out ++ [x]) inserted
            (by simp only [List.length_append, List.length_singleton]; omega) xs h
        · simp only [fits, ite_false] at h; cases h
      | gt =>
        rw [horde] at h
        by_cases hi : inserted
        · simp only [hi, ite_true] at h
          by_cases fits : out.length + 1 < UScalarTy.Usize.size
          · simp only [fits, ite_true] at h
            exact ih (out ++ [x]) true
              (by simp only [List.length_append, List.length_singleton]; omega) xs h
          · simp only [fits, ite_false] at h; cases h
        · have hfalse : inserted = false := by cases inserted <;> simp_all
          simp only [hfalse, Bool.false_eq_true, ite_false] at h
          by_cases fits : out.length + 2 < UScalarTy.Usize.size
          · simp only [fits, ite_true] at h
            exact ih (out ++ [value] ++ [x]) true
              (by simp only [List.length_append, List.length_singleton]; omega) xs h
          · simp only [fits, ite_false] at h; cases h

theorem insertNameSpec_bound (list : Vec name.Name) (value : name.Name) (xs : List name.Name)
    (h : insertNameSpec context.name_order list.val value = .ok xs) :
    xs.length < UScalarTy.Usize.size := by
  unfold insertNameSpec at h
  exact insertNameSemAux_bound context.name_order list.val value list.bound list.val [] false
    (by decide) xs h

private theorem insert_sorted_name_exists_of_spec_ok (list : Vec name.Name)
    (value : name.Name) (xs : List name.Name)
    (h : insertNameSpec context.name_order list.val value = .ok xs) :
    ∃ v : Vec name.Name, context.insert_sorted_name list value = .ok v ∧ v.val = xs := by
  have hbound := insertNameSpec_bound list value xs h
  let v : Vec name.Name := ⟨xs, hbound⟩
  exact ⟨v, (insert_sorted_name_ok_iff list value v).mpr ⟨xs, h, rfl⟩, rfl⟩


-- ------------------------------------------------------------------
-- Exact query dispatch

theorem query_permission_contexts_effective_grants_ok
    (srv : server.Server) (caller : server.Caller) (query : context.Query)
    (snapshot : context.Snapshot) (aliases : Slice alias.Alias)
    (rules : Vec policy.Rule)
    (hgrants : policy.expand.effective_grants srv.catalog srv.policy caller srv.projection =
      .ok (.Ok rules)) :
    server.Server.query_permission_contexts srv caller query snapshot aliases =
      match descriptor.Catalog.etag srv.catalog with
      | .ok etag =>
          context.project srv.catalog rules query snapshot etag caller.subject_context
            aliases srv.projection srv.errors
      | .fail e => .fail e
      | .exhausted => .exhausted := by
  unfold server.Server.query_permission_contexts
  rw [hgrants]
  simp only [bind_ok, alloc.vec.Vec.deref_eq]
  cases descriptor.Catalog.etag srv.catalog <;> rfl

theorem query_permission_contexts_effective_grants_err
    (srv : server.Server) (caller : server.Caller) (query : context.Query)
    (snapshot : context.Snapshot) (aliases : Slice alias.Alias)
    (err : policy.expand.PolicyError)
    (hgrants : policy.expand.effective_grants srv.catalog srv.policy caller srv.projection =
      .ok (.Err err)) :
    server.Server.query_permission_contexts srv caller query snapshot aliases =
      .ok (.Err context.ContextError.InvalidQuery) :=
  AuthzProof.FlowSupport.query_permission_contexts_policy_error srv caller query snapshot aliases err hgrants

theorem query_permission_contexts_exact_dispatch
    (srv : server.Server) (caller : server.Caller) (query : context.Query)
    (snapshot : context.Snapshot) (aliases : Slice alias.Alias)
    (result : core.result.Result context.Response context.ContextError) :
    server.Server.query_permission_contexts srv caller query snapshot aliases = .ok result ↔
      (match policy.expand.effective_grants srv.catalog srv.policy caller srv.projection with
       | .ok (.Err _) => result = .Err context.ContextError.InvalidQuery
       | .ok (.Ok rules) =>
           match descriptor.Catalog.etag srv.catalog with
           | .ok etag =>
               context.project srv.catalog rules query snapshot etag caller.subject_context
                 aliases srv.projection srv.errors = .ok result
           | .fail _ => False
           | .exhausted => False
       | .fail _ => False
       | .exhausted => False) := by
  cases hgrants : policy.expand.effective_grants srv.catalog srv.policy caller srv.projection with
  | fail e => simp [server.Server.query_permission_contexts, hgrants]
  | exhausted => simp [server.Server.query_permission_contexts, hgrants]
  | ok grants =>
    cases grants with
    | Err perr =>
      have h := query_permission_contexts_effective_grants_err srv caller query snapshot aliases
        perr hgrants
      rw [h]
      simp only [Result.ok.injEq]
      exact eq_comm
    | Ok rules =>
      rw [query_permission_contexts_effective_grants_ok srv caller query snapshot aliases rules hgrants]
      cases descriptor.Catalog.etag srv.catalog <;> simp
