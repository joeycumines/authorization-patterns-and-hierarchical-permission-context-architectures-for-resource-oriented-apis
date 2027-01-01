module
public import AuthzProof.BinderReports

/-! Growing the item list never renumbers an item or loses an earlier check.
    A missing slot is empty until a requirement or write adds to it. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Gives Triple

def EmptyItem : request.Item := ⟨Str.ofBytes [], alloc.vec.Vec.new _, none, false, false, false⟩

def Reserved (xs : List request.Item) (i : Std.Usize) (out : Bool × alloc.vec.Vec request.Item) : Prop :=
  out.1 = true ∧ out.2.val = xs ++ List.replicate (i.val + 1 - xs.length) EmptyItem

theorem reserve (items : alloc.vec.Vec request.Item) (i : Std.Usize)
    (room : i.val + 1 < UScalarTy.Usize.size) :
    Gives Eq (request.ensure_item items i) (Reserved items.val i) := by
  let start := items.val.length
  let need := i.val + 1
  let endAt := max start need
  have maxRoom : endAt < UScalarTy.Usize.size := Nat.max_lt.mpr ⟨items.bound, room⟩
  have walk := loop_total (body := fun (s : alloc.vec.Vec request.Item × Std.Usize) =>
        request.ensure_item_loop.body i s.1 s.2)
    (fun s => s.2.val = s.1.val.length ∧ start ≤ s.2.val ∧ s.2.val ≤ endAt ∧
      s.1.val = items.val ++ List.replicate (s.2.val - start) EmptyItem)
    (fun s => endAt - s.2.val)
    (fun out => out.val = items.val ++ List.replicate (need - start) EmptyItem)
    (by
      rintro ⟨xs, cur⟩ ⟨count, begin, last, form⟩
      dsimp only at count begin last form ⊢
      have more (h : cur ≤ i) : cur.val + 1 ≤ endAt :=
        Nat.le_trans (Nat.succ_le_succ h) (Nat.le_max_right _ _)
      unfold request.ensure_item_loop.body
      refine total_iff.mpr fun _ => ?_
      by_cases le : cur ≤ i
      · have fits := more le
        have safe : cur.val + 1 < UScalarTy.Usize.size := Nat.lt_of_le_of_lt fits maxRoom
        let next : Std.Usize := ⟨cur.val + 1, safe⟩
        have inc : (cur + (⟨1, by decide⟩ : Std.Usize) : Result Std.Usize) = .ok next :=
          UScalar.add_of_lt cur _ safe
        let out : alloc.vec.Vec request.Item := ⟨xs.val ++ [EmptyItem], by simp; omega⟩
        have push : alloc.vec.Vec.push xs EmptyItem = .ok out := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
        refine ⟨.cont (out, next), ?_, ?_⟩
        · rw [ite_eq_left le]
          change (alloc.vec.Vec.push xs EmptyItem >>= _) = _
          rw [push, bind_ok, inc, bind_ok]
        refine ⟨⟨by simp [out, next, count], by dsimp [next]; omega, fits, ?_⟩, by dsimp [next]; omega⟩
        change xs.val ++ [EmptyItem] = items.val ++ List.replicate (cur.val + 1 - start) EmptyItem
        rw [show cur.val + 1 - start = (cur.val - start) + 1 by omega,
          List.replicate_succ', ← List.append_assoc, ← form]
      · have stop : need ≤ cur.val := Nat.succ_le_of_lt (Nat.lt_of_not_ge le)
        have endEq : endAt = cur.val := Nat.le_antisymm (Nat.max_le.mpr ⟨begin, stop⟩) last
        refine ⟨.done xs, ite_eq_right le, ?_⟩
        change xs.val = items.val ++ List.replicate (need - start) EmptyItem
        rw [form, ← endEq]
        by_cases less : need ≤ start
        · simp [endAt, Nat.max_eq_left less, Nat.sub_eq_zero_of_le less]
        · simp [endAt, Nat.max_eq_right (by omega : start ≤ need)])
    (items, items.len) (by simp [start, endAt, need, Nat.le_max_left])
    (by
      simp only [LoopBound.steps, items.len_val]
      change endAt - start < _
      have fits : endAt ≤ UScalarTy.Usize.size := Nat.le_of_lt maxRoom
      omega)
  obtain ⟨out, run, form⟩ := total walk trivial
  have call : request.ensure_item items i = .ok (true, out) := by
    unfold request.ensure_item request.ensure_item_loop
    change (loop (fun (s : alloc.vec.Vec request.Item × Std.Usize) =>
      request.ensure_item_loop.body i s.1 s.2) (items, items.len) >>= _) = _
    rw [run, bind_ok]
  refine of_total ⟨_, call, rfl, form⟩ ?_
  rintro ⟨_, a⟩ ⟨_, b⟩ ⟨rfl, ha⟩ ⟨rfl, hb⟩
  exact congrArg (true, ·) (Slice.val_inj (ha.trans hb.symm))

theorem Reserved.inside {xs i out} (h : Reserved xs i out) : i.val < out.2.val.length := by
  rw [h.2, List.length_append, List.length_replicate]
  omega

def Appended (perItem : Bool) (i : Std.Usize) (c : request.Check)
    (op : List request.Check) (xs : List request.Item) (out : alloc.vec.Vec request.Check × alloc.vec.Vec request.Item) : Prop :=
  if perItem then
    ∃ padded it, Reserved xs i (true, padded) ∧ padded.val[i.val]? = some it ∧
      out.1.val = op ∧
      ∃ checks, checks.val = it.checks.val ++ [c] ∧ out.2.val = padded.val.set i.val { it with checks }
  else out.1.val = op ++ [c] ∧ out.2.val = xs

theorem push_writer_check (w : descriptor.Writer) (i : Std.Usize) (c : request.Check)
    (op : alloc.vec.Vec request.Check) (xs : alloc.vec.Vec request.Item)
    (operationRoom : w.binding.per_item = false → op.val.length + 1 < UScalarTy.Usize.size)
    (slotRoom : w.binding.per_item = true → i.val + 1 < UScalarTy.Usize.size)
    (checksRoom : ∀ it, xs.val[i.val]? = some it → it.checks.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (request.push_writer_check w i c op xs) (Appended w.binding.per_item i c op.val xs.val) := by
  unfold request.push_writer_check Appended
  split
  · rename_i per
    obtain ⟨⟨flag, padded⟩, _, run, rfl, law⟩ := reserve xs i (slotRoom per)
    obtain ⟨rfl, shape⟩ := (law _).mpr rfl
    have inside := Reserved.inside (xs := xs.val) (i := i) (out := (true, padded)) ⟨rfl, shape⟩
    let it := padded.val[i.val]
    have atI : padded.val[i.val]? = some it := List.getElem?_eq_getElem inside
    have fit : it.checks.val.length + 1 < UScalarTy.Usize.size := by
      by_cases here : i.val < xs.val.length
      · have eq := atI
        rw [shape, List.getElem?_append_left here] at eq
        exact checksRoom it eq
      · have eq := atI
        rw [shape, List.getElem?_append_right (by omega), List.getElem?_replicate,
          ite_eq_left (by omega : i.val - xs.val.length < i.val + 1 - xs.val.length)] at eq
        rw [← Option.some.inj eq]
        decide
    obtain ⟨⟨original, put⟩, index, whereAt, update⟩ := total (vec_index_mut_spec padded i) inside
    have same : original = it := Option.some.inj (whereAt.symm.trans atI)
    subst original
    obtain ⟨checks, write, hchecks⟩ := total (push_spec it.checks c) fit
    simp only [run, bind_ok, index, write]
    refine (ret rfl).same fun out => ?_
    constructor
    · rintro ⟨ready, old, ⟨_, hp⟩, hi, done, new, hn, result⟩
      cases Slice.val_inj (hp.trans shape.symm)
      cases hi.symm.trans atI
      cases Slice.val_inj (hn.trans hchecks.symm)
      exact Prod.ext (Slice.val_inj done) (Slice.val_inj (result.trans (update _).symm))
    · rintro rfl
      exact ⟨padded, it, ⟨rfl, shape⟩, atI, rfl, checks, hchecks, update _⟩
  · rename_i whole
    obtain ⟨out, append, shape⟩ := total (push_spec op c) (operationRoom (Bool.eq_false_iff.mpr whole))
    rw [append, bind_ok]
    exact (ret rfl).same fun ans =>
      ⟨fun h => Prod.ext (Slice.val_inj (h.1.trans shape.symm)) (Slice.val_inj h.2),
        fun h => h.symm ▸ ⟨shape, rfl⟩⟩

#print axioms reserve
#print axioms push_writer_check

end AuthzProof.Binder
