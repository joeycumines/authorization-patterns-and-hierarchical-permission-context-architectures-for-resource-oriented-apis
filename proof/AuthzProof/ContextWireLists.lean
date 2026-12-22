module
public import AuthzProof.ContextWireAnchor

/-! Repeated embedded protobuf messages, preserving occurrence order and
    refusing at the first element that would fail on its own. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

inductive ListReads (read : α → Answer β → Prop) : List α → Answer (List β) → Prop
  | empty : ListReads read [] (.Ok [])
  | readOne (head : read a (.Ok b)) (tail : ListReads read as (.Ok bs)) :
      ListReads read (a :: as) (.Ok (b :: bs))
  | stop (head : read a (.Err err)) : ListReads read (a :: as) (.Err err)
  | badTail (head : read a (.Ok b)) (tail : ListReads read as (.Err err)) :
      ListReads read (a :: as) (.Err err)

theorem ListReads.unique {read : α → Answer β → Prop}
    (single : ∀ x {a b}, read x a → read x b → a = b)
    {items a b} (h : ListReads read items a) (g : ListReads read items b) : a = b := by
  induction h generalizing b with
  | empty => cases g; rfl
  | readOne head _ ih =>
    cases g with
    | readOne second tail => cases single _ head second; cases ih tail; rfl
    | stop bad => cases single _ head bad
    | badTail _ bad => cases ih bad
  | stop head =>
    cases g with
    | stop bad => exact congrArg core.result.Result.Err (core.result.Result.Err.inj (single _ head bad))
    | readOne first _ | badTail first _ => cases single _ head first
  | badTail head _ ih =>
    cases g with
    | stop bad => cases single _ head bad
    | readOne _ tail => cases ih tail
    | badTail _ bad => exact ih bad

def ListAnswer (read : α → Answer β → Prop) (items : List α) (initial : List β) : Answer (Vec β) → Prop
  | .Ok all => ∃ tail, ListReads read items (.Ok tail) ∧ all.val = initial ++ tail
  | .Err err => ListReads read items (.Err err)

theorem ListAnswer.unique {read : α → Answer β → Prop}
    (single : ∀ x {a b}, read x a → read x b → a = b)
    {items initial a b} (h : ListAnswer read items initial a) (g : ListAnswer read items initial b) : a = b := by
  cases a <;> cases b
  · obtain ⟨xs, readA, xsEq⟩ := h
    obtain ⟨ys, readB, ysEq⟩ := g
    have eq := core.result.Result.Ok.inj (readA.unique single readB)
    exact congrArg core.result.Result.Ok (Slice.val_inj (xsEq.trans (eq ▸ ysEq).symm))
  · obtain ⟨_, readA, _⟩ := h; cases readA.unique single g
  · obtain ⟨_, readB, _⟩ := g; cases readB.unique single h
  · exact congrArg core.result.Result.Err (core.result.Result.Err.inj (ListReads.unique single h g))

private theorem appended_list {read : α → Answer β → Prop} {x : α} {xs : List α} {v : β}
    (head : read x (.Ok v)) {before : List β} {answer : Answer (Vec β)}
    (found : ListAnswer read xs (before ++ [v]) answer) :
    ListAnswer read (x :: xs) before answer := by
  cases answer with
  | Err => exact .badTail head found
  | Ok out =>
    obtain ⟨tail, reading, values⟩ := found
    exact ⟨v :: tail, .readOne head reading, by simpa [List.append_assoc] using values⟩

def AnchorsRead (raw : List (Vec Std.U8)) :=
  ListAnswer (fun v => AnchorReads v.val) raw []

private abbrev one : Std.Usize := ⟨1, by decide⟩

private theorem anchor_list_runs (raw : ByteVectors) (i : Std.Usize) (out : Names)
    (inside : i.val ≤ raw.val.length) (fits : out.val.length ≤ i.val) :
    ∃ steps r, steps ≤ raw.val.length - i.val + 1 ∧
      Runs (fun (acc, k) => context.codec.decode_anchors_list_loop.body raw acc k)
        (out, i) steps (.ok r) ∧ ListAnswer (fun v : Vec Std.U8 => AnchorReads v.val) (raw.val.drop i.val) out.val r := by
  have bound := raw.bound
  by_cases more : i.val < raw.val.length
  · let rawAnchor := raw.val[i.val]
    obtain ⟨w, found, spec⟩ := total (anchor_spec rawAnchor) trivial
    have idx := Slice.index_usize_of_lt raw i more
    have suffix : raw.val.drop i.val = rawAnchor :: raw.val.drop (i.val + 1) := List.drop_eq_getElem_cons more
    cases w with
    | Err err =>
      refine ⟨1, .Err err, by omega, .done ?_, ?_⟩
      · simp [context.codec.decode_anchors_list_loop.body, show i < Slice.len raw by change i.val < (Slice.len raw).val; simpa using more,
          idx, found, rawAnchor, Vec.deref, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        rfl
      · rw [suffix]; exact .stop spec
    | Ok anchor =>
      have room : i.val + 1 < UScalarTy.Usize.size := by omega
      let next : Std.Usize := ⟨i.val + 1, room⟩
      let extended : Names := ⟨out.val ++ [anchor], by simp; omega⟩
      have pushed : alloc.vec.Vec.push out anchor = .ok extended :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      obtain ⟨steps, r, count, run, meaning⟩ := anchor_list_runs raw next extended
        (by dsimp [next]; omega) (by simp [extended, next]; omega)
      refine ⟨steps + 1, r, by dsimp [next] at count; omega, .cont ?_ run, ?_⟩
      · simp [context.codec.decode_anchors_list_loop.body, show i < Slice.len raw by change i.val < (Slice.len raw).val; simpa using more,
          idx, found, rawAnchor, Vec.deref, core.result.Result.Insts.CoreOpsTry.branch,
          pushed, UScalar.add_of_lt i one room, next]
      · rw [suffix]
        exact appended_list (read := fun v : Vec Std.U8 => AnchorReads v.val) (x := rawAnchor) (before := out.val) spec meaning
  · refine ⟨1, .Ok out, by omega, .done ?_, ?_⟩
    · simp [context.codec.decode_anchors_list_loop.body, show ¬ i < Slice.len raw by change ¬ i.val < (Slice.len raw).val; simpa using more]
    · rw [List.drop_eq_nil_iff.mpr (by omega)]
      exact ⟨[], .empty, by simp⟩
termination_by raw.val.length - i.val
decreasing_by omega

@[spec] theorem anchors_spec (raw : ByteVectors) :
    ⦃⌜True⌝⦄ context.codec.decode_anchors_list raw
    ⦃⇓ r => ⌜AnchorsRead raw.val r⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨steps, r, count, run, meaning⟩ := anchor_list_runs raw ⟨0, by decide⟩ (Vec.new _)
    (by simp) (by simp)
  refine ⟨r, ?_, meaning⟩
  apply run.iterate_eq
  have := raw.bound
  simp only [LoopBound.steps] at *
  grind

theorem anchors_exact (raw : ByteVectors) (r : Answer Names) :
    context.codec.decode_anchors_list raw = .ok r ↔ AnchorsRead raw.val r := by
  obtain ⟨r', eq, spec⟩ := total (anchors_spec raw) trivial
  rw [eq, Result.ok.injEq]
  refine ⟨fun h => h ▸ spec, ?_⟩
  intro other
  exact ListAnswer.unique (read := fun v : Vec Std.U8 => AnchorReads v.val)
    (fun _ {_ _} => AnchorReads.unique) spec other

end AuthzProof.ContextWire
