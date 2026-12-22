module
public import AuthzProof.RequestPaths
public import AuthzProof.RequestSegments

/-! A binding path reaches all rows containing its last field, in request
    order. A decoded tree keeps each intermediate list within the row bound. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Triple RequestPaths

inductive Walk (m : request.Message) : List Str → List Std.Usize → List Std.Usize → Prop
  | done : Walk m [] rows rows
  | next : Walk m rest (rows.flatMap (visit m segment.bytes.val rest.isEmpty)) out →
      Walk m (segment :: rest) rows out

theorem Walk.unique {m : request.Message} {path rows a b} (h : Walk m path rows a) (j : Walk m path rows b) : a = b := by
  induction h with
  | done => cases j; rfl
  | next _ ih => cases j with | next tail => exact ih tail

theorem walk_exact (m : request.Message) (start : Std.Usize) (path : Slice Str)
    (tree : Tree m) (inside : start.val < m.rows.val.length)
    (room : m.rows.val.length + 1 < UScalarTy.Usize.size) :
    ⦃⌜True⌝⦄ request.path_rows_inclusive m start path
      ⦃⇓ out => ⌜Walk m path.val [start] out.val ∧ Rows m out.val⌝⦄ := by
  have pathBound := path.bound
  have walk (first : alloc.vec.Vec Std.Usize) (one : first.val = [start]) := loop_total
    (body := fun (s : alloc.vec.Vec Std.Usize × Std.Usize) => request.path_rows_inclusive_loop.body m path s.1 s.2)
    (fun s => s.2.val ≤ path.val.length ∧ Rows m s.1.val ∧
      ∀ out, Walk m path.val [start] out ↔ Walk m (path.val.drop s.2.val) s.1.val out)
    (fun s => path.val.length - s.2.val)
    (fun out => Walk m path.val [start] out.val ∧ Rows m out.val)
    (by
      rintro ⟨cur, i⟩ ⟨le, rows, inv⟩
      dsimp only at le rows inv ⊢
      unfold request.path_rows_inclusive_loop.body
      mvcgen
      all_goals try exact trivial
      · have lt : i.val < path.val.length := by simpa using (show i.val < path.len.val from ‹i < _›)
        omega
      · have lt : i.val < path.val.length := by simpa using (show i.val < path.len.val from ‹i < _›)
        exact lt
      · rename_i lt next _ _ inc segment atSegment out spec
        change out.val = cur.val.flatMap (visit m segment.bytes.val (decide (next = path.len))) ∧ Rows m out.val at spec
        have lt : i.val < path.val.length := by simpa using (show i.val < path.len.val from lt)
        have suffix : path.val.drop i.val = segment :: path.val.drop (i.val + 1) := by
          rw [List.drop_eq_getElem_cons lt, (List.getElem?_eq_some_iff.mp atSegment).2]
        have last : decide (next = path.len) = (path.val.drop (i.val + 1)).isEmpty := by
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_eq, List.isEmpty_iff, List.drop_eq_nil_iff]
          constructor
          · intro h
            have eq := congrArg UScalar.val h
            rw [path.len_val] at eq
            omega
          · intro h
            apply UScalar.val_inj
            rw [path.len_val]
            omega
        refine ⟨⟨by omega, spec.2, fun final => ?_⟩, by omega⟩
        rw [inv final, suffix, inc, spec.1, last]
        constructor
        · intro h
          cases h with | next tail => exact tail
        · exact Walk.next
      · have stop : ¬ i.val < path.val.length := by
          simpa using (show ¬ i.val < path.len.val from ‹¬ i < _›)
        refine ⟨(inv _).mpr ?_, rows⟩
        rw [List.drop_eq_nil_of_le (by omega)]
        exact .done)
    (first, ⟨0, by decide⟩) ⟨Nat.zero_le _, one ▸ Rows.one inside, by simp [one]⟩
    (by simp only [LoopBound.steps]; omega)
  unfold request.path_rows_inclusive request.path_rows_inclusive_loop
  mvcgen [walk]
  simp

#print axioms walk_exact

end AuthzProof.Binder
