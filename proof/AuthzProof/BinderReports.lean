module
public import AuthzProof.FlowState
public import AuthzProof.Triple

/-! §4.3. An indirect upsert reports the method's primary key for every
    check. That changes denial provenance without changing what is checked. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Gives Triple

def Indirect (xs : List request.Check) : Prop :=
  ∃ c ∈ xs, c.indirect = true

def Reported (method : descriptor.Method) (xs ys : List request.Check) : Prop :=
  Pick (Indirect xs)
    (fun out => ∃ key, Enforcement.Primary method key ∧
      out = xs.map fun c => { c with reported := key })
    (· = xs) ys

theorem any_indirect (checks : Slice request.Check) :
    Gives Eq (request.any_indirect checks) (fun b => b = true ↔ Indirect checks.val) := by
  let body := request.any_indirect_loop.body
  have stop : body ⟨[]⟩ = .ok (.done false) := rfl
  have step (x : request.Check) (xs : List request.Check) :
      (x.indirect = true ∧ body ⟨x :: xs⟩ = .ok (.done true)) ∨
      (x.indirect ≠ true ∧ body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) := by
    unfold body request.any_indirect_loop.body
    rw [core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    by_cases h : x.indirect = true
    · exact .inl ⟨h, by simp only [h, ite_true]⟩
    · exact .inr ⟨h, by simp only [ite_eq_right h]⟩
  obtain ⟨b, run, spec⟩ := Scan.any body (fun x => x.indirect = true) stop step checks.val
  refine ⟨b, b, run, rfl, fun b' => ?_⟩
  constructor
  · intro h
    exact Bool.eq_iff_iff.mpr (h.trans spec.symm)
  · intro eq
    exact eq.symm ▸ spec

def Keyed (key : Str) (xs : List request.Check) (out : alloc.vec.Vec request.Check) : Prop :=
  out.val = xs.map fun c => { c with reported := key }

private theorem key_loop (checks : alloc.vec.Vec request.Check) (key : Str) :
    Gives Eq (request.report_update_loop checks key ⟨0, by decide⟩) (Keyed key checks.val) := by
  have bound := checks.bound
  have walk := loop_total
    (body := fun (s : alloc.vec.Vec request.Check × Std.Usize) => request.report_update_loop.body key s.1 s.2)
    (fun s => s.1.val.length = checks.val.length ∧ s.2.val ≤ checks.val.length ∧
      ∀ k : Nat, s.1.val[k]? =
        if k < s.2.val then checks.val[k]?.map (fun c => { c with reported := key }) else checks.val[k]?)
    (fun s => checks.val.length - s.2.val)
    (Keyed key checks.val)
    (by
      rintro ⟨cur, i⟩ ⟨len, le, inv⟩
      dsimp only at len le inv ⊢
      unfold request.report_update_loop.body
      mvcgen
      · simpa using (show i.val < cur.len.val from ‹i < _›)
      · have lt : i.val < cur.val.length := by simpa using (show i.val < cur.len.val from ‹i < _›)
        omega
      · rename _ ∧ ∀ _, _ => edit
        rename UScalar.val _ = i.val + 1 => next
        obtain ⟨at_i, edit⟩ := edit
        have lt := (List.getElem?_eq_some_iff.mp at_i).1
        have here := inv i.val
        rw [at_i, ite_eq_right (Nat.lt_irrefl _)] at here
        refine ⟨⟨by rw [edit, List.length_set, len], by omega, fun k => ?_⟩, by omega⟩
        rw [edit, List.getElem?_set, next]
        by_cases e : i.val = k
        · subst k
          simp [lt, ← here]
        · rw [ite_eq_right e, inv k]
          by_cases earlier : k < i.val
          · rw [ite_eq_left earlier, ite_eq_left (show k < i.val + 1 by omega)]
          · rw [ite_eq_right earlier, ite_eq_right (show ¬ k < i.val + 1 by omega)]
      · have ge : ¬ i.val < cur.val.length := by simpa using (show ¬ i.val < cur.len.val from ‹¬ i < _›)
        refine List.ext_getElem? fun k => ?_
        rw [inv k, List.getElem?_map]
        split
        · rfl
        · rw [List.getElem?_eq_none (by omega)]; rfl)
    (checks, ⟨0, by decide⟩) ⟨rfl, Nat.zero_le _, by simp⟩
    (by simp only [LoopBound.steps]; omega)
  exact of_total (total walk trivial)
    (fun _ _ h k => Slice.val_inj (h.trans k.symm))

theorem report_update (method : descriptor.Method) (checks : alloc.vec.Vec request.Check) :
    Gives (fun (out : alloc.vec.Vec request.Check) (xs : List request.Check) => out.val = xs)
      (request.report_update method checks) (Reported method checks.val) := by
  obtain ⟨hit, _, scanned, rfl, only⟩ := any_indirect checks.deref
  have indirect := (only _).mpr rfl
  unfold request.report_update Reported
  refine known scanned (pick_iff indirect (fun _ => ?_) fun _ => ret rfl)
  refine SchemaRules.bind_fact (Enforcement.primary method) (fun key _ => ?_)
  obtain ⟨out, _, eq, rfl, spec⟩ := key_loop checks key
  have outEq := (spec out).mpr rfl
  exact ⟨out, out.val, eq, rfl, fun ys => ⟨fun h => h.trans outEq.symm, fun h => h.trans outEq⟩⟩

theorem reported_check_input {c : descriptor.Catalog} (live : Resident c)
    {m : descriptor.Method} (mem : m ∈ c.methods.val) {xs ys : List request.Check}
    (reported : Reported m xs ys) (before : ∀ x ∈ xs, Enforcement.CheckInput x) :
    ∀ y ∈ ys, Enforcement.CheckInput y := by
  rcases reported with ⟨_, key, primary, rfl⟩ | ⟨_, rfl⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨(before x hx).text, (before x hx).bytes, Enforcement.primary_live live mem primary,
      (before x hx).name, (before x hx).wild, (before x hx).absent, (before x hx).gone⟩
  · exact before

#print axioms report_update
#print axioms reported_check_input

end AuthzProof.Binder
