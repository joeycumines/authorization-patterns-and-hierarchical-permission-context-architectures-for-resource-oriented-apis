module
public import AuthzProof.CatalogSize
public import AuthzProof.Symbol

/-!
# Interpreted descriptor relations and exactness laws

This module states independent relational laws for the generated descriptor
interpretation pipeline.  Every law is about the unedited Rust-derived
definitions in `Generated.lean`; the relations below are specification-level
semantics, not Lean reimplementations of the algorithms.

Capacity premises are explicit.  The bounded translation models a live Rust
`Vec` by a list whose length is below `UScalarTy.Usize.size`; allocation
success and the real Rust layout/allocator limit remain host/runtime
obligations documented in `proof/README.md`.
-/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.CatalogInterpret

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

-- ---------------------------------------------------------------------------
-- Small generated search loops: `contains`, `find_resource`.

theorem contains_exact (names : Slice name.Text) (target : name.Text) :
    ∃ b, descriptor.register.contains names target = .ok b ∧
      (b = true ↔ target ∈ names.val) := by
  have runs : ∀ (xs : List name.Text),
      ∃ n b, n ≤ xs.length + 1 ∧
        Runs (fun it => descriptor.register.contains_loop.body target it) ⟨xs⟩ n (.ok b) ∧
        (b = true ↔ target ∈ xs) := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨1, false, by simp, ?_, by simp⟩
        apply Runs.done
        simp [descriptor.register.contains_loop.body, IteratorSliceIter.next_nil]
    | cons x xs ih =>
        by_cases eq : x = target
        · refine ⟨1, true, by simp, ?_, by simp [eq]⟩
          apply Runs.done
          have heq : name.Text.Insts.CoreCmpPartialEqText.eq x target = .ok true := by
            rw [AuthzProof.textEquality]
            simp [eq]
          simp [descriptor.register.contains_loop.body, IteratorSliceIter.next_cons, heq]
        · obtain ⟨n, b, bound, run, spec⟩ := ih
          have neqSymm : target ≠ x := Ne.symm eq
          have memEq : (target ∈ x :: xs) ↔ target ∈ xs := by simp [neqSymm]
          refine ⟨n + 1, b, by simpa using Nat.succ_le_succ bound, ?_, by simpa [memEq] using spec⟩
          apply Runs.cont (x' := ⟨xs⟩)
          · have neq : name.Text.Insts.CoreCmpPartialEqText.eq x target = .ok false := by
              rw [AuthzProof.textEquality]
              simp [eq]
            simp [descriptor.register.contains_loop.body, IteratorSliceIter.next_cons, neq]
          · exact run
  obtain ⟨n, b, bound, run, spec⟩ := runs names.val
  refine ⟨b, ?_, spec⟩
  unfold descriptor.register.contains
  have hiter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter names =
      .ok ⟨names.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

theorem contains_total (names : Slice name.Text) (target : name.Text) :
    ∃ b, descriptor.register.contains names target = .ok b := by
  obtain ⟨b, eq, _⟩ := contains_exact names target
  exact ⟨b, eq⟩

/-- `out` is the first element satisfying `p` (or `none` if there is none). -/
def FirstMatch {α : Type} (p : α → Prop) : List α → Option α → Prop
  | [], none => True
  | [], some _ => False
  | x :: xs, none => ¬ p x ∧ FirstMatch p xs none
  | x :: xs, some y => (p x ∧ y = x) ∨ (¬ p x ∧ FirstMatch p xs (some y))

theorem find_resource_exact (resources : Slice descriptor.Resource) (target : name.Text) :
    ∃ out, descriptor.register.find_resource resources target = .ok out ∧
      FirstMatch (fun r : descriptor.Resource => r.resource_type = target) resources.val out := by
  have runs : ∀ (xs : List descriptor.Resource),
      ∃ n out, n ≤ xs.length + 1 ∧
        Runs (fun it => descriptor.register.find_resource_loop.body target it) ⟨xs⟩ n (.ok out) ∧
        FirstMatch (fun r : descriptor.Resource => r.resource_type = target) xs out := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨1, none, by simp, ?_, trivial⟩
        apply Runs.done
        simp [descriptor.register.find_resource_loop.body, IteratorSliceIter.next_nil]
    | cons r rs ih =>
        by_cases eqv : r.resource_type = target
        · refine ⟨1, some r, by simp, ?_, Or.inl ⟨eqv, rfl⟩⟩
          apply Runs.done
          have heq : name.Text.Insts.CoreCmpPartialEqText.eq r.resource_type target = .ok true := by
            rw [AuthzProof.textEquality]
            simp [eqv]
          simp [descriptor.register.find_resource_loop.body, IteratorSliceIter.next_cons, heq]
        · obtain ⟨n, out, bound, run, spec⟩ := ih
          refine ⟨n + 1, out, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
          · apply Runs.cont (x' := ⟨rs⟩)
            · have heq : name.Text.Insts.CoreCmpPartialEqText.eq r.resource_type target = .ok false := by
                rw [AuthzProof.textEquality]
                simp [eqv]
              simp [descriptor.register.find_resource_loop.body, IteratorSliceIter.next_cons, heq]
            · exact run
          · cases out with
            | none => exact ⟨eqv, spec⟩
            | some y => exact Or.inr ⟨eqv, spec⟩
  obtain ⟨n, out, bound, run, spec⟩ := runs resources.val
  refine ⟨out, ?_, spec⟩
  unfold descriptor.register.find_resource
  have hiter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter resources =
      .ok ⟨resources.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

private theorem firstMatch_unique {α : Type} {p : α → Prop} {xs : List α}
    {out1 out2 : Option α} (h1 : FirstMatch p xs out1) (h2 : FirstMatch p xs out2) :
    out1 = out2 := by
  induction xs generalizing out1 out2 with
  | nil =>
      cases out1 <;> cases out2 <;> simp [FirstMatch] at h1 h2 ⊢
  | cons x xs ih =>
      cases out1 with
      | none =>
          unfold FirstMatch at h1
          cases out2 with
          | none => rfl
          | some y =>
              unfold FirstMatch at h2
              rcases h2 with ⟨hp, _⟩ | ⟨_, rest2⟩
              · exact absurd hp h1.1
              · have hEq := ih h1.2 rest2
                cases hEq
      | some y1 =>
          unfold FirstMatch at h1
          cases out2 with
          | none =>
              unfold FirstMatch at h2
              rcases h1 with ⟨hp, _⟩ | ⟨_, rest1⟩
              · exact absurd hp h2.1
              · have hEq := ih rest1 h2.2
                cases hEq
          | some y2 =>
              unfold FirstMatch at h2
              rcases h1 with ⟨hp1, rfl⟩ | ⟨hnp1, rest1⟩
              · rcases h2 with ⟨hp2, rfl⟩ | ⟨hnp2, _⟩
                · rfl
                · exact absurd hp1 hnp2
              · rcases h2 with ⟨hp2, _⟩ | ⟨hnp2, rest2⟩
                · exact absurd hp2 hnp1
                · exact ih rest1 rest2

private theorem firstMatch_none_iff {α : Type} (p : α → Prop) (xs : List α) :
    FirstMatch p xs none ↔ ∀ x ∈ xs, ¬ p x := by
  induction xs with
  | nil => simp [FirstMatch]
  | cons x xs ih =>
      unfold FirstMatch
      rw [ih]
      constructor
      · intro h y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact h.1
        · exact h.2 y hmem
      · intro h
        exact ⟨h x (List.mem_cons_self), fun y hy => h y (List.mem_cons_of_mem x hy)⟩

theorem find_resource_none_iff (resources : Slice descriptor.Resource) (target : name.Text) :
    descriptor.register.find_resource resources target = .ok none ↔
      ∀ r ∈ resources.val, r.resource_type ≠ target := by
  obtain ⟨out, eq, spec⟩ := find_resource_exact resources target
  rw [eq, Result.ok.injEq]
  constructor
  · intro h; subst h; exact (firstMatch_none_iff _ _).mp spec
  · intro hno
    have hnone : FirstMatch (fun r : descriptor.Resource => r.resource_type = target)
        resources.val none := (firstMatch_none_iff _ _).mpr hno
    exact firstMatch_unique spec hnone


-- ---------------------------------------------------------------------------
-- `option_text_matches`: optional text equality.

theorem option_text_matches_exact (value : Option name.Text) (target : name.Text) :
    ∃ b, descriptor.register.option_text_matches value target = .ok b ∧
      (match value with
       | none => b = false
       | some found => b = decide (found = target)) := by
  cases value with
  | none => exact ⟨false, rfl, rfl⟩
  | some found =>
      refine ⟨decide (found = target), ?_, rfl⟩
      simp only [descriptor.register.option_text_matches]
      exact AuthzProof.textEquality found target

-- ---------------------------------------------------------------------------
-- `service_index`: first matching service name in a schema.

theorem service_index_exact (schema : descriptor.schema.Schema) (target : name.Text) :
    ∃ out, descriptor.register.service_index schema target = .ok out ∧
      (match out with
       | none => ∀ s ∈ schema.services.val, s.name ≠ target
       | some k => ∃ (hk : k.val < schema.services.val.length),
           (schema.services.val[k.val]'hk).name = target ∧
           ∀ (j : Nat) (_hj : j < k.val),
             ∀ (hlen : j < schema.services.val.length),
               (schema.services.val[j]'hlen).name ≠ target) := by
  let len := schema.services.val.length
  have loopSpec : ∀ (n : Nat) (i : Std.Usize), i.val ≤ len → len - i.val = n →
      ∃ steps out, steps ≤ n + 1 ∧
        Runs (fun j => descriptor.register.service_index_loop.body schema target j) i steps
          (.ok out) ∧
        (match out with
         | none => ∀ j (hj : j < len), i.val ≤ j →
             (schema.services.val[j]'hj).name ≠ target
         | some k => ∃ (hk : k.val < len),
             i.val ≤ k.val ∧ (schema.services.val[k.val]'hk).name = target ∧
             ∀ (j : Nat) (hj : j < len), i.val ≤ j → j < k.val →
               (schema.services.val[j]'hj).name ≠ target) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi hrem
      by_cases hlt : i.val < len
      · have hnextBound : i.val + (⟨1, by decide⟩ : Std.Usize).val < UScalarTy.Usize.size := by
          change i.val + 1 < UScalarTy.Usize.size
          have := schema.services.bound
          omega
        let next : Std.Usize := ⟨i.val + 1, hnextBound⟩
        have hnextVal : next.val = i.val + 1 := rfl
        have hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := by
          simpa [next] using UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextBound
        have hltVec : i < alloc.vec.Vec.len schema.services := by
          change i.val < schema.services.val.length
          exact hlt
        have hidx : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Service)
            schema.services i = Result.ok (schema.services.val[i.val]'hlt) := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice] using
            Slice.index_usize_of_lt schema.services i hlt
        by_cases same : (schema.services.val[i.val]'hlt).name = target
        · have heq : name.Text.Insts.CoreCmpPartialEqText.eq (schema.services.val[i.val]'hlt).name target = .ok true := by
            rw [AuthzProof.textEquality]
            simp [same]
          refine ⟨1, some i, by omega, ?_, ?_⟩
          · apply Runs.done
            unfold descriptor.register.service_index_loop.body
            simp [hltVec, hidx, heq]
          · refine ⟨hlt, Nat.le_refl _, same, ?_⟩
            intro j hj hge hltj
            omega
        · have heq : name.Text.Insts.CoreCmpPartialEqText.eq (schema.services.val[i.val]'hlt).name target = .ok false := by
            rw [AuthzProof.textEquality]
            simp [same]
          have hremNext : len - next.val = n - 1 := by
            rw [hnextVal]
            omega
          have hnextLe : next.val ≤ len := by rw [hnextVal]; omega
          obtain ⟨steps, out, bound, run, spec⟩ :=
            ih (n - 1) (by omega) next hnextLe hremNext
          have hstep : descriptor.register.service_index_loop.body schema target i =
              .ok (.cont next) := by
            unfold descriptor.register.service_index_loop.body
            simp [hltVec, hidx, heq, hinc]
          refine ⟨steps + 1, out, by omega, ?_, ?_⟩
          · apply Runs.cont (x' := next) hstep run
          · cases out with
            | none =>
              intro j hj hge
              by_cases hji : j = i.val
              · subst hji
                exact same
              · exact spec j hj (by omega)
            | some k =>
              obtain ⟨hk, hge, hkName, hbefore⟩ := spec
              refine ⟨hk, by omega, hkName, ?_⟩
              intro j hj hgej hltj
              by_cases hji : j = i.val
              · subst hji
                exact same
              · exact hbefore j hj (by omega) hltj
      · have hnot : ¬ i < alloc.vec.Vec.len schema.services := by
          change ¬ i.val < schema.services.val.length
          omega
        have hdone : descriptor.register.service_index_loop.body schema target i =
            .ok (.done none) := by
          unfold descriptor.register.service_index_loop.body
          simp [hnot]
        refine ⟨1, none, by omega, ?_, ?_⟩
        · apply Runs.done hdone
        · intro j hj hge
          have : j < i.val := by omega
          omega
  obtain ⟨steps, out, bound, run, spec⟩ :=
    loopSpec len (⟨0, by decide⟩ : Std.Usize) (by simp) (by simp [len])
  refine ⟨out, ?_, ?_⟩
  · unfold descriptor.register.service_index
    unfold descriptor.register.service_index_loop
    have hb : steps ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      change steps ≤ UScalarTy.Usize.size - 0
      have := schema.services.bound
      omega
    exact run.iterate_eq hb
  · cases out with
    | none =>
      intro s hs
      obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hs
      exact spec j hjlt (by simp)
    | some k =>
      obtain ⟨hk, hge, hkName, hbefore⟩ := spec
      refine ⟨hk, hkName, ?_⟩
      intro j hj hlen
      exact hbefore j hlen (by simp) hj

theorem service_index_total (schema : descriptor.schema.Schema) (target : name.Text) :
    ∃ out, descriptor.register.service_index schema target = .ok out := by
  obtain ⟨out, eq, _⟩ := service_index_exact schema target
  exact ⟨out, eq⟩

-- ---------------------------------------------------------------------------
-- Schema name lookups (`Schema.file/message/service/enumeration`, contains).

theorem schema_contains_exact (names : Slice name.Text) (target : name.Text) :
    ∃ b, descriptor.schema.contains names target = .ok b ∧
      (b = true ↔ target ∈ names.val) := by
  have runs : ∀ (xs : List name.Text),
      ∃ n b, n ≤ xs.length + 1 ∧
        Runs (fun it => descriptor.schema.contains_loop.body target it) ⟨xs⟩ n (.ok b) ∧
        (b = true ↔ target ∈ xs) := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨1, false, by simp, ?_, by simp⟩
        apply Runs.done
        simp [descriptor.schema.contains_loop.body, IteratorSliceIter.next_nil]
    | cons x xs ih =>
        by_cases eq : x = target
        · refine ⟨1, true, by simp, ?_, by simp [eq]⟩
          apply Runs.done
          have heq : name.Text.Insts.CoreCmpPartialEqText.eq x target = .ok true := by
            rw [AuthzProof.textEquality]
            simp [eq]
          simp [descriptor.schema.contains_loop.body, IteratorSliceIter.next_cons, heq]
        · obtain ⟨n, b, bound, run, spec⟩ := ih
          have neqSymm : target ≠ x := Ne.symm eq
          have memEq : (target ∈ x :: xs) ↔ target ∈ xs := by simp [neqSymm]
          refine ⟨n + 1, b, by simpa using Nat.succ_le_succ bound, ?_, by simpa [memEq] using spec⟩
          apply Runs.cont (x' := ⟨xs⟩)
          · have neq : name.Text.Insts.CoreCmpPartialEqText.eq x target = .ok false := by
              rw [AuthzProof.textEquality]
              simp [eq]
            simp [descriptor.schema.contains_loop.body, IteratorSliceIter.next_cons, neq]
          · exact run
  obtain ⟨n, b, bound, run, spec⟩ := runs names.val
  refine ⟨b, ?_, spec⟩
  unfold descriptor.schema.contains
  have hiter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter names =
      .ok ⟨names.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

theorem schema_contains_total (names : Slice name.Text) (target : name.Text) :
    ∃ b, descriptor.schema.contains names target = .ok b := by
  obtain ⟨b, eq, _⟩ := schema_contains_exact names target
  exact ⟨b, eq⟩

-- File lookup.

theorem schema_file_exact (self : descriptor.schema.Schema) (target : name.Text) :
    ∃ out, descriptor.schema.Schema.file self target = .ok out ∧
      FirstMatch (fun f : descriptor.schema.File => f.name = target) self.files.val out := by
  have runs : ∀ (xs : List descriptor.schema.File),
      ∃ n out, n ≤ xs.length + 1 ∧
        Runs (fun it => descriptor.schema.Schema.file_loop.body target it) ⟨xs⟩ n (.ok out) ∧
        FirstMatch (fun f : descriptor.schema.File => f.name = target) xs out := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨1, none, by simp, ?_, trivial⟩
        apply Runs.done
        simp [descriptor.schema.Schema.file_loop.body, IteratorSliceIter.next_nil]
    | cons f fs ih =>
        by_cases same : f.name = target
        · have heq : name.Text.Insts.CoreCmpPartialEqText.eq f.name target = .ok true := by
            rw [AuthzProof.textEquality]
            simp [same]
          refine ⟨1, some f, by simp, ?_, Or.inl ⟨same, rfl⟩⟩
          apply Runs.done
          simp [descriptor.schema.Schema.file_loop.body, IteratorSliceIter.next_cons, heq]
        · have heq : name.Text.Insts.CoreCmpPartialEqText.eq f.name target = .ok false := by
            rw [AuthzProof.textEquality]
            simp [same]
          obtain ⟨n, out, bound, run, spec⟩ := ih
          refine ⟨n + 1, out, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
          · apply Runs.cont (x' := ⟨fs⟩)
            · simp [descriptor.schema.Schema.file_loop.body, IteratorSliceIter.next_cons, heq]
            · exact run
          · cases out with
            | none => exact ⟨same, spec⟩
            | some y => exact Or.inr ⟨same, spec⟩
  obtain ⟨n, out, bound, run, spec⟩ := runs self.files.val
  refine ⟨out, ?_, spec⟩
  unfold descriptor.schema.Schema.file
  have hiter : core.slice.Slice.iter (alloc.vec.Vec.deref self.files) =
      .ok ⟨self.files.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

-- Message lookup.

theorem schema_message_exact (self : descriptor.schema.Schema) (target : name.Text) :
    ∃ out, descriptor.schema.Schema.message self target = .ok out ∧
      FirstMatch (fun m : descriptor.schema.Message => m.name = target) self.messages.val out := by
  have runs : ∀ (xs : List descriptor.schema.Message),
      ∃ n out, n ≤ xs.length + 1 ∧
        Runs (fun it => descriptor.schema.Schema.message_loop.body target it) ⟨xs⟩ n (.ok out) ∧
        FirstMatch (fun m : descriptor.schema.Message => m.name = target) xs out := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨1, none, by simp, ?_, trivial⟩
        apply Runs.done
        simp [descriptor.schema.Schema.message_loop.body, IteratorSliceIter.next_nil]
    | cons m ms ih =>
        by_cases same : m.name = target
        · have heq : name.Text.Insts.CoreCmpPartialEqText.eq m.name target = .ok true := by
            rw [AuthzProof.textEquality]
            simp [same]
          refine ⟨1, some m, by simp, ?_, Or.inl ⟨same, rfl⟩⟩
          apply Runs.done
          simp [descriptor.schema.Schema.message_loop.body, IteratorSliceIter.next_cons, heq]
        · have heq : name.Text.Insts.CoreCmpPartialEqText.eq m.name target = .ok false := by
            rw [AuthzProof.textEquality]
            simp [same]
          obtain ⟨n, out, bound, run, spec⟩ := ih
          refine ⟨n + 1, out, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
          · apply Runs.cont (x' := ⟨ms⟩)
            · simp [descriptor.schema.Schema.message_loop.body, IteratorSliceIter.next_cons, heq]
            · exact run
          · cases out with
            | none => exact ⟨same, spec⟩
            | some y => exact Or.inr ⟨same, spec⟩
  obtain ⟨n, out, bound, run, spec⟩ := runs self.messages.val
  refine ⟨out, ?_, spec⟩
  unfold descriptor.schema.Schema.message
  have hiter : core.slice.Slice.iter (alloc.vec.Vec.deref self.messages) =
      .ok ⟨self.messages.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

-- Service lookup.

theorem schema_service_exact (self : descriptor.schema.Schema) (target : name.Text) :
    ∃ out, descriptor.schema.Schema.service self target = .ok out ∧
      FirstMatch (fun s : descriptor.schema.Service => s.name = target) self.services.val out := by
  have runs : ∀ (xs : List descriptor.schema.Service),
      ∃ n out, n ≤ xs.length + 1 ∧
        Runs (fun it => descriptor.schema.Schema.service_loop.body target it) ⟨xs⟩ n (.ok out) ∧
        FirstMatch (fun s : descriptor.schema.Service => s.name = target) xs out := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨1, none, by simp, ?_, trivial⟩
        apply Runs.done
        simp [descriptor.schema.Schema.service_loop.body, IteratorSliceIter.next_nil]
    | cons s ss ih =>
        by_cases same : s.name = target
        · have heq : name.Text.Insts.CoreCmpPartialEqText.eq s.name target = .ok true := by
            rw [AuthzProof.textEquality]
            simp [same]
          refine ⟨1, some s, by simp, ?_, Or.inl ⟨same, rfl⟩⟩
          apply Runs.done
          simp [descriptor.schema.Schema.service_loop.body, IteratorSliceIter.next_cons, heq]
        · have heq : name.Text.Insts.CoreCmpPartialEqText.eq s.name target = .ok false := by
            rw [AuthzProof.textEquality]
            simp [same]
          obtain ⟨n, out, bound, run, spec⟩ := ih
          refine ⟨n + 1, out, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
          · apply Runs.cont (x' := ⟨ss⟩)
            · simp [descriptor.schema.Schema.service_loop.body, IteratorSliceIter.next_cons, heq]
            · exact run
          · cases out with
            | none => exact ⟨same, spec⟩
            | some y => exact Or.inr ⟨same, spec⟩
  obtain ⟨n, out, bound, run, spec⟩ := runs self.services.val
  refine ⟨out, ?_, spec⟩
  unfold descriptor.schema.Schema.service
  have hiter : core.slice.Slice.iter (alloc.vec.Vec.deref self.services) =
      .ok ⟨self.services.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

-- Enumeration lookup.

theorem schema_enumeration_exact (self : descriptor.schema.Schema) (target : name.Text) :
    ∃ out, descriptor.schema.Schema.enumeration self target = .ok out ∧
      FirstMatch (fun e : descriptor.schema.Enum => e.name = target) self.enums.val out := by
  have runs : ∀ (xs : List descriptor.schema.Enum),
      ∃ n out, n ≤ xs.length + 1 ∧
        Runs (fun it => descriptor.schema.Schema.enumeration_loop.body target it) ⟨xs⟩ n (.ok out) ∧
        FirstMatch (fun e : descriptor.schema.Enum => e.name = target) xs out := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨1, none, by simp, ?_, trivial⟩
        apply Runs.done
        simp [descriptor.schema.Schema.enumeration_loop.body, IteratorSliceIter.next_nil]
    | cons e es ih =>
        by_cases same : e.name = target
        · have heq : name.Text.Insts.CoreCmpPartialEqText.eq e.name target = .ok true := by
            rw [AuthzProof.textEquality]
            simp [same]
          refine ⟨1, some e, by simp, ?_, Or.inl ⟨same, rfl⟩⟩
          apply Runs.done
          simp [descriptor.schema.Schema.enumeration_loop.body, IteratorSliceIter.next_cons, heq]
        · have heq : name.Text.Insts.CoreCmpPartialEqText.eq e.name target = .ok false := by
            rw [AuthzProof.textEquality]
            simp [same]
          obtain ⟨n, out, bound, run, spec⟩ := ih
          refine ⟨n + 1, out, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
          · apply Runs.cont (x' := ⟨es⟩)
            · simp [descriptor.schema.Schema.enumeration_loop.body, IteratorSliceIter.next_cons, heq]
            · exact run
          · cases out with
            | none => exact ⟨same, spec⟩
            | some y => exact Or.inr ⟨same, spec⟩
  obtain ⟨n, out, bound, run, spec⟩ := runs self.enums.val
  refine ⟨out, ?_, spec⟩
  unfold descriptor.schema.Schema.enumeration
  have hiter : core.slice.Slice.iter (alloc.vec.Vec.deref self.enums) =
      .ok ⟨self.enums.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

-- `check_symbol`: duplicate detection across messages, services and enums.

private theorem firstMatch_some_mem {α : Type} {p : α → Prop} {xs : List α} {m : α}
    (h : FirstMatch p xs (some m)) : p m ∧ m ∈ xs := by
  induction xs generalizing m with
  | nil => simp [FirstMatch] at h
  | cons x xs ih =>
      unfold FirstMatch at h
      rcases h with ⟨hp, rfl⟩ | ⟨_, rest⟩
      · exact ⟨hp, by simp⟩
      · obtain ⟨hpm, hm⟩ := ih rest
        exact ⟨hpm, by simp [hm]⟩

private theorem firstMatch_isSome_iff {α : Type} {p : α → Prop} {xs : List α}
    {out : Option α} (h : FirstMatch p xs out) :
    (out.isSome = true ↔ ∃ x ∈ xs, p x) := by
  cases out with
  | none =>
      simp only [Option.isSome, Bool.false_eq_true, false_iff]
      intro ex
      rcases ex with ⟨x, hx, hpx⟩
      exact ((firstMatch_none_iff p xs).mp h) x hx hpx
  | some m =>
      obtain ⟨hpm, hm⟩ := firstMatch_some_mem h
      simp only [Option.isSome, true_iff]
      exact ⟨m, hm, hpm⟩

theorem schema_check_symbol_exact (self : descriptor.schema.Schema) (target : name.Text) :
    ∃ result, descriptor.schema.Schema.check_symbol self target = .ok result ∧
      (match result with
       | .Ok () => (∀ m ∈ self.messages.val, m.name ≠ target) ∧
           (∀ s ∈ self.services.val, s.name ≠ target) ∧
           (∀ e ∈ self.enums.val, e.name ≠ target)
       | .Err error => error = descriptor.RegistrationError.DuplicateSymbol ∧
           ((∃ m ∈ self.messages.val, m.name = target) ∨
            (∃ s ∈ self.services.val, s.name = target) ∨
            (∃ e ∈ self.enums.val, e.name = target))) := by
  obtain ⟨mo, meq, mspec⟩ := schema_message_exact self target
  obtain ⟨so, seq, sspec⟩ := schema_service_exact self target
  obtain ⟨eo, eeq, espec⟩ := schema_enumeration_exact self target
  have hmsg := firstMatch_isSome_iff mspec
  have hsvc := firstMatch_isSome_iff sspec
  have henum := firstMatch_isSome_iff espec
  cases mo with
  | some m =>
      obtain ⟨hpm, hmem⟩ := firstMatch_some_mem mspec
      refine ⟨.Err .DuplicateSymbol, ?_, rfl, Or.inl ⟨m, hmem, hpm⟩⟩
      unfold descriptor.schema.Schema.check_symbol
      simp [meq, core.option.Option.is_some]
  | none =>
      have hnoMsg : ∀ m ∈ self.messages.val, m.name ≠ target := by
        intro m hm; exact (firstMatch_none_iff _ _).mp mspec m hm
      cases so with
      | some s =>
          obtain ⟨hps, hmem⟩ := firstMatch_some_mem sspec
          refine ⟨.Err .DuplicateSymbol, ?_, rfl, Or.inr (Or.inl ⟨s, hmem, hps⟩)⟩
          unfold descriptor.schema.Schema.check_symbol
          simp [meq, seq, core.option.Option.is_some]
      | none =>
          have hnoSvc : ∀ s ∈ self.services.val, s.name ≠ target := by
            intro s hs; exact (firstMatch_none_iff _ _).mp sspec s hs
          cases eo with
          | some e =>
              obtain ⟨hpe, hmem⟩ := firstMatch_some_mem espec
              refine ⟨.Err .DuplicateSymbol, ?_, rfl, Or.inr (Or.inr ⟨e, hmem, hpe⟩)⟩
              unfold descriptor.schema.Schema.check_symbol
              simp [meq, seq, eeq, core.option.Option.is_some]
          | none =>
              have hnoEnum : ∀ e ∈ self.enums.val, e.name ≠ target := by
                intro e he; exact (firstMatch_none_iff _ _).mp espec e he
              refine ⟨.Ok (), ?_, hnoMsg, hnoSvc, hnoEnum⟩
              unfold descriptor.schema.Schema.check_symbol
              simp [meq, seq, eeq, core.option.Option.is_some]

-- ---------------------------------------------------------------------------
-- Byte-lexical helpers used by imported method splitting.

abbrev slashByte : Std.U8 := ⟨47, by decide⟩

private theorem byte_eq_slash_iff (b : Std.U8) : (b = slashByte) ↔ b.val = 47 := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact UScalar.val_inj h

private theorem slice_split_at_exact {α : Type} (xs : Slice α) (i : Std.Usize)
    (h : i.val ≤ xs.val.length) :
    ∃ left right, core.slice.Slice.split_at xs i = .ok (left, right) ∧
      left.val = xs.val.take i.val ∧ right.val = xs.val.drop i.val := by
  rw [core.slice.Slice.split_at, ite_eq_left h]
  exact ⟨_, _, rfl, rfl, suffix_eq_drop _ _⟩

/-- `slice_between` returns an empty slice outside the range, and otherwise
the exact `[start, end)` byte range. -/
def SliceBetweenMeaning (bytes : Slice Std.U8) (start stop : Std.Usize) (out : Slice Std.U8) : Prop :=
  out.val = if start.val > stop.val ∨ stop.val > bytes.val.length then []
    else (bytes.val.drop start.val).take (stop.val - start.val)

theorem slice_between_exact (bytes : Slice Std.U8) (start stop : Std.Usize) :
    ∃ out, descriptor.register.slice_between bytes start stop = .ok out ∧
      SliceBetweenMeaning bytes start stop out := by
  unfold descriptor.register.slice_between SliceBetweenMeaning
  by_cases hgt : start > stop
  · refine ⟨Array.to_slice (Std.Array.empty Std.U8), ?_, ?_⟩
    · rw [ite_eq_left hgt]
    · have hgtVal : start.val > stop.val := hgt
      simp [hgtVal, AuthzProof.Primitives.array_to_slice_val, AuthzProof.Primitives.array_empty_val]
  · have hle : start.val ≤ stop.val := Nat.le_of_not_gt hgt
    rw [ite_eq_right hgt]
    by_cases hstop : stop > Slice.len bytes
    · refine ⟨Array.to_slice (Std.Array.empty Std.U8), ?_, ?_⟩
      · rw [ite_eq_left hstop]
      · have hstopVal : stop.val > bytes.val.length := hstop
        have hnot1 : ¬ start.val > stop.val := by omega
        simp [hnot1, hstopVal, AuthzProof.Primitives.array_to_slice_val,
          AuthzProof.Primitives.array_empty_val]
    · have hstopLe : stop.val ≤ bytes.val.length := Nat.le_of_not_gt hstop
      have hstartLe : start.val ≤ bytes.val.length := Nat.le_trans hle hstopLe
      obtain ⟨left, tail, hsplit1, hleft, htail⟩ := slice_split_at_exact bytes start hstartLe
      have hsubBound : stop.val - start.val < UScalarTy.Usize.size := by
        have := stop.bound; omega
      let off : Std.Usize := ⟨stop.val - start.val, hsubBound⟩
      have hsub : stop - start = Result.ok off := by
        simpa [off] using UScalar.sub_of_le stop start hle
      have hoffLe : off.val ≤ tail.val.length := by
        rw [htail, List.length_drop]; dsimp [off]; omega
      obtain ⟨part, rest, hsplit2, hpart, _⟩ := slice_split_at_exact tail off hoffLe
      refine ⟨part, ?_, ?_⟩
      · rw [ite_eq_right hstop]
        simp only [hsplit1, bind_ok, hsub, hsplit2]
      · have hnot1 : ¬ start.val > stop.val := by omega
        have hnot2 : ¬ stop.val > bytes.val.length := by omega
        rw [ite_eq_right (by simp [hnot1, hnot2])]
        rw [hpart, htail]

-- Single-slash scan.

def NoSlash (xs : List Std.U8) : Prop := slashByte ∉ xs

def HasSlash (xs : List Std.U8) : Prop := slashByte ∈ xs

inductive TwoSlash : List Std.U8 → Prop
  | head {b bs} (hb : b = slashByte) (ht : HasSlash bs) : TwoSlash (b :: bs)
  | tail {b bs} (ht : TwoSlash bs) : TwoSlash (b :: bs)

theorem twoSlash_has {xs : List Std.U8} (h : TwoSlash xs) : HasSlash xs := by
  induction h with
  | head hb ht =>
      rw [hb]
      show slashByte ∈ slashByte :: _
      exact List.mem_cons_self
  | tail _ ih =>
      show slashByte ∈ _ :: _
      exact List.mem_cons_of_mem _ ih

theorem noSlash_cons_iff (b : Std.U8) (xs : List Std.U8) :
    NoSlash (b :: xs) ↔ b ≠ slashByte ∧ NoSlash xs := by
  constructor
  · intro h
    constructor
    · intro hb
      apply h
      rw [hb]
      exact List.mem_cons_self
    · intro hx
      exact h (List.mem_cons_of_mem b hx)
  · rintro ⟨hb, hx⟩ hmem
    rcases List.mem_cons.mp hmem with heq | htail
    · exact hb heq.symm
    · exact hx htail

theorem hasSlash_cons_iff (b : Std.U8) (xs : List Std.U8) :
    HasSlash (b :: xs) ↔ b = slashByte ∨ HasSlash xs := by
  constructor
  · intro h
    rcases List.mem_cons.mp h with heq | htail
    · exact Or.inl heq.symm
    · exact Or.inr htail
  · rintro (heq | htail)
    · rw [heq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem b htail

theorem twoSlash_cons_of_ne {b : Std.U8} {xs : List Std.U8} (hb : b ≠ slashByte) :
    TwoSlash (b :: xs) ↔ TwoSlash xs := by
  constructor
  · intro h
    cases h with
    | head hb' _ => exact absurd hb' hb
    | tail ht => exact ht
  · exact TwoSlash.tail

theorem twoSlash_cons_head (xs : List Std.U8) :
    TwoSlash (slashByte :: xs) ↔ HasSlash xs := by
  constructor
  · intro h
    cases h with
    | head _ ht => exact ht
    | tail ht => exact twoSlash_has ht
  · exact TwoSlash.head rfl

private theorem single_slash_loop_some (bytes : Slice Std.U8) :
    ∀ (suffix : List Std.U8) (i : Std.Usize) (s : Std.Usize),
      i.val ≤ bytes.val.length → bytes.val.drop i.val = suffix →
      ∃ steps out, steps ≤ suffix.length + 1 ∧
        Runs (fun (state : Option Std.Usize × Std.Usize) =>
          descriptor.register.single_slash_loop.body bytes state.1 state.2)
          (some s, i) steps (.ok out) ∧
        ((out = some s ∧ NoSlash suffix) ∨ (out = none ∧ HasSlash suffix)) := by
  intro suffix
  induction suffix with
  | nil =>
    intro i s hi hdrop
    have hnlt : ¬ i.val < bytes.val.length := by
      intro hlt
      have hle := List.drop_eq_nil_iff.mp hdrop
      omega
    have hltVec : ¬ i < Slice.len bytes := by
      change ¬ i.val < bytes.val.length; exact hnlt
    have hbody : descriptor.register.single_slash_loop.body bytes (some s) i =
        .ok (.done (some s)) := by
      unfold descriptor.register.single_slash_loop.body
      simp [hltVec]
    refine ⟨1, some s, by simp, Runs.done hbody, Or.inl ⟨rfl, ?_⟩⟩
    intro hmem; cases hmem
  | cons b rest ih =>
    intro i s hi hdrop
    have hlt : i.val < bytes.val.length := by
      by_cases hnot : i.val < bytes.val.length
      · exact hnot
      · have hnil : bytes.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop] at hnil
        cases hnil
    have hltVec : i < Slice.len bytes := by change i.val < bytes.val.length; exact hlt
    have hidx : Slice.index_usize bytes i = .ok (bytes.val[i.val]'hlt) :=
      Slice.index_usize_of_lt bytes i hlt
    have hconsDrop : bytes.val.drop i.val =
        bytes.val[i.val]'hlt :: bytes.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop] at hconsDrop
    have hhead : bytes.val[i.val]'hlt = b := (List.cons.inj hconsDrop).1.symm
    have htail : bytes.val.drop (i.val + 1) = rest := (List.cons.inj hconsDrop).2.symm
    have hnextBound : i.val + (⟨1, by decide⟩ : Std.Usize).val < UScalarTy.Usize.size := by
      change i.val + 1 < UScalarTy.Usize.size
      have := bytes.bound; omega
    let next : Std.Usize := ⟨i.val + 1, hnextBound⟩
    have hnextVal : next.val = i.val + 1 := rfl
    have hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := by
      simpa [next] using UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextBound
    have hnextLe : next.val ≤ bytes.val.length := by rw [hnextVal]; omega
    have hdropNext : bytes.val.drop next.val = rest := by rw [hnextVal]; exact htail
    have hheadIndex : Slice.index_usize bytes i = .ok b := by
      simpa [hhead] using hidx
    by_cases isSlash : b = slashByte
    · subst isSlash
      have hstep : descriptor.register.single_slash_loop.body bytes (some s) i =
          .ok (.done none) := by
        unfold descriptor.register.single_slash_loop.body
        simp [hltVec, hheadIndex, core.option.Option.is_some]
      refine ⟨1, none, by simp, Runs.done hstep, Or.inr ⟨rfl, ?_⟩⟩
      exact (hasSlash_cons_iff slashByte rest).mpr (Or.inl rfl)
    · have hneq : b ≠ slashByte := isSlash
      obtain ⟨steps, out, bound, run, spec⟩ := ih next s hnextLe hdropNext
      have hstep : descriptor.register.single_slash_loop.body bytes (some s) i =
          .ok (.cont (some s, next)) := by
        unfold descriptor.register.single_slash_loop.body
        simp [hltVec, hheadIndex, hneq, hinc]
      refine ⟨steps + 1, out, by simpa using Nat.succ_le_succ bound, Runs.cont hstep run, ?_⟩
      rcases spec with ⟨hsome, hno⟩ | ⟨hnone, hhas⟩
      · exact Or.inl ⟨hsome, (noSlash_cons_iff b rest).mpr ⟨hneq, hno⟩⟩
      · exact Or.inr ⟨hnone, (hasSlash_cons_iff b rest).mpr (Or.inr hhas)⟩

private theorem single_slash_loop_none (bytes : Slice Std.U8) :
    ∀ (suffix : List Std.U8) (i : Std.Usize),
      i.val ≤ bytes.val.length → bytes.val.drop i.val = suffix →
      ∃ steps out, steps ≤ suffix.length + 1 ∧
        Runs (fun (state : Option Std.Usize × Std.Usize) =>
          descriptor.register.single_slash_loop.body bytes state.1 state.2)
          (none, i) steps (.ok out) ∧
        (∀ j, (out = some j ↔ ∃ pre post, suffix = pre ++ slashByte :: post ∧
          NoSlash pre ∧ NoSlash post ∧ j.val = i.val + pre.length)) ∧
        (out = none ↔ NoSlash suffix ∨ TwoSlash suffix) := by
  intro suffix
  induction suffix with
  | nil =>
    intro i hi hdrop
    have hnlt : ¬ i.val < bytes.val.length := by
      intro hlt
      have hle := List.drop_eq_nil_iff.mp hdrop
      omega
    have hltVec : ¬ i < Slice.len bytes := by
      change ¬ i.val < bytes.val.length; exact hnlt
    have hbody : descriptor.register.single_slash_loop.body bytes none i =
        .ok (.done none) := by
      unfold descriptor.register.single_slash_loop.body
      simp [hltVec]
    refine ⟨1, none, by simp, Runs.done hbody, ?_, ?_⟩
    · intro j
      constructor
      · intro h; cases h
      · rintro ⟨pre, post, heq, _⟩
        cases pre <;> simp at heq
    · simp [NoSlash]
  | cons b rest ih =>
    intro i hi hdrop
    have hlt : i.val < bytes.val.length := by
      by_cases hnot : i.val < bytes.val.length
      · exact hnot
      · have hnil : bytes.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop] at hnil
        cases hnil
    have hltVec : i < Slice.len bytes := by change i.val < bytes.val.length; exact hlt
    have hidx : Slice.index_usize bytes i = .ok (bytes.val[i.val]'hlt) :=
      Slice.index_usize_of_lt bytes i hlt
    have hconsDrop : bytes.val.drop i.val =
        bytes.val[i.val]'hlt :: bytes.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop] at hconsDrop
    have hhead : bytes.val[i.val]'hlt = b := (List.cons.inj hconsDrop).1.symm
    have htail : bytes.val.drop (i.val + 1) = rest := (List.cons.inj hconsDrop).2.symm
    have hnextBound : i.val + (⟨1, by decide⟩ : Std.Usize).val < UScalarTy.Usize.size := by
      change i.val + 1 < UScalarTy.Usize.size
      have := bytes.bound; omega
    let next : Std.Usize := ⟨i.val + 1, hnextBound⟩
    have hnextVal : next.val = i.val + 1 := rfl
    have hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := by
      simpa [next] using UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextBound
    have hnextLe : next.val ≤ bytes.val.length := by rw [hnextVal]; omega
    have hdropNext : bytes.val.drop next.val = rest := by rw [hnextVal]; exact htail
    have hheadIndex : Slice.index_usize bytes i = .ok b := by
      simpa [hhead] using hidx
    by_cases isSlash : b = slashByte
    · subst isSlash
      obtain ⟨steps, out, bound, run, spec⟩ :=
        single_slash_loop_some bytes rest next i hnextLe hdropNext
      have hstep : descriptor.register.single_slash_loop.body bytes none i =
          .ok (.cont (some i, next)) := by
        unfold descriptor.register.single_slash_loop.body
        simp [hltVec, hheadIndex, core.option.Option.is_some, hinc]
      refine ⟨steps + 1, out, by simpa using Nat.succ_le_succ bound, Runs.cont hstep run, ?_, ?_⟩
      · intro j
        rcases spec with ⟨hsome, hno⟩ | ⟨hnone, hhas⟩
        · constructor
          · intro hout
            have hji : j = i := Option.some.inj (hout.symm.trans hsome)
            refine ⟨[], rest, rfl, ?_, hno, ?_⟩
            · intro hmem; cases hmem
            · rw [hji]; simp
          · rintro ⟨pre, post, heq, np, nq, hj⟩
            cases pre with
            | nil =>
                simp only [List.nil_append] at heq
                have hjEq : j = i := by
                  apply UScalar.val_inj
                  simp at hj
                  exact hj
                rw [hjEq, hsome]
            | cons c cs =>
                simp only [List.cons_append] at heq
                have hc : slashByte = c := (List.cons.inj heq).1
                subst hc
                exfalso
                exact np List.mem_cons_self
        · constructor
          · intro hout
            rw [hnone] at hout; cases hout
          · rintro ⟨pre, post, heq, np, nq, _⟩
            cases pre with
            | nil =>
                simp only [List.nil_append] at heq
                have hrest : rest = post := (List.cons.inj heq).2
                have hnoRest : NoSlash rest := by simpa [hrest] using nq
                exfalso
                exact hnoRest hhas
            | cons c cs =>
                simp only [List.cons_append] at heq
                have hc : slashByte = c := (List.cons.inj heq).1
                subst hc
                exfalso
                exact np List.mem_cons_self
      · rcases spec with ⟨hsome, hno⟩ | ⟨hnone, hhas⟩
        · have hnoTwo : ¬ (NoSlash (slashByte :: rest) ∨ TwoSlash (slashByte :: rest)) := by
            rintro (hnoS | htwoS)
            · exact hnoS List.mem_cons_self
            · exact hno ((twoSlash_cons_head rest).mp htwoS)
          have hne : out ≠ none := by rw [hsome]; simp
          constructor
          · intro h; exact absurd h hne
          · intro h; exact absurd h hnoTwo
        · have htwo : TwoSlash (slashByte :: rest) :=
            (twoSlash_cons_head rest).mpr hhas
          constructor
          · intro _; exact Or.inr htwo
          · intro _; exact hnone
    · have hneq : b ≠ slashByte := isSlash
      obtain ⟨steps, out, bound, run, someSpec, noneSpec⟩ :=
        ih next hnextLe hdropNext
      have hstep : descriptor.register.single_slash_loop.body bytes none i =
          .ok (.cont (none, next)) := by
        unfold descriptor.register.single_slash_loop.body
        simp [hltVec, hheadIndex, isSlash, hinc]
      refine ⟨steps + 1, out, by simpa using Nat.succ_le_succ bound, Runs.cont hstep run, ?_, ?_⟩
      · intro j
        constructor
        · intro hout
          obtain ⟨pre, post, heq, np, nq, hj⟩ := (someSpec j).mp hout
          refine ⟨b :: pre, post, ?_, ?_, nq, ?_⟩
          · rw [List.cons_append, ← heq]
          · exact (noSlash_cons_iff b pre).mpr ⟨hneq, np⟩
          · rw [List.length_cons, hj, hnextVal]
            omega
        · rintro ⟨pre, post, heq, np, nq, hj⟩
          cases pre with
          | nil =>
              simp only [List.nil_append] at heq
              have hb : b = slashByte := (List.cons.inj heq).1
              exact absurd hb hneq
          | cons c cs =>
              simp only [List.cons_append] at heq
              have hrest : rest = cs ++ slashByte :: post := (List.cons.inj heq).2
              have hcs : NoSlash cs := by
                rw [NoSlash] at np ⊢
                simp only [List.mem_cons, not_or] at np
                exact np.2
              apply (someSpec j).mpr
              refine ⟨cs, post, hrest, hcs, nq, ?_⟩
              rw [List.length_cons] at hj
              rw [hj, hnextVal]
              omega
      · have hright : (NoSlash (b :: rest) ∨ TwoSlash (b :: rest)) ↔
            (NoSlash rest ∨ TwoSlash rest) := by
          constructor
          · intro hh
            rcases hh with hno | htwo
            · exact Or.inl ((noSlash_cons_iff b rest).mp hno).2
            · exact Or.inr ((twoSlash_cons_of_ne hneq).mp htwo)
          · intro hh
            rcases hh with hno | htwo
            · exact Or.inl ((noSlash_cons_iff b rest).mpr ⟨hneq, hno⟩)
            · exact Or.inr ((twoSlash_cons_of_ne hneq).mpr htwo)
        exact noneSpec.trans hright.symm

theorem single_slash_exact (bytes : Slice Std.U8) :
    ∃ out, descriptor.register.single_slash bytes = .ok out ∧
      (match out with
       | some j => ∃ pre post, bytes.val = pre ++ slashByte :: post ∧
           NoSlash pre ∧ NoSlash post ∧ j.val = pre.length
       | none => NoSlash bytes.val ∨ TwoSlash bytes.val) := by
  have hbounds : (⟨0, by decide⟩ : Std.Usize).val ≤ bytes.val.length := by simp
  have hdrop : bytes.val.drop (⟨0, by decide⟩ : Std.Usize).val = bytes.val := by simp
  obtain ⟨steps, out, bound, run, someSpec, noneSpec⟩ :=
    single_slash_loop_none bytes bytes.val ⟨0, by decide⟩ hbounds hdrop
  have hb : steps ≤ LoopBound.steps ((none, (⟨0, by decide⟩ : Std.Usize)) :
      Option Std.Usize × Std.Usize) := by
    change steps ≤ UScalarTy.Usize.size - 0
    have hlen := bytes.bound
    omega
  refine ⟨out, ?_, ?_⟩
  · unfold descriptor.register.single_slash descriptor.register.single_slash_loop
    exact run.iterate_eq hb
  · cases out with
    | none =>
        simpa only [Option.some.injEq, reduceCtorEq, false_iff, true_iff] using noneSpec
    | some j =>
        obtain ⟨pre, post, heq, np, nq, hj⟩ := (someSpec j).mp rfl
        refine ⟨pre, post, ?_, np, nq, ?_⟩
        · simpa using heq
        · simpa using hj

theorem single_slash_total (bytes : Slice Std.U8) :
    ∃ out, descriptor.register.single_slash bytes = .ok out := by
  obtain ⟨out, eq, _⟩ := single_slash_exact bytes
  exact ⟨out, eq⟩

-- ---------------------------------------------------------------------------
-- Independent semantics for `split_imported_method`.

def ValidFieldBytes (xs : List Std.U8) : Prop := AuthzProof.Symbol.Component xs

def ValidDottedBytes (xs : List Std.U8) : Prop :=
  ∀ part ∈ AuthzProof.Symbol.Components true xs, AuthzProof.Symbol.Component part

private theorem twoSlash_append_unique (pre post : List Std.U8)
    (hpre : NoSlash pre) (hpost : NoSlash post) :
    ¬ TwoSlash (pre ++ slashByte :: post) := by
  induction pre with
  | nil =>
      intro htwo
      have hhas : HasSlash post := (twoSlash_cons_head post).mp htwo
      exact hpost hhas
  | cons b bs ih =>
      have hb : b ≠ slashByte := ((noSlash_cons_iff b bs).mp hpre).1
      have hbs : NoSlash bs := ((noSlash_cons_iff b bs).mp hpre).2
      intro htwo
      rw [List.cons_append] at htwo
      exact ih hbs ((twoSlash_cons_of_ne hb).mp htwo)

-- ---------------------------------------------------------------------------
-- Dependency resolution helpers (`resolved_all`, `File.ready`).

def ResolvedAll (dependencies : Slice name.Text) (resolved : Slice name.Text) : Prop :=
  ∀ dependency ∈ dependencies.val, dependency ∈ resolved.val

def FileReady (file : descriptor.schema.File) (resolved : Slice name.Text) : Prop :=
  ResolvedAll file.dependencies resolved ∧
    ResolvedAll file.option_dependencies resolved

theorem resolved_all_exact (dependencies resolved : Slice name.Text) :
    ∃ b, descriptor.schema.files.resolved_all dependencies resolved = .ok b ∧
      (b = true ↔ ResolvedAll dependencies resolved) := by
  have runs : ∀ (xs : List name.Text),
      ∃ n b, n ≤ xs.length + 1 ∧
        Runs (fun it => descriptor.schema.files.resolved_all_loop.body resolved it)
          ⟨xs⟩ n (.ok b) ∧
        (b = true ↔ ∀ d ∈ xs, d ∈ resolved.val) := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨1, true, by simp, ?_, by simp⟩
        apply Runs.done
        simp [descriptor.schema.files.resolved_all_loop.body, IteratorSliceIter.next_nil]
    | cons d ds ih =>
        obtain ⟨b0, heq0, hspec0⟩ := schema_contains_exact resolved d
        cases b0 with
        | true =>
            have hmem : d ∈ resolved.val := hspec0.mp rfl
            obtain ⟨n, b, bound, run, spec⟩ := ih
            refine ⟨n + 1, b, by simpa using Nat.succ_le_succ bound, ?_, ?_⟩
            · apply Runs.cont (x' := ⟨ds⟩)
              · simp [descriptor.schema.files.resolved_all_loop.body,
                  IteratorSliceIter.next_cons, heq0]
              · exact run
            · rw [spec]
              constructor
              · intro hall x hx
                rcases List.mem_cons.mp hx with rfl | hmem'
                · exact hmem
                · exact hall x hmem'
              · intro hall x hx
                exact hall x (List.mem_cons_of_mem d hx)
        | false =>
            have hnot : d ∉ resolved.val := by
              intro hm
              have : false = true := hspec0.mpr hm
              cases this
            refine ⟨1, false, by simp, ?_, ?_⟩
            · apply Runs.done
              simp [descriptor.schema.files.resolved_all_loop.body,
                IteratorSliceIter.next_cons, heq0]
            · constructor
              · intro h; cases h
              · intro hall
                exact False.elim (hnot (hall d List.mem_cons_self))
  obtain ⟨n, b, bound, run, spec⟩ := runs dependencies.val
  refine ⟨b, ?_, spec⟩
  unfold descriptor.schema.files.resolved_all
  have hiter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter dependencies =
      .ok ⟨dependencies.val⟩ := rfl
  simp only [hiter, bind_ok]
  exact run.iterate_eq bound

theorem resolved_all_total (dependencies resolved : Slice name.Text) :
    ∃ b, descriptor.schema.files.resolved_all dependencies resolved = .ok b := by
  obtain ⟨b, h, _⟩ := resolved_all_exact dependencies resolved
  exact ⟨b, h⟩

theorem file_ready_exact (file : descriptor.schema.File) (resolved : Slice name.Text) :
    ∃ b, descriptor.schema.files.File.ready file resolved = .ok b ∧
      (b = true ↔ FileReady file resolved) := by
  obtain ⟨b0, heq0, hspec0⟩ := resolved_all_exact file.dependencies resolved
  unfold descriptor.schema.files.File.ready
  dsimp only [alloc.vec.Vec.deref]
  rw [heq0]
  simp only [bind_ok]
  cases b0 with
  | false =>
      refine ⟨false, by simp, ?_⟩
      constructor
      · intro h; cases h
      · intro hready
        have hmem : false = true := hspec0.mpr hready.1
        cases hmem
  | true =>
      have hdeps : ResolvedAll file.dependencies resolved := hspec0.mp rfl
      obtain ⟨b1, heq1, hspec1⟩ := resolved_all_exact file.option_dependencies resolved
      rw [heq1]
      refine ⟨b1, rfl, ?_⟩
      constructor
      · intro hb1
        exact ⟨hdeps, hspec1.mp hb1⟩
      · intro hready
        exact hspec1.mpr hready.2

theorem file_ready_total (file : descriptor.schema.File) (resolved : Slice name.Text) :
    ∃ b, descriptor.schema.files.File.ready file resolved = .ok b := by
  obtain ⟨b, h, _⟩ := file_ready_exact file resolved
  exact ⟨b, h⟩

-- ---------------------------------------------------------------------------
-- Imported method splitting semantics (helper branch laws).

def SplitWitness (method : name.Text) (service rpc : name.Text) : Prop :=
  ∃ pre post, method.val = pre ++ slashByte :: post ∧
    pre ≠ [] ∧ post ≠ [] ∧ NoSlash pre ∧ NoSlash post ∧
    ValidDottedBytes pre ∧ ValidFieldBytes post ∧
    Utf8Valid pre ∧ Utf8Valid post ∧ service.val = pre ∧ rpc.val = post

def SplitMeaning (method : name.Text) (answer : Answer (name.Text × name.Text)) : Prop :=
  match answer with
  | .Ok (service, rpc) => SplitWitness method service rpc
  | .Err error => error = descriptor.RegistrationError.InvalidReference ∧
      ∀ service rpc, ¬ SplitWitness method service rpc

theorem split_refusal_has_no_witness {method : name.Text}
    (hno : NoSlash method.val ∨ TwoSlash method.val)
    (service rpc : name.Text) : ¬ SplitWitness method service rpc := by
  rintro ⟨pre, post, heq, _, _, hpre, hpost, _, _, _, _, _, _⟩
  rcases hno with hns | htwo
  · have hmem : slashByte ∈ method.val := by rw [heq]; simp
    exact hns hmem
  · rw [heq] at htwo
    exact twoSlash_append_unique pre post hpre hpost htwo

-- ---------------------------------------------------------------------------
-- Interpreted catalog representation and branch taxonomy.

/-- The decoded service lookup relation: `none` iff no service matches,
`some i` iff `i` is the first matching service index. -/
def ServiceIndexMeaning (schema : descriptor.schema.Schema) (target : name.Text)
    (out : Option Std.Usize) : Prop :=
  match out with
  | none => ∀ service ∈ schema.services.val, service.name ≠ target
  | some i => ∃ (hi : i.val < schema.services.val.length),
      (schema.services.val[i.val]'hi).name = target ∧
      ∀ (j : Nat), j < i.val → ∀ (hj : j < schema.services.val.length),
        (schema.services.val[j]'hj).name ≠ target

theorem service_index_meaning (schema : descriptor.schema.Schema) (target : name.Text) :
    ∃ out, descriptor.register.service_index schema target = .ok out ∧
      ServiceIndexMeaning schema target out := by
  obtain ⟨out, heq, hspec⟩ := service_index_exact schema target
  refine ⟨out, heq, ?_⟩
  cases out with
  | none => exact hspec
  | some k =>
      obtain ⟨hk, hname, hbefore⟩ := hspec
      refine ⟨hk, hname, ?_⟩
      intro j hjlt hlen
      exact hbefore j hjlt hlen

/-- Observable catalog representation: all five public fields are exactly the
phase outputs. -/
def CatalogRepresentation (schema : descriptor.schema.Schema)
    (service : Option name.Text)
    (resources : alloc.vec.Vec descriptor.Resource)
    (methods : alloc.vec.Vec descriptor.Method)
    (keys : alloc.vec.Vec descriptor.Key)
    (catalog : descriptor.Catalog) : Prop :=
  catalog.service = service ∧ catalog.resources = resources ∧
    catalog.methods = methods ∧ catalog.keys = keys ∧ catalog.schema = schema

/-- Every refusal stage of the generated top-level interpretation pipeline. -/
inductive RefusalStage where
  | decode
  | serviceOptions
  | localResources
  | apiName
  | collectMembers
  | combineResources
  | availableResources
  | guardValidation
  | localMethods
  | implementedEntries
  | importedCompleteness
  | resolveImports
  | pureHandler
  | collectKeys
  | itemFilters
  | referencedPlurals
  | guardDefinitions
  | guardKeys

/-- A semantic instantiation of each interpretation phase.  The early
service-index relation is proved exactly by `service_index_exact`; the
remaining phase fields are explicit obligations for the compositional
top-level exactness theorem. -/
structure InterpretPhaseMeaning where
  Decode : Answer descriptor.schema.Schema → Prop
  ServiceName : name.Text → Prop
  ServiceIndex : descriptor.schema.Schema → name.Text → Option Std.Usize → Prop
  Refuses : RefusalStage → descriptor.RegistrationError → Prop
  Resources : alloc.vec.Vec descriptor.Resource → Prop
  Methods : alloc.vec.Vec descriptor.Method → Prop
  Keys : alloc.vec.Vec descriptor.Key → Prop

/-- Independent relational outcome classification for
`descriptor.register.Catalog.interpret`.  It covers the missing-service
branch, every stage refusal, and the accepted catalog representation.  It is
parameterized by the phase relations because only `service_index` and the
record/dependency helper layers have complete exact laws in this module. -/
inductive InterpretMeaning (phases : InterpretPhaseMeaning)
    (descriptors : Slice Std.U8) (service : Str) :
    Answer descriptor.Catalog → Prop
  | decode_refused {error : descriptor.RegistrationError}
      (refused : phases.Decode (.Err error)) :
      InterpretMeaning phases descriptors service (.Err error)
  | missing_service {schema : descriptor.schema.Schema} {selected : name.Text}
      (decoded : phases.Decode (.Ok schema))
      (named : phases.ServiceName selected)
      (index : phases.ServiceIndex schema selected none) :
      InterpretMeaning phases descriptors service (.Err .MissingService)
  | stage_refused {stage : RefusalStage} {error : descriptor.RegistrationError}
      (refused : phases.Refuses stage error) :
      InterpretMeaning phases descriptors service (.Err error)
  | accepted {schema : descriptor.schema.Schema} {selected : name.Text}
      {service_out : Option name.Text}
      {resources : alloc.vec.Vec descriptor.Resource}
      {methods : alloc.vec.Vec descriptor.Method}
      {keys : alloc.vec.Vec descriptor.Key}
      {catalog : descriptor.Catalog}
      (decoded : phases.Decode (.Ok schema))
      (named : phases.ServiceName selected)
      (indexed : ∃ i, phases.ServiceIndex schema selected (some i))
      (resources_ok : phases.Resources resources)
      (methods_ok : phases.Methods methods)
      (keys_ok : phases.Keys keys)
      (shape : CatalogRepresentation schema service_out resources methods keys catalog) :
      InterpretMeaning phases descriptors service (.Ok catalog)

end AuthzProof.CatalogInterpret
