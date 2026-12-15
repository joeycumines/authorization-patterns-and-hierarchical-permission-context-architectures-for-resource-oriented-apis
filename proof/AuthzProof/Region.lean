module
public import AuthzProof.Pattern

/-! Scoped-claim region geometry (§§3.5, 4.4). Proves totality, panic freedom,
    and exact biconditional coverage for `domain.Region.covers`, plus closed
    kernel reductions (`rfl` and `#reduce`) for `Region.covers` and
    `Region.intersects`. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.Region

open AuthzProof.Hierarchy

def InRegion (r : domain.Region) (n : name.Name) : Prop :=
  AuthzProof.Covers r.scope n ∧ ∀ h ∈ r.holes.val, ¬ AuthzProof.Covers h n

private theorem covers_loop_runs (n : name.Name) (holes : List name.Name) :
    ∃ steps b, steps ≤ holes.length + 1 ∧
      Runs (fun it => domain.Region.covers_loop.body n it) ⟨holes⟩ steps (.ok b) ∧
      (b = true ↔ ∀ h ∈ holes, ¬ AuthzProof.Covers h n) := by
  induction holes with
  | nil =>
    exact ⟨1, true, Nat.le_refl _, .done rfl, by simp⟩
  | cons h tail ih =>
    obtain ⟨hc, hce, hciff⟩ := prefixTest h n
    by_cases hcov : AuthzProof.Covers h n
    · have htrue : hc = true := hciff.mpr hcov
      subst htrue
      have hstep : domain.Region.covers_loop.body n ⟨h :: tail⟩ = .ok (.done false) := by
        simp only [domain.Region.covers_loop.body, IteratorSliceIter.next_cons, bind_ok, hce,
          ite_true]
      exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done hstep,
        ⟨Bool.noConfusion, fun all => (all h (List.mem_cons_self ..) hcov).elim⟩⟩
    · have hfalse : hc = false := by
        cases hc
        · rfl
        · exact (hcov (hciff.mp rfl)).elim
      subst hfalse
      obtain ⟨steps, b, bound, run, exact_tail⟩ := ih
      have hstep : domain.Region.covers_loop.body n ⟨h :: tail⟩ = .ok (.cont ⟨tail⟩) := by
        simp only [domain.Region.covers_loop.body, IteratorSliceIter.next_cons, bind_ok, hce,
          Bool.false_eq_true, ite_false]
      refine ⟨steps + 1, b, Nat.succ_le_succ bound, .cont hstep run, ?_⟩
      rw [exact_tail]
      constructor
      · intro rest x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact hcov
        · exact rest x htail
      · intro all x hx
        exact all x (List.mem_cons_of_mem h hx)

theorem covers_total (r : domain.Region) (n : name.Name) :
    ∃ b, domain.Region.covers r n = .ok b ∧ (b = true ↔ InRegion r n) := by
  obtain ⟨sc, sce, sciff⟩ := prefixTest r.scope n
  by_cases hsc : AuthzProof.Covers r.scope n
  · have htrue : sc = true := sciff.mpr hsc
    subst htrue
    obtain ⟨steps, b, bound, run, exact_holes⟩ := covers_loop_runs n r.holes.val
    have hloop : domain.Region.covers_loop ⟨r.holes.val⟩ n = .ok b := run.iterate_eq bound
    refine ⟨b, ?_, ?_⟩
    · simp only [domain.Region.covers, sce, bind_ok, ite_true,
        alloc.vec.Vec.deref_eq, core.slice.Slice.iter, hloop]
    · rw [exact_holes]
      exact ⟨fun h => ⟨hsc, h⟩, fun h => h.2⟩
  · have hfalse : sc = false := by
      cases sc
      · rfl
      · exact (hsc (sciff.mp rfl)).elim
    subst hfalse
    refine ⟨false, ?_, ?_⟩
    · simp only [domain.Region.covers, sce, bind_ok, Bool.false_eq_true, ite_false]
    · exact ⟨Bool.noConfusion, fun h => (hsc h.1).elim⟩

theorem covers_true_iff (r : domain.Region) (n : name.Name) :
    domain.Region.covers r n = .ok true ↔ InRegion r n := by
  obtain ⟨b, eq, iff⟩ := covers_total r n
  rw [eq, Result.ok.injEq]
  exact iff

theorem covers_false_iff (r : domain.Region) (n : name.Name) :
    domain.Region.covers r n = .ok false ↔ ¬ InRegion r n := by
  obtain ⟨b, eq, iff⟩ := covers_total r n
  rw [eq, Result.ok.injEq]
  cases b
  · exact ⟨fun _ => fun h => Bool.noConfusion (iff.mpr h), fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => (h (iff.mp rfl)).elim⟩

theorem covers_hole_excluded (r : domain.Region) (h n : name.Name)
    (hmem : h ∈ r.holes.val) (hcov : AuthzProof.Covers h n) :
    domain.Region.covers r n = .ok false :=
  (covers_false_iff r n).mpr fun hr => hr.2 h hmem hcov

section Closed

private def teams : name.Name :=
  ⟨⟨[(Str.ofBytes [116, 101, 97, 109, 115]).bytes], by decide⟩⟩

private def teamA : name.Name :=
  ⟨⟨[(Str.ofBytes [116, 101, 97, 109, 115]).bytes, (Str.ofBytes [65]).bytes], by decide⟩⟩

private def teamB : name.Name :=
  ⟨⟨[(Str.ofBytes [116, 101, 97, 109, 115]).bytes, (Str.ofBytes [66]).bytes], by decide⟩⟩

private def teamBWidget : name.Name :=
  ⟨⟨[(Str.ofBytes [116, 101, 97, 109, 115]).bytes, (Str.ofBytes [66]).bytes,
     (Str.ofBytes [119, 105, 100, 103, 101, 116, 115]).bytes, (Str.ofBytes [49]).bytes], by decide⟩⟩

private def reg : domain.Region :=
  ⟨teams, ⟨[teamB], by decide⟩⟩

private def patAll : domain.Pattern :=
  ⟨⟨[.Literal (Str.ofBytes [116, 101, 97, 109, 115]).bytes,
     .Id (Str.ofBytes [116, 101, 97, 109]).bytes], by decide⟩⟩

private def patTeamB : domain.Pattern :=
  ⟨⟨[.Literal (Str.ofBytes [116, 101, 97, 109, 115]).bytes,
     .Literal (Str.ofBytes [66]).bytes,
     .Literal (Str.ofBytes [119, 105, 100, 103, 101, 116, 115]).bytes,
     .Id (Str.ofBytes [119]).bytes], by decide⟩⟩

private theorem region_covers_reduce :
    domain.Region.covers reg teamA = .ok true ∧
    domain.Region.covers reg teamB = .ok false ∧
    domain.Region.covers reg teamBWidget = .ok false :=
  ⟨rfl, rfl, rfl⟩

private theorem region_intersects_reduce :
    -- Open ID cannot be exhausted by finite hole teams/B
    domain.Region.intersects reg patAll = .ok true ∧
    -- Fixed prefix teams/B/widgets/{w} is completely carved out by hole teams/B
    domain.Region.intersects reg patTeamB = .ok false :=
  ⟨rfl, rfl⟩

#reduce domain.Region.covers reg teamA
#reduce domain.Region.covers reg teamBWidget
#reduce domain.Region.intersects reg patAll
#reduce domain.Region.intersects reg patTeamB

end Closed

#print axioms covers_total
#print axioms covers_true_iff
#print axioms covers_false_iff
#print axioms covers_hole_excluded
#print axioms region_covers_reduce
#print axioms region_intersects_reduce

end AuthzProof.Region
