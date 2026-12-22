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

def FixedEnd (p : domain.Pattern) (start k : Nat) : Prop :=
  start ≤ k ∧ k ≤ p.atoms.val.length ∧
    (∀ j (hj : j < p.atoms.val.length), start ≤ j → j < k →
      ∃ t, p.atoms.val[j] = .Literal t) ∧
    (∀ hk : k < p.atoms.val.length, ∃ id, p.atoms.val[k] = .Id id)

theorem FixedEnd.unique {p start k1 k2} (h1 : FixedEnd p start k1) (h2 : FixedEnd p start k2) :
    k1 = k2 := by
  rcases Nat.lt_trichotomy k1 k2 with hlt | rfl | hgt
  · have hk1 : k1 < p.atoms.val.length := Nat.lt_of_lt_of_le hlt h2.2.1
    obtain ⟨t, ht⟩ := h2.2.2.1 k1 hk1 h1.1 hlt
    obtain ⟨id, hid⟩ := h1.2.2.2 hk1
    rw [ht] at hid
    cases hid
  · rfl
  · have hk2 : k2 < p.atoms.val.length := Nat.lt_of_lt_of_le hgt h1.2.1
    obtain ⟨t, ht⟩ := h1.2.2.1 k2 hk2 h2.1 hgt
    obtain ⟨id, hid⟩ := h2.2.2.2 hk2
    rw [ht] at hid
    cases hid

private theorem intersects_loop0_runs (p : domain.Pattern) (rem : Nat) (fixed : Std.Usize)
    (hrem : p.atoms.val.length - fixed.val = rem) (hle : fixed.val ≤ p.atoms.val.length) :
    ∃ steps k, steps ≤ rem + 1 ∧
      Runs (fun f => domain.Region.intersects_loop0.body p f) fixed steps (.ok (p.atoms, k)) ∧
      FixedEnd p fixed.val k.val := by
  induction rem generalizing fixed with
  | zero =>
    have heq : fixed.val = p.atoms.val.length := by omega
    have hnotlt : ¬ (fixed < p.atoms.len) := by
      change ¬ fixed.val < p.atoms.len.val
      simp [heq]
    have hstep : domain.Region.intersects_loop0.body p fixed = .ok (.done (p.atoms, fixed)) := by
      simp only [domain.Region.intersects_loop0.body, ite_eq_right hnotlt]
    refine ⟨1, fixed, Nat.le_refl _, .done hstep, heq ▸ Nat.le_refl _, hle, ?_, ?_⟩
    · intro j _ h1 h2; omega
    · intro hk; omega
  | succ r ih =>
    have hlt : fixed.val < p.atoms.val.length := by omega
    have hlt' : fixed < p.atoms.len := by
      change fixed.val < p.atoms.len.val
      simpa using hlt
    have hroom : fixed.val + 1 < UScalarTy.Usize.size := by have := p.atoms.bound; omega
    cases ha : p.atoms.val[fixed.val] with
    | Id id =>
      have hstep : domain.Region.intersects_loop0.body p fixed = .ok (.done (p.atoms, fixed)) := by
        simp only [domain.Region.intersects_loop0.body, ite_eq_left hlt',
          alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
          Slice.index_usize_of_lt _ _ hlt, bind_ok]
        cases hmatch : p.atoms.val[fixed.val] <;> rw [ha] at hmatch <;> cases hmatch
      refine ⟨1, fixed, Nat.succ_le_succ (Nat.zero_le _), .done hstep, Nat.le_refl _, hle, ?_, ?_⟩
      · intro j _ h1 h2; omega
      · intro _; exact ⟨id, ha⟩
    | Literal t =>
      have hadd := UScalar.add_of_lt fixed (⟨1, by decide⟩ : Std.Usize) hroom
      have hstep : domain.Region.intersects_loop0.body p fixed =
          .ok (.cont ⟨fixed.val + 1, hroom⟩) := by
        simp only [domain.Region.intersects_loop0.body, ite_eq_left hlt',
          alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq,
          Slice.index_usize_of_lt _ _ hlt, bind_ok, hadd]
        cases hmatch : p.atoms.val[fixed.val] <;> rw [ha] at hmatch <;> cases hmatch
      obtain ⟨steps, k, bound, run, hfe⟩ :=
        ih ⟨fixed.val + 1, hroom⟩ (by dsimp; omega) (by dsimp; omega)
      refine ⟨steps + 1, k, Nat.succ_le_succ bound, .cont hstep run, ?_, hfe.2.1, ?_, hfe.2.2.2⟩
      · have := hfe.1; dsimp at this; omega
      · intro j hj hge hlt_k
        by_cases hjeq : j = fixed.val
        · subst hjeq; exact ⟨t, ha⟩
        · exact hfe.2.2.1 j hj (by dsimp; omega) hlt_k

def BlockedHole (scope : name.Name) (p : domain.Pattern) (k : Nat) (h : name.Name) : Prop :=
  h.segments.val.length ≤ k ∧
    (AuthzProof.Covers h scope ∨ AuthzProof.Covers scope h) ∧
    Reaches p h

private theorem intersects_loop1_runs (scope : name.Name) (p : domain.Pattern) (fixed : Std.Usize)
    (holes : List name.Name) :
    ∃ steps b, steps ≤ holes.length + 1 ∧
      Runs (fun it => domain.Region.intersects_loop1.body scope p.atoms fixed it)
        ⟨holes⟩ steps (.ok b) ∧
      (b = true ↔ ∀ h ∈ holes, ¬ BlockedHole scope p fixed.val h) := by
  induction holes with
  | nil =>
    exact ⟨1, true, Nat.le_refl _, .done rfl, by simp⟩
  | cons h tail ih =>
    by_cases hlen : h.segments.val.length ≤ fixed.val
    · have hlen' : Slice.len h.segments ≤ fixed := by
        change h.segments.len.val ≤ fixed.val
        simpa using hlen
      obtain ⟨c1, hc1e, hc1iff⟩ := prefixTest h scope
      obtain ⟨c2, hc2e, hc2iff⟩ := prefixTest scope h
      obtain ⟨rp, hrpe, hrpiff⟩ := pattern_reaches p h
      have hpr : domain.Pattern.reaches { atoms := p.atoms } h = .ok rp := hrpe
      by_cases hblk : BlockedHole scope p fixed.val h
      · obtain ⟨_, hcov, hreach⟩ := hblk
        have hrtrue : rp = true := hrpiff.mpr hreach
        subst hrtrue
        have hstep : domain.Region.intersects_loop1.body scope p.atoms fixed ⟨h :: tail⟩ =
            .ok (.done false) := by
          rcases hcov with hhs | hsh
          · have hc1t : c1 = true := hc1iff.mpr hhs; subst hc1t
            simp only [domain.Region.intersects_loop1.body, IteratorSliceIter.next_cons,
              nameSegments, bind_ok, ite_eq_left hlen', hc1e, ite_true, hpr]
          · cases hc1 : c1
            · have hc2t : c2 = true := hc2iff.mpr hsh; subst hc2t
              simp only [domain.Region.intersects_loop1.body, IteratorSliceIter.next_cons,
                nameSegments, bind_ok, ite_eq_left hlen', hc1e, hc1, Bool.false_eq_true,
                ite_false, hc2e, ite_true, hpr]
            · simp only [domain.Region.intersects_loop1.body, IteratorSliceIter.next_cons,
                nameSegments, bind_ok, ite_eq_left hlen', hc1e, hc1, ite_true, hpr]
        exact ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done hstep,
          ⟨Bool.noConfusion, fun all => (all h (List.mem_cons_self ..) ⟨hlen, hcov, hreach⟩).elim⟩⟩
      · obtain ⟨steps, b, bound, run, exact_tail⟩ := ih
        have hstep : domain.Region.intersects_loop1.body scope p.atoms fixed ⟨h :: tail⟩ =
            .ok (.cont ⟨tail⟩) := by
          by_cases hhs : AuthzProof.Covers h scope
          · have hc1t : c1 = true := hc1iff.mpr hhs; subst hc1t
            have hrfalse : rp = false := by
              cases rp
              · rfl
              · exact (hblk ⟨hlen, .inl hhs, hrpiff.mp rfl⟩).elim
            subst hrfalse
            simp only [domain.Region.intersects_loop1.body, IteratorSliceIter.next_cons,
              nameSegments, bind_ok, ite_eq_left hlen', hc1e, ite_true, hpr,
              Bool.false_eq_true, ite_false]
          · have hc1f : c1 = false := by
              cases c1
              · rfl
              · exact (hhs (hc1iff.mp rfl)).elim
            subst hc1f
            by_cases hsh : AuthzProof.Covers scope h
            · have hc2t : c2 = true := hc2iff.mpr hsh; subst hc2t
              have hrfalse : rp = false := by
                cases rp
                · rfl
                · exact (hblk ⟨hlen, .inr hsh, hrpiff.mp rfl⟩).elim
              subst hrfalse
              simp only [domain.Region.intersects_loop1.body, IteratorSliceIter.next_cons,
                nameSegments, bind_ok, ite_eq_left hlen', hc1e, Bool.false_eq_true, ite_false,
                hc2e, ite_true, hpr]
            · have hc2f : c2 = false := by
                cases c2
                · rfl
                · exact (hsh (hc2iff.mp rfl)).elim
              subst hc2f
              simp only [domain.Region.intersects_loop1.body, IteratorSliceIter.next_cons,
                nameSegments, bind_ok, ite_eq_left hlen', hc1e, Bool.false_eq_true, ite_false,
                hc2e]
        refine ⟨steps + 1, b, Nat.succ_le_succ bound, .cont hstep run, ?_⟩
        rw [exact_tail]
        constructor
        · intro rest x hx
          rcases List.mem_cons.mp hx with rfl | htail
          · exact hblk
          · exact rest x htail
        · intro all x hx
          exact all x (List.mem_cons_of_mem h hx)
    · have hnotle : ¬ (Slice.len h.segments ≤ fixed) := by
        change ¬ h.segments.len.val ≤ fixed.val
        simpa using hlen
      obtain ⟨steps, b, bound, run, exact_tail⟩ := ih
      have hstep : domain.Region.intersects_loop1.body scope p.atoms fixed ⟨h :: tail⟩ =
          .ok (.cont ⟨tail⟩) := by
        simp only [domain.Region.intersects_loop1.body, IteratorSliceIter.next_cons,
          nameSegments, bind_ok, ite_eq_right hnotle]
      refine ⟨steps + 1, b, Nat.succ_le_succ bound, .cont hstep run, ?_⟩
      rw [exact_tail]
      constructor
      · intro rest x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact fun hb => hlen hb.1
        · exact rest x htail
      · intro all x hx
        exact all x (List.mem_cons_of_mem h hx)

/-- The region contains at least one legal pattern completion at or below its
    scope that is outside every hole. -/
def Intersects (r : domain.Region) (p : domain.Pattern) : Prop :=
  ∃ x : Path, Realizes p x ∧ BoundedPath x ∧
    r.scope.segments.val.map NameFields.octets <+: x ∧
    ∀ h ∈ r.holes.val, ¬ h.segments.val.map NameFields.octets <+: x

theorem intersects_total (r : domain.Region) (p : domain.Pattern) :
    ∃ b, domain.Region.intersects r p = .ok b ∧ (b = true ↔ Intersects r p) := by
  obtain ⟨rb, hrbe, hrbiff⟩ := pattern_reaches p r.scope
  by_cases hr : Reaches p r.scope
  · have hrt : rb = true := hrbiff.mpr hr
    subst hrt
    have hle : r.scope.segments.val.length ≤ p.atoms.val.length := hr.1
    obtain ⟨steps0, k, bound0, run0, hfe⟩ :=
      intersects_loop0_runs p (p.atoms.val.length - r.scope.segments.val.length)
        (Slice.len r.scope.segments) (by simp) (by simpa using hle)
    rw [Slice.len_val] at hfe
    have hloop0 : domain.Region.intersects_loop0 p (Slice.len r.scope.segments) =
        .ok (p.atoms, k) :=
      run0.iterate_eq (by
        have hb := p.atoms.bound
        change steps0 ≤ UScalarTy.Usize.size - (Slice.len r.scope.segments).val
        rw [Slice.len_val]
        omega)
    obtain ⟨steps1, b, bound1, run1, exact_holes⟩ :=
      intersects_loop1_runs r.scope p k r.holes.val
    have hloop1 : domain.Region.intersects_loop1 ⟨r.holes.val⟩ r.scope p.atoms k = .ok b :=
      run1.iterate_eq bound1
    refine ⟨b, ?_, ?_⟩
    · simp only [domain.Region.intersects, hrbe, bind_ok, ite_true, nameSegments, hloop0,
        alloc.vec.Vec.deref_eq, core.slice.Slice.iter, hloop1]
    · rw [exact_holes]
      constructor
      · intro h; exact ⟨hr, k.val, hfe, h⟩
      · rintro ⟨_, k', hfe', h⟩
        have hk : k' = k.val := hfe'.unique hfe
        exact hk ▸ h
  · have hrf : rb = false := by
      cases rb
      · rfl
      · exact (hr (hrbiff.mp rfl)).elim
    subst hrf
    refine ⟨false, ?_, ?_⟩
    · simp only [domain.Region.intersects, hrbe, bind_ok, Bool.false_eq_true, ite_false]
    · exact ⟨Bool.noConfusion, fun h => (hr h.1).elim⟩

theorem intersects_true_iff (r : domain.Region) (p : domain.Pattern) :
    domain.Region.intersects r p = .ok true ↔ Intersects r p := by
  obtain ⟨b, eq, iff⟩ := intersects_total r p
  rw [eq, Result.ok.injEq]
  exact iff

section Closed

private def collection := Str.ofBytes [116, 101, 97, 109, 115]
private def widgets := Str.ofBytes [119, 105, 100, 103, 101, 116, 115]
private def teams : name.Name := ⟨collection, ⟨[collection], by decide⟩⟩

private def teamA : name.Name :=
  ⟨Str.ofBytes [116,101,97,109,115,47,65], ⟨[collection, Str.ofBytes [65]], by decide⟩⟩

private def teamB : name.Name :=
  ⟨Str.ofBytes [116,101,97,109,115,47,66], ⟨[collection, Str.ofBytes [66]], by decide⟩⟩

private def teamBWidget : name.Name :=
  ⟨Str.ofBytes [116,101,97,109,115,47,66,47,119,105,100,103,101,116,115,47,49],
    ⟨[collection, Str.ofBytes [66], widgets, Str.ofBytes [49]], by decide⟩⟩

private def reg : domain.Region :=
  ⟨teams, ⟨[teamB], by decide⟩⟩

private def patAll : domain.Pattern :=
  ⟨⟨[.Literal collection, .Id (Str.ofBytes [116,101,97,109])], by decide⟩⟩

private def patTeamB : domain.Pattern :=
  ⟨⟨[.Literal collection, .Literal (Str.ofBytes [66]), .Literal widgets,
     .Id (Str.ofBytes [119])], by decide⟩⟩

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
#print axioms intersects_total
#print axioms intersects_true_iff
#print axioms region_covers_reduce
#print axioms region_intersects_reduce

end AuthzProof.Region
