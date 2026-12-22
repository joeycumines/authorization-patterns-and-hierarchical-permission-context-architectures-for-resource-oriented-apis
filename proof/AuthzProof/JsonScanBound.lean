module
public import AuthzProof.ShapeBound

/-! Totality and cursor-bound proofs for all 17 digit-scanning loops in
    `json.scan_number` on the fresh translation (`Generated.lean`).

    Each loop advances `at` only while `at < bytes.len` and the byte is an
    ASCII digit (`48..=57`), so it always terminates with
    `start ≤ out ≤ bytes.val.length`. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.JsonScanBound
open AuthzProof.ShapeBound

private theorem loop_total_and_bound {α β : Type} [LoopBound α]
    {body : α → Result (ControlFlow α β)}
    (I : α → Nat → Prop) (Q : β → Prop)
    (step : ∀ x m, I x m →
      (∃ y, body x = .ok (.cont y) ∧ ∃ m', m' < m ∧ I y m') ∨
      (∃ r, body x = .ok (.done r) ∧ Q r))
    (hsteps : ∀ x m, I x m → m < LoopBound.steps x)
    {x : α} {m : Nat} (hx : I x m) :
    ∃ r, loop body x = .ok r ∧ Q r := by
  have aux : ∀ (k : Nat) (x : α) (m : Nat), m ≤ k → I x m →
      ∃ n r, n ≤ m + 1 ∧ Runs body x n (.ok r) ∧ Q r := by
    intro k
    induction k with
    | zero =>
      intro x m hle hI
      have hm : m = 0 := Nat.eq_zero_of_le_zero hle
      subst hm
      rcases step x 0 hI with ⟨_, _, m', hm', _⟩ | ⟨r, hbody, hQ⟩
      · omega
      · exact ⟨1, r, Nat.le_refl _, .done hbody, hQ⟩
    | succ k ih =>
      intro x m hle hI
      rcases step x m hI with ⟨y, hbody, m', hm', hIy⟩ | ⟨r, hbody, hQ⟩
      · obtain ⟨n, r, hnb, hrun, hQ⟩ := ih y m' (by omega) hIy
        exact ⟨n + 1, r, by omega, .cont hbody hrun, hQ⟩
      · exact ⟨1, r, by omega, .done hbody, hQ⟩
  obtain ⟨n, r, hnb, hrun, hQ⟩ := aux m x m (Nat.le_refl _) hx
  have hlt := hsteps x m hx
  exact ⟨r, hrun.iterate_eq (by omega), hQ⟩

private theorem digit_body_step (bytes : Slice Std.U8) (start cur : Std.Usize)
    (body : Std.Usize → Result (ControlFlow Std.Usize Std.Usize))
    (hdef : body cur = (do
      let i := Slice.len bytes
      if cur < i
      then
        let i1 ← Slice.index_usize bytes cur
        if i1 >= (⟨48, by decide⟩ : Std.U8)
        then if i1 <= (⟨57, by decide⟩ : Std.U8)
             then let at1 ← cur + (⟨1, by decide⟩ : Std.Usize)
                  Result.ok (ControlFlow.cont at1)
             else Result.ok (ControlFlow.done cur)
        else Result.ok (ControlFlow.done cur)
      else Result.ok (ControlFlow.done cur)))
    (hle : start.val ≤ cur.val ∧ cur.val ≤ bytes.val.length) :
    (∃ y, body cur = .ok (.cont y) ∧
      ∃ m', m' < bytes.val.length - cur.val ∧ start.val ≤ y.val ∧ y.val ≤ bytes.val.length ∧
        m' = bytes.val.length - y.val) ∨
    (∃ r, body cur = .ok (.done r) ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length) := by
  rw [hdef]
  by_cases hlt : cur.val < bytes.val.length
  · have hlt' : cur < Slice.len bytes := ShapeBound.below.mpr hlt
    rw [ite_eq_left hlt']
    have hidx : Slice.index_usize bytes cur = .ok bytes.val[cur.val] :=
      Slice.index_usize_of_lt bytes cur hlt
    rw [hidx]
    simp only [bind_ok]
    by_cases hge : bytes.val[cur.val] >= (⟨48, by decide⟩ : Std.U8)
    · rw [ite_eq_left hge]
      by_cases hle' : bytes.val[cur.val] <= (⟨57, by decide⟩ : Std.U8)
      · rw [ite_eq_left hle']
        have hfit : cur.val + 1 < UScalarTy.Usize.size := by
          have := bytes.bound; omega
        let next : Std.Usize := ⟨cur.val + 1, hfit⟩
        have hadd : cur + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
          UScalar.add_of_lt cur _ hfit
        rw [hadd]
        simp only [bind_ok]
        left
        exact ⟨next, rfl, bytes.val.length - next.val, by dsimp [next]; omega,
          by dsimp [next]; omega,
          by dsimp [next]; omega, rfl⟩
      · rw [ite_eq_right hle']
        right; exact ⟨cur, rfl, hle.1, hle.2⟩
    · rw [ite_eq_right hge]
      right; exact ⟨cur, rfl, hle.1, hle.2⟩
  · have hlt' : ¬ cur < Slice.len bytes := mt ShapeBound.below.mp hlt
    rw [ite_eq_right hlt']
    right; exact ⟨cur, rfl, hle.1, hle.2⟩

private theorem digit_loop_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (hstart : start.val ≤ bytes.val.length)
    (body : Std.Usize → Result (ControlFlow Std.Usize Std.Usize))
    (hdef : ∀ cur, body cur = (do
      let i := Slice.len bytes
      if cur < i
      then
        let i1 ← Slice.index_usize bytes cur
        if i1 >= (⟨48, by decide⟩ : Std.U8)
        then if i1 <= (⟨57, by decide⟩ : Std.U8)
             then let at1 ← cur + (⟨1, by decide⟩ : Std.Usize)
                  Result.ok (ControlFlow.cont at1)
             else Result.ok (ControlFlow.done cur)
        else Result.ok (ControlFlow.done cur)
      else Result.ok (ControlFlow.done cur))) :
    ∃ r : Std.Usize, loop body start = .ok r ∧
      start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  loop_total_and_bound
    (I := fun (cur : Std.Usize) m => start.val ≤ cur.val ∧ cur.val ≤ bytes.val.length ∧
      m = bytes.val.length - cur.val)
    (Q := fun (r : Std.Usize) => start.val ≤ r.val ∧ r.val ≤ bytes.val.length)
    (fun cur m ⟨h1, h2, hm⟩ => by
      rcases digit_body_step bytes start cur body (hdef cur) ⟨h1, h2⟩ with
        ⟨y, hb, m', hm', hy1, hy2, hm'eq⟩ | ⟨r, hb, hr1, hr2⟩
      · left; exact ⟨y, hb, m', by omega, hy1, hy2, hm'eq⟩
      · right; exact ⟨r, hb, hr1, hr2⟩)
    (fun cur m ⟨_, _, hm⟩ => by
      have := bytes.bound
      change m < UScalarTy.Usize.size - cur.val
      omega)
    ⟨Nat.le_refl _, hstart, rfl⟩

theorem scan_number_loop0_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop0 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop1_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop1 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop2_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop2 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop3_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop3 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop4_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop4 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop5_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop5 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop6_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop6 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop7_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop7 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop8_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop8 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop9_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop9 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop10_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop10 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop11_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop11 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop12_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop12 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop13_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop13 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop14_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop14 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop15_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop15 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

theorem scan_number_loop16_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (h : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number_loop16 bytes start = .ok r ∧ start.val ≤ r.val ∧ r.val ≤ bytes.val.length :=
  digit_loop_spec bytes start h _ (fun _ => rfl)

#print axioms scan_number_loop0_spec
#print axioms scan_number_loop16_spec

end AuthzProof.JsonScanBound
