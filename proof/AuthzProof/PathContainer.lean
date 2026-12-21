module
public import AuthzProof.Utf8

/-! The repeated container of a target path (index.html line 2560: "`[]` expands one repeated
field"; the target path of a requirement, §4.2).

`repeated_path_container` reads the first `[]` in a path. Its container is the name before that
`[]`, with one dot directly before it dropped, when that name is valid UTF-8; otherwise the
container is absent. A path with no `[]` has no container.

Source note: the contract states only that `[]` expands one repeated field. Dropping the dot before
`[]` is the Rust's rule, not a contract sentence; the law records the Rust behaviour, and the
blueprint lists the dot as a reading for Hana to confirm.

Representation fact used: a `Slice` is shorter than `UScalarTy.Usize.size` (`Slice.bound`), so a
byte index plus one stays a `Usize`. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.PathContainer

/-- Byte `j` of `bs` exists and has value `v`. -/
abbrev ByteIs (bs : List Std.U8) (j v : Nat) : Prop := (bs[j]?).map (fun b => b.val) = some v

/-- A `[]` pair begins at byte `j`. -/
abbrev Brackets (bs : List Std.U8) (j : Nat) : Prop := ByteIs bs j 91 ∧ ByteIs bs (j + 1) 93

/-- The bytes before the `[]` at `j`, less a dot directly before it. -/
abbrev Head (bs : List Std.U8) (j : Nat) : List Std.U8 :=
  if j > 0 ∧ ByteIs bs (j - 1) 46 then bs.take (j - 1) else bs.take j

/-- The outcome of scanning from byte `i`, as the container bytes or none. The first `[]` at or
after `i` decides it: its container when that container is UTF-8, otherwise none. With no `[]`
at or after `i`, none. -/
def Scan (bs : List Std.U8) (i : Nat) (r : Option (List Std.U8)) : Prop :=
  (∃ j, i ≤ j ∧ Brackets bs j ∧ (∀ k, i ≤ k → k < j → ¬ Brackets bs k) ∧
      ((Utf8Valid (Head bs j) ∧ r = some (Head bs j)) ∨ (¬ Utf8Valid (Head bs j) ∧ r = none))) ∨
  ((∀ k, i ≤ k → ¬ Brackets bs k) ∧ r = none)

/-! ## Facts about `ByteIs` -/

theorem byteIs_iff (bs : List Std.U8) (j v : Nat) (h : j < bs.length) :
    ByteIs bs j v ↔ bs[j].val = v := by
  simp [ByteIs, List.getElem?_eq_getElem h]

theorem byteIs_lt {bs : List Std.U8} {j v : Nat} (h : ByteIs bs j v) : j < bs.length := by
  unfold ByteIs at h
  rcases Nat.lt_or_ge j bs.length with lt | ge
  · exact lt
  · rw [List.getElem?_eq_none ge] at h; simp at h

/-- A byte that does not start a `[]` pair does not decide the scan. -/
theorem scan_skip {bs : List Std.U8} {i : Nat} {r : Option (List Std.U8)}
    (miss : ¬ Brackets bs i) (rest : Scan bs (i + 1) r) : Scan bs i r := by
  rcases rest with ⟨j, hj, hb, first, res⟩ | ⟨after, r0⟩
  · refine Or.inl ⟨j, by omega, hb, fun k hk hkj => ?_, res⟩
    rcases Nat.eq_or_lt_of_le hk with h | hk'
    · subst h; exact miss
    · exact first k (by omega) hkj
  · refine Or.inr ⟨fun k hk => ?_, r0⟩
    rcases Nat.eq_or_lt_of_le hk with h | hk'
    · subst h; exact miss
    · exact after k (by omega)

/-! ## Machine facts about the loop's index arithmetic -/

theorem room (bytes : Slice Std.U8) (i : Std.Usize) (hi : i.val < bytes.val.length) :
    i.val + 1 < UScalarTy.Usize.size := by
  have := bytes.bound
  omega

private theorem next_index (bytes : Slice Std.U8) (i : Std.Usize) (hi : i.val < bytes.val.length) :
    i + (⟨1, by decide⟩ : Std.Usize) = Result.ok (⟨i.val + 1, room bytes i hi⟩ : Std.Usize) :=
  UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (room bytes i hi)

private theorem lt_len (bytes : Slice Std.U8) (j : Std.Usize) :
    j < bytes.len ↔ j.val < bytes.val.length := Iff.rfl

/-! ## The loop body -/

abbrev body := descriptor.register.repeated_path_container_loop.body

/-- Past the last byte there is no bracket: the scan stops with none. -/
theorem body_none (bytes : Slice Std.U8) (i : Std.Usize) (hi : i.val < bytes.val.length)
    (h : ¬ i.val + 1 < bytes.val.length) :
    body bytes i = .ok (.done none) := by
  unfold body descriptor.register.repeated_path_container_loop.body
  rw [next_index bytes i hi]
  simp only [bind_ok]
  rw [ite_eq_right (show ¬ ((⟨i.val + 1, room bytes i hi⟩ : Std.Usize) < bytes.len) from
    fun hl => h ((lt_len bytes _).mp hl))]

/-- A byte with no `[]` pair at `i` moves the scan on to `i + 1`. -/
theorem body_cont (bytes : Slice Std.U8) (i : Std.Usize) (hi : i.val < bytes.val.length)
    (hn : i.val + 1 < bytes.val.length) (miss : ¬ Brackets bytes.val i.val) :
    body bytes i = .ok (.cont (⟨i.val + 1, room bytes i hi⟩ : Std.Usize)) := by
  unfold body descriptor.register.repeated_path_container_loop.body
  rw [next_index bytes i hi]
  simp only [bind_ok]
  rw [ite_eq_left (show ((⟨i.val + 1, room bytes i hi⟩ : Std.Usize) < bytes.len) from
    (lt_len bytes _).mpr hn)]
  rw [Slice.index_usize_of_lt bytes i hi]
  simp only [bind_ok]
  by_cases h91 : bytes.val[i.val].val = 91
  · rw [ite_eq_left (UScalar.val_inj h91)]
    rw [Slice.index_usize_of_lt bytes ⟨i.val + 1, room bytes i hi⟩ hn]
    simp only [bind_ok]
    have h93 : bytes.val[i.val + 1].val ≠ 93 := fun h93 =>
      miss ⟨(byteIs_iff _ _ _ hi).mpr h91, (byteIs_iff _ _ _ hn).mpr h93⟩
    rw [ite_eq_right (fun h => h93 (by rw [h]))]
  · rw [ite_eq_right (fun h => h91 (by rw [h]))]

/-! ## The bracket hit -/

private theorem split_take (xs : Slice Std.U8) (k : Std.Usize) (h : k.val ≤ xs.val.length) :
    ∃ left right, core.slice.Slice.split_at xs k = .ok (left, right) ∧
      left.val = xs.val.take k.val := by
  rw [core.slice.Slice.split_at, ite_eq_left h]
  exact ⟨_, _, rfl, rfl⟩

/-- Parsing the prefix `take k` as a name: its container when UTF-8, otherwise none. -/
private theorem finish_take (bytes : Slice Std.U8) (k : Std.Usize) (hk : k.val ≤ bytes.val.length) :
    ∃ r : Option name.Text, (do
        let __x ← core.slice.Slice.split_at bytes k
        let r ← name.Text.parse __x.fst
        match r with
          | core.result.Result.Ok value => Result.ok (ControlFlow.done (some value))
          | core.result.Result.Err _ => Result.ok (ControlFlow.done none) :
          Result (ControlFlow Std.Usize (Option name.Text))) = Result.ok (ControlFlow.done r) ∧
      ((Utf8Valid (bytes.val.take k.val) ∧ r.map (fun t => t.val) = some (bytes.val.take k.val)) ∨
       (¬ Utf8Valid (bytes.val.take k.val) ∧ r.map (fun t => t.val) = none)) := by
  obtain ⟨left, right, hs, lv⟩ := split_take bytes k hk
  rcases AuthzProof.Utf8.parse_total left with ⟨vld, pe⟩ | ⟨inv, pe⟩
  · refine ⟨some left, ?_, Or.inl ⟨lv ▸ vld, by simp [lv]⟩⟩
    rw [hs]
    simp [pe]
  · refine ⟨none, ?_, Or.inr ⟨lv ▸ inv, rfl⟩⟩
    rw [hs]
    simp [pe]

theorem body_hit (bytes : Slice Std.U8) (i : Std.Usize) (hi : i.val < bytes.val.length)
    (hn : i.val + 1 < bytes.val.length) (hb : Brackets bytes.val i.val) :
    ∃ r, body bytes i = .ok (.done r) ∧
      ((Utf8Valid (Head bytes.val i.val) ∧ r.map (fun t => t.val) = some (Head bytes.val i.val)) ∨
       (¬ Utf8Valid (Head bytes.val i.val) ∧ r.map (fun t => t.val) = none)) := by
  obtain ⟨b91, b93⟩ := hb
  have v91 := (byteIs_iff _ _ _ hi).mp b91
  have v93 := (byteIs_iff _ _ _ hn).mp b93
  unfold body descriptor.register.repeated_path_container_loop.body
  rw [next_index bytes i hi]
  simp only [bind_ok]
  rw [ite_eq_left (show ((⟨i.val + 1, room bytes i hi⟩ : Std.Usize) < bytes.len) from
    (lt_len bytes _).mpr hn)]
  rw [Slice.index_usize_of_lt bytes i hi]
  simp only [bind_ok]
  rw [ite_eq_left (UScalar.val_inj v91)]
  rw [Slice.index_usize_of_lt bytes ⟨i.val + 1, room bytes i hi⟩ hn]
  simp only [bind_ok]
  rw [ite_eq_left (UScalar.val_inj v93)]
  by_cases hpos : 0 < i.val
  · have hr := room bytes i hi
    have h5 : i.val - 1 < bytes.val.length := by omega
    rw [ite_eq_left (show i > (⟨0, by decide⟩ : Std.Usize) from hpos)]
    have sub := UScalar.sub_of_le i (⟨1, by decide⟩ : Std.Usize) (by change 1 ≤ i.val; omega)
    rw [sub]
    simp only [bind_ok]
    rw [Slice.index_usize_of_lt bytes (⟨i.val - 1, by omega⟩ : Std.Usize) h5]
    simp only [bind_ok]
    by_cases h46 : bytes.val[i.val - 1].val = 46
    · rw [ite_eq_left (UScalar.val_inj h46)]
      obtain ⟨r, eq, spec⟩ := finish_take bytes (⟨i.val - 1, by omega⟩ : Std.Usize)
        (by change i.val - 1 ≤ bytes.val.length; omega)
      refine ⟨r, ?_, ?_⟩
      · exact eq
      · have hH : Head bytes.val i.val = bytes.val.take (i.val - 1) := by
          unfold Head
          rw [ite_eq_left ⟨hpos, (byteIs_iff _ _ _ h5).mpr h46⟩]
        rw [hH]
        exact spec
    · rw [ite_eq_right (fun h => h46 (by rw [h]))]
      obtain ⟨r, eq, spec⟩ := finish_take bytes i (by omega)
      refine ⟨r, ?_, ?_⟩
      · exact eq
      · have hH : Head bytes.val i.val = bytes.val.take i.val := by
          unfold Head
          rw [ite_eq_right (fun h => h46 ((byteIs_iff _ _ _ h5).mp h.2))]
        rw [hH]
        exact spec
  · rw [ite_eq_right (show ¬ (i > (⟨0, by decide⟩ : Std.Usize)) from hpos)]
    obtain ⟨r, eq, spec⟩ := finish_take bytes i (by omega)
    refine ⟨r, ?_, ?_⟩
    · exact eq
    · have hH : Head bytes.val i.val = bytes.val.take i.val := by
        unfold Head
        rw [ite_eq_right (fun h => hpos h.1)]
      rw [hH]
      exact spec

/-! ## The scan, by induction on the bytes left -/

theorem scan_run (bytes : Slice Std.U8) : ∀ (d : Nat) (i : Std.Usize),
    bytes.val.length - i.val = d → i.val < bytes.val.length →
    ∃ (n : Nat) (r : Option name.Text), n ≤ d + 1 ∧
      Runs (fun j => body bytes j) i n (.ok r) ∧ Scan bytes.val i.val (r.map (fun t => t.val))
  | 0, i, hd, hi => by omega
  | d + 1, i, hd, hi => by
      by_cases hn : i.val + 1 < bytes.val.length
      · by_cases hb : Brackets bytes.val i.val
        · obtain ⟨r, eq, spec⟩ := body_hit bytes i hi hn hb
          exact ⟨1, r, by omega, Runs.done eq,
            Or.inl ⟨i.val, Nat.le_refl _, hb, fun k hk hkj => by omega, spec⟩⟩
        · obtain ⟨n, r, bound, run, scan⟩ := scan_run bytes d ⟨i.val + 1, room bytes i hi⟩
            (by show bytes.val.length - (i.val + 1) = d; omega) (by show i.val + 1 < _; exact hn)
          exact ⟨n + 1, r, by omega, Runs.cont (body_cont bytes i hi hn hb) run,
            scan_skip hb scan⟩
      · refine ⟨1, none, by omega, Runs.done (body_none bytes i hi hn), Or.inr ⟨fun k hk hb' => ?_, rfl⟩⟩
        have := byteIs_lt hb'.2
        omega

/-- The empty path has no `[]`. -/
private theorem body_empty (bytes : Slice Std.U8) (h : bytes.val.length = 0) :
    body bytes ⟨0, by decide⟩ = .ok (.done none) := by
  unfold body descriptor.register.repeated_path_container_loop.body
  rw [UScalar.add_of_lt (⟨0, by decide⟩ : Std.Usize) (⟨1, by decide⟩ : Std.Usize) (by decide)]
  simp [lt_len, h]

theorem scan_unique {bs : List Std.U8} {i : Nat} {r r' : Option (List Std.U8)}
    (h : Scan bs i r) (h' : Scan bs i r') : r = r' := by
  rcases h with ⟨j, hij, hb, first, res⟩ | ⟨after, rfl⟩ <;>
    rcases h' with ⟨j', hij', hb', first', res'⟩ | ⟨after', rfl⟩
  · rcases Nat.lt_trichotomy j j' with lt | eq | gt
    · exact absurd hb (first' j hij lt)
    · subst eq
      rcases res with ⟨v, e⟩ | ⟨nv, e⟩ <;> rcases res' with ⟨v', e'⟩ | ⟨nv', e'⟩
      · rw [e, e']
      · exact absurd v nv'
      · exact absurd v' nv
      · rw [e, e']
    · exact absurd hb' (first j' hij' gt)
  · exact absurd hb (after' j hij)
  · exact absurd hb' (after j' hij')
  · rfl

/-- The empty and the non-empty path each reach the scan's outcome through the translated
loop. -/
theorem repeated_path_container_exact (path : name.Text) :
    ∃ r, descriptor.register.repeated_path_container path = .ok r ∧
      Scan path.val 0 (r.map (fun t => t.val)) := by
  have ab : name.Text.as_bytes path = .ok (path : Slice Std.U8) := rfl
  have loop : ∃ r, descriptor.register.repeated_path_container_loop (path : Slice Std.U8)
      ⟨0, by decide⟩ = .ok r ∧ Scan path.val 0 (r.map (fun t => t.val)) := by
    have bound := (path : Slice Std.U8).bound
    by_cases hlen : path.val.length = 0
    · refine ⟨none, ?_, Or.inr ⟨fun k _ hb' => ?_, rfl⟩⟩
      · have run : Runs (fun j => body (path : Slice Std.U8) j) ⟨0, by decide⟩ 1 (.ok none) :=
          Runs.done (body_empty path hlen)
        unfold descriptor.register.repeated_path_container_loop Aeneas.Bounded.loop
        show _ = _
        refine run.iterate_eq (k := LoopBound.steps (⟨0, by decide⟩ : Std.Usize)) ?_
        show 1 ≤ UScalarTy.Usize.size - 0
        omega
      · have := byteIs_lt hb'.2
        omega
    · obtain ⟨n, r, nbound, run, scan⟩ := scan_run (path : Slice Std.U8)
        path.val.length ⟨0, by decide⟩ (by show path.val.length - 0 = path.val.length; omega)
        (by show 0 < path.val.length; omega)
      refine ⟨r, ?_, scan⟩
      unfold descriptor.register.repeated_path_container_loop Aeneas.Bounded.loop
      refine run.iterate_eq (k := LoopBound.steps (⟨0, by decide⟩ : Std.Usize)) ?_
      show n ≤ UScalarTy.Usize.size - 0
      omega
  obtain ⟨r, eq, scan⟩ := loop
  exact ⟨r, by unfold descriptor.register.repeated_path_container; rw [ab]; simp only [bind_ok]; exact eq, scan⟩

/-- The law: `repeated_path_container` returns `r` exactly when the scan from byte 0 has outcome
`r`. -/
theorem repeated_path_container_iff (path : name.Text) (r : Option name.Text) :
    descriptor.register.repeated_path_container path = .ok r ↔
      Scan path.val 0 (r.map (fun t => t.val)) := by
  obtain ⟨r0, eq0, sc0⟩ := repeated_path_container_exact path
  constructor
  · intro eq
    rw [eq0] at eq
    cases eq
    exact sc0
  · intro sc
    have same := scan_unique sc sc0
    have hr : r = r0 := by
      cases r with
      | none => cases r0 with
        | none => rfl
        | some t => simp at same
      | some t => cases r0 with
        | none => simp at same
        | some t0 =>
            simp only [Option.map_some, Option.some.injEq] at same
            rw [Slice.val_inj same]
    rw [hr]
    exact eq0

#print axioms repeated_path_container_iff

end AuthzProof.PathContainer
