module
public import AuthzProof.GatewayText
public import Batteries.Data.List.Basic

/-! AIP-127. A path and a query string are cut on raw separators first, and
    every piece is read by itself. A header map keeps the two values this
    protocol defines; the rest is not the authorization engine's concern. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple

variable {α β : Type}

/-! ## Reading every piece -/

/-- One item for each piece, in order. `last` marks the final piece. -/
inductive Lined (Q : Bool → List Std.U8 → α → Prop) : List (List Std.U8) → List α → Prop
  | nil : Lined Q [] []
  | cons {x xs a as} : Q xs.isEmpty x a → Lined Q xs as → Lined Q (x :: xs) (a :: as)

theorem lined_plain {Q : List Std.U8 → α → Prop} {xs as} : Lined (fun _ => Q) xs as ↔ List.Forall₂ Q xs as := by
  constructor
  · intro h; induction h with | nil => exact .nil | cons q _ ih => exact .cons q ih
  · intro h; induction h with | nil => exact .nil | cons q _ ih => exact .cons q ih

abbrev Collecting (α : Type) := alloc.vec.Vec α × Std.Usize × Std.Usize

/-- What the piece from `start` to `i` adds to the items read so far. -/
def Appended (Q : List Std.U8 → α → Prop) (chunk : List Std.U8) (out : alloc.vec.Vec α) (o : Option (alloc.vec.Vec α)) : Prop :=
  ∀ t, o = some t ↔ ∃ a, Q chunk a ∧ t.val = out.val ++ [a]

def piece (raw : List Std.U8) (start i : Nat) : List Std.U8 := (raw.drop start).take (i - start)

theorem split_count (raw : List Std.U8) (sep : Std.U8) : (raw.splitOn sep).length ≤ raw.length + 1 := by
  have joined : [sep].intercalate (raw.splitOn sep) = raw := List.intercalate_splitOn _
  have count (xs : List (List Std.U8)) : xs.length ≤ ([sep].intercalate xs).length + 1 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
        rw [List.intercalate_cons_cons]
        simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
  have := count (raw.splitOn sep)
  rwa [joined] at this

theorem collects {Q : Bool → List Std.U8 → α → Prop} {body : Collecting α → Result (ControlFlow (Collecting α) (Option (alloc.vec.Vec α)))}
    (raw : Slice Std.U8) (sep : Std.U8) (safe : raw.val.length + 1 < UScalarTy.Usize.size)
    (skip : ∀ out start (i j : Std.Usize) x, raw.val[i.val]? = some x → j.val = i.val + 1 → x ≠ sep → body (out, start, i) = .ok (.cont (out, start, j)))
    (split : ∀ out (start i j : Std.Usize), start.val ≤ i.val → i.val ≤ raw.val.length → j.val = i.val + 1 →
      (i.val = raw.val.length ∨ raw.val[i.val]? = some sep) → out.val.length ≤ start.val →
      ∃ o, body (out, start, i) = .ok (match o with | none => .done none | some t => .cont (t, j, j)) ∧
        Appended (Q (decide (i.val = raw.val.length))) (piece raw.val start.val i.val) out o)
    (finish : ∀ out (i : Std.Usize), i.val = raw.val.length + 1 → body (out, i, i) = .ok (.done (some out))) {fuel : Nat}
    (room : raw.val.length + 1 < fuel) :
    Finds (iterate body fuel (alloc.vec.Vec.new α, ⟨0, by decide⟩, ⟨0, by decide⟩)) (fun v => Lined Q (raw.val.splitOn sep) v.val) := by
  let part : Section (alloc.vec.Vec α) := fun last chunk out o => Appended (Q last) chunk out o
  have fixed {last chunk out a b} (h : part last chunk out a) (g : part last chunk out b) : a = b := by
    cases a with
    | some t => exact ((g t).mpr ((h t).mp rfl)).symm
    | none => cases b with
      | none => rfl
      | some t => cases (h t).mpr ((g t).mp rfl)
  have law : SplitLaw raw sep part (fun out start i => (out, start, i)) id body (fun start out => out.val.length ≤ start) := {
    skip := fun out start i j x _ _ here next other => skip out start i j x here next other
    split := fun out start i j inv le next at_ => by
      have inside : i.val ≤ raw.val.length := by
        rcases at_ with h | h
        · omega
        · obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h; omega
      obtain ⟨o, run, reads⟩ := split out start i j le inside next at_ inv
      intro chunk parse
      refine ⟨⟨_, o, run, ?_, fun o' => ⟨fun h => fixed h reads, fun h => h ▸ reads⟩⟩, fun t ht => ?_⟩
      · cases o with
        | none => exact .failed
        | some t => exact .added
      · obtain ⟨a, _, e⟩ := (ht t).mp rfl
        rw [e]; simp; omega
    finish := fun out i _ e => finish out i e }
  obtain ⟨o, o', run, e, only⟩ := law.exact (alloc.vec.Vec.new α) (Nat.le_refl _) room safe
  change o = o' at e
  subst e
  refine ⟨_, run, fun v => ?_⟩
  have sections := (only o).mpr rfl
  suffices ∀ xs (out : alloc.vec.Vec α) o, Sections part xs out o → out.val.length + xs.length < UScalarTy.Usize.size →
      ∀ v, o = some v ↔ ∃ as, Lined Q xs as ∧ v.val = out.val ++ as by
    have count := split_count raw.val sep
    exact (this _ _ _ sections (by simp; omega) v).trans ⟨fun ⟨as, h, e⟩ => by change Lined Q _ v.val; rw [e]; exact h, fun h => ⟨_, h, rfl⟩⟩
  intro xs out o h
  induction h with
  | nil =>
    intro _ v
    exact ⟨fun h => by cases h; exact ⟨[], .nil, by simp⟩, fun ⟨as, l, e⟩ => by cases l; exact congrArg some (Slice.val_inj (by simpa using e.symm))⟩
  | @fail x out xs bad =>
    intro fits v
    refine ⟨fun h => (by cases h), fun ⟨as, l, e⟩ => ?_⟩
    cases l with
    | @cons _ _ a as q l =>
      simp only [List.length_cons] at fits
      cases (bad ⟨out.val ++ [a], by simp; omega⟩).mpr ⟨a, q, rfl⟩
  | @next x out t xs o add _ ih =>
    intro fits v
    simp only [List.length_cons] at fits
    obtain ⟨a, q, e⟩ := (add t).mp rfl
    refine (ih (by rw [e]; simp; omega) v).trans ⟨fun ⟨as, l, e'⟩ => ⟨a :: as, .cons q l, by rw [e', e]; simp⟩, fun ⟨as, l, e'⟩ => ?_⟩
    cases l with
    | @cons _ _ b bs q' l =>
      have same := Option.some.inj ((add ⟨out.val ++ [b], by simp; omega⟩).mpr ⟨b, q', rfl⟩)
      exact ⟨bs, l, by rw [e', same]; simp⟩

/-- The piece a scan cuts out with two `split_at` calls. -/
theorem piece_cut {raw : Slice Std.U8} {start i : Std.Usize} (le : start.val ≤ i.val) (inside : i.val ≤ raw.val.length) :
    ∃ a tail n chunk rest, core.slice.Slice.split_at raw start = .ok (a, tail) ∧ i - start = Result.ok n ∧
      core.slice.Slice.split_at tail n = .ok (chunk, rest) ∧ chunk.val = piece raw.val start.val i.val := by
  obtain ⟨a, tail, r, _, ht⟩ := split_bytes raw start (by omega)
  let n : Std.Usize := ⟨i.val - start.val, by have := i.bound; omega⟩
  obtain ⟨chunk, rest, r', hc, _⟩ := split_bytes tail n (by rw [ht, List.length_drop]; dsimp [n]; omega)
  exact ⟨a, tail, n, chunk, rest, r, UScalar.sub_eq_ok_iff.mpr (by dsimp [n]; omega), r', by rw [hc, ht]; rfl⟩

theorem piece_length {raw : List Std.U8} {start i : Nat} : (piece raw start i).length ≤ raw.length := by
  simp only [piece, List.length_take, List.length_drop]; omega

/-! ## Field paths (AIP-127) -/

def period : Std.U8 := ⟨46, by decide⟩
/-- A protobuf field path: lower-case names joined by dots, no expansion. -/
def Dotted (bs : List Std.U8) : Prop := ∀ part ∈ bs.splitOn period, Component part

theorem dotted (bs : Slice Std.U8) (safe : bs.val.length + 1 < UScalarTy.Usize.size) : Tests (dotted_path bs) (Dotted bs.val) := by
  rw [dotted_path, Primitives.slice_is_empty_exact, bind_ok]
  by_cases empty : bs.val = []
  · rw [ite_eq_left (decide_eq_true empty)]
    exact ⟨false, rfl, by simp [Dotted, empty, List.splitOn_nil, Component]⟩
  rw [ite_eq_right (by simp [empty])]
  let part : Section Unit := fun _ chunk _ o => (o = some () ↔ Component chunk)
  have fixed {last chunk a b} (h : part last chunk () a) (g : part last chunk () b) : a = b := by
    cases a <;> cases b <;> simp_all [part]
  let encode : Option Unit → Bool := Option.isSome
  have law : SplitLaw bs period part (fun _ start i => (start, i)) encode (fun s => dotted_path_loop.body bs s.1 s.2) (fun _ _ => True) := {
    skip := fun _ start i j x _ _ here next other => by
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp here
      have a : i ≤ bs.len := by change i.val ≤ bs.len.val; rw [Slice.len_val]; omega
      have b : ¬ i = bs.len := fun h => by have := congrArg UScalar.val h; rw [Slice.len_val] at this; omega
      have c : ¬ x = (⟨46, by decide⟩ : Std.U8) := other
      simp only [dotted_path_loop.body, a, b, ite_true, ite_false, Slice.index_usize_of_lt _ _ lt, e, c, bind_ok, advance_known i j next]
    split := fun _ start i j _ le next at_ => by
      have inside : i.val ≤ bs.val.length := by
        rcases at_ with h | h
        · omega
        · obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h; omega
      have a : i ≤ bs.len := by change i.val ≤ bs.len.val; rw [Slice.len_val]; omega
      obtain ⟨_, tail, n, chunk, _, r₁, r₂, r₃, e⟩ := piece_cut le inside
      obtain ⟨b, run, iff⟩ := component chunk
      have shape : dotted_path_loop.body bs start i = .ok (if b = true then .cont (j, j) else .done false) := by
        by_cases h : i = bs.len
        · simp only [dotted_path_loop.body, a, ite_true, ite_eq_left h, r₁, r₂, r₃, run, bind_ok, advance_known i j next]
          cases b <;> rfl
        · have here := at_.resolve_left fun e => h (UScalar.val_inj (e.trans (Slice.len_val _).symm))
          obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp here
          have dot : bs.val[i.val] = (⟨46, by decide⟩ : Std.U8) := e
          simp only [dotted_path_loop.body, a, h, ite_true, ite_false, Slice.index_usize_of_lt _ _ lt, dot, bind_ok, r₁, r₂, r₃, run, advance_known i j next]
          cases b <;> rfl
      have reads : part (decide (i.val = bs.val.length)) (piece bs.val start.val i.val) () (if b = true then some () else none) := by
        rw [← e]; cases b <;> simp [part, ← iff]
      intro chunk' parse
      refine ⟨⟨_, _, shape, ?_, fun o' => ⟨fun h => fixed (last := decide (i.val = bs.val.length)) (chunk := piece bs.val start.val i.val) h reads, fun h => h ▸ reads⟩⟩, fun _ _ => trivial⟩
      cases b
      · exact .failed (next := j) (atPos := fun (_ : Unit) start i => (start, i))
      · exact .added (next := j) (t := ()) (atPos := fun (_ : Unit) start i => (start, i))
    finish := fun _ i _ e => by
      have a : ¬ i ≤ bs.len := by change ¬ i.val ≤ bs.len.val; rw [Slice.len_val]; omega
      simp only [dotted_path_loop.body, a, ite_false]; rfl }
  obtain ⟨r, o, run, rfl, only⟩ := law.exact (fuel := LoopBound.steps ((⟨0, by decide⟩, ⟨0, by decide⟩) : Std.Usize × Std.Usize)) () trivial (by change _ < _; simp only [LoopBound.steps]; omega) safe
  refine ⟨_, run, ?_⟩
  suffices ∀ xs u o, Sections part xs u o → (encode o = true ↔ ∀ c ∈ xs, Component c) from this _ _ _ ((only o).mpr rfl)
  intro xs u o h
  induction h with
  | nil => simp [encode]
  | fail bad =>
    refine ⟨fun h => (by cases h), fun all => ?_⟩
    cases bad.mpr (all _ (by simp))
  | next good _ ih => rw [ih]; simp [good.mp rfl]

/-! ## The query string -/

def equals : Std.U8 := ⟨61, by decide⟩
def ampersand : Std.U8 := ⟨38, by decide⟩

/-- `key=value`. Without `=` the value is empty. -/
structure QueryPair (raw : List Std.U8) (p : Str × Str) : Prop where
  spelled : ∃ key value, Cut raw equals key value ∧ Decoded true key p.1.bytes.val ∧ Decoded true (value.getD []) p.2.bytes.val
  named : Dotted p.1.bytes.val
  text : Utf8Valid p.1.bytes.val ∧ Utf8Valid p.2.bytes.val

theorem QueryPair.unique {raw p q} (h : QueryPair raw p) (g : QueryPair raw q) : p = q := by
  obtain ⟨k, v, c, d, e⟩ := h.spelled
  obtain ⟨k', v', c', d', e'⟩ := g.spelled
  obtain ⟨rfl, rfl⟩ := c.unique c'
  exact Prod.ext (NameParse.str_ext (d.unique d')) (NameParse.str_ext (e.unique e'))

private theorem owned (v : alloc.vec.Vec Std.U8) : ∃ r, alloc.string.String.from_utf8 v = .ok r ∧
    match r with | .Ok t => t.bytes.val = v.val ∧ Utf8Valid v.val | .Err _ => ¬ Utf8Valid v.val :=
  total (BindingReads.owned_parse v) trivial

theorem query_pair (raw : Slice Std.U8) (start i : Std.Usize) (out : alloc.vec.Vec (Str × Str)) (le : start.val ≤ i.val) (inside : i.val ≤ raw.val.length)
    (safe : raw.val.length + 1 < UScalarTy.Usize.size) (few : out.val.length + 1 < UScalarTy.Usize.size) :
    ∃ o, parse_query_pair raw start i out = .ok (match o with | none => (false, out) | some t => (true, t)) ∧
      Appended QueryPair (piece raw.val start.val i.val) out o := by
  obtain ⟨_, tail, n, chunk, _, r₁, r₂, r₃, whole⟩ := piece_cut le inside
  obtain ⟨j, r₄, first⟩ := find_byte_first chunk equals
  obtain ⟨key, rest, r₅, hk, hr⟩ := split_bytes chunk j first.1
  have cut := first.cut
  rw [whole] at cut
  have short : chunk.val.length ≤ raw.val.length := by rw [whole]; exact piece_length
  have keyShort : key.val.length ≤ chunk.val.length := by rw [hk]; simp only [List.length_take]; omega
  -- The value, whichever way it is written.
  obtain ⟨value, given, runs⟩ : ∃ value : Slice Std.U8, value.val = (if j.val < chunk.val.length then some (chunk.val.drop (j.val + 1)) else none).getD [] ∧
      ∀ {γ : Type} (no : Result γ) (yes : alloc.vec.Vec Std.U8 → Result γ),
        (do let b ← core.slice.Slice.is_empty rest
            if b then yes (alloc.vec.Vec.new Std.U8) else
              let (_, val_raw) ← core.slice.Slice.split_at rest (⟨1, by decide⟩ : Std.Usize)
              let o1 ← percent_decode val_raw true
              match o1 with | none => no | some v => yes v) =
        (percent_decode value true >>= fun o => match o with | none => no | some v => yes v) := by
    by_cases more : j.val < chunk.val.length
    · obtain ⟨_, value, r, _, hv⟩ := split_bytes rest ⟨1, by decide⟩ (by rw [hr, List.length_drop]; change 1 ≤ _; omega)
      refine ⟨value, by rw [ite_eq_left more, hv, hr, List.drop_drop]; rfl, fun no yes => ?_⟩
      have some_ : decide (rest.val = []) = false := by simp [hr]; omega
      rw [Primitives.slice_is_empty_exact, bind_ok, some_]
      simp only [Bool.false_eq_true, ite_false, r, bind_ok]
    · refine ⟨alloc.vec.Vec.new Std.U8, by rw [ite_eq_right more]; rfl, fun no yes => ?_⟩
      have none_ : decide (rest.val = []) = true := by simp [hr]; omega
      rw [Primitives.slice_is_empty_exact, bind_ok, none_]
      obtain ⟨o, r, l⟩ := percent_decode_finds (alloc.vec.Vec.new Std.U8) true (by decide)
      rw [r, (l (alloc.vec.Vec.new _)).mpr .nil]; rfl
  have valueShort : value.val.length ≤ chunk.val.length := by
    rw [given]; split <;> simp only [Option.getD_some, Option.getD_none, List.length_drop, List.length_nil] <;> omega
  obtain ⟨ok_, rk, lk⟩ := percent_decode_finds key true (by omega)
  obtain ⟨ov, rv, lv⟩ := percent_decode_finds value true (by omega)
  have shape : parse_query_pair raw start i out = (match ok_ with
      | none => Result.ok (false, out)
      | some key => percent_decode value true >>= fun o => match o with
        | none => Result.ok (false, out)
        | some v => do
          let b1 ← dotted_path (alloc.vec.Vec.deref key)
          if b1 then
            let r ← alloc.string.String.from_utf8 key
            match r with
            | .Ok key_text =>
              let r1 ← alloc.string.String.from_utf8 v
              match r1 with
              | .Ok value_text => let out1 ← alloc.vec.Vec.push out (key_text, value_text); Result.ok (true, out1)
              | .Err _ => Result.ok (false, out)
            | .Err _ => Result.ok (false, out)
          else Result.ok (false, out)) := by
    have r₄' : find_byte chunk (⟨61, by decide⟩ : Std.U8) = .ok j := r₄
    simp only [parse_query_pair, r₁, r₂, r₃, r₄', r₅, rk, bind_ok]
    cases ok_ with
    | none => rfl
    | some key => exact Eq.trans rfl (runs _ _)
  have none' (no : ∀ p, ¬ QueryPair (piece raw.val start.val i.val) p) : Appended QueryPair (piece raw.val start.val i.val) out none :=
    fun t => ⟨fun h => (by cases h), fun ⟨p, h, _⟩ => (no p h).elim⟩
  have parts {p} (h : QueryPair (piece raw.val start.val i.val) p) : Decoded true key.val p.1.bytes.val ∧ Decoded true value.val p.2.bytes.val := by
    obtain ⟨k, v, c, d, e⟩ := h.spelled
    obtain ⟨rfl, rfl⟩ := cut.unique c
    rw [whole] at hk given
    exact ⟨by rw [hk]; exact d, by rw [given]; exact e⟩
  rw [shape]
  cases ok_ with
  | none => exact ⟨none, rfl, none' fun p h => by cases (lk p.1.bytes).mpr (parts h).1⟩
  | some key' =>
  have dk := (lk key').mp rfl
  simp only [rv, bind_ok]
  cases ov with
  | none => exact ⟨none, rfl, none' fun p h => by cases (lv p.2.bytes).mpr (parts h).2⟩
  | some value' =>
  have dv := (lv value').mp rfl
  have same {p} (h : QueryPair (piece raw.val start.val i.val) p) : p.1.bytes.val = key'.val ∧ p.2.bytes.val = value'.val :=
    ⟨(parts h).1.unique dk, (parts h).2.unique dv⟩
  obtain ⟨b, rb, ib⟩ := dotted key' (by have := dk.length; omega)
  simp only [alloc.vec.Vec.deref_eq, rb, bind_ok]
  cases b with
  | false => exact ⟨none, rfl, none' fun p h => by have := ib.mpr ((same h).1 ▸ h.named); cases this⟩
  | true =>
  obtain ⟨rk', runk, owk⟩ := owned key'
  obtain ⟨rv', runv, owv⟩ := owned value'
  simp only [ite_true, runk, bind_ok]
  cases rk' with
  | Err _ => exact ⟨none, rfl, none' fun p h => owk ((same h).1 ▸ h.text.1)⟩
  | Ok k =>
  simp only [runv, bind_ok]
  cases rv' with
  | Err _ => exact ⟨none, rfl, none' fun p h => owv ((same h).2 ▸ h.text.2)⟩
  | Ok v =>
  simp only [alloc.vec.Vec.push_of_lt out (k, v) few, bind_ok]
  have pair : QueryPair (piece raw.val start.val i.val) (k, v) := by
    refine ⟨⟨_, _, cut, ?_, ?_⟩, by rw [owk.1]; exact ib.mp rfl, by rw [owk.1]; exact owk.2, by rw [owv.1]; exact owv.2⟩
    · rw [owk.1, ← whole, ← hk]; exact dk
    · rw [owv.1, ← whole, ← given]; exact dv
  refine ⟨some ⟨out.val ++ [(k, v)], by simpa using few⟩, rfl, fun t => ⟨fun h => by cases h; exact ⟨_, pair, rfl⟩, fun ⟨p, h, e⟩ => ?_⟩⟩
  cases h.unique pair
  exact congrArg some (Slice.val_inj e.symm)

/-- Every `&`-separated piece is a pair. An absent query has none. -/
def Query (raw : List Std.U8) (ps : List (Str × Str)) : Prop :=
  if raw = [] then ps = [] else List.Forall₂ QueryPair (raw.splitOn ampersand) ps

theorem query_finds (raw : Slice Std.U8) (safe : raw.val.length + 1 < UScalarTy.Usize.size) :
    Finds (query_pairs raw) (fun v => Query raw.val v.val) := by
  rw [query_pairs, Primitives.slice_is_empty_exact, bind_ok]
  by_cases empty : raw.val = []
  · rw [ite_eq_left (decide_eq_true empty)]
    exact .some fun v => by rw [Query, ite_eq_left empty]; exact ⟨fun h => Slice.val_inj h, fun h => h ▸ rfl⟩
  rw [ite_eq_right (by simp [empty])]
  refine (collects (Q := fun _ => QueryPair) (body := fun s => query_pairs_loop.body raw s.1 s.2.1 s.2.2) raw ampersand safe ?_ ?_ ?_
    (fuel := LoopBound.steps ((alloc.vec.Vec.new _, ⟨0, by decide⟩, ⟨0, by decide⟩) : Collecting (Str × Str))) (by simp only [LoopBound.steps]; omega)).same
    fun v => by rw [Query, ite_eq_right empty, lined_plain]
  · intro out start i j x here next other
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp here
    have a : i ≤ raw.len := by change i.val ≤ raw.len.val; rw [Slice.len_val]; omega
    have b : ¬ i = raw.len := fun h => by have := congrArg UScalar.val h; rw [Slice.len_val] at this; omega
    have c : ¬ x = (⟨38, by decide⟩ : Std.U8) := other
    simp only [query_pairs_loop.body, a, b, ite_true, ite_false, Slice.index_usize_of_lt _ _ lt, e, c, bind_ok, advance_known i j next]
  · intro out start i j le inside next at_ grown
    have a : i ≤ raw.len := by change i.val ≤ raw.len.val; rw [Slice.len_val]; omega
    obtain ⟨o, run, reads⟩ := query_pair raw start i out le inside safe (by omega)
    refine ⟨o, ?_, reads⟩
    by_cases h : i = raw.len
    · simp only [query_pairs_loop.body, a, ite_true, ite_eq_left h, run, bind_ok]
      cases o <;> simp only [Bool.false_eq_true, ite_true, ite_false, advance_known i j next, bind_ok]
    · have here := at_.resolve_left fun e => h (UScalar.val_inj (e.trans (Slice.len_val _).symm))
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp here
      have amp : raw.val[i.val] = (⟨38, by decide⟩ : Std.U8) := e
      simp only [query_pairs_loop.body, a, h, ite_true, ite_false, Slice.index_usize_of_lt _ _ lt, amp, bind_ok, run]
      cases o <;> simp only [Bool.false_eq_true, ite_true, ite_false, advance_known i j next, bind_ok]
  · intro out i e
    have a : ¬ i ≤ raw.len := by change ¬ i.val ≤ raw.len.val; rw [Slice.len_val]; omega
    simp only [query_pairs_loop.body, a, ite_false]

#print axioms collects
#print axioms dotted
#print axioms query_finds
end AuthzProof.Transcoding
