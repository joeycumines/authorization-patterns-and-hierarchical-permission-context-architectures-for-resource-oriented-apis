module
public import AuthzProof.Canonical
public import AuthzProof.Text

/-! The writer of a descriptor version spells the catalog.

    `Writes f s` says that the call `f` writes what the script `s` does, from
    any state that a script can reach. A state's tables hold the texts and the
    types of its book, and there are no more of either than bytes written. So
    nothing overflows while the whole spelling is short enough to digest. -/

@[expose] public section
open Aeneas.Bounded authz
open descriptor.schema (table.Table)
open server.etag (Canonical.number Canonical.text)
namespace AuthzProof.Canonical
open ContextProto (varint varint_adds digits_varint extend_adds varint_some)
open NameTables (Named Numbers insert_known insert_new)

abbrev State := server.etag.Canonical

/-- Shorter than this, no number that the writer or its digest handles overflows. -/
def most : Nat := 2 ^ 59

structure Holds (c : State) (out : Bytes) (b : Book) : Prop where
  bytes : c.bytes.val = out
  texts : Numbers c.texts b.texts
  reached : Numbers c.reached b.types
  types : c.types.val.map (·.bytes.val) = b.types
  few : b.texts.length ≤ out.length
  fewer : b.types.length ≤ out.length
  small : ∀ t ∈ b.texts, t.length ≤ out.length

def Writes (f : State → Result State) (s : Script) : Prop :=
  ∀ c out b, Holds c out b → (out ++ (s b).1).length < most → ∃ c', f c = .ok c' ∧ Holds c' (out ++ (s b).1) (s b).2

theorem Writes.seq {f g : State → Result State} {s t : Script} (hf : Writes f s) (hg : Writes g t) : Writes (fun c => do let a ← f c; g a) (s ≫ t) := by
  intro c out b h room
  simp only [Canonical.seq, ← List.append_assoc] at room ⊢
  obtain ⟨a, run, ha⟩ := hf c out b h (by simp only [List.length_append] at room ⊢; omega)
  obtain ⟨d, run', hd⟩ := hg a _ _ ha room
  exact ⟨d, by rw [run, bind_ok, run'], hd⟩

theorem writes_skip : Writes (fun c => .ok c) skip := fun c out b h _ => ⟨c, rfl, by simpa [skip] using h⟩

private theorem word_added {c : State} {out b} (h : Holds c out b) (n : Std.Usize) (room : (out ++ varint n.val).length < most) :
    ∃ v, wire.put_varint c.bytes (UScalar.cast .U64 n) = .ok v ∧ v.val = out ++ varint n.val := by
  have same : (UScalar.cast .U64 n).val = n.val := UScalar.cast_val_of_bits_le n (by decide)
  have fits : (out ++ varint n.val).length < UScalarTy.Usize.size := Nat.lt_trans room (by decide)
  exact ⟨⟨out ++ varint n.val, fits⟩, (varint_adds _ (digits_varint _) _ _).mpr (by rw [h.bytes, same]), rfl⟩

theorem writes_number (n : Std.Usize) : Writes (fun c => server.etag.Canonical.number c n) (number n.val) := by
  intro c out b h room
  obtain ⟨v, run, eq⟩ := word_added h n room
  have grown : out.length ≤ (out ++ varint n.val).length := by simp
  refine ⟨{ c with bytes := v }, by simp only [server.etag.Canonical.number, lift, bind_ok, run], eq, h.texts, h.reached, h.types,
    Nat.le_trans h.few grown, Nat.le_trans h.fewer grown, fun t m => Nat.le_trans (h.small t m) grown⟩

theorem writes_text (t : Slice Std.U8) : Writes (fun c => server.etag.Canonical.text c t) (text t.val) := by
  intro c out b h room
  unfold text at room ⊢
  by_cases old : t.val ∈ b.texts
  · simp only [old, ite_true] at room ⊢
    have at_ := List.idxOf_lt_length_iff.mpr old
    have fits : b.texts.idxOf t.val < UScalarTy.Usize.size := by
      have := h.few
      simp only [List.length_append] at room
      exact Nat.lt_trans (by omega : _ < most) (by decide)
    have run := Table.insert_known h.texts.1 t (i := ⟨b.texts.idxOf t.val, fits⟩) (by
      rw [h.texts.2, List.getElem?_eq_getElem at_, List.getElem_idxOf])
    obtain ⟨c', run', h'⟩ := writes_number ⟨b.texts.idxOf t.val, fits⟩ c out b h room
    refine ⟨c', ?_, h'⟩
    simp only [server.etag.Canonical.text, run, bind_ok, Bool.false_eq_true, ite_false, run']
  · simp only [old, ite_false] at room ⊢
    have limit : 10 * most < UScalarTy.Usize.size := by decide
    have few := h.few
    simp only [List.length_append] at room
    obtain ⟨i, table, run, count, grown, holds⟩ := Table.insert_new h.texts.1 t (h.texts.2 ▸ old) (by rw [h.texts.2]; omega) (by omega)
    rw [h.texts.2] at count grown
    have total : (out ++ varint i.val).length + (varint t.val.length).length + t.val.length < most := by rw [count, List.length_append]; omega
    obtain ⟨v, one, eq⟩ := word_added h i (by omega)
    let c1 : State := { c with texts := table, bytes := v }
    have len : t.len.val = t.val.length := Slice.len_val t
    have same : (UScalar.cast .U64 t.len).val = t.val.length := (UScalar.cast_val_of_bits_le _ (by decide)).trans len
    let w : alloc.vec.Vec Std.U8 := ⟨v.val ++ varint t.val.length, by rw [eq, List.length_append]; exact Nat.lt_trans (by omega : _ < most) (by decide)⟩
    have two : wire.put_varint v (UScalar.cast .U64 t.len) = .ok w := (varint_adds _ (same ▸ digits_varint t.val.length) _ _).mpr rfl
    let u : alloc.vec.Vec Std.U8 := ⟨w.val ++ t.val, by
      simp only [w, eq, List.length_append] at total ⊢; exact Nat.lt_trans (by omega : _ < most) (by decide)⟩
    have three : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 w t = .ok u := (extend_adds t _ _).mpr rfl
    have written : u.val = out ++ (varint b.texts.length ++ (varint t.val.length ++ t.val)) := by
      simp only [u, w, eq, count, List.append_assoc]
    have pos : 0 < (varint b.texts.length).length := List.length_pos_iff.mpr (varint_some _)
    refine ⟨{ c with texts := table, bytes := u }, ?_, written, ⟨holds, grown⟩, h.reached, h.types, ?_, ?_, fun s m => ?_⟩
    · simp only [server.etag.Canonical.text, run, bind_ok, server.etag.Canonical.number, lift, one, ite_true, two, three]
    · simp only [List.length_append, List.length_singleton]; omega
    · have := h.fewer; simp only [List.length_append]; omega
    · simp only [List.length_append]
      rcases List.mem_append.mp m with old | new
      · have := h.small s old; omega
      · rw [List.mem_singleton.mp new]; omega

theorem writes_word (t : Str) : Writes (fun c => do let s ← alloc.string.String.as_bytes t; server.etag.Canonical.text c s) (word t) := writes_text t.bytes

theorem writes_flag (x : Bool) : Writes (fun c => server.etag.Canonical.flag c x) (flag x) := by
  have := writes_number (UScalar.cast_fromBool .Usize x)
  have same : (UScalar.cast_fromBool .Usize x).val = x.toNat := by cases x <;> rfl
  rw [same] at this
  exact this

/-! ## Names -/

private theorem cut_here {p s : Bytes} (after : ∀ b ∈ s, stop b = false) (before : ∀ b, p.getLast? = some b → stop b = true) :
    qualifier (p ++ s) = p ∧ last (p ++ s) = s := by
  have run : ∀ x ∈ s.reverse, (!stop x) = true := fun x m => by simp [after x (List.mem_reverse.mp m)]
  have halt : (p.reverse.takeWhile fun b => !stop b) = [] ∧ (p.reverse.dropWhile fun b => !stop b) = p.reverse := by
    rcases List.eq_nil_or_concat p with rfl | ⟨q, b, rfl⟩
    · simp
    · have := before b (by simp)
      simp [this]
  constructor
  · rw [qualifier, List.reverse_append, List.dropWhile_append_of_pos run, halt.2, List.reverse_reverse]
  · rw [last, List.reverse_append, List.takeWhile_append_of_pos run, halt.1, List.append_nil, List.reverse_reverse]

private theorem scanned (bytes : Slice Std.U8) (short : 2 * bytes.val.length < UScalarTy.Usize.size) :
    ∃ e : Std.Usize, server.etag.Canonical.name_loop bytes bytes.len = .ok e ∧ e.val ≤ bytes.val.length ∧
      qualifier bytes.val = bytes.val.take e.val ∧ last bytes.val = bytes.val.drop e.val := by
  suffices ∀ k (e : Std.Usize), e.val = k → k ≤ bytes.val.length → (∀ b ∈ bytes.val.drop k, stop b = false) →
      ∃ n f, n ≤ k + 1 ∧ Runs (fun e => server.etag.Canonical.name_loop.body bytes e) e n (.ok f) ∧ f.val ≤ bytes.val.length ∧
        qualifier bytes.val = bytes.val.take f.val ∧ last bytes.val = bytes.val.drop f.val by
    obtain ⟨n, f, le, run, rest⟩ := this bytes.val.length bytes.len (Slice.len_val _) (Nat.le_refl _) (by simp)
    have len : bytes.len.val = bytes.val.length := Slice.len_val _
    exact ⟨f, run.iterate_eq (Nat.le_trans le (by change _ ≤ UScalarTy.Usize.size - bytes.len.val; omega)), rest⟩
  have found {e : Std.Usize} (le : e.val ≤ bytes.val.length) (after : ∀ b ∈ bytes.val.drop e.val, stop b = false)
      (before : ∀ b, (bytes.val.take e.val).getLast? = some b → stop b = true) :
      qualifier bytes.val = bytes.val.take e.val ∧ last bytes.val = bytes.val.drop e.val := by
    have := cut_here after before
    rwa [List.take_append_drop] at this
  intro k
  induction k with
  | zero =>
    intro e at_ le after
    have halt : ¬ e > (⟨0, by decide⟩ : Std.Usize) := by change ¬ 0 < e.val; omega
    rw [← at_] at after
    exact ⟨1, e, Nat.le_refl _, .done (by simp only [server.etag.Canonical.name_loop.body, halt, ite_false]), by omega, found (by omega) after (by simp [at_])⟩
  | succ k ih =>
    intro e at_ le after
    have go : e > (⟨0, by decide⟩ : Std.Usize) := by change 0 < e.val; omega
    let i : Std.Usize := ⟨k, by have := bytes.bound; omega⟩
    have sub : e - (⟨1, by decide⟩ : Std.Usize) = Result.ok i := UScalar.sub_eq_ok_iff.mpr (by change k + 1 = e.val; omega)
    have lt : i.val < bytes.val.length := by change k < _; omega
    have read := Slice.index_usize_of_lt bytes i lt
    have tail : bytes.val.drop k = bytes.val[k] :: bytes.val.drop (k + 1) := List.drop_eq_getElem_cons lt
    have lastly : (bytes.val.take e.val).getLast? = some bytes.val[k] := by
      have : bytes.val.take (k + 1) = bytes.val.take k ++ [bytes.val[k]] := List.take_succ_eq_append_getElem lt
      rw [at_, this, List.getLast?_append]; rfl
    by_cases dot : bytes.val[k].val = 46
    · have same : (bytes.val[i.val] != (⟨46, by decide⟩ : Std.U8)) = false := bne_eq_false_iff_eq.mpr (UScalar.val_inj dot)
      refine ⟨1, e, by omega, .done ?_, by omega, found (by omega) (at_ ▸ after) fun b hb => ?_⟩
      · simp only [server.etag.Canonical.name_loop.body, go, ite_true, sub, bind_ok, read, same, Bool.false_eq_true, ite_false]
      · rw [lastly] at hb; cases hb; simp [stop, dot]
    · have other : (bytes.val[i.val] != (⟨46, by decide⟩ : Std.U8)) = true := bne_iff_ne.mpr fun h => dot (congrArg UScalar.val h)
      by_cases slash : bytes.val[k].val = 47
      · have same : (bytes.val[i.val] != (⟨47, by decide⟩ : Std.U8)) = false := bne_eq_false_iff_eq.mpr (UScalar.val_inj slash)
        refine ⟨1, e, by omega, .done ?_, by omega, found (by omega) (at_ ▸ after) fun b hb => ?_⟩
        · simp only [server.etag.Canonical.name_loop.body, go, ite_true, sub, bind_ok, read, other, same, Bool.false_eq_true, ite_false]
        · rw [lastly] at hb; cases hb; simp [stop, slash]
      · have other' : (bytes.val[i.val] != (⟨47, by decide⟩ : Std.U8)) = true := bne_iff_ne.mpr fun h => slash (congrArg UScalar.val h)
        obtain ⟨n, f, le', run, rest⟩ := ih i rfl (by omega) (by
          intro b m
          rw [tail] at m
          rcases List.mem_cons.mp m with rfl | m
          · simp [stop, dot, slash]
          · exact after b m)
        refine ⟨n + 1, f, by omega, .cont ?_ run, rest⟩
        simp only [server.etag.Canonical.name_loop.body, go, ite_true, sub, bind_ok, read, other, other']

private theorem text_small {b : Book} {n : Nat} (t : Bytes) (small : ∀ s ∈ b.texts, s.length ≤ n) :
    t.length ≤ n + (text t b).1.length ∧ ∀ s ∈ (text t b).2.texts, s.length ≤ n + (text t b).1.length := by
  unfold text
  split
  · rename_i old
    exact ⟨Nat.le_trans (small t old) (Nat.le_add_right ..), fun s m => Nat.le_trans (small s m) (Nat.le_add_right ..)⟩
  · simp only [List.length_append]
    refine ⟨by omega, fun s m => ?_⟩
    rcases List.mem_append.mp m with old | new
    · have := small s old; omega
    · rw [List.mem_singleton.mp new]; omega

/-- A name that has been written is short, whether or not its text was new. -/
theorem title_short {c out b} (h : Holds c out b) (t : Bytes) (room : (out ++ (name t b).1).length < most) : t.length < 2 * most := by
  obtain ⟨one, rest⟩ := text_small (qualifier t) h.small
  obtain ⟨two, _⟩ := text_small (last t) rest
  have size := congrArg List.length (cut t)
  simp only [name, Canonical.seq, List.length_append] at room size
  omega

theorem writes_title (t : Str) : Writes (fun c => server.etag.Canonical.name c t) (title t) := by
  refine fun c out b h room => ?_
  have short := title_short h t.bytes.val room
  have limit : 4 * most < UScalarTy.Usize.size := by decide
  obtain ⟨e, run, le, q, l⟩ := scanned t.bytes (by omega)
  obtain ⟨left, right, split, whole, size⟩ := split_at_spec t.bytes e le
  obtain ⟨hl, hr⟩ := List.append_inj (whole.trans (List.take_append_drop e.val _).symm) (by rw [size, List.length_take, Nat.min_eq_left le])
  have := (writes_text left).seq (writes_text right)
  rw [hl, hr, ← q, ← l] at this
  obtain ⟨c', go, h'⟩ := this c out b h room
  exact ⟨c', by simpa only [server.etag.Canonical.name, textAsBytes, bind_ok, run, split] using go, h'⟩

private theorem text_some (t : Bytes) (b : Book) : 0 < (text t b).1.length := by
  unfold text
  split
  · exact List.length_pos_iff.mpr (varint_some _)
  · simp only [List.length_append]
    have := List.length_pos_iff.mpr (varint_some b.texts.length); omega

/-- The name of a type is written in every place, and noted once. -/
theorem writes_referred (t : Str) : Writes (fun c => do let a ← server.etag.Canonical.name c t; server.etag.Canonical.reach a t) (referred t) := by
  intro c out b h room
  have limit : 32 * most ≤ UScalarTy.Usize.size := by decide
  have pos : 1000 < most := by decide
  have room : (out ++ (title t b).1).length < most := by simpa [referred, Canonical.seq, reach] using room
  have short := title_short h t.bytes.val room
  obtain ⟨d, run, hd⟩ := writes_title t c out b h room
  have grown : b.types.length + 1 ≤ (out ++ (title t b).1).length := by
    have : 0 < (title t b).1.length := by
      simp only [title, name, Canonical.seq, List.length_append]
      have := text_some (qualifier t.bytes.val) b; omega
    have := h.fewer
    simp only [List.length_append]; omega
  have same : (title t b).2.types = b.types := by
    simp only [title, name, Canonical.seq, text]
    repeat' split
    all_goals rfl
  simp only [referred, Canonical.seq, reach, List.append_nil, run, bind_ok]
  have few := hd.fewer
  by_cases old : t.bytes.val ∈ (title t b).2.types
  · obtain ⟨i, known⟩ := insert_known hd.reached t.bytes old
    exact ⟨d, by simp [server.etag.Canonical.reach, textAsBytes, known], by simpa only [old, ite_true] using hd⟩
  · obtain ⟨i, table, new, num⟩ := insert_new hd.reached t.bytes old (by omega) (by unfold Table.Short; omega)
    have count : d.types.val.length = (title t b).2.types.length := by rw [← hd.types, List.length_map]
    have push := alloc.vec.Vec.push_of_lt d.types t (by omega)
    refine ⟨{ d with reached := table, types := ⟨d.types.val ++ [t], by simp only [List.length_append, List.length_singleton]; omega⟩ },
      by simp [server.etag.Canonical.reach, textAsBytes, new, textClone, push], ?_⟩
    simp only [old, ite_false]
    exact ⟨hd.bytes, hd.texts, num, by simp [hd.types], hd.few, by simp only [same, List.length_append, List.length_singleton] at grown ⊢; exact grown, hd.small⟩

/-! ## Lists -/

open core.slice.iter (Iter)

theorem Writes.each {α : Type} {body : Iter α → State → Result (ControlFlow (Iter α × State) State)} {f : α → State → Result State} {s : α → Script}
    (nil : ∀ c, body ⟨[]⟩ c = .ok (.done c)) (cons : ∀ x xs c, body ⟨x :: xs⟩ c = do let d ← f x c; .ok (.cont (⟨xs⟩, d))) :
    ∀ xs : List α, (∀ x ∈ xs, Writes (f x) (s x)) → Writes (fun c => loop (fun (z : Iter α × State) => body z.1 z.2) (⟨xs⟩, c)) (Canonical.each s xs) := by
  suffices ∀ xs : List α, (∀ x ∈ xs, Writes (f x) (s x)) → ∀ c out b, Holds c out b → (out ++ (Canonical.each s xs b).1).length < most →
      ∃ d, Runs (fun (z : Iter α × State) => body z.1 z.2) (⟨xs⟩, c) (xs.length + 1) (.ok d) ∧ Holds d (out ++ (Canonical.each s xs b).1) (Canonical.each s xs b).2 from
    fun xs w c out b h room => let ⟨d, run, hd⟩ := this xs w c out b h room; ⟨d, run.iterate_eq (Nat.le_refl _), hd⟩
  intro xs
  induction xs with
  | nil => exact fun _ c out b h _ => ⟨c, .done (nil c), by simpa [Canonical.each, skip] using h⟩
  | cons x xs ih =>
    intro w c out b h room
    simp only [Canonical.each, Canonical.seq, ← List.append_assoc] at room ⊢
    obtain ⟨d, run, hd⟩ := w x List.mem_cons_self c out b h (by simp only [List.length_append] at room ⊢; omega)
    obtain ⟨e, runs, he⟩ := ih (fun y m => w y (List.mem_cons_of_mem _ m)) d _ _ hd room
    exact ⟨e, .cont (by simp only [cons, run, bind_ok]) runs, he⟩

/-- A list writes its length, then each item. -/
theorem Writes.many {α : Type} {body : Iter α → State → Result (ControlFlow (Iter α × State) State)} {f : α → State → Result State} {s : α → Script}
    (nil : ∀ c, body ⟨[]⟩ c = .ok (.done c)) (cons : ∀ x xs c, body ⟨x :: xs⟩ c = do let d ← f x c; .ok (.cont (⟨xs⟩, d)))
    (xs : Slice α) (w : ∀ x ∈ xs.val, Writes (f x) (s x)) :
    Writes (fun c => do let d ← server.etag.Canonical.number c xs.len; loop (fun (z : Iter α × State) => body z.1 z.2) (⟨xs.val⟩, d)) (Canonical.many s xs.val) := by
  have := (writes_number xs.len).seq (Writes.each nil cons xs.val w)
  rwa [Slice.len_val] at this

theorem writes_list (xs : Slice Str) : Writes (fun c => server.etag.Canonical.list c xs) (many word xs.val) := by
  have := Writes.many (body := server.etag.Canonical.list_loop.body) (f := fun (t : Str) c => server.etag.Canonical.text c t.bytes) (s := word)
    (fun c => by simp only [server.etag.Canonical.list_loop.body, core.slice.iter.IteratorSliceIter.next_nil, bind_ok])
    (fun x xs c => by simp only [server.etag.Canonical.list_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, textAsBytes]) xs fun t _ => writes_text t.bytes
  exact this

theorem writes_none (s : α → Script) : Writes (fun c => server.etag.Canonical.number c ⟨0, by decide⟩) (optional s none) := writes_number ⟨0, by decide⟩

theorem writes_some {f : State → Result State} {s : α → Script} {x : α} (w : Writes f (s x)) :
    Writes (fun c => do let d ← server.etag.Canonical.number c ⟨1, by decide⟩; f d) (optional s (some x)) := (writes_number ⟨1, by decide⟩).seq w

theorem writes_option (x : Option Str) : Writes (fun c => server.etag.Canonical.option c x) (optional word x) := by
  cases x with
  | none => exact writes_none word
  | some t => exact writes_some (writes_word t)

/-! ## Patterns -/

private theorem intercalate_snoc (xs : List Bytes) (y : Bytes) (z : Std.U8) (ne : xs ≠ []) :
    [z].intercalate (xs ++ [y]) = [z].intercalate xs ++ (z :: y) := by
  induction xs with
  | nil => exact absurd rfl ne
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.intercalate, List.intersperse]
    | cons w xs =>
      have := ih (by simp)
      simp only [List.cons_append, List.intercalate_cons_cons, List.append_assoc] at this ⊢
      rw [this]

private theorem intercalate_front (z : Std.U8) : ∀ ys xs : List Bytes, ([z].intercalate xs).length ≤ ([z].intercalate (xs ++ ys)).length
  | [], xs => by simp
  | y :: ys, xs => by
    have next := intercalate_front z ys (xs ++ [y])
    rw [List.append_assoc, List.singleton_append] at next
    refine Nat.le_trans ?_ next
    cases xs with
    | nil => simp
    | cons x xs => rw [intercalate_snoc _ _ _ (by simp), List.length_append]; exact Nat.le_add_right ..

private theorem deref_same (t : Str) : alloc.string.String.deref t = .ok t := rfl

theorem spelled (p : domain.Pattern) (room : (pattern p).length < UScalarTy.Usize.size) : ∃ t, domain.Pattern.spelling p = .ok t ∧ t.bytes.val = pattern p := by
  let done_ (i : Nat) : Bytes := [slash].intercalate ((p.atoms.val.take i).map atom)
  have front (i : Nat) : (done_ i).length < UScalarTy.Usize.size := by
    refine Nat.lt_of_le_of_lt ?_ room
    have := intercalate_front slash ((p.atoms.val.drop i).map atom) ((p.atoms.val.take i).map atom)
    rwa [← List.map_append, List.take_append_drop] at this
  have cap := p.atoms.bound
  have len : p.atoms.len.val = p.atoms.val.length := alloc.vec.Vec.len_val _
  suffices ∀ k (t : Str) (i : Std.Usize), i.val + k = p.atoms.val.length → t.bytes.val = done_ i.val →
      ∃ out, Runs (fun z : Str × Std.Usize => domain.Pattern.spelling_loop.body p z.1 z.2) (t, i) (k + 1) (.ok out) ∧ out.bytes.val = pattern p by
    obtain ⟨start, new, empty⟩ : ∃ t : Str, alloc.string.String.new = .ok t ∧ t.bytes.val = [] := ⟨_, rfl, rfl⟩
    obtain ⟨out, run, eq⟩ := this p.atoms.val.length start ⟨0, by decide⟩ (Nat.zero_add _) (by simp [empty, done_])
    exact ⟨out, by rw [domain.Pattern.spelling, new, bind_ok]; exact run.iterate_eq (by change _ ≤ UScalarTy.Usize.size - 0; omega), eq⟩
  intro k
  induction k with
  | zero =>
    intro t i last eq
    have stop : ¬ i < p.atoms.len := by change ¬ i.val < p.atoms.len.val; omega
    exact ⟨t, .done (by simp only [domain.Pattern.spelling_loop.body, stop, ite_false]), by
      rw [eq, show i.val = p.atoms.val.length by omega]; simp only [done_, List.take_length]; rfl⟩
  | succ k ih =>
    intro t i left eq
    have lt : i.val < p.atoms.val.length := by omega
    have go : i < p.atoms.len := by change i.val < p.atoms.len.val; omega
    let next : Std.Usize := ⟨i.val + 1, by omega⟩
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    have read := NameTables.taken (List.getElem?_eq_getElem lt)
    have whole := front (i.val + 1)
    have grown : done_ (i.val + 1) = done_ i.val ++ ((if i.val = 0 then [] else [slash]) ++ atom p.atoms.val[i.val]) := by
      simp only [done_, List.take_succ_eq_append_getElem lt, List.map_append, List.map_cons, List.map_nil]
      by_cases zero : i.val = 0
      · simp [zero, List.intercalate]
      · rw [intercalate_snoc _ _ _ (fun h => by have := congrArg List.length h; simp only [List.length_map, List.length_take, List.length_nil] at this; omega)]; simp [zero]
    rw [grown] at whole
    simp only [List.length_append] at whole
    obtain ⟨t1, sep, eq1⟩ : ∃ t1, ((i > (⟨0, by decide⟩ : Std.Usize) ∧ alloc.string.String.push_str t (Str.ofBytes [47]) = .ok t1) ∨
        (¬ i > (⟨0, by decide⟩ : Std.Usize) ∧ t = t1)) ∧ t1.bytes.val = done_ i.val ++ (if i.val = 0 then [] else [slash]) := by
      by_cases zero : i.val = 0
      · exact ⟨t, .inr ⟨by change ¬ 0 < i.val; omega, rfl⟩, by rw [eq]; simp [zero]⟩
      · obtain ⟨t1, push, e⟩ := Text.append t (Str.ofBytes [47]) (by rw [eq]; simp only [zero, ite_false, List.length_singleton] at whole; exact Nat.lt_of_le_of_lt (by change _ + 1 ≤ _; omega) whole)
        exact ⟨t1, .inl ⟨by change 0 < i.val; omega, push⟩, by rw [e, eq]; simp only [zero, ite_false]; rfl⟩
    have so_far : t1.bytes.val.length = (done_ i.val).length + (if i.val = 0 then ([] : Bytes) else [slash]).length := by rw [eq1, List.length_append]
    have fin (t2 : Str) (eq2 : t2.bytes.val = t1.bytes.val ++ atom p.atoms.val[i.val])
        (step : domain.Pattern.spelling_loop.body p t i = .ok (.cont (t2, next))) :
        ∃ out, Runs (fun z : Str × Std.Usize => domain.Pattern.spelling_loop.body p z.1 z.2) (t, i) (k + 1 + 1) (.ok out) ∧ out.bytes.val = pattern p := by
      obtain ⟨out, run, final⟩ := ih t2 next (by dsimp only [next]; omega) (by dsimp only [next]; rw [eq2, eq1, grown, List.append_assoc])
      exact ⟨out, .cont step run, final⟩
    cases here : p.atoms.val[i.val] with
    | Literal s =>
      rw [here, atom] at whole
      obtain ⟨t2, put, eq2⟩ := Text.append t1 s (by omega)
      refine fin t2 (by rw [eq2, here, atom]) ?_
      rcases sep with ⟨yes, push⟩ | ⟨no, rfl⟩
      · simp only [domain.Pattern.spelling_loop.body, go, ite_true, yes, push, read, here, deref_same, put, inc, bind_ok]
      · simp only [domain.Pattern.spelling_loop.body, go, ite_true, no, ite_false, read, here, deref_same, put, inc, bind_ok]
    | Id s =>
      rw [here, atom] at whole
      simp only [List.length_cons, List.length_append, List.length_nil] at whole
      obtain ⟨u, pu, eu⟩ := Text.append t1 (Str.ofBytes [123]) (by change _ + 1 < _; omega)
      have eu' : u.bytes.val = t1.bytes.val ++ [⟨123, by decide⟩] := eu
      have lu : u.bytes.val.length = t1.bytes.val.length + 1 := by rw [eu', List.length_append]; rfl
      obtain ⟨v, pv, ev⟩ := Text.append u s (by omega)
      have lv : v.bytes.val.length = u.bytes.val.length + s.bytes.val.length := by rw [ev, List.length_append]
      obtain ⟨w, pw, ew⟩ := Text.append v (Str.ofBytes [125]) (by change _ + 1 < _; omega)
      have ew' : w.bytes.val = v.bytes.val ++ [⟨125, by decide⟩] := ew
      refine fin w (by rw [ew', ev, eu', here, atom]; simp) ?_
      rcases sep with ⟨yes, push⟩ | ⟨no, rfl⟩
      · simp only [domain.Pattern.spelling_loop.body, go, ite_true, yes, push, read, here, deref_same, pu, pv, pw, inc, bind_ok]
      · simp only [domain.Pattern.spelling_loop.body, go, ite_true, no, ite_false, read, here, deref_same, pu, pv, pw, inc, bind_ok]

theorem writes_patterns (ps : Slice domain.Pattern) : Writes (fun c => server.etag.Canonical.patterns c ps) (many text (ps.val.map pattern)) := by
  rw [many_map]
  exact Writes.many (body := server.etag.Canonical.patterns_loop.body)
    (f := fun p c => do let s ← domain.Pattern.spelling p; let s1 ← alloc.string.String.as_bytes s; server.etag.Canonical.text c s1)
    (fun c => by simp only [server.etag.Canonical.patterns_loop.body, core.slice.iter.IteratorSliceIter.next_nil, bind_ok])
    (fun x xs c => by simp only [server.etag.Canonical.patterns_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, bind_assoc]) ps fun p _ c out b h room => by
      have := (text_small (pattern p) h.small).1
      simp only [List.length_append] at room
      obtain ⟨t, run, eq⟩ := spelled p (Nat.lt_trans (by omega : _ < most) (by decide))
      obtain ⟨d, go, hd⟩ := writes_text t.bytes c out b h (by rw [eq, List.length_append]; exact room)
      exact ⟨d, by simp only [run, bind_ok, textAsBytes, go], eq ▸ hd⟩

/-! ## Methods -/

theorem writes_permission (p : descriptor.Permission) : Writes (fun c => server.etag.Canonical.permission c p) (permission p) := by
  have tail (n : Std.Usize) (x : Bool) : Writes (fun c => do let d ← server.etag.Canonical.number c n; server.etag.Canonical.flag d x) (number n.val ≫ flag x) :=
    (writes_number n).seq (writes_flag x)
  obtain ⟨key, type, op, cls, explicit⟩ := p
  simp only [server.etag.Canonical.permission, textAsBytes, bind_ok]
  refine (writes_title _).seq ((writes_title _).seq ((writes_text op.bytes).seq ?_))
  cases cls <;> exact tail _ _

theorem writes_optional_permission (p : Option descriptor.Permission) : Writes (fun c => server.etag.Canonical.optional_permission c p) (optional permission p) := by
  cases p with
  | none => exact writes_none permission
  | some p => exact writes_some (writes_permission p)

theorem writes_place (b : descriptor.Binding) : Writes (fun c => server.etag.Canonical.binding c b) (put_place (place b)) := by
  obtain ⟨target, patterns, per_item, vars⟩ := b
  have tail := (writes_patterns patterns.deref).seq ((writes_flag per_item).seq (writes_list vars.deref))
  have on_ (n : Std.Usize) (t : Str) := (writes_number n).seq (writes_text t.bytes)
  cases target with
  | Root => exact (writes_number ⟨0, by decide⟩).seq tail
  | Resource t =>
    have whole : Writes _ (put_place (place ⟨.Resource t, patterns, per_item, vars⟩)) := (on_ ⟨1, by decide⟩ t).seq tail
    simpa only [server.etag.Canonical.binding, textAsBytes, bind_ok, bind_assoc] using whole
  | Parent t =>
    have whole : Writes _ (put_place (place ⟨.Parent t, patterns, per_item, vars⟩)) := (on_ ⟨2, by decide⟩ t).seq tail
    simpa only [server.etag.Canonical.binding, textAsBytes, bind_ok, bind_assoc] using whole
  | ParentOf t =>
    have whole : Writes _ (put_place (place ⟨.ParentOf t, patterns, per_item, vars⟩)) := (on_ ⟨3, by decide⟩ t).seq tail
    simpa only [server.etag.Canonical.binding, textAsBytes, bind_ok, bind_assoc] using whole

theorem writes_requirements (rs : Slice descriptor.Requirement) : Writes (fun c => server.etag.Canonical.requirements c rs) (many put_rule (rs.val.map rule)) := by
  rw [many_map]
  exact Writes.many (body := server.etag.Canonical.requirements_loop.body)
    (f := fun r c => do let d ← server.etag.Canonical.permission c r.permission; let e ← server.etag.Canonical.binding d r.binding; server.etag.Canonical.option e r.condition)
    (fun c => by simp only [server.etag.Canonical.requirements_loop.body, core.slice.iter.IteratorSliceIter.next_nil, bind_ok])
    (fun x xs c => by simp only [server.etag.Canonical.requirements_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, bind_assoc]) rs fun r _ =>
      (writes_permission _).seq ((writes_place _).seq (writes_option _))

theorem writes_disposition (d : descriptor.Disposition) : Writes (fun c => server.etag.Canonical.disposition c d) (disposition d) := by
  cases d with
  | Requirements => exact writes_number ⟨0, by decide⟩
  | HandlerPolicy t => exact (writes_number ⟨1, by decide⟩).seq (writes_text t.bytes)
  | Unimplemented => exact writes_number ⟨2, by decide⟩
  | Undeclared => exact writes_number ⟨3, by decide⟩

theorem writes_group (b : Option descriptor.Batch) : Writes (fun c => server.etag.Canonical.batch c b) (put_group (b.map group)) := by
  cases b with
  | none => exact writes_number ⟨0, by decide⟩
  | some b =>
    obtain ⟨items, parent, hoisted, part, item_id, all_failed⟩ := b
    have rest := (writes_list hoisted.deref).seq ((writes_option item_id).seq (writes_text all_failed.bytes))
    cases parent with
    | none =>
      have tail := (writes_text items.bytes).seq ((writes_none put_place).seq rest)
      cases part
      · have whole : Writes _ (put_group (Option.map group (some ⟨items, none, hoisted, .Never, item_id, all_failed⟩))) := (writes_number ⟨1, by decide⟩).seq tail
        simpa only [server.etag.Canonical.batch, textAsBytes, bind_ok, bind_assoc] using whole
      · have whole : Writes _ (put_group (Option.map group (some ⟨items, none, hoisted, .Always, item_id, all_failed⟩))) := (writes_number ⟨2, by decide⟩).seq tail
        simpa only [server.etag.Canonical.batch, textAsBytes, bind_ok, bind_assoc] using whole
      · have whole : Writes _ (put_group (Option.map group (some ⟨items, none, hoisted, .RequestSelected, item_id, all_failed⟩))) := (writes_number ⟨3, by decide⟩).seq tail
        simpa only [server.etag.Canonical.batch, textAsBytes, bind_ok, bind_assoc] using whole
    | some p =>
      have tail := (writes_text items.bytes).seq ((writes_some (s := put_place) (writes_place p)).seq rest)
      cases part
      · have whole : Writes _ (put_group (Option.map group (some ⟨items, (some p), hoisted, .Never, item_id, all_failed⟩))) := (writes_number ⟨1, by decide⟩).seq tail
        simpa only [server.etag.Canonical.batch, textAsBytes, bind_ok, bind_assoc] using whole
      · have whole : Writes _ (put_group (Option.map group (some ⟨items, (some p), hoisted, .Always, item_id, all_failed⟩))) := (writes_number ⟨2, by decide⟩).seq tail
        simpa only [server.etag.Canonical.batch, textAsBytes, bind_ok, bind_assoc] using whole
      · have whole : Writes _ (put_group (Option.map group (some ⟨items, (some p), hoisted, .RequestSelected, item_id, all_failed⟩))) := (writes_number ⟨3, by decide⟩).seq tail
        simpa only [server.etag.Canonical.batch, textAsBytes, bind_ok, bind_assoc] using whole

theorem writes_spot (a : Option descriptor.Address) : Writes (fun c => server.etag.Canonical.address c a) (put_spot (a.map spot)) := by
  cases a with
  | none => exact writes_number ⟨0, by decide⟩
  | some a =>
    obtain ⟨op, type, binding⟩ := a
    have tail := (writes_title type).seq (writes_place binding)
    cases op <;> exact (writes_number _).seq tail

theorem writes_member (f : descriptor.WriteField) (room : ∀ i, f.child = some i → i.val + 1 < UScalarTy.Usize.size) : Writes (fun c => server.etag.Canonical.member c f) (member f) := by
  obtain ⟨name, child, collection, excluded, oneof, guard⟩ := f
  have tail := (writes_flag collection).seq ((writes_flag excluded).seq ((writes_option oneof).seq (writes_optional_permission guard)))
  cases child with
  | none =>
    simp only [server.etag.Canonical.member, textAsBytes, bind_ok]
    exact (writes_text name.bytes).seq ((writes_number ⟨0, by decide⟩).seq tail)
  | some i =>
    have inc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, room i rfl⟩ := UScalar.add_eq_ok_iff.mpr rfl
    simp only [server.etag.Canonical.member, textAsBytes, bind_ok, inc]
    exact (writes_text name.bytes).seq ((writes_number ⟨i.val + 1, room i rfl⟩).seq tail)

def Rooms (rows : List (alloc.vec.Vec descriptor.WriteField)) : Prop := ∀ r ∈ rows, ∀ f ∈ r.val, ∀ i, f.child = some i → i.val + 1 < UScalarTy.Usize.size

private theorem writes_rows {body : Iter (alloc.vec.Vec descriptor.WriteField) → State → Result (ControlFlow (Iter (alloc.vec.Vec descriptor.WriteField) × State) State)}
    {row : Iter descriptor.WriteField → State → Result (ControlFlow (Iter descriptor.WriteField × State) State)}
    (nil : ∀ c, body ⟨[]⟩ c = .ok (.done c))
    (cons : ∀ x xs c, body ⟨x :: xs⟩ c = do
      let d ← (do let d ← server.etag.Canonical.number c x.len; loop (fun (z : Iter descriptor.WriteField × State) => row z.1 z.2) (⟨x.val⟩, d)); .ok (.cont (⟨xs⟩, d)))
    (row_nil : ∀ c, row ⟨[]⟩ c = .ok (.done c)) (row_cons : ∀ x xs c, row ⟨x :: xs⟩ c = do let d ← server.etag.Canonical.member c x; .ok (.cont (⟨xs⟩, d)))
    (rows : alloc.vec.Vec (alloc.vec.Vec descriptor.WriteField)) (rooms : Rooms rows.val) :
    Writes (fun c => do let d ← server.etag.Canonical.number c rows.len; loop (fun (z : Iter (alloc.vec.Vec descriptor.WriteField) × State) => body z.1 z.2) (⟨rows.val⟩, d))
      (many (many member) (rows.val.map (·.val))) := by
  rw [many_map]
  exact Writes.many nil cons rows fun r m => Writes.many row_nil row_cons r fun f mem => writes_member f (rooms r m f mem)

theorem writes_body (w : Option descriptor.Writer) (rooms : ∀ x, w = some x → Rooms x.shape.messages.val) : Writes (fun c => server.etag.Canonical.writer c w) (put_body (w.map body)) := by
  cases w with
  | none => exact writes_number ⟨0, by decide⟩
  | some w =>
    have rooms := rooms w rfl
    obtain ⟨op, text_, binding, shape, upsert⟩ := w
    have tail {f : State → Result State} (h : Writes f (many (many member) (shape.messages.val.map (·.val)))) :=
      (writes_flag upsert).seq ((writes_text text_.bytes).seq ((writes_place binding).seq h))
    cases op
    · exact (writes_number ⟨1, by decide⟩).seq (tail (writes_rows (body := server.etag.Canonical.writer_loop0.body) (row := server.etag.Canonical.writer_loop0_loop0.body)
        (fun _ => rfl) (fun _ _ _ => by simp only [server.etag.Canonical.writer_loop0.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, bind_assoc]; rfl)
        (fun _ => rfl) (fun _ _ _ => rfl) shape.messages rooms))
    · exact (writes_number ⟨2, by decide⟩).seq (tail (writes_rows (body := server.etag.Canonical.writer_loop1.body) (row := server.etag.Canonical.writer_loop1_loop0.body)
        (fun _ => rfl) (fun _ _ _ => by simp only [server.etag.Canonical.writer_loop1.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, bind_assoc]; rfl)
        (fun _ => rfl) (fun _ _ _ => rfl) shape.messages rooms))
    · exact (writes_number ⟨3, by decide⟩).seq (tail (writes_rows (body := server.etag.Canonical.writer_loop2.body) (row := server.etag.Canonical.writer_loop2_loop0.body)
        (fun _ => rfl) (fun _ _ _ => by simp only [server.etag.Canonical.writer_loop2.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, bind_assoc]; rfl)
        (fun _ => rfl) (fun _ _ _ => rfl) shape.messages rooms))

/-- A type's name is noted between two other steps. -/
theorem Writes.after_type {g : State → Result State} {s : Script} (t : Str) (h : Writes g s) :
    Writes (fun c => do let a ← server.etag.Canonical.name c t; let d ← server.etag.Canonical.reach a t; g d) (referred t ≫ s) := by
  simpa only [bind_assoc] using (writes_referred t).seq h

theorem writes_call (m : descriptor.Method) (rooms : ∀ x, m.writer = some x → Rooms x.shape.messages.val) : Writes (fun c => server.etag.Canonical.method c m) (put_call (call m)) := by
  obtain ⟨rpc, input, dispo, eff, rules, address, batch, filter, streaming, writer⟩ := m
  have tail := (writes_flag streaming).seq ((writes_requirements rules.deref).seq ((writes_optional_permission filter).seq
    ((writes_group batch).seq ((writes_spot address).seq (writes_body writer rooms)))))
  cases eff <;> exact (writes_title rpc).seq (Writes.after_type input ((writes_disposition dispo).seq ((writes_number _).seq tail)))

/-! ## Order -/

/-- The table numbers what the loop meets, when no two items have one name. -/
theorem numbered {α : Type} {body : Iter α → table.Table → Result (ControlFlow (Iter α × table.Table) table.Table)} {key : α → Str} (nil : ∀ t, body ⟨[]⟩ t = .ok (.done t))
    (cons : ∀ x xs t, body ⟨x :: xs⟩ t = do let (_, t') ← table.Table.insert t (key x).bytes; .ok (.cont (⟨xs⟩, t'))) :
    ∀ (xs : List α) (t : table.Table) ks, Numbers t ks → (ks ++ xs.map fun x => (key x).bytes.val).Nodup → (∀ x ∈ xs, AuthzProof.Table.Short (key x).bytes.val) →
      2 * (ks.length + xs.length) < UScalarTy.Usize.size →
      ∃ t', loop (fun (z : Iter α × table.Table) => body z.1 z.2) (⟨xs⟩, t) = .ok t' ∧ Numbers t' (ks ++ xs.map fun x => (key x).bytes.val) := by
  suffices ∀ (xs : List α) (t : table.Table) ks, Numbers t ks → (ks ++ xs.map fun x => (key x).bytes.val).Nodup → (∀ x ∈ xs, AuthzProof.Table.Short (key x).bytes.val) →
      2 * (ks.length + xs.length) < UScalarTy.Usize.size →
      ∃ t', Runs (fun (z : Iter α × table.Table) => body z.1 z.2) (⟨xs⟩, t) (xs.length + 1) (.ok t') ∧ Numbers t' (ks ++ xs.map fun x => (key x).bytes.val) from
    fun xs t ks a b c d => let ⟨t', run, h⟩ := this xs t ks a b c d; ⟨t', run.iterate_eq (Nat.le_refl _), h⟩
  intro xs
  induction xs with
  | nil => exact fun t ks h _ _ _ => ⟨t, .done (nil t), by simpa using h⟩
  | cons x xs ih =>
    intro t ks h apart short room
    simp only [List.length_cons] at room
    have new : (key x).bytes.val ∉ ks := fun old => by
      rw [List.nodup_append] at apart
      exact apart.2.2 _ old _ (List.mem_map_of_mem List.mem_cons_self) rfl
    obtain ⟨i, t1, run, h1⟩ := insert_new h (key x).bytes new (by omega) (short x List.mem_cons_self)
    obtain ⟨t', runs, h'⟩ := ih t1 _ h1 (by simpa using apart) (fun y m => short y (List.mem_cons_of_mem _ m)) (by simp only [List.length_append, List.length_singleton]; omega)
    exact ⟨t', .cont (by simp only [cons, run, bind_ok]) runs, by simpa using h'⟩

/-- The items at these positions. -/
def picked (xs : List α) (order : List Std.Usize) : List α := order.filterMap fun i => xs[i.val]?

theorem all_picked (xs : List α) : (List.range xs.length).filterMap (fun i => xs[i]?) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp only [List.getElem?_cons_zero, List.filterMap_map, Function.comp_def, Nat.succ_eq_add_one, List.getElem?_cons_succ, ih]

theorem picked_names (key : α → Bytes) (xs : List α) : ∀ order : List Std.Usize, (∀ i ∈ order, i.val < xs.length) →
    (picked xs order).map key = order.map fun i => AuthzProof.Table.named (xs.map key) i.val
  | [], _ => rfl
  | i :: is, inside => by
    have lt := inside i List.mem_cons_self
    have next := picked_names key xs is fun j m => inside j (List.mem_cons_of_mem _ m)
    unfold picked at next ⊢
    rw [List.filterMap_cons, List.getElem?_eq_getElem lt, List.map_cons, List.map_cons, next]
    simp [AuthzProof.Table.named, lt]

/-- A table of the items' names gives their byte order. -/
theorem arranged {α : Type} (key : α → Bytes) (xs : List α) {t : table.Table} (h : Numbers t (xs.map key)) :
    ∃ order, table.Table.sorted t = .ok order ∧ (∀ i ∈ order.val, i.val < xs.length) ∧ Ordered key xs (picked xs order.val) := by
  obtain ⟨order, run, perm, sorted⟩ := AuthzProof.Table.sorted_exact h.1
  rw [h.2, List.length_map] at perm
  rw [h.2] at sorted
  have inside : ∀ i ∈ order.val, i.val < xs.length := fun i m => List.mem_range.mp (perm.subset (List.mem_map_of_mem m))
  refine ⟨order, run, inside, ?_, ?_⟩
  · have := perm.filterMap (fun i => xs[i]?)
    rwa [all_picked, List.filterMap_map] at this
  · rw [picked_names key xs order.val inside]; exact sorted

theorem each_picked (s : α → Script) (xs : List α) : ∀ order : List Std.Usize, (∀ i ∈ order, i.val < xs.length) →
    Canonical.each (fun i : Std.Usize => match xs[i.val]? with | some x => s x | none => skip) order = Canonical.each s (picked xs order)
  | [], _ => rfl
  | i :: is, inside => by
    have lt := inside i List.mem_cons_self
    have next := each_picked s xs is fun j m => inside j (List.mem_cons_of_mem _ m)
    unfold picked at next ⊢
    rw [Canonical.each, next, List.filterMap_cons, List.getElem?_eq_getElem lt]
    rfl

/-- The items of a list written at the positions that a table gives. -/
theorem Writes.picked {α : Type} {body : Iter Std.Usize → State → Result (ControlFlow (Iter Std.Usize × State) State)} {f : α → State → Result State} {s : α → Script} {xs : List α}
    (nil : ∀ c, body ⟨[]⟩ c = .ok (.done c))
    (cons : ∀ (i : Std.Usize) (lt : i.val < xs.length) is c, body ⟨i :: is⟩ c = do let d ← f xs[i.val] c; .ok (.cont (⟨is⟩, d)))
    (order : List Std.Usize) (inside : ∀ i ∈ order, i.val < xs.length) (w : ∀ x ∈ xs, Writes (f x) (s x)) :
    Writes (fun c => loop (fun (z : Iter Std.Usize × State) => body z.1 z.2) (⟨order⟩, c)) (Canonical.each s (Canonical.picked xs order)) := by
  rw [← each_picked s xs order inside]
  suffices ∀ order : List Std.Usize, (∀ i ∈ order, i.val < xs.length) → ∀ c out b, Holds c out b →
      (out ++ (Canonical.each (fun i : Std.Usize => match xs[i.val]? with | some x => s x | none => skip) order b).1).length < most →
      ∃ d, Runs (fun (z : Iter Std.Usize × State) => body z.1 z.2) (⟨order⟩, c) (order.length + 1) (.ok d) ∧
        Holds d (out ++ (Canonical.each (fun i : Std.Usize => match xs[i.val]? with | some x => s x | none => skip) order b).1)
          (Canonical.each (fun i : Std.Usize => match xs[i.val]? with | some x => s x | none => skip) order b).2 from
    fun c out b h room => let ⟨d, run, hd⟩ := this order inside c out b h room; ⟨d, run.iterate_eq (Nat.le_refl _), hd⟩
  intro order
  induction order with
  | nil => exact fun _ c out b h _ => ⟨c, .done (nil c), by simpa [Canonical.each, skip] using h⟩
  | cons i is ih =>
    intro inside c out b h room
    have lt := inside i List.mem_cons_self
    simp only [Canonical.each, Canonical.seq, ← List.append_assoc, List.getElem?_eq_getElem lt] at room ⊢
    obtain ⟨d, run, hd⟩ := w _ (List.getElem_mem lt) c out b h (by simp only [List.length_append] at room ⊢; omega)
    obtain ⟨e, runs, he⟩ := ih (fun j m => inside j (List.mem_cons_of_mem _ m)) d _ _ hd room
    exact ⟨e, .cont (by simp only [cons i lt, run, bind_ok]) runs, he⟩

theorem Ordered.map {f : α → β} {key : β → Bytes} {xs ys : List α} (h : Ordered (fun x => key (f x)) xs ys) : Ordered key (xs.map f) (ys.map f) :=
  ⟨h.1.map f, by rw [List.map_map]; exact h.2⟩

theorem writes_methods (ms : Slice descriptor.Method) (named : Named (·.rpc) ms.val)
    (rooms : ∀ m ∈ ms.val, ∀ x, m.writer = some x → Rooms x.shape.messages.val) :
    ∃ ys, Ordered (·.rpc.bytes.val) (ms.val.map call) ys ∧ Writes (fun c => server.etag.Canonical.methods c ms) (many put_call ys) := by
  obtain ⟨t0, new, num0⟩ := NameTables.nothing
  obtain ⟨t, fill, num⟩ := numbered (body := server.etag.Canonical.methods_loop0.body) (key := (·.rpc)) (fun _ => rfl)
    (fun x xs t => by simp only [server.etag.Canonical.methods_loop0.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, textAsBytes])
    ms.val t0 [] num0 named.apart named.short (by simpa using named.few)
  obtain ⟨order, sort, inside, ordered⟩ := arranged (fun m : descriptor.Method => m.rpc.bytes.val) ms.val num
  refine ⟨_, ordered.map (f := call) (key := (·.rpc.bytes.val)), ?_⟩
  rw [many_map]
  have size : (Canonical.picked ms.val order.val).length = ms.val.length := ordered.1.length_eq
  have := (writes_number ms.len).seq (Writes.picked (body := server.etag.Canonical.methods_loop1.body ms) (f := fun m c => server.etag.Canonical.method c m)
    (s := fun m => put_call (call m)) (xs := ms.val) (fun _ => rfl)
    (fun i lt is c => by simp only [server.etag.Canonical.methods_loop1.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, Slice.index_usize_of_lt ms i lt]) order.val inside
    fun m mem => writes_call m (rooms m mem))
  rw [Slice.len_val, ← size] at this
  have fill : server.etag.Canonical.methods_loop0 ⟨ms.val⟩ t0 = .ok t := fill
  simp only [server.etag.Canonical.methods, new, core.slice.iter.iter_eq_ok, bind_ok, fill, sort]
  exact this

private def write_kind (r : descriptor.Resource) (c : State) : Result State := do
  let d ← server.etag.Canonical.name c r.resource_type
  let e ← server.etag.Canonical.text d r.plural.bytes
  server.etag.Canonical.patterns e r.patterns.deref

private theorem writes_kind (r : descriptor.Resource) : Writes (write_kind r) (put_kind (kind r)) :=
  (writes_title r.resource_type).seq ((writes_text r.plural.bytes).seq (writes_patterns r.patterns.deref))

theorem writes_resources (rs : Slice descriptor.Resource) (named : Named (·.resource_type) rs.val) :
    ∃ ys, Ordered (·.type.bytes.val) (rs.val.map kind) ys ∧ Writes (fun c => server.etag.Canonical.resources c rs) (many put_kind ys) := by
  obtain ⟨t0, new, num0⟩ := NameTables.nothing
  obtain ⟨t, fill, num⟩ := numbered (body := server.etag.Canonical.resources_loop0.body) (key := (·.resource_type)) (fun _ => rfl)
    (fun x xs t => by simp only [server.etag.Canonical.resources_loop0.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, textAsBytes])
    rs.val t0 [] num0 named.apart named.short (by simpa using named.few)
  obtain ⟨order, sort, inside, ordered⟩ := arranged (fun m : descriptor.Resource => m.resource_type.bytes.val) rs.val num
  refine ⟨_, ordered.map (f := kind) (key := (·.type.bytes.val)), ?_⟩
  rw [many_map]
  have size : (Canonical.picked rs.val order.val).length = rs.val.length := ordered.1.length_eq
  have one (i : Std.Usize) (lt : i.val < rs.val.length) (is : List Std.Usize) (c : State) : server.etag.Canonical.resources_loop1.body rs ⟨i :: is⟩ c =
      (do let d ← write_kind rs.val[i.val] c; Result.ok (ControlFlow.cont (⟨is⟩, d))) := by
    simp only [server.etag.Canonical.resources_loop1.body, write_kind, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, Slice.index_usize_of_lt rs i lt, textAsBytes, bind_assoc]
  have := (writes_number rs.len).seq (Writes.picked (body := server.etag.Canonical.resources_loop1.body rs) (fun _ => rfl) one order.val inside fun r _ => writes_kind r)
  rw [Slice.len_val, ← size] at this
  have fill : server.etag.Canonical.resources_loop0 ⟨rs.val⟩ t0 = .ok t := fill
  simp only [server.etag.Canonical.resources, new, core.slice.iter.iter_eq_ok, bind_ok, fill, sort]
  exact this

/-! ## Types -/

private theorem writes_small (n : Std.Usize) (m : Nat) (h : n.val = m) : Writes (fun c => server.etag.Canonical.number c n) (number m) := h ▸ writes_number n

theorem writes_field (c : descriptor.schema.Column) : Writes (fun s => server.etag.Canonical.column s c) (put_field (field c)) := by
  obtain ⟨name, json, number_, kind, type, repeated, oneof, explicit, utf8, delimited, options⟩ := c
  have flags : Writes (fun s => server.etag.Canonical.flags s repeated explicit utf8 delimited) (number (repeated.toNat * 8 + explicit.toNat * 4 + utf8.toNat * 2 + delimited.toNat)) := by
    cases repeated <;> cases explicit <;> cases utf8 <;> cases delimited <;> exact writes_small _ _ rfl
  have head {f : State → Result State} {s : Script} (h : Writes f s) := (writes_text name.bytes).seq ((writes_text json.bytes).seq
    ((writes_small (UScalar.cast .Usize number_) number_.val (UScalar.cast_val_of_bits_le _ (by decide))).seq
    ((writes_small (UScalar.cast .Usize kind) kind.val (UScalar.cast_val_of_bits_le _ (by decide))).seq (flags.seq ((writes_option oneof).seq h)))))
  cases type with
  | none => exact head (writes_none referred)
  | some t => exact head (writes_some (s := referred) (writes_referred t))

theorem writes_value (v : Str × Std.I32) : Writes (fun c => do let d ← server.etag.Canonical.text c v.1.bytes; server.etag.Canonical.number d (UScalar.cast .Usize (IScalar.hcast .U32 v.2))) (put_value v) := by
  refine (writes_text v.1.bytes).seq (writes_small _ _ ?_)
  have same : ((IScalar.hcast .U32 v.2).val : Int) = v.2.val % 4294967296 := IScalar.hcast_val v.2 .U32
  rw [UScalar.cast_val_of_bits_le _ (by decide), ← same, Int.toNat_natCast]

theorem writes_message (m : descriptor.schema.Message) : Writes (fun c => server.etag.Canonical.message c m) (many put_field (m.fields.val.map field)) := by
  rw [many_map]
  exact Writes.many (body := server.etag.Canonical.message_loop.body) (f := fun x c => server.etag.Canonical.column c x) (fun _ => rfl) (fun _ _ _ => rfl) m.fields.deref fun x _ => writes_field x

theorem writes_enumeration (e : descriptor.schema.Enum) : Writes (fun c => server.etag.Canonical.enumeration c e) (many put_value e.values.val) :=
  Writes.many (body := server.etag.Canonical.enumeration_loop.body)
    (f := fun v c => do let d ← server.etag.Canonical.text c v.1.bytes; server.etag.Canonical.number d (UScalar.cast .Usize (IScalar.hcast .U32 v.2))) (fun _ => rfl)
    (fun x xs c => by simp only [server.etag.Canonical.enumeration_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, bind_assoc, textAsBytes, lift]) e.values.deref fun x _ => writes_value x

private theorem looked_up {α : Type} {name : α → Str} {xs : List α} {t : Str} {r : Option α} (h : Scan.Lookup (fun x => name x = t) xs r) :
    xs.find? (fun x => (name x).bytes.val = t.bytes.val) = r := by
  cases r with
  | none => exact List.find?_eq_none.mpr fun x m => by simpa only [decide_eq_true_eq] using fun e : (name x).bytes.val = t.bytes.val => h x m (NameParse.str_ext e)
  | some v =>
    obtain ⟨eq, before, after, split, none_⟩ := h
    exact List.find?_eq_some_iff_append.mpr ⟨by simp [eq], before, after, split, fun x m => by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using fun e : (name x).bytes.val = t.bytes.val => none_ x m (NameParse.str_ext e)⟩

theorem writes_definition {s : descriptor.schema.Schema} (indexed : NameTables.Indexed s) (t : Str) :
    Writes (fun c => server.etag.Canonical.definition c s t) (definition t.bytes.val (define s t.bytes.val)) := by
  obtain ⟨m, find, lookup⟩ := NameTables.message indexed t
  obtain ⟨e, find', lookup'⟩ := NameTables.enumeration indexed t
  have m_ := looked_up lookup
  have e_ := looked_up lookup'
  unfold define
  cases m with
  | some m =>
    rw [m_]
    have tail := (writes_title t).seq (writes_message m)
    cases entry : m.map_entry
    · simp only [server.etag.Canonical.definition, deref_same, bind_ok, find, entry, Bool.false_eq_true, ite_false]
      exact (writes_number ⟨1, by decide⟩).seq tail
    · simp only [server.etag.Canonical.definition, deref_same, bind_ok, find, entry, ite_true]
      exact (writes_number ⟨2, by decide⟩).seq tail
  | none =>
    rw [m_]
    simp only
    cases e with
    | some e =>
      rw [e_]
      have tail := (writes_title t).seq (writes_enumeration e)
      cases closed : e.closed
      · simp only [server.etag.Canonical.definition, deref_same, bind_ok, find, find', closed, Bool.false_eq_true, ite_false]
        exact (writes_number ⟨3, by decide⟩).seq tail
      · simp only [server.etag.Canonical.definition, deref_same, bind_ok, find, find', closed, ite_true]
        exact (writes_number ⟨4, by decide⟩).seq tail
    | none =>
      rw [e_]
      simp only [server.etag.Canonical.definition, deref_same, bind_ok, find, find']
      exact (writes_number ⟨5, by decide⟩).seq (writes_title t)

end AuthzProof.Canonical
