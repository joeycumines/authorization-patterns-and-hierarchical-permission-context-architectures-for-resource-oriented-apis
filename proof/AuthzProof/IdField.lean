module
public import AuthzProof.Utf8
public import AuthzProof.Gives

/-! The identifier a BatchCreate item chooses (register.rs `id_field_name`): the noun's spelling
(each ASCII capital becomes `_` before it, unless it is the first byte, followed by its lower-case
form), then `_id`. The name is kept only when it is valid UTF-8; otherwise it is empty.

Contract: index.html §4.2 and AIP-133 (the item's ID field is named after the resource, as in
`widget_id`). The spelling is a relation over bytes (`Spelled`), which is functional
(`spelled_unique`), so the identifier is determined by the noun.

The caller discharges `2 * noun.len + 3 < Usize.size` from the descriptor byte budget.
The spelling is at most twice the noun's length (`spelled_length`), so every `Vec::push` and
`extend_from_slice` in the walk has room. The bound concerns allocation, not the contract. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.IdField
open AuthzProof.StringBytes

/-! ## The specification relations -/

/-- The spelling rule. `f` says that no byte has been written yet, so a capital there takes no
leading `_`. -/
inductive Spelled : Bool → List Std.U8 → List Std.U8 → Prop
  | nil {f : Bool} : Spelled f [] []
  | upper {f : Bool} {b l : Std.U8} {xs ys : List Std.U8} :
      65 ≤ b.val → b.val ≤ 90 → l.val = b.val + 32 → Spelled false xs ys →
      Spelled f (b :: xs) ((if f then [] else [⟨95, by decide⟩]) ++ l :: ys)
  | keep {f : Bool} {b : Std.U8} {xs ys : List Std.U8} :
      ¬ (65 ≤ b.val ∧ b.val ≤ 90) → Spelled false xs ys → Spelled f (b :: xs) (b :: ys)

/-- The identifier of a noun: its spelling, then `_id`. -/
abbrev Identifier (noun out : List Std.U8) : Prop :=
  ∃ pre, Spelled true noun pre ∧
    out = pre ++ [⟨95, by decide⟩, ⟨105, by decide⟩, ⟨100, by decide⟩]

theorem spelled_nil_iff {f : Bool} {pre : List Std.U8} : Spelled f [] pre ↔ pre = [] := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Spelled.nil

/-- The spelling is determined by the noun. -/
theorem spelled_unique {f : Bool} {xs p q : List Std.U8} (hp : Spelled f xs p)
    (hq : Spelled f xs q) : p = q := by
  induction hp generalizing q with
  | @nil f => exact (spelled_nil_iff.mp hq).symm
  | @upper f b l xs ys h1 h2 hl hp ih =>
      cases hq with
      | @upper _ _ l' _ ys' _ _ hl' hq' =>
          have e := ih hq'
          have el : l = l' := UScalar.val_inj (by omega)
          rw [e, el]
      | @keep _ _ _ _ hn _ => exact absurd ⟨h1, h2⟩ hn
  | @keep f b xs ys hn hp ih =>
      cases hq with
      | @upper _ _ _ _ _ h1 h2 _ _ => exact absurd ⟨h1, h2⟩ hn
      | @keep _ _ _ _ _ hq' => rw [ih hq']

/-- The spelling is at most twice as long as the noun. -/
theorem spelled_length {f : Bool} {xs pre : List Std.U8} (h : Spelled f xs pre) :
    pre.length ≤ 2 * xs.length := by
  induction h with
  | nil => simp
  | @upper f b l xs ys h1 h2 hl hp ih =>
      split <;> simp <;> omega
  | @keep f b xs ys hn hp ih =>
      simp only [List.length_cons]
      omega

/-! ## Byte, vector and monad facts -/

private theorem u8_size : UScalarTy.U8.size = 256 := rfl

/-- The lower-case byte of an ASCII capital. -/
private def lowered (b : Std.U8) (h : 65 ≤ b.val ∧ b.val ≤ 90) : Std.U8 :=
  ⟨b.val + 32, by
    have := u8_size
    omega⟩

private theorem exists_vec (l : List Std.U8) (h : l.length < UScalarTy.Usize.size) :
    ∃ v : alloc.vec.Vec Std.U8, v.val = l :=
  ⟨⟨l,h⟩,rfl⟩

private theorem push_at_end (v : alloc.vec.Vec Std.U8) (x : Std.U8)
    (room : v.val.length + 1 < UScalarTy.Usize.size) :
    ∃ w, alloc.vec.Vec.push v x = .ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w, hw⟩ := exists_vec (v.val ++ [x]) (by simpa using room)
  exact ⟨w, alloc.vec.Vec.push_eq_ok_iff.mpr hw, hw⟩

private theorem is_empty_ok (v : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec.is_empty v = .ok v.val.isEmpty := by
  simp [alloc.vec.Vec.is_empty];cases v.val <;> simp

/-- The U8 clone is the identity, so the only output of a clone walk is its input. -/
private theorem clones_u8 {xs ys : List Std.U8}
    (h : alloc.vec.ClonesTo core.clone.CloneU8 xs ys) : ys = xs := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
      have hy := Result.ok.inj (head.symm.trans (core.clone.CloneU8_clone _))
      rw [hy, ih]

/-- Appending a byte slice: it fits, and the output is the input followed by the slice. -/
private theorem extend_u8_iff (v out : alloc.vec.Vec Std.U8) (s : Slice Std.U8) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = .ok out ↔
      v.val.length + s.val.length < UScalarTy.Usize.size ∧ out.val = v.val ++ s.val := by
  rw [alloc.vec.Vec.extend_from_slice_eq_ok_iff]
  constructor
  · rintro ⟨hfit, ys, hc, ho⟩
    exact ⟨hfit, by rw [ho, clones_u8 hc]⟩
  · rintro ⟨hfit, ho⟩
    exact ⟨hfit, s.val,
      alloc.vec.ClonesTo.self_iff.mpr (fun x _ => core.clone.CloneU8_clone x), ho⟩

private theorem lift_ok {α : Type} (x : α) : lift x = .ok x := rfl

/-! ## The walk over the noun -/

/-- One step of the walk on a capital: `_` (unless nothing is written yet) and the lower-case
byte. -/
private theorem body_upper {b : Std.U8} {xs : List Std.U8} {acc : alloc.vec.Vec Std.U8}
    (hu : 65 ≤ b.val ∧ b.val ≤ 90) (room : acc.val.length + 2 < UScalarTy.Usize.size) :
    ∃ acc1 : alloc.vec.Vec Std.U8,
      descriptor.register.id_field_name_loop.body ⟨b :: xs⟩ acc = .ok (.cont (⟨xs⟩, acc1)) ∧
      acc1.val = acc.val ++ ((if acc.val.isEmpty then [] else [⟨95, by decide⟩]) ++
        [lowered b hu]) := by
  have lo : b ≥ (⟨65,by decide⟩ : Std.U8) := hu.1
  have hi : b ≤ (⟨90,by decide⟩ : Std.U8) := hu.2
  have hadd : b + (⟨32, by decide⟩ : Std.U8) = Result.ok (lowered b hu) :=
    UScalar.add_of_lt b (⟨32, by decide⟩ : Std.U8) (by
      have h32 : (⟨32, by decide⟩ : Std.U8).val = 32 := rfl
      rw [h32, u8_size]
      omega)
  by_cases he : acc.val.isEmpty = true
  · obtain ⟨w, pw, wv⟩ := push_at_end acc (lowered b hu) (by omega)
    refine ⟨w, ?_, ?_⟩
    · unfold descriptor.register.id_field_name_loop.body
      simp only [IteratorSliceIter.next_cons, bind_ok, lo, hi, is_empty_ok, he, ↓reduceIte, hadd, pw]
    · simp [wv, he]
  · have he' : acc.val.isEmpty = false := by simpa using he
    obtain ⟨w0, pw0, wv0⟩ := push_at_end acc ⟨95, by decide⟩ (by omega)
    obtain ⟨w1, pw1, wv1⟩ := push_at_end w0 (lowered b hu) (by
      rw [wv0]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)
    refine ⟨w1, ?_, ?_⟩
    · unfold descriptor.register.id_field_name_loop.body
      simp only [IteratorSliceIter.next_cons, bind_ok, lo, hi, is_empty_ok, he', Bool.false_eq_true,
        ↓reduceIte, pw0, hadd, pw1]
    · simp [wv1, wv0, he', List.append_assoc]

/-- One step of the walk on a byte that is not a capital: the byte is pushed unchanged. -/
private theorem body_keep {b : Std.U8} {xs : List Std.U8} {acc : alloc.vec.Vec Std.U8}
    (hu : ¬ (65 ≤ b.val ∧ b.val ≤ 90)) (room : acc.val.length + 1 < UScalarTy.Usize.size) :
    ∃ acc1 : alloc.vec.Vec Std.U8,
      descriptor.register.id_field_name_loop.body ⟨b :: xs⟩ acc = .ok (.cont (⟨xs⟩, acc1)) ∧
      acc1.val = acc.val ++ [b] := by
  obtain ⟨w, pw, wv⟩ := push_at_end acc b room
  refine ⟨w, ?_, wv⟩
  unfold descriptor.register.id_field_name_loop.body
  simp only [IteratorSliceIter.next_cons, bind_ok]
  split
  · next h65 =>
      split
      · next h90 => exact absurd ⟨h65, h90⟩ hu
      · simp only [pw, bind_ok]
  · simp only [pw, bind_ok]

/-- The walk at its end: the empty iterator returns the accumulator. -/
private theorem body_nil (acc : alloc.vec.Vec Std.U8) :
    descriptor.register.id_field_name_loop.body (⟨([] : List Std.U8)⟩ :
      core.slice.iter.Iter Std.U8) acc = .ok (.done acc) := by
  unfold descriptor.register.id_field_name_loop.body
  simp [IteratorSliceIter.next_nil]

private theorem runs_cont_inv {α β : Type} {body : α → Result (ControlFlow α β)}
    {x y : α} {n : Nat} {r : Result β} (run : Runs body x n r)
    (hy : body x = .ok (.cont y)) : ∃ m, n = m + 1 ∧ Runs body y m r := by
  cases run with
  | done h => rw [hy] at h; cases h
  | fail h => rw [hy] at h; cases h
  | cont h' hrest =>
      have e2 := ControlFlow.cont.inj (Result.ok.inj (hy.symm.trans h'))
      subst e2
      exact ⟨_, rfl, hrest⟩

/-- A walk step that continues is one more run step than the rest of the walk. -/
private theorem runs_cons_iff {b : Std.U8} {xs : List Std.U8}
    {acc acc1 v : alloc.vec.Vec Std.U8} {n : Nat}
    (hstep : descriptor.register.id_field_name_loop.body ⟨b :: xs⟩ acc =
      .ok (.cont (⟨xs⟩, acc1))) :
    Runs (fun p => descriptor.register.id_field_name_loop.body p.1 p.2) (⟨b :: xs⟩, acc) n
        (.ok v) ↔
      ∃ m, n = m + 1 ∧
        Runs (fun p => descriptor.register.id_field_name_loop.body p.1 p.2) (⟨xs⟩, acc1) m
          (.ok v) := by
  constructor
  · intro run
    exact runs_cont_inv run hstep
  · rintro ⟨m, rfl, rest⟩
    exact Runs.cont hstep rest

/-- The walk over a noun from the accumulator `acc`: it takes one step per byte and one final
step, and it ends with the spelling of the noun appended to `acc`. Whether a capital takes a
leading `_` depends on whether `acc` is empty. -/
theorem walk_iff : ∀ (xs : List Std.U8) (acc v : alloc.vec.Vec Std.U8) (n : Nat),
    acc.val.length + 2 * xs.length < UScalarTy.Usize.size →
    (Runs (fun p => descriptor.register.id_field_name_loop.body p.1 p.2)
        ((⟨xs⟩ : core.slice.iter.Iter Std.U8), acc) n (.ok v) ↔
      n = xs.length + 1 ∧ ∃ pre, Spelled acc.val.isEmpty xs pre ∧ v.val = acc.val ++ pre)
  | [], acc, v, n, _ => by
      constructor
      · intro run
        cases run with
        | done h =>
            have e := ControlFlow.done.inj (Result.ok.inj ((body_nil acc).symm.trans h))
            subst e
            exact ⟨rfl, [], Spelled.nil, by simp⟩
        | cont h _ => exact absurd ((body_nil acc).symm.trans h) (by simp)
      · rintro ⟨hn, pre, hp, hv⟩
        have hpre : pre = [] := spelled_nil_iff.mp hp
        subst hpre
        have hv' : v = acc := Slice.val_inj (by simpa using hv)
        subst hv'
        subst hn
        exact Runs.done (body_nil _)
  | b :: xs, acc, v, n, room => by
      simp only [List.length_cons] at room ⊢
      by_cases hu : 65 ≤ b.val ∧ b.val ≤ 90
      · obtain ⟨acc1, hstep, hval1⟩ := body_upper (xs := xs) (acc := acc) hu (by omega)
        have hlen : acc1.val.length ≤ acc.val.length + 2 := by
          rw [hval1]
          split <;> simp <;> omega
        have hne : acc1.val.isEmpty = false := by
          rw [hval1]
          split <;> simp
        rw [runs_cons_iff hstep]
        constructor
        · rintro ⟨m, hm, hr⟩
          obtain ⟨hm2, pre, hp, hv⟩ := (walk_iff xs acc1 v m (by omega)).mp hr
          rw [hne] at hp
          exact ⟨by omega, (if acc.val.isEmpty then [] else [⟨95, by decide⟩]) ++ lowered b hu :: pre,
            Spelled.upper hu.1 hu.2 rfl hp, by rw [hv, hval1]; simp [List.append_assoc]⟩
        · rintro ⟨hn, pre0, hsp, hv0⟩
          refine ⟨xs.length + 1, by omega,
            (walk_iff xs acc1 v (xs.length + 1) (by omega)).mpr ⟨rfl, ?_⟩⟩
          rw [hne]
          cases hsp with
          | @upper f' b' l' xs' ys h1 h2 hl hp =>
              have el : l' = lowered b hu := UScalar.val_inj hl
              subst el
              exact ⟨ys, hp, by rw [hv0, hval1]; simp [List.append_assoc]⟩
          | @keep f' b' xs' ys hn' hp => exact absurd hu hn'
      · obtain ⟨acc1, hstep, hval1⟩ := body_keep (xs := xs) (acc := acc) hu (by omega)
        have hlen : acc1.val.length = acc.val.length + 1 := by simp [hval1]
        have hne : acc1.val.isEmpty = false := by
          rw [hval1]
          simp
        rw [runs_cons_iff hstep]
        constructor
        · rintro ⟨m, hm, hr⟩
          obtain ⟨hm2, pre, hp, hv⟩ := (walk_iff xs acc1 v m (by omega)).mp hr
          rw [hne] at hp
          exact ⟨by omega, b :: pre, Spelled.keep hu hp, by rw [hv, hval1]; simp⟩
        · rintro ⟨hn, pre0, hsp, hv0⟩
          refine ⟨xs.length + 1, by omega,
            (walk_iff xs acc1 v (xs.length + 1) (by omega)).mpr ⟨rfl, ?_⟩⟩
          rw [hne]
          cases hsp with
          | @upper f' b' l' xs' ys h1 h2 hl hp => exact absurd ⟨h1, h2⟩ hu
          | @keep f' b' xs' ys hn' hp =>
              exact ⟨ys, hp, by rw [hv0, hval1]; simp⟩

/-- The loop over the noun from the empty accumulator: it ends with the spelling appended. -/
theorem loop_iff (xs : List Std.U8) (acc v : alloc.vec.Vec Std.U8)
    (room : acc.val.length + 2 * xs.length < UScalarTy.Usize.size) :
    descriptor.register.id_field_name_loop ⟨xs⟩ acc = .ok v ↔
      ∃ pre, Spelled acc.val.isEmpty xs pre ∧ v.val = acc.val ++ pre := by
  unfold descriptor.register.id_field_name_loop Aeneas.Bounded.loop
  constructor
  · intro h
    obtain ⟨n, _, run⟩ := iterate_sound h (by intro e; cases e)
    exact ((walk_iff xs acc v n room).mp run).2
  · intro h
    have run := (walk_iff xs acc v (xs.length + 1) room).mpr ⟨rfl, h⟩
    exact run.iterate_eq (Nat.le_refl _)

/-! ## The identifier -/

def NameOf (noun t : Str) : Prop :=
  ∃ out, Identifier noun.bytes.val out ∧
    ((Utf8Valid out ∧ t.bytes.val = out) ∨ (¬ Utf8Valid out ∧ t.bytes.val = []))

private theorem spells (xs : List Std.U8) (f : Bool) : ∃ pre, Spelled f xs pre := by
  induction xs generalizing f with
  | nil => exact ⟨_,.nil⟩
  | cons b xs ih =>
    obtain ⟨_,tail⟩ := ih false
    by_cases cap : 65 ≤ b.val ∧ b.val ≤ 90
    · exact ⟨_,.upper (l := lowered b cap) cap.1 cap.2 rfl tail⟩
    exact ⟨_,.keep cap tail⟩

theorem id_field_name_gives (noun : Str)
    (room : 2 * noun.bytes.val.length + 3 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.register.id_field_name noun) (NameOf noun) := by
  have hnew : (alloc.vec.Vec.new Std.U8).val = [] := rfl
  have hAs : alloc.string.String.as_bytes noun = .ok noun.bytes := rfl
  have hInto : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter noun.bytes =
      .ok ⟨noun.bytes.val⟩ := rfl
  have hsv : (Array.to_slice (Array.make (⟨3, by decide⟩ : Std.Usize)
      [(⟨95, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨100, by decide⟩ : Std.U8)])).val
      = [⟨95, by decide⟩, ⟨105, by decide⟩, ⟨100, by decide⟩] := rfl
  apply Gives.of_total
  · obtain ⟨pre,hp⟩ := spells noun.bytes.val true
    have hpl := spelled_length hp
    obtain ⟨bytes,hbv⟩ := exists_vec pre (by omega)
    obtain ⟨bytes1,hb1⟩ := exists_vec
      (pre ++ [⟨95, by decide⟩, ⟨105, by decide⟩, ⟨100, by decide⟩]) (by simp;omega)
    have run := (loop_iff noun.bytes.val (alloc.vec.Vec.new Std.U8) bytes
      (by rw [hnew];simp only [List.length_nil];omega)).mpr
      ⟨pre,hp,by rw [hbv,hnew,List.nil_append]⟩
    unfold descriptor.register.id_field_name
    simp only [hAs,hInto,bind_ok,run,lift_ok]
    have ext := (extend_u8_iff bytes bytes1 _).mpr
      ⟨by rw [hsv,hbv];simp;omega,by rw [hb1,hsv,hbv]⟩
    rw [ext,bind_ok]
    rcases parse_total bytes1 with ⟨valid,ok⟩ | ⟨invalid,_,err⟩
    · rw [ok,bind_ok]
      exact ⟨_,rfl,_,⟨pre,hp,hb1⟩,.inl ⟨valid,rfl⟩⟩
    · rw [err,bind_ok]
      exact ⟨_,rfl,_,⟨pre,hp,hb1⟩,.inr ⟨invalid,rfl⟩⟩
  rintro ⟨x⟩ ⟨y⟩ ⟨_,⟨p,hp,rfl⟩,a⟩ ⟨_,⟨q,hq,rfl⟩,b⟩
  cases spelled_unique hp hq
  congr 1
  apply Slice.val_inj
  rcases a with ⟨h,e⟩ | ⟨h,e⟩ <;> rcases b with ⟨k,d⟩ | ⟨k,d⟩ <;>
    first | exact e.trans d.symm | contradiction

#print axioms id_field_name_gives

end AuthzProof.IdField
