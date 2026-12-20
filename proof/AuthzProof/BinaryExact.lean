module
public import AuthzProof.BinaryConsume
public import AuthzProof.DecodedSound
public import AuthzProof.Follow

/-! The protobuf decoder returns a message exactly when the bytes are a request that means it. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do request.binary
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.BinaryRules
open Triple RequestTree

/-- The stack of open messages, innermost first. -/
def stack (d : Decoder) : List Frame := d.frames.val.reverse

theorem lands_fits {bytes : Bytes} {f : Frame} {fs st : List Frame} {off rs a n} (l : Lands bytes f fs st off rs a)
    (fits : ∀ g ∈ f :: fs, g.end.val ≤ n) : ∀ g ∈ st, g.end.val ≤ n := by
  have hf := fits f (.head _)
  cases a with
  | close => obtain ⟨rfl, _⟩ := l; exact fun g h => fits g (.tail _ h)
  | stay => obtain ⟨rfl, _⟩ := l; exact fits
  | sized =>
    obtain ⟨g, rfl, _, _, _, _, le, _⟩ := l
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact fits x h
  | group =>
    obtain ⟨g, rfl, _, _, _, e, _⟩ := l
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · rw [e]; exact hf
    · exact fits x h

theorem located_any (bytes : Slice Std.U8) (off stop : Std.Usize) :
    ⦃⌜True⌝⦄ request.binary.occurrence bytes off stop ⦃⇓? r => ⌜off.val ≤ stop.val ∧ match r with
      | .Ok t => ∃ after, Located bytes.val off.val stop.val t after
      | .Err _ => Unreadable (win bytes.val off.val stop.val)⌝⦄ := by
  have within : ⦃⌜True⌝⦄ request.binary.occurrence bytes off stop ⦃⇓? _ => ⌜off.val ≤ stop.val⌝⦄ := by
    refine partial_iff.mpr fun _ _ run => ?_
    rw [request.binary.occurrence] at run
    obtain ⟨A, eA, run⟩ := Follow.passed run
    obtain ⟨B, eB, _⟩ := Follow.passed run
    have hA := of_ok (slice_split_any _ _) trivial eA
    have hB := of_ok (slice_split_any _ _) trivial eB
    have := hB.1
    rw [hA.2.1, List.length_take] at this
    omega
  exact partial_iff.mpr fun _ _ run => ⟨of_ok within trivial run, of_ok (occurrence_any _ _ _) trivial run⟩

/-- With one whole message open, what is left to read is the message. -/
theorem unwinds_whole {s : descriptor.schema.Schema} {d : descriptor.Method} {bytes : Bytes} {f : Frame} {rs out : Rows}
    (he : f.end.val = bytes.length) (hd : f.delimiter.val = 0) (hr : f.row.val = 0) :
    Unwinds s d bytes out [f] 0 rs ↔ Run s d (here f) 0 0 bytes [] rs out := by
  have whole : win bytes 0 f.end.val = bytes := by rw [he]; simp [win]
  simp only [Unwinds, whole, hd, hr]
  constructor
  · rintro ⟨o, mid, _, r, rfl⟩
    rw [r.complete rfl] at r; exact r
  · intro r
    exact ⟨_, out, Nat.le_refl _, by rw [win_self]; exact r, rfl⟩

theorem decode_any (s : descriptor.schema.Schema) (d : descriptor.Method) (bytes : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.binary.decode s d bytes ⦃⇓? o => ⌜match o with
      | .Ok m => ∀ m', Reads s d bytes.val m' ↔ m' = m
      | .Err _ => ∀ m, ¬ Reads s d bytes.val m⌝⦄ := by
  have loop : ∀ dec₀ : Decoder, (∀ f ∈ stack dec₀, f.end.val ≤ bytes.val.length) →
      ⦃⌜True⌝⦄ request.binary.decode_loop s d.rpc d.input d.disposition d.effect d.requirements d.address d.batch d.item_filter
        d.server_streaming d.writer bytes dec₀ ⟨0, by decide⟩
      ⦃⇓? o => ⌜match o with
        | .Ok m => ∀ out, Unwinds s d bytes.val out (stack dec₀) 0 dec₀.rows.val ↔ m.rows.val = out
        | .Err _ => ∀ out, ¬ Unwinds s d bytes.val out (stack dec₀) 0 dec₀.rows.val⌝⦄ := by
    intro dec₀ fits₀
    refine loop_partial
      (body := fun (x : Decoder × Std.Usize) => request.binary.decode_loop.body s d.rpc d.input d.disposition d.effect
        d.requirements d.address d.batch d.item_filter d.server_streaming d.writer bytes x.1 x.2)
      (fun x => (∀ f ∈ stack x.1, f.end.val ≤ bytes.val.length) ∧ ∀ out,
        Unwinds s d bytes.val out (stack dec₀) 0 dec₀.rows.val ↔ Unwinds s d bytes.val out (stack x.1) x.2.val x.1.rows.val)
      _ ?_ (dec₀, ⟨0, by decide⟩) ⟨fits₀, fun _ => Iff.rfl⟩
    rintro ⟨dec, off⟩ ⟨fits, same⟩
    dsimp only at fits same ⊢
    simp only [same]
    have top : ∀ {i : Std.Usize} {f}, i.val = dec.frames.val.length - 1 → dec.frames.val[i.val]? = some f →
        ∃ fs, stack dec = f :: fs ∧ dec.frames.val.dropLast.reverse = fs := by
      intro i f hi h
      rw [hi, ← List.getLast?_eq_getElem?] at h
      obtain ⟨l, e⟩ := List.getLast?_eq_some_iff.mp h
      exact ⟨l.reverse, by rw [stack, e]; simp, by rw [e]; simp⟩
    have consume : ∀ dec f t, ⦃⌜True⌝⦄ request.binary.Decoder.consume dec s
        (descriptor.Method.mk d.rpc d.input d.disposition d.effect d.requirements d.address d.batch d.item_filter
          d.server_streaming d.writer) bytes f t ⦃⇓? o => ⌜∀ off after fs,
        Located bytes.val off f.end.val t after → dec.frames.val.reverse = f :: fs → Agrees s d bytes.val f fs off dec.rows.val o⌝⦄ :=
      fun _ _ _ => partial_iff.mpr fun _ _ run _ _ _ loc st => of_ok (consume_any bytes loc st) trivial run
    have last : ∀ {i : Std.Usize}, i.val + 1 = dec.frames.len.val → i.val = dec.frames.val.length - 1 := by
      intro i h
      have : dec.frames.len.val = dec.frames.val.length := rfl
      omega
    unfold request.binary.decode_loop.body
    mvcgen [-Triple.sub_spec, minus_any, RequestTree.index_any, pop_any, located_any, consume]
    · rename_i em
      intro out
      rw [stack, List.isEmpty_iff.mp em]; exact Iff.rfl
    · rename_i i hi
      have : dec.frames.len.val = dec.frames.val.length := rfl
      omega
    · rename_i i hi f e ne h
      obtain ⟨fs, st, _⟩ := top (last hi) h
      intro out u
      rw [st, e] at u
      have := ((unwinds_end (fits f (st ▸ .head _))).mp u).1
      rw [bne_iff_ne] at ne
      exact ne (UScalar.val_inj this)
    · rename_i i hi f e ne h p hp
      obtain ⟨fs, st, back⟩ := top (last hi) h
      have e' : stack { rows := dec.rows, frames := p.2 } = fs := by rw [stack, hp.2]; exact back
      refine ⟨fun g hg => fits g (st ▸ .tail _ (e' ▸ hg)), fun out => ?_⟩
      rw [e', st, e, unwinds_end (fits f (st ▸ .head _))]
      have zero : f.delimiter.val = 0 := by
        have := Decidable.not_not.mp (mt bne_iff_ne.mpr ne); rw [this]
      exact and_iff_right zero
    · rename_i i hi f ne h w hw t ew o ok u eo
      obtain ⟨fs, st, _⟩ := top (last hi) h
      rw [took.mp ew] at hw
      obtain ⟨le, after, loc⟩ := hw
      have got := ok _ _ _ loc st
      rw [Agrees, took.mp eo] at got
      obtain ⟨a, step, lands⟩ := got
      have ne' : win bytes.val off.val f.end.val ≠ [] := fun e => by
        have := win_length (off := off.val) (fits f (st ▸ .head _))
        rw [e, List.length_nil] at this
        exact ne (UScalar.val_inj (by omega))
      exact ⟨lands_fits lands (st ▸ fits), fun out => by rw [st]; exact unwinds_step (fits f (st ▸ .head _)) ne' step lands⟩
    · rename_i i hi f ne h w hw t ew o ok res eo
      obtain ⟨fs, st, _⟩ := top (last hi) h
      rw [took.mp ew] at hw
      obtain ⟨le, after, loc⟩ := hw
      have got := ok _ _ _ loc st
      obtain ⟨_, er, rfl⟩ := broke.mp eo
      rw [Agrees, er] at got
      have ne' : win bytes.val off.val f.end.val ≠ [] := fun e => by
        have := win_length (off := off.val) (fits f (st ▸ .head _))
        rw [e, List.length_nil] at this
        exact ne (UScalar.val_inj (by omega))
      intro out; rw [st]; exact unwinds_refused ne' got
    · rename_i i hi f ne h w hw res ew
      obtain ⟨fs, st, _⟩ := top (last hi) h
      obtain ⟨_, er, rfl⟩ := broke.mp ew
      rw [er] at hw
      obtain ⟨le, bad⟩ := hw
      have ne' : win bytes.val off.val f.end.val ≠ [] := fun e => by
        have := win_length (off := off.val) (fits f (st ▸ .head _))
        rw [e, List.length_nil] at this
        exact ne (UScalar.val_inj (by omega))
      intro out; rw [st]
      refine unwinds_refused ne' fun a step => ?_
      generalize f.message.map (·.val) = type at step
      cases step with
      | closes tag => exact (bad _ _ _ tag).2.1 rfl
      | field _ tag _ _ _ _ record =>
        obtain ⟨h3, h4, no⟩ := bad _ _ _ tag
        cases record with
        | bytes _ w sized => subst w; exact no _ (.bytes sized)
        | packed _ _ _ w sized => subst w; exact no _ (.bytes sized)
        | number _ _ _ sc => exact no _ (.number sc)
      | message _ tag _ _ _ _ sized => exact (bad _ _ _ tag).2.2 _ (.bytes sized)
      | group _ tag => exact (bad _ _ _ tag).1 rfl
      | unknown tag _ _ _ skip => exact (bad _ _ _ tag).2.2 _ skip
      | unknownGroup tag => exact (bad _ _ _ tag).1 rfl
  unfold request.binary.decode
  have start : ∀ {rows : alloc.vec.Vec request.Row} {frames : alloc.vec.Vec Frame} {r n},
      r = emptyRow → rows.val = (alloc.vec.Vec.new request.Row).val ++ [r] →
      frames.val = (alloc.vec.Vec.new Frame).val ++ [⟨some n, ⟨0, by decide⟩, Slice.len bytes, ⟨0, by decide⟩⟩] →
      TypeAt s d.input n.val → ¬ Slice.len bytes > (⟨4194304, by decide⟩ : Std.Usize) →
      ∀ m : request.Message, Unwinds s d bytes.val m.rows.val (stack ⟨rows, frames⟩) 0 rows.val ↔ Reads s d bytes.val m := by
    intro rows frames r n hr hrows hframes ty small m
    have small : bytes.val.length ≤ 4194304 := Nat.not_lt.mp small
    have e : stack ⟨rows, frames⟩ = [⟨some n, ⟨0, by decide⟩, Slice.len bytes, ⟨0, by decide⟩⟩] := by
      rw [stack, hframes]; rfl
    have e' : rows.val = [emptyRow] := by rw [hrows, hr]; rfl
    rw [e, e', unwinds_whole rfl rfl rfl]
    constructor
    · exact fun run => ⟨small, _, ty, run⟩
    · rintro ⟨_, i, ty', run⟩
      cases ty.unique ty'; exact run
  mvcgen [message_id_any, empty_any, push_any, loop]
  · rename_i big
    rintro m ⟨small, _⟩
    exact Nat.not_lt.mpr small big
  · rename_i small w hw n ew r hr rows hrows frames hframes o
    rw [took.mp ew] at hw
    have same := start hr hrows hframes hw small
    cases o with
    | Ok m =>
      intro only m'
      rw [← same m', only]
      exact ⟨fun e => by cases m; cases m'; cases Slice.val_inj e; rfl, fun e => e ▸ rfl⟩
    | Err => exact fun none m reads => none _ ((same m).mpr reads)
  · rename_i frames
    intro hframes f hf
    rw [stack, List.mem_reverse, hframes] at hf
    rcases List.mem_append.mp hf with h | h
    · cases h
    · rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  · rename_i w hw res ew
    obtain ⟨_, er, rfl⟩ := broke.mp ew
    rw [er] at hw
    rintro m ⟨_, i, ty, _⟩
    exact hw i ty

/-- The protobuf decoder returns a message exactly when the bytes are a request that means it. -/
theorem decode_exact (s : descriptor.schema.Schema) (d : descriptor.Method) (bytes : Slice Std.U8) (m : request.Message) :
    request.binary.decode s d bytes = .ok (.Ok m) ↔ Reads s d bytes.val m := by
  refine ⟨fun run => (of_ok (decode_any s d bytes) trivial run m).mpr rfl, fun reads => ?_⟩
  obtain ⟨o, run, _⟩ := total (DecodedSound.binary_spec s d bytes) trivial
  have law := of_ok (decode_any s d bytes) trivial run
  cases o with
  | Err => exact (law m reads).elim
  | Ok m' => exact (law m).mp reads ▸ run

/-- It refuses exactly the bytes that are no such request. -/
theorem refuse_exact (s : descriptor.schema.Schema) (d : descriptor.Method) (bytes : Slice Std.U8) :
    (∃ e, request.binary.decode s d bytes = .ok (.Err e)) ↔ ∀ m, ¬ Reads s d bytes.val m := by
  constructor
  · rintro ⟨e, run⟩
    exact of_ok (decode_any s d bytes) trivial run
  · intro none
    obtain ⟨o, run, _⟩ := total (DecodedSound.binary_spec s d bytes) trivial
    cases o with
    | Err e => exact ⟨e, run⟩
    | Ok m => exact (none m ((of_ok (decode_any s d bytes) trivial run m).mpr rfl)).elim
end AuthzProof.BinaryRules
