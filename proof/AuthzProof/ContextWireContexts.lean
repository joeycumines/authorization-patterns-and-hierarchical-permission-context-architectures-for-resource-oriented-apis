module
public import AuthzProof.ContextWireKeys

/-! §4.4. The contexts of a response, read in order. A context that is wrong
    on its own is dropped and counted. An anchor claimed twice, or a wire
    error anywhere, refuses the response, so the anchors seen so far matter
    even when they came from a dropped context. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

abbrev Path := List name.Name
/-- The anchors, and the requested anchors, of every earlier context. -/
abbrev Taken := Path × Path

/-- Claims requested names in order. A name may repeat within one context,
    but not across two. -/
inductive Claimed : Path → Path → Path → Answer Unit × Path → Prop
  | all : Claimed seen own [] (.Ok (), seen)
  | again (mine : Seen own n) (rest : Claimed seen own ns out) : Claimed seen own (n :: ns) out
  | taken (mine : ¬ Seen own n) (theirs : Seen seen n) : Claimed seen own (n :: ns) (.Err .MalformedWire, seen)
  | fresh (mine : ¬ Seen own n) (free : ¬ Seen seen n)
      (rest : Claimed (seen ++ [n]) (own ++ [n]) ns out) : Claimed seen own (n :: ns) out

theorem sole_claimed (seen own names) : Sole (Claimed seen own names) := by
  intro a b h
  induction h generalizing b with
  | all => intro g; cases g; rfl
  | again mine _ ih => intro g; cases g with
    | again _ r => exact ih _ r
    | taken no _ | fresh no _ _ => exact (no mine).elim
  | taken mine theirs => intro g; cases g with
    | again yes _ => exact (mine yes).elim
    | taken => rfl
    | fresh _ no _ => exact (no theirs).elim
  | fresh mine free _ ih => intro g; cases g with
    | again yes _ => exact (mine yes).elim
    | taken _ no => exact (free no).elim
    | fresh _ _ r => exact ih _ r

theorem Claimed.size {seen own names out} (h : Claimed seen own names out) :
    out.2.length ≤ seen.length + names.length := by
  induction h with
  | all | taken => simp
  | again _ _ ih => simp; omega
  | fresh _ _ _ ih => simp at ih ⊢; omega

theorem requested_total (names : Slice name.Name) (seen : Names)
    (room : seen.val.length + names.val.length < UScalarTy.Usize.size) :
    ∃ r, context.codec.record_requested_anchors names seen = .ok r ∧
      Claimed seen.val [] names.val (r.1, r.2.val) := by
  have fits := names.bound
  refine total (loop_total (body := fun s : Names × Names × Std.Usize =>
      context.codec.record_requested_anchors_loop.body names s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val ≤ names.val.length ∧ s.1.val.length ≤ seen.val.length + s.2.2.val ∧
      s.2.1.val.length ≤ s.2.2.val ∧
      ∀ out, Claimed s.1.val s.2.1.val (names.val.drop s.2.2.val) out → Claimed seen.val [] names.val out)
    (fun s => names.val.length - s.2.2.val) (fun r => Claimed seen.val [] names.val (r.1, r.2.val)) ?_
    (seen, Vec.new _, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, Nat.le_refl _, by simp, fun out h => by simpa using h⟩
    (by change names.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨seen', own, i⟩ ⟨le, few, few', back⟩
  dsimp only at le few few' back
  refine total_iff.mpr fun _ => ?_
  unfold context.codec.record_requested_anchors_loop.body
  dsimp only
  by_cases more : i.val < names.val.length
  · have h : i < Slice.len names := by change i.val < (Slice.len names).val; simpa using more
    rw [List.drop_eq_getElem_cons more] at back
    generalize at_ : names.val[i.val] = n at back
    have index : Slice.index_usize names i = .ok n := at_ ▸ Slice.index_usize_of_lt names i more
    obtain ⟨c, copy, rfl⟩ := total (copy_name n) trivial
    obtain ⟨mine, hasOwn, own_iff⟩ := total (contains_name_spec own c) trivial
    obtain ⟨theirs, hasSeen, seen_iff⟩ := total (contains_name_spec seen' c) trivial
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    simp only [h, ↓reduceIte, index, bind_ok, copy, Vec.deref_eq, hasOwn]
    cases mine with
    | true =>
      simp only [↓reduceIte, add, bind_ok]
      exact ⟨_, rfl, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        fun out rest => back out (.again (own_iff.mp rfl) rest)⟩, by dsimp only; omega⟩
    | false =>
      have notMine : ¬ Seen own.val c := fun s => by cases own_iff.mpr s
      simp only [Bool.false_eq_true, ↓reduceIte, hasSeen, bind_ok]
      cases theirs with
      | true =>
        simp only [↓reduceIte]
        exact ⟨_, rfl, back _ (.taken notMine (seen_iff.mp rfl))⟩
      | false =>
        have free : ¬ Seen seen'.val c := fun s => by cases seen_iff.mpr s
        simp only [Bool.false_eq_true, ↓reduceIte, alloc.vec.Vec.push_of_lt own c (by omega),
          alloc.vec.Vec.push_of_lt seen' c (by omega), add, bind_ok]
        exact ⟨_, rfl, ⟨by dsimp only; omega, by simp; omega, by simp; omega,
          fun out rest => back out (.fresh notMine free rest)⟩, by dsimp only; omega⟩
  · have h : ¬ i < Slice.len names := by change ¬ i.val < (Slice.len names).val; simpa using more
    simp only [h, ↓reduceIte]
    refine ⟨_, rfl, back _ ?_⟩
    rw [List.drop_eq_nil_iff.mpr (by omega)]
    exact .all

/-! ## One context -/

/-- A stage that leaves the anchors alone when it refuses. -/
inductive Keep {α β : Type} (read : Answer α → Prop) (taken : Taken)
    (next : α → Answer β × Taken → Prop) : Answer β × Taken → Prop
  | ok (found : read (.Ok a)) (further : next a out) : Keep read taken next out
  | err (failed : read (.Err e)) : Keep read taken next (.Err e, taken)

theorem Sole.keep {α β : Type} {read : Answer α → Prop} {taken : Taken} {next : α → Answer β × Taken → Prop}
    (first : Sole read) (rest : ∀ a, Sole (next a)) : Sole (Keep read taken next) := by
  intro a b h g
  cases h with
  | ok x n => cases g with
    | ok y m => cases first _ _ x y; exact rest _ _ _ n m
    | err y => cases first _ _ x y
  | err x => cases g with
    | ok y _ => cases first _ _ x y
    | err y => cases first _ _ x y; rfl

/-- What follows once the context's own anchor is known to be new. -/
def AfterAnchor (fs : List wire.Field) (anchor : name.Name) (anchors requested : Path) :
    Answer context.Context × Taken → Prop :=
  Keep (manyBytes 4 (by decide) fs) (anchors, requested) fun raw =>
    Keep (Each (fun v : Vec Std.U8 => AnchorReads v.val) raw.val) (anchors, requested) fun names out =>
      ∃ step requested', Claimed requested [] names.val (step, requested') ∧ match step with
        | .Err e => out = (.Err e, (anchors, requested'))
        | .Ok () => Keep (manyBytes 2 (by decide) fs) (anchors, requested') (fun raw =>
            Keep (Each (fun v : Vec Std.U8 => ClaimReads v.val) raw.val) (anchors, requested') fun claims =>
              Keep (oneWord 3 (by decide) fs) (anchors, requested') fun omitted out =>
                out = (.Ok ⟨anchor, names, claims, decide (orZero omitted ≠ 0)⟩, (anchors, requested'))) out

def ContextFields (fs : List wire.Field) (taken : Taken) : Answer context.Context × Taken → Prop :=
  Keep (manyBytes 1 (by decide) fs) taken fun all => Keep (Only .InvalidContext all) taken fun raw =>
    Keep (AnchorReads raw.val) taken fun anchor out =>
      (Seen taken.1 anchor ∧ out = (.Err .MalformedWire, taken)) ∨
      (¬ Seen taken.1 anchor ∧ AfterAnchor fs anchor (taken.1 ++ [anchor]) taken.2 out)

def ContextReads (bytes : Bytes) (taken : Taken) (out : Answer context.Context × Taken) : Prop :=
  (∃ fs, Framed bytes fs ∧ ContextFields fs.val taken out) ∨
  ((¬ ∃ fs, Framed bytes fs) ∧ out = (.Err .MalformedWire, taken))

theorem sole_anchor (bytes : Bytes) : Sole (AnchorReads bytes) := fun _ _ => AnchorReads.unique

theorem sole_after (fs anchor anchors requested) : Sole (AfterAnchor fs anchor anchors requested) := by
  refine (sole_bytes 4 _ fs).keep fun _ => (sole_each (fun v : Vec Std.U8 => sole_anchor v.val) _).keep fun names => ?_
  rintro a b ⟨s, r, c, h⟩ ⟨s', r', c', g⟩
  cases sole_claimed _ _ _ _ _ c c'
  cases s with
  | Err e => exact h.trans g.symm
  | Ok u =>
    exact (sole_bytes 2 _ fs).keep (fun _ => (sole_each (fun v : Vec Std.U8 => sole_claim v.val) _).keep fun _ =>
      (sole_word 3 _ fs).keep fun _ => sole_eq _) _ _ h g

theorem sole_context (bytes taken) : Sole (ContextReads bytes taken) := by
  have fields : ∀ fs, Sole (ContextFields fs taken) := fun fs =>
    (sole_bytes 1 _ fs).keep fun _ => (sole_only _ _).keep fun raw => (sole_anchor raw.val).keep fun anchor => by
      rintro a b (⟨s, rfl⟩ | ⟨s, h⟩) (⟨t, rfl⟩ | ⟨t, g⟩)
      · rfl
      · exact (t s).elim
      · exact (s t).elim
      · exact sole_after _ _ _ _ _ _ h g
  rintro a b (⟨f, p, h⟩ | ⟨bad, rfl⟩) (⟨f', p', g⟩ | ⟨bad', rfl⟩)
  · cases core.result.Result.Ok.inj (Frame.Meaning.unique p p'); exact fields _ _ _ h g
  · exact (bad' ⟨_, p⟩).elim
  · exact (bad ⟨_, p'⟩).elim
  · rfl

theorem ListReads.count {α β : Type} {read : α → Answer β → Prop} {xs : List α} {ys : List β}
    (h : ListReads read xs (.Ok ys)) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih => cases h with | readOne _ t => simp [ih t]

/-- The program's answer with its anchor vectors read as lists. -/
def seenAs (r : Answer context.Context × Names × Names) : Answer context.Context × Taken := (r.1, (r.2.1.val, r.2.2.val))

def Reads1 (p : Result (Answer context.Context × Names × Names)) (law : Answer context.Context × Taken → Prop) : Prop :=
  ∃ r, p = .ok r ∧ law (seenAs r)

theorem keep_ok {α : Type} {p} {read : Answer α → Prop} {taken : Taken} {next : α → Answer context.Context × Taken → Prop} {a : α}
    (found : read (.Ok a)) (h : Reads1 p (next a)) : Reads1 p (Keep read taken next) :=
  h.imp fun _ ⟨e, l⟩ => ⟨e, .ok found l⟩

theorem keep_err {α : Type} {p} {read : Answer α → Prop} {anchors requested : Names}
    {next : α → Answer context.Context × Taken → Prop} {e}
    (failed : read (.Err e)) (h : p = .ok (.Err e, anchors, requested)) :
    Reads1 p (Keep read (anchors.val, requested.val) next) := ⟨_, h, .err failed⟩

theorem anchors_each (raw : ByteVectors) : Runs1 (context.codec.decode_anchors_list raw)
    (Each (fun v : Vec Std.U8 => AnchorReads v.val) raw.val) := by
  obtain ⟨r, run, law⟩ := total (anchors_spec raw) trivial
  refine ⟨r, run, ?_⟩
  cases r with
  | Err e => exact law
  | Ok all =>
    obtain ⟨tail, reads, eq⟩ := law
    exact show ListReads _ _ (.Ok all.val) by rw [eq]; exact reads

theorem context_total (input : Slice Std.U8) (anchors requested : Names)
    (roomA : anchors.val.length + 1 < UScalarTy.Usize.size)
    (roomR : requested.val.length + 4194304 < UScalarTy.Usize.size) :
    Reads1 (context.codec.decode_context input anchors requested)
      (ContextReads input.val (anchors.val, requested.val)) := by
  unfold context.codec.decode_context
  rcases (frame_cases input).symm with ⟨e, decode, bad⟩ | ⟨fs, decode, framed, small⟩
  · exact ⟨(.Err .MalformedWire, anchors, requested), by rw [decode]; rfl, .inr ⟨bad, rfl⟩⟩
  suffices h : Reads1 _ (ContextFields fs.val (anchors.val, requested.val)) from
    h.imp fun _ ⟨e, l⟩ => ⟨e, .inl ⟨fs, framed, l⟩⟩
  obtain ⟨all, r1, l1⟩ := bytes_total fs (tag 1)
  rw [decode, bind_ok]
  dsimp only [Vec.deref_eq]
  rw [r1, bind_ok]
  cases all with
  | Err e => exact keep_err l1 rfl
  | Ok all =>
  refine keep_ok l1 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rcases only_total .InvalidContext all with ⟨many, bad⟩ | ⟨raw, one, only, idx⟩
  · exact keep_err bad (by rw [many]; rfl)
  refine keep_ok only ?_
  obtain ⟨anchor, r2, l2⟩ := total (anchor_spec raw) trivial
  rw [one, ite_eq_right Bool.false_ne_true, idx, bind_ok, r2, bind_ok]
  cases anchor with
  | Err e => exact keep_err l2 rfl
  | Ok anchor =>
  refine keep_ok l2 ?_
  obtain ⟨⟨step, anchors'⟩, r3, l3⟩ := total (record_anchor_spec anchor anchors) roomA
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [r3, bind_ok]
  cases step with
  | Err e =>
    obtain ⟨rfl, seen, same⟩ := l3
    exact ⟨(.Err .MalformedWire, anchors', requested), rfl, .inl ⟨seen, by rw [seenAs, same]⟩⟩
  | Ok u =>
  obtain ⟨free, grown⟩ := l3
  suffices h : Reads1 _ (AfterAnchor fs.val anchor anchors'.val requested.val) from
    h.imp fun _ ⟨e, l⟩ => ⟨e, .inr ⟨free, by rw [← grown]; exact l⟩⟩
  obtain ⟨raws, r4, l4⟩ := bytes_total fs (tag 4)
  dsimp only
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [r4, bind_ok]
  cases raws with
  | Err e => exact keep_err l4 rfl
  | Ok raws =>
  refine keep_ok l4 ?_
  obtain ⟨names, r5, l5⟩ := anchors_each raws
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [r5, bind_ok]
  cases names with
  | Err e => exact keep_err l5 rfl
  | Ok names =>
  refine keep_ok l5 ?_
  have few : names.val.length ≤ 4194304 := by
    have a := ListReads.count l5
    have b := l4.count
    change raws.val.length ≤ fs.val.length at b
    omega
  obtain ⟨⟨step, requested'⟩, r6, l6⟩ := requested_total names requested (by omega)
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [r6, bind_ok]
  cases step with
  | Err e => exact ⟨(.Err e, anchors', requested'), rfl, _, _, l6, rfl⟩
  | Ok u =>
  suffices h : Reads1 _ (Keep (manyBytes 2 (by decide) fs.val) (anchors'.val, requested'.val) (fun raw =>
      Keep (Each (fun v : Vec Std.U8 => ClaimReads v.val) raw.val) (anchors'.val, requested'.val) fun claims =>
        Keep (oneWord 3 (by decide) fs.val) (anchors'.val, requested'.val) fun omitted out =>
          out = (.Ok ⟨anchor, names, claims, decide (orZero omitted ≠ 0)⟩, (anchors'.val, requested'.val)))) from
    h.imp fun _ ⟨e, l⟩ => ⟨e, _, _, l6, l⟩
  obtain ⟨groups, r7, l7⟩ := bytes_total fs (tag 2)
  dsimp only
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [r7, bind_ok]
  cases groups with
  | Err e => exact keep_err l7 rfl
  | Ok groups =>
  refine keep_ok l7 ?_
  obtain ⟨claims, r8, l8⟩ := claims_total groups
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [r8, bind_ok]
  cases claims with
  | Err e => exact keep_err l8 rfl
  | Ok claims =>
  refine keep_ok l8 ?_
  obtain ⟨omitted, r9, l9⟩ := varint_total fs (tag 3)
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only
  rw [r9, bind_ok]
  cases omitted with
  | Err e => exact keep_err l9 rfl
  | Ok omitted =>
  refine keep_ok l9 ?_
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases omitted with
  | none => exact ⟨_, rfl, rfl⟩
  | some v =>
    refine ⟨_, rfl, ?_⟩
    have same : (v != (⟨0, by decide⟩ : Std.U64)) = decide (v.val ≠ 0) := by
      by_cases z : v = (⟨0, by decide⟩ : Std.U64)
      · subst z; rfl
      · have : v.val ≠ 0 := fun h => z (UScalar.val_inj h)
        rw [bne_iff_ne.mpr z, decide_eq_true this]
    dsimp only [seenAs]
    rw [same]
    rfl

/-! ## All contexts -/

abbrev Contexts := core.result.Result (List context.Context × Nat) context.ContextError

/-- One answer in front of the rest: kept, or dropped and counted. -/
def tally : Answer context.Context → Contexts → Contexts
  | _, .Err e => .Err e
  | .Ok c, .Ok (cs, n) => .Ok (c :: cs, n)
  | .Err _, .Ok (cs, n) => .Ok (cs, n + 1)

inductive ContextsRead : List (Vec Std.U8) → Taken → Contexts → Prop
  | done : ContextsRead [] taken (.Ok ([], 0))
  | fatal (read : ContextReads v.val taken (.Err e, taken')) (hard : e ≠ .InvalidContext) :
      ContextsRead (v :: vs) taken (.Err e)
  | next (read : ContextReads v.val taken (one, taken')) (soft : ∀ e, one = .Err e → e = .InvalidContext)
      (rest : ContextsRead vs taken' out) : ContextsRead (v :: vs) taken (tally one out)

theorem sole_contexts (raw taken) : Sole (ContextsRead raw taken) := by
  intro a b h
  induction h generalizing b with
  | done => intro g; cases g; rfl
  | fatal read hard => intro g; cases g with
    | fatal read' _ => cases sole_context _ _ _ _ read read'; rfl
    | next read' soft _ => cases sole_context _ _ _ _ read read'; exact (hard (soft _ rfl)).elim
  | next read soft _ ih => intro g; cases g with
    | fatal read' hard => cases sole_context _ _ _ _ read read'; exact (hard (soft _ rfl)).elim
    | next read' _ rest => cases sole_context _ _ _ _ read read'; rw [ih _ rest]

/-- Earlier results in front of the rest. -/
def before (cs : List context.Context) (n : Nat) : Contexts → Contexts
  | .Err e => .Err e
  | .Ok (ds, m) => .Ok (cs ++ ds, n + m)

/-- The program's answer with its vector and counter read as a list and a number. -/
def plain : Answer (Vec context.Context × Std.Usize) → Contexts
  | .Err e => .Err e
  | .Ok (cs, n) => .Ok (cs.val, n.val)

theorem ContextReads.size {bytes : Bytes} {taken : Taken} {out} (h : ContextReads bytes taken out) :
    out.2.1.length ≤ taken.1.length + 1 ∧ out.2.2.length ≤ taken.2.length + 4194304 := by
  rcases h.symm with ⟨_, rfl⟩ | ⟨fs, framed, h⟩
  · exact ⟨by simp, by simp⟩
  have small : fs.val.length ≤ 4194304 := Nat.le_trans framed.success_bounds.1 framed.success_bounds.2
  cases h with
  | err => exact ⟨by simp, by simp⟩
  | ok _ h => cases h with
    | err => exact ⟨by simp, by simp⟩
    | ok _ h => cases h with
      | err => exact ⟨by simp, by simp⟩
      | ok _ h =>
        rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
        · exact ⟨by simp, by simp⟩
        cases h with
        | err => exact ⟨by simp, by simp⟩
        | ok raws h => cases h with
          | err => exact ⟨by simp, by simp⟩
          | ok names h =>
            obtain ⟨step, rs, claimed, h⟩ := h
            have a := claimed.size
            have b := ListReads.count names
            have c := raws.count
            dsimp only at a
            cases step with
            | Err e => cases h; exact ⟨by simp, by dsimp only; omega⟩
            | Ok u => cases h with
              | err => exact ⟨by simp, by dsimp only; omega⟩
              | ok _ h => cases h with
                | err => exact ⟨by simp, by dsimp only; omega⟩
                | ok _ h => cases h with
                  | err => exact ⟨by simp, by dsimp only; omega⟩
                  | ok _ h => cases h; exact ⟨by simp, by dsimp only; omega⟩

theorem contexts_total (raw : ByteVectors) (few : raw.val.length ≤ 4194304) :
    ∃ r, context.codec.decode_contexts_list raw = .ok r ∧ ContextsRead raw.val ([], []) (plain r) := by
  have fits := raw.bound
  have wide : 4194304 * 4194305 < UScalarTy.Usize.size := by decide
  refine total (loop_total (body := fun s : Vec context.Context × Std.Usize × Names × Names × Std.Usize =>
      context.codec.decode_contexts_list_loop.body raw s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun s => s.2.2.2.2.val ≤ raw.val.length ∧ s.1.val.length ≤ s.2.2.2.2.val ∧ s.2.1.val ≤ s.2.2.2.2.val ∧
      s.2.2.1.val.length ≤ s.2.2.2.2.val ∧ s.2.2.2.1.val.length ≤ s.2.2.2.2.val * 4194304 ∧
      ∀ out, ContextsRead (raw.val.drop s.2.2.2.2.val) (s.2.2.1.val, s.2.2.2.1.val) out →
        ContextsRead raw.val ([], []) (before s.1.val s.2.1.val out))
    (fun s => raw.val.length - s.2.2.2.2.val) (fun r => ContextsRead raw.val ([], []) (plain r)) ?_
    (Vec.new _, ⟨0, by decide⟩, Vec.new _, Vec.new _, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, by simp, Nat.le_refl _, by simp, by simp, fun out h => by
      have same : before (Vec.new context.Context).val 0 out = out := by
        rcases out with ⟨cs, n⟩ | e <;> simp [before]
      change ContextsRead raw.val ([], []) (before (Vec.new context.Context).val 0 out)
      rw [same]; exact h⟩
    (by change raw.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨acc, dropped, anchors, requested, i⟩ ⟨le, few₁, few₂, few₃, few₄, back⟩
  dsimp only at le few₁ few₂ few₃ few₄ back
  refine total_iff.mpr fun _ => ?_
  unfold context.codec.decode_contexts_list_loop.body
  dsimp only
  by_cases more : i.val < raw.val.length
  · have h : i < Slice.len raw := by change i.val < (Slice.len raw).val; simpa using more
    rw [List.drop_eq_getElem_cons more] at back
    generalize at_ : raw.val[i.val] = v at back
    have index : Slice.index_usize raw i = .ok v := at_ ▸ Slice.index_usize_of_lt raw i more
    obtain ⟨⟨one, anchors', requested'⟩, run, law⟩ := context_total v anchors requested (by omega) (by omega)
    have size := law.size
    dsimp only [seenAs] at law size
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    simp only [h, ↓reduceIte, index, bind_ok, Vec.deref_eq, run]
    cases one with
    | Ok c =>
      dsimp only
      rw [alloc.vec.Vec.push_of_lt acc c (by omega), bind_ok, add, bind_ok]
      refine ⟨_, rfl, ⟨by dsimp only; omega, by simp; omega, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, fun out rest => ?_⟩, by dsimp only; omega⟩
      have := back _ (.next law (by simp) rest)
      rcases out with ⟨cs, n⟩ | e <;> simpa [before, tally] using this
    | Err e =>
      by_cases soft : e = .InvalidContext
      · subst soft
        have count : dropped + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨dropped.val + 1, by omega⟩ :=
          UScalar.add_eq_ok_iff.mpr rfl
        dsimp only
        rw [count, bind_ok, add, bind_ok]
        refine ⟨_, rfl, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, fun out rest => ?_⟩, by dsimp only; omega⟩
        have := back _ (.next law (by simp) rest)
        rcases out with ⟨cs, n⟩ | e
        · simpa [before, tally, Nat.add_assoc, Nat.add_comm 1] using this
        · simpa [before, tally] using this
      · have last := back _ (.fatal law soft)
        cases e <;> first | exact (soft rfl).elim | exact ⟨_, rfl, last⟩
  · have h : ¬ i < Slice.len raw := by change ¬ i.val < (Slice.len raw).val; simpa using more
    simp only [h, ↓reduceIte]
    rw [List.drop_eq_nil_iff.mpr (by omega)] at back
    exact ⟨_, rfl, by simpa [before, plain] using back _ .done⟩

end AuthzProof.ContextWire

#print axioms AuthzProof.ContextWire.contexts_total
