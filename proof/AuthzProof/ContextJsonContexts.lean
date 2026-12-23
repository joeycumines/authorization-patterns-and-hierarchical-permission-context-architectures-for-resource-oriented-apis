module
public import AuthzProof.ContextJsonParts

/-! §4.4. The contexts of a ProtoJSON response, read in order: the same rules
    as on the binary wire. A context that is wrong on its own is dropped and
    counted; an anchor claimed twice refuses the response. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextJson
open Triple ContextWire

/-- A boolean field, false when absent. -/
def Flag (doc : json.Document) : Option Std.Usize → Answer Bool → Prop
  | none => (· = .Ok false)
  | some i => Node doc i fun v => Decided (fun b => v = .Bool b) .MalformedWire

theorem sole_flag (doc o) : Sole (Flag doc o) := by
  cases o
  · exact sole_eq _
  · exact sole_node fun _ => sole_decided fun _ _ h g => json.Value.Bool.inj (h.symm.trans g)

/-- What follows once the context's own anchor is known to be new. -/
def RestAt (doc : json.Document) (asked claims omitted : Option Std.Usize) (anchor : name.Name) (anchors requested : Path) :
    Answer context.Context × Taken → Prop :=
  Keep (Items doc asked) (anchors, requested) fun asked =>
  Keep (Each (AnchorAt doc) asked.val) (anchors, requested) fun names out =>
    ∃ step requested', Claimed requested [] names.val (step, requested') ∧ match step with
      | .Err e => out = (.Err e, (anchors, requested'))
      | .Ok () =>
        (Keep (Items doc claims) (anchors, requested') fun claims =>
         Keep (Each (ClaimAt doc) claims.val) (anchors, requested') fun claims =>
         Keep (Flag doc omitted) (anchors, requested') fun omitted out =>
          out = (.Ok ⟨anchor, names, claims, omitted⟩, (anchors, requested'))) out

def ContextAt (doc : json.Document) (i : Std.Usize) (taken : Taken) : Answer context.Context × Taken → Prop :=
  Keep (Pairs_ doc i) taken fun pairs =>
  Keep (Field doc pairs.val (bytes% "anchor").val (bytes% "anchor").val) taken fun anchor =>
  Keep (Field doc pairs.val (bytes% "requestedAnchors").val (bytes% "requested_anchors").val) taken fun asked =>
  Keep (Field doc pairs.val (bytes% "claims").val (bytes% "claims").val) taken fun claims =>
  Keep (Field doc pairs.val (bytes% "descendantsOmitted").val (bytes% "descendants_omitted").val) taken fun omitted =>
  Keep (Needed .InvalidContext (AnchorAt doc) anchor) taken fun anchor out =>
    (Seen taken.1 anchor ∧ out = (.Err .MalformedWire, taken)) ∨
    (¬ Seen taken.1 anchor ∧ RestAt doc asked claims omitted anchor (taken.1 ++ [anchor]) taken.2 out)

theorem sole_rest (doc a b c anchor anchors requested) : Sole (RestAt doc a b c anchor anchors requested) := by
  refine (sole_items _ _).keep fun _ => (sole_each (sole_anchor_at doc) _).keep fun names => ?_
  rintro a b ⟨s, r, c, h⟩ ⟨s', r', c', g⟩
  cases sole_claimed _ _ _ _ _ c c'
  cases s with
  | Err e => exact h.trans g.symm
  | Ok u =>
    exact (sole_items _ _).keep (fun _ => (sole_each (sole_claim_at doc) _).keep fun _ => (sole_flag _ _).keep fun _ => sole_eq _) _ _ h g

theorem sole_context_at (doc i taken) : Sole (ContextAt doc i taken) :=
  (sole_pairs _ _).keep fun _ => (sole_field _ _ _ _).keep fun _ => (sole_field _ _ _ _).keep fun _ =>
  (sole_field _ _ _ _).keep fun _ => (sole_field _ _ _ _).keep fun _ => (sole_needed (sole_anchor_at doc) _).keep fun anchor => by
    rintro a b (⟨s, rfl⟩ | ⟨s, h⟩) (⟨t, rfl⟩ | ⟨t, g⟩)
    · rfl
    · exact (t s).elim
    · exact (s t).elim
    · exact sole_rest _ _ _ _ _ _ _ _ _ h g

/-- `stage_bind` for the reader of a context, which hands back the anchors it has seen. -/
theorem keep_bind {α : Type} {p : Result (Answer α)} {read : Answer α → Prop} {anchors requested : Names}
    {k : Answer α → Result (Answer context.Context × Names × Names)} {next : α → Answer context.Context × Taken → Prop}
    (first : Runs1 p read) (ok : ∀ a, read (.Ok a) → Reads1 (k (.Ok a)) (next a))
    (err : ∀ e, k (.Err e) = .ok (.Err e, anchors, requested)) :
    Reads1 (p >>= k) (Keep read (anchors.val, requested.val) next) := by
  obtain ⟨r, run, law⟩ := first
  rw [run, bind_ok]
  cases r with
  | Ok a => exact keep_ok law (ok a law)
  | Err e => exact keep_err law (err e)

theorem keep_list {β : Type} {items : Slice Std.Usize} {read : Std.Usize → Answer β → Prop} {p : Result (Answer Unit × Vec β)}
    {anchors requested : Names} (filled : Runs1 p (Filled read items.val))
    {k : Answer Unit × Vec β → Result (Answer context.Context × Names × Names)} {next : Vec β → Answer context.Context × Taken → Prop}
    (ok : ∀ all, Each read items.val (.Ok all) → Reads1 (k (.Ok (), all)) (next all))
    (err : ∀ e all, k (.Err e, all) = .ok (.Err e, anchors, requested)) :
    Reads1 (p >>= k) (Keep (Each read items.val) (anchors.val, requested.val) next) := by
  obtain ⟨⟨r, acc⟩, run, all, law, same⟩ := filled
  rw [run, bind_ok]
  cases all with
  | Ok all => cases same; exact keep_ok law (ok _ law)
  | Err e => cases same; exact keep_err law (err e _)

theorem Items.small {doc o items} (s : Sound doc) (h : Items doc o (.Ok items)) : items.val.length ≤ 4194304 := by
  cases o with
  | none => obtain ⟨t, z, e⟩ := h; cases e; rw [z]; exact Nat.zero_le _
  | some i => exact s.few _ (List.mem_of_getElem? (h : At doc i _))

theorem context_at_total {doc : json.Document} (sound : Sound doc) {i} (h : Here doc i) (anchors requested : Names)
    (roomA : anchors.val.length + 1 < UScalarTy.Usize.size)
    (roomR : requested.val.length + 4194304 < UScalarTy.Usize.size) :
    Reads1 (context.codec.parse_context_json doc i anchors requested) (ContextAt doc i (anchors.val, requested.val)) := by
  unfold context.codec.parse_context_json
  obtain ⟨r, run, law⟩ := pairs_total h
  obtain ⟨v, a⟩ := h.at_
  rw [a.index, bind_ok] at run ⊢
  rw [run, bind_ok]
  cases r with
  | Err e => exact keep_err law rfl
  | Ok pairs =>
  refine keep_ok law ?_
  have led := sound.led law
  refine keep_bind (field_total doc pairs _ _ led) (fun anchor f => ?_) (fun _ => rfl)
  refine keep_bind (field_total doc pairs _ _ led) (fun asked g => ?_) (fun _ => rfl)
  refine keep_bind (field_total doc pairs _ _ led) (fun claims k => ?_) (fun _ => rfl)
  refine keep_bind (field_total doc pairs _ _ led) (fun omitted l => ?_) (fun _ => rfl)
  have f := f.inside led; have g := g.inside led; have k := k.inside led; have l := l.inside led
  cases anchor with
  | none => exact keep_err rfl rfl
  | some anchor =>
  refine keep_bind (anchor_at_total sound (f _ rfl)) (fun anchor _ => ?_) (fun _ => rfl)
  obtain ⟨⟨step, anchors'⟩, r3, l3⟩ := total (record_anchor_spec anchor anchors) roomA
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [r3, bind_ok]
  cases step with
  | Err e =>
    obtain ⟨rfl, seen, same⟩ := l3
    exact ⟨(.Err .MalformedWire, anchors', requested), rfl, .inl ⟨seen, by rw [seenAs, same]⟩⟩
  | Ok u =>
  obtain ⟨free, grown⟩ := l3
  suffices h : Reads1 _ (RestAt doc asked claims omitted anchor anchors'.val requested.val) from
    h.imp fun _ ⟨e, l⟩ => ⟨e, .inr ⟨free, by rw [← grown]; exact l⟩⟩
  refine keep_bind (items_total g) (fun items m => ?_) (fun _ => rfl)
  refine keep_list (anchors_filled sound items (m.here sound)) (fun names each => ?_) (fun _ _ => rfl)
  have few : names.val.length ≤ 4194304 := by
    have a := ListReads.count each
    have b := m.small sound
    omega
  obtain ⟨⟨step, requested'⟩, r6, l6⟩ := requested_total names requested (by omega)
  simp only [Vec.deref_eq, bind_ok]
  rw [r6, bind_ok]
  cases step with
  | Err e => exact ⟨(.Err e, anchors', requested'), rfl, _, _, l6, rfl⟩
  | Ok u =>
  suffices h : Reads1 _ (Keep (Items doc claims) (anchors'.val, requested'.val) fun claims =>
      Keep (Each (ClaimAt doc) claims.val) (anchors'.val, requested'.val) fun claims =>
      Keep (Flag doc omitted) (anchors'.val, requested'.val) fun omitted out =>
        out = (.Ok ⟨anchor, names, claims, omitted⟩, (anchors'.val, requested'.val))) from
    h.imp fun _ ⟨e, l⟩ => ⟨e, _, _, l6, l⟩
  refine keep_bind (items_total k) (fun groups m => ?_) (fun _ => rfl)
  refine keep_list (claims_filled sound groups (m.here sound)) (fun claims _ => ?_) (fun _ _ => rfl)
  cases omitted with
  | none => exact keep_ok (read := Flag doc none) (a := false) rfl ⟨_, rfl, rfl⟩
  | some i =>
  obtain ⟨v, a⟩ := (l i rfl).at_
  simp only [bind_ok]
  rw [a.index, bind_ok]
  cases v with
  | Bool b => exact keep_ok (read := Flag doc (some i)) (a := b) ⟨_, a, rfl⟩ ⟨_, rfl, rfl⟩
  | Null | Number _ | String _ | Array _ | Object _ =>
    exact keep_err (read := Flag doc (some i)) (e := .MalformedWire) ⟨_, a, rfl, fun ⟨_, h⟩ => by cases h⟩ rfl

/-! ## All contexts -/

inductive ContextsAt (doc : json.Document) : List Std.Usize → Taken → Contexts → Prop
  | done {taken} : ContextsAt doc [] taken (.Ok ([], 0))
  | fatal {i is taken taken' e} (read : ContextAt doc i taken (.Err e, taken')) (hard : e ≠ .InvalidContext) :
      ContextsAt doc (i :: is) taken (.Err e)
  | next {i is taken taken' one out} (read : ContextAt doc i taken (one, taken')) (soft : ∀ e, one = .Err e → e = .InvalidContext)
      (rest : ContextsAt doc is taken' out) : ContextsAt doc (i :: is) taken (tally one out)

theorem sole_contexts_at (doc is taken) : Sole (ContextsAt doc is taken) := by
  intro a b h
  induction h generalizing b with
  | done => intro g; cases g; rfl
  | fatal read hard => intro g; cases g with
    | fatal read' _ => cases sole_context_at _ _ _ _ _ read read'; rfl
    | next read' soft _ => cases sole_context_at _ _ _ _ _ read read'; exact (hard (soft _ rfl)).elim
  | next read soft _ ih => intro g; cases g with
    | fatal read' hard => cases sole_context_at _ _ _ _ _ read read'; exact (hard (soft _ rfl)).elim
    | next read' _ rest => cases sole_context_at _ _ _ _ _ read read'; rw [ih _ rest]

theorem ContextAt.size {doc i} {taken : Taken} {out} (sound : Sound doc) (h : ContextAt doc i taken out) :
    out.2.1.length ≤ taken.1.length + 1 ∧ out.2.2.length ≤ taken.2.length + 4194304 := by
  have still : taken.1.length ≤ taken.1.length + 1 ∧ taken.2.length ≤ taken.2.length + 4194304 := ⟨by omega, by omega⟩
  cases h with
  | err => exact still
  | ok _ h => cases h with
    | err => exact still
    | ok _ h => cases h with
      | err => exact still
      | ok _ h => cases h with
        | err => exact still
        | ok _ h => cases h with
          | err => exact still
          | ok _ h => cases h with
            | err => exact still
            | ok _ h =>
              rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
              · exact still
              cases h with
              | err => exact ⟨by simp, by simp⟩
              | ok items h => cases h with
                | err => exact ⟨by simp, by simp⟩
                | ok names h =>
                  obtain ⟨step, rs, claimed, h⟩ := h
                  have a := claimed.size
                  have b := ListReads.count names
                  have c := Items.small sound items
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

/-- How the reader of the contexts ends. -/
def Told (r : Answer Unit × Vec context.Context × Std.Usize) : Contexts → Prop
  | .Ok (cs, n) => r.1 = .Ok () ∧ r.2.1.val = cs ∧ r.2.2.val = n
  | .Err e => r.1 = .Err e

theorem contexts_at_total {doc : json.Document} (sound : Sound doc) (items : Slice Std.Usize) (inside : ∀ i ∈ items.val, Here doc i)
    (few : items.val.length ≤ 4194304) :
    Runs1 (context.codec.parse_contexts_json doc items (Vec.new _) ⟨0, by decide⟩) fun r =>
      ∃ out, ContextsAt doc items.val ([], []) out ∧ Told r out := by
  have wide : 4194304 * 4194305 < UScalarTy.Usize.size := by decide
  unfold context.codec.parse_contexts_json context.codec.parse_contexts_json_loop
  rw [core.slice.Slice.iter, bind_ok]
  change Runs1 (loop (fun s : Iter Std.Usize × Vec context.Context × Std.Usize × Names × Names =>
    context.codec.parse_contexts_json_loop.body doc s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (⟨items.val⟩, Vec.new _, ⟨0, by decide⟩, Vec.new _, Vec.new _)) _
  refine turns_total (fun s => ∃ pre : List Std.Usize, items.val = pre ++ s.1.remaining ∧ s.2.1.val.length ≤ pre.length ∧
      s.2.2.1.val ≤ pre.length ∧ s.2.2.2.1.val.length ≤ pre.length ∧ s.2.2.2.2.val.length ≤ pre.length * 4194304 ∧
      ∀ out, ContextsAt doc s.1.remaining (s.2.2.2.1.val, s.2.2.2.2.val) out →
        ContextsAt doc items.val ([], []) (before s.2.1.val s.2.2.1.val out))
    (fun s => s.1.remaining.length) _ ?_ _ ⟨[], rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun out h => by
      have same : before (Vec.new context.Context).val 0 out = out := by
        rcases out with ⟨cs, n⟩ | e <;> simp [before]
      change ContextsAt doc items.val ([], []) (before (Vec.new context.Context).val 0 out)
      rw [same]; exact h⟩ (Nat.lt_succ_self _)
  rintro ⟨⟨rest⟩, acc, dropped, anchors, requested⟩ ⟨pre, split, few₁, few₂, few₃, few₄, back⟩
  dsimp only at split few₁ few₂ few₃ few₄ back
  dsimp only
  unfold context.codec.parse_contexts_json_loop.body
  cases rest with
  | nil =>
    exact .inr ⟨_, rfl, _, back _ .done, rfl, by simp, by simp⟩
  | cons i rest =>
    have long : items.val.length = pre.length + (rest.length + 1) := by rw [split]; simp
    have next : items.val = (pre ++ [i]) ++ rest := by rw [split]; simp
    obtain ⟨⟨one, anchors', requested'⟩, run, law⟩ := context_at_total sound (inside i (by rw [split]; simp)) anchors requested (by omega) (by omega)
    have size := law.size sound
    dsimp only [seenAs] at law size
    rw [core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
    dsimp only
    rw [run, bind_ok]
    cases one with
    | Ok c =>
      dsimp only
      rw [alloc.vec.Vec.push_of_lt acc c (by omega), bind_ok]
      refine .inl ⟨_, rfl, ⟨pre ++ [i], next, by simp; omega, by simp; omega, by simp; omega, by simp; omega, fun out rest => ?_⟩, Nat.lt_succ_self _⟩
      have := back _ (.next law (by simp) rest)
      rcases out with ⟨cs, n⟩ | e <;> simpa [before, tally] using this
    | Err e =>
      by_cases soft : e = .InvalidContext
      · subst soft
        have count : dropped + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨dropped.val + 1, by omega⟩ :=
          UScalar.add_eq_ok_iff.mpr rfl
        dsimp only
        rw [count, bind_ok]
        refine .inl ⟨_, rfl, ⟨pre ++ [i], next, by simp; omega, by simp; omega, by simp; omega, by simp; omega, fun out rest => ?_⟩, Nat.lt_succ_self _⟩
        have := back _ (.next law (by simp) rest)
        rcases out with ⟨cs, n⟩ | e
        · simpa [before, tally, Nat.add_assoc, Nat.add_comm 1] using this
        · simpa [before, tally] using this
      · have last := back _ (.fatal law soft)
        cases e <;> first | exact (soft rfl).elim | exact .inr ⟨_, rfl, _, last, rfl⟩

end AuthzProof.ContextJson
