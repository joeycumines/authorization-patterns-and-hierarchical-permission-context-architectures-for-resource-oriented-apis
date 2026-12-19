module
public import AuthzProof.Answer
public import AuthzProof.ServerLaws
public import AuthzProof.Denial
public import AuthzProof.RequestAddress
public import AuthzProof.RequestTree
public import AuthzProof.ResourceSize

/-! Every status the server builds is the one the contract describes. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.Answer
open Triple RequestTree
open DescriptorSize (extend_any)
attribute [local spec high] extend_any

/-! ## Fixed statuses -/

theorem fixed {domain code} {r m : Str} {reason message : String} (hr : said r.bytes = ascii reason)
    (hm : said m.bytes = ascii message) {st} (e : server.Status.error domain code r m = .ok st) :
    Fixed code reason message domain st := by
  rw [ServerLaws.status_error_exact] at e
  cases e
  exact ⟨rfl, hr, hm, rfl, rfl, rfl⟩

theorem fault_spec (d) : ⦃⌜True⌝⦄ server.Status.fault d ⦃⇓? st => ⌜Fault d st⌝⦄ :=
  partial_iff.mpr fun _ _ e => fixed (by decide) (by decide) e
theorem invalid_spec (d) : ⦃⌜True⌝⦄ server.Status.invalid_argument d ⦃⇓? st => ⌜Invalid d st⌝⦄ :=
  partial_iff.mpr fun _ _ e => fixed (by decide) (by decide) e
theorem not_found_spec (d) : ⦃⌜True⌝⦄ server.Status.not_found d ⦃⇓? st => ⌜Missing d st⌝⦄ :=
  partial_iff.mpr fun _ _ e => fixed (by decide) (by decide) e
theorem aborted_spec (d) : ⦃⌜True⌝⦄ server.Status.aborted d ⦃⇓? st => ⌜Aborted d st⌝⦄ :=
  partial_iff.mpr fun _ _ e => fixed (by decide) (by decide) e
theorem unimplemented_spec (d) : ⦃⌜True⌝⦄ server.Status.unimplemented d ⦃⇓? st => ⌜Unserved d st⌝⦄ :=
  partial_iff.mpr fun _ _ e => fixed (by decide) (by decide) e

/-! ## The text of a denial -/

/-- The bytes shown so far, and those still to come. -/
def Showing (s : List Std.U8) (x : core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8) : Prop :=
  ∃ kept, s = kept ++ x.1.remaining ∧ x.2.val.map UScalar.val = kept.flatMap shown ∧
    ∀ before b after, kept = before ++ b :: after →
      (before.flatMap shown).length < 65536 ∨ (128 ≤ b.val ∧ b.val < 192)

abbrev Next (it : core.slice.iter.Iter α) (r : Option α × core.slice.iter.Iter α) : Prop :=
  (r.1 = none → it.remaining = []) ∧ ∀ x, r.1 = some x → it.remaining = x :: r.2.remaining

theorem Next.last {it : core.slice.iter.Iter α} {r} (h : Next it r) (e : r.1 = none) : it.remaining = [] := h.1 e
theorem Next.more {it : core.slice.iter.Iter α} {r x} (h : Next it r) (e : r.1 = some x) :
    it.remaining = x :: r.2.remaining := h.2 x e

theorem apart {b : UScalar t} {n : Nat} (h : ∀ bound, b = ⟨n, bound⟩ → False) : b.val ≠ n := by
  rintro rfl; exact h b.bound rfl

theorem Showing.step {s it out b out'} {n} {w : List Std.U8} (h : Showing s (it, out)) (hn : Next it n) (hb : n.1 = some b)
    (go : out.val.length < 65536 ∨ (128 ≤ b.val ∧ b.val < 192))
    (eq : out'.val = out.val ++ w) (more : w.map UScalar.val = shown b) : Showing s (n.2, out') := by
  have hr := hn.2 b hb
  obtain ⟨kept, e, ho, hk⟩ := h
  refine ⟨kept ++ [b], by simp [e, hr], by simp [eq, more, ho], fun before c after eq => ?_⟩
  rcases List.eq_nil_or_concat after with rfl | ⟨after, d, rfl⟩
  · obtain ⟨rfl, h⟩ := List.append_inj' eq rfl
    cases h
    have : out.val.length = (kept.flatMap shown).length := by rw [← ho]; simp
    exact this ▸ go
  · refine hk before c after ?_
    have : kept ++ [b] = (before ++ c :: after) ++ [d] := by simpa using eq
    exact (List.append_inj' this rfl).1

theorem Showing.stop {s it out b} {n} (h : Showing s (it, out)) (hn : Next it n) (hb : n.1 = some b)
    (full : 65536 ≤ out.val.length) (fresh : b.val < 128 ∨ 192 ≤ b.val) : Shown s out.val := by
  have hr := hn.2 b hb
  obtain ⟨kept, e, ho, hk⟩ := h
  refine ⟨kept, b :: n.2.remaining, by simp [e, hr], ho, hk, ?_⟩
  rintro c after eq
  cases eq
  have : out.val.length = (kept.flatMap shown).length := by rw [← ho]; simp
  exact ⟨this ▸ full, fresh⟩

theorem Showing.done {s it out} (h : Showing s (it, out)) (hr : it.remaining = []) : Shown s out.val := by
  obtain ⟨kept, e, ho, hk⟩ := h
  exact ⟨kept, [], by simp [e, hr], ho, hk, by simp⟩

theorem diagnostic_spec (t) : ⦃⌜True⌝⦄ name.Text.diagnostic t ⦃⇓? r => ⌜Shown t.val r.val⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8) => name.Text.diagnostic_loop.body x.1 x.2)
    (Showing t.val) (fun r => Shown t.val r.val)
    (by
      rintro ⟨it, out⟩ ok
      dsimp only
      unfold name.Text.diagnostic_loop.body
      returned
      all_goals first
        | exact ok.done (by grind)
        | refine ok.stop ‹_› ‹_› ?_ ?_
        | refine ok.step ‹_› ‹_› ?_ ‹_› ?_
      all_goals first
        | (subst_vars; rfl)
        | (have := apart ‹∀ bound, _ = (⟨10, bound⟩ : Std.U8) → False›
           have := apart ‹∀ bound, _ = (⟨13, bound⟩ : Std.U8) → False›
           have := apart ‹∀ bound, _ = (⟨39, bound⟩ : Std.U8) → False›
           have := apart ‹∀ bound, _ = (⟨92, bound⟩ : Std.U8) → False›
           try have := apart ‹∀ bound, _ = (⟨127, bound⟩ : Std.U8) → False›
           grind [shown, ascii])
        | grind)
  unfold name.Text.diagnostic name.Text.diagnostic_loop
  returned [walk]
  all_goals first | assumption | exact ⟨[], by simp, by simp, by simp⟩

/-! ## Denials -/

theorem join_spec (a : name.Text) (s : Str) (b : name.Text) : ⦃⌜True⌝⦄ name.Text.join a s b
    ⦃⇓? r => ⌜said r = said a ++ said s.bytes ++ said b⌝⦄ := by
  unfold name.Text.join
  returned
  all_goals simp_all [said]

attribute [local spec high] join_spec

theorem denied_diagnostic_spec (d k r) : ⦃⌜True⌝⦄ server.Status.denied_diagnostic d k r
    ⦃⇓? st => ⌜Denial d k r.val st⌝⦄ := by
  unfold server.Status.denied_diagnostic
  returned
  all_goals
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
    simp_all only [said, decide_eq_true_eq, ite_true, ite_false, List.append_assoc]
    rfl

theorem denied_spec (d k s) : ⦃⌜True⌝⦄ server.Status.denied d k s
    ⦃⇓? st => ⌜∃ r, Shown s.val r ∧ Denial d k r st⌝⦄ := by
  unfold server.Status.denied
  returned [diagnostic_spec, denied_diagnostic_spec]
  exact fun h => ⟨_, ‹_›, h⟩

theorem shown_nil {r} (h : Shown [] r) : r = [] := by
  obtain ⟨kept, rest, e, hr, _⟩ := h
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
  simpa using hr

theorem intercalate_concat (sep : List α) (xs : List (List α)) (x : List α) :
    List.intercalate sep (xs ++ [x]) = if xs = [] then x else List.intercalate sep xs ++ sep ++ x := by
  induction xs with
  | nil => simp [List.intercalate]
  | cons y ys ih =>
    cases ys with
    | nil => simp [List.intercalate]
    | cons z zs => simp_all [List.intercalate, List.intersperse]

/-- The bytes of a name whose segments are not empty. -/
theorem to_bytes_spec (n : name.Name) :
    ⦃⌜True⌝⦄ name.Name.to_bytes n
    ⦃⇓? r => ⌜(∀ t ∈ n.segments.val, t.val ≠ []) →
      r.val = List.intercalate [Slash] (n.segments.val.map Slice.val)⌝⦄ := by
  refine partial_iff.mpr fun _ r e full => ?_
  refine of_ok (Q := fun r => r.val = List.intercalate [Slash] (n.segments.val.map Slice.val)) ?_ trivial e
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter name.Text × alloc.vec.Vec Std.U8) => name.Name.to_bytes_loop.body x.1 x.2)
    (fun x => ∃ done, n.segments.val = done ++ x.1.remaining ∧
      x.2.val = List.intercalate [Slash] (done.map Slice.val))
    (fun r => r.val = List.intercalate [Slash] (n.segments.val.map Slice.val))
    (by
      rintro ⟨it, out⟩ ok
      dsimp only at ok ⊢
      unfold name.Name.to_bytes_loop.body
      obtain ⟨done, same, eq⟩ := ok
      have empty : out.val = [] ↔ done = [] := by
        refine ⟨fun h => ?_, fun h => by simp [eq, h, List.intercalate]⟩
        rcases List.eq_nil_or_concat done with h' | ⟨pre, x, rfl⟩
        · exact h'
        · have := full x (by simp [same])
          simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil, intercalate_concat] at eq
          rw [eq] at h
          split at h <;> simp_all
      returned
      · have := Next.last ‹_› ‹_›
        rw [eq, same, this]; simp
      all_goals
        have := Next.more ‹_› ‹_›
        refine ⟨_, by rw [same, this]; exact (List.append_assoc done [_] _).symm, ?_⟩
        simp_all [intercalate_concat, Slash])
  unfold name.Name.to_bytes name.Name.to_bytes_loop
  returned [walk]
  all_goals first | assumption | exact ⟨[], by simp, by simp [List.intercalate]⟩

theorem parse_exact (s : Slice Std.U8) : ⦃⌜True⌝⦄ name.Name.parse s
    ⦃⇓? r => ⌜∀ p, r = .Ok p ↔ Spells s.val p⌝⦄ :=
  partial_iff.mpr fun _ _ e p => by
    rw [← NameParse.success utf8Test s p, e]; simp

theorem parent_exact (n) : ⦃⌜True⌝⦄ name.Name.parent n ⦃⇓? p => ⌜Above n p⌝⦄ :=
  partial_iff.mpr fun _ _ e => by rw [nameParent n] at e; cases e; rfl

theorem above_sub {xs : List α} {x} (h : x ∈ above xs) : x ∈ xs := List.mem_of_mem_take h

/-- The parent in a supplied name is text. -/
theorem parent_text {s : List Std.U8} {n p : name.Name} (h : Spells s n) (a : Above n p) :
    Utf8Valid (List.intercalate [Slash] (p.segments.val.map Slice.val)) := by
  obtain ⟨q, e, c⟩ := Denial.canonicalParent n (.inr ⟨s, h⟩)
  have same : q.segments.val = p.segments.val := (of_ok (parent_exact n) trivial e).trans a.symm
  rw [← same]
  rcases c with nil | ⟨b, hb⟩
  · rw [nil]; exact .nil
  · exact hb.2.2.2.2.2 ▸ hb.2.1

theorem parent_bytes {s : List Std.U8} {n p : name.Name} {b : Slice Std.U8}
    (hn : ∀ q, (.Ok n : core.result.Result name.Name name.NameError) = .Ok q ↔ Spells s q) (a : Above n p)
    (hb : (∀ t ∈ p.segments.val, t.val ≠ []) → b.val = List.intercalate [Slash] (p.segments.val.map Slice.val)) :
    Utf8Valid b.val ∧ ∃ path, Spells s path ∧ b.val = List.intercalate [Slash] ((above path.segments.val).map Slice.val) := by
  have h := (hn n).mp rfl
  have eq := hb fun t ht => (h.2.2.2.2.1 t (above_sub (a ▸ ht))).1
  exact ⟨eq ▸ parent_text h a, n, h, a ▸ eq⟩

theorem text_parsed (s : Slice Std.U8) : ⦃⌜True⌝⦄ name.Text.parse s
    ⦃⇓? r => ⌜Utf8Valid s.val → r = .Ok s⌝⦄ :=
  partial_iff.mpr fun _ _ e valid => by
    rcases Utf8.parse_total s with ⟨_, h⟩ | ⟨no, _⟩
    · rw [h] at e; cases e; rfl
    · exact (no valid).elim

attribute [local spec high] parse_exact parent_exact to_bytes_spec text_parsed

theorem check_denial_spec (d c) : ⦃⌜True⌝⦄ server.check_denial d c
    ⦃⇓? st => ⌜∃ r, Echo c r ∧ Denial d c.reported r st⌝⦄ := by
  have plain (h : ¬ (c.indirect = false ∧ (∃ t, c.target = .ParentOf t) ∧ ∃ path, Spells c.supplied.val path)) {st} :
      (∃ r, Shown c.supplied.val r ∧ Denial d c.reported r st) → ∃ r, Echo c r ∧ Denial d c.reported r st :=
    fun ⟨r, s, k⟩ => ⟨r, .inr ⟨h, s⟩, k⟩
  unfold server.check_denial
  returned [denied_spec, denied_diagnostic_spec, text_parsed]
  case vc5 | vc6 =>
    rename_i direct _ is _ n _ hn p ha b hb _ _ _ ht _
    obtain ⟨valid, path, spells, eq⟩ := parent_bytes hn ha hb
    have same := ht valid
    first
    | cases same
      exact fun k => ⟨_, .inl ⟨⟨by simpa using direct, ⟨_, is⟩, path, spells⟩, path, spells, eq⟩, k⟩
    | cases same
  all_goals
    refine plain ?_
    rintro ⟨h1, ⟨t, h2⟩, q, h3⟩
    first | grind | exact absurd ((‹∀ p : name.Name, _ ↔ _› q).mpr h3) (by simp)

theorem batch_denial_spec (d plan k) : ⦃⌜True⌝⦄ server.batch_denial d plan k
    ⦃⇓? st => ⌜∃ r, (match plan.parent with | some c => Shown c.supplied.val r | none => r = []) ∧ Denial d k r st⌝⦄ := by
  unfold server.batch_denial
  returned [denied_spec]
  · rintro ⟨r, s, h⟩; exact ⟨r, by simpa [*] using shown_nil s, h⟩
  · rintro ⟨r, s, h⟩; exact ⟨r, by simpa [*] using s, h⟩

end AuthzProof.Answer
