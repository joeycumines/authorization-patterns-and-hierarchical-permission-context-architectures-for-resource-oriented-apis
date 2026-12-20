module
public import AuthzProof.GuardRules
public import AuthzProof.RequestTree

/-! A mask path splits into exactly the segments its grammar reads (§4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.GuardsSplit
open Triple GuardRules RequestTree

abbrev Read := List (Std.U8 × Bool)

theorem less_any {t : UScalarTy} (a b : UScalar t) : ⦃⌜True⌝⦄ (a - b : Aeneas.Bounded.Result (UScalar t))
    ⦃⇓? c => ⌜c.val + b.val = a.val⌝⦄ :=
  partial_iff.mpr fun _ c e => by have := UScalar.sub_eq_ok_iff.mp e; omega

/-- Reason about the values the guard code returns, leaving aside the bounds `GuardsTotal` proves. -/
syntax "values" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| values) => `(tactic| values [])
  | `(tactic| values [$more,*]) => `(tactic|
    mvcgen [-Triple.add_spec, -Triple.sub_spec, -Triple.push_spec, -Triple.vec_index_spec,
      -Triple.vec_index_mut_spec, -Triple.text_parse_spec, -GuardsTotal.insert_index_spec, -GuardsTotal.insert_indices_spec,
      -GuardsTotal.add_field_spec, -GuardsTotal.add_member_spec, -GuardsTotal.in_oneof_spec,
      -GuardsTotal.names_spec, -GuardsTotal.continues_spec, -GuardsTotal.clear_siblings_spec,
      -GuardsTotal.writes_in_spec, -GuardsTotal.is_star_spec, -GuardsTotal.push_split_spec,
      -GuardsTotal.split_step_spec, -GuardsTotal.split_path_spec, -GuardsTotal.step_spec,
      -GuardsTotal.positions_spec, -GuardsTotal.step_back_spec, -GuardsTotal.walk_back_spec,
      -GuardsTotal.write_path_spec, -GuardsTotal.write_paths_spec, -GuardsTotal.write_all_spec,
      -GuardsTotal.replaces_spec, -GuardsTotal.write_mask_spec, -GuardsTotal.write_population_spec,
      -GuardsTotal.close_spec, -GuardsTotal.contains_permission_spec, -GuardsTotal.has_field_spec,
      -GuardsTotal.triggered_spec, -GuardsTotal.select_spec,
      add_any, less_any, push_any, index_any, index_mut_any, $more,*])

/-- The text a segment spells. -/
def Spelt (c : Read) (t : name.Text) : Prop :=
  c ≠ [] ∧ Utf8Valid t.val ∧ t.val = if c = [(Star, true)] then [Tick, Star, Tick] else c.map (·.1)

theorem Spelt.unique {c t u} (h : Spelt c t) (g : Spelt c u) : t = u := Slice.val_inj (h.2.2.trans g.2.2.symm)

/-- The segments still to come, once a segment has been read as far as `c`. -/
def Rest (q : Bool) (c : Read) (s : List Std.U8) (ts : List name.Text) : Prop :=
  (∃ c' t, Chars q s c' ∧ Spelt (c ++ c') t ∧ ts = [t]) ∨
  ∃ s₁ s₂ c' t rest, s = s₁ ++ Dot :: s₂ ∧ Chars q s₁ c' ∧ Spelt (c ++ c') t ∧ Path s₂ rest ∧ ts = t :: rest

theorem segment_iff {s t} : GuardRules.Segment s t ↔ ∃ c, Chars false s c ∧ Spelt c t := Iff.rfl

theorem rest_path {s ts} : Rest false [] s ts ↔ Path s ts := by
  constructor
  · rintro (⟨c, t, h, p, rfl⟩ | ⟨s₁, s₂, c, t, rest, rfl, h, p, g, rfl⟩)
    · exact .last (segment_iff.mpr ⟨c, h, p⟩)
    · exact .more (segment_iff.mpr ⟨c, h, p⟩) g
  · intro h
    cases h with
    | last h => obtain ⟨c, h, p⟩ := segment_iff.mp h; exact .inl ⟨c, _, h, p, rfl⟩
    | more h g => obtain ⟨c, h, p⟩ := segment_iff.mp h; exact .inr ⟨_, _, c, _, _, rfl, h, p, g, rfl⟩

theorem chars_nil {q c} : Chars q [] c ↔ q = false ∧ c = [] :=
  ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact .done⟩
theorem chars_tick {q s c} : Chars q (Tick :: s) c ↔ Chars (!q) s c :=
  ⟨fun h => by cases h with | tick h => exact h | byte ne => exact absurd rfl ne, .tick⟩
theorem chars_byte {q b s c} (ne : b ≠ Tick) : Chars q (b :: s) c ↔ (q = true ∨ b ≠ Dot) ∧ ∃ c', Chars q s c' ∧ c = (b, q) :: c' :=
  ⟨fun h => by cases h with | tick h => exact absurd rfl ne | byte _ ok h => exact ⟨ok, _, h, rfl⟩,
    by rintro ⟨ok, _, h, rfl⟩; exact .byte ne ok h⟩

theorem rest_nil {q c ts} : Rest q c [] ts ↔ q = false ∧ ∃ t, Spelt c t ∧ ts = [t] := by
  simp only [Rest, chars_nil]
  constructor
  · rintro (⟨_, t, ⟨rfl, rfl⟩, p, rfl⟩ | ⟨s₁, s₂, _, _, _, e, _⟩)
    · exact ⟨rfl, t, by simpa using p, rfl⟩
    · cases s₁ <;> cases e
  · rintro ⟨rfl, t, p, rfl⟩; exact .inl ⟨[], t, ⟨rfl, rfl⟩, by simpa using p, rfl⟩

theorem rest_tick {q c s ts} : Rest q c (Tick :: s) ts ↔ Rest (!q) c s ts := by
  simp only [Rest, chars_tick]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨s₁, s₂, c', t, rest, e, h, p⟩
    cases s₁ with
    | nil => cases e
    | cons b s₁ => cases e; exact ⟨s₁, s₂, c', t, rest, rfl, chars_tick.mp h, p⟩
  · rintro ⟨s₁, s₂, c', t, rest, rfl, h, p⟩
    exact ⟨Tick :: s₁, s₂, c', t, rest, rfl, chars_tick.mpr h, p⟩

theorem rest_byte {q c b s ts} (ne : b ≠ Tick) (ok : q = true ∨ b ≠ Dot) :
    Rest q c (b :: s) ts ↔ Rest q (c ++ [(b, q)]) s ts := by
  have step : ∀ s c', Chars q (b :: s) c' ↔ ∃ c'', Chars q s c'' ∧ c' = (b, q) :: c'' := fun s c' => by
    rw [chars_byte ne]; exact and_iff_right ok
  constructor
  · rintro (⟨c', t, h, p, e⟩ | ⟨s₁, s₂, c', t, rest, e, h, p, g⟩)
    · obtain ⟨c'', g, rfl⟩ := (step ..).mp h
      exact .inl ⟨c'', t, g, by simpa using p, e⟩
    · cases s₁ with
      | nil => cases e; cases h; simp at ok
      | cons _ s₁ =>
        cases e; obtain ⟨c'', h', rfl⟩ := (step ..).mp h
        exact .inr ⟨s₁, s₂, c'', t, rest, rfl, h', by simpa using p, g⟩
  · rintro (⟨c', t, h, p, e⟩ | ⟨s₁, s₂, c', t, rest, rfl, h, p, g⟩)
    · exact .inl ⟨_, t, (step ..).mpr ⟨c', h, rfl⟩, by simpa using p, e⟩
    · exact .inr ⟨b :: s₁, s₂, _, t, rest, rfl, (step ..).mpr ⟨c', h, rfl⟩, by simpa using p, g⟩

theorem rest_dot {c s ts} : Rest false c (Dot :: s) ts ↔ ∃ t rest, Spelt c t ∧ Path s rest ∧ ts = t :: rest := by
  have never : ∀ s c', ¬ Chars false (Dot :: s) c' := fun s c' h => by
    rw [chars_byte (by decide)] at h; simpa using h.1
  constructor
  · rintro (⟨c', t, h, p, e⟩ | ⟨s₁, s₂, c', t, rest, e, h, p, g⟩)
    · exact (never _ _ h).elim
    · cases s₁ with
      | nil => cases e; cases h; exact ⟨t, rest, by simpa using p, g⟩
      | cons _ s₁ => cases e; exact (never _ _ h).elim
  · rintro ⟨t, rest, p, g, e⟩
    exact .inr ⟨[], s, [], t, rest, rfl, .done, by simpa using p, g, e⟩

/-! ## The splitter -/

theorem parse_any (s : Slice Std.U8) : ⦃⌜True⌝⦄ name.Text.parse s
    ⦃⇓? r => ⌜match r with | .Ok t => Utf8Valid s.val ∧ t.val = s.val | .Err _ => ¬ Utf8Valid s.val⌝⦄ :=
  partial_iff.mpr fun _ r e => by
    cases r with
    | Ok t => exact (Utf8.parse_ok_iff ..).mp e
    | Err x => exact ((Utf8.parse_err_iff ..).mp e).1

/-- The bytes read so far, and whether a star among them stood between backticks. -/
def Carries (c : Read) (cur : List Std.U8) (star : Bool) : Prop :=
  cur = c.map (·.1) ∧ (star = true ↔ (Star, true) ∈ c)

theorem Carries.quoted {c cur star} (h : Carries c cur star) : c = [(Star, true)] ↔ star = true ∧ cur = [Star] := by
  obtain ⟨rfl, s⟩ := h
  rw [s]
  constructor
  · rintro rfl; simp
  · rintro ⟨mem, one⟩
    match c, one with
    | [(b, q)], one => simp at mem one; simp [mem]

theorem star_text : Utf8Valid [Tick, Star, Tick] := by
  have := (Utf8.parse_total (⟨[Tick, Star, Tick], by decide⟩ : Slice Std.U8))
  rcases this with ⟨h, _⟩ | ⟨_, e⟩
  · exact h
  · exact absurd (e.symm.trans (show _ = Aeneas.Bounded.Result.ok (.Ok ⟨[Tick, Star, Tick], by decide⟩) from rfl)) (by simp)

theorem spelt_iff {c cur star} (h : Carries c cur star) (some_byte : c ≠ []) {t : name.Text} :
    Spelt c t ↔ Utf8Valid t.val ∧ t.val = if star = true ∧ cur = [Star] then [Tick, Star, Tick] else cur := by
  simp only [Spelt, h.quoted, h.1, some_byte, ne_eq, not_false_eq_true, true_and]

theorem star_bytes_any (b : Slice Std.U8) : ⦃⌜True⌝⦄ guards.is_star_bytes b ⦃⇓? r => ⌜r = decide (b.val = [Star])⌝⦄ := by
  have one : b.val = [Star] ↔ b.val.length = 1 ∧ b.val[0]? = some Star := by
    rcases b.val with _ | ⟨a, _ | _⟩ <;> simp
  have len : b.len = ⟨1, by decide⟩ ↔ b.val.length = 1 := by exact ⟨fun h => by rw [← Slice.len_val, h], fun h => UScalar.val_inj (by simp [h])⟩
  unfold guards.is_star_bytes
  values
  all_goals simp_all +zetaDelta [Star]

theorem push_split_exact (parts : alloc.vec.Vec name.Text) (cur : Slice Std.U8) (star : Bool) {c : Read}
    (h : Carries c cur.val star) (some_byte : c ≠ []) :
    ⦃⌜True⌝⦄ guards.push_split_part parts cur star
    ⦃⇓? r => ⌜if r.1 then ∃ t, Spelt c t ∧ r.2.val = parts.val ++ [t] else ∀ t, ¬ Spelt c t⌝⦄ := by
  simp only [spelt_iff h some_byte]
  have literal := star_text
  unfold guards.push_split_part
  values [parse_any, star_bytes_any]
  all_goals simp_all +zetaDelta
  · rfl
  all_goals
    intro t v e
    exact ‹¬ Utf8Valid _› (e ▸ v)

theorem swap {parts parts' : List name.Text} {t : name.Text} {p : List name.Text → Prop} {ts} (e : parts' = parts ++ [t]) :
    (∃ rest, (∃ u rest', u = t ∧ p rest' ∧ rest = u :: rest') ∧ ts = parts ++ rest) ↔ ∃ rest, p rest ∧ ts = parts' ++ rest := by
  subst e
  constructor
  · rintro ⟨_, ⟨_, r, rfl, h, rfl⟩, rfl⟩; exact ⟨r, h, by simp⟩
  · rintro ⟨r, h, rfl⟩; exact ⟨_, ⟨t, r, rfl, h, rfl⟩, by simp⟩

theorem Carries.start : Carries [] [] false := ⟨rfl, by simp⟩

theorem Carries.more {c cur star} (h : Carries c cur star) (b : Std.U8) (q : Bool) :
    Carries (c ++ [(b, q)]) (cur ++ [b]) (star || (q && decide (b = Star))) := by
  obtain ⟨rfl, s⟩ := h
  refine ⟨by simp, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, s, List.mem_append, List.mem_singleton, Prod.mk.injEq]
  grind

theorem split_step_exact (b : Std.U8) (parts : alloc.vec.Vec name.Text) (cur : alloc.vec.Vec Std.U8) (q star : Bool)
    {c : Read} (h : Carries c cur.val star) :
    ⦃⌜True⌝⦄ guards.split_path_step b parts cur q star
    ⦃⇓? r => ⌜if r.1 then ∃ c', Carries c' r.2.2.1.val r.2.2.2.2 ∧ ∀ s ts, (∃ rest, Rest q c (b :: s) rest ∧ ts = parts.val ++ rest) ↔
        ∃ rest, Rest r.2.2.2.1 c' s rest ∧ ts = r.2.1.val ++ rest
      else ∀ s ts, ¬ Rest q c (b :: s) ts⌝⦄ := by
  have none : cur.val = [] ↔ c = [] := by rw [h.1]; simp
  have push := fun (some_byte : c ≠ []) => push_split_exact parts cur.deref star h some_byte
  have more := h.more b q
  unfold guards.split_path_step
  by_cases tick : b = Tick
  · subst tick
    values
    exact ⟨c, h, fun s ts => by simp only [rest_tick]⟩
  by_cases read : q = true ∨ b ≠ Dot
  · have onward : ∀ s ts, Rest q c (b :: s) ts ↔ Rest q (c ++ [(b, q)]) s ts := fun s ts => rest_byte tick read
    have keep : ∀ (v : alloc.vec.Vec Std.U8) (x : Bool), v.val = cur.val ++ [b] → x = (star || q && decide (b = Star)) →
        ∃ c', Carries c' v.val x ∧ ∀ s ts, (∃ rest, Rest q (c ++ [(b, q)]) s rest ∧ ts = parts.val ++ rest) ↔
          ∃ rest, Rest q c' s rest ∧ ts = parts.val ++ rest :=
      fun v x e e' => ⟨_, by rw [e, e']; exact more, fun _ _ => Iff.rfl⟩
    simp only [onward]
    clear push more onward
    values
    all_goals first
      | exact absurd ‹b = _› (read.resolve_left ‹_›)
      | rw [if_pos trivial]
        refine keep _ _ ‹_› ?_
        clear keep h none tick read
        simp_all [Star]
  · obtain ⟨rfl, rfl⟩ : q = false ∧ b = Dot := by simpa using read
    simp only [rest_dot]
    by_cases empty : c = []
    · have blank : ∀ t, ¬ Spelt c t := fun _ h => h.1 empty
      have nothing := none.mpr empty
      clear push more
      values
      all_goals first
        | exact fun _ _ ⟨t, _, h, _⟩ => blank t h
        | exact absurd (show cur.val.isEmpty = true by rw [nothing]; rfl) ‹¬ cur.val.isEmpty = true›
    · have push := push empty
      have some_byte : cur.val.isEmpty = false := by simp [none, empty]
      clear more
      values [push]
      · exact absurd ‹_› (by simp [some_byte])
      · have good := ‹if _ then _ else _›
        rw [if_pos ‹_›] at good
        obtain ⟨t, spelt, grown⟩ := good
        have only : ∀ u, Spelt c u ↔ u = t := fun u => ⟨fun h => h.unique spelt, fun h => h ▸ spelt⟩
        refine ⟨[], .start, fun s ts => ?_⟩
        simp only [rest_path, only]
        exact swap grown
      · have bad := ‹if _ then _ else _›
        rw [if_neg ‹_›] at bad
        exact fun _ _ ⟨t, _, h, _⟩ => bad t h

theorem split_path_exact (t : name.Text) :
    ⦃⌜True⌝⦄ guards.split_path t ⦃⇓? r => ⌜∀ ts, Path t.val ts ↔ ∃ ps, r = some ps ∧ ts = ps.val⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : alloc.vec.Vec name.Text × alloc.vec.Vec Std.U8 × Bool × Bool × Std.Usize) =>
      guards.split_path_loop.body t s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun s => ∃ c, Carries c s.2.1.val s.2.2.2.1 ∧ ∀ ts, Path t.val ts ↔
      ∃ rest, Rest s.2.2.1 c (t.val.drop s.2.2.2.2.val) rest ∧ ts = s.1.val ++ rest)
    (fun r => ∀ ts, Path t.val ts ↔ ∃ ps, r = some ps ∧ ts = ps.val)
    (by
      rintro ⟨parts, cur, q, star, i⟩ ⟨c, carries, means⟩
      dsimp only at carries means ⊢
      have none : cur.val = [] ↔ c = [] := by rw [carries.1]; simp
      have step := fun b => split_step_exact b parts cur q star carries
      have push := fun (some_byte : c ≠ []) => push_split_exact parts cur.deref star carries some_byte
      simp only [means]
      by_cases lt : i.val < t.val.length
      · rw [List.drop_eq_getElem_cons lt]
        unfold guards.split_path_loop.body
        clear push means none carries
        values [step]
        · have byte := ‹t.val[i.val]? = some _›
          rw [List.getElem?_eq_getElem lt, Option.some.injEq] at byte
          have good := ‹if _ then _ else _›
          rw [if_pos ‹_›] at good
          obtain ⟨c', h, same⟩ := good
          have far : (_ : UScalar .Usize).val = i.val + 1 := ‹_›
          exact ⟨c', h, fun ts => by rw [byte, far]; exact same _ _⟩
        · have byte := ‹t.val[i.val]? = some _›
          rw [List.getElem?_eq_getElem lt, Option.some.injEq] at byte
          have bad := ‹if _ then _ else _›
          rw [if_neg ‹_›] at bad
          exact fun ts => ⟨fun ⟨r, h, _⟩ => (bad _ _ (byte ▸ h)).elim, fun ⟨_, h, _⟩ => nomatch h⟩
      · rw [List.drop_eq_nil_iff.mpr (by omega)]
        simp only [rest_nil]
        have fail : (q = false → ∀ u, ¬ Spelt c u) → ∀ ts, (∃ rest, (q = false ∧ ∃ u, Spelt c u ∧ rest = [u]) ∧ ts = parts.val ++ rest) ↔
            ∃ ps : alloc.vec.Vec name.Text, Option.none = some ps ∧ ts = ps.val :=
          fun no ts => ⟨fun ⟨_, ⟨h, u, g, _⟩, _⟩ => (no h u g).elim, fun ⟨_, h, _⟩ => nomatch h⟩
        have over : ¬ i < Slice.len t := by rw [Primitives.uscalar_lt_iff]; simpa using lt
        unfold guards.split_path_loop.body
        by_cases empty : c = []
        · have blank : ∀ t, ¬ Spelt c t := fun _ h => h.1 empty
          have nothing := none.mpr empty
          clear push step means
          values
          all_goals first
            | exact absurd ‹_› over
            | exact fail fun _ => blank
            | exact absurd (show cur.val.isEmpty = true by rw [nothing]; rfl) ‹¬ cur.val.isEmpty = true›
        · have push := push empty
          have some_byte : cur.val.isEmpty = false := by simp [none, empty]
          clear step means
          values [push]
          · exact fail fun h => absurd (h.symm.trans ‹q = true›) (by decide)
          · exact absurd ‹_› (by simp [some_byte])
          · have good := ‹if _ then _ else _›
            rw [if_pos ‹_›] at good
            obtain ⟨u, spelt, grown⟩ := good
            have open_ : q = false := by simpa using ‹¬ q = true›
            intro ts
            constructor
            · rintro ⟨_, ⟨_, v, h, rfl⟩, rfl⟩
              exact ⟨_, rfl, by rw [grown, h.unique spelt]⟩
            · rintro ⟨_, e, rfl⟩
              cases e
              exact ⟨_, ⟨open_, u, spelt, rfl⟩, grown⟩
          · have bad := ‹if _ then _ else _›
            rw [if_neg ‹_›] at bad
            exact fail fun _ => bad)
    (alloc.vec.Vec.new _, alloc.vec.Vec.new _, false, false, ⟨0, by decide⟩)
    ⟨[], .start, fun ts => by simp [rest_path]⟩
  unfold guards.split_path guards.split_path_loop
  values [walk]

end AuthzProof.GuardsSplit
