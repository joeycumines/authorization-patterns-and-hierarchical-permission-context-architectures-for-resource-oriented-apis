module
public import AuthzProof.PlanPaths

/-! What the library reads at a path is what PlanRules says the message holds there (§4.1). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.PlanValues
open Triple RequestTree PlanRules PlanPaths
open RequestPaths (named children child visit)
open GuardsStand (finished advanced)

variable (m : request.Message)

/-! ## Rows -/

/-- The rows a path's leading segments reach. -/
def reached (start : Std.Usize) (ns : List Bytes) : List Std.Usize :=
  ns.foldl (fun rows n => rows.flatMap (visit m n false)) [start]

theorem reached_more (start ns n) : reached m start (ns ++ [n]) = (reached m start ns).flatMap (visit m n false) := by
  simp [reached]

theorem visit_field {r : Std.Usize} {row : request.Row} (h : m.rows.val[r.val]? = some row) (n : Bytes) (last : Bool) :
    visit m n last r = match fieldAt m r n with
      | none => []
      | some f => if last then [r] else children f := by
  simp only [visit, fieldAt, h, Option.bind_some]
  cases named row n <;> rfl

theorem push_children_any (f : request.Field) (next : alloc.vec.Vec Std.Usize) : ⦃⌜True⌝⦄ request.push_message_children f next
    ⦃⇓? out => ⌜out.val = next.val ++ children f⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : alloc.vec.Vec Std.Usize × Std.Usize) => request.push_message_children_loop.body f s.1 s.2)
    (fun s => s.1.val ++ (f.values.val.drop s.2.val).filterMap child = next.val ++ children f)
    (fun out => out.val = next.val ++ children f)
    (by
      rintro ⟨acc, k⟩ inv
      dsimp only at inv ⊢
      have cut : ∀ v, f.values.val[k.val]? = some v → f.values.val.drop k.val = v :: f.values.val.drop (k.val + 1) := by
        intro v h
        obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp h
        exact List.drop_eq_getElem_cons hl
      have over : ¬ k.val < f.values.val.length → f.values.val.drop k.val = [] := fun h => List.drop_eq_nil_of_le (by omega)
      unfold request.push_message_children_loop.body
      reads <;> grind [child, alloc.vec.Vec.len])
    (next, ⟨0, by decide⟩) (by simp [children])
  exact walk

theorem step_rows_any (current : Slice Std.Usize) (n : Slice Std.U8) (last : Bool) :
    ⦃⌜True⌝⦄ request.step_rows_inclusive m current n last
    ⦃⇓? out => ⌜out.val = current.val.flatMap (visit m n.val last)⌝⦄ := by
  have push := push_children_any
  have walk := loop_partial
    (body := fun (s : alloc.vec.Vec Std.Usize × Std.Usize) => request.step_rows_inclusive_loop.body m current n last s.1 s.2)
    (fun s => s.1.val = (current.val.take s.2.val).flatMap (visit m n.val last))
    (fun out => out.val = current.val.flatMap (visit m n.val last))
    (by
      rintro ⟨next, j⟩ inv
      dsimp only at inv ⊢
      have grown : ∀ r, current.val[j.val]? = some r →
          (current.val.take (j.val + 1)).flatMap (visit m n.val last) = next.val ++ visit m n.val last r := by
        intro r h
        rw [List.take_add_one, h, List.flatMap_append, inv]; simp
      have whole : ¬ j.val < current.val.length → current.val.take j.val = current.val :=
        fun h => List.take_of_length_le (by omega)
      unfold request.step_rows_inclusive_loop.body
      reads [push] <;>
        grind [RequestPaths.visit_absent, RequestPaths.visit_last, RequestPaths.visit_inner, Option.isSome_iff_exists, Option.not_isSome_iff_eq_none])
    (alloc.vec.Vec.new _, ⟨0, by decide⟩) (by simp)
  exact walk

def named_of (segments : Slice request.Segment) : List Bytes := segments.val.map (·.name.val)

theorem named_at {segments : Slice request.Segment} {i : Nat} {s : request.Segment} (h : segments.val[i]? = some s) :
    (named_of segments)[i]? = some s.name.val := by simp [named_of, h]

theorem item_rows_any (start : Std.Usize) (segments : Slice request.Segment) :
    ⦃⌜True⌝⦄ request.item_rows_for_path m start segments
    ⦃⇓? out => ⌜out.val = reached m start (named_of segments).dropLast⌝⦄ := by
  have step := step_rows_any m
  have walk := fun (first : alloc.vec.Vec Std.Usize) (one : first.val = [start]) => loop_partial
    (body := fun (s : alloc.vec.Vec Std.Usize × Std.Usize) => request.item_rows_for_path_loop.body m segments s.1 s.2)
    (fun s => s.2.val ≤ segments.val.length - 1 ∧ s.1.val = reached m start ((named_of segments).take s.2.val))
    (fun out => out.val = reached m start (named_of segments).dropLast)
    (by
      rintro ⟨cur, i⟩ ⟨le, inv⟩
      dsimp only at le inv ⊢
      unfold request.item_rows_for_path_loop.body
      reads [step]
      · rename (_ : UScalar .Usize).val = i.val + 1 => e
        refine ⟨by grind [Slice.len], ?_⟩
        rw [e, List.take_add_one, named_at ‹segments.val[i.val]? = some _›]
        rw [Option.toList_some, reached_more, ← inv]; assumption
      · rw [inv, List.dropLast_eq_take, named_of, List.length_map]
        congr 2
        grind [Slice.len])
    (first, ⟨0, by decide⟩) ⟨by simp, by simpa [reached] using one⟩
  unfold request.item_rows_for_path request.item_rows_for_path_loop
  reads [walk] <;> simp_all

theorem path_rows_any (start : Std.Usize) (segments : Slice request.Segment) (n : Bytes) (last : (named_of segments).getLast? = some n) :
    ⦃⌜True⌝⦄ request.path_rows_inclusive m start segments
    ⦃⇓? out => ⌜out.val = (reached m start (named_of segments).dropLast).flatMap (visit m n true)⌝⦄ := by
  have step := step_rows_any m
  have walk := fun (first : alloc.vec.Vec Std.Usize) (one : first.val = [start]) => loop_partial
    (body := fun (s : alloc.vec.Vec Std.Usize × Std.Usize) => request.path_rows_inclusive_loop.body m segments s.1 s.2)
    (fun s => s.2.val ≤ segments.val.length ∧ s.1.val = if s.2.val = segments.val.length
      then (reached m start (named_of segments).dropLast).flatMap (visit m n true) else reached m start ((named_of segments).take s.2.val))
    (fun out => out.val = (reached m start (named_of segments).dropLast).flatMap (visit m n true))
    (by
      rintro ⟨cur, i⟩ ⟨le, inv⟩
      dsimp only at le inv ⊢
      have len : (named_of segments).length = segments.val.length := by simp [named_of]
      unfold request.path_rows_inclusive_loop.body
      reads [step]
      · rename (_ : UScalar .Usize).val = i.val + 1 => e
        rename (_ : alloc.vec.Vec Std.Usize).val = List.flatMap _ _ => out
        have lt : i.val < segments.val.length := by grind [Slice.len]
        rw [if_neg (by omega)] at inv
        have here := named_at ‹segments.val[i.val]? = some _›
        refine ⟨by omega, ?_⟩
        rw [out, show (alloc.vec.Vec.deref cur).val = cur.val from rfl, inv]
        by_cases all : i.val + 1 = segments.val.length
        · have whole : _ = segments.len := UScalar.val_inj (e.trans all)
          rw [if_pos (e.trans all), decide_eq_true whole, List.dropLast_eq_take, len, ← all, Nat.add_sub_cancel]
          rw [List.getLast?_eq_getElem?, len, ← all, Nat.add_sub_cancel, here] at last
          rw [Option.some.inj last]
        · rw [if_neg (by omega), decide_eq_false (fun h => all (e.symm.trans (congrArg UScalar.val h))), e, List.take_add_one, here,
            Option.toList_some, reached_more]
      · rw [if_pos (by grind [Slice.len])] at inv; exact inv)
    (first, ⟨0, by decide⟩) (by
      have : 0 < segments.val.length := by cases h : segments.val <;> simp_all [named_of]
      refine ⟨by simp, ?_⟩
      rw [if_neg (by simp; omega)]; simpa [reached] using one)
  unfold request.path_rows_inclusive request.path_rows_inclusive_loop
  reads [walk] <;> simp_all

/-! ## Texts and flags -/

theorem one_long {α : Type} (v : alloc.vec.Vec α) (b) : alloc.vec.Vec.len v = (⟨1, b⟩ : Std.Usize) ↔ v.val.length = 1 :=
  ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_inj h⟩
theorem one_only {α : Type} {xs : List α} {x} (len : xs.length = 1) (first : xs[0]? = some x) : xs = [x] := by
  match xs, len with
  | [y], _ => simpa using first
theorem text_other {f : request.Field} (h : f.values.val.length ≠ 1) : text f = [] := by
  unfold text; split
  · simp_all
  · rfl
theorem text_one {f : request.Field} {b} (h : f.values.val = [.Bytes b]) : text f = clean b.val := by
  unfold text; rw [h]
theorem yes_other {f : request.Field} (h : f.values.val.length ≠ 1) : yes f = false := by
  unfold yes; split
  · simp_all
  · rfl
theorem clean_of {r : Option name.Text} {b : Bytes} (h : r.map Slice.val = valid b) : r.elim [] Slice.val = clean b := by
  have : r.elim [] Slice.val = (r.map Slice.val).getD [] := by cases r <;> rfl
  rw [this, h]; unfold valid clean; split <;> rfl
theorem nonzero (w : Std.U64) (b) : (w != (⟨0, b⟩ : Std.U64)) = decide (w.val ≠ 0) := by
  rw [bne, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
  exact not_congr ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_inj h⟩
theorem zero_iff (w : Std.U64) (b) : w = (⟨0, b⟩ : Std.U64) ↔ w.val = 0 :=
  ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_inj h⟩
theorem empty_bytes (a b) : (Str.ofBytes [] a b).bytes.val = [] := rfl

/-- Decide a branch by the one value a field holds, or by its not holding one. -/
syntax "by_value" : tactic
macro_rules
  | `(tactic| by_value) => `(tactic| (
      simp +zetaDelta only [bne_iff_ne, ne_eq, one_long, Decidable.not_not, empty_bytes,
        eq_comm (a := (none : Option request.Field)), eq_comm (a := some (_ : request.Field))] at *
      first
      | (have only := one_only (by assumption) (by assumption)
         simp_all [text, yes, clean, valid, flag, fieldAt, top, nonzero, zero_iff])
      | simp_all [text_other, yes_other, flag, fieldAt, top]))

theorem string_any (row : request.Row) (n : name.Text) : ⦃⌜True⌝⦄ request.Row.string row n
    ⦃⇓? r => ⌜match r with | .Ok t => t.val = (named row n.val).elim [] text | .Err _ => (named row n.val).elim [] text = []⌝⦄ := by
  unfold request.Row.string
  reads <;> by_value

theorem field_text_any (f : request.Field) : ⦃⌜True⌝⦄ request.field_text f ⦃⇓? r => ⌜r.elim [] Slice.val = text f⌝⦄ := by
  have one := parse_text_opt_any
  unfold request.field_text
  reads [one]
  all_goals first
    | (intro told
       rw [clean_of told]
       simp +zetaDelta only [bne_iff_ne, ne_eq, one_long, Decidable.not_not] at *
       have only := one_only (by assumption) (by assumption)
       refine Eq.trans ?_ (text_one only).symm
       rfl)
    | by_value

theorem flag_any (n : Slice Std.U8) : ⦃⌜True⌝⦄ request.flag m n ⦃⇓? r => ⌜r = flag m n.val⌝⦄ := by
  unfold request.flag
  reads <;> by_value

/-! ## Items -/

/-- The repeated field some segments lead to from a row. -/
noncomputable def leads (r : Std.Usize) (ns : List Bytes) : Option request.Field :=
  match ns.getLast? with
  | none => none
  | some n => (enter m r ns.dropLast).bind (fieldAt m · n)

theorem leads_one (r n) : leads m r [n] = fieldAt m r n := rfl

theorem leads_more (r a) {ns : List Bytes} (more : ns ≠ []) :
    leads m r (a :: ns) = ((fieldAt m r a).bind held).bind fun c => leads m c ns := by
  obtain ⟨b, ns, rfl⟩ := List.exists_cons_of_ne_nil more
  simp only [leads, List.getLast?_cons_cons, List.dropLast_cons₂, enter]
  cases h : (b :: ns).getLast? with
  | none => simp at h
  | some n => cases (fieldAt m r a).bind held <;> simp

theorem listed_leads (items) : listed m items = (leads m top (parts items)).elim [] (·.values.val) := by
  simp only [listed, leads]; cases (parts items).getLast? <;> rfl

theorem first_message_any (f : request.Field) : ⦃⌜True⌝⦄ request.first_message_row f ⦃⇓? r => ⌜r = held f⌝⦄ := by
  unfold request.first_message_row
  reads <;> simp_all [held, child, List.head?_eq_getElem?]

theorem container_field_any (items : name.Text) : ⦃⌜True⌝⦄ request.container_field m items
    ⦃⇓? r => ⌜r = leads m top (parts items.val)⌝⦄ := by
  have one := split_dotted_any
  have two := first_message_any
  have walk := fun (ps : alloc.vec.Vec name.Text) => loop_partial
    (body := fun (s : Std.Usize × Std.Usize) => request.container_field_loop.body m ps s.1 s.2)
    (fun s => leads m top (texts ps) = leads m s.1 ((texts ps).drop s.2.val))
    (fun r => r = leads m top (texts ps))
    (by
      rintro ⟨r, i⟩ inv
      dsimp only at inv ⊢
      rw [inv]
      have len : (texts ps).length = ps.val.length := by simp [texts]
      have step : ∀ t, ps.val[i.val]? = some t → (texts ps).drop i.val = t.val :: (texts ps).drop (i.val + 1) := by
        intro t h
        have h : (texts ps)[i.val]? = some t.val := by simp [texts, h]
        obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp h
        rw [← e]; exact List.drop_eq_getElem_cons hl
      have more : i.val + 1 < ps.val.length → (texts ps).drop (i.val + 1) ≠ [] := by
        intro h e; have := List.drop_eq_nil_iff.mp e; omega
      have last : ¬ i.val + 1 < ps.val.length → (texts ps).drop (i.val + 1) = [] := fun h => List.drop_eq_nil_of_le (by omega)
      have over : ¬ i.val < ps.val.length → (texts ps).drop i.val = [] := fun h => List.drop_eq_nil_of_le (by omega)
      have field : ∀ row n, m.rows.val[r.val]? = some row → fieldAt m r n = named row n := fun row n h => by simp [fieldAt, h]
      unfold request.container_field_loop.body
      reads [two] <;> grind [leads_more, leads_one, leads, alloc.vec.Vec.len])
    (top, ⟨0, by decide⟩) (by simp)
  unfold request.container_field request.container_field_loop
  reads [one]
  intro e
  have done := walk ‹_›
  rw [e] at done
  exact done trivial

/-- Decide a branch by the repeated field found, and by the item standing in it. -/
syntax "by_items" : tactic
macro_rules
  | `(tactic| by_items) => `(tactic| (
      simp +zetaDelta only [eq_comm (a := (none : Option request.Field)), eq_comm (a := some (_ : request.Field)),
        listed_leads, itemRow, GE.ge] at *
      first
      | (simp_all [alloc.vec.Vec.len, child]; done)
      | (have over : ∀ f : request.Field, f.values.val.length ≤ i.val → f.values.val[i.val]? = none := fun _ h => List.getElem?_eq_none h
         simp_all [alloc.vec.Vec.len, child, UScalar.le_iff]; done)
      | grind [alloc.vec.Vec.len, child]))

theorem listed_of {items : Bytes} {r : Option request.Field} (h : r = leads m top (parts items)) : listed m items = r.elim [] (·.values.val) := by
  rw [listed_leads, h]

theorem count_items_any (items : name.Text) : ⦃⌜True⌝⦄ request.count_items m items ⦃⇓? r => ⌜r.val = (listed m items.val).length⌝⦄ := by
  have one := container_field_any m
  unfold request.count_items
  reads [one]
  all_goals
    have i : Std.Usize := top
    by_items

theorem is_empty_batch_any (d : descriptor.Method) : ⦃⌜True⌝⦄ request.is_empty_batch m d ⦃⇓? r => ⌜r = true ↔ Empty m d⌝⦄ := by
  have one := count_items_any m
  unfold request.is_empty_batch
  reads [one]
  · simp_all [PlanRules.Empty]
  · rename _ = (listed m _).length => len
    have zero : ∀ (n : Std.Usize) b, decide (n = ⟨0, b⟩) = true ↔ n.val = 0 := fun n b =>
      decide_eq_true_iff.trans ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_inj h⟩
    rw [zero, len, List.length_eq_zero_iff]
    simp_all [PlanRules.Empty]

theorem items_to_bind_any (d : descriptor.Method) (items : name.Text) : ⦃⌜True⌝⦄ request.items_to_bind m d items
    ⦃⇓? r => ⌜r.val = count m d items.val⌝⦄ := by
  have one := count_items_any m
  have two := is_empty_batch_any m
  unfold request.items_to_bind
  have same : ∀ a b : name.Text, decide (a = b) = true ↔ a.val = b.val := fun a b =>
    decide_eq_true_iff.trans ⟨fun h => h ▸ rfl, Slice.val_inj⟩
  reads [one, two]
  all_goals try intro told
  all_goals simp only [same] at *
  all_goals simp_all [count, PlanRules.Empty]

theorem item_row_any (items : name.Text) (i : Std.Usize) : ⦃⌜True⌝⦄ request.item_row m items i ⦃⇓? r => ⌜r = itemRow m items.val i.val⌝⦄ := by
  have one := container_field_any m
  unfold request.item_row
  reads [one] <;> by_items

theorem scalar_item_any (items : name.Text) (i : Std.Usize) : ⦃⌜True⌝⦄ request.scalar_item m items i
    ⦃⇓? r => ⌜r.elim [] Slice.val = match (listed m items.val)[i.val]? with | some (.Bytes b) => clean b.val | _ => []⌝⦄ := by
  have one := container_field_any m
  have two := parse_text_opt_any
  unfold request.scalar_item
  reads [one, two]
  all_goals first | (intro told; rw [clean_of told]; by_items) | (rw [Option.elim_none]; by_items)

/-! ## What a path supplies, and whether it holds -/

theorem reached_fields (start : Std.Usize) (ns : List Bytes) {n} (last : ns.getLast? = some n) :
    fields m start ns = (reached m start ns.dropLast).filterMap (fieldAt m · n) := by simp only [fields, last, reached]

theorem ends_at (n : Bytes) (rows : List Std.Usize) : rows.flatMap (visit m n true) = rows.filter fun r => (fieldAt m r n).isSome := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases h : m.rows.val[r.val]? with
    | none => simp [visit, fieldAt, h]
    | some row => rw [visit_field m h]; cases fieldAt m r n <;> simp

theorem found_there (n : Bytes) (rows : List Std.Usize) :
    rows.filterMap (fieldAt m · n) = (rows.flatMap (visit m n true)).filterMap (fieldAt m · n) := by
  rw [ends_at, List.filterMap_filter]
  congr 1; funext r; cases fieldAt m r n <;> rfl

theorem found_count (n : Bytes) (rows : List Std.Usize) :
    (rows.filterMap (fieldAt m · n)).length = (rows.flatMap (visit m n true)).length := by
  rw [ends_at, List.length_filterMap_eq_countP, List.countP_eq_length_filter]

theorem path_rows_last (start : Std.Usize) (segments : Slice request.Segment) : ⦃⌜True⌝⦄ request.path_rows_inclusive m start segments
    ⦃⇓? out => ⌜segments.val ≠ [] → ∃ n, (named_of segments).getLast? = some n ∧
      out.val = (reached m start (named_of segments).dropLast).flatMap (visit m n true)⌝⦄ :=
  partial_iff.mpr fun _ r e some => by
    have some : named_of segments ≠ [] := by simpa [named_of] using some
    exact ⟨_, List.getLast?_eq_some_getLast some,
      partial_iff.mp (path_rows_any m start segments _ (List.getLast?_eq_some_getLast some)) trivial r e⟩

theorem empty_any (v : alloc.vec.Vec Std.Usize) : alloc.vec.Vec.is_empty v = .ok (decide (v.val = [])) := by
  unfold alloc.vec.Vec.is_empty
  cases h : v.val <;> simp_all

/-- The last of some segments is the one standing last. -/
theorem last_is {ss : alloc.vec.Vec request.Segment} {n : Bytes} (last : (named_of ss).getLast? = some n) {k : Nat} {s : request.Segment}
    (end_ : k + 1 = ss.val.length) (at_ : ss.val[k]? = some s) : s.name.val = n := by
  rw [List.getLast?_eq_getElem?, show (named_of ss).length - 1 = k from by simp [named_of]; omega, named_at at_] at last
  exact Option.some.inj last

theorem row_string_any (start : Std.Usize) (path : name.Text) : ⦃⌜True⌝⦄ request.row_string m start path
    ⦃⇓? r => ⌜match r with | .Ok t => t.val = supplied m start path.val | .Err _ => supplied m start path.val = []⌝⦄ := by
  have one := split_segments_any
  have two := string_any
  have three := path_rows_last m
  -- What a path that has a segment supplies, read from the rows it ends at.
  have whole : ∀ (ss : alloc.vec.Vec request.Segment) (rows : List Std.Usize), ss.val.map (·.name.val) = segments path.val →
      ss.val ≠ [] → (ss.val ≠ [] → ∃ n, (named_of ss).getLast? = some n ∧
        rows = (reached m start (named_of ss).dropLast).flatMap (visit m n true)) →
      ∃ n, (named_of ss).getLast? = some n ∧ supplied m start path.val =
        match rows.filterMap (fieldAt m · n) with | [f] => text f | _ => [] := by
    intro ss rows e some found
    obtain ⟨n, last, rfl⟩ := found some
    have e : segments path.val = named_of ss := e.symm
    refine ⟨n, last, ?_⟩
    rw [supplied, if_neg (by rw [e]; simpa [named_of] using some), e, reached_fields m start _ last, found_there]
    rfl
  have other : ∀ fs : List request.Field, fs.length ≠ 1 → (match fs with | [f] => text f | _ => []) = [] := by
    intro fs h; split
    · simp at h
    · rfl
  have lengths : ∀ (rows : List Std.Usize) (n : Bytes) rows', rows = List.flatMap (visit m n true) rows' →
      (rows.filterMap (fieldAt m · n)).length = rows.length := by
    rintro _ n rows' rfl; rw [← found_there, found_count]
  unfold request.row_string
  reads [one, two, three]
  all_goals
    rename alloc.vec.Vec request.Segment => ss
    rename List.map _ ss.val = _ => read
  · rename request.Row => row
    intro told
    have none : segments path.val = [] := by rw [← read]; simpa using ‹ss.val.isEmpty = true›
    have same : supplied m start path.val = (named row path.val).elim [] text := by
      rw [supplied, if_pos none, fieldAt, ‹m.rows.val[start.val]? = some row›, Option.bind_some]
      cases named row path.val <;> rfl
    rw [same]; exact told
  all_goals
    have full : ss.val ≠ [] := by simpa using ‹¬ ss.val.isEmpty = true›
    rename ss.deref.val ≠ [] → _ => found
    have found := found full
    rename alloc.vec.Vec Std.Usize => rows
    obtain ⟨n, last, e⟩ := whole ss rows.val read full fun _ => found
    rw [e]
  · rw [show rows.val = [] from by simpa using ‹rows.val.isEmpty = true›]; rfl
  · obtain ⟨n', last', reach⟩ := found
    obtain rfl : n' = n := Option.some.inj (last'.symm.trans last)
    refine other _ ?_
    rw [lengths _ _ _ reach]
    simp +zetaDelta only [bne_iff_ne, ne_eq, one_long] at *
    assumption
  · rename request.Row => row
    rename request.Segment => s
    intro told
    have single : rows.val.length = 1 := by
      simp +zetaDelta only [bne_iff_ne, ne_eq, one_long, Decidable.not_not] at *
      assumption
    have only := one_only single (by assumption)
    have same := last_is last (by assumption) ‹ss.val[_]? = some s›
    rw [only, List.filterMap_cons, fieldAt, ‹m.rows.val[_]? = some row›, Option.bind_some, ← same]
    revert told
    cases named row s.name.val <;> exact id

theorem condition_true_any (start : Std.Usize) (path : name.Text) : ⦃⌜True⌝⦄ request.condition_true m start path
    ⦃⇓? r => ⌜r = holds m start path.val⌝⦄ := by
  have one := split_segments_any
  have three := item_rows_any m
  have walk := fun (ss : alloc.vec.Vec request.Segment) (n : Bytes) (last : (named_of ss).getLast? = some n) (iter : core.slice.iter.Iter Std.Usize) =>
    loop_partial (body := fun i => request.condition_true_loop.body m ss i)
    (fun i => (i.remaining.filterMap (fieldAt m · n)).any yes = (iter.remaining.filterMap (fieldAt m · n)).any yes)
    (fun r => r = (iter.remaining.filterMap (fieldAt m · n)).any yes)
    (by
      intro i inv
      rw [← inv]
      have known : ∀ (a : Std.Usize) row (s : request.Segment), m.rows.val[a.val]? = some row → s.name.val = n →
          fieldAt m a n = named row s.name.val := by rintro a row s h rfl; simp [fieldAt, h]
      unfold request.condition_true_loop.body
      reads
      all_goals first
        | (have e := finished ‹_› ‹_›; rw [e]; rfl)
        | (have e := advanced ‹_› ‹_›
           have same := known _ _ _ ‹m.rows.val[_]? = some _› (last_is last (by assumption) ‹ss.val[_]? = some _›)
           rw [e, List.filterMap_cons, same]
           by_value)
        | trace_state)
    iter rfl
  unfold request.condition_true request.condition_true_loop
  reads [one, three]
  all_goals
    rename alloc.vec.Vec request.Segment => ss
    rename List.map _ ss.val = _ => read
  · have none : segments path.val = [] := by rw [← read]; simpa using ‹ss.val.isEmpty = true›
    rw [holds, none]; rfl
  · rename alloc.vec.Vec Std.Usize => rows
    have full : named_of ss ≠ [] := by simpa [named_of] using ‹¬ ss.val.isEmpty = true›
    have last := List.getLast?_eq_some_getLast full
    rename rows.val = _ => reach
    have same : holds m start path.val = (rows.val.filterMap (fieldAt m · ((named_of ss).getLast full))).any yes := by
      rw [holds, ← read, reach]; exact congrArg (·.any yes) (reached_fields m start _ last)
    rw [same]
    exact walk ss _ last ⟨rows.val⟩ trivial

end AuthzProof.PlanValues
