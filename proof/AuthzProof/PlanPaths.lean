module
public import AuthzProof.PlanRules
public import AuthzProof.GuardsSplit
public import AuthzProof.GuardsStand
public import AuthzProof.ResourceSize

/-! How the library reads a declared path is what PlanRules says the path means (§4.1). Each law is about
    the value returned, for every input; that each call returns is proved beside RequestPaths. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.PlanPaths
open Triple RequestTree PlanRules
open GuardRules (Dot)
open GuardsSplit (less_any)
open GuardsStand (finished advanced)

theorem at_any {α : Type} (s : Slice α) (i : Std.Usize) : ⦃⌜True⌝⦄ Slice.index_usize s i ⦃⇓? x => ⌜s.val[i.val]? = some x⌝⦄ :=
  index_any s i

/-- Reason about the values the request code returns, leaving aside the bounds proved for termination. -/
syntax "reads" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| reads) => `(tactic| reads [])
  | `(tactic| reads [$more,*]) => `(tactic|
    mvcgen [-Triple.add_spec, -Triple.sub_spec, -Triple.push_spec, -Triple.vec_index_spec, -Triple.slice_index_spec, 
      -Triple.vec_index_mut_spec, -Triple.text_parse_spec, -Triple.split_at_spec,
      -RequestPaths.split_dotted_spec, -RequestPaths.parse_segment_spec, -RequestPaths.split_segments_spec,
      -RequestPaths.push_children_spec, -RequestPaths.step_rows_spec, -RequestPaths.path_rows_spec,
      add_any, less_any, push_any, index_any, at_any, GuardsSplit.parse_any, DescriptorSize.split_any, $more,*])

/-! ## Pieces between dots -/

/-- The pieces still to come when `cur` has been read of the first. -/
noncomputable def pieces (cur s : Bytes) : List Bytes :=
  ((cut Dot s).modifyHead (cur ++ ·)).filter fun s => decide (Utf8Valid s)
noncomputable def whole (cur : Bytes) : List Bytes := if Utf8Valid cur then [cur] else []

theorem modify_none (xs : List Bytes) : xs.modifyHead ([] ++ ·) = xs := by cases xs <;> simp
theorem pieces_start (s) : pieces [] s = parts s := by rw [pieces, modify_none]; rfl
theorem pieces_end (cur) : pieces cur [] = whole cur := by by_cases h : Utf8Valid cur <;> simp [pieces, whole, cut, h]
theorem pieces_dot (cur s) : pieces cur (Dot :: s) = whole cur ++ pieces [] s := by
  have none := modify_none (cut Dot s)
  simp only [List.nil_append] at none
  by_cases h : Utf8Valid cur <;> simp [pieces, whole, cut, h, none]
theorem pieces_byte {b : Std.U8} (ne : b ≠ Dot) (cur s) : pieces cur (b :: s) = pieces (cur ++ [b]) s := by
  simp [pieces, cut, ne, List.modifyHead_modifyHead, Function.comp_def]

def texts (v : alloc.vec.Vec name.Text) : List Bytes := v.val.map Slice.val

theorem split_dotted_any (path : name.Text) : ⦃⌜True⌝⦄ request.split_dotted path
    ⦃⇓? out => ⌜texts out = parts path.val⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter Std.U8 × alloc.vec.Vec name.Text × alloc.vec.Vec Std.U8) =>
      request.split_dotted_loop.body s.1 s.2.1 s.2.2)
    (fun s => parts path.val = texts s.2.1 ++ pieces s.2.2.val s.1.remaining)
    (fun r => parts path.val = texts r.1 ++ whole r.2.val)
    (by
      rintro ⟨it, ps, cur⟩ inv
      dsimp only at inv ⊢
      rw [inv]
      unfold request.split_dotted_loop.body
      reads
      all_goals first
        | (have e := finished ‹_› ‹_›; rw [e, pieces_end])
        | (have e := advanced ‹_› ‹_›; rw [e]
           first
           | (subst ‹_ = (⟨46, _⟩ : Std.U8)›; rw [show (⟨46, _⟩ : Std.U8) = Dot from rfl, pieces_dot]; simp_all [texts, whole])
           | (rw [pieces_byte (by assumption)]; simp_all)))
    (⟨path.val⟩, alloc.vec.Vec.new _, alloc.vec.Vec.new _) (by simp [texts, pieces_start])
  unfold request.split_dotted request.split_dotted_loop
  reads [walk] <;> simp_all [texts, whole]

/-! ## Segments -/

theorem suffix_iff (s : Bytes) : Brackets.isSuffixOf s = true ↔
    2 ≤ s.length ∧ s[s.length - 2]? = some Open ∧ s[s.length - 1]? = some ⟨93, by decide⟩ := by
  rw [List.isSuffixOf_iff_suffix]
  constructor
  · rintro ⟨h, rfl⟩; simp [Brackets]
  · rintro ⟨len, a, b⟩
    refine ⟨s.take (s.length - 2), List.ext_getElem? fun i => ?_⟩
    simp only [Brackets, List.getElem?_append, List.length_take, List.getElem?_take]
    grind

/-- What stands before brackets in text is text. -/
theorem before_brackets {s : Bytes} (valid : Utf8Valid s) (i : Nat) (at_i : s[i]? = some Open) : Utf8Valid (s.take i) := by
  refine ((valid.boundary_iff i).mpr ⟨?_, ?_⟩).2.1
  · grind
  · rw [List.head?_drop, at_i]; rfl

noncomputable def segmentOf (s : Bytes) : Bytes := if Brackets.isSuffixOf s then s.take (s.length - 2) else s

theorem parse_segment_any (part : name.Text) (valid : Utf8Valid part.val) : ⦃⌜True⌝⦄ request.parse_segment part
    ⦃⇓? s => ⌜s.name.val = segmentOf part.val⌝⦄ := by
  have iff := suffix_iff part.val
  have head := fun i h => before_brackets valid i h
  have is_open : (⟨91, by decide⟩ : Std.U8) = Open := rfl
  unfold request.parse_segment
  reads
  all_goals
    simp only [segmentOf]
    split <;> simp_all [Slice.len] <;> grind

theorem segments_of (path : Bytes) : segments path = (parts path).map segmentOf := rfl

theorem split_segments_any (path : name.Text) : ⦃⌜True⌝⦄ request.split_segments path
    ⦃⇓? out => ⌜out.val.map (·.name.val) = segments path.val⌝⦄ := by
  have one := split_dotted_any
  have two := parse_segment_any
  have walk := fun (raw : List name.Text) (valid : ∀ t ∈ raw, Utf8Valid t.val) => loop_partial
    (body := fun (s : core.slice.iter.Iter name.Text × alloc.vec.Vec request.Segment) => request.split_segments_loop.body s.1 s.2)
    (fun s => (∀ t ∈ s.1.remaining, Utf8Valid t.val) ∧
      raw.map (segmentOf ·.val) = s.2.val.map (·.name.val) ++ s.1.remaining.map (segmentOf ·.val))
    (fun r => raw.map (segmentOf ·.val) = r.val.map (·.name.val))
    (by
      rintro ⟨it, out⟩ ⟨fine, inv⟩
      dsimp only at fine inv ⊢
      rw [inv]
      unfold request.split_segments_loop.body
      reads [two]
      all_goals first
        | (have e := finished ‹_› ‹_›; rw [e]; simp; done)
        | (have e := advanced ‹_› ‹_›; rw [e] at fine ⊢; simp_all; done)
        | (have e := advanced ‹_› ‹_›; rw [e] at fine; exact fine _ (List.mem_cons_self ..)))
    (⟨raw⟩, alloc.vec.Vec.new _) ⟨valid, by simp⟩
  unfold request.split_segments request.split_segments_loop
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
  reads [one, walk]
  · intro h
    have same : texts _ = parts path.val := ‹_›
    rw [← h, segments_of, ← same, texts, List.map_map]; rfl
  · intro same t ht
    have : t.val ∈ parts path.val := same ▸ List.mem_map_of_mem ht
    simpa using (List.mem_filter.mp this).2

/-! ## The first occurrence of some text -/

theorem around_found {sub : Bytes} : ∀ {s : Bytes} {i : Nat}, (∀ j < i, ¬ sub <+: s.drop j) → i ≤ s.length → sub <+: s.drop i →
    around sub s = some (s.take i, s.drop (i + sub.length))
  | [], i, _, le, here => by
    obtain rfl : i = 0 := by simpa using le
    have : sub = [] := by simpa using here
    simp [around, this]
  | b :: s, 0, _, _, here => by
    simp only [List.drop_zero] at here
    simp [around, List.isPrefixOf_iff_prefix.mpr here]
  | b :: s, i + 1, no, le, here => by
    have first : ¬ sub <+: b :: s := by simpa using no 0 (by omega)
    rw [around, if_neg (by rwa [List.isPrefixOf_iff_prefix]), around_found (i := i) (fun j lt => by simpa using no (j + 1) (by omega)) (by simpa using le) (by simpa using here)]
    simp [show i + 1 + sub.length = (i + sub.length) + 1 by omega]

theorem around_none {sub : Bytes} : ∀ {s : Bytes}, (∀ j ≤ s.length, ¬ sub <+: s.drop j) → around sub s = none
  | [], no => by have := no 0 (by simp); simp at this; simp [around, this]
  | b :: s, no => by
    have first : ¬ sub <+: b :: s := by simpa using no 0 (by omega)
    rw [around, if_neg (by rwa [List.isPrefixOf_iff_prefix]), around_none fun j le => by simpa using no (j + 1) (by simpa using le)]
    rfl

theorem brackets_at (s : Bytes) (i : Nat) : Brackets <+: s.drop i ↔ s[i]? = some Open ∧ s[i + 1]? = some ⟨93, by decide⟩ := by
  rw [List.prefix_iff_getElem?]
  simp only [Brackets, List.getElem?_drop, List.length_cons, List.length_nil]
  constructor
  · intro h; exact ⟨by simpa using h 0 (by omega), by simpa using h 1 (by omega)⟩
  · rintro ⟨a, b⟩ j lt
    match j, lt with
    | 0, _ => simpa using a
    | 1, _ => simpa using b

noncomputable def valid (s : Bytes) : Option Bytes := if Utf8Valid s then some s else none

theorem parse_text_opt_any (s : Slice Std.U8) : ⦃⌜True⌝⦄ request.parse_text_opt s ⦃⇓? r => ⌜r.map Slice.val = valid s.val⌝⦄ := by
  unfold request.parse_text_opt
  reads <;> simp_all [valid]

/-- The container ends where the first brackets start, or at a dot just before them. -/
theorem container_at {s : Bytes} {i : Nat} (no : ∀ j < i, ¬ Brackets <+: s.drop j) (here : Brackets <+: s.drop i) :
    container s = valid (s.take (if 0 < i ∧ s[i - 1]? = some Dot then i - 1 else i)) := by
  have lt : i < s.length := by have := ((brackets_at s i).mp here).1; grind
  have last : (s.take i).getLast? = if 0 < i then s[i - 1]? else none := by
    rw [List.getLast?_eq_getElem?, List.length_take, List.getElem?_take]; grind
  have drop : (s.take i).dropLast = s.take (i - 1) := by
    rw [List.dropLast_take (by omega)]
  simp only [container, around_found no (by omega) here, Option.map_some, last, drop, Option.filter_some, decide_eq_true_eq, valid]
  by_cases pos : 0 < i <;> by_cases dot : s[i - 1]? = some Dot <;> simp [pos, dot]

theorem container_none {s : Bytes} (no : ∀ j ≤ s.length, ¬ Brackets <+: s.drop j) : container s = none := by
  rw [container, around_none no]; rfl

theorem per_item_container_any (path : name.Text) : ⦃⌜True⌝⦄ request.per_item_container path
    ⦃⇓? r => ⌜r.map Slice.val = container path.val⌝⦄ := by
  have head := parse_text_opt_any
  have walk := loop_partial (body := fun i => request.per_item_container_loop.body path i)
    (fun i => ∀ j < i.val, ¬ Brackets <+: path.val.drop j)
    (fun r => r.map Slice.val = container path.val)
    (by
      intro i no
      have here := brackets_at path.val i.val
      have more : ¬ Brackets <+: path.val.drop i.val → ∀ j < i.val + 1, ¬ Brackets <+: path.val.drop j := fun h j lt => by
        by_cases e : j = i.val
        · exact e ▸ h
        · exact no j (by omega)
      unfold request.per_item_container_loop.body
      reads [head]
      all_goals first
        | (have piece := ‹_ = List.take _ _ ∧ _›
           rw [container_at no (here.mpr (by simp_all [Open])), ‹Option.map Slice.val _ = _›, piece.1]
           congr 2
           have dot : Dot = ⟨46, by decide⟩ := rfl
           grind)
        | (rename (_ : UScalar .Usize).val = i.val + 1 => e
           rw [e]; exact more (by simp_all [Open]))
        | (rw [container_none]; rfl
           intro j _
           by_cases lt : j < i.val
           · exact no j lt
           · rw [brackets_at]; grind [Slice.len]))
    ⟨0, by decide⟩ (by simp)
  unfold request.per_item_container request.per_item_container_loop
  reads [walk]

theorem bytes_match_at_any (s : Slice Std.U8) (at_ : Std.Usize) (sub : Slice Std.U8) : ⦃⌜True⌝⦄ request.bytes_match_at s at_ sub
    ⦃⇓? r => ⌜r = true ↔ at_.val + sub.val.length ≤ s.val.length ∧ sub.val <+: s.val.drop at_.val⌝⦄ := by
  have walk := loop_partial (body := fun k => request.bytes_match_at_loop.body s at_ sub k)
    (fun k => ∀ j (h : j < sub.val.length), j < k.val → (s.val.drop at_.val)[j]? = some sub.val[j])
    (fun r => r = true ↔ sub.val <+: s.val.drop at_.val)
    (by
      intro k inv
      unfold request.bytes_match_at_loop.body
      reads
      · rw [List.prefix_iff_getElem?]
        simp only [Bool.false_eq_true, false_iff]
        intro all
        have := all k.val (by grind)
        simp_all [List.getElem?_drop]
        grind
      · intro j h lt
        by_cases e : j = k.val
        · subst e; simp_all [List.getElem?_drop]
        · exact inv j h (by omega)
      · rw [List.prefix_iff_getElem?]
        simp only [true_iff]
        intro j h
        exact inv j h (by grind [Slice.len]))
    ⟨0, by decide⟩ (by simp)
  unfold request.bytes_match_at request.bytes_match_at_loop
  reads [walk]
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨h, _⟩
    grind [Slice.len]
  · intro h
    rw [h]
    exact ⟨fun h => ⟨by grind [Slice.len], h⟩, (·.2)⟩

/-! ## A path from an item -/

theorem prefix_both {p q s : Bytes} {i : Nat} : p ++ q <+: s.drop i ↔ p <+: s.drop i ∧ q <+: s.drop (i + p.length) := by
  constructor
  · rintro ⟨rest, e⟩
    refine ⟨⟨q ++ rest, by rw [← e, List.append_assoc]⟩, ⟨rest, ?_⟩⟩
    rw [← List.drop_drop, ← e, List.append_assoc, List.drop_left]
  · rintro ⟨⟨a, e⟩, ⟨b, f⟩⟩
    refine ⟨b, ?_⟩
    rw [← List.drop_drop, ← e, List.drop_left] at f
    rw [← e, ← f, List.append_assoc]

theorem inner_at {s items : Bytes} {i : Nat} (no : ∀ j < i, ¬ items ++ Brackets <+: s.drop j) (here : items ++ Brackets <+: s.drop i) :
    inner s items = clean (s.drop (if s[i + items.length + 2]? = some Dot then i + items.length + 3 else i + items.length + 2)) := by
  have le : i ≤ s.length := by
    have := here.length_le; rw [List.length_drop] at this; simp [Brackets] at this; omega
  have len : i + (items ++ Brackets).length = i + items.length + 2 := by simp [Brackets]; omega
  simp only [inner, around_found no le here, len, List.head?_drop, List.tail_drop]
  by_cases dot : s[i + items.length + 2]? = some Dot <;> simp [dot]

theorem inner_found {s items tail r : Bytes} {i k : Nat} (no : ∀ j < i, ¬ items ++ Brackets <+: s.drop j) (here : items ++ Brackets <+: s.drop i)
    (cut : tail = s.drop k) (start : k = if s[i + items.length + 2]? = some Dot then i + items.length + 3 else i + items.length + 2)
    (read : r = clean tail) : r = inner s items := by rw [inner_at no here, ← start, ← cut, read]

theorem inner_none {s items : Bytes} (no : ∀ j ≤ s.length, ¬ items ++ Brackets <+: s.drop j) : inner s items = s := by
  rw [inner, around_none no]

theorem item_field_any (path items : name.Text) : ⦃⌜True⌝⦄ request.item_field path items
    ⦃⇓? r => ⌜r.val = inner path.val items.val⌝⦄ := by
  have found := bytes_match_at_any
  have empty : ⦃⌜True⌝⦄ name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []) ⦃⇓? r => ⌜r.val = []⌝⦄ :=
    partial_iff.mpr fun _ r e => by cases e; rfl
  have walk := loop_partial (body := fun i => request.item_field_loop.body path path items i)
    (fun i => ∀ j < i.val, ¬ items.val ++ Brackets <+: path.val.drop j)
    (fun r => r.val = inner path.val items.val)
    (by
      intro i no
      have here : items.val ++ Brackets <+: path.val.drop i.val ↔ items.val <+: path.val.drop i.val ∧
          path.val[i.val + items.val.length]? = some Open ∧ path.val[i.val + items.val.length + 1]? = some ⟨93, by decide⟩ := by
        rw [prefix_both, brackets_at]
      have more : ¬ items.val ++ Brackets <+: path.val.drop i.val → ∀ j < i.val + 1, ¬ items.val ++ Brackets <+: path.val.drop j := fun h j lt => by
        by_cases e : j = i.val
        · exact e ▸ h
        · exact no j (by omega)
      unfold request.item_field_loop.body
      have dot : Dot = ⟨46, by decide⟩ := rfl
      have opens : Open = ⟨91, by decide⟩ := rfl
      have nothing : ∀ a b, (Str.ofBytes [] a b).bytes.val = [] := fun _ _ => rfl
      reads [found, empty]
      all_goals first
        | (refine inner_found no (here.mpr ?_) (‹_ = List.take _ _ ∧ _ = List.drop _ _›).2 ?_ ?_
           · grind [Slice.len]
           · grind [Slice.len]
           · first | (simp_all [clean]; done) | (rw [nothing]; simp_all [clean]))
        | (rename (_ : UScalar .Usize).val = i.val + 1 => e
           rw [e]; refine more fun h => ?_
           have := here.mp h
           grind [Slice.len])
        | (rw [inner_none]
           intro j _
           by_cases lt : j < i.val
           · exact no j lt
           · intro h
             have := h.length_le
             simp only [List.length_append, List.length_drop, Brackets, List.length_cons, List.length_nil] at this
             grind [Slice.len]))
    ⟨0, by decide⟩ (by simp)
  unfold request.item_field request.item_field_loop
  reads [walk]

theorem first_segment_any (s : Slice Std.U8) : ⦃⌜True⌝⦄ request.first_segment_bytes s
    ⦃⇓? r => ⌜r.val = s.val.takeWhile fun b => decide (b ≠ Dot ∧ b ≠ Open)⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8) => request.first_segment_bytes_loop.body x.1 x.2)
    (fun x => s.val.takeWhile (fun b => decide (b ≠ Dot ∧ b ≠ Open)) = x.2.val ++ x.1.remaining.takeWhile fun b => decide (b ≠ Dot ∧ b ≠ Open))
    (fun r => s.val.takeWhile (fun b => decide (b ≠ Dot ∧ b ≠ Open)) = r.val)
    (by
      rintro ⟨it, out⟩ inv
      dsimp only at inv ⊢
      rw [inv]
      unfold request.first_segment_bytes_loop.body
      reads
      all_goals first
        | (have e := finished ‹_› ‹_›; rw [e]; simp; done)
        | (have e := advanced ‹_› ‹_›; rw [e]; simp_all [Dot, Open]))
    (⟨s.val⟩, alloc.vec.Vec.new _) (by simp)
  unfold request.first_segment_bytes request.first_segment_bytes_loop
  reads [walk] <;> simp_all

end AuthzProof.PlanPaths
