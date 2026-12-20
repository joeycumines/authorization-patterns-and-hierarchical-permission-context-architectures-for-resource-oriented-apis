module
public import AuthzProof.PlanItems
public import AuthzProof.AnswerDisclosure
public import AuthzProof.GuardsSelect

/-! What the library reads of a write, its fields, masks and upsert, is what PlanRules says it writes (§4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false
set_option linter.deprecated false

namespace AuthzProof.PlanWrites
open Triple RequestTree PlanRules PlanPaths PlanValues PlanItems
open RequestPaths (named children child visit)
open GuardRules (Dot)

variable (m : request.Message) (d : descriptor.Method) (w : guards.Writer)

/-! ## Upserts -/

theorem is_hoisted_any (n : Slice Std.U8) : ⦃⌜True⌝⦄ request.is_hoisted d n ⦃⇓? r => ⌜r = true ↔ Hoists d n.val⌝⦄ := by
  have walk := fun (names : Slice name.Text) => loop_partial (body := fun i => request.has_hoisted_name_loop.body names n i)
    (fun i => ∀ (j : Nat) x, j < i.val → names.val[j]? = some x → x.val ≠ n.val)
    (fun r => r = true ↔ ∃ x ∈ names.val, x.val = n.val)
    (by
      intro i inv
      unfold request.has_hoisted_name_loop.body
      reads
      · simp_all; exact ⟨_, List.mem_of_getElem? ‹_›, by assumption⟩
      · rename UScalar.val _ = i.val + 1 => next
        intro j x lt at_
        rw [next] at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
        · exact inv j x lt at_
        · simp_all
      · have over : ¬ i.val < names.val.length := ‹¬ i < _›
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro x hx
        obtain ⟨j, lt, e⟩ := List.getElem_of_mem hx
        exact inv j x (by omega) (by rw [← e]; exact List.getElem?_eq_getElem lt))
    ⟨0, by decide⟩ (fun _ _ h => absurd h (Nat.not_lt_zero _))
  unfold request.is_hoisted request.has_hoisted_name request.has_hoisted_name_loop
  reads [walk] <;> simp_all [Hoists]

theorem header_bool_any (n : Slice Std.U8) : ⦃⌜True⌝⦄ request.header_bool m n
    ⦃⇓? r => ⌜r.getD false = (fieldAt m top n.val).any yes⌝⦄ := by
  unfold request.header_bool
  reads <;> by_value

theorem writer_container_any (body : name.Text) : ⦃⌜True⌝⦄ request.writer_container body
    ⦃⇓? r => ⌜r.val = (container body.val).getD requests⌝⦄ := by
  have one := per_item_container_any
  have fallback : ∀ c e, (Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115] c e).bytes.val = requests := fun _ _ => rfl
  unfold request.writer_container
  reads [one]
  all_goals
    rename Option.map _ _ = _ => found
    rw [← found]; first | rfl | exact fallback ..

theorem item_child_upsert_any (c : name.Text) (i : Std.Usize) : ⦃⌜True⌝⦄ request.item_child_allow_missing m c i
    ⦃⇓? r => ⌜r.getD false = ((itemRow m c.val i.val).bind (fieldAt m · allowMissing)).any yes⌝⦄ := by
  have one := item_row_any m
  unfold request.item_child_allow_missing
  reads [one]
  all_goals clear one
  · rw [← ‹none = itemRow m _ _›]; rfl
  all_goals
    rename some _ = itemRow m _ _ => item
    rename m.rows.val[_]? = some _ => row
    have found := fun f (h : f = named _ allowMissing) => (show fieldAt m _ allowMissing = f by rw [fieldAt, row, Option.bind_some]; exact h.symm)
    rw [← item, Option.bind_some, found _ (by assumption)]
    clear found
  · rfl
  all_goals by_value

theorem writer_upsert_any (i : Std.Usize) : ⦃⌜True⌝⦄ request.writer_upsert m d w i ⦃⇓? r => ⌜r = upserts m d w i.val⌝⦄ := by
  have one : ∀ body : name.Text, ⦃⌜True⌝⦄ request.writer_container body ⦃⇓? r => ⌜r.val = (container body.val).getD requests⌝⦄ := writer_container_any
  have two : w.binding.per_item = true → ∀ c : name.Text, c.val = bodyItems w → ⦃⌜True⌝⦄ request.item_child_allow_missing m c i
      ⦃⇓? r => ⌜r.getD false = (ofWrite m w i.val allowMissing).any yes⌝⦄ := fun per c e => by
    rw [ofWrite, if_pos per, ← e]; exact item_child_upsert_any m c i
  have three : ¬ w.binding.per_item = true → ∀ n : Slice Std.U8, n.val = allowMissing → ⦃⌜True⌝⦄ request.header_bool m n
      ⦃⇓? r => ⌜r.getD false = (ofWrite m w i.val allowMissing).any yes⌝⦄ := fun per n e => by
    rw [ofWrite, if_neg per, ← e]; exact header_bool_any m n
  have four : ∀ n : Slice Std.U8, n.val = allowMissing → ⦃⌜True⌝⦄ request.is_hoisted d n ⦃⇓? r => ⌜r = true ↔ Hoists d allowMissing⌝⦄ :=
    fun n e => by rw [← e]; exact is_hoisted_any d n
  have five : ∀ n : Slice Std.U8, n.val = allowMissing → ⦃⌜True⌝⦄ request.flag m n ⦃⇓? r => ⌜r = flag m allowMissing⌝⦄ :=
    fun n e => by rw [← e]; exact flag_any m n
  unfold request.writer_upsert upserts
  reads [one, two, three, four, five]
  all_goals clear one two three four five
  all_goals first
    | assumption
    | rfl
    | (rename Option.getD _ false = _ => own
       rw [← own]; simp_all; done)
    | trace_state

/-! ## Masks -/

/-- The paths one value adds to a mask. -/
noncomputable def pathIn : request.Value → Option Bytes
  | .Bytes b => if Utf8Valid b.val then some b.val else none
  | _ => none

def texts (v : alloc.vec.Vec name.Text) : List Bytes := v.val.map Slice.val

theorem mask_value_any (v : request.Value) (out : alloc.vec.Vec name.Text) : ⦃⌜True⌝⦄ request.maybe_push_mask_value v out
    ⦃⇓? r => ⌜texts r = texts out ++ (pathIn v).toList⌝⦄ := by
  unfold request.maybe_push_mask_value
  reads <;> simp_all [texts, pathIn]

theorem mask_row_any (row : request.Row) (out : alloc.vec.Vec name.Text) : ⦃⌜True⌝⦄ request.append_mask_paths row out
    ⦃⇓? r => ⌜texts r = texts out ++ ((named row (utf8% "paths").bytes.val).elim [] (·.values.val)).filterMap pathIn⌝⦄ := by
  have one := mask_value_any
  have walk := fun (f : request.Field) => loop_partial
    (body := fun (s : alloc.vec.Vec name.Text × Std.Usize) => request.append_mask_paths_loop.body f s.1 s.2)
    (fun s => texts s.1 ++ (f.values.val.drop s.2.val).filterMap pathIn = texts out ++ f.values.val.filterMap pathIn)
    (fun r => texts r = texts out ++ f.values.val.filterMap pathIn)
    (by
      rintro ⟨acc, k⟩ inv
      dsimp only at inv ⊢
      have cut : ∀ v, f.values.val[k.val]? = some v → f.values.val.drop k.val = v :: f.values.val.drop (k.val + 1) := by
        intro v h
        obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp h
        exact List.drop_eq_getElem_cons hl
      have over : ¬ k.val < f.values.val.length → f.values.val.drop k.val = [] := fun h => List.drop_eq_nil_of_le (by omega)
      have more : ∀ v (xs : List request.Value), (v :: xs).filterMap pathIn = (pathIn v).toList ++ xs.filterMap pathIn := by
        intro v xs; rw [List.filterMap_cons]; cases pathIn v <;> rfl
      unfold request.append_mask_paths_loop.body
      reads [one] <;> grind [alloc.vec.Vec.len])
    (out, ⟨0, by decide⟩) (by simp)
  unfold request.append_mask_paths request.append_mask_paths_loop
  reads [walk]
  · rename Option.none = _ => absent
    rw [show named row (utf8% "paths").bytes.val = none from absent.symm]; simp
  · rename some _ = _ => found
    rw [show named row (utf8% "paths").bytes.val = some _ from found.symm]; exact id

theorem mask_any (f : request.Field) : ⦃⌜True⌝⦄ request.mask_from_field m f ⦃⇓? r => ⌜r.map texts = mask m f⌝⦄ := by
  have one := mask_row_any
  let adds : Std.Usize → List Bytes := fun r => ((fieldAt m r (utf8% "paths").bytes.val).elim [] (·.values.val)).filterMap pathIn
  have known : mask m f = if children f = [] then none else some ((children f).flatMap adds) := rfl
  have walk := loop_partial
    (body := fun (s : request.Message × alloc.vec.Vec name.Text × Bool × Std.Usize) => request.mask_from_field_loop.body f s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => s.1 = m ∧ texts s.2.1 = ((f.values.val.take s.2.2.2.val).filterMap child).flatMap adds ∧
      (s.2.2.1 = true ↔ (f.values.val.take s.2.2.2.val).filterMap child ≠ []))
    (fun r => texts r.1 = (children f).flatMap adds ∧ (r.2 = true ↔ children f ≠ []))
    (by
      rintro ⟨m', acc, saw, k⟩ ⟨same, inv, seen⟩
      dsimp only at same inv seen ⊢
      subst same
      have over : ¬ k.val < f.values.val.length → f.values.val.take k.val = f.values.val := fun h => List.take_of_length_le (by omega)
      unfold request.mask_from_field_loop.body
      reads [one]
      all_goals clear one
      all_goals try
        rename UScalar.val _ = k.val + 1 => next
        rename f.values.val[k.val]? = some _ => at_
        simp only [next, Answer.take_more at_, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, child, List.append_nil]
      · exact ⟨trivial, inv, seen⟩
      · exact ⟨trivial, inv, seen⟩
      · rename m'.rows.val[_]? = some _ => row
        rename _ = texts acc ++ _ => told
        refine ⟨trivial, ?_, by simp⟩
        rw [told, inv, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, adds, fieldAt, row, Option.bind_some]
      · rw [over ‹¬ k < _›] at inv seen
        exact ⟨inv, seen⟩)
    (m, alloc.vec.Vec.new _, false, ⟨0, by decide⟩) ⟨rfl, by simp [texts], by simp⟩
  unfold request.mask_from_field request.mask_from_field_loop
  reads [walk]
  all_goals rename _ ∧ _ => told
  all_goals rw [known]
  · rw [if_neg (told.2.mp ‹_›), Option.map_some, told.1]
  · rw [if_pos (Classical.byContradiction fun h => ‹¬ _ = true› (told.2.mpr h))]; rfl

/-! ## Populated fields -/

theorem member_any (sh : guards.Shape) (i : Std.Usize) (n : name.Text) : ⦃⌜True⌝⦄ guards.Shape.member sh i n
    ⦃⇓? r => ⌜r = (sh.messages.val[i.val]?).bind fun ms => ms.val.find? fun k => decide (k.name = n)⌝⦄ := by
  have walk := fun (ms : alloc.vec.Vec guards.Member) => loop_partial (body := fun it => guards.Shape.member_loop.body n it)
    (fun it => it.remaining.find? (fun k => decide (k.name = n)) = ms.val.find? fun k => decide (k.name = n))
    (fun r => r = ms.val.find? fun k => decide (k.name = n))
    (by
      intro it inv
      rw [← inv]
      unfold guards.Shape.member_loop.body
      reads
      all_goals first
        | (have e := GuardsStand.finished ‹_› ‹_›; rw [e]; rfl)
        | (have e := GuardsStand.advanced ‹_› ‹_›; rw [e, List.find?_cons]; simp_all; done)
        | trace_state)
    ⟨ms.val⟩ rfl
  unfold guards.Shape.member guards.Shape.member_loop
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
  reads [walk]
  · rw [List.getElem?_eq_none (show sh.messages.val.length ≤ i.val from ‹i ≥ _›)]; rfl
  · intro told; rw [told, ‹sh.messages.val[i.val]? = some _›]; rfl

theorem extend_any (v : alloc.vec.Vec Std.U8) (t : Slice Std.U8) : ⦃⌜True⌝⦄ alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v t
    ⦃⇓? r => ⌜r.val = v.val ++ t.val⌝⦄ := by
  refine partial_iff.mpr fun _ r e => ?_
  by_cases room : v.val.length + t.val.length < UScalarTy.Usize.size
  · rw [alloc.vec.Vec.extend_from_slice_of_identity (out := ⟨v.val ++ t.val, by simpa using room⟩) (fun _ _ => rfl) room rfl] at e
    cases e; rfl
  · simp [alloc.vec.Vec.extend_from_slice, room] at e

theorem join_path_any (a b : name.Text) : ⦃⌜True⌝⦄ request.join_path_text a b
    ⦃⇓? r => ⌜r.val = clean (if a.val = [] then b.val else a.val ++ Dot :: b.val)⌝⦄ := by
  have one := extend_any
  unfold request.join_path_text
  mvcgen [-Triple.add_spec, -Triple.sub_spec, -Triple.push_spec, -Triple.text_parse_spec, -Triple.extend_u8_spec, push_any, GuardsSplit.parse_any, one]
  all_goals
    rename alloc.vec.Vec Std.U8 => whole
    have all : (if a.val = [] then b.val else a.val ++ Dot :: b.val) = whole.val := by simp_all [Dot]
    rw [all]
    simp_all [clean, alloc.vec.Vec.deref, empty_bytes]

theorem has_populated_any (r : Std.Usize) : ⦃⌜True⌝⦄ request.row_has_populated m r
    ⦃⇓? b => ⌜b = ((m.rows.val[r.val]?).elim [] (·.fields.val)).any (·.populated)⌝⦄ := by
  have walk := loop_partial (body := fun i => request.row_has_populated_loop.body m r i)
    (fun i => (((m.rows.val[r.val]?).elim [] (·.fields.val)).drop i.val).any (·.populated) =
      ((m.rows.val[r.val]?).elim [] (·.fields.val)).any (·.populated))
    (fun b => b = ((m.rows.val[r.val]?).elim [] (·.fields.val)).any (·.populated))
    (by
      intro i inv
      rw [← inv]
      have cut : ∀ (fs : List request.Field) v, fs[i.val]? = some v → fs.drop i.val = v :: fs.drop (i.val + 1) := by
        intro fs v h
        obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp h
        exact List.drop_eq_getElem_cons hl
      have over : ∀ fs : List request.Field, ¬ i.val < fs.length → fs.drop i.val = [] := fun _ h => List.drop_eq_nil_of_le (by omega)
      unfold request.row_has_populated_loop.body
      reads <;> grind [alloc.vec.Vec.len])
    ⟨0, by decide⟩ (by simp)
  exact walk

/-- A message to read, as the rules see it. -/
def seen (p : request.Populated) : Populated := ⟨p.row, p.message.val, p.path.val⟩

theorem populated_field_any (f : request.Field) (cur : request.Populated) (queue : alloc.vec.Vec request.Populated)
    (out : alloc.vec.Vec name.Text) : ⦃⌜True⌝⦄ request.collect_populated_field m f cur w queue out
    ⦃⇓? r => ⌜r.1.val.map seen = queue.val.map seen ++ ((populates m w (seen cur) f).bind Sum.getLeft?).toList ∧
      texts r.2 = texts out ++ ((populates m w (seen cur) f).bind Sum.getRight?).toList⌝⦄ := by
  have one := member_any w.shape cur.message f.name
  simp only [populates, seen]
  generalize ((w.shape.messages.val[cur.message.val]?).bind fun ms => ms.val.find? fun k => decide (k.name = f.name)) = found at one ⊢
  have inner := first_message_any f
  generalize held f = child at inner ⊢
  have two := join_path_any
  have four := has_populated_any m
  unfold request.collect_populated_field
  reads [one, two, inner, four]
  all_goals clear one two inner four
  all_goals try simp +zetaDelta only [core.option.Option.is_some] at *
  all_goals first
    | (rename some _ = found => here; subst here; simp_all [seen, texts]; done)
    | (rename none = found => here; subst here; simp_all [seen, texts]; done)
    | (simp_all [seen, texts]; done)
    | (rename some _ = found => here; subst here
       try (rename some _ = child => here; subst here)
       try (rename none = child => here; subst here)
       simp_all [seen, texts]; done)
    | (rename some _ = found => here; subst here
       try (rename some _ = child => here; subst here)
       try (rename none = child => here; subst here)
       simp_all [seen, texts]; congr; done)
    | (rename some _ = found => here; subst here
       rename some _ = child => here; subst here
       simp_all [-List.any_eq_true, -List.any_eq_false, texts]; congr; done)

/-! ## Every populated message, outermost first -/

/-- The fields of one message. -/
theorem populated_row_any (cur : request.Populated) (fs : List request.Field) (queue : alloc.vec.Vec request.Populated)
    (out : alloc.vec.Vec name.Text) : ⦃⌜True⌝⦄ request.collect_populated_loop0_loop0 ⟨fs⟩ m.rows w out queue cur.row cur.message cur.path
    ⦃⇓? r => ⌜r.2.val.map seen = queue.val.map seen ++ (fs.filterMap (populates m w (seen cur))).filterMap Sum.getLeft? ∧
      texts r.1 = texts out ++ (fs.filterMap (populates m w (seen cur))).filterMap Sum.getRight?⌝⦄ := by
  have one : ∀ f q o, ⦃⌜True⌝⦄ request.collect_populated_field ⟨m.rows⟩ f ⟨cur.row, cur.message, cur.path⟩ w q o
      ⦃⇓? r => ⌜r.1.val.map seen = q.val.map seen ++ ((populates m w (seen cur) f).bind Sum.getLeft?).toList ∧
        texts r.2 = texts o ++ ((populates m w (seen cur) f).bind Sum.getRight?).toList⌝⦄ :=
    fun f q o => populated_field_any m w f cur q o
  refine loop_partial
    (body := fun (s : core.slice.iter.Iter request.Field × alloc.vec.Vec name.Text × alloc.vec.Vec request.Populated) =>
      request.collect_populated_loop0_loop0.body m.rows w cur.row cur.message cur.path s.1 s.2.1 s.2.2)
    (fun s => ∃ before, fs = before ++ s.1.remaining ∧
      s.2.2.val.map seen = queue.val.map seen ++ (before.filterMap (populates m w (seen cur))).filterMap Sum.getLeft? ∧
      texts s.2.1 = texts out ++ (before.filterMap (populates m w (seen cur))).filterMap Sum.getRight?) _ ?_ _ ⟨[], rfl, by simp, by simp⟩
  rintro ⟨it, o, q⟩ ⟨before, split_, left, right⟩
  dsimp only at split_ left right ⊢
  unfold request.collect_populated_loop0_loop0.body
  reads [one]
  all_goals clear one
  · have e := GuardsStand.finished ‹_› ‹_›
    rw [e, List.append_nil] at split_; rw [split_]; exact ⟨left, right⟩
  · have e := GuardsStand.advanced ‹_› ‹_›
    rename _ ∧ _ => told
    have more : ∀ {β : Type} (g : Populated ⊕ Bytes → Option β) (x : request.Field),
        ([x].filterMap (populates m w (seen cur))).filterMap g = ((populates m w (seen cur) x).bind g).toList := by
      intro β g x
      rw [List.filterMap_cons]
      cases populates m w (seen cur) x with
      | none => rfl
      | some y => cases h : g y <;> simp [h]
    refine ⟨before ++ [_], by rw [split_, e, List.append_assoc]; rfl, ?_, ?_⟩
    · rw [told.1, left, List.append_assoc, List.filterMap_append, List.filterMap_append, more]
    · rw [told.2, right, List.append_assoc, List.filterMap_append, List.filterMap_append, more]

theorem collect_populated_any (r : Std.Usize) : ⦃⌜True⌝⦄ request.collect_populated m r w
    ⦃⇓? ps => ⌜∃ read, Read m w [⟨r, 0, []⟩] read ∧ texts ps = read.flatMap fun x => (within m w x).filterMap Sum.getRight?⌝⦄ := by
  have one := populated_row_any m w
  have walk := fun (queue : alloc.vec.Vec request.Populated) (first : queue.val.map seen = [⟨r, 0, []⟩]) => loop_partial
    (body := fun (s : alloc.vec.Vec name.Text × alloc.vec.Vec request.Populated × Std.Usize) =>
      request.collect_populated_loop0.body m w s.1 s.2.1 s.2.2)
    (fun s => (∀ rest, Read m w ((s.2.1.val.map seen).drop s.2.2.val) rest → Read m w [⟨r, 0, []⟩] ((s.2.1.val.map seen).take s.2.2.val ++ rest)) ∧
      texts s.1 = ((s.2.1.val.map seen).take s.2.2.val).flatMap fun x => (within m w x).filterMap Sum.getRight?)
    (fun ps => ∃ read, Read m w [⟨r, 0, []⟩] read ∧ texts ps = read.flatMap fun x => (within m w x).filterMap Sum.getRight?)
    (by
      rintro ⟨out, q, k⟩ ⟨reach, all⟩
      dsimp only at reach all ⊢
      unfold request.collect_populated_loop0.body
      simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
      reads [one]
      all_goals clear one
      · rename q.val[k.val]? = some _ => here
        rename m.rows.val[_]? = some _ => row
        rename _ ∧ _ => told
        rename UScalar.val _ = k.val + 1 => next
        rename_i x r' _ _
        have lt : k.val < (q.val.map seen).length := by simpa using (List.getElem?_eq_some_iff.mp here).1
        have at_ : (q.val.map seen)[k.val]? = some (seen x) := by rw [List.getElem?_map, here]; rfl
        have inside : r'.fields.val.filterMap (populates m w (seen x)) = within m w (seen x) := by
          rw [within, show m.rows.val[(seen x).row.val]? = some r' from row]; rfl
        rw [inside] at told
        have one_more : ∀ ys, (q.val.map seen ++ ys).take (k.val + 1) = (q.val.map seen).take k.val ++ [seen x] := fun ys => by
          rw [List.take_append_of_le_length lt, Answer.take_more at_]
        rw [next, told.1, one_more]
        refine ⟨fun rest h => ?_, ?_⟩
        · rw [List.drop_append_of_le_length lt] at h
          rw [List.append_assoc]
          refine reach _ ?_
          rw [List.drop_eq_getElem_cons lt, (List.getElem?_eq_some_iff.mp at_).2]
          exact h.next
        · rw [told.2, all, List.flatMap_append]; simp
      · have over : (q.val.map seen).length ≤ k.val := by simpa using Nat.le_of_not_lt (show ¬ k.val < q.val.length from ‹¬ k < _›)
        rw [List.take_of_length_le over] at reach all
        rw [List.drop_eq_nil_of_le over] at reach
        exact ⟨_, by simpa using reach [] .done, all⟩)
    (alloc.vec.Vec.new _, queue, ⟨0, by decide⟩) (by rw [first]; exact ⟨fun _ h => h, rfl⟩)
  unfold request.collect_populated request.collect_populated_loop0
  reads [walk]
  intro pushed
  simp [pushed, seen, empty_bytes]

/-! ## One write -/

theorem resource_row_any (i : Std.Usize) : ⦃⌜True⌝⦄ request.resource_row m w i ⦃⇓? r => ⌜r = stored m w i.val⌝⦄ := by
  have one := writer_container_any
  have two := item_row_any m
  have three := item_field_any
  have four := split_segments_any
  have five := first_message_any
  have walk := fun (start : Std.Usize) (ps : alloc.vec.Vec request.Segment) => loop_partial
    (body := fun (s : Std.Usize × Std.Usize) => request.resource_row_loop0.body m ps s.1 s.2)
    (fun s => enter m s.1 ((ps.val.map (·.name.val)).drop s.2.val) = enter m start (ps.val.map (·.name.val)))
    (fun r => r = enter m start (ps.val.map (·.name.val)))
    (by
      rintro ⟨row, k⟩ inv
      dsimp only at inv ⊢
      rw [← inv]
      have step : ∀ t, ps.val[k.val]? = some t → (ps.val.map (·.name.val)).drop k.val = t.name.val :: (ps.val.map (·.name.val)).drop (k.val + 1) := by
        intro t h
        have h : (ps.val.map (·.name.val))[k.val]? = some t.name.val := by rw [List.getElem?_map, h]; rfl
        obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp h
        rw [← e]; exact List.drop_eq_getElem_cons hl
      have over : ¬ k.val < ps.val.length → (ps.val.map (·.name.val)).drop k.val = [] := fun h => List.drop_eq_nil_of_le (by simpa using h)
      have field : ∀ r n, m.rows.val[row.val]? = some r → fieldAt m row n = named r n := fun r n h => by simp [fieldAt, h]
      unfold request.resource_row_loop0.body
      reads [five] <;> grind [enter, alloc.vec.Vec.len])
    (start, ⟨0, by decide⟩) (by simp)
  have walk' : ∀ (start : Std.Usize) (ps : alloc.vec.Vec request.Segment), ⦃⌜True⌝⦄ loop
    (fun (s : Std.Usize × Std.Usize) => request.resource_row_loop1.body m ps s.1 s.2) (start, ⟨0, by decide⟩)
    ⦃⇓? r => ⌜r = enter m start (ps.val.map (·.name.val))⌝⦄ := walk
  unfold request.resource_row request.resource_row_loop0 request.resource_row_loop1
  reads [one, two, three, four, walk, walk']
  all_goals clear one two three four five walk walk'
  · rw [stored, if_pos ‹_›, bodyItems, ← ‹_ = (container w.body.val).getD requests›, ← ‹none = itemRow m _ _›]; rfl
  · rename _ = (container w.body.val).getD requests => items
    rename some _ = itemRow m _ _ => item
    rename _ = inner _ _ => rest
    rename _ = segments _ => names
    intro told
    rw [told, stored, if_pos ‹_›, bodyItems, ← items, ← item, Option.bind_some, names, rest]
  · rename _ = segments _ => names
    intro told
    rw [told, stored, if_neg ‹_›, names]; rfl

/-! ## One write -/

theorem writer_masks_any (i : Std.Usize) : ⦃⌜True⌝⦄ request.writer_masks m d w i
    ⦃⇓? r => ⌜r.val.map texts = ((ofWrite m w i.val updateMask).bind (mask m)).toList ++
      (if Hoists d updateMask then (fieldAt m top updateMask).bind (mask m) else none).toList⌝⦄ := by
  have one := writer_container_any
  have two := mask_any m
  have item : w.binding.per_item = true → ∀ c : name.Text, c.val = bodyItems w → ⦃⌜True⌝⦄ request.item_child_mask m c i
      ⦃⇓? r => ⌜r.map texts = (ofWrite m w i.val updateMask).bind (mask m)⌝⦄ := fun per c e => by
    have row := item_row_any m
    rw [ofWrite, if_pos per, ← e]
    unfold request.item_child_mask
    reads [row, two]
    all_goals clear row two one
    · rw [← ‹none = itemRow m _ _›]; rfl
    all_goals
      rename some _ = itemRow m _ _ => item
      rename m.rows.val[_]? = some _ => row
      have found := fun f (h : f = named _ updateMask) => (show fieldAt m _ updateMask = f by rw [fieldAt, row, Option.bind_some]; exact h.symm)
      rw [← item, Option.bind_some, found _ (by assumption)]
      clear found
    · rfl
    · exact id
  have first : ∀ row, m.rows.val[0]? = some row → ∀ f, f = named row updateMask → fieldAt m top updateMask = f := by
    intro row h f e; rw [fieldAt, show m.rows.val[top.val]? = some row from h, Option.bind_some]; exact e.symm
  have batch : ⦃⌜True⌝⦄ request.hoisted_mask m d
      ⦃⇓? r => ⌜r.map texts = if Hoists d updateMask then (fieldAt m top updateMask).bind (mask m) else none⌝⦄ := by
    have three : ∀ n : Slice Std.U8, n.val = updateMask → ⦃⌜True⌝⦄ request.is_hoisted d n ⦃⇓? r => ⌜r = true ↔ Hoists d updateMask⌝⦄ :=
      fun n e => by rw [← e]; exact is_hoisted_any d n
    unfold request.hoisted_mask
    reads [two, three]
    all_goals clear two three item one
    · rw [if_pos (Iff.mp ‹_› ‹_›), first _ ‹_› _ (by assumption)]; rfl
    · rw [if_pos (Iff.mp ‹_› ‹_›), first _ ‹_› _ (by assumption)]; exact id
    · rw [if_neg fun h => ‹¬ _ = true› (Iff.mpr ‹_› h)]; rfl
  unfold request.writer_masks
  reads [one, two, item, batch]
  all_goals clear one two item batch
  all_goals try intro pushed
  all_goals
    rename Option.map texts _ = ite _ _ _ => above
    rw [← above]
    clear above
  -- The write's own mask, on the item or on the request.
  all_goals first
    | (rename Option.map texts _ = Option.bind _ _ => own
       rw [← own]; clear own)
    | (rename m.rows.val[0]? = some _ => row
       rw [ofWrite, if_neg ‹_›]
       first | rw [first _ row none (by assumption), Option.bind_none] | rw [first _ row (some _) (by assumption)]
       clear first
       try
         rename Option.map texts _ = mask m _ => own
         rw [Option.bind_some, ← own]; clear own)
  all_goals simp_all

theorem writer_selection_any (i : Std.Usize) : ⦃⌜True⌝⦄ request.writer_selection m d w i ⦃⇓? s => ⌜Selects m d w i.val s⌝⦄ := by
  have one := resource_row_any m w i
  have two := collect_populated_any m w
  have three := writer_masks_any m d w i
  have four := writer_upsert_any m d w i
  unfold request.writer_selection
  reads [one, two, three, four]
  all_goals clear one two three four
  all_goals
    rename _ = stored m w i.val => row
    refine ⟨⟨_, rfl, ?_⟩, by assumption, by assumption⟩
    rw [← row]
  · rfl
  · rename ∃ read, _ => told
    exact told

theorem writer_names_any (i : Std.Usize) : ⦃⌜True⌝⦄ request.writer_names m d w i ⦃⇓? r => ⌜texts r = writeNames m d w i.val⌝⦄ := by
  have one := writer_container_any
  have two := item_values_any m d
  have three := or_empty_any m
  have four : ⦃⌜True⌝⦄ descriptor.Target.path w.binding.target ⦃⇓? r => ⌜r = pathOf w.binding.target⌝⦄ :=
    partial_iff.mpr fun _ _ e => by cases h : w.binding.target <;> rw [h] at e <;> cases e <;> rfl
  unfold request.writer_names
  reads [one, two, three, four]
  all_goals clear one two three four
  · rename _ = pathOf _ => path
    intro pushed; rw [writeNames, ← path, texts, pushed]; rfl
  · rename some _ = pathOf _ => path
    rename _ = (container w.body.val).getD requests => items
    intro told
    rw [writeNames, ← path, bodyItems, ← items]; exact told.trans (if_pos ‹_›).symm
  · rename some _ = pathOf _ => path
    rename _ = supplied m _ _ => read
    intro pushed
    rw [writeNames, ← path, texts, pushed]
    refine Eq.trans ?_ (if_neg ‹_›).symm
    exact congrArg (fun x => [x]) read

theorem writer_count_any : ⦃⌜True⌝⦄ request.writer_item_count m d w ⦃⇓? r => ⌜r.val = writes m d w⌝⦄ := by
  have one := writer_container_any
  have two := items_to_bind_any m d
  unfold request.writer_item_count
  reads [one, two]
  all_goals clear one two
  · rename _ = (container w.body.val).getD requests => items
    intro told; rw [told, writes, if_pos ‹_›, bodyItems, items]
  · rw [writes, if_neg ‹_›]

end AuthzProof.PlanWrites
