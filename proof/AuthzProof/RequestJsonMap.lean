module
public import AuthzProof.RequestJsonRows

/-! A map field: each entry row is made, filled, and only then linked to its parent. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.RequestJsonMap
open Triple RequestPaths RequestTree RequestJsonValues RequestJsonRows

attribute [local spec] decode_scalar_spec push_field_spec push_synthetic_spec push_synthetic_text_spec array_items_spec
attribute [local spec] parse_integer_any oneof_clone_any clone_any RequestJsonRows.str_eq_any
  item_limit_any message_field_any message_id_any overflows_any null_present_any resolve_column_any
  classify_any timestamp_any duration_any mask_any find_any_type_any rsplit_any arm_name_any split_any
  parse_any map_error_any

macro "plain" : tactic => `(tactic| first
  | exact plain_word _
  | exact plain_bytes _
  | grind)

theorem entry_row {rows : alloc.vec.Vec request.Row} (once : Once rows.val) {r : request.Row}
    (none : r.fields.val = []) {grown : alloc.vec.Vec request.Row} (g : grown.val = rows.val ++ [r])
    {e : Std.Usize} (new : e = rows.len)
    {m : request.Row × (request.Row → alloc.vec.Vec request.Row)}
    (h : grown.val[e.val]? = some m.1 ∧ ∀ y, (m.2 y).val = grown.val.set e.val y)
    {s : request.Row} {v} (plain : Plain v) (le : ∀ x, inRow s x ≤ inRow m.1 x + refers v x) :
    Once (m.2 s).val ∧ Fresh (m.2 s).val e := by
  subst new
  have ⟨o, f, _⟩ := make_back once none g
  have ⟨o, k⟩ := keep_back o h (s := s) fun x => by have := le x; rw [plain x] at this; exact this
  exact ⟨o, k _ f⟩

theorem scalar_entry {rows : alloc.vec.Vec request.Row} {e : Std.Usize}
    (entry : Once rows.val ∧ Fresh rows.val e) {i j : Nat}
    {m n : request.Row × (request.Row → alloc.vec.Vec request.Row)} {s t : request.Row}
    (h : rows.val[i]? = some m.1 ∧ ∀ y, (m.2 y).val = rows.val.set i y)
    {v} (plain : Plain v) (le : ∀ x, inRow s x ≤ inRow m.1 x + refers v x)
    (k : (m.2 s).val[j]? = some n.1 ∧ ∀ y, (n.2 y).val = (m.2 s).val.set j y)
    (le' : ∀ x, inRow t x ≤ inRow n.1 x + refers (.Message e) x) : Once (n.2 t).val := by
  have ⟨o, f⟩ := keep_back entry.1 h (s := s) fun x => by have := le x; rw [plain x] at this; exact this
  exact (refer_back o (f _ entry.2) k le').1

theorem message_entry {rows : alloc.vec.Vec request.Row} {e : Std.Usize}
    (entry : Once rows.val ∧ Fresh rows.val e) {r : request.Row} (none : r.fields.val = [])
    {grown : alloc.vec.Vec request.Row} (g : grown.val = rows.val ++ [r]) {i j : Nat}
    {m n : request.Row × (request.Row → alloc.vec.Vec request.Row)} {s t : request.Row}
    (h : grown.val[i]? = some m.1 ∧ ∀ y, (m.2 y).val = grown.val.set i y)
    {c : Std.Usize} (new : c = rows.len)
    (le : ∀ x, inRow s x ≤ inRow m.1 x + refers (.Message c) x)
    (k : (m.2 s).val[j]? = some n.1 ∧ ∀ y, (n.2 y).val = (m.2 s).val.set j y)
    (le' : ∀ x, inRow t x ≤ inRow n.1 x + refers (.Message e) x) : Once (n.2 t).val := by
  subst new
  have ⟨o, f, k'⟩ := make_back entry.1 none g
  have ⟨fe, ne⟩ := k' _ entry.2
  have ⟨o, f⟩ := refer_back o f h le
  exact (refer_back o (f _ fe ne) k le').1

macro "entry" : tactic => `(tactic| (
  apply entry_row (by with_reducible assumption)
  case h => with_reducible assumption
  case le => with_reducible assumption
  case g => with_reducible assumption
  case none => rfl
  case new => rfl
  case plain => plain))

set_option maxHeartbeats 0 in
open Aeneas.Bounded.Result (ok) in
open Aeneas.Bounded.ControlFlow (cont done) in
/-- Everything after the key is read: the entry row is made, given its value, and only then linked. -/
theorem entry_tail (schema : descriptor.schema.Schema) (doc : json.Document) (row_idx : Std.Usize)
    (col key_col val_col : descriptor.schema.Column) (rows : alloc.vec.Vec request.Row)
    (work : alloc.vec.Vec request.json.Task) (rest : core.slice.iter.Iter (Str × Std.Usize))
    (node : Std.Usize) (inv : Once rows.val) {key : request.Value} (plain : Plain key) :
    ⦃⌜True⌝⦄ (do
      let entry_row_idx := alloc.vec.Vec.len rows
      let rows1 ← alloc.vec.Vec.push rows ({ fields := (alloc.vec.Vec.new request.Field), unknown := false } : request.Row)
      let (r, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows1 entry_row_idx
      let r1 ← request.json.push_field r key_col key true
      let v_node ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes node
      let (rows2, b1) ←
        match v_node with
        | json.Value.Null => let rows3 := index_mut_back r1
                             ok (rows3, true)
        | json.Value.Bool _ => let rows3 := index_mut_back r1
                               ok (rows3, false)
        | json.Value.Number _ => let rows3 := index_mut_back r1
                                 ok (rows3, false)
        | json.Value.String _ => let rows3 := index_mut_back r1
                                 ok (rows3, false)
        | json.Value.Array _ => let rows3 := index_mut_back r1
                                ok (rows3, false)
        | json.Value.Object _ => let rows3 := index_mut_back r1
                                 ok (rows3, false)
      if b1
      then
        let b2 ← request.json.is_null_present val_col
        if b2
        then
          if val_col.kind = (⟨11, by decide⟩ : Std.U8)
          then
            match val_col.type_name with
            | none => ok (done (core.result.Result.Err wire.DecodeError.UnknownType, rows2, work))
            | some vtn =>
              let r2 ← request.json.message_id schema vtn
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let child_row_idx := alloc.vec.Vec.len rows2
                let rows3 ← alloc.vec.Vec.push rows2 ({ fields := (alloc.vec.Vec.new request.Field), unknown := false } : request.Row)
                let (r3, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows3 entry_row_idx
                let r4 ← request.json.push_field r3 val_col (request.Value.Message child_row_idx) true
                let work1 ← alloc.vec.Vec.push work ({ message_idx := val, row_idx := child_row_idx, node_idx := node } : request.json.Task)
                let rows4 := index_mut_back1 r4
                let (r5, index_mut_back2) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows4 row_idx
                let r6 ← request.json.push_field r5 col (request.Value.Message entry_row_idx) true
                let rows5 := index_mut_back2 r6
                ok (cont (rest, rows5, work1))
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame wire.DecodeError) residual
                ok (done (r3, rows2, work))
          else
            let r2 ← request.json.decode_scalar schema val_col v_node
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (sv, sp) := val
              let (r3, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows2 entry_row_idx
              let r4 ← request.json.push_field r3 val_col sv sp
              let rows3 := index_mut_back1 r4
              let (r5, index_mut_back2) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows3 row_idx
              let r6 ← request.json.push_field r5 col (request.Value.Message entry_row_idx) true
              let rows4 := index_mut_back2 r6
              ok (cont (rest, rows4, work))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame wire.DecodeError) residual
              ok (done (r3, rows2, work))
        else ok (done (core.result.Result.Err wire.DecodeError.Malformed, rows2, work))
      else
        if val_col.kind = (⟨11, by decide⟩ : Std.U8)
        then
          match val_col.type_name with
          | none => ok (done (core.result.Result.Err wire.DecodeError.UnknownType, rows2, work))
          | some vtn =>
            let r2 ← request.json.message_id schema vtn
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let child_row_idx := alloc.vec.Vec.len rows2
              let rows3 ← alloc.vec.Vec.push rows2 ({ fields := (alloc.vec.Vec.new request.Field), unknown := false } : request.Row)
              let (r3, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows3 entry_row_idx
              let r4 ← request.json.push_field r3 val_col (request.Value.Message child_row_idx) true
              let work1 ← alloc.vec.Vec.push work ({ message_idx := val, row_idx := child_row_idx, node_idx := node } : request.json.Task)
              let rows4 := index_mut_back1 r4
              let (r5, index_mut_back2) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows4 row_idx
              let r6 ← request.json.push_field r5 col (request.Value.Message entry_row_idx) true
              let rows5 := index_mut_back2 r6
              ok (cont (rest, rows5, work1))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame wire.DecodeError) residual
              ok (done (r3, rows2, work))
        else
          let r2 ← request.json.decode_scalar schema val_col v_node
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (sv, sp) := val
            let (r3, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows2 entry_row_idx
            let r4 ← request.json.push_field r3 val_col sv sp
            let rows3 := index_mut_back1 r4
            let (r5, index_mut_back2) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows3 row_idx
            let r6 ← request.json.push_field r5 col (request.Value.Message entry_row_idx) true
            let rows4 := index_mut_back2 r6
            ok (cont (rest, rows4, work))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame wire.DecodeError) residual
            ok (done (r3, rows2, work))
      : Aeneas.Bounded.Result (ControlFlow (core.slice.iter.Iter (Str × Std.Usize) ×
          alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task)
        (core.result.Result Unit wire.DecodeError × alloc.vec.Vec request.Row ×
          alloc.vec.Vec request.json.Task)))
    ⦃⇓? f => ⌜match f with | .cont t => Once t.2.1.val | .done o => Keeps o⌝⦄ := by
  returned
  all_goals first
    | with_reducible assumption
    | (apply scalar_entry
       case k => with_reducible assumption
       case le' => with_reducible assumption
       case h => with_reducible assumption
       case le => with_reducible assumption
       case plain => plain
       case entry => entry)
    | (apply message_entry
       case k => with_reducible assumption
       case le' => with_reducible assumption
       case h => with_reducible assumption
       case le => with_reducible assumption
       case g => with_reducible assumption
       case none => rfl
       case new => rfl
       case entry => entry)
    | (apply And.left
       entry)

/-- A step whose answer does not matter. -/
theorem skip {α β : Type} {x : Aeneas.Bounded.Result α} {f : α → Aeneas.Bounded.Result β} {Q : β → Prop}
    (h : ∀ a, ⦃⌜True⌝⦄ f a ⦃⇓? b => ⌜Q b⌝⦄) : ⦃⌜True⌝⦄ (x >>= f) ⦃⇓? b => ⌜Q b⌝⦄ :=
  partial_iff.mpr fun _ b e => by
    cases x with
    | ok a => exact partial_iff.mp (h a) trivial b e
    | _ => cases e

/-- Follow the steps to every place a loop goes on or stops, proving each shared continuation once. -/
syntax "walk" ident ident : tactic
macro_rules
  | `(tactic| walk $stop $tail) => `(tactic| first
    | with_reducible exact $stop _
    | (with_reducible apply_assumption; done)
    | (extract_lets -underBinder entry
       have _ : Std.Usize := entry
       revert entry
       exact $tail _ (by first | exact plain_word _ | exact plain_bytes _))
    | (extract_lets -underBinder join
       have every : ∀ x, ⦃⌜True⌝⦄ join x
           ⦃⇓? f => ⌜match f with | .cont t => Once t.2.1.val | .done o => Keeps o⌝⦄ := by
         intro x
         simp (config := { zeta := false, zetaHave := false }) only [join]
         walk $stop $tail
       clear_value join
       walk $stop $tail)
    | (with_reducible refine skip fun _ => ?_
       walk $stop $tail)
    | (split <;> walk $stop $tail))

set_option maxHeartbeats 0 in
set_option smartUnfolding false in
@[local spec] theorem map_entries_spec (s d) (rows : alloc.vec.Vec request.Row) (w r c i es l)
    (once : Once rows.val) : ⦃⌜True⌝⦄ request.json.decode_map_entries s d rows w r c i es l
    ⦃⇓? o => ⌜Keeps o⌝⦄ := by
  have walk : ∀ iter k v, ⦃⌜True⌝⦄ request.json.decode_map_entries_loop iter s.extension_package s.tags s.core_client s.files s.messages
      s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators d rows w r c k v ⦃⇓? o => ⌜Keeps o⌝⦄ := fun iter k v => loop_partial
    (body := fun (t : core.slice.iter.Iter (Str × Std.Usize) × alloc.vec.Vec request.Row ×
        alloc.vec.Vec request.json.Task) =>
      request.json.decode_map_entries_loop.body s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions
        s.file_names s.symbols s.links s.annotators d r c k v t.1 t.2.1 t.2.2)
    (fun t => Once t.2.1.val) Keeps
    (by
      rintro ⟨iter, rows, w⟩ inv
      dsimp only at inv ⊢
      unfold request.json.decode_map_entries_loop.body
      have stop : ∀ r : core.result.Result Unit wire.DecodeError,
          ⦃⌜True⌝⦄ (Aeneas.Bounded.Result.ok (ControlFlow.done (r, rows, w)) :
            Aeneas.Bounded.Result (ControlFlow (core.slice.iter.Iter (Str × Std.Usize) ×
              alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task)
              (core.result.Result Unit wire.DecodeError × alloc.vec.Vec request.Row ×
                alloc.vec.Vec request.json.Task)))
          ⦃⇓? f => ⌜match f with | .cont t => Once t.2.1.val | .done o => Keeps o⌝⦄ := by
        intro r
        refine partial_iff.mpr fun _ f e => ?_
        obtain rfl := Aeneas.Bounded.Result.ok.inj e
        exact inv
      refine skip fun ⟨o, rest⟩ => ?_
      rcases o with _ | ⟨text, node⟩
      · exact stop _
      have tail := fun key plain => entry_tail s d r c k v rows w rest node inv (key := key) plain
      dsimp (config := { zeta := false, zetaHave := false }) only
      walk stop tail)
    (iter, rows, w) once
  unfold request.json.decode_map_entries
  returned [walk]

end AuthzProof.RequestJsonMap
