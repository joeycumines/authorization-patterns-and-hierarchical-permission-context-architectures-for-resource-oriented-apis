module
public import AuthzProof.JsonRows

/-! Arrays and maps: each item pays for its row, its link and its task. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonItems
open Triple JsonText JsonDigits JsonParse JsonLookup JsonRows
open RequestBinaryBound (rowWeight)

variable {s : Site} {d : Nat}

/-- What one reference to a node of the document must satisfy. -/
structure Node (s : Site) (i : Std.Usize) : Prop where
  inside : i.val < s.nodes.length
  fits : 2 * weight s.nodes i.val ≤ s.most

/-- The site of a document: its nodes refer backwards and the limits are modest. -/
structure Site.Good (s : Site) : Prop where
  grounded : Grounded s.nodes
  most : s.most < 2 ^ 38
  cap : s.cap < 2 ^ 38

theorem own_le (good : Site.Good s) {i : Std.Usize} (n : Node s i) {v} (h : s.nodes[i.val]? = some v) :
    1 ≤ weight s.nodes i.val ∧ own v ≤ s.most ∧ own v < 2 ^ 40 := by
  have := weight_eq good.grounded h
  have := n.fits; have := good.most
  have := weight_pos good.grounded n.inside
  omega

/-- The step that makes a child row, links it to its parent and queues its task. -/
theorem child_step (good : Site.Good s) {rows grown : alloc.vec.Vec request.Row} {work more : alloc.vec.Vec request.json.Task}
    {k : Nat} {node : Std.Usize} (room : Room s d rows.val work.val (20 * weight s.nodes node.val + k))
    (n : Node s node) {r : request.Row} (none : r.fields.val = []) (g : grown.val = rows.val ++ [r])
    {i : Nat} {m : request.Row × (request.Row → alloc.vec.Vec request.Row)}
    (h : grown.val[i]? = some m.1 ∧ ∀ y, (m.2 y).val = grown.val.set i y)
    {o : request.Row} {c : Std.Usize} (new : Filled m.1 o 3 [.Message c])
    {t : request.json.Task} (w : more.val = work.val ++ [t])
    (msg : t.message_idx.val < s.messages) (row : t.row_idx = rows.len) (node_eq : t.node_idx = node) :
    Room s d (m.2 o).val more.val k ∧ rows.val.length ≤ (m.2 o).val.length := by
  have pos := weight_pos good.grounded n.inside
  have due_eq : due s t = 20 * weight s.nodes node.val - 12 := by rw [due, node_eq]
  have r1 := (room.drop (j := k + 1 + due s t + 3 + 1) (by omega)).row none
  rw [← g] at r1
  have r2 := r1.write h.1 new (by simp; exact slim_message _ _)
  rw [← h.2] at r2
  have len : (m.2 o).val.length = rows.val.length + 1 := by rw [h.2, g]; simp
  refine ⟨?_, by omega⟩
  rw [w]
  refine r2.assign ⟨msg, ?_, node_eq ▸ n.inside, node_eq ▸ n.fits⟩
  rw [len, row]; simp

/-- The step that writes one scalar. -/
theorem value_step (good : Site.Good s) {rows : alloc.vec.Vec request.Row} {work : List request.json.Task}
    {k : Nat} {node : Std.Usize} (room : Room s d rows.val work (20 * weight s.nodes node.val + k))
    (n : Node s node) {v : json.Value} (at_ : s.nodes[node.val]? = some v)
    {i : Nat} {m : request.Row × (request.Row → alloc.vec.Vec request.Row)}
    (h : rows.val[i]? = some m.1 ∧ ∀ y, (m.2 y).val = rows.val.set i y)
    {o : request.Row} {x : request.Value} (new : Filled m.1 o 3 [x]) (slim : Slim (own v) x) :
    Room s d (m.2 o).val work k ∧ rows.val.length ≤ (m.2 o).val.length := by
  have ⟨pos, le, _⟩ := own_le good n at_
  have r := (room.drop (j := k + 3) (by omega)).write h.1 new (by simp; exact slim.mono le)
  rw [← h.2] at r
  exact ⟨r, by rw [h.2]; simp⟩

/-- What the items still to read may spend. -/
def spend (s : Site) (items : List Std.Usize) : Nat := (items.map fun i => 20 * weight s.nodes i.val).sum

@[grind =] theorem spend_cons (i items) : spend s (i :: items) = 20 * weight s.nodes i.val + spend s items := by
  simp [spend]
@[grind =] theorem spend_nil : spend s [] = 0 := rfl

/-- What an accepted step over rows and tasks leaves. -/
def Leaves (s : Site) (d k : Nat) (low : Nat) (o : core.result.Result Unit wire.DecodeError ×
    alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task) : Prop :=
  o.1 = .Ok () → Room s d o.2.1.val o.2.2.val k ∧ low ≤ o.2.1.val.length

@[grind ←] theorem Leaves.err {k low e r w} : Leaves s d k low (.Err e, r, w) := fun h => by cases h

abbrev Mut := request.Row × (request.Row → alloc.vec.Vec request.Row)

/-- `m` borrows row `i` of `l`. -/
abbrev Borrow (l : List request.Row) (i : Nat) (m : Mut) : Prop :=
  l[i]? = some m.1 ∧ ∀ y, (m.2 y).val = l.set i y

/-- The item an iterator just gave. -/
abbrev Given {α : Type} (l : List α) (o : Option α × core.slice.iter.Iter α) : Prop :=
  (o.1 = none → l = []) ∧ ∀ x, o.1 = some x → l = x :: o.2.remaining

theorem array_value (good : Site.Good s) {doc : json.Document} (nodes : doc.nodes.val = s.nodes)
    {rows : alloc.vec.Vec request.Row} {work : alloc.vec.Vec request.json.Task} {l} {k low : Nat}
    (room : Room s d rows.val work.val (spend s l + k)) (at_low : low ≤ rows.val.length)
    (inside : ∀ i ∈ l, Node s i) {r : Option Std.Usize × core.slice.iter.Iter Std.Usize} (next : Given l r)
    {x} (got : r.1 = some x) {v} (read : doc.nodes.val[x.val]? = some v) {i m} (h : Borrow rows.val i m)
    {o y} (new : Filled m.1 o 3 [y]) (slim : Slim (own v) y) :
    (Room s d (m.2 o).val work.val (spend s r.2.remaining + k) ∧ low ≤ (m.2 o).val.length ∧ True ∧
      ∀ i ∈ r.2.remaining, Node s i) ∧ r.2.remaining.length < l.length := by
  have e := next.2 x got
  subst e
  rw [spend_cons, Nat.add_assoc] at room
  have ⟨a, b⟩ := value_step good room (inside x (by simp)) (nodes ▸ read) h new slim
  exact ⟨⟨a, Nat.le_trans at_low b, trivial, fun i h => inside i (by simp [h])⟩, by simp⟩

theorem array_child (good : Site.Good s)
    {rows grown : alloc.vec.Vec request.Row} {work more : alloc.vec.Vec request.json.Task} {l} {k low : Nat}
    (room : Room s d rows.val work.val (spend s l + k)) (at_low : low ≤ rows.val.length)
    (inside : ∀ i ∈ l, Node s i) {r : Option Std.Usize × core.slice.iter.Iter Std.Usize} (next : Given l r)
    {x} (got : r.1 = some x) {e} (g : grown.val = rows.val ++ [e]) (none : e.fields.val = [])
    {i m} (h : Borrow grown.val i m) {o c} (new : Filled m.1 o 3 [.Message c]) {t}
    (w : more.val = work.val ++ [t]) (msg : t.message_idx.val < s.messages) (row : t.row_idx = rows.len)
    (node : t.node_idx = x) :
    (Room s d (m.2 o).val more.val (spend s r.2.remaining + k) ∧ low ≤ (m.2 o).val.length ∧ True ∧
      ∀ i ∈ r.2.remaining, Node s i) ∧ r.2.remaining.length < l.length := by
  have e := next.2 x got
  subst e
  rw [spend_cons, Nat.add_assoc] at room
  have ⟨a, b⟩ := child_step good room (inside x (by simp)) none g h new w msg row node
  exact ⟨⟨a, Nat.le_trans at_low b, trivial, fun i h => inside i (by simp [h])⟩, by simp⟩

/-! ## Light rows -/

def Low (b : Nat) (l : List request.Row) : Prop := ∀ (i : Nat) r, l[i]? = some r → rowWeight r < b

theorem Low.push {b l a e} (g : a = l ++ [e]) (none : e.fields.val = []) (low : Low b l) : Low (b + 3) a := by
  intro i r h
  subst g
  rw [List.getElem?_append] at h
  split at h
  · have := low i r h; omega
  · have := List.mem_of_getElem? h
    simp at this; subst this; simp [rowWeight, none]

theorem Low.put {b l i o vs} {m : Mut} (h : Borrow l i m) (new : Filled m.1 o 3 vs) (low : Low b l) :
    Low (b + 3) (m.2 o).val := by
  intro j r at_
  rw [h.2] at at_
  have := new.light; have := low i _ h.1
  rcases List.mem_or_eq_of_mem_set (List.mem_of_getElem? at_) with hx | rfl
  · obtain ⟨n, lt, e⟩ := List.getElem_of_mem hx
    have := low n r (by rw [List.getElem?_eq_getElem lt, e]); omega
  · omega

theorem Low.borrowed {b n l i} {m : Mut} (h : Borrow l i m) (low : Low b l) (le : b ≤ n) : rowWeight m.1 < n :=
  Nat.lt_of_lt_of_le (low i _ h.1) le

/-- A borrowed row is light: follow the writes back to rows known to be light. -/
macro "light " known:term : tactic => `(tactic| (
  apply Low.borrowed (by with_reducible assumption)
  case low =>
    repeat first
      | with_reducible exact $known
      | (apply Low.put (by with_reducible assumption) (by with_reducible assumption))
      | (apply Low.push (by with_reducible assumption) rfl)
  case le => simp))

set_option maxHeartbeats 4000000 in
theorem array_items_spec (good : Site.Good s) (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (doc : json.Document)
    (nodes : doc.nodes.val = s.nodes) (_messages : schema.messages.val.length = s.messages)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task) (row : Std.Usize) (col)
    (child : Option Std.Usize) (items : Slice Std.Usize) (limit : Std.Usize) {k : Nat}
    (room : Room s d rows.val work.val (spend s items.val + k)) (at_row : row.val < rows.val.length)
    (known : ∀ c, child = some c → c.val < s.messages) (inside : ∀ i ∈ items.val, Node s i) :
    ⦃⌜True⌝⦄ request.json.decode_array_items schema doc rows work row col child items limit
    ⦃⇓ o => ⌜Leaves s d k rows.val.length o⌝⦄ := by
  have size := size_big
  unfold request.json.decode_array_items request.json.decode_array_items_loop
  mvcgen -trivial
  · grind
  refine (loop_total (body := fun (t : core.slice.iter.Iter Std.Usize × alloc.vec.Vec request.Row ×
        alloc.vec.Vec request.json.Task × Option Std.Usize) =>
      request.json.decode_array_items_loop.body schema doc row col t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun t => Room s d t.2.1.val t.2.2.1.val (spend s t.1.remaining + k) ∧
      rows.val.length ≤ t.2.1.val.length ∧ t.2.2.2 = child ∧ ∀ i ∈ t.1.remaining, Node s i)
    (fun t => t.1.remaining.length) (Leaves s d k rows.val.length) ?_ _ ⟨room, Nat.le_refl _, rfl, inside⟩
    (Nat.lt_succ_self _)) trivial
  rintro ⟨iter, rows', work', child'⟩ ⟨room, low, rfl, inside⟩
  dsimp only at room low inside known ⊢
  have ⟨few, queued, light⟩ := room.small (Nat.lt_trans good.cap (by decide))
  have read : ∀ i ∈ iter.remaining, i.val < doc.nodes.val.length := fun i h => nodes ▸ (inside i h).inside
  unfold request.json.decode_array_items_loop.body
  mvcgen -trivial
  all_goals try grind [own_le]
  all_goals first
    | (exact fun _ => ⟨room.drop (by omega), low⟩)
    | (apply array_value good nodes room low inside
       case next => with_reducible assumption
       case got => with_reducible assumption
       case read => with_reducible assumption
       case h => with_reducible assumption
       case new => with_reducible assumption
       case slim => grind)
    | (apply array_child good room low inside
       case next => with_reducible assumption
       case got => with_reducible assumption
       case g => with_reducible assumption
       case none => rfl
       case h => with_reducible assumption
       case new => with_reducible assumption
       case w => with_reducible assumption
       case msg => first | exact known _ rfl | exact known _ (by assumption)
       case row => rfl
       case node => rfl)

/-- The entry row, holding its key. -/
theorem entry_row {rows grown : alloc.vec.Vec request.Row} {work : List request.json.Task} {k : Nat}
    (room : Room s d rows.val work (k + 4)) {r : request.Row} (none : r.fields.val = [])
    (g : grown.val = rows.val ++ [r]) {i} {m : Mut} (h : Borrow grown.val i m) {o key}
    (new : Filled m.1 o 3 [key]) (slim : Slim s.most key) :
    Room s d (m.2 o).val work k ∧ (m.2 o).val.length = rows.val.length + 1 := by
  have r1 := (room : Room s d rows.val work (k + 3 + 1)).row none
  rw [← g] at r1
  have r2 := r1.write h.1 new (by simpa using slim)
  rw [← h.2] at r2
  exact ⟨r2, by rw [h.2, g]; simp⟩

theorem entry_message (good : Site.Good s) {rows grown grown2 : alloc.vec.Vec request.Row}
    {work more : alloc.vec.Vec request.json.Task} {k : Nat} {node : Std.Usize}
    (room : Room s d rows.val work.val (20 * weight s.nodes node.val + k)) (n : Node s node)
    {r r' : request.Row} (g : grown.val = rows.val ++ [r]) (none : r.fields.val = [])
    {i i' i''} {m m' m'' : Mut} (h : Borrow grown.val i m) {o key} (new : Filled m.1 o 3 [key])
    (slim : Slim s.most key) (g' : grown2.val = (m.2 o).val ++ [r']) (none' : r'.fields.val = [])
    (h' : Borrow grown2.val i' m') {o' c} (new' : Filled m'.1 o' 3 [.Message c])
    (h'' : Borrow (m'.2 o').val i'' m'') {o'' e} (new'' : Filled m''.1 o'' 3 [.Message e])
    {t} (w : more.val = work.val ++ [t]) (msg : t.message_idx.val < s.messages)
    (row : t.row_idx = alloc.vec.Vec.len (m.2 o)) (node_eq : t.node_idx = node) :
    True ∧ Room s d (m''.2 o'').val more.val k ∧ rows.val.length ≤ (m''.2 o'').val.length := by
  have pos := weight_pos good.grounded n.inside
  have due_eq : due s t = 20 * weight s.nodes node.val - 12 := by rw [due, node_eq]
  have ⟨r1, l1⟩ := entry_row (k := k + 1 + due s t + 3 + 3 + 1) (room.drop (by omega)) none g h new slim
  have r2 := r1.row none'
  rw [← g'] at r2
  have r3 := Room.write (k := k + 1 + due s t + 3) (c := 3) r2 h'.1 new' (by simp; exact slim_message _ _)
  rw [← h'.2] at r3
  have r4 := r3.write h''.1 new'' (by simp; exact slim_message _ _)
  rw [← h''.2] at r4
  have len : (m''.2 o'').val.length = rows.val.length + 2 := by rw [h''.2]; simp; rw [h'.2, g']; simp [l1]
  refine ⟨trivial, ?_, by omega⟩
  rw [w]
  refine r4.assign ⟨msg, ?_, node_eq ▸ n.inside, node_eq ▸ n.fits⟩
  rw [len, row]; simp [l1]

theorem entry_value (good : Site.Good s) {rows grown : alloc.vec.Vec request.Row}
    {work : alloc.vec.Vec request.json.Task} {k : Nat} {node : Std.Usize}
    (room : Room s d rows.val work.val (20 * weight s.nodes node.val + k)) (n : Node s node)
    {doc : json.Document} (nodes : doc.nodes.val = s.nodes)
    {r : request.Row} (g : grown.val = rows.val ++ [r]) (none : r.fields.val = [])
    {i i' i''} {m m' m'' : Mut} (h : Borrow grown.val i m) {o key} (new : Filled m.1 o 3 [key])
    (slim : Slim s.most key) {v} (read : doc.nodes.val[node.val]? = some v)
    (h' : Borrow (m.2 o).val i' m') {o' y} (new' : Filled m'.1 o' 3 [y]) (slim' : Slim (own v) y)
    (h'' : Borrow (m'.2 o').val i'' m'') {o'' e} (new'' : Filled m''.1 o'' 3 [.Message e]) :
    True ∧ Room s d (m''.2 o'').val work.val k ∧ rows.val.length ≤ (m''.2 o'').val.length := by
  have ⟨pos, le, _⟩ := own_le good n (nodes ▸ read)
  have ⟨r1, l1⟩ := entry_row (k := k + 3 + 3) (room.drop (by omega)) none g h new slim
  have r3 := Room.write (k := k + 3) (c := 3) r1 h'.1 new' (by simp; exact slim'.mono le)
  rw [← h'.2] at r3
  have r4 := r3.write h''.1 new'' (by simp; exact slim_message _ _)
  rw [← h''.2] at r4
  exact ⟨trivial, r4, by rw [h''.2]; simp; rw [h'.2]; simp [l1]⟩

set_option maxHeartbeats 0 in
open Aeneas.Bounded.Result (ok) in
open Aeneas.Bounded.ControlFlow (cont done) in
/-- Everything after the key is read. -/
theorem entry_tail (good : Site.Good s) (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (doc : json.Document)
    (nodes : doc.nodes.val = s.nodes) (messages : schema.messages.val.length = s.messages) (row_idx : Std.Usize)
    (col key_col val_col : descriptor.schema.Column) (rows : alloc.vec.Vec request.Row)
    (work : alloc.vec.Vec request.json.Task) (rest : core.slice.iter.Iter (Str × Std.Usize))
    (node : Std.Usize) {k : Nat} (room : Room s d rows.val work.val (20 * weight s.nodes node.val + k))
    (n : Node s node) (at_row : row_idx.val < rows.val.length) {key : request.Value} (slim : Slim s.most key) :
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
    ⦃⇓ f => ⌜match f with
      | .cont t => t.1 = rest ∧ Room s d t.2.1.val t.2.2.val k ∧ rows.val.length ≤ t.2.1.val.length
      | .done o => Leaves s d k rows.val.length o⌝⦄ := by
  have size := size_big
  have ⟨few, queued, light⟩ := room.small (Nat.lt_trans good.cap (by decide))
  replace light : Low (2 ^ 39) rows.val := light
  have at_node : node.val < doc.nodes.val.length := nodes ▸ n.inside
  mvcgen -trivial
  all_goals try grind [own_le]
  all_goals first
    | (exact nodes ▸ n.inside)
    | (light light)
    | (apply entry_value good room n nodes
       case g => with_reducible assumption
       case none => rfl
       case h => with_reducible assumption
       case new => with_reducible assumption
       case slim => exact slim
       case read => with_reducible assumption
       case h' => with_reducible assumption
       case new' => with_reducible assumption
       case slim' => grind
       case h'' => with_reducible assumption
       case new'' => with_reducible assumption)
    | (apply entry_message good room n
       case g => with_reducible assumption
       case none => rfl
       case h => with_reducible assumption
       case new => with_reducible assumption
       case slim => exact slim
       case g' => with_reducible assumption
       case none' => rfl
       case h' => with_reducible assumption
       case new' => with_reducible assumption
       case h'' => with_reducible assumption
       case new'' => with_reducible assumption
       case w => with_reducible assumption
       case msg => grind
       case row => rfl
       case node_eq => rfl)

abbrev Entry := Str × Std.Usize

/-- What every entry of an object must satisfy. -/
def Entries (s : Site) (l : List Entry) : Prop := ∀ e ∈ l, Node s e.2 ∧ e.1.bytes.val.length ≤ s.most

end AuthzProof.JsonItems
