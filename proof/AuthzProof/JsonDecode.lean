module
public import AuthzProof.JsonObject

/-! One task, and the work loop: the JSON decoder returns, and its message is bounded. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonDecode
open Triple JsonText JsonDigits JsonInteger JsonDouble JsonTime JsonParse JsonLookup JsonRows JsonItems JsonObject
open RequestBinaryBound (rowsWeight rowWeight)

variable {s : Site} {d : Nat}

@[spec] theorem clone_bytes_spec (v : alloc.vec.Vec Std.U8) :
    ⦃⌜True⌝⦄ alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃⇓ w => ⌜w = v⌝⦄ :=
  total_iff.mpr fun _ => ⟨v, alloc.slice.Slice.to_vec_eq_self_iff.mpr fun _ _ => rfl, rfl⟩

/-- Every path of a mask becomes one value. -/
@[spec] theorem mask_values_spec (iter : core.slice.iter.Iter (alloc.vec.Vec Std.U8)) (vs : alloc.vec.Vec request.Value) :
    ⦃⌜vs.val.length + iter.remaining.length < 2 ^ 41⌝⦄ request.json.decode_task_loop iter vs
    ⦃⇓ o => ⌜o.val.length = vs.val.length + iter.remaining.length ∧
      ∀ most, (∀ p ∈ iter.remaining, p.val.length ≤ most) → ∀ v ∈ o.val, v ∈ vs.val ∨ Slim most v⌝⦄ := by
  refine total_iff.mpr fun room => total (P := True) ?_ trivial
  have size := size_big
  refine loop_total (body := fun (t : core.slice.iter.Iter (alloc.vec.Vec Std.U8) × alloc.vec.Vec request.Value) =>
      request.json.decode_task_loop.body t.1 t.2)
    (fun t => t.2.val.length + t.1.remaining.length = vs.val.length + iter.remaining.length ∧
      (∀ p ∈ t.1.remaining, p ∈ iter.remaining) ∧
      ∀ most, (∀ p ∈ iter.remaining, p.val.length ≤ most) → ∀ v ∈ t.2.val, v ∈ vs.val ∨ Slim most v)
    (fun t => t.1.remaining.length)
    (fun o => o.val.length = vs.val.length + iter.remaining.length ∧
      ∀ most, (∀ p ∈ iter.remaining, p.val.length ≤ most) → ∀ v ∈ o.val, v ∈ vs.val ∨ Slim most v)
    ?_ (iter, vs) ⟨rfl, fun _ h => h, fun _ _ _ h => .inl h⟩ (Nat.lt_succ_self _)
  rintro ⟨it, out⟩ ⟨count, sub, slim⟩
  dsimp only at count sub slim ⊢
  unfold request.json.decode_task_loop.body
  mvcgen -trivial
  · rename_i next; simp [next.1 (by assumption)] at count; exact ⟨count, slim⟩
  · rename_i got next _ _; have := next.2 _ got; simp [this] at count; omega
  · rename_i p got next w e o pushed
    have eq := next.2 _ got
    subst e
    refine ⟨⟨?_, fun q h => sub q (by rw [eq]; simp [h]), fun most all v h => ?_⟩, by simp [eq]⟩
    · rw [pushed]; simp [eq] at count ⊢; omega
    · rw [pushed] at h; simp at h
      rcases h with h | rfl
      · exact slim most all v h
      · exact .inr (slim_bytes (all _ (sub _ (by simp [eq]))))

/-- The type reference found belongs to the object searched. -/
theorem find_any_type_spec' (doc : json.Document) (entries : Slice Entry)
    (inside : ∀ e ∈ entries.val, e.2.val < doc.nodes.val.length) :
    ⦃⌜True⌝⦄ request.json.find_any_type doc entries
    ⦃⇓ r => ⌜∀ i, r = .Ok i → ∃ e ∈ entries.val, e.2 = i⌝⦄ := by
  unfold request.json.find_any_type request.json.find_any_type_loop
  have size := entries.bound
  refine loop_total (body := fun (t : Option Std.Usize × Std.Usize) =>
      request.json.find_any_type_loop.body doc entries t.1 t.2)
    (fun t => t.2.val ≤ entries.val.length ∧ ∀ i, t.1 = some i → ∃ e ∈ entries.val, e.2 = i)
    (fun t => entries.val.length - t.2.val)
    (fun r => ∀ i, r = .Ok i → ∃ e ∈ entries.val, e.2 = i) ?_ _ ⟨Nat.zero_le _, by simp⟩ ?_
  · rintro ⟨f, i⟩ ⟨le, found⟩
    dsimp only at le found ⊢
    have at_ : ∀ (j : Nat) e, entries.val[j]? = some e → e ∈ entries.val ∧ e.2.val < doc.nodes.val.length :=
      fun j e h => ⟨List.mem_of_getElem? h, inside e (List.mem_of_getElem? h)⟩
    unfold request.json.find_any_type_loop.body
    mvcgen <;> grind
  · simp only [LoopBound.steps]; omega

/-! ## What a task may write -/

theorem one_word {a o : request.Row} {v : alloc.vec.Vec request.Value} {x} (new : Filled a o (1 + 2 * v.val.length) v.val)
    (e : v.val = (alloc.vec.Vec.new request.Value).val ++ [x]) : Filled a o 3 [x] := by
  have e' : v.val = [x] := by rw [e]; simp
  rw [e'] at new; exact new

theorem write_one (good : Site.Good s) {rows : alloc.vec.Vec request.Row} {work : List request.json.Task} {k : Nat}
    {t : request.json.Task} (room : Room s d rows.val work (k + due s t)) (ok : Task.Ok s rows.val.length t)
    {i : Nat} {m : Mut} (h : Borrow rows.val i m) {o x} (new : Filled m.1 o 3 [x]) (slim : Slim s.most x) :
    Room s d (m.2 o).val work k ∧ rows.val.length ≤ (m.2 o).val.length := by
  have := weight_pos good.grounded ok.node
  have r := (room.drop (j := k + 3) (by unfold due; omega)).write h.1 new (by simpa using slim)
  rw [← h.2] at r
  exact ⟨r, by rw [h.2]; simp⟩

theorem write_two (good : Site.Good s) {rows : alloc.vec.Vec request.Row} {work : List request.json.Task} {k : Nat}
    {t : request.json.Task} (room : Room s d rows.val work (k + due s t)) (ok : Task.Ok s rows.val.length t)
    {i j : Nat} {m n : Mut} (h : Borrow rows.val i m) {o x} (new : Filled m.1 o 3 [x])
    (h' : Borrow (m.2 o).val j n) {o' w'} (new' : Filled n.1 o' 3 [.Word w']) (slim : Slim s.most x) :
    Room s d (n.2 o').val work k ∧ rows.val.length ≤ (n.2 o').val.length := by
  have := weight_pos good.grounded ok.node
  have r := (room.drop (j := k + 3 + 3) (by unfold due; omega)).write h.1 new (by simpa using slim)
  rw [← h.2] at r
  have r := Room.write (k := k) (c := 3) r h'.1 new' (by simp; exact slim_word _ _)
  rw [← h'.2] at r
  exact ⟨r, by rw [h'.2]; simp; rw [h.2]; simp⟩

/-- The row of a list or a struct within a dynamic value. -/
@[local spec] theorem container_row_spec (name : Str) (some : Bool) :
    ⦃⌜True⌝⦄ request.json.container_row name some ⦃⇓ o => ⌜∃ w, Filled ⟨alloc.vec.Vec.new _, false⟩ o 3 [.Word w]⌝⦄ := by
  unfold request.json.container_row request.json.push_container_field
  mvcgen
  rename_i pushed _
  exact fun new => ⟨_, one_word new pushed⟩

/-- A dynamic value that holds a list or a struct: a new row, and a field that points at it. -/
theorem write_held (good : Site.Good s) {rows : alloc.vec.Vec request.Row} {work : List request.json.Task} {k : Nat}
    {t : request.json.Task} (room : Room s d rows.val work (k + due s t)) (ok : Task.Ok s rows.val.length t)
    {child : request.Row} (fresh : ∃ w, Filled ⟨alloc.vec.Vec.new _, false⟩ child 3 [.Word w]) {grown : alloc.vec.Vec request.Row}
    (g : grown.val = rows.val ++ [child]) {i : Nat} {m : Mut} (h : Borrow grown.val i m) {o c} (new : Filled m.1 o 3 [.Message c]) :
    Room s d (m.2 o).val work k ∧ rows.val.length ≤ (m.2 o).val.length := by
  obtain ⟨w, fresh⟩ := fresh
  have := weight_pos good.grounded ok.node
  have r := (room.drop (j := k + 3 + 3 + 1) (by unfold due; omega)).row (r := ⟨alloc.vec.Vec.new _, false⟩) rfl
  have r := r.write (c := 3) (i := rows.val.length) (by simp) fresh (by simp; exact slim_word _ _)
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, ← g] at r
  have r := r.write h.1 new (by simp [Slim])
  rw [← h.2] at r
  exact ⟨r, by rw [h.2, List.length_set, g]; simp⟩

theorem Low.held {b : Nat} {l a : List request.Row} {child} (g : a = l ++ [child]) (fresh : ∃ w, Filled ⟨alloc.vec.Vec.new _, false⟩ child 3 [.Word w])
    (low : Low b l) : Low (b + 5) a := by
  subst g
  intro i r at_
  rcases List.mem_append.mp (List.mem_of_getElem? at_) with mem | mem
  · obtain ⟨j, lt, e⟩ := List.getElem_of_mem mem
    exact Nat.lt_add_right 5 (low j r (by rw [List.getElem?_eq_getElem lt, e]))
  · obtain ⟨w, fresh⟩ := fresh
    cases List.mem_singleton.mp mem
    have := fresh.light
    simp [rowWeight] at this ⊢
    omega

theorem write_mask (good : Site.Good s) {rows : alloc.vec.Vec request.Row} {work : List request.json.Task} {k : Nat}
    {t : request.json.Task} (room : Room s d rows.val work (k + due s t)) (ok : Task.Ok s rows.val.length t)
    {text : Str} (read : s.nodes[t.node_idx.val]? = some (.String text))
    {i : Nat} {m : Mut} (h : Borrow rows.val i m) {paths : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    (few : paths.val.length ≤ text.bytes.val.length + 1) (short : ∀ p ∈ paths.val, p.val.length ≤ 2 * text.bytes.val.length)
    {vs : alloc.vec.Vec request.Value} (count : vs.val.length = (alloc.vec.Vec.new request.Value).val.length + paths.val.length)
    (slim : ∀ most, (∀ p ∈ paths.val, p.val.length ≤ most) → ∀ v ∈ vs.val, v ∈ (alloc.vec.Vec.new request.Value).val ∨ Slim most v)
    {o} (new : Filled m.1 o (1 + 2 * vs.val.length) vs.val) :
    Room s d (m.2 o).val work k ∧ rows.val.length ≤ (m.2 o).val.length := by
  have w := weight_eq good.grounded read
  have : own (.String text) = 1 + text.bytes.val.length := rfl
  have fits := ok.fits
  simp at count
  have r := (room.drop (j := k + (1 + 2 * vs.val.length)) (by unfold due; omega)).write h.1 new fun v hv =>
    (slim s.most (fun p hp => by have := short p hp; omega) v hv).elim (by simp) id
  rw [← h.2] at r
  exact ⟨r, by rw [h.2]; simp⟩

theorem Filled.low {b : Nat} {l : List request.Row} {i : Nat} {m : Mut} {o} {v : alloc.vec.Vec request.Value} {x}
    (h : Borrow l i m) (new : Filled m.1 o (1 + 2 * v.val.length) v.val)
    (e : v.val = (alloc.vec.Vec.new request.Value).val ++ [x]) (low : Low b l) : Low (b + 3) (m.2 o).val :=
  low.put h (one_word new e)

theorem members_room (good : Site.Good s) {doc : json.Document} (nodes : doc.nodes.val = s.nodes)
    {rows : List request.Row} {work : List request.json.Task} {k : Nat} {t : request.json.Task}
    (room : Room s d rows work (k + due s t)) (ok : Task.Ok s rows.length t) {entries : alloc.vec.Vec Entry}
    (read : doc.nodes.val[t.node_idx.val]? = some (.Object entries)) :
    Room s d rows work (spend s (entries.deref.val.map (·.2)) + k) := by
  have ⟨_, pay⟩ := object_inside good ⟨ok.node, ok.fits⟩ (nodes ▸ read)
  exact room.drop (by unfold due; simp only [alloc.vec.Vec.deref_eq]; omega)

theorem members_belong (good : Site.Good s) {doc : json.Document} (nodes : doc.nodes.val = s.nodes)
    {x : Std.Usize} (n : Node s x) {entries : alloc.vec.Vec Entry}
    (read : doc.nodes.val[x.val]? = some (.Object entries)) (e : Entry) :
    e ∈ entries.deref.val → Node s e.2 ∧ e.1.bytes.val.length ≤ s.most :=
  (object_inside good n (nodes ▸ read)).1 e

set_option maxHeartbeats 0 in
theorem task_spec (good : Site.Good s) (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method) (doc : json.Document)
    (nodes : doc.nodes.val = s.nodes) (messages : schema.messages.val.length = s.messages)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task) (t : request.json.Task)
    {k : Nat} (room : Room s d rows.val work.val (k + due s t)) (ok : Task.Ok s rows.val.length t) :
    ⦃⌜True⌝⦄ request.json.decode_task schema method doc rows work t
    ⦃⇓ o => ⌜Leaves s d k rows.val.length o⌝⦄ := by
  have size := size_big
  have ⟨few, queued, light⟩ := room.small (Nat.lt_trans good.cap (by decide))
  replace light : Low (2 ^ 39) rows.val := light
  have n : Node s t.node_idx := ⟨ok.node, ok.fits⟩
  have small : ∀ v, doc.nodes.val[t.node_idx.val]? = some v → own v ≤ s.most ∧ own v < 2 ^ 40 := fun v e =>
    (own_le good n (nodes ▸ e)).2
  have at_node : t.node_idx.val < doc.nodes.val.length := nodes ▸ ok.node
  have at_message : t.message_idx.val < schema.messages.val.length := messages ▸ ok.message
  have at_row := ok.row
  have members : ∀ entries : alloc.vec.Vec Entry, doc.nodes.val[t.node_idx.val]? = some (.Object entries) →
      (∀ e ∈ entries.val, e.2.val < doc.nodes.val.length) ∧
      ∀ e ∈ entries.val, ∀ v, doc.nodes.val[e.2.val]? = some v → own v ≤ s.most ∧ own v < 2 ^ 40 := fun entries h =>
    have inside := (object_inside good n (nodes ▸ h)).1
    ⟨fun e he => nodes ▸ (inside e he).1.inside, fun e he v hv => (own_le good (inside e he).1 (nodes ▸ hv)).2⟩
  have strings : ∀ text : Str, own (.String text) = 1 + text.bytes.val.length := fun _ => rfl
  have numbers : ∀ raw, own (.Number raw) = 1 + raw.val.length := fun _ => rfl
  have done := room.drop (j := k) (by omega)
  have fields := fun entries h => object_fields_spec good schema method doc nodes messages rows work t.message_idx t.row_idx
    ok.message entries (k := k) (d := d) h ok.row
  have find := find_any_type_spec' doc
  unfold request.json.decode_task request.json.push_container_field
  mvcgen -trivial [find, fields, - JsonLookup.find_any_type_spec]
  all_goals try grind
  all_goals first
    | (light light)
    | (apply Low.borrowed (by with_reducible assumption)
       case low => exact Filled.low (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) light
       case le => simp)
    | (exact fun _ => ⟨done, Nat.le_refl _⟩)
    | (refine members_room good nodes room ok ?_
       grind)
    | (exact fun e h => members_belong good nodes n (by grind) e h)
    | (refine fun _ => write_two good room ok (by with_reducible assumption) (one_word (by with_reducible assumption) (by with_reducible assumption)) (by with_reducible assumption) (one_word (by with_reducible assumption) (by with_reducible assumption)) ?_
       first | exact slim_word _ _ | (apply slim_bytes; grind))
    | (exact fun _ => write_held good room ok (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)
        (one_word (by with_reducible assumption) (by with_reducible assumption)))
    | (light (Low.held (by with_reducible assumption) (by with_reducible assumption) light))
    | (refine fun _ => write_one good room ok (by with_reducible assumption) (one_word (by with_reducible assumption) (by with_reducible assumption)) ?_
       first | exact slim_word _ _ | (apply slim_bytes; grind))
    | (refine fun _ => write_one good room ok (by with_reducible assumption) (by with_reducible assumption) ?_
       grind [Slim])
    | (intro _
       apply write_mask (text := by assumption) (paths := by assumption) good room ok
       case h => with_reducible assumption
       case new => with_reducible assumption
       case read => rw [← nodes]; grind
       all_goals grind)

/-! ## The decoder -/

/-- The limits for reading `bytes`. -/
def siteOf (schema : descriptor.schema.Schema) (doc : json.Document) (bytes : Slice Std.U8) : Site where
  messages := schema.messages.val.length
  nodes := doc.nodes.val
  most := 4 * bytes.val.length
  cap := 40 * bytes.val.length

theorem siteOf_good {schema doc} {bytes : Slice Std.U8} (short : bytes.val.length ≤ 4194304)
    (bounded : Bounded doc (2 * bytes.val.length)) : Site.Good (siteOf schema doc bytes) where
  grounded := bounded.grounded
  most := by simp only [siteOf]; omega
  cap := by simp only [siteOf]; omega

/-- What every accepted message satisfies, whatever the schema, method and bytes. -/
structure Light (bytes : Slice Std.U8) (m : request.Message) : Prop where
  rows : 0 < m.rows.val.length
  weight : rowsWeight m.rows ≤ 40 * bytes.val.length
  slim : ∀ r ∈ m.rows.val, SlimRow (4 * bytes.val.length) r
  short : bytes.val.length ≤ 4194304

theorem onward {s : Site} {n : Nat} (cap : s.cap = n) {i j : Std.Usize} {rows : alloc.vec.Vec request.Row}
    {work : alloc.vec.Vec request.json.Task} (room : Room s i.val rows.val work.val 0)
    {ans : core.result.Result Unit wire.DecodeError × alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task}
    (leaves : Leaves s (i.val + 1) 0 rows.val.length ans) (ok : ans.1 = .Ok ())
    (next : j.val = i.val + 1) (inside : i.val < work.val.length) (filled : 0 < rows.val.length) :
    (Room s j.val ans.2.1.val ans.2.2.val 0 ∧ 0 < ans.2.1.val.length) ∧ n - j.val < n - i.val := by
  have light := room.light
  have ⟨a, b⟩ := leaves ok
  rw [next]
  exact ⟨⟨a, Nat.lt_of_lt_of_le filled b⟩, by omega⟩

/-! The post-parse argument uses only the parser's document and size guarantees. -/
theorem decode_with_parse_spec (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method)
    (bytes : Slice Std.U8)
    (parse : ⦃⌜True⌝⦄ json.parse bytes false ⦃⇓ r => ⌜∀ doc, r = .Ok doc →
      bytes.val.length ≤ 4194304 ∧ Bounded doc (2 * bytes.val.length)⌝⦄) :
    ⦃⌜True⌝⦄ request.json.decode schema method bytes ⦃⇓ r => ⌜∀ m, r = .Ok m → Light bytes m⌝⦄ := by
  have size := size_big
  have walk : ∀ (doc : json.Document) (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task),
      bytes.val.length ≤ 4194304 → Bounded doc (2 * bytes.val.length) →
      Room (siteOf schema doc bytes) 0 rows.val work.val 0 → 0 < rows.val.length →
      ⦃⌜True⌝⦄ request.json.decode_loop schema method.rpc method.input method.disposition
        method.effect method.requirements method.address method.batch method.item_filter
        method.server_streaming method.writer doc.nodes doc.root rows work ⟨0, by decide⟩
      ⦃⇓ r => ⌜∀ m, r = .Ok m → Light bytes m⌝⦄ := by
    intro doc rows work short bounded room filled
    have good := siteOf_good (schema := schema) short bounded
    have cap : (siteOf schema doc bytes).cap = 40 * bytes.val.length := rfl
    refine loop_total
      (body := fun (t : alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task × Std.Usize) =>
        request.json.decode_loop.body schema method.rpc method.input method.disposition
          method.effect method.requirements method.address method.batch method.item_filter
          method.server_streaming method.writer doc.nodes doc.root t.1 t.2.1 t.2.2)
      (fun t => Room (siteOf schema doc bytes) t.2.2.val t.1.val t.2.1.val 0 ∧ 0 < t.1.val.length)
      (fun t => 40 * bytes.val.length - t.2.2.val) (fun r => ∀ m, r = .Ok m → Light bytes m)
      ?_ _ ⟨room, filled⟩ (by simp only [LoopBound.steps]; omega)
    rintro ⟨rows, work, i⟩ ⟨room, filled⟩
    dsimp only at room filled ⊢
    have few := rows_le rows.val
    have light := room.light
    have step := fun t (h : work.val[i.val]? = some t) => task_spec (d := i.val + 1) (k := 0) good schema
      ⟨method.rpc, method.input, method.disposition, method.effect, method.requirements, method.address, method.batch, method.item_filter, method.server_streaming, method.writer⟩
      ⟨doc.nodes, doc.root⟩ rfl rfl
      rows work t ((room.take h).drop (by omega)) (room.tasks t (List.mem_of_getElem? h))
    unfold request.json.decode_loop.body
    mvcgen -trivial [step]
    all_goals try grind
    · rename_i got ans leaves u go j next
      exact onward cap room leaves (by grind) next (List.getElem?_eq_some_iff.mp got).1 filled
    · intro m h
      cases h
      exact ⟨filled, by show (rows.val.map rowWeight).sum ≤ _; omega, room.slim, short⟩
  have start : ∀ (doc : json.Document) (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
      (r : request.Row) (t : request.json.Task), bytes.val.length ≤ 4194304 → Bounded doc (2 * bytes.val.length) →
      rows.val = (alloc.vec.Vec.new request.Row).val ++ [r] → r.fields = alloc.vec.Vec.new request.Field →
      work.val = (alloc.vec.Vec.new request.json.Task).val ++ [t] → t.node_idx = doc.root → t.row_idx.val = 0 →
      t.message_idx.val < schema.messages.val.length →
      Room (siteOf schema doc bytes) 0 rows.val work.val 0 ∧ 0 < rows.val.length := by
    intro doc rows work r t short bounded er none ew node row msg
    have pos := weight_pos bounded.grounded bounded.root
    have light := bounded.light
    have fields : r.fields.val = [] := by rw [none]; rfl
    have weigh : weight (siteOf schema doc bytes).nodes t.node_idx.val = weight doc.nodes.val doc.root.val := by
      rw [node]; rfl
    have cost : due (siteOf schema doc bytes) t = 20 * weight doc.nodes.val doc.root.val - 12 := by rw [due, weigh]
    have cap : (siteOf schema doc bytes).cap = 40 * bytes.val.length := rfl
    rw [er, ew]
    refine ⟨⟨?_, Nat.zero_le _, fun x h => ?_, fun x h => ?_⟩, by simp⟩
    · simp [rowWeight, fields, cost, cap]; omega
    · simp at h; subst h
      exact ⟨msg, by simp [row], by rw [node]; exact bounded.root, by rw [weigh]; simp only [siteOf]; omega⟩
    · simp at h; subst h
      intro f hf; simp [fields] at hf
  obtain ⟨parsed, run, post⟩ := total parse trivial
  unfold request.json.decode
  rw [run, bind_ok]
  cases parsed with
  | Err error => mvcgen <;> grind
  | Ok doc =>
    have ⟨short, bounded⟩ := post doc rfl
    mvcgen -trivial [walk] <;> grind

/-- The decoder terminates from any successful parse satisfying the document
    bounds. This interface does not require a theorem about raw JSON syntax. -/
theorem decode_document_spec (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method)
    (bytes : Slice Std.U8) (doc : json.Document)
    (parsed : json.parse bytes false = .ok (.Ok doc)) (short : bytes.val.length ≤ 4194304)
    (bounded : Bounded doc (2 * bytes.val.length)) :
    ⦃⌜True⌝⦄ request.json.decode schema method bytes ⦃⇓ r =>
      ⌜∀ m, r = .Ok m → Light bytes m⌝⦄ := by
  apply decode_with_parse_spec
  refine total_iff.mpr fun _ => ⟨.Ok doc, parsed, ?_⟩
  intro doc' eq
  cases eq
  exact ⟨short, bounded⟩

/-- **Termination and bounds.** An accepted message weighs at most forty times
    its input length. Malformed input returns a regular result. -/
theorem decode_spec (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method)
    (bytes : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.json.decode schema method bytes ⦃⇓ r =>
      ⌜∀ m, r = .Ok m → Light bytes m⌝⦄ :=
  decode_with_parse_spec schema method bytes (JsonParse.parse_spec bytes false)

#print axioms decode_document_spec
#print axioms decode_spec

end AuthzProof.JsonDecode
