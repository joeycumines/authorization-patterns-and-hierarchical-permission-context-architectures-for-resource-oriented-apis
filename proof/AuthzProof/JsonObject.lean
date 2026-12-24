module
public import AuthzProof.JsonMap

/-! Objects: every member is paid for by its own node. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonObject
open Triple JsonText JsonDigits JsonParse JsonLookup JsonRows JsonItems

variable {s : Site} {d : Nat}

/-- A law for every slack is a law whose answer speaks of every slack. -/
theorem each {β : Type} {x : Aeneas.Bounded.Result β} {P : Nat → Prop} {Q : Nat → β → Prop}
    (law : ∀ k, P k → ⦃⌜True⌝⦄ x ⦃⇓ r => ⌜Q k r⌝⦄) :
    ⦃⌜∃ k, P k⌝⦄ x ⦃⇓ r => ⌜∀ k, P k → Q k r⌝⦄ := by
  refine total_iff.mpr fun ⟨k, h⟩ => ?_
  obtain ⟨r, e, _⟩ := total (law k h) trivial
  refine ⟨r, e, fun j h => ?_⟩
  obtain ⟨r', e', q⟩ := total (law j h) trivial
  rw [e] at e'; cases e'; exact q

theorem mem_le {α : Type} {l : List α} {f : α → Nat} {x} (h : x ∈ l) : f x ≤ (l.map f).sum := by
  obtain ⟨a, b, e⟩ := List.append_of_mem h
  simp [e]; omega

theorem spend_eq (l : List Std.Usize) : spend s l = 20 * (l.map fun i => weight s.nodes i.val).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [spend_cons, ih]; simp; omega

/-- A node pays for what it contains, and keeps its own weight. -/
theorem inside_node (good : Site.Good s) {x : Std.Usize} (n : Node s x) {v} (read : s.nodes[x.val]? = some v)
    {l : List Std.Usize} (kids_eq : kids v = l.map (·.val)) :
    (∀ i ∈ l, Node s i) ∧ spend s l + 20 * own v = 20 * weight s.nodes x.val := by
  have w := weight_eq good.grounded read
  rw [kids_eq, List.map_map] at w
  have e : (l.map (weight s.nodes ∘ (·.val))).sum = (l.map fun i => weight s.nodes i.val).sum := rfl
  refine ⟨fun i h => ⟨?_, ?_⟩, by rw [spend_eq]; omega⟩
  · exact Nat.lt_trans (good.grounded _ _ read i.val (by rw [kids_eq]; exact List.mem_map_of_mem h)) n.inside
  · have := mem_le (f := fun i : Std.Usize => weight s.nodes i.val) h
    have := n.fits; omega

theorem array_inside (good : Site.Good s) {x : Std.Usize} (n : Node s x) {items}
    (read : s.nodes[x.val]? = some (.Array items)) :
    (∀ i ∈ items.val, Node s i) ∧ spend s items.val ≤ 20 * weight s.nodes x.val := by
  have ⟨a, b⟩ := inside_node good n read (l := items.val) rfl
  exact ⟨a, by omega⟩

theorem object_inside (good : Site.Good s) {x : Std.Usize} (n : Node s x) {entries : alloc.vec.Vec Entry}
    (read : s.nodes[x.val]? = some (.Object entries)) :
    Entries s entries.val ∧ spend s (entries.val.map (·.2)) + 20 ≤ 20 * weight s.nodes x.val := by
  have ⟨a, b⟩ := inside_node good n read (l := entries.val.map (·.2)) (by simp [kids])
  have own_eq : own (.Object entries) = 1 + (entries.val.map fun m => 1 + m.1.bytes.val.length).sum := rfl
  refine ⟨fun e h => ⟨a _ (List.mem_map_of_mem h), ?_⟩, by omega⟩
  have := mem_le (f := fun m : Entry => 1 + m.1.bytes.val.length) h
  have := n.fits
  omega

/-! ## One member -/

theorem member_value (good : Site.Good s) {doc : json.Document} (nodes : doc.nodes.val = s.nodes)
    {rows : alloc.vec.Vec request.Row} {work : List request.json.Task} {k : Nat} {x}
    (room : Room s d rows.val work (20 * weight s.nodes x.val + k)) (n : Node s x)
    {v} (read : doc.nodes.val[x.val]? = some v) {i : Nat} {m : Mut} (h : Borrow rows.val i m)
    {o y} (new : Filled m.1 o 3 [y]) (slim : Slim (own v) y) :
    Room s d (m.2 o).val work k ∧ rows.val.length ≤ (m.2 o).val.length :=
  value_step good room n (nodes ▸ read) h new slim

/-- One member was read: its node paid, and the rest still can. -/
theorem member {l : List Entry} {r : Option Entry × core.slice.iter.Iter Entry} (next : Given l r) {p}
    (got : r.1 = some p) (inside : Entries s l) {rows rows' : alloc.vec.Vec request.Row}
    {work work' : alloc.vec.Vec request.json.Task} {k low : Nat}
    (room : Room s d rows.val work.val (spend s (l.map (·.2)) + k)) (at_low : low ≤ rows.val.length)
    {n a b : Nat} (counts : a + l.length ≤ n + 1 ∧ b + l.length ≤ n + 1)
    (step : ∀ j, Room s d rows.val work.val (20 * weight s.nodes p.2.val + j) → Node s p.2 →
      Room s d rows'.val work'.val j ∧ rows.val.length ≤ rows'.val.length) :
    ((Room s d rows'.val work'.val (spend s (r.2.remaining.map (·.2)) + k) ∧ low ≤ rows'.val.length ∧
      Entries s r.2.remaining) ∧ a + r.2.remaining.length ≤ n ∧ b + r.2.remaining.length ≤ n) ∧
      r.2.remaining.length < l.length := by
  have e := next.2 p got
  subst e
  rw [List.map_cons, spend_cons, Nat.add_assoc] at room
  have ⟨a, b⟩ := step _ room (inside p List.mem_cons_self).1
  simp only [List.length_cons] at counts ⊢
  exact ⟨⟨⟨a, Nat.le_trans at_low b, fun x h => inside x (List.mem_cons_of_mem _ h)⟩, by omega, by omega⟩, by omega⟩

/-- The slack a member's node may still use, before anything is read. -/
theorem member_room {l : List Entry} {r : Option Entry × core.slice.iter.Iter Entry} (next : Given l r) {p}
    (got : r.1 = some p) (inside : Entries s l) {rows : List request.Row} {work : List request.json.Task} {k : Nat}
    (room : Room s d rows work (spend s (l.map (·.2)) + k)) :
    Room s d rows work (20 * weight s.nodes p.2.val) ∧ Node s p.2 := by
  have e := next.2 p got
  subst e
  rw [List.map_cons, spend_cons] at room
  exact ⟨room.drop (by omega), (inside p List.mem_cons_self).1⟩

abbrev Answer := core.result.Result Unit wire.DecodeError × alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task

theorem array_start (good : Site.Good s) {doc : json.Document} (nodes : doc.nodes.val = s.nodes)
    {rows : List request.Row} {work : List request.json.Task} {x : Std.Usize} {row : Std.Usize}
    (h : Room s d rows work (20 * weight s.nodes x.val) ∧ Node s x) {items : alloc.vec.Vec Std.Usize}
    (read : doc.nodes.val[x.val]? = some (.Array items)) {child : Option Std.Usize}
    (at_row : row.val < rows.length) (known : ∀ c, child = some c → c.val < s.messages) :
    ∃ k, Room s d rows work (spend s items.val + k) ∧ row.val < rows.length ∧
      (∀ c, child = some c → c.val < s.messages) ∧ ∀ i ∈ items.val, Node s i :=
  have ⟨a, b⟩ := array_inside good h.2 (nodes ▸ read)
  ⟨0, h.1.drop (by omega), at_row, known, a⟩

theorem object_start (good : Site.Good s) {doc : json.Document} (nodes : doc.nodes.val = s.nodes)
    {rows : List request.Row} {work : List request.json.Task} {x : Std.Usize} {row : Std.Usize}
    (h : Room s d rows work (20 * weight s.nodes x.val) ∧ Node s x) {items : alloc.vec.Vec Entry}
    (read : doc.nodes.val[x.val]? = some (.Object items)) {child : Std.Usize}
    (at_row : row.val < rows.length) (known : child.val < s.messages) :
    ∃ k, Room s d rows work (spend s (items.val.map (·.2)) + k) ∧ row.val < rows.length ∧
      child.val < s.messages ∧ Entries s items.val :=
  have ⟨a, b⟩ := object_inside good h.2 (nodes ▸ read)
  ⟨0, h.1.drop (by omega), at_row, known, a⟩

theorem array_end (good : Site.Good s) {doc : json.Document} (nodes : doc.nodes.val = s.nodes)
    {rows : alloc.vec.Vec request.Row} {work : alloc.vec.Vec request.json.Task} {x : Std.Usize} {row : Std.Usize}
    {items : alloc.vec.Vec Std.Usize} (read : doc.nodes.val[x.val]? = some (.Array items))
    {child : Option Std.Usize} {o : Answer}
    (post : ∀ k, Room s d rows.val work.val (spend s items.val + k) → row.val < rows.val.length →
      (∀ c, child = some c → c.val < s.messages) → (∀ i ∈ items.val, Node s i) → Leaves s d k rows.val.length o)
    (at_row : row.val < rows.val.length) (known : ∀ c, child = some c → c.val < s.messages)
    (ok : ∃ u, o.1 = .Ok u) (j) (room : Room s d rows.val work.val (20 * weight s.nodes x.val + j)) (n : Node s x) :
    Room s d o.2.1.val o.2.2.val j ∧ rows.val.length ≤ o.2.1.val.length := by
  have ⟨a, b⟩ := array_inside good n (nodes ▸ read)
  obtain ⟨_, ok⟩ := ok
  exact post j (room.drop (by omega)) at_row known a ok

theorem object_end (good : Site.Good s) {doc : json.Document} (nodes : doc.nodes.val = s.nodes)
    {rows : alloc.vec.Vec request.Row} {work : alloc.vec.Vec request.json.Task} {x : Std.Usize} {row : Std.Usize}
    {items : alloc.vec.Vec Entry} (read : doc.nodes.val[x.val]? = some (.Object items))
    {child : Std.Usize} {o : Answer}
    (post : ∀ k, Room s d rows.val work.val (spend s (items.val.map (·.2)) + k) → row.val < rows.val.length →
      child.val < s.messages → Entries s items.val → Leaves s d k rows.val.length o)
    (at_row : row.val < rows.val.length) (known : child.val < s.messages)
    (ok : ∃ u, o.1 = .Ok u) (j) (room : Room s d rows.val work.val (20 * weight s.nodes x.val + j)) (n : Node s x) :
    Room s d o.2.1.val o.2.2.val j ∧ rows.val.length ≤ o.2.1.val.length := by
  have ⟨a, b⟩ := object_inside good n (nodes ▸ read)
  obtain ⟨_, ok⟩ := ok
  exact post j (room.drop (by omega)) at_row known a ok

set_option maxHeartbeats 0 in
theorem object_fields_spec (good : Site.Good s) (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method) (doc : json.Document)
    (nodes : doc.nodes.val = s.nodes) (messages : schema.messages.val.length = s.messages)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task) (message row : Std.Usize)
    (known : message.val < s.messages) (entries : Slice Entry) {k : Nat}
    (room : Room s d rows.val work.val (spend s (entries.val.map (·.2)) + k)) (at_row : row.val < rows.val.length)
    (inside : Entries s entries.val) :
    ⦃⌜True⌝⦄ request.json.decode_object_fields schema method doc rows work message row entries
    ⦃⇓ o => ⌜Leaves s d k rows.val.length o⌝⦄ := by
  have size := size_big
  have bound := entries.bound
  have arrays := fun (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task) (row : Std.Usize) col
      (child : Option Std.Usize) (items : Slice Std.Usize) limit =>
    each (x := request.json.decode_array_items
      ⟨schema.extension_package, schema.tags, schema.core_client, schema.files, schema.messages,
        schema.enums, schema.services, schema.extensions, schema.file_names, schema.symbols, schema.links, schema.annotators⟩ doc rows work row col child items limit)
      (P := fun k => Room s d rows.val work.val (spend s items.val + k) ∧ row.val < rows.val.length ∧
        (∀ c, child = some c → c.val < s.messages) ∧ ∀ i ∈ items.val, Node s i)
      (Q := fun k o => Leaves s d k rows.val.length o)
      fun k ⟨a, b, c, e⟩ => array_items_spec good schema doc nodes messages rows work row col child items limit a b c e
  have objects := fun (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task) (row : Std.Usize) col
      (child : Std.Usize) (items : Slice Entry) limit =>
    each (x := request.json.decode_map_entries
      ⟨schema.extension_package, schema.tags, schema.core_client, schema.files, schema.messages,
        schema.enums, schema.services, schema.extensions, schema.file_names, schema.symbols, schema.links, schema.annotators⟩ doc rows work row col child items limit)
      (P := fun k => Room s d rows.val work.val (spend s (items.val.map (·.2)) + k) ∧ row.val < rows.val.length ∧
        child.val < s.messages ∧ Entries s items.val)
      (Q := fun k o => Leaves s d k rows.val.length o)
      fun k ⟨a, b, c, e⟩ => JsonMap.map_entries_spec good schema doc nodes messages rows work row col child c items limit a b e
  have walk : ∀ msg, ⦃⌜True⌝⦄ request.json.decode_object_fields_loop ⟨entries.val⟩ schema.extension_package schema.tags schema.core_client schema.files schema.messages
      schema.enums schema.services schema.extensions schema.file_names schema.symbols schema.links schema.annotators method doc rows work row msg
      (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Str)
      ⦃⇓ o => ⌜Leaves s d k rows.val.length o⌝⦄ := by
    intro msg
    refine loop_total (body := fun (t : core.slice.iter.Iter Entry × alloc.vec.Vec request.Row ×
        alloc.vec.Vec request.json.Task × alloc.vec.Vec Std.U32 × alloc.vec.Vec Str) =>
      request.json.decode_object_fields_loop.body schema.extension_package schema.tags schema.core_client schema.files schema.messages schema.enums schema.services
        schema.extensions schema.file_names schema.symbols schema.links schema.annotators method doc row msg t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (fun t => (Room s d t.2.1.val t.2.2.1.val (spend s (t.1.remaining.map (·.2)) + k) ∧
        rows.val.length ≤ t.2.1.val.length ∧ Entries s t.1.remaining) ∧
        t.2.2.2.1.val.length + t.1.remaining.length ≤ entries.val.length ∧
        t.2.2.2.2.val.length + t.1.remaining.length ≤ entries.val.length)
      (fun t => t.1.remaining.length) (Leaves s d k rows.val.length) ?_ _
      ⟨⟨room, Nat.le_refl _, inside⟩, by simp, by simp⟩ (Nat.lt_succ_self _)
    rintro ⟨iter, rows', work', numbers, oneofs⟩ ⟨⟨room, low, inside⟩, count, count'⟩
    dsimp only at room low inside count count' ⊢
    have ⟨few, queued, light⟩ := room.small (Nat.lt_trans good.cap (by decide))
    replace light : Low (2 ^ 39) rows'.val := light
    have read : ∀ p ∈ iter.remaining, p.2.val < doc.nodes.val.length := fun p h => nodes ▸ (inside p h).1.inside
    have small : ∀ p ∈ iter.remaining, ∀ v, doc.nodes.val[p.2.val]? = some v → own v < 2 ^ 40 := fun p h v e =>
      (own_le good (inside p h).1 (nodes ▸ e)).2.2
    have at_row' := Nat.lt_of_lt_of_le at_row low
    unfold request.json.decode_object_fields_loop.body
    mvcgen -trivial [arrays, objects]
    all_goals try grind [own_le]
    all_goals first
      | (light light)
      | (exact fun _ => ⟨room.drop (by omega), low⟩)
      | (apply array_start good nodes (member_room (by with_reducible assumption) (by with_reducible assumption) inside room) ?_ at_row' ?_
         all_goals grind)
      | (apply object_start good nodes (member_room (by with_reducible assumption) (by with_reducible assumption) inside room) ?_ at_row' ?_
         all_goals grind)
      | (apply member (by with_reducible assumption) (by with_reducible assumption) inside room low
         case counts => grind
         case step =>
           intro j room n
           first
             | exact ⟨room.drop (by omega), Nat.le_refl _⟩
             | (apply member_value good nodes room n
                case read => with_reducible assumption
                case h => with_reducible assumption
                case new => with_reducible assumption
                case slim => grind)
             | (apply child_step good room n
                case g => with_reducible assumption
                case none => rfl
                case h => with_reducible assumption
                case new => with_reducible assumption
                case w => with_reducible assumption
                case msg => grind
                case row => rfl
                case node_eq => rfl)
             | (refine array_end good nodes ?_ (by with_reducible assumption) at_row' ?_ ?_ j room n
                all_goals grind)
             | (refine object_end good nodes ?_ (by with_reducible assumption) at_row' ?_ ?_ j room n
                all_goals grind))
  unfold request.json.decode_object_fields
  mvcgen -trivial [walk]
  exact messages ▸ known

end AuthzProof.JsonObject
