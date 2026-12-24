module
public import AuthzProof.JsonItems

/-! Map fields: whatever the key's type, an entry is paid for by its value. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonMap
open Triple JsonText JsonDigits JsonParse JsonLookup JsonRows JsonItems

variable {s : Site} {d : Nat}

abbrev Flow := ControlFlow (core.slice.iter.Iter Entry × alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task)
  (core.result.Result Unit wire.DecodeError × alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task)

theorem entry_step {k low old : Nat} {l : List Entry} {e} {rest : core.slice.iter.Iter Entry}
    (inside : Entries s l) (split : l = e :: rest.remaining) (le : low ≤ old) {x : Aeneas.Bounded.Result Flow}
    (h : ⦃⌜True⌝⦄ x ⦃⇓ f => ⌜match f with
      | .cont t => t.1 = rest ∧ Room s d t.2.1.val t.2.2.val (spend s (rest.remaining.map (·.2)) + k) ∧
          old ≤ t.2.1.val.length
      | .done o => Leaves s d (spend s (rest.remaining.map (·.2)) + k) old o⌝⦄) :
    ⦃⌜True⌝⦄ x ⦃⇓ f => ⌜match f with
      | .cont t => (Room s d t.2.1.val t.2.2.val (spend s (t.1.remaining.map (·.2)) + k) ∧
          low ≤ t.2.1.val.length ∧ Entries s t.1.remaining) ∧ t.1.remaining.length < l.length
      | .done o => Leaves s d k low o⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨f, eq, h⟩ := total h trivial
  refine ⟨f, eq, ?_⟩
  cases f with
  | cont t =>
    obtain ⟨rfl, r, l⟩ := h
    exact ⟨⟨r, Nat.le_trans le l, fun x hx => inside x (split ▸ List.mem_cons_of_mem _ hx)⟩, by simp [split]⟩
  | done o => exact fun ok => have ⟨r, l⟩ := h ok; ⟨r.drop (by omega), Nat.le_trans le l⟩

/-- A step that returns and leaves what one entry should. -/
abbrev Kept (s : Site) (d k old : Nat) (rest : core.slice.iter.Iter Entry) (x : Aeneas.Bounded.Result Flow) : Prop :=
  ⦃⌜True⌝⦄ x ⦃⇓ f => ⌜match f with
    | .cont t => t.1 = rest ∧ Room s d t.2.1.val t.2.2.val (spend s (rest.remaining.map (·.2)) + k) ∧
        old ≤ t.2.1.val.length
    | .done o => Leaves s d (spend s (rest.remaining.map (·.2)) + k) old o⌝⦄

set_option hygiene false in
/-- Walk an entry's remaining steps and pay for what they made. -/
macro "settle" : tactic => `(tactic| (
  mvcgen -trivial
  all_goals try grind
  all_goals first
    | (light light)
    | (apply entry_value good room n nodes
       case g => with_reducible assumption
       case none => rfl
       case h => with_reducible assumption
       case new => with_reducible assumption
       case slim => first | exact slim_word _ _ | exact slim_bytes short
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
       case slim => first | exact slim_word _ _ | exact slim_bytes short
       case g' => with_reducible assumption
       case none' => rfl
       case h' => with_reducible assumption
       case new' => with_reducible assumption
       case h'' => with_reducible assumption
       case new'' => with_reducible assumption
       case w => with_reducible assumption
       case msg => grind
       case row => rfl
       case node_eq => rfl)))

/-- Enter the next shared continuation. -/
macro "enter " j:ident : tactic => `(tactic|
  simp (config := { zeta := false, zetaHave := false }) only [$j:ident])

set_option hygiene false in
/-- An integer key: its width and sign are chosen first, and each choice leads to the same steps. -/
macro "number" : tactic => `(tactic| (
  extract_lets -underBinder +onlyGivenNames wide
  have all_wide : ∀ b, Kept s d k rows'.val.length rest (wide b) := by
    intro b
    enter wide
    extract_lets -underBinder +onlyGivenNames width
    have all_width : ∀ w, Kept s d k rows'.val.length rest (width w) := by
      intro w
      enter width
      extract_lets -underBinder +onlyGivenNames sign
      have all_sign : ∀ u, Kept s d k rows'.val.length rest (sign u) := by
        intro u
        enter sign
        settle
      clear_value sign
      split <;> exact all_sign _
    clear_value width
    split <;> exact all_width _
  clear_value wide
  split <;> exact all_wide _))

set_option maxHeartbeats 0 in
set_option smartUnfolding false in
theorem map_entries_spec (good : Site.Good s) (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (doc : json.Document)
    (nodes : doc.nodes.val = s.nodes) (messages : schema.messages.val.length = s.messages)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task) (row : Std.Usize) (col)
    (child : Std.Usize) (known : child.val < s.messages) (entries : Slice Entry) (limit : Std.Usize) {k : Nat}
    (room : Room s d rows.val work.val (spend s (entries.val.map (·.2)) + k)) (at_row : row.val < rows.val.length)
    (inside : Entries s entries.val) :
    ⦃⌜True⌝⦄ request.json.decode_map_entries schema doc rows work row col child entries limit
    ⦃⇓ o => ⌜Leaves s d k rows.val.length o⌝⦄ := by
  have walk : ∀ key val, ⦃⌜True⌝⦄ request.json.decode_map_entries_loop ⟨entries.val⟩ schema.extension_package schema.tags schema.core_client schema.files schema.messages
      schema.enums schema.services schema.extensions schema.file_names schema.symbols schema.links schema.annotators doc rows work row col key val
      ⦃⇓ o => ⌜Leaves s d k rows.val.length o⌝⦄ := by
    intro key val
    refine loop_total (body := fun (t : core.slice.iter.Iter Entry × alloc.vec.Vec request.Row ×
        alloc.vec.Vec request.json.Task) =>
      request.json.decode_map_entries_loop.body schema.extension_package schema.tags schema.core_client schema.files schema.messages schema.enums schema.services
        schema.extensions schema.file_names schema.symbols schema.links schema.annotators doc row col key val t.1 t.2.1 t.2.2)
      (fun t => Room s d t.2.1.val t.2.2.val (spend s (t.1.remaining.map (·.2)) + k) ∧
        rows.val.length ≤ t.2.1.val.length ∧ Entries s t.1.remaining)
      (fun t => t.1.remaining.length) (Leaves s d k rows.val.length) ?_ _ ⟨room, Nat.le_refl _, inside⟩
      (Nat.lt_succ_self _)
    rintro ⟨iter, rows', work'⟩ ⟨room, low, inside⟩
    dsimp only at room low inside ⊢
    unfold request.json.decode_map_entries_loop.body
    obtain ⟨⟨o, rest⟩, eq, fin, next⟩ := total (next_spec iter) trivial
    rw [show ∀ {β} (f : _ → Aeneas.Bounded.Result β), (core.slice.iter.IteratorSliceIter.next iter >>= f) = f (o, rest)
      from fun f => by rw [eq]; rfl]
    dsimp (config := { zeta := false, zetaHave := false }) only at fin next ⊢
    rcases o with _ | ⟨text, node⟩
    · exact total_iff.mpr fun _ => ⟨_, rfl, fun _ => ⟨room.drop (by omega), low⟩⟩
    have e := next _ rfl
    rw [e] at room
    rw [List.map_cons, spend_cons, Nat.add_assoc] at room
    have ⟨n, short⟩ := inside (text, node) (e ▸ List.mem_cons_self)
    dsimp only at n short
    have tiny : text.bytes.val.length < 2 ^ 40 := by have := good.most; omega
    refine entry_step inside e low ?_
    have ⟨few, queued, light⟩ := room.small (Nat.lt_trans good.cap (by decide))
    replace light : Low (2 ^ 39) rows'.val := light
    have at_node : node.val < doc.nodes.val.length := nodes ▸ n.inside
    have at_row' := Nat.lt_of_lt_of_le at_row low
    have small : ∀ v, doc.nodes.val[node.val]? = some v → own v < 2 ^ 40 := fun v h => (own_le good n (nodes ▸ h)).2.2
    dsimp (config := { zeta := false, zetaHave := false }) only
    split
    · settle
    · settle
    · number
    · refine arms (fun _ => arms (fun _ => ?_) fun _ => ?_) fun _ => ?_
      · number
      all_goals
        refine arms (fun _ => arms (fun _ => ?_) fun _ => ?_) fun _ => ?_
        · number
        all_goals settle
  unfold request.json.decode_map_entries
  mvcgen -trivial [walk]
  all_goals grind

end AuthzProof.JsonMap
