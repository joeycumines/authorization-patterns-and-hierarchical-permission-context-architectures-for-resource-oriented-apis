module
public import AuthzProof.GatewayTree
public import AuthzProof.RequestJsonParserComplete

/-! One value from a path or a query goes to one member of the document. The
    laws here find the member or add it, and say what the text is in ProtoJSON
    for the type of the field. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple

/-! ## A member by its field -/

/-- A member stands for a field by the declared name or the JSON name. -/
def Names (c : Column) (k : Str) : Prop := k = c.name ∨ k = c.json_name

/-- The member for a field: the value that is there, or a new member at the
    end. Two members for one field are refused. -/
inductive Slot (c : Column) (ms : List Named_) : Option Tree → Frame → Prop
  | new : (∀ m ∈ ms, ¬ Names c m.1) → Slot c ms none ⟨ms, c.json_name, []⟩
  | old {pre k t post} : ms = pre ++ (k, t) :: post → Names c k → (∀ m ∈ pre ++ post, ¬ Names c m.1) → Slot c ms (some t) ⟨pre, k, post⟩

theorem cut_unique {α : Type} {P : α → Prop} : ∀ {a b x y : List α} {u v : α}, a ++ u :: b = x ++ v :: y → P u → P v → (∀ m ∈ a, ¬ P m) → (∀ m ∈ x, ¬ P m) → a = x ∧ u = v ∧ b = y
  | [], _, [], _, _, _, e, _, _, _, _ => by cases e; exact ⟨rfl, rfl, rfl⟩
  | [], _, z :: x, _, _, _, e, p, _, _, n => by cases e; exact (n _ (by simp) p).elim
  | z :: a, _, [], _, _, _, e, _, q, m, _ => by cases e; exact (m _ (by simp) q).elim
  | z :: a, _, w :: x, _, _, _, e, p, q, m, n => by
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, rfl, rfl⟩ := cut_unique e p q (fun k h => m k (by simp [h])) (fun k h => n k (by simp [h]))
    exact ⟨rfl, rfl, rfl⟩

theorem Slot.unique {c ms o o' f f'} (h : Slot c ms o f) (k : Slot c ms o' f') : o = o' ∧ f = f' := by
  cases h with
  | new no =>
    cases k with
    | new => exact ⟨rfl, rfl⟩
    | @old p k t q e n => subst e; exact (no (k, t) (by simp) n).elim
  | @old p k₁ t q e n m =>
    cases k with
    | new no => subst e; exact (no (k₁, t) (by simp) n).elim
    | old e' n' m' =>
      obtain ⟨rfl, a, rfl⟩ := cut_unique (P := fun m : Named_ => Names c m.1) (e.symm.trans e') n n' (fun x h => m x (by simp [h])) (fun x h => m' x (by simp [h]))
      cases a; exact ⟨rfl, rfl⟩

theorem Slot.members {c ms t f} (h : Slot c ms (some t) f) : f.members t = ms := by cases h with | old e => exact e.symm

/-- What a lookup in the members of a node returns. -/
def Look (c : Column) (xs : List (Str × Std.Usize)) (seen : Option Std.Usize) (r : core.result.Result (Option Std.Usize) GatewayError) : Prop :=
  (r = .Ok seen ∧ ∀ m ∈ xs, ¬ Names c m.1) ∨
  (seen = none ∧ ∃ pre k x post, xs = pre ++ (k, x) :: post ∧ Names c k ∧ (∀ m ∈ pre ++ post, ¬ Names c m.1) ∧ r = .Ok (some x)) ∨
  ((∃ e, r = .Err e) ∧ ((∃ x, seen = some x) ∧ (∃ m ∈ xs, Names c m.1) ∨ ∃ pre a mid b post, xs = pre ++ a :: (mid ++ b :: post) ∧ Names c a.1 ∧ Names c b.1))

private theorem look_run (c : Column) : ∀ (xs : List (Str × Std.Usize)) (seen : Option Std.Usize) (fuel : Nat), xs.length < fuel →
    ∃ r, iterate (fun s : core.slice.iter.Iter (Str × Std.Usize) × Option Std.Usize => lookup_field_loop.body c s.1 s.2) fuel (⟨xs⟩, seen) = .ok r ∧ Look c xs seen r := by
  intro xs
  induction xs with
  | nil =>
    intro seen fuel budget
    match fuel, budget with
    | n + 1, _ => exact ⟨_, iterate_done (y := .Ok seen) (by simp only [lookup_field_loop.body, core.slice.iter.IteratorSliceIter.next_nil, bind_ok]), .inl ⟨rfl, by simp⟩⟩
  | cons m xs ih =>
    intro seen fuel budget
    simp only [List.length_cons] at budget
    match fuel, budget with
    | n + 1, budget =>
    obtain ⟨k, x⟩ := m
    have eq_ : ∀ a b : Str, alloc.string.String.eq a b = .ok (decide (a = b)) := fun a b => textEquality a b
    by_cases hit : Names c k
    · cases seen with
      | some y =>
        refine ⟨_, iterate_done (y := .Err .ConflictingField) ?_, .inr (.inr ⟨⟨_, rfl⟩, .inl ⟨⟨_, rfl⟩, (k, x), by simp, hit⟩⟩)⟩
        rcases hit with h | h
        · simp only [lookup_field_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, eq_, decide_eq_true h, ite_true, core.option.Option.is_some, Option.isSome_some]
        · by_cases h' : k = c.name
          · simp only [lookup_field_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, eq_, decide_eq_true h', ite_true, core.option.Option.is_some, Option.isSome_some]
          · simp only [lookup_field_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, eq_, decide_eq_false h', decide_eq_true h, Bool.false_eq_true, ite_false, ite_true, core.option.Option.is_some, Option.isSome_some]
      | none =>
        have step : lookup_field_loop.body c ⟨(k, x) :: xs⟩ none = .ok (.cont (⟨xs⟩, some x)) := by
          rcases hit with h | h
          · simp only [lookup_field_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, eq_, decide_eq_true h, ite_true, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
          · by_cases h' : k = c.name
            · simp only [lookup_field_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, eq_, decide_eq_true h', ite_true, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
            · simp only [lookup_field_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, eq_, decide_eq_false h', decide_eq_true h, Bool.false_eq_true, ite_false, ite_true, core.option.Option.is_some, Option.isSome_none]
        rw [iterate_step step]
        obtain ⟨r, run, l⟩ := ih (some x) n (by omega)
        refine ⟨r, run, ?_⟩
        rcases l with ⟨e, no⟩ | ⟨e, _⟩ | ⟨e, ⟨_, m, i, h⟩ | ⟨pre, a, mid, b, post, rfl, h₁, h₂⟩⟩
        · exact .inr (.inl ⟨rfl, [], k, x, xs, rfl, hit, by simpa using no, e⟩)
        · cases e
        · obtain ⟨p, q, rfl⟩ := List.append_of_mem i
          exact .inr (.inr ⟨e, .inr ⟨[], (k, x), p, m, q, rfl, hit, h⟩⟩)
        · exact .inr (.inr ⟨e, .inr ⟨(k, x) :: pre, a, mid, b, post, rfl, h₁, h₂⟩⟩)
    · have a : k ≠ c.name := fun h => hit (.inl h)
      have b : k ≠ c.json_name := fun h => hit (.inr h)
      rw [iterate_step (x' := (⟨xs⟩, seen)) (by
        simp only [lookup_field_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, eq_, decide_eq_false a, decide_eq_false b, Bool.false_eq_true, ite_false])]
      obtain ⟨r, run, l⟩ := ih seen n (by omega)
      refine ⟨r, run, ?_⟩
      rcases l with ⟨e, no⟩ | ⟨e, pre, k', x', post, rfl, h, no, e'⟩ | ⟨e, ⟨s, m, i, h⟩ | ⟨pre, a, mid, b, post, rfl, h₁, h₂⟩⟩
      · exact .inl ⟨e, fun m i => (List.mem_cons.mp i).elim (fun e => e ▸ hit) (no m)⟩
      · exact .inr (.inl ⟨e, (k, x) :: pre, k', x', post, rfl, h, fun m i => (List.mem_cons.mp i).elim (fun e => e ▸ hit) (no m), e'⟩)
      · exact .inr (.inr ⟨e, .inl ⟨s, m, by simp [i], h⟩⟩)
      · exact .inr (.inr ⟨e, .inr ⟨(k, x) :: pre, a, mid, b, post, rfl, h₁, h₂⟩⟩)

theorem lookup_look (c : Column) (xs : Slice (Str × Std.Usize)) : ∃ r, lookup_field xs c = .ok r ∧ Look c xs.val none r :=
  look_run c xs.val none _ (Nat.lt_succ_self _)

/-! ## Changing a document -/

/-- `doc'` has the root of `doc`, keeps its places, and has at most `k` more
    nodes. -/
structure After (doc doc' : json.Document) (k : Nat) : Prop where
  root : doc'.root = doc.root
  grows : Grows doc.nodes.val doc'.nodes.val
  size : doc'.nodes.val.length ≤ doc.nodes.val.length + k

theorem After.refl (doc) : After doc doc 0 := ⟨rfl, .refl _, Nat.le_refl _⟩
theorem After.trans {a b c j k} (h : After a b j) (g : After b c k) : After a c (j + k) :=
  ⟨g.root.trans h.root, h.grows.trans g.grows, by have := h.size; have := g.size; omega⟩
theorem After.more {a b j k} (h : After a b j) (le : j ≤ k) : After a b k := ⟨h.root, h.grows, Nat.le_trans h.size (by omega)⟩

/-- A node by itself: no items and no members. -/
def cell : Tree → json.Value
  | .null => .Null
  | .flag b => .Bool b
  | .number raw => .Number raw
  | .text t => .String t
  | .list _ => .Array (alloc.vec.Vec.new _)
  | .record _ => .Object (alloc.vec.Vec.new _)
def Lone : Tree → Prop
  | .list ts => ts = []
  | .record ms => ms = []
  | _ => True

theorem Lone.holds {t : Tree} (h : Lone t) {ns : Cells} {i : Nat} (at_ : ns[i]? = some (cell t)) : Holds ns i t [i] := by
  cases t with
  | null => exact .null at_
  | flag => exact .flag at_
  | number => exact .number at_
  | text => exact .text at_
  | list ts => cases h; exact .list at_ .nil
  | record ms => cases h; exact .record at_ .nil

abbrev Doc := json.Document

theorem Open.count {ns root fs p ms v} (h : Open ns root fs p (.record ms)) (at_ : ns[p]? = some (.Object v)) : v.val.length ≤ ns.length := by
  obtain ⟨s, o, _, h, d⟩ := h
  have small : s.length ≤ ns.length := by
    have := (List.nodup_append.mp d).1.length_le_of_subset (l₂ := List.range ns.length) fun j m => List.mem_range.mpr (h.inside j m)
    simpa using this
  cases h with
  | record at' kids =>
    cases Option.some.inj (at_.symm.trans at')
    have := kids.length.2
    simp only [List.length_cons] at small; omega

theorem Open.items {ns root fs p ts v} (h : Open ns root fs p (.list ts)) (at_ : ns[p]? = some (.Array v)) : v.val.length ≤ ns.length := by
  obtain ⟨s, o, _, h, d⟩ := h
  have small : s.length ≤ ns.length := by
    have := (List.nodup_append.mp d).1.length_le_of_subset (l₂ := List.range ns.length) fun j m => List.mem_range.mpr (h.inside j m)
    simpa using this
  cases h with
  | list at' kids =>
    cases Option.some.inj (at_.symm.trans at')
    have := kids.length.2
    simp only [List.length_cons, List.length_map] at small this; omega

private theorem fresh_kid {ns ns' : Cells} {xs ms own k t} (keep : ∀ j, j < ns.length → j ∈ own → ns'[j]? = ns[j]?) (kids : Kids ns xs ms own) (d : own.Nodup)
    (i : Std.Usize) (place : i.val = ns.length) (h : Holds ns' i.val t [i.val]) : Kids ns' (xs ++ [(k, i)]) (ms ++ [(k, t)]) (own ++ ([i.val] ++ [])) ∧ (own ++ ([i.val] ++ [])).Nodup := by
  refine ⟨(kids.frame fun j m => keep j (kids.inside j m) m).append (.cons h .nil), List.nodup_append.mpr ⟨d, by simp, fun a m b n e => ?_⟩⟩
  have := kids.inside a m
  simp at n; omega

/-- Add a member. -/
theorem insert_opens {doc : Doc} {fs p ms c t} (h : Open doc.nodes.val doc.root.val fs p.val (.record ms)) (no : ∀ m ∈ ms, ¬ Names c m.1) (lone : Lone t)
    (room : doc.nodes.val.length + 2 < UScalarTy.Usize.size) :
    ∃ doc' i, insert_member doc p c (cell t) = .ok (.Ok i, doc') ∧ After doc doc' 1 ∧ Open doc'.nodes.val doc'.root.val (⟨ms, c.json_name, []⟩ :: fs) i.val t := by
  have valid := h.valid
  obtain ⟨v, at_⟩ : ∃ v, doc.nodes.val[p.val]? = some (.Object v) := by
    obtain ⟨_, _, _, h, _⟩ := h; cases h with | record a => exact ⟨_, a⟩
  obtain ⟨lt, here⟩ := List.getElem?_eq_some_iff.mp at_
  have few := h.count at_
  let i : Std.Usize := alloc.vec.Vec.len doc.nodes
  have place : i.val = doc.nodes.val.length := alloc.vec.Vec.len_val _
  let w : alloc.vec.Vec (Str × Std.Usize) := ⟨v.val ++ [(c.json_name, i)], by simp; omega⟩
  have pushed : alloc.vec.Vec.push v (c.json_name, i) = .ok w := alloc.vec.Vec.push_of_lt v _ (by omega)
  have back : (doc.nodes.set p (.Object w)).val = doc.nodes.val.set p.val (.Object w) := Slice.set_val _ _ _
  let ns : alloc.vec.Vec json.Value := ⟨doc.nodes.val.set p.val (.Object w) ++ [cell t], by simp; omega⟩
  have pushed' : alloc.vec.Vec.push (doc.nodes.set p (.Object w)) (cell t) = .ok ns := by
    rw [alloc.vec.Vec.push_of_lt _ _ (by rw [back, List.length_set]; omega)]
    exact congrArg Result.ok (Slice.val_inj (by change _ ++ [cell t] = _; rw [back]))
  have run : insert_member doc p c (cell t) = .ok (.Ok i, { doc with nodes := ns }) := by
    have borrow : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes p = .ok (.Object v, doc.nodes.set p) := by
      rw [alloc.vec.Vec.index_mut_usize_eq, alloc.vec.Vec.deref_eq, ← here]; exact Slice.index_mut_usize_of_lt _ _ lt
    simp only [insert_member, borrow, bind_ok, textClone]
    rw [show alloc.vec.Vec.push v (c.json_name, alloc.vec.Vec.len doc.nodes) = .ok w from pushed, bind_ok, pushed', bind_ok]
  have other : ∀ j, j ≠ p.val → j < doc.nodes.val.length → ns.val[j]? = doc.nodes.val[j]? := fun j ne small => by
    change (doc.nodes.val.set p.val _ ++ [_])[j]? = _
    rw [List.getElem?_append_left (by simpa using small), List.getElem?_set_ne (Ne.symm ne)]
  have now : ns.val[p.val]? = some (.Object w) := by
    change (doc.nodes.val.set p.val _ ++ [_])[p.val]? = _
    rw [List.getElem?_append_left (by simpa using lt), List.getElem?_set_self lt]
  have new : ns.val[i.val]? = some (cell t) := by
    change (doc.nodes.val.set p.val _ ++ [_])[i.val]? = _
    rw [place]; simp
  refine ⟨_, i, run, ⟨rfl, fun j u e => ?_, by change (_ ++ [_]).length ≤ _; simp⟩, ?_⟩
  · by_cases same : j = p.val
    · subst same
      cases Option.some.inj (at_.symm.trans e)
      exact ⟨w, now, _, rfl⟩
    · exact ⟨u, (other j same (List.getElem?_eq_some_iff.mp e).1).trans e, List.prefix_refl _⟩
  · have grown : Open ns.val doc.root.val fs p.val (.record (ms ++ [(c.json_name, t)])) := by
      refine h.change other fun s k d => ?_
      cases k with
      | record at' kids =>
        cases Option.some.inj (at_.symm.trans at')
        obtain ⟨out, d⟩ := List.nodup_cons.mp d
        obtain ⟨kids', d'⟩ := fresh_kid (k := c.json_name) (fun j small m => other j (fun e => out (e ▸ m)) small) kids d i place (lone.holds new)
        refine ⟨_, .record now kids', List.nodup_cons.mpr ⟨fun m => ?_, d'⟩, fun j m => ?_⟩
        · rcases List.mem_append.mp m with m | m
          · exact out m
          · simp at m; omega
        · simp only [List.mem_cons, List.mem_append, List.append_nil, List.not_mem_nil, or_false] at m
          rcases m with rfl | m | rfl
          · exact .inl (by simp)
          · exact .inl (by simp [m])
          · exact .inr (by omega)
    obtain ⟨pre, t', post, e, _, o⟩ := grown.enter now (xs := v.val) (k := c.json_name) (x := i) (ys := []) rfl
    have shape : pre.length = ms.length := by
      obtain ⟨_, _, _, h, _⟩ := h
      cases h with
      | record at' kids => cases Option.some.inj (at_.symm.trans at'); rw [‹pre.length = _›, kids.length.1]
    obtain ⟨rfl, tail⟩ := List.append_inj e.symm shape
    cases tail
    exact o

/-- Find the member for a field, and open it. -/
theorem find_opens {doc : Doc} {fs p t} (c : Column) (h : Open doc.nodes.val doc.root.val fs p.val t) :
    ∃ r, find_member doc p c = .ok r ∧
      ((r = .Ok none ∧ ∃ ms, t = .record ms ∧ ∀ m ∈ ms, ¬ Names c m.1) ∨
       (∃ i ms t' f, r = .Ok (some i) ∧ t = .record ms ∧ Slot c ms (some t') f ∧ Open doc.nodes.val doc.root.val (f :: fs) i.val t') ∨
       ((∃ e, r = .Err e) ∧ ∀ ms, t = .record ms → ∀ o f, ¬ Slot c ms o f)) := by
  have valid := h.valid
  obtain ⟨s, o, _, k, _⟩ := id h
  have read : ∀ {v}, doc.nodes.val[p.val]? = some v → alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes p = .ok v := fun at_ => by
    rw [alloc.vec.Vec.index_usize_eq]; exact Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp at_)
  cases k with
  | null at_ => exact ⟨.Err .ConflictingField, by simp only [find_member, read at_, bind_ok], .inr (.inr ⟨⟨_, rfl⟩, fun _ e => (by cases e)⟩)⟩
  | flag at_ => exact ⟨.Err .ConflictingField, by simp only [find_member, read at_, bind_ok], .inr (.inr ⟨⟨_, rfl⟩, fun _ e => (by cases e)⟩)⟩
  | number at_ => exact ⟨.Err .ConflictingField, by simp only [find_member, read at_, bind_ok], .inr (.inr ⟨⟨_, rfl⟩, fun _ e => (by cases e)⟩)⟩
  | text at_ => exact ⟨.Err .ConflictingField, by simp only [find_member, read at_, bind_ok], .inr (.inr ⟨⟨_, rfl⟩, fun _ e => (by cases e)⟩)⟩
  | list at_ => exact ⟨.Err .ConflictingField, by simp only [find_member, read at_, bind_ok], .inr (.inr ⟨⟨_, rfl⟩, fun _ e => (by cases e)⟩)⟩
  | @record _ v ms own at_ kids =>
    obtain ⟨r, run, look⟩ := lookup_look c (alloc.vec.Vec.deref v)
    have keys : ∀ {P : Str → Prop}, (∀ m ∈ v.val, P m.1) ↔ ∀ m ∈ ms, P m.1 := fun {P} => by
      have a : (∀ m ∈ v.val, P m.1) ↔ ∀ k ∈ v.val.map (·.1), P k := by simp
      have b : (∀ m ∈ ms, P m.1) ↔ ∀ k ∈ ms.map (·.1), P k := by simp
      rw [a, b, kids.names]
    refine ⟨r, by simp only [find_member, read at_, bind_ok, run], ?_⟩
    rcases look with ⟨e, no⟩ | ⟨_, pre, k, x, post, e, hit, no, e'⟩ | ⟨e, ⟨⟨_, s⟩, _⟩ | ⟨pre, a, mid, b, post, e', h₁, h₂⟩⟩
    · exact .inl ⟨e, ms, rfl, (keys (P := fun k => ¬ Names c k)).mp no⟩
    · obtain ⟨pre', t', post', rfl, len, o⟩ := h.enter at_ e
      refine .inr (.inl ⟨x, _, t', _, e', rfl, .old rfl hit fun m i => ?_, o⟩)
      have e : v.val = pre ++ (k, x) :: post := e
      have names := kids.names
      rw [e, List.map_append, List.map_append, List.map_cons, List.map_cons] at names
      obtain ⟨a, b⟩ := List.append_inj names (by simp [len])
      have : m.1 ∈ (pre ++ post).map (·.1) := by
        rw [List.map_append, a, (List.cons.inj b).2, ← List.map_append]; exact List.mem_map_of_mem i
      obtain ⟨m', i', e⟩ := List.mem_map.mp this
      rw [← e]; exact no m' i'
    · cases s
    · refine .inr (.inr ⟨e, fun ms' same o f slot => ?_⟩)
      cases same
      have e' : v.val = pre ++ a :: (mid ++ b :: post) := e'
      have names := kids.names
      rw [e'] at names
      cases slot with
      | new no => exact (keys (P := fun k => ¬ Names c k)).mpr no a (by rw [e']; simp) h₁
      | @old p₁ k₁ t₁ q₁ shape hit no =>
        rw [shape] at names
        simp only [List.map_append, List.map_cons] at names
        have only : ∀ k ∈ (p₁ ++ q₁).map (·.1), ¬ Names c k := fun k i => by obtain ⟨m, i, e⟩ := List.mem_map.mp i; exact e ▸ no m i
        rw [List.map_append] at only
        -- The first of the two names cannot stand on either side of the only one.
        rcases Nat.lt_trichotomy (pre.map (·.1)).length (p₁.map (·.1)).length with lt | same | lt
        · have x := congrArg (fun l => l[(pre.map (·.1)).length]?) names
          simp only [List.getElem?_append_left lt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at x
          exact only _ (List.mem_append.mpr (.inl (List.mem_of_getElem? x.symm))) h₁
        · obtain ⟨_, x⟩ := List.append_inj names same
          exact only b.1 (List.mem_append.mpr (.inr (by rw [← (List.cons.inj x).2]; simp))) h₂
        · have x := congrArg (fun l => l[(p₁.map (·.1)).length]?) names
          simp only [List.getElem?_append_left lt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at x
          have y := congrArg (List.drop ((p₁.map (·.1)).length + 1)) names
          rw [List.drop_append_of_le_length (by omega), show p₁.map (·.1) ++ k₁ :: q₁.map (·.1) = (p₁.map (·.1) ++ [k₁]) ++ q₁.map (·.1) by simp,
            show (p₁.map (·.1)).length + 1 = (p₁.map (·.1) ++ [k₁]).length by simp, List.drop_left] at y
          exact only a.1 (List.mem_append.mpr (.inr (by rw [← y]; simp))) h₁

#print axioms insert_opens
#print axioms find_opens
end AuthzProof.Transcoding
