module
public import AuthzProof.BinaryItems

/-! The decoder's treatment of one record is the one step the grammar allows, or a refusal when it allows none. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do request.binary
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.BinaryRules
open Triple RequestTree

theorem took {α ε : Type} {x : core.result.Result α ε} {v : α} :
    ((match x with | .Ok a => .Continue a | .Err e => .Break (.Err e)) =
      (core.ops.control_flow.ControlFlow.Continue v : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α)) ↔
      x = .Ok v := by
  cases x <;> simp

theorem broke {α ε : Type} {x : core.result.Result α ε} {v} :
    ((match x with | .Ok a => .Continue a | .Err e => .Break (.Err e)) =
      (core.ops.control_flow.ControlFlow.Break v : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α)) ↔
      ∃ e, x = .Err e ∧ v = .Err e := by
  cases x <;> simp [eq_comm]

/-- A place just written holds what was written. -/
theorem held {α : Type} {l m : List α} {i : Nat} {x y z : α} (h : l[i]? = some x) (e : m = l.set i y) (k : m[i]? = some z) :
    z = y := by
  rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1] at k
  exact (Option.some.inj k).symm

/-! ## Types and fields -/

def Untyped (s : descriptor.schema.Schema) (t : Str) : Prop := ∀ i, ¬ TypeAt s t i

theorem message_id_any (s : descriptor.schema.Schema) (t : Str) :
    ⦃⌜True⌝⦄ request.binary.message_id s t ⦃⇓? r => ⌜match r with
      | .Ok i => TypeAt s t i.val
      | .Err _ => Untyped s t⌝⦄ := by
  have walk := loop_partial (body := fun i => request.binary.message_id_loop.body s t i)
    (fun i => i.val ≤ s.messages.val.length ∧ ∀ j m, j < i.val → s.messages.val[j]? = some m → m.name ≠ t)
    (fun r => match r with
      | .Ok i => TypeAt s t i.val
      | .Err _ => Untyped s t)
    (by
      rintro i ⟨le, no⟩
      unfold request.binary.message_id_loop.body
      returned
      · rename_i lt m at' h
        unfold TypeAt
        rw [List.findIdx?_eq_some_iff_getElem]
        obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at'
        refine ⟨lt, by simpa using h, fun j hj => ?_⟩
        simpa using no j _ hj (List.getElem?_eq_getElem (by omega))
      · rename_i lt m at' h j e
        have lt : i.val < s.messages.val.length := ShapeBound.below.mp lt
        refine ⟨by omega, fun k g hk hg => ?_⟩
        by_cases same : k = i.val
        · subst same; cases at'.symm.trans hg; simpa using h
        · exact no k g (by omega) hg
      · rename_i lt
        have lt : ¬ i.val < s.messages.val.length := mt ShapeBound.below.mpr lt
        intro j h
        obtain ⟨hj, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
        exact no j _ (by omega) (List.getElem?_eq_getElem hj) (by simpa using hit))
    ⟨0, by decide⟩ ⟨Nat.zero_le _, fun j f h => absurd h (Nat.not_lt_zero j)⟩
  unfold request.binary.message_id request.binary.message_id_loop
  mvcgen [walk]

def Childless (s : descriptor.schema.Schema) (m : descriptor.schema.Message) (c : descriptor.schema.Column) : Prop :=
  ∀ i p, ¬ ChildType s m c i p

theorem child_type_any (s : descriptor.schema.Schema) (m : descriptor.schema.Message) (c : descriptor.schema.Column) :
    ⦃⌜True⌝⦄ request.binary.Column.child_type c s m.map_entry ⦃⇓? r => ⌜match r with
      | .Ok x => ChildType s m c x.1.val (x.2 = true)
      | .Err _ => Childless s m c⌝⦄ := by
  have make : ∀ {t i p}, c.type_name = some t → TypeAt s t i → (∀ child, s.messages.val[i]? = some child →
      (p ↔ c.delimited = true ∧ m.map_entry = false ∧ child.map_entry = false)) → ChildType s m c i p := by
    intro t i p e h k
    obtain ⟨lt, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    exact ⟨t, _, e, h, List.getElem?_eq_getElem lt, k _ (List.getElem?_eq_getElem lt)⟩
  have none : c.type_name = none → Childless s m c := by rintro e i p ⟨_, _, h, _⟩; rw [e] at h; cases h
  have no : ∀ {t}, c.type_name = some t → Untyped s t → Childless s m c := by
    rintro t e h i p ⟨_, _, h', k, _⟩; cases e.symm.trans h'; exact h _ k
  unfold request.binary.Column.child_type
  returned [message_id_any]
  · exact none ‹_›
  all_goals rename core.result.Result Std.Usize wire.DecodeError => r
  all_goals rcases r with i | e
  all_goals first | (exfalso; grind; done) | skip
  · rename _ = core.ops.control_flow.ControlFlow.Continue _ => e; cases e
    exact make ‹_› ‹TypeAt _ _ _› (by simp_all)
  · rename _ = core.ops.control_flow.ControlFlow.Continue _ => e; cases e
    refine make ‹_› ‹TypeAt _ _ _› fun child h => ?_
    simp_all
  · rename _ = core.ops.control_flow.ControlFlow.Continue _ => e; cases e
    exact make ‹_› ‹TypeAt _ _ _› (by simp_all)
  · rename _ = core.ops.control_flow.ControlFlow.Break _ => e; cases e
    exact no ‹_› ‹Untyped _ _›

theorem field_any (m : descriptor.schema.Message) (n : Std.U32) :
    ⦃⌜True⌝⦄ descriptor.schema.Message.field m n ⦃⇓? o => ⌜∀ c, o = some c ↔ Declares m n.val c⌝⦄ :=
  partial_iff.mpr fun _ o e c => by
    obtain ⟨_, e', l⟩ := Lookup.field m n
    cases e.symm.trans e'
    have : (fun c : descriptor.schema.Column => decide (c.number = n)) = fun c => decide (c.number.val = n.val) :=
      funext fun c => decide_eq_decide.mpr ⟨fun h => h ▸ rfl, fun h => UScalar.val_inj h⟩
    rw [lookup_find l, this]; rfl

theorem item_limit_any (d : descriptor.Method) (row : Std.Usize) (c : descriptor.schema.Column) :
    ⦃⌜True⌝⦄ request.Method.item_limit d row c.name ⦃⇓? n => ⌜n.val = most d row.val c⌝⦄ := by
  have zero : row = ⟨0, by decide⟩ ↔ row.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.val_inj h⟩
  unfold request.Method.item_limit
  returned <;> simp_all [most]

/-! ## Opening a child -/

theorem empty_any : ⦃⌜True⌝⦄ request.binary.Row.empty ⦃⇓? r => ⌜r = emptyRow⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases e; rfl

theorem opens_fresh {rs : Rows} {row : Std.Usize} {limit c r r₁ r₂ r₃ i f} {base grown out : List request.Row} {next : Std.Usize}
    (h : rs[row.val]? = some r) (slot : Slot limit c r r₁ i f)
    (new : c.repeated = true ∨ ∀ id, f.values.val[0]? ≠ some (.Message id)) (hb : base = rs.set row.val r₁)
    (hn : next.val = base.length) (hg : grown = base ++ [emptyRow]) (h₂ : grown[row.val]? = some r₂)
    (put : Put c (.Message next) i r₂ r₃) (ho : out = grown.set row.val r₃) : Opens limit c row.val rs out next.val := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
  have same : r₂ = r₁ := by
    subst hg hb
    rw [List.getElem?_append_left (by simpa using lt), List.getElem?_set_self lt] at h₂
    exact (Option.some.inj h₂).symm
  subst same
  have e : out = (rs ++ [emptyRow]).set row.val r₃ := by
    subst ho hg hb
    rw [List.set_append_left _ _ (by simpa using lt), List.set_append_left _ _ lt, List.set_set]
  rw [e]
  exact .fresh h slot new (by rw [hn, hb, List.length_set]) put

theorem opens_merges {rs : Rows} {row : Std.Usize} {limit c r r₁ i f} {id : Std.Usize} {out : List request.Row}
    (h : rs[row.val]? = some r) (one : ¬ c.repeated = true) (spot : Spot c r r₁ i) (slot : Slot limit c r r₁ i f)
    (at' : r₁.fields.val[i]? = some f) (v : f.values.val[0]? = some (.Message id)) (ho : out = rs.set row.val r₁) :
    Opens limit c row.val rs out id.val := by
  have same : r₁ = r := by
    rcases spot with ⟨_, e⟩ | ⟨_, rfl, e, _⟩
    · exact e
    · rw [e, List.getElem?_append_right (Nat.le_refl _)] at at'
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'; simp [blank] at v
  subst same
  have e : out = rs := ho.trans (set_same h)
  rw [e]
  exact .merges h (by simpa using one) slot v

def Unopened (limit : Nat) (c : descriptor.schema.Column) (row : Nat) (rs : Rows) : Prop := ∀ rs' k, ¬ Opens limit c row rs rs' k

theorem child_any (dec : Decoder) (row : Std.Usize) (c : descriptor.schema.Column) (limit : Std.Usize) :
    ⦃⌜True⌝⦄ request.binary.Decoder.child dec row c limit ⦃⇓? o => ⌜o.2.frames = dec.frames ∧ match o.1 with
      | .Ok k => Opens limit.val c row.val dec.rows.val o.2.rows.val k.val
      | .Err _ => Unopened limit.val c row.val dec.rows.val⌝⦄ := by
  have place := fun r c => place_any limit.val r c
  unfold request.binary.Decoder.child
  returned [place, seat_any, empty_any, put_any]
  all_goals refine ⟨trivial, ?_⟩
  · rename_i a ha p many hp b hb q hq u e v next z hz g hg w hw y hy
    have sp := (hq _ _ (held ha.1 (ha.2 _) hb.1 ▸ hp.1) many).1 u (took.mp e)
    obtain ⟨f, slot⟩ := sp
    exact opens_fresh ha.1 slot (.inl many) ((hb.2 _).trans (by rw [ha.2, List.set_set]))
      (alloc.vec.Vec.len_val _) (hz ▸ hg) hw.1 hy (hw.2 _)
  · rename_i a ha p many hp b hb q hq u e
    obtain ⟨_, e', rfl⟩ := broke.mp e
    have no := (hq _ _ (held ha.1 (ha.2 _) hb.1 ▸ hp.1) many).2 _ e'
    intro _ _ o
    cases o with
    | merges _ rep => rw [rep] at many; cases many
    | fresh h slot => cases ha.1.symm.trans h; exact no _ _ _ slot
  · rename_i a ha p one v hp b hb f hf em next z hz g hg w hw y hy
    obtain ⟨f', slot, at'⟩ := hp.2 one
    cases held ha.1 (ha.2 _) hb
    cases at'.symm.trans hf
    have none : f.values.val[0]? = none := by rw [List.isEmpty_iff.mp em]; rfl
    exact opens_fresh ha.1 slot (.inr fun _ h => by rw [none] at h; cases h) (ha.2 _)
      (alloc.vec.Vec.len_val _) (hz ▸ hg) hw.1 hy (hw.2 _)
  · rename_i a ha p one v hp b hb f hf em x b' ex next hv z hz g hg w hw y hy
    obtain ⟨f', slot, at'⟩ := hp.2 one
    cases held ha.1 (ha.2 _) hb
    cases at'.symm.trans hf
    exact opens_fresh ha.1 slot (.inr fun _ h => by cases hv.symm.trans h) (ha.2 _)
      (alloc.vec.Vec.len_val _) (hz ▸ hg) hw.1 hy (hw.2 _)
  · rename_i a ha p one v hp b hb f hf em x b' ex next hv z hz g hg w hw y hy
    obtain ⟨f', slot, at'⟩ := hp.2 one
    cases held ha.1 (ha.2 _) hb
    cases at'.symm.trans hf
    exact opens_fresh ha.1 slot (.inr fun _ h => by cases hv.symm.trans h) (ha.2 _)
      (alloc.vec.Vec.len_val _) (hz ▸ hg) hw.1 hy (hw.2 _)
  · rename_i a ha p one v hp b hb f hf em x id ex hv
    obtain ⟨f', slot, at'⟩ := hp.2 one
    cases held ha.1 (ha.2 _) hb
    cases at'.symm.trans hf
    exact opens_merges ha.1 one hp.1 slot at' hv (ha.2 _)
end AuthzProof.BinaryRules
