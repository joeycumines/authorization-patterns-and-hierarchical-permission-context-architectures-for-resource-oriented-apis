module
public import AuthzProof.BinderText

/-! A batch container follows the first message of each singular prefix
    and names the final field. Item indices refer to that field's original
    repeated-value order. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Gives RequestPaths Triple

def AtField (m : request.Message) (row : Std.Usize) (name : Str) : Option request.Field :=
  (m.rows.val[row.val]?).bind (fun r => named r name.bytes.val)

def FirstChild (f : request.Field) : Option Std.Usize := f.values.val.head?.bind child

private theorem zero_head (xs : List α) : xs[0]? = xs.head? := by cases xs <;> rfl

inductive ContainerAt (m : request.Message) : Std.Usize → List Str → Option request.Field → Prop
  | stop : ContainerAt m row [] none
  | field : ContainerAt m row [name] (AtField m row name)
  | absent {row name next rest} :
      (AtField m row name).bind FirstChild = none → ContainerAt m row (name :: next :: rest) none
  | enter {row name next rest r out} :
      (AtField m row name).bind FirstChild = some r →
      ContainerAt m r (next :: rest) out → ContainerAt m row (name :: next :: rest) out

def ContainerOf (m : request.Message) (path : Str) (out : Option request.Field) : Prop :=
  ∃ labels, PathLabels path labels ∧ ContainerAt m ⟨0, by decide⟩ labels out

theorem ContainerAt.unique {m row path a b}
    (h : ContainerAt m row path a) (j : ContainerAt m row path b) : a = b := by
  induction h with
  | stop => cases j; rfl
  | field => cases j; rfl
  | absent h =>
    cases j with
    | absent => rfl
    | enter j _ => cases h.symm.trans j
  | enter h _ ih =>
    cases j with
    | absent j => cases h.symm.trans j
    | enter j jt => cases h.symm.trans j; exact ih jt

private theorem first_child (f : request.Field) :
    ⦃⌜True⌝⦄ request.first_message_row f ⦃⇓ o => ⌜o = FirstChild f⌝⦄ := by
  have nonempty : ¬ f.values.val.isEmpty = true → 0 < f.values.val.length := by cases f.values.val <;> simp
  unfold request.first_message_row
  mvcgen
  all_goals try exact nonempty ‹_›
  · have none := List.isEmpty_iff.mp ‹_ = true›
    simp [FirstChild, none]
  all_goals
    rename f.values.val[_]? = some _ => value
    change f.values.val[0]? = some _ at value
    simp [FirstChild, ← zero_head, value, child]

private theorem child_inside {m row name f r} (tree : Tree m) (here : AtField m row name = some f)
    (next : FirstChild f = some r) : r.val < m.rows.val.length := by
  obtain ⟨record, atRow, atField⟩ := Option.bind_eq_some_iff.mp here
  obtain ⟨value, hv, hc⟩ := Option.bind_eq_some_iff.mp next
  have member : value ∈ f.values.val := List.mem_of_getElem? (zero_head f.values.val ▸ hv)
  exact tree.inside r (children_mem atRow (List.mem_of_find?_eq_some atField) (List.mem_filterMap.mpr ⟨value, member, hc⟩))

private theorem container_loop (m : request.Message) (tree : Tree m) (parts : alloc.vec.Vec Str)
    (room : parts.val.length + 1 < UScalarTy.Usize.size) :
    ⦃⌜True⌝⦄ request.container_field_loop m parts ⟨0, by decide⟩ ⟨0, by decide⟩
      ⦃⇓ o => ⌜ContainerAt m ⟨0, by decide⟩ parts.val o⌝⦄ := by
  have walk := loop_total
    (body := fun (s : Std.Usize × Std.Usize) => request.container_field_loop.body m parts s.1 s.2)
    (fun s => s.2.val ≤ parts.val.length ∧ s.1.val < m.rows.val.length ∧
      ∀ o, ContainerAt m ⟨0, by decide⟩ parts.val o ↔ ContainerAt m s.1 (parts.val.drop s.2.val) o)
    (fun s => parts.val.length - s.2.val)
    (fun o => ContainerAt m ⟨0, by decide⟩ parts.val o)
    (by
      rintro ⟨row, i⟩ ⟨le, inside, inv⟩
      dsimp only at le inside inv ⊢
      have remainder (next : Std.Usize) (inc : next.val = i.val + 1)
          (more : next < parts.len) : i.val < parts.val.length ∧ i.val + 1 < parts.val.length := by
        have bound : next.val < parts.len.val := more
        rw [parts.len_val] at bound
        omega
      have final (h : ¬ parts.len ≤ i) : i.val < parts.val.length := by
        have lt : i.val < parts.len.val := Nat.lt_of_not_ge h
        simpa using lt
      have head (key : Str) (atKey : parts.val[i.val]? = some key) :
          parts.val.drop i.val = key :: parts.val.drop (i.val + 1) := by
        obtain ⟨hlt, eq⟩ := List.getElem?_eq_some_iff.mp atKey
        rw [List.drop_eq_getElem_cons hlt, eq]
      have tail (hlt : i.val + 1 < parts.val.length) :
          ∃ k ks, parts.val.drop (i.val + 1) = k :: ks :=
        List.exists_cons_of_ne_nil (fun empty => Nat.not_le_of_lt hlt (List.drop_eq_nil_iff.mp empty))
      unfold request.container_field_loop.body
      mvcgen [first_child]
      · omega
      all_goals try assumption
      all_goals try exact final (by assumption)
      all_goals try exact (remainder _ (by assumption) (by assumption)).1
      · rename_i next _ more inc record atRow key atKey hit miss namedField
        obtain ⟨k, ks, eq⟩ := tail (remainder next inc more).2
        apply (inv _).mpr
        rw [head key atKey, eq]
        exact .absent (by simp [AtField, atRow, ← namedField])
      · rename_i next _ more inc record atRow key atKey hit f granted namedField child' miss childEq
        obtain ⟨k, ks, eq⟩ := tail (remainder next inc more).2
        apply (inv _).mpr
        rw [head key atKey, eq]
        exact .absent (by simp [AtField, atRow, ← namedField, ← childEq])
      · rename_i next _ more inc record atRow key atKey hit f granted namedField child' r found childEq
        obtain ⟨k, ks, eq⟩ := tail (remainder next inc more).2
        have prime : AtField m row key = some f := by simp [AtField, atRow, ← namedField]
        have into : FirstChild f = some r := childEq.symm
        refine ⟨⟨by have := (remainder next inc more).2; omega, child_inside tree prime into, fun o => ?_⟩,
          by have := (remainder next inc more).2; omega⟩
        rw [inv o, head key atKey, inc, eq]
        have following : (AtField m row key).bind FirstChild = some r := by simp [prime, into]
        constructor
        · intro h
          cases h with
          | absent no => rw [following] at no; cases no
          | enter next tail => cases following.symm.trans next; exact tail
        · exact ContainerAt.enter following
      · rename_i next _ stop _ over inc
        apply (inv _).mpr
        have bound : parts.len.val ≤ i.val := over
        rw [parts.len_val] at bound
        rw [List.drop_eq_nil_of_le bound]
        exact .stop
      · rename_i next _ stop _ bound inc record atRow key atKey hit namedField
        have ge : ¬ next.val < parts.val.length := by
          rw [← parts.len_val]
          exact stop
        apply (inv _).mpr
        rw [head key atKey, List.drop_eq_nil_of_le (by omega)]
        rw [namedField, ← show AtField m row key = named record key.bytes.val by simp [AtField, atRow]]
        exact .field)
    (⟨0, by decide⟩, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, tree.root, by simp⟩
    (by simpa [LoopBound.steps] using Nat.lt_of_succ_lt room)
  exact walk

theorem container (m : request.Message) (tree : Tree m) (path : Str)
    (valid : Utf8Valid path.bytes.val) (room : path.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.container_field m path) (ContainerOf m path) := by
  obtain ⟨parts, scan, labels, count, _⟩ := RequestSegments.split path valid (by omega)
  obtain ⟨o, read, exactField⟩ := total (container_loop m tree parts (by omega)) trivial
  unfold request.container_field
  simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, scan]
  exact Gives.of_total ⟨o, read, parts.val, labels, exactField⟩ fun a b ha hb => by
    obtain ⟨as, ha, h⟩ := ha
    obtain ⟨bs, hb, j⟩ := hb
    cases labels_unique ha hb
    exact h.unique j

theorem ContainerAt.field_mem {m row path f} (h : ContainerAt m row path (some f)) :
    ∃ r ∈ m.rows.val, f ∈ r.fields.val := by
  generalize eq : (some f : Option request.Field) = out at h
  induction h with
  | stop | absent => cases eq
  | @field row name =>
    obtain ⟨r, here, found⟩ := Option.bind_eq_some_iff.mp eq.symm
    exact ⟨r, List.mem_of_getElem? here, List.mem_of_find?_eq_some found⟩
  | enter _ _ ih => exact ih eq

def ItemAt (m : request.Message) (path : Str) (index : Std.Usize) (out : Option Std.Usize) : Prop :=
  ∃ slot, ContainerOf m path slot ∧ out = (slot.bind fun f => f.values.val[index.val]?).bind child

theorem item_at (m : request.Message) (tree : Tree m) (path : Str) (index : Std.Usize)
    (valid : Utf8Valid path.bytes.val) (room : path.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.item_row m path index) (ItemAt m path index) := by
  unfold request.item_row ItemAt
  refine SchemaRules.bind_fact (container m tree path valid room) (fun slot _ => ?_)
  cases slot with
  | none => exact ret rfl
  | some f =>
    by_cases fits : index.val < f.values.val.length
    · let v := f.values.val[index.val]
      have atI : f.values.val[index.val]? = some v := List.getElem?_eq_getElem fits
      have lt : ¬ f.values.len ≤ index := by
        change ¬ f.values.len.val ≤ index.val
        rw [f.values.len_val]
        omega
      simp only [ite_eq_right lt, SchemaRules.index_known atI, bind_ok, Option.bind_some, atI]
      clear atI
      cases v <;> exact ret rfl
    · have ge : f.values.len ≤ index := by
        change f.values.len.val ≤ index.val
        rw [f.values.len_val]
        omega
      simp only [ite_eq_left ge, Option.bind_some, List.getElem?_eq_none (Nat.le_of_not_gt fits), Option.bind_none]
      exact ret rfl

theorem ItemAt.inside {m path i r} (tree : Tree m) (atItem : ItemAt m path i (some r)) :
    r.val < m.rows.val.length := by
  obtain ⟨slot, ⟨_, _, location⟩, eq⟩ := atItem
  obtain ⟨v, found, hc⟩ := Option.bind_eq_some_iff.mp eq.symm
  obtain ⟨f, rfl, hv⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨row, hr, hf⟩ := location.field_mem
  have held : r ∈ children f := List.mem_filterMap.mpr ⟨v, List.mem_of_getElem? hv, hc⟩
  exact tree.inside r (List.mem_flatMap.mpr ⟨row, hr, List.mem_flatMap.mpr ⟨f, hf, held⟩⟩)

def ItemCount (m : request.Message) (path : Str) (out : Std.Usize) : Prop :=
  ∃ slot, ContainerOf m path slot ∧ out.val = slot.elim 0 (·.values.val.length)

theorem item_count (m : request.Message) (tree : Tree m) (path : Str)
    (valid : Utf8Valid path.bytes.val) (room : path.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.count_items m path) (ItemCount m path) := by
  unfold request.count_items ItemCount
  refine SchemaRules.bind_fact (container m tree path valid room) (fun slot _ => ?_)
  cases slot with
  | none =>
    refine (ret rfl).same fun out => ?_
    change out.val = (⟨0, by decide⟩ : Std.Usize).val ↔ out = ⟨0, by decide⟩
    exact ⟨UScalar.val_inj, congrArg UScalar.val⟩
  | some f =>
    exact (ret rfl).same fun _ =>
      ⟨fun h => UScalar.val_inj (h.trans f.values.len_val.symm), fun h => (congrArg UScalar.val h).trans f.values.len_val⟩

#print axioms container
#print axioms item_at
#print axioms item_count

end AuthzProof.Binder
