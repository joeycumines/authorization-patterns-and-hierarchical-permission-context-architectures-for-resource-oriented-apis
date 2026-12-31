module
public import AuthzProof.CanonicalReads
public import AuthzProof.EtagStorage

/-! How long a catalog's spelling is.

    A reached type prepays the head of its own definition, and the rest of the
    definition is paid for by the schema that holds it. Every other byte is
    paid for by the part of the catalog that it spells. So the spelling is at
    most a fixed number of times the storage that the catalog occupies. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Canonical
open ContextProto (varint varint_length)

/-- What the reached types have prepaid. -/
def weight (ts : List Bytes) : Nat := (ts.map fun t => 64 + t.length).sum

theorem weight_append (xs ys : List Bytes) : weight (xs ++ ys) = weight xs + weight ys := by simp [weight]

theorem weight_grows {xs ys : List Bytes} (h : xs <+: ys) : weight xs ≤ weight ys := by
  obtain ⟨zs, rfl⟩ := h; rw [weight_append]; exact Nat.le_add_right ..

/-- The script writes, prepays and remembers at most this much. -/
def Costs (s : Script) (k : Nat) : Prop := ∀ b, b.texts.length + k ≤ 2 ^ 64 →
  (s b).1.length + weight (s b).2.types ≤ k + weight b.types ∧ (s b).2.texts.length ≤ b.texts.length + k

theorem Costs.seq {f g : Script} {j k : Nat} (hf : Costs f j) (hg : Costs g k) : Costs (f ≫ g) (j + k) := fun b room => by
  have one := hf b (by omega)
  have two := hg (f b).2 (by omega)
  simp only [Canonical.seq, List.length_append]; omega

theorem Costs.mono {f : Script} {j k : Nat} (h : Costs f j) (le : j ≤ k) : Costs f k := fun b room => by
  have := h b (by omega); omega

theorem costs_skip : Costs skip 0 := fun b _ => by simp [skip]

private theorem digits {n : Nat} (h : n ≤ 2 ^ 64) : (varint n).length ≤ 10 :=
  varint_length n 9 (Nat.lt_of_le_of_lt h (by decide))

theorem costs_number {n : Nat} (h : n ≤ 2 ^ 64) : Costs (number n) 10 := fun b _ => by
  have := digits h
  simp only [number]; omega

theorem costs_size (x : Std.Usize) : Costs (number x.val) 10 := costs_number (Nat.le_of_lt x.bound)

theorem costs_flag (x : Bool) : Costs (flag x) 10 := costs_number (by cases x <;> decide)

theorem costs_text (t : Bytes) : Costs (text t) (20 + t.length) := fun b room => by
  unfold text
  split
  · rename_i old
    have at_ := List.idxOf_lt_length_iff.mpr old
    have := digits (n := b.texts.idxOf t) (by omega)
    simp only; omega
  · have := digits (n := b.texts.length) (by omega)
    have := digits (n := t.length) (by omega)
    simp only [List.length_append, List.length_singleton]; omega

theorem costs_word (t : Str) : Costs (word t) (20 + Etag.StorageCost.text t) := costs_text _

theorem costs_name (t : Bytes) : Costs (name t) (40 + t.length) := by
  refine ((costs_text (qualifier t)).seq (costs_text (last t))).mono ?_
  have := congrArg List.length (cut t)
  rw [List.length_append] at this; omega

theorem costs_title (t : Str) : Costs (title t) (40 + Etag.StorageCost.text t) := costs_name _

theorem costs_reach (t : Bytes) : Costs (reach t) (64 + t.length) := fun b _ => by
  unfold reach
  split
  · simp
  · simp only [List.length_nil, weight_append]
    simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem costs_referred (t : Str) : Costs (referred t) (104 + 2 * Etag.StorageCost.text t) :=
  ((costs_title t).seq (costs_reach t.bytes.val)).mono (by change _ + (64 + Etag.StorageCost.text t) ≤ _; omega)

theorem costs_optional {s : α → Script} {w : α → Nat} {n : Nat} (h : ∀ x, Costs (s x) (n + 1024 * w x)) :
    ∀ x, Costs (optional s x) (10 + n + 1024 * Etag.StorageCost.optional w x)
  | none => (costs_number (by decide)).mono (by omega)
  | some x => ((costs_number (by decide)).seq (h x)).mono (by simp only [Etag.StorageCost.optional]; omega)

theorem costs_each {s : α → Script} {w : α → Nat} {n : Nat} (h : ∀ x, Costs (s x) (n + 1024 * w x)) (le : n ≤ 1024) :
    ∀ xs, Costs (each s xs) (1024 * Etag.StorageCost.items w xs)
  | [] => costs_skip.mono (Nat.zero_le _)
  | x :: xs => ((h x).seq (costs_each h le xs)).mono (by
      simp only [Etag.StorageCost.items, List.length_cons, List.map_cons, List.sum_cons]; omega)

theorem costs_many {s : α → Script} {w : α → Nat} {n : Nat} (h : ∀ x, Costs (s x) (n + 1024 * w x)) (le : n ≤ 1024) (xs : List α) :
    Costs (many s xs) (10 + 1024 * Etag.StorageCost.items w xs) := fun b room =>
  ((costs_number (by unfold Etag.StorageCost.items at room; omega)).seq (costs_each h le xs)) b room

/-! ## Methods and resources -/

private theorem joined : ∀ xs : List Bytes, ([slash].intercalate xs).length ≤ (xs.map fun x => x.length + 1).sum
  | [] => by simp
  | [x] => by simp [List.intercalate, List.intersperse]
  | x :: y :: xs => by
    have := joined (y :: xs)
    rw [List.intercalate_cons_cons, List.map_cons, List.sum_cons, List.length_append, List.length_append, List.length_singleton]; omega

theorem costs_pattern (p : domain.Pattern) : Costs (text (pattern p)) (20 + 1024 * Etag.StorageCost.pat p) := by
  refine (costs_text _).mono ?_
  have long : (pattern p).length ≤ 3 * Etag.StorageCost.pat p := by
    refine Nat.le_trans (joined _) ?_
    unfold Etag.StorageCost.pat Etag.StorageCost.items
    induction p.atoms.val with
    | nil => simp
    | cons a as ih =>
      have : (atom a).length ≤ Etag.StorageCost.atom a + 2 := by
        cases a <;> simp [atom, Etag.StorageCost.atom, Etag.StorageCost.text]
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  omega

theorem costs_patterns (ps : Slice domain.Pattern) : Costs (many text (ps.val.map pattern)) (10 + 1024 * Etag.StorageCost.domainCost ps) := by
  rw [many_map]; exact costs_many costs_pattern (by decide) ps.val

private theorem words (t : Str) : Costs (word t) (20 + 1024 * Etag.StorageCost.text t) := (costs_word t).mono (by omega)

theorem costs_permission (p : descriptor.Permission) : Costs (permission p) (120 + 1024 * Etag.StorageCost.perm p) := by
  have access_ : access p.class ≤ 2 ^ 64 := by cases p.class <;> decide
  refine ((costs_title p.key).seq ((costs_title p.resource_type).seq ((costs_word p.operation).seq ((costs_number access_).seq (costs_flag _))))).mono ?_
  unfold Etag.StorageCost.perm; omega

theorem costs_target (t : descriptor.Target) : Costs (target t) (30 + 1024 * Etag.StorageCost.target t) := by
  cases t with
  | Root => exact (costs_number (by decide)).mono (by omega)
  | Resource t | Parent t | ParentOf t => exact ((costs_number (by decide)).seq (costs_word t)).mono (by simp only [Etag.StorageCost.target]; omega)

theorem costs_place (b : descriptor.Binding) : Costs (put_place (place b)) (60 + 1024 * Etag.StorageCost.bindCost b) :=
  ((costs_target b.target).seq ((costs_patterns b.patterns).seq ((costs_flag _).seq (costs_many words (by decide) b.wildcard_variables.val)))).mono (by
    unfold Etag.StorageCost.bindCost; omega)

theorem costs_rule (r : descriptor.Requirement) : Costs (put_rule (rule r)) (210 + 1024 * Etag.StorageCost.req r) :=
  ((costs_permission r.permission).seq ((costs_place r.binding).seq (costs_optional words r.condition))).mono (by unfold Etag.StorageCost.req; omega)

theorem costs_rules (rs : List descriptor.Requirement) : Costs (many put_rule (rs.map rule)) (10 + 1024 * Etag.StorageCost.items Etag.StorageCost.req rs) := by
  rw [many_map]; exact costs_many costs_rule (by decide) rs

theorem costs_disposition (d : descriptor.Disposition) : Costs (disposition d) (30 + 1024 * Etag.StorageCost.disp d) := by
  cases d with
  | HandlerPolicy t => exact ((costs_number (by decide)).seq (costs_word t)).mono (by simp only [Etag.StorageCost.disp]; omega)
  | Requirements | Unimplemented | Undeclared => exact (costs_number (by decide)).mono (by omega)

theorem costs_parent (b : Option descriptor.Binding) : Costs (optional put_place (b.map place)) (70 + 1024 * Etag.StorageCost.optional Etag.StorageCost.bindCost b) := by
  cases b with
  | none => exact (costs_number (by decide)).mono (by omega)
  | some b => exact ((costs_number (by decide)).seq (costs_place b)).mono (by simp only [Etag.StorageCost.optional]; omega)

theorem costs_group (b : Option descriptor.Batch) : Costs (put_group (b.map group)) (170 + 1024 * Etag.StorageCost.optional Etag.StorageCost.batchCost b) := by
  cases b with
  | none => exact (costs_number (by decide)).mono (by omega)
  | some b =>
    have part : partly b.partial ≤ 2 ^ 64 := by cases b.partial <;> decide
    exact ((costs_number part).seq ((costs_word b.items).seq ((costs_parent b.parent).seq ((costs_many words (by decide) b.hoisted.val).seq
      ((costs_optional words b.item_id).seq (costs_word b.all_failed)))))).mono (by simp only [Etag.StorageCost.optional, Etag.StorageCost.batchCost]; omega)

theorem costs_spot (a : Option descriptor.Address) : Costs (put_spot (a.map spot)) (110 + 1024 * Etag.StorageCost.optional Etag.StorageCost.addr a) := by
  cases a with
  | none => exact (costs_number (by decide)).mono (by omega)
  | some a =>
    have op : standard a.operation ≤ 2 ^ 64 := by cases a.operation <;> decide
    exact ((costs_number op).seq ((costs_title a.resource_type).seq (costs_place a.binding))).mono (by simp only [Etag.StorageCost.optional, Etag.StorageCost.addr]; omega)

theorem costs_member (f : descriptor.WriteField) : Costs (member f) (210 + 1024 * Etag.StorageCost.field f) := by
  have child : (f.child.map (·.val + 1)).getD 0 ≤ 2 ^ 64 := by
    cases f.child with
    | none => decide
    | some i => exact i.bound
  exact ((costs_word f.name).seq ((costs_number child).seq ((costs_flag _).seq ((costs_flag _).seq ((costs_optional words f.oneof).seq
    (costs_optional costs_permission f.guard)))))).mono (by unfold Etag.StorageCost.field; omega)

theorem costs_body (w : Option descriptor.Writer) : Costs (put_body (w.map body)) (110 + 1024 * Etag.StorageCost.optional Etag.StorageCost.writerCost w) := by
  cases w with
  | none => exact (costs_number (by decide)).mono (by omega)
  | some w =>
    have op : write w.operation ≤ 2 ^ 64 := by cases w.operation <;> decide
    have rows : Costs (many (many member) (w.shape.messages.val.map (·.val))) (10 + 1024 * Etag.StorageCost.items Etag.StorageCost.rowCost w.shape.messages.val) := by
      rw [many_map]
      exact costs_many (fun r : alloc.vec.Vec descriptor.WriteField => costs_many costs_member (by decide) r.val) (by decide) _
    exact ((costs_number op).seq ((costs_flag _).seq ((costs_word w.body).seq ((costs_place w.binding).seq rows)))).mono (by
      simp only [Etag.StorageCost.optional, Etag.StorageCost.writerCost]; omega)

theorem costs_call (m : descriptor.Method) : Costs (put_call (call m)) (1024 + 1024 * Etag.StorageCost.method m) := by
  have eff : effect m.effect ≤ 2 ^ 64 := by cases m.effect <;> decide
  exact ((costs_title m.rpc).seq ((costs_referred m.input).seq ((costs_disposition m.disposition).seq ((costs_number eff).seq ((costs_flag _).seq
    ((costs_rules m.requirements.val).seq ((costs_optional costs_permission m.item_filter).seq ((costs_group m.batch).seq ((costs_spot m.address).seq
      (costs_body m.writer)))))))))).mono (by unfold Etag.StorageCost.method; omega)

theorem costs_kind (r : descriptor.Resource) : Costs (put_kind (kind r)) (70 + 1024 * Etag.StorageCost.resource r) :=
  ((costs_title r.resource_type).seq ((costs_word r.plural).seq (costs_patterns r.patterns))).mono (by
    unfold Etag.StorageCost.resource; omega)

/-! ## Types -/

/-- What a definition holds after its head. -/
def held : Definition → Script
  | .message _ fields => many put_field fields
  | .enumeration _ values => many put_value values
  | .missing => skip

theorem costs_field (c : descriptor.schema.Column) : Costs (put_field (field c)) (230 + 1024 * Etag.StorageCost.column c) := by
  have number_ : c.number.val ≤ 2 ^ 64 := Nat.le_trans (Nat.le_of_lt c.number.bound) (by decide)
  have kind_ : c.kind.val ≤ 2 ^ 64 := Nat.le_trans (Nat.le_of_lt c.kind.bound) (by decide)
  have flags : c.repeated.toNat * 8 + c.explicit.toNat * 4 + c.verify_utf8.toNat * 2 + c.delimited.toNat ≤ 2 ^ 64 := by
    cases c.repeated <;> cases c.explicit <;> cases c.verify_utf8 <;> cases c.delimited <;> decide
  exact ((costs_word c.name).seq ((costs_word c.json_name).seq ((costs_number number_).seq ((costs_number kind_).seq ((costs_number flags).seq
    ((costs_optional words c.real_oneof).seq (costs_optional (n := 104) (w := Etag.StorageCost.text) (fun t => (costs_referred t).mono (by omega)) c.type_name))))))).mono (by
      unfold Etag.StorageCost.column; omega)

theorem costs_value (v : Str × Std.I32) : Costs (put_value v) (30 + 1024 * Etag.StorageCost.value v) := by
  have small : (v.2.val % 4294967296).toNat ≤ 2 ^ 64 := by omega
  exact ((costs_word v.1).seq (costs_number small)).mono (by unfold Etag.StorageCost.value; omega)

theorem costs_head (n : Bytes) (d : Definition) {k : Nat} (h : Costs (held d) k) : Costs (definition n d) (64 + n.length + k) := by
  cases d with
  | message entry fields =>
    have mark : (if entry then 2 else 1) ≤ 2 ^ 64 := by cases entry <;> decide
    exact ((costs_number mark).seq ((costs_name n).seq h)).mono (by omega)
  | enumeration closed values =>
    have mark : (if closed then 4 else 3) ≤ 2 ^ 64 := by cases closed <;> decide
    exact ((costs_number mark).seq ((costs_name n).seq h)).mono (by omega)
  | missing => exact ((costs_number (by decide)).seq (costs_name n)).mono (by omega)

/-- What the schema pays for one type. -/
def paid (s : descriptor.schema.Schema) (n : Bytes) : Nat :=
  ((s.messages.val.find? fun m => m.name.bytes.val = n).map fun m => 1024 + 1024 * Etag.StorageCost.message m).getD 0 +
    ((s.enums.val.find? fun e => e.name.bytes.val = n).map fun e => 1024 + 1024 * Etag.StorageCost.enumeration e).getD 0

theorem costs_definition (s : descriptor.schema.Schema) (n : Bytes) : Costs (definition n (define s n)) (64 + n.length + paid s n) := by
  refine costs_head n _ ?_
  unfold define paid
  cases s.messages.val.find? fun m => m.name.bytes.val = n with
  | some m =>
    have := costs_many costs_field (by decide) m.fields.val
    simp only [held, many_map, Option.map_some, Option.getD_some]
    exact this.mono (by unfold Etag.StorageCost.message; omega)
  | none =>
    cases s.enums.val.find? fun e => e.name.bytes.val = n with
    | some e =>
      have := costs_many costs_value (by decide) e.values.val
      simp only [held, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none]
      exact this.mono (by unfold Etag.StorageCost.enumeration; omega)
    | none => exact costs_skip.mono (Nat.zero_le _)

/-- Each name finds its own item, so distinct names cost no more than all of the items. -/
theorem found_once {α : Type} (key : α → Bytes) (w : α → Nat) (xs : List α) {ts : List Bytes} (apart : ts.Nodup) :
    (ts.map fun t => ((xs.find? fun x => key x = t).map w).getD 0).sum ≤ (xs.map w).sum := by
  induction xs with
  | nil =>
    clear apart
    induction ts with
    | nil => simp
    | cons t ts ih => simpa using ih
  | cons x xs ih =>
    refine Nat.le_trans ?_ (Nat.add_le_add_left ih (w x))
    clear ih
    have none_ : ∀ ts : List Bytes, key x ∉ ts → (ts.map fun t => (((x :: xs).find? fun x => key x = t).map w).getD 0) = ts.map fun t => ((xs.find? fun x => key x = t).map w).getD 0 := by
      intro ts away
      refine List.map_congr_left fun t m => ?_
      have : key x ≠ t := fun e => away (e ▸ m)
      simp [this]
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ⟨fresh, rest⟩ := List.nodup_cons.mp apart
      by_cases e : key x = t
      · have same := none_ ts (e ▸ fresh)
        simp only [List.map_cons, List.sum_cons, same]
        simp only [List.find?_cons, e, decide_true, Option.map_some, Option.getD_some]; omega
      · have := ih rest
        simp only [List.map_cons, List.sum_cons]
        have skip_ : ((x :: xs).find? fun x => key x = t) = xs.find? fun x => key x = t := by simp [e]
        rw [skip_]; omega

theorem paid_once (s : descriptor.schema.Schema) {ts : List Bytes} (apart : ts.Nodup) : (ts.map (paid s)).sum ≤ 1024 * Etag.StorageCost.types s := by
  have scale {α : Type} (w : α → Nat) (xs : List α) : (xs.map fun x => 1024 + 1024 * w x).sum = 1024 * Etag.StorageCost.items w xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [Etag.StorageCost.items, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  have both (f g : Bytes → Nat) (ts : List Bytes) : (ts.map fun t => f t + g t).sum = (ts.map f).sum + (ts.map g).sum := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have one := found_once (fun m : descriptor.schema.Message => m.name.bytes.val) (fun m => 1024 + 1024 * Etag.StorageCost.message m) s.messages.val apart
  have two := found_once (fun m : descriptor.schema.Enum => m.name.bytes.val) (fun m => 1024 + 1024 * Etag.StorageCost.enumeration m) s.enums.val apart
  rw [scale] at one two
  refine Nat.le_trans (Nat.le_of_eq (both _ _ ts)) ?_
  unfold Etag.StorageCost.types
  exact Nat.le_trans (Nat.add_le_add one two) (by omega)

/-! ## Catalogs -/

/-- Reordered images are the images of the items reordered. -/
theorem reordered {α β : Type} (f : α → β) {ys zs : List β} (h : ys.Perm zs) : ∀ xs : List α, zs = xs.map f → ∃ ws : List α, ws.Perm xs ∧ ys = ws.map f := by
  induction h with
  | nil => exact fun xs e => ⟨[], by rw [List.map_eq_nil_iff.mp e.symm], rfl⟩
  | cons y _ ih =>
    intro xs e
    obtain ⟨x, rest, rfl, rfl, left⟩ := List.map_eq_cons_iff.mp e.symm
    obtain ⟨ws, p, rfl⟩ := ih rest left.symm
    exact ⟨x :: ws, p.cons x, rfl⟩
  | swap a b l =>
    intro xs e
    obtain ⟨x, rest, rfl, rfl, left⟩ := List.map_eq_cons_iff.mp e.symm
    obtain ⟨y, rest, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp left
    exact ⟨y :: x :: rest, .swap .., rfl⟩
  | trans _ _ one two =>
    intro xs e
    obtain ⟨ws, p, rfl⟩ := two xs e
    obtain ⟨vs, q, rfl⟩ := one ws rfl
    exact ⟨vs, q.trans p, rfl⟩

theorem items_perm {w : α → Nat} {xs ys : List α} (h : xs.Perm ys) : Etag.StorageCost.items w xs = Etag.StorageCost.items w ys := by
  unfold Etag.StorageCost.items; rw [h.length_eq, (h.map w).sum_nat]

theorem costs_interpretation {c : descriptor.Catalog} {rs ms} (hr : Ordered (·.type.bytes.val) (c.resources.val.map kind) rs)
    (hm : Ordered (·.rpc.bytes.val) (c.methods.val.map call) ms) :
    Costs (interpretation c.service rs ms) (50 + 1024 * (Etag.StorageCost.optional Etag.StorageCost.text c.service + Etag.StorageCost.items Etag.StorageCost.resource c.resources.val +
      Etag.StorageCost.items Etag.StorageCost.method c.methods.val)) := by
  obtain ⟨ws, p, rfl⟩ := reordered kind hr.1 _ rfl
  obtain ⟨vs, q, rfl⟩ := reordered call hm.1 _ rfl
  have one := costs_many costs_kind (by decide) ws
  have two := costs_many costs_call (by decide) vs
  rw [items_perm p] at one
  rw [items_perm q] at two
  unfold interpretation
  rw [many_map, many_map]
  exact ((costs_optional words c.service).seq (one.seq two)).mono (by omega)

theorem costs_ending {s : descriptor.schema.Schema} {names} (h : Ordered id (messages s) names) (b : Book) (room : b.texts.length + 20 + 1024 * Etag.StorageCost.types s ≤ 2 ^ 64) :
    (ending names b).1.length ≤ 20 + 1024 * Etag.StorageCost.types s := by
  obtain ⟨ws, p, rfl⟩ := reordered (fun m : descriptor.schema.Message => m.name.bytes.val) h.1 _ rfl
  have all := costs_many (s := fun m : descriptor.schema.Message => name m.name.bytes.val) (w := Etag.StorageCost.message) (n := 40)
    (fun m => (costs_name _).mono (by unfold Etag.StorageCost.message Etag.StorageCost.text; omega)) (by decide) ws
  rw [items_perm p] at all
  have zero := costs_number (n := 0) (by decide)
  unfold Etag.StorageCost.types at room ⊢
  unfold ending
  split
  · rw [many_map]
    have grows := weight_grows (((grows_number 0).seq (grows_many (fun m : descriptor.schema.Message => grows_name m.name.bytes.val) ws)) b).2
    have := (zero.seq all b (by omega)).1
    omega
  · have := (zero.seq costs_skip b (by omega)).1
    have grows := weight_grows (((grows_number 0).seq grows_skip) b).2
    omega

end AuthzProof.Canonical
