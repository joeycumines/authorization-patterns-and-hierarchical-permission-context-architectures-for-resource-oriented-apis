module
public import AuthzProof.GuardsTotal
public import AuthzProof.Utf8

/-! Which guards a write triggers, and when its masks are malformed (§4.5).

    Nothing here runs. A path is read by a grammar, stands at places in the
    resource's message types, and writes the fields it can still reach. The
    guards are then those on written fields, in declaration order. -/

@[expose] public section
open Aeneas.Bounded authz
open scoped Classical

namespace AuthzProof.GuardRules
open GuardsTotal (Members)

def Tick : Std.U8 := ⟨96, by decide⟩
def Dot : Std.U8 := ⟨46, by decide⟩
def Star : Std.U8 := ⟨42, by decide⟩

/-! ## Mask paths -/

/-- The bytes a segment spells, each with whether it stood between backticks. A dot
    outside backticks ends a segment, so it is never part of one. -/
inductive Chars : Bool → List Std.U8 → List (Std.U8 × Bool) → Prop
  | done : Chars false [] []
  | tick {q s c} : Chars (!q) s c → Chars q (Tick :: s) c
  | byte {q b s c} : b ≠ Tick → (q = true ∨ b ≠ Dot) → Chars q s c → Chars q (b :: s) ((b, q) :: c)

/-- One segment. A star between backticks is a map key spelled `*`, not a wildcard, and keeps its backticks. -/
def Segment (s : List Std.U8) (t : Str) : Prop :=
  ∃ c, Chars false s c ∧ c ≠ [] ∧ Utf8Valid t.bytes.val ∧
    t.bytes.val = if c = [(Star, true)] then [Tick, Star, Tick] else c.map (·.1)

inductive Path : List Std.U8 → List Str → Prop
  | last {s t} : Segment s t → Path s [t]
  | more {s t rest ts} : Segment s t → Path rest ts → Path (s ++ Dot :: rest) (t :: ts)

def Wild (t : Str) : Prop := t.bytes.val = [Star]

/-! ## Places in the resource -/

/-- Field `at_` of message type `i`. -/
def Holds (ms : List Members) (i at_ : Nat) (m : descriptor.WriteField) : Prop :=
  ∃ members, ms[i]? = some members ∧ members.val[at_]? = some m

def Names (t : Str) (m : descriptor.WriteField) : Prop := Wild t ∨ m.name = t

/-- Where the next segment is read: as a field of a message type, or as the key of an element of it. -/
inductive Place
  | message (i : Nat)
  | element (i : Nat)

def into (m : descriptor.WriteField) (c : Std.Usize) : Place := if m.collection then .element c.val else .message c.val

inductive Step (ms : List Members) : Place → Str → Place → Prop
  | key {i t} : Step ms (.element i) t (.message i)
  | field {i at_ m t c} : Holds ms i at_ m → Names t m → m.child = some c → Step ms (.message i) t (into m c)

/-- Where a path may stand after these segments. A wildcard leads to several places. -/
inductive Stands (ms : List Members) : List Str → Place → Prop
  | resource : ms ≠ [] → Stands ms [] (.message 0)
  | next {before p t q} : Stands ms before p → Step ms p t q → Stands ms (before ++ [t]) q

/-- The last of these segments named a singular field, which has no elements for a wildcard to match. -/
def Singular (ms : List Members) (before : List Str) : Prop :=
  ∃ init t i at_ m, before = init ++ [t] ∧ Stands ms init (.message i) ∧ Holds ms i at_ m ∧ Names t m ∧
    m.collection = false

/-- A path the grammar reads, with at most eight wildcards and none below a singular field. -/
def Valid (ms : List Members) (path : Str) : Prop :=
  ∃ ts, Path path.bytes.val ts ∧ (ts.filter (fun t => decide (Wild t))).length ≤ 8 ∧
    ∀ before t after, ts = before ++ t :: after → Wild t → ¬ Singular ms before

/-! ## What a path writes -/

/-- Setting field `at_` clears the writable field `other` of the same oneof. -/
def Clears (ms : List Members) (i at_ other : Nat) : Prop :=
  other ≠ at_ ∧ ∃ m o g, Holds ms i at_ m ∧ Holds ms i other o ∧ m.oneof = some g ∧ o.oneof = some g ∧
    o.excluded = false

/-- The rest of a path writes something from here. Naming an excluded field sets nothing. A name
    the message does not have still counts, so that no path escapes the guards above it. -/
inductive Writes (ms : List Members) (clears : Bool) : List Str → Place → Prop
  | ends {p} : Writes ms clears [] p
  | key {t rest i} : Writes ms clears rest (.message i) → Writes ms clears (t :: rest) (.element i)
  | unknown {t rest i} : (∀ at_ m, Holds ms i at_ m → ¬ Names t m) → Writes ms clears (t :: rest) (.message i)
  | sibling {t rest i at_ m other} : clears = true → Holds ms i at_ m → Names t m → m.excluded = false →
      Clears ms i at_ other → Writes ms clears (t :: rest) (.message i)
  | leaf {t rest i at_ m} : Holds ms i at_ m → Names t m → m.excluded = false → m.child = none →
      Writes ms clears (t :: rest) (.message i)
  | through {t rest i at_ m c} : Holds ms i at_ m → Names t m → m.excluded = false → m.child = some c →
      Writes ms clears rest (into m c) → Writes ms clears (t :: rest) (.message i)

/-- The path names field `at_` of message type `i`, and writes it or something inside it. -/
def Named (ms : List Members) (clears : Bool) (ts : List Str) (i at_ : Nat) : Prop :=
  ∃ before t after m, ts = before ++ t :: after ∧ Stands ms before (.message i) ∧ Holds ms i at_ m ∧ Names t m ∧
    m.excluded = false ∧ (m.child = none ∨ ∃ c, m.child = some c ∧ Writes ms clears after (into m c))

/-- The path sets a oneof field, and so clears field `at_` of message type `i`. -/
def Cleared (ms : List Members) (clears : Bool) (ts : List Str) (i at_ : Nat) : Prop :=
  clears = true ∧ ∃ before t after named m, ts = before ++ t :: after ∧ Stands ms before (.message i) ∧
    Holds ms i named m ∧ Names t m ∧ m.excluded = false ∧ Clears ms i named at_

/-- The path writes the whole of message type `i`: it ends there, or clears a field holding it. -/
def Fills (ms : List Members) (clears : Bool) (ts : List Str) (i : Nat) : Prop :=
  Stands ms ts (.message i) ∨ Stands ms ts (.element i) ∨
    ∃ k at_ m c, Cleared ms clears ts k at_ ∧ Holds ms k at_ m ∧ m.child = some c ∧ c.val = i

/-! ## What a request writes -/

/-- What a request says about one write: the fields it populates, every mask
    that applies to it and whether it may create the resource. -/
structure Asked where
  populated : Option (alloc.vec.Vec Str)
  masks : List (alloc.vec.Vec Str)
  upsert : Bool

/-- A batch's own mask applies to each of its writes, beside the write's own. -/
def _root_.authz.guards.Selection.asked (s : guards.Selection) (shared : Option (alloc.vec.Vec Str)) : Asked :=
  ⟨s.populated, shared.toList ++ s.masks.val, s.upsert⟩

def GoodMask (ms : List Members) (mask : List Str) : Prop := mask.length ≤ 1024 ∧ ∀ p ∈ mask, Valid ms p

section
variable (op : descriptor.Write) (ms : List Members) (s : Asked)

/-- The populated fields are written: always by a Create, without a mask by an Update, and beside one by an upsert. -/
def Populates : Prop :=
  op = .Create ∨ (s.masks = [] ∧ op ≠ .Replace) ∨ (s.masks ≠ [] ∧ s.upsert = true)

def KnownPopulation : Prop :=
  ∃ ps, s.populated = some ps ∧ ps.val.length ≤ 10000 ∧ ∀ p ∈ ps.val, Valid ms p

/-- Every writable field is written. -/
def Everything : Prop :=
  (∃ mask ∈ s.masks, ¬ GoodMask ms mask.val) ∨
  (op ≠ .Create ∧ ∃ mask ∈ s.masks, ∃ p ∈ mask.val, Wild p) ∨
  (op = .Replace ∧ s.masks = []) ∨
  (Populates op s ∧ ¬ KnownPopulation ms s)

/-- The paths that count, and whether setting a oneof field through one clears the others. A Create
    ignores its masks, and has no earlier field to clear. -/
def Counts (p : Str) (clears : Bool) : Prop :=
  (op ≠ .Create ∧ clears = true ∧ ∃ mask ∈ s.masks, p ∈ mask.val) ∨
  (Populates op s ∧ clears = decide (op ≠ .Create) ∧ ∃ ps, s.populated = some ps ∧ p ∈ ps.val)

/-- Message types written as a whole, with every type below them. -/
inductive Whole : Nat → Prop
  | everything : Everything op ms s → Whole 0
  | filled {p clears ts i} : Counts op s p clears → Path p.bytes.val ts → Fills ms clears ts i → Whole i
  | inner {i at_ m c} : Whole i → Holds ms i at_ m → m.child = some c → Whole c.val

def Written (i at_ : Nat) : Prop :=
  Whole op ms s i ∨ ∃ p clears ts, Counts op s p clears ∧ Path p.bytes.val ts ∧
    (Named ms clears ts i at_ ∨ Cleared ms clears ts i at_)
end

/-- The first permission with each key. -/
noncomputable def firsts : List descriptor.Permission → List descriptor.Permission
  | [] => []
  | p :: ps => p :: (firsts ps).filter fun q => decide (q.key ≠ p.key)

/-- A shape's writable fields in declaration order. -/
def writable (ms : List Members) : List ((Nat × Nat) × descriptor.WriteField) :=
  ms.zipIdx.flatMap fun (members, i) =>
    members.val.zipIdx.filterMap fun (m, at_) =>
      if m.excluded then none else some ((i, at_), m)

theorem mem_writable_iff {ms : List Members} {i j m} :
    ((i, j), m) ∈ writable ms ↔ Holds ms i j m ∧ m.excluded = false := by
  constructor
  · intro mem
    obtain ⟨⟨row, r⟩, row_mem, hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨field, c⟩, field_mem, eq⟩ := List.mem_filterMap.mp hit
    by_cases skip : field.excluded = true
    · simp [skip] at eq
    · simp only [ite_eq_right skip, Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
      exact ⟨⟨row, List.mem_zipIdx_iff_getElem?.mp row_mem, List.mem_zipIdx_iff_getElem?.mp field_mem⟩,
        Bool.eq_false_iff.mpr skip⟩
  · rintro ⟨⟨row, row_at, field_at⟩, kept⟩
    exact List.mem_flatMap.mpr ⟨(row, i), List.mem_zipIdx_iff_getElem?.mpr row_at, List.mem_filterMap.mpr
      ⟨(m, j), List.mem_zipIdx_iff_getElem?.mpr field_at, by simp [kept]⟩⟩

/-- Every writable guard of the resource with the field it is on, in declaration order. -/
def declared (ms : List Members) : List ((Nat × Nat) × descriptor.Permission) :=
  (writable ms).filterMap fun (at_, m) => m.guard.map fun g => (at_, g)

/-- The effective written cells, including cells with no guard. -/
noncomputable def effective (op : descriptor.Write) (ms : List Members) (s : Asked) :
    List (Nat × Nat) :=
  ((writable ms).filter fun f => decide (Written op ms s f.1.1 f.1.2)).map (·.1)

/-- A cell is selected exactly when the write reaches it and the shape does not exclude it. -/
theorem mem_effective_iff {op ms s i j} :
    (i, j) ∈ effective op ms s ↔
      Written op ms s i j ∧ ∃ m, Holds ms i j m ∧ m.excluded = false := by
  constructor
  · intro mem
    obtain ⟨⟨_, m⟩, hit, rfl⟩ := List.mem_map.mp mem
    obtain ⟨field, reached⟩ := List.mem_filter.mp hit
    exact ⟨of_decide_eq_true reached, m, mem_writable_iff.mp field⟩
  · rintro ⟨reached, m, field⟩
    exact List.mem_map.mpr ⟨((i, j), m), List.mem_filter.mpr
      ⟨mem_writable_iff.mpr field, decide_eq_true reached⟩, rfl⟩

/-- The effective fields, their guards (each key once), and whether a mask is malformed. -/
structure Triggered (w : descriptor.Writer) (s : Asked) (r : guards.Writes) : Prop where
  guards : r.guards.val = firsts (((declared w.shape.messages.val).filter fun g =>
    decide (Written w.operation w.shape.messages.val s g.1.1 g.1.2)).map (·.2))
  fields : (r.fields.val.map fun (i, j) => (i.val, j.val)) = effective w.operation w.shape.messages.val s
  invalid : r.invalid = true ↔ ∃ mask ∈ s.masks, ¬ GoodMask w.shape.messages.val mask.val

theorem Triggered.mem_fields_iff {w s r} (h : Triggered w s r) (i j : Std.Usize) :
    (i, j) ∈ r.fields.val ↔ Written w.operation w.shape.messages.val s i.val j.val ∧
      ∃ m, Holds w.shape.messages.val i.val j.val m ∧ m.excluded = false := by
  rw [← mem_effective_iff, ← h.fields]
  constructor
  · exact List.mem_map_of_mem
  · intro hit
    obtain ⟨⟨i', j'⟩, mem, same⟩ := List.mem_map.mp hit
    obtain ⟨a, b⟩ := Prod.mk.inj same
    exact UScalar.val_inj a ▸ UScalar.val_inj b ▸ mem

theorem Triggered.unique {w s a b} (ha : Triggered w s a) (hb : Triggered w s b) : a = b := by
  obtain ⟨ag, af, ai⟩ := a; obtain ⟨bg, bf, bi⟩ := b
  have same := ha.fields.trans hb.fields.symm
  have injective : ∀ xs ys : List (Std.Usize × Std.Usize),
      (xs.map fun (i, j) => (i.val, j.val)) = (ys.map fun (i, j) => (i.val, j.val)) → xs = ys := by
    intro xs
    induction xs with
    | nil => intro ys h; simpa using h
    | cons x xs ih =>
      rintro (_ | ⟨y, ys⟩) h
      · simp at h
      · simp only [List.map_cons, List.cons.injEq] at h
        have head := Prod.ext (UScalar.val_inj (congrArg Prod.fst h.1)) (UScalar.val_inj (congrArg Prod.snd h.1))
        rw [head, ih ys h.2]
  have fg : af = bf := Slice.val_inj (injective _ _ same)
  have h : ai = bi := Bool.eq_iff_iff.mpr (ha.invalid.trans hb.invalid.symm)
  cases Slice.val_inj (ha.guards.trans hb.guards.symm); cases fg; cases h; rfl

end AuthzProof.GuardRules
