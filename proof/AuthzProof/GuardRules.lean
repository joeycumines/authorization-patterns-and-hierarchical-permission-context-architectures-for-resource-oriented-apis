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
def Segment (s : List Std.U8) (t : name.Text) : Prop :=
  ∃ c, Chars false s c ∧ c ≠ [] ∧ Utf8Valid t.val ∧
    t.val = if c = [(Star, true)] then [Tick, Star, Tick] else c.map (·.1)

inductive Path : List Std.U8 → List name.Text → Prop
  | last {s t} : Segment s t → Path s [t]
  | more {s t rest ts} : Segment s t → Path rest ts → Path (s ++ Dot :: rest) (t :: ts)

def Wild (t : name.Text) : Prop := t.val = [Star]

/-! ## Places in the resource -/

/-- Field `at_` of message type `i`. -/
def Holds (ms : List Members) (i at_ : Nat) (m : guards.Member) : Prop :=
  ∃ members, ms[i]? = some members ∧ members.val[at_]? = some m

def Names (t : name.Text) (m : guards.Member) : Prop := Wild t ∨ m.name = t

/-- Where the next segment is read: as a field of a message type, or as the key of an element of it. -/
inductive Place
  | message (i : Nat)
  | element (i : Nat)

def into (m : guards.Member) (c : Std.Usize) : Place := if m.collection then .element c.val else .message c.val

inductive Step (ms : List Members) : Place → name.Text → Place → Prop
  | key {i t} : Step ms (.element i) t (.message i)
  | field {i at_ m t c} : Holds ms i at_ m → Names t m → m.child = some c → Step ms (.message i) t (into m c)

/-- Where a path may stand after these segments. A wildcard leads to several places. -/
inductive Stands (ms : List Members) : List name.Text → Place → Prop
  | resource : ms ≠ [] → Stands ms [] (.message 0)
  | next {before p t q} : Stands ms before p → Step ms p t q → Stands ms (before ++ [t]) q

/-- The last of these segments named a singular field, which has no elements for a wildcard to match. -/
def Singular (ms : List Members) (before : List name.Text) : Prop :=
  ∃ init t i at_ m, before = init ++ [t] ∧ Stands ms init (.message i) ∧ Holds ms i at_ m ∧ Names t m ∧
    m.collection = false

/-- A path the grammar reads, with at most eight wildcards and none below a singular field. -/
def Valid (ms : List Members) (path : name.Text) : Prop :=
  ∃ ts, Path path.val ts ∧ (ts.filter (fun t => decide (Wild t))).length ≤ 8 ∧
    ∀ before t after, ts = before ++ t :: after → Wild t → ¬ Singular ms before

/-! ## What a path writes -/

/-- Setting field `at_` clears the writable field `other` of the same oneof. -/
def Clears (ms : List Members) (i at_ other : Nat) : Prop :=
  other ≠ at_ ∧ ∃ m o g, Holds ms i at_ m ∧ Holds ms i other o ∧ m.oneof = some g ∧ o.oneof = some g ∧
    o.output_only = false

/-- The rest of a path writes something from here. Naming an output-only field sets nothing; a name the
    message does not have still counts, so that no path escapes the guards above it. -/
inductive Writes (ms : List Members) (clears : Bool) : List name.Text → Place → Prop
  | ends {p} : Writes ms clears [] p
  | key {t rest i} : Writes ms clears rest (.message i) → Writes ms clears (t :: rest) (.element i)
  | unknown {t rest i} : (∀ at_ m, Holds ms i at_ m → ¬ Names t m) → Writes ms clears (t :: rest) (.message i)
  | sibling {t rest i at_ m other} : clears = true → Holds ms i at_ m → Names t m → m.output_only = false →
      Clears ms i at_ other → Writes ms clears (t :: rest) (.message i)
  | leaf {t rest i at_ m} : Holds ms i at_ m → Names t m → m.output_only = false → m.child = none →
      Writes ms clears (t :: rest) (.message i)
  | through {t rest i at_ m c} : Holds ms i at_ m → Names t m → m.output_only = false → m.child = some c →
      Writes ms clears rest (into m c) → Writes ms clears (t :: rest) (.message i)

/-- The path names field `at_` of message type `i`, and writes it or something inside it. -/
def Named (ms : List Members) (clears : Bool) (ts : List name.Text) (i at_ : Nat) : Prop :=
  ∃ before t after m, ts = before ++ t :: after ∧ Stands ms before (.message i) ∧ Holds ms i at_ m ∧ Names t m ∧
    m.output_only = false ∧ (m.child = none ∨ ∃ c, m.child = some c ∧ Writes ms clears after (into m c))

/-- The path sets a oneof field, and so clears field `at_` of message type `i`. -/
def Cleared (ms : List Members) (clears : Bool) (ts : List name.Text) (i at_ : Nat) : Prop :=
  clears = true ∧ ∃ before t after named m, ts = before ++ t :: after ∧ Stands ms before (.message i) ∧
    Holds ms i named m ∧ Names t m ∧ m.output_only = false ∧ Clears ms i named at_

/-- The path writes the whole of message type `i`: it ends there, or clears a field holding it. -/
def Fills (ms : List Members) (clears : Bool) (ts : List name.Text) (i : Nat) : Prop :=
  Stands ms ts (.message i) ∨ Stands ms ts (.element i) ∨
    ∃ k at_ m c, Cleared ms clears ts k at_ ∧ Holds ms k at_ m ∧ m.child = some c ∧ c.val = i

/-! ## What a request writes -/

def GoodMask (ms : List Members) (mask : List name.Text) : Prop := mask.length ≤ 1024 ∧ ∀ p ∈ mask, Valid ms p

section
variable (op : guards.Write) (ms : List Members) (s : guards.Selection)

/-- The populated fields are written: always by a Create, without a mask by an Update, and beside one by an upsert. -/
def Populates : Prop :=
  op = .Create ∨ (s.masks.val = [] ∧ op ≠ .Replace) ∨ (s.masks.val ≠ [] ∧ s.upsert = true)

def KnownPopulation : Prop :=
  ∃ ps, s.populated = some ps ∧ ps.val.length ≤ 10000 ∧ ∀ p ∈ ps.val, Valid ms p

/-- Every writable field is written. -/
def Everything : Prop :=
  (∃ mask ∈ s.masks.val, ¬ GoodMask ms mask.val) ∨
  (op ≠ .Create ∧ ∃ mask ∈ s.masks.val, ∃ p ∈ mask.val, Wild p) ∨
  (op = .Replace ∧ s.masks.val = []) ∨
  (Populates op s ∧ ¬ KnownPopulation ms s)

/-- The paths that count, and whether setting a oneof field through one clears the others. A Create
    ignores its masks, and has no earlier field to clear. -/
def Counts (p : name.Text) (clears : Bool) : Prop :=
  (op ≠ .Create ∧ clears = true ∧ ∃ mask ∈ s.masks.val, p ∈ mask.val) ∨
  (Populates op s ∧ clears = decide (op ≠ .Create) ∧ ∃ ps, s.populated = some ps ∧ p ∈ ps.val)

/-- Message types written as a whole, with every type below them. -/
inductive Whole : Nat → Prop
  | everything : Everything op ms s → Whole 0
  | filled {p clears ts i} : Counts op s p clears → Path p.val ts → Fills ms clears ts i → Whole i
  | inner {i at_ m c} : Whole i → Holds ms i at_ m → m.child = some c → Whole c.val

def Written (i at_ : Nat) : Prop :=
  Whole op ms s i ∨ ∃ p clears ts, Counts op s p clears ∧ Path p.val ts ∧
    (Named ms clears ts i at_ ∨ Cleared ms clears ts i at_)
end

/-- The first permission with each key. -/
noncomputable def firsts : List descriptor.Permission → List descriptor.Permission
  | [] => []
  | p :: ps => p :: (firsts ps).filter fun q => decide (q.key ≠ p.key)

/-- Every guard of the resource with the field it is on, in declaration order. -/
def declared (ms : List Members) : List ((Nat × Nat) × descriptor.Permission) :=
  ms.zipIdx.flatMap fun (members, i) =>
    members.val.zipIdx.filterMap fun (m, at_) => m.guard.map fun g => ((i, at_), g)

/-- What a write triggers: the guards on written fields, each key once, and whether a mask is malformed. -/
structure Triggered (w : guards.Writer) (s : guards.Selection) (r : guards.Writes) : Prop where
  guards : r.guards.val = firsts (((declared w.shape.messages.val).filter fun g =>
    decide (Written w.operation w.shape.messages.val s g.1.1 g.1.2)).map (·.2))
  invalid : r.invalid = true ↔ ∃ mask ∈ s.masks.val, ¬ GoodMask w.shape.messages.val mask.val

theorem Triggered.unique {w s a b} (ha : Triggered w s a) (hb : Triggered w s b) : a = b := by
  obtain ⟨ag, ai⟩ := a; obtain ⟨bg, bi⟩ := b
  have h : ai = bi := Bool.eq_iff_iff.mpr (ha.invalid.trans hb.invalid.symm)
  cases Slice.val_inj (ha.guards.trans hb.guards.symm); cases h; rfl

end AuthzProof.GuardRules
