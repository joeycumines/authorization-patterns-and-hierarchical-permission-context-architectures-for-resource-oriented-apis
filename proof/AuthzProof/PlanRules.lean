module
public import AuthzProof.GuardRules
public import AuthzProof.ServerLaws
public import AuthzProof.RequestPaths
public import AuthzProof.Hierarchy
public import AuthzProof.Scan
public import AuthzProof.ServerHelpers
public import AuthzProof.Utf8

/-! What a decoded request asks for: the checks of the operation and of each item (§4.1 to §4.3).

    A path reads a value, a value names an address, and a requirement or a guard checks it there.
    Nothing here runs, and nothing mentions how the library collects the checks. -/

@[expose] public section
open Aeneas.Bounded authz
open scoped Classical

namespace AuthzProof.PlanRules
open RequestPaths (named children child visit)
open GuardRules (Dot Triggered)
open Scan (First)
open Hierarchy (Binds above)

/-- The two lists match, position by position. -/
def Each (R : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  xs.length = ys.length ∧ ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → R x y

/-! ## Text -/

abbrev Bytes := List Std.U8

def Open : Std.U8 := ⟨91, by decide⟩
def Brackets : Bytes := [Open, ⟨93, by decide⟩]
def Dash : Std.U8 := ⟨45, by decide⟩

/-- Bytes that are not text say nothing. -/
noncomputable def clean (s : Bytes) : Bytes := if Utf8Valid s then s else []

/-- The pieces between separators. -/
def cut (sep : Std.U8) : Bytes → List Bytes
  | [] => [[]]
  | b :: s => if b = sep then [] :: cut sep s else (cut sep s).modifyHead (b :: ·)

/-- What stands before and after the first occurrence of `sub`. -/
def around (sub : Bytes) : Bytes → Option (Bytes × Bytes)
  | [] => if sub = [] then some ([], []) else none
  | b :: s => if sub.isPrefixOf (b :: s) then some ([], (b :: s).drop sub.length)
    else (around sub s).map fun (h, t) => (b :: h, t)

/-! ## Declared paths

    `requests[].widget.name` is the field `widget.name` of each item of `requests`. -/

noncomputable def parts (path : Bytes) : List Bytes := (cut Dot path).filter fun s => decide (Utf8Valid s)

/-- The fields a path goes through. -/
noncomputable def segments (path : Bytes) : List Bytes :=
  (parts path).map fun s => if Brackets.isSuffixOf s then s.take (s.length - 2) else s

/-- The repeated field whose items a path reads, if it reads items. -/
noncomputable def container (path : Bytes) : Option Bytes :=
  ((around Brackets path).map fun (h, _) => if h.getLast? = some Dot then h.dropLast else h).filter
    fun s => decide (Utf8Valid s)

/-- The path from an item. It is empty when the item itself is the value. -/
noncomputable def inner (path items : Bytes) : Bytes :=
  match around (items ++ Brackets) path with
  | none => path
  | some (_, rest) => clean (if rest.head? = some Dot then rest.tail else rest)

/-! ## Values a message holds -/

section
variable (m : request.Message)

def top : Std.Usize := ⟨0, by decide⟩

def fieldAt (r : Std.Usize) (n : Bytes) : Option request.Field := (m.rows.val[r.val]?).bind (named · n)

/-- The one text a field holds. -/
noncomputable def text (f : request.Field) : Bytes :=
  match f.values.val with
  | [.Bytes b] => clean b.val
  | _ => []

/-- A field holding the one value true. -/
def yes (f : request.Field) : Bool :=
  match f.values.val with
  | [.Word w] => decide (w.val ≠ 0)
  | _ => false

/-- Every field a path leads to from a row. -/
def fields (start : Std.Usize) (path : List Bytes) : List request.Field :=
  match path.getLast? with
  | none => []
  | some n => (path.dropLast.foldl (fun rows n => rows.flatMap (visit m n false)) [start]).filterMap (fieldAt m · n)

/-- The text a path supplies. A path to several fields, or to none, supplies nothing. A declared path
    always has a segment; the first case only completes the rule. -/
noncomputable def supplied (start : Std.Usize) (path : Bytes) : Bytes :=
  match if segments path = [] then (fieldAt m start path).toList else fields m start (segments path) with
  | [f] => text f
  | _ => []

noncomputable def holds (start : Std.Usize) (path : Bytes) : Bool := (fields m start (segments path)).any yes

def flag (n : Bytes) : Bool := (fieldAt m top n).any yes

/-- The message a singular field holds. -/
def held (f : request.Field) : Option Std.Usize := f.values.val.head?.bind child

def enter : Std.Usize → List Bytes → Option Std.Usize
  | r, [] => some r
  | r, n :: ns => ((fieldAt m r n).bind held).bind fun c => enter c ns

/-- The items of a repeated field, which may stand inside singular messages. -/
noncomputable def listed (items : Bytes) : List request.Value :=
  match (parts items).getLast? with
  | none => []
  | some n => ((enter m top (parts items).dropLast).bind (fieldAt m · n)).elim [] (·.values.val)

noncomputable def itemRow (items : Bytes) (i : Nat) : Option Std.Usize := ((listed m items)[i]?).bind child

/-! ## Batches -/

def requests : Bytes := (utf8% "requests").bytes.val

def Standard (d : descriptor.Method) (o : descriptor.Standard) : Prop := ∃ a, d.address = some a ∧ a.operation = o

variable (d : descriptor.Method)

def Hoists (n : Bytes) : Prop := ∃ b, d.batch = some b ∧ ∃ h ∈ b.hoisted.val, h.val = n

/-- The batch's own path whose value also counts for an item's `path`. -/
noncomputable def hoisted (path : Bytes) : Option Bytes :=
  (container path).bind fun items =>
    if (∃ b, d.batch = some b ∧ b.items.val = items) ∧
      ∃ n, n = (inner path items).takeWhile (fun b => decide (b ≠ Dot ∧ b ≠ Open)) ∧ Utf8Valid n ∧ Hoists d n
    then some (inner path items) else none

/-- A condition of an item holds when the item or the batch says so. -/
noncomputable def active (c : Option name.Text) (i : Nat) : Bool :=
  c.elim true fun path =>
    match container path.val with
    | none => holds m top path.val
    | some items => (hoisted d path.val).any (holds m top) || (itemRow m items i).any (holds m · (inner path.val items))

/-- An empty batch is given one item that names nothing, to learn which permissions its items would need. -/
noncomputable def count (items : Bytes) : Nat :=
  if (∃ b, d.batch = some b ∧ b.items.val = items) ∧ listed m items = [] then 1 else (listed m items).length

def Empty : Prop := ∃ b, d.batch = some b ∧ listed m b.items.val = []

/-- Only a BatchCreate item inherits, and only where the batch declares a parent. -/
def Inherits (b : descriptor.Binding) : Prop :=
  Standard d .BatchCreate ∧ (∃ x p, d.batch = some x ∧ x.parent = some p) ∧
    ∃ p, b.target = .Parent p ∧ p.val = (utf8% "requests[].parent").bytes.val

/-- What the item itself supplies. -/
noncomputable def own (items : Bytes) (i : Nat) (path : Bytes) : Bytes :=
  if inner path items = [] then
    match (listed m items)[i]? with
    | some (.Bytes b) => clean b.val
    | _ => []
  else (itemRow m items i).elim [] (supplied m · (inner path items))

/-- The names an item is checked against: a different one the batch hoists, then its own. -/
noncomputable def names (b : descriptor.Binding) (items : Bytes) (i : Nat) (path : Bytes) : List Bytes :=
  let mine := own m items i path
  let above := (hoisted d path).elim [] (supplied m top)
  let first := if above ≠ [] ∧ above ≠ mine then [above] else []
  let mine := if mine = [] ∧ Inherits d b then (fieldAt m top (utf8% "parent").bytes.val).elim [] text else mine
  if mine ≠ [] ∨ first = [] then first ++ [mine] else first

/-! ## Addresses -/

/-- What an indirect name stands for so far. -/
structure Going where
  written : List Bytes
  segments : List Bytes
  indirect : Bool
  missing : Option Nat

def spelled (n : name.Name) : List Bytes := n.segments.val.map Slice.val

/-- One more segment, from the outside in. A prefix may be listed as written or under what it stands for.
    After one that stands for nothing, segments stay as written. -/
def turn (aliases : List alias.Alias) (g : Going) (s : Bytes) : Going :=
  let written := g.written ++ [s]
  let segments := g.segments ++ [s]
  if g.missing.isSome then ⟨written, segments, g.indirect, g.missing⟩ else
  match aliases.find? fun a => decide (spelled a.supplied = written ∨ spelled a.supplied = segments) with
  | none => ⟨written, segments, g.indirect, none⟩
  | some a => match a.resolved with
    | some n => ⟨written, spelled n, true, none⟩
    | none => ⟨written, segments, true, some g.segments.length⟩

def resolved (aliases : List alias.Alias) (xs : List Bytes) : Going := xs.foldl (turn aliases) ⟨[], [], false, none⟩

/-- One segment in a pattern. `-` keeps an open variable open, and anything else is taken as it stands. -/
def Narrow (wild : List name.Text) (a : domain.Atom) (s : Bytes) (o : domain.Atom) : Prop :=
  (s = [Dash] ∧ o = a ∧ ∃ v ∈ wild, a = .Id v) ∨
  (s ≠ [Dash] ∧ Segment s ∧ (∀ l, a = .Literal l → l.val = s) ∧ ∃ t : name.Text, t.val = s ∧ o = .Literal t)

def Narrows (wild : List name.Text) (p : domain.Pattern) (xs : List Bytes) (q : domain.Pattern) : Prop :=
  Each (fun (a, s) o => Narrow wild a s o) (p.atoms.val.zip xs) q.atoms.val ∧ p.atoms.val.length = xs.length

def Root (a : request.Address) : Prop := ∃ n : name.Name, a = .Concrete n ∧ n.segments.val = []

/-- Where a direct name stands among the binding's patterns. Only a parent field may name the service root,
    by being empty, and only where the root is one of its patterns. -/
def Located (b : descriptor.Binding) (s : Bytes) (a : request.Address) : Prop :=
  if 65536 < s.length then a = .Unbound else
  if s = [] then
    if (∃ p, b.target = .Parent p) ∧ ∃ p ∈ b.patterns.val, p.atoms.val = [] then Root a else a = .Unbound else
  if ∃ n, Spells s n then
    ∃ n, Spells s n ∧ if ∃ p ∈ b.patterns.val, Binds p n then a = .Concrete n else a = .Unbound else
  if ∃ p ∈ b.patterns.val, ∃ q, Narrows b.wildcard_variables.val p (cut Slash s) q then
    ∃ p q, First (fun p => ∃ q, Narrows b.wildcard_variables.val p (cut Slash s) q) b.patterns.val p ∧
      Narrows b.wildcard_variables.val p (cut Slash s) q ∧ a = .Wildcard q
  else a = .Unbound

/-- The siblings an unresolved ID could be, in one pattern. -/
def Siblings (xs : List Bytes) (k : Nat) (p q : domain.Pattern) : Prop :=
  ∃ v, p.atoms.val[k]? = some (.Id v) ∧ Narrows [v] p (xs.set k [Dash]) q

/-- What a name with an unresolved segment could address: a sibling there, or anything when it is elsewhere. -/
def Possible (b : descriptor.Binding) (xs : List Bytes) (k : Nat) (a : request.Address) : Prop :=
  if ∃ (i : Nat) (s : Bytes), xs[i]? = some s ∧ i ≠ k ∧ ¬ Segment s then a = .Unbound else
  ∃ ranges, a = .Missing ranges ∧
    if ∃ p ∈ b.patterns.val, ∃ q, Siblings xs k p q then
      Each (Siblings xs k) (b.patterns.val.filter fun p => decide (∃ q, Siblings xs k p q)) ranges.val
    else ranges.val = b.patterns.val

def Up (p q : domain.Pattern) : Prop := q.atoms.val = above p.atoms.val

/-- The parent of an address, where the binding's patterns have one. -/
def Parent (ps : List domain.Pattern) : request.Address → request.Address → Prop
  | .Concrete n, a => ∃ p : name.Name, p.segments.val = above n.segments.val ∧
      if ∃ q ∈ ps, ∃ u, Up q u ∧ Binds u p then a = .Concrete p else a = .Unbound
  | .Wildcard q, a => if above q.atoms.val = [] then a = .Unbound else ∃ u, Up q u ∧ a = .Wildcard u
  | .Missing rs, a => ∃ us, a = .Missing us ∧ Each Up rs.val us.val
  | .Unbound, a => a = .Unbound

/-- What a binding checks, given where the name its field holds stands. -/
def Targets (b : descriptor.Binding) (n a : request.Address) : Prop :=
  match b.target with
  | .Root => Root a
  | .ParentOf _ => Parent b.patterns.val n a
  | .Resource _ | .Parent _ => a = n

/-- The address a supplied text stands for, and whether it was written indirectly. -/
def Addressed (aliases : List alias.Alias) (b : descriptor.Binding) (s : Bytes) (indirect : Bool)
    (a : request.Address) : Prop :=
  ∃ n, Targets b n a ∧
    if aliases = [] ∨ 256 < (cut Slash s).length then indirect = false ∧ Located b s n else
    let r := resolved aliases (cut Slash s)
    indirect = r.indirect ∧
      match r.missing with
      | none => Located b (List.intercalate [Slash] r.segments) n
      | some k => Possible b r.segments k n

/-! ## Checks -/

/-- One permission to check, and what for. -/
inductive Want
  /-- At the service root. -/
  | root (p : descriptor.Permission)
  /-- On what a binding makes of a supplied name. -/
  | named (b : descriptor.Binding) (p : descriptor.Permission) (s : Bytes)
  /-- On no target at all, which satisfies no requirement. -/
  | nothing (b : descriptor.Binding) (p : descriptor.Permission)

def Want.permission : Want → descriptor.Permission
  | .root p | .named _ p _ | .nothing _ p => p

/-- A check is the one wanted. What its refusal reports is settled for all of them together. -/
def Checks (aliases : List alias.Alias) (w : Want) (c : request.Check) : Prop :=
  c.permission = w.permission ∧
  match w with
  | .root _ => c.target = .Root ∧ c.supplied.val = [] ∧ c.indirect = false ∧ Root c.address
  | .named b _ s => c.target = b.target ∧ c.supplied.val = s ∧ Addressed aliases b s c.indirect c.address
  | .nothing b _ => c.target = b.target ∧ c.supplied.val = [] ∧ c.indirect = false ∧ c.address = .Unbound

/-- The checks made, in order. An upsert of an indirect name is refused by the method's own permission, so
    that neither its parent nor a guard shows that the name resolved (§4.3). -/
def Made (aliases : List alias.Alias) (upsert : Prop) (ws : List Want) (cs : List request.Check) : Prop :=
  Each (Checks aliases) ws cs ∧
    ∀ c ∈ cs, c.reported = if upsert ∧ ∃ x ∈ cs, x.indirect = true then ServerHelpers.methodKeySpec d else c.permission.key

def pathOf : descriptor.Target → Option name.Text
  | .Root => none
  | .Resource p | .Parent p | .ParentOf p => some p

/-- The repeated field a per-item binding expands. -/
noncomputable def itemsOf (b : descriptor.Binding) : Bytes :=
  ((pathOf b.target).bind fun p => container p.val).getD requests

/-- What a binding of the request itself checks. -/
noncomputable def direct (b : descriptor.Binding) (p : descriptor.Permission) : Want :=
  match pathOf b.target with
  | none => .root p
  | some path => .named b p (supplied m top path.val)

/-- What a requirement checks for the operation. One on items that has none to check is never satisfied. -/
noncomputable def ofOperation (r : descriptor.Requirement) : List Want :=
  if active m d r.condition 0 = false then []
  else if r.binding.per_item = false then [direct m r.binding r.permission]
  else if count m d (itemsOf r.binding) = 0 then [.nothing r.binding r.permission]
  else []

/-- What a requirement checks for one item. -/
noncomputable def ofItem (i : Nat) (r : descriptor.Requirement) : List Want :=
  if r.binding.per_item = true ∧ i < count m d (itemsOf r.binding) ∧ active m d r.condition i = true then
    match pathOf r.binding.target with
    | none => [.root r.permission]
    | some path => (names m d r.binding (itemsOf r.binding) i path.val).map (.named r.binding r.permission)
  else []

/-! ## The fields a write populates (§4.5) -/

/-- A populated message still to be read: its row, its type in the resource's shape, and the path to it. -/
structure Populated where
  row : Std.Usize
  message : Nat
  path : Bytes

/-- What a populated field writes: its own path, or whatever the message in it populates. A collection is
    written as a whole. An empty message writes nothing, unless it selects itself in a oneof. -/
noncomputable def populates (w : guards.Writer) (x : Populated) (f : request.Field) : Option (Populated ⊕ Bytes) :=
  if f.populated = false then none else
  ((w.shape.messages.val[x.message]?).bind fun ms => ms.val.find? fun k => decide (k.name = f.name)).bind fun k =>
  if k.output_only then none else
  let path := clean (if x.path = [] then f.name.val else x.path ++ Dot :: f.name.val)
  match if k.collection then none else k.child.bind fun c => (held f).map (c, ·) with
  | none => some (.inr path)
  | some (c, r) =>
    if ((m.rows.val[r.val]?).elim [] (·.fields.val)).any (·.populated) then some (.inl ⟨r, c.val, path⟩)
    else if k.oneof.isSome then some (.inr path) else none

noncomputable def within (w : guards.Writer) (x : Populated) : List (Populated ⊕ Bytes) :=
  ((m.rows.val[x.row.val]?).elim [] (·.fields.val)).filterMap (populates m w x)

/-- The messages read, outermost first, when these are waiting. -/
inductive Read (w : guards.Writer) : List Populated → List Populated → Prop
  | done : Read w [] []
  | next {x rest seen} : Read w (rest ++ (within m w x).filterMap Sum.getLeft?) seen → Read w (x :: rest) (x :: seen)

/-- The repeated field a write's items stand in. -/
noncomputable def bodyItems (w : guards.Writer) : Bytes := (container w.body.val).getD requests

/-- The resource a write stores, if the request has one. -/
noncomputable def stored (w : guards.Writer) (i : Nat) : Option Std.Usize :=
  if w.binding.per_item then
    (itemRow m (bodyItems w) i).bind fun r => enter m r (segments (inner w.body.val (bodyItems w)))
  else enter m top (segments w.body.val)

/-- The paths of a field mask. -/
noncomputable def mask (f : request.Field) : Option (List Bytes) :=
  if children f = [] then none else
  some <| (children f).flatMap fun r => ((fieldAt m r (utf8% "paths").bytes.val).elim [] (·.values.val)).filterMap
    fun | .Bytes b => if Utf8Valid b.val then some b.val else none
        | _ => none

def updateMask : Bytes := (utf8% "update_mask").bytes.val
def allowMissing : Bytes := (utf8% "allow_missing").bytes.val

/-- A field of the write's own request. -/
noncomputable def ofWrite (w : guards.Writer) (i : Nat) (n : Bytes) : Option request.Field :=
  if w.binding.per_item then (itemRow m (bodyItems w) i).bind (fieldAt m · n) else fieldAt m top n

/-- Either level asking for an upsert makes the write one. -/
noncomputable def upserts (w : guards.Writer) (i : Nat) : Bool :=
  (ofWrite m w i allowMissing).any yes || (decide (Hoists d allowMissing) && flag m allowMissing)

/-- What a write says it writes. A batch's mask counts for each item beside the item's own. -/
def Selects (w : guards.Writer) (i : Nat) (s : guards.Selection) : Prop :=
  (∃ ps, s.populated = some ps ∧ match stored m w i with
    | none => ps.val = []
    | some r => ∃ seen, Read m w [⟨r, 0, []⟩] seen ∧
        ps.val.map Slice.val = seen.flatMap fun x => (within m w x).filterMap Sum.getRight?) ∧
  s.masks.val.map (fun ps => ps.val.map Slice.val) = ((ofWrite m w i updateMask).bind (mask m)).toList ++
    (if Hoists d updateMask then (fieldAt m top updateMask).bind (mask m) else none).toList ∧
  s.upsert = upserts m d w i

/-- How many writes a method makes. -/
noncomputable def writes (w : guards.Writer) : Nat := if w.binding.per_item then count m d (bodyItems w) else 1

/-- The names a write's guards are checked against: those a requirement on its target would be. -/
noncomputable def writeNames (w : guards.Writer) (i : Nat) : List Bytes :=
  match pathOf w.binding.target with
  | none => [[]]
  | some path => if w.binding.per_item then names m d w.binding (bodyItems w) i path.val else [supplied m top path.val]

/-- What the triggered guards check: the resource, and its parent too when an update may create it. -/
noncomputable def ofGuards (w : guards.Writer) (i : Nat) (gs : List descriptor.Permission) : List Want :=
  (writeNames m d w i).flatMap fun s => gs.flatMap fun g =>
    .named w.binding g s ::
      match w.binding.target with
      | .Resource p => if upserts m d w i = true ∧ w.operation ≠ .Create then
          [.named { w.binding with target := .ParentOf p } g s] else []
      | _ => []

/-- What each write triggers. -/
def Triggers (t : Nat → guards.Writes) : Prop :=
  ∀ w, d.writer = some w → ∀ i < writes m d w, ∃ s, Selects m d w i s ∧ Triggered w s (t i)

/-- The guards a write of the request itself, or of item `i`, adds. -/
noncomputable def guarded (t : Nat → guards.Writes) (each : Bool) (i : Nat) : List Want :=
  d.writer.elim [] fun w =>
    if w.binding.per_item = each ∧ i < writes m d w then ofGuards m d w i (t i).guards.val else []

/-- A write of the request itself, or of item `i`, is malformed. -/
def Malformed (t : Nat → guards.Writes) (each : Bool) (i : Nat) : Prop :=
  ∃ w, d.writer = some w ∧ w.binding.per_item = each ∧ i < writes m d w ∧ (t i).invalid = true

/-! ## Items -/

noncomputable def operationWants (t : Nat → guards.Writes) : List Want :=
  d.requirements.val.flatMap (ofOperation m d) ++ guarded m d t false 0

noncomputable def itemWants (t : Nat → guards.Writes) (i : Nat) : List Want :=
  d.requirements.val.flatMap (ofItem m d i) ++ guarded m d t true i

/-- The names an AIP batch gives its items, whatever its permissions. -/
noncomputable def addressed : Option descriptor.Binding :=
  d.address.bind fun a => if a.binding.per_item = true ∧ d.requirements.val ≠ [] then some a.binding else none

/-- Item `i` is spoken of: checked, written, named, or listed by the batch. -/
def Present (t : Nat → guards.Writes) (i : Nat) : Prop :=
  (∃ r ∈ d.requirements.val, r.binding.per_item = true ∧ i < count m d (itemsOf r.binding)) ∨
  guarded m d t true i ≠ [] ∨ Malformed m d t true i ∨
  (∃ b, d.batch = some b ∧ i < count m d b.items.val) ∨
  ∃ b, addressed d = some b ∧ i < count m d (itemsOf b)

/-- The address an item's own name gives it. -/
def ItemAddress (aliases : List alias.Alias) (i : Nat) (o : Option request.Address) : Prop :=
  match addressed d with
  | none => o = none
  | some b => if i < count m d (itemsOf b) then ∃ a, o = some a ∧
      match pathOf b.target with
      | none => Root a
      | some path => ∃ s ind, (names m d b (itemsOf b) i path.val).getLast? = some s ∧ Addressed aliases b s ind a
    else o = none

/-- What the items ask for, before they are compared with one another. -/
def Items (aliases : List alias.Alias) (t : Nat → guards.Writes) (items : List request.Item) : Prop :=
  (∀ i, i < items.length ↔ ∃ j, i ≤ j ∧ Present m d t j) ∧
  ∀ (i : Nat) it, items[i]? = some it →
    Made d aliases (Standard d .BatchUpdate ∧ ∃ w, d.writer = some w ∧ upserts m d w i = true)
      (itemWants m d t i) it.checks.val ∧
    ItemAddress m d aliases i it.address

/-! ## What §4.3 rejects once a batch is authorized -/

def Same : request.Value → request.Value → Prop
  | .Bytes a, .Bytes b => a.val = b.val
  | .Word a, .Word b => a = b
  | .Message _, .Message _ => True
  | _, _ => False

/-- Two values of one hoisted field. Masks are sets of paths. What any other message holds is the handler's
    to compare. -/
def Agree (a b : request.Field) : Prop :=
  match mask m a, mask m b with
  | some x, some y => ∀ p, p ∈ x ↔ p ∈ y
  | _, _ => Each Same a.values.val b.values.val

/-- The item gives a hoisted field a value the batch does not. -/
def Conflicts (b : descriptor.Batch) (i : Nat) : Prop :=
  ∃ r, itemRow m b.items.val i = some r ∧ ∃ n ∈ b.hoisted.val, ∃ x y, fieldAt m top n.val = some x ∧
    fieldAt m r n.val = some y ∧ x.populated = true ∧ y.populated = true ∧ ¬ Agree m x y

/-- The item's direct parent is not the batch's. A malformed parent has no items of its own. -/
def Outside (parent : request.Address) (o : Option request.Address) : Prop :=
  parent = .Unbound ∨ ∃ n p : name.Name, o = some (.Concrete n) ∧
    (if Standard d .BatchCreate then p.segments.val = n.segments.val else p.segments.val = above n.segments.val) ∧
    ¬ match parent with
      | .Concrete t => p.segments.val = t.segments.val
      | .Wildcard q => Binds q p
      | _ => False

/-- The ID a BatchCreate item chooses. -/
noncomputable def chosen (b : descriptor.Batch) (i : Nat) : Bytes :=
  (b.item_id.bind fun f => (itemRow m b.items.val i).map (supplied m · f.val)).getD []

/-- Two items name one resource. Creates without a chosen ID never collide. -/
def Collide (b : descriptor.Batch) (i j : Nat) (x y : Option request.Address) : Prop :=
  (Standard d .BatchCreate → chosen m b i ≠ [] ∧ chosen m b i = chosen m b j) ∧
  ∃ n k : name.Name, x = some (.Concrete n) ∧ y = some (.Concrete k) ∧ n.segments.val = k.segments.val

/-- Item `i` is refused for what it says beside the batch and the other items. A custom batch declares no rule
    that its items are distinct or share a parent. -/
def Misfits (parent : Option request.Check) (items : List request.Item) (i : Nat) : Prop :=
  ∃ b, d.batch = some b ∧ (Conflicts m b i ∨ d.address.isSome = true ∧ ∃ it, items[i]? = some it ∧
    ((∃ c, parent = some c ∧ Outside d c.address it.address) ∨
      ∃ (j : Nat) (other : request.Item), items[j]? = some other ∧ j ≠ i ∧ Collide m d b i j it.address other.address))

/-! ## The plan -/

/-- The service root is the only parent these patterns allow. -/
def OnlyRoot (ps : List domain.Pattern) : Prop := ps ≠ [] ∧ ∀ p ∈ ps, p.atoms.val = []

/-- The batch's own parent, if one is supplied. An empty one is supplied only where the root is the only choice. -/
def BatchParent (aliases : List alias.Alias) (o : Option request.Check) : Prop :=
  match d.batch.bind (·.parent), d.requirements.val with
  | some b, r :: _ =>
    if supplied m top ((pathOf b.target).elim [] Slice.val) = [] ∧ ¬ OnlyRoot b.patterns.val then o = none
    else ∃ c, o = some c ∧ Made d aliases False [direct m b r.permission] [c]
  | _, _ => o = none

/-- What a singular request names, whatever its permissions. -/
def SingularTarget (aliases : List alias.Alias) (o : Option request.Address) : Prop :=
  match d.address, d.requirements.val with
  | some a, r :: _ =>
    if a.binding.per_item = true then o = none
    else ∃ c, o = some c.address ∧ Checks aliases (direct m a.binding r.permission) c
  | _, _ => o = none

noncomputable def partly : Bool :=
  d.batch.any fun b => match b.partial with
    | .Never => false
    | .Always => true
    | .RequestSelected => flag m (utf8% "return_partial_success").bytes.val

/-- **The plan of a request** `m` for method `d`. -/
structure Plans (aliases : List alias.Alias) (p : request.Plan) : Prop where
  operation : ∃ t, Triggers m d t ∧
    Made d aliases (Standard d .Update ∧ flag m allowMissing = true) (operationWants m d t) p.operation.val ∧
    (∃ items, Items m d aliases t items ∧
      p.blank.toList = (if Empty m d then items.getLast?.toList else []) ∧
      Each (fun (a b : request.Item) => b.checks = a.checks ∧ b.address = a.address)
        (if Empty m d then items.dropLast else items) p.items.val ∧
      (∀ b, p.blank = some b → (b.invalid = true ↔ Malformed m d t true (items.length - 1)))) ∧
    (∀ (i : Nat) it, p.items.val[i]? = some it →
      (it.invalid = true ↔ Malformed m d t true i ∨ Misfits m d p.parent p.items.val i)) ∧
    (p.invalid = true ↔ Malformed m d t false 0 ∨ p.partial = false ∧ ∃ it ∈ p.items.val, it.invalid = true)
  target : SingularTarget m d aliases p.target
  parent : BatchParent m d aliases p.parent
  partially : p.partial = partly m d
  allow_missing : p.allow_missing = flag m allowMissing
  validate_only : p.validate_only = flag m (utf8% "validate_only").bytes.val

end
end AuthzProof.PlanRules
