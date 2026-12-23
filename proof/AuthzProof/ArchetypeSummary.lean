module
public import Generated

@[expose] public section

/-! Pure projections of the generated `Catalog` fields used by the closed
    archetype reductions. Every value below is read from the result of the
    generated `Catalog.interpret`; the helpers only encode fields into
    ordinary lists and tags for equality checks. -/
open Aeneas.Bounded authz
namespace ArchetypeSummary

abbrev Bytes := List Nat
abbrev PatternSum := List (Nat × Bytes)
abbrev ReqSum := Bytes × Nat × Nat × Bytes × Bool × List Bytes × Option Bytes × List PatternSum
abbrev BatchSum := Bytes × Bool × List Bytes × Nat × Bytes
abbrev AddrSum := Nat × Bytes × List PatternSum
abbrev FieldSum := Bytes × Option Nat × Bool × Bool × Option Bytes × Option Bytes
abbrev MethodSum := Bytes × Bytes × Nat × (Nat × Bytes) × Bool × List ReqSum ×
  Option Bytes × Option BatchSum × Option AddrSum

def sBytes (s : Str) : Bytes := s.bytes.val.map (fun x => x.val)
def textBytes (t : Str) : Bytes := sBytes t
def b (s : Str) : Bytes := sBytes s
def atomSummary : domain.Atom → Nat × Bytes
  | .Literal t => (0, textBytes t)
  | .Id t => (1, textBytes t)
def patternSummary (p : domain.Pattern) : PatternSum := p.atoms.val.map atomSummary
def patternsSummary (ps : alloc.vec.Vec domain.Pattern) : List PatternSum := ps.val.map patternSummary
def optionBytes : Option Str → Option Bytes
  | none => none
  | some t => some (textBytes t)

def classTag : descriptor.AccessClass → Nat
  | .Read => 0 | .Create => 1 | .Update => 2 | .Delete => 3
  | .Admin => 4 | .Execute => 5

def effectTag : descriptor.MethodEffect → Nat
  | .ReadOnly => 0 | .Mutating => 1 | .Destructive => 2 | .Unknown => 3

def dispTag : descriptor.Disposition → Nat × Bytes
  | .Requirements => (0, [])
  | .HandlerPolicy name => (1, textBytes name)
  | .Unimplemented => (2, [])
  | .Undeclared => (3, [])

def targetTag : descriptor.Target → Nat × Bytes
  | .Root => (0, [])
  | .Resource p => (1, textBytes p)
  | .Parent p => (2, textBytes p)
  | .ParentOf p => (3, textBytes p)

def standardTag : descriptor.Standard → Nat
  | .Get => 0 | .List => 1 | .Create => 2 | .Update => 3 | .Delete => 4
  | .BatchGet => 5 | .BatchCreate => 6 | .BatchUpdate => 7 | .BatchDelete => 8

def writeTag : descriptor.Write → Nat
  | .Create => 0 | .Update => 1 | .Replace => 2

def partialTag : descriptor.PartialSuccess → Nat
  | .Never => 0 | .Always => 1 | .RequestSelected => 2

def reqSummary (r : descriptor.Requirement) : ReqSum :=
  (textBytes r.permission.key, classTag r.permission.class,
   (targetTag r.binding.target).1, (targetTag r.binding.target).2,
   r.binding.per_item, r.binding.wildcard_variables.val.map textBytes,
   optionBytes r.condition, patternsSummary r.binding.patterns)

def batchSummary (batch : Option descriptor.Batch) : Option BatchSum :=
  match batch with
  | none => none
  | some batch =>
    some (textBytes batch.items,
      match batch.parent with | none => false | some _ => true,
      batch.hoisted.val.map textBytes, partialTag batch.partial, textBytes batch.all_failed)

def addressSummary (addr : Option descriptor.Address) : Option AddrSum :=
  match addr with
  | none => none
  | some a => some (standardTag a.operation, textBytes a.resource_type,
      patternsSummary a.binding.patterns)

def filterSummary (f : Option descriptor.Permission) : Option Bytes :=
  match f with
  | none => none
  | some p => some (textBytes p.key)

def methodSummaryOf (m : descriptor.Method) : MethodSum :=
  (textBytes m.rpc, textBytes m.input, effectTag m.effect, dispTag m.disposition,
   m.server_streaming, m.requirements.val.map reqSummary,
   filterSummary m.item_filter, batchSummary m.batch, addressSummary m.address)

def methodSummaries (c : descriptor.Catalog) : List MethodSum :=
  c.methods.val.map methodSummaryOf

def keyNames (c : descriptor.Catalog) : List Bytes :=
  c.keys.val.map (fun k => textBytes k.permission.key)

def keyEntries (c : descriptor.Catalog) : List (Bytes × List PatternSum) :=
  c.keys.val.map fun k => (textBytes k.permission.key, patternsSummary k.patterns)

def ownerGuardKeys (c : descriptor.Catalog) : List Bytes :=
  c.keys.val.map (fun k => textBytes k.permission.key)

def explicitKeys (c : descriptor.Catalog) : List Bytes :=
  (c.keys.val.filter (fun k => k.permission.explicit_only)).map
    (fun k => textBytes k.permission.key)

def resourceNames (c : descriptor.Catalog) : List (Bytes × Bytes × Bytes × Nat) :=
  c.resources.val.map fun r =>
    (textBytes r.resource_type, textBytes r.plural, textBytes r.noun,
     r.patterns.val.length)

def serviceSummary (c : descriptor.Catalog) : Option Bytes := optionBytes c.service

def resourceSummaries (c : descriptor.Catalog) :
    List (Bytes × Bytes × Bytes × Bytes × Bytes × Bytes × List (List (Nat × Bytes))) :=
  c.resources.val.map fun r =>
    (textBytes r.resource_type, textBytes r.plural, textBytes r.message,
     textBytes r.service, textBytes r.noun, textBytes r.name_field,
     r.patterns.val.map fun p =>
       p.atoms.val.map fun a =>
         match a with
         | .Literal t => (0, textBytes t)
         | .Id t => (1, textBytes t))

def findMethodAux (rpc : Bytes) : List descriptor.Method → Option descriptor.Method
  | [] => none
  | m :: rest =>
    if textBytes m.rpc == rpc then some m else findMethodAux rpc rest

def findMethod (c : descriptor.Catalog) (rpc : Str) : Option descriptor.Method :=
  findMethodAux (b rpc) c.methods.val

def writerPresent (c : descriptor.Catalog) (rpc : Str) : Bool :=
  match findMethod c rpc with
  | none => false
  | some m => match m.writer with | none => false | some _ => true

def writerOperation (c : descriptor.Catalog) (rpc : Str) : Option Nat :=
  match findMethod c rpc with
  | none => none
  | some m => match m.writer with
    | none => none
    | some w => some (writeTag w.operation)

def writerBody (c : descriptor.Catalog) (rpc : Str) : Option Bytes :=
  match findMethod c rpc with
  | none => none
  | some m => match m.writer with
    | none => none
    | some w => some (textBytes w.body)

def writerUpsert (c : descriptor.Catalog) (rpc : Str) : Option Bool :=
  match findMethod c rpc with
  | none => none
  | some m => match m.writer with
    | none => none
    | some w => some w.upsert_declared

def fieldSummary (f : descriptor.WriteField) : FieldSum :=
  (textBytes f.name, f.child.map (fun i => i.val), f.collection, f.excluded,
   optionBytes f.oneof,
   match f.guard with | none => none | some p => some (textBytes p.key))

def writerFields (c : descriptor.Catalog) (rpc : Str) : Option (List (List FieldSum)) :=
  match findMethod c rpc with
  | none => none
  | some m => match m.writer with
    | none => none
    | some w => some (w.shape.messages.val.map fun row => row.val.map fieldSummary)

def reqS (key : Str) (cls : Nat) (tt : Nat) (tp : Bytes) (perItem : Bool)
    (wild : List Bytes) (cond : Option Bytes) (patterns : List PatternSum) : ReqSum :=
  (b key, cls, tt, tp, perItem, wild, cond, patterns)

def batchS (items : Str) (parent : Bool) (hoisted : List Bytes) (partialKind : Nat) (failed : Str) : BatchSum :=
  (b items, parent, hoisted, partialKind, b failed)

def addrS (op : Nat) (typ : Str) (patterns : List PatternSum) : AddrSum :=
  (op, b typ, patterns)

def fieldS (name : Str) (excluded : Bool) (guard : Option Bytes) : FieldSum :=
  (b name, none, false, excluded, none, guard)

def methodS (rpc : Str) (input : Str) (effect : Nat) (disp : Nat) (dispName : Str)
    (streaming : Bool) (reqs : List ReqSum) (filter : Option Bytes)
    (batch : Option BatchSum) (addr : Option AddrSum) : MethodSum :=
  (b rpc, b input, effect, (disp, b dispName), streaming, reqs, filter, batch, addr)

end ArchetypeSummary
