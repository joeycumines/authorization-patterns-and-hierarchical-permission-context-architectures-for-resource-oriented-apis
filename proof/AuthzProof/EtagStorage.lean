module
public import AuthzProof.Storage

/-! §3.7. A lower bound on the storage that a catalog occupies.

    Charge one byte per live element of each vector whose elements take
    space, plus every live byte of its nested strings. All of these
    allocations are disjoint: there is no interning by pointer or shared
    ownership. Ignore spare capacity, inline storage, the numbering tables
    and the declarations' option records. This is a fact about the catalog
    in memory, not a limit on descriptor input. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Etag
namespace StorageCost

def items (weight : α → Nat) (xs : List α) := xs.length + (xs.map weight).sum

def optional (weight : α → Nat) : Option α → Nat
  | none => 0
  | some x => weight x

def text (s : Str) := s.bytes.val.length
def perm (p : descriptor.Permission) := text p.key + text p.resource_type + text p.operation
def atom : domain.Atom → Nat
  | .Id id | .Literal id => text id
def pat (p : domain.Pattern) := items atom p.atoms.val
def domainCost (ps : Slice domain.Pattern) := items pat ps.val
def target : descriptor.Target → Nat
  | .Root => 0
  | .Resource p | .Parent p | .ParentOf p => text p
def bindCost (b : descriptor.Binding) :=
  target b.target + domainCost b.patterns + items text b.wildcard_variables.val
def req (r : descriptor.Requirement) := perm r.permission + bindCost r.binding + optional text r.condition
def batchCost (b : descriptor.Batch) :=
  text b.items + optional bindCost b.parent + items text b.hoisted.val + optional text b.item_id +
    text b.all_failed
def addr (a : descriptor.Address) := text a.resource_type + bindCost a.binding
def field (f : descriptor.WriteField) := text f.name + optional text f.oneof + optional perm f.guard
def rowCost (r : alloc.vec.Vec descriptor.WriteField) := items field r.val
def writerCost (w : descriptor.Writer) :=
  text w.body + bindCost w.binding + items rowCost w.shape.messages.val
def disp : descriptor.Disposition → Nat
  | .HandlerPolicy name => text name
  | _ => 0
def method (m : descriptor.Method) :=
  text m.rpc + text m.input + disp m.disposition + items req m.requirements.val +
    optional perm m.item_filter + optional batchCost m.batch + optional addr m.address + optional writerCost m.writer
def key (k : descriptor.Key) := perm k.permission + domainCost k.patterns
def resource (r : descriptor.Resource) :=
  text r.resource_type + text r.plural + text r.message + text r.service +
    text r.noun + text r.name_field + domainCost r.patterns

def column (c : descriptor.schema.Column) := text c.name + text c.json_name + optional text c.type_name + optional text c.real_oneof
def message (m : descriptor.schema.Message) := text m.name + items column m.fields.val
def value (v : Str × Std.I32) := text v.1
def enumeration (e : descriptor.schema.Enum) := text e.name + items value e.values.val
def types (s : descriptor.schema.Schema) := items message s.messages.val + items enumeration s.enums.val

def live (c : descriptor.Catalog) :=
  optional text c.service + items resource c.resources.val + items key c.keys.val + types c.schema + items method c.methods.val

end StorageCost
end AuthzProof.Etag
