module
public import AuthzProof.VarintWriter
public import AuthzProof.TableOrder

/-! The spelling of a catalog that its descriptor version digests (§4.2).

    A catalog says what its service, resources, methods and request types are.
    `Kind`, `Call` and `Definition` hold just that. Everything is written as a
    number or a text, a list after its length, and a text that occurs again as
    its number. Lists whose order says nothing are written in byte order. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Canonical
open ContextProto (varint)

abbrev Bytes := List Std.U8

/-! ## What a catalog says -/

structure Place where
  target : descriptor.Target
  patterns : List Bytes
  per_item : Bool
  variables : List Str

structure Rule where
  permission : descriptor.Permission
  place : Place
  condition : Option Str

structure Group where
  partly : descriptor.PartialSuccess
  items : Str
  parent : Option Place
  hoisted : List Str
  item_id : Option Str
  all_failed : Str

structure Spot where
  operation : descriptor.Standard
  type : Str
  place : Place

structure Body where
  operation : descriptor.Write
  upsert : Bool
  body : Str
  place : Place
  messages : List (List descriptor.WriteField)

structure Call where
  rpc : Str
  input : Str
  disposition : descriptor.Disposition
  effect : descriptor.MethodEffect
  streaming : Bool
  rules : List Rule
  filter : Option descriptor.Permission
  batch : Option Group
  address : Option Spot
  writer : Option Body

structure Kind where
  type : Str
  plural : Str
  patterns : List Bytes

structure Field where
  name : Str
  json_name : Str
  number : Std.U32
  kind : Std.U8
  repeated : Bool
  explicit : Bool
  verify_utf8 : Bool
  delimited : Bool
  oneof : Option Str
  type : Option Str

/-- What a name of a type stands for in a schema. -/
inductive Definition where
  | message (entry : Bool) (fields : List Field)
  | enumeration (closed : Bool) (values : List (Str × Std.I32))
  | missing

/-- A pattern as text: its segments between slashes, with a variable in braces. -/
def atom : domain.Atom → Bytes
  | .Literal t => t.bytes.val
  | .Id t => ⟨123, by decide⟩ :: (t.bytes.val ++ [⟨125, by decide⟩])

abbrev slash : Std.U8 := ⟨47, by decide⟩

def pattern (p : domain.Pattern) : Bytes := [slash].intercalate (p.atoms.val.map atom)

def place (b : descriptor.Binding) : Place := ⟨b.target, b.patterns.val.map pattern, b.per_item, b.wildcard_variables.val⟩
def rule (r : descriptor.Requirement) : Rule := ⟨r.permission, place r.binding, r.condition⟩
def group (b : descriptor.Batch) : Group := ⟨b.partial, b.items, b.parent.map place, b.hoisted.val, b.item_id, b.all_failed⟩
def spot (a : descriptor.Address) : Spot := ⟨a.operation, a.resource_type, place a.binding⟩
def body (w : descriptor.Writer) : Body := ⟨w.operation, w.upsert_declared, w.body, place w.binding, w.shape.messages.val.map (·.val)⟩
def call (m : descriptor.Method) : Call :=
  ⟨m.rpc, m.input, m.disposition, m.effect, m.server_streaming, m.requirements.val.map rule, m.item_filter, m.batch.map group, m.address.map spot, m.writer.map body⟩
def kind (r : descriptor.Resource) : Kind := ⟨r.resource_type, r.plural, r.patterns.val.map pattern⟩
def field (c : descriptor.schema.Column) : Field :=
  ⟨c.name, c.json_name, c.number, c.kind, c.repeated, c.explicit, c.verify_utf8, c.delimited, c.real_oneof, c.type_name⟩

def define (s : descriptor.schema.Schema) (n : Bytes) : Definition :=
  match s.messages.val.find? fun m => m.name.bytes.val = n with
  | some m => .message m.map_entry (m.fields.val.map field)
  | none => match s.enums.val.find? fun e => e.name.bytes.val = n with
    | some e => .enumeration e.closed e.values.val
    | none => .missing

/-! ## How it is written -/

/-- The texts so far, and the names of the types that a request can hold. -/
structure Book where
  texts : List Bytes
  types : List Bytes

abbrev Script := Book → Bytes × Book

def skip : Script := fun b => ([], b)
def seq (f g : Script) : Script := fun b => ((f b).1 ++ (g (f b).2).1, (g (f b).2).2)
scoped infixr:60 " ≫ " => seq

def number (n : Nat) : Script := fun b => (varint n, b)
def flag (x : Bool) : Script := number x.toNat

def text (t : Bytes) : Script := fun b =>
  if t ∈ b.texts then (varint (b.texts.idxOf t), b)
  else (varint b.texts.length ++ (varint t.length ++ t), { b with texts := b.texts ++ [t] })

def reach (t : Bytes) : Script := fun b => ([], if t ∈ b.types then b else { b with types := b.types ++ [t] })

/-- Whether a name's qualifier ends here. -/
def stop (b : Std.U8) : Bool := b.val = 46 ∨ b.val = 47
/-- A name after its last dot or slash, and what comes before. -/
def last (t : Bytes) : Bytes := (t.reverse.takeWhile fun b => !stop b).reverse
def qualifier (t : Bytes) : Bytes := (t.reverse.dropWhile fun b => !stop b).reverse

theorem cut (t : Bytes) : qualifier t ++ last t = t := by
  rw [qualifier, last, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]

def name (t : Bytes) : Script := text (qualifier t) ≫ text (last t)

def optional (f : α → Script) : Option α → Script
  | none => number 0
  | some x => number 1 ≫ f x

def each (f : α → Script) : List α → Script
  | [] => skip
  | x :: xs => f x ≫ each f xs

def many (f : α → Script) (xs : List α) : Script := number xs.length ≫ each f xs

theorem each_map (s : β → Script) (g : α → β) : ∀ xs : List α, each s (xs.map g) = each (fun x => s (g x)) xs
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, each, each_map s g xs]

theorem many_map (s : β → Script) (g : α → β) (xs : List α) : many s (xs.map g) = many (fun x => s (g x)) xs := by
  rw [many, many, List.length_map, each_map]

def word (t : Str) : Script := text t.bytes.val
def title (t : Str) : Script := name t.bytes.val

def access : descriptor.AccessClass → Nat
  | .Read => 0 | .Create => 1 | .Update => 2 | .Delete => 3 | .Admin => 4 | .Execute => 5

def permission (p : descriptor.Permission) : Script :=
  title p.key ≫ title p.resource_type ≫ word p.operation ≫ number (access p.class) ≫ flag p.explicit_only

def target : descriptor.Target → Script
  | .Root => number 0
  | .Resource t => number 1 ≫ word t
  | .Parent t => number 2 ≫ word t
  | .ParentOf t => number 3 ≫ word t

def put_place (p : Place) : Script := target p.target ≫ many text p.patterns ≫ flag p.per_item ≫ many word p.variables

def put_rule (r : Rule) : Script := permission r.permission ≫ put_place r.place ≫ optional word r.condition

def partly : descriptor.PartialSuccess → Nat
  | .Never => 1 | .Always => 2 | .RequestSelected => 3

def put_group : Option Group → Script
  | none => number 0
  | some g => number (partly g.partly) ≫ word g.items ≫ optional put_place g.parent ≫ many word g.hoisted ≫ optional word g.item_id ≫ word g.all_failed

def standard : descriptor.Standard → Nat
  | .Get => 1 | .List => 2 | .Create => 3 | .Update => 4 | .Delete => 5
  | .BatchGet => 6 | .BatchCreate => 7 | .BatchUpdate => 8 | .BatchDelete => 9

def put_spot : Option Spot → Script
  | none => number 0
  | some a => number (standard a.operation) ≫ title a.type ≫ put_place a.place

def member (f : descriptor.WriteField) : Script :=
  word f.name ≫ number ((f.child.map (·.val + 1)).getD 0) ≫ flag f.collection ≫ flag f.excluded ≫ optional word f.oneof ≫ optional permission f.guard

def write : descriptor.Write → Nat
  | .Create => 1 | .Update => 2 | .Replace => 3

def put_body : Option Body → Script
  | none => number 0
  | some w => number (write w.operation) ≫ flag w.upsert ≫ word w.body ≫ put_place w.place ≫ many (many member) w.messages

def disposition : descriptor.Disposition → Script
  | .Requirements => number 0
  | .HandlerPolicy t => number 1 ≫ word t
  | .Unimplemented => number 2
  | .Undeclared => number 3

def effect : descriptor.MethodEffect → Nat
  | .ReadOnly => 0 | .Mutating => 1 | .Destructive => 2 | .Unknown => 3

/-- The name of a type that a request can hold. -/
def referred (t : Str) : Script := title t ≫ reach t.bytes.val

def put_call (m : Call) : Script :=
  title m.rpc ≫ referred m.input ≫ disposition m.disposition ≫ number (effect m.effect) ≫ flag m.streaming ≫ many put_rule m.rules ≫
    optional permission m.filter ≫ put_group m.batch ≫ put_spot m.address ≫ put_body m.writer

def put_kind (r : Kind) : Script := title r.type ≫ word r.plural ≫ many text r.patterns

def put_field (c : Field) : Script :=
  word c.name ≫ word c.json_name ≫ number c.number.val ≫ number c.kind.val ≫
    number (c.repeated.toNat * 8 + c.explicit.toNat * 4 + c.verify_utf8.toNat * 2 + c.delimited.toNat) ≫ optional word c.oneof ≫ optional referred c.type

def put_value (v : Str × Std.I32) : Script := word v.1 ≫ number (v.2.val % 4294967296).toNat

/-- One type: a mark, its name and its definition. The mark is never zero. -/
def definition (n : Bytes) : Definition → Script
  | .message entry fields => number (if entry then 2 else 1) ≫ name n ≫ many put_field fields
  | .enumeration closed values => number (if closed then 4 else 3) ≫ name n ≫ many put_value values
  | .missing => number 5 ≫ name n

/-- Every type from the `i`th on is written, with those that it leads to. -/
inductive Follows (d : Bytes → Definition) : Nat → Book → Bytes → Book → Prop
  | done {i b} (all : b.types.length ≤ i) : Follows d i b [] b
  | more {i b n y c} (here : b.types[i]? = some n) (rest : Follows d (i + 1) (definition n (d n) b).2 y c) :
      Follows d i b ((definition n (d n) b).1 ++ y) c

/-- The same items in byte order of a key. -/
def Ordered (key : α → Bytes) (xs ys : List α) : Prop := ys.Perm xs ∧ (ys.map key).Pairwise Table.Before

/-- `google.protobuf.Any`, which in ProtoJSON can name every message there is. -/
def any : Bytes := (Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 65, 110, 121]).bytes.val

def messages (s : descriptor.schema.Schema) : List Bytes := s.messages.val.map (·.name.bytes.val)

def interpretation (service : Option Str) (rs : List Kind) (ms : List Call) : Script :=
  optional word service ≫ many put_kind rs ≫ many put_call ms

def ending (names : List Bytes) : Script := fun b => (number 0 ≫ if any ∈ b.types then many name names else skip) b

/-- `out` spells the catalog. -/
def Canonical (c : descriptor.Catalog) (out : Bytes) : Prop :=
  ∃ rs ms names x b, Ordered (·.type.bytes.val) (c.resources.val.map kind) rs ∧ Ordered (·.rpc.bytes.val) (c.methods.val.map call) ms ∧
    Ordered id (messages c.schema) names ∧
    Follows (define c.schema) 0 (interpretation c.service rs ms ⟨[], []⟩).2 x b ∧
    out = (interpretation c.service rs ms ⟨[], []⟩).1 ++ (x ++ (ending names b).1)

theorem Ordered.unique {key : α → Bytes} {xs ys zs : List α} (h : Ordered key xs ys) (g : Ordered key xs zs) : ys = zs :=
  List.Perm.eq_of_pairwise (le := fun a b => Table.Before (key a) (key b)) (fun _ _ _ _ h g => (h.asymm g).elim)
    (List.pairwise_map.mp h.2) (List.pairwise_map.mp g.2) (h.1.trans g.1.symm)

theorem Follows.unique {d i b x c y c'} (h : Follows d i b x c) (g : Follows d i b y c') : x = y ∧ c = c' := by
  induction h generalizing y c' with
  | done all => cases g with
    | done => exact ⟨rfl, rfl⟩
    | more here => have := (List.getElem?_eq_some_iff.mp here).1; omega
  | more here _ ih => cases g with
    | done all => have := (List.getElem?_eq_some_iff.mp here).1; omega
    | more here' rest => rw [here] at here'; cases here'; obtain ⟨rfl, rfl⟩ := ih rest; exact ⟨rfl, rfl⟩

/-- A catalog has at most one spelling. -/
theorem Canonical.unique {c x y} (h : Canonical c x) (g : Canonical c y) : x = y := by
  obtain ⟨rs, ms, ns, _, _, hr, hm, hn, hf, rfl⟩ := h
  obtain ⟨rs', ms', ns', _, _, gr, gm, gn, gf, rfl⟩ := g
  cases hr.unique gr; cases hm.unique gm; cases hn.unique gn
  obtain ⟨rfl, rfl⟩ := hf.unique gf
  rfl

end AuthzProof.Canonical
