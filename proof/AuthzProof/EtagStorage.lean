module
public import AuthzProof.Etag
public import AuthzProof.Storage
public import AuthzProof.CatalogFacts

/-! §3.7. The length bound comes from storage already owned by the
    catalog. Charge one byte per live element of each non-ZST vector,
    plus every live byte of its nested strings. All of these allocations
    are disjoint: there is no interning by pointer or shared ownership.
    Ignore spare capacity, inline storage, selected symbol and raw schema.
    This lower bound on occupied space is not a limit on descriptor input
    or an assumption about the size of the *output* string. -/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.CatalogExtraLaws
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
def rowCost (r : Row) := items field r.val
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

def live (c : descriptor.Catalog) :=
  optional text c.service + items resource c.resources.val + items key c.keys.val + items method c.methods.val

private theorem many {f : α → Octets} {weight : α → Nat} {n : Nat}
    (each : ∀ x, (f x).length ≤ n + 1024 * weight x) (le : n ≤ 1024) (xs : List α) :
    (xs.flatMap f).length ≤ 1024 * items weight xs := by
  induction xs with
  | nil => simp [items]
  | cons x xs ih =>
    have := each x
    simp only [List.flatMap_cons,List.length_append,items,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem digits (n : Nat) : (decBytes n).length ≤ 24 := by
  unfold decBytes decNats
  rw [List.length_map]
  split
  · decide
  rw [List.length_reverse];exact decLsd_length_le ..

private theorem word (t : Str) : (lenPrefixed t.bytes.val).length ≤ 26 + 1024 * text t := by
  have := digits t.bytes.val.length
  simp only [lenPrefixed,tag,List.length_append,List.length_singleton,text];omega

private theorem permission_bound (p : descriptor.Permission) : (permissionSpec p).length ≤ 80 + 1024 * perm p := by
  have a := word p.key
  have b := word p.resource_type
  have c := word p.operation
  simp only [permissionSpec,perm,flag,List.length_append,List.length_singleton];omega

private theorem atom_bound (a : domain.Atom) : (atomSpec a).length ≤ 27 + 1024 * atom a := by
  cases a with
  | Literal t | Id t =>
    have := word t
    simp only [atomSpec,atom,tag,List.length_append,List.length_singleton];omega

private theorem pat_bound (p : domain.Pattern) : (patternSpec p).length ≤ 26 + 1024 * pat p := by
  have := many atom_bound (by decide) p.atoms.val
  have d := digits p.atoms.val.length
  simp only [patternSpec,pat,tag,List.length_append,List.length_singleton];omega

private theorem domains (ps : Slice domain.Pattern) :
    (patternsSpec ps).length ≤ 26 + 1024 * domainCost ps := by
  have := many pat_bound (by decide) ps.val
  have d := digits ps.val.length
  simp only [patternsSpec,domainCost,tag,List.length_append,List.length_singleton];omega

private theorem targets (t : descriptor.Target) :
    (bindingTargetSpec t).length ≤ 27 + 1024 * target t := by
  cases t with
  | Root => decide
  | Resource s | Parent s | ParentOf s =>
    have := word s
    simp only [bindingTargetSpec,target,tag,List.length_append,List.length_singleton];omega

private theorem bindings (b : descriptor.Binding) : (bindingSpec b).length ≤ 80 + 1024 * bindCost b := by
  have a := targets b.target
  have d := domains b.patterns
  have n := digits b.wildcard_variables.val.length
  have vars := many (f := fun t => lenPrefixed t.bytes.val) word (by decide) b.wildcard_variables.val
  simp only [bindingSpec,bindCost,flag,tag,List.length_append,List.length_singleton];omega

private theorem maybe_text (n m : Nat) (v : Option Str) :
    (match v with | none => tag n | some t => tag m ++ lenPrefixed t.bytes.val).length ≤
      27 + 1024 * optional text v := by
  cases v with
  | none => simp [tag,optional]
  | some t =>
    have := word t
    simp only [optional,tag,List.length_append,List.length_singleton];omega

private theorem maybe_perm (n : Nat) (v : Option descriptor.Permission) :
    (match v with | none => tag 45 | some p => tag n ++ permissionSpec p).length ≤
      81 + 1024 * optional perm v := by
  cases v with
  | none => simp [tag,optional]
  | some p =>
    have := permission_bound p
    simp only [optional,tag,List.length_append,List.length_singleton];omega

private theorem req_bound (r : descriptor.Requirement) : (requirementSpec r).length ≤ 187 + 1024 * req r := by
  have p := permission_bound r.permission
  have b := bindings r.binding
  have c := maybe_text 45 67 r.condition
  simp only [requirementSpec,req,List.length_append]
  generalize r.condition = cond at c ⊢
  cases cond <;> simp only [optional,tag,List.length_append,List.length_singleton] at c ⊢ <;> omega

private theorem requirements_bound (rs : Slice descriptor.Requirement) :
    (requirementsSpec rs).length ≤ 26 + 1024 * items req rs.val := by
  have := many req_bound (by decide) rs.val
  have d := digits rs.val.length
  simp only [requirementsSpec,tag,List.length_append,List.length_singleton];omega

private theorem addr_bound (v : Option descriptor.Address) :
    (addressSpec v).length ≤ 108 + 1024 * optional addr v := by
  cases v with
  | none => decide
  | some a =>
    have t := word a.resource_type
    have b := bindings a.binding
    simp only [optional,addressSpec,addr,tag,List.length_append,List.length_singleton];omega

private theorem batch_bound (v : Option descriptor.Batch) :
    (batchSpec v).length ≤ 188 + 1024 * optional batchCost v := by
  cases v with
  | none => decide
  | some b =>
    have t := word b.items
    have vars := many (f := fun t => lenPrefixed t.bytes.val) word (by decide) b.hoisted.val
    have n := digits b.hoisted.val.length
    have x := maybe_text 45 73 b.item_id
    have failed := word b.all_failed
    have parent : (match b.parent with | none => tag 45 | some p => tag 80 ++ bindingSpec p).length ≤
        81 + 1024 * optional bindCost b.parent := by
      cases b.parent with
      | none => decide
      | some p =>
        have := bindings p
        simp only [optional,tag,List.length_append,List.length_singleton];omega
    simp only [optional,batchSpec,batchCost,List.length_append]
    generalize b.item_id = id at x ⊢
    generalize b.parent = p at parent ⊢
    cases b.partial <;> cases id <;> cases p <;>
      simp only [optional,tag,List.length_append,List.length_singleton] at parent x ⊢ <;> omega

private theorem child_bound (v : Option Std.Usize) : (childSpec v).length ≤ 26 := by
  cases v with
  | none => decide
  | some i =>
    have := digits i.val
    simp only [childSpec,tag,List.length_append,List.length_singleton];omega

private theorem field_bound (f : descriptor.WriteField) :
    (writerFieldSpec f).length ≤ 162 + 1024 * field f := by
  have t := word f.name
  have e := child_bound f.child
  have o := maybe_text 48 49 f.oneof
  have g := maybe_perm 103 f.guard
  simp only [writerFieldSpec,field,flag,List.length_append,List.length_singleton]
  generalize f.oneof = id at o ⊢
  generalize f.guard = guard at g ⊢
  cases id <;> cases guard <;> simp only [optional,tag,List.length_append,List.length_singleton] at o g ⊢ <;> omega

private theorem row_bound (r : Row) : (writerRowSpec r).length ≤ 26 + 1024 * rowCost r := by
  have := many field_bound (by decide) r.val
  have d := digits r.val.length
  simp only [writerRowSpec,rowCost,tag,List.length_append,List.length_singleton];omega

private theorem writer_bound (v : Option descriptor.Writer) :
    (writerSpec v).length ≤ 132 + 1024 * optional writerCost v := by
  cases v with
  | none => decide
  | some w =>
    have t := word w.body
    have b := bindings w.binding
    have n := digits w.shape.messages.val.length
    have rows := many row_bound (by decide) w.shape.messages.val
    simp only [writerSpec,writerCost,optional,flag,List.length_append,List.length_singleton];omega

private theorem disposition_bound (d : descriptor.Disposition) :
    (dispositionSpec d).length ≤ 27 + 1024 * disp d := by
  cases d <;> try decide
  rename_i name
  have := word name
  simp only [dispositionSpec,disp,tag,List.length_append,List.length_singleton];omega

private theorem method_bound (m : descriptor.Method) :
    (methodSpec m).length ≤ 640 + 1024 * method m := by
  have a := word m.rpc
  have b := word m.input
  have d := disposition_bound m.disposition
  have rs := requirements_bound m.requirements
  have filter : (itemFilterSpec m.item_filter).length ≤ 81 + 1024 * optional perm m.item_filter := by
    cases m.item_filter with
    | none => decide
    | some p =>
      have := permission_bound p
      simp only [itemFilterSpec,optional,tag,List.length_append,List.length_singleton];omega
  have bat := batch_bound m.batch
  have addr := addr_bound m.address
  have w := writer_bound m.writer
  simp only [methodSpec,method,flag,List.length_append,List.length_singleton];omega

private theorem resource_bound (r : descriptor.Resource) :
    (resourceSpec r).length ≤ 182 + 1024 * resource r := by
  have a := word r.resource_type
  have b := word r.plural
  have c := word r.message
  have d := word r.service
  have e := word r.noun
  have f := word r.name_field
  have g := domains r.patterns
  simp only [resourceSpec,resource,List.length_append];omega

private theorem key_bound (k : descriptor.Key) : (keySpec k).length ≤ 106 + 1024 * key k := by
  have p := permission_bound k.permission
  have d := domains k.patterns
  simp only [keySpec,key,List.length_append];omega

theorem canonical_bound (c : descriptor.Catalog) : (canonicalSpec c).length ≤ 110 + 1024 * live c := by
  have s : (serviceSpec c.service).length ≤ 27 + 1024 * optional text c.service := by
    cases c.service with
    | none => decide
    | some t =>
      have := word t
      simp only [serviceSpec,optional,tag,List.length_append,List.length_singleton];omega
  have r := many resource_bound (by decide) c.resources.val
  have k := many key_bound (by decide) c.keys.val
  have m := many method_bound (by decide) c.methods.val
  have rc := digits c.resources.val.length
  have kc := digits c.keys.val.length
  have mc := digits c.methods.val.length
  simp only [canonicalSpec,live,resourcesSpec,keysSpec,methodsSpec,tag,List.length_append,List.length_singleton]
  omega

theorem escape_bound (bs : Octets) : (escapeBytes bs).length ≤ 2 + 3 * bs.length := by
  have flat : (bs.flatMap escapeByteSpec).length ≤ 3 * bs.length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have small : (escapeByteSpec b).length ≤ 3 := by
        unfold escapeByteSpec escapeByteNat;split <;> simp
      rw [List.flatMap_cons,List.length_append,List.length_cons];omega
  rw [escapeBytes_eq]
  simp only [List.length_append,tag,List.length_singleton];omega

theorem fits {c : descriptor.Catalog} (physical : live c ≤ Storage.userEnd) :
    (etagSpec c).length + 21 < UScalarTy.Usize.size := by
  have bound := canonical_bound c
  have esc := escape_bound (canonicalSpec c)
  have room : 2 + 3 * (110 + 1024 * Storage.userEnd) + 21 < UScalarTy.Usize.size := by decide
  unfold etagSpec;omega

end StorageCost

#print axioms StorageCost.fits
end AuthzProof.Etag
