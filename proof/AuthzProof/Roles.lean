module
public import AuthzProof.Authoring
public import Aeneas.Bounded.Capacity
import all Aeneas.Bounded.Capacity

/-! Role table and reference validation (§§3.2–3.3, 3.7). A role-table
    refusal identifies the reason of the first invalid entry. References
    are checked against that table by exact spelling. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
open AuthzProof.Expansion (Checked)
namespace AuthzProof.Roles

theorem named (names : Slice name.Text) (id : name.Text) :
    ∃ b, policy.expand.already_named names id = .ok b ∧ (b = true ↔ id ∈ names.val) := by
  have spec : (∃ x ∈ names.val, x = id) ↔ id ∈ names.val := by simp
  obtain ⟨b, run, found⟩ := Scan.any (policy.expand.already_named_loop.body id)
    (· = id) rfl (by
      intro x rest
      by_cases eq : x = id <;>
        simp [policy.expand.already_named_loop.body, Lookup.equal, eq]) names.val
  exact ⟨b, run, found.trans spec⟩

def RoleNameOK (prior : List name.Text) (role : store.Role) : Prop :=
  role.name.val ≠ [] ∧ role.name ∉ prior

def Authored (c : descriptor.Catalog) (role : store.Role) : Prop :=
  Authoring.SelectorMeaning c role.selectors true (.Ok ())

/-- Every name is nonempty, fresh relative to the prefix, and unique within
    the list. Every selector list meets the authoring rules. -/
def ValidRolesAfter (c : descriptor.Catalog) (prior : List name.Text)
    (entries : List store.Role) : Prop :=
  (entries.map store.Role.name).Nodup ∧ ∀ x ∈ entries, RoleNameOK prior x ∧ Authored c x

/-- An invalid name takes precedence over any failure in its selector list. -/
def RoleError (c : descriptor.Catalog) (prior : List name.Text) (role : store.Role)
    (reason : policy.expand.PolicyError) : Prop :=
  (reason = .InvalidRole ∧ ¬ RoleNameOK prior role) ∨
    (RoleNameOK prior role ∧ Authoring.SelectorMeaning c role.selectors true (.Err reason))

def RoleListMeaning (c : descriptor.Catalog) (prior : List name.Text) (entries : List store.Role) :
    Checked Unit → Prop
  | .Ok _ => ValidRolesAfter c prior entries
  | .Err reason =>
    ∃ before role after, entries = before ++ role :: after ∧
      ValidRolesAfter c prior before ∧ RoleError c (prior ++ before.map store.Role.name) role reason

def RolesMeaning (c : descriptor.Catalog) (p : store.Policy) (reply : Checked Unit) : Prop :=
  RoleListMeaning c [] p.roles.val reply

theorem roles_meaning_ok (c : descriptor.Catalog) (p : store.Policy) :
    RolesMeaning c p (.Ok ()) ↔
      (p.roles.val.map store.Role.name).Nodup ∧
        ∀ role ∈ p.roles.val, role.name.val ≠ [] ∧ Authored c role := by
  simp [RolesMeaning, RoleListMeaning, ValidRolesAfter, RoleNameOK]

private theorem valid_cons {c prior role rest} :
    ValidRolesAfter c prior (role :: rest) ↔
      (RoleNameOK prior role ∧ Authored c role) ∧
        ValidRolesAfter c (prior ++ [role.name]) rest := by
  simp only [ValidRolesAfter, List.map_cons, List.nodup_cons, List.mem_map, List.forall_mem_cons,
    RoleNameOK, List.mem_append, List.mem_singleton, not_or]
  constructor
  · rintro ⟨⟨fresh, unique⟩, head, tail⟩
    refine ⟨head, unique, ?_⟩
    intro x hx
    obtain ⟨⟨nonempty, unseen⟩, selectors⟩ := tail x hx
    exact ⟨⟨nonempty, unseen, fun eq => fresh ⟨x, hx, eq⟩⟩, selectors⟩
  · rintro ⟨head, unique, tail⟩
    refine ⟨⟨?_, unique⟩, head, ?_⟩
    · rintro ⟨x, hx, eq⟩
      exact (tail x hx).1.2.2 eq
    · intro x hx
      obtain ⟨⟨nonempty, unseen, _⟩, selectors⟩ := tail x hx
      exact ⟨⟨nonempty, unseen⟩, selectors⟩

private theorem error_cons {c prior role rest reason} :
    RoleListMeaning c prior (role :: rest) (.Err reason) ↔
      RoleError c prior role reason ∨
        ((RoleNameOK prior role ∧ Authored c role) ∧
          RoleListMeaning c (prior ++ [role.name]) rest (.Err reason)) := by
  constructor
  · rintro ⟨before, bad, after, split, prefixOK, failure⟩
    cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at split
      obtain ⟨rfl, rfl⟩ := split
      exact .inl (by simpa using failure)
    | cons head tail =>
      simp only [List.cons_append, List.cons.injEq] at split
      obtain ⟨rfl, rfl⟩ := split
      obtain ⟨good, shorter⟩ := valid_cons.mp prefixOK
      exact .inr ⟨good, tail, bad, after, rfl, shorter, by
        simpa only [List.map_cons, List.append_assoc, List.singleton_append] using failure⟩
  · rintro (bad | ⟨headOK, before, bad, after, rfl, prefixOK, failure⟩)
    · exact ⟨[], role, rest, rfl, by simp [ValidRolesAfter], by simpa using bad⟩
    · exact ⟨role :: before, bad, after, rfl, valid_cons.mpr ⟨headOK, prefixOK⟩, by
        simpa only [List.map_cons, List.append_assoc, List.singleton_append] using failure⟩

private theorem role_step (c : descriptor.Catalog) (bound : Authoring.ServiceBound c)
    (seen : Slice name.Text) (role : store.Role) (rest : List store.Role)
    (room : seen.val.length + 1 < UScalarTy.Usize.size) :
    let body := policy.expand.Policy.validate_roles_loop.body c ⟨role :: rest⟩ seen
    ((RoleNameOK seen.val role ∧ Authored c role) ∧
      ∃ next : Slice name.Text, next.val = seen.val ++ [role.name] ∧
        body = .ok (.cont (⟨rest⟩, next))) ∨
      (∃ e, RoleError c seen.val role e ∧ body = .ok (.done (.Err e))) := by
  dsimp only
  by_cases empty : role.name.val = []
  · exact .inr ⟨.InvalidRole, .inl ⟨rfl, fun h => h.1 empty⟩, by
      simp [policy.expand.Policy.validate_roles_loop.body, textIsEmpty, empty]⟩
  obtain ⟨b, exec, found⟩ := named seen role.name
  simp only [policy.expand.Policy.validate_roles_loop.body, IteratorSliceIter.next_cons,
    bind_ok, textIsEmpty, empty, decide_false, Bool.false_eq_true, ite_false,
    alloc.vec.Vec.deref, exec]
  cases b with
  | true => exact .inr ⟨.InvalidRole, .inl ⟨rfl, fun h => h.2 (found.mp rfl)⟩, rfl⟩
  | false =>
    have good : RoleNameOK seen.val role := ⟨empty, fun h => Bool.false_ne_true (found.mpr h)⟩
    obtain ⟨reply, answer, selectors⟩ := Authoring.validate_selectors c bound role.selectors
    simp only [Bool.false_eq_true, ite_false, answer, bind_ok]
    cases reply with
    | Err e => exact .inr ⟨e, .inr ⟨good, selectors⟩, rfl⟩
    | Ok value =>
      cases value
      let next : Slice name.Text := ⟨seen.val ++ [role.name], by simpa using room⟩
      exact .inl ⟨⟨good, selectors⟩, next, rfl, by
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, textClone,
          alloc.vec.Vec.push_eq_ok_iff.mpr (show next.val = _ from rfl)]⟩

private theorem roles_run (c : descriptor.Catalog) (bound : Authoring.ServiceBound c)
    (entries : List store.Role) (seen : Slice name.Text)
    (fits : seen.val.length + entries.length < UScalarTy.Usize.size) :
    ∃ n r, n ≤ entries.length + 1 ∧
      Runs (fun (it, acc) => policy.expand.Policy.validate_roles_loop.body c it acc)
        (⟨entries⟩, seen) n (.ok r) ∧ RoleListMeaning c seen.val entries r := by
  induction entries generalizing seen with
  | nil =>
    exact ⟨1, .Ok (), Nat.le_refl _, .done rfl, by simp [RoleListMeaning, ValidRolesAfter]⟩
  | cons role rest ih =>
    have room : seen.val.length + 1 < UScalarTy.Usize.size := by
      simp only [List.length_cons] at fits
      omega
    rcases role_step c bound seen role rest room with ⟨good, next, contents, more⟩ | ⟨e, bad, stop⟩
    · have remainingFits : next.val.length + rest.length < UScalarTy.Usize.size := by
        rw [contents, List.length_append, List.length_singleton]
        rw [List.length_cons] at fits
        omega
      obtain ⟨n, r, budget, run, meaning⟩ := ih next remainingFits
      rw [contents] at meaning
      refine ⟨n + 1, r, Nat.succ_le_succ budget, .cont more run, ?_⟩
      cases r
      · exact valid_cons.mpr ⟨good, meaning⟩
      · exact error_cons.mpr (.inr ⟨good, meaning⟩)
    · exact ⟨1, .Err e, by simp, .done stop, error_cons.mpr (.inl bad)⟩

theorem roles (c : descriptor.Catalog) (bound : Authoring.ServiceBound c) (p : store.Policy) :
    ∃ r, policy.expand.Policy.validate_roles p c = .ok r ∧ RolesMeaning c p r := by
  obtain ⟨_, r, budget, run, meaning⟩ :=
    roles_run c bound p.roles.val (alloc.vec.Vec.new _) (by simpa using p.roles.bound)
  exact ⟨r, run.iterate_eq budget, meaning⟩

private theorem role_error_unique {c prior role a b} (bound : Authoring.ServiceBound c)
    (ha : RoleError c prior role a) (hb : RoleError c prior role b) : a = b := by
  rcases ha with ⟨rfl, bad⟩ | ⟨good, selectors⟩ <;>
    rcases hb with ⟨rfl, bad'⟩ | ⟨good', selectors'⟩
  · rfl
  · exact (bad good').elim
  · exact (bad' good).elim
  · have first := (Authoring.selectors_iff c bound role.selectors true (.Err a)).mpr selectors
    have second := (Authoring.selectors_iff c bound role.selectors true (.Err b)).mpr selectors'
    cases first.symm.trans second
    rfl

private theorem role_error_excludes_ok {c prior role e} (bound : Authoring.ServiceBound c)
    (good : RoleNameOK prior role ∧ Authored c role) (bad : RoleError c prior role e) : False := by
  rcases bad with ⟨_, bad⟩ | ⟨_, failure⟩
  · exact bad good.1
  · have success := (Authoring.selectors_iff c bound role.selectors true (.Ok ())).mpr good.2
    have failure := (Authoring.selectors_iff c bound role.selectors true (.Err e)).mpr failure
    cases success.symm.trans failure

private theorem roles_unique {c} (bound : Authoring.ServiceBound c) (entries : List store.Role)
    {prior a b} (ha : RoleListMeaning c prior entries a) (hb : RoleListMeaning c prior entries b) :
    a = b := by
  induction entries generalizing prior with
  | nil => cases a <;> cases b <;> simp_all [RoleListMeaning]
  | cons x xs ih =>
    cases a with
    | Ok a =>
      cases b with
      | Ok b => cases a; cases b; rfl
      | Err b =>
        obtain ⟨good, rest⟩ := valid_cons.mp ha
        rcases error_cons.mp hb with bad | ⟨_, later⟩
        · exact (role_error_excludes_ok bound good bad).elim
        · exact ih rest later
    | Err a =>
      cases b with
      | Ok b =>
        obtain ⟨good, rest⟩ := valid_cons.mp hb
        rcases error_cons.mp ha with bad | ⟨_, later⟩
        · exact (role_error_excludes_ok bound good bad).elim
        · exact ih later rest
      | Err b =>
        rcases error_cons.mp ha with bad | ⟨good, later⟩ <;>
          rcases error_cons.mp hb with bad' | ⟨good', later'⟩
        · exact congrArg core.result.Result.Err (role_error_unique bound bad bad')
        · exact (role_error_excludes_ok bound good' bad).elim
        · exact (role_error_excludes_ok bound good bad').elim
        · exact ih later later'

theorem roles_iff (c : descriptor.Catalog) (bound : Authoring.ServiceBound c) (p : store.Policy)
    (r : Checked Unit) :
    policy.expand.Policy.validate_roles p c = .ok r ↔ RolesMeaning c p r := by
  obtain ⟨actual, exec, spec⟩ := roles c bound p
  rw [exec, Result.ok.injEq]
  exact ⟨fun eq => eq ▸ spec, roles_unique bound p.roles.val spec⟩

def Defined (p : store.Policy) (id : name.Text) : Prop :=
  ∃ role ∈ p.roles.val, role.name = id

def ReferenceError (p : store.Policy) (id : name.Text) (e : policy.expand.PolicyError) : Prop :=
  e = .InvalidRole ∧ ¬ Defined p id

/-- An empty list yields `EmptySelection`. In a nonempty list the first
    undefined reference causes `InvalidRole`; repeated references to a
    defined role are allowed. Validating the table ensures nonempty spellings. -/
def NamesMeaning (p : store.Policy) (names : Slice name.Text) (reply : Checked Unit) : Prop :=
  match names.val with
  | [] => reply = .Err .EmptySelection
  | _ :: _ => Authoring.EntryListMeaning (ReferenceError p) names.val reply

private theorem names_step (p : store.Policy) (id : name.Text) (rest : List name.Text) :
    let body := policy.expand.Policy.validate_names_loop.body p
    (¬ (∃ e, ReferenceError p id e) ∧ body ⟨id :: rest⟩ = .ok (.cont ⟨rest⟩)) ∨
      (∃ e, ReferenceError p id e ∧ body ⟨id :: rest⟩ = .ok (.done (.Err e))) := by
  obtain ⟨found, exec, spec⟩ := Lookup.role p id
  simp only [policy.expand.Policy.validate_names_loop.body, IteratorSliceIter.next_cons,
    exec, bind_ok]
  cases found with
  | none =>
    exact .inr ⟨.InvalidRole, ⟨rfl, fun ⟨r, member, eq⟩ => spec r member eq⟩, rfl⟩
  | some role =>
    have first : Scan.First (fun r : store.Role => r.name = id) p.roles.val role := spec
    exact .inl ⟨fun ⟨_, _, missing⟩ => missing ⟨role, first.mem, first.1⟩, rfl⟩

theorem names (p : store.Policy) (ns : Slice name.Text) :
    ∃ r, policy.expand.Policy.validate_names p ns = .ok r ∧ NamesMeaning p ns r := by
  obtain ⟨entries, fits⟩ := ns
  cases entries with
  | nil => exact ⟨.Err .EmptySelection, rfl, rfl⟩
  | cons id rest =>
    obtain ⟨_, r, budget, run, meaning⟩ := Authoring.entry_scan (ReferenceError p)
      (policy.expand.Policy.validate_names_loop.body p) rfl (names_step p) (id :: rest)
    exact ⟨r, run.iterate_eq budget, meaning⟩

theorem names_iff (p : store.Policy) (ns : Slice name.Text) (r : Checked Unit) :
    policy.expand.Policy.validate_names p ns = .ok r ↔ NamesMeaning p ns r := by
  obtain ⟨actual, exec, spec⟩ := names p ns
  rw [exec, Result.ok.injEq]
  refine ⟨fun eq => eq ▸ spec, fun other => ?_⟩
  cases entries : ns.val with
  | nil =>
    simp only [NamesMeaning, entries] at spec other
    exact spec.trans other.symm
  | cons id rest =>
    simp only [NamesMeaning, entries] at spec other
    exact Authoring.list_unique (invalid := ReferenceError p)
      (fun a b => a.1.trans b.1.symm) spec other

theorem names_meaning_ok (p : store.Policy) (ns : Slice name.Text) :
    NamesMeaning p ns (.Ok ()) ↔ ns.val ≠ [] ∧ ∀ id ∈ ns.val, Defined p id := by
  classical
  cases entries : ns.val <;> simp [NamesMeaning, entries, Authoring.EntryListMeaning, ReferenceError]

private theorem unique_name {entries : List store.Role} {a b : store.Role}
    (unique : (entries.map store.Role.name).Nodup)
    (ma : a ∈ entries) (mb : b ∈ entries) (eq : a.name = b.name) : a = b := by
  induction entries with
  | nil => cases ma
  | cons head rest ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp ma with rfl | tailA <;> rcases List.mem_cons.mp mb with rfl | tailB
    · rfl
    · exact (fresh (List.mem_map.mpr ⟨b, tailB, eq.symm⟩)).elim
    · exact (fresh (List.mem_map.mpr ⟨a, tailA, eq⟩)).elim
    · exact ih nodup tailA tailB

/-- When the table validated, a successful reference list names exactly
    one valid authored role per entry, and every spelling is nonempty. -/
theorem names_ok_of_roles_ok {c p ns} (valid : RolesMeaning c p (.Ok ())) :
    policy.expand.Policy.validate_names p ns = .ok (.Ok ()) ↔
      ns.val ≠ [] ∧ ∀ id ∈ ns.val, id.val ≠ [] ∧
        ∃ role ∈ p.roles.val, role.name = id ∧ Authored c role ∧
          ∀ other ∈ p.roles.val, other.name = id → other = role := by
  obtain ⟨unique, good⟩ := (roles_meaning_ok c p).mp valid
  rw [names_iff, names_meaning_ok]
  constructor
  · rintro ⟨nonempty, all⟩
    refine ⟨nonempty, fun id member => ?_⟩
    obtain ⟨role, occurs, eq⟩ := all id member
    obtain ⟨spelling, authored⟩ := good role occurs
    refine ⟨eq ▸ spelling, role, occurs, eq, authored, ?_⟩
    intro other occurs' eq'
    exact unique_name unique occurs' occurs (eq'.trans eq.symm)
  · rintro ⟨nonempty, all⟩
    refine ⟨nonempty, fun id member => ?_⟩
    obtain ⟨_, role, occurs, eq, _, _⟩ := all id member
    exact ⟨role, occurs, eq⟩

open Aeneas.Bounded.Capacity

-- On the frozen target Role is 48 bytes and Text is 24 (layouts.tsv).
-- The loop begins with no seen names and consumes one role per pushed name.
-- Even the doubling branch fits: 2 * 24 bytes per processed role is
-- bounded by the byte size of the input role table.
theorem seen_capacity {roleCount required : Nat} (input : LengthFits 48 roleCount)
    (processed : required ≤ roleCount) : UniformAmortizedBound 24 required := by
  unfold UniformAmortizedBound
  refine ⟨(input.mono processed).1, ?_⟩
  have bytes := (input.mono processed).2
  rw [← Nat.mul_max_mul_right, Nat.max_le]
  exact ⟨by decide, by omega⟩

theorem seen_reserve {roleCount len cap : Nat} (input : LengthFits 48 roleCount)
    (processing : len < roleCount) (state : VecState 24 len cap) :
    ∃ next, AmortizedReserve 24 len cap 1 next ∧ VecState 24 (len + 1) next := by
  obtain ⟨next, reserve⟩ := amortized_reserve_of_uniform_bound state
    (seen_capacity (required := len + 1) input (Nat.succ_le_of_lt processing))
  exact ⟨next, reserve, reserve.post state⟩

/-- A name cloned before a push needs one exact byte-vector initialization
    within the original live byte length. This supplies layout arithmetic,
    independently of allocation success. -/
theorem clone_name_capacity (id : name.Text) (input : LengthFits 1 id.val.length) :
    name.Text.Insts.CoreCloneClone.clone id = .ok id ∧
      VecState 1 id.val.length id.val.length := by
  obtain ⟨cap, state, _, exactCap⟩ := exact_initialization input
  exact ⟨textClone id, exactCap (by decide) ▸ state⟩

section

private def empty : name.Text := (Str.ofBytes []).bytes
private def reader : name.Text := (Str.ofBytes [114]).bytes
private def writer : name.Text := (Str.ofBytes [119]).bytes
private def nearReader : name.Text := (Str.ofBytes [82]).bytes
private def retired : name.Text := (Str.ofBytes [108, 105, 115, 116, 86, 50]).bytes -- listV2

private def readRole : store.Role := ⟨reader, ⟨[⟨.Any, .Class .Read⟩], by decide⟩⟩
private def writeRole : store.Role := ⟨writer, ⟨[⟨.Any, .Class .Update⟩], by decide⟩⟩
private def retiredRole : store.Role := ⟨reader, ⟨[⟨.Any, .Operation retired⟩], by decide⟩⟩
private def badTypeRole : store.Role := ⟨writer,
  ⟨[⟨.Exact nearReader, .Operation retired⟩], by decide⟩⟩
private def emptySelectors : store.Role := ⟨writer, alloc.vec.Vec.new _⟩
private def emptyName : store.Role := ⟨empty, alloc.vec.Vec.new _⟩

private def catalog : descriptor.Catalog :=
  ⟨none, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
      alloc.vec.Vec.new _⟩⟩

private def table (entries : List store.Role)
    (fits : entries.length < UScalarTy.Usize.size := by decide) : store.Policy :=
  ⟨⟨entries, fits⟩, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

example : policy.expand.already_named ⟨[], by decide⟩ reader = .ok false := rfl
example : policy.expand.already_named ⟨[writer, reader], by decide⟩ reader = .ok true := rfl
example : policy.expand.already_named ⟨[reader, writer], by decide⟩ nearReader = .ok false := rfl

example : policy.expand.Policy.validate_roles (table []) catalog = .ok (.Ok ()) := rfl
example : policy.expand.Policy.validate_roles (table [readRole, writeRole]) catalog =
    .ok (.Ok ()) := rfl
example : policy.expand.Policy.validate_roles (table [emptyName]) catalog =
    .ok (.Err .InvalidRole) := rfl
example : policy.expand.Policy.validate_roles (table [readRole, writeRole, retiredRole]) catalog =
    .ok (.Err .InvalidRole) := rfl
example : policy.expand.Policy.validate_roles (table [retiredRole, readRole]) catalog =
    .ok (.Err .InvalidOperation) := rfl
example : policy.expand.Policy.validate_roles (table [badTypeRole, retiredRole]) catalog =
    .ok (.Err .InvalidResourceType) := rfl
example : policy.expand.Policy.validate_roles (table [readRole, emptySelectors, retiredRole])
    catalog = .ok (.Err .EmptySelection) := rfl

example : policy.expand.Policy.validate_names (table [readRole]) ⟨[], by decide⟩ =
    .ok (.Err .EmptySelection) := rfl
example : policy.expand.Policy.validate_names (table [readRole, writeRole])
    ⟨[writer, reader, writer], by decide⟩ = .ok (.Ok ()) := rfl
example : policy.expand.Policy.validate_names (table [readRole]) ⟨[reader, nearReader], by decide⟩ =
    .ok (.Err .InvalidRole) := rfl
example : policy.expand.Policy.validate_names (table [readRole]) ⟨[empty], by decide⟩ =
    .ok (.Err .InvalidRole) := rfl

-- A bare reference check looks only at name membership in a supplied table.
example : policy.expand.Policy.validate_names (table [emptyName]) ⟨[empty], by decide⟩ =
    .ok (.Ok ()) := rfl

end

#print axioms policy.expand.already_named
#print axioms policy.expand.Policy.validate_roles
#print axioms policy.expand.Policy.validate_names
#print axioms named
#print axioms RolesMeaning
#print axioms roles
#print axioms roles_iff
#print axioms roles_meaning_ok
#print axioms NamesMeaning
#print axioms names
#print axioms names_iff
#print axioms names_meaning_ok
#print axioms names_ok_of_roles_ok
#print axioms seen_capacity
#print axioms seen_reserve
#print axioms clone_name_capacity

end AuthzProof.Roles
