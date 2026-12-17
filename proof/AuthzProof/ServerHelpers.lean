module
public import AuthzProof.Scan
public import AuthzProof.Policy
public import AuthzProof.Pattern
public import AuthzProof.Ceiling
public import AuthzProof.Text

/-! Universal helper laws for the Server authorization flow. This module
    proves exact equations or first-event characterizations for `contains`,
    `contains_rpc` (conditional on `rpc_short`), `is_batch`, `is_partial`,
    `maybe_push_item_filter`, `failed_extra`, outcome/status constructors,
    denied-diagnostic/with-permission text joins, `finish_allow`,
    `finish_absent_allow`, `method_key`, `batch_primary_key` and the
    custom/standard `read_kind_for_maybe_custom` dispatch. It does not yet
    cover every helper used by `ServerFlow`; those branch equations therefore
    remain conditional on the helper-result hypotheses stated in their
    signatures. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.ServerHelpers
open AuthzProof

theorem contains_exact (values : Slice name.Text) (name1 : name.Text) :
    ∃ b, server.contains values name1 = .ok b ∧
      (b = true ↔ ∃ x ∈ values.val, x = name1) := by
  have h := Scan.any (fun iter => server.contains_loop.body name1 iter)
    (fun x : name.Text => x = name1)
    (by simp [server.contains_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      by_cases same : x = name1
      · left
        subst x
        exact ⟨rfl, by simp [server.contains_loop.body, IteratorSliceIter.next_cons,
          textEquality name1 name1]⟩
      · right
        exact ⟨same, by simp [server.contains_loop.body, IteratorSliceIter.next_cons,
          textEquality x name1, same]⟩)
    values.val
  obtain ⟨b, run, spec⟩ := h
  refine ⟨b, ?_, ?_⟩
  · simpa [server.contains, server.contains_loop, core.slice.iter.into_iter_eq_ok,
      alloc.vec.Vec.deref_eq, bind_ok] using run
  · simp [spec]

theorem contains_rpc_first_true (method : descriptor.Method) (values : Slice name.Text)
    (h : server.contains values method.rpc = .ok true) :
    server.contains_rpc method values = .ok true := by
  simp [server.contains_rpc, h, bind_ok]

theorem contains_rpc_first_false (method : descriptor.Method) (values : Slice name.Text)
    (t : name.Text) (h : server.contains values method.rpc = .ok false)
    (hr : server.rpc_short method.rpc = .ok t) :
    server.contains_rpc method values = server.contains values t := by
  simp [server.contains_rpc, h, hr, bind_ok]

theorem contains_rpc_true_if_short (method : descriptor.Method) (values : Slice name.Text)
    (t : name.Text) (h : server.contains values method.rpc = .ok false)
    (hr : server.rpc_short method.rpc = .ok t)
    (ht : server.contains values t = .ok true) :
    server.contains_rpc method values = .ok true := by
  rw [contains_rpc_first_false method values t h hr, ht]

theorem contains_rpc_false_iff (method : descriptor.Method) (values : Slice name.Text)
    (t : name.Text) (h : server.contains values method.rpc = .ok false)
    (hr : server.rpc_short method.rpc = .ok t)
    (ht : server.contains values t = .ok false) :
    server.contains_rpc method values = .ok false := by
  rw [contains_rpc_first_false method values t h hr, ht]

theorem is_batch_nonempty (method : descriptor.Method) (plan : request.Plan)
    (h : alloc.vec.Vec.is_empty plan.items = .ok false) :
    server.is_batch method plan = .ok true := by
  simp [server.is_batch, h, bind_ok]

theorem is_batch_empty_partial (method : descriptor.Method) (plan : request.Plan)
    (h : alloc.vec.Vec.is_empty plan.items = .ok true) (hp : plan.partial = true) :
    server.is_batch method plan = .ok true := by
  simp [server.is_batch, h, hp, bind_ok]

theorem is_batch_empty_no_batch (method : descriptor.Method) (plan : request.Plan)
    (h : alloc.vec.Vec.is_empty plan.items = .ok true) (hp : plan.partial = false)
    (hb : method.batch = none) :
    server.is_batch method plan = .ok false := by
  simp [server.is_batch, h, hp, hb, bind_ok]

theorem is_batch_empty_batch (method : descriptor.Method) (plan : request.Plan)
    (h : alloc.vec.Vec.is_empty plan.items = .ok true) (hp : plan.partial = false)
    (batch : descriptor.Batch) (hb : method.batch = some batch) :
    server.is_batch method plan = .ok true := by
  simp [server.is_batch, h, hp, hb, bind_ok]

theorem is_partial_false (method : descriptor.Method) (plan : request.Plan)
    (hp : plan.partial = false) :
    server.is_partial method plan = .ok false := by
  simp [server.is_partial, hp]

theorem is_partial_no_batch (method : descriptor.Method) (plan : request.Plan)
    (hp : plan.partial = true) (hb : method.batch = none) :
    server.is_partial method plan = .ok false := by
  simp [server.is_partial, hp, hb]

theorem is_partial_batch (method : descriptor.Method) (plan : request.Plan)
    (batch : descriptor.Batch) (hp : plan.partial = true)
    (hb : method.batch = some batch) :
    server.is_partial method plan =
      .ok (match batch.partial with
        | .Never => false
        | .Always => true
        | .RequestSelected => true) := by
  cases batch with
  | mk items parent hoisted part =>
    cases part <;> simp [server.is_partial, hp, hb, bind_ok]

theorem maybe_push_item_filter_none (obs : alloc.vec.Vec server.Obligation) :
    server.maybe_push_item_filter obs none = .ok obs := rfl

theorem maybe_push_item_filter_some (obs : alloc.vec.Vec server.Obligation)
    (perm : descriptor.Permission) (out : alloc.vec.Vec server.Obligation)
    (h : alloc.vec.Vec.push obs (.FilterItems perm.key) = .ok out) :
    server.maybe_push_item_filter obs (some perm) = .ok out := by
  simp [server.maybe_push_item_filter, textClone, h]


theorem decision_ne_allow_exact (d : policy.Decision) :
    core.cmp.PartialEq.ne.trait_default
        policy.Decision.Insts.CoreCmpPartialEqDecision d policy.Decision.Allow =
      .ok (match d with | .Allow => false | .Deny => true) := by
  cases d <;> rfl

theorem decision_eq_allow_exact (d : policy.Decision) :
    policy.Decision.Insts.CoreCmpPartialEqDecision.eq d policy.Decision.Allow =
      .ok (match d with | .Allow => true | .Deny => false) := by
  cases d <;> rfl

theorem failed_extra_exact (rules : Slice policy.Rule) (extra_keys : Slice name.Text)
    (target : name.Name) (facts : policy.Facts) (errors : policy.ErrorPolicy) :
    ∃ opt, server.failed_extra rules extra_keys target facts errors = .ok opt ∧
      (opt = none ↔ ∀ k ∈ extra_keys.val,
        AuthzProof.Decision.Allows rules.val k target facts errors) ∧
      (∀ k, opt = some k → Scan.First
        (fun k => ¬ AuthzProof.Decision.Allows rules.val k target facts errors)
        extra_keys.val k) := by
  let P : name.Text → Prop := fun k =>
    ¬ AuthzProof.Decision.Allows rules.val k target facts errors
  have h := Scan.lookup (fun iter => server.failed_extra_loop.body rules target facts errors iter)
    P
    (by simp [server.failed_extra_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs px
      obtain ⟨d0, hd0, allow, _⟩ := Decision.decision rules x target facts errors
      have neq : d0 ≠ policy.Decision.Allow := fun hx => px (allow.mp hx)
      have hne : core.cmp.PartialEq.ne.trait_default
          policy.Decision.Insts.CoreCmpPartialEqDecision d0 policy.Decision.Allow =
          .ok true := by
        rw [decision_ne_allow_exact]
        cases d0 with
        | Allow => exact (neq rfl).elim
        | Deny => rfl
      simp [server.failed_extra_loop.body, IteratorSliceIter.next_cons,
        show policy.decide rules x target facts errors = .ok d0 from hd0, hne, textClone])
    (by
      intro x xs nx
      have hx : AuthzProof.Decision.Allows rules.val x target facts errors :=
        Classical.not_not.mp nx
      obtain ⟨d0, hd0, allow, _⟩ := Decision.decision rules x target facts errors
      have hne : core.cmp.PartialEq.ne.trait_default
          policy.Decision.Insts.CoreCmpPartialEqDecision d0 policy.Decision.Allow =
          .ok false := by
        rw [decision_ne_allow_exact]
        have eq : d0 = policy.Decision.Allow := allow.mpr hx
        subst eq
        rfl
      simp [server.failed_extra_loop.body, IteratorSliceIter.next_cons,
        show policy.decide rules x target facts errors = .ok d0 from hd0, hne])
    extra_keys.val
  obtain ⟨opt, run, spec⟩ := h
  refine ⟨opt, ?_, ?_, ?_⟩
  · simpa [server.failed_extra, server.failed_extra_loop, core.slice.iter.iter_eq_ok,
      bind_ok] using run
  · cases opt with
    | none =>
      constructor
      · intro _ k hk
        exact Classical.not_not.mp (spec k hk)
      · intro _; rfl
    | some v =>
      constructor
      · intro h; cases h
      · intro all
        exact (spec.1 (all v spec.mem)).elim
  · intro k hk
    cases opt with
    | none => cases hk
    | some v =>
      injection hk with hv
      subst hv
      exact spec


def vecOne {α : Type} (x : α) : alloc.vec.Vec α :=
  ⟨[x], by change (1 : Nat) < 18446744073709551616; decide⟩

def vecZero {α : Type} : alloc.vec.Vec α :=
  ⟨[], by change (0 : Nat) < 18446744073709551616; decide⟩

private theorem new_vecZero {α : Type} : alloc.vec.Vec.new α = vecZero (α := α) := rfl

private theorem push_new {α : Type} (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.new α) x = .ok (vecOne x) := by
  rw [alloc.vec.Vec.push_eq_ok_iff]
  simp [alloc.vec.Vec.new, vecOne]

theorem outcome_one_exact (effect : server.Effect) :
    server.Outcome.one effect = .ok ⟨vecOne effect, vecZero⟩ := by
  unfold server.Outcome.one
  simp only [push_new, bind_ok]
  rfl

private theorem text_from_empty :
    name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []) =
      .ok (Str.ofBytes []).bytes := textFrom _

def emptyText : name.Text := (Str.ofBytes []).bytes

def invalidArgument (domain : name.Text) : server.Status :=
  ⟨.InvalidArgument, (Str.ofBytes [73,110,118,97,108,105,100,32,97,114,103,117,109,101,110,116,46]).bytes,
   (Str.ofBytes [73,78,86,65,76,73,68,95,65,82,71,85,77,69,78,84]).bytes,
   domain, emptyText, emptyText⟩

def notFound (domain : name.Text) : server.Status :=
  ⟨.NotFound, (Str.ofBytes [82,101,115,111,117,114,99,101,32,110,111,116,32,102,111,117,110,100,46]).bytes,
   (Str.ofBytes [78,79,84,95,70,79,85,78,68]).bytes,
   domain, emptyText, emptyText⟩

theorem invalid_argument_exact (domain : name.Text) :
    server.Status.invalid_argument domain = .ok (invalidArgument domain) := by
  unfold server.Status.invalid_argument
  simp only [server.Status.error, textFrom, textClone, bind_ok]
  rfl

theorem not_found_exact (domain : name.Text) :
    server.Status.not_found domain = .ok (notFound domain) := by
  unfold server.Status.not_found
  simp only [server.Status.error, textFrom, textClone, bind_ok]
  rfl

def effectForKind (kind : server.ReadKind) (target : name.Name) : server.Effect :=
  match kind with
  | .Read => .Read target
  | .Write => .Write target
  | .Delete => .Delete target
  | .OpenStream => .OpenStream
  | .List => .List target
  | .NoChange => .NoChange

theorem finish_allow_exact (kind : server.ReadKind) (validateOnly invalid : Bool)
    (domain : name.Text) (target : name.Name) :
    server.finish_allow kind validateOnly invalid domain target =
      .ok (if invalid then .Err (invalidArgument domain)
           else if validateOnly then .Ok ⟨vecOne .NoChange, vecZero⟩
           else .Ok ⟨vecOne (effectForKind kind target), vecZero⟩) := by
  unfold server.finish_allow
  by_cases hi : invalid = true
  · simp only [hi, ite_true, invalid_argument_exact, bind_ok]
  · have hif : invalid = false := by cases invalid <;> simp_all
    simp only [hif, Bool.false_eq_true, ite_false]
    by_cases hv : validateOnly = true
    · simp only [hv, ite_true, outcome_one_exact, bind_ok]
    · have hvf : validateOnly = false := by cases validateOnly <;> simp_all
      simp only [hvf, Bool.false_eq_true, ite_false]
      cases kind <;>
        simp [effectForKind, nameClone, outcome_one_exact, bind_ok]

def absentEffect (kind : server.ReadKind) (target : name.Name) : server.Effect :=
  match kind with
  | .Delete => .NoChange
  | _ => effectForKind kind target

theorem read_kind_eq_write_exact (k : server.ReadKind) :
    server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq k server.ReadKind.Write =
      .ok (match k with | .Write => true | _ => false) := by
  cases k <;> rfl

theorem read_kind_eq_delete_exact (k : server.ReadKind) :
    server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq k server.ReadKind.Delete =
      .ok (match k with | .Delete => true | _ => false) := by
  cases k <;> rfl

theorem finish_absent_allow_exact (kind : server.ReadKind) (validateOnly invalid : Bool)
    (domain : name.Text) (target : name.Name) :
    server.finish_absent_allow kind validateOnly invalid domain target =
      .ok (if invalid then .Err (invalidArgument domain)
           else if validateOnly then .Ok ⟨vecOne .NoChange, vecZero⟩
           else .Ok ⟨vecOne (absentEffect kind target), vecZero⟩) := by
  unfold server.finish_absent_allow
  by_cases hi : invalid = true
  · simp only [hi, ite_true, invalid_argument_exact, bind_ok]
  · have hif : invalid = false := by cases invalid <;> simp_all
    simp only [hif, Bool.false_eq_true, ite_false]
    by_cases hv : validateOnly = true
    · simp only [hv, ite_true, outcome_one_exact, bind_ok]
    · have hvf : validateOnly = false := by cases validateOnly <;> simp_all
      simp only [hvf, Bool.false_eq_true, ite_false]
      cases kind <;>
        simp [server.finish_allow, effectForKind, absentEffect, nameClone,
          outcome_one_exact, bind_ok, read_kind_eq_delete_exact]

def permPrefix : name.Text := (Str.ofBytes [80,101,114,109,105,115,115,105,111,110,32,39]).bytes
def deniedSuffix : name.Text := (Str.ofBytes [39,32,100,101,110,105,101,100,32,40,111,114,32,116,104,101,32,114,101,115,111,117,114,99,101,32,109,105,103,104,116,32,110,111,116,32,101,120,105,115,116,41,46]).bytes
def reasonText : name.Text := (Str.ofBytes [80,69,82,77,73,83,83,73,79,78,95,68,69,78,73,69,68]).bytes

private theorem str_empty_val {len : [].length < UScalarTy.Usize.size} {valid : ∀ x ∈ ([] : List Nat), x < 256} :
    (Str.ofBytes [] len valid).bytes.val = [] := rfl

theorem denied_diagnostic_empty (domain key resource : name.Text) (hempty : resource.val = [])
    (room : permPrefix.val.length + key.val.length + deniedSuffix.val.length < UScalarTy.Usize.size) :
    server.Status.denied_diagnostic domain key resource =
      .ok ⟨.PermissionDenied,
        (⟨permPrefix.val ++ key.val ++ deniedSuffix.val, by
          simp only [List.length_append] at room ⊢; omega⟩ : name.Text),
        reasonText, domain, key, resource⟩ := by
  unfold server.Status.denied_diagnostic
  have hpre : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes [80,101,114,109,105,115,115,105,111,110,32,39]) = .ok permPrefix := textFrom _
  have hreason : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes [80,69,82,77,73,83,83,73,79,78,95,68,69,78,73,69,68]) = .ok reasonText := textFrom _
  have hsuf : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes [39,32,100,101,110,105,101,100,32,40,111,114,32,116,104,101,32,114,101,115,111,117,114,99,101,32,109,105,103,104,116,32,110,111,116,32,101,120,105,115,116,41,46]) = .ok deniedSuffix := textFrom _
  have hemptyb : name.Text.is_empty resource = .ok true := by rw [textIsEmpty]; simp [hempty]
  have room1 : permPrefix.val.length + (Str.ofBytes []).bytes.val.length + key.val.length < UScalarTy.Usize.size := by
    simp only [str_empty_val, List.length_nil, Nat.add_zero]; omega
  obtain ⟨mid, hjoin1, hmid⟩ := AuthzProof.Text.join permPrefix (Str.ofBytes []) key room1
  have hmid' : mid.val = permPrefix.val ++ key.val := by
    rw [hmid]; simp only [str_empty_val, List.append_nil]
  have room2 : mid.val.length + (Str.ofBytes []).bytes.val.length + deniedSuffix.val.length < UScalarTy.Usize.size := by
    rw [hmid']; simp only [str_empty_val, List.length_nil, Nat.add_zero, List.length_append] at room ⊢; omega
  obtain ⟨out, hjoin2, hout⟩ := AuthzProof.Text.join mid (Str.ofBytes []) deniedSuffix room2
  have houtval : out.val = permPrefix.val ++ key.val ++ deniedSuffix.val := by
    rw [hout, hmid']; simp only [str_empty_val, List.append_nil, List.append_assoc]
  have houtEq : out = (⟨permPrefix.val ++ key.val ++ deniedSuffix.val, by
      simp only [List.length_append] at room ⊢; omega⟩ : name.Text) := Slice.val_inj houtval
  simp only [hpre, textClone, hemptyb, hsuf, hreason, bind_ok, ite_true]
  rw [hjoin1]
  simp only [bind_ok]
  rw [hjoin2]
  simp only [bind_ok]
  rw [houtEq]

abbrev resourceSep : Str := Str.ofBytes [39,32,100,101,110,105,101,100,32,111,110,32,114,101,115,111,117,114,99,101,32,39]
def resourceTail : name.Text := (Str.ofBytes [39,32,40,111,114,32,105,116,32,109,105,103,104,116,32,110,111,116,32,101,120,105,115,116,41,46]).bytes

theorem denied_diagnostic_nonempty (domain key resource : name.Text) (hne : resource.val ≠ [])
    (room : permPrefix.val.length + key.val.length + resourceSep.bytes.val.length + resource.val.length + resourceTail.val.length < UScalarTy.Usize.size) :
    server.Status.denied_diagnostic domain key resource =
      .ok ⟨.PermissionDenied,
        (⟨permPrefix.val ++ key.val ++ resourceSep.bytes.val ++ resource.val ++ resourceTail.val, by
          simp only [List.length_append] at room ⊢; omega⟩ : name.Text),
        reasonText, domain, key, resource⟩ := by
  unfold server.Status.denied_diagnostic
  have hpre : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes [80,101,114,109,105,115,115,105,111,110,32,39]) = .ok permPrefix := textFrom _
  have hreason : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes [80,69,82,77,73,83,83,73,79,78,95,68,69,78,73,69,68]) = .ok reasonText := textFrom _
  have htail : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes [39,32,40,111,114,32,105,116,32,109,105,103,104,116,32,110,111,116,32,101,120,105,115,116,41,46]) = .ok resourceTail := textFrom _
  have hemptyb : name.Text.is_empty resource = .ok false := by rw [textIsEmpty]; simp [hne]
  have room1 : permPrefix.val.length + (Str.ofBytes []).bytes.val.length + key.val.length < UScalarTy.Usize.size := by
    simp only [str_empty_val, List.length_nil, Nat.add_zero]; omega
  obtain ⟨mid, hjoin1, hmid⟩ := AuthzProof.Text.join permPrefix (Str.ofBytes []) key room1
  have hmid' : mid.val = permPrefix.val ++ key.val := by
    rw [hmid]; simp only [str_empty_val, List.append_nil]
  have room2 : mid.val.length + resourceSep.bytes.val.length + resource.val.length < UScalarTy.Usize.size := by
    rw [hmid']; simp only [List.length_append] at room ⊢; omega
  obtain ⟨mid2, hjoin2, hmid2⟩ := AuthzProof.Text.join mid (Str.ofBytes [39,32,100,101,110,105,101,100,32,111,110,32,114,101,115,111,117,114,99,101,32,39]) resource room2
  have hmid2' : mid2.val = permPrefix.val ++ key.val ++ resourceSep.bytes.val ++ resource.val := by
    rw [hmid2, hmid']
  have room3 : mid2.val.length + (Str.ofBytes []).bytes.val.length + resourceTail.val.length < UScalarTy.Usize.size := by
    rw [hmid2']; simp only [str_empty_val, List.length_nil, Nat.add_zero, List.length_append] at room ⊢; omega
  obtain ⟨out, hjoin3, hout⟩ := AuthzProof.Text.join mid2 (Str.ofBytes []) resourceTail room3
  have houtval : out.val = permPrefix.val ++ key.val ++ resourceSep.bytes.val ++ resource.val ++ resourceTail.val := by
    rw [hout, hmid2']; simp only [str_empty_val, List.append_nil, List.append_assoc]
  have houtEq : out = (⟨permPrefix.val ++ key.val ++ resourceSep.bytes.val ++ resource.val ++ resourceTail.val, by
      simp only [List.length_append] at room ⊢; omega⟩ : name.Text) := Slice.val_inj houtval
  simp only [hpre, textClone, hemptyb, hreason, bind_ok, Bool.false_eq_true, ite_false]
  rw [hjoin1]
  simp only [bind_ok]
  rw [hjoin2]
  simp only [bind_ok]
  rw [htail]
  simp only [bind_ok]
  rw [hjoin3]
  simp only [bind_ok]
  rw [houtEq]


theorem with_permission_empty_exact (denial : server.Status) (key : name.Text)
    (hempty : denial.resource.val = [])
    (room : permPrefix.val.length + key.val.length + deniedSuffix.val.length < UScalarTy.Usize.size) :
    server.Status.with_permission denial key =
      .ok ⟨.PermissionDenied,
        (⟨permPrefix.val ++ key.val ++ deniedSuffix.val, by
          simp only [List.length_append] at room ⊢; omega⟩ : name.Text),
        reasonText, denial.domain, key, denial.resource⟩ := by
  unfold server.Status.with_permission
  exact denied_diagnostic_empty denial.domain key denial.resource hempty room

theorem with_permission_nonempty_exact (denial : server.Status) (key : name.Text)
    (hne : denial.resource.val ≠ [])
    (room : permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      denial.resource.val.length + resourceTail.val.length < UScalarTy.Usize.size) :
    server.Status.with_permission denial key =
      .ok ⟨.PermissionDenied,
        (⟨permPrefix.val ++ key.val ++ resourceSep.bytes.val ++ denial.resource.val ++
          resourceTail.val, by
          simp only [List.length_append] at room ⊢; omega⟩ : name.Text),
        reasonText, denial.domain, key, denial.resource⟩ := by
  unfold server.Status.with_permission
  exact denied_diagnostic_nonempty denial.domain key denial.resource hne room


def methodKeySpecState (reqs : List descriptor.Requirement)
    (fallback chosen : name.Text) (hasFallback hasChosen : Bool) :
    name.Text × Bool × name.Text × Bool :=
  match reqs with
  | [] => (fallback, hasFallback, chosen, hasChosen)
  | r :: rs =>
    let fallback1 := if hasFallback then fallback else r.permission.key
    let chosen1 :=
      if hasChosen then chosen
      else if r.condition.isNone then r.permission.key
      else chosen
    let hasChosen1 := if hasChosen then true else if r.condition.isNone then true else false
    methodKeySpecState rs fallback1 chosen1 true hasChosen1

private theorem methodKeySpecState_cons (r : descriptor.Requirement)
    (rs : List descriptor.Requirement) (fallback chosen : name.Text)
    (hasFallback hasChosen : Bool) :
    methodKeySpecState (r :: rs) fallback chosen hasFallback hasChosen =
      let fallback1 := if hasFallback then fallback else r.permission.key
      let chosen1 :=
        if hasChosen then chosen
        else if r.condition.isNone then r.permission.key
        else chosen
      let hasChosen1 := if hasChosen then true else if r.condition.isNone then true else false
    methodKeySpecState rs fallback1 chosen1 true hasChosen1 := rfl

private theorem method_key_loop_runs (reqs : List descriptor.Requirement)
    (fallback chosen : name.Text) (hasFallback hasChosen : Bool) :
    ∃ n, n ≤ reqs.length + 1 ∧
      Runs (fun (it, fb, hfb, ch, hch) =>
          server.method_key_loop.body it fb hfb ch hch)
        (⟨reqs⟩, fallback, hasFallback, chosen, hasChosen) n
        (.ok (methodKeySpecState reqs fallback chosen hasFallback hasChosen)) := by
  induction reqs generalizing fallback chosen hasFallback hasChosen with
  | nil =>
    refine ⟨1, Nat.le_refl _, .done ?_⟩
    cases hasFallback <;> cases hasChosen <;>
      simp [server.method_key_loop.body, IteratorSliceIter.next_nil,
        methodKeySpecState]
  | cons r rs ih =>
    have hstep : server.method_key_loop.body ⟨r :: rs⟩ fallback hasFallback chosen hasChosen =
        .ok (.cont (⟨rs⟩,
          (if hasFallback then fallback else r.permission.key),
          true,
          (if hasChosen then chosen
           else if r.condition.isNone then r.permission.key else chosen),
          (if hasChosen then true
           else if r.condition.isNone then true else false))) := by
      simp only [server.method_key_loop.body, IteratorSliceIter.next_cons, bind_ok]
      cases hasFallback with
      | true =>
        simp only [ite_true]
        cases hasChosen with
        | true => simp
        | false =>
          cases hcond : r.condition.isNone <;>
            simp [core.option.Option.is_none, hcond, textClone]
      | false =>
        simp only [Bool.false_eq_true, ite_false, bind_ok, textClone]
        cases hasChosen with
        | true => simp
        | false =>
          cases hcond : r.condition.isNone <;>
            simp [core.option.Option.is_none, hcond]
    obtain ⟨n, bound, run⟩ := ih
      (if hasFallback then fallback else r.permission.key)
      (if hasChosen then chosen
       else if r.condition.isNone then r.permission.key else chosen)
      true
      (if hasChosen then true
       else if r.condition.isNone then true else false)
    refine ⟨n + 1, Nat.succ_le_succ bound, ?_⟩
    rw [methodKeySpecState_cons]
    exact .cont hstep run

def methodKeySpec (method : descriptor.Method) : name.Text :=
  let st := methodKeySpecState method.requirements.val
    emptyText emptyText false false
  if st.2.2.2 then st.2.2.1 else if st.2.1 then st.1 else emptyText

theorem method_key_exact (method : descriptor.Method) :
    server.method_key method = .ok (methodKeySpec method) := by
  unfold server.method_key
  have hfrom : name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []) =
      .ok emptyText := textFrom _
  obtain ⟨n, bound, run⟩ := method_key_loop_runs method.requirements.val
    emptyText emptyText false false
  have hloop := run.iterate_eq bound
  simp only [hfrom, bind_ok, core.slice.Slice.iter, alloc.vec.Vec.deref]
  -- Rewrite the loop result and inspect the final conditional.
  have hloop' : server.method_key_loop ⟨method.requirements.val⟩
      emptyText false emptyText false =
      .ok (methodKeySpecState method.requirements.val
        emptyText emptyText false false) := hloop
  simp only [hloop', bind_ok]
  unfold methodKeySpec
  generalize ht : methodKeySpecState method.requirements.val
      emptyText emptyText false false = st
  rcases st with ⟨fb, hfb, ch, hc⟩
  cases hc <;> cases hfb <;> simp

theorem batch_primary_key_exact (method : descriptor.Method) :
    server.batch_primary_key method = server.method_key method := rfl

theorem custom_read_kind_streaming (method : descriptor.Method)
    (h : method.server_streaming = true) :
    server.custom_read_kind method = .ok .OpenStream := by
  simp [server.custom_read_kind, h]

theorem custom_read_kind_delete (method : descriptor.Method)
    (hs : method.server_streaming = false)
    (hd : server.has_delete_requirement method.requirements = .ok true) :
    server.custom_read_kind method = .ok .Delete := by
  simp [server.custom_read_kind, hs, hd, bind_ok]

theorem custom_read_kind_write (method : descriptor.Method)
    (hs : method.server_streaming = false)
    (hd : server.has_delete_requirement method.requirements = .ok false)
    (hw : server.has_write_requirement method.requirements = .ok true) :
    server.custom_read_kind method = .ok .Write := by
  simp [server.custom_read_kind, hs, hd, hw, bind_ok]

theorem custom_read_kind_read (method : descriptor.Method)
    (hs : method.server_streaming = false)
    (hd : server.has_delete_requirement method.requirements = .ok false)
    (hw : server.has_write_requirement method.requirements = .ok false) :
    server.custom_read_kind method = .ok .Read := by
  simp [server.custom_read_kind, hs, hd, hw, bind_ok]

theorem read_kind_for_maybe_custom_custom (method : descriptor.Method)
    (kind : server.ReadKind)
    (haddr : method.address = none)
    (hkind : server.custom_read_kind method = .ok kind) :
    server.read_kind_for_maybe_custom method = .ok kind := by
  simp [server.read_kind_for_maybe_custom, haddr, hkind]

theorem read_kind_for_maybe_custom_standard (method : descriptor.Method)
    (address : descriptor.Address)
    (haddr : method.address = some address) :
    server.read_kind_for_maybe_custom method =
      server.read_kind_for_method method.server_streaming address.operation := by
  simp [server.read_kind_for_maybe_custom, haddr]


theorem access_class_eq_result (a b : descriptor.AccessClass) :
    ∃ r : Bool,
      descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq a b = .ok r ∧
      (r = true ↔ a = b) := by
  cases a <;> cases b <;>
    first
    | exact ⟨true, rfl, by simp⟩
    | exact ⟨false, rfl, by simp⟩

private theorem permits_body_step (permission : descriptor.Permission)
    (entry : policy.Limit) (tail : List policy.Limit) :
    (∃ r : Bool,
      policy.Ceiling.permits_loop.body permission ⟨entry :: tail⟩ = .ok (.done r)) ∨
    policy.Ceiling.permits_loop.body permission ⟨entry :: tail⟩ =
      .ok (.cont ⟨tail⟩) := by
  rcases entry with ⟨resource, cls⟩
  obtain ⟨matched, hmatched, _⟩ :=
    access_class_eq_result cls permission.class
  cases matched with
  | false =>
    right
    simp [policy.Ceiling.permits_loop.body, IteratorSliceIter.next_cons, hmatched]
  | true =>
    cases resource with
    | Any =>
      left
      refine ⟨true, ?_⟩
      simp [policy.Ceiling.permits_loop.body, IteratorSliceIter.next_cons, hmatched,
        policy.ResourceType.matches]
    | Exact value =>
      have heq := textEquality value permission.resource_type
      cases hdec : decide (value = permission.resource_type) with
      | true =>
        left
        refine ⟨true, ?_⟩
        simp [policy.Ceiling.permits_loop.body, IteratorSliceIter.next_cons, hmatched,
          policy.ResourceType.matches, heq, hdec]
      | false =>
        right
        simp [policy.Ceiling.permits_loop.body, IteratorSliceIter.next_cons, hmatched,
          policy.ResourceType.matches, heq, hdec]

private theorem permits_loop_runs (entries : List policy.Limit)
    (permission : descriptor.Permission) :
    ∃ n b, n ≤ entries.length + 1 ∧
      Runs (fun iter => policy.Ceiling.permits_loop.body permission iter)
        ⟨entries⟩ n (.ok b) := by
  induction entries with
  | nil =>
    exact ⟨1, false, Nat.le_refl _, .done (by
      simp [policy.Ceiling.permits_loop.body, IteratorSliceIter.next_nil])⟩
  | cons entry tail ih =>
    obtain ⟨n, b, bound, run⟩ := ih
    rcases permits_body_step permission entry tail with ⟨r, hdone⟩ | hcont
    · exact ⟨1, r, by simp, .done hdone⟩
    · refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_⟩
      exact .cont hcont run

theorem permits_total (ceiling : policy.Ceiling)
    (permission : descriptor.Permission) :
    ∃ b, policy.Ceiling.permits ceiling permission = .ok b := by
  cases ceiling with
  | Unrestricted => exact ⟨true, rfl⟩
  | Restricted entries =>
    obtain ⟨n, b, bound, run⟩ := permits_loop_runs entries.val permission
    have exec : policy.Ceiling.permits_loop ⟨entries.val⟩ permission = .ok b :=
      run.iterate_eq bound
    exact ⟨b, by
      simp [policy.Ceiling.permits, core.slice.iter.iter_eq_ok, bind_ok,
        alloc.vec.Vec.deref_eq] at exec ⊢
      exact exec⟩

private theorem firstBoundLoop_none_aux (checks : List request.Check)
    (caller : server.Caller) (domain : name.Text)
    (h : ∀ c ∈ checks,
      policy.Ceiling.permits caller.credential c.permission = .ok true) :
    ∃ n, n ≤ checks.length + 1 ∧
      Runs (fun iter => server.first_bound_credential_denial_loop.body
          caller domain iter)
        ⟨checks⟩ n (.ok none) := by
  induction checks with
  | nil =>
    exact ⟨1, Nat.le_refl _, .done (by
      simp [server.first_bound_credential_denial_loop.body,
        IteratorSliceIter.next_nil])⟩
  | cons check tail ih =>
    have hhead := h check List.mem_cons_self
    have htail : ∀ c ∈ tail,
        policy.Ceiling.permits caller.credential c.permission = .ok true := by
      intro c hc; exact h c (List.mem_cons_of_mem _ hc)
    obtain ⟨n, bound, run⟩ := ih htail
    refine ⟨n + 1, Nat.succ_le_succ bound, ?_⟩
    have step : server.first_bound_credential_denial_loop.body caller domain
        ⟨check :: tail⟩ = .ok (.cont ⟨tail⟩) := by
      simp [server.first_bound_credential_denial_loop.body,
        IteratorSliceIter.next_cons, hhead]
    exact .cont step run

theorem first_bound_credential_denial_none (plan : request.Plan)
    (caller : server.Caller) (domain : name.Text)
    (h : ∀ c ∈ plan.operation.val,
      policy.Ceiling.permits caller.credential c.permission = .ok true) :
    server.first_bound_credential_denial plan caller domain = .ok none := by
  obtain ⟨n, bound, run⟩ := firstBoundLoop_none_aux plan.operation.val caller domain h
  have exec : server.first_bound_credential_denial_loop ⟨plan.operation.val⟩
      caller domain = .ok none := run.iterate_eq bound
  simp only [server.first_bound_credential_denial, alloc.vec.Vec.deref_eq,
    core.slice.iter.iter_eq_ok, bind_ok]
  simpa [server.first_bound_credential_denial_loop] using exec

private theorem firstBoundLoop_first_aux (before after : List request.Check)
    (c : request.Check) (caller : server.Caller) (domain : name.Text)
    (st : server.Status)
    (hbefore : ∀ x ∈ before,
      policy.Ceiling.permits caller.credential x.permission = .ok true)
    (hc : policy.Ceiling.permits caller.credential c.permission = .ok false)
    (hdenial : server.check_denial domain c = .ok st) :
    ∃ n, n ≤ (before ++ c :: after).length + 1 ∧
      Runs (fun iter => server.first_bound_credential_denial_loop.body
          caller domain iter)
        ⟨before ++ c :: after⟩ n (.ok (some st)) := by
  induction before with
  | nil =>
    refine ⟨1, by simp, .done ?_⟩
    simp [server.first_bound_credential_denial_loop.body,
      IteratorSliceIter.next_cons, hc, hdenial]
  | cons x xs ih =>
    have hx := hbefore x List.mem_cons_self
    have hxs : ∀ y ∈ xs,
        policy.Ceiling.permits caller.credential y.permission = .ok true := by
      intro y hy; exact hbefore y (List.mem_cons_of_mem _ hy)
    obtain ⟨n, bound, run⟩ := ih hxs
    refine ⟨n + 1, Nat.succ_le_succ (by simpa [List.length_cons] using bound), ?_⟩
    have step : server.first_bound_credential_denial_loop.body caller domain
        ⟨x :: (xs ++ c :: after)⟩ = .ok (.cont ⟨xs ++ c :: after⟩) := by
      simp [server.first_bound_credential_denial_loop.body,
        IteratorSliceIter.next_cons, hx]
    exact .cont step run

theorem first_bound_credential_denial_first (plan : request.Plan)
    (caller : server.Caller) (domain : name.Text)
    (before after : List request.Check) (c : request.Check) (st : server.Status)
    (hsplit : plan.operation.val = before ++ c :: after)
    (hbefore : ∀ x ∈ before,
      policy.Ceiling.permits caller.credential x.permission = .ok true)
    (hc : policy.Ceiling.permits caller.credential c.permission = .ok false)
    (hdenial : server.check_denial domain c = .ok st) :
    server.first_bound_credential_denial plan caller domain = .ok (some st) := by
  obtain ⟨n, bound, run⟩ := firstBoundLoop_first_aux before after c caller domain st
    hbefore hc hdenial
  have exec : server.first_bound_credential_denial_loop
      ⟨before ++ c :: after⟩ caller domain = .ok (some st) := run.iterate_eq bound
  simp only [server.first_bound_credential_denial, alloc.vec.Vec.deref_eq,
    core.slice.iter.iter_eq_ok, bind_ok]
  rw [hsplit]
  simpa [server.first_bound_credential_denial_loop] using exec


def StaticCheckPasses (method : descriptor.Method) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (check : request.Check) : Prop :=
  check.address ≠ .Unbound ∧
    ∃ p, server.method_check_preview method check rules errors = .ok p ∧
      (p = .Pending ∨ p = .Allowed)

def StaticCheckDenies (method : descriptor.Method) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (domain : name.Text) (check : request.Check)
    (st : server.Status) : Prop :=
  (check.address = .Unbound ∧ server.check_denial domain check = .ok st) ∨
  (check.address ≠ .Unbound ∧
    ∃ p, server.method_check_preview method check rules errors = .ok p ∧
      p = .Refuse ∧ server.check_denial domain check = .ok st)

private theorem static_cont_step (method : descriptor.Method)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) (domain : name.Text)
    (check : request.Check) (tail : List request.Check)
    (h : StaticCheckPasses method rules errors check) :
    server.first_static_denial_loop.body method rules errors domain
      ⟨check :: tail⟩ = .ok (.cont ⟨tail⟩) := by
  rcases check with ⟨permission, target, supplied, address⟩
  rcases h with ⟨hne, p, hp, hpcase⟩
  cases address with
  | Unbound => exact (hne rfl).elim
  | Concrete value =>
    simp only [server.first_static_denial_loop.body, IteratorSliceIter.next_cons,
      bind_ok, Bool.false_eq_true, ite_false, ite_true]
    rw [hp]
    rcases hpcase with rfl | rfl <;> simp
  | Wildcard value =>
    simp only [server.first_static_denial_loop.body, IteratorSliceIter.next_cons,
      bind_ok, Bool.false_eq_true, ite_false, ite_true]
    rw [hp]
    rcases hpcase with rfl | rfl <;> simp

private theorem static_done_step (method : descriptor.Method)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) (domain : name.Text)
    (check : request.Check) (tail : List request.Check) (st : server.Status)
    (h : StaticCheckDenies method rules errors domain check st) :
    server.first_static_denial_loop.body method rules errors domain
      ⟨check :: tail⟩ = .ok (.done (some st)) := by
  rcases check with ⟨permission, target, supplied, address⟩
  rcases h with ⟨haddr, hdenial⟩ | ⟨hne, p, hp, hpcase, hdenial⟩
  · subst haddr
    simp only [server.first_static_denial_loop.body, IteratorSliceIter.next_cons,
      bind_ok, Bool.false_eq_true, ite_false, ite_true]
    simp [hdenial]
  · cases address with
    | Unbound => exact (hne rfl).elim
    | Concrete value =>
      simp only [server.first_static_denial_loop.body, IteratorSliceIter.next_cons,
        bind_ok, Bool.false_eq_true, ite_false, ite_true]
      rw [hp]
      rcases hpcase with rfl
      simp [hdenial]
    | Wildcard value =>
      simp only [server.first_static_denial_loop.body, IteratorSliceIter.next_cons,
        bind_ok, Bool.false_eq_true, ite_false, ite_true]
      rw [hp]
      rcases hpcase with rfl
      simp [hdenial]

private theorem firstStaticLoop_none_aux (method : descriptor.Method)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) (domain : name.Text)
    (checks : List request.Check)
    (h : ∀ c ∈ checks, StaticCheckPasses method rules errors c) :
    ∃ n, n ≤ checks.length + 1 ∧
      Runs (fun iter => server.first_static_denial_loop.body
          method rules errors domain iter)
        ⟨checks⟩ n (.ok none) := by
  induction checks with
  | nil =>
    exact ⟨1, Nat.le_refl _, .done (by
      simp [server.first_static_denial_loop.body, IteratorSliceIter.next_nil])⟩
  | cons check tail ih =>
    have hhead := h check List.mem_cons_self
    have htail : ∀ c ∈ tail, StaticCheckPasses method rules errors c := by
      intro c hc; exact h c (List.mem_cons_of_mem _ hc)
    obtain ⟨n, bound, run⟩ := ih htail
    refine ⟨n + 1, Nat.succ_le_succ bound, ?_⟩
    exact .cont (static_cont_step method rules errors domain check tail hhead) run

theorem first_static_denial_none (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain : name.Text)
    (h : ∀ c ∈ plan.operation.val, StaticCheckPasses method rules errors c) :
    server.first_static_denial method plan rules errors domain = .ok none := by
  obtain ⟨n, bound, run⟩ := firstStaticLoop_none_aux method rules errors domain
    plan.operation.val h
  have exec : server.first_static_denial_loop ⟨plan.operation.val⟩
      method rules errors domain = .ok none := run.iterate_eq bound
  simp only [server.first_static_denial, alloc.vec.Vec.deref_eq,
    core.slice.iter.iter_eq_ok, bind_ok]
  simpa [server.first_static_denial_loop] using exec

private theorem firstStaticLoop_first_aux (method : descriptor.Method)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) (domain : name.Text)
    (before after : List request.Check) (c : request.Check) (st : server.Status)
    (hbefore : ∀ x ∈ before, StaticCheckPasses method rules errors x)
    (hc : StaticCheckDenies method rules errors domain c st) :
    ∃ n, n ≤ (before ++ c :: after).length + 1 ∧
      Runs (fun iter => server.first_static_denial_loop.body
          method rules errors domain iter)
        ⟨before ++ c :: after⟩ n (.ok (some st)) := by
  induction before with
  | nil =>
    refine ⟨1, by simp, .done ?_⟩
    exact static_done_step method rules errors domain c after st hc
  | cons x xs ih =>
    have hx := hbefore x List.mem_cons_self
    have hxs : ∀ y ∈ xs, StaticCheckPasses method rules errors y := by
      intro y hy; exact hbefore y (List.mem_cons_of_mem _ hy)
    obtain ⟨n, bound, run⟩ := ih hxs
    refine ⟨n + 1, Nat.succ_le_succ (by simpa [List.length_cons] using bound), ?_⟩
    exact .cont (static_cont_step method rules errors domain x (xs ++ c :: after) hx) run

theorem first_static_denial_first (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain : name.Text) (before after : List request.Check)
    (c : request.Check) (st : server.Status)
    (hsplit : plan.operation.val = before ++ c :: after)
    (hbefore : ∀ x ∈ before, StaticCheckPasses method rules errors x)
    (hc : StaticCheckDenies method rules errors domain c st) :
    server.first_static_denial method plan rules errors domain = .ok (some st) := by
  obtain ⟨n, bound, run⟩ := firstStaticLoop_first_aux method rules errors domain
    before after c st hbefore hc
  have exec : server.first_static_denial_loop ⟨before ++ c :: after⟩
      method rules errors domain = .ok (some st) := run.iterate_eq bound
  simp only [server.first_static_denial, alloc.vec.Vec.deref_eq,
    core.slice.iter.iter_eq_ok, bind_ok]
  rw [hsplit]
  simpa [server.first_static_denial_loop] using exec


def PendingAt (method : descriptor.Method) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (check : request.Check) : Prop :=
  ∃ p, server.method_check_preview method check rules errors = .ok p ∧
    p = .Pending

def NotPendingAt (method : descriptor.Method) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (check : request.Check) : Prop :=
  ∃ p, server.method_check_preview method check rules errors = .ok p ∧
    p ≠ .Pending

private theorem pending_step_cont (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (index next : Std.Usize)
    (check : request.Check)
    (hstart : index.val < plan.operation.val.length)
    (hget : plan.operation.val[index.val] = check)
    (hpass : NotPendingAt method rules errors check)
    (hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next) :
    server.pending_index_loop.body method plan rules errors index =
      .ok (.cont next) := by
  obtain ⟨p, hp, hne⟩ := hpass
  have hless : index < alloc.vec.Vec.len plan.operation := by
    show index.val < plan.operation.val.length
    exact hstart
  have hindex : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice request.Check) plan.operation index =
      .ok check := by
    apply Slice.index_usize_eq_ok_iff.mpr
    refine ⟨hstart, ?_⟩
    simpa using hget
  simp only [server.pending_index_loop.body, hless, ite_true]
  rw [hindex]
  simp only [bind_ok, hp]
  cases p with
  | Refuse => simp [hnext]
  | Pending => exact (hne rfl).elim
  | Allowed => simp [hnext]

private theorem pending_step_done (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (index : Std.Usize)
    (check : request.Check)
    (hstart : index.val < plan.operation.val.length)
    (hget : plan.operation.val[index.val] = check)
    (hhit : PendingAt method rules errors check) :
    server.pending_index_loop.body method plan rules errors index =
      .ok (.done (some index)) := by
  rcases hhit with ⟨p, hp, hpending⟩
  subst hpending
  have hless : index < alloc.vec.Vec.len plan.operation := by
    show index.val < plan.operation.val.length
    exact hstart
  have hindex : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice request.Check) plan.operation index =
      .ok check := by
    apply Slice.index_usize_eq_ok_iff.mpr
    refine ⟨hstart, ?_⟩
    simpa using hget
  simp only [server.pending_index_loop.body, hless, ite_true]
  rw [hindex]
  simp only [bind_ok, hp]
  simp

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem pending_index_none_aux (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (start : Std.Usize)
    (xs : List request.Check)
    (hd : plan.operation.val.drop start.val = xs)
    (hfit : start.val + xs.length = plan.operation.val.length)
    (hpass : ∀ c ∈ xs, NotPendingAt method rules errors c) :
    ∃ n, n ≤ xs.length + 1 ∧
      Runs (fun idx => server.pending_index_loop.body method plan rules errors idx)
        start n (.ok none) := by
  induction xs generalizing start with
  | nil =>
    have hnot : ¬ start.val < plan.operation.val.length := by
      simp at hfit; omega
    have hless : ¬ start < alloc.vec.Vec.len plan.operation := by
      show ¬ start.val < plan.operation.val.length
      exact hnot
    refine ⟨1, Nat.le_refl _, .done ?_⟩
    simp [server.pending_index_loop.body, hless]
  | cons c cs ih =>
    have hstart : start.val < plan.operation.val.length := by
      simp at hfit; omega
    have hhead := drop_head_eq hstart hd
    let next : Std.Usize := ⟨start.val + 1, by
      have := plan.operation.bound; omega⟩
    have hnext : start + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt start (⟨1, by decide⟩ : Std.Usize) (by
        show start.val + 1 < UScalarTy.Usize.size
        have := plan.operation.bound; omega)
    have hstep := pending_step_cont method plan rules errors start next c hstart
      hhead.1 (hpass c List.mem_cons_self) hnext
    have htailPass : ∀ x ∈ cs, NotPendingAt method rules errors x := by
      intro x hx; exact hpass x (List.mem_cons_of_mem _ hx)
    have hfitTail : next.val + cs.length = plan.operation.val.length := by
      simp [next] at hfit ⊢; omega
    have hdTail : plan.operation.val.drop next.val = cs := by
      simpa [next] using hhead.2
    obtain ⟨n, bound, run⟩ := ih next hdTail hfitTail htailPass
    refine ⟨n + 1, Nat.succ_le_succ (by simpa [List.length_cons] using bound), ?_⟩
    exact .cont hstep run

theorem pending_index_none (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (hpass : ∀ c ∈ plan.operation.val, NotPendingAt method rules errors c) :
    server.pending_index method plan rules errors = .ok none := by
  obtain ⟨n, bound, run⟩ := pending_index_none_aux method plan rules errors
    (⟨0, by decide⟩ : Std.Usize) plan.operation.val
    (by simp) (by simp) hpass
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := plan.operation.bound
    omega
  have exec : server.pending_index_loop method plan rules errors
      (⟨0, by decide⟩ : Std.Usize) = .ok none := by
    unfold server.pending_index_loop loop
    exact run.iterate_eq steps
  simpa [server.pending_index] using exec

private theorem pending_index_first_aux (method : descriptor.Method)
    (plan : request.Plan) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (start : Std.Usize)
    (before after : List request.Check) (c : request.Check)
    (hd : plan.operation.val.drop start.val = before ++ c :: after)
    (hfit : start.val + (before ++ c :: after).length =
      plan.operation.val.length)
    (hpass : ∀ x ∈ before, NotPendingAt method rules errors x)
    (hhit : PendingAt method rules errors c) :
    ∃ idx, idx.val = start.val + before.length ∧
      ∃ n, n ≤ before.length + 1 ∧
        Runs (fun idx => server.pending_index_loop.body method plan rules errors idx)
          start n (.ok (some idx)) := by
  induction before generalizing start with
  | nil =>
    have hstart : start.val < plan.operation.val.length := by
      simp at hfit; omega
    have hhead := drop_head_eq hstart hd
    have hstep := pending_step_done method plan rules errors start c hstart
      hhead.1 hhit
    exact ⟨start, by simp, 1, Nat.le_refl _, .done hstep⟩
  | cons x xs ih =>
    have hstart : start.val < plan.operation.val.length := by
      simp at hfit; omega
    have hhead := drop_head_eq hstart hd
    let next : Std.Usize := ⟨start.val + 1, by
      have := plan.operation.bound; omega⟩
    have hnext : start + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt start (⟨1, by decide⟩ : Std.Usize) (by
        show start.val + 1 < UScalarTy.Usize.size
        have := plan.operation.bound; omega)
    have hstep := pending_step_cont method plan rules errors start next x hstart
      hhead.1 (hpass x List.mem_cons_self) hnext
    have hpassTail : ∀ y ∈ xs, NotPendingAt method rules errors y := by
      intro y hy; exact hpass y (List.mem_cons_of_mem _ hy)
    have hfitTail : next.val + (xs ++ c :: after).length =
        plan.operation.val.length := by
      simp [next] at hfit ⊢; omega
    have hdTail : plan.operation.val.drop next.val = xs ++ c :: after := by
      simpa [next] using hhead.2
    obtain ⟨idx, hidx, n, bound, run⟩ :=
      ih next hdTail hfitTail hpassTail
    refine ⟨idx, ?_, n + 1, ?_, ?_⟩
    · simp [next] at hidx ⊢; omega
    · simpa [List.length_cons] using Nat.succ_le_succ bound
    · exact .cont hstep run

theorem pending_index_first (method : descriptor.Method) (plan : request.Plan)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (before after : List request.Check) (c : request.Check)
    (hsplit : plan.operation.val = before ++ c :: after)
    (hpass : ∀ x ∈ before, NotPendingAt method rules errors x)
    (hhit : PendingAt method rules errors c) :
    ∃ idx, idx.val = before.length ∧
      server.pending_index method plan rules errors = .ok (some idx) := by
  have hd : plan.operation.val.drop (⟨0, by decide⟩ : Std.Usize).val =
      before ++ c :: after := by
    simp [hsplit]
  have hfit : (⟨0, by decide⟩ : Std.Usize).val +
      (before ++ c :: after).length = plan.operation.val.length := by
    simp [hsplit]
  obtain ⟨idx, hidx, n, bound, run⟩ := pending_index_first_aux method plan
    rules errors (⟨0, by decide⟩ : Std.Usize) before after c hd hfit hpass hhit
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have hlen := plan.operation.bound
    have hbound : n ≤ before.length + 1 := bound
    have hlist := hsplit
    have hless : before.length + 1 ≤ plan.operation.val.length := by
      rw [hlist]; simp [List.length_append]
    omega
  have exec : server.pending_index_loop method plan rules errors
      (⟨0, by decide⟩ : Std.Usize) = .ok (some idx) := by
    unfold server.pending_index_loop loop
    exact run.iterate_eq steps
  refine ⟨idx, by simpa using hidx, ?_⟩
  simpa [server.pending_index] using exec

def SameAtom (a b : domain.Atom) : Prop :=
  match a, b with
  | .Literal x, .Literal y => x = y
  | .Id _, .Id _ => True
  | _, _ => False

inductive SameAtoms : List domain.Atom → List domain.Atom → Prop
  | nil : SameAtoms [] []
  | cons {a b xs ys} : SameAtom a b → SameAtoms xs ys →
      SameAtoms (a :: xs) (b :: ys)

theorem SameAtoms.cons_iff {a b xs ys} :
    SameAtoms (a :: xs) (b :: ys) ↔ SameAtom a b ∧ SameAtoms xs ys := by
  constructor
  · intro h; cases h with | cons h1 h2 => exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact .cons h1 h2

theorem SameAtoms.length_eq {xs ys} (h : SameAtoms xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem sharedTextNeExact (a b : name.Text) :
    core.cmp.impls.PartialEqShared.ne name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (! decide (a = b)) := by
  unfold core.cmp.impls.PartialEqShared.ne
  change core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b = _
  unfold core.cmp.PartialEq.ne.trait_default
  simp only [textEquality a b, bind_ok]
  cases decide (a = b) <;> rfl

private theorem pattern_step_cont (v v1 : alloc.vec.Vec domain.Atom)
    (i : Std.Usize) (a a1 : domain.Atom)
    (hlt : i.val < v.val.length) (hlt1 : i.val < v1.val.length)
    (hget : v.val[i.val] = a) (hget1 : v1.val[i.val] = a1)
    (hsame : SameAtom a a1) :
    ∃ j : Std.Usize, j.val = i.val + 1 ∧
      server.pattern_same_loop.body v v1 i = .ok (.cont j) := by
  have hcond : i < alloc.vec.Vec.len v := hlt
  have hbound : i.val + 1 < UScalarTy.Usize.size := by
    have := v.bound; omega
  let j : Std.Usize := ⟨i.val + 1, hbound⟩
  have hsum : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
    UScalar.add_of_lt i _ hbound
  have hidxV : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice domain.Atom) v i = .ok a := by
    apply Slice.index_usize_eq_ok_iff.mpr
    refine ⟨hlt, ?_⟩
    simpa using hget
  have hidxV1 : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice domain.Atom) v1 i = .ok a1 := by
    apply Slice.index_usize_eq_ok_iff.mpr
    refine ⟨hlt1, ?_⟩
    simpa using hget1
  refine ⟨j, rfl, ?_⟩
  cases a with
  | Literal u =>
    cases a1 with
    | Literal w =>
      have hu : u = w := hsame
      have hne : core.cmp.impls.PartialEqShared.ne name.Text.Insts.CoreCmpPartialEqText
          u w = .ok false := by
        simp [sharedTextNeExact, hu]
      simp [server.pattern_same_loop.body, hcond, hidxV, hidxV1, hne, hsum]
    | Id l => exact absurd hsame (by simp [SameAtom])
  | Id l =>
    cases a1 with
    | Literal w => exact absurd hsame (by simp [SameAtom])
    | Id m =>
      simp [server.pattern_same_loop.body, hcond, hidxV, hidxV1, hsum]

private theorem pattern_step_false (v v1 : alloc.vec.Vec domain.Atom)
    (i : Std.Usize) (a a1 : domain.Atom)
    (hlt : i.val < v.val.length) (hlt1 : i.val < v1.val.length)
    (hget : v.val[i.val] = a) (hget1 : v1.val[i.val] = a1)
    (hnot : ¬ SameAtom a a1) :
    server.pattern_same_loop.body v v1 i = .ok (.done false) := by
  have hcond : i < alloc.vec.Vec.len v := hlt
  have hidxV : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice domain.Atom) v i = .ok a := by
    apply Slice.index_usize_eq_ok_iff.mpr
    refine ⟨hlt, ?_⟩
    simpa using hget
  have hidxV1 : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice domain.Atom) v1 i = .ok a1 := by
    apply Slice.index_usize_eq_ok_iff.mpr
    refine ⟨hlt1, ?_⟩
    simpa using hget1
  cases a with
  | Literal u =>
    cases a1 with
    | Literal w =>
      have huw : u ≠ w := hnot
      have hne : core.cmp.impls.PartialEqShared.ne name.Text.Insts.CoreCmpPartialEqText
          u w = .ok true := by
        simp [sharedTextNeExact, huw]
      simp [server.pattern_same_loop.body, hcond, hidxV, hidxV1, hne]
    | Id l => simp [server.pattern_same_loop.body, hcond, hidxV, hidxV1]
  | Id l =>
    cases a1 with
    | Literal w => simp [server.pattern_same_loop.body, hcond, hidxV, hidxV1]
    | Id m => exact (hnot trivial).elim

private theorem pattern_same_loop_aux (v v1 : alloc.vec.Vec domain.Atom)
    (sameLen : v1.val.length = v.val.length) :
    ∀ (rest : List domain.Atom) (i : Std.Usize),
      i.val + rest.length = v.val.length →
      v.val.drop i.val = rest →
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (fun idx => server.pattern_same_loop.body v v1 idx) i n (.ok b) ∧
        (b = true ↔ SameAtoms rest (v1.val.drop i.val)) := by
  intro rest
  induction rest with
  | nil =>
    intro i hfit hdrop
    have hnot : ¬ i < alloc.vec.Vec.len v := by
      show ¬ i.val < v.val.length
      simp at hfit
      omega
    have hdrop1 : v1.val.drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      simp at hfit
      omega
    refine ⟨1, true, Nat.le_refl _, .done ?_, ?_⟩
    · simp [server.pattern_same_loop.body, hnot]
    · rw [hdrop1]
      exact ⟨fun _ => SameAtoms.nil, fun _ => rfl⟩
  | cons a rest ih =>
    intro i hfit hdrop
    have hlt : i.val < v.val.length := by simp at hfit; omega
    have hlt1 : i.val < v1.val.length := by omega
    have hget : v.val[i.val] = a := (drop_head_eq hlt hdrop).1
    have htail : v.val.drop (i.val + 1) = rest := (drop_head_eq hlt hdrop).2
    have hdrop1 : v1.val.drop i.val = v1.val[i.val] :: v1.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt1
    by_cases hs : SameAtom a (v1.val[i.val])
    · obtain ⟨j, hj, step⟩ :=
        pattern_step_cont v v1 i a (v1.val[i.val]) hlt hlt1 hget rfl hs
      have hfitTail : j.val + rest.length = v.val.length := by
        rw [hj]; simp only [List.length_cons] at hfit; omega
      have htail' : v.val.drop j.val = rest := by rw [hj]; exact htail
      obtain ⟨n, b, bound, run, meaning⟩ := ih j hfitTail htail'
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont step run, ?_⟩
      have hdropJ : v1.val.drop j.val = v1.val.drop (i.val + 1) := by rw [hj]
      constructor
      · intro hb
        have hm := meaning.mp hb
        rw [hdropJ] at hm
        rw [hdrop1]
        exact SameAtoms.cons hs hm
      · intro hall
        rw [hdrop1, SameAtoms.cons_iff] at hall
        apply meaning.mpr
        rw [hdropJ]
        exact hall.2
    · have step := pattern_step_false v v1 i a (v1.val[i.val]) hlt hlt1 hget rfl hs
      refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done step, ?_⟩
      constructor
      · intro h; cases h
      · intro hall
        rw [hdrop1, SameAtoms.cons_iff] at hall
        exact False.elim (hs hall.1)

theorem pattern_same_exact (left right : domain.Pattern) :
    ∃ b, server.pattern_same left right = .ok b ∧
      (b = true ↔ SameAtoms left.atoms.val right.atoms.val) := by
  by_cases hlen : left.atoms.val.length = right.atoms.val.length
  · have lengths : alloc.vec.Vec.len left.atoms = alloc.vec.Vec.len right.atoms :=
      UScalar.val_inj hlen
    obtain ⟨n, b, bound, run, meaning⟩ := pattern_same_loop_aux left.atoms right.atoms
      hlen.symm left.atoms.val (⟨0, by decide⟩ : Std.Usize) (by simp) (by simp)
    have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      show n ≤ UScalarTy.Usize.size - 0
      have := left.atoms.bound
      omega
    have exec : server.pattern_same_loop left.atoms right.atoms
        (⟨0, by decide⟩ : Std.Usize) = .ok b := by
      unfold server.pattern_same_loop loop
      exact run.iterate_eq steps
    refine ⟨b, ?_, ?_⟩
    · simpa only [server.pattern_same, lengths, bne_self_eq_false, Bool.false_eq_true,
        ite_false, bind_ok] using exec
    · simpa [List.drop_zero] using meaning
  · have lengths : alloc.vec.Vec.len left.atoms ≠ alloc.vec.Vec.len right.atoms :=
      fun eq => hlen (congrArg UScalar.val eq)
    refine ⟨false, ?_, ?_⟩
    · simp [server.pattern_same, bne_iff_ne.mpr lengths]
    · constructor
      · intro h; cases h
      · intro hall
        exact False.elim (hlen (SameAtoms.length_eq hall))

def SameRequestTarget (left right : request.Address) : Prop :=
  match left, right with
  | .Concrete a, .Concrete b => a = b
  | .Wildcard a, .Wildcard b => SameAtoms a.atoms.val b.atoms.val
  | _, _ => False

theorem same_target_exact (left right : request.Address) :
    ∃ b, server.same_target left right = .ok b ∧
      (b = true ↔ SameRequestTarget left right) := by
  cases left with
  | Unbound =>
    cases right <;> exact ⟨false, rfl, by simp [SameRequestTarget]⟩
  | Concrete a =>
    cases right with
    | Unbound => exact ⟨false, rfl, by simp [SameRequestTarget]⟩
    | Concrete b =>
      cases hdec : decide (a.segments.val = b.segments.val) with
      | false =>
        have hne : a ≠ b := by
          intro hab
          have hs : a.segments.val = b.segments.val :=
            congrArg (fun n : name.Name => n.segments.val) hab
          exact (of_decide_eq_false hdec) hs
        refine ⟨false, ?_, ?_⟩
        · simp [server.same_target, nameEquality a b, hdec]
        · simp [SameRequestTarget, hne]
      | true =>
        have heqtrue : name.Name.Insts.CoreCmpPartialEqName.eq a b = .ok true := by
          rw [nameEquality a b, hdec]
        have hab : a = b := (nameEqualityTrue a b).mp heqtrue
        refine ⟨true, ?_, ?_⟩
        · simp [server.same_target, heqtrue]
        · simp [SameRequestTarget, hab]
    | Wildcard p => exact ⟨false, rfl, by simp [SameRequestTarget]⟩
  | Wildcard a =>
    cases right with
    | Unbound => exact ⟨false, rfl, by simp [SameRequestTarget]⟩
    | Concrete b => exact ⟨false, rfl, by simp [SameRequestTarget]⟩
    | Wildcard b =>
      obtain ⟨b0, hb, hiff⟩ := pattern_same_exact a b
      exact ⟨b0, by simpa [server.same_target] using hb,
        by simpa [SameRequestTarget] using hiff⟩

-- Pending-target agreement and extra pending keys.

private theorem pendingAt_not_notPendingAt {method : descriptor.Method}
    {rules : Slice policy.Rule} {errors : policy.ErrorPolicy}
    {check : request.Check} (hp : PendingAt method rules errors check)
    (hn : NotPendingAt method rules errors check) : False := by
  obtain ⟨p, hp, hpending⟩ := hp
  obtain ⟨q, hq, hqne⟩ := hn
  rw [hp] at hq
  have hpq : p = q := Result.ok.inj hq
  subst hpq
  exact hqne hpending

private theorem all_pending_step_notPending (method : descriptor.Method)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (reference : request.Address) (c : request.Check) (rest : List request.Check)
    (hnp : NotPendingAt method rules errors c) :
    server.all_pending_share_target_loop.body method rules errors reference
      ⟨c :: rest⟩ = .ok (.cont ⟨rest⟩) := by
  obtain ⟨p, hp, hne⟩ := hnp
  cases p with
  | Refuse =>
    simp [server.all_pending_share_target_loop.body, IteratorSliceIter.next_cons, hp]
  | Pending => exact (hne rfl).elim
  | Allowed =>
    simp [server.all_pending_share_target_loop.body, IteratorSliceIter.next_cons, hp]

private theorem all_pending_step_cont (method : descriptor.Method)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (reference : request.Address) (c : request.Check) (rest : List request.Check)
    (hpend : PendingAt method rules errors c)
    (hsame : SameRequestTarget reference c.address) :
    server.all_pending_share_target_loop.body method rules errors reference
      ⟨c :: rest⟩ = .ok (.cont ⟨rest⟩) := by
  obtain ⟨p, hp, hpending⟩ := hpend
  subst hpending
  obtain ⟨b, hb, hiff⟩ := same_target_exact reference c.address
  have hb1 : b = true := hiff.mpr hsame
  simp [server.all_pending_share_target_loop.body, IteratorSliceIter.next_cons, hp, hb, hb1]

private theorem all_pending_step_done (method : descriptor.Method)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (reference : request.Address) (c : request.Check) (rest : List request.Check)
    (hpend : PendingAt method rules errors c)
    (hdiff : ¬ SameRequestTarget reference c.address) :
    server.all_pending_share_target_loop.body method rules errors reference
      ⟨c :: rest⟩ = .ok (.done false) := by
  obtain ⟨p, hp, hpending⟩ := hpend
  subst hpending
  obtain ⟨b, hb, hiff⟩ := same_target_exact reference c.address
  have hb0 : b = false := by
    cases b with
    | false => rfl
    | true => exact absurd (hiff.mp rfl) hdiff
  simp [server.all_pending_share_target_loop.body, IteratorSliceIter.next_cons, hp, hb, hb0]

private theorem all_pending_loop_aux (method : descriptor.Method)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (reference : request.Address) :
    ∀ (rest : List request.Check),
      (∀ c ∈ rest, ∃ p, server.method_check_preview method c rules errors = .ok p) →
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (fun iter => server.all_pending_share_target_loop.body method rules errors reference iter)
          ⟨rest⟩ n (.ok b) ∧
        (b = true ↔ ∀ c ∈ rest, PendingAt method rules errors c →
          SameRequestTarget reference c.address) := by
  intro rest
  induction rest with
  | nil =>
    intro _
    refine ⟨1, true, Nat.le_refl _, .done ?_, by simp⟩
    simp [server.all_pending_share_target_loop.body, IteratorSliceIter.next_nil]
  | cons c rest ih =>
    intro hprev
    obtain ⟨p, hp⟩ := hprev c List.mem_cons_self
    have htailPrev : ∀ x ∈ rest, ∃ q,
        server.method_check_preview method x rules errors = .ok q :=
      fun x hx => hprev x (List.mem_cons_of_mem _ hx)
    by_cases hpP : p = .Pending
    · have hpendC : PendingAt method rules errors c := ⟨p, hp, hpP⟩
      by_cases hs : SameRequestTarget reference c.address
      · have step := all_pending_step_cont method rules errors reference c rest hpendC hs
        obtain ⟨n, b, bound, run, meaning⟩ := ih htailPrev
        refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont step run, ?_⟩
        constructor
        · intro hb x hx hpx
          cases List.mem_cons.mp hx with
          | inl hxc => subst hxc; exact hs
          | inr hxr => exact (meaning.mp hb) x hxr hpx
        · intro all
          exact meaning.mpr (fun x hx hpx =>
            all x (List.mem_cons_of_mem _ hx) hpx)
      · have step := all_pending_step_done method rules errors reference c rest hpendC hs
        refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done step, ?_⟩
        constructor
        · intro h; cases h
        · intro all
          exact False.elim (hs (all c List.mem_cons_self hpendC))
    · have hnpC : NotPendingAt method rules errors c := ⟨p, hp, hpP⟩
      have step := all_pending_step_notPending method rules errors reference c rest hnpC
      obtain ⟨n, b, bound, run, meaning⟩ := ih htailPrev
      refine ⟨n + 1, b, Nat.succ_le_succ bound, .cont step run, ?_⟩
      constructor
      · intro hb x hx hpx
        cases List.mem_cons.mp hx with
        | inl hxc =>
          subst hxc
          exact False.elim (pendingAt_not_notPendingAt hpx hnpC)
        | inr hxr => exact (meaning.mp hb) x hxr hpx
      · intro all
        exact meaning.mpr (fun x hx hpx =>
          all x (List.mem_cons_of_mem _ hx) hpx)

theorem all_pending_share_target_exact
    (method : descriptor.Method) (plan : request.Plan) (chosen : Std.Usize)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (hchosen : chosen.val < plan.operation.val.length)
    (hprev : ∀ c ∈ plan.operation.val, ∃ p,
      server.method_check_preview method c rules errors = .ok p) :
    ∃ b, server.all_pending_share_target method plan chosen rules errors = .ok b ∧
      (b = true ↔ ∀ c ∈ plan.operation.val,
        PendingAt method rules errors c →
          SameRequestTarget (plan.operation.val[chosen.val]).address c.address) := by
  obtain ⟨n, b, bound, run, meaning⟩ :=
    all_pending_loop_aux method rules errors
      (plan.operation.val[chosen.val]).address plan.operation.val hprev
  have loopEq : server.all_pending_share_target_loop
      ⟨plan.operation.val⟩ method rules errors
      (plan.operation.val[chosen.val]).address = .ok b := by
    unfold server.all_pending_share_target_loop loop
    exact run.iterate_eq bound
  have hidxChosen : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice request.Check) plan.operation chosen =
      .ok (plan.operation.val[chosen.val]) := by
    apply Slice.index_usize_eq_ok_iff.mpr
    exact ⟨hchosen, rfl⟩
  refine ⟨b, ?_, meaning⟩
  simp only [server.all_pending_share_target, hidxChosen, bind_ok, alloc.vec.Vec.deref_eq,
    core.slice.iter.iter_eq_ok, loopEq]

-- Extra pending keys: exact filtered key list for pending checks sharing the
-- chosen reference target, excluding the chosen index.

def ExtraPendingAt (method : descriptor.Method) (chosen : Std.Usize)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (reference : request.Address) (index : Nat) (c : request.Check) : Prop :=
  index ≠ chosen.val ∧ SameRequestTarget reference c.address ∧
    PendingAt method rules errors c

inductive PendingKeyList (P : Nat → request.Check → Prop) :
    Nat → List request.Check → List name.Text → Prop
  | nil (idx) : PendingKeyList P idx [] []
  | keep (idx) (c) (cs) (keys) :
      P idx c → PendingKeyList P (idx + 1) cs keys →
      PendingKeyList P idx (c :: cs) (c.permission.key :: keys)
  | skip (idx) (c) (cs) (keys) :
      ¬ P idx c → PendingKeyList P (idx + 1) cs keys →
      PendingKeyList P idx (c :: cs) keys

theorem PendingKeyList.length_le {P} {idx xs keys} (h : PendingKeyList P idx xs keys) :
    keys.length ≤ xs.length := by
  induction h <;> simp_all [List.length_cons] <;> omega

private theorem extra_step_cont_eq_chosen
    (method : descriptor.Method) (v : alloc.vec.Vec request.Check)
    (chosen : Std.Usize) (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (reference : request.Address) (keys : alloc.vec.Vec name.Text)
    (index next : Std.Usize)
    (hlt : index.val < v.val.length)
    (hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next)
    (hEq : index.val = chosen.val) :
    server.extra_pending_keys_loop.body method v chosen rules errors reference keys index =
      .ok (.cont (keys, next)) := by
  have hcond : index < alloc.vec.Vec.len v := hlt
  have hbeq : (index != chosen) = false := by
    apply bne_eq_false_iff_eq.mpr
    exact UScalar.val_inj hEq
  simp [server.extra_pending_keys_loop.body, hcond, hbeq, hnext]

private theorem extra_step_cont_not_same
    (method : descriptor.Method) (v : alloc.vec.Vec request.Check)
    (chosen : Std.Usize) (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (reference : request.Address) (keys : alloc.vec.Vec name.Text)
    (index next : Std.Usize) (c : request.Check)
    (hlt : index.val < v.val.length)
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      v index = .ok c)
    (hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next)
    (hne : index.val ≠ chosen.val)
    (hdiff : ¬ SameRequestTarget reference c.address) :
    server.extra_pending_keys_loop.body method v chosen rules errors reference keys index =
      .ok (.cont (keys, next)) := by
  have hcond : index < alloc.vec.Vec.len v := hlt
  have hbne : (index != chosen) = true := by
    apply bne_iff_ne.mpr
    intro h
    exact hne (congrArg UScalar.val h)
  obtain ⟨b, hb, hiff⟩ := same_target_exact reference c.address
  have hb0 : b = false := by
    cases b with
    | false => rfl
    | true => exact absurd (hiff.mp rfl) hdiff
  simp [server.extra_pending_keys_loop.body, hcond, hbne, hidx, hb, hb0, hnext]

private theorem extra_step_cont_not_pending
    (method : descriptor.Method) (v : alloc.vec.Vec request.Check)
    (chosen : Std.Usize) (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (reference : request.Address) (keys : alloc.vec.Vec name.Text)
    (index next : Std.Usize) (c : request.Check)
    (hlt : index.val < v.val.length)
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      v index = .ok c)
    (hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next)
    (hne : index.val ≠ chosen.val)
    (hsame : SameRequestTarget reference c.address)
    (hnp : NotPendingAt method rules errors c) :
    server.extra_pending_keys_loop.body method v chosen rules errors reference keys index =
      .ok (.cont (keys, next)) := by
  have hcond : index < alloc.vec.Vec.len v := hlt
  have hbne : (index != chosen) = true := by
    apply bne_iff_ne.mpr
    intro h
    exact hne (congrArg UScalar.val h)
  obtain ⟨b, hb, hiff⟩ := same_target_exact reference c.address
  have hb1 : b = true := hiff.mpr hsame
  obtain ⟨p, hp, hpne⟩ := hnp
  cases p with
  | Refuse =>
    simp [server.extra_pending_keys_loop.body, hcond, hbne, hidx, hb, hb1, hp, hnext]
  | Pending => exact (hpne rfl).elim
  | Allowed =>
    simp [server.extra_pending_keys_loop.body, hcond, hbne, hidx, hb, hb1, hp, hnext]

private theorem extra_step_cont_push
    (method : descriptor.Method) (v : alloc.vec.Vec request.Check)
    (chosen : Std.Usize) (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (reference : request.Address) (keys out : alloc.vec.Vec name.Text)
    (index next : Std.Usize) (c : request.Check)
    (hlt : index.val < v.val.length)
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      v index = .ok c)
    (hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next)
    (hne : index.val ≠ chosen.val)
    (hsame : SameRequestTarget reference c.address)
    (hpend : PendingAt method rules errors c)
    (hpush : alloc.vec.Vec.push keys c.permission.key = .ok out) :
    server.extra_pending_keys_loop.body method v chosen rules errors reference keys index =
      .ok (.cont (out, next)) := by
  have hcond : index < alloc.vec.Vec.len v := hlt
  have hbne : (index != chosen) = true := by
    apply bne_iff_ne.mpr
    intro h
    exact hne (congrArg UScalar.val h)
  obtain ⟨b, hb, hiff⟩ := same_target_exact reference c.address
  have hb1 : b = true := hiff.mpr hsame
  obtain ⟨p, hp, hpending⟩ := hpend
  subst hpending
  have hclone : name.Text.Insts.CoreCloneClone.clone c.permission.key =
      .ok c.permission.key := textClone c.permission.key
  simp [server.extra_pending_keys_loop.body, hcond, hbne, hidx, hb, hb1, hp,
    hclone, hpush, hnext]

private theorem extra_pending_keys_loop_aux
    (method : descriptor.Method) (v : alloc.vec.Vec request.Check)
    (chosen : Std.Usize) (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (reference : request.Address) :
    ∀ (rest : List request.Check) (keys : alloc.vec.Vec name.Text)
      (index : Std.Usize),
      keys.val.length ≤ index.val →
      index.val ≤ v.val.length →
      v.val.drop index.val = rest →
      (∀ c ∈ rest, ∃ p, server.method_check_preview method c rules errors = .ok p) →
      ∃ keysOut exp n,
        n ≤ rest.length + 1 ∧
        Runs (fun state => server.extra_pending_keys_loop.body method v chosen rules errors
            reference state.1 state.2)
          (keys, index) n (.ok keysOut) ∧
        PendingKeyList (ExtraPendingAt method chosen rules errors reference)
          index.val rest exp ∧
        keysOut.val = keys.val ++ exp := by
  intro rest
  induction rest with
  | nil =>
    intro keys index hlen hi hdrop _
    have hnot : ¬ index < alloc.vec.Vec.len v := by
      show ¬ index.val < v.val.length
      have h := List.drop_eq_nil_iff.mp hdrop
      omega
    refine ⟨keys, [], 1, Nat.le_refl _, .done ?_, .nil _, by simp⟩
    simp [server.extra_pending_keys_loop.body, hnot]
  | cons c rest ih =>
    intro keys index hlen hi hdrop hprev
    have hlt : index.val < v.val.length := by
      have hl := congrArg List.length hdrop
      simp at hl
      omega
    have hget : v.val[index.val] = c := (drop_head_eq hlt hdrop).1
    have htail : v.val.drop (index.val + 1) = rest := (drop_head_eq hlt hdrop).2
    have hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice request.Check) v index = .ok c := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hlt, by simpa using hget⟩
    have hbound : index.val + 1 < UScalarTy.Usize.size := by
      have := v.bound; omega
    let next : Std.Usize := ⟨index.val + 1, hbound⟩
    have hnext : index + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt index _ hbound
    have hprevTail : ∀ x ∈ rest, ∃ p,
        server.method_check_preview method x rules errors = .ok p :=
      fun x hx => hprev x (List.mem_cons_of_mem _ hx)
    have hfitNext : next.val ≤ v.val.length := by
      show index.val + 1 ≤ v.val.length
      omega
    have hdropNext : v.val.drop next.val = rest := by
      show v.val.drop (index.val + 1) = rest
      exact htail
    have hlenNext : keys.val.length ≤ next.val := by
      show keys.val.length ≤ index.val + 1
      omega
    by_cases hP : ExtraPendingAt method chosen rules errors reference index.val c
    · rcases hP with ⟨hne, hsame, hpend⟩
      have hpushRoom : keys.val.length + 1 < UScalarTy.Usize.size := by omega
      let out : alloc.vec.Vec name.Text :=
        ⟨keys.val ++ [c.permission.key], by simpa using hpushRoom⟩
      have hpush : alloc.vec.Vec.push keys c.permission.key = .ok out :=
        alloc.vec.Vec.push_of_lt keys c.permission.key hpushRoom
      have step := extra_step_cont_push method v chosen rules errors reference keys out
        index next c hlt hidx hnext hne hsame hpend hpush
      have hlenOut : out.val.length ≤ next.val := by
        show (keys.val ++ [c.permission.key]).length ≤ index.val + 1
        simp
        omega
      obtain ⟨keysOut, expTail, n, bound, run, pkl, valEq⟩ :=
        ih out next hlenOut hfitNext hdropNext hprevTail
      refine ⟨keysOut, c.permission.key :: expTail, n + 1, Nat.succ_le_succ bound, ?_, ?_, ?_⟩
      · exact .cont step run
      · exact PendingKeyList.keep index.val c rest expTail ⟨hne, hsame, hpend⟩ pkl
      · rw [valEq]
        simp [out, List.append_assoc]
    · by_cases hEq : index.val = chosen.val
      · have step := extra_step_cont_eq_chosen method v chosen rules errors reference
          keys index next hlt hnext hEq
        obtain ⟨keysOut, expTail, n, bound, run, pkl, valEq⟩ :=
          ih keys next hlenNext hfitNext hdropNext hprevTail
        refine ⟨keysOut, expTail, n + 1, Nat.succ_le_succ bound, ?_, ?_, ?_⟩
        · exact .cont step run
        · exact PendingKeyList.skip index.val c rest expTail hP pkl
        · exact valEq
      · by_cases hsame : SameRequestTarget reference c.address
        · obtain ⟨p, hp⟩ := hprev c List.mem_cons_self
          have hpne : p ≠ .Pending := by
            intro hpeq
            exact hP ⟨hEq, hsame, p, hp, hpeq⟩
          have hnp : NotPendingAt method rules errors c := ⟨p, hp, hpne⟩
          have step := extra_step_cont_not_pending method v chosen rules errors reference
            keys index next c hlt hidx hnext hEq hsame hnp
          obtain ⟨keysOut, expTail, n, bound, run, pkl, valEq⟩ :=
            ih keys next hlenNext hfitNext hdropNext hprevTail
          refine ⟨keysOut, expTail, n + 1, Nat.succ_le_succ bound, ?_, ?_, ?_⟩
          · exact .cont step run
          · exact PendingKeyList.skip index.val c rest expTail hP pkl
          · exact valEq
        · have step := extra_step_cont_not_same method v chosen rules errors reference
            keys index next c hlt hidx hnext hEq hsame
          obtain ⟨keysOut, expTail, n, bound, run, pkl, valEq⟩ :=
            ih keys next hlenNext hfitNext hdropNext hprevTail
          refine ⟨keysOut, expTail, n + 1, Nat.succ_le_succ bound, ?_, ?_, ?_⟩
          · exact .cont step run
          · exact PendingKeyList.skip index.val c rest expTail hP pkl
          · exact valEq

theorem extra_pending_keys_exact
    (method : descriptor.Method) (plan : request.Plan) (chosen : Std.Usize)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (hchosen : chosen.val < plan.operation.val.length)
    (hprev : ∀ c ∈ plan.operation.val, ∃ p,
      server.method_check_preview method c rules errors = .ok p) :
    ∃ keys exp,
      server.extra_pending_keys method plan chosen rules errors = .ok keys ∧
      PendingKeyList (ExtraPendingAt method chosen rules errors
        (plan.operation.val[chosen.val]).address) 0 plan.operation.val exp ∧
      keys.val = exp := by
  have hidxChosen : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice request.Check) plan.operation chosen =
      .ok (plan.operation.val[chosen.val]) := by
    apply Slice.index_usize_eq_ok_iff.mpr
    exact ⟨hchosen, rfl⟩
  obtain ⟨keysOut, exp, n, bound, run, pkl, valEq⟩ :=
    extra_pending_keys_loop_aux method plan.operation chosen rules errors
      (plan.operation.val[chosen.val]).address plan.operation.val
      (alloc.vec.Vec.new name.Text) (⟨0, by decide⟩ : Std.Usize)
      (by simp) (by simp) (by simp) hprev
  have steps : n ≤ LoopBound.steps
      (((alloc.vec.Vec.new name.Text), (⟨0, by decide⟩ : Std.Usize)) :
        alloc.vec.Vec name.Text × Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := plan.operation.bound
    have hbound : n ≤ plan.operation.val.length + 1 := bound
    omega
  have loopEq : server.extra_pending_keys_loop method plan.operation chosen rules errors
      (alloc.vec.Vec.new name.Text) (plan.operation.val[chosen.val]).address
      (⟨0, by decide⟩ : Std.Usize) = .ok keysOut := by
    unfold server.extra_pending_keys_loop loop
    exact run.iterate_eq steps
  refine ⟨keysOut, exp, ?_, pkl, ?_⟩
  · simp only [server.extra_pending_keys, hidxChosen, bind_ok, loopEq]
  · simpa using valEq

end AuthzProof.ServerHelpers
