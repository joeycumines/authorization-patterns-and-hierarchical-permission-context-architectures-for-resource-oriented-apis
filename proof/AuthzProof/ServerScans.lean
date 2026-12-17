module
public import AuthzProof.CheckPreview
public import AuthzProof.ServerHelpers
public import AuthzProof.Scan

/-! Universal laws for the auxiliary server scans: domain membership,
wildcard-get requirements, key selection, access-class requirement scans,
and per-item scan helpers. -/
@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.ServerScans
open AuthzProof
open AuthzProof.Hierarchy
open AuthzProof.Decision
open AuthzProof.CheckPreview
open AuthzProof.ServerHelpers

theorem in_domain_exact (patterns : Slice domain.Pattern) (name1 : name.Name) :
    ∃ b, server.in_domain patterns name1 = .ok b ∧
      (b = true ↔ ∃ pattern ∈ patterns.val, Binds pattern name1) := by
  obtain ⟨b, run, spec⟩ := Scan.any
    (fun iter => server.in_domain_loop.body name1 iter)
    (fun pattern => Binds pattern name1)
    (by simp [server.in_domain_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      obtain ⟨b, hb, hbi⟩ := pattern_matches x name1
      by_cases hx : Binds x name1
      · have hbT : b = true := hbi.mpr hx
        left
        exact ⟨hx, by simp [server.in_domain_loop.body, IteratorSliceIter.next_cons, hb, hbT]⟩
      · have hbF : b = false := by
          cases b with
          | false => rfl
          | true => exact False.elim (hx (hbi.mp rfl))
        right
        refine ⟨?_, by simp [server.in_domain_loop.body, IteratorSliceIter.next_cons, hb, hbF]⟩
        intro hy; exact hx hy)
    patterns.val
  refine ⟨b, ?_, ?_⟩
  · simpa only [server.in_domain, server.in_domain_loop, core.slice.iter.into_iter_eq_ok,
      bind_ok] using run
  · simpa using spec

def WildcardGetRule (requirement : descriptor.Requirement) : Prop :=
  TargetIsResource requirement.binding.target ∧
    alloc.vec.Vec.is_empty requirement.binding.wildcard_variables = .ok false

private theorem vec_is_empty_total {α : Type} (v : alloc.vec.Vec α) :
    ∃ b, alloc.vec.Vec.is_empty v = .ok b := by
  cases h : alloc.vec.Vec.is_empty v with
  | ok b => exact ⟨b, rfl⟩
  | fail e => exact False.elim (alloc.vec.Vec.is_empty_ne_fail v e h)
  | exhausted => exact False.elim (alloc.vec.Vec.is_empty_ne_exhausted v h)

theorem wildcard_get_exact (method : descriptor.Method) :
    ∃ b, server.wildcard_get method = .ok b ∧
      (b = true ↔ ∃ req ∈ method.requirements.val, WildcardGetRule req) := by
  obtain ⟨b, run, spec⟩ := Scan.any
    (fun iter => server.wildcard_get_loop.body iter)
    WildcardGetRule
    (by simp [server.wildcard_get_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      rcases x with ⟨permission, binding, condition⟩
      rcases binding with ⟨target, wildcardVariables, perItem, wildcardVars⟩
      cases target with
      | Root =>
        right
        refine ⟨?_, ?_⟩
        · simp [WildcardGetRule, TargetIsResource]
        · simp [server.wildcard_get_loop.body, IteratorSliceIter.next_cons]
      | Resource value =>
        obtain ⟨eb, heb⟩ := vec_is_empty_total wildcardVars
        cases eb with
        | true =>
          right
          refine ⟨?_, ?_⟩
          · simp [WildcardGetRule, TargetIsResource, heb]
          · simp [server.wildcard_get_loop.body, IteratorSliceIter.next_cons, heb]
        | false =>
          left
          refine ⟨⟨by simp [TargetIsResource], heb⟩, ?_⟩
          simp [server.wildcard_get_loop.body, IteratorSliceIter.next_cons, heb]
      | Parent value =>
        right
        refine ⟨?_, ?_⟩
        · simp [WildcardGetRule, TargetIsResource]
        · simp [server.wildcard_get_loop.body, IteratorSliceIter.next_cons]
      | ParentOf value =>
        right
        refine ⟨?_, ?_⟩
        · simp [WildcardGetRule, TargetIsResource]
        · simp [server.wildcard_get_loop.body, IteratorSliceIter.next_cons])
    method.requirements.val
  refine ⟨b, ?_, ?_⟩
  · simpa [server.wildcard_get, server.wildcard_get_loop, core.slice.iter.iter_eq_ok,
      alloc.vec.Vec.deref_eq] using run
  · simpa using spec

theorem rule_selects_any_exact (rule : policy.Rule) (keys : Slice name.Text) :
    ∃ b, server.rule_selects_any rule keys = .ok b ∧
      (b = true ↔ ∃ key ∈ keys.val, key ∈ rule.keys.val) := by
  obtain ⟨b, run, spec⟩ := Scan.any
    (fun iter => server.rule_selects_any_loop.body rule iter)
    (fun key => key ∈ rule.keys.val)
    (by simp [server.rule_selects_any_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      have hsel := ruleLaws.selects rule x
      by_cases hx : x ∈ rule.keys.val
      · have hselT : policy.Rule.selects rule x = .ok true := by
          rw [hsel]; simp [hx]
        left
        exact ⟨hx, by simp [server.rule_selects_any_loop.body, IteratorSliceIter.next_cons, hselT]⟩
      · have hselF : policy.Rule.selects rule x = .ok false := by
          rw [hsel]; simp [hx]
        right
        refine ⟨?_, by simp [server.rule_selects_any_loop.body, IteratorSliceIter.next_cons, hselF]⟩
        intro hy; exact hx hy)
    keys.val
  refine ⟨b, ?_, ?_⟩
  · simpa [server.rule_selects_any, server.rule_selects_any_loop,
      core.slice.iter.iter_eq_ok] using run
  · simpa using spec

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem eq_delete_exact (c : descriptor.AccessClass) :
    descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq c .Delete =
      .ok (match c with | .Delete => true | _ => false) := by
  cases c <;> rfl

private theorem eq_create_exact (c : descriptor.AccessClass) :
    descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq c .Create =
      .ok (match c with | .Create => true | _ => false) := by
  cases c <;> rfl

private theorem eq_update_exact (c : descriptor.AccessClass) :
    descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq c .Update =
      .ok (match c with | .Update => true | _ => false) := by
  cases c <;> rfl

private theorem eq_admin_exact (c : descriptor.AccessClass) :
    descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq c .Admin =
      .ok (match c with | .Admin => true | _ => false) := by
  cases c <;> rfl

private theorem eq_execute_exact (c : descriptor.AccessClass) :
    descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq c .Execute =
      .ok (match c with | .Execute => true | _ => false) := by
  cases c <;> rfl

def HasDeleteRequirement (reqs : List descriptor.Requirement) : Prop :=
  ∃ r ∈ reqs, r.permission.class = .Delete

def HasWriteRequirement (reqs : List descriptor.Requirement) : Prop :=
  ∃ r ∈ reqs, r.permission.class = .Create ∨
    r.permission.class = .Update ∨ r.permission.class = .Admin ∨
    r.permission.class = .Execute

private theorem has_delete_aux (reqs : Slice descriptor.Requirement) :
    ∀ (rest : List descriptor.Requirement) (i : Std.Usize),
      i.val + rest.length = reqs.val.length →
      reqs.val.drop i.val = rest →
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (fun idx => server.has_delete_requirement_loop.body reqs idx) i n (.ok b) ∧
        (b = true ↔ HasDeleteRequirement rest) := by
  intro rest
  induction rest with
  | nil =>
    intro i hfit hdrop
    have hnot : ¬ i < Slice.len reqs := by
      show ¬ i.val < reqs.val.length
      simp at hfit
      omega
    refine ⟨1, false, Nat.le_refl _, .done ?_, by simp [HasDeleteRequirement]⟩
    simp [server.has_delete_requirement_loop.body, hnot]
  | cons r rs ih =>
    intro i hfit hdrop
    have hlt : i.val < reqs.val.length := by simp at hfit; omega
    have hget := drop_head_eq hlt hdrop
    have htail : reqs.val.drop (i.val + 1) = rs := hget.2
    have hcond : i < Slice.len reqs := hlt
    have hidx : Slice.index_usize reqs i = .ok r := by
      simpa only [hget.1] using Slice.index_usize_of_lt reqs i hlt
    have hbound : i.val + 1 < UScalarTy.Usize.size := by
      have := reqs.bound; omega
    let next : Std.Usize := ⟨i.val + 1, hbound⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt i _ hbound
    rcases r with ⟨permission, binding, condition⟩
    rcases permission with ⟨key, resourceType, operation, cls, explicitOnly⟩
    cases cls with
    | Delete =>
      refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [server.has_delete_requirement_loop.body, hcond, hidx, eq_delete_exact]
      · constructor
        · intro _
          refine ⟨(⟨⟨key, resourceType, operation, .Delete, explicitOnly⟩,
            binding, condition⟩ : descriptor.Requirement),
            List.mem_cons_self, ?_⟩
          rfl
        · intro _; rfl
    | Read =>
      have hres : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Read, explicitOnly⟩ :
            descriptor.Permission).class .Delete = .ok false := by
        simpa using eq_delete_exact .Read
      have hfitNext : next.val + rs.length = reqs.val.length := by
        show i.val + 1 + rs.length = reqs.val.length
        simp at hfit; omega
      have hdropNext : reqs.val.drop next.val = rs := by
        show reqs.val.drop (i.val + 1) = rs
        exact htail
      obtain ⟨n, b, bound, run, meaning⟩ := ih next hfitNext hdropNext
      refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.has_delete_requirement_loop.body reqs i =
            .ok (.cont next) := by
          simp [server.has_delete_requirement_loop.body, hcond, hidx,
            eq_delete_exact, hnext]
        exact .cont hstep run
      · constructor
        · intro hb
          rcases meaning.mp hb with ⟨x, hx, hcx⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hcx⟩
        · intro hall
          rcases hall with ⟨x, hx, hcx⟩
          cases List.mem_cons.mp hx with
          | inl hxr =>
            rw [hxr] at hcx
            cases hcx
          | inr hxtail => exact meaning.mpr ⟨x, hxtail, hcx⟩
    | Create =>
      have hres : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Create, explicitOnly⟩ :
            descriptor.Permission).class .Delete = .ok false := by
        simpa using eq_delete_exact .Create
      have hfitNext : next.val + rs.length = reqs.val.length := by
        show i.val + 1 + rs.length = reqs.val.length
        simp at hfit; omega
      have hdropNext : reqs.val.drop next.val = rs := by
        show reqs.val.drop (i.val + 1) = rs
        exact htail
      obtain ⟨n, b, bound, run, meaning⟩ := ih next hfitNext hdropNext
      refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.has_delete_requirement_loop.body reqs i =
            .ok (.cont next) := by
          simp [server.has_delete_requirement_loop.body, hcond, hidx,
            eq_delete_exact, hnext]
        exact .cont hstep run
      · constructor
        · intro hb
          rcases meaning.mp hb with ⟨x, hx, hcx⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hcx⟩
        · intro hall
          rcases hall with ⟨x, hx, hcx⟩
          cases List.mem_cons.mp hx with
          | inl hxr => rw [hxr] at hcx; cases hcx
          | inr hxtail => exact meaning.mpr ⟨x, hxtail, hcx⟩
    | Update =>
      have hres : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Update, explicitOnly⟩ :
            descriptor.Permission).class .Delete = .ok false := by
        simpa using eq_delete_exact .Update
      have hfitNext : next.val + rs.length = reqs.val.length := by
        show i.val + 1 + rs.length = reqs.val.length
        simp at hfit; omega
      have hdropNext : reqs.val.drop next.val = rs := by
        show reqs.val.drop (i.val + 1) = rs
        exact htail
      obtain ⟨n, b, bound, run, meaning⟩ := ih next hfitNext hdropNext
      refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.has_delete_requirement_loop.body reqs i =
            .ok (.cont next) := by
          simp [server.has_delete_requirement_loop.body, hcond, hidx,
            eq_delete_exact, hnext]
        exact .cont hstep run
      · constructor
        · intro hb
          rcases meaning.mp hb with ⟨x, hx, hcx⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hcx⟩
        · intro hall
          rcases hall with ⟨x, hx, hcx⟩
          cases List.mem_cons.mp hx with
          | inl hxr => rw [hxr] at hcx; cases hcx
          | inr hxtail => exact meaning.mpr ⟨x, hxtail, hcx⟩
    | Admin =>
      have hres : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Admin, explicitOnly⟩ :
            descriptor.Permission).class .Delete = .ok false := by
        simpa using eq_delete_exact .Admin
      have hfitNext : next.val + rs.length = reqs.val.length := by
        show i.val + 1 + rs.length = reqs.val.length
        simp at hfit; omega
      have hdropNext : reqs.val.drop next.val = rs := by
        show reqs.val.drop (i.val + 1) = rs
        exact htail
      obtain ⟨n, b, bound, run, meaning⟩ := ih next hfitNext hdropNext
      refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.has_delete_requirement_loop.body reqs i =
            .ok (.cont next) := by
          simp [server.has_delete_requirement_loop.body, hcond, hidx,
            eq_delete_exact, hnext]
        exact .cont hstep run
      · constructor
        · intro hb
          rcases meaning.mp hb with ⟨x, hx, hcx⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hcx⟩
        · intro hall
          rcases hall with ⟨x, hx, hcx⟩
          cases List.mem_cons.mp hx with
          | inl hxr => rw [hxr] at hcx; cases hcx
          | inr hxtail => exact meaning.mpr ⟨x, hxtail, hcx⟩
    | Execute =>
      have hres : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Execute, explicitOnly⟩ :
            descriptor.Permission).class .Delete = .ok false := by
        simpa using eq_delete_exact .Execute
      have hfitNext : next.val + rs.length = reqs.val.length := by
        show i.val + 1 + rs.length = reqs.val.length
        simp at hfit; omega
      have hdropNext : reqs.val.drop next.val = rs := by
        show reqs.val.drop (i.val + 1) = rs
        exact htail
      obtain ⟨n, b, bound, run, meaning⟩ := ih next hfitNext hdropNext
      refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.has_delete_requirement_loop.body reqs i =
            .ok (.cont next) := by
          simp [server.has_delete_requirement_loop.body, hcond, hidx,
            eq_delete_exact, hnext]
        exact .cont hstep run
      · constructor
        · intro hb
          rcases meaning.mp hb with ⟨x, hx, hcx⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hcx⟩
        · intro hall
          rcases hall with ⟨x, hx, hcx⟩
          cases List.mem_cons.mp hx with
          | inl hxr => rw [hxr] at hcx; cases hcx
          | inr hxtail => exact meaning.mpr ⟨x, hxtail, hcx⟩

theorem has_delete_requirement_exact (requirements : Slice descriptor.Requirement) :
    ∃ b, server.has_delete_requirement requirements = .ok b ∧
      (b = true ↔ HasDeleteRequirement requirements.val) := by
  obtain ⟨n, b, bound, run, meaning⟩ :=
    has_delete_aux requirements requirements.val (⟨0, by decide⟩ : Std.Usize)
      (by simp) (by simp)
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := requirements.bound
    have hbound : n ≤ requirements.val.length + 1 := bound
    omega
  have exec : server.has_delete_requirement_loop requirements
      (⟨0, by decide⟩ : Std.Usize) = .ok b := by
    unfold server.has_delete_requirement_loop loop
    exact run.iterate_eq steps
  refine ⟨b, ?_, meaning⟩
  simpa [server.has_delete_requirement] using exec

private theorem has_write_aux (reqs : Slice descriptor.Requirement) :
    ∀ (rest : List descriptor.Requirement) (i : Std.Usize),
      i.val + rest.length = reqs.val.length →
      reqs.val.drop i.val = rest →
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (fun idx => server.has_write_requirement_loop.body reqs idx) i n (.ok b) ∧
        (b = true ↔ HasWriteRequirement rest) := by
  intro rest
  induction rest with
  | nil =>
    intro i hfit hdrop
    have hnot : ¬ i < Slice.len reqs := by
      show ¬ i.val < reqs.val.length
      simp at hfit
      omega
    refine ⟨1, false, Nat.le_refl _, .done ?_, by simp [HasWriteRequirement]⟩
    simp [server.has_write_requirement_loop.body, hnot]
  | cons r rs ih =>
    intro i hfit hdrop
    have hlt : i.val < reqs.val.length := by simp at hfit; omega
    have hget := drop_head_eq hlt hdrop
    have htail : reqs.val.drop (i.val + 1) = rs := hget.2
    have hcond : i < Slice.len reqs := hlt
    have hidx : Slice.index_usize reqs i = .ok r := by
      simpa only [hget.1] using Slice.index_usize_of_lt reqs i hlt
    have hbound : i.val + 1 < UScalarTy.Usize.size := by
      have := reqs.bound; omega
    let next : Std.Usize := ⟨i.val + 1, hbound⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_of_lt i _ hbound
    have hfitNext : next.val + rs.length = reqs.val.length := by
      show i.val + 1 + rs.length = reqs.val.length
      simp at hfit; omega
    have hdropNext : reqs.val.drop next.val = rs := by
      show reqs.val.drop (i.val + 1) = rs
      exact htail
    rcases r with ⟨permission, binding, condition⟩
    rcases permission with ⟨key, resourceType, operation, cls, explicitOnly⟩
    cases cls with
    | Create =>
      have hres : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Create, explicitOnly⟩ :
            descriptor.Permission).class .Create = .ok true := by
        simpa using eq_create_exact .Create
      refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [server.has_write_requirement_loop.body, hcond, hidx, eq_create_exact]
      · constructor
        · intro _
          refine ⟨(⟨⟨key, resourceType, operation, .Create, explicitOnly⟩,
            binding, condition⟩ : descriptor.Requirement), List.mem_cons_self, ?_⟩
          simp
        · intro _; rfl
    | Update =>
      have hcreateF : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Update, explicitOnly⟩ :
            descriptor.Permission).class .Create = .ok false := by
        simpa using eq_create_exact .Update
      refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [server.has_write_requirement_loop.body, hcond, hidx, eq_create_exact,
          eq_update_exact]
      · constructor
        · intro _
          refine ⟨(⟨⟨key, resourceType, operation, .Update, explicitOnly⟩,
            binding, condition⟩ : descriptor.Requirement), List.mem_cons_self, ?_⟩
          simp
        · intro _; rfl
    | Admin =>
      have hcreateF : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Admin, explicitOnly⟩ :
            descriptor.Permission).class .Create = .ok false := by
        simpa using eq_create_exact .Admin
      have hupdateF : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Admin, explicitOnly⟩ :
            descriptor.Permission).class .Update = .ok false := by
        simpa using eq_update_exact .Admin
      refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [server.has_write_requirement_loop.body, hcond, hidx, eq_create_exact,
          eq_update_exact, eq_admin_exact]
      · constructor
        · intro _
          refine ⟨(⟨⟨key, resourceType, operation, .Admin, explicitOnly⟩,
            binding, condition⟩ : descriptor.Requirement), List.mem_cons_self, ?_⟩
          simp
        · intro _; rfl
    | Execute =>
      have hcreateF : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Execute, explicitOnly⟩ :
            descriptor.Permission).class .Create = .ok false := by
        simpa using eq_create_exact .Execute
      have hupdateF : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Execute, explicitOnly⟩ :
            descriptor.Permission).class .Update = .ok false := by
        simpa using eq_update_exact .Execute
      have hadminF : descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq
          (⟨key, resourceType, operation, .Execute, explicitOnly⟩ :
            descriptor.Permission).class .Admin = .ok false := by
        simpa using eq_admin_exact .Execute
      refine ⟨1, true, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [server.has_write_requirement_loop.body, hcond, hidx, eq_create_exact,
          eq_update_exact, eq_admin_exact, eq_execute_exact]
      · constructor
        · intro _
          refine ⟨(⟨⟨key, resourceType, operation, .Execute, explicitOnly⟩,
            binding, condition⟩ : descriptor.Requirement), List.mem_cons_self, ?_⟩
          simp
        · intro _; rfl
    | Read =>
      obtain ⟨n, b, bound, run, meaning⟩ := ih next hfitNext hdropNext
      refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.has_write_requirement_loop.body reqs i =
            .ok (.cont next) := by
          simp [server.has_write_requirement_loop.body, hcond, hidx,
            eq_create_exact, eq_update_exact, eq_admin_exact, eq_execute_exact,
            hnext]
        exact .cont hstep run
      · constructor
        · intro hb
          rcases meaning.mp hb with ⟨x, hx, hcx⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hcx⟩
        · intro hall
          rcases hall with ⟨x, hx, hcx⟩
          cases List.mem_cons.mp hx with
          | inl hxr => rw [hxr] at hcx; simp at hcx
          | inr hxtail => exact meaning.mpr ⟨x, hxtail, hcx⟩
    | Delete =>
      obtain ⟨n, b, bound, run, meaning⟩ := ih next hfitNext hdropNext
      refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.has_write_requirement_loop.body reqs i =
            .ok (.cont next) := by
          simp [server.has_write_requirement_loop.body, hcond, hidx,
            eq_create_exact, eq_update_exact, eq_admin_exact, eq_execute_exact,
            hnext]
        exact .cont hstep run
      · constructor
        · intro hb
          rcases meaning.mp hb with ⟨x, hx, hcx⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hcx⟩
        · intro hall
          rcases hall with ⟨x, hx, hcx⟩
          cases List.mem_cons.mp hx with
          | inl hxr => rw [hxr] at hcx; simp at hcx
          | inr hxtail => exact meaning.mpr ⟨x, hxtail, hcx⟩

theorem has_write_requirement_exact (requirements : Slice descriptor.Requirement) :
    ∃ b, server.has_write_requirement requirements = .ok b ∧
      (b = true ↔ HasWriteRequirement requirements.val) := by
  obtain ⟨n, b, bound, run, meaning⟩ :=
    has_write_aux requirements requirements.val (⟨0, by decide⟩ : Std.Usize)
      (by simp) (by simp)
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    show n ≤ UScalarTy.Usize.size - 0
    have := requirements.bound
    have hbound : n ≤ requirements.val.length + 1 := bound
    omega
  have exec : server.has_write_requirement_loop requirements
      (⟨0, by decide⟩ : Std.Usize) = .ok b := by
    unfold server.has_write_requirement_loop loop
    exact run.iterate_eq steps
  refine ⟨b, ?_, meaning⟩
  simpa [server.has_write_requirement] using exec

def firstConcrete : List request.Check → Option name.Name
  | [] => none
  | check :: rest =>
    match check.address with
    | .Concrete value => some value
    | _ => firstConcrete rest

def itemTargetSpec (item : request.Item) : Option name.Name :=
  match firstConcrete item.checks.val with
  | some value => some value
  | none =>
    match item.address with
    | .Concrete value => some value
    | _ => none

def firstSupplied : List request.Check → name.Text
  | [] => (Str.ofBytes []).bytes
  | check :: rest =>
    match check.supplied.val with
    | [] => firstSupplied rest
    | _ => check.supplied

private theorem item_target_runs (a : request.Address) :
    ∀ rest : List request.Check,
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun iter => server.item_target_loop.body a iter) ⟨rest⟩ n (.ok out) ∧
        out = (match firstConcrete rest with
          | some value => some value
          | none =>
            match a with
            | .Concrete value => some value
            | _ => none) := by
  intro rest
  induction rest with
  | nil =>
    cases a with
    | Unbound =>
      refine ⟨1, none, Nat.le_refl _, .done ?_, rfl⟩
      simp [server.item_target_loop.body, IteratorSliceIter.next_nil]
    | Concrete value =>
      refine ⟨1, some value, Nat.le_refl _, .done ?_, rfl⟩
      simp [server.item_target_loop.body, IteratorSliceIter.next_nil, nameClone]
    | Wildcard pattern =>
      refine ⟨1, none, Nat.le_refl _, .done ?_, rfl⟩
      simp [server.item_target_loop.body, IteratorSliceIter.next_nil]
  | cons check rest ih =>
    rcases check with ⟨permission, target, supplied, address⟩
    cases address with
    | Unbound =>
      obtain ⟨n, out, bound, run, meaning⟩ := ih
      refine ⟨n + 1, out, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.item_target_loop.body a
            (⟨{ permission := permission, target := target, supplied := supplied,
                address := .Unbound } :: rest⟩ : core.slice.iter.Iter request.Check) =
            .ok (.cont ⟨rest⟩) := by
          simp [server.item_target_loop.body, IteratorSliceIter.next_cons]
        exact .cont hstep run
      · simpa [firstConcrete] using meaning
    | Concrete value =>
      refine ⟨1, some value, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [server.item_target_loop.body, IteratorSliceIter.next_cons, nameClone]
      · simp [firstConcrete]
    | Wildcard pattern =>
      obtain ⟨n, out, bound, run, meaning⟩ := ih
      refine ⟨n + 1, out, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.item_target_loop.body a
            (⟨{ permission := permission, target := target, supplied := supplied,
                address := .Wildcard pattern } :: rest⟩ : core.slice.iter.Iter request.Check) =
            .ok (.cont ⟨rest⟩) := by
          simp [server.item_target_loop.body, IteratorSliceIter.next_cons]
        exact .cont hstep run
      · simpa [firstConcrete] using meaning

theorem item_target_exact (item : request.Item) :
    server.item_target item = .ok (itemTargetSpec item) := by
  obtain ⟨n, out, bound, run, meaning⟩ := item_target_runs item.address item.checks.val
  have loopEq : server.item_target_loop ⟨item.checks.val⟩ item.address = .ok out := by
    unfold server.item_target_loop loop
    exact run.iterate_eq bound
  have htop : server.item_target item = .ok out := by
    simp only [server.item_target, alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok,
      bind_ok, loopEq]
  rw [htop, meaning]
  rfl

theorem operation_of_item_exact (method : descriptor.Method) (item : request.Item) :
    server.operation_of_item method item =
      .ok (match method.address with
        | none => none
        | some address => some address.operation) := by
  cases h : method.address with
  | none => simp [server.operation_of_item, h]
  | some address => simp [server.operation_of_item, h]

def itemEffectSpec (method : descriptor.Method) (item : request.Item) : Option server.Effect :=
  match itemTargetSpec item with
  | none => none
  | some target =>
    match method.address with
    | none => none
    | some address =>
      match address.operation with
      | .Get => some (.Read target)
      | .List => some (.List target)
      | .Create => some (.Write target)
      | .Update => some (.Write target)
      | .Delete => some (.Delete target)
      | .BatchGet => some (.Read target)
      | .BatchCreate => some (.Write target)
      | .BatchUpdate => some (.Write target)
      | .BatchDelete => some (.Delete target)

theorem item_effect_exact (method : descriptor.Method) (item : request.Item) :
    server.item_effect method item = .ok (itemEffectSpec method item) := by
  rw [server.item_effect, item_target_exact]
  cases hs : itemTargetSpec item with
  | none =>
    simp [itemEffectSpec, hs]
  | some target =>
    rw [operation_of_item_exact]
    cases ha : method.address with
    | none => simp [itemEffectSpec, hs, ha]
    | some address =>
      cases hset : address.operation <;>
        simp [itemEffectSpec, hs, ha, hset]

private theorem item_supplied_runs :
    ∀ rest : List request.Check,
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs (fun iter => server.item_supplied_loop.body iter) ⟨rest⟩ n (.ok out) ∧
        out = firstSupplied rest := by
  intro rest
  induction rest with
  | nil =>
    refine ⟨1, (Str.ofBytes []).bytes, Nat.le_refl _, .done ?_, rfl⟩
    simp [server.item_supplied_loop.body, IteratorSliceIter.next_nil, textFrom]
  | cons check rest ih =>
    rcases check with ⟨permission, target, supplied, address⟩
    cases hsup : supplied.val with
    | nil =>
      have his : name.Text.is_empty supplied = .ok true := by
        rw [textIsEmpty]; simp [hsup]
      obtain ⟨n, out, bound, run, meaning⟩ := ih
      refine ⟨n + 1, out, Nat.succ_le_succ bound, ?_, ?_⟩
      · have hstep : server.item_supplied_loop.body
            (⟨{ permission := permission, target := target, supplied := supplied,
                address := address } :: rest⟩ : core.slice.iter.Iter request.Check) =
            .ok (.cont ⟨rest⟩) := by
          simp [server.item_supplied_loop.body, IteratorSliceIter.next_cons, his]
        exact .cont hstep run
      · simpa [firstSupplied, hsup] using meaning
    | cons byte bytes =>
      have his : name.Text.is_empty supplied = .ok false := by
        rw [textIsEmpty]; simp [hsup]
      refine ⟨1, supplied, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [server.item_supplied_loop.body, IteratorSliceIter.next_cons, his,
          textClone]
      · simp [firstSupplied, hsup]

theorem item_supplied_exact (item : request.Item) :
    server.item_supplied item = .ok (firstSupplied item.checks.val) := by
  obtain ⟨n, out, bound, run, meaning⟩ := item_supplied_runs item.checks.val
  have loopEq : server.item_supplied_loop ⟨item.checks.val⟩ = .ok out := by
    unfold server.item_supplied_loop loop
    exact run.iterate_eq bound
  have htop : server.item_supplied item = .ok out := by
    simp only [server.item_supplied, alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok,
      bind_ok, loopEq]
  rw [htop, meaning]

theorem item_unbound_exact (item : request.Item) :
    ∃ b, server.item_unbound item = .ok b ∧
      (b = true ↔ ∃ check ∈ item.checks.val, check.address = .Unbound) := by
  obtain ⟨b, run, spec⟩ := Scan.any
    (fun iter => server.item_unbound_loop.body iter)
    (fun check => check.address = .Unbound)
    (by simp [server.item_unbound_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      rcases x with ⟨permission, target, supplied, address⟩
      cases address with
      | Unbound =>
        left
        exact ⟨rfl, by simp [server.item_unbound_loop.body, IteratorSliceIter.next_cons]⟩
      | Concrete value =>
        right
        refine ⟨?_, by simp [server.item_unbound_loop.body, IteratorSliceIter.next_cons]⟩
        intro h; cases h
      | Wildcard pattern =>
        right
        refine ⟨?_, by simp [server.item_unbound_loop.body, IteratorSliceIter.next_cons]⟩
        intro h; cases h)
    item.checks.val
  refine ⟨b, ?_, ?_⟩
  · simpa [server.item_unbound, server.item_unbound_loop, alloc.vec.Vec.deref_eq,
      core.slice.iter.iter_eq_ok] using run
  · simpa using spec

theorem item_credential_denied_exact (item : request.Item) (caller : server.Caller) :
    ∃ b, server.item_credential_denied item caller = .ok b ∧
      (b = true ↔ ∃ check ∈ item.checks.val,
        policy.Ceiling.permits caller.credential check.permission = .ok false) := by
  obtain ⟨b, run, spec⟩ := Scan.any
    (fun iter => server.item_credential_denied_loop.body caller iter)
    (fun check => policy.Ceiling.permits caller.credential check.permission = .ok false)
    (by simp [server.item_credential_denied_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      obtain ⟨p, hp⟩ := permits_total caller.credential x.permission
      cases p with
      | true =>
        right
        refine ⟨?_, by simp [server.item_credential_denied_loop.body,
          IteratorSliceIter.next_cons, hp]⟩
        intro h; rw [hp] at h; cases h
      | false =>
        left
        exact ⟨hp, by simp [server.item_credential_denied_loop.body,
          IteratorSliceIter.next_cons, hp]⟩)
    item.checks.val
  refine ⟨b, ?_, ?_⟩
  · simpa [server.item_credential_denied, server.item_credential_denied_loop,
      alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok] using run
  · simpa using spec

theorem item_has_refusal_exact (item : request.Item) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) :
    ∃ b, server.item_has_refusal item rules errors = .ok b ∧
      (b = true ↔ ∃ check ∈ item.checks.val,
        server.check_preview check rules errors = .ok .Refuse) := by
  obtain ⟨b, run, spec⟩ := Scan.any
    (fun iter => server.item_has_refusal_loop.body rules errors iter)
    (fun check => server.check_preview check rules errors = .ok .Refuse)
    (by simp [server.item_has_refusal_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      rcases x with ⟨permission, target, supplied, address⟩
      obtain ⟨p, hp, _⟩ := check_preview_exact
        { permission := permission, target := target, supplied := supplied,
          address := address } rules errors
      cases address with
      | Unbound =>
        left
        refine ⟨?_, ?_⟩
        · simp [server.check_preview]
        · simp [server.item_has_refusal_loop.body, IteratorSliceIter.next_cons]
      | Concrete value =>
        cases p with
        | Refuse =>
          left
          exact ⟨hp, by simp [server.item_has_refusal_loop.body,
            IteratorSliceIter.next_cons, hp]⟩
        | Pending =>
          right
          refine ⟨?_, by simp [server.item_has_refusal_loop.body,
            IteratorSliceIter.next_cons, hp]⟩
          intro h; rw [hp] at h; cases h
        | Allowed =>
          right
          refine ⟨?_, by simp [server.item_has_refusal_loop.body,
            IteratorSliceIter.next_cons, hp]⟩
          intro h; rw [hp] at h; cases h
      | Wildcard pattern =>
        cases p with
        | Refuse =>
          left
          exact ⟨hp, by simp [server.item_has_refusal_loop.body,
            IteratorSliceIter.next_cons, hp]⟩
        | Pending =>
          right
          refine ⟨?_, by simp [server.item_has_refusal_loop.body,
            IteratorSliceIter.next_cons, hp]⟩
          intro h; rw [hp] at h; cases h
        | Allowed =>
          right
          refine ⟨?_, by simp [server.item_has_refusal_loop.body,
            IteratorSliceIter.next_cons, hp]⟩
          intro h; rw [hp] at h; cases h)
    item.checks.val
  refine ⟨b, ?_, ?_⟩
  · simpa [server.item_has_refusal, server.item_has_refusal_loop,
      alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok] using run
  · simpa using spec

theorem item_has_pending_exact (item : request.Item) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) :
    ∃ b, server.item_has_pending item rules errors = .ok b ∧
      (b = true ↔ ∃ check ∈ item.checks.val,
        server.check_preview check rules errors = .ok .Pending) := by
  obtain ⟨b, run, spec⟩ := Scan.any
    (fun iter => server.item_has_pending_loop.body rules errors iter)
    (fun check => server.check_preview check rules errors = .ok .Pending)
    (by simp [server.item_has_pending_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      obtain ⟨p, hp, _⟩ := check_preview_exact x rules errors
      cases p with
      | Pending =>
        left
        exact ⟨hp, by simp [server.item_has_pending_loop.body,
          IteratorSliceIter.next_cons, hp]⟩
      | Refuse =>
        right
        refine ⟨?_, by simp [server.item_has_pending_loop.body,
          IteratorSliceIter.next_cons, hp]⟩
        intro h; rw [hp] at h; cases h
      | Allowed =>
        right
        refine ⟨?_, by simp [server.item_has_pending_loop.body,
          IteratorSliceIter.next_cons, hp]⟩
        intro h; rw [hp] at h; cases h)
    item.checks.val
  refine ⟨b, ?_, ?_⟩
  · simpa [server.item_has_pending, server.item_has_pending_loop,
      alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok] using run
  · simpa using spec

theorem item_allowed_static_exact (item : request.Item) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) :
    ∃ b, server.item_allowed_static item rules errors = .ok b ∧
      (b = true ↔ ∀ check ∈ item.checks.val,
        server.check_preview check rules errors = .ok .Allowed) := by
  obtain ⟨b, run, spec⟩ := Scan.all
    (fun iter => server.item_allowed_static_loop.body rules errors iter)
    (fun check => server.check_preview check rules errors = .ok .Allowed)
    (by simp [server.item_allowed_static_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      obtain ⟨p, hp, _⟩ := check_preview_exact x rules errors
      cases p with
      | Allowed =>
        right
        exact ⟨hp, by simp [server.item_allowed_static_loop.body,
          IteratorSliceIter.next_cons, hp]⟩
      | Refuse =>
        left
        refine ⟨?_, by simp [server.item_allowed_static_loop.body,
          IteratorSliceIter.next_cons, hp]⟩
        intro h; rw [hp] at h; cases h
      | Pending =>
        left
        refine ⟨?_, by simp [server.item_allowed_static_loop.body,
          IteratorSliceIter.next_cons, hp]⟩
        intro h; rw [hp] at h; cases h)
    item.checks.val
  refine ⟨b, ?_, ?_⟩
  · simpa [server.item_allowed_static, server.item_allowed_static_loop,
      alloc.vec.Vec.deref_eq, core.slice.iter.iter_eq_ok] using run
  · simpa using spec

theorem batch_all_authorized_exact (items : Slice request.Item)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy) :
    ∃ b, server.batch_all_authorized items rules errors = .ok b ∧
      (b = true ↔ ∀ item ∈ items.val,
        server.item_allowed_static item rules errors = .ok true) := by
  obtain ⟨b, run, spec⟩ := Scan.all
    (fun iter => server.batch_all_authorized_loop.body rules errors iter)
    (fun item => server.item_allowed_static item rules errors = .ok true)
    (by simp [server.batch_all_authorized_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      obtain ⟨v, hv, _⟩ := item_allowed_static_exact x rules errors
      cases v with
      | true =>
        right
        exact ⟨hv, by simp [server.batch_all_authorized_loop.body,
          IteratorSliceIter.next_cons, hv]⟩
      | false =>
        left
        refine ⟨?_, by simp [server.batch_all_authorized_loop.body,
          IteratorSliceIter.next_cons, hv]⟩
        intro h; rw [hv] at h; cases h)
    items.val
  refine ⟨b, ?_, ?_⟩
  · simpa [server.batch_all_authorized, server.batch_all_authorized_loop,
      core.slice.iter.iter_eq_ok] using run
  · simpa using spec

private theorem batch_scan_step (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) (x : request.Item) (xs : List request.Item)
    (refused pending unbound : Bool) (bu bc br bp : Bool)
    (hu : server.item_unbound x = .ok bu)
    (hc : server.item_credential_denied x caller = .ok bc)
    (hr : server.item_has_refusal x rules errors = .ok br)
    (hp : server.item_has_pending x rules errors = .ok bp) :
    server.batch_scan_static_loop.body caller rules errors ⟨x :: xs⟩
        refused pending unbound =
      .ok (.cont (⟨xs⟩, refused || bc || br, pending || bp, unbound || bu)) := by
  cases bu <;> cases bc <;> cases br <;> cases bp <;>
    simp [server.batch_scan_static_loop.body, IteratorSliceIter.next_cons,
      hu, hc, hr, hp]

private theorem batch_scan_aux (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) :
    ∀ (rest : List request.Item) (refused pending unbound : Bool),
      ∃ n bR bP bU, n ≤ rest.length + 1 ∧
        Runs (fun state : core.slice.iter.Iter request.Item × Bool × Bool × Bool =>
            server.batch_scan_static_loop.body caller rules errors
              state.1 state.2.1 state.2.2.1 state.2.2.2)
          (⟨rest⟩, refused, pending, unbound) n (.ok (bR, bP, bU)) ∧
        (bR = true ↔ refused = true ∨ ∃ item ∈ rest,
          server.item_credential_denied item caller = .ok true ∨
          server.item_has_refusal item rules errors = .ok true) ∧
        (bP = true ↔ pending = true ∨ ∃ item ∈ rest,
          server.item_has_pending item rules errors = .ok true) ∧
        (bU = true ↔ unbound = true ∨ ∃ item ∈ rest,
          server.item_unbound item = .ok true) := by
  intro rest
  induction rest with
  | nil =>
    intro refused pending unbound
    refine ⟨1, refused, pending, unbound, Nat.le_refl _, .done ?_, ?_, ?_, ?_⟩
    · simp [server.batch_scan_static_loop.body, IteratorSliceIter.next_nil]
    · simp
    · simp
    · simp
  | cons x xs ih =>
    intro refused pending unbound
    obtain ⟨bu, hu, _⟩ := item_unbound_exact x
    obtain ⟨bc, hc, _⟩ := item_credential_denied_exact x caller
    obtain ⟨br, hr, _⟩ := item_has_refusal_exact x rules errors
    obtain ⟨bp, hp, _⟩ := item_has_pending_exact x rules errors
    have hstep := batch_scan_step caller rules errors x xs refused pending unbound
      bu bc br bp hu hc hr hp
    let r1 : Bool := refused || bc || br
    let p1 : Bool := pending || bp
    let u1 : Bool := unbound || bu
    have hbc : bc = true ↔ server.item_credential_denied x caller = .ok true := by
      simp [hc]
    have hbr : br = true ↔ server.item_has_refusal x rules errors = .ok true := by
      simp [hr]
    have hbp : bp = true ↔ server.item_has_pending x rules errors = .ok true := by
      simp [hp]
    have hbu : bu = true ↔ server.item_unbound x = .ok true := by
      simp [hu]
    have hR1 : r1 = true ↔ refused = true ∨
        server.item_credential_denied x caller = .ok true ∨
        server.item_has_refusal x rules errors = .ok true := by
      simp [r1, Bool.or_assoc, Bool.or_eq_true, hbc, hbr]
    have hP1 : p1 = true ↔ pending = true ∨
        server.item_has_pending x rules errors = .ok true := by
      simp [p1, Bool.or_eq_true, hbp]
    have hU1 : u1 = true ↔ unbound = true ∨
        server.item_unbound x = .ok true := by
      simp [u1, Bool.or_eq_true, hbu]
    obtain ⟨n, bR, bP, bU, bound, run, hR, hP, hU⟩ := ih r1 p1 u1
    refine ⟨n + 1, bR, bP, bU, Nat.succ_le_succ bound, ?_, ?_, ?_, ?_⟩
    · exact .cont hstep run
    · constructor
      · intro hb
        rcases hR.mp hb with hr0 | ⟨item, hmem, hcond⟩
        · rcases hR1.mp hr0 with hrf | hc0 | hr0'
          · exact Or.inl hrf
          · exact Or.inr ⟨x, List.mem_cons_self, Or.inl hc0⟩
          · exact Or.inr ⟨x, List.mem_cons_self, Or.inr hr0'⟩
        · exact Or.inr ⟨item, List.mem_cons_of_mem _ hmem, hcond⟩
      · intro h
        rcases h with hrf | ⟨item, hmem, hcond⟩
        · exact hR.mpr (Or.inl (hR1.mpr (Or.inl hrf)))
        · cases List.mem_cons.mp hmem with
          | inl hx =>
            rw [hx] at hcond
            apply hR.mpr
            apply Or.inl
            apply hR1.mpr
            rcases hcond with hc0 | hr0
            · exact Or.inr (Or.inl hc0)
            · exact Or.inr (Or.inr hr0)
          | inr htail => exact hR.mpr (Or.inr ⟨item, htail, hcond⟩)
    · constructor
      · intro hb
        rcases hP.mp hb with hp0 | ⟨item, hmem, hcond⟩
        · rcases hP1.mp hp0 with hpend | hp0'
          · exact Or.inl hpend
          · exact Or.inr ⟨x, List.mem_cons_self, hp0'⟩
        · exact Or.inr ⟨item, List.mem_cons_of_mem _ hmem, hcond⟩
      · intro h
        rcases h with hpend | ⟨item, hmem, hcond⟩
        · exact hP.mpr (Or.inl (hP1.mpr (Or.inl hpend)))
        · cases List.mem_cons.mp hmem with
          | inl hx =>
            rw [hx] at hcond
            exact hP.mpr (Or.inl (hP1.mpr (Or.inr hcond)))
          | inr htail => exact hP.mpr (Or.inr ⟨item, htail, hcond⟩)
    · constructor
      · intro hb
        rcases hU.mp hb with hu0 | ⟨item, hmem, hcond⟩
        · rcases hU1.mp hu0 with hun | hu0'
          · exact Or.inl hun
          · exact Or.inr ⟨x, List.mem_cons_self, hu0'⟩
        · exact Or.inr ⟨item, List.mem_cons_of_mem _ hmem, hcond⟩
      · intro h
        rcases h with hun | ⟨item, hmem, hcond⟩
        · exact hU.mpr (Or.inl (hU1.mpr (Or.inl hun)))
        · cases List.mem_cons.mp hmem with
          | inl hx =>
            rw [hx] at hcond
            exact hU.mpr (Or.inl (hU1.mpr (Or.inr hcond)))
          | inr htail => exact hU.mpr (Or.inr ⟨item, htail, hcond⟩)

theorem batch_scan_static_exact (items : Slice request.Item)
    (caller : server.Caller) (rules : Slice policy.Rule)
    (errors : policy.ErrorPolicy) :
    ∃ bR bP bU, server.batch_scan_static items caller rules errors =
        .ok (bR, bP, bU) ∧
      (bR = true ↔ ∃ item ∈ items.val,
        server.item_credential_denied item caller = .ok true ∨
        server.item_has_refusal item rules errors = .ok true) ∧
      (bP = true ↔ ∃ item ∈ items.val,
        server.item_has_pending item rules errors = .ok true) ∧
      (bU = true ↔ ∃ item ∈ items.val,
        server.item_unbound item = .ok true) := by
  obtain ⟨n, bR, bP, bU, bound, run, hR, hP, hU⟩ :=
    batch_scan_aux caller rules errors items.val false false false
  have loopEq : server.batch_scan_static_loop ⟨items.val⟩ caller rules errors
      false false false = .ok (bR, bP, bU) := by
    unfold server.batch_scan_static_loop loop
    exact run.iterate_eq bound
  have htop : server.batch_scan_static items caller rules errors = .ok (bR, bP, bU) := by
    simp only [server.batch_scan_static, core.slice.iter.iter_eq_ok, bind_ok, loopEq]
  refine ⟨bR, bP, bU, htop, ?_, ?_, ?_⟩
  · simpa using hR
  · simpa using hP
  · simpa using hU

end AuthzProof.ServerScans
