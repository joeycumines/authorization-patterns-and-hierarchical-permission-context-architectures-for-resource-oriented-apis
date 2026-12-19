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
  match item.address with
  | some (.Concrete value) => some value
  | _ => firstConcrete item.checks.val

def firstSupplied : List request.Check → name.Text
  | [] => (Str.ofBytes []).bytes
  | check :: rest =>
    match check.supplied.val with
    | [] => firstSupplied rest
    | _ => check.supplied

private theorem firstConcrete_runs_aux (body : core.slice.iter.Iter request.Check →
    Result (ControlFlow (core.slice.iter.Iter request.Check) (Option name.Name)))
    (hnil : body ⟨[]⟩ = .ok (.done none))
    (hcons : ∀ (c : request.Check) (rest : List request.Check),
      body ⟨c :: rest⟩ = .ok (match c.address with
        | .Concrete v => .done (some v)
        | _ => .cont ⟨rest⟩)) :
    ∀ rest : List request.Check,
      ∃ n out, n ≤ rest.length + 1 ∧
        Runs body ⟨rest⟩ n (.ok out) ∧
        out = firstConcrete rest := by
  intro rest
  induction rest with
  | nil =>
    exact ⟨1, none, Nat.le_refl _, .done hnil, rfl⟩
  | cons check rest ih =>
    cases haddr : check.address with
    | Concrete value =>
      refine ⟨1, some value, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simpa [haddr] using hcons check rest
      · simp [firstConcrete, haddr]
    | Unbound =>
      obtain ⟨n, out, bound, run, meaning⟩ := ih
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simpa [haddr] using hcons check rest
      · simpa [firstConcrete, haddr] using meaning
    | Wildcard pattern =>
      obtain ⟨n, out, bound, run, meaning⟩ := ih
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simpa [haddr] using hcons check rest
      · simpa [firstConcrete, haddr] using meaning
    | Missing candidates =>
      obtain ⟨n, out, bound, run, meaning⟩ := ih
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
      · simpa [haddr] using hcons check rest
      · simpa [firstConcrete, haddr] using meaning

theorem item_target_exact (item : request.Item) :
    server.item_target item = .ok (itemTargetSpec item) := by
  have h0 : server.item_target_loop0 ⟨item.checks.val⟩ = .ok (firstConcrete item.checks.val) := by
    obtain ⟨n, out, bound, run, meaning⟩ := firstConcrete_runs_aux server.item_target_loop0.body
      (by simp [server.item_target_loop0.body, IteratorSliceIter.next_nil])
      (by intro c rest; cases h : c.address <;> simp [server.item_target_loop0.body, IteratorSliceIter.next_cons, h, nameClone])
      item.checks.val
    rw [← meaning]; unfold server.item_target_loop0; exact run.iterate_eq bound
  have h1 : server.item_target_loop1 ⟨item.checks.val⟩ = .ok (firstConcrete item.checks.val) := by
    obtain ⟨n, out, bound, run, meaning⟩ := firstConcrete_runs_aux server.item_target_loop1.body
      (by simp [server.item_target_loop1.body, IteratorSliceIter.next_nil])
      (by intro c rest; cases h : c.address <;> simp [server.item_target_loop1.body, IteratorSliceIter.next_cons, h, nameClone])
      item.checks.val
    rw [← meaning]; unfold server.item_target_loop1; exact run.iterate_eq bound
  have h2 : server.item_target_loop2 ⟨item.checks.val⟩ = .ok (firstConcrete item.checks.val) := by
    obtain ⟨n, out, bound, run, meaning⟩ := firstConcrete_runs_aux server.item_target_loop2.body
      (by simp [server.item_target_loop2.body, IteratorSliceIter.next_nil])
      (by intro c rest; cases h : c.address <;> simp [server.item_target_loop2.body, IteratorSliceIter.next_cons, h, nameClone])
      item.checks.val
    rw [← meaning]; unfold server.item_target_loop2; exact run.iterate_eq bound
  have h3 : server.item_target_loop3 ⟨item.checks.val⟩ = .ok (firstConcrete item.checks.val) := by
    obtain ⟨n, out, bound, run, meaning⟩ := firstConcrete_runs_aux server.item_target_loop3.body
      (by simp [server.item_target_loop3.body, IteratorSliceIter.next_nil])
      (by intro c rest; cases h : c.address <;> simp [server.item_target_loop3.body, IteratorSliceIter.next_cons, h, nameClone])
      item.checks.val
    rw [← meaning]; unfold server.item_target_loop3; exact run.iterate_eq bound
  cases ha : item.address with
  | none =>
    simp [server.item_target, itemTargetSpec, ha, alloc.vec.Vec.deref_eq,
      core.slice.iter.iter_eq_ok, h0]
  | some addr =>
    cases addr with
    | Unbound =>
      simp [server.item_target, itemTargetSpec, ha, alloc.vec.Vec.deref_eq,
        core.slice.iter.iter_eq_ok, h1]
    | Concrete name1 =>
      simp [server.item_target, itemTargetSpec, ha, nameClone]
    | Wildcard pattern =>
      simp [server.item_target, itemTargetSpec, ha, alloc.vec.Vec.deref_eq,
        core.slice.iter.iter_eq_ok, h2]
    | Missing candidates =>
      simp [server.item_target, itemTargetSpec, ha, alloc.vec.Vec.deref_eq,
        core.slice.iter.iter_eq_ok, h3]

def itemEffectSpec (method : descriptor.Method) (item : request.Item) : Option server.Effect :=
  match itemTargetSpec item with
  | none => none
  | some target =>
    if method.server_streaming then none
    else match method.address with
      | none => some (.Read target)
      | some a =>
        match a.operation with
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
    ∃ eff, server.item_effect method item = .ok eff := by
  unfold server.item_effect
  rw [item_target_exact]
  cases hs : itemTargetSpec item with
  | none => exact ⟨none, rfl⟩
  | some target =>
    have hrk : ∃ rk, server.read_kind method = .ok rk := by
      unfold server.read_kind
      cases ha : method.address with
      | none =>
        unfold server.custom_read_kind
        cases method.server_streaming
        · obtain ⟨bd, hbd, _⟩ := has_delete_requirement_exact (alloc.vec.Vec.deref method.requirements)
          obtain ⟨bw, hbw, _⟩ := has_write_requirement_exact (alloc.vec.Vec.deref method.requirements)
          cases bd <;> cases bw <;>
            (simp only [alloc.vec.Vec.deref_eq] at hbd hbw ⊢;
             rw [hbd, bind_ok];
             first | exact ⟨.Delete, rfl⟩ | (rw [hbw, bind_ok]; exact ⟨_, rfl⟩))
        · exact ⟨.OpenStream, rfl⟩
      | some addr =>
        obtain ⟨rk, hrk⟩ := AuthzProof.Server.read_kind_for_total addr.operation
        exact ⟨rk, by simp [hrk]⟩
    obtain ⟨rk, hrk⟩ := hrk
    cases rk <;> (simp only [hrk, bind_ok]; exact ⟨_, rfl⟩)

theorem item_unbound_exact (item : request.Item) :
    ∃ b, server.item_unbound item = .ok b ∧
      (b = true ↔ item.address = some .Unbound ∨
        ∃ check ∈ item.checks.val, check.address = .Unbound) := by
  obtain ⟨b, run, spec⟩ := Scan.any
    (fun iter => server.item_unbound_loop.body iter)
    (fun check => check.address = .Unbound)
    (by simp [server.item_unbound_loop.body, IteratorSliceIter.next_nil])
    (by
      intro x xs
      cases h : x.address with
      | Unbound =>
        left
        refine ⟨rfl, ?_⟩
        simp [server.item_unbound_loop.body, IteratorSliceIter.next_cons, h]
      | Concrete value =>
        right
        refine ⟨?_, ?_⟩
        · simp [h]
        · simp [server.item_unbound_loop.body, IteratorSliceIter.next_cons, h]
      | Wildcard pattern =>
        right
        refine ⟨?_, ?_⟩
        · simp [h]
        · simp [server.item_unbound_loop.body, IteratorSliceIter.next_cons, h]
      | Missing candidates =>
        right
        refine ⟨?_, ?_⟩
        · simp [h]
        · simp [server.item_unbound_loop.body, IteratorSliceIter.next_cons, h])
    item.checks.val
  unfold server.item_unbound request.Item.is_unnamed
  cases ha : item.address with
  | none =>
    refine ⟨b, ?_, ?_⟩
    · simpa [server.item_unbound_loop, alloc.vec.Vec.deref_eq,
        core.slice.iter.iter_eq_ok] using run
    · simp [spec]
  | some a =>
    cases a with
    | Unbound =>
      exact ⟨true, rfl, by simp⟩
    | Concrete _ =>
      refine ⟨b, ?_, ?_⟩
      · simpa [server.item_unbound_loop, alloc.vec.Vec.deref_eq,
          core.slice.iter.iter_eq_ok] using run
      · simp [spec]
    | Wildcard _ =>
      refine ⟨b, ?_, ?_⟩
      · simpa [server.item_unbound_loop, alloc.vec.Vec.deref_eq,
          core.slice.iter.iter_eq_ok] using run
      · simp [spec]
    | Missing _ =>
      refine ⟨b, ?_, ?_⟩
      · simpa [server.item_unbound_loop, alloc.vec.Vec.deref_eq,
          core.slice.iter.iter_eq_ok] using run
      · simp [spec]

end AuthzProof.ServerScans
