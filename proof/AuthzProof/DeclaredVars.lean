module
public import AuthzProof.RequirementReads

/-! §4.2. A field accepts the union of the wildcard variables declared
    for that exact target, in first-occurrence order. A per-item field
    contributes nothing to a non-item target. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def RequirementsFit (rs : Vec descriptor.Requirement) :=
  rs.val.length ≤ 16777216 ∧ ∀ r ∈ rs.val, SmallRequirement r

theorem requirements_fit {s resources api input opts records rs} (sizes : SizedList resources)
    (fit : Fit opts) (kids : Kids opts (tag 3) (.Ok records))
    (read : Requirements (RequirementRule s resources api input) records (.Ok rs)) : RequirementsFit rs := by
  refine ⟨?_,?_⟩
  · rw [requirements_length read]
    exact Nat.le_trans (kids_count kids) (Nat.le_trans (SchemaTotalBound.allCostAt_le_allCost ..) fit)
  have inv := Goes.through read (fun v => ∀ r ∈ v.val, SmallRequirement r) (by simp)
    (fun r hr v w prior step => ?_)
  · obtain ⟨_,good,same⟩ := inv;cases same;exact good
  obtain ⟨_,decl,_,eq,same⟩ := Then.ok step
  cases same
  intro x hx
  rw [eq] at hx
  rcases List.mem_append.mp hx with old | last
  · exact prior x old
  cases List.mem_singleton.mp last
  exact requirement_small sizes (kids_fit fit kids r hr) decl

theorem target_same (a b : descriptor.Target) :
    ∃ yes, descriptor.Target.is_same a b = .ok yes ∧ (yes = true ↔ a = b) := by
  cases a <;> cases b <;> simp [descriptor.Target.is_same,Lookup.equal]

inductive Accumulates (turn : Vec Str → α → Vec Str → Prop) : Vec Str → List α → Vec Str → Prop
  | nil {v} : Accumulates turn v [] v
  | cons {v w x xs out} : turn v x w → Accumulates turn w xs out → Accumulates turn v (x :: xs) out

private theorem accumulate {α : Type} (turn : Vec Str → α → Vec Str → Prop)
    (body : core.slice.iter.Iter α × Vec Str →
      Result (ControlFlow (core.slice.iter.Iter α × Vec Str) (Vec Str)))
    (rate : Nat) (valid : α → Prop)
    (stop : ∀ v, body (⟨[]⟩,v) = .ok (.done v))
    (advance : ∀ (v : Vec Str) x xs, valid x → v.val.length + rate < UScalarTy.Usize.size →
      ∃ w, body (⟨x::xs⟩,v) = .ok (.cont (⟨xs⟩,w)) ∧ w.val.length ≤ v.val.length + rate ∧
        ∀ t, turn v x t ↔ t = w)
    (v : Vec Str) (xs : List α) (all : ∀ x ∈ xs, valid x)
    (cap : v.val.length + xs.length * rate < UScalarTy.Usize.size) :
    ∃ w, loop body (⟨xs⟩,v) = .ok w ∧ w.val.length ≤ v.val.length + xs.length * rate ∧
      ∀ t, Accumulates turn v xs t ↔ t = w := by
  induction xs generalizing v with
  | nil =>
    refine ⟨v,iterate_done (n := 0) (stop v),by simp,fun _ => ⟨?_,fun e => e ▸ .nil⟩⟩
    intro h;cases h;rfl
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul] at cap ⊢
    obtain ⟨mid,go,bound,only⟩ := advance v x xs (all x List.mem_cons_self) (by omega)
    obtain ⟨w,run,size,rest⟩ := ih mid (fun y hy => all y (List.mem_cons_of_mem _ hy)) (by omega)
    refine ⟨w,(iterate_step go).trans run,by omega,fun t =>
      ⟨?_,fun e => .cons ((only _).mpr rfl) ((rest _).mpr e)⟩⟩
    intro h;cases h with
    | cons step tail => cases (only _).mp step;exact (rest _).mp tail

def UnionNames (v : Vec Str) (xs : List Str) :=
  Accumulates (fun acc x next => InsertName acc x (.Ok next)) v xs

theorem union_names (v xs : Vec Str) (cap : v.val.length + xs.val.length < UScalarTy.Usize.size) :
    ∃ w, descriptor.register.push_unique_texts v xs = .ok w ∧ w.val.length ≤ v.val.length + xs.val.length ∧
      ∀ t, UnionNames v xs.val t ↔ t = w := by
  have scan := accumulate (fun acc x next => InsertName acc x (.Ok next))
    (fun p => descriptor.register.push_unique_texts_loop.body p.1 p.2) 1 (fun _ => True)
    (fun _ => rfl) (fun acc x rest _ room => ?_) v xs.val (by simp) (by simpa using cap)
  · rw [Nat.mul_one] at scan;exact scan
  obtain ⟨_,w,call,only⟩ := insert_exact acc x room
  refine ⟨w,?_,insert_size ((only _).mpr rfl),fun t => by rw [only,core.result.Result.Ok.injEq]⟩
  simp [descriptor.register.push_unique_texts_loop.body,call]

def IncludeVars (target : descriptor.Target) (v : Vec Str) (r : descriptor.Requirement) (w : Vec Str) :=
  Pick (r.binding.per_item = false ∧ r.binding.target = target)
    (UnionNames v r.binding.wildcard_variables.val) (· = v) w

def DeclaredVars (rs : Vec descriptor.Requirement) (target : descriptor.Target) :=
  Accumulates (IncludeVars target) (alloc.vec.Vec.new _) rs.val

theorem declared_vars {rs : Vec descriptor.Requirement} (fit : RequirementsFit rs) (target : descriptor.Target) :
    Gives Eq (descriptor.register.declared_wildcards rs target) (DeclaredVars rs target) := by
  have cap : rs.val.length * 16777216 < UScalarTy.Usize.size :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16777216 fit.1) (by decide)
  have scan := accumulate (IncludeVars target)
    (fun p => descriptor.register.declared_wildcards_loop.body target p.1 p.2)
    16777216 SmallRequirement (fun _ => rfl)
    (fun v r xs small room => ?_) (alloc.vec.Vec.new _) rs.val fit.2 (by simpa using cap)
  · obtain ⟨_,run,_,only⟩ := scan
    exact ⟨_,_,run,rfl,only⟩
  obtain ⟨b,same,law⟩ := target_same r.binding.target target
  by_cases includeVars : r.binding.per_item = false ∧ r.binding.target = target
  · have len := small.2
    obtain ⟨w,call,size,only⟩ := union_names v r.binding.wildcard_variables (by omega)
    refine ⟨w,?_,by omega,fun t => ?_⟩
    · simp [descriptor.register.declared_wildcards_loop.body,includeVars.1,same,law.mpr includeVars.2,call]
    · rw [IncludeVars,pick_true includeVars];exact only t
  refine ⟨v,?_,Nat.le_add_right ..,fun t => ?_⟩
  · simp only [descriptor.register.declared_wildcards_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
      bind_ok,same]
    cases item : r.binding.per_item
    · exact ite_eq_right (fun h => includeVars ⟨item,law.mp h⟩)
    rfl
  rw [IncludeVars,pick_false includeVars]

#print axioms declared_vars
end AuthzProof.SchemaRules
