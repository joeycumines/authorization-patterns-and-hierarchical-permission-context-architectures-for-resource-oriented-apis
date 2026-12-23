module
public import AuthzProof.CatalogRegisterMethodsKeys
public import AuthzProof.StandardKey

/-! §4.2. A key occurrence can introduce one new key and at most its
    supplied pattern count. Matching an earlier spelling must preserve its
    type, class and explicit-only bit. Coalescing cannot increase the bound.
    These laws eliminate the capacity failures in the raw merge relations. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives CatalogRegisterMethodsKeys

abbrev Keys := Vec descriptor.Key

def WithinBudget (keys : Keys) (n : Nat) : Prop :=
  keys.val.length ≤ n ∧ ∀ k ∈ keys.val, k.patterns.val.length ≤ n

theorem WithinBudget.more {keys n m} (h : WithinBudget keys n) (more : n ≤ m) :
    WithinBudget keys m := ⟨Nat.le_trans h.1 more,fun k mem => Nat.le_trans (h.2 k mem) more⟩

private theorem one_limit {v p xs w} (h : MergeOneSpec v p xs (.ok (.Ok (),w))) :
    w.val.length ≤ v.val.length + 1 := by
  induction xs with
  | nil =>
    rcases h with ⟨_,same,eq⟩ | ⟨bad,_⟩
    · cases same; simp [eq]
    · cases bad
  | cons x xs ih =>
    rcases h with ⟨_,⟨_,bad⟩ | ⟨_,same⟩⟩ | ⟨_,rest⟩
    · cases bad
    · cases same; omega
    · exact ih rest

private theorem one_full {v p xs} (h : MergeOneSpec v p xs (.fail .maximumSizeExceeded)) :
    v.val.length + 1 = UScalarTy.Usize.size := by
  induction xs with
  | nil =>
    rcases h with ⟨_,bad,_⟩ | ⟨_,eq⟩
    · cases bad
    · exact eq
  | cons x xs ih =>
    rcases h with ⟨_,⟨_,bad⟩ | ⟨_,bad⟩⟩ | ⟨_,rest⟩
    · cases bad
    · cases bad
    · exact ih rest

theorem merge_limit {v xs w} (h : MergePatternsRel v xs (.ok (.Ok (),w))) :
    w.val.length ≤ v.val.length + xs.length := by
  induction xs generalizing v with
  | nil => cases h; simp
  | cons x xs ih =>
    cases h with
    | pushOk step tail =>
      have := one_limit step
      have := ih tail
      rw [List.length_cons];omega

private theorem merge_full {v xs} (h : MergePatternsRel v xs (.fail .maximumSizeExceeded)) :
    UScalarTy.Usize.size ≤ v.val.length + xs.length := by
  induction xs generalizing v with
  | nil => cases h
  | cons x xs ih =>
    rw [List.length_cons]
    cases h with
    | pushOk step tail =>
      have := one_limit step
      have := ih tail
      omega
    | fail step => have := one_full step;omega

def Contributes (keys : Keys) (permission : descriptor.Permission) (ps : Vec Pattern) (out : Ans Keys) : Prop :=
  ∃ state, AddKeyValueRel keys permission ps (.ok state) ∧ Settled state out

theorem contribution_limit {keys p ps w n} (prior : WithinBudget keys n)
    (h : Contributes keys p ps (.Ok w)) : WithinBudget w (n + 1 + ps.val.length) := by
  obtain ⟨_,rel,view⟩ := h
  cases view
  have size := prior.1
  cases rel with
  | pushOk _ _ eq =>
    rw [WithinBudget,eq]
    refine ⟨by simp;omega,?_⟩
    intro k mem
    rcases List.mem_append.mp mem with prev | last
    · have := prior.2 k prev;omega
    cases List.mem_singleton.mp last; dsimp;omega
  | mergeOk i hi merged _ _ _ _ step eq =>
    rw [WithinBudget,eq]
    refine ⟨by simp;omega,?_⟩
    intro k mem
    have old := prior.2 _ (List.getElem_mem hi)
    have more := merge_limit step
    rcases List.mem_or_eq_of_mem_set mem with previous | same
    · have := prior.2 k previous;omega
    · subst k;dsimp;omega

theorem contribute_gives {keys : Keys} {n : Nat} (p : descriptor.Permission) (ps : Slice Pattern)
    (prior : WithinBudget keys n) (room : n + 1 + ps.val.length < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.add_key_value keys p ps) (Contributes keys p ps) := by
  obtain ⟨result,run,spec⟩ := add_key_value_exact keys p ps
  have success : ∃ pair, result = .ok pair := by
    have := prior.1
    cases spec with
    | pushFail _ full => omega
    | mergeFail i hi _ _ _ fail =>
      have := prior.2 _ (List.getElem_mem hi)
      have := merge_full fail
      omega
    | _ => exact ⟨_,rfl⟩
  obtain ⟨⟨out,w⟩,rfl⟩ := success
  have only (x) : AddKeyValueRel keys p ps (.ok x) ↔ x = (out,w) := by
    rw [← add_key_value_exact_iff, run, Result.ok.injEq,eq_comm]
  conv => arg 3; ext; simp only [Contributes,only,exists_eq_left]
  rw [run]
  cases out with
  | Err e => exact ⟨_,_,rfl,.err,fun _ => ⟨fun h => by cases h;rfl,fun e => e.symm ▸ .err⟩⟩
  | Ok u => exact ⟨_,_,rfl,.ok,fun _ => ⟨fun h => by cases h;rfl,fun e => e.symm ▸ .ok⟩⟩

theorem parents_length {xs acc ps} (h : ParentFold xs acc ps) : ps.length ≤ acc.length + xs.length := by
  induction h with
  | nil => simp
  | skip => simp;omega
  | push _ _ _ _ _ ih => simp at ih ⊢;omega

/-- A parent pattern has no more atoms than the pattern it came from. -/
theorem parents_brief {n xs acc ps} (h : ParentFold xs acc ps) (old : ∀ p ∈ acc, p.atoms.val.length ≤ n)
    (each : ∀ p ∈ xs, p.atoms.val.length ≤ n) : ∀ p ∈ ps, p.atoms.val.length ≤ n := by
  induction h with
  | nil => exact old
  | skip _ _ _ _ ih => exact ih old fun p m => each p (List.mem_cons_of_mem _ m)
  | push parent of _ _ _ ih =>
    refine ih (fun p m => ?_) fun p m => each p (List.mem_cons_of_mem _ m)
    rcases List.mem_append.mp m with m | m
    · exact old p m
    · cases List.mem_singleton.mp m
      rw [of]; exact Nat.le_trans (List.length_take_le' ..) (each _ List.mem_cons_self)

/-- What a declared pattern looks like (§4.2): collections and IDs take turns, starting with a
    collection, no variable repeats, and it is no longer than a name can be. -/
structure Regular (p : Pattern) : Prop where
  short : p.atoms.val.length ≤ 256
  turns : ∀ (i : Nat) (a : Atom), p.atoms.val[i]? = some a → if i % 2 = 0 then ∃ w, a = .Literal w else ∃ v, a = .Id v
  once : ∀ (i j : Nat) (v : Str), p.atoms.val[i]? = some (.Id v) → p.atoms.val[j]? = some (.Id v) → i = j

/-- The first segments of a regular pattern are a regular pattern. -/
theorem Regular.front {p q : Pattern} (h : Regular p) {n} (eq : q.atoms.val = p.atoms.val.take n) : Regular q := by
  have at_ {i : Nat} {a} (r : q.atoms.val[i]? = some a) : p.atoms.val[i]? = some a := by
    rw [eq, List.getElem?_take] at r
    split at r
    · exact r
    · cases r
  exact ⟨by rw [eq]; exact Nat.le_trans (List.length_take_le' ..) h.short, fun i a r => h.turns i a (at_ r), fun i j v a b => h.once i j v (at_ a) (at_ b)⟩

theorem Regular.empty {p : Pattern} (h : p.atoms.val = []) : Regular p :=
  ⟨by simp [h], fun i a r => by simp [h] at r, fun i j v r => by simp [h] at r⟩

/-- The parents of regular patterns are regular. -/
theorem parents_regular {xs acc ps} (h : ParentFold xs acc ps) (old : ∀ p ∈ acc, Regular p) (each : ∀ p ∈ xs, Regular p) : ∀ p ∈ ps, Regular p := by
  induction h with
  | nil => exact old
  | skip _ _ _ _ ih => exact ih old fun p m => each p (List.mem_cons_of_mem _ m)
  | push parent of _ _ _ ih =>
    refine ih (fun p m => ?_) fun p m => each p (List.mem_cons_of_mem _ m)
    rcases List.mem_append.mp m with m | m
    · exact old p m
    · cases List.mem_singleton.mp m
      exact (each _ List.mem_cons_self).front of

theorem parents_keep {xs acc ps} (h : ParentFold xs acc ps) : ∀ p ∈ acc, p ∈ ps := by
  induction h with
  | nil => exact fun _ m => m
  | skip _ _ _ _ ih => exact ih
  | push _ _ _ _ _ ih => exact fun p m => ih p (List.mem_append_left _ m)

/-- Each pattern's parent is among the parents, under one spelling of it. -/
theorem parents_cover {xs acc ps} (h : ParentFold xs acc ps) : ∀ p ∈ xs, ∀ r, ParentOf p r → ∃ q ∈ ps, AuthzProof.Hierarchy.Overlaps q r := by
  induction h with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | skip parent of hit rest ih =>
    intro p m r pr
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨q, mq, over⟩ := hit
      refine ⟨q, parents_keep rest q mq, ?_⟩
      have same : r.atoms.val = parent.atoms.val := Eq.trans pr (Eq.symm of)
      unfold AuthzProof.Hierarchy.Overlaps at over ⊢
      simpa only [same] using over
    · exact ih p m r pr
  | push parent of _ _ rest ih =>
    intro p m r pr
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨parent, parents_keep rest parent (by simp), ?_⟩
      have same : r.atoms.val = parent.atoms.val := Eq.trans pr (Eq.symm of)
      unfold AuthzProof.Hierarchy.Overlaps
      simp only [same, true_and]
      intro i _ _ u v a b
      exact domain.Atom.Literal.inj (a.symm.trans b)
    · exact ih p m r pr

private theorem parent_full {xs acc} (h : ParentFail xs acc) :
    UScalarTy.Usize.size ≤ acc.length + xs.length := by
  induction h with
  | skip => simp;omega
  | pushThenFail _ _ _ _ _ ih => simp at ih ⊢;omega
  | pushFull => simp;omega

def Parents (ps : Vec Pattern) (out : Vec Pattern) : Prop := ParentFold ps.val [] out.val

theorem parents_give (ps : Slice Pattern) : Gives Eq (domain.parents ps) (Parents ps) := by
  have spec := (parent_patterns_exact ps (domain.parents ps)).mp rfl
  generalize run : domain.parents ps = result at spec
  cases spec with
  | fail h =>
    have := parent_full h
    have := ps.bound
    simp at *;omega
  | ok out h =>
    refine ⟨out,out,rfl,rfl,fun w => ⟨fun hw => ?_,fun e => e.symm ▸ h⟩⟩
    have eq := (parent_patterns_exact ps (.ok w)).mpr (.ok w hw)
    exact Result.ok.inj (eq.symm.trans run)

def Targets (b : descriptor.Binding) (out : Vec Pattern) : Prop :=
  match b.target with
  | .ParentOf _ => Parents b.patterns out
  | _ => out = b.patterns

theorem targets_give (b : descriptor.Binding) :
    Gives Eq (descriptor.Binding.target_patterns b) (Targets b) := by
  unfold descriptor.Binding.target_patterns Targets
  cases b.target <;> simp only [bind_ok,Bool.false_eq_true,ite_false,ite_true,patterns_copy] <;>
    first | exact parents_give _ | exact ret rfl

theorem binding_limit {b ps} (h : Targets b ps) : ps.val.length ≤ b.patterns.val.length := by
  unfold Targets at h
  split at h
  · simpa using parents_length h
  · simp [h]

#print axioms contribute_gives
#print axioms parents_give
#print axioms targets_give
end AuthzProof.SchemaRules
