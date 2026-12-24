module
public import AuthzProof.GuardReads

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

private theorem exists_first {p : α → Prop} {xs : List α}
    (h : ¬ Scan.Lookup p xs none) :
    ∃ x, Scan.Lookup p xs (some x) := by
  induction xs with
  | nil => exact (h (by simp [Scan.Lookup])).elim
  | cons x xs ih =>
    by_cases hit : p x
    · exact ⟨x, Scan.First.cons.mpr (.inl ⟨rfl,hit⟩)⟩
    obtain ⟨y,hy⟩ := ih (fun k => h (by simpa [Scan.Lookup,hit] using k))
    exact ⟨y, Scan.First.cons.mpr (.inr ⟨hit,hy⟩)⟩

private theorem fields_mem {s : Schema} {out w : Vec Str} {xs : List descriptor.schema.Column}
    (h : Goes (TargetField s) Ok out xs (.Ok w)) (b : Str) :
    b ∈ w.val ↔ b ∈ out.val ∨ ∃ c ∈ xs, c.kind.val = 11 ∧ c.type_name = some b ∧
      ∃ m, Scan.Lookup (fun m : Message => m.name = b) s.messages.val (some m) := by
  induction xs generalizing out with
  | nil =>
    cases h with
    | nil k => cases k; simp
  | cons c xs ih =>
    cases h with
    | on step rest =>
      rw [ih rest]
      unfold TargetField at step
      by_cases kind : c.kind.val = 11
      · rw [ite_eq_left kind] at step
        cases tn : c.type_name with
        | none => rw [tn] at step; cases step
        | some a =>
          rw [tn] at step
          rcases step with ⟨_, bad⟩ | ⟨present, v, eq, same⟩
          · cases bad
          cases same
          rw [eq]
          have witness := exists_first present
          simp only [List.mem_append, List.mem_cons, or_and_right,
            exists_or, exists_eq_left, kind, tn, Option.some.injEq, true_and]
          grind
      · rw [ite_eq_right kind] at step
        cases step
        simp [or_and_right, exists_or, kind]

theorem DirectTargets.mem {s : Schema} {a : Str} {ts : Vec Str}
    (h : DirectTargets s a (.Ok ts)) (b : Str) : b ∈ ts.val ↔ Target s a b := by
  rcases h with ⟨m, first, go⟩ | ⟨_, bad⟩
  · rw [fields_mem go]
    constructor
    · rintro (empty | field)
      · cases empty
      exact ⟨m, first, field⟩
    · rintro ⟨m', first', field⟩
      cases Option.some.inj (Scan.Lookup.unique first first')
      exact Or.inr field
  · cases bad

private theorem Walk.sound {s : Schema} {a : Str} {q seen i o}
    (h : Walk s a q seen i o) (yes : o = .Ok true)
    (paths : ∀ x ∈ q, ∃ b, Target s a b ∧ Reaches s b x) : Recursive s a := by
  induction h with
  | found lt hit => exact hit ▸ paths _ (List.get_mem _ _)
  | skip _ _ _ _ ih => exact ih yes paths
  | visit lt _ _ targets _ ih =>
    apply ih yes
    intro x hx
    rcases List.mem_append.mp hx with old | new
    · exact paths x old
    obtain ⟨b, edge, path⟩ := paths _ (List.get_mem _ ⟨_, lt⟩)
    exact ⟨b, edge, path.trans (.step ((targets.mem x).mp new) (.refl _))⟩
  | fail => cases yes
  | finish => cases yes

/-- Once the cursor has passed a message, every outgoing edge already
lands in the queue. At exhaustion this holds for the whole queue. -/
private theorem Walk.closed {s : Schema} {a : Str} {q seen i o}
    (h : Walk s a q seen i o) (no : o = .Ok false)
    (done : ∀ x ∈ q.take i, x ∈ seen)
    (edges : ∀ x ∈ seen, ∀ y, Target s x y → y ∈ q) :
    ∃ final : List Str, (∀ x ∈ q, x ∈ final) ∧ a ∉ final ∧
      ∀ x ∈ final, ∀ y, Target s x y → y ∈ final := by
  induction h with
  | found => cases no
  | fail => cases no
  | skip lt _ mem _ ih =>
    refine ih no ?_ edges
    rw [List.take_succ_getElem lt]
    intro x hx
    rcases List.mem_append.mp hx with old | last
    · exact done x old
    cases List.mem_singleton.mp last
    exact mem
  | visit lt _ _ targets _ ih =>
    have next := ih no (by
      rw [List.take_append_of_le lt, List.take_succ_getElem lt]
      intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp hx).imp (done x) id)) (by
      intro x hx y edge
      rcases List.mem_append.mp hx with old | last
      · exact List.mem_append.mpr (.inl (edges x old y edge))
      cases List.mem_singleton.mp last
      exact List.mem_append.mpr (.inr ((targets.mem y).mpr edge)))
    obtain ⟨final, sub, absent, closed⟩ := next
    exact ⟨final, fun x hx => sub x (List.mem_append.mpr (.inl hx)), absent, closed⟩
  | finish over _ absent =>
    rw [List.take_of_length_le over] at done
    exact ⟨_, fun _ h => h, absent, fun x hx => edges x (done x hx)⟩

private theorem Reaches.closed {s : Schema} {q : List Str} {x y : Str}
    (h : Reaches s x y) (start : x ∈ q)
    (edges : ∀ x ∈ q, ∀ y, Target s x y → y ∈ q) : y ∈ q := by
  induction h with
  | refl => exact start
  | step one _ ih => exact ih (edges _ start _ one)

/-- A path has to traverse at least one field to make a type recursive. -/
theorem recursive_iff {s : Schema} {a : Str} {ts : Vec Str} {answer : Bool}
    (targets : DirectTargets s a (.Ok ts)) (walk : Walk s a ts.val [] 0 (.Ok answer)) :
    answer = true ↔ Recursive s a := by
  constructor
  · intro yes
    subst answer
    exact walk.sound rfl fun x hx => ⟨x, (targets.mem x).mp hx, .refl x⟩
  · rintro ⟨b, first, rest⟩
    cases answer with
    | true => rfl
    | false =>
      obtain ⟨_, sub, absent, closed⟩ := walk.closed rfl (by simp) (by simp)
      exact (absent (rest.closed (sub b ((targets.mem b).mpr first)) closed)).elim

/-- Successful searches decide containment. On failure retain the initial
lookup error or the exact first error encountered in queue order. -/
theorem is_recursive_exact (s : Schema) [NameTables.Indexed s] (a : Str)
    (few : s.messages.val.length ≤ 1099511627776)
    (small : ∀ m ∈ s.messages.val, m.fields.val.length ≤ 4096) :
    Gives Eq (descriptor.field_guards.is_recursive s a)
      (fun o => match o with
        | .Ok b => (b = true ↔ Recursive s a) ∧
            ∃ ts, DirectTargets s a (.Ok ts) ∧ Walk s a ts.val [] 0 (.Ok b)
        | .Err e => DirectTargets s a (.Err e) ∨
            ∃ ts, DirectTargets s a (.Ok ts) ∧ Walk s a ts.val [] 0 (.Err e)) := by
  refine (is_recursive_gives s a few small).same fun o => ?_
  cases o with
  | Ok b =>
    constructor
    · exact fun h => Or.inl h.2
    · rintro (⟨ts, targets, walk⟩ | ⟨_, _, bad⟩)
      · exact ⟨recursive_iff targets walk, ts, targets, walk⟩
      · cases bad
  | Err e =>
    constructor
    · rintro (bad | walk)
      · exact Or.inr ⟨e, bad, rfl⟩
      · exact Or.inl walk
    · rintro (walk | ⟨_, bad, eq⟩)
      · exact Or.inr walk
      · cases eq
        exact Or.inl bad

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.is_recursive_exact
