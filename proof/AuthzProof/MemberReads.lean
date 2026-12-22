module
public import AuthzProof.SiblingReads
public import AuthzProof.DescriptorCopies

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

/-- The selected service already occupies the first slot. Scan the other
services in descriptor order, preserving the first registration error. -/
def Visit (p : Selection) (target : Str) (ms : Vec Member) (i : Std.Usize) :=
  Pick (i = p.index) (Ok ms) (Sibling p target ms i)

inductive MembersFrom (p : Selection) (target : Str) :
    Nat → Vec Member → Ans (Vec Member) → Prop where
  | last {ms} : MembersFrom p target p.schema.services.val.length ms (.Ok ms)
  | err {i : Std.Usize} {ms e} : i.val < p.schema.services.val.length →
      Visit p target ms i (.Err e) → MembersFrom p target i.val ms (.Err e)
  | next {i : Std.Usize} {ms ms' out} : i.val < p.schema.services.val.length →
      Visit p target ms i (.Ok ms') → MembersFrom p target (i.val + 1) ms' out →
      MembersFrom p target i.val ms out

def Members (p : Selection) : Ans (Vec Member) → Prop :=
  Adds (alloc.vec.Vec.new _) (p.index, p.options, p.package, p.resources) fun ms =>
    match p.logical with
    | none => Ok ms
    | some t => MembersFrom p t 0 ms

theorem sibling_growth {p t ms i w} (h : Sibling p t ms i (.Ok w)) :
    w.val.length ≤ ms.val.length + 1 := by
  have cand : ∀ m rs a, Candidate t ms m rs a (.Ok w) → w.val.length ≤ ms.val.length + 1 := by
    intro m rs a g
    simp only [Candidate, Then, Pick, Adds, Ok, reduceCtorEq, core.result.Result.Ok.injEq,
      and_false, exists_false, or_false] at g
    obtain ⟨_, _, (⟨_, v, eq, rfl⟩ | ⟨_, rfl⟩)⟩ := g
    · simp [eq]
    · omega
  obtain ⟨_,_,_,_,h⟩ := h
  obtain ⟨_,_,h⟩ := Then.ok h
  rcases h with ⟨_,h⟩ | ⟨_,eq⟩
  case inr => cases eq; omega
  rcases h with ⟨_,g⟩ | ⟨_, ⟨_,g⟩ | ⟨_,⟨_,g⟩ | ⟨_,e⟩⟩⟩
  · exact cand _ _ _ g
  · obtain ⟨_,_,⟨_,e⟩ | ⟨_,g⟩⟩ := Then.ok g
    · cases e; omega
    · exact cand _ _ _ g
  · obtain ⟨_,_,g⟩ := Then.ok g
    exact cand _ _ _ g
  · cases e; omega

private theorem visit_gives (p : Selection) (linked : Linked p.schema) (fits : FitsPackage p.schema) (t : Str)
    (ms : Vec Member) (i : Std.Usize) (lt : i.val < p.schema.services.val.length)
    (room : i ≠ p.index → ms.val.length + 1 < UScalarTy.Usize.size) :
    Gives Settled (if i != p.index then
      descriptor.register.push_sibling_member p.schema i p.package p.resources t ms
      else .ok (.Ok (), ms)) (Visit p t ms i) := by
  by_cases eq : i = p.index
  · rw [ite_eq_right (by simp [eq])]
    exact (ret Settled.ok).same fun b => by simp [Visit, Pick, eq, Ok]
  · rw [ite_eq_left (by simp [eq])]
    exact (sibling_gives p linked fits t ms i lt (room eq)).same fun b => by simp [Visit, Pick, eq]

private theorem scan (p : Selection) (linked : Linked p.schema) (fits : FitsPackage p.schema)
    (selected : p.index.val < p.schema.services.val.length) (t : Str)
    (ms : Vec Member) (i : Std.Usize) (le : i.val ≤ p.schema.services.val.length)
    (cap : ms.val.length ≤ i.val + if i.val ≤ p.index.val then 1 else 0)
    (fuel : Nat) (budget : p.schema.services.val.length - i.val < fuel) :
    Gives Eq (iterate (fun x : Vec Member × Std.Usize =>
      descriptor.register.collect_members_loop.body p.schema p.index p.package p.resources t x.1 x.2)
      fuel (ms, i)) (MembersFrom p t i.val ms) := by
  induction fuel generalizing i ms with
  | zero => omega
  | succ n ih =>
    rw [iterate]
    by_cases lt : i.val < p.schema.services.val.length
    · have bound := p.schema.services.bound
      have room : i ≠ p.index → ms.val.length + 1 < UScalarTy.Usize.size := by
        intro ne
        have diff : i.val ≠ p.index.val := mt (usize_is _ _ _).mpr ne
        split at cap <;> omega
      let j : Std.Usize := ⟨i.val + 1, by omega⟩
      have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
        UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (show i.val + 1 < UScalarTy.Usize.size by omega)
      obtain ⟨c, r, e, v, q⟩ := visit_gives p linked fits t ms i lt room
      have test : i < alloc.vec.Vec.len p.schema.services := ShapeBound.below.mpr lt
      unfold descriptor.register.collect_members_loop.body
      simp only [ite_eq_left test]
      cases v with
      | @ok w =>
        have st := (q _).mpr rfl
        have keep : w.val.length ≤ j.val + if j.val ≤ p.index.val then 1 else 0 := by
          dsimp [j]
          rcases st with ⟨eq, h⟩ | ⟨ne, h⟩
          · cases core.result.Result.Ok.inj h
            split at cap <;> split <;> omega
          · have diff : i.val ≠ p.index.val := mt (usize_is _ _ _).mpr ne
            have := sibling_growth h
            split at cap <;> split <;> omega
        obtain ⟨b, _, run, rfl, uq⟩ := ih w j (by exact lt) keep (by dsimp [j]; omega)
        refine ⟨b, b, ?_, rfl, fun out => ⟨?_, fun h => .next lt st ((uq _).mpr h)⟩⟩
        · split at e
          · rename_i cond
            rw [ite_eq_left cond, e]
            simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, add]
            exact run
          · rename_i cond
            cases Result.ok.inj e
            rw [ite_eq_right cond, add]
            exact run
        · intro h
          generalize hi : i.val = k at h
          cases h with
          | last => omega
          | @err a _ _ _ h => have eq : i = a := (usize_is i _ _).mpr hi; subst a; cases (q _).mp h
          | @next a _ _ _ _ h tail => have eq : i = a := (usize_is i _ _).mpr hi; subst a; cases (q _).mp h; exact (uq _).mp tail
      | @err er w =>
        refine ⟨.Err er, _, ?_, rfl, fun out => ⟨?_, fun h => h ▸ .err lt ((q _).mpr rfl)⟩⟩
        · split at e
          · rename_i cond
            rw [ite_eq_left cond, e]; rfl
          · cases e
        · intro h
          generalize hi : i.val = k at h
          cases h with
          | last => omega
          | @err a _ _ _ h => have eq : i = a := (usize_is i _ _).mpr hi; subst a; cases (q _).mp h; rfl
          | @next a _ _ _ _ h _ => have eq : i = a := (usize_is i _ _).mpr hi; subst a; cases (q _).mp h
    · have test : ¬ i < alloc.vec.Vec.len p.schema.services := mt ShapeBound.below.mp lt
      unfold descriptor.register.collect_members_loop.body
      simp only [ite_eq_right test]
      refine ⟨.Ok ms, _, rfl, rfl, fun out => ⟨?_, ?_⟩⟩
      · intro h
        generalize hi : i.val = k at h
        cases h with
        | last => rfl
        | err h _ => omega
        | next h _ _ => omega
      · rintro rfl
        rw [show i.val = p.schema.services.val.length by omega]
        exact .last

theorem members_give (p : Selection) (linked : Linked p.schema) (fits : FitsPackage p.schema)
    (selected : p.index.val < p.schema.services.val.length) :
    Gives Eq (descriptor.register.collect_members p.schema p.index p.options p.package
      p.resources p.logical) (Members p) := by
  unfold descriptor.register.collect_members Members
  rw [CatalogReady.options_same, bind_ok, textClone, bind_ok, alloc.slice.Slice.to_vec,
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun r _ => CatalogReady.resource_same r), bind_ok]
  refine push_gives (by decide) fun ms eq => ?_
  cases p.logical with
  | none => exact ret rfl
  | some t =>
    exact scan p linked fits selected t ms ⟨0, by decide⟩ (Nat.zero_le _)
      (by simp [eq, alloc.vec.Vec.new]) (UScalarTy.Usize.size - 0)
      (by simpa using p.schema.services.bound)

def Collects (bytes : Slice Std.U8) (service : Str) (tags : descriptor.extensions.AuthzExtensions) (lite : Bool) :
    Ans (Selection × Vec Member) → Prop :=
  Then (Selects bytes service tags lite) fun p =>
    Then (Members p) fun ms => Ok (p, ms)

#print axioms members_give
end AuthzProof.SchemaRules
