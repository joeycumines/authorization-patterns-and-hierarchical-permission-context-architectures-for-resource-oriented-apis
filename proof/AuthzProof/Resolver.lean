module
public import AuthzProof.Pin
public import AuthzProof.KeyIdentity

/-!
§3.3. Stored assignments and grants supplied with the authenticated caller
form one ordered roster. A dynamic grant never reuses an earlier origin,
even when all the earlier grant's keys were removed by attenuation.
-/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.Expansion AuthzProof.Proposition
namespace AuthzProof.Resolver

theorem append {p at_ c cred a b xs ys} (left : Compilation p at_ c cred a xs)
    (right : Compilation p at_ c cred b ys) : Compilation p at_ c cred (a ++ b) (xs ++ ys) := by
  induction left with
  | nil => exact right
  | cons expansion _ ih => exact .cons expansion ih

inductive Numbered : Nat → List policy.Grant → List Source → Prop
  | nil : Numbered i [] []
  | cons {origin : Std.Usize} (number : origin.val = i)
      (tail : Numbered (i + 1) gs sources) :
      Numbered i (g :: gs) ((origin, g) :: sources)

theorem Numbered.unique {i gs xs ys} (left : Numbered i gs xs) (right : Numbered i gs ys) :
    xs = ys := by
  induction left generalizing ys with
  | nil => cases right; rfl
  | cons num _ ih =>
    cases right with
    | cons index tail => rw [UScalar.val_inj (num.trans index.symm), ih tail]

theorem Numbered.indices {i gs xs} (h : Numbered i gs xs) :
    xs.map (fun x => x.1.val) = List.range' i gs.length := by
  induction h with
  | nil => rfl
  | cons num _ ih => simp [List.range', num, ih]

theorem stored_indices {p principal i assignments sources}
    (h : Assignments.Roster p principal i assignments sources) :
    sources.map (fun x => x.1.val) = List.range' i sources.length := by
  induction h with
  | nil => rfl
  | skipBinding _ _ ih => exact ih
  | includeBinding num _ _ ih => simp [List.range', num, ih]

def Origins (p : policy.document.Policy) (caller : server.Caller) (sources : List Source) : Prop :=
  ∃ stored provided,
    Assignments.Roster p caller.principal 0 p.bindings.val stored ∧
    Numbered stored.length (Storage.supplied caller).val provided ∧ sources = stored ++ provided

theorem Origins.unique {p caller a b} (h : Origins p caller a) (k : Origins p caller b) :
    a = b := by
  obtain ⟨_, _, s, d, rfl⟩ := h
  obtain ⟨_, _, s', d', rfl⟩ := k
  cases s.unique s'
  cases d.unique d'
  rfl

theorem Origins.distinct {p caller sources} (h : Origins p caller sources) :
    (sources.map (fun x => x.1.val)).Nodup := by
  obtain ⟨stored, _, roster, provided, rfl⟩ := h
  rw [List.map_append, stored_indices roster, provided.indices]
  have seq := List.range'_append_1 (s := 0) (m := stored.length) (n := (Storage.supplied caller).val.length)
  rw [Nat.zero_add] at seq
  rw [seq]
  exact List.nodup_range'

/-- Privacy changes the disclosure of rule keys, not their applicability.
    Compare with the expansion before it is marked for its subject. -/
def unmarked (r : policy.Rule) := {r with hidden := false}

private theorem restore {p at_ g cred keys id r} (h : Expanded p at_ g cred keys id r) (marks) :
    unmarked {r with hidden := marks} = r := by
  have empty : false = r.hidden := h.1.2.2.2.2.1.symm
  unfold unmarked
  rw [empty]

theorem decide_marked (rs : List policy.Rule) (key : Str) (target : name.Name)
    (f : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) :
    Decision.Allows rs key target f errors subject revision ↔
      Decision.Allows (rs.map unmarked) key target f errors subject revision := by
  have grants (r) : Decision.Grants key target f subject revision (unmarked r) ↔
      Decision.Grants key target f subject revision r := Iff.rfl
  have blocks (r) : Decision.Blocks key target f errors subject revision (unmarked r) ↔
      Decision.Blocks key target f errors subject revision r := Iff.rfl
  simp only [Decision.Allows,List.forall_mem_map,blocks]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨r,mem,h⟩
    exact ⟨_,List.mem_map_of_mem mem,(grants r).mpr h⟩
  rintro ⟨_,mem,h⟩
  obtain ⟨r,original,rfl⟩ := List.mem_map.mp mem
  exact ⟨r,original,(grants r).mp h⟩

open Gives Grants

private theorem stored {p at_ c who cred xs v w}
    (h : Goes (StoredStep p at_ c who cred) Accept v xs (.Ok w)) :
    ∃ sources more, Assignments.Roster p who v.val.length xs sources ∧
      Compilation p at_ c cred sources more ∧ w.val.map unmarked = v.val.map unmarked ++ more := by
  induction xs generalizing v with
  | nil =>
    cases h with
    | nil eq => cases eq;exact ⟨[],[],.nil,.nil,by simp⟩
  | cons a xs ih =>
    cases h with
    | on step rest =>
      obtain ⟨sources,more,roster,compiled,eq⟩ := ih rest
      rcases step with ⟨member,yes⟩ | ⟨miss,no⟩
      · obtain ⟨rule,exp,hidden,_,out,update,same⟩ := SchemaRules.Then.ok yes
        cases same
        rw [update,List.length_append,List.length_singleton] at roster
        refine ⟨_,_,.includeBinding (origin := v.len) (by simp) member roster,.cons exp compiled,?_⟩
        simp [eq,update,restore exp]
      cases no
      exact ⟨_,_,.skipBinding miss roster,compiled,eq⟩

private theorem provided {p at_ c who cred direct xs v w}
    (h : Session p at_ c who cred direct v xs (.Ok w)) :
    ∃ sources more, Numbered v.2.val.length xs sources ∧ Compilation p at_ c cred sources more ∧
      w.2.val.map unmarked = v.2.val.map unmarked ++ more := by
  induction xs generalizing v with
  | nil =>
    cases h with
    | nil eq => cases eq;exact ⟨[],[],.nil,.nil,by simp⟩
  | cons g xs ih =>
    cases h with
    | on step rest =>
      obtain ⟨sources,more,numbered,compiled,eq⟩ := ih rest
      rw [(grows step).1] at numbered
      obtain ⟨_,_,go⟩ := checkpoint_ok step
      obtain ⟨r,exp,_,_,_,_,gate⟩ := expands_ok go
      refine ⟨_,_,.cons (origin := v.2.len) (by simp) numbered,.cons exp compiled,?_⟩
      simp [eq,(established gate).2,restore exp]

theorem compilation {s caller rs notes} (h : Resolution s caller (.Ok rs,notes)) :
    ∃ sources, Origins (SelectedPolicy s caller) caller sources ∧
      Compilation (SelectedPolicy s caller) (Sites s caller) s.store.catalog caller.credential sources
        (rs.val.map unmarked) := by
  obtain ⟨⟨_,_⟩ | _,read,same⟩ := h
  case Err => cases same
  cases same
  obtain ⟨_, prior, assigned, dynamic⟩ := read.ok
  rw [selected_ceilings] at assigned dynamic
  obtain ⟨xs,front,roster,first,one⟩ := stored assigned
  obtain ⟨ys,back,numbered,last,two⟩ := provided dynamic
  have line : prior.val.map unmarked = front := one
  have count : prior.val.length = xs.length := by
    rw [← List.length_map (f := unmarked),line,Assignments.Compilation_length first]
  change Numbered prior.val.length _ _ at numbered
  rw [count] at numbered
  refine ⟨xs ++ ys,⟨xs,ys,roster,numbered,rfl⟩,?_⟩
  change rs.val.map unmarked = prior.val.map unmarked ++ back at two
  rw [two,line]
  exact append first last

/-- Proposition 3.1 for every successful public pin. No catalog
    uniqueness, compiled roster or origin numbering is assumed. -/
theorem expanded_decision {s caller revision pin}
    (serving : Publication.Serving s) (checked : Pinned s caller revision (.Ok pin)) :
    ∃ sources, Origins (SelectedPolicy s caller) caller sources ∧
      (sources.map fun x => x.1.val).Nodup ∧
      ∀ k ∈ s.store.catalog.keys.val, ∀ t, Canonical t → (∃ p ∈ k.patterns.val, Hierarchy.Binds p t) →
        ∀ f, policy.decide pin.authority.rules k.permission.key t f s.errors
          pin.authority.subject pin.authority.revision = .ok .Allow ↔
          Proposition.Direct (SelectedPolicy s caller) (Sites s caller) caller.credential k t f s.errors
            caller.subject_context revision sources := by
  obtain ⟨_,_,rev,sub,_,_,read⟩ := pinned_fields checked
  obtain ⟨sources,order,compiled⟩ := compilation read
  refine ⟨sources,order,order.distinct,?_⟩
  intro k mem t canonical binds f
  have nonempty : Hierarchy.NonemptySegments t := by
    intro part member
    rcases canonical with ⟨root, _⟩ | ⟨_, spelled⟩
    · simp [root] at member
    · exact (spelled.2.2.2.2.1 part member).1
  rw [rev,sub,Decision.allow_iff,decide_marked]
  exact projection (SchemaRules.one_meaning serving.store.catalog mem) binds nonempty compiled f _ _ _

#print axioms compilation
#print axioms expanded_decision
end AuthzProof.Resolver
