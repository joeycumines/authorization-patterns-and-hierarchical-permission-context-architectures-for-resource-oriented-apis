module
public import AuthzProof.Pattern

/-! Verified observations and advisory hints share the same validation.
    A spelling can occur only once, the service root cannot be an alias
    spelling, and each resolved target must be a resource in this catalog. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Alias
open Hierarchy
open scoped Classical

theorem valid_canonical_iff (catalog : descriptor.Catalog) (n : name.Name) :
    ∃ b, alias.valid_canonical catalog n = .ok b ∧
      (b = true ↔ n.segments.val = [] ∨ IsResource catalog n) := by
  by_cases root : n.segments.val = []
  · exact ⟨true, by simp [alias.valid_canonical, nameIsRoot, root], by simp [root]⟩
  · obtain ⟨b, run, meaning⟩ := catalog_is_resource catalog n
    exact ⟨b, by simp [alias.valid_canonical, nameIsRoot, root, run], by simp [root, meaning]⟩

def Spelling : alias.Alias → name.Name
  | .Resolved supplied _ _ | .Missing supplied => supplied

def ValidAlias (catalog : descriptor.Catalog) (a : alias.Alias) : Prop :=
  (Spelling a).segments.val ≠ [] ∧
    match a with
    | .Resolved _ target _ => IsResource catalog target
    | .Missing _ => True

/-- Duplicate spellings are compared by their original path bytes. -/
def Earlier (entries : List alias.Alias) (i : Nat) (a : alias.Alias) : Prop :=
  ∃ j < i, ∃ prev, entries[j]? = some prev ∧ (Spelling prev).path = (Spelling a).path

def ValidForCatalog (catalog : descriptor.Catalog) (entries : List alias.Alias) : Prop :=
  ∀ i a, entries[i]? = some a → ValidAlias catalog a ∧ ¬ Earlier entries i a

def HintSpelling : alias.AliasHint → name.Name
  | .Resolved supplied _ | .InPlace supplied | .Unknown supplied => supplied

def ValidHint (catalog : descriptor.Catalog) (hint : alias.AliasHint) : Prop :=
  (HintSpelling hint).segments.val ≠ [] ∧
    match hint with
    | .Resolved _ target => IsResource catalog target
    | .InPlace _ | .Unknown _ => True

def ValidHints (catalog : descriptor.Catalog) (hints : List alias.AliasHint) : Prop :=
  ∀ (i : Nat) hint, hints[i]? = some hint → ValidHint catalog hint ∧
    ¬ ∃ j < i, ∃ prev, hints[j]? = some prev ∧ (HintSpelling prev).path = (HintSpelling hint).path

private theorem scan (stop : Nat) (safe : stop < UScalarTy.Usize.size)
    (body : Std.Usize → Result (ControlFlow Std.Usize Bool)) (good : Nat → Prop)
    (accepted : Bool)
    (finish : ∀ i : Std.Usize, i.val = stop → body i = .ok (.done accepted))
    (advance : ∀ (i : Std.Usize) (hi : i.val < stop),
      body i = .ok (if good i.val
        then .cont ⟨i.val + 1, Nat.lt_of_le_of_lt hi safe⟩ else .done (!accepted)))
    (start : Std.Usize) (lo : start.val ≤ stop) :
    ∃ n b, n ≤ stop - start.val + 1 ∧ Runs body start n (.ok b) ∧
      (b = accepted ↔ ∀ j, start.val ≤ j → j < stop → good j) := by
  by_cases last : start.val = stop
  · exact ⟨1, accepted, by omega, .done (finish _ last), by
      simp only [true_iff, eq_self]; intro j low high; omega⟩
  have lt : start.val < stop := by omega
  by_cases pass : good start.val
  · let next : Std.Usize := ⟨start.val + 1, Nat.lt_of_le_of_lt lt safe⟩
    have later : next.val ≤ stop := lt
    obtain ⟨n,b,bound,run,meaning⟩ := scan stop safe body good accepted finish advance next later
    change n ≤ stop - (start.val + 1) + 1 at bound
    refine ⟨n+1,b,by omega,
      .cont (by simpa [pass, next] using advance start lt) run, ?_⟩
    rw [meaning]
    exact ⟨fun h j low high => by
      by_cases same : j = start.val
      · simpa [same] using pass
      · exact h j (by change start.val + 1 ≤ j; omega) high,
      fun h j low high => h j (by change start.val + 1 ≤ j at low; omega) high⟩
  · refine ⟨1, !accepted, by omega, .done (by simpa [pass] using advance start lt), ?_⟩
    constructor
    · intro eq
      cases accepted <;> cases eq
    · intro h
      exact (pass (h _ (Nat.le_refl _) lt)).elim
termination_by stop - start.val
decreasing_by change stop - (start.val + 1) < stop - start.val; omega

theorem scan_from_zero (stop : Nat) (safe : stop < UScalarTy.Usize.size)
    (body : Std.Usize → Result (ControlFlow Std.Usize Bool)) (good : Nat → Prop)
    (accepted : Bool)
    (finish : ∀ i : Std.Usize, i.val = stop → body i = .ok (.done accepted))
    (advance : ∀ (i : Std.Usize) (hi : i.val < stop),
      body i = .ok (if good i.val
        then .cont ⟨i.val + 1, Nat.lt_of_le_of_lt hi safe⟩ else .done (!accepted))) :
    ∃ b, loop body (⟨0, by decide⟩ : Std.Usize) = .ok b ∧
      (b = accepted ↔ ∀ j, j < stop → good j) := by
  obtain ⟨n,b,bound,run,meaning⟩ :=
    scan stop safe body good accepted finish advance ⟨0,by decide⟩ (Nat.zero_le _)
  have steps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    change n ≤ UScalarTy.Usize.size - 0
    simp only [Nat.sub_zero] at bound
    omega
  exact ⟨b,run.iterate_eq steps,by simpa using meaning⟩

private abbrev Observation := name.Name × Option name.Name

private def verifiedObservation (a : alias.Alias) : Observation :=
  (Spelling a, match a with | .Resolved _ target _ => some target | .Missing _ => none)

private def advisoryObservation (hint : alias.AliasHint) : Observation :=
  (HintSpelling hint, match hint with | .Resolved _ target => some target | _ => none)

private def ReadObservations (self : alias.Aliases) (entries : Slice α) (observe : α → Observation) : Prop :=
  ∀ (i : Std.Usize) (hi : i.val < entries.val.length),
    alias.Aliases.entry self i = .ok (observe entries.val[i.val])

private theorem verified_entry (entries : Slice alias.Alias) :
    ReadObservations (.Verified entries) entries verifiedObservation := by
  intro i hi
  rw [alias.Aliases.entry, Slice.index_usize_of_lt entries i hi, bind_ok]
  cases entries.val[i.val] <;> rfl

private theorem advisory_entry (hints : Slice alias.AliasHint) :
    ReadObservations (.Advisory hints) hints advisoryObservation := by
  intro i hi
  rw [alias.Aliases.entry, Slice.index_usize_of_lt hints i hi, bind_ok]
  cases hints.val[i.val] <;> rfl

private def EarlierSpelling (entries : List α) (observe : α → Observation) (i : Nat)
    (supplied : name.Name) : Prop :=
  ∃ j < i, ∃ prev, entries[j]? = some prev ∧ (observe prev).1.path = supplied.path

private def ValidObservation (catalog : descriptor.Catalog) (observation : Observation) : Prop :=
  observation.1.segments.val ≠ [] ∧ ∀ target, observation.2 = some target → IsResource catalog target

private def ValidObservations (catalog : descriptor.Catalog) (entries : List α) (observe : α → Observation) :
    Prop :=
  ∀ i a, entries[i]? = some a →
    ValidObservation catalog (observe a) ∧ ¬ EarlierSpelling entries observe i (observe a).1

private theorem repeated_iff (self : alias.Aliases) (entries : Slice α) (observe : α → Observation)
    (read : ReadObservations self entries observe) (i : Std.Usize) (inside : i.val ≤ entries.val.length)
    (supplied : name.Name) :
    ∃ b, alias.Aliases.repeated self i supplied = .ok b ∧
      (b = true ↔ EarlierSpelling entries.val observe i.val supplied) := by
  classical
  let good (j : Nat) := ∀ prev, entries.val[j]? = some prev → (observe prev).1.path ≠ supplied.path
  have stop (j : Std.Usize) (same : j.val = i.val) :
      alias.Aliases.repeated_loop.body self i supplied j = .ok (.done false) := by
    have notLess : ¬ j < i := by change ¬ j.val < i.val; omega
    simp [alias.Aliases.repeated_loop.body, notLess]
  have next (j : Std.Usize) (lt : j.val < i.val) :
      alias.Aliases.repeated_loop.body self i supplied j =
        .ok (if good j.val then .cont ⟨j.val+1, Nat.lt_of_le_of_lt lt i.bound⟩ else .done true) := by
    have valid : j.val < entries.val.length := by omega
    have same : good j.val ↔ (observe entries.val[j.val]).1.path ≠ supplied.path := by
      simp [good, List.getElem?_eq_getElem valid]
    have lt' : j < i := lt
    have pathEq := textEquality (observe entries.val[j.val]).1.path supplied.path
    simp only [alias.Aliases.repeated_loop.body, lt', ite_true, read j valid, bind_ok,
      name.Name.Insts.CoreCmpPartialEqName.eq, pathEq]
    by_cases eq : (observe entries.val[j.val]).1.path = supplied.path
    · simp [eq,same]
    · have inc : j + (⟨1,by decide⟩ : Std.Usize) =
          Result.ok ⟨j.val+1, Nat.lt_of_le_of_lt lt i.bound⟩ := UScalar.add_eq_ok_iff.mpr rfl
      simp [eq,same,inc]
  obtain ⟨b,run,meaning⟩ :=
    scan_from_zero i.val i.bound (alias.Aliases.repeated_loop.body self i supplied) good false stop
      (fun j lt => by by_cases yes : good j.val <;> simpa [yes] using next j lt)
  refine ⟨b,run,?_⟩
  have no : (∀ j, j < i.val → good j) ↔ ¬ EarlierSpelling entries.val observe i.val supplied :=
    ⟨fun h ⟨j,lt,p,atJ,eq⟩ => h j lt p atJ eq, fun no j lt p atJ eq => no ⟨j,lt,p,atJ,eq⟩⟩
  rw [no] at meaning
  cases b
  · simp only [true_iff] at meaning
    simp [meaning]
  · simpa using meaning

private theorem validate_observations (self : alias.Aliases) (catalog : descriptor.Catalog) (entries : Slice α)
    (observe : α → Observation) (read : ReadObservations self entries observe) :
    ∃ b, alias.Aliases.valid_for_catalog_loop self catalog entries.len ⟨0,by decide⟩ = .ok b ∧
      (b = true ↔ ValidObservations catalog entries.val observe) := by
  classical
  let good (i : Nat) := ∀ a, entries.val[i]? = some a →
    ValidObservation catalog (observe a) ∧ ¬ EarlierSpelling entries.val observe i (observe a).1
  have finish (i : Std.Usize) (last : i.val = entries.val.length) :
      alias.Aliases.valid_for_catalog_loop.body self catalog entries.len i = .ok (.done true) := by
    have stop : ¬ i < entries.len := by
      change ¬ i.val < entries.len.val
      rw [Slice.len_val]; omega
    simp [alias.Aliases.valid_for_catalog_loop.body, stop]
  have advance (i : Std.Usize) (lt : i.val < entries.val.length) :
      alias.Aliases.valid_for_catalog_loop.body self catalog entries.len i =
        .ok (if good i.val then .cont ⟨i.val+1, Nat.lt_of_le_of_lt lt entries.bound⟩ else .done false) := by
    let observation := observe entries.val[i.val]
    have goodI : good i.val ↔ ValidObservation catalog observation ∧
        ¬ EarlierSpelling entries.val observe i.val observation.1 := by
      simp [good, List.getElem?_eq_getElem lt, observation]
    have lt' : i < entries.len := by change i.val < entries.len.val; simpa using lt
    simp only [alias.Aliases.valid_for_catalog_loop.body, lt', ite_true, read i lt, bind_ok,
      nameIsRoot, decide_eq_true_eq, goodI]
    by_cases root : observation.1.segments.val = []
    · change (observe entries.val[i.val]).1.segments.val = [] at root
      simp [ValidObservation, observation, root]
    obtain ⟨b, repeated, meaning⟩ := repeated_iff self entries observe read i (Nat.le_of_lt lt) observation.1
    have inc : i + (⟨1,by decide⟩ : Std.Usize) =
        Result.ok ⟨i.val+1,Nat.lt_of_le_of_lt lt entries.bound⟩ := UScalar.add_eq_ok_iff.mpr rfl
    rw [ite_eq_right root, repeated, bind_ok]
    cases b
    · have unique : ¬ EarlierSpelling entries.val observe i.val observation.1 := by simpa using meaning
      cases h : observation.2 with
      | none => simp [ValidObservation, root, unique, h, inc]
      | some target =>
        obtain ⟨ok, run, exactness⟩ := catalog_is_resource catalog target
        by_cases accepts : IsResource catalog target <;>
          simp [ValidObservation, root, unique, h, inc, run, exactness, accepts]
    · have duplicate := meaning.mp rfl
      simp [duplicate]
  obtain ⟨b,run,meaning⟩ := scan_from_zero entries.val.length entries.bound
    (alias.Aliases.valid_for_catalog_loop.body self catalog entries.len) good true finish
      (fun i lt => by by_cases yes : good i.val <;> simpa [yes] using advance i lt)
  refine ⟨b,run,meaning.trans ?_⟩
  exact ⟨fun h i a atI => h i (List.getElem?_eq_some_iff.mp atI).1 a atI,
    fun h i _ a atI => h i a atI⟩

private theorem verified_validity (catalog : descriptor.Catalog) (entries : List alias.Alias) :
    ValidObservations catalog entries verifiedObservation ↔ ValidForCatalog catalog entries := by
  have entry (a : alias.Alias) : ValidObservation catalog (verifiedObservation a) ↔ ValidAlias catalog a := by
    cases a <;> simp [ValidObservation, verifiedObservation, ValidAlias]
  constructor <;> intro all i a atI
  · exact ⟨(entry a).mp (all i a atI).1, (all i a atI).2⟩
  · exact ⟨(entry a).mpr (all i a atI).1, (all i a atI).2⟩

private theorem advisory_validity (catalog : descriptor.Catalog) (hints : List alias.AliasHint) :
    ValidObservations catalog hints advisoryObservation ↔ ValidHints catalog hints := by
  have entry (a : alias.AliasHint) : ValidObservation catalog (advisoryObservation a) ↔ ValidHint catalog a := by
    cases a <;> simp [ValidObservation, advisoryObservation, ValidHint]
  constructor <;> intro all i a atI
  · exact ⟨(entry a).mp (all i a atI).1, (all i a atI).2⟩
  · exact ⟨(entry a).mpr (all i a atI).1, (all i a atI).2⟩

theorem valid_for_catalog_iff (catalog : descriptor.Catalog) (aliases : Slice alias.Alias) :
    ∃ b, alias.Aliases.valid_for_catalog (.Verified aliases) catalog = .ok b ∧
      (b = true ↔ ValidForCatalog catalog aliases.val) := by
  obtain ⟨b, run, exactness⟩ :=
    validate_observations (.Verified aliases) catalog aliases verifiedObservation (verified_entry aliases)
  exact ⟨b, run, exactness.trans (verified_validity catalog aliases.val)⟩

theorem accepts_catalog_iff (catalog : descriptor.Catalog) (aliases : Slice alias.Alias) :
    alias.Aliases.valid_for_catalog (.Verified aliases) catalog = .ok true ↔
      ValidForCatalog catalog aliases.val := by
  obtain ⟨b,call,meaning⟩ := valid_for_catalog_iff catalog aliases
  rw [call,Result.ok.injEq]
  exact meaning

theorem hints_iff (catalog : descriptor.Catalog) (hints : Slice alias.AliasHint) :
    ∃ b, alias.Aliases.valid_for_catalog (.Advisory hints) catalog = .ok b ∧
      (b = true ↔ ValidHints catalog hints.val) := by
  obtain ⟨b, run, exactness⟩ :=
    validate_observations (.Advisory hints) catalog hints advisoryObservation (advisory_entry hints)
  exact ⟨b, run, exactness.trans (advisory_validity catalog hints.val)⟩

theorem accepts_hints_iff (catalog : descriptor.Catalog) (hints : Slice alias.AliasHint) :
    alias.Aliases.valid_for_catalog (.Advisory hints) catalog = .ok true ↔ ValidHints catalog hints.val := by
  obtain ⟨b,call,meaning⟩ := hints_iff catalog hints
  rw [call,Result.ok.injEq]
  exact meaning

#print axioms valid_for_catalog_iff
#print axioms hints_iff

section Closed
open alloc.vec

private def root : name.Name := ⟨Str.ofBytes [],Vec.new _⟩
private def collectionLabel : Str := Str.ofBytes [97]
private def collection : name.Name := ⟨collectionLabel,⟨[collectionLabel],by decide⟩⟩
private def target : name.Name :=
  ⟨Str.ofBytes [97,47,49],⟨[collectionLabel,Str.ofBytes [49]],by decide⟩⟩
private def supplied : name.Name :=
  ⟨Str.ofBytes [97,47,120],⟨[collectionLabel,Str.ofBytes [120]],by decide⟩⟩

private def catalog : descriptor.Catalog :=
  let empty := Str.ofBytes []
  let pattern : domain.Pattern := ⟨⟨[.Literal collectionLabel,.Id (Str.ofBytes [105,100])],by decide⟩⟩
  let resource : descriptor.Resource :=
    ⟨empty,empty,empty,empty,empty,empty,⟨[pattern],by decide⟩⟩
  ⟨empty,none,⟨[resource],by decide⟩,Vec.new _,Vec.new _,
    ⟨empty,⟨⟨1,by decide⟩,⟨2,by decide⟩,none⟩,false,
      Vec.new _,Vec.new _,Vec.new _,Vec.new _,Vec.new _,⟨Vec.new _,Vec.new _⟩,⟨Vec.new _,Vec.new _⟩,⟨Vec.new _,Vec.new _⟩,
      ⟨Vec.new _,Vec.new _,Vec.new _,Vec.new _,Vec.new _,Vec.new _,Vec.new _⟩⟩⟩

private theorem verified_distinct :
    alias.Aliases.valid_for_catalog
      (.Verified ⟨[.Missing supplied,.Resolved target target .Readable],by decide⟩) catalog = .ok true := rfl

private theorem verified_duplicate_refused :
    alias.Aliases.valid_for_catalog
      (.Verified ⟨[.Missing supplied,.Resolved supplied target .Hidden],by decide⟩) catalog = .ok false := rfl

private theorem resolved_hint_accepted :
    alias.Aliases.valid_for_catalog (.Advisory ⟨[.Resolved supplied target],by decide⟩) catalog = .ok true := rfl

private theorem in_place_hint_accepted :
    alias.Aliases.valid_for_catalog (.Advisory ⟨[.InPlace supplied],by decide⟩) catalog = .ok true := rfl

private theorem conflicting_hints_refused :
    alias.Aliases.valid_for_catalog
      (.Advisory ⟨[.InPlace supplied,.Resolved supplied target],by decide⟩) catalog = .ok false := rfl

private theorem root_hint_spelling_refused :
    alias.Aliases.valid_for_catalog (.Advisory ⟨[.Unknown root],by decide⟩) catalog = .ok false := rfl

private theorem root_hint_target_refused :
    alias.Aliases.valid_for_catalog (.Advisory ⟨[.Resolved supplied root],by decide⟩) catalog = .ok false := rfl

private theorem collection_hint_target_refused :
    alias.Aliases.valid_for_catalog (.Advisory ⟨[.Resolved supplied collection],by decide⟩) catalog = .ok false := rfl

#reduce alias.Aliases.valid_for_catalog (.Advisory ⟨[.Resolved supplied root],by decide⟩) catalog
#reduce alias.Aliases.valid_for_catalog
  (.Advisory ⟨[.InPlace supplied,.Resolved supplied target],by decide⟩) catalog

end Closed
end AuthzProof.Alias
