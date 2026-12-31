module
public import AuthzProof.WritersMatched
public import AuthzProof.KeyPatterns
public import Mathlib.Data.List.Nodup

/-! §4.2. **The permission that an item filter names can be decided for every item.** Registration compares patterns: each pattern of
    the items' type has to overlap one of the permission's own. Collections and IDs take turns in every pattern, so two patterns that
    overlap match the same names, and no item falls outside the permission. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives Binder

/-- Regular patterns that overlap match the same names. -/
theorem overlap_binds {p q : domain.Pattern} {n} (rp : Regular p) (rq : Regular q) (over : Hierarchy.Overlaps q p) (h : Hierarchy.Binds p n) :
    Hierarchy.Binds q n := by
  obtain ⟨⟨_, short, ⟨_, fits⟩, cost⟩, len⟩ := h
  have same : n.segments.val.length = q.atoms.val.length := len.trans over.1.symm
  have done (atoms : List domain.Atom) : Hierarchy.CompletionCost atoms atoms.length = 0 := by
    unfold Hierarchy.CompletionCost
    rw [List.drop_length]
    split <;> simp; omega
  refine ⟨⟨rq.short, short, ⟨Nat.le_of_eq same, fun i hs hq v e => ?_⟩, ?_⟩, same⟩
  · have hp : i < p.atoms.val.length := over.1 ▸ hq
    have a := rp.turns i _ (List.getElem?_eq_getElem hp)
    have b := rq.turns i _ (List.getElem?_eq_getElem hq)
    split at a <;> rename_i even
    · obtain ⟨w, e'⟩ := a
      rw [over.2 i hq hp v w e e']; exact fits i hs hp w e'
    · rw [ite_eq_right even] at b
      obtain ⟨w, e'⟩ := b
      rw [e] at e'; cases e'
  · rw [same, done]; rwa [len, done] at cost

/-- The type that a `google.api.resource` option gives. -/
def Optioned (type : Str) : Prop := ∃ message v r, ResourceDecl message v false (.Ok r) ∧ r.resource_type = type

/-- The first resource of a type. A later definition of the type can add its plural to it and nothing else. -/
def Known (rs : List Resource) (r : Resource) : Prop :=
  ∃ q, Scan.First (OfType r.resource_type) rs q ∧ q.patterns = r.patterns

/-- The types that a catalog can name: each comes from an option, and the first of each of the service's own is its own. -/
structure CanName (own : List Resource) (known : KnownTypes) : Prop where
  read : ∀ r ∈ known.resources.val, Optioned r.resource_type
  mine : ∀ r ∈ own, Known known.resources.val r

private theorem first_append {α : Type} {P : α → Prop} {xs ys : List α} {x} (h : Scan.First P xs x) : Scan.First P (xs ++ ys) x := by
  obtain ⟨here, before, after, eq, no⟩ := h
  exact ⟨here, before, after ++ ys, by simp [eq], no⟩

private theorem first_map {α : Type} {P : α → Prop} {f : α → α} (same : ∀ x, P (f x) ↔ P x) {xs : List α} {x} (h : Scan.First P xs x) :
    Scan.First P (xs.map f) (f x) := by
  obtain ⟨here, before, after, eq, no⟩ := h
  refine ⟨(same x).mpr here, before.map f, after.map f, by simp [eq], fun y my => ?_⟩
  obtain ⟨z, mz, rfl⟩ := List.mem_map.mp my
  exact mt (same z).mp (no z mz)

open Classical in
private theorem DefinedAs.known {a r w} (h : DefinedAs a r w) {q} (k : Known a.resources.val q) : Known w.resources.val q := by
  obtain ⟨x, first, shape⟩ := k
  obtain ⟨_ | f, _, h⟩ := h
  · exact ⟨x, by rw [h.2.2]; exact first_append first, shape⟩
  have moved := first_map (f := fun y => if NamesPlural a f r ∧ OfType r.resource_type y then {y with plural := r.plural} else y)
    (fun y => by split <;> rfl) first
  refine ⟨_, by rw [h.resources]; exact first_append moved, ?_⟩
  split <;> exact shape

private theorem distinct_known {rs : Vec Resource} (apart : TypesApart rs) {r} (m : r ∈ rs.val) : Known rs.val r := by
  obtain ⟨before, after, eq⟩ := List.append_of_mem m
  refine ⟨r, ⟨rfl, before, after, eq, fun x mx same => ?_⟩, rfl⟩
  rw [TypesApart, eq, NameTables.spellings, List.map_append, List.nodup_append] at apart
  exact apart.2.2 _ (List.mem_map_of_mem mx) _ (List.mem_map_of_mem List.mem_cons_self) (congrArg (·.bytes.val) same)

theorem available_listed {s} {own : Vec Resource} {known : KnownTypes} (linked : Ready s) (start : CanName own.val (OwnTypes own))
    (h : Gathers s own (.Ok known)) : CanName own.val known :=
  h.keeps (CanName own.val) start linked fun message option a w _ prior step => by
    refine ⟨step.all (fun _ _ q _ => q) (fun _ _ q _ => q) prior.read fun r read => ⟨message, option, r, read, rfl⟩, fun q m => ?_⟩
    obtain ⟨answer, _, step⟩ := step
    cases answer with
    | Err _ =>
      obtain ⟨_ | _, _, step⟩ := step
      · obtain ⟨_, disputed, same⟩ := step
        cases same
        rw [disputed.resources]; exact prior.mine q m
      · cases step; exact prior.mine q m
    | Ok r =>
      obtain ⟨_, defined, same⟩ := step
      cases same
      exact defined.known (prior.mine q m)

/-- What a catalog refers to is what it can name first of that type. -/
private theorem referred {known : KnownTypes} {reserved} {own : Vec Resource} {names : List Str} {out}
    (mine : ∀ r ∈ own.val, Known known.resources.val r) (h : Goes (Reference known reserved) Ok own names (.Ok out)) :
    ∀ r ∈ out.val, Known known.resources.val r := by
  obtain ⟨_, good, same⟩ := Goes.through h (fun v => ∀ r ∈ v.val, Known known.resources.val r) mine fun id _ v w good step => by
    rcases step.ok with rfl | ⟨r, first, _, step⟩
    · exact good
    obtain ⟨_, _, _, eq, e⟩ := step.ok
    cases e
    intro q m
    rw [eq] at m
    rcases List.mem_append.mp m with m | m
    · exact good q m
    · cases List.mem_singleton.mp m
      have type : r.resource_type = id := first.1
      exact ⟨r, by rw [type]; exact first, rfl⟩
  cases same; exact good

theorem filter_mentioned {ms : MethodList} {names} (h : ReferenceNames ms (.Ok names)) {m} (mm : m ∈ ms.val) {f} (at_ : m.item_filter = some f) :
    f.resource_type ∈ names.val := by
  let R := fun (v w : Vec Str) => ∀ y ∈ v.val, y ∈ w.val
  have refl (v) : R v v := fun _ => id
  have trans {a b c} (h : R a b) (g : R b c) : R a c := fun y m => g y (h y m)
  have one {v m w} (h : Mentions v m (.Ok w)) : R v w ∧ ∀ f, m.item_filter = some f → f.resource_type ∈ w.val := by
    obtain ⟨x, needs, h⟩ := Then.ok h
    obtain ⟨y, filter, last⟩ := Then.ok h
    have first := (kept_on (R := R) refl trans (fun h => (inserted h).2) needs).1
    have third : R y w := by
      unfold AddressType at last
      cases e : m.address <;> rw [e] at last
      · cases last; exact refl _
      · exact (inserted last).2
    unfold FilterType at filter
    cases e : m.item_filter <;> rw [e] at filter
    · cases filter; exact ⟨trans first third, nofun⟩
    · have new := inserted filter
      exact ⟨trans (trans first new.2) third, fun f same => by cases same; exact third _ new.1⟩
  obtain ⟨_, all⟩ := kept_on (R := R) refl trans (fun h => (one h).1) h
  obtain ⟨_, _, step, on⟩ := all m mm
  exact on _ ((one step).2 f at_)

/-- What follows the last separator is settled by the text. -/
private theorem last_part {α : Type} {sep : α} {a b x y : List α} (hx : sep ∉ x) (hy : sep ∉ y) (h : a ++ sep :: x = b ++ sep :: y) : x = y := by
  rcases List.append_eq_append_iff.mp h with ⟨m, _, e⟩ | ⟨m, _, e⟩ <;> cases m with
  | nil => simp at e; first | exact e | exact e.symm
  | cons c m =>
    simp only [List.cons_append, List.cons.injEq] at e
    first
      | exact (hx (e.2 ▸ List.mem_append_right _ List.mem_cons_self)).elim
      | exact (hy (e.2 ▸ List.mem_append_right _ List.mem_cons_self)).elim

/-- A resource's type is not the name that stands for the service itself. -/
theorem type_unreserved {type : Str} (h : Optioned type) (api : Str) : ¬ RpcPath api pb%"service" type := by
  obtain ⟨_, _, _, h, rfl⟩ := h
  obtain ⟨type, _, parts, split_, h⟩ := Then.ok h
  match parts, split_, h with
  | [], _, h => cases h
  | [_], _, h => cases h
  | _ :: _ :: _ :: _, _, h => cases h
  | [api', noun], split_, h =>
  rcases h with ⟨⟨_, title⟩, h⟩ | ⟨_, bad⟩
  case inr => cases bad
  obtain ⟨_, _, ⟨_, h⟩ | ⟨_, bad⟩⟩ := Then.ok h
  case inr => cases bad
  obtain ⟨_, _, h⟩ := Then.ok h
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, h⟩⟩
  · cases bad
  · cases bad
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, same⟩ := Goes.finish h
  cases same
  intro path
  change type.bytes.val = api.bytes.val ++ Slash :: (pb%"service" : Str).bytes.val at path
  have whole : type.bytes.val = api'.bytes.val ++ Slash :: noun.bytes.val := by
    have := (congrArg (List.intercalate [Slash]) split_).trans (List.intercalate_splitOn Slash)
    simpa [List.intercalate, NameFields.octets] using this.symm
  have plain : Slash ∉ noun.bytes.val := fun m => by
    cases e : noun.bytes.val with
    | nil => rw [e] at m; cases m
    | cons b rest =>
      rw [e] at m title
      rcases List.mem_cons.mp m with rfl | m
      · exact absurd title.1 (by unfold Ceiling.AsciiUpper; decide)
      · exact absurd (title.2 _ m) (by unfold Ceiling.AsciiAlnum Ceiling.AsciiUpper; decide)
  have tail := last_part plain (by decide) (whole.symm.trans path)
  rw [tail] at title
  exact absurd title.1 (by unfold Ceiling.AsciiUpper; decide)

/-- **Every item can be filtered.** The permission that a method's `item_filter` names is one of the catalog's own, read-only, on the
    items' type, and it can target every name an item can have. -/
theorem catalog_filters {bytes service tags advisory lite c} (h : CatalogMeaning MethodReaders bytes service tags advisory lite (.Ok c)) :
    ∀ m ∈ c.methods.val, ∀ f, m.item_filter = some f → ∃ k ∈ c.keys.val, FilterKey f k ∧
      ∃ r ∈ c.resources.val, r.resource_type = f.resource_type ∧ (∀ q ∈ c.resources.val, q.resource_type = f.resource_type → q = r) ∧
        ∀ n, (∃ p ∈ r.patterns.val, Hierarchy.Binds p n) → ∃ q ∈ k.patterns.val, Hierarchy.Binds q n := by
  have facts := (catalog_facts h).2.2.2
  obtain ⟨⟨p, own, known, methods⟩, interpret, final⟩ := Then.ok h
  obtain ⟨⟨_, ms, _, _⟩, guarded, interpret⟩ := Then.ok interpret
  obtain ⟨_, _, eq⟩ := Then.ok interpret
  cases eq
  obtain ⟨_, loc, members, combined, supplied⟩ := unpack_guarded guarded
  have declared := roster_declared (member_sources loc members) combined
  obtain ⟨keys, _, final⟩ := Then.ok final
  obtain ⟨_, ⟨valid, _⟩ | ⟨_, bad⟩, final⟩ := Then.ok final
  case inr => cases bad
  obtain ⟨resources, refs, final⟩ := Then.ok final
  obtain ⟨_, _, final⟩ := Then.ok final
  obtain ⟨_, ⟨_, _⟩ | ⟨_, bad⟩, eq⟩ := Then.ok final
  case inr => cases bad
  cases eq
  have linked : Ready p.schema := facts.schema.linked
  have start : CanName own.val (OwnTypes own) := ⟨fun r m => by
    obtain ⟨_, m, _, v, _, _, _, _, read⟩ := declared r m; exact ⟨m.name, v, r, read, rfl⟩, fun _ => distinct_known (combined_apart combined)⟩
  have all := available_listed linked start supplied.gathers
  have sizes := available_sizes linked (combined_sizes (member_sources loc members) combined) supplied.gathers
  intro m mm f at_
  obtain ⟨r, first, k, key, binds⟩ := valid m mm f at_
  have mr : r ∈ known.resources.val := Scan.First.mem (P := fun r : Resource => r.resource_type = f.resource_type) first
  have type : r.resource_type = f.resource_type := first.1
  obtain ⟨names, named, reserved, own_, referring⟩ := Then.ok refs
  have here : ∃ q ∈ resources.val, q.resource_type = f.resource_type := by
    rcases referenced_known referring (filter_mentioned named mm at_) with yes | here
    · unfold ReservedType at own_
      split at own_
      · rw [own_] at yes; cases yes
      · obtain ⟨_, path, e⟩ := own_
        rw [e] at yes; cases yes
        rw [← type] at path
        exact (type_unreserved (all.read r mr) _ path).elim
    · exact here
  obtain ⟨q, mq, same⟩ := here
  obtain ⟨x, front, shape⟩ := referred all.mine referring q mq
  rw [same] at front
  cases front.unique first
  have mk : k ∈ keys.val := Scan.First.mem (P := FilterKey f) key
  refine ⟨k, mk, key.1, q, mq, same, fun y my e => List.inj_on_of_nodup_map facts.types.apart my mq (congrArg (·.bytes.val) (e.trans same.symm)), fun n ⟨p, mp, reach, len⟩ => ?_⟩
  rw [← shape] at mp
  obtain ⟨q, mq, over⟩ := binds p mp
  exact ⟨q, mq, overlap_binds ((sizes _ mr).2.2.2.2.1.2 p mp) (facts.regular k mk q mq) over ⟨reach, len⟩⟩

#print axioms catalog_filters
end AuthzProof.SchemaRules
