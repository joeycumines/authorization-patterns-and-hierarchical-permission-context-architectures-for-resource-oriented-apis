module
public import AuthzProof.WritersMatched
public import AuthzProof.KeyPatterns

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
    split <;> simp <;> omega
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

/-- Read from a `google.api.resource` option. -/
def Optioned (r : Resource) : Prop := ∃ message v, ResourceDecl message v false (.Ok r)

/-- The resources that a catalog can name: each was read from an option, no two share a type, and the service's own are among them. -/
structure Gathered (own v : List Resource) : Prop where
  read : ∀ r ∈ v, Optioned r
  once : ∀ a ∈ v, ∀ b ∈ v, a.resource_type = b.resource_type → a = b
  mine : ∀ r ∈ own, r ∈ v

theorem Gathered.more {own v : List Resource} {r} (h : Gathered own v) (here : Optioned r) (fresh : ∀ q ∈ v, q.resource_type ≠ r.resource_type) :
    Gathered own (v ++ [r]) := by
  refine ⟨fun q m => ?_, fun a ma b mb same => ?_, fun q m => List.mem_append_left _ (h.mine q m)⟩
  · rcases List.mem_append.mp m with m | m
    · exact h.read q m
    · cases List.mem_singleton.mp m; exact here
  · rcases List.mem_append.mp ma with ma | ma <;> rcases List.mem_append.mp mb with mb | mb
    · exact h.once a ma b mb same
    · cases List.mem_singleton.mp mb; exact (fresh a ma same).elim
    · cases List.mem_singleton.mp ma; exact (fresh b mb same.symm).elim
    · cases List.mem_singleton.mp ma; cases List.mem_singleton.mp mb; rfl

private theorem distinct {r : Resource} {rs} (h : DistinctFrom r rs (.Ok ())) : ∀ q ∈ rs, q.resource_type ≠ r.resource_type := fun q m same => by
  obtain ⟨_, all⟩ := kept_on (R := fun _ _ => True) (fun _ => trivial) (fun _ _ => trivial) (fun _ => trivial) h
  obtain ⟨_, _, step, _⟩ := all q m
  rcases step with ⟨_, bad⟩ | ⟨no, _⟩
  · cases bad
  · exact no same.symm

private theorem own_once {ms own} (h : Combined ms (.Ok own)) : ∀ a ∈ own.val, ∀ b ∈ own.val, a.resource_type = b.resource_type → a = b := by
  let Once (v : Vec Resource) : Prop := ∀ a ∈ v.val, ∀ b ∈ v.val, a.resource_type = b.resource_type → a = b
  obtain ⟨_, good, same⟩ := Goes.through h (fun st => Once st.1) (by simp [Once]) fun m _ v w good step => by
    rcases step with ⟨_, same⟩ | ⟨_, _, _, h⟩
    · cases same; exact good
    obtain ⟨_, insert, same⟩ := Then.ok h
    cases same
    obtain ⟨_, good, same⟩ := Goes.through insert Once good fun r _ v w good turn => by
      obtain ⟨_, apart, _, eq, e⟩ := Then.ok turn
      cases e
      intro a ma b mb same
      rw [eq] at ma mb
      rcases List.mem_append.mp ma with ma | ma <;> rcases List.mem_append.mp mb with mb | mb
      · exact good a ma b mb same
      · cases List.mem_singleton.mp mb; exact (distinct apart a ma same).elim
      · cases List.mem_singleton.mp ma; exact (distinct apart b mb same.symm).elim
      · cases List.mem_singleton.mp ma; cases List.mem_singleton.mp mb; rfl
    cases same; exact good
  cases same; exact good

private theorem offered {own message} {v : Vec Resource} {r w} (h : Gathered own v.val) (offer : Offer message v r (.Ok w)) : Gathered own w.val := by
  obtain ⟨answer, read, offer⟩ := offer
  cases answer with
  | Err _ => cases offer; exact h
  | Ok q =>
    rcases offer with ⟨_, same⟩ | ⟨fresh, _, eq, same⟩
    · cases same; exact h
    · cases same; rw [eq]
      exact h.more ⟨message, r, read⟩ fun x mx same => fresh ⟨x, mx, same⟩

theorem available_gathered {s} {own : Vec Resource} {available} (start : Gathered own.val own.val) (h : AvailableResources s own (.Ok available)) :
    Gathered own.val available.val := by
  obtain ⟨_, messages, files⟩ := Then.ok h
  obtain ⟨_, mid, same⟩ := Goes.through messages (fun v => Gathered own.val v.val) start fun m _ v w good step => by
    obtain ⟨f, _, step⟩ := step
    obtain ⟨option, _, step⟩ := Then.ok step
    cases option with
    | none => cases step; exact good
    | some _ => exact offered good step
  cases same
  obtain ⟨_, last, same⟩ := Goes.through files (fun v => Gathered own.val v.val) mid fun f _ v w good step => by
    obtain ⟨_, _, step⟩ := Then.ok step
    obtain ⟨_, last, same⟩ := Goes.through step (fun v => Gathered own.val v.val) good fun _ _ _ _ good step => offered good step
    cases same; exact last
  cases same; exact last

/-- What a catalog refers to is among what it can name. -/
private theorem referred {available reserved} {own : Vec Resource} {names : List Str} {out} (mine : ∀ r ∈ own.val, r ∈ available.val)
    (h : Goes (Reference available reserved) Ok own names (.Ok out)) : ∀ r ∈ out.val, r ∈ available.val := by
  obtain ⟨_, good, same⟩ := Goes.through h (fun v => ∀ r ∈ v.val, r ∈ available.val) mine fun id _ v w good step => by
    rcases step with ⟨_, e⟩ | ⟨_, _ | r, found, step⟩
    · cases e; exact good
    · cases step
    rcases step with ⟨_, e⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, step⟩⟩
    · cases e; exact good
    · cases bad
    · obtain ⟨_, _, _, eq, e⟩ := Then.ok step
      cases e
      intro q m
      rw [eq] at m
      rcases List.mem_append.mp m with m | m
      · exact good q m
      · cases List.mem_singleton.mp m
        exact Scan.First.mem (P := fun r : Resource => r.resource_type = id) found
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
theorem type_unreserved {r : Resource} (h : Optioned r) (api : Str) : ¬ RpcPath api pb%"service" r.resource_type := by
  obtain ⟨_, _, h⟩ := h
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
  obtain ⟨⟨p, own, available, methods⟩, interpret, final⟩ := Then.ok h
  obtain ⟨⟨_, ms, _, _⟩, guarded, interpret⟩ := Then.ok interpret
  obtain ⟨_, _, eq⟩ := Then.ok interpret
  cases eq
  obtain ⟨_, loc, members, combined, supplied⟩ := unpack_guarded guarded
  have declared := roster_declared (member_sources loc members) combined
  have start : Gathered own.val own.val := ⟨fun r m => by
    obtain ⟨_, m, _, v, _, _, _, _, read⟩ := declared r m; exact ⟨m.name, v, read⟩, own_once combined, fun _ m => m⟩
  have all := available_gathered start supplied
  obtain ⟨keys, _, final⟩ := Then.ok final
  obtain ⟨_, ⟨valid, _⟩ | ⟨_, bad⟩, final⟩ := Then.ok final
  case inr => cases bad
  obtain ⟨resources, refs, final⟩ := Then.ok final
  obtain ⟨_, _, final⟩ := Then.ok final
  obtain ⟨_, ⟨_, _⟩ | ⟨_, bad⟩, eq⟩ := Then.ok final
  case inr => cases bad
  cases eq
  have ready : Ready p.schema := facts.schema.linked
  have sizes := available_sizes ready (combined_sizes (member_sources loc members) combined) supplied
  intro m mm f at_
  obtain ⟨r, first, k, key, binds⟩ := valid m mm f at_
  have mr : r ∈ available.val := Scan.First.mem (P := fun r : Resource => r.resource_type = f.resource_type) first
  have type : r.resource_type = f.resource_type := first.1
  obtain ⟨names, named, reserved, own_, known⟩ := Then.ok refs
  have inside := referred all.mine known
  have here : r ∈ resources.val := by
    rcases referenced_known known (filter_mentioned named mm at_) with yes | ⟨q, mq, same⟩
    · unfold ReservedType at own_
      split at own_
      · rw [own_] at yes; cases yes
      · obtain ⟨_, path, e⟩ := own_
        rw [e] at yes; cases yes
        rw [← type] at path
        exact (type_unreserved (all.read r mr) _ path).elim
    · rw [all.once r mr q (inside q mq) (type.trans same.symm)]; exact mq
  have mk : k ∈ keys.val := Scan.First.mem (P := FilterKey f) key
  refine ⟨k, mk, key.1, r, here, type, fun q mq same => all.once q (inside q mq) r mr (same.trans type.symm), fun n ⟨p, mp, reach, len⟩ => ?_⟩
  obtain ⟨q, mq, over⟩ := binds p mp
  exact ⟨q, mq, overlap_binds ((sizes r mr).2.2.2.2.1.2 p mp) (facts.regular k mk q mq) over ⟨reach, len⟩⟩

#print axioms catalog_filters
end AuthzProof.SchemaRules
