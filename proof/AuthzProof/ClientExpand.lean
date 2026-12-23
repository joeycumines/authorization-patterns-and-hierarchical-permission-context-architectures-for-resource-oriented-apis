module
public import AuthzProof.ClientExpandParts
public import Batteries.Data.List.Basic

/-! §4.4. A client turns one context into claims, or drops it whole. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ClientExpand
open Triple Grants Hierarchy ContextProjectionGeometry

/-! ## Two claims about one target -/

/-- The path lies in the region: at or below its scope and outside its holes. -/
def Inside (r : domain.Region) (x : Path) : Prop :=
  Region.namePath r.scope <+: x ∧ ∀ h ∈ r.holes.val, ¬ Region.namePath h <+: x

/-- Some legal target of these patterns lies in both regions. -/
def Meet (patterns : List domain.Pattern) (a b : domain.Region) : Prop :=
  ∃ p ∈ patterns, ∃ x : Path, Realizes p x ∧ BoundedPath x ∧ Inside a x ∧ Inside b x

/-- What makes a region safe to test: parsed names, and few enough holes. -/
structure Neat (r : domain.Region) : Prop where
  scope : Canonical r.scope
  holes : ∀ h ∈ r.holes.val, Canonical h
  few : r.holes.val.length ≤ 4194304

theorem name_path_mono {a b : name.Name} : Covers a b ↔ Region.namePath a <+: Region.namePath b := by
  unfold Covers Region.namePath
  constructor
  · exact fun h => h.map _
  · intro h
    have inj : Function.Injective NameFields.octets := fun a b same => by
      cases a; cases b; exact congrArg Str.mk (Slice.val_inj same)
    rw [List.prefix_iff_eq_take] at h ⊢
    rw [← List.map_take, List.length_map] at h
    exact List.map_injective_iff.mpr inj h

theorem region_has_name_patterns (patterns : Slice domain.Pattern) (scope : name.Name) (holes : Vec name.Name)
    (cn : Canonical scope) (canon : ∀ h ∈ holes.val, Canonical h) (few : holes.val.length ≤ 8388608) :
    Tests (client.region_has_name_patterns patterns scope holes) (∃ p ∈ patterns.val, Region.Intersects ⟨scope, holes⟩ p) := by
  have copy : alloc.slice.Slice.to_vec name.Name.Insts.CoreCloneClone holes = .ok holes :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun n _ => nameClone n
  unfold client.region_has_name_patterns
  simp only [nameClone, copy, bind_ok]
  refine index_any patterns _ _ (fun i h => by simp only [client.region_has_name_patterns_loop.body, h, ↓reduceIte]) fun i p h _ at_ => ?_
  have big : 2 * (1 + 256 * 8388608) + 65540 < UScalarTy.Usize.size := by decide
  obtain ⟨b, run, law⟩ := Region.intersects_total ⟨scope, holes⟩ p (ProjectionClaims.canonical_ids cn p)
    (fun h m seg ms => (NameBytes.limits (canon h m)).2.2.2 _ ms) (by dsimp only; omega)
  exact ⟨b, law, by simp only [client.region_has_name_patterns_loop.body, h, ↓reduceIte, at_, bind_ok, run]⟩

theorem append_holes (more holes : Vec name.Name) (room : holes.val.length + more.val.length < UScalarTy.Usize.size) :
    ∃ out, client.regions_overlap_domain_loop0 more holes (⟨0, by decide⟩ : Std.Usize) = .ok out ∧
      out.val = holes.val ++ more.val := by
  have fits := more.bound
  refine total (loop_total (body := fun s : Vec name.Name × Std.Usize => client.regions_overlap_domain_loop0.body more s.1 s.2)
    (fun s => s.2.val ≤ more.val.length ∧ s.1.val = holes.val ++ more.val.take s.2.val) (fun s => more.val.length - s.2.val)
    (fun out => out.val = holes.val ++ more.val) ?_ (holes, ⟨0, by decide⟩) ⟨Nat.zero_le _, by simp⟩
    (by change more.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨out, i⟩ ⟨le, eq⟩
  dsimp only at le eq
  refine total_iff.mpr fun _ => ?_
  unfold client.regions_overlap_domain_loop0.body
  dsimp only
  by_cases lt : i.val < more.val.length
  · have h : i < alloc.vec.Vec.len more := by change i.val < (alloc.vec.Vec.len more).val; rwa [alloc.vec.Vec.len_val]
    have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice name.Name) more i = .ok more.val[i.val] :=
      SchemaRules.index_known (List.getElem?_eq_getElem lt)
    have size : out.val.length = holes.val.length + i.val := by rw [eq]; simp; omega
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    simp only [h, ↓reduceIte, at_, bind_ok, nameClone, alloc.vec.Vec.push_of_lt out more.val[i.val] (by omega), add]
    exact ⟨_, rfl, ⟨by dsimp only; omega, by
      dsimp only
      rw [eq, List.take_succ_eq_append_getElem lt, List.append_assoc]⟩, by dsimp only; omega⟩
  · have h : ¬ i < alloc.vec.Vec.len more := by change ¬ i.val < (alloc.vec.Vec.len more).val; rwa [alloc.vec.Vec.len_val]
    simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [eq, List.take_of_length_le (by omega)]

/-- The translation writes the same loop once per branch. -/
private theorem append_twice (more holes : Vec name.Name) (i : Std.Usize) :
    client.regions_overlap_domain_loop1 more holes i = client.regions_overlap_domain_loop0 more holes i := by
  have same : client.regions_overlap_domain_loop1.body = client.regions_overlap_domain_loop0.body := by
    funext a b c
    unfold client.regions_overlap_domain_loop1.body client.regions_overlap_domain_loop0.body
    rfl
  unfold client.regions_overlap_domain_loop1 client.regions_overlap_domain_loop0
  rw [same]

theorem overlap (patterns : Slice domain.Pattern) (a b : domain.Region) (na : Neat a) (nb : Neat b) :
    Tests (client.regions_overlap_domain patterns a b) (Meet patterns.val a b) := by
  obtain ⟨c1, r1, l1⟩ := prefixTest a.scope b.scope
  obtain ⟨c2, r2, l2⟩ := prefixTest b.scope a.scope
  have usize : 8388608 < UScalarTy.Usize.size := by decide
  have fa := na.few; have fb := nb.few
  obtain ⟨holes, grown, all⟩ := append_holes b.holes a.holes (by omega)
  have copy : alloc.vec.CloneVec.clone name.Name.Insts.CoreCloneClone a.holes = .ok a.holes :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun n _ => nameClone n
  have canon : ∀ h ∈ holes.val, Canonical h := by
    rw [all]; intro h m; exact (List.mem_append.mp m).elim (na.holes h) (nb.holes h)
  have few : holes.val.length ≤ 8388608 := by rw [all, List.length_append]; omega
  have meet : ∀ inner : name.Name, (Region.namePath a.scope <+: Region.namePath inner ∧ Region.namePath b.scope <+: Region.namePath inner) →
      (inner = a.scope ∨ inner = b.scope) → ((∃ p ∈ patterns.val, Region.Intersects ⟨inner, holes⟩ p) ↔ Meet patterns.val a b) := by
    intro inner ⟨pa, pb⟩ which
    refine exists_congr fun p => and_congr_right fun _ => exists_congr fun x => ?_
    unfold Inside
    simp -implicitDefEqProofs only [all, List.mem_append]
    constructor
    · rintro ⟨real, start, bounded, out⟩
      exact ⟨real, bounded, ⟨pa.trans start, fun h m => out h (.inl m)⟩, ⟨pb.trans start, fun h m => out h (.inr m)⟩⟩
    · rintro ⟨real, bounded, ⟨sa, ha⟩, ⟨sb, hb⟩⟩
      exact ⟨real, by rcases which with rfl | rfl <;> assumption, bounded, fun h m => m.elim (ha h) (hb h)⟩
  unfold client.regions_overlap_domain
  simp -implicitDefEqProofs only [r1, bind_ok]
  cases c1 with
  | true =>
    have below := name_path_mono.mp (l1.mp rfl)
    simp -implicitDefEqProofs only [↓reduceIte, nameClone, copy, grown, bind_ok, Vec.deref_eq]
    exact (region_has_name_patterns patterns b.scope holes nb.scope canon few).same (meet b.scope ⟨below, List.prefix_rfl⟩ (.inr rfl))
  | false =>
  simp -implicitDefEqProofs only [Bool.false_eq_true, ↓reduceIte, r2, bind_ok]
  cases c2 with
  | true =>
    have below := name_path_mono.mp (l2.mp rfl)
    simp -implicitDefEqProofs only [↓reduceIte, nameClone, copy, append_twice, grown, bind_ok, Vec.deref_eq]
    exact (region_has_name_patterns patterns a.scope holes na.scope canon few).same (meet a.scope ⟨List.prefix_rfl, below⟩ (.inl rfl))
  | false =>
    refine ⟨false, rfl, no ?_⟩
    rintro ⟨_, _, x, _, _, ⟨sa, _⟩, ⟨sb, _⟩⟩
    rcases List.prefix_or_prefix_of_prefix sa sb with h | h
    · exact Bool.noConfusion (l1.mpr (name_path_mono.mpr h))
    · exact Bool.noConfusion (l2.mpr (name_path_mono.mpr h))

/-- Both claims speak of the same key, disagree, and share a target. -/
def Clash (cat : descriptor.Catalog) (a b : client.Claim) : Prop :=
  a.key = b.key ∧ a.kind ≠ b.kind ∧ ∃ e, Entry cat b.key e ∧ Meet e.patterns.val a.region b.region

theorem region_overlaps (cat : descriptor.Catalog) (key : Str) (a b : domain.Region) (na : Neat a) (nb : Neat b) :
    Tests (client.region_overlaps cat key a b) (∃ e, Entry cat key e ∧ Meet e.patterns.val a b) := by
  obtain ⟨r, run, law⟩ := Lookup.key cat key
  unfold client.region_overlaps client.target_patterns
  simp only [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, run]
  cases r with
  | none =>
    refine (overlap _ a b na nb).same ⟨fun ⟨p, m, _⟩ => ?_, fun ⟨e, h, _⟩ => (law e h.mem h.1).elim⟩
    exact absurd m (by simp [Array.to_slice, Std.Array.empty])
  | some e =>
    refine (overlap _ a b na nb).same ⟨fun h => ⟨e, law, h⟩, fun ⟨e', h, m⟩ => ?_⟩
    exact Scan.First.unique (show Entry cat key e from law) h ▸ m

theorem duplicate_claim_conflict (cat : descriptor.Catalog) (claims : Slice client.Claim) (claim : client.Claim)
    (neat : ∀ c ∈ claims.val, Neat c.region) (own : Neat claim.region) :
    Tests (client.duplicate_claim_conflict cat claims claim (⟨0, by decide⟩ : Std.Usize)) (∃ c ∈ claims.val, Clash cat c claim) := by
  refine index_any claims _ _ (fun i h => by simp only [client.duplicate_claim_conflict_loop.body, h, ↓reduceIte]) fun i c h m at_ => ?_
  obtain ⟨b, r, l⟩ := kind_differs c.kind claim.kind
  obtain ⟨d, r', l'⟩ := region_overlaps cat claim.key c.region claim.region (neat c m) own
  simp only [client.duplicate_claim_conflict_loop.body, h, ↓reduceIte, at_, bind_ok, textEquality c.key claim.key, r, r']
  by_cases same : c.key = claim.key
  · simp only [same, decide_true, ↓reduceIte]
    cases b with
    | true => cases d with
      | true => exact ⟨true, yes ⟨same, l.mp rfl, l'.mp rfl⟩, rfl⟩
      | false => exact ⟨false, no fun k => Bool.noConfusion (l'.mpr k.2.2), rfl⟩
    | false => exact ⟨false, no fun k => Bool.noConfusion (l.mpr k.2.1), rfl⟩
  · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨false, no fun k => same k.1, rfl⟩

/-! ## Claims of one group -/

/-- Every known key of the set, in order, as a claim over one region. -/
noncomputable def Told (cat : descriptor.Catalog) (g : context.Group) (region : domain.Region) (keys : List Str) : List client.Claim :=
  open Classical in (keys.filter fun k => Known cat k).map fun k => ⟨k, g.kind, region⟩

/-- No earlier claim clashes with a later one. -/
abbrev Agree (cat : descriptor.Catalog) (claims : List client.Claim) : Prop := claims.Pairwise fun a b => ¬ Clash cat a b

theorem told_cons {cat g region k ks} : Told cat g region (k :: ks) =
    (open Classical in if Known cat k then [⟨k, g.kind, region⟩] else []) ++ Told cat g region ks := by
  unfold Told
  by_cases h : Known cat k <;> simp [h]

theorem told_length {cat g region ks} : (Told cat g region ks).length ≤ ks.length := by
  unfold Told; rw [List.length_map]; exact List.length_filter_le _ _

theorem told_region {cat g region ks c} (m : c ∈ Told cat g region ks) : c.region = region := by
  unfold Told at m
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp m
  rfl

theorem region_clone (r : domain.Region) : domain.Region.Insts.CoreCloneClone.clone r = .ok r := by
  have copy : alloc.vec.CloneVec.clone name.Name.Insts.CoreCloneClone r.holes = .ok r.holes :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun n _ => nameClone n
  simp only [domain.Region.Insts.CoreCloneClone.clone, nameClone, copy, bind_ok]

theorem expand_group_keys (cat : descriptor.Catalog) (g : context.Group) (keys : Slice Str) (region : domain.Region)
    (prior : Vec client.Claim) (own : Neat region) (neat : ∀ c ∈ prior.val, Neat c.region) (agree : Agree cat prior.val)
    (room : prior.val.length + keys.val.length < UScalarTy.Usize.size) :
    ∃ r, client.expand_group_keys cat g keys region prior (⟨0, by decide⟩ : Std.Usize) = .ok r ∧
      ((r.1 = true ∧ r.2.val = prior.val ++ Told cat g region keys.val ∧ Agree cat r.2.val) ∨
       (r.1 = false ∧ ¬ Agree cat (prior.val ++ Told cat g region keys.val))) := by
  have fits := keys.bound
  refine total (loop_total (body := fun s : Vec client.Claim × Std.Usize => client.expand_group_keys_loop.body cat g keys region s.1 s.2)
    (fun s => s.2.val ≤ keys.val.length ∧ s.1.val.length ≤ prior.val.length + s.2.val ∧ (∀ c ∈ s.1.val, Neat c.region) ∧
      Agree cat s.1.val ∧ prior.val ++ Told cat g region keys.val = s.1.val ++ Told cat g region (keys.val.drop s.2.val))
    (fun s => keys.val.length - s.2.val) _ ?_ (prior, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, Nat.le_refl _, neat, agree, by simp⟩
    (by change keys.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨out, i⟩ ⟨le, size, clean, fine, eq⟩
  dsimp only at le size clean fine eq
  refine total_iff.mpr fun _ => ?_
  unfold client.expand_group_keys_loop.body
  dsimp only
  by_cases more : i.val < keys.val.length
  · have h : i < Slice.len keys := by change i.val < (Slice.len keys).val; simpa using more
    have at_ := Slice.index_usize_of_lt keys i more
    rw [List.drop_eq_getElem_cons more, told_cons] at eq
    generalize keys.val[i.val] = k at at_ eq
    obtain ⟨b, knows, known⟩ := key_exists cat k
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    simp only [h, ↓reduceIte, at_, bind_ok, knows]
    cases b with
    | false =>
      have unknown : ¬ Known cat k := fun p => Bool.noConfusion (known.mpr p)
      rw [ite_eq_right unknown, List.nil_append] at eq
      simp only [Bool.false_eq_true, ↓reduceIte, add, bind_ok]
      exact ⟨_, rfl, ⟨by dsimp only; omega, by dsimp only; omega, clean, fine, eq⟩, by dsimp only; omega⟩
    | true =>
      rw [ite_eq_left (known.mp rfl)] at eq
      obtain ⟨d, run, law⟩ := duplicate_claim_conflict cat out ⟨k, g.kind, region⟩ clean own
      simp only [↓reduceIte, textClone, region_clone, bind_ok, Vec.deref_eq, run]
      have joined : Agree cat (out.val ++ [⟨k, g.kind, region⟩]) ↔ ¬ ∃ c ∈ out.val, Clash cat c ⟨k, g.kind, region⟩ := by
        unfold Agree
        rw [List.pairwise_append]
        simp only [List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
        exact ⟨fun h ⟨c, m, x⟩ => h.2 c m x, fun h => ⟨fine, fun c m x => h ⟨c, m, x⟩⟩⟩
      cases d with
      | true =>
        refine ⟨_, rfl, .inr ⟨rfl, fun all => ?_⟩⟩
        rw [eq, ← List.append_assoc] at all
        exact joined.mp (List.pairwise_append.mp all).1 (law.mp rfl)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, alloc.vec.Vec.push_of_lt out _ (show out.val.length + 1 < _ by omega), add, bind_ok]
        refine ⟨_, rfl, ⟨by dsimp only; omega, by simp; omega, ?_, joined.mpr fun x => Bool.noConfusion (law.mpr x), ?_⟩,
          by dsimp only; omega⟩
        · intro c m
          rcases List.mem_append.mp m with m | m
          · exact clean c m
          · rw [List.mem_singleton.mp m]; exact own
        · rw [eq, List.append_assoc]
  · have h : ¬ i < Slice.len keys := by change ¬ i.val < (Slice.len keys).val; simpa using more
    simp only [h, ↓reduceIte]
    rw [List.drop_eq_nil_iff.mpr (by omega), show Told cat g region [] = [] from rfl, List.append_nil] at eq
    exact ⟨_, rfl, .inl ⟨rfl, eq.symm, fine⟩⟩

/-! ## One context -/

def RegionOf (g : context.Group) : domain.Region :=
  ⟨ScopeName g.scope, ⟨g.holes.val.map ScopeName, by simpa using g.holes.bound⟩⟩

/-- What a parsed claim always satisfies: its names came from the name parser,
    and it holds no more holes than one message can carry. -/
structure Parsed (g : context.Group) : Prop where
  scope : Canonical (ScopeName g.scope)
  holes : ∀ h ∈ g.holes.val, Canonical (ScopeName h)
  few : g.holes.val.length ≤ 4194304

theorem Parsed.neat {g} (h : Parsed g) : Neat (RegionOf g) :=
  ⟨h.scope, fun n m => by obtain ⟨t, mt, rfl⟩ := List.mem_map.mp m; exact h.holes t mt, by simpa [RegionOf] using h.few⟩

theorem group_holes (g : context.Group) : client.group_holes g = .ok (RegionOf g).holes := by
  have fits := g.holes.bound
  obtain ⟨r, run, law⟩ := total (loop_total
    (body := fun s : Vec name.Name × Std.Usize => client.group_holes_loop.body g s.1 s.2)
    (fun s => s.2.val ≤ g.holes.val.length ∧ s.1.val = (g.holes.val.take s.2.val).map ScopeName)
    (fun s => g.holes.val.length - s.2.val) (fun out => out.val = g.holes.val.map ScopeName) (by
      rintro ⟨out, i⟩ ⟨le, eq⟩
      dsimp only at le eq
      refine total_iff.mpr fun _ => ?_
      unfold client.group_holes_loop.body
      dsimp only
      by_cases lt : i.val < g.holes.val.length
      · have h : i < alloc.vec.Vec.len g.holes := by change i.val < (alloc.vec.Vec.len g.holes).val; rwa [alloc.vec.Vec.len_val]
        have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice context.Scope) g.holes i = .ok g.holes.val[i.val] :=
          SchemaRules.index_known (List.getElem?_eq_getElem lt)
        have size : out.val.length = i.val := by rw [eq]; simp; omega
        have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
        simp only [h, ↓reduceIte, at_, bind_ok, scope_name, alloc.vec.Vec.push_of_lt out _ (show out.val.length + 1 < _ by omega), add]
        refine ⟨_, rfl, ⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
        dsimp only
        rw [eq, List.take_succ_eq_append_getElem lt, List.map_append]
        rfl
      · have h : ¬ i < alloc.vec.Vec.len g.holes := by change ¬ i.val < (alloc.vec.Vec.len g.holes).val; rwa [alloc.vec.Vec.len_val]
        simp only [h, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        dsimp only
        rw [eq, List.take_of_length_le (by omega)])
    (Vec.new _, ⟨0, by decide⟩) ⟨Nat.zero_le _, by simp⟩
    (by change g.holes.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  have same : r = (RegionOf g).holes := Slice.val_inj law
  rw [← same]
  exact run

/-- The key set a claim refers to. -/
abbrev SetOf (sets : List context.KeySet) (g : context.Group) : context.KeySet → Prop :=
  Scan.First (fun s => s.id = g.key_set) sets

theorem find_key_set (sets : Slice context.KeySet) (id : Std.I32) :
    ∃ r, client.find_key_set sets id = .ok r ∧ Scan.Lookup (fun s => s.id = id) sets.val r := by
  obtain ⟨r, run, law⟩ := index_scan sets (client.find_key_set_loop.body sets id) (fun s => s.id = id) some none
    (fun i h => by simp only [client.find_key_set_loop.body, h, ↓reduceIte]) fun i s h _ at_ => by
      by_cases same : s.id = id
      · exact .inl ⟨same, by simp only [client.find_key_set_loop.body, h, ↓reduceIte, at_, bind_ok, same]⟩
      · exact .inr ⟨same, by simp only [client.find_key_set_loop.body, h, ↓reduceIte, at_, bind_ok, same]⟩
  refine ⟨r, run, ?_⟩
  rcases law with ⟨s, first, rfl⟩ | ⟨clear, rfl⟩
  · exact first
  · exact clear

abbrev ClaimLimit : Nat := 8192

/-- The claims a list of groups adds after `prior`, when every group can be
    believed, the keys stay within the limit, and no two claims clash. -/
def Expansion (cat : descriptor.Catalog) (sets : List context.KeySet) (profile : context.Profile) (anchor : name.Name)
    (gs : List context.Group) (prior : List client.Claim) (total : Nat) (claims : List client.Claim) : Prop :=
  ∃ chosen : List context.KeySet,
    List.Forall₂ (fun g s => SetOf sets g s ∧ Sound cat profile anchor g s.keys.val) gs chosen ∧
    total + (chosen.map (·.keys.val.length)).sum ≤ ClaimLimit ∧
    claims = prior ++ (List.zipWith (fun g s => Told cat g (RegionOf g) s.keys.val) gs chosen).flatten ∧
    Agree cat claims

theorem expansion_nil {cat sets profile anchor prior total claims} :
    Expansion cat sets profile anchor [] prior total claims ↔ total ≤ ClaimLimit ∧ claims = prior ∧ Agree cat claims := by
  constructor
  · rintro ⟨_, h, few, eq, fine⟩
    cases h
    exact ⟨by simpa using few, by simpa using eq, fine⟩
  · rintro ⟨few, rfl, fine⟩
    exact ⟨[], .nil, by simpa using few, by simp, fine⟩

theorem expansion_cons {cat sets profile anchor g gs prior total claims s} (found : SetOf sets g s) :
    Expansion cat sets profile anchor (g :: gs) prior total claims ↔
      Sound cat profile anchor g s.keys.val ∧
        Expansion cat sets profile anchor gs (prior ++ Told cat g (RegionOf g) s.keys.val) (total + s.keys.val.length) claims := by
  constructor
  · rintro ⟨_, h, few, eq, fine⟩
    cases h with | cons one rest =>
    obtain rfl := Scan.First.unique found one.1
    exact ⟨one.2, _, rest, by simp at few; omega, by simpa using eq, fine⟩
  · rintro ⟨sound, chosen, rest, few, eq, fine⟩
    exact ⟨s :: chosen, .cons ⟨found, sound⟩ rest, by simp; omega, by simpa using eq, fine⟩

/-- §4.4. The client's reading of one context: all of its claims, or nothing. -/
def Expands (cat : descriptor.Catalog) (sets : Slice context.KeySet) (profile : context.Profile) (raw : context.Context) :
    Option client.Projected → Prop
  | some p => p.anchor = raw.anchor ∧ raw.claims.val.length ≤ ClaimLimit ∧
      Expansion cat sets.val profile raw.anchor raw.claims.val [] 0 p.claims.val
  | none => ¬ (raw.claims.val.length ≤ ClaimLimit ∧ ∃ claims, Expansion cat sets.val profile raw.anchor raw.claims.val [] 0 claims)

theorem expansion_unique {cat sets profile anchor gs prior total a b} (h : Expansion cat sets profile anchor gs prior total a)
    (g : Expansion cat sets profile anchor gs prior total b) : a = b := by
  induction gs generalizing prior total with
  | nil => exact (expansion_nil.mp h).2.1.trans (expansion_nil.mp g).2.1.symm
  | cons x gs ih =>
    have found : ∃ s, SetOf sets x s := by
      obtain ⟨_, each, _⟩ := h; cases each with | cons one _ => exact ⟨_, one.1⟩
    obtain ⟨s, found⟩ := found
    exact ih ((expansion_cons found).mp h).2 ((expansion_cons found).mp g).2

theorem Expands.unique {cat sets profile raw a b} (h : Expands cat sets profile raw a) (g : Expands cat sets profile raw b) : a = b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some q => exact (h ⟨g.2.1, _, g.2.2⟩).elim
  | some p => cases b with
    | none => exact (g ⟨h.2.1, _, h.2.2⟩).elim
    | some q =>
      obtain ⟨n, cs⟩ := p; obtain ⟨m, ds⟩ := q
      have a := h.1.trans g.1.symm
      have b := Slice.val_inj (expansion_unique h.2.2 g.2.2)
      dsimp only at a b
      rw [a, b]

theorem Expands.anchor {cat sets profile raw p} (h : Expands cat sets profile raw (some p)) : p.anchor = raw.anchor := h.1

theorem expand_context (cat : descriptor.Catalog) (sets : Slice context.KeySet) (profile : context.Profile)
    (raw : context.Context) (parsed : ∀ g ∈ raw.claims.val, Parsed g) :
    ∃ r, client.expand_context cat sets profile raw = .ok r ∧ Expands cat sets profile raw r := by
  have fits := raw.claims.bound
  have wide : 16384 < UScalarTy.Usize.size := by decide
  have cap : ClaimLimit = 8192 := rfl
  have cmp : alloc.vec.Vec.len raw.claims > (⟨8192, by decide⟩ : Std.Usize) ↔ ClaimLimit < raw.claims.val.length := by
    change 8192 < (alloc.vec.Vec.len raw.claims).val ↔ _; rw [alloc.vec.Vec.len_val]
  unfold client.expand_context
  simp only [client.max_claims, bind_ok]
  by_cases big : ClaimLimit < raw.claims.val.length
  · exact ⟨none, by rw [ite_eq_left (cmp.mpr big)], fun h => by have := h.1; omega⟩
  rw [ite_eq_right (mt cmp.mp big)]
  have small : raw.claims.val.length ≤ ClaimLimit := Nat.le_of_not_lt big
  let Same (prior : List client.Claim) (total : Nat) (gs : List context.Group) : Prop :=
    ∀ claims, Expansion cat sets.val profile raw.anchor raw.claims.val [] 0 claims ↔
      Expansion cat sets.val profile raw.anchor gs prior total claims
  refine total (loop_total (body := fun s : Vec client.Claim × Std.Usize × Std.Usize =>
      client.expand_context_loop.body (⟨8192, by decide⟩ : Std.Usize) cat sets profile raw.anchor raw.claims s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val ≤ raw.claims.val.length ∧ s.2.1.val ≤ ClaimLimit ∧ s.1.val.length ≤ s.2.1.val ∧
      (∀ c ∈ s.1.val, Neat c.region) ∧ Agree cat s.1.val ∧ Same s.1.val s.2.1.val (raw.claims.val.drop s.2.2.val))
    (fun s => raw.claims.val.length - s.2.2.val) (Expands cat sets profile raw) ?_
    (Vec.new _, ⟨0, by decide⟩, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, Nat.zero_le _, by simp, by simp, by simp, fun _ => by simp⟩
    (by change raw.claims.val.length - 0 < UScalarTy.Usize.size - 0; omega)) trivial
  rintro ⟨out, tally, i⟩ ⟨le, few, size, clean, fine, same⟩
  dsimp only at le few size clean fine same
  refine total_iff.mpr fun _ => ?_
  unfold client.expand_context_loop.body
  dsimp only
  by_cases more : i.val < raw.claims.val.length
  · have h : i < alloc.vec.Vec.len raw.claims := by change i.val < (alloc.vec.Vec.len raw.claims).val; rwa [alloc.vec.Vec.len_val]
    have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice context.Group) raw.claims i = .ok raw.claims.val[i.val] :=
      SchemaRules.index_known (List.getElem?_eq_getElem more)
    have good := parsed _ (List.getElem_mem more)
    rw [List.drop_eq_getElem_cons more] at same
    generalize raw.claims.val[i.val] = g at at_ good same
    obtain ⟨o, find, found⟩ := find_key_set sets g.key_set
    simp only [h, ↓reduceIte, at_, bind_ok, find]
    cases o with
    | none =>
      refine ⟨_, rfl, fun ⟨_, claims, x⟩ => ?_⟩
      obtain ⟨_, each, _⟩ := (same claims).mp x
      cases each with | cons one _ => exact found _ one.1.mem one.1.1
    | some s =>
    have found : SetOf sets.val g s := found
    have none_if : (∀ claims, ¬ Expansion cat sets.val profile raw.anchor (g :: raw.claims.val.drop (i.val + 1)) out.val tally.val claims) →
        Expands cat sets profile raw none := fun h ⟨_, claims, x⟩ => h claims ((same claims).mp x)
    have left : (⟨8192, by decide⟩ : Std.Usize) - tally = Result.ok ⟨8192 - tally.val, by omega⟩ :=
      UScalar.sub_eq_ok_iff.mpr (by dsimp only; omega)
    have over : alloc.vec.Vec.len s.keys > (⟨8192 - tally.val, by omega⟩ : Std.Usize) ↔ ClaimLimit < tally.val + s.keys.val.length := by
      change 8192 - tally.val < (alloc.vec.Vec.len s.keys).val ↔ _; rw [alloc.vec.Vec.len_val]; omega
    dsimp only
    rw [left, bind_ok]
    by_cases full : ClaimLimit < tally.val + s.keys.val.length
    · rw [ite_eq_left (over.mpr full)]
      refine ⟨_, rfl, none_if fun claims x => ?_⟩
      obtain ⟨_, _, _, few', _⟩ := (expansion_cons found).mp x
      omega
    rw [ite_eq_right (mt over.mp full)]
    have sum : tally + alloc.vec.Vec.len s.keys = Result.ok ⟨tally.val + s.keys.val.length, by omega⟩ :=
      UScalar.add_eq_ok_iff.mpr (by rw [alloc.vec.Vec.len_val])
    obtain ⟨b, valid, sound⟩ := context_group_valid cat profile raw.anchor g s.keys
    rw [sum, bind_ok]
    unfold client.expand_group
    rw [Vec.deref_eq, valid, bind_ok]
    cases b with
    | false =>
      refine ⟨_, rfl, none_if fun claims x => ?_⟩
      exact Bool.noConfusion (sound.mpr ((expansion_cons found).mp x).1)
    | true =>
    have sound := sound.mp rfl
    obtain ⟨⟨ok, out'⟩, run, law⟩ := expand_group_keys cat g s.keys (RegionOf g) out good.neat clean fine (by omega)
    have region : (⟨ScopeName g.scope, (RegionOf g).holes⟩ : domain.Region) = RegionOf g := rfl
    simp only [↓reduceIte, scope_name, group_holes, bind_ok, region, run]
    rcases law with ⟨rfl, eq, fine'⟩ | ⟨rfl, clash⟩
    · have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
      simp only [↓reduceIte, add, bind_ok]
      dsimp only at eq fine'
      refine ⟨_, rfl, ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, fine', fun claims => ?_⟩, by dsimp only; omega⟩
      · dsimp only
        have := told_length (cat := cat) (g := g) (region := RegionOf g) (ks := s.keys.val)
        rw [eq, List.length_append]; omega
      · intro c m
        dsimp only at m
        rw [eq] at m
        exact (List.mem_append.mp m).elim (clean c) fun m => told_region m ▸ good.neat
      · dsimp only
        rw [same, expansion_cons found, eq]
        exact ⟨And.right, fun h => ⟨sound, h⟩⟩
    · refine ⟨_, rfl, none_if fun claims x => ?_⟩
      obtain ⟨_, _, _, eq, fine'⟩ := ((expansion_cons found).mp x).2
      rw [eq] at fine'
      exact clash (List.pairwise_append.mp fine').1
  · have h : ¬ i < alloc.vec.Vec.len raw.claims := by change ¬ i.val < (alloc.vec.Vec.len raw.claims).val; rwa [alloc.vec.Vec.len_val]
    simp only [h, ↓reduceIte, nameClone, bind_ok]
    rw [List.drop_eq_nil_iff.mpr (by omega)] at same
    exact ⟨_, rfl, rfl, small, (same _).mpr (expansion_nil.mpr ⟨few, rfl, fine⟩)⟩

#print axioms expand_context
end AuthzProof.ClientExpand
