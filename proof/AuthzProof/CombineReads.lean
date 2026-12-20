module
public import AuthzProof.IndexedReads
public import AuthzProof.MemberReads
public import AuthzProof.CatalogRegisterMethodExact

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def InsertResource (rs : Vec Resource) (r : Resource) : Ans (Vec Resource) → Prop :=
  Then (DistinctFrom r rs.val) fun _ => Adds rs r Ok

def InsertAll (rs : Vec Resource) (m : Member) :=
  Goes InsertResource Ok rs m.2.2.2.val

theorem advance_known (i j : Std.Usize) (h : j.val = i.val + 1) :
    i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := by
  rcases j with ⟨n, b⟩
  change n = _ at h
  subst n
  exact UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) b

private theorem insert_length {rs r w} (h : InsertResource rs r (.Ok w)) :
    w.val.length = rs.val.length + 1 := by
  obtain ⟨_, _, _, eq, e⟩ := Then.ok h
  cases e
  simp [eq]

theorem insert_all_length {rs xs w} (h : Goes InsertResource Ok rs xs (.Ok w)) :
    w.val.length = rs.val.length + xs.length := by
  induction xs generalizing rs with
  | nil => cases h with | nil e => cases e; simp
  | cons x xs ih =>
    cases h with
    | on st tail => rw [ih tail, insert_length st, List.length_cons]; omega

theorem insert_all (m : Member) (rs : Vec Resource)
    (room : rs.val.length + m.2.2.2.val.length < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.add_member_resources m rs) (InsertAll rs m) := by
  refine indexed (body := fun x => descriptor.register.add_member_resources_loop.body m x.1 x.2)
    (V := Settled) (step := InsertResource) (stop := Ok) m.2.2.2 Prod.mk
    (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size)
    (fun i eq v _ => ?_) (fun i j r xs v lt here next inv => ⟨?_, ?_⟩) rs room
  · have no : ¬ i < alloc.vec.Vec.len m.2.2.2 := Nat.not_lt_of_ge (Nat.le_of_eq eq.symm)
    unfold descriptor.register.add_member_resources_loop.body
    simp only [ite_eq_right no]
    exact ret (.done .ok)
  · have yes : i < alloc.vec.Vec.len m.2.2.2 := lt
    unfold descriptor.register.add_member_resources_loop.body
    simp only [ite_eq_left yes]
    simp only [List.length_cons] at inv
    refine known (index_known here) (tries (distinct_gives _ _) (fun _ _ => ?_) (fun _ => ⟨_, rfl, .err .err⟩))
    exact known (CatalogReady.resource_same r) (push_gives (by omega) fun _ _ =>
      known (advance_known i j next) (ret .on))
  · intro w st
    rw [insert_length st]
    simp only [List.length_cons] at inv
    omega

#print axioms insert_all

abbrev Pool := Vec Resource × Vec Text

/-- Package identity controls which declarations are read. A later service
from the same package cannot trigger a second distinctness check. -/
def Contribute (s : Pool) (m : Member) : Ans Pool → Prop :=
  Pick (m.2.2.1 ∈ s.2.val) (Ok s)
    (Adds s.2 m.2.2.1 fun ps => Then (InsertAll s.1 m) fun rs => Ok (rs, ps))

def Combined (ms : Slice Member) : Ans (Vec Resource) → Prop :=
  Goes Contribute (fun s => Ok s.1) (alloc.vec.Vec.new _, alloc.vec.Vec.new _) ms.val

def Limited (ms : List Member) := ∀ m ∈ ms, m.2.2.2.val.length ≤ 2048

theorem combine_gives (ms : Slice Member) (few : ms.val.length ≤ 1099511627776)
    (small : Limited ms.val) :
    Gives Eq (descriptor.register.combine_resources ms) (Combined ms) := by
  have big : 2251799813685248 < UScalarTy.Usize.size := by decide
  refine indexed (body := fun x => descriptor.register.combine_resources_loop.body ms x.1 x.2.1 x.2.2)
    (V := Eq) (step := Contribute) (stop := fun s => Ok s.1) ms
    (fun s i => (s.1, s.2, i))
    (fun xs s => Limited xs ∧ s.2.val.length + xs.length ≤ ms.val.length ∧
      s.1.val.length + 2048 * xs.length ≤ 2048 * ms.val.length)
    (fun i eq s _ => ?_) (fun i j m xs s lt here next inv => ⟨?_, ?_⟩)
    (alloc.vec.Vec.new _, alloc.vec.Vec.new _) ⟨small, by simp, by simp⟩
  · have no : ¬ i < Slice.len ms := Nat.not_lt_of_ge (Nat.le_of_eq eq.symm)
    unfold descriptor.register.combine_resources_loop.body
    simp only [ite_eq_right no]
    exact ret (.done rfl)
  · have yes : i < Slice.len ms := lt
    have at_m : Slice.index_usize ms i = .ok m := index_known here
    have cap := inv.1 m (by simp)
    simp only [List.length_cons] at inv
    obtain ⟨b, ps, run, spec⟩ := CatalogRegisterMethodExact.push_unique_text_success_of_room s.2 m.2.2.1 (by omega)
    unfold descriptor.register.combine_resources_loop.body Contribute
    simp only [ite_eq_left yes, at_m, bind_ok, run]
    rcases spec with ⟨mem, rfl, rfl⟩ | ⟨new, rfl, eq⟩
    · rw [pick_true mem]
      exact known (advance_known i j next) (ret .on)
    · rw [pick_false new]
      have unique : ∀ w : Vec Text, w.val = s.2.val ++ [m.2.2.1] ↔ w = ps := by
        intro w
        rw [← eq]
        exact ⟨Slice.val_inj, fun e => congrArg Slice.val e⟩
      conv => arg 3; ext; simp only [Adds, unique, exists_eq_left]
      simp only [↓reduceIte]
      exact tries_state (insert_all m s.1 (by omega))
        (fun w _ => by simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, advance_known i j next]; exact ret (Advanced.on (s := (w, ps)))) (fun _ _ => ⟨_, rfl, .err rfl⟩)
  · intro w h
    have cap := inv.1 m (by simp)
    simp only [List.length_cons] at inv
    refine ⟨fun a ha => inv.1 a (by simp [ha]), ?_⟩
    rcases h with ⟨_, e⟩ | ⟨_, ps, eq, h⟩
    · cases e; constructor <;> omega
    · obtain ⟨rs, hr, e⟩ := Then.ok h
      cases e
      have := insert_all_length hr
      simp only [eq, List.length_append, List.length_cons, List.length_nil]
      constructor <;> omega

#print axioms combine_gives

private theorem local_limit {s pkg rs} (h : LocalResources s pkg (.Ok rs)) : rs.val.length ≤ 2048 := by
  suffices aux : ∀ xs (v : Vec Resource), v.val.length ≤ 2048 →
      Goes (LocalResource s pkg) Ok v xs (.Ok rs) → rs.val.length ≤ 2048 from
    aux _ _ (by simp [alloc.vec.Vec.new]) h
  intro xs
  induction xs with
  | nil =>
    intro v le run
    cases run with | nil e => cases e; exact le
  | cons m xs ih =>
    intro v le run
    cases run with
    | on st tail =>
      refine ih _ ?_ tail
      rcases st with ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩
      · obtain ⟨a, _, h⟩ := Then.ok h
        cases a with
        | none => cases h; exact le
        | some a =>
          rcases h with ⟨_, bad⟩ | ⟨ne, g⟩
          · cases bad
          obtain ⟨_, _, g⟩ := Then.ok g
          obtain ⟨_, _, g⟩ := Then.ok g
          obtain ⟨_, _, _, eq, e⟩ := Then.ok g
          cases e
          rw [eq, List.length_append]; simp; omega
      · cases h; exact le

private theorem sibling_limit {p t ms i w} (h : Sibling p t ms i (.Ok w))
    (small : Limited ms.val) : Limited w.val := by
  have cand : ∀ (m : Member) rs a, Candidate t ms m rs a (.Ok w) →
      m.2.2.2.val.length ≤ 2048 → Limited w.val := by
    intro m rs a g cap
    obtain ⟨_, _, g⟩ := Then.ok g
    rcases g with ⟨_, _, eq, e⟩ | ⟨_, e⟩
    · cases e
      rw [eq]
      intro x hx
      rcases List.mem_append.mp hx with mem | mem
      · exact small x mem
      · cases List.mem_singleton.mp mem; exact cap
    · cases e; exact small
  obtain ⟨_, _, _, _, g⟩ := h
  obtain ⟨_, _, g⟩ := Then.ok g
  rcases g with ⟨_, g⟩ | ⟨_, ⟨_, g⟩ | ⟨_, ⟨_, g⟩ | ⟨_, e⟩⟩⟩
  · exact cand _ _ _ g (by simp)
  · obtain ⟨_, loc, g⟩ := Then.ok g
    rcases g with ⟨_, e⟩ | ⟨_, g⟩
    · cases e; exact small
    · exact cand _ _ _ g (local_limit loc)
  · obtain ⟨_, loc, g⟩ := Then.ok g
    exact cand _ _ _ g (local_limit loc)
  · cases e; exact small

theorem members_limits {p ms} (linked : Linked p.schema) (selected : p.index.val < p.schema.services.val.length)
    (loc : LocalResources p.schema p.package (.Ok p.resources)) (h : Members p (.Ok ms)) :
    ms.val.length ≤ 1099511627776 ∧ Limited ms.val := by
  obtain ⟨v, eq, g⟩ := h
  have first : Limited v.val := by simp [Limited, eq, local_limit loc]
  have len : v.val.length = 1 := by simp [eq]
  have few := linked.wide.services
  cases logical : p.logical with
  | none => rw [logical] at g; cases g; exact ⟨by omega, first⟩
  | some t =>
    rw [logical] at g
    change MembersFrom p t 0 v (.Ok ms) at g
    suffices aux : ∀ n w, MembersFrom p t n w (.Ok ms) → Limited w.val →
        w.val.length ≤ n + (if n ≤ p.index.val then 1 else 0) →
        ms.val.length ≤ 1099511627776 ∧ Limited ms.val from
      aux _ _ g first (by simp [len])
    intro n w run
    generalize out : (core.result.Result.Ok ms : Ans (Vec Member)) = r at run
    induction run with
    | last =>
      intro small cap
      cases out
      exact ⟨by split at cap <;> omega, small⟩
    | err => cases out
    | @next i v w _ lt visit _ ih =>
      intro small cap
      rcases visit with ⟨eq, e⟩ | ⟨ne, st⟩
      · cases e
        exact ih out small (by split at cap <;> split <;> omega)
      · have diff : i.val ≠ p.index.val := mt (usize_is _ _ _).mpr ne
        have := sibling_growth st
        exact ih out (sibling_limit st small) (by split at cap <;> split <;> omega)

/-- Even when every package is new, a member contributes at most its
own declarations. Keep the bound for the subsequent availability scan. -/
theorem combined_limit {ms : Slice Member} {rs : Vec Resource} (small : Limited ms.val) (h : Combined ms (.Ok rs)) :
    rs.val.length ≤ 2048 * ms.val.length := by
  suffices aux : ∀ xs s, Limited xs → Goes Contribute (fun t => Ok t.1) s xs (.Ok rs) →
      rs.val.length ≤ s.1.val.length + 2048 * xs.length by
    simpa using aux _ (alloc.vec.Vec.new _, alloc.vec.Vec.new _) small h
  intro xs
  induction xs with
  | nil =>
    intro s _ run
    cases run with | nil e => cases e; simp
  | cons m xs ih =>
    intro s limited run
    have cap := limited m (by simp)
    cases run with
    | on st tail =>
      have bound := ih _ (fun x hx => limited x (by simp [hx])) tail
      rw [List.length_cons]
      rcases st with ⟨_, e⟩ | ⟨_, _, _, g⟩
      · cases e; omega
      · obtain ⟨_, ins, e⟩ := Then.ok g
        cases e
        simp only [insert_all_length ins] at bound
        omega

def Combines (bytes : Slice Std.U8) (service : Str) : Ans (Selection × Vec Member × Vec Resource) → Prop :=
  Then (Collects bytes service) fun (p, ms) =>
    Then (Combined ms) fun rs => Ok (p, ms, rs)

set_option maxRecDepth 4096 in
theorem interpret_combined (bytes : Slice Std.U8) (service : Str) :
    PrefixOf (descriptor.register.Catalog.interpret bytes service) (Combines bytes service) := by
  unfold descriptor.register.Catalog.interpret Combines Collects Selects
  simp only [then_then]
  refine prefix_then (decode_gives bytes) (fun s hs => ?_) (fun _ => rfl)
  have linked := declared_linked hs
  obtain ⟨i, hi, spec⟩ := CatalogInterpret.service_index_meaning s service.bytes
  simp only [textFrom, bind_ok, hi]
  have uniq : ∀ j, CatalogInterpret.ServiceIndexMeaning s service.bytes j ↔ j = i :=
    fun j => ⟨fun h => selection_unique h spec, fun h => h.symm ▸ spec⟩
  conv => arg 2; simp only [uniq, exists_eq_left]
  cases i with
  | none =>
    simp only [Refuse, then_err]
    exact ⟨.Err .MissingService, fun _ => Iff.rfl, fun _ h => by cases h; rfl⟩
  | some j =>
    obtain ⟨lt, _, _⟩ := spec
    have here := List.getElem?_eq_getElem lt
    have placed := linked.placed.services _ (List.getElem_mem lt)
    have file := List.getElem?_eq_getElem placed
    simp only [index_known here, index_known file, bind_ok, textClone]
    conv => arg 2; simp only [Within, here, file, Option.some.injEq, exists_eq_left', then_then]
    refine prefix_then (service_options_give linked placed) (fun opts _ => ?_) (fun _ => rfl)
    refine prefix_then (local_gives' linked _) (fun rs loc => ?_) (fun _ => rfl)
    refine prefix_then (of_iff (CatalogRegisterPhases.api_name_total_exact _ _) (CatalogRegisterPhases.api_name_exact _ _)) (fun logical _ => ?_) (fun _ => rfl)
    let p : Selection := ⟨s, j, s.files.val[s.services.val[j.val].file.val].package, opts, rs, logical⟩
    conv => arg 2; unfold Ok; rw [then_ok]
    refine prefix_then (members_give p linked lt) (fun ms hm => ?_) (fun _ => rfl)
    obtain ⟨few, small⟩ := members_limits linked lt loc hm
    conv => arg 2; unfold Ok; rw [then_ok]
    refine prefix_then (combine_gives ms few small) (fun _ _ => ?_) (fun _ => rfl)
    exact ⟨_, fun _ => Iff.rfl, fun _ h => by cases h⟩

#print axioms interpret_combined
end AuthzProof.SchemaRules
