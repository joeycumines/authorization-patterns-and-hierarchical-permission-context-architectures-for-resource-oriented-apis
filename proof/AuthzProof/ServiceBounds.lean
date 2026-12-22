module
public import AuthzProof.SchemaLinks

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaTotalBound (allCost)
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

private def MethodsBound (ms : Vec descriptor.schema.Rpc) (k : Nat) : Prop :=
  ms.val.length + k ≤ 16777216 ∧ ∀ m ∈ ms.val, Fit m.options ∧ Short m.name

private def ServicesBound (s : Schema) (k : Nat) : Prop :=
  s.services.val.length + k ≤ 16777216 ∧ ∀ svc ∈ s.services.val, MethodsBound svc.methods 0 ∧ svc.name.bytes.val.length ≤ 33554436

private theorem ServicesBound.less {s k j} (h : ServicesBound s k) (le : j ≤ k) : ServicesBound s j :=
  ⟨Nat.le_trans (Nat.add_le_add_left le _) h.1, h.2⟩

private theorem child_count {d : Record} {n ds} (fit : Fit d) (h : Kids d n (.Ok ds)) :
    ds.val.length ≤ 16777216 :=
  Nat.le_trans (kids_count h) (Nat.le_trans (SchemaTotalBound.allCostAt_le_allCost _ _) fit)

private theorem methods_bound {d : Record} (fit : Fit d) {ms} (h : Methods d (.Ok ms)) :
    MethodsBound ms 0 := by
  obtain ⟨ds, kids, h⟩ := Then.ok h
  suffices aux : ∀ {xs v}, Goes MethodDecl (fun s => Ok s.1) v xs (.Ok ms) →
      MethodsBound v.1 xs.length → (∀ r ∈ xs, Fit r) → MethodsBound ms 0 from
    aux h ⟨by simpa using child_count fit kids, by simp⟩ (kids_fit fit kids)
  intro xs
  induction xs with
  | nil =>
    intro v go inv _
    cases go with
    | nil eq => cases eq; exact inv
  | cons d xs ih =>
    intro v go inv fits
    cases go with
    | on step rest =>
      apply ih rest _ (fun r hr => fits r (by simp [hr]))
      obtain ⟨_, named, step⟩ := Then.ok step
      rcases step with ⟨_, bad⟩ | ⟨_, _, _, step⟩
      · cases bad
      obtain ⟨_, _, step⟩ := Then.ok step
      obtain ⟨_, _, step⟩ := Then.ok step
      obtain ⟨_, merged, _, hw, eq⟩ := Then.ok step
      cases eq
      refine ⟨by have := inv.1; simp [hw] at this ⊢; omega, ?_⟩
      intro m mem
      dsimp only at mem
      rw [hw] at mem
      rcases List.mem_append.mp mem with old | last
      · exact inv.2 m old
      cases List.mem_singleton.mp last
      exact ⟨merged_fit (fits d (by simp)) merged, local_short (fits d (by simp)) named⟩

private theorem services_bound {f p r s s' k} (h : Services f p r s (.Ok s')) (fit : Fit r)
    (pkg : p.bytes.val.length ≤ 16777217) (inv : ServicesBound s (allCost r.fields.val + k)) : ServicesBound s' k := by
  obtain ⟨ds, kids, h⟩ := Then.ok h
  have room := Nat.le_trans (kids_count kids) (SchemaTotalBound.allCostAt_le_allCost _ _)
  have done := Goes.keeps (fun xs sc => ServicesBound sc (xs.length + k) ∧ ∀ d ∈ xs, Fit d)
    (fun d xs t u init step => ?_) ⟨inv.less (by omega), kids_fit fit kids⟩ h
  · simpa using done.1
  obtain ⟨_, named, _, qualified, step⟩ := Then.ok step
  obtain ⟨_, _, step⟩ := Then.ok step
  obtain ⟨_, methods, step⟩ := Then.ok step
  obtain ⟨_, _, _, hw, eq⟩ := Then.ok step
  cases eq
  refine ⟨⟨by have := init.1.1; simp [hw] at this ⊢; omega, ?_⟩, fun y hy => init.2 y (by simp [hy])⟩
  intro svc mem
  dsimp only at mem
  rw [hw] at mem
  rcases List.mem_append.mp mem with old | last
  · exact init.1.2 svc old
  cases List.mem_singleton.mp last
  have fitd := init.2 d (by simp)
  refine ⟨methods_bound fitd methods, ?_⟩
  have short := local_short fitd named
  unfold Short limit at short
  dsimp only
  rcases qualified with ⟨_, rfl⟩ | ⟨_, eq⟩
  · omega
  · rw [eq, List.length_append, List.length_cons]; omega

/-- Type declarations may add nested messages and extensions, but no service. -/
private theorem enum_services {p b r t s s'} (h : Enums p b r t s (.Ok s')) : s'.services = s.services := by
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ sc => sc.services = s.services) (fun _ _ _ _ inv h => ?_) rfl h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, _, _, eq⟩ := Then.ok h
  cases eq; exact inv

private theorem extension_services {file parent b p r t s s'} (h : Extensions file parent b p r t s (.Ok s')) :
    s'.services = s.services := by
  obtain ⟨_, _, h⟩ := Then.ok h
  refine Goes.keeps (fun _ sc => sc.services = s.services) (fun _ _ _ _ inv h => ?_) rfl h
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, _, _, eq⟩ := Then.ok h
  cases eq; exact inv

private theorem level_services {file b p depth s ds s' w}
    (h : Level file b p depth s ds (.Ok (s', w))) : s'.services = s.services := by
  refine Goes.keeps (fun _ t => t.1.services = s.services) (fun _ _ _ _ inv h => ?_) rfl h
  rcases h with ⟨_, bad⟩ | ⟨_, h⟩
  · cases bad
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h; obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, enums, h⟩ := Then.ok h
  obtain ⟨_, extensions, _, _, eq⟩ := Then.ok h
  cases eq
  exact (extension_services extensions).trans ((enum_services enums).trans inv)

private theorem levels_services {file b p depth s ds o} (h : Levels file b p depth s ds o) :
    ∀ s', o = .Ok s' → s'.services = s.services := by
  induction h with
  | nil => intro _ eq; cases eq; rfl
  | err => intro _ eq; cases eq
  | next h _ ih => intro _ eq; exact (ih _ eq).trans (level_services h)

theorem types_services {file p r b q s s'} (h : Types file p r b q s (.Ok s')) :
    s'.services = s.services := by
  obtain ⟨_, enums, h⟩ := Then.ok h
  obtain ⟨_, extensions, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  exact (levels_services h _ rfl).trans ((extension_services extensions).trans (enum_services enums))

private def FileNames (s : Schema) : Prop :=
  ∀ f ∈ s.files.val, f.package.bytes.val.length ≤ 16777217

private theorem file_services_bound {s bytes s' k} (h : FileDecl s bytes (.Ok s'))
    (inv : ServicesBound s (bytes.val.length + 1 + k) ∧ FileNames s) : ServicesBound s' k ∧ FileNames s' := by
  obtain ⟨r, read, h⟩ := Then.ok h
  have ⟨most, cost⟩ := parse_cost read
  obtain ⟨f, header, h⟩ := Then.ok h
  have pkg := (header_fit (Nat.le_trans cost most) header).1
  have grow : ∀ v : Vec descriptor.schema.File, v.val = s.files.val ++ [f] →
      ∀ g ∈ v.val, g.package.bytes.val.length ≤ 16777217 := by
    intro v hv g mem
    rw [hv] at mem
    rcases List.mem_append.mp mem with old | last
    · exact inv.2 g old
    cases List.mem_singleton.mp last
    exact pkg
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · cases bad
  · obtain ⟨_, _, v, hv, eq⟩ := Then.ok h
    cases eq; exact ⟨inv.1.less (by omega), grow v hv⟩
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, types, h⟩ := Then.ok h
  obtain ⟨_, services, v, hv, eq⟩ := Then.ok h
  cases eq
  have result := services_bound (k := k) services (Nat.le_trans cost most) pkg (by
    unfold ServicesBound
    rw [types_services types]
    exact inv.1.less (by omega))
  have lt : (alloc.vec.Vec.len s.files).val < s.files.val.length + 1 := by simp
  rw [((types_add lt types).then (services_add lt services)).1] at hv
  exact ⟨result, grow v hv⟩

/-- Reserve each file's wire cost until it is read. Each added service
consumes a distinct nested record, so the limit is shared across files. -/
private theorem declared_sizes {bytes : Slice Std.U8} {tags s} (h : Declares bytes tags (.Ok s)) :
    ServicesBound s 0 ∧ FileNames s := by
  obtain ⟨set, read, h⟩ := Then.ok h
  have ⟨most, cost⟩ := parse_cost read
  suffices aux : ∀ {fs t},
      Goes SetField (fun sc => Pick (Complete sc.files.val) (Ok sc) (Refuse .InvalidImport)) t fs (.Ok s) →
      ServicesBound t (allCost fs) ∧ FileNames t → ServicesBound s 0 ∧ FileNames s from
    aux h ⟨⟨by simp; omega, by simp⟩, by simp [FileNames]⟩
  intro fs
  induction fs with
  | nil =>
    intro t go inv
    cases go with
    | nil stop =>
      rcases stop with ⟨_, eq⟩ | ⟨_, bad⟩
      · cases eq; exact ⟨inv.1.less (Nat.zero_le _), inv.2⟩
      · cases bad
  | cons f fs ih =>
    intro t go inv
    rw [SchemaTotalBound.allCost_cons] at inv
    cases go with
    | on step rest =>
      apply ih rest
      obtain ⟨number, value⟩ := f
      cases value with
      | Bytes data =>
        rcases step with ⟨_, file⟩ | ⟨_, eq⟩
        · exact file_services_bound file ⟨inv.1.less (by simp [SchemaTotalBound.fieldCost]; omega), inv.2⟩
        · cases eq; exact ⟨inv.1.less (by omega), inv.2⟩
      | _ => cases step; exact ⟨inv.1.less (by omega), inv.2⟩

theorem declared_service_bounds {bytes : Slice Std.U8} {tags s} (h : Declares bytes tags (.Ok s)) :
    s.services.val.length ≤ 16777216 ∧ ∀ svc ∈ s.services.val,
      svc.methods.val.length ≤ 16777216 ∧ ∀ rpc ∈ svc.methods.val, Fit rpc.options := by
  have sizes := (declared_sizes h).1
  exact ⟨sizes.1, fun svc mem => ⟨(sizes.2 svc mem).1.1, fun rpc hr => ((sizes.2 svc mem).1.2 rpc hr).1⟩⟩

theorem declared_path_bounds {bytes : Slice Std.U8} {tags s} (h : Declares bytes tags (.Ok s)) :
    (∀ svc ∈ s.services.val, svc.name.bytes.val.length ≤ 33554436 ∧
      ∀ rpc ∈ svc.methods.val, rpc.name.bytes.val.length ≤ 16777217) ∧
    (∀ f ∈ s.files.val, f.package.bytes.val.length ≤ 16777217) := by
  obtain ⟨sizes, files⟩ := declared_sizes h
  exact ⟨fun svc mem => ⟨(sizes.2 svc mem).2, fun rpc hr =>
    Nat.le.step ((sizes.2 svc mem).1.2 rpc hr).2⟩, files⟩

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.declared_path_bounds
#print axioms AuthzProof.SchemaRules.declared_service_bounds
