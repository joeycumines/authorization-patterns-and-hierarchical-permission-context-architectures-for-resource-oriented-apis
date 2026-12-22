module
public import AuthzProof.ResourceEvidence

/-! Charge each service's methods and import options to that service's
    wire bytes. The service cursor visits a subset of the declared indices
    without repetition, so siblings cannot multiply the global allowance. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize
open SchemaTotalBound (allCost allCost_cons allCostAt_le_allCost allBytes_le_allCost fieldCost)

def ServiceCost (svc : Service) := svc.methods.val.length + allCost svc.options.fields.val

def ServiceWeight (s : Schema) := (s.services.val.map ServiceCost).sum

private theorem methods_cost {d ms} (h : Methods d (.Ok ms)) :
    ms.val.length ≤ allCost d.fields.val := by
  obtain ⟨records,kids,steps⟩ := Then.ok h
  have bound := traversal_bound steps (fun v => v.1.val.length) 1 ms.val.length
    (fun _ h => by cases h;exact Nat.le_refl _) (fun x _ v w step => ?_)
  · simp at bound
    exact Nat.le_trans bound (Nat.le_trans (kids_count kids) (allCostAt_le_allCost _ _))
  obtain ⟨_,_,step⟩ := Then.ok step
  rcases step with ⟨_,bad⟩ | ⟨_,_,_,step⟩
  · cases bad
  obtain ⟨_,_,step⟩ := Then.ok step
  obtain ⟨_,_,step⟩ := Then.ok step
  obtain ⟨_,_,_,eq,same⟩ := Then.ok step
  cases same; simp [eq]

private theorem service_cost {i p d s t} (fit : Fit d) (h : ServiceDecl i p s d (.Ok t)) :
    ServiceWeight t ≤ ServiceWeight s + 2 * allCost d.fields.val := by
  obtain ⟨_,_,_,_,h⟩ := Then.ok h
  obtain ⟨_,_,h⟩ := Then.ok h
  obtain ⟨_,methods,h⟩ := Then.ok h
  obtain ⟨_,options,_,eq,same⟩ := Then.ok h
  cases same
  have opt := Nat.le_trans (SchemaOptionsBound.record_merged_allCost_le
    (((merged_gives _ fit).iff _).mpr options)) (allBytes_le_allCost _)
  have := methods_cost methods
  simp only [ServiceWeight,eq,List.map_append,List.map_singleton,List.sum_append,
    List.sum_singleton,ServiceCost]
  omega

private theorem services_cost {i p r s t} (fit : Fit r) (read : Services i p r s (.Ok t)) :
    ServiceWeight t ≤ ServiceWeight s + 2 * allCost r.fields.val := by
  obtain ⟨records,kids,steps⟩ := Then.ok read
  let bill := fun d : Record => 1 + allCost d.fields.val
  have size : (records.val.map bill).sum ≤ allCost r.fields.val := by
    obtain ⟨xs,read,eq⟩ := kids
    rw [eq]
    exact Nat.le_trans (readings_cost read) (allCostAt_le_allCost _ _)
  have inv := Goes.keeps (fun xs v => ServiceWeight v + 2 * (xs.map bill).sum ≤
      ServiceWeight s + 2 * allCost r.fields.val ∧ ∀ d ∈ xs, Fit d)
    (fun d xs v w h step => ?_) ⟨by omega,kids_fit fit kids⟩ steps
  · simpa using inv.1
  have grew := service_cost (h.2 d List.mem_cons_self) step
  refine ⟨?_,fun x mem => h.2 x (List.mem_cons_of_mem _ mem)⟩
  have old := h.1
  rw [List.map_cons,List.sum_cons] at old
  unfold bill at old ⊢; omega

private theorem complete_file_cost {s bytes t} (decl : FileDecl s bytes (.Ok t)) :
    ServiceWeight t ≤ ServiceWeight s + 2 * bytes.val.length := by
  obtain ⟨r,read,h⟩ := Then.ok decl
  obtain ⟨size,cost⟩ := parse_cost read
  obtain ⟨_,_,h⟩ := Then.ok h
  rcases h with ⟨_,bad⟩ | ⟨_,⟨_,header⟩ | ⟨_,h⟩⟩
  · cases bad
  · obtain ⟨_,_,_,_,same⟩ := Then.ok header
    cases same;exact Nat.le_add_right _ _
  obtain ⟨_,_,h⟩ := Then.ok h
  obtain ⟨_,_,h⟩ := Then.ok h
  obtain ⟨_,types,h⟩ := Then.ok h
  obtain ⟨_,services,_,_,same⟩ := Then.ok h
  cases same
  have added := services_cost (Nat.le_trans cost size) services
  unfold ServiceWeight at *
  rw [types_services types] at added
  dsimp only
  omega

theorem total_service_cost {bytes tags s} (decl : Declares bytes tags (.Ok s)) :
    ServiceWeight s ≤ 2 * 16777216 := by
  obtain ⟨_,read,run⟩ := Then.ok decl
  obtain ⟨size,cost⟩ := parse_cost read
  suffices aux : ∀ {xs v}, Goes SetField
      (fun sc => Pick (Complete sc.files.val) (Ok sc) (Refuse .InvalidImport)) v xs (.Ok s) →
      ServiceWeight v + 2 * allCost xs ≤ 2 * 16777216 → ServiceWeight s ≤ 2 * 16777216 by
    apply aux run
    simp [ServiceWeight];omega
  intro xs
  induction xs with
  | nil =>
    intro v h room
    cases h with
    | nil stop =>
      rcases stop with ⟨_,eq⟩ | ⟨_,bad⟩
      · cases eq;omega
      · cases bad
  | cons x xs ih =>
    intro v h room
    rw [allCost_cons] at room
    cases h with
    | on step tail =>
      apply ih tail
      obtain ⟨_,value⟩ := x
      cases value with
      | Bytes data =>
        rcases step with ⟨_,file⟩ | ⟨_,eq⟩
        · have := complete_file_cost file
          simp only [fieldCost] at room;omega
        · cases eq;omega
      | _ => cases step;omega

private theorem option_cost {r v n}
    (h : DescriptorFrames.RecordOption.Meaning r n (.Ok (some v))) :
    allCost v.fields.val ≤ allCost r.fields.val := by
  cases h with
  | @some field _ bytes _ occ value _ parsed =>
    have mem : field ∈ r.fields.val := (List.mem_filter.mp
      (show field ∈ Record.occurrences r.fields.val n by rw [occ];simp)).1
    have paid := cost_le mem
    have := (SchemaTotalBound.record_parse_bound parsed).2
    simp [fieldCost,value] at paid;omega

theorem service_import_cost {s svc opts} (decl : ServiceDeclares s svc (.Ok opts)) :
    opts.imported.val.length ≤ allCost svc.options.fields.val := by
  obtain ⟨_,_,_,_,h⟩ := decl
  obtain ⟨value,ann,h⟩ := Then.ok h
  cases value with
  | none => cases h;simp
  | some v =>
    have cost : allCost v.fields.val ≤ allCost svc.options.fields.val := by
      obtain ⟨val,read,h⟩ := Then.ok ann
      cases val with
      | none => cases h
      | some _ =>
        rcases h with ⟨_,eq⟩ | ⟨_,bad⟩
        · cases eq;exact option_cost read
        · cases bad
    obtain ⟨_,_,h⟩ := Then.ok h
    obtain ⟨entries,kids,steps⟩ := Then.ok h
    have size := traversal_bound steps (fun v => v.val.length) 1 opts.imported.val.length
      (fun _ stop => by obtain ⟨_,_,same⟩ := Then.ok stop;cases same;exact Nat.le_refl _)
      (fun _ _ _ _ step => ?_)
    · simp at size
      exact Nat.le_trans size (Nat.le_trans (kids_count kids) (Nat.le_trans (allCostAt_le_allCost _ _) cost))
    obtain ⟨_,_,step⟩ := Then.ok step
    obtain ⟨_,_,step⟩ := Then.ok step
    obtain ⟨_,_,step⟩ := Then.ok step
    rcases step with ⟨_,bad⟩ | ⟨_,⟨_,bad⟩ | ⟨_,step⟩⟩
    · cases bad
    · cases bad
    obtain ⟨_,_,⟨_,bad⟩ | ⟨_,_,eq,same⟩⟩ := Then.ok step
    · cases bad
    · cases same;simp [eq]

def SlotCost (services : List Service) (i : Nat) :=
  match services[i]? with | some svc => ServiceCost svc | none => 0

private theorem slots (services : List Service) :
    (List.range services.length).map (SlotCost services) = services.map ServiceCost := by
  induction services with
  | nil => rfl
  | cons svc services ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.map_cons]
    exact congrArg (List.cons (ServiceCost svc)) ih

def MemberCost (s : Schema) (m : Member) := SlotCost s.services.val m.1.val

theorem member_cost {p ms} (distinct : RosterSources p ms) (facts : MemberFacts p.schema ms.val) :
    (ms.val.map (MemberCost p.schema)).sum ≤ ServiceWeight p.schema := by
  let positions := ms.val.map (fun m => m.1.val)
  have nodup : positions.Nodup := by
    have h : ∀ ids : List Std.Usize, ids.Nodup → (ids.map UScalar.val).Nodup := by
      intro ids
      induction ids with
      | nil => simp
      | cons i ids ih =>
        rw [List.nodup_cons,List.map_cons,List.nodup_cons]
        rintro ⟨fresh,rest⟩
        refine ⟨?_,ih rest⟩
        intro member
        obtain ⟨j,mem,eq⟩ := List.mem_map.mp member
        exact fresh (UScalar.val_inj eq ▸ mem)
    simpa [positions,List.map_map,Function.comp_def] using h _ distinct.1
  have inside : ∀ i ∈ positions, i ∈ List.range p.schema.services.val.length := by
    intro i mem
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,here,_⟩ := facts m hm
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp here).1
  have le := ShapeBound.sum_le_of_nodup_subset (SlotCost p.schema.services.val) _ _ nodup inside
  rw [slots] at le
  simp only [positions,List.map_map] at le
  exact le

#print axioms member_cost
#print axioms total_service_cost
end AuthzProof.SchemaRules
