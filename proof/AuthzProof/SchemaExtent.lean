module
public import AuthzProof.SchemaLinks

/-! §4.2. Charge each declared message to its length tag and each field
to its own bytes. When the generated breadth-first scan queues a nested
declaration, its remaining budget moves with it. The same induction shows
that no file can change the caller's choice of custom-option numbers. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaTotalBound
open AuthzProof.ShapeBound SchemaRules Gives

def schemaFields (s : Schema) : Nat :=
  (s.messages.val.map (fun m => m.fields.val.length)).sum

def schemaBudget (s : Schema) : Nat := s.messages.val.length + schemaFields s

private def Preserved (s t : Schema) : Prop :=
  t.tags = s.tags ∧ t.core_client = s.core_client ∧ t.extension_package = s.extension_package

private theorem Preserved.refl {s} : Preserved s s := ⟨rfl,rfl,rfl⟩

private theorem Preserved.then {s t u} (p : Preserved s t) (q : Preserved t u) : Preserved s u :=
  ⟨q.1.trans p.1,q.2.1.trans p.2.1,q.2.2.trans p.2.2⟩

private def Unchanged (s t : Schema) : Prop := Preserved s t ∧ schemaBudget t = schemaBudget s

private theorem enum_budget {p b r n s t} (h : Enums p b r n s (.Ok t)) : Unchanged s t := by
  obtain ⟨_,_,h⟩ := Then.ok h
  refine SchemaRules.Goes.keeps (fun _ => Unchanged s) (fun _ _ _ _ inv step => ?_) ⟨.refl,rfl⟩ h
  obtain ⟨_,_,_,_,step⟩ := SchemaRules.Then.ok step
  obtain ⟨_,_,step⟩ := SchemaRules.Then.ok step
  obtain ⟨_,_,step⟩ := SchemaRules.Then.ok step
  obtain ⟨_,_,step⟩ := SchemaRules.Then.ok step
  obtain ⟨_,_,_,_,eq⟩ := SchemaRules.Then.ok step
  cases eq; exact inv

private theorem extension_budget {i p b q r n s t} (h : Extensions i p b q r n s (.Ok t)) :
    Unchanged s t := by
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  refine SchemaRules.Goes.keeps (fun _ => Unchanged s) (fun _ _ _ _ inv step => ?_) ⟨.refl,rfl⟩ h
  obtain ⟨_,_,_,_,step⟩ := SchemaRules.Then.ok step
  obtain ⟨_,_,_,_,eq⟩ := SchemaRules.Then.ok step
  cases eq; exact inv

private theorem service_budget {i p r s t} (h : Services i p r s (.Ok t)) : Unchanged s t := by
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  refine SchemaRules.Goes.keeps (fun _ => Unchanged s) (fun _ _ _ _ inv step => ?_) ⟨.refl,rfl⟩ h
  obtain ⟨_,_,_,_,step⟩ := SchemaRules.Then.ok step
  obtain ⟨_,_,step⟩ := SchemaRules.Then.ok step
  obtain ⟨_,_,step⟩ := SchemaRules.Then.ok step
  obtain ⟨_,_,_,_,eq⟩ := SchemaRules.Then.ok step
  cases eq; exact inv

private theorem fields_budget {base p r v} (h : Fields base p r (.Ok v)) :
    v.val.length ≤ allCostAt (tag 2) r.fields.val := by
  rcases h with ⟨_,bad⟩ | ⟨_,h⟩
  · cases bad
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨ds,kids,h⟩ := SchemaRules.Then.ok h
  have inv := SchemaRules.Goes.keeps
    (fun xs acc => acc.val.length + xs.length ≤ ds.val.length)
    (fun d xs acc next small step => ?_) (by simp) h
  · exact Nat.le_trans inv (kids_count kids)
  obtain ⟨_,_,step⟩ := SchemaRules.Then.ok step
  obtain ⟨_,_,step⟩ := SchemaRules.Then.ok step
  rcases step with ⟨_,bad⟩ | ⟨_,_,grown,eq⟩
  · cases bad
  cases eq
  rw [grown]; simp at small ⊢; omega

private theorem message_budget {file base p depth s t d} (h : MessageDecl file base p depth s d (.Ok t)) :
    Preserved s.1 t.1 ∧ schemaBudget t.1 + levelBudget t.2.val ≤
      schemaBudget s.1 + levelBudget s.2.val + declBudget d := by
  rcases h with ⟨_,bad⟩ | ⟨_,h⟩
  · cases bad
  obtain ⟨_,_,_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨fields,raw,h⟩ := SchemaRules.Then.ok h
  obtain ⟨waiting,nest,h⟩ := SchemaRules.Then.ok h
  obtain ⟨initial,enums,h⟩ := SchemaRules.Then.ok h
  obtain ⟨last,ext,_,added,eq⟩ := SchemaRules.Then.ok h
  cases eq
  obtain ⟨e1,b1⟩ := enum_budget enums
  obtain ⟨e2,b2⟩ := extension_budget ext
  refine ⟨e1.then e2,?_⟩
  have fs := fields_budget raw
  have nested := nested_budget nest
  have split := allCostAt_disjoint_add (a := tag 2) (b := tag 3) (by decide) d.record.fields.val
  simp only [schemaBudget,schemaFields,declBudget,added,List.length_append,
    List.length_singleton,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at b1 b2 ⊢
  omega

private theorem level_budget {file base p depth s ds t waiting}
    (h : Level file base p depth s ds (.Ok (t,waiting))) :
    Preserved s t ∧ schemaBudget t + levelBudget waiting.val ≤ schemaBudget s + levelBudget ds := by
  have inv := SchemaRules.Goes.keeps
    (fun xs acc => Preserved s acc.1 ∧ schemaBudget acc.1 + levelBudget acc.2.val + levelBudget xs ≤
      schemaBudget s + levelBudget ds)
    (fun d xs acc next inv step => ?_) ⟨.refl,by simp [alloc.vec.Vec.new,levelBudget_nil]⟩ h
  · simpa [levelBudget_nil] using inv
  obtain ⟨pr,paid⟩ := message_budget step
  refine ⟨inv.1.then pr,?_⟩
  rw [levelBudget_cons] at inv; omega

private theorem levels_budget {file base p depth s ds o}
    (h : Levels file base p depth s ds o) :
    ∀ t, o = .Ok t → Preserved s t ∧ schemaBudget t ≤ schemaBudget s + levelBudget ds := by
  induction h with
  | nil => intro _ eq; cases eq; exact ⟨.refl,by simp [levelBudget_nil]⟩
  | err => intro _ eq; cases eq
  | next level _ ih =>
    intro t eq
    obtain ⟨first,paid⟩ := level_budget level
    obtain ⟨later,rest⟩ := ih t eq
    exact ⟨first.then later, Nat.le_trans rest paid⟩

private theorem file_budget {s bytes t} (h : FileDecl s bytes (.Ok t)) :
    Preserved s t ∧ schemaBudget t ≤ schemaBudget s + bytes.val.length := by
  obtain ⟨r,parse,h⟩ := SchemaRules.Then.ok h
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  rcases h with ⟨_,bad⟩ | ⟨_,⟨_,metaFile⟩ | ⟨_,h⟩⟩
  · cases bad
  · obtain ⟨_,_,_,_,eq⟩ := SchemaRules.Then.ok metaFile
    cases eq; exact ⟨.refl,Nat.le_add_right _ _⟩
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨_,_,h⟩ := SchemaRules.Then.ok h
  obtain ⟨typed,types,h⟩ := SchemaRules.Then.ok h
  obtain ⟨result,services,_,_,eq⟩ := SchemaRules.Then.ok h
  cases eq
  obtain ⟨_,enums,types⟩ := SchemaRules.Then.ok types
  obtain ⟨_,ext,types⟩ := SchemaRules.Then.ok types
  obtain ⟨_,nest,levels⟩ := SchemaRules.Then.ok types
  obtain ⟨e1,b1⟩ := enum_budget enums
  obtain ⟨e2,b2⟩ := extension_budget ext
  obtain ⟨e3,b3⟩ := levels_budget levels _ rfl
  obtain ⟨e4,b4⟩ := service_budget services
  have children := nested_budget nest
  simp only [alloc.vec.Vec.new,levelBudget_nil] at children
  have limit := Nat.le_trans (allCostAt_le_allCost (tag 4) _) (parse_cost parse).2
  refine ⟨((e1.then e2).then e3).then e4,?_⟩
  change schemaBudget result ≤ _
  omega

private theorem set_budget {fs : List wire.Field} {s t : Schema}
    (h : Goes SetField (fun s => Pick (Complete s.files.val) (Ok s) (Refuse .InvalidImport)) s fs (.Ok t)) :
    Preserved s t ∧ schemaBudget t ≤ schemaBudget s + allCost fs := by
  induction fs generalizing s with
  | nil =>
    cases h with
    | nil stop =>
      rcases stop with ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq
      exact ⟨.refl,Nat.le_add_right _ _⟩
  | cons f fs ih =>
    cases h with
    | @on _ _ _ _ _ step tail =>
      obtain ⟨pr,paid⟩ := ih tail
      rw [allCost_cons]
      obtain ⟨number,value⟩ := f
      cases value with
      | Bytes data =>
        rcases step with ⟨_,file⟩ | ⟨_,eq⟩
        · obtain ⟨first,cost⟩ := file_budget file
          exact ⟨first.then pr,by simp [fieldCost]; omega⟩
        · cases eq; exact ⟨pr,by omega⟩
      | _ => cases step; exact ⟨pr,by omega⟩

theorem declared_budget {bytes tags s} (h : Declares bytes tags (.Ok s)) :
    s.tags = tags ∧ s.core_client = false ∧ s.extension_package = Str.ofBytes [] ∧
    bytes.val.length ≤ 16777216 ∧ schemaBudget s ≤ bytes.val.length := by
  obtain ⟨_,parse,decl⟩ := SchemaRules.Then.ok h
  obtain ⟨pr,cost⟩ := set_budget decl
  obtain ⟨most,paid⟩ := parse_cost parse
  exact ⟨pr.1,pr.2.1,pr.2.2,most,Nat.le_trans (by simpa [schemaBudget,schemaFields] using cost) paid⟩

theorem schema_decode_budget_le {tags} {bytes : Slice Std.U8} {schema : Schema}
    (h : descriptor.schema.Schema.decode bytes tags = .ok (.Ok schema)) :
    bytes.val.length ≤ 16777216 ∧
      schema.messages.val.length + schemaFields schema ≤ bytes.val.length :=
  (declared_budget ((decode_exact ..).mp h)).2.2.2


/-- Combining `schema_decode_budget_le` with `ShapeBound`: every resource's
    writer guard shape has at most `bytes.val.length` messages and at most
    `bytes.val.length` total members (hence at most 16,777,216 each). -/
theorem shape_bounds_of_decode {tags} {bytes : Slice Std.U8} {schema : descriptor.schema.Schema}
    {resource : descriptor.Resource} {sh : descriptor.Shape}
    (hdec : descriptor.schema.Schema.decode bytes tags = .ok (.Ok schema))
    (hsh : descriptor.field_guards.shape schema resource = .ok (.Ok sh)) :
    bytes.val.length ≤ 16777216 ∧
      sh.messages.val.length ≤ bytes.val.length ∧
      (sh.messages.val.map (fun ms => ms.val.length)).sum ≤ bytes.val.length := by
  have hcap := (schema_decode_budget_le hdec).1
  have htot := (schema_decode_budget_le hdec).2
  have hlen := shape_length hsh
  have hmem := shape_members hsh
  refine ⟨hcap, ?_, ?_⟩
  · exact Nat.le_trans hlen (Nat.le_trans (Nat.le_add_right _ _) htot)
  · exact Nat.le_trans hmem (Nat.le_trans (Nat.le_add_left _ _) htot)

#print axioms schema_decode_budget_le
#print axioms shape_bounds_of_decode

end AuthzProof.SchemaTotalBound
