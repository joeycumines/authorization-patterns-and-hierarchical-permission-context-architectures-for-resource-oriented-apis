module
public import AuthzProof.EtagAppend

/-! §3.7. Every target variant, requirement condition, hoisted field,
    partial-success mode and chosen item identifier is represented. -/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.CatalogExtraLaws server.etag
namespace AuthzProof.Etag

private theorem text_pos (s : Str) : 1 ≤ (lenPrefixed s.bytes.val).length := lenPrefixed_length_pos _

theorem strings (v : Buffer) (ts : Slice Str) :
    Appends v (push_etag_binding_loop0 v ts ⟨0,by decide⟩)
      (ts.val.flatMap fun t => lenPrefixed t.bytes.val) := by
  refine encodes ts (fun t => lenPrefixed t.bytes.val)
    (fun p => push_etag_binding_loop0.body ts p.1 p.2) ?_ ?_ v
  · intro w i stop;simp [push_etag_binding_loop0.body,alloc.vec.Vec.len,stop]
  intro w i j x lt here next
  simp only [push_etag_binding_loop0.body,alloc.vec.Vec.len,lt,ite_true,
    alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,at_index here,bind_ok,alloc.string.String.as_bytes]
  exact result (string _ x) (fun _ => by rw [next];rfl)

theorem binding (v : Buffer) (b : descriptor.Binding) :
    Appends v (push_etag_binding v b) (bindingSpec b) := by
  simp only [push_etag_binding,bindingSpec,List.append_assoc,alloc.string.String.as_bytes,bind_ok]
  cases b.target <;> simp only [bindingTargetSpec,List.append_assoc] <;>
    refine more (single _ _) (fun _ => ?_)
  case' Resource => refine more (string _ _) (fun _ => ?_)
  case' Parent => refine more (string _ _) (fun _ => ?_)
  case' ParentOf => refine more (string _ _) (fun _ => ?_)
  all_goals
    refine more (patterns _ _) (fun _ => ?_)
    cases b.per_item <;>
      exact more (single _ _) fun _ => count b.wildcard_variables (charged text_pos)
        fun _ => more (single _ _) fun _ => more (strings _ _) fun _ => single _ _

theorem address (v : Buffer) (a : Option descriptor.Address) :
    Appends v (push_etag_address v a) (addressSpec a) := by
  cases a with
  | none => exact single _ _
  | some a =>
    simp only [push_etag_address,addressSpec,List.append_assoc,alloc.string.String.as_bytes,bind_ok]
    refine more (single _ _) (fun _ => ?_)
    cases a.operation <;> exact more (single _ _) fun _ => more (string _ _) fun _ => binding _ _

theorem disposition (v : Buffer) (d : descriptor.Disposition) :
    Appends v (push_etag_disposition v d) (dispositionSpec d) := by
  cases d <;> first | exact single _ _ | exact more (single _ _) (fun _ => string _ _)

theorem item_filter (v : Buffer) (p : Option descriptor.Permission) :
    Appends v (push_etag_item_filter v p) (itemFilterSpec p) := by
  cases p <;> first | exact single _ _ | exact more (single _ _) (fun _ => permission _ _)

private theorem requirement_list (v : Buffer) (rs : Slice descriptor.Requirement) :
    Appends v (push_etag_requirements_loop v rs ⟨0,by decide⟩) (rs.val.flatMap requirementSpec) := by
  refine encodes rs requirementSpec (fun p => push_etag_requirements_loop.body rs p.1 p.2) ?_ ?_ v
  · intro w i stop;simp [push_etag_requirements_loop.body,stop]
  intro w i j x lt here next
  simp only [push_etag_requirements_loop.body,lt,ite_true,at_index here,bind_ok,
    requirementSpec,List.append_assoc,alloc.string.String.as_bytes]
  refine more (permission _ _) (fun _ => more (binding _ _) (fun _ => ?_))
  cases x.condition with
  | none => exact result (single _ _) (fun _ => by rw [next];rfl)
  | some c => exact more (single _ _) fun _ => result (string _ c) (fun _ => by rw [next];rfl)

theorem requirements (v : Buffer) (rs : Slice descriptor.Requirement) :
    Appends v (push_etag_requirements v rs) (requirementsSpec rs) := by
  simp only [push_etag_requirements,requirementsSpec,List.append_assoc]
  exact count rs (charged requirementSpec_length_pos) fun _ =>
    more (single _ _) fun _ => more (requirement_list _ _) fun _ => single _ _

theorem batch (v : Buffer) (b : Option descriptor.Batch) :
    Appends v (push_etag_batch v b) (batchSpec b) := by
  cases b with
  | none => exact single _ _
  | some b =>
    simp only [push_etag_batch,batchSpec,List.append_assoc,alloc.string.String.as_bytes,bind_ok]
    refine more (single _ _) fun _ => more (string _ _) (fun _ => ?_)
    cases b.parent
    case' none => refine more (single _ _) (fun _ => ?_)
    case' some =>
      simp only [List.append_assoc]
      refine more (single _ _) (fun _ => more (binding _ _) (fun _ => ?_))
    all_goals
      refine count b.hoisted (charged text_pos) (fun _ => more (single _ _)
        (fun _ => more (strings _ _) (fun _ => more (single _ _) (fun _ => ?_))))
      cases b.partial <;> refine more (single _ _) (fun _ => ?_)
      all_goals
        cases b.item_id with
        | none => exact more (single _ _) (fun _ => string _ _)
        | some _ =>
          simp only [List.append_assoc]
          exact more (single _ _) (fun _ => more (string _ _) (fun _ => string _ _))

private theorem key_list (v : Buffer) (keys : Slice descriptor.Key) :
    Appends v (push_etag_keys_loop v keys ⟨0,by decide⟩) (keys.val.flatMap keySpec) := by
  refine encodes keys keySpec (fun p => push_etag_keys_loop.body keys p.1 p.2) ?_ ?_ v
  · intro w i stop;simp [push_etag_keys_loop.body,stop]
  intro w i j x lt here next
  simp only [push_etag_keys_loop.body,lt,ite_true,at_index here,bind_ok,keySpec]
  exact more (permission _ _) fun _ => result (patterns _ _) (fun _ => by rw [next];rfl)

theorem keys (v : Buffer) (xs : Slice descriptor.Key) :
    Appends v (push_etag_keys v xs) (keysSpec xs) := by
  have pos (k : descriptor.Key) : 1 ≤ (keySpec k).length := by
    rw [keySpec,List.length_append];exact Nat.le_trans (permissionSpec_length_pos _) (Nat.le_add_right ..)
  simp only [push_etag_keys,keysSpec,List.append_assoc]
  exact more (single _ _) fun _ => count xs (charged pos) fun _ =>
    more (single _ _) fun _ => more (key_list _ _) fun _ => single _ _

private theorem resource_list (v : Buffer) (rs : Slice descriptor.Resource) :
    Appends v (push_etag_resources_loop v rs ⟨0,by decide⟩) (rs.val.flatMap resourceSpec) := by
  refine encodes rs resourceSpec (fun p => push_etag_resources_loop.body rs p.1 p.2) ?_ ?_ v
  · intro w i stop;simp [push_etag_resources_loop.body,stop]
  intro w i j x lt here next
  simp only [push_etag_resources_loop.body,lt,ite_true,at_index here,bind_ok,
    resourceSpec,List.append_assoc,alloc.string.String.as_bytes]
  iterate 6 refine more (string _ _) (fun _ => ?_)
  exact result (patterns _ _) (fun _ => by rw [next];rfl)

theorem resources (v : Buffer) (rs : Slice descriptor.Resource) :
    Appends v (push_etag_resources v rs) (resourcesSpec rs) := by
  have pos (r : descriptor.Resource) : 1 ≤ (resourceSpec r).length := by
    have := text_pos r.resource_type
    simp only [resourceSpec,List.length_append];omega
  simp only [push_etag_resources,resourcesSpec,List.append_assoc]
  exact more (single _ _) fun _ => count rs (charged pos) fun _ =>
    more (single _ _) fun _ => more (resource_list _ _) fun _ => single _ _

#print axioms batch
#print axioms resources
#print axioms requirements
end AuthzProof.Etag
