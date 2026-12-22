module
public import AuthzProof.EtagRecords

/-! §4.5. The writer encoding covers the entire breadth-first message
    graph, including back edges. A child index refers to a row, never a
    depth or a count of fields. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
open AuthzProof.CatalogExtraLaws server.etag
namespace AuthzProof.Etag

abbrev Row := Slice descriptor.WriteField

def FitsChild (field : descriptor.WriteField) : Prop :=
  ∀ i, field.child = some i → i.val + 21 ≤ UScalarTy.Usize.size

def FitsRows (rows : List Row) := ∀ row ∈ rows, ∀ field ∈ row.val, FitsChild field

private theorem iterates {α : Type} (step : α → Octets)
    (body : Iter α × Buffer → Result (ControlFlow (Iter α × Buffer) Buffer))
    (P : α → Prop)
    (stop : ∀ v, body (⟨[]⟩,v) = .ok (.done v))
    (turn : ∀ x xs v, P x → Emits v (body (⟨x::xs⟩,v)) (step x) (fun w => .cont (⟨xs⟩,w)))
    (xs : List α) (v : Buffer) (fit : ∀ x ∈ xs, P x) :
    Appends v (loop body (⟨xs⟩,v)) (xs.flatMap step) := by
  intro cap
  induction xs generalizing v with
  | nil => exact ⟨v,(Runs.done (stop v)).iterate_eq (Nat.le_refl _),by simp⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append] at cap
    obtain ⟨w,go,eq⟩ := turn x xs v (fit x List.mem_cons_self) (by omega)
    obtain ⟨t,run,code⟩ := ih w (fun y hy => fit y (List.mem_cons_of_mem _ hy))
      (by rw [eq,List.length_append];omega)
    refine ⟨t,?_,by rw [code,eq,List.flatMap_cons,List.append_assoc]⟩
    change iterate body (xs.length+1+1) _ = _
    rw [iterate,go];exact run

set_option maxHeartbeats 900000 in
theorem member (v : Buffer) (f : descriptor.WriteField) (fit : FitsChild f) :
    Appends v (push_etag_member v f) (writerFieldSpec f) := by
  simp only [push_etag_member,writerFieldSpec,alloc.string.String.as_bytes,bind_ok,List.append_assoc]
  refine more (string _ _) (fun _ => ?_)
  cases f.collection <;> refine more (single _ _) (fun _ => ?_)
  all_goals
    cases f.excluded <;> refine more (single _ _) (fun _ => ?_)
    all_goals
      cases eq : f.child
      case' none => refine more (single _ _) (fun _ => ?_)
      case' some i =>
        simp only [childSpec,List.append_assoc]
        refine more (single _ _) (fun _ =>
          more (decimal _ i (fit i eq)) (fun _ => more (single _ _) (fun _ => ?_)))
    all_goals
      cases f.oneof
      case' none => refine more (single _ _) (fun _ => ?_)
      case' some name =>
        simp only [List.append_assoc]
        refine more (single _ _) (fun _ => more (string _ name) (fun _ => ?_))
    all_goals
      cases f.guard with
      | none => exact single _ _
      | some _ => exact more (single _ _) fun _ => permission _ _

theorem row (v : Buffer) (xs : Row) (fit : ∀ f ∈ xs.val, FitsChild f) :
    Appends v (push_etag_writer_loop0_loop0 ⟨xs.val⟩ v) (xs.val.flatMap writerFieldSpec) := by
  refine iterates writerFieldSpec (fun p => push_etag_writer_loop0_loop0.body p.1 p.2)
    FitsChild (fun _ => rfl) ?_ xs.val v fit
  intro field fs out safe
  simp only [push_etag_writer_loop0_loop0.body,IteratorSliceIter.next_cons,bind_ok]
  exact result (member out field safe) (fun _ => rfl)

theorem member_pos (f : descriptor.WriteField) : 1 ≤ (writerFieldSpec f).length := by
  have := lenPrefixed_length_pos f.name.bytes.val
  simp only [writerFieldSpec,List.length_append];omega

theorem rows (v : Buffer) (xs : Slice Row) (fit : FitsRows xs.val) :
    Appends v (push_etag_writer_loop0 ⟨xs.val⟩ v) (xs.val.flatMap writerRowSpec) := by
  refine iterates writerRowSpec (fun p => push_etag_writer_loop0.body p.1 p.2)
    (fun xs => ∀ f ∈ xs.val, FitsChild f) (fun _ => rfl) ?_ xs.val v fit
  intro fields rest out safe
  simp only [push_etag_writer_loop0.body,IteratorSliceIter.next_cons,bind_ok,writerRowSpec,List.append_assoc,
    core.slice.iter.iter_eq_ok]
  exact count fields (charged member_pos) fun _ => more (single _ _) fun _ =>
    more (row _ fields safe) fun _ => result (single _ _) (fun _ => rfl)

theorem row_pos (xs : Row) : 1 ≤ (writerRowSpec xs).length := by
  simp [writerRowSpec,tag];omega

def FitsWriter (w : Option descriptor.Writer) :=
  ∀ writer, w = some writer → FitsRows writer.shape.messages.val

set_option maxHeartbeats 1200000 in
theorem writer (v : Buffer) (w : Option descriptor.Writer) (fit : FitsWriter w) :
    Appends v (push_etag_writer v w) (writerSpec w) := by
  cases w with
  | none => exact single _ _
  | some w =>
    have enough := flatMap_length_ge w.shape.messages.val writerRowSpec row_pos
    simp only [push_etag_writer,writerSpec,List.append_assoc,alloc.string.String.as_bytes,bind_ok,
      core.slice.iter.iter_eq_ok]
    cases w.operation <;> refine more (single _ _) (fun _ => ?_)
    all_goals
      cases w.upsert_declared <;>
        exact more (single _ _) fun _ => more (string _ _) fun _ => more (binding _ _) fun _ =>
          count w.shape.messages enough fun _ => rows _ _ (fit w rfl)

#print axioms writer
end AuthzProof.Etag
