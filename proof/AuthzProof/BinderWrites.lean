module
public import AuthzProof.BinderReports
public import AuthzProof.GuardRules
public import AuthzProof.RequestTree

/-! The write record delivered to the handler contains the selection that
    triggered the checks. It retains the original item slot and the actual
    selected cells, including enclosing cells and implicit clears. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Triple RequestTree

abbrev WriterResult :=
  Bool × alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × alloc.vec.Vec request.WriteSelection

def Entry (w : descriptor.Writer) (i : Std.Usize) (s : guards.Selection) (r : guards.Writes) : request.WriteSelection :=
  ⟨if w.binding.per_item then some i else none, w.body, s.populated, s.masks, s.upsert,
    match w.operation with | .Replace => true | _ => false, r.fields⟩

theorem entry_cells {w : descriptor.Writer} {i : Std.Usize} {s : guards.Selection} {r : guards.Writes}
    {shared : Option (alloc.vec.Vec Str)} (meaning : GuardRules.Triggered w (s.asked shared) r) (row col : Std.Usize) :
    (row, col) ∈ (Entry w i s r).fields.val ↔
      GuardRules.Written w.operation w.shape.messages.val (s.asked shared) row.val col.val ∧
        ∃ f, GuardRules.Holds w.shape.messages.val row.val col.val f ∧ f.excluded = false :=
  meaning.mem_fields_iff row col

theorem step_records (m : request.Message) (d : descriptor.Method) (b : guards.BatchMask) (i : Std.Usize)
    (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
    (prior : alloc.vec.Vec request.WriteSelection) (aliases : alias.Aliases)
    {w : descriptor.Writer} (writer : d.writer = some w)
    {s : guards.Selection} (select : request.writer_selection m d w i = .ok s)
    {r : guards.Writes} (writes : guards.Writer.select w s b = .ok r) {out : WriterResult}
    (run : request.apply_writer_step m d b i operation items prior aliases = .ok out) :
    out.1 = r.invalid ∧ out.2.2.2.val = prior.val ++ [Entry w i s r] := by
  have standard d op := any (descriptor.Method.is_standard d op)
  have names m d w i := any (request.writer_names m d w i)
  have guards m w i up gs ns op items aliases := any (request.apply_writer_names m w i up gs ns op items aliases)
  have reserve items i := any (request.ensure_item items i)
  have update d cs := any (request.report_update d cs)
  unfold request.apply_writer_step at run
  rw [writer] at run
  dsimp only at run
  rw [select, bind_ok, writes, bind_ok] at run
  refine of_ok (P := True) (Q := fun out : WriterResult =>
    out.1 = r.invalid ∧ out.2.2.2.val = prior.val ++ [Entry w i s r]) ?_ trivial run
  returned [standard, names, guards, reserve, update] <;> simp_all [Entry]

theorem step_no_writer (m : request.Message) (d : descriptor.Method) (b : guards.BatchMask) (i : Std.Usize)
    (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
    (prior : alloc.vec.Vec request.WriteSelection) (aliases : alias.Aliases)
    (writer : d.writer = none) :
    request.apply_writer_step m d b i operation items prior aliases = .ok (false, operation, items, prior) := by
  simp [request.apply_writer_step, writer]

#print axioms entry_cells
#print axioms step_records

section Closed

private def changeOwner : descriptor.Permission :=
  ⟨pb%"widgets.setOwner", pb%"widgets.example/Widget", pb%"setOwner", .Update, false⟩

private def ownerWriter : descriptor.Writer :=
  ⟨.Replace, pb%"widget", ⟨.Root, ⟨[], by decide⟩, false, ⟨[], by decide⟩⟩,
    ⟨⟨[⟨[⟨pb%"owner", none, false, false, none, some changeOwner⟩,
      ⟨pb%"name", none, false, true, none, none⟩], by decide⟩], by decide⟩⟩, false⟩

private def replaceMethod : descriptor.Method :=
  ⟨pb%"widgets.WidgetService/UpdateWidget", pb%"widgets.UpdateWidgetRequest",
    .Requirements, .Mutating, ⟨[], by decide⟩, none, none, none, false, some ownerWriter⟩

private def emptyMessage : request.Message := ⟨⟨[⟨⟨[], by decide⟩, false⟩], by decide⟩⟩

private def noBatchMask : guards.BatchMask := ⟨false, true, ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def ownerCheck : request.Check :=
  ⟨changeOwner, .Root, pb%"widgets.setOwner", pb%"", false, false, .Concrete ⟨pb%"", ⟨[], by decide⟩⟩, none⟩

private def ownerSelection : request.WriteSelection :=
  ⟨none, pb%"widget", some ⟨[], by decide⟩, ⟨[], by decide⟩, false, true,
    ⟨[(⟨0, by decide⟩, ⟨0, by decide⟩)], by decide⟩⟩

-- Replacement selects the writable owner cell, even with no populated
-- resource body. The name cell is excluded and does not enter the selection.
private theorem replacement_reduce :
    request.apply_writer_step emptyMessage replaceMethod noBatchMask ⟨0, by decide⟩
      ⟨[], by decide⟩ ⟨[], by decide⟩ ⟨[], by decide⟩ (.Verified ⟨[], by decide⟩) =
      .ok (false, ⟨[ownerCheck], by decide⟩, ⟨[], by decide⟩, ⟨[ownerSelection], by decide⟩) := rfl

#print axioms replacement_reduce

end Closed
end AuthzProof.Binder
