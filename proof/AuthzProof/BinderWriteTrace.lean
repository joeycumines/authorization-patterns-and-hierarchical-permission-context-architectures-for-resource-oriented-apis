module
public import AuthzProof.BinderWrites
public import AuthzProof.Follow

/-! The handler receives one selection per write, in the original operation
    or item order, including writes that do not trigger any guard. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.Binder
open Triple RequestTree

abbrev SelectionRead := Std.Usize → guards.Selection → Prop

def WriteAt (w : descriptor.Writer) (shared : Option (alloc.vec.Vec Str)) (select : SelectionRead) (i : Std.Usize) (entry : request.WriteSelection) : Prop :=
  ∃ s r, select i s ∧ GuardRules.Triggered w (s.asked shared) r ∧ entry = Entry w i s r

def WriteTrace (w : descriptor.Writer) (shared : Option (alloc.vec.Vec Str)) (select : SelectionRead) (count : Nat)
    (prior out : List request.WriteSelection) : Prop :=
  ∃ added, out = prior ++ added ∧ added.length = count ∧
    ∀ j item, added[j.val]? = some item → WriteAt w shared select j item

private theorem trace_push {w shared select count prior out} (trace : WriteTrace w shared select count prior out)
    {j : Std.Usize} {item} (next : j.val = count) (write : WriteAt w shared select j item) :
    WriteTrace w shared select (count + 1) prior (out ++ [item]) := by
  obtain ⟨added, rfl, len, law⟩ := trace
  refine ⟨added ++ [item], List.append_assoc .., by simp [len], fun k v h => ?_⟩
  by_cases earlier : k.val < added.length
  · rw [List.getElem?_append_left earlier] at h
    exact law k v h
  · have atEnd := (List.getElem?_eq_some_iff.mp h).1
    rw [List.length_append, List.length_singleton] at atEnd
    have index : k = j := UScalar.val_inj (by omega)
    rw [List.getElem?_append_right (by omega), show k.val - added.length = 0 by omega] at h
    cases h
    exact index.symm ▸ write

theorem write_trace (m : request.Message) (d : descriptor.Method) (shared : Option (alloc.vec.Vec Str)) (aliases : alias.Aliases)
    (operation : alloc.vec.Vec request.Check) (items : alloc.vec.Vec request.Item)
    (prior : alloc.vec.Vec request.WriteSelection) {w : descriptor.Writer} (writer : d.writer = some w)
    (select : SelectionRead) {count : Std.Usize}
    (limits : request.writer_item_count m d w = .ok count)
    (source : ∀ i, i.val < count.val → ∀ s, request.writer_selection m d w i = .ok s → select i s)
    {b : guards.BatchMask} (read : guards.Writer.read_batch_mask w shared = .ok b)
    (guards : ∀ s r, guards.Writer.select w s b = .ok r → GuardRules.Triggered w (s.asked shared) r)
    {out : WriterResult} (run : request.apply_writer m d shared operation items prior aliases = .ok out) :
    WriteTrace w shared select count.val prior.val out.2.2.2.val := by
  let body := fun (x : alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × alloc.vec.Vec request.WriteSelection × Bool × Std.Usize) =>
    request.apply_writer_loop.body m d.rpc d.input d.disposition d.effect d.requirements d.address d.batch d.item_filter
      d.server_streaming (some w) aliases b count w.binding.per_item x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  have written (i : Std.Usize) (op : alloc.vec.Vec request.Check) (it : alloc.vec.Vec request.Item)
      (ps : alloc.vec.Vec request.WriteSelection) :
      ⦃⌜True⌝⦄ request.apply_writer_step m d b i op it ps aliases
      ⦃⇓? o => ⌜i.val < count.val →
        ∃ rec, WriteAt w shared select i rec ∧ o.2.2.2.val = ps.val ++ [rec]⌝⦄ := by
    refine partial_iff.mpr fun _ _ eval inside => ?_
    have stepRun := eval
    unfold request.apply_writer_step at eval
    rw [writer] at eval
    dsimp only at eval
    obtain ⟨s, choose, rest⟩ := Follow.passed eval
    obtain ⟨r, fields, _⟩ := Follow.passed rest
    exact ⟨Entry w i s r, ⟨s, r, source i inside s choose, guards s r fields, rfl⟩,
      (step_records m d b i op it ps aliases writer choose fields stepRun).2⟩
  have loop := loop_partial (body := body)
    (fun x => x.2.2.2.2.val ≤ count.val ∧ WriteTrace w shared select x.2.2.2.2.val prior.val x.2.2.1.val)
    (fun o => WriteTrace w shared select count.val prior.val o.2.2.2.val)
    (by
      rintro ⟨op, it, ps, bad, i⟩ ⟨le, trace⟩
      have ensure it i := any (request.ensure_item it i)
      dsimp only [body] at le trace ⊢
      unfold request.apply_writer_loop.body
      have eta : (⟨d.rpc, d.input, d.disposition, d.effect, d.requirements, d.address,
          d.batch, d.item_filter, d.server_streaming, some w⟩ : descriptor.Method) = d := by
        rw [← writer]
      simp only [eta]
      returned [written, ensure]
      all_goals first
        | (rename ¬ i < count => stop
           have stop : ¬ i.val < count.val := stop
           have same : i.val = count.val := by omega
           exact same ▸ trace)
        | (rename i < count => more
           rename UScalar.val _ = i.val + 1 => inc
           have more : i.val < count.val := more
           obtain ⟨rec, check, stored⟩ := ‹i.val < count.val → _› more
           refine ⟨by omega, ?_⟩
           rw [inc, stored]
           exact trace_push trace rfl check))
    (operation, items, prior, false, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, [], by simp, rfl, by simp⟩
  unfold request.apply_writer at run
  rw [writer] at run
  dsimp only at run
  rw [limits, bind_ok, read, bind_ok] at run
  exact of_ok loop trivial run

#print axioms write_trace

end AuthzProof.Binder
