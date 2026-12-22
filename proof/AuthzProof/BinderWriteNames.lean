module
public import AuthzProof.BinderBatch
public import AuthzProof.BinderVerified

/-! Names and slots read by the writer pass. A root writer gets one empty
    spelling; an item writer uses the writer's own container. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
namespace AuthzProof.Binder
open Gives Triple

abbrev ContainerRead := Str → Prop
abbrev ItemNamesRead := Str → Std.Usize → Str → alloc.vec.Vec Str → Prop

def WriterNames (m : request.Message) (w : descriptor.Writer) (i : Std.Usize)
    (container : ContainerRead) (itemNames : ItemNamesRead) (out : alloc.vec.Vec Str) : Prop :=
  match w.binding.target with
  | .Root => out.val = [Str.ofBytes []]
  | .Resource path | .Parent path | .ParentOf path =>
    if w.binding.per_item then ∃ c, container c ∧ itemNames c i path out
    else ∃ t, RootText m path t ∧ out.val = [t]

private theorem singleton (t : Str) :
    Gives Eq (alloc.vec.Vec.push (alloc.vec.Vec.new _) t) (fun o => o.val = [t]) :=
  of_total (Triple.total (push_spec (alloc.vec.Vec.new _) t) (by decide))
    (fun _ _ a b => Slice.val_inj (a.trans b.symm))

theorem writer_names (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer)
    (i : Std.Usize) (container : ContainerRead) (itemNames : ItemNamesRead)
    (container_read : Gives Eq (request.writer_container w.body) container)
    (names_read : ∀ c, container c → ∀ p, PathOf w.binding p →
      Gives Eq (request.item_values m d w.binding c i p) (itemNames c i p))
    (root_read : ∀ p, PathOf w.binding p →
      Gives Eq (request.row_string_or_empty m ⟨0, by decide⟩ p) (RootText m p)) :
    Gives Eq (request.writer_names m d w i) (WriterNames m w i container itemNames) := by
  unfold request.writer_names WriterNames
  cases target : w.binding.target
  · simp only [descriptor.Target.path, bind_ok, alloc.string.String.new]
    exact singleton _
  all_goals
    rename_i path
    have pathOf : PathOf w.binding path := by simp [PathOf, target]
    simp only [descriptor.Target.path, bind_ok]
    split
    · exact SchemaRules.bind_fact container_read (fun c hc => names_read c hc path pathOf)
    · exact SchemaRules.bind_fact (root_read path pathOf) (fun t _ => singleton t)

def PositionsFor (m : request.Message) (d : descriptor.Method) (container : Str)
    (count : Std.Usize) : Prop :=
  if ∃ cfg, d.batch = some cfg ∧ cfg.items = container then
    ∃ real, ItemCount m container real ∧ count.val = max 1 real.val
  else ItemCount m container count

theorem positions_for (m : request.Message) (d : descriptor.Method) (sound : Readable m) (container : Str)
    (utf8 : Utf8Valid container.bytes.val) (room : container.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.items_to_bind m d container) (PositionsFor m d container) := by
  unfold PositionsFor
  split
  · rename_i yes
    obtain ⟨cfg, batch, rfl⟩ := yes
    exact batch_positions d m sound.tree cfg batch utf8 room
  · rename_i no
    have count := item_count m sound.tree container utf8 room
    cases batch : d.batch with
    | none => simpa only [request.items_to_bind, batch] using count
    | some cfg =>
      have different : cfg.items ≠ container := fun eq => no ⟨cfg, batch, eq⟩
      simpa only [request.items_to_bind, batch, textEquality cfg.items container, decide_eq_false different,
        bind_ok, Bool.false_eq_true, ite_false] using count

def WriterCount (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer)
    (container : ContainerRead) (count : Std.Usize) : Prop :=
  if w.binding.per_item then ∃ c, container c ∧ PositionsFor m d c count
  else count = ⟨1, by decide⟩

theorem writer_item_count (m : request.Message) (d : descriptor.Method) (w : descriptor.Writer)
    (sound : Readable m) (container : ContainerRead)
    (container_read : Gives Eq (request.writer_container w.body) container)
    (valid : ∀ c, container c → Utf8Valid c.bytes.val ∧ c.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.writer_item_count m d w) (WriterCount m d w container) := by
  unfold request.writer_item_count WriterCount
  split
  · exact SchemaRules.bind_fact container_read fun c hc =>
      positions_for m d sound c (valid c hc).1 (valid c hc).2
  · exact ret rfl

#print axioms writer_names
#print axioms writer_item_count

end AuthzProof.Binder
