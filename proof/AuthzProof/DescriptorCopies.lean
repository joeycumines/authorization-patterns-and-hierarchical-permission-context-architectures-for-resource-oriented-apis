module
public import AuthzProof.Cover

/-! Identity of all copied service-option and resource data, including
wire order, extension payloads and identifier labels. -/
public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogReady

theorem field_same (f : wire.Field) : wire.Field.Insts.CoreCloneClone.clone f = .ok f := by
  obtain ⟨n, v⟩ := f
  have copy : ∀ v : alloc.vec.Vec Std.U8, alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v :=
    fun _ => alloc.vec.CloneVec.clone_eq_self_iff.mpr (by intros; rfl)
  cases v <;> first | rfl | skip
  simp [wire.Field.Insts.CoreCloneClone.clone, wire.Value.Insts.CoreCloneClone.clone, copy, Aeneas.Bounded.lift,
    core.clone.impls.CloneU32.clone]

theorem record_same (r : descriptor.record.Record) : descriptor.record.Record.Insts.CoreCloneClone.clone r = .ok r := by
  unfold descriptor.record.Record.Insts.CoreCloneClone.clone
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr fun f _ => field_same f]; rfl

theorem entry_same (e : descriptor.register.ImportedEntry) :
    descriptor.register.ImportedEntry.Insts.CoreCloneClone.clone e = .ok e := by
  obtain ⟨n, a, x, y⟩ := e
  unfold descriptor.register.ImportedEntry.Insts.CoreCloneClone.clone
  rw [AuthzProof.textClone]
  cases a with
  | none => rfl
  | some r =>
    simp only [core.option.Option.clone, record_same]; rfl

theorem options_same (o : descriptor.register.ServiceOptions) :
    descriptor.register.ServiceOptions.Insts.CoreCloneClone.clone o = .ok o := by
  obtain ⟨n, a, x⟩ := o
  unfold descriptor.register.ServiceOptions.Insts.CoreCloneClone.clone
  rw [AuthzProof.textClone, bind_ok, alloc.vec.CloneVec.clone_eq_self_iff.mpr fun f _ => entry_same f]; rfl

theorem copyPattern (x : domain.Pattern) : domain.Pattern.Insts.CoreCloneClone.clone x = .ok x := by
  unfold domain.Pattern.Insts.CoreCloneClone.clone
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => by cases a <;> rfl]; rfl

theorem resource_same (r : descriptor.Resource) : descriptor.Resource.Insts.CoreCloneClone.clone r = .ok r := by
  unfold descriptor.Resource.Insts.CoreCloneClone.clone
  simp only [AuthzProof.textClone, bind_ok]
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr fun x _ => copyPattern x]; rfl

end AuthzProof.CatalogReady
