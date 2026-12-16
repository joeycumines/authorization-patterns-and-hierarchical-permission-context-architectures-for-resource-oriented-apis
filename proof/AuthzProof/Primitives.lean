module
public import Generated
public import AuthzProof.Laws
public import AuthzProof.FreshnessLaws

/-! Use-domain laws for the Aeneas bounded primitive models that did not
    already have a standalone law in `Aeneas.Bounded`: slice emptiness,
    identity copy clones, partial-equality defaults, `Try` branching,
    residual conversion, static arrays, scalar comparison/equality and
    discriminant reads. These laws concern the translated models only; the
    Rust/model correspondence and runtime resource assumptions are stated in
    `proof/README.md`. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Primitives

theorem slice_is_empty_exact (xs : Slice α) :
    core.slice.Slice.is_empty xs = .ok (decide (xs.val = [])) := by
  change Result.ok xs.val.isEmpty = _
  cases xs.val <;> rfl

theorem clone_bool (b : Bool) : core.clone.impls.CloneBool.clone b = b := rfl
theorem clone_u8 (x : Std.U8) : core.clone.impls.CloneU8.clone x = x := rfl
theorem clone_u32 (x : Std.U32) : core.clone.impls.CloneU32.clone x = x := rfl
theorem clone_u64 (x : Std.U64) : core.clone.impls.CloneU64.clone x = x := rfl

theorem trait_ne_exact (inst : core.cmp.PartialEq α β) (x : α) (y : β) :
    core.cmp.PartialEq.ne.trait_default inst x y =
      (match inst.eq x y with
       | .ok b => .ok (!b)
       | .fail e => .fail e
       | .exhausted => .exhausted) := by
  unfold core.cmp.PartialEq.ne.trait_default
  cases inst.eq x y <;> rfl

theorem shared_eq (inst : core.cmp.PartialEq α β) (x : α) (y : β) :
    core.cmp.impls.PartialEqShared.eq inst x y = inst.eq x y := rfl

theorem shared_ne (inst : core.cmp.PartialEq α β) (x : α) (y : β) :
    core.cmp.impls.PartialEqShared.ne inst x y = inst.ne x y := rfl

theorem assert_fields_default (inst : core.cmp.Eq α) (x : α) :
    core.cmp.Eq.assert_fields_are_eq.default inst x = .ok () := rfl

theorem branch_exact {α ε : Type} (r : core.result.Result α ε) :
    core.result.Result.Insts.CoreOpsTry.branch r =
      (match r with
       | .Ok x => .ok (.Continue x)
       | .Err e => .ok (.Break (.Err e))) := by
  cases r <;> rfl

theorem from_same (α : Type) (x : α) :
    (core.convert.FromSame α).from x = Result.ok x := rfl

theorem from_residual_same {α : Type} (r : core.result.Result Never α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame α) r =
      (match r with
       | .Err e => Result.ok (core.result.Result.Err e)) := by
  cases r with
  | Ok x => cases x
  | Err e => rfl

theorem array_to_slice_val {α : Type} {n : Std.Usize} (a : Array α n) :
    (Array.to_slice a).val = a.val := rfl

theorem array_make_val {α : Type} (n : Std.Usize) (xs : List α)
    (h : xs.length = n.val) :
    (Array.make n xs h).val = xs := rfl

theorem array_empty_val (α : Type) :
    (Std.Array.empty α).val = [] := rfl

theorem array_make_to_slice {α : Type} (n : Std.Usize) (xs : List α)
    (h : xs.length = n.val) :
    (Array.to_slice (Array.make n xs h)).val = xs := rfl

theorem uscalar_eq_iff {t : UScalarTy} (a b : UScalar t) :
    (a = b) ↔ a.val = b.val := ⟨fun h => congrArg UScalar.val h, UScalar.val_inj⟩

theorem uscalar_lt_iff {t : UScalarTy} (a b : UScalar t) :
    (a < b) ↔ a.val < b.val := Iff.rfl

theorem uscalar_le_iff {t : UScalarTy} (a b : UScalar t) :
    (a ≤ b) ↔ a.val ≤ b.val := Iff.rfl

theorem iscalar_eq_iff {t : IScalarTy} (a b : IScalar t) :
    (a = b) ↔ a.val = b.val := ⟨fun h => congrArg IScalar.val h, IScalar.val_inj⟩

theorem iscalar_lt_iff {t : IScalarTy} (a b : IScalar t) :
    (a < b) ↔ a.val < b.val := Iff.rfl

theorem iscalar_le_iff {t : IScalarTy} (a b : IScalar t) :
    (a ≤ b) ↔ a.val ≤ b.val := Iff.rfl

-- Discriminant reads generated for fieldless enums by `@[bounded_discriminant]`
-- map constructors to their Rust declaration order (zero-based) and derived
-- equality compares those tags exactly.

theorem access_class_read (x : descriptor.AccessClass) :
    descriptor.AccessClass.read_discriminant x =
      (match x with
       | .Read => (⟨0, by decide⟩ : Std.Isize)
       | .Create => (⟨1, by decide⟩ : Std.Isize)
       | .Update => (⟨2, by decide⟩ : Std.Isize)
       | .Delete => (⟨3, by decide⟩ : Std.Isize)
       | .Admin => (⟨4, by decide⟩ : Std.Isize)
       | .Execute => (⟨5, by decide⟩ : Std.Isize)) := by
  cases x <;> rfl

theorem access_class_eq_iff (a b : descriptor.AccessClass) :
    ∃ r, descriptor.AccessClass.Insts.CoreCmpPartialEqAccessClass.eq a b = .ok r ∧
      (r = true ↔ a = b) := by
  cases a <;> cases b <;> first
    | exact ⟨true, rfl, by simp⟩
    | exact ⟨false, rfl, by simp⟩

theorem verdict_read (x : client.Verdict) :
    client.Verdict.read_discriminant x =
      (match x with
       | .Allow => (⟨0, by decide⟩ : Std.Isize)
       | .DenyPolicy => (⟨1, by decide⟩ : Std.Isize)
       | .DenyCeiling => (⟨2, by decide⟩ : Std.Isize)
       | .Conditional => (⟨3, by decide⟩ : Std.Isize)
       | .Unloaded => (⟨4, by decide⟩ : Std.Isize)
       | .Defer => (⟨5, by decide⟩ : Std.Isize)) := by
  cases x <;> rfl

theorem verdict_eq_iff (a b : client.Verdict) :
    ∃ r, client.Verdict.Insts.CoreCmpPartialEqVerdict.eq a b = .ok r ∧
      (r = true ↔ a = b) := by
  cases a <;> cases b <;> first
    | exact ⟨true, rfl, by simp⟩
    | exact ⟨false, rfl, by simp⟩

theorem profile_read (x : context.Profile) :
    context.Profile.read_discriminant x =
      (match x with
       | .GrantShaped => (⟨0, by decide⟩ : Std.Isize)
       | .ScopedClaims => (⟨1, by decide⟩ : Std.Isize)) := by
  cases x <;> rfl

theorem fence_error_eq_iff (a b : freshness.FenceError) :
    ∃ r, freshness.FenceError.Insts.CoreCmpPartialEqFenceError.eq a b = .ok r ∧
      (r = true ↔ a = b) := by
  cases a <;> cases b <;> first
    | exact ⟨true, rfl, by simp⟩
    | exact ⟨false, rfl, by simp⟩

section
private theorem access_class_read_reduce :
    descriptor.AccessClass.read_discriminant .Update = (⟨2, by decide⟩ : Std.Isize) := rfl
private theorem verdict_eq_reduce :
    client.Verdict.Insts.CoreCmpPartialEqVerdict.eq .Allow .Defer = .ok false := rfl
end

section
private theorem slice_empty_nil_reduce :
    core.slice.Slice.is_empty (⟨[], by decide⟩ : Slice Std.U8) = .ok true := rfl
private theorem slice_empty_nonempty_reduce :
    core.slice.Slice.is_empty (⟨[⟨1, by decide⟩], by decide⟩ : Slice Std.U8) = .ok false := rfl
private theorem array_slice_reduce :
    (Array.to_slice (Array.make (⟨2, by decide⟩ : Std.Usize)
      ([⟨8, by decide⟩, ⟨9, by decide⟩] : List Std.U8) (by decide))).val.map UScalar.val =
      [8, 9] := rfl
private theorem branch_ok_reduce :
    core.result.Result.Insts.CoreOpsTry.branch (α := Std.U32) (ε := Std.U8)
      (core.result.Result.Ok (⟨7, by decide⟩ : Std.U32)) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue (⟨7, by decide⟩ : Std.U32)) := rfl
private theorem from_residual_err_reduce :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Std.U32 (core.convert.FromSame Std.U8)
      (core.result.Result.Err (⟨3, by decide⟩ : Std.U8)) =
      Result.ok (core.result.Result.Err (⟨3, by decide⟩ : Std.U8)) := rfl
end
end AuthzProof.Primitives
