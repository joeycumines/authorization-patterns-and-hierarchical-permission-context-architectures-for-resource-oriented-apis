module
public import AuthzProof.GatewayTemplateFull

/-! Brace-branch scaffold for `request.parse_gateway_template_part`.

This file currently contains the compiled slice helper and the exact
component form of `BraceOutcome`.  The generated parser branch comparison is
isolated below as the remaining proof target. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
open AuthzProof.GatewaySchemaTotal
open AuthzProof.GatewaySchemaComplete
open AuthzProof.GatewaySchemaParseFull
open AuthzProof.GatewaySchemaParseExact
open AuthzProof.GatewaySchemaParseFinal
open AuthzProof.GatewayTemplateExact
open AuthzProof.GatewayTemplateProof
open AuthzProof.GatewayTemplateMain
open AuthzProof.GatewayTemplateFull
namespace AuthzProof.GatewayTemplateBrace

private theorem slice_eq_of_val_eq {α : Type} {a b : Slice α}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [Slice.mk.injEq]
  exact h

private theorem uscalar_eq_of_val_eq {t : UScalarTy} {a b : UScalar t}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [UScalar.mk.injEq]
  exact h

private theorem gatewayField_eq_of_val_eq {f g : request.GatewayField}
    (hn : f.name.val = g.name.val) (hp : f.path.val = g.path.val) : f = g := by
  cases f with | mk fn fp =>
  cases g with | mk gn gp =>
  simp only [request.GatewayField.mk.injEq]
  exact ⟨slice_eq_of_val_eq hn, slice_eq_of_val_eq hp⟩

/-- The generated part slice is exactly `PartList stem start finish`, using the
checked subtraction `finish - start`. -/
theorem template_part_slice_exact
    (stem : Slice Std.U8) (start finish : Std.Usize)
    (hstart : start.val ≤ finish.val)
    (hfinish : finish.val ≤ stem.val.length) :
    ∃ (left tail part leftover : Slice Std.U8) (off : Std.Usize),
      core.slice.Slice.split_at stem start = .ok (left, tail) ∧
      finish - start = Result.ok off ∧
      off.val = finish.val - start.val ∧
      core.slice.Slice.split_at tail off = .ok (part, leftover) ∧
      tail.val = stem.val.drop start.val ∧
      part.val = PartList stem start finish := by
  have hstartLe : start.val ≤ stem.val.length := Nat.le_trans hstart hfinish
  obtain ⟨left, tail, hsplit1, _, htailVal⟩ :=
    DottedPathFull.split_at_val_exact stem start hstartLe
  have hsubSafe : finish.val - start.val < UScalarTy.Usize.size := by
    have := finish.bound; omega
  let off : Std.Usize := ⟨finish.val - start.val, hsubSafe⟩
  have hsub : finish - start = Result.ok off := by
    have h := UScalar.sub_of_le finish start hstart
    rw [h]
  have hoffVal : off.val = finish.val - start.val := rfl
  have hoffLe : off.val ≤ tail.val.length := by
    rw [htailVal, List.length_drop, hoffVal]
    omega
  obtain ⟨part, leftover, hsplit2, hpartVal, _⟩ :=
    DottedPathFull.split_at_val_exact tail off hoffLe
  have hpartEq : part.val = PartList stem start finish := by
    rw [hpartVal, htailVal, hoffVal]
    rfl
  exact ⟨left, tail, part, leftover, off, hsplit1, hsub, hoffVal, hsplit2,
    htailVal, hpartEq⟩

/-- Once the brace prefix facts are fixed, `BraceOutcome` is exactly the
first-`=` split's empty-tail / colon-path outcome disjunction, with uniqueness
of the split and snake conversion eliminating the existential witnesses. -/
theorem braceOutcome_iff_of_components
    {p inside : List Std.U8} {field : Option request.GatewayField}
    {first last : Std.U8} {before after : List Std.U8} {name1 : name.Text}
    (hlen : p.length ≥ 2)
    (hhead : p.head? = some first) (hfirst : first.val = 123)
    (hlast : p.getLast? = some last) (hlastv : last.val = 125)
    (hinside : inside = (p.drop 1).take (p.length - 2))
    (hsplit : FirstEqSplit inside before after)
    (hsnake : SnakeListSpec before name1)
    (hgood : DottedPathFull.GoodSegments (DottedPathFull.SplitDots before) false)
    (hname : name1.val ≠ []) :
    BraceOutcome p field ↔
      ((after = [] ∧
          ∃ f : request.GatewayField,
            field = some f ∧ f.name = name1 ∧
              f.path.val = [request.GatewaySegment.Single]) ∨
        (∃ tail : List Std.U8,
          after = (⟨61, by decide⟩ : Std.U8) :: tail ∧
          ∃ o : Option (alloc.vec.Vec request.GatewaySegment),
            PathExact.GatewayPathSpec (listSlice tail) o ∧
            match o with
            | none => field = none
            | some v =>
                ∃ f : request.GatewayField,
                  field = some f ∧ f.name = name1 ∧ f.path = v)) := by
  constructor
  · intro hb
    unfold BraceOutcome at hb
    rcases hb with ⟨_, ⟨_, _, _⟩, ⟨_, _, _⟩,
      before', after', name1', hsplit', hsnake', _, _, hcase'⟩
    have hsplitTarget : FirstEqSplit ((p.drop 1).take (p.length - 2))
        before after := by
      rw [← hinside]
      exact hsplit
    obtain ⟨hbefore, hafter⟩ := FirstEqSplit_unique hsplitTarget hsplit'
    have hnameEq : name1' = name1 := by
      rw [← hbefore] at hsnake'
      exact (SnakeListSpec_unique hsnake hsnake').symm
    rw [← hafter, hnameEq] at hcase'
    exact hcase'
  · intro hcase
    unfold BraceOutcome
    dsimp only
    refine ⟨hlen, ⟨first, hhead, hfirst⟩, ⟨last, hlast, hlastv⟩, ?_⟩
    refine ⟨before, after, name1, ?_, hsnake, hgood, hname, hcase⟩
    rw [← hinside]
    exact hsplit

end AuthzProof.GatewayTemplateBrace
