module
public import AuthzProof.ServiceSelection

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

abbrev Member := Std.Usize × ServiceOptions × Text × Vec Resource

/-- Same-package services share the selected resources. Other packages contribute
their own declarations only when the logical API agrees. -/
def Candidate (target : Text) (ms : Vec Member) (m : Member) (rs : List Resource) (api : Text) :=
  Then (AuthzProof.Service.ApiNameResult rs api) fun name =>
    Pick (name = some target) (Adds ms m Ok) (Ok ms)

def Sibling (p : Selection) (target : Text) (ms : Vec Member) (i : Std.Usize) (out : Ans (Vec Member)) : Prop :=
  ∃ v, p.schema.services.val[i.val]? = some v ∧
  Within p.schema v.file (fun f =>
    Then (ServiceDeclares p.schema v) fun opts =>
    Pick (f.package = p.package)
      (Candidate target ms (i, opts, f.package, alloc.vec.Vec.new _) p.resources.val opts.api)
      (Pick (opts.api.val = [])
        (Then (LocalResources p.schema f.package) fun rs =>
          Pick (rs.val = []) (Ok ms)
            (Candidate target ms (i, opts, f.package, rs) rs.val (Str.ofBytes []).bytes))
        (Pick (opts.api = target)
          (Then (LocalResources p.schema f.package) fun rs =>
            Candidate target ms (i, opts, f.package, rs) rs.val opts.api)
          (Ok ms)))) out

theorem matches_known (v : Option Text) (target : Text) :
    ∃ b, descriptor.register.option_text_matches v target = .ok b ∧ (b = true ↔ v = some target) := by
  cases v with
  | none => exact ⟨false, rfl, by simp⟩
  | some t => exact ⟨_, textEquality t target, by simp⟩

theorem candidate_gives (ms : Vec Member) (m : Member) (target api : Text) (rs : Slice Resource)
    (room : ms.val.length + 1 < UScalarTy.Usize.size) :
    Gives Settled (do
      let r ← descriptor.register.api_name rs api
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let b ← descriptor.register.option_text_matches val target
        if b then
          let w ← alloc.vec.Vec.push ms m
          .ok (.Ok (), w)
        else .ok (.Ok (), ms)
      | .Break residual =>
        let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame descriptor.RegistrationError) residual
        .ok (e, ms)) (Candidate target ms m rs.val api) := by
  refine tries (of_iff (CatalogRegisterPhases.api_name_total_exact _ _) (CatalogRegisterPhases.api_name_exact _ _))
    (fun v _ => ?_) (fun _ => ⟨_, rfl, .err⟩)
  exact pick_test (matches_known v target) (fun _ => push_gives room fun _ _ => ret .ok) (fun _ => ret .ok)

theorem sibling_gives (p : Selection) (linked : Linked p.schema) (target : Text) (ms : Vec Member)
    (i : Std.Usize) (lt : i.val < p.schema.services.val.length) (room : ms.val.length + 1 < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.push_sibling_member p.schema i p.package p.resources target ms)
      (Sibling p target ms i) := by
  have here := List.getElem?_eq_getElem lt
  have placed := linked.placed.services _ (List.getElem_mem lt)
  have file := List.getElem?_eq_getElem placed
  unfold descriptor.register.push_sibling_member Sibling
  simp only [index_known here, index_known file, bind_ok, textClone, textFrom]
  conv => arg 3; simp only [Within, here, file, Option.some.injEq, exists_eq_left']
  refine tries (service_options_give linked placed) (fun opts _ => ?_) (fun _ => ⟨_, rfl, .err⟩)
  refine known (textEquality _ _) (pick_iff (by simp) (fun _ => candidate_gives _ _ _ _ _ room) fun _ => ?_)
  refine known (textIsEmpty _) (pick_iff (by simp) (fun _ => ?_) fun _ => ?_)
  · refine tries (local_gives' linked _) (fun rs _ => ?_) (fun _ => ⟨_, rfl, .err⟩)
    exact known (empty_known _) (pick_iff (by simp) (fun _ => ret .ok) (fun _ => candidate_gives _ _ _ _ _ room))
  · refine known (textEquality _ _) (pick_iff (by simp) (fun _ => ?_) fun _ => ret .ok)
    exact tries (local_gives' linked _) (fun _ _ => candidate_gives _ _ _ _ _ room) (fun _ => ⟨_, rfl, .err⟩)

end AuthzProof.SchemaRules
