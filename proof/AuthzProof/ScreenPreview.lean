module
public import AuthzProof.ScreenRanges

@[expose] public section
open Aeneas.Bounded authz
set_option linter.unusedSimpArgs false
namespace AuthzProof.Enforcement
open Grants Gives

/-- What a request says about a target the caller may not see: the same as if its name led nowhere (§4.3). -/
def Absent (c : request.Check) : request.Address := c.hidden.getD c.address

theorem absent (c : request.Check) : request.Check.absent c = .ok (Absent c) := by
  unfold request.Check.absent Absent
  cases c.hidden <;> rfl

theorem Absent.plain {c : request.Check} (seen : c.hidden = none) : Absent c = c.address := by
  simp [Absent, seen]

def ResourceTarget (t : descriptor.Target) : Prop := ∃ path, t = .Resource path

theorem resource_target (t : descriptor.Target) :
    Tests (descriptor.Target.is_resource t) (ResourceTarget t) := by
  cases t <;> simp [Tests, ResourceTarget, descriptor.Target.is_resource]

def SearchCheck (m : descriptor.Method) (c : request.Check) : Prop :=
  m.item_filter ≠ none ∧
    (∃ r, m.requirements.val.head? = some r ∧ r.binding.target = c.target ∧
      r.permission.key = c.permission.key) ∧
    ¬ ResourceTarget c.target ∧ ∃ p, c.address = .Wildcard p

private theorem key_ne (a b : Str) :
    core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString a b =
      .ok (!decide (a = b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  change (do let yes ← alloc.string.String.eq a b; pure (!yes)) = _
  rw [Lookup.equal]
  rfl

theorem search_check (m : descriptor.Method) (c : request.Check) :
    Tests (server.search_filter_check m c) (SearchCheck m c) := by
  unfold server.search_filter_check SearchCheck
  cases filter : m.item_filter with
  | none => exact ⟨false, rfl, by simp⟩
  | some filt =>
    simp only [core.option.Option.is_none, filter, Option.isNone_some, Bool.false_eq_true,
      ite_false, empty, bind_ok, Option.some_ne_none, true_and]
    cases reqs : m.requirements.val with
    | nil => exact ⟨false, by simp, by simp⟩
    | cons r rs =>
      have head : m.requirements.val[(⟨0, by decide⟩ : Std.Usize).val]? = some r := by
        rw [reqs]; rfl
      have idx := SchemaRules.index_known head
      obtain ⟨same, test, iff⟩ := SchemaRules.target_same r.binding.target c.target
      obtain ⟨isRes, check, res⟩ := resource_target c.target
      have searchIdx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.Requirement)
          m.requirements (⟨0, by decide⟩ : Std.Usize) = .ok r := by
        exact idx
      by_cases key : r.permission.key = c.permission.key <;> cases same <;> cases isRes <;>
        cases h : c.address <;>
        simp [Tests, searchIdx, test, ← iff, check, ← res, key_ne, key, List.head?]

def PointPreview (rules : List policy.Rule) (key : Str) (n : name.Name) (errors : policy.ErrorPolicy) :
    policy.Preview → Prop
  | .Refuse => Decision.Refused rules key n errors
  | .Pending => ¬ Decision.Refused rules key n errors ∧ ¬ Decision.Established rules key n
  | .Allowed => Decision.Established rules key n

theorem point_preview (rules : Slice policy.Rule) (key : Str) (n : name.Name) (errors : policy.ErrorPolicy) :
    Gives Eq (policy.preview rules key n errors) (PointPreview rules.val key n errors) := by
  obtain ⟨v, run, refused, allowed, pending⟩ := Decision.screening rules key n errors
  refine ⟨v, v, run, rfl, fun q => ?_⟩
  cases q with
  | Refuse => exact refused.symm.trans eq_comm
  | Allowed => exact allowed.symm.trans eq_comm
  | Pending => exact pending.symm.trans eq_comm

/-- Search may refuse with a public covering forbid; other wildcard
    Search checks and wildcard resource checks remain for the handler.
    A uniform parent check requires a proof over the full range. -/
def PreviewAt (m : descriptor.Method) (c : request.Check) (address : request.Address) (rules : List policy.Rule)
    (errors : policy.ErrorPolicy) (view : policy.Preview) : Prop :=
  match address with
  | .Concrete n => PointPreview rules c.permission.key n errors view
  | .Wildcard p =>
    let campaign := CoveringForbid rules c.permission.key p errors
    let all := Universal rules c.permission.key p
    match view with
    | .Refuse => (SearchCheck m c ∧ campaign) ∨
        (¬ SearchCheck m c ∧ ¬ ResourceTarget c.target ∧ ¬ all)
    | .Pending => (SearchCheck m c ∧ ¬ campaign) ∨
        (¬ SearchCheck m c ∧ ResourceTarget c.target)
    | .Allowed => ¬ SearchCheck m c ∧ ¬ ResourceTarget c.target ∧ all
  | _ => view = .Refuse

/-- What the rules settle about the target a check really has. -/
def MethodPreview (m : descriptor.Method) (c : request.Check) (rules : List policy.Rule)
    (errors : policy.ErrorPolicy) (view : policy.Preview) : Prop :=
  PreviewAt m c c.address rules errors view

theorem method_check_preview (m : descriptor.Method) (c : request.Check) (address : request.Address)
    (rs : Slice policy.Rule) (errors : policy.ErrorPolicy) :
    Gives Eq (server.method_check_preview m c address rs errors) (PreviewAt m c address rs.val errors) := by
  unfold server.method_check_preview PreviewAt
  cases address with
  | Concrete n => simpa [alloc.string.String.deref, alloc.string.String.as_str]
      using point_preview rs c.permission.key n errors
  | Wildcard p =>
    obtain ⟨search, test, searchSpec⟩ := search_check m c
    obtain ⟨isRes, resource, targetSpec⟩ := resource_target c.target
    obtain ⟨forbid, cover, forbidSpec⟩ := covering_forbid rs c.permission.key p errors
    obtain ⟨all, run, allSpec⟩ := universal rs c.permission.key p
    cases search <;> cases isRes <;> cases forbid <;> cases all <;>
      simp only [test, resource, cover, run, bind_ok, Bool.false_eq_true, ite_false, ite_true] <;>
      refine (ret rfl).same (fun q => ?_) <;> cases q <;>
      simp [← searchSpec, ← targetSpec, ← forbidSpec, ← allSpec]
  | _ => exact ret rfl

def Withheld (m : descriptor.Method) (c : request.Check) (address : request.Address)
    (bs : Slice policy.document.Boundary) : Prop :=
  match address with
  | .Wildcard p => ¬ SearchCheck m c ∧ ¬ ResourceTarget c.target ∧ PrivateBelow bs c.permission.key p
  | _ => False

theorem withheld (m : descriptor.Method) (c : request.Check) (address : request.Address)
    (bs : Slice policy.document.Boundary) :
    Tests (server.is_withheld m c address bs) (Withheld m c address bs) := by
  unfold server.is_withheld Withheld
  cases address with
  | Wildcard p =>
    obtain ⟨search, test, searchSpec⟩ := search_check m c
    obtain ⟨isRes, resource, targetSpec⟩ := resource_target c.target
    obtain ⟨privateBelow, probe, privSpec⟩ := private_below bs c.permission.key p
    cases search <;> cases isRes <;> cases privateBelow <;>
      simp [Tests, test, resource, probe, ← searchSpec, ← targetSpec, ← privSpec]
  | _ => exact ⟨false, rfl, by simp⟩

end AuthzProof.Enforcement
