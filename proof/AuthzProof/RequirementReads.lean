module
public import AuthzProof.RequirementTarget

/-! §4.2. One explicit requirement. The presence of a target is distinct
    from the value of its string. Conditions on individual items have to
    select exactly the same collection as the target. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize SchemaDecodeFieldsExact

def Correlated (path : Str) (per : Bool) (cond : Option Str) (next : Ans α → Prop) : Ans α → Prop :=
  match cond with
  | none => next
  | some c => fun o =>
    ∃ container, ContainerAt c.bytes.val 0 container ∧
      (match container with
       | none => next
       | some field => Pick (per = true)
          (fun answer => ∃ target, ContainerAt path.bytes.val 0 target ∧
            (match target with
             | none => Refuse .InvalidMethodShape
             | some t => Pick (t ≠ field) (Refuse .InvalidMethodShape) next) answer)
          (Refuse .InvalidMethodShape)) o

def BoundRequirement (s : Schema) (m : Message) (rs : Vec Resource) (api : Option Str)
    (access : descriptor.AccessClass) (operation : Str) (explicit : Bool) (vars : Vec Str)
    (parent per : Bool) (cond : Option Str) (id path : Str) : Ans descriptor.Requirement → Prop :=
  Then (PatternsFor s m rs id path parent) fun ps =>
  Then (RequirementVars rs id path parent access per vars) fun _ =>
  Then (TargetKind s m path parent) fun target =>
  Then (RequirementPlural rs id api) fun plural =>
  Named plural operation fun key =>
    Ok ⟨⟨key,id,operation,access,explicit⟩,⟨target,ps,per,vars⟩,cond⟩

def TargetRequirement (s : Schema) (m : Message) (rs : Vec Resource) (api : Option Str)
    (r : Record) (access : descriptor.AccessClass) (op : Str) (vars : Vec Str) (stated field : Str)
    (root : Bool) : Ans descriptor.Requirement → Prop :=
  let parent := numberVal r (tag 9) != (⟨0,by decide⟩ : Std.U64)
  let explicit := numberVal r (tag 7) != (⟨0,by decide⟩ : Std.U64)
  Pick (parent = true ∧ (root = true ∨ field.bytes.val = [])) (Refuse .InvalidMethodShape) <|
  Then (ConditionPath s m r) fun cond =>
  Then (RequirementTarget s m root field stated parent rs api) fun (id,path,n) =>
  let per := if root then false else decide (n = ⟨1,by decide⟩)
  Correlated path per cond (BoundRequirement s m rs api access op explicit vars parent per cond id path)

def RequirementRule (s : Schema) (rs : Vec Resource) (api : Option Str) (m : Message) (r : Record) :
    Ans descriptor.Requirement → Prop :=
  Then (ClosedFields .Requirement r) fun _ =>
  Then (Access (num r (tag 1))) fun access =>
  Then (Record.StringMeaning r (tag 2)) fun op =>
  Pick (Authoring.LowerCamel op)
    (Then (Record.StringsMeaning r (tag 8)) fun vars =>
    Then (Record.StringMeaning r (tag 5)) fun stated =>
    Then (Record.StringMeaning r (tag 3)) fun field =>
    Pick (Has r (tag 3) ∧ field.bytes.val = []) (Refuse .InvalidMethodShape) <|
    let target := TargetRequirement s m rs api r access op vars stated field
    Pick (Has r (tag 4))
      (Then (Merged r (tag 4)) fun root =>
       Then (ClosedFields .ServiceRoot root) fun _ => target true)
      (target false))
    (Refuse .InvalidMethodShape)

theorem bound_requirement_small {s m rs api access op explicit vars parent per cond id path req}
    (sizes : SizedList rs)
    (h : BoundRequirement s m rs api access op explicit vars parent per cond id path (.Ok req)) :
    SmallBinding req.binding ∧ req.binding.wildcard_variables = vars := by
  obtain ⟨_,ps,h⟩ := Then.ok h
  obtain ⟨_,_,h⟩ := Then.ok h
  obtain ⟨_,_,h⟩ := Then.ok h
  obtain ⟨_,_,_,_,eq⟩ := Then.ok h
  cases eq;exact ⟨patterns_small sizes ps,rfl⟩

theorem correlated_ok {path per cond next} {x : α}
    (h : Correlated path per cond next (.Ok x)) : next (.Ok x) := by
  cases cond with
  | none => exact h
  | some c =>
    obtain ⟨_ | _,_,h⟩ := h
    · exact h
    rcases h with ⟨_,_ | _,_,h⟩ | ⟨_,bad⟩
    · cases h
    · rcases h with ⟨_,bad⟩ | ⟨_,h⟩
      · cases bad
      exact h
    cases bad

def SmallRequirement (req : descriptor.Requirement) :=
  SmallBinding req.binding ∧ req.binding.wildcard_variables.val.length ≤ 16777216

theorem requirement_small {s m rs api r req} (sizes : SizedList rs) (fit : Fit r)
    (read : RequirementRule s rs api m r (.Ok req)) : SmallRequirement req := by
  obtain ⟨_,_,read⟩ := Then.ok read
  obtain ⟨access,_,read⟩ := Then.ok read
  obtain ⟨op,_,⟨_,read⟩ | ⟨_,bad⟩⟩ := Then.ok read
  case inr => cases bad
  obtain ⟨vars,strings,read⟩ := Then.ok read
  obtain ⟨stated,_,read⟩ := Then.ok read
  obtain ⟨field,_,⟨_,bad⟩ | ⟨_,read⟩⟩ := Then.ok read
  · cases bad
  have done {root} (h : TargetRequirement s m rs api r access op vars stated field root (.Ok req)) :
      SmallRequirement req := by
    rcases h with ⟨_,bad⟩ | ⟨_,h⟩
    · cases bad
    obtain ⟨_,_,h⟩ := Then.ok h
    obtain ⟨⟨_,_,_⟩,_,h⟩ := Then.ok h
    obtain ⟨small,eq⟩ := bound_requirement_small sizes (correlated_ok h)
    refine ⟨small,?_⟩
    rw [eq]
    exact Nat.le_trans (Record.strings_bound (((texts_gives _ _).iff _).mpr strings))
      (Nat.le_trans (count_le _) fit)
  rcases read with ⟨_,read⟩ | ⟨_,read⟩
  · obtain ⟨_,_,read⟩ := Then.ok read
    obtain ⟨_,_,read⟩ := Then.ok read;exact done read
  exact done read

set_option hygiene false in
macro "finish_requirement" : tactic => `(tactic| (
  refine tries (patterns_for inputs.linked m rs _ _ _) (fun _ _ => ?_) (by passes)
  refine tries (requirement_vars rs _ _ _ _ _ vars) (fun _ _ => ?_) (by passes)
  refine tries (target_kind inputs.linked m _ _) (fun _ _ => ?_) (by passes)
  exact tries (requirement_plural room rs _) (fun plural h => known rfl
    (named_gives (key_room sizes h short) (fun _ _ => ret rfl))) (by passes)))

set_option hygiene false in
macro "bind_requirement" : tactic => `(tactic| (
  refine tries (condition_gives s m r) (fun cond _ => ?_) (by passes)
  refine tries (target_gives inputs mem _ _ _ _ sizes room) (fun triple _ => ?_) (by passes)
  obtain ⟨id,path,n⟩ := triple
  refine known rfl ?_
  cases cond with
  | none => finish_requirement
  | some c =>
    refine known rfl (bind_fact (container_gives c) (fun container _ => ?_))
    cases container with
    | none => finish_requirement
    | some name =>
      refine pick (fun _ => known rfl ?_) (fun _ => ret rfl)
      refine bind_fact (container_gives path) (fun target _ => ?_)
      cases target with
      | none => exact ret rfl
      | some _ =>
        refine known (ne_default _ _) (pick_known (fun _ => ret rfl) (fun _ => ?_))
        finish_requirement))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem requirement_gives {s : Schema} (inputs : MethodInputs s) {m} (mem : m ∈ s.messages.val)
    {r : Record} (fit : Fit r) {rs} (sizes : SizedList rs) {api} (room : ApiRoom api) :
    Gives Eq (descriptor.register.Schema.read_requirement s m r rs api) (RequirementRule s rs api m r) := by
  have := inputs.linked.indexed
  unfold descriptor.register.Schema.read_requirement RequirementRule
  refine tries (fields_give _ _) (fun _ _ => known (number_known _ _) ?_) (by passes)
  refine tries (access_gives _) (fun access _ => ?_) (by passes)
  refine tries (string_gives _ _) (fun op word => ?_) (by passes)
  have short : Short op := string_fact (((string_gives _ _).iff _).mpr word) fit.small
  refine known rfl (pick_test (Authoring.lower_camel_total op)
    (fun _ => known (number_known _ _) ?_) (fun _ => ret rfl))
  refine tries (texts_gives _ _) (fun vars _ => ?_) (by passes)
  refine tries (string_gives _ _) (fun stated _ => ?_) (by passes)
  refine tries (string_gives _ _) (fun field _ => ?_) (by passes)
  obtain ⟨present,check,iff⟩ := has_known r (tag 3)
  obtain ⟨root,rootCheck,rootIff⟩ := has_known r (tag 4)
  refine known check ?_
  cases present
  case' true =>
    refine becomes (ite_eq_left rfl) (known (textIsEmpty field) (pick_iff
      (decide_eq_true_iff.trans (and_iff_right (iff.mp rfl)).symm) (fun _ => ret rfl)
      (fun nonempty => known rootCheck ?_)))
    have nonzero : field.bytes.val ≠ [] := fun e => nonempty ⟨iff.mp rfl,e⟩
  case' false =>
    rw [pick_false (fun h => Bool.false_ne_true (iff.mpr h.1))]
    refine becomes (ite_eq_right Bool.false_ne_true) (known rootCheck ?_)
  all_goals
    cases root
    case' true =>
      rw [pick_true (rootIff.mp rfl)]
      refine becomes (ite_eq_left rfl) (tries (merged_gives _ fit) (fun root _ =>
        tries (fields_give _ root) (fun _ _ => known (number_known _ _) ?_) (by passes)) (by passes))
    case' false =>
      rw [pick_false (mt rootIff.mpr Bool.false_ne_true)]
      refine becomes (ite_eq_right Bool.false_ne_true) (known (number_known _ _) ?_)
  all_goals
    unfold TargetRequirement
    by_cases parent : (numberVal r (tag 9) != (⟨0,by decide⟩ : Std.U64)) = true
    case' neg =>
      rw [pick_false (fun h => parent h.1)]
      refine becomes (ite_eq_right parent) ?_
    case' pos =>
      refine becomes (ite_eq_left parent) ?_
      first
      | rw [pick_true ⟨parent,.inl rfl⟩];exact ret rfl
      | refine becomes (ite_eq_right Bool.false_ne_true) ?_
        first
        | rw [pick_false (by simp [nonzero])]
          refine becomes (ite_eq_right (mt decide_eq_true_iff.mp nonzero)) ?_
        | refine known (textIsEmpty field) (pick_iff
            (decide_eq_true_iff.trans (by simp [parent])) (fun _ => ret rfl) (fun _ => ?_))
  all_goals bind_requirement

#print axioms requirement_gives
#print axioms requirement_small
end AuthzProof.SchemaRules
