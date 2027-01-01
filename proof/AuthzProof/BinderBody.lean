module
public import AuthzProof.BinaryExact
public import AuthzProof.BinderId
public import AuthzProof.Interceptor
import all AuthzProof.BinderId

/-! The binder's raw entry point (§4.3). A body must first mean a decoded
    message. An ordinary decoder refusal carries no partially bound plan. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.Binder
open Gives

abbrev BodyMeaning := descriptor.schema.Schema → descriptor.Method → Slice Std.U8 → request.Message → Prop
abbrev MessagePlan := descriptor.Method → request.Message → alias.Aliases → request.Plan → Prop

def ReadsBody (json : BodyMeaning) (s : descriptor.schema.Schema) (d : descriptor.Method)
    (call : request.Call) : request.Message → Prop :=
  match call.encoding with
  | .Protobuf => BinaryRules.Reads s d call.body.val
  | .ProtoJson => json s d call.body

def DecodedAs (reads : request.Message → Prop) : Option request.Message → Prop
  | some m => reads m
  | none => ∀ m, ¬ reads m

def PlanFor (text : TextRead) (plans : MessagePlan) (c : descriptor.Catalog) (d : descriptor.Method)
    (m : request.Message) (aliases : alias.Aliases) (plan : request.Plan) : Prop :=
  ∃ base, plans d m aliases base ∧ Finalized text c d m base plan

def BodyPlan (json : BodyMeaning) (text : TextRead) (plans : MessagePlan) (c : descriptor.Catalog) (d : descriptor.Method) (call : request.Call)
    (aliases : alias.Aliases) (out : Option request.Plan) : Prop :=
    match out with
    | none => ∀ m, ¬ ReadsBody json c.schema d call m
    | some plan => ∃ m, ReadsBody json c.schema d call m ∧ PlanFor text plans c d m aliases plan

theorem binary (s : descriptor.schema.Schema) [NameTables.Indexed s] (d : descriptor.Method) (bytes : Slice Std.U8) :
    Gives Enforcement.Decoded (request.binary.decode s d bytes)
      (DecodedAs (BinaryRules.Reads s d bytes.val)) := by
  obtain ⟨o, run, law⟩ := Triple.total (BinaryRules.decode_spec s d bytes) trivial
  cases o with
  | Ok m =>
    refine ⟨_, some m, run, .yes, ?_⟩
    intro out
    cases out with
    | none => exact ⟨fun no => (no m ((law m).mpr rfl)).elim, fun eq => by cases eq⟩
    | some n => simpa [DecodedAs] using law n
  | Err e =>
    refine ⟨_, none, run, .no, ?_⟩
    intro out
    cases out with
    | none => exact ⟨fun _ => rfl, fun _ => law⟩
    | some n => exact ⟨fun yes => (law n yes).elim, fun eq => by cases eq⟩

private theorem body_after_decode (c : descriptor.Catalog) (live : Resident c) (d : descriptor.Method)
    (aliases : alias.Aliases) (text : TextRead) (plans : MessagePlan)
    {reads : request.Message → Prop} {decode : Result (core.result.Result request.Message wire.DecodeError)}
    (decoded : Gives Enforcement.Decoded decode (DecodedAs reads))
    (bind : ∀ m, reads m →
      Gives Eq (request.bind_message_with_aliases d m aliases) (plans d m aliases))
    (real : ∀ m, reads m → ∀ base, plans d m aliases base → RealPlan base)
    (read : ∀ m, reads m → ∀ a, d.address = some a → a.operation = .Create →
      ∀ r ∈ c.resources.val, r.resource_type = a.resource_type →
      ∀ path, IdField.NameOf r.noun path →
        Gives Eq (request.row_string_or_empty m ⟨0, by decide⟩ path) (text m path)) :
    Gives Enforcement.Decoded (do
      let r ← decode
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue m => do
        let base ← request.bind_message_with_aliases d m aliases
        match d.address with
        | none => .ok (.Ok base)
        | some a => do
          let isBatch ← descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a.operation .BatchCreate
          if isBatch then
            let ty ← alloc.string.String.deref a.resource_type
            let p ← request.check_chosen_ids c ty base
            .ok (.Ok p)
          else
          let isCreate ← descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a.operation .Create
          if isCreate then
            let ty ← alloc.string.String.deref a.resource_type
            let id ← request.create_id c ty m
            let s ← alloc.string.String.deref id
            let possible ← request.can_create c ty base.target s
            if possible then .ok (.Ok { base with chosen_id := id })
            else .ok (.Ok { base with chosen_id := id, invalid := true })
          else .ok (.Ok base)
      | .Break e =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          request.Plan (core.convert.FromSame wire.DecodeError) e)
      (fun out => match out with
        | none => ∀ m, ¬ reads m
        | some plan => ∃ m, reads m ∧ PlanFor text plans c d m aliases plan) := by
  obtain ⟨r, message, run, view, meaning⟩ := decoded
  cases view with
  | no =>
    have no := (meaning none).mpr rfl
    rw [run, bind_ok]
    refine ⟨_, none, rfl, .no, ?_⟩
    intro out
    cases out with
    | none => exact ⟨fun _ => rfl, fun _ => no⟩
    | some p =>
      exact ⟨fun ⟨m, hm, _⟩ => (no m hm).elim, fun eq => by cases eq⟩
  | @yes m =>
    have yes : reads m := (meaning (some m)).mpr rfl
    obtain ⟨base, _, made, rfl, onlyBase⟩ := bind m yes
    obtain ⟨plan, _, finished, rfl, onlyPlan⟩ := finalize text c live d m base
      (real m yes base ((onlyBase _).mpr rfl)) (read m yes)
    rw [run, bind_ok]
    refine ⟨_, some plan, ?_, .yes, ?_⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, made]
      cases h : d.address with
      | none =>
        simp only [h] at finished
        change Result.ok base = Result.ok plan at finished
        rw [Result.ok.inj finished]
      | some a =>
        simp only [h] at finished
        dsimp only at finished ⊢
        have wrap := congrArg (fun x : Result request.Plan =>
          x >>= fun p => .ok (core.result.Result.Ok p : core.result.Result request.Plan wire.DecodeError)) finished
        simp only [bind_assoc, bind_ok] at wrap
        rw [← wrap]
        refine congrArg (descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a.operation .BatchCreate >>= ·)
          (funext fun b => ?_)
        split
        · simp only [bind_assoc]
        simp only [bind_assoc]
        refine congrArg (descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a.operation .Create >>= ·)
          (funext fun b => ?_)
        split <;> simp only [bind_assoc, bind_ok]
        refine congrArg (request.create_id c a.resource_type m >>= ·) (funext fun id => ?_)
        refine congrArg (request.can_create c a.resource_type base.target id >>= ·) (funext fun b => ?_)
        split <;> simp only [bind_ok]
    · intro out
      cases out with
      | none => exact ⟨fun no => (no m yes).elim, fun eq => by cases eq⟩
      | some p =>
        constructor
        · rintro ⟨n, hn, b, hb, hp⟩
          have same : some n = some m := (meaning (some n)).mp hn
          cases Option.some.inj same
          cases (onlyBase _).mp hb
          exact congrArg some ((onlyPlan _).mp hp)
        · intro eq
          cases Option.some.inj eq
          exact ⟨m, yes, base, (onlyBase _).mpr rfl, (onlyPlan _).mpr rfl⟩

theorem bind_exact_between {c : descriptor.Catalog} [NameTables.Indexed c.schema] (live : Resident c) (d : descriptor.Method)
    (call : request.Call) (aliases : alias.Aliases)
    (json : BodyMeaning) (text : TextRead) (plans : MessagePlan)
    (jsonExact : call.encoding = .ProtoJson →
      Gives Enforcement.Decoded (request.json.decode c.schema d call.body) (DecodedAs (json c.schema d call.body)))
    (bind : ∀ m, ReadsBody json c.schema d call m →
      Gives Eq (request.bind_message_with_aliases d m aliases) (plans d m aliases))
    (real : ∀ m, ReadsBody json c.schema d call m → ∀ base, plans d m aliases base → RealPlan base)
    (read : ∀ m, ReadsBody json c.schema d call m → ∀ a, d.address = some a → a.operation = .Create →
      ∀ r ∈ c.resources.val, r.resource_type = a.resource_type →
      ∀ path, IdField.NameOf r.noun path →
        Gives Eq (request.row_string_or_empty m ⟨0, by decide⟩ path) (text m path)) :
    Gives Enforcement.Decoded (request.bind_with_aliases c d call aliases)
      (BodyPlan json text plans c d call aliases) := by
  unfold request.bind_with_aliases BodyPlan ReadsBody at *
  cases h : call.encoding
  · rw [h] at bind real read
    rw [show request.decode c d call = request.binary.decode c.schema d call.body by rw [request.decode, h]]
    exact body_after_decode c live d aliases text plans (binary c.schema d call.body) bind real read
  · rw [h] at bind real read
    rw [show request.decode c d call = request.json.decode c.schema d call.body by rw [request.decode, h]]
    exact body_after_decode c live d aliases text plans (jsonExact h) bind real read

#print axioms binary
#print axioms bind_exact_between

end AuthzProof.Binder
