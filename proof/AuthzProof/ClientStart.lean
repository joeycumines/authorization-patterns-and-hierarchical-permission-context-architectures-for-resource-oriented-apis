module
public import AuthzProof.InterpretReads

/-! §§4.2, 4.4. Loading descriptors for advice uses the same declaration
    rules as serving, with conservative local-method fallback and an
    explicit feature level. No client starts with evidence or a floor. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ClientStart
open Gives SchemaRules

abbrev Reply := core.result.Result client.Client client.ClientError

def Initial (c : descriptor.Catalog) (session : Str) (retention : client.Retention) : Reply → Prop :=
  Pick (c.service = none) (· = .Err .NoService) <|
  Pick (session.bytes.val = []) (· = .Err .EmptySession)
    (· = .Ok ⟨c,session,retention,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,none,none,none,alloc.vec.Vec.new _⟩)

def Advisory (bytes : Slice Std.U8) (service : Str) (tags : descriptor.extensions.AuthzExtensions)
    (features : client.Features) (session : Str) (retention : client.Retention) (out : Reply) : Prop :=
  let lite := match features with | .Core => true | .FieldGuards => false
  ∃ answer, CatalogMeaning MethodReaders bytes service tags true lite answer ∧
    match answer with
    | .Err e => out = .Err (.Descriptors e)
    | .Ok c => Initial c session retention out

theorem api_service (c : descriptor.Catalog) :
    descriptor.Catalog.api_service c = .ok c.service := by
  unfold descriptor.Catalog.api_service;cases c.service <;> rfl

theorem initial (c : descriptor.Catalog) (session : Str) (retention : client.Retention) :
    Gives Eq (client.Client.new c session retention) (Initial c session retention) := by
  unfold client.Client.new Initial
  refine known (api_service c) (pick_iff (by cases c.service <;> simp [core.option.Option.is_none])
    (fun _ => ret rfl) (fun _ => ?_))
  exact known (textIsEmpty session) (pick_known (fun _ => ret rfl) (fun _ => ret rfl))

theorem from_descriptors (bytes : Slice Std.U8) (service : Str) (tags features session retention) :
    Gives Eq (client.Client.from_descriptors bytes service tags features session retention)
      (Advisory bytes service tags features session retention) := by
  unfold client.Client.from_descriptors Advisory
  cases features <;> refine known rfl (bind_fact (catalog_gives bytes service tags true _)
    (fun answer _ => ?_))
  all_goals cases answer with
    | Err _ => exact ret rfl
    | Ok c => exact initial c session retention

#print axioms from_descriptors
end AuthzProof.ClientStart
