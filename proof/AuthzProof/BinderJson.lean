module
public import AuthzProof.BinderMessageExact
public import AuthzProof.ProtoJsonTaskExact

/-! Binding a call in either encoding, from its body bytes to the complete plan. The JSON body law is proved,
    so the exact binding law no longer assumes anything about decoding. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.Binder
open Gives RequestPaths BindingReads

/-- What a ProtoJSON body says: the message its document's tasks build. -/
def JsonBody : BodyMeaning := fun schema method bytes m =>
  ∃ doc, JsonRules.Reads 10000 bytes.val doc ∧
    ProtoJson.DocumentOutcome schema method doc (ProtoJson.TaskMeaning schema method doc) (.Ok m)

theorem json_exact (s : descriptor.schema.Schema) [NameTables.Indexed s] (d : descriptor.Method) (bytes : Slice Std.U8) :
    Gives Enforcement.Decoded (request.json.decode s d bytes) (DecodedAs (JsonBody s d bytes)) := by
  obtain ⟨o, run, _⟩ := Triple.total (DecodedSound.json_spec s d bytes) trivial
  have law (m) : JsonBody s d bytes m ↔ o = .Ok m := by
    refine (ProtoJson.decode_accepts_iff s d bytes m).symm.trans ?_
    rw [run, Result.ok.injEq]
  cases o with
  | Ok m =>
    refine ⟨_, some m, run, .yes, fun out => ?_⟩
    cases out with
    | none => exact ⟨fun no => (no m ((law m).mpr rfl)).elim, fun eq => by cases eq⟩
    | some n => exact (law n).trans ⟨fun e => by cases e; rfl, fun e => by cases e; rfl⟩
  | Err e =>
    refine ⟨_, none, run, .no, fun out => ?_⟩
    cases out with
    | none => exact ⟨fun _ => rfl, fun _ m reads => nomatch (law m).mp reads⟩
    | some n =>
      constructor
      · intro reads
        cases (law n).mp reads
      · intro eq
        cases eq

theorem json_sound {s : descriptor.schema.Schema} [NameTables.Indexed s] {d : descriptor.Method} {bytes : Slice Std.U8}
    {m : request.Message} (reads : JsonBody s d bytes m) : Sound m := by
  obtain ⟨o, run, sound⟩ := Triple.total (DecodedSound.json_spec s d bytes) trivial
  exact sound m (Result.ok.inj (run.symm.trans ((ProtoJson.decode_accepts_iff s d bytes m).mpr reads)))

/-- What a caller supplies with a call: alias targets are canonical names, as every `name::Name` is, and any
    plan the call produces fits in the memory that holds it. -/
structure CallInput (i : FromDescriptors.Installation) (call : request.Call) (aliases : Enforcement.Mappings) :
    Prop where
  targets : PlanNames.Targets (.Verified aliases)
  live : ∀ c, FromDescriptors.Interpreted i (.Ok c) → ∀ d ∈ c.methods.val, d.rpc = call.rpc →
    ∀ p, FullBody JsonBody c d call aliases (some p) → Enforcement.PlanResident p

/-- **Binding is exact for every installation, call, encoding and body.** -/
theorem call_binding {i : FromDescriptors.Installation} {call : request.Call} {aliases : Enforcement.Mappings}
    (input : CallInput i call aliases) : Enforcement.BoundOn i (FullBody JsonBody) call aliases := by
  intro c desc live
  have facts := (SchemaRules.catalog_facts desc).2.2.2
  have := facts.indexed
  have sound (d) : call.encoding = .ProtoJson → ∀ m, JsonBody c.schema d call.body m → Sound m :=
    fun _ _ reads => json_sound reads
  constructor
  · intro _ d mem _ _ _
    obtain ⟨paths, named⟩ := catalog_method_inputs desc d mem
    exact bind_full_exact facts live d mem call (.Verified aliases) input.targets paths named JsonBody
      (fun _ => json_exact c.schema d call.body) (sound d)
  · intro _ d mem eq _ _ p bound
    obtain ⟨paths, named⟩ := catalog_method_inputs desc d mem
    have safe := bind_full_input facts live mem input.targets paths named (sound d) bound
    exact ⟨safe.operation, safe.items, safe.parent, safe.target, safe.itemTargets, input.live c desc d mem eq p bound⟩

end AuthzProof.Binder
