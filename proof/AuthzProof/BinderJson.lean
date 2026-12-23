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

theorem json_exact (s : descriptor.schema.Schema) (d : descriptor.Method) (bytes : Slice Std.U8) :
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

theorem json_sound {s : descriptor.schema.Schema} {d : descriptor.Method} {bytes : Slice Std.U8}
    {m : request.Message} (reads : JsonBody s d bytes m) : Sound m := by
  obtain ⟨o, run, sound⟩ := Triple.total (DecodedSound.json_spec s d bytes) trivial
  exact sound m (Result.ok.inj (run.symm.trans ((ProtoJson.decode_accepts_iff s d bytes m).mpr reads)))

/-- **Binding is exact for every installation, call, encoding and body.** The remaining conditions are the
    alias targets' names and room to store the plan. -/
theorem full_call_binding {i : FromDescriptors.Installation} {call : request.Call}
    {aliases : Enforcement.Mappings} (targets : PlanNames.Targets (.Verified aliases))
    (resident : ∀ c, FromDescriptors.Interpreted i (.Ok c) →
      ∀ d ∈ c.methods.val, d.rpc = call.rpc →
      d.disposition = .Requirements → d.requirements.val ≠ [] →
      ∀ p, FullBody JsonBody c d call aliases (some p) →
        (d.requirements.val.length + 2 * WriterGuards d) +
          p.items.val.length * (2 * d.requirements.val.length + 4 * WriterGuards d) +
          p.items.val.length ≤ Storage.userEnd) :
    Enforcement.BoundOn i (FullBody JsonBody) call aliases :=
  full_binding targets
    (fun c _ d _ _ _ _ _ => json_exact c.schema d call.body)
    (fun _ _ _ _ _ _ _ _ _ reads => json_sound reads)
    resident

end AuthzProof.Binder
