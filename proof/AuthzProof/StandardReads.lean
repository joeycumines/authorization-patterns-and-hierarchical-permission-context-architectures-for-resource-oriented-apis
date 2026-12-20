module
public import AuthzProof.GuardReads
public import AuthzProof.Text

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def StandardInput (package : Text) (rpc : descriptor.schema.Rpc) : Prop :=
  rpc.input.val = (if package.val = [] then [] else package.val ++ ascii ".") ++
    rpc.name.val ++ ascii "Request"

def HasMessage (s : Schema) (x : Text) (o : Ans Message) : Prop :=
  (∃ m, CatalogInterpret.FirstMatch (fun m : Message => m.name = x) s.messages.val (some m) ∧
    o = .Ok m) ∨
  (CatalogInterpret.FirstMatch (fun m : Message => m.name = x) s.messages.val none ∧
    o = .Err .UnresolvedType)

def StandardMessages (s : Schema) (package : Text) (rpc : descriptor.schema.Rpc) :
    Ans (Message × Message) → Prop :=
  Pick (¬ StandardInput package rpc) (Refuse .InvalidMethodShape) <|
  Pick (rpc.client_streaming = true) (Refuse .InvalidMethodShape) <|
  Pick (rpc.server_streaming = true) (Refuse .InvalidMethodShape) <|
  Then (HasMessage s rpc.input) fun input =>
    Then (HasMessage s rpc.output) fun output => Ok (input, output)

/-- What a failing initial check tells the caller, without assuming that
later processing of a valid request shape has returned. -/
def MethodPrefix {α : Type} (x : Result (Ans descriptor.Method)) (rule : Ans α → Prop) : Prop :=
  ∃ r, (∀ y, rule y ↔ y = r) ∧ ∀ e, r = .Err e → x = .ok (.Err e)

theorem MethodPrefix.refuse {α : Type} {e : descriptor.RegistrationError} :
    MethodPrefix (.ok (.Err e)) (Refuse (α := α) e) :=
  ⟨_, fun _ => Iff.rfl, fun _ eq => by cases eq; rfl⟩

theorem MethodPrefix.pick {α : Type} {p q : Prop} [Decidable p]
    {x y : Result (Ans descriptor.Method)} {X Y : Ans α → Prop}
    (iff : p ↔ q) (yes : q → MethodPrefix x X) (no : ¬ q → MethodPrefix y Y) :
    MethodPrefix (if p then x else y) (Pick q X Y) := by
  by_cases h : p
  · rw [ite_eq_left h, pick_true (iff.mp h)]
    exact yes (iff.mp h)
  · rw [ite_eq_right h, pick_false (mt iff.mpr h)]
    exact no (mt iff.mpr h)

theorem MethodPrefix.message {α : Type} {s : Schema} {x : Text}
    {g : Option Message → Result (Ans descriptor.Method)} {Q : Message → Ans α → Prop}
    (noneCase : g none = .ok (.Err .UnresolvedType))
    (someCase : ∀ m, HasMessage s x (.Ok m) → MethodPrefix (g (some m)) (Q m)) :
    MethodPrefix (descriptor.schema.Schema.message s x >>= g) (Then (HasMessage s x) Q) := by
  obtain ⟨found, run, spec⟩ := CatalogInterpret.schema_message_exact s x
  rw [run, bind_ok]
  cases found with
  | none =>
    have miss := fun m => firstMatch_none_not_some (x := m) spec
    exact ⟨.Err .UnresolvedType, by simp [Then, HasMessage, spec, show ∀ m,
      ¬ CatalogInterpret.FirstMatch (fun m : Message => m.name = x) s.messages.val (some m) from miss],
      fun _ eq => by cases eq; exact noneCase⟩
  | some m =>
    obtain ⟨r, uniq, fail⟩ := someCase m (Or.inl ⟨m, spec, rfl⟩)
    have first : ∀ n, CatalogInterpret.FirstMatch (fun m : Message => m.name = x) s.messages.val (some n) ↔ n = m :=
      fun n => ⟨fun k => FirstMatch.some_unique k spec, fun e => e.symm ▸ spec⟩
    have notNone : ¬ CatalogInterpret.FirstMatch (fun m : Message => m.name = x) s.messages.val none := fun h => firstMatch_none_not_some h spec
    exact ⟨r, by simp [Then, HasMessage, first, notNone, uniq], fail⟩

theorem standard_name (package : Text) (rpc : descriptor.schema.Rpc)
    (room : package.val.length + rpc.name.val.length + 8 < UScalarTy.Usize.size) :
    ∃ request full,
      name.Text.join rpc.name (Str.ofBytes []) (Str.ofBytes [82,101,113,117,101,115,116]).bytes = .ok request ∧
      name.Text.qualified package request = .ok full ∧
      (rpc.input = full ↔ StandardInput package rpc) := by
  obtain ⟨request, run, bytes⟩ := AuthzProof.Text.join rpc.name (Str.ofBytes [])
    (Str.ofBytes [82,101,113,117,101,115,116]).bytes (by change rpc.name.val.length + 0 + 7 < _; omega)
  have req : request.val = rpc.name.val ++ ascii "Request" := by
    change request.val = rpc.name.val ++ [] ++ ascii "Request" at bytes
    simpa using bytes
  obtain ⟨full, qualify, spec⟩ := AuthzProof.Text.qualified package request
    (by rw [req, List.length_append]; change _ + (_ + 7) < _; omega)
  refine ⟨request, full, run, qualify, ?_⟩
  have value : full.val = (if package.val = [] then [] else package.val ++ ascii ".") ++
      rpc.name.val ++ ascii "Request" := by
    rcases spec with ⟨empty, rfl⟩ | ⟨nonempty, eq⟩
    · simp [empty, req]
    · rw [ite_eq_right nonempty, eq, req]
      simp only [List.append_assoc]
      rfl
  unfold StandardInput
  rw [← value]
  exact ⟨fun h => by rw [h], Slice.val_inj⟩

set_option maxHeartbeats 2000000 in
theorem read_standard_messages (s : Schema) (svc : descriptor.schema.Service)
    (rpc : descriptor.schema.Rpc) (path : Text) (option : Record) (resources : Slice Resource)
    {f : descriptor.schema.File} (here : s.files.val[svc.file.val]? = some f)
    (room : f.package.val.length + rpc.name.val.length + 8 < UScalarTy.Usize.size) :
    MethodPrefix (descriptor.register.Schema.read_standard s svc rpc path option resources)
      (StandardMessages s f.package rpc) := by
  obtain ⟨request, full, join, qualify, same⟩ := standard_name f.package rpc room
  have ne : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText rpc.input full =
      .ok (decide (rpc.input ≠ full)) := by
    rw [Primitives.trait_ne_exact]
    have eq : name.Text.Insts.CoreCmpPartialEqText.eq rpc.input full = .ok (decide (rpc.input = full)) := textEquality _ _
    simp only [eq]
    by_cases h : rpc.input = full <;> simp [h]
  unfold descriptor.register.Schema.read_standard StandardMessages
  rw [index_known here, bind_ok, textFrom, bind_ok, join, bind_ok, qualify, bind_ok, ne, bind_ok]
  refine MethodPrefix.pick (decide_eq_true_iff.trans (not_congr same)) (fun _ => .refuse) ?_
  intro _
  refine MethodPrefix.pick Iff.rfl (fun _ => .refuse) ?_
  intro _
  refine MethodPrefix.pick Iff.rfl (fun _ => .refuse) ?_
  intro _
  refine MethodPrefix.message rfl ?_
  intro input _
  refine MethodPrefix.message rfl ?_
  intro output _
  exact ⟨.Ok (input, output), fun _ => Iff.rfl, fun _ h => by cases h⟩

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.read_standard_messages
