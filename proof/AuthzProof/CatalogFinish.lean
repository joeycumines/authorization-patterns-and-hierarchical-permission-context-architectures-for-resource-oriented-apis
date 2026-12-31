module
public import AuthzProof.ReferencedResources
public import AuthzProof.GuardDefinitions
public import AuthzProof.ResourceEvidence

/-! §4.2–4.5. After the roster is settled, retain selected symbol, logical
    API, full schema, keys, methods and *referenced* resources. A filter
    error precedes a bad reference, which precedes guard/key disagreement. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def CatalogFields (selected : Str) (p : Selection)
    (own : Vec Resource) (known : KnownTypes) (methods : MethodList) : Ans descriptor.Catalog → Prop :=
  Then (CollectedKeys methods) fun keys =>
  Then (Checked (FiltersValid known.resources methods keys) .InvalidReference) fun _ =>
  Then (Referenced own known methods p.logical) fun resources =>
  Then (Definitions (WriterShape p.schema) known.resources) fun guards =>
  Then (Checked (GuardsAgree guards keys) .ConflictingPermission) fun _ =>
  Ok ⟨selected,p.logical,resources,methods,keys,p.schema⟩

def CatalogRoom (own : Vec Resource) (methods : MethodList) : Prop :=
  (methods.val.map MethodCost).sum < UScalarTy.Usize.size ∧
    own.val.length + (methods.val.map ReferenceCost).sum < UScalarTy.Usize.size

theorem api_short {s pkg rs opts logical}
    (localDecl : LocalResources s pkg (.Ok rs))
    (name : AuthzProof.Service.ApiNameResult rs.val opts (.Ok logical)) :
    ∀ t, logical = some t → t.bytes.val.length + 8 < UScalarTy.Usize.size := by
  intro t same
  subst logical
  have le := AuthzProof.Service.api_name_bound
    (resources := rs) (fun r h => (local_sizes localDecl r h).2.2.2.2.2.bound)
    ((AuthzProof.Service.api_name rs opts _).mpr name)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right le 8) (by decide)

theorem full_then {α : Type} {x : Result (Ans α)} {P} {Q : α → Ans descriptor.Catalog → Prop}
    {g : core.ops.control_flow.ControlFlow (Ans Never) α → Result (Ans descriptor.Catalog)}
    (hx : Gives Eq x P) (on : ∀ a, P (.Ok a) → Gives Eq (g (.Continue a)) (Q a))
    (off : ∀ e, g (.Break (.Err e)) = .ok (.Err e)) :
    Gives Eq (x >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= g) (Then P Q) :=
  tries hx on (fun e => ⟨_,off e,rfl⟩)

theorem full_local {x : Result (Ans Bool × MethodList × ImportList)} {P}
    {Q : LocalAnswer → Ans descriptor.Catalog → Prop}
    {g : Ans Bool × MethodList × ImportList → Result (Ans descriptor.Catalog)}
    (read : Gives LocalResult x P)
    (on : ∀ b m es, P (.Ok (b,m,es)) → Gives Eq (g (.Ok b,m,es)) (Q (b,m,es)))
    (off : ∀ e m es, g (.Err e,m,es) = .ok (.Err e)) :
    Gives Eq (x >>= g) (Then P Q) := by
  obtain ⟨_,_,run,view,unique⟩ := read
  rw [run,bind_ok]
  cases view with
  | @ok b m es =>
    refine (on b m es ((unique _).mpr rfl)).same ?_
    intro o; simp [Then,unique]
  | @err e m es =>
    rw [off]
    refine (ret (V := Eq) rfl).same ?_
    intro o; simp [Then,unique]

theorem full_settled {x : Result (Ans Unit × α)} {P} {Q : α → Ans descriptor.Catalog → Prop}
    {g : Ans Unit × α → Result (Ans descriptor.Catalog)}
    (read : Gives Settled x P)
    (on : ∀ a, P (.Ok a) → Gives Eq (g (.Ok (),a)) (Q a))
    (off : ∀ e a, g (.Err e,a) = .ok (.Err e)) :
    Gives Eq (x >>= g) (Then P Q) := tries_state read on fun e a => ⟨_,off e a,rfl⟩

end AuthzProof.SchemaRules
