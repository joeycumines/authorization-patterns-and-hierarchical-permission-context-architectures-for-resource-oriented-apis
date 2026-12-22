module
public import AuthzProof.PolicyValidation
public import AuthzProof.Install
public import AuthzProof.Construction
public import AuthzProof.History

/-! §§3.5–3.7. A proposal replaces the entire policy or nothing.
    Predicate coverage is checked before an edit to a serving store.
    Validation precedes revision overflow. No failure changes the tag,
    catalog, strategy, policy, or revision. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Publication
open Gives Grants Expansion Deployment

def Starts (c : descriptor.Catalog) (p : Policy) (mode : context.Projection) :=
  Then (Validation c p (StorePrivacy.direct mode)) fun _ =>
    Accept (store.Store.mk c p ⟨0,by decide⟩ mode)

theorem new_store {c p} (facts : SchemaRules.CatalogFacts c) (input : PolicyInput p)
    (mode : context.Projection) :
    Gives Eq (store.Store.new c p mode) (Starts c p mode) := by
  unfold store.Store.new Starts
  exact known (StorePrivacy.mode _) (tries (validate input facts.logical _) (fun _ _ => ret rfl)
    (fun _ => ⟨_,rfl,rfl⟩))

def Bare : server.Handlers :=
  ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

def StartsServing (c : descriptor.Catalog) (p : Policy) :=
  Then (Starts c p .Direct) fun s => Registration s Bare .FailClosed

theorem new_server {c p} (facts : SchemaRules.CatalogFacts c) (live : Resident c) (input : PolicyInput p) :
    Gives Eq (server.Server.new c p) (StartsServing c p) := by
  unfold server.Server.new StartsServing
  refine tries (new_store facts input _) (fun store created => ?_) (fun _ => ⟨_,rfl,rfl⟩)
  obtain ⟨_,_,eq⟩ := SchemaRules.Then.ok created
  cases eq
  exact known Construction.no_handlers (register_exact _ _ _ facts live)

structure ValidStore (s : store.Store) : Prop where
  catalog : SchemaRules.CatalogFacts s.catalog
  live : Resident s.catalog
  input : PolicyInput s.policy
  valid : Validation s.catalog s.policy (StorePrivacy.direct s.projection) (.Ok ())

structure Serving (s : server.Server) : Prop where
  store : ValidStore s.store
  ready : Ready s.store s.handlers
  tag : Etag.Tag s.store.catalog s.descriptor_etag

theorem started {c p mode store} (facts : SchemaRules.CatalogFacts c)
    (live : Resident c) (input : PolicyInput p)
    (created : Starts c p mode (.Ok store)) : ValidStore store := by
  obtain ⟨⟨⟩,valid,eq⟩ := SchemaRules.Then.ok created
  cases eq;exact ⟨facts,live,input,valid⟩

theorem serving {s h mode srv} (valid : ValidStore s)
    (registered : Registration s h mode (.Ok srv)) : Serving srv := by
  obtain ⟨_,tag,⟨ready,eq⟩ | ⟨_,bad⟩⟩ := registered
  · cases eq;exact ⟨valid,ready,tag⟩
  cases bad

theorem direct_ready {c p srv} (facts : SchemaRules.CatalogFacts c)
    (live : Resident c) (input : PolicyInput p)
    (launched : StartsServing c p (.Ok srv)) : Serving srv := by
  obtain ⟨_,created,registered⟩ := SchemaRules.Then.ok launched
  exact serving (started facts live input created) registered

abbrev Output := StoreLaws.Report × store.Store

def Publish (s : store.Store) (p : Policy) (out : Output) :=
  ∃ check, Validation s.catalog p (StorePrivacy.direct s.projection) check ∧
    match check with
    | .Err e => out = (.Err e,s)
    | .Ok _ => Pick (s.revision = core.num.U64.MAX)
      (· = (.Err .Capacity,s)) (fun o => ∃ n : Std.U64, n.val = s.revision.val+1 ∧
        o = (.Ok n,{s with policy := p, revision := n})) out

theorem publish {s p} (valid : ValidStore s) (input : PolicyInput p) :
    Gives Eq (store.Store.replace s p) (Publish s p) := by
  obtain ⟨answer,_,run,rfl,only⟩ := validate input valid.catalog.logical (StorePrivacy.direct s.projection)
  conv => arg 3;ext;simp only [Publish,only,exists_eq_left]
  cases answer with
  | Err e =>
    rw [StorePrivacy.replace_preserves_state_on_error s p e run]
    exact ret rfl
  | Ok u =>
    cases u
    by_cases last : s.revision = core.num.U64.MAX
    · rw [pick_true last,StorePrivacy.replace_overflow_preserves_state s p run last];exact ret rfl
    have le : s.revision.val < 18446744073709551615 := by
      have below : s.revision.val < 18446744073709551616 := s.revision.bound
      have ne : s.revision.val ≠ 18446744073709551615 := fun eq => last (UScalar.val_inj eq)
      omega
    obtain ⟨n,next,call⟩ := StorePrivacy.replace_increments_revision s p run le
    have unique (m : Std.U64) : m.val = s.revision.val+1 ↔ m = n :=
      ⟨fun h => UScalar.val_inj (h.trans next.symm),fun eq => eq.symm ▸ next⟩
    conv => arg 3;ext;simp only [pick_false last,unique,exists_eq_left]
    rw [call];exact ret rfl

theorem preserved {s p out} (valid : ValidStore s) (input : PolicyInput p) (step : Publish s p out) :
    ValidStore out.2 ∧ (out.2 = s ∨ out.2.policy = p ∧ out.2.catalog = s.catalog ∧
      out.2.projection = s.projection ∧ out.2.revision.val = s.revision.val + 1) := by
  obtain ⟨answer,check,step⟩ := step
  rcases answer with ⟨⟩ | _
  · rcases step with ⟨_,rfl⟩ | ⟨_,n,eq,rfl⟩
    · exact ⟨valid,.inl rfl⟩
    exact ⟨⟨valid.catalog,valid.live,input,check⟩,.inr ⟨rfl,rfl,rfl,eq⟩⟩
  cases step;exact ⟨valid,.inl rfl⟩

def Edit (s : server.Server) (p : Policy) : StoreLaws.Report × server.Server → Prop :=
  Pick (∀ a ∈ p.bindings.val, StoreLaws.Covered s.handlers a)
    (fun o => ∃ out, Publish s.store p out ∧ o = (out.1,{s with store := out.2}))
    (· = (.Err .MissingHandler,s))

theorem replace_policy {s p} (valid : Serving s) (input : PolicyInput p) :
    Gives Eq (server.Server.replace_policy s p) (Edit s p) := by
  unfold Edit
  by_cases covered : ∀ a ∈ p.bindings.val, StoreLaws.Covered s.handlers a
  · rw [pick_true covered,StoreLaws.covered_publication s p covered]
    exact SchemaRules.bind_fact (publish valid.store input) fun out _ => by cases out;exact ret rfl
  rw [pick_false covered,server.Server.replace_policy,StoreLaws.predicates,ite_eq_right covered]
  exact ret rfl

theorem remains_serving {s p out} (valid : Serving s) (input : PolicyInput p) (step : Edit s p out) :
    Serving out.2 := by
  rcases step with ⟨covered,update,published,rfl⟩ | ⟨_,rfl⟩
  · obtain ⟨store,same | ⟨policy,catalog,_,_⟩⟩ := preserved valid.store input published
    · rw [same];exact valid
    exact ⟨store,⟨by rw [catalog];exact valid.ready.1,by rw [policy];exact covered⟩,
      by rw [catalog];exact valid.tag⟩
  exact valid

/-- A typed Rust policy need not pass validation. Its strings and private
    name representations, however, are still Rust values. -/
abbrev Proposal := {p : Policy // PolicyInput p}

theorem history {s} (valid : Serving s) (inputs : List Proposal) :
    let exec := fun s (x : Proposal) => server.Server.replace_policy s x.val
    let rule := fun s (x : Proposal) => Edit s x.val
    ∃ outputs last, History.Trace (History.Executes exec) s inputs outputs last ∧ Serving last ∧
      ∀ os t, (History.Trace (History.Executes exec) s inputs os t ↔ History.Trace rule s inputs os t) ∧
        (History.Trace rule s inputs os t ↔ os = outputs ∧ t = last) := by
  refine History.compose _ _ Serving ?_ ?_ ?_ s valid inputs
  · intro srv inv draft
    obtain ⟨_,out,_,_,only⟩ := replace_policy inv draft.property
    exact ⟨out,(only _).mpr rfl⟩
  · intro srv draft out step inv
    exact ((replace_policy inv draft.property).iff out).mpr step
  · intro srv draft out step inv
    exact remains_serving inv draft.property step

#print axioms new_server
#print axioms history
end AuthzProof.Publication
