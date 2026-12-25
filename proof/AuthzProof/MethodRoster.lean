module
public import AuthzProof.ImportCompleteness
public import AuthzProof.ResolveImports
public import AuthzProof.ImportResources

/-! §4.2, service-wide registration. The fallback for a package without a
    service name requires a real handler. An empty service or a service
    containing only unimplemented imports cannot use it. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def Handler (m : descriptor.Method) : Prop :=
  ∃ id, m.disposition = .HandlerPolicy id

def Pure (methods : List descriptor.Method) : Prop :=
  (∃ m ∈ methods, Handler m) ∧
    ∀ m ∈ methods, Handler m ∨ m.disposition = .Unimplemented

private theorem pure_scan (xs : List descriptor.Method) (seen : Bool) :
    ∃ b, descriptor.register.pure_handler_loop ⟨xs⟩ seen = .ok b ∧
      (b = true ↔ (seen = true ∨ ∃ m ∈ xs, Handler m) ∧
        ∀ m ∈ xs, Handler m ∨ m.disposition = .Unimplemented) := by
  induction xs generalizing seen with
  | nil => exact ⟨seen,rfl,by simp⟩
  | cons m ms ih =>
    let body := fun x : core.slice.iter.Iter descriptor.Method × Bool =>
      descriptor.register.pure_handler_loop.body x.1 x.2
    change ∃ b, iterate body (ms.length+1+1) (⟨m::ms⟩,seen) = .ok b ∧ _
    cases h : m.disposition with
    | Requirements | Undeclared =>
      exact ⟨false,iterate_done (by simp [body,descriptor.register.pure_handler_loop.body,h]),
        by simp [Handler,h]⟩
    | HandlerPolicy id =>
      obtain ⟨b,run,spec⟩ := ih true
      have step : body (⟨m::ms⟩,seen) = .ok (.cont (⟨ms⟩,true)) := by
        simp [body,descriptor.register.pure_handler_loop.body,h]
      exact ⟨b,(iterate_step step).trans run,by simpa [Handler,h] using spec⟩
    | Unimplemented =>
      obtain ⟨b,run,spec⟩ := ih seen
      have step : body (⟨m::ms⟩,seen) = .ok (.cont (⟨ms⟩,seen)) := by
        simp [body,descriptor.register.pure_handler_loop.body,h]
      exact ⟨b,(iterate_step step).trans run,by simpa [Handler,h] using spec⟩

theorem pure_handler (ms : MethodList) :
    ∃ b, descriptor.register.pure_handler ms = .ok b ∧ (b = true ↔ Pure ms.val) := by
  obtain ⟨b,run,h⟩ := pure_scan ms.val false
  rw [descriptor.register.pure_handler,Primitives.slice_is_empty_exact,bind_ok]
  by_cases empty : ms.val = []
  · exact ⟨false,by simp [empty],by simp [Pure,empty]⟩
  rw [ite_eq_right (mt of_decide_eq_true empty)]
  exact ⟨b,run,by simpa [Pure] using h⟩

/-- The reader contracts are per descriptor. Imports use the combined
roster and what the RPC's own package adds to it, whereas explicit local
shape detection uses the local package. -/
abbrev ReaderFamily := Schema → Vec Resource → Option Str → Readers

def ReadImportsWith (family : ReaderFamily) (p : Selection) (own available : Vec Resource) : ImportRules where
  explicit svc rpc path opts free := Within p.schema svc.file fun f =>
    Then (ImportResources p.schema f.package rpc own) fun rs => DeclaredMethod
      ((family p.schema available p.logical).explicit svc rpc rs) p.schema rpc path opts free
  unguarded svc rpc := Within p.schema svc.file fun f =>
    Then (ImportResources p.schema f.package rpc own) ((family p.schema available p.logical).unguarded svc rpc)

def Served (p : Selection) (methods : MethodList) : Ans MethodList → Prop :=
  Pick (p.logical = none) (Pick (Pure methods.val) (Ok methods) (Refuse .InvalidServiceName))
    (Ok methods)

def ImportedRoster (family : ReaderFamily) (p : Selection) (ms : Slice Member)
    (own available : Vec Resource) (advisory : Bool) (localResult : LocalAnswer) : Ans MethodList → Prop :=
  let (required,localMethods,entries) := localResult
  Then (Implemented entries) fun named o =>
  ∃ actual, Longrunning p.schema ms named actual ∧
    let next := Then (Resolve p.schema (ReadImportsWith family p own available) advisory localMethods entries) (Served p)
    Pick (required = true) (Then (AllImports p.schema actual entries) fun _ => next) next o

def MethodRoster (family : ReaderFamily) (p : Selection) (ms : Slice Member)
    (own available : Vec Resource) (advisory : Bool) : Ans MethodList → Prop :=
  Then (MethodsOf p.schema ms advisory (family p.schema available p.logical))
    (ImportedRoster family p ms own available advisory)

structure ReadyForMethods (p : Selection) (ms : Vec Member) (own available : Vec Resource) : Prop where
  linked : Ready p.schema
  fits : FitsPackage p.schema
  members : Members p (.Ok ms)
  count : ms.val.length ≤ p.schema.services.val.length
  entries : MemberFacts p.schema ms.val
  combined : Combined ms (.Ok own)
  references : AvailableResources p.schema own (.Ok available)

structure ReaderLaws (family : ReaderFamily) (p : Selection) (ms : Vec Member)
    (own available : Vec Resource) : Prop where
  locals : MethodLaws p.schema available p.logical (family p.schema available p.logical)
  imports : ∀ entry, SoundEntry entry → ImportLaw p.schema own available p.logical
    (ReadImportsWith family p own available) entry

private theorem from_result {α β γ : Type} {x : Result γ} {P : Ans α → Prop}
    {Q : α → Ans β → Prop} {g : γ → Result (Ans descriptor.Catalog)} {V : γ → Ans α → Prop}
    (read : Gives V x P)
    (on : ∀ c a, V c (.Ok a) → P (.Ok a) → PrefixOf (g c) (Q a))
    (off : ∀ c e, V c (.Err e) → g c = .ok (.Err e)) :
    PrefixOf (x >>= g) (Then P Q) := by
  obtain ⟨c,r,run,view,only⟩ := read
  rw [run,bind_ok]
  cases r with
  | Ok a =>
    obtain ⟨b,unique,fail⟩ := on c a view ((only _).mpr rfl)
    exact ⟨b,by simp [Then,only,unique],fail⟩
  | Err e =>
    exact ⟨.Err e,by simp [Then,only],fun _ eq => by cases eq; exact off _ _ view⟩

theorem prefix_local {x : Result (Ans Bool × MethodList × ImportList)} {P}
    {Q : LocalAnswer → Ans β → Prop}
    {g : Ans Bool × MethodList × ImportList → Result (Ans descriptor.Catalog)}
    (read : Gives LocalResult x P)
    (on : ∀ b m es, P (.Ok (b,m,es)) → PrefixOf (g (.Ok b,m,es)) (Q (b,m,es)))
    (off : ∀ e m es, g (.Err e,m,es) = .ok (.Err e)) :
    PrefixOf (x >>= g) (Then P Q) :=
  from_result read (by intro _ _ v; cases v; exact on _ _ _) (by intro _ _ v; cases v; exact off _ _ _)

theorem prefix_settled {x : Result (Ans Unit × α)} {P} {Q : α → Ans β → Prop}
    {g : Ans Unit × α → Result (Ans descriptor.Catalog)}
    (read : Gives Settled x P)
    (on : ∀ a, P (.Ok a) → PrefixOf (g (.Ok (),a)) (Q a))
    (off : ∀ e a, g (.Err e,a) = .ok (.Err e)) :
    PrefixOf (x >>= g) (Then P Q) :=
  from_result read (by intro _ _ v; cases v; exact on _) (by intro _ _ v; cases v; exact off _ _)

theorem prefix_fact {x : Result α} {P} {Q : α → Ans β → Prop}
    {g : α → Result (Ans descriptor.Catalog)}
    (read : Gives Eq x P)
    (on : ∀ a, P a → PrefixOf (g a) (Q a)) :
    PrefixOf (x >>= g) (fun o => ∃ a, P a ∧ Q a o) := by
  obtain ⟨a,_,run,rfl,unique⟩ := read
  rw [run,bind_ok]
  conv => arg 2; ext; simp only [unique,exists_eq_left]
  exact on _ ((unique _).mpr rfl)

theorem prefix_pick {p q : Prop} [Decidable p] {x y : Result (Ans descriptor.Catalog)}
    {P Q : Ans β → Prop} (test : p ↔ q) (on : q → PrefixOf x P) (off : ¬q → PrefixOf y Q) :
    PrefixOf (if p then x else y) (Pick q P Q) := by
  by_cases hit : p
  · rw [ite_eq_left hit,pick_true (test.mp hit)]; exact on (test.mp hit)
  · rw [ite_eq_right hit,pick_false (mt test.mpr hit)];exact off (mt test.mpr hit)

#print axioms pure_handler
end AuthzProof.SchemaRules
