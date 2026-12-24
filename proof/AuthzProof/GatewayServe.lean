module
public import AuthzProof.GatewayNormalize
public import AuthzProof.GatewayEcho
public import AuthzProof.GatewayNew
public import AuthzProof.Authorization

/-! From an HTTP request to a finished decision (§4.1, AIP-127). The service
    decides the one call that the request says, and every reader of that call
    finds the document that the route, the query and the body say. -/
@[expose] public section
open Aeneas.Bounded authz request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple FromDescriptors Enforcement Binder ServerHistory Authorization

/-! ## A registered route fits -/

private theorem parts_count {sep : Std.U8} (ps : List (List Std.U8)) : ps.length ≤ ([sep].intercalate ps).length + 1 := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys => rw [List.intercalate_cons_cons]; simp only [List.length_cons, List.length_append, List.length_nil] at ih ⊢; omega

theorem Template.count {raw fields suffix} (h : Template raw fields suffix) : fields.length ≤ raw.length + 1 := by
  obtain ⟨stem, verb, ⟨rest, rfl, c⟩, ⟨ps, _, rfl, fs⟩, _⟩ := h.reads
  have a := parts_count (sep := slash) ps
  have b : ([slash].intercalate ps).length ≤ rest.length := by
    cases verb with
    | none => rw [c.1]; exact Nat.le_refl _
    | some => rw [c.1]; simp
  rw [← paired_length fs]; simp only [List.length_cons]; omega

theorem Registered.fitting {c rpc verb template body g} (h : Registered c rpc verb template body g) (short : template.bytes.val.length < 2 ^ 32) (titles : Titled (2 ^ 32) c.schema) : Fitting g := by
  have live : Live template.bytes.val := Nat.le_trans (Nat.le_of_lt short) (by decide)
  have names := h.template.short live
  have count := h.template.count
  refine ⟨by omega, names.1, names.2, by rw [h.catalog]; exact titles, fun f e => ?_⟩
  have b := h.body
  rw [e] at b
  cases body with
  | none => cases b
  | some path =>
    obtain ⟨_, _, ⟨_, e⟩ | ⟨_, input, col, look, named, _, _, e⟩⟩ := b
    · cases e; decide
    · cases e
      exact titles input (Scan.First.mem (P := fun d : descriptor.schema.Message => d.name = g.method.input) look) col (List.mem_of_find?_eq_some named)

/-- JSON names come from descriptor bytes, whose size is limited. -/
theorem interpreted_titles {i : Installation} {c} (h : Interpreted i (.Ok c)) : Titled (2 ^ 32) c.schema := by
  obtain ⟨raw, package, _, decl, e⟩ := catalog_declared h
  rw [e]
  exact fun d m col n => Nat.le_trans (declared_json_names decl d m col n) (by decide)

/-- An interpreted catalog's names are in its tables, so a lookup finds what the descriptors declare. -/
theorem interpreted_indexed {i : Installation} {c} (h : Interpreted i (.Ok c)) : NameTables.Indexed c.schema :=
  (catalog_facts h).2.2.2.indexed

/-! ## One reading of a call -/

/-- Every ProtoJSON reader of the call finds the document of the request. -/
theorem Normalized.read {g verb target body headers r} (h : Normalized g verb target body headers r) :
    ∃ t, Says g verb target body t ∧ ∀ limit doc, JsonRules.Reads limit r.call.body.val doc → ∃ own, Holds doc.nodes.val doc.root.val t own := by
  obtain ⟨t, says, e⟩ := h.says
  refine ⟨t, says, fun limit doc read => ?_⟩
  obtain ⟨_, _, _, _, _, _, s, m, n⟩ := says.parts
  rw [e] at read
  exact (n.proper (m.proper s.proper)).read read

/-! ## The whole request -/

/-- An HTTP request and the route it is matched with. -/
structure Rest where
  rpc : Str
  verb : HttpMethod
  template : Str
  mapping : Option Str
  asked : HttpMethod
  target : Str
  body : Slice Std.U8
  headers : Slice Header

inductive Reply (α : Type) where
  | invalidDescriptor (error : descriptor.RegistrationError)
  | invalidRoute (error : GatewayError)
  | invalidRequest (error : GatewayError)
  | decided (outcome : α)

/-- Serve one HTTP request with the public functions, from descriptor bytes. -/
def serve (i : Installation) (caller : server.Caller) (revision : Str) (rest : Rest) (aliases : Mappings) :
    Result (Reply (FromDescriptors.Outcome (core.result.Result server.flow.Step server.Status))) := do
  match ← descriptor.register.Catalog.interpret_with i.bytes i.service i.extensions with
  | .Err e => return .invalidDescriptor e
  | .Ok c =>
  match ← Gateway.new c rest.rpc rest.verb rest.template rest.mapping with
  | .Err e => return .invalidRoute e
  | .Ok g =>
  match ← g.normalize rest.asked rest.target rest.body rest.headers with
  | .Err e => return .invalidRequest e
  | .Ok sent =>
    let call ← request.EncodedCall.as_call sent.call
    return .decided (← PublicCall i caller revision call aliases)

/-- `r` is the call that the request says on its route. -/
def Asks (c : descriptor.Catalog) (rest : Rest) (r : GatewayRequest) : Prop :=
  ∃ g, Registered c rest.rpc rest.verb rest.template rest.mapping g ∧ Normalized g rest.asked rest.target.bytes.val rest.body.val rest.headers.val r

theorem Asks.unique {c : descriptor.Catalog} {rest a b} [NameTables.Indexed c.schema] (short : Live rest.template.bytes.val) (live : ∀ h ∈ rest.headers.val, h.1.bytes.val.length ≤ Capacity.isizeMax)
    (fit : ∀ g, Registered c rest.rpc rest.verb rest.template rest.mapping g → Fitting g) (h : Asks c rest a) (k : Asks c rest b) : a = b := by
  obtain ⟨g, r, n⟩ := h; obtain ⟨g', r', n'⟩ := k
  cases (new_accepts c rest.rpc rest.verb rest.template rest.mapping short).unique r r'
  have : NameTables.Indexed g.catalog.schema := by rw [r.catalog]; infer_instance
  exact (normalize_accepts g rest.asked rest.target rest.body rest.headers (fit g r) live).unique n n'

/-- What the host holds in memory for the request. -/
structure Held_ (i : Installation) (rest : Rest) (aliases : Mappings) : Prop where
  template : rest.template.bytes.val.length < 2 ^ 32
  headers : ∀ h ∈ rest.headers.val, h.1.bytes.val.length ≤ Capacity.isizeMax
  call : ∀ c r, Interpreted i (.Ok c) → Asks c rest r → CallInput i ⟨r.call.rpc, r.call.encoding, r.call.body⟩ aliases

/-- **One HTTP request, from descriptor bytes to a finished decision.** The
    request gets a decision exactly when a route takes it and it says a call,
    and that decision is the one the rules give for that call. -/
theorem serve_exact {i : Installation} {caller : server.Caller} (inputs : Inputs i caller) (revision : Str) {rest : Rest} {aliases : Mappings} (held : Held_ i rest aliases) :
    ∃ out, serve i caller revision rest aliases = .ok out ∧ match out with
      | .invalidDescriptor e => Interpreted i (.Err e)
      | .invalidRoute _ => ∃ c, Interpreted i (.Ok c) ∧ ∀ g, ¬ Registered c rest.rpc rest.verb rest.template rest.mapping g
      | .invalidRequest _ => ∃ c g, Interpreted i (.Ok c) ∧ Registered c rest.rpc rest.verb rest.template rest.mapping g ∧ ∀ r, ¬ Asks c rest r
      | .decided initial => ∃ c r, Interpreted i (.Ok c) ∧ Asks c rest r ∧
          (∀ result, FromDescriptors.Served i caller revision (Answer Authorization.Bound ⟨r.call.rpc, r.call.encoding, r.call.body⟩ aliases) result ↔ result = initial) ∧
          ∀ pin reply, initial = .served pin reply → Settles reply := by
  have live : Live rest.template.bytes.val := Nat.le_trans (Nat.le_of_lt held.template) (by decide)
  have reads : Gives Eq (descriptor.register.Catalog.interpret_with i.bytes i.service i.extensions) (Interpreted i) := SchemaRules.catalog_gives i.bytes i.service i.extensions false false
  obtain ⟨o, _, run, rfl, law⟩ := reads
  unfold serve
  rw [run, bind_ok]
  cases o with
  | Err e => exact ⟨_, rfl, (law _).mpr rfl⟩
  | Ok c =>
  have desc : Interpreted i (.Ok c) := (law _).mpr rfl
  have := interpreted_indexed desc
  dsimp only
  have opens := new_accepts c rest.rpc rest.verb rest.template rest.mapping live
  have only {a b} := @Accepts.unique _ _ _ _ opens a b
  obtain ⟨r, run, routes⟩ := opens
  rw [run, bind_ok]
  cases r with
  | Err e => exact ⟨_, rfl, c, desc, fun g h => by cases (routes g).mpr h⟩
  | Ok g =>
  have route := (routes g).mp rfl
  dsimp only
  have : NameTables.Indexed g.catalog.schema := by rw [route.catalog]; infer_instance
  obtain ⟨r, run, says⟩ := normalize_accepts g rest.asked rest.target rest.body rest.headers (route.fitting held.template (interpreted_titles desc)) held.headers
  rw [run, bind_ok]
  cases r with
  | Err e => exact ⟨_, rfl, c, g, desc, route, fun r ⟨g', h, n⟩ => by cases only route h; cases (says r).mpr n⟩
  | Ok r =>
  have asks : Asks c rest r := ⟨g, route, (says r).mp rfl⟩
  obtain ⟨initial, run, answers, settle⟩ := authorize_exact inputs revision (held.call c r desc asks)
  dsimp only
  rw [show request.EncodedCall.as_call r.call = .ok ⟨r.call.rpc, r.call.encoding, r.call.body⟩ from rfl, bind_ok, run, bind_ok]
  exact ⟨_, rfl, c, r, desc, asks, answers, settle⟩

#print axioms Normalized.read
#print axioms serve_exact
end AuthzProof.Transcoding
