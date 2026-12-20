module
public import AuthzProof.ServerScans
public import AuthzProof.CheckPreview
public import AuthzProof.Alias
public import AuthzProof.Rpc
public import AuthzProof.Selectors
public import AuthzProof.Preview
public import AuthzProof.NameParse
public import AuthzProof.ServerFlow
public import AuthzProof.GrantRules
public import AuthzProof.PlanRules
public import AuthzProof.BinaryRules

/-! What a call must be answered, in the order the contract gives its rules (§4.3, §4.4).

A rule either settles the answer or leaves it to the next one. Nothing here
runs: the rules are relations over the request's plan and the caller's rules,
and `Answer.unique` shows that they leave at most one answer. -/

@[expose] public section
open Aeneas.Bounded authz
open scoped Classical

namespace AuthzProof.Answer
open Scan (First)
open CheckPreview Selectors Hierarchy Decision
export Hierarchy (above)

abbrev Reply := core.result.Result server.Proceed server.Status

/-! ## Rules in order -/

/-- If `p` holds the first rule speaks, and otherwise the second. -/
def When (p : Prop) (a b : α → Prop) (r : α) : Prop := (p ∧ a r) ∨ (¬ p ∧ b r)

/-- A refusal settles the answer. Without one, the rest decides. -/
def Unless (says : σ → α) (refusal : σ → Prop) (rest : α → Prop) (r : α) : Prop :=
  (∃ st, refusal st ∧ r = says st) ∨ ((∀ st, ¬ refusal st) ∧ rest r)

def Refuse (refusal : server.Status → Prop) (r : Reply) : Prop := ∃ st, refusal st ∧ r = .Err st

/-! ## Statuses -/

def said (t : name.Text) : List Nat := t.val.map UScalar.val
def ascii (s : String) : List Nat := s.toList.map Char.toNat

/-- A status whose words never vary. -/
structure Fixed (code : server.Code) (reason message : String) (domain : name.Text) (st : server.Status) :
    Prop where
  code : st.code = code
  reason : said st.reason = ascii reason
  message : said st.message = ascii message
  domain : st.domain = domain
  permission : st.permission.val = []
  resource : st.resource.val = []

def Fault := Fixed .ServerFault "AUTHORIZATION_ERROR" "Authorization unavailable."
def Unserved := Fixed .Unimplemented "UNIMPLEMENTED" "Method not implemented."
def Invalid := Fixed .InvalidArgument "INVALID_ARGUMENT" "Invalid argument."
def Missing := Fixed .NotFound "NOT_FOUND" "Resource not found."
def Aborted := Fixed .Aborted "ABORTED" "Operation aborted."

/-- A denial of `key`, naming `resource` when there is one to name. -/
structure Denial (domain key : name.Text) (resource : List Std.U8) (st : server.Status) : Prop where
  code : st.code = .PermissionDenied
  reason : said st.reason = ascii "PERMISSION_DENIED"
  message : said st.message = ascii "Permission '" ++ said key ++
    if resource = [] then ascii "' denied (or the resource might not exist)."
    else ascii "' denied on resource '" ++ resource.map UScalar.val ++ ascii "' (or it might not exist)."
  domain : st.domain = domain
  permission : st.permission = key
  resource : st.resource.val = resource

/-- One byte as a denial shows it: on one line, and unable to close the quotes around it. -/
def shown (b : Std.U8) : List Nat :=
  if b.val = 10 then ascii "\\n" else if b.val = 13 then ascii "\\r" else if b.val = 39 then ascii "\\'"
  else if b.val = 92 then ascii "\\\\" else if b.val < 32 ∨ b.val = 127 then ascii "?" else [b.val]

/-- The bytes `r` show the supplied text `s`, cut at the first character past the limit. -/
def Shown (s r : List Std.U8) : Prop :=
  ∃ kept rest, s = kept ++ rest ∧ r.map UScalar.val = kept.flatMap shown ∧
    (∀ before b after, kept = before ++ b :: after →
      (before.flatMap shown).length < 65536 ∨ (128 ≤ b.val ∧ b.val < 192)) ∧
    ∀ b after, rest = b :: after → 65536 ≤ (kept.flatMap shown).length ∧ (b.val < 128 ∨ 192 ≤ b.val)

def Above (n p : name.Name) : Prop := p.segments.val = above n.segments.val

/-- The name a check's denial shows: what the caller wrote, or the parent in it when the parent is
    what was refused. An indirect name is always shown whole. -/
def Echo (c : request.Check) (r : List Std.U8) : Prop :=
  When (c.indirect = false ∧ (∃ t, c.target = .ParentOf t) ∧ ∃ path, Spells c.supplied.val path)
    (fun r => ∃ path, Spells c.supplied.val path ∧
      r = List.intercalate [Slash] ((above path.segments.val).map Slice.val))
    (Shown c.supplied.val) r

/-! ## A request under one caller's rules -/

structure Case where
  srv : server.Server
  caller : server.Caller
  method : descriptor.Method
  rules : alloc.vec.Vec policy.Rule

/-- The name after an RPC's last slash, or nothing when that is not UTF-8. -/
def Short (rpc t : name.Text) : Prop :=
  ∃ before tail, rpc.val = before ++ tail ∧ (before = [] ∨ ∃ init, before = init ++ [Slash]) ∧ Slash ∉ tail ∧
    (Utf8Valid tail → t.val = tail) ∧ (¬ Utf8Valid tail → t.val = [])

namespace Case
variable (k : Case)

abbrev errors := k.srv.errors

/-- Where the deployment admits private rules. A direct projection has none. -/
def boundaries : List store.Boundary :=
  match k.srv.projection with
  | .Direct => []
  | .Indexed _ _ => k.srv.policy.boundaries.val

/-- The domain every status carries. -/
def domain : name.Text := ServerFlow.domainOf k.srv

/-- The key a refusal names when no single requirement is at fault. -/
def key : name.Text := ServerHelpers.methodKeySpec k.method

def Serves (handled : alloc.vec.Vec name.Text) : Prop :=
  k.method.rpc ∈ handled.val ∨ ∃ t, Short k.method.rpc t ∧ t ∈ handled.val

/-! ### Private rules and proofs over a range -/

def literal : domain.Atom → Bool
  | .Literal _ => true
  | .Id _ => false

/-- Two patterns agree wherever both are fixed. -/
def Meets (p q : domain.Pattern) : Prop :=
  ∀ (i : Nat) v w, p.atoms.val[i]? = some (domain.Atom.Literal v) → q.atoms.val[i]? = some (domain.Atom.Literal w) → v = w

/-- A private rule on `key` may exist below part of `region`. -/
def Private (key : name.Text) (region : domain.Pattern) : Prop :=
  ∃ b ∈ k.boundaries, b.key = key ∧ (region.atoms.val.takeWhile literal).length < b.level.atoms.val.length ∧
    Meets b.level region

/-- The rules grant `key` at every name in `region`. -/
def Universal (key : name.Text) (region : domain.Pattern) : Prop := UniversalConj k.rules key region

/-- The same, and no private rule could say otherwise. -/
def Proven (key : name.Text) (region : domain.Pattern) : Prop := k.Universal key region ∧ ¬ k.Private key region

/-- A disclosable forbid covers all of `region`. -/
def Forbidden (key : name.Text) (region : domain.Pattern) : Prop := CampaignCoversP k.rules key region k.errors

/-! ### One check -/

def View (c : request.Check) (p : policy.Preview) : Prop := MethodPreviewSemantics k.method k.rules k.errors c p

/-- A wildcard whose proof could expose a private rule (§3.6). -/
def Withheld (c : request.Check) : Prop :=
  ∃ p, c.address = .Wildcard p ∧ ¬ SearchFilterP k.method c ∧ ¬ TargetIsResource c.target ∧
    k.Private c.permission.key p

/-- Policy refuses the check without reading a row. -/
def Refused (c : request.Check) : Prop := k.Withheld c ∨ k.View c .Refuse

/-- The check needs a row, or a handler, to settle it. -/
def Open (c : request.Check) : Prop := k.View c .Pending

def Excluded (c : request.Check) : Prop := ¬ Permits k.caller.credential c.permission

def CheckDenial (c : request.Check) (st : server.Status) : Prop :=
  ∃ r, Echo c r ∧ Denial k.domain c.reported r st

/-- The denial of the first check that `bad` describes. -/
def FirstDenial (bad : request.Check → Prop) (cs : List request.Check) (st : server.Status) : Prop :=
  ∃ c, First bad cs c ∧ k.CheckDenial c st

/-! ### Names that resolved to nothing (§4.3, Missing Resources) -/

def unconditional (m : descriptor.Method) : List descriptor.Requirement :=
  m.requirements.val.filter fun r => r.condition.isNone

/-- `p` is where a binding looks for the target that `q` locates. -/
def Site (b : descriptor.Binding) (q p : domain.Pattern) : Prop :=
  match b.target with
  | .ParentOf _ => p.atoms.val = above q.atoms.val
  | _ => p = q

/-- The name a read of `range` is authorized at. -/
def ReadSite (b : descriptor.Binding) (range p : domain.Pattern) : Prop :=
  match b.target with
  | .Root => p.atoms.val = []
  | .Resource _ => p = range
  | _ => p.atoms.val = above range.atoms.val

/-- The caller may call `m`, a served read, over all of `range`. -/
def Observes (m : descriptor.Method) (range : domain.Pattern) : Prop :=
  unconditional m ≠ [] ∧ ∀ r ∈ unconditional m, ∃ site, ReadSite r.binding range site ∧
    (r.binding.target = .Root ∨ ∃ q ∈ r.binding.patterns.val, ∃ p, Site r.binding q p ∧ Overlaps p site) ∧
    k.Proven r.permission.key site

/-- `m` returns resources that `range` could name. -/
def Reads (m : descriptor.Method) (range : domain.Pattern) : Prop :=
  ∃ a, m.address = some a ∧ (a.operation = .Get ∨ a.operation = .List) ∧
    ∃ res, First (fun x => x.resource_type = a.resource_type) k.srv.catalog.resources.val res ∧
      ∃ p ∈ res.patterns.val, Overlaps p range

/-- The caller could learn of the miss from a Get or List it may already call. -/
def Observable (range : domain.Pattern) : Prop :=
  range.atoms.val = [] ∨ ∃ m ∈ k.srv.catalog.methods.val, k.Reads m range ∧ k.Observes m range

/-- The check leaves the caller free to learn that a name resolved to nothing. -/
def Discloses (c : request.Check) : Prop :=
  match c.address with
  | .Missing ranges => ranges.val ≠ [] ∧
      ¬ (∀ p ∈ ranges.val, k.Forbidden c.permission.key p) ∧
      ((∀ p ∈ ranges.val, k.Proven c.permission.key p) ∨ ∀ p ∈ ranges.val, k.Observable p)
  | _ => ¬ k.Withheld c ∧ k.View c .Allowed

def Missed (cs : List request.Check) : Prop := ∃ c ∈ cs, ∃ ranges, c.address = .Missing ranges

/-! ### What a method does -/

/-- The kind of access the method makes to its row. -/
noncomputable def kind : server.ReadKind :=
  match k.method.address with
  | some a =>
    match a.operation with
    | .Get | .BatchGet => .Read
    | .Create | .Update | .BatchCreate | .BatchUpdate => .Write
    | .Delete | .BatchDelete => .Delete
    | .List => .List
  | none =>
    if k.method.server_streaming = true then .OpenStream
    else if ServerScans.HasDeleteRequirement k.method.requirements.val then .Delete
    else if ServerScans.HasWriteRequirement k.method.requirements.val then .Write
    else .Read

/-- The filter the handler must still apply to every item. -/
def filter : List server.Obligation := k.method.item_filter.toList.map fun p => .FilterItems p.key

/-- Proceed with these obligations and this one effect. -/
def Does (obligations : List server.Obligation) (effect : server.Effect) (r : Reply) : Prop :=
  ∃ p o, r = .Ok p ∧ p.obligations.val = obligations ∧ p.next = .Complete o ∧
    o.effects.val = [effect] ∧ o.failed_requests.val = []

/-! ## A singular method -/

/-- An indirect name resolved to nothing (§4.3). -/
def ZeroMatch (plan : request.Plan) : Reply → Prop :=
  Unless .Err (k.FirstDenial (fun c => ¬ k.Discloses c) plan.operation.val) <|
  When (k.method.item_filter.isSome) (Refuse fun st => ∃ c, plan.operation.val.head? = some c ∧ k.CheckDenial c st) <|
  When (plan.allow_missing = true ∧ k.kind = .Delete) (Does [] .NoChange) <|
  Refuse (Missing k.domain)

/-- What both reads that a singular method may demand have in common. -/
structure Demand (plan : request.Plan) (revision : Str) (c : request.Check) (d : server.Read) : Prop where
  revision : d.revision = revision.bytes
  subject : d.subject = k.caller.subject_context
  rules : d.rules = k.rules
  errors : d.errors = k.errors
  key : d.key = c.permission.key
  denial : k.CheckDenial c d.denial
  allow_missing : d.allow_missing = plan.allow_missing
  validate_only : d.validate_only = plan.validate_only

/-- Every requirement holds. What remains is the filter, and the row where the method acts on one. -/
def Settled (plan : request.Plan) (revision : Str) : Reply → Prop :=
  When (k.method.server_streaming = true) (Does k.filter .OpenStream) <|
  When (∃ c ∈ plan.operation.val, ∃ p, c.address = .Wildcard p)
    (fun r => ∃ c p, First (fun c => ∃ p, c.address = .Wildcard p) plan.operation.val c ∧
      c.address = .Wildcard p ∧ Does k.filter (.ListRange p) r) <|
  When (k.method.item_filter.isSome) (Does k.filter .NoChange) fun r =>
    ∃ c, plan.operation.val.head? = some c ∧
      match plan.target.getD c.address with
      | .Concrete target =>
        When (k.kind = .List) (Does k.filter (.List target)) (fun r => ∃ p d, r = .Ok p ∧
          p.obligations.val = k.filter ∧ p.next = .Read d ∧ k.Demand plan revision c d ∧
          d.name = target ∧ d.effect = target ∧ d.settled = true ∧
          d.opaque = decide (c.reported ≠ c.permission.key) ∧ d.predicates.val = [] ∧
          d.evaluations.val = [] ∧ d.disclose_missing = true ∧ d.kind = k.kind ∧
          d.invalid = plan.invalid ∧ d.extra_keys.val = []) r
      | _ => Refuse (Invalid k.domain) r

/-- A row may be reported absent to whoever can list its collection (§4.3). -/
def ListsAbove (c : request.Check) (target : name.Name) : Prop :=
  ∃ m ∈ k.srv.catalog.methods.val,
    (∃ a, m.address = some a ∧ a.operation = .List ∧ a.resource_type = c.permission.resource_type) ∧
    unconditional m ≠ [] ∧ ∀ r ∈ unconditional m, ∃ site : name.Name,
      (if r.binding.target = .Root then site.segments.val = [] else Above target site) ∧
      (site.segments.val = [] ∨ ∃ q ∈ r.binding.patterns.val, ∃ p, Site r.binding q p ∧ Binds p site) ∧
      Established k.rules.val r.permission.key site

/-- The rules that bear on `keys` at a row. -/
noncomputable def bearing (target : name.Name) (keys : List name.Text) : List policy.Rule :=
  k.rules.val.filter fun r => Covers r.scope target ∧ ∃ key ∈ keys, key ∈ r.keys.val

/-- The row settles every open check. The handler must supply each predicate it needs, once. -/
def ReadRow (plan : request.Plan) (revision : Str) (c : request.Check) (rest : List request.Check)
    (target : name.Name) (r : Reply) : Prop :=
  let keys := (rest.filter fun d => k.Open d).map fun d => d.permission.key
  let rules := k.bearing target (c.permission.key :: keys)
  When (∃ rule ∈ rules, ∃ p, rule.predicate = some p ∧ p ∉ k.srv.handlers.predicates.val) (Refuse (k.CheckDenial c))
    (fun r => ∃ p d, r = .Ok p ∧ p.obligations.val = .Predicate c.permission.key target :: k.filter ∧
      p.next = .Read d ∧ k.Demand plan revision c d ∧ d.name = target ∧
      d.effect = (match plan.target with | some (.Concrete n) => n | _ => target) ∧ d.settled = false ∧
      d.opaque = (plan.allow_missing && c.indirect) ∧
      d.predicates.val = (rules.filterMap fun r => r.predicate).eraseDups ∧
      d.evaluations.val = (rules.filter fun r => r.may_error).map
        (fun r => ⟨r.source, r.scope, r.predicate, r.effect⟩) ∧
      d.disclose_missing = decide (k.ListsAbove c target) ∧
      d.kind = (if k.method.server_streaming = true then .OpenStream else k.kind) ∧
      d.invalid = (plan.invalid || decide (plan.target = some .Unbound)) ∧ d.extra_keys.val = keys) r

/-- The first open check decides what could settle the request. -/
def Residual (plan : request.Plan) (revision : Str) (r : Reply) : Prop :=
  ∃ before c rest, plan.operation.val = before ++ c :: rest ∧ k.Open c ∧ (∀ d ∈ before, ¬ k.Open d) ∧
    match c.address with
    | .Wildcard p =>
      (Unless .Err (k.FirstDenial k.Open rest) <|
       When (SearchFilterP k.method c ∧ before = [])
         (Does (.FilterParents c.permission.key p :: k.filter) (.ListRange p)) <|
       When (TargetIsResource c.target ∧ k.Serves k.srv.handlers.wildcard_gets)
         (Does [.Resolve c.permission.key p] .NoChange) <|
       Refuse (k.CheckDenial c)) r
    | .Concrete target =>
      When (∀ d ∈ rest, k.Open d → d.address = .Concrete target) (k.ReadRow plan revision c rest target)
        (Refuse (k.CheckDenial c)) r
    | _ => False

/-- One request of a method that is no batch. -/
def Singular (plan : request.Plan) (revision : Str) : Reply → Prop :=
  When (plan.operation.val = []) (Refuse (Denial k.domain k.key [])) <|
  When (k.method.item_filter.isSome ∧ ¬ k.Serves k.srv.handlers.item_filters)
    (Refuse fun st => ∃ c, plan.operation.val.head? = some c ∧ k.CheckDenial c st) <|
  Unless .Err (k.FirstDenial k.Excluded plan.operation.val) <|
  When (Missed plan.operation.val) (k.ZeroMatch plan) <|
  Unless .Err (k.FirstDenial k.Refused plan.operation.val) <|
  When (∃ c ∈ plan.operation.val, k.Open c) (k.Residual plan revision) (k.Settled plan revision)

/-! ## A batch (§4.3, Batch Methods) -/

/-- An atomic refusal names the batch's parent as supplied, and never an item. -/
def BatchDenial (plan : request.Plan) (st : server.Status) : Prop :=
  ∃ r, (match plan.parent with | some c => Shown c.supplied.val r | none => r = []) ∧ Denial k.domain k.key r st

/-- A binding that can only name the service root or a child of it. -/
def AtRoot (b : descriptor.Binding) : Prop :=
  ∀ p ∈ b.patterns.val, match b.target with
    | .Root => True
    | .Parent _ => p.atoms.val = []
    | _ => above p.atoms.val = []

/-- Every item the method could take has the service root as its parent. -/
def ItemsAtRoot : Prop :=
  match k.method.address with
  | some a => a.binding.per_item = true ∧ AtRoot a.binding
  | none => (∃ r ∈ k.method.requirements.val, r.binding.per_item = true) ∧
      ∀ r ∈ k.method.requirements.val, r.binding.per_item = true → AtRoot r.binding

/-- Where the items of the batch all live, when that is known. -/
def Region (plan : request.Plan) (p : domain.Pattern) : Prop :=
  match plan.parent with
  | some c =>
    match c.address with
    | .Concrete n => p.atoms.val = n.segments.val.map .Literal
    | .Wildcard q => p = q
    | _ => False
  | none => k.ItemsAtRoot ∧ p.atoms.val = []

/-- The caller holds every key the item would require throughout the batch's region. -/
def MayReport (plan : request.Plan) (item : request.Item) : Prop :=
  ∃ region, k.Region plan region ∧ (item.checks.val ≠ [] ∨ item.address.isSome) ∧
    ∀ c ∈ item.checks.val,
      if c.target = .Root then ∃ root, root.atoms.val = [] ∧ k.Universal c.permission.key root
      else (∀ r ∈ k.rules.val, ¬ (r.effect = .Forbid ∧ c.permission.key ∈ r.keys.val ∧ ScopesTouchP region r.scope)) ∧
        k.Proven c.permission.key region

def Unbound (c : request.Check) : Prop := c.address = .Unbound

/-- What settles one item, in the order its singular method would report it. -/
def ItemStatus (plan : request.Plan) (item : request.Item) : Option server.Status → Prop :=
  Unless some (k.FirstDenial k.Excluded item.checks.val) <|
  When (Missed item.checks.val)
    (Unless some (k.FirstDenial (fun c => ¬ k.Discloses c) item.checks.val) <|
      fun s => ∃ st, Missing k.domain st ∧ s = some st) <|
  Unless some (k.FirstDenial (fun c => ¬ Unbound c ∧ k.Refused c) item.checks.val) <|
  Unless some (k.FirstDenial k.Open item.checks.val) <|
  When (item.address = some .Unbound ∨ ∃ c ∈ item.checks.val, Unbound c)
    (When (k.MayReport plan item) (fun s => ∃ st, Invalid k.domain st ∧ s = some st) <|
      Unless some (k.FirstDenial Unbound item.checks.val) <|
      fun s => ∃ st, Denial k.domain k.key [] st ∧ s = some st) <|
  When (item.invalid = true) (fun s => ∃ st, Invalid k.domain st ∧ s = some st) (fun s => s = none)

/-- The row an item acts on: its own name, or the first a check of it binds. -/
def target (item : request.Item) : Option name.Name := ServerScans.itemTargetSpec item

/-- What the batch does to one item's row. -/
noncomputable def effect (item : request.Item) : Option server.Effect :=
  (target item).bind fun n => match k.kind with
    | .Read => some (.Read n)
    | .Write => some (.Write n)
    | .Delete => some (.Delete n)
    | .List => some (.List n)
    | .OpenStream => none

/-- Every item must pass. A denial outranks a malformed item, and that a missing one. -/
def Atomic (plan : request.Plan) (statuses : List (Option server.Status)) : Reply → Prop :=
  When (∃ st, some st ∈ statuses ∧ st.code = .PermissionDenied) (Refuse (k.BatchDenial plan)) <|
  When (plan.invalid = true ∨ ∃ st, some st ∈ statuses ∧ st.code ≠ .NotFound) (Refuse (Invalid k.domain)) <|
  When (∃ st, some st ∈ statuses) (Refuse (Missing k.domain)) fun r =>
    ∃ p o, r = .Ok p ∧ p.obligations.val = [] ∧ p.next = .Complete o ∧
      o.effects.val = plan.items.val.filterMap k.effect ∧ o.failed_requests.val = []

/-- Each failure is reported at its request index, unless every item failed or the request itself is malformed. -/
def Partial (plan : request.Plan) (statuses : List (Option server.Status)) : Reply → Prop :=
  When (none ∉ statuses) (Refuse (Aborted k.domain)) <|
  When (plan.invalid = true) (Refuse (Invalid k.domain)) fun r =>
    ∃ p o, r = .Ok p ∧ p.obligations.val = [.PartialBatch] ∧ p.next = .Complete o ∧
      o.effects.val = (plan.items.val.zip statuses).filterMap
        (fun (item, s) => if s = none then k.effect item else none) ∧
      o.failed_requests.val.map (fun (i, st) => (i.val, st)) =
        statuses.zipIdx.filterMap fun (s, i) => s.map fun st => (i, st)

/-- The request asks for partial success and the method allows it. -/
def Partly (plan : request.Plan) : Prop :=
  plan.partial = true ∧ ∃ b, k.method.batch = some b ∧ b.partial ≠ .Never

def Batch (plan : request.Plan) : Reply → Prop :=
  Unless .Err (k.FirstDenial k.Excluded plan.operation.val) <|
  Unless .Err (k.FirstDenial k.Refused plan.operation.val) <|
  When (∃ c ∈ plan.operation.val, k.Open c) (Refuse (k.BatchDenial plan)) <|
  When (k.Partly plan ∧ ¬ k.Serves k.srv.handlers.partial_batches) (Refuse (k.BatchDenial plan)) <|
  When (plan.items.val = [])
    (When (∃ blank, plan.blank = some blank ∧ k.MayReport plan blank) (Refuse (Invalid k.domain))
      (Refuse (k.BatchDenial plan))) fun r =>
    ∃ statuses : List (Option server.Status), statuses.length = plan.items.val.length ∧
      (∀ (i : Nat) item s, plan.items.val[i]? = some item → statuses[i]? = some s → k.ItemStatus plan item s) ∧
      When (k.Partly plan) (k.Partial plan statuses) (k.Atomic plan statuses) r

def Planned (plan : request.Plan) (revision : Str) : Reply → Prop :=
  When (plan.items.val ≠ [] ∨ k.method.batch.isSome) (k.Batch plan) (k.Singular plan revision)

end Case

/-! ## Any call -/

/-- The body is a request of this method, and means this message. Protobuf bytes mean what the wire format says. -/
def Means (s : descriptor.schema.Schema) (m : descriptor.Method) (body : request.Body) (message : request.Message) : Prop :=
  match body with
  | .Protobuf b => BinaryRules.Reads s m b.val message
  | .ProtoJson b => request.json.decode s m (alloc.vec.Vec.deref b) = .ok (.Ok message)

/-- The plan a body asks for, by the rules of §§4.1 to 4.5. A body that means no message has none. -/
def BodyPlan (s : descriptor.schema.Schema) (m : descriptor.Method) (body : request.Body) (aliases : List alias.Alias) :
    Option request.Plan → Prop
  | some plan => ∃ message, Means s m body message ∧ PlanRules.Plans message m aliases plan
  | none => ∀ message, ¬ Means s m body message

/-- The plan a binding returned, if any. Which error it gave is not the caller's to learn. -/
def bound (r : core.result.Result request.Plan request.DecodeError) : Option request.Plan :=
  match r with
  | .Ok plan => some plan
  | .Err _ => none

/-- Every way the server may answer a call. -/
def Answered (srv : server.Server) (caller : server.Caller) (call : request.Call) (revision : Str)
    (aliases : Slice alias.Alias) : Reply → Prop :=
  let domain := ServerFlow.domainOf srv
  let denied := Refuse (Denial domain ServerFlow.emptyText [])
  When (¬ ∀ a ∈ aliases.val, Alias.ValidAlias srv.catalog a) (Refuse (Fault domain)) <|
  When (∀ m ∈ srv.catalog.methods.val, m.rpc ≠ call.rpc) denied fun r =>
    ∃ m, First (fun m => m.rpc = call.rpc) srv.catalog.methods.val m ∧
      match m.disposition with
      | .Unimplemented => Refuse (Unserved domain) r
      | .Undeclared => denied r
      | .HandlerPolicy policy =>
        When (policy ∈ srv.handlers.policies.val) (Case.Does [.HandlerPolicy policy] .NoChange) denied r
      | .Requirements =>
        (When (m.requirements.val = []) (Refuse (Denial domain (ServerHelpers.methodKeySpec m) [])) <|
         When (revision.bytes.val = []) (Refuse (Fault domain)) <|
         When (Grants.Faulty srv.policy srv.catalog caller srv.projection) (Refuse (Fault domain)) fun r =>
          ∃ rules : alloc.vec.Vec policy.Rule, Grants.Rules srv.policy srv.catalog caller rules.val ∧
            ∃ bound, BodyPlan srv.catalog.schema m call.body aliases.val bound ∧
              match bound with
              | none => Refuse (Denial domain (ServerHelpers.methodKeySpec m) []) r
              | some plan => Case.Planned ⟨srv, caller, m, rules⟩ plan revision r) r

/-! ## At most one answer -/

def Unique (P : α → Prop) : Prop := ∀ x y, P x → P y → x = y

theorem Unique.when {p : Prop} {a b : α → Prop} (ha : p → Unique a) (hb : ¬ p → Unique b) : Unique (When p a b) := by
  rintro x y (⟨h, hx⟩ | ⟨h, hx⟩) (⟨h', hy⟩ | ⟨h', hy⟩)
  · exact ha h x y hx hy
  · exact (h' h).elim
  · exact (h h').elim
  · exact hb h x y hx hy

theorem Unique.unless {says : σ → α} {refusal : σ → Prop} {rest : α → Prop} (hr : Unique refusal)
    (h : Unique rest) : Unique (Unless says refusal rest) := by
  rintro x y (⟨s, hs, rfl⟩ | ⟨no, hx⟩) (⟨t, ht, rfl⟩ | ⟨no', hy⟩)
  · rw [hr s t hs ht]
  · exact (no' s hs).elim
  · exact (no t ht).elim
  · exact h x y hx hy

theorem Unique.refuse {refusal} (h : Unique refusal) : Unique (Refuse refusal) := by
  rintro x y ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; rw [h s t hs ht]

theorem mapped {xs ys : List Std.U8} (h : xs.map UScalar.val = ys.map UScalar.val) : xs = ys :=
  List.map_inj_right (fun _ _ => UScalar.val_inj) |>.mp h

theorem said_inj {s t : name.Text} (h : said s = said t) : s = t := Slice.val_inj (mapped h)

theorem Fixed.unique {code reason message domain} : Unique (Fixed code reason message domain) := by
  rintro ⟨c, m, r, d, p, e⟩ ⟨c', m', r', d', p', e'⟩ hx hy
  cases hx; cases hy
  simp only at *
  subst_vars
  congr
  · exact said_inj (by simp_all)
  · exact said_inj (by simp_all)
  · exact Slice.val_inj (by simp_all)
  · exact Slice.val_inj (by simp_all)

theorem Denial.unique {domain key resource} : Unique (Denial domain key resource) := by
  rintro ⟨c, m, r, d, p, e⟩ ⟨c', m', r', d', p', e'⟩ hx hy
  cases hx; cases hy
  simp only at *
  subst_vars
  congr
  · exact said_inj (by simp_all)
  · exact said_inj (by simp_all)
  · exact Slice.val_inj (by simp_all)

theorem Shown.unique {s} : Unique (Shown s) := by
  have shorter : ∀ kept rest kept' rest' : List Std.U8, kept ++ rest = kept' ++ rest' →
      kept.length < kept'.length →
      (∀ b after, rest = b :: after → 65536 ≤ (kept.flatMap shown).length ∧ (b.val < 128 ∨ 192 ≤ b.val)) →
      ¬ ∀ before b after, kept' = before ++ b :: after →
        (before.flatMap shown).length < 65536 ∨ (128 ≤ b.val ∧ b.val < 192) := by
    intro kept rest kept' rest' same less stop go
    obtain ⟨more, eq⟩ : ∃ more, kept' = kept ++ more := by
      rcases List.append_eq_append_iff.mp same with ⟨a, h, _⟩ | ⟨a, h, _⟩
      · exact ⟨a, h⟩
      · simp [h] at less; omega
    subst eq
    cases more with
    | nil => simp at less
    | cons b after =>
      have h := stop b (after ++ rest') (by simpa using same)
      have h' := go kept b after rfl
      omega
  rintro x y ⟨kept, rest, e, hx, go, stop⟩ ⟨kept', rest', e', hy, go', stop'⟩
  have same := e.symm.trans e'
  rcases Nat.lt_trichotomy kept.length kept'.length with h | h | h
  · exact (shorter _ _ _ _ same h stop go').elim
  · have := (List.append_inj same h).1
    subst this
    exact mapped (hx.trans hy.symm)
  · exact (shorter _ _ _ _ same.symm h stop' go).elim

theorem spells_unique {t : name.Text} : Unique (Spells t.val) := fun x y hx hy => by
  have h := ((NameParse.success utf8Test t x).mpr hx).symm.trans ((NameParse.success utf8Test t y).mpr hy)
  cases h; rfl

theorem Echo.unique {c} : Unique (Echo c) := by
  refine Unique.when (fun _ => ?_) fun _ => Shown.unique
  rintro x y ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  rw [spells_unique p q hp hq]

namespace Case
variable {k : Case}

theorem CheckDenial.unique {c} : Unique (k.CheckDenial c) := by
  rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
  cases Echo.unique r s hr hs
  exact Denial.unique x y hx hy

theorem FirstDenial.unique {bad cs} : Unique (k.FirstDenial bad cs) := by
  rintro x y ⟨c, hc, hx⟩ ⟨d, hd, hy⟩
  cases hc.unique hd
  exact CheckDenial.unique x y hx hy

theorem BatchDenial.unique {plan} : Unique (k.BatchDenial plan) := by
  rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
  have : r = s := by
    cases h : plan.parent with
    | none => rw [h] at hr hs; exact hr.trans hs.symm
    | some c => rw [h] at hr hs; exact Shown.unique r s hr hs
  subst this
  exact Denial.unique x y hx hy

theorem headDenial {cs : List request.Check} :
    Unique fun st => ∃ c, cs.head? = some c ∧ k.CheckDenial c st := by
  rintro x y ⟨c, hc, hx⟩ ⟨d, hd, hy⟩
  cases hc.symm.trans hd
  exact CheckDenial.unique x y hx hy

theorem proceed_eq {p q : server.Proceed} (h : p.obligations.val = q.obligations.val) (n : p.next = q.next) :
    p = q := by
  obtain ⟨po, pn⟩ := p; obtain ⟨qo, qn⟩ := q
  cases Slice.val_inj h; cases n; rfl

theorem outcome_eq {p q : server.Outcome} (h : p.effects.val = q.effects.val)
    (n : p.failed_requests.val = q.failed_requests.val) : p = q := by
  obtain ⟨po, pn⟩ := p; obtain ⟨qo, qn⟩ := q
  cases Slice.val_inj h; cases Slice.val_inj n; rfl

theorem Does.unique {os e} : Unique (Does os e) := by
  rintro x y ⟨p, o, rfl, ho, hn, he, hf⟩ ⟨q, u, rfl, ho', hn', he', hf'⟩
  cases outcome_eq (he.trans he'.symm) (hf.trans hf'.symm)
  rw [proceed_eq (ho.trans ho'.symm) (hn.trans hn'.symm)]

theorem ZeroMatch.unique {plan} : Unique (k.ZeroMatch plan) :=
  .unless FirstDenial.unique <| .when (fun _ => .refuse headDenial) fun _ =>
    .when (fun _ => Does.unique) fun _ => .refuse Fixed.unique

theorem read_eq {plan revision c} {d e : server.Read} (hd : k.Demand plan revision c d)
    (he : k.Demand plan revision c e) (h : d.name = e.name ∧ d.effect = e.effect ∧ d.settled = e.settled ∧
      d.opaque = e.opaque ∧ d.predicates.val = e.predicates.val ∧ d.evaluations.val = e.evaluations.val ∧
      d.disclose_missing = e.disclose_missing ∧ d.kind = e.kind ∧ d.invalid = e.invalid ∧
      d.extra_keys.val = e.extra_keys.val) : d = e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hp := Slice.val_inj h5
  have hv := Slice.val_inj h6
  have hx := Slice.val_inj h10
  have hs := CheckDenial.unique _ _ hd.denial he.denial
  have ⟨a1, a2, a3, a4, a5, _, a7, a8⟩ := hd
  have ⟨b1, b2, b3, b4, b5, _, b7, b8⟩ := he
  cases d; cases e
  simp only at *
  subst_vars
  rfl

theorem Settled.unique {plan revision} : Unique (k.Settled plan revision) := by
  refine .when (fun _ => Does.unique) fun _ => .when (fun _ => ?_) fun _ =>
    .when (fun _ => Does.unique) fun _ => ?_
  · rintro x y ⟨c, p, hc, hp, hx⟩ ⟨d, q, hd, hq, hy⟩
    cases hc.unique hd
    cases hp.symm.trans hq
    exact Does.unique x y hx hy
  · rintro x y ⟨c, hc, hx⟩ ⟨d, hd, hy⟩
    cases hc.symm.trans hd
    generalize plan.target.getD c.address = a at hx hy
    cases a
    case Concrete =>
      refine Unique.when (fun _ => Does.unique) (fun _ => ?_) x y hx hy
      rintro x y ⟨p, d, rfl, ho, hn, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        ⟨q, e, rfl, ho', hn', he, h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩
      cases read_eq hd he ⟨h1.trans h1'.symm, h2.trans h2'.symm, h3.trans h3'.symm, h4.trans h4'.symm,
        h5.trans h5'.symm, h6.trans h6'.symm, h7.trans h7'.symm, h8.trans h8'.symm, h9.trans h9'.symm,
        h10.trans h10'.symm⟩
      rw [proceed_eq (ho.trans ho'.symm) (hn.trans hn'.symm)]
    all_goals exact Unique.refuse Fixed.unique x y hx hy

theorem ReadRow.unique {plan revision c rest target} : Unique (k.ReadRow plan revision c rest target) := by
  refine .when (fun _ => .refuse CheckDenial.unique) fun _ => ?_
  rintro x y ⟨p, d, rfl, ho, hn, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    ⟨q, e, rfl, ho', hn', he, h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩
  cases read_eq hd he ⟨h1.trans h1'.symm, h2.trans h2'.symm, h3.trans h3'.symm, h4.trans h4'.symm,
    h5.trans h5'.symm, h6.trans h6'.symm, h7.trans h7'.symm, h8.trans h8'.symm, h9.trans h9'.symm,
    h10.trans h10'.symm⟩
  rw [proceed_eq (ho.trans ho'.symm) (hn.trans hn'.symm)]

theorem split_unique {P : α → Prop} {before before' rest rest' : List α} {c c'}
    (h : before ++ c :: rest = before' ++ c' :: rest') (hc : P c) (hb : ∀ d ∈ before, ¬ P d) (hc' : P c')
    (hb' : ∀ d ∈ before', ¬ P d) : before = before' ∧ c = c' ∧ rest = rest' := by
  induction before generalizing before' with
  | nil =>
    cases before' with
    | nil => simpa using h
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact (hb' y (.head _) (h.1 ▸ hc)).elim
  | cons x xs ih =>
    cases before' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact (hb x (.head _) (h.1 ▸ hc')).elim
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := ih h (fun d hd => hb d (.tail _ hd)) (fun d hd => hb' d (.tail _ hd))
      exact ⟨rfl, rfl, rfl⟩

theorem Residual.unique {plan revision} : Unique (k.Residual plan revision) := by
  rintro x y ⟨before, c, rest, e, hc, hb, hx⟩ ⟨before', c', rest', e', hc', hb', hy⟩
  obtain ⟨rfl, rfl, rfl⟩ := split_unique (P := k.Open) (e.symm.trans e') hc hb hc' hb'
  generalize h : c.address = a at hx hy
  cases a
  case Wildcard => exact Unique.unless FirstDenial.unique (.when (fun _ => Does.unique) fun _ =>
      .when (fun _ => Does.unique) fun _ => .refuse CheckDenial.unique) x y hx hy
  case Concrete => exact Unique.when (fun _ => ReadRow.unique) (fun _ => .refuse CheckDenial.unique) x y hx hy
  all_goals exact hx.elim

theorem Singular.unique {plan revision} : Unique (k.Singular plan revision) :=
  .when (fun _ => .refuse Denial.unique) fun _ => .when (fun _ => .refuse headDenial) fun _ =>
    .unless FirstDenial.unique <| .when (fun _ => ZeroMatch.unique) fun _ => .unless FirstDenial.unique <|
    .when (fun _ => Residual.unique) fun _ => Settled.unique

theorem some_unique {P : server.Status → Prop} (h : Unique P) :
    Unique fun s : Option server.Status => ∃ st, P st ∧ s = some st := by
  rintro x y ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; rw [h s t hs ht]

theorem ItemStatus.unique {plan item} : Unique (k.ItemStatus plan item) :=
  .unless FirstDenial.unique <|
  .when (fun _ => .unless FirstDenial.unique (some_unique Fixed.unique)) fun _ =>
  .unless FirstDenial.unique <| .unless FirstDenial.unique <|
  .when (fun _ => .when (fun _ => some_unique Fixed.unique) fun _ =>
    .unless FirstDenial.unique (some_unique Denial.unique)) fun _ =>
  .when (fun _ => some_unique Fixed.unique) fun _ _ _ hx hy => hx.trans hy.symm

theorem Atomic.unique {plan ss} : Unique (k.Atomic plan ss) := by
  refine .when (fun _ => .refuse BatchDenial.unique) fun _ => .when (fun _ => .refuse Fixed.unique) fun _ =>
    .when (fun _ => .refuse Fixed.unique) fun _ => ?_
  rintro x y ⟨p, o, rfl, ho, hn, he, hf⟩ ⟨q, u, rfl, ho', hn', he', hf'⟩
  cases outcome_eq (he.trans he'.symm) (hf.trans hf'.symm)
  rw [proceed_eq (ho.trans ho'.symm) (hn.trans hn'.symm)]

theorem Partial.unique {plan ss} : Unique (k.Partial plan ss) := by
  refine .when (fun _ => .refuse Fixed.unique) fun _ => .when (fun _ => .refuse Fixed.unique) fun _ => ?_
  rintro x y ⟨p, o, rfl, ho, hn, he, hf⟩ ⟨q, u, rfl, ho', hn', he', hf'⟩
  have same : o.failed_requests.val = u.failed_requests.val :=
    List.map_inj_right (fun a b h => by
      obtain ⟨i, s⟩ := a; obtain ⟨j, t⟩ := b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h, rfl⟩ := h
      rw [UScalar.val_inj h]) |>.mp (hf.trans hf'.symm)
  cases outcome_eq (he.trans he'.symm) same
  rw [proceed_eq (ho.trans ho'.symm) (hn.trans hn'.symm)]

theorem Batch.unique {plan} : Unique (k.Batch plan) := by
  refine .unless FirstDenial.unique <| .unless FirstDenial.unique <|
    .when (fun _ => .refuse BatchDenial.unique) fun _ => .when (fun _ => .refuse BatchDenial.unique) fun _ =>
    .when (fun _ => .when (fun _ => .refuse Fixed.unique) fun _ => .refuse BatchDenial.unique) fun _ => ?_
  rintro x y ⟨ss, len, hs, hx⟩ ⟨ts, len', ht, hy⟩
  have : ss = ts := by
    apply List.ext_getElem (len.trans len'.symm)
    intro i h h'
    have hi : i < plan.items.val.length := len ▸ h
    exact ItemStatus.unique _ _ (hs i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem h))
      (ht i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem h'))
  subst this
  exact Unique.when (fun _ => Partial.unique) (fun _ => Atomic.unique) x y hx hy
end Case

/-- **Functionality.** The contract's rules never admit two answers to one call. -/
theorem Answered.unique {srv caller call revision aliases}
    (one : ∀ m, Unique (BodyPlan srv.catalog.schema m call.body aliases.val)) :
    Unique (Answered srv caller call revision aliases) := by
  refine .when (fun _ => .refuse Fixed.unique) fun _ => .when (fun _ => .refuse Denial.unique) fun _ => ?_
  rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
  cases hm.unique hn
  generalize m.disposition = d at hx hy
  cases d
  case Unimplemented => exact Unique.refuse Fixed.unique x y hx hy
  case Undeclared => exact Unique.refuse Denial.unique x y hx hy
  case HandlerPolicy => exact Unique.when (fun _ => Case.Does.unique) (fun _ => .refuse Denial.unique) x y hx hy
  case Requirements =>
    refine Unique.when (fun _ => .refuse Denial.unique) (fun _ => .when (fun _ => .refuse Fixed.unique)
      fun _ => .when (fun _ => .refuse Fixed.unique) fun _ => ?_) x y hx hy
    rintro x y ⟨g, hg, b, hb, hx⟩ ⟨g', hg', b', hb', hy⟩
    cases Slice.val_inj (hg.unique hg')
    cases one m _ _ hb hb'
    split at hx
    · exact Unique.refuse Denial.unique x y hx hy
    · exact Unique.when (fun _ => Case.Batch.unique) (fun _ => Case.Singular.unique) x y hx hy
end AuthzProof.Answer
