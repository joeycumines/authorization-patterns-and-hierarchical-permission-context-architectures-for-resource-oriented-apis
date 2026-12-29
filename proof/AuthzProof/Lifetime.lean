module
public import AuthzProof.AdviceAgreed
public import AuthzProof.AdviceInformed
public import AuthzProof.ProjectionCache
public import AuthzProof.GatewayServe

/-! §§1.1, 3.8, 4.1, 4.3, 4.4. **One deployment, the service and its clients together.** A service starts from
    descriptor bytes and a policy. Edits, calls by any principals, HTTP requests, point checks and context
    queries then follow in any order. A client is handed bytes the service wrote, or bytes that do not
    decode, in any order and at any time. What the client then offers is what the service answers at the
    publication the client learned from. When that is still the current publication, it is what the service
    answers now. What the client knows is taken from the run and never assumed. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Lifetime
open Gives Advice AdviceTruth AdviceOffer AdviceEnforced AdviceAgreed AdviceDelivered ClientTruth Client History
open ProjectionServer FromDescriptors Grants Publication Binder
open Enforcement (Mappings ValidMappings)
open ServerHistory (Current Input invoke Held)
open Authorization (Bound Boot boot Boots)
open ContextWire (Encoding)

/-! ## The service -/

/-- What reaches the service: any event of `ServerHistory`, a call that arrives over HTTP, or a context query, asked directly, through a pin
    with the aliases the host verified, or of a proof the host shares between sessions. -/
inductive Act where
  | serve (input : Input)
  | web (caller : server.Caller) (revision : Str) (rest : Transcoding.Rest) (aliases : Mappings)
  | ask (caller : server.Caller) (q : context.Query) (snapshot : context.Snapshot)
  | relay (caller : server.Caller) (revision : Str) (q : context.Query) (snapshot : context.Snapshot) (aliases : Mappings)
  | reuse (caller : server.Caller) (revision : Str) (q : context.Query) (snapshot : context.Snapshot) (aliases : Mappings)
      (proof : server.cache.SharedProof) (deps : server.cache.Dependencies) (now : freshness.Timestamp)

/-- An answered query, with the service as it was. -/
structure Post where
  state : server.Server
  caller : server.Caller
  q : context.Query
  snapshot : context.Snapshot
  aliases : Mappings
  response : context.Response

inductive Seen where
  | served (e : ServerHistory.Event)
  | refused (status : server.Status)
  | unanswered (e : server.QueryError)
  | missed
  | noRoute (e : request.gateway.GatewayError)
  | noCall (e : request.gateway.GatewayError)
  | posted (p : Post)

def Seen.posts : Seen → List Post
  | .posted p => [p]
  | _ => []

/-- Everything the run answered. -/
def Posts (seen : List (Seen × server.Server)) : List Post := seen.flatMap (·.1.posts)

def noted (s : server.Server) (caller : server.Caller) (q : context.Query) (snapshot : context.Snapshot) (aliases : Mappings) : QueryReply → Seen
  | .Ok out => .posted ⟨s, caller, q, snapshot, aliases, out.response⟩
  | .Err e => .unanswered e

def shared (s : server.Server) (caller : server.Caller) (q : context.Query) (snapshot : context.Snapshot) (aliases : Mappings) :
    core.result.Result (Option context.Response) server.QueryError → Seen
  | .Ok (some r) => .posted ⟨s, caller, q, snapshot, aliases, r⟩
  | .Ok none => .missed
  | .Err e => .unanswered e

/-- Call sequencing only: a query leaves the service as it was. -/
def act (s : server.Server) : Act → Result (Seen × server.Server)
  | .serve input => do
    let (e, t) ← invoke s input
    return (.served e, t)
  | .web caller revision rest aliases => do
    match ← request.gateway.Gateway.new s.store.catalog rest.rpc rest.verb rest.template rest.mapping with
    | .Err e => return (.noRoute e, s)
    | .Ok g =>
    match ← g.normalize rest.asked rest.target rest.body rest.headers with
    | .Err e => return (.noCall e, s)
    | .Ok sent =>
      let (e, t) ← invoke s (.rpc caller revision ⟨sent.call.rpc, sent.call.encoding, sent.call.body⟩ aliases)
      return (.served e, t)
  | .ask caller q snapshot => do
    return (noted s caller q snapshot Plain (← server.Server.query_permission_contexts s caller q snapshot), s)
  | .relay caller revision q snapshot aliases => do
    match ← server.Server.pin s caller revision with
    | .Err status => return (.refused status, s)
    | .Ok pin => return (noted s caller q snapshot aliases (← server.point.Pin.query_with_aliases pin q snapshot aliases), s)
  | .reuse caller revision q snapshot aliases proof deps now => do
    match ← server.Server.pin s caller revision with
    | .Err status => return (.refused status, s)
    | .Ok pin => return (shared s caller q snapshot aliases (← server.cache.Pin.restamp pin proof q aliases snapshot deps now), s)

/-- The route the request came in on is a declared one, opened as the gateway requires. -/
abbrev Routed (s : server.Server) (rest : Transcoding.Rest) (g : request.gateway.Gateway) : Prop :=
  Transcoding.Registered s.store.catalog rest.rpc rest.verb rest.template rest.mapping g

def Rule (s : server.Server) : Act → Seen × server.Server → Prop
  | .serve input => fun out => ∃ o, ServerHistory.Rule Bound s input o ∧ out = (.served o.1, o.2)
  | .web caller revision rest aliases => fun out =>
    (∃ e, (∀ g, ¬ Routed s rest g) ∧ out = (.noRoute e, s)) ∨
    (∃ e g, Routed s rest g ∧ (∀ r, ¬ Transcoding.Asks s.store.catalog rest r) ∧ out = (.noCall e, s)) ∨
    ∃ r, Transcoding.Asks s.store.catalog rest r ∧
      ∃ o, ServerHistory.Rule Bound s (.rpc caller revision ⟨r.call.rpc, r.call.encoding, r.call.body⟩ aliases) o ∧ out = (.served o.1, o.2)
  | .ask caller q snapshot => fun out => ∃ r, Reported s caller q snapshot r ∧ out = (noted s caller q snapshot Plain r, s)
  | .relay caller revision q snapshot aliases =>
    Stage (Pinned s caller revision) (fun e => (.refused e, s)) fun pin out =>
      ∃ r, Queried s pin.authority q snapshot aliases r ∧ out = (noted s caller q snapshot aliases r, s)
  | .reuse caller revision q snapshot aliases proof deps now =>
    Stage (Pinned s caller revision) (fun e => (.refused e, s)) fun pin out =>
      ∃ r, ProjectionCache.Restamped pin proof q aliases snapshot deps now r ∧ out = (shared s caller q snapshot aliases r, s)

/-- A query the host can present for this caller: parsed anchors, text that is text, times in range. -/
structure Asks (s : server.Server) (caller : server.Caller) (q : context.Query) (snapshot : context.Snapshot) : Prop where
  held : Invocation s caller
  names : ∀ n ∈ q.anchors.val, Canonical n
  room : ∀ revision a, AuthorityFor s caller revision (.Ok a) → Presentable s a.rules.val.length q
  text : Supplied caller q snapshot

/-- §3.8. The proof came from an answer of this library, and the host keeps the promise of `Dependencies`: under
    equal dependencies the rules, declarations and boundaries behind it are the ones this caller has now. -/
structure Borrowed (s : server.Server) (caller : server.Caller) (q : context.Query) (proof : server.cache.SharedProof)
    (later : server.cache.Dependencies) : Prop where
  origin : ∃ (origin : server.Pin) (asked : context.Query) (before : context.Snapshot) (first : Mappings)
      (deps : server.cache.Dependencies) (o : server.QueryOutput),
    Queried origin.server origin.authority asked before first (.Ok o) ∧ ProjectionCache.Lends o deps (some proof) ∧
    FreshnessComplete.RevisionValid deps.revision ∧ Utf8Valid deps.revision.authority.bytes.val ∧
    ∀ revision pin, Pinned s caller revision (.Ok pin) → ProjectionCache.Promised origin pin deps later
  revision : FreshnessComplete.RevisionValid later.revision
  expiry : Time.Valid proof.proof_expiry
  room : ∀ revision pin, Pinned s caller revision (.Ok pin) → ∀ n, Canonical n →
    (ProjectionCache.Wanted pin q later n).text.length < UScalarTy.Usize.size

/-- What each event supplies in the state it meets. -/
def Fits (i : Installation) (s : server.Server) : Act → Prop
  | .serve input => Authorization.Fits i s input
  | .web caller _ rest aliases => Invocation s caller ∧ Transcoding.Held_ i rest aliases
  | .ask caller q snapshot => Asks s caller q snapshot
  | .relay caller _ q snapshot aliases => Asks s caller q snapshot ∧ PlanNames.Targets (.Verified aliases)
  | .reuse caller _ q snapshot aliases proof deps _ =>
    (Asks s caller q snapshot ∧ PlanNames.Targets (.Verified aliases)) ∧ Borrowed s caller q proof deps

def Presents (i : Installation) : server.Server → List Act → Prop
  | _, [] => True
  | s, x :: xs => Fits i s x ∧ ∀ out, Rule s x out → Presents i out.2 xs

/-- An answer computed from the rules its caller had. -/
structure Post.Sound (i : Installation) (p : Post) : Prop where
  current : Current i p.state
  asks : Asks p.state p.caller p.q p.snapshot
  told : ∃ revision a snapshot, AuthorityFor p.state p.caller revision (.Ok a) ∧ snapshot.source = p.snapshot.source ∧
    Time.Valid snapshot.proof_expiry ∧ Time.Valid snapshot.session_expiry ∧
    Projects p.state a p.q snapshot p.aliases p.response

theorem pinned_for {s caller revision pin} (h : Pinned s caller revision (.Ok pin)) :
    pin.server = s ∧ AuthorityFor s caller revision (.Ok pin.authority) := by
  obtain ⟨_, a, b, c, d, e, f⟩ := pinned_fields h
  exact ⟨a, _, f, by dsimp only; rw [← b, ← c, ← d, ← e]⟩

theorem authority_usable {i s caller revision a} (current : Current i s) (inv : Invocation s caller) (h : AuthorityFor s caller revision (.Ok a)) :
    Usable a ∧ a.subject = caller.subject_context ∧ a.credential = caller.credential := by
  obtain ⟨⟨_ | _, _⟩, resolved, same⟩ := h
  · cases same; exact ⟨resolution_usable current.2 inv resolved, rfl, rfl⟩
  · cases same

/-- One caller of one service has one set of rules, whatever revision the host names. -/
theorem authority_rules {i s caller r r' a a'} (current : Current i s) (inv : Invocation s caller)
    (h : AuthorityFor s caller r (.Ok a)) (k : AuthorityFor s caller r' (.Ok a')) : Of s a = Of s a' := by
  obtain ⟨_, _, _, rfl, only⟩ := resolution current.2 inv
  obtain ⟨x, hx, ex⟩ := h
  obtain ⟨y, hy, ey⟩ := k
  cases ((only x).mp hx).trans ((only y).mp hy).symm
  obtain ⟨_ | _, _⟩ := x
  · cases ex; cases ey; rfl
  · cases ex

/-- A query's outcome is never a call's. -/
def Seen.Aside (x : Seen) : Prop := ∀ e, x ≠ .served e

theorem refused_aside (st) : (Seen.refused st).Aside := fun _ h => by cases h

theorem noted_aside (s caller q snapshot aliases) (r : QueryReply) : (noted s caller q snapshot aliases r).Aside := fun e h => by
  cases r <;> cases h

theorem shared_aside (s caller q snapshot aliases r) : (shared s caller q snapshot aliases r).Aside := fun e h => by
  rcases r with (_ | _) | _ <;> cases h

theorem act_exact {i s x} (current : Current i s) (fits : Fits i s x) :
    ∃ out, act s x = .ok out ∧ Rule s x out ∧ Current i out.2 ∧ (∀ e, out.1 = .served e → Authorization.Continues i e) ∧ ∀ p ∈ out.1.posts, p.state = s ∧ out.2 = s ∧ p.Sound i := by
  have quiet {ps : List Post} {t : server.Server} (none_ : ps = []) : ∀ p ∈ ps, p.state = s ∧ t = s ∧ p.Sound i := by
    subst none_; exact fun _ m => absurd m List.not_mem_nil
  have note {caller q snapshot aliases revision a r} (asks : Asks s caller q snapshot) (auth : AuthorityFor s caller revision (.Ok a))
      (told : Queried s a q snapshot aliases r) : ∀ p ∈ (noted s caller q snapshot aliases r).posts, p.state = s ∧ s = s ∧ p.Sound i := by
    intro p m
    cases r with
    | Err e => cases m
    | Ok out => cases List.mem_singleton.mp m; exact ⟨rfl, rfl, current, asks, _, _, _, auth, rfl, asks.text.proof, asks.text.session, told.1⟩
  cases x with
  | serve input =>
    obtain ⟨o, _, run, rfl, only⟩ := ServerHistory.invoke_exact current (Authorization.Fits.admissible fits)
    have law := (only o).mpr rfl
    exact ⟨_, by simp only [act, run, bind_ok]; rfl, ⟨o, law, rfl⟩, ServerHistory.Rule.preserved current law,
      fun e h => by cases h; exact .of_live (ServerHistory.Rule.live current (Authorization.Fits.admissible fits) law), quiet rfl⟩
  | web caller revision rest aliases =>
    obtain ⟨inv, held⟩ := fits
    have := Transcoding.interpreted_indexed current.1
    have short : Transcoding.Live rest.template.bytes.val := Nat.le_trans (Nat.le_of_lt held.template) (by decide)
    obtain ⟨r, run, routes⟩ := Transcoding.new_accepts s.store.catalog rest.rpc rest.verb rest.template rest.mapping short
    cases r with
    | Err e =>
      exact ⟨_, by simp only [act, run, bind_ok]; rfl, .inl ⟨e, (fun g h => by cases (routes g).mpr h), rfl⟩, current, (fun _ h => by cases h), quiet rfl⟩
    | Ok g =>
    have route := (routes g).mp rfl
    have : NameTables.Indexed g.catalog.schema := by rw [route.catalog]; infer_instance
    obtain ⟨r, go, meaning⟩ := Transcoding.normalize_accepts g rest.asked rest.target rest.body rest.headers
      (route.fitting held.template (Transcoding.interpreted_titles current.1)) held.headers
    cases r with
    | Err e =>
      refine ⟨_, by simp only [act, run, bind_ok, go]; rfl, .inr (.inl ⟨e, g, route, ?_, rfl⟩), current, (fun _ h => by cases h), quiet rfl⟩
      rintro r ⟨g', h, n⟩
      cases (Transcoding.new_accepts s.store.catalog rest.rpc rest.verb rest.template rest.mapping short).unique route h
      cases (meaning r).mpr n
    | Ok r =>
    have asks : Transcoding.Asks s.store.catalog rest r := ⟨g, route, (meaning r).mp rfl⟩
    have fits : Authorization.Fits i s (.rpc caller revision ⟨r.call.rpc, r.call.encoding, r.call.body⟩ aliases) := ⟨inv, held.call _ r current.1 asks⟩
    obtain ⟨o, _, answer, rfl, only⟩ := ServerHistory.invoke_exact current (Authorization.Fits.admissible fits)
    have law := (only o).mpr rfl
    exact ⟨_, by simp only [act, run, bind_ok, go, answer]; rfl, .inr (.inr ⟨r, asks, o, law, rfl⟩), ServerHistory.Rule.preserved current law,
      (fun e h => by cases h; exact .of_live (ServerHistory.Rule.live current (Authorization.Fits.admissible fits) law)), quiet rfl⟩
  | ask caller q snapshot =>
    obtain ⟨r, run, law⟩ := query_permission_contexts_exact current caller q snapshot fits.held (fun a h => fits.room _ a h) fits.names
    refine ⟨_, by simp only [act, run, bind_ok]; rfl, ⟨r, law, rfl⟩, current, fun e h => (noted_aside _ _ _ _ _ _ e h).elim, ?_⟩
    obtain ⟨reply, auth, told⟩ := law
    cases reply with
    | Ok a => exact note fits auth told
    | Err st => rcases told with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact quiet rfl
  | relay caller revision q snapshot aliases =>
    obtain ⟨asks, targets⟩ := fits
    obtain ⟨r, _, run, rfl, only⟩ := Grants.pin current.2 asks.held revision
    have law := (only r).mpr rfl
    cases r with
    | Err st => exact ⟨_, by simp only [act, run, bind_ok]; rfl, .inl ⟨st, law, rfl⟩, current, fun e h => (refused_aside st e h).elim, quiet rfl⟩
    | Ok pin =>
    obtain ⟨same, auth⟩ := pinned_for law
    obtain ⟨out, go, told⟩ := query_with_aliases_exact (Held.of_pinned current asks.held law) (pinned_usable current.2 asks.held law) q snapshot aliases targets
      (same ▸ asks.room _ _ auth)
    rw [same] at told
    exact ⟨_, by simp only [act, run, bind_ok, go]; rfl, .inr ⟨pin, law, out, told, rfl⟩, current, fun e h => (noted_aside _ _ _ _ _ _ e h).elim, note asks auth told⟩
  | reuse caller revision q snapshot aliases proof deps now =>
    obtain ⟨⟨asks, targets⟩, borrowed⟩ := fits
    obtain ⟨r, _, run, rfl, only⟩ := Grants.pin current.2 asks.held revision
    have law := (only r).mpr rfl
    cases r with
    | Err st => exact ⟨_, by simp only [act, run, bind_ok]; rfl, .inl ⟨st, law, rfl⟩, current, fun e h => (refused_aside st e h).elim, quiet rfl⟩
    | Ok pin =>
    obtain ⟨same, auth⟩ := pinned_for law
    obtain ⟨origin, asked, before, first, was, o, answered, lent, valid, text, promise⟩ := borrowed.origin
    obtain ⟨out, go, told⟩ := ProjectionCache.restamp_exact now answered lent (promise _ _ law) asks.names targets
      (asks.room _ _ auth).floor ⟨valid, borrowed.revision, text⟩ (borrowed.room _ _ law)
    have whole := told
    have fresh : ∀ x, out = .Ok (some x) → ∃ expires, Time.Valid expires ∧
        Projects s pin.authority q {snapshot with proof_expiry := expires, session_expiry := expires} aliases x := by
      rintro x rfl
      obtain ⟨_, token, expires, budget, wire, deadline, _, inside, plain, room, reply⟩ := told
      rw [same] at inside plain room reply
      refine ⟨expires, ?_, .inr ⟨inside, .inr ⟨plain, .inr ⟨token, expires, wire, ?_, by rw [room]; exact reply⟩⟩⟩⟩
      · obtain ⟨bound, ⟨_, rfl⟩ | ⟨_, rfl⟩, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := deadline <;>
          first | exact borrowed.expiry | exact asks.text.proof | exact asks.text.session
      · by_cases h : AuthzProof.Freshness.EarlierInstant expires expires
        · exact .inl ⟨h, rfl⟩
        · exact .inr ⟨h, rfl⟩
    refine ⟨_, by simp only [act, run, bind_ok, go]; rfl, .inr ⟨pin, law, out, whole, rfl⟩, current, fun e h => (shared_aside _ _ _ _ _ _ e h).elim, ?_⟩
    rcases out with (_ | x) | e
    · exact quiet rfl
    · intro p m
      cases List.mem_singleton.mp m
      obtain ⟨expires, ok, told⟩ := fresh x rfl
      exact ⟨rfl, rfl, current, asks, revision, pin.authority, {snapshot with proof_expiry := expires, session_expiry := expires}, auth, rfl, ok, ok, told⟩
    · exact quiet rfl

/-! ## Publications -/

/-- `t` is `s`, or a later publication than it. -/
def Follows (s t : server.Server) : Prop := t = s ∨ s.store.revision.val < t.store.revision.val

theorem Follows.trans {s t u} (h : Follows s t) (k : Follows t u) : Follows s u := by
  rcases h with rfl | h
  · exact k
  · rcases k with rfl | k
    · exact .inr h
    · exact .inr (Nat.lt_trans h k)

theorem Follows.same {s t} (h : Follows s t) (eq : s.store.revision = t.store.revision) : t = s :=
  h.elim id fun lt => absurd (congrArg UScalar.val eq) (Nat.ne_of_lt lt)

theorem step_follows {i s x out} (current : Current i s) (h : Rule s x out) : Follows s out.2 := by
  cases x with
  | ask => obtain ⟨_, _, rfl⟩ := h; exact .inl rfl
  | relay | reuse => rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact .inl rfl
  | web =>
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, o, h, rfl⟩
    · exact .inl rfl
    · exact .inl rfl
    · rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact .inl rfl
  | serve input =>
    obtain ⟨o, h, rfl⟩ := h
    cases input with
    | immediate => obtain ⟨_, _, rfl⟩ := h; exact .inl rfl
    | rpc | point => rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact .inl rfl
    | replace draft =>
      obtain ⟨_, ⟨_, update, published, rfl⟩ | ⟨_, rfl⟩, rfl⟩ := h
      · rcases (Publication.preserved current.2.store draft.property published).2 with same | ⟨_, _, _, next⟩
        · left; dsimp only; rw [same]
        · right; dsimp only; omega
      · exact .inl rfl

/-- What a run leaves behind: calls whose evidence settles them, pins that can be used again, and sound
    answers in the order of the publications they came from. -/
structure Ran (i : Installation) (s : server.Server) (seen : List (Seen × server.Server)) (last : server.Server) : Prop where
  current : Current i last
  continues : ∀ out ∈ seen, ∀ e, out.1 = .served e → Authorization.Continues i e
  sound : ∀ p ∈ Posts seen, p.Sound i
  ends : Follows s last
  between : ∀ p ∈ Posts seen, Follows s p.state ∧ Follows p.state last
  ordered : ∀ p ∈ Posts seen, ∀ p' ∈ Posts seen, Follows p.state p'.state ∨ Follows p'.state p.state

theorem _root_.AuthzProof.History.Trace.weaken {S I O : Type} {step weak : S → I → O × S → Prop} (le : ∀ {s i o}, step s i o → weak s i o) {s is os last}
    (h : Trace step s is os last) : Trace weak s is os last := by
  induction h with
  | nil => exact .nil
  | cons one _ ih => exact .cons (le one) ih

/-- **Every service life runs to completion under the rules**, queries included. -/
theorem runs {i s} (current : Current i s) (acts : List Act) (presents : Presents i s acts) :
    ∃ seen last, Trace (Executes act) s acts seen last ∧ Trace (fun s x out => Current i s ∧ Rule s x out) s acts seen last ∧ Ran i s seen last := by
  induction acts generalizing s with
  | nil => exact ⟨[], s, .nil, .nil, current, fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil, .inl rfl, fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil⟩
  | cons x xs ih =>
    obtain ⟨out, run, law, next, goes, came⟩ := act_exact current presents.1
    obtain ⟨seen, last, exec, rules, ran⟩ := ih next (presents.2 out law)
    have on := step_follows current law
    have split {p} (m : p ∈ Posts (out :: seen)) : p ∈ out.1.posts ∨ p ∈ Posts seen := by
      simpa [Posts, List.flatMap_cons] using m
    refine ⟨out :: seen, last, .cons run exec, .cons ⟨current, law⟩ rules, ran.current,
      fun o m => (List.mem_cons.mp m).elim (fun h => h ▸ goes) (ran.continues o), fun p m => ?_, on.trans ran.ends, fun p m => ?_, fun p m p' m' => ?_⟩
    · exact (split m).elim (fun m => (came p m).2.2) (ran.sound p)
    · rcases split m with m | m
      · obtain ⟨e, _, _⟩ := came p m; exact ⟨.inl e, e ▸ on.trans ran.ends⟩
      · exact ⟨on.trans (ran.between p m).1, (ran.between p m).2⟩
    · rcases split m with m | m <;> rcases split m' with m' | m'
      · exact .inl (.inl ((came p' m').1.trans (came p m).1.symm))
      · exact .inl ((came p m).1 ▸ on.trans (ran.between p' m').1)
      · exact .inr ((came p' m').1 ▸ on.trans (ran.between p m).1)
      · exact ran.ordered p m p' m'

/-- Within one run a revision names one state of the service. -/
theorem Ran.one_state {i s seen last} (ran : Ran i s seen last) {p p'} (m : p ∈ Posts seen) (m' : p' ∈ Posts seen)
    (eq : p.state.store.revision = p'.state.store.revision) : p.state = p'.state :=
  (ran.ordered p m p' m').elim (fun h => (h.same eq).symm) (fun h => h.same eq.symm)

/-! ## What the host vouches for -/

/-- §3.8. A snapshot token, shown to one subject context, names one publication and one caller. -/
def Vouched (posts : List Post) : Prop :=
  ∀ p ∈ posts, ∀ p' ∈ posts, p.caller.subject_context = p'.caller.subject_context → p.snapshot.source.token = p'.snapshot.source.token →
    p.caller = p'.caller ∧ p.state.store.revision = p'.state.store.revision

/-- The bytes are an answer of the run, whole, in the encoding they are read in. -/
def Wrote (posts : List Post) (e : Encoding) (wire : Slice Std.U8) : Prop :=
  ∃ p ∈ posts, e.write p.response = .ok wire ∧ wire.val.length ≤ 4194304

/-- What reaches a client: descriptors of the deployment, and bytes the run wrote or that do not decode. No
    ticket is answered twice. -/
structure Hears (i : Installation) (posts : List Post) (cat : descriptor.Catalog) (events : List ClientDecoded.Event) : Prop where
  catalog : Interpreted i (.Ok cat)
  refreshed : ∀ c etag own, .local (.refresh c etag) own ∈ events → Interpreted i (.Ok c)
  replies : ∀ t e wire now, .bytes t e wire now ∈ events → Wrote posts e wire ∨ ∃ err, e.read wire = .ok (.Err err)
  once : (events.flatMap ClientDecoded.Tickets).Nodup
  few : events.length ≤ 2 ^ 38

/-- The rules behind each answer of the run, by its stamp. -/
def Learned (posts : List Post) : World := fun stamp b =>
  ∃ p ∈ posts, stamp = p.response.stamp ∧ ∃ revision a, AuthorityFor p.state p.caller revision (.Ok a) ∧ b = Of p.state a

theorem limits_same (s : server.Server) : Limits s = Enforcement.Boundaries s := by
  unfold Limits Enforcement.Boundaries; cases s.store.projection <;> rfl

theorem Post.Sound.stamped {i : Installation} {p : Post} (h : p.Sound i) : p.response.stamp.subject = p.caller.subject_context ∧ p.response.stamp.token = p.snapshot.source.token := by
  obtain ⟨revision, a, _, auth, source, _, _, told⟩ := h.told
  have who := (authority_usable h.current h.asks.held auth).2.1
  rcases told with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, _, bad⟩ | ⟨token, expires, wire, _, reply⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  cases e : ProjectionAnswer.Budget p.state.store.projection <;> rw [e] at reply
  · cases reply
  obtain ⟨_, _, stamp, _⟩ := reply
  rw [stamp]; exact ⟨who, (served_token wire).trans (congrArg freshness.Source.token source)⟩

variable {i : Installation} {s last : server.Server} {seen : List (Seen × server.Server)}

/-- The run itself makes its tokens coherent. -/
theorem Ran.coherent (ran : Ran i s seen last) (vouched : Vouched (Posts seen)) : Coherent (Learned (Posts seen)) := by
  rintro x y _ subject token _ _ ⟨p, m, rfl, r, a, auth, rfl⟩ ⟨p', m', rfl, r', a', auth', rfl⟩
  have h := ran.sound p m; have h' := ran.sound p' m'
  obtain ⟨who, version⟩ := vouched p m p' m' (h.stamped.1.symm.trans (subject.trans h'.stamped.1)) (h.stamped.2.symm.trans (token.trans h'.stamped.2))
  have state := ran.one_state m m' version
  rw [← who, ← state] at auth'
  rw [← state]
  exact authority_rules h.current h.asks.held auth auth'

/-- What an answer of the run says of itself fits its wire form. -/
theorem Post.Sound.genuine {i : Installation} {p : Post} (sound : p.Sound i) : ∃ revision a snapshot, AuthorityFor p.state p.caller revision (.Ok a) ∧ Usable a ∧
    Genuine p.q snapshot p.state.descriptor_etag a.subject ∧ Projects p.state a p.q snapshot p.aliases p.response := by
  obtain ⟨revision, a, snapshot, auth, source, proof, session, told⟩ := sound.told
  obtain ⟨usable, who, _⟩ := authority_usable sound.current sound.asks.held auth
  have text := sound.asks.text
  exact ⟨revision, a, snapshot, auth, usable, ⟨text.service, tag_text sound.current.2.tag, who ▸ text.subject, source ▸ text.token, proof, session⟩, told⟩

theorem Ran.posted (ran : Ran i s seen last) {e wire} (h : Wrote (Posts seen) e wire) : Posted (Learned (Posts seen)) e wire := by
  obtain ⟨p, m, sent, fits⟩ := h
  have sound := ran.sound p m
  obtain ⟨revision, a, snapshot, auth, usable, genuine, told⟩ := sound.genuine
  exact ⟨i, p.state, a, p.q, snapshot, p.aliases, p.response, sound.current, usable.scopes, sound.asks.names, genuine, told, sent, fits,
    p, m, rfl, revision, a, auth, by rw [limits_same]; rfl⟩

/-- An answer reads back as it was written. -/
theorem Ran.read_back (ran : Ran i s seen last) {p : Post} (m : p ∈ Posts seen) {e : Encoding} {wire} (sent : e.write p.response = .ok wire)
    (fits : wire.val.length ≤ 4194304) : e.read wire = .ok (.Ok p.response) := by
  have sound := ran.sound p m
  obtain ⟨_, _, _, _, usable, genuine, told⟩ := sound.genuine
  obtain ⟨sendable, none_⟩ := answer_sendable told (fun k m => (SchemaRules.catalog_spoken sound.current.1 k m).2) sound.asks.names usable.scopes genuine
    (Nat.lt_of_le_of_lt (Nat.le_trans (ContextWire.written_sets e sent) fits) (by decide))
  have back := ContextWire.written_read e sendable sent fits
  rwa [← none_] at back

theorem interpreted_described (live : ∀ c, Interpreted i (.Ok c) → Resident c) {c} (h : Interpreted i (.Ok c)) : Described c :=
  ⟨⟨_, _, _, _, _, h⟩, live c h⟩

theorem interpreted_unique {c d} (h : Interpreted i (.Ok c)) (k : Interpreted i (.Ok d)) : c = d := by
  obtain ⟨_, _, _, rfl, only⟩ : Gives Eq (descriptor.register.Catalog.interpret_with i.bytes i.service i.extensions) (Interpreted i) :=
    SchemaRules.catalog_gives i.bytes i.service i.extensions false false
  exact core.result.Result.Ok.inj (((only _).mp h).trans ((only _).mp k).symm)

/-! ## What stood behind a frame -/

/-- The frame is what the client kept of an answer of the run. The rules are those its caller had then; the budget is how many
    scopes under an anchor the store listed for a key. -/
def Origin (posts : List Post) (cat : descriptor.Catalog) : AdviceInformed.Source := fun fr b budget =>
  ∃ p ∈ posts, Leaves cat p.response fr ∧ (∃ revision a, AuthorityFor p.state p.caller revision (.Ok a) ∧ b = Of p.state a) ∧
    ProjectionAnswer.Budget p.state.store.projection = some budget

/-- An answer was computed from the rules its caller had, over a store that projects. -/
theorem Post.Sound.answers {i : Installation} {p : Post} (sound : p.Sound i) {revision a} (auth : AuthorityFor p.state p.caller revision (.Ok a)) :
    Usable a ∧ ∃ snapshot, ProjectionAnswer.Answers p.state.store.catalog (Of p.state a).rules p.q snapshot p.state.descriptor_etag p.caller.subject_context p.aliases
      p.state.store.projection (Of p.state a).boundaries (.Ok p.response) := by
  obtain ⟨_, a', snapshot, auth', usable, _, told⟩ := sound.genuine
  have same := authority_rules sound.current sound.asks.held auth auth'
  refine ⟨(authority_usable sound.current sound.asks.held auth).1, snapshot, ?_⟩
  rw [same, ← (authority_usable sound.current sound.asks.held auth').2.1]
  show ProjectionAnswer.Answers _ a'.rules.val _ _ _ _ _ _ (Enforcement.Boundaries p.state) _
  rw [← limits_same]; exact told

/-- **A frame holds all its answer states**, and nothing else its rules do not. -/
theorem Ran.full (ran : Ran i s seen last) {cat fr b budget} (own : Interpreted i (.Ok cat)) (h : Origin (Posts seen) cat fr b budget) :
    AdviceInformed.Full cat b budget fr ∧ Learned (Posts seen) fr.stamp b := by
  obtain ⟨p, m, leaves, ⟨revision, a, auth, rfl⟩, projects⟩ := h
  have sound := ran.sound p m
  obtain ⟨usable, _, answers⟩ := sound.answers auth
  refine ⟨?_, p, m, leaves.1, revision, a, auth, rfl⟩
  rcases answers with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, _, bad⟩ | ⟨_, _, _, _, reply⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  rw [projects] at reply
  obtain ⟨pools, resolved, _, profile, _, listed⟩ := reply
  cases interpreted_unique own sound.current.1
  rw [← profile] at listed
  exact AdviceInformed.leaves_full usable.scopes (Nat.lt_of_le_of_lt (Nat.succ_le_succ usable.fits.rules) (by decide)) resolved listed leaves

/-! ## One verdict at a time -/

/-- The offer with every verdict but one put off. An offer for a whole call is that one verdict. -/
def only : client.Offer → Nat → client.Offer
  | .Atomic v, _ => .Atomic v
  | .Partial op vs, k => .Partial op ⟨vs.val.mapIdx fun j v => if j = k then v else .Defer, by rw [List.length_mapIdx]; exact vs.bound⟩

/-- The world in which one answer's rules are the only ones. -/
def Just (world : World) (b : Basis) : World := fun stamp b' => world stamp b' ∧ b' = b

theorem just_one {world : World} {h now maximum t} {Φ : Basis → Prop} (p : Proves world h now maximum t Φ) :
    ∃ fr ∈ h, ∃ b, world fr.stamp b ∧ Proves (Just world b) h now maximum t Φ := by
  obtain ⟨fr, m, tok, live, b, at_, holds⟩ := p
  exact ⟨fr, m, b, at_, fr, m, tok, live, b, ⟨at_, rfl⟩, holds⟩

theorem mask_forall {α β : Type} {R Q : α → β → Prop} {d : β} {xs : List α} {ys : List β} (k : Nat) (h : List.Forall₂ R xs ys)
    (other : ∀ x, Q x d) (here : ∀ x y, ys[k]? = some y → R x y → Q x y) :
    List.Forall₂ Q xs (ys.mapIdx fun j y => if j = k then y else d) := by
  induction h generalizing k with
  | nil => exact .nil
  | @cons x y xs ys one rest ih =>
    rw [List.mapIdx_cons]
    cases k with
    | zero =>
      refine .cons (by simpa using here x y rfl one) ?_
      have : (ys.mapIdx fun j y => if j + 1 = 0 then y else d) = ys.map fun _ => d := by
        apply List.ext_getElem <;> simp
      rw [this]
      clear this ih here one
      induction rest with
      | nil => exact .nil
      | cons _ _ ih => exact .cons (other _) ih
    | succ k =>
      refine .cons (by simpa using other x) ?_
      simpa using ih k fun x y e r => here x y (by simpa using e) r

/-- **Each verdict rests on one answer the client holds, or on none.** -/
theorem kept_only {under : alias.Aliases} {world : World} {c : client.Advice} {call ceiling o} (kept : KeptUnder under world c call ceiling o) (k : Nat) :
    (∃ fr ∈ c.history.val, ∃ b, world fr.stamp b ∧ KeptUnder under (Just world b) c call ceiling (only o k)) ∨
    ∀ w : World, KeptUnder under w c call ceiling (only o k) := by
  cases o with
  | Atomic v =>
    cases v with
    | Allow =>
      obtain ⟨m, called, p, bound, apart, a, b, d, e, all, t, proves⟩ := kept.1 rfl
      obtain ⟨fr, mf, basis, at_, just⟩ := just_one proves
      exact .inl ⟨fr, mf, basis, at_, fun _ => ⟨m, called, p, bound, apart, a, b, d, e, all, t, just⟩, nofun, nofun⟩
    | DenyPolicy =>
      obtain ⟨m, called, p, bound, apart, x, mx, direct, t, proves⟩ := kept.2.1 rfl
      obtain ⟨fr, mf, basis, at_, just⟩ := just_one proves
      exact .inl ⟨fr, mf, basis, at_, nofun, fun _ => ⟨m, called, p, bound, apart, x, mx, direct, t, just⟩, nofun⟩
    | DenyCeiling => exact .inr fun w => ⟨nofun, nofun, fun _ => kept.2.2 rfl⟩
    | Defer | Conditional | Unloaded => exact .inr fun w => ⟨nofun, nofun, nofun⟩
  | Partial op vs =>
    obtain ⟨m, called, p, bound, apart, each⟩ := kept
    have free (none_ : ∀ v, vs.val[k]? = some v → v ≠ .Allow ∧ v ≠ .DenyPolicy) (w : World) : KeptUnder under w c call ceiling (only (.Partial op vs) k) :=
      ⟨m, called, p, bound, apart, mask_forall k each (fun _ => ⟨nofun, nofun, nofun⟩)
        fun x y e r => ⟨fun h => ((none_ y e).1 h).elim, fun h => ((none_ y e).2 h).elim, r.2.2⟩⟩
    cases e : vs.val[k]? with
    | none => exact .inr (free fun v h => by rw [e] at h; cases h)
    | some v =>
    obtain ⟨len, at_⟩ := List.forall₂_iff_get.mp each
    have hk : k < vs.val.length := (List.getElem?_eq_some_iff.mp e).1
    have hv : vs.val.get ⟨k, hk⟩ = v := (List.getElem?_eq_some_iff.mp e).2
    have item := at_ k (len ▸ hk) hk
    rw [hv] at item
    -- Only the item at `k` needs its rules, so match items by their place.
    have place {w : World} (one : (v = .Allow → p.invalid = false ∧ (p.items.val.get ⟨k, len ▸ hk⟩).invalid = false ∧ ¬ Unnamed (p.items.val.get ⟨k, len ▸ hk⟩) ∧
          (p.items.val.get ⟨k, len ▸ hk⟩).checks.val ≠ [] ∧ Permitted w c m ceiling (p.operation.val ++ (p.items.val.get ⟨k, len ▸ hk⟩).checks.val)) ∧
        (v = .DenyPolicy → Rejected w c m (p.operation.val ++ (p.items.val.get ⟨k, len ▸ hk⟩).checks.val)) ∧
        (v = .DenyCeiling → Beyond ceiling (p.operation.val ++ (p.items.val.get ⟨k, len ▸ hk⟩).checks.val))) :
        KeptUnder under w c call ceiling (only (.Partial op vs) k) := by
      refine ⟨m, called, p, bound, apart, List.forall₂_iff_get.mpr ⟨by simp [len], fun j hj hj' => ?_⟩⟩
      simp only [List.get_eq_getElem, List.getElem_mapIdx]
      by_cases same : j = k
      · subst same; simp only [ite_true]; rw [show vs.val[j] = v from hv]; exact one
      · rw [ite_eq_right same]; exact ⟨nofun, nofun, nofun⟩
    cases v with
    | Allow =>
      obtain ⟨a, b, d, e', all, t, proves⟩ := item.1 rfl
      obtain ⟨fr, mf, basis, at_, just⟩ := just_one proves
      exact .inl ⟨fr, mf, basis, at_, place ⟨fun _ => ⟨a, b, d, e', all, t, just⟩, nofun, nofun⟩⟩
    | DenyPolicy =>
      obtain ⟨x, mx, direct, t, proves⟩ := item.2.1 rfl
      obtain ⟨fr, mf, basis, at_, just⟩ := just_one proves
      exact .inl ⟨fr, mf, basis, at_, place ⟨nofun, fun _ => ⟨x, mx, direct, t, just⟩, nofun⟩⟩
    | DenyCeiling | Defer | Conditional | Unloaded =>
      exact .inr (free fun v h => by rw [e] at h; cases h; exact ⟨nofun, nofun⟩)

/-! ## The whole deployment -/

/-- Whatever revision `caller` is pinned at in state `s`, the service answers `call`, and the answer is what `o` said. -/
def Meets (cat : descriptor.Catalog) (call : request.Call) (hints : Slice alias.AliasHint) (aliases : Mappings) (o : client.Offer)
    (s : server.Server) (caller : server.Caller) : Prop :=
  ∀ revision pin, server.Server.pin s caller revision = .ok (.Ok pin) →
    ∃ reply, server.point.Pin.authorize_with_aliases pin call aliases = .ok reply ∧ AdviceAgreed.Agrees cat call (.Advisory hints) aliases s pin.authority reply o

/-- What the client is asked about: hints that name parsed names and do not contradict the aliases the host verified. -/
structure Question (i : Installation) (cat : descriptor.Catalog) (call : request.Call) (hints : Slice alias.AliasHint) (aliases : Mappings) : Prop where
  input : CallInput i call aliases
  valid : ValidMappings cat aliases
  targets : PlanNames.Targets (.Advisory hints)
  agree : Consistent cat call hints aliases
  fits : Alias.ValidHints cat hints.val → ∀ m ∈ cat.methods.val, ∀ p,
    request.bind_with_aliases cat m call (.Advisory hints) = .ok (.Ok p) → Breadth (AllChecks p) < UScalarTy.Usize.size

/-- §§1.4, 4.4. What the client owes the caller, against the run it learned from. Take any call that binds to a valid plan of a method the
    credential may use. Whichever of its checks the rules behind one snapshot allow, and the last answers the client holds
    state, the client allows, whole or item by item. So a client may not put off a question it has the answer to. -/
def Forthcoming (posts : List Post) (c : client.Client) (now : freshness.Timestamp) (maximum : context.Profile) (ceiling : policy.Ceiling)
    (call : request.Call) (hints : Slice alias.AliasHint) (offer : core.result.Result client.Offer client.Unavailable) : Prop :=
  Alias.ValidHints c.catalog hints.val → ∀ m p, Called c.catalog call m → AdviceOffer.Barred m ceiling none →
    FullBodyUnder JsonBody c.catalog m call (.Advisory hints) (some p) → p.invalid = false → ∀ b t,
    ∃ o, offer = .Ok o ∧ AdviceInformed.Deserves (Origin posts c.catalog) b t ⟨c.catalog, c.history, now, maximum⟩ m p ceiling o

/-- The verdicts of an offer, against the run the client learned from. Every verdict is what the service answered
    where that verdict was learned. If all the client holds is of the caller's current publication, the
    whole offer is what the service answers now. -/
structure Told (i : Installation) (posts : List Post) (now_ : server.Server) (c : client.Client) (ceiling : policy.Ceiling)
    (call : request.Call) (hints : Slice alias.AliasHint) (aliases : Mappings) (o : client.Offer) : Prop where
  learned : ∀ k, (∃ p ∈ posts, (∃ fr ∈ c.history.val, fr.stamp = p.response.stamp) ∧
      (p.caller.credential = ceiling → Meets c.catalog call hints aliases (only o k) p.state p.caller)) ∨
    ∀ s caller, Current i s → Invocation s caller → caller.credential = ceiling → Meets c.catalog call hints aliases (only o k) s caller
  current : ∀ caller, Invocation now_ caller → caller.credential = ceiling →
    (∀ p ∈ posts, (∃ fr ∈ c.history.val, fr.stamp = p.response.stamp) → p.caller = caller ∧ p.state.store.revision = now_.store.revision) →
    Meets c.catalog call hints aliases o now_ caller

/-- **§§1.1, 3.8, 4.3, 4.4. The whole deployment.** Start a service from any descriptor bytes and policy. Either it
    refuses, as the rules say, or it runs. Then any finite list of edits, calls, HTTP requests, point checks and
    context queries completes under the rules. Any client of it, after any finite list of events on bytes the run wrote, can be
    asked about any call. It returns what §4.4 computes from the replies it holds, refusals and missing evidence
    included. Each verdict is what the service answers, and a call the rules allow is offered once the client has heard so. -/
theorem deployment_exact {i : Installation} (policy : PolicyInput i.policy) (live : ∀ c, Interpreted i (.Ok c) → Resident c) :
    ∃ start, boot i = .ok start ∧ (∀ r, Boots i r ↔ r = start) ∧
      ∀ s, start = .running s → ∀ acts, Presents i s acts →
        ∃ seen last, Trace (Executes act) s acts seen last ∧ Trace Rule s acts seen last ∧ Ran i s seen last ∧
          (Vouched (Posts seen) → ∀ cat session retention events, Hears i (Posts seen) cat events →
            ∃ inputs initial, List.Forall₂ ClientDecoded.Decodes events inputs ∧ client.Client.new cat session retention = .ok initial ∧
              Initializes cat session retention initial ∧
              ∀ c0, initial = .Ok c0 → ∃ outputs c, Trace (Executes ClientHistory.call) c0 inputs outputs c ∧ Trace ClientHistory.Law c0 inputs outputs c ∧
                c.catalog = last.store.catalog ∧
                (∀ fr ∈ c.history.val, ∃ p ∈ Posts seen, FromReply c.catalog p.response fr) ∧
                (Advice.InMemory c.history.val → ∀ now maximum call ceiling hints aliases, Question i c.catalog call hints aliases →
                  ∃ offer, client.Advice.offer_with_aliases ⟨c.catalog, c.history, now, maximum⟩ call ceiling hints = .ok offer ∧
                    OfferedUnder (.Advisory hints) ⟨c.catalog, c.history, now, maximum⟩ call ceiling offer ∧
                    (∀ o, offer = .Ok o → Told i (Posts seen) last c ceiling call hints aliases o) ∧
                    Forthcoming (Posts seen) c now maximum ceiling call hints offer)) := by
  obtain ⟨start, _, run, rfl, booted⟩ := Authorization.boot_exact policy live
  refine ⟨start, run, booted, fun s same acts presents => ?_⟩
  have current := Boots.current policy live ((booted _).mpr same.symm)
  obtain ⟨seen, last, exec, rules, ran⟩ := runs current acts presents
  refine ⟨seen, last, exec, rules.weaken And.right, ran, fun vouched cat session retention events hears => ?_⟩
  have faithful : Faithful (Learned (Posts seen)) cat events :=
    ⟨interpreted_described live hears.catalog, fun c etag own m => interpreted_described live (hears.refreshed c etag own m),
      fun t e wire now m => (hears.replies t e wire now m).imp_left ran.posted, hears.once, hears.few⟩
  obtain ⟨inputs, initial, read, begun, init, rest⟩ := delivered_from cat session retention events faithful
  refine ⟨inputs, initial, read, begun, init, fun c0 eq => ?_⟩
  obtain ⟨outputs, c, trace, law, held, kept⟩ := rest c0 eq
  obtain ⟨desc, origins⟩ := kept (fun c => Interpreted i (.Ok c)) hears.catalog hears.refreshed
  have own : ∀ fr ∈ c.history.val, ∃ p ∈ Posts seen, FromReply c.catalog p.response fr := fun fr mf => by
    obtain ⟨t, e, wire, now, r, d, me, back, own, leaves⟩ := origins fr mf
    rcases hears.replies t e wire now me with ⟨p, m, sent, fits⟩ | ⟨_, bad⟩
    · cases Result.ok.inj ((ran.read_back m sent fits).symm.trans back)
      exact ⟨p, m, interpreted_unique own desc ▸ leaves⟩
    · cases Result.ok.inj (back.symm.trans bad)
  refine ⟨outputs, c, trace, law, interpreted_unique desc ran.current.1, own, fun room now maximum call ceiling hints aliases asked => ?_⟩
  obtain ⟨offer, went, exact_, promise⟩ := delivered_hints (ran.coherent vouched) held room now maximum call ceiling hints asked.targets asked.fits
  refine ⟨offer, went, exact_, fun o e => ?_, fun valid m p called may bound proper b t => ?_⟩
  case refine_2 =>
    exact AdviceInformed.offered_informed (s := ⟨c.catalog, c.history, now, maximum⟩) held.known
      ⟨held.honest, ran.coherent vouched, held.one, fun _ _ _ _ => ran.full desc⟩ asked.targets valid called may bound proper exact_
  have promise := promise o e
  have meets {world : World} {o : client.Offer} (kept : KeptUnder (.Advisory hints) world ⟨c.catalog, c.history, now, maximum⟩ call ceiling o)
      {t : server.Server} {caller : server.Caller} (state : Current i t) (inv : Invocation t caller) (cred : caller.credential = ceiling)
      (same : ∀ a revision, AuthorityFor t caller revision (.Ok a) → ∀ fr ∈ c.history.val, ∀ b, world fr.stamp b → b = Of t a) :
      Meets c.catalog call hints aliases o t caller := fun revision pin pinned => by
    have auth : AuthorityFor t caller revision (.Ok pin.authority) := by
      obtain ⟨_, _, go, rfl, only⟩ := Grants.pin state.2 inv revision
      cases Result.ok.inj (go.symm.trans pinned)
      exact (pinned_for ((only _).mpr rfl)).2
    obtain ⟨reply, answer, agrees⟩ := pinned_agrees (c := ⟨c.catalog, c.history, now, maximum⟩) held.known state inv pinned asked.input
      ⟨interpreted_unique desc state.1, same _ _ auth⟩ asked.valid (hinted_judged held.known asked.targets asked.input.targets asked.agree)
    exact ⟨reply, answer, agrees o (cred ▸ kept)⟩
  constructor
  · intro k
    rcases kept_only promise k with ⟨fr, mf, b, ⟨p, mp, stamp, r, a, auth, rfl⟩, just⟩ | free
    · have sound := ran.sound p mp
      refine .inl ⟨p, mp, ⟨fr, mf, stamp⟩, fun cred => meets just sound.current sound.asks.held cred fun a' _ auth' _ _ b' h => ?_⟩
      rw [h.2]; exact authority_rules sound.current sound.asks.held auth auth'
    · exact .inr fun t caller state inv cred => meets (free fun _ _ => False) state inv cred fun _ _ _ _ _ _ h => h.elim
  · intro caller inv cred all
    refine meets promise ran.current inv cred fun a' _ auth' fr mf b h => ?_
    obtain ⟨p, mp, stamp, r, a, auth, rfl⟩ := h
    obtain ⟨who, version⟩ := all p mp ⟨fr, mf, stamp⟩
    have state := (ran.between p mp).2.same version
    rw [who, ← state] at auth
    rw [← state]; exact authority_rules ran.current inv auth auth'

open ProjectionAnswer ProjectionAnchors in
/-- **Asking is enough.** A client asks for anchors its descriptors know and accepts the answer the service posted. Whatever key that
    answer states at or beneath an anchor it asked for, the client has then heard, for as long as the answer is good. -/
theorem asked_heard (ran : Ran i s seen last) {p : Post} (m : p ∈ Posts seen) {c next : client.Client} (desc : Interpreted i (.Ok c.catalog))
    (own : ∀ n ∈ p.q.anchors.val, LocalAnchor c.catalog n) {ticket at_ action discarded}
    (took : Delivers c ticket p.response at_ (.Accepted action discarded, next)) {n a : name.Name} (asked : n ∈ p.q.anchors.val)
    (lands : Lands c.catalog p.aliases n (.Ok (some a))) {revision auth} (has : AuthorityFor p.state p.caller revision (.Ok auth)) {budget}
    (projects : Budget p.state.store.projection = some budget) {now : freshness.Timestamp} {maximum : context.Profile}
    (fresh : Freshness.EarlierInstant now p.response.stamp.expires) (profile : maximum = .GrantShaped → p.response.profile = .GrantShaped)
    {k : descriptor.Key} {target : client.QueryTarget} {place : name.Name} (near : Near (.Target target) a)
    (states : AdviceInformed.States (Of p.state auth) budget p.response.profile a place k) :
    ∃ slot, (∃ fr ∈ next.history.val, fr.slot = slot ∧ fr.stamp.token = p.response.stamp.token) ∧
      AdviceInformed.Heard (Origin (Posts seen) c.catalog) (Of p.state auth) next.history.val now maximum slot k target place := by
  have sound := ran.sound p m
  have cat : c.catalog = p.state.store.catalog := interpreted_unique desc sound.current.1
  rw [cat] at own lands ⊢
  obtain ⟨usable, _, answers⟩ := sound.answers has
  have ground : ContextExpands.Grounded p.state.store.catalog (Of p.state auth).rules p.q := by
    refine ⟨ProjectionContext.distinct_keys (SchemaRules.catalog_facts sound.current.1).2.2.2, ?_, usable.scopes, (sound.asks.room _ _ has).room⟩
    obtain ⟨⟨_ | _, _⟩, resolved, same⟩ := has
    · cases same; exact RuleSites.resolution_seated sound.current.2 resolved
    · cases same
  obtain ⟨fr, leaves, last_⟩ := AdviceInformed.accepted_last took
  rw [cat] at leaves
  obtain ⟨x, mx, rfl⟩ := AdviceInformed.asked_kept ground own answers leaves asked lands
  refine ⟨fr.slot, ⟨fr, List.mem_reverse.mp (last_ _ ⟨x, mx, near⟩).mem, rfl, by rw [leaves.1]⟩,
    fr, x, budget, last_ _ ⟨x, mx, near⟩, rfl, ⟨by rw [leaves.1]; exact fresh, fun e => leaves.2.1.trans (profile e)⟩,
    ⟨p, m, leaves, ⟨revision, auth, has, rfl⟩, projects⟩, mx, leaves.2.1 ▸ states⟩

#print axioms asked_heard
#print axioms runs
#print axioms deployment_exact
end AuthzProof.Lifetime
