module
public import AuthzProof.Execution

/-! Interleave policy replacements with calls by different principals.
    A rejected proposal cannot change the next caller's resolver. Each
    successful pin refers to the version that was current at dispatch.
    A pending continuation owns that version's checks, so its evidence
    trace can be completed even after another dispatch or edit. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.ServerHistory
open Gives Publication Grants FromDescriptors Enforcement

inductive Input where
  | replace (draft : Proposal)
  | immediate (caller : server.Caller) (call : request.Call)
  | rpc (caller : server.Caller) (revision : Str) (call : request.Call) (aliases : Mappings)
  | point (caller : server.Caller) (revision key : Str) (target : Option name.Name)

inductive Event where
  | published (report : StoreLaws.Report)
  | immediate (r : Reply)
  | refused (status : server.Status)
  | rpc (pin : server.Pin) (r : Reply)
  | point (pin : server.Pin) (r : server.point.Point)

abbrev Output := Event × server.Server

/-- Call sequencing only: an edit returns a new state, a borrowed
    query returns its answer and the unchanged service. -/
def invoke (s : server.Server) : Input → Result Output
  | .replace draft => do
    let (report,next) ← server.Server.replace_policy s draft.val
    return (.published report,next)
  | .immediate caller call => do
    return (.immediate (← server.Server.authorize s caller call),s)
  | .rpc caller revision call aliases => do
    match ← server.Server.pin s caller revision with
    | .Err status => return (.refused status,s)
    | .Ok pin => return (.rpc pin (← server.point.Pin.authorize_with_aliases pin call aliases),s)
  | .point caller revision key target => do
    match ← server.Server.pin s caller revision with
    | .Err status => return (.refused status,s)
    | .Ok pin => return (.point pin (← server.point.Pin.check pin key target),s)

def Rule (bind : Binding) (s : server.Server) : Input → Output → Prop
  | .replace draft => fun out => ∃ result, Edit s draft.val result ∧ out = (.published result.1,result.2)
  | .immediate caller call => fun out => ∃ r,
      Then (AuthorityFor s caller pb%"") (fun a =>
        Intercept ValidMappings bind Prepare s a call (alloc.vec.Vec.new _)) r ∧ out = (.immediate r,s)
  | .rpc caller revision call aliases =>
    Stage (Pinned s caller revision) (fun e => (.refused e,s)) fun pin out =>
      ∃ r, Answer bind call aliases pin r ∧ out = (.rpc pin r,s)
  | .point caller revision key target =>
    Stage (Pinned s caller revision) (fun e => (.refused e,s)) fun pin out =>
      ∃ r, PointCheck.Answer pin key target r ∧ out = (.point pin r,s)

def Current (i : Installation) (s : server.Server) :=
  Interpreted i (.Ok s.store.catalog) ∧ Serving s

def Available (i : Installation) (caller : server.Caller) :=
  ∀ s, Current i s → Invocation s caller

def Admissible (i : Installation) (bind : Binding) : Input → Prop
  | .replace _ => True
  | .immediate caller call => Available i caller ∧ BoundOn i bind call (alloc.vec.Vec.new _)
  | .rpc caller _ call aliases => Available i caller ∧ BoundOn i bind call aliases
  | .point caller _ _ target => Available i caller ∧ ∀ n, target = some n → Canonical n

theorem invoke_exact {i s input bind} (current : Current i s) (data : Admissible i bind input) :
    Gives Eq (invoke s input) (Rule bind s input) := by
  obtain ⟨desc,ready⟩ := current
  cases input with
  | replace draft =>
    exact SchemaRules.bind_fact (replace_policy ready draft.property) (by rintro ⟨_,_⟩ _;exact ret rfl)
  | immediate caller call =>
    obtain ⟨available,bound⟩ := data
    exact SchemaRules.bind_fact
      (checked_immediate ready (available s ⟨desc,ready⟩) (bound _ desc ready.store.live)) (fun _ _ => ret rfl)
  | rpc caller revision call aliases =>
    obtain ⟨available,bound⟩ := data
    have inv := available s ⟨desc,ready⟩
    refine stage (Grants.pin ready inv revision) (fun _ => rfl) (fun pin ok => ?_)
    have same := (pinned_fields ok).2.1
    have read := bound _ desc ready.store.live
    have law := checked_pin (pin := pin) (call := call) (aliases := aliases) (bind := bind)
      (by rw [same];exact read) (by rw [same];exact ready) (pinned_fits ready inv ok)
    exact SchemaRules.bind_fact law (fun _ _ => ret rfl)
  | point caller revision key target =>
    obtain ⟨available,names⟩ := data
    refine stage (Grants.pin ready (available s ⟨desc,ready⟩) revision)
      (fun _ => rfl) (fun pin ok => ?_)
    exact SchemaRules.bind_fact
      (PointCheck.check pin key target (by rw [(pinned_fields ok).2.1];exact ready.store.live) names)
      (fun _ _ => ret rfl)

theorem Rule.preserved {i s input bind out} (current : Current i s) (step : Rule bind s input out) :
    Current i out.2 := by
  cases input with
  | replace draft =>
    obtain ⟨result,published,rfl⟩ := step
    refine ⟨?_,remains_serving current.2 draft.property published⟩
    rcases published with ⟨_,update,changed,rfl⟩ | ⟨_,rfl⟩
    · change Interpreted i (.Ok update.2.catalog)
      rcases (Publication.preserved current.2.store draft.property changed).2 with same | ⟨_,same,_⟩ <;>
        rw [same] <;> exact current.1
    exact current.1
  | immediate => obtain ⟨_,_,rfl⟩ := step;exact current
  | rpc | point => rcases step with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> exact current

def Live : Event → Prop
  | .rpc _ r | .immediate r => LiveReply r
  | _ => True

theorem Rule.live {i s input bind out} (current : Current i s) (data : Admissible i bind input)
    (step : Rule bind s input out) : Live out.1 := by
  obtain ⟨origin,ready⟩ := current
  cases input with
  | replace => obtain ⟨_,_,rfl⟩ := step;trivial
  | point => rcases step with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> trivial
  | rpc caller revision call aliases =>
    rcases step with ⟨_,_,rfl⟩ | ⟨pin,checked,reply,answer,rfl⟩
    · trivial
    obtain ⟨available,read⟩ := data
    have same := (pinned_fields checked).2.1
    exact answer.live (by rw [same];exact read _ origin ready.store.live)
      (by rw [same];exact ready) (pinned_fits ready (available _ ⟨origin,ready⟩) checked)
  | immediate caller call =>
    obtain ⟨reply,h,rfl⟩ := step
    rcases h with ⟨a,auth,answer⟩ | ⟨_,_,rfl⟩
    case inr => trivial
    obtain ⟨⟨_ | _,_⟩,resolution,same⟩ := auth
    case Err => cases same
    cases same
    obtain ⟨available,read⟩ := data
    have inv := available _ ⟨origin,ready⟩
    exact Answer.live (pin := ⟨s,_⟩) answer (read _ origin ready.store.live) ready
      (resolution_fits ready inv resolution)

abbrev Request (i : Installation) (bind : Binding) := {x : Input // Admissible i bind x}

theorem history {i bind s} (current : Current i s) (inputs : List (Request i bind)) :
    let calls := fun s (x : Request i bind) => invoke s x.val
    let law := fun s (x : Request i bind) => Rule bind s x.val
    ∃ results last, History.Trace (History.Executes calls) s inputs results last ∧
      Current i last ∧ (∀ out ∈ results, Current i out.2 ∧ Live out.1) ∧
      ∀ ys t, (History.Trace (History.Executes calls) s inputs ys t ↔ History.Trace law s inputs ys t) ∧
        (History.Trace law s inputs ys t ↔ ys = results ∧ t = last) := by
  let calls := fun s (x : Request i bind) => invoke s x.val
  let law := fun s (x : Request i bind) => Rule bind s x.val
  obtain ⟨results,last,exec,valid,only⟩ := History.compose calls law (Current i)
    (fun _ ready x => by
      obtain ⟨_,out,_,_,meaning⟩ := invoke_exact ready x.property
      exact ⟨out,(meaning _).mpr rfl⟩)
    (fun {_ x _} step ready => ((invoke_exact ready x.property).iff _).mpr step)
    (fun step ready => Rule.preserved ready step) s current inputs
  refine ⟨results,last,exec,valid,?_,only⟩
  have trace := (only results last).1.mp exec
  clear only exec valid
  induction trace with
  | nil => simp
  | @cons start x out _ _ _ step _ ih =>
    have next := Rule.preserved current step
    intro o mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨next,Rule.live current x.property step⟩
    exact ih next o rest

#print axioms history
end AuthzProof.ServerHistory
