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

/-- An event the host can present to the service in this state: the caller's data
    is held in memory together with the policy current at that moment. -/
def Admissible (i : Installation) (bind : Binding) (s : server.Server) : Input → Prop
  | .replace _ => True
  | .immediate caller call => Invocation s caller ∧ BoundOn i bind call (alloc.vec.Vec.new _)
  | .rpc caller _ call aliases => Invocation s caller ∧ BoundOn i bind call aliases
  | .point caller _ _ target => Invocation s caller ∧ ∀ n, target = some n → Canonical n

theorem invoke_exact {i s input bind} (current : Current i s) (data : Admissible i bind s input) :
    Gives Eq (invoke s input) (Rule bind s input) := by
  obtain ⟨desc,ready⟩ := current
  cases input with
  | replace draft =>
    exact SchemaRules.bind_fact (replace_policy ready draft.property) (by rintro ⟨_,_⟩ _;exact ret rfl)
  | immediate caller call =>
    obtain ⟨available,bound⟩ := data
    exact SchemaRules.bind_fact
      (checked_immediate ready available (bound _ desc ready.store.live)) (fun _ _ => ret rfl)
  | rpc caller revision call aliases =>
    obtain ⟨available,bound⟩ := data
    have inv := available
    refine stage (Grants.pin ready inv revision) (fun _ => rfl) (fun pin ok => ?_)
    have same := (pinned_fields ok).2.1
    have read := bound _ desc ready.store.live
    have law := checked_pin (pin := pin) (call := call) (aliases := aliases) (bind := bind)
      (by rw [same];exact read) (by rw [same];exact ready) (pinned_fits ready inv ok)
    exact SchemaRules.bind_fact law (fun _ _ => ret rfl)
  | point caller revision key target =>
    obtain ⟨available,names⟩ := data
    refine stage (Grants.pin ready available revision)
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

/-- A pin keeps the version of the service it was taken from, whatever is published later. -/
def Held (i : Installation) (pin : server.Pin) : Prop :=
  Current i pin.server ∧ AuthorityFits pin.authority

theorem Held.of_pinned {i s caller revision pin} (current : Current i s) (inv : Invocation s caller)
    (checked : Pinned s caller revision (.Ok pin)) : Held i pin := by
  have same := (pinned_fields checked).2.1
  exact ⟨by rw [same];exact current,pinned_fits current.2 inv checked⟩

def Live (i : Installation) : Event → Prop
  | .immediate r => LiveReply r
  | .rpc pin r => Held i pin ∧ LiveReply r
  | .point pin _ => Held i pin
  | _ => True

theorem Rule.live {i s input bind out} (current : Current i s) (data : Admissible i bind s input)
    (step : Rule bind s input out) : Live i out.1 := by
  cases input with
  | replace => obtain ⟨_,_,rfl⟩ := step;trivial
  | point =>
    rcases step with ⟨_,_,rfl⟩ | ⟨_,checked,_,_,rfl⟩
    · trivial
    exact .of_pinned current data.1 checked
  | rpc caller revision call aliases =>
    rcases step with ⟨_,_,rfl⟩ | ⟨pin,checked,reply,answer,rfl⟩
    · trivial
    have held := Held.of_pinned current data.1 checked
    exact ⟨held,answer.live (data.2 _ held.1.1 held.1.2.store.live) held.1.2 held.2⟩
  | immediate caller call =>
    obtain ⟨origin,ready⟩ := current
    obtain ⟨reply,h,rfl⟩ := step
    rcases h with ⟨a,auth,answer⟩ | ⟨_,_,rfl⟩
    case inr => trivial
    obtain ⟨⟨_ | _,_⟩,resolution,same⟩ := auth
    case Err => cases same
    obtain ⟨_,_,same⟩ := same
    cases same
    obtain ⟨inv,read⟩ := data
    exact Answer.live (pin := ⟨s,_⟩) answer (read _ origin ready.store.live) ready
      (resolution_fits ready inv resolution)

/-- Each event is admissible in the state that the events before it lead to. -/
def Presented (i : Installation) (bind : Binding) : server.Server → List Input → Prop
  | _, [] => True
  | s, x :: xs => Admissible i bind s x ∧ ∀ out, Rule bind s x out → Presented i bind out.2 xs

theorem history {i bind s} (current : Current i s) (inputs : List Input) (data : Presented i bind s inputs) :
    ∃ results last, History.Trace (History.Executes invoke) s inputs results last ∧
      Current i last ∧ (∀ out ∈ results, Current i out.2 ∧ Live i out.1) ∧
      ∀ ys t, (History.Trace (History.Executes invoke) s inputs ys t ↔ History.Trace (Rule bind) s inputs ys t) ∧
        (History.Trace (Rule bind) s inputs ys t ↔ ys = results ∧ t = last) := by
  induction inputs generalizing s with
  | nil =>
    refine ⟨[],s,.nil,current,by simp,fun ys t => ?_⟩
    exact ⟨⟨fun h => by cases h; exact .nil,fun h => by cases h; exact .nil⟩,
      ⟨fun h => by cases h; exact ⟨rfl,rfl⟩,by rintro ⟨rfl,rfl⟩; exact .nil⟩⟩
  | cons x xs ih =>
    obtain ⟨here,later⟩ := data
    obtain ⟨out,_,run,rfl,only⟩ := invoke_exact current here
    have step := (only out).mpr rfl
    have next := Rule.preserved current step
    obtain ⟨results,last,rest,valid,live,law⟩ := ih next (later out step)
    have ran {o} (h : History.Executes invoke s x o) : o = out := Result.ok.inj (h.symm.trans run)
    have ruled {o} (h : Rule bind s x o) : o = out := ((only o).mp h)
    refine ⟨out :: results,last,.cons run rest,valid,?_,fun ys t => ⟨⟨?_,?_⟩,?_,?_⟩⟩
    · intro o mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨next,Rule.live current here step⟩
      · exact live o mem
    · intro chain
      cases chain with
      | cons first more =>
        cases ran first
        exact .cons step ((law _ _).1.mp more)
    · intro chain
      cases chain with
      | cons first more =>
        cases ruled first
        exact .cons run ((law _ _).1.mpr more)
    · intro chain
      cases chain with
      | cons first more =>
        cases ruled first
        obtain ⟨rfl,rfl⟩ := (law _ _).2.mp more
        exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .cons step ((law _ _).2.mpr ⟨rfl,rfl⟩)

#print axioms history
end AuthzProof.ServerHistory
