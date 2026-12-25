module
public import AuthzProof.Lifetime
public import AuthzProof.ReleasedCall

/-! §1.1, §4.3. **No call of a service's whole life is released without its permissions.** Policy edits, calls, point checks and context
    queries follow one another in any order. Each release rests on the policy that was current when its call arrived. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives Grants FromDescriptors Authorization ServerHistory Lifetime History

/-- Whatever evidence follows, a release of this reply is `Proven` under the rules this caller had. -/
def Cleared (s : server.Server) (caller : server.Caller) (revision : Str) (call : request.Call) (aliases : Mappings) (reply : Reply) : Prop :=
  ∀ observations ready rest, HistoryRepresentation observations → ObservationCalls observations reply (.Ok (.Ready ready)) rest →
    ∃ a used m, AuthorityFor s caller revision (.Ok a) ∧ observations = used ++ rest ∧
      Scan.Lookup (fun m => m.rpc = call.rpc) s.store.catalog.methods.val (some m) ∧ Proven s a call aliases used ready m

/-- What an answered call proves. Everything else that a service does releases nothing. -/
def Safe (s : server.Server) : Act → Seen → Prop
  | .serve (.immediate caller call), .served (.immediate reply) => Cleared s caller pb%"" call (alloc.vec.Vec.new _) reply
  | .serve (.rpc caller revision call aliases), .served (.rpc _ reply) => Cleared s caller revision call aliases reply
  | .web caller revision rest aliases, .served (.rpc _ reply) =>
    ∃ r, Transcoding.Asks s.store.catalog rest r ∧ Cleared s caller revision ⟨r.call.rpc, r.call.encoding, r.call.body⟩ aliases reply
  | _, _ => True

theorem cleared {i s caller revision a call aliases reply} (known : Interpreted i (.Ok s.store.catalog)) (allowed : AuthorityFor s caller revision (.Ok a)) (answer : Answer Bound call aliases ⟨s, a⟩ reply)
    (settles : Settles reply) : Cleared s caller revision call aliases reply := fun observations ready rest rep told => by
  obtain ⟨final, remaining, calls, _, only, _⟩ := settles observations rep
  have same : (.Ok (.Ready ready) : Reply) = final ∧ rest = remaining := by
    rcases reply with (ready' | p) | e
    · exact ⟨told.1.trans calls.1.symm, told.2.trans calls.2.symm⟩
    · exact RunsHistory.unique told calls
    · exact ⟨told.1.trans calls.1.symm, told.2.trans calls.2.symm⟩
  obtain ⟨used, m, split, look, proven⟩ := released_call (fun _ mm _ => bound_marked known mm) answer ((only _ _).mpr same)
  exact ⟨a, used, m, allowed, split, look, proven⟩

theorem safe {i s x out} (known : Interpreted i (.Ok s.store.catalog)) (rule : Lifetime.Rule s x out) (goes : ∀ e, out.1 = .served e → Continues i e) : Safe s x out.1 := by
  have rpc {caller revision call aliases o} (h : ServerHistory.Rule Bound s (.rpc caller revision call aliases) o) (goes : Continues i o.1) :
      ∀ pin reply, o.1 = .rpc pin reply → Cleared s caller revision call aliases reply := fun pin reply e => by
    rcases h with ⟨_, _, rfl⟩ | ⟨pin', pinned, r, answer, rfl⟩ <;> cases e
    obtain ⟨same, allowed⟩ := pinned_for pinned
    refine cleared known allowed ?_ goes.2
    rw [← same]; exact answer
  cases x with
  | serve input =>
    obtain ⟨o, rule, rfl⟩ := rule
    cases input with
    | immediate caller call =>
      obtain ⟨r, answer, rfl⟩ := rule
      rcases answer with ⟨a, allowed, answer⟩ | ⟨e, _, rfl⟩
      · exact cleared known allowed answer (goes _ rfl)
      · exact fun _ _ _ _ told => by cases told.1
    | rpc caller revision call aliases =>
      obtain ⟨e, t⟩ := o
      cases e with
      | rpc pin reply => exact rpc rule (goes _ rfl) _ _ rfl
      | _ => trivial
    | _ => trivial
  | web caller revision rest aliases =>
    rcases rule with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨r, asks, o, rule, rfl⟩
    · trivial
    · trivial
    · obtain ⟨e, t⟩ := o
      cases e with
      | rpc pin reply => exact ⟨r, asks, rpc rule (goes _ rfl) _ _ rfl⟩
      | _ => trivial
  | _ => trivial

/-- **Every release in the life of a service is proven.** Boot any descriptors and policy, then present any finite list of events: each runs to
    completion, and whatever evidence a call is resumed with, it is released only with its permissions granted under the policy of that moment. -/
theorem life_proven {i : Installation} (policy : PolicyInput i.policy) (live : ∀ c, Interpreted i (.Ok c) → Resident c) {s} (running : boot i = .ok (.running s))
    (acts : List Act) (presents : Presents i s acts) :
    ∃ seen last, Trace (Executes act) s acts seen last ∧ Trace (fun s x out => Lifetime.Rule s x out ∧ Safe s x out.1) s acts seen last := by
  obtain ⟨start, _, booting, rfl, booted⟩ := Authorization.boot_exact policy live
  obtain ⟨seen, last, exec, rules, ran⟩ := runs (Boots.current policy live ((booted _).mpr (Result.ok.inj (booting.symm.trans running)).symm)) acts presents
  refine ⟨seen, last, exec, ?_⟩
  have goes := ran.continues
  clear exec presents ran running
  induction rules with
  | nil => exact .nil
  | cons rule _ ih => exact .cons ⟨rule.2, safe rule.1.1 rule.2 (goes _ List.mem_cons_self)⟩ (ih fun o m => goes o (List.mem_cons_of_mem _ m))

#print axioms life_proven
end AuthzProof.Released
