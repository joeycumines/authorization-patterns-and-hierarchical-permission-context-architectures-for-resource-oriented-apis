module
public import AuthzProof.ClientHistory
public import AuthzProof.ContextWireServer

/-! §4.4. A response that came off the wire is one the client's laws cover, so
    a client that only ever receives decoded replies needs nothing assumed. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ClientDecoded
open ContextWire ClientExpand ContextProjectionGeometry

theorem Then_ok {α β : Type} {read : Answer α → Prop} {next : α → Answer β → Prop} {b : β}
    (h : ContextWire.Then read next (.Ok b)) : ∃ a, read (.Ok a) ∧ next a (.Ok b) := by
  cases h with | ok a n => exact ⟨_, a, n⟩

theorem keep_step {α β : Type} {read : Answer α → Prop} {taken : Taken} {next : α → Answer β × Taken → Prop} {b : β} {t}
    (h : Keep read taken next (.Ok b, t)) : ∃ a, read (.Ok a) ∧ next a (.Ok b, t) := by
  cases h with | ok a n => exact ⟨_, a, n⟩

theorem message_step {α : Type} {law : FieldLaw α} {bytes : ContextWire.Bytes} {a : α} (h : Message law bytes (.Ok a)) :
    ∃ fs : Fields, fs.length ≤ 4194304 ∧ law fs (.Ok a) := by
  obtain ⟨fs, flat, h⟩ := Then_ok h
  exact ⟨fs, FlatRead.small flat, h⟩

theorem reads_mem {α β : Type} {read : α → Answer β → Prop} {xs : List α} {ys : List β}
    (h : ListReads read xs (.Ok ys)) : ∀ y ∈ ys, ∃ x ∈ xs, read x (.Ok y) := by
  induction xs generalizing ys with
  | nil => cases h; intro y m; cases m
  | cons x xs ih =>
    cases h with | readOne one rest =>
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨x, List.mem_cons_self, one⟩
    · obtain ⟨z, mz, r⟩ := ih rest y m; exact ⟨z, List.mem_cons_of_mem _ mz, r⟩

theorem target_parsed {collections : Bool} {fs : Fields} {s : context.Scope} (h : TargetReads collections fs (.Ok s)) : Canonical (ScopeName s) := by
  obtain ⟨all, _, h⟩ := Then_ok h
  rcases last : all.getLast? with _ | _ | ⟨resource, text⟩ <;> rw [last] at h
  · cases h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · obtain ⟨n, spelled, rfl⟩ := h
    cases resource <;> exact .inr ⟨_, spelled⟩

theorem scope_parsed {bytes : ContextWire.Bytes} {s : context.Scope} (h : ScopeReads bytes (.Ok s)) : Canonical (ScopeName s) := by
  obtain ⟨_, _, h⟩ := message_step h
  exact target_parsed h

theorem claim_parsed {bytes : ContextWire.Bytes} {g : context.Group} (h : ClaimReads bytes (.Ok g)) : Parsed g := by
  obtain ⟨fs, few, h⟩ := message_step h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, scope, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨holes, each, h⟩ := Then_ok h
  cases h
  have count := ListReads.count each
  have count' := payloads_length (tag 4) fs
  refine ⟨target_parsed scope, fun t m => ?_, by dsimp only; omega⟩
  obtain ⟨_, _, read⟩ := reads_mem each t m
  exact scope_parsed read

theorem context_parsed {bytes : ContextWire.Bytes} {taken} {c : context.Context} {after} (h : ContextReads bytes taken (.Ok c, after)) :
    Canonical c.anchor ∧ ∀ g ∈ c.claims.val, Parsed g := by
  obtain ⟨_, _, h⟩ := keep_step h
  obtain ⟨_, _, h⟩ := keep_step h
  obtain ⟨_, at_, h⟩ := keep_step h
  obtain ⟨_, place, named⟩ := Then_ok at_
  cases named
  rcases h with ⟨_, bad⟩ | ⟨_, h⟩
  · cases bad
  obtain ⟨_, _, h⟩ := keep_step h
  obtain ⟨step, _, _, h⟩ := h
  cases step with
  | Err e => cases h
  | Ok u =>
  obtain ⟨claims, each, h⟩ := keep_step h
  cases h
  refine ⟨target_parsed place, fun g m => ?_⟩
  obtain ⟨_, _, read⟩ := reads_mem each g m
  exact claim_parsed read

theorem tally_kept {one : Answer context.Context} {out : Contexts} {cs n} (h : .Ok (cs, n) = tally one out) :
    (∃ c ds k, one = .Ok c ∧ out = .Ok (ds, k) ∧ cs = c :: ds) ∨ ∃ k, out = .Ok (cs, k) := by
  cases out with
  | Err e => cases one <;> cases h
  | Ok rest =>
    obtain ⟨ds, k⟩ := rest
    cases one with
    | Ok c => cases h; exact .inl ⟨_, _, _, rfl, rfl, rfl⟩
    | Err e => cases h; exact .inr ⟨_, rfl⟩

theorem contexts_parsed {raw : List (Vec Std.U8)} {taken cs n} (h : ContextsRead raw taken (.Ok (cs, n))) : Client.Received cs := by
  generalize eq : (core.result.Result.Ok (cs, n) : Contexts) = out at h
  induction h generalizing cs n with
  | done => cases eq; intro c m; cases m
  | fatal => cases eq
  | next read _ _ ih =>
    rcases tally_kept eq with ⟨c, ds, k, rfl, rfl, rfl⟩ | ⟨k, rfl⟩
    · intro d m
      rcases List.mem_cons.mp m with rfl | m
      · exact context_parsed read
      · exact ih rfl d m
    · exact ih rfl

private theorem binary_received {input : Slice Std.U8} {r : context.Response}
    (h : context.codec.Response.decode_protobuf input = .ok (.Ok r)) : Client.Received r.contexts.val := by
  rcases (response_decode_exact input _).mp h with ⟨_, bad⟩ | ⟨_, h⟩
  · cases bad
  obtain ⟨_, _, h⟩ := message_step h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨⟨cs, n⟩, read, h⟩ := Then_ok h
  cases h
  exact contexts_parsed read

open ContextJson in
section
variable {doc : json.Document}

theorem scope_at_parsed {i} {s : context.Scope} (h : ScopeAt doc i (.Ok s)) : Canonical (ScopeName s) := by
  obtain ⟨pairs, _, h⟩ := Then_ok h
  obtain ⟨a, _, h⟩ := Then_ok h
  obtain ⟨b, _, h⟩ := Then_ok h
  obtain ⟨c, _, h⟩ := Then_ok h
  have name : ∀ {i make}, (∀ n, ScopeName (make n) = n) → NameAt doc i make (.Ok s) → Canonical (ScopeName s) := fun same h => by
    obtain ⟨t, _, n, spelled, rfl⟩ := Then_ok h
    rw [same]; exact .inr ⟨_, spelled⟩
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> first
    | (cases h; done)
    | exact name (fun _ => rfl) h
    | (obtain ⟨inner, _, h⟩ := Then_ok h
       split at h
       · cases h; exact .inl ⟨rfl, rfl⟩
       · cases h)

theorem anchor_at_parsed {i} {n : name.Name} (h : AnchorAt doc i (.Ok n)) : Canonical n := by
  obtain ⟨s, at_, h⟩ := Then_ok h
  have := scope_at_parsed at_
  cases s <;> cases h <;> exact this

theorem claim_at_parsed {i} {g : context.Group} (small : ∀ i items, At doc i (.Array items) → items.val.length ≤ 4194304)
    (h : ClaimAt doc i (.Ok g)) : Parsed g := by
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨where_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨holes, _, h⟩ := Then_ok h
  obtain ⟨_, scope, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨items, listed, h⟩ := Then_ok h
  obtain ⟨all, each, h⟩ := Then_ok h
  cases h
  have count := ListReads.count each
  have few : items.val.length ≤ 4194304 := by
    cases holes with
    | none => obtain ⟨_, none, same⟩ := listed; cases same; simp [none]
    | some j => exact small j items listed
  cases where_ with
  | none => cases scope
  | some j =>
    refine ⟨scope_at_parsed scope, fun t m => ?_, by dsimp only; omega⟩
    obtain ⟨_, _, read⟩ := reads_mem each t m
    exact scope_at_parsed read

theorem context_at_parsed {i taken} {c : context.Context} {after} (small : ∀ i items, At doc i (.Array items) → items.val.length ≤ 4194304)
    (h : ContextAt doc i taken (.Ok c, after)) : Canonical c.anchor ∧ ∀ g ∈ c.claims.val, Parsed g := by
  obtain ⟨_, _, h⟩ := keep_step h
  obtain ⟨where_, _, h⟩ := keep_step h
  obtain ⟨_, _, h⟩ := keep_step h
  obtain ⟨_, _, h⟩ := keep_step h
  obtain ⟨_, _, h⟩ := keep_step h
  obtain ⟨_, place, h⟩ := keep_step h
  rcases h with ⟨_, bad⟩ | ⟨_, h⟩
  · cases bad
  obtain ⟨_, _, h⟩ := keep_step h
  obtain ⟨_, _, h⟩ := keep_step h
  obtain ⟨step, _, _, h⟩ := h
  cases step with
  | Err e => cases h
  | Ok u =>
  obtain ⟨_, _, h⟩ := keep_step h
  obtain ⟨claims, each, h⟩ := keep_step h
  obtain ⟨_, _, h⟩ := keep_step h
  cases h
  cases where_ with
  | none => cases place
  | some j =>
    refine ⟨anchor_at_parsed place, fun g m => ?_⟩
    obtain ⟨_, _, read⟩ := reads_mem each g m
    exact claim_at_parsed small read

theorem contexts_at_parsed {items : List Std.Usize} {taken cs n} (small : ∀ i items, At doc i (.Array items) → items.val.length ≤ 4194304)
    (h : ContextsAt doc items taken (.Ok (cs, n))) : Client.Received cs := by
  generalize eq : (core.result.Result.Ok (cs, n) : Contexts) = out at h
  induction h generalizing cs n with
  | done => cases eq; intro c m; cases m
  | fatal => cases eq
  | next read _ _ ih =>
    rcases tally_kept eq with ⟨c, ds, k, rfl, rfl, rfl⟩ | ⟨k, rfl⟩
    · intro d m
      rcases List.mem_cons.mp m with rfl | m
      · exact context_at_parsed small read
      · exact ih rfl d m
    · exact ih rfl

private theorem json_received {input : Slice Std.U8} {r : context.Response}
    (h : context.codec.Response.decode_protojson input = .ok (.Ok r)) : Client.Received r.contexts.val := by
  rcases (response_json_exact input _).mp h with ⟨_, bad⟩ | ⟨_, ⟨doc, reads, h⟩ | ⟨_, bad⟩⟩
  · cases bad
  case inr => cases bad
  have small : ∀ i items, At doc i (.Array items) → items.val.length ≤ 4194304 := fun i items at_ => (Sound.of_reads reads).few items (List.mem_of_getElem? at_)
  obtain ⟨_, _, h⟩ := Then_ok h
  iterate 8 obtain ⟨_, _, h⟩ := Then_ok h
  iterate 4 obtain ⟨_, _, h⟩ := Then_ok h
  iterate 6 obtain ⟨_, _, h⟩ := Then_ok h
  obtain ⟨⟨cs, n⟩, read, h⟩ := Then_ok h
  cases h
  exact contexts_at_parsed small read
end

/-- **Every decoded response is one the client's laws cover**, in either encoding. -/
theorem decoded_received (e : Encoding) {input : Slice Std.U8} {r : context.Response} (h : e.read input = .ok (.Ok r)) : Client.Received r.contexts.val := by
  cases e with
  | binary => exact binary_received h
  | json => exact json_received h

open Client ClientHistory ClientLaws History

/-- What the host hands the client: a reply only ever as the bytes that came. -/
inductive Event where
  | local (input : Input) (own : ∀ t r now, input ≠ .receive t r now)
  | bytes (ticket : client.Ticket) (encoding : Encoding) (wire : Slice Std.U8) (now : freshness.Timestamp)

/-- The host's decoding step, using the crate's decoder. A reply it cannot
    decode is reported to the client as malformed. -/
def Decodes : Event → Input → Prop
  | .local input _, i => i = input
  | .bytes t e wire now, i => ∃ answer, e.read wire = .ok answer ∧
      i = match answer with
        | .Ok r => .receive t r now
        | .Err _ => .malformed t

def Tickets : Event → List Nat
  | .local input _ => Deliveries input
  | .bytes t _ _ _ => [t.generation.val]

theorem decodes (e : Event) : ∃ i, Decodes e i ∧ (∀ j, Decodes e j → j = i) ∧ Arrives i ∧ Deliveries i = Tickets e := by
  cases e with
  | «local» input own =>
    refine ⟨input, rfl, fun _ h => h, ?_, rfl⟩
    cases input with
    | receive t r now => exact (own t r now rfl).elim
    | _ => trivial
  | bytes t e wire now =>
    obtain ⟨answer, run⟩ := read_total e wire
    refine ⟨_, ⟨answer, run, rfl⟩, ?_, ?_, ?_⟩
    · rintro j ⟨other, run', rfl⟩
      cases Result.ok.inj (run'.symm.trans run)
      rfl
    · cases answer with
      | Ok r => exact decoded_received _ run
      | Err e => trivial
    · cases answer <;> rfl

/-- **Any finite client history, from the bytes that arrive.** Whatever bytes
    the replies are, and in whatever order they come, every call ends without a
    panic with exactly the output and next state the rules give. The one host
    duty is that a ticket is answered at most once. -/
theorem wire_history (cat : descriptor.Catalog) (session : Str) (retention : client.Retention)
    (events : List Event) (once : (events.flatMap Tickets).Nodup) :
    ∃ inputs initial, List.Forall₂ Decodes events inputs ∧ client.Client.new cat session retention = .ok initial ∧
      Initializes cat session retention initial ∧
      match initial with
      | .Err _ => True
      | .Ok start => ∃ outputs last, Trace (Executes call) start inputs outputs last ∧ WellState last ∧
          ∀ os q, (Trace (Executes call) start inputs os q ↔ Trace Law start inputs os q) ∧
            (Trace Law start inputs os q ↔ os = outputs ∧ q = last) := by
  obtain ⟨inputs, read, arrived, same⟩ : ∃ inputs, List.Forall₂ Decodes events inputs ∧ (∀ i ∈ inputs, Arrives i) ∧
      Generations inputs = events.flatMap Tickets := by
    clear once
    induction events with
    | nil => exact ⟨[], .nil, by simp, rfl⟩
    | cons e es ih =>
      obtain ⟨is, read, arrived, same⟩ := ih
      obtain ⟨i, one, _, comes, ticket⟩ := decodes e
      refine ⟨i :: is, .cons one read, ?_, by simp only [Generations, List.flatMap_cons] at same ⊢; rw [ticket, same]⟩
      intro j m
      rcases List.mem_cons.mp m with rfl | m
      · exact comes
      · exact arrived j m
  obtain ⟨initial, run, law, rest⟩ := client_history cat session retention inputs arrived (by rw [same]; exact once)
  exact ⟨inputs, initial, read, run, law, rest⟩

#print axioms decoded_received
#print axioms wire_history
end AuthzProof.ClientDecoded
