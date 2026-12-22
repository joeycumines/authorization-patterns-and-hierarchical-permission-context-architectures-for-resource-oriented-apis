module
public import AuthzProof.Fencing
public import AuthzProof.Time

/-! Freshness at delivery. A cache lookup may miss or fail before fencing;
on a usable hit the caller's deadline and pinned token still govern the reply. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FreshnessComplete
open Gives Freshness
set_option linter.unusedSimpArgs false

def Minimum (a b : freshness.Timestamp) : freshness.Timestamp → Prop :=
  Pick (EarlierInstant a b) (· = a) (· = b)

theorem timestamp_minimum (a b : freshness.Timestamp) :
    Gives Eq (freshness.Timestamp.earlier a b) (Minimum a b) := by
  obtain ⟨t, run, law⟩ := earlier_total a b
  rcases law with ⟨yes,rfl⟩ | ⟨no,rfl⟩
  · exact ⟨_, _, run, rfl, by intro; simp [Minimum, pick_true yes]⟩
  · exact ⟨_, _, run, rfl, by intro; simp [Minimum, pick_false no]⟩

theorem snapshot_expires (s : context.Snapshot) :
    Gives Eq (context.Snapshot.expires s) (Minimum s.proof_expiry s.session_expiry) :=
  timestamp_minimum _ _

def WireToken (s : context.Snapshot) (q : context.Query) :
    core.result.Result Str context.ContextError → Prop
  | .Ok token => Fenced s.source q.floor (.Ok token)
  | .Err error => (error = .InvalidSnapshot ∧ Fenced s.source q.floor (.Err .InvalidFloor)) ∨
      (error = .Unavailable ∧ Fenced s.source q.floor (.Err .Unavailable))

theorem snapshot_token (s : context.Snapshot) (q : context.Query)
    (valid : ∀ text, q.floor = some text → Utf8Valid text.bytes.val) :
    Gives Eq (context.Snapshot.token s q) (WireToken s q) := by
  obtain ⟨reply, _, run, rfl, law⟩ := source_fence s.source q.floor valid
  unfold context.Snapshot.token
  cases h : q.floor <;> rw [h] at run <;>
    simp only [alloc.string.String.as_str, bind_ok, run] <;> cases reply with
    | Ok token =>
      refine (ret rfl).same ?_
      intro out; cases out <;> simp [WireToken, law, eq_comm]
    | Err error =>
      cases error <;> refine (ret rfl).same ?_ <;> intro out <;> cases out <;> simp [WireToken, law]

def RestampDeadline (proof : server.cache.SharedProof) (snapshot : context.Snapshot) (expires : freshness.Timestamp) : Prop :=
  ∃ sessionBound, Minimum snapshot.proof_expiry snapshot.session_expiry sessionBound ∧
    Minimum proof.proof_expiry sessionBound expires

theorem cache_deadline (proof : server.cache.SharedProof) (snapshot : context.Snapshot) :
    Gives Eq (context.Snapshot.expires snapshot >>= freshness.Timestamp.earlier proof.proof_expiry)
      (RestampDeadline proof snapshot) := by
  obtain ⟨s, _, read, rfl, ruled⟩ := snapshot_expires snapshot
  rw [read, bind_ok]
  exact (timestamp_minimum _ s).same (by intro; simp [RestampDeadline, ruled])

theorem restamp_live {proof snapshot deadline} (bound : RestampDeadline proof snapshot deadline)
    (now : freshness.Timestamp) :
    EarlierInstant now deadline ↔ EarlierInstant now proof.proof_expiry ∧
      EarlierInstant now snapshot.proof_expiry ∧ EarlierInstant now snapshot.session_expiry := by
  obtain ⟨earliest, snap, proofBound⟩ := bound
  have expires := (timestamp_minimum proof.proof_expiry earliest).iff deadline
  have combined := earlier_live ((expires).mpr proofBound) now
  have session := earlier_live (((timestamp_minimum snapshot.proof_expiry snapshot.session_expiry).iff _).mpr snap) now
  rw [combined, session]

theorem proof_fields (p : server.cache.SharedProof) :
    server.cache.SharedProof.impl.key p = .ok p.key ∧
    server.cache.SharedProof.expires p = .ok p.proof_expiry := ⟨rfl, rfl⟩

private theorem copy_string_vec (xs : Slice Str) :
    alloc.vec.CloneVec.clone alloc.string.CloneString xs = .ok xs :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun s _ => textClone s)

private theorem copy_names (xs : Slice name.Name) :
    alloc.vec.CloneVec.clone name.Name.Insts.CoreCloneClone xs = .ok xs :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun n _ => nameClone n)

private theorem copy_scopes (xs : Slice context.Scope) :
    alloc.vec.CloneVec.clone context.Scope.Insts.CoreCloneClone xs = .ok xs := by
  refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun s _ => ?_
  cases s <;> simp [context.Scope.Insts.CoreCloneClone.clone, nameClone]

private theorem copy_groups (xs : Slice context.Group) :
    alloc.vec.CloneVec.clone context.Group.Insts.CoreCloneClone xs = .ok xs := by
  refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun g _ => ?_
  have scope : context.Scope.Insts.CoreCloneClone.clone g.scope = .ok g.scope := by
    cases g.scope <;> simp [context.Scope.Insts.CoreCloneClone.clone, nameClone]
  have kind : context.Kind.Insts.CoreCloneClone.clone g.kind = .ok g.kind := by
    cases g.kind <;> rfl
  simp [context.Group.Insts.CoreCloneClone.clone, scope, kind, copy_scopes, core.clone.impls.CloneI32.clone, lift]

private theorem copy_contexts (xs : Slice context.Context) :
    alloc.vec.CloneVec.clone context.Context.Insts.CoreCloneClone xs = .ok xs := by
  refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun c _ => ?_
  simp [context.Context.Insts.CoreCloneClone.clone, nameClone, copy_names, copy_groups,
    core.clone.impls.CloneBool.clone, lift]

private theorem copy_keys (xs : Slice context.KeySet) :
    alloc.vec.CloneVec.clone context.KeySet.Insts.CoreCloneClone xs = .ok xs := by
  refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun k _ => ?_
  simp [context.KeySet.Insts.CoreCloneClone.clone, core.clone.impls.CloneI32.clone, lift, copy_string_vec]

private theorem copy_alerts (xs : Slice policy.Alert) :
    alloc.vec.CloneVec.clone policy.Alert.Insts.CoreCloneClone xs = .ok xs := by
  refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => ?_
  simp [policy.Alert.Insts.CoreCloneClone.clone, textClone, nameClone, policy.AlertKind.Insts.CoreCloneClone.clone]

def Restamped (pin : server.Pin) (proof : server.cache.SharedProof) (q : context.Query)
    (requested : Slice name.Name) (expires : freshness.Timestamp) (token : Str)
    (response : context.Response) : Prop :=
  response.stamp = ⟨q.service, pin.server.descriptor_etag, pin.authority.subject, token, expires⟩ ∧
    response.profile = proof.profile ∧ response.key_sets = proof.key_sets ∧ response.discarded.val = 0 ∧
    ∃ old tail, proof.contexts.val = old :: tail ∧
      response.contexts.val = { old with requested_anchors := requested } :: tail

abbrev Delivered := core.result.Result (Option (Str × Slice name.Name)) context.ContextError
abbrev StampResult := core.result.Result (Option context.Response) server.QueryError

def RestampRule (pin : server.Pin) (proof : server.cache.SharedProof) (q : context.Query)
    (s : context.Snapshot) (now : freshness.Timestamp) (delivered : Delivered) : StampResult → Prop :=
  match delivered with
  | .Err kind => (· = .Err ⟨kind, pin.authority.alerts⟩)
  | .Ok none => (· = .Ok none)
  | .Ok (some (key,requested)) => fun out =>
    ∃ expires, RestampDeadline proof s expires ∧
      Pick (key = proof.key ∧ EarlierInstant now expires)
        (fun result => (∃ kind, WireToken s q (.Err kind) ∧ result = .Err ⟨kind, pin.authority.alerts⟩) ∨
          ∃ token response, WireToken s q (.Ok token) ∧ Restamped pin proof q requested expires token response ∧
            result = .Ok (some response))
        (· = .Ok none) out

/-- The lookup owner supplies its exact delivery result and the shared-proof
shape. The remaining code compares keys, checks expiry, fences, and stamps. -/
theorem restamp_delivered (pin : server.Pin) (proof : server.cache.SharedProof) (q : context.Query)
    (aliases : Slice alias.Alias) (s : context.Snapshot) (deps : server.cache.Dependencies)
    (now : freshness.Timestamp) (d : Delivered)
    (delivery : server.cache.Pin.delivery pin q aliases deps = .ok d)
    (resident : proof.contexts.val ≠ [])
    (valid : ∀ text, q.floor = some text → Utf8Valid text.bytes.val) :
    Gives Eq (server.cache.Pin.restamp pin proof q aliases s deps now) (RestampRule pin proof q s now d) := by
  unfold server.cache.Pin.restamp RestampRule
  rw [delivery, bind_ok]
  cases d with
  | Err kind => simp only [copy_alerts, bind_ok]; exact ret rfl
  | Ok delivered =>
    cases delivered with
    | none => exact ret rfl
    | some hit =>
      obtain ⟨key, requested⟩ := hit
      obtain ⟨limit, _, expires, rfl, deadline⟩ := snapshot_expires s
      obtain ⟨t, _, earlier, rfl, bound⟩ := timestamp_minimum proof.proof_expiry limit
      have only (x) : RestampDeadline proof s x ↔ x = t := by
        simp [RestampDeadline, deadline, bound]
      have neq : core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString key proof.key =
          .ok (!decide (key = proof.key)) := by
        unfold core.cmp.PartialEq.ne.trait_default
        change (do let yes ← alloc.string.String.eq key proof.key; pure (!yes)) = _
        have eq : alloc.string.String.eq key proof.key = .ok (decide (key = proof.key)) := textEquality _ _
        rw [eq]; rfl
      simp only [expires, earlier, bind_ok, neq, only, exists_eq_left]
      by_cases same : key = proof.key
      case neg =>
        simp only [same, decide_false, Bool.not_false, ite_true]
        exact (ret rfl).same (by intro; simp [same, Pick])
      obtain ⟨ended, check, expired⟩ := is_expired_at_iff t now
      simp only [same, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, check, bind_ok]
      cases ended with
      | true =>
        have late := expired.mp rfl
        exact (ret rfl).same (by intro; simp [Pick, late])
      | false =>
        have live : EarlierInstant now t := Classical.not_not.mp (mt expired.mpr Bool.false_ne_true)
        simp only [Bool.false_eq_true, ite_false, bind_ok]
        obtain ⟨token, _, run, rfl, fence⟩ := snapshot_token s q valid
        rw [run, bind_ok]
        cases token with
        | Err kind =>
          simp only [copy_alerts, bind_ok]
          exact (ret rfl).same (by intro; simp [same, live, Pick, fence])
        | Ok token =>
          cases first : proof.contexts.val with
          | nil => contradiction
          | cons head tail =>
            let i : Std.Usize := ⟨0, by decide⟩
            have index : 0 < proof.contexts.val.length := by simp [first]
            have borrow : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) proof.contexts i =
                .ok (head, fun c => Slice.set proof.contexts i c) := by
              have access := Slice.index_mut_usize_of_lt proof.contexts i index
              simp only [alloc.vec.Vec.index_mut, alloc.vec.Vec.deref_eq, core.slice.index.SliceIndexUsizeSlice]
              simpa [first, i] using access
            unfold i at borrow
            simp only [copy_contexts, bind_ok, borrow, textClone, copy_keys]
            let result : context.Response :=
              ⟨⟨q.service, pin.server.descriptor_etag, pin.authority.subject, token, t⟩, proof.profile,
                proof.key_sets, Slice.set proof.contexts i { head with requested_anchors := requested }, ⟨0, by decide⟩⟩
            have eqContexts : result.contexts.val = { head with requested_anchors := requested } :: tail := by
              simp [result, Slice.set, first, i]
            have consistent (other : context.Response) :
                Restamped pin proof q requested t token other ↔ other = result := by
              constructor
              · rintro ⟨stamp, profile, keys, discarded, old, rest, eq, output⟩
                rw [first, List.cons.injEq] at eq
                obtain ⟨rfl,rfl⟩ := eq
                have vec := Slice.val_inj (output.trans eqContexts.symm)
                cases other
                simp [result] at *
                exact ⟨stamp, profile, keys, vec, UScalar.val_inj discarded⟩
              · rintro rfl
                exact ⟨rfl, rfl, rfl, rfl, head, tail, first, eqContexts⟩
            refine (ret rfl).same ?_
            intro out; simp [same, live, Pick, fence, consistent, result, i]

#print axioms snapshot_token
#print axioms restamp_live
#print axioms restamp_delivered
end AuthzProof.FreshnessComplete
