module
public import AuthzProof.FencingDecode
public import AuthzProof.FencingEncode
public import AuthzProof.FreshnessLaws

/-! §3.8. A request floor is an untrusted spelling, distinct from the
host's pinned source. Invalid floors take priority over replica retirement. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FreshnessComplete
open Gives
set_option linter.unusedSimpArgs false

def RevisionValid (r : freshness.Revision) : Prop :=
  AuthorityValid r.authority.bytes.val ∧ 0 < r.epoch.val ∧
    r.epoch.val ≤ 9007199254740991 ∧ r.counter.val ≤ 9007199254740991

def NewRevision (authority : Str) (epoch counter : Std.U64) :
    core.result.Result freshness.Revision freshness.SourceError → Prop :=
  Pick (RevisionValid ⟨authority, epoch, counter⟩)
    (· = .Ok ⟨authority, epoch, counter⟩) (· = .Err .InvalidRevision)

theorem revision_new (authority : Str) (epoch counter : Std.U64)
    (room : authority.bytes.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (freshness.Revision.new authority epoch counter) (NewRevision authority epoch counter) := by
  obtain ⟨b, run⟩ := authority_valid_total authority.bytes room
  have auth := (authority_valid_exact authority.bytes room b).mp run
  have zero : epoch = (⟨0, by decide⟩ : Std.U64) ↔ epoch.val = 0 :=
    ⟨congrArg UScalar.val, fun eq => UScalar.val_inj eq⟩
  have top (v : Std.U64) : v > (⟨9007199254740991, by decide⟩ : Std.U64) ↔ 9007199254740991 < v.val := Iff.rfl
  unfold freshness.Revision.new
  simp only [core.str.Str.as_bytes, run, bind_ok, max_safe_exact, top, zero]
  cases b <;> by_cases lo : epoch.val = 0 <;>
    by_cases hi : 9007199254740991 < epoch.val <;> by_cases high : 9007199254740991 < counter.val <;>
    simp only [lo, hi, high, ite_true, Bool.false_eq_true, ite_false, alloc.string.String.from_str, bind_ok] <;>
    refine (ret rfl).same (fun result => ?_) <;>
    simp [NewRevision, RevisionValid, Pick, ← auth, lo, hi, high, Nat.pos_iff_ne_zero, ← Nat.not_lt]

theorem revision_fields (r : freshness.Revision) :
    freshness.Revision.impl.authority r = .ok r.authority ∧
    freshness.Revision.impl.epoch r = .ok r.epoch ∧ freshness.Revision.impl.counter r = .ok r.counter :=
  ⟨rfl, rfl, rfl⟩

theorem revision_clone (r : freshness.Revision) :
    freshness.Revision.Insts.CoreCloneClone.clone r = .ok r := by
  cases r
  simp [freshness.Revision.Insts.CoreCloneClone.clone, textClone, core.clone.impls.CloneU64.clone, lift]

theorem revision_eq (r s : freshness.Revision) :
    ∃ b, freshness.Revision.Insts.CoreCmpPartialEqRevision.eq r s = .ok b ∧ (b = true ↔ r = s) := by
  cases r with
  | mk a e n =>
    cases s with
    | mk b f m =>
      have eq : alloc.string.String.eq a b = .ok (decide (a = b)) := textEquality a b
      simp only [freshness.Revision.Insts.CoreCmpPartialEqRevision.eq, eq, bind_ok]
      by_cases auth : a = b <;> by_cases epoch : e = f <;> by_cases counter : n = m <;>
        simp [auth, epoch, counter]

def ValidEpoch (r : freshness.Revision) (current : Std.U64) : Prop :=
  r.epoch.val ≤ current.val ∧ current.val ≤ 9007199254740991

def EffectiveReplicaState (r : freshness.Revision) (current : Std.U64) (state : freshness.ReplicaState)
    (out : freshness.ReplicaState) : Prop :=
  Pick (r.epoch.val < current.val) (· = .Retired) (· = state) out

def NewReplica (r : freshness.Revision) (current : Std.U64) (state : freshness.ReplicaState) :
    core.result.Result freshness.Source freshness.SourceError → Prop :=
  Pick (ValidEpoch r current)
    (fun result => ∃ token actual, (token : Str).bytes.val = TokenBytes r ∧
      EffectiveReplicaState r current state actual ∧ result = .Ok ⟨token, .Replica r actual⟩)
    (· = .Err .InvalidEpoch)

theorem source_replica (r : freshness.Revision) (current : Std.U64) (state : freshness.ReplicaState)
    (room : ValidEpoch r current → (TokenBytes r).length < UScalarTy.Usize.size) :
    Gives Eq (freshness.Source.replica r current state) (NewReplica r current state) := by
  unfold freshness.Source.replica
  by_cases old : current < r.epoch
  · have bad : ¬ ValidEpoch r current := fun h => Nat.not_lt_of_ge h.1 old
    simp only [old, ite_true]
    exact (ret rfl).same (by intro; simp [NewReplica, pick_false bad])
  simp only [old, ite_false, max_safe_exact, bind_ok]
  let max : Std.U64 := ⟨9007199254740991, by decide⟩
  by_cases high : max < current
  · have bad : ¬ ValidEpoch r current := fun h => Nat.not_lt_of_ge h.2 high
    simp only [show (⟨9007199254740991, by decide⟩ : Std.U64) < current from high, ite_true]
    exact (ret rfl).same (by intro; simp [NewReplica, pick_false bad])
  have good : ValidEpoch r current := ⟨Nat.le_of_not_gt old, Nat.le_of_not_gt high⟩
  obtain ⟨token, _, run, rfl, law⟩ := revision_to_token r (room good)
  simp only [ite_eq_right (show ¬ (⟨9007199254740991, by decide⟩ : Std.U64) < current from high)]
  by_cases past : r.epoch.val < current.val
  · simp only [show r.epoch < current from past, ite_true, bind_ok, run]
    exact (ret rfl).same (by intro; simp [NewReplica, pick_true good, law, EffectiveReplicaState, pick_true past])
  · simp only [show ¬ r.epoch < current from past, ite_false, bind_ok, run]
    exact (ret rfl).same (by intro; simp [NewReplica, pick_true good, law, EffectiveReplicaState, pick_false past])

inductive Floor
  | absent
  | malformed
  | reference (r : freshness.Revision)

def FloorMeaning (input : Option Str) : Floor → Prop :=
  match input with
  | none => (· = .absent)
  | some text =>
    Pick (text.bytes.val = []) (· = .absent)
      (fun
        | .absent => False
        | .malformed => ¬ ∃ r, SpellsRevision text.bytes.val r
        | .reference r => SpellsRevision text.bytes.val r)

/-- A replica at `held` in this state has not seen `requested`, or cannot tell. -/
def FloorAhead (held : freshness.Revision) (state : freshness.ReplicaState) (requested : freshness.Revision) : Prop :=
  requested.authority = held.authority ∧
    (held.epoch.val < requested.epoch.val ∨
      (requested.epoch = held.epoch ∧ (state = .FloorUnplaceable ∨ held.counter.val < requested.counter.val)))

def FenceReply (s : freshness.Source) (canServe : Prop) :
    core.result.Result freshness.SnapshotToken freshness.FenceError → Prop :=
  Pick canServe (· = .Ok s.token) (· = .Err .Unavailable)

def ReplicaFence (s : freshness.Source) (held : freshness.Revision) (state : freshness.ReplicaState) :
    Floor → core.result.Result freshness.SnapshotToken freshness.FenceError → Prop
  | .absent => FenceReply s (state ≠ .Retired)
  | .malformed => (· = .Err .InvalidFloor)
  | .reference floor => FenceReply s (state ≠ .Retired ∧ ¬ FloorAhead held state floor)

def Fenced (s : freshness.Source) (input : Option Str)
    (result : core.result.Result freshness.SnapshotToken freshness.FenceError) : Prop :=
  match s.standing with
  | .Current _ => result = .Ok s.token
  | .Replica held state => ∃ floor, FloorMeaning input floor ∧ ReplicaFence s held state floor result

/-- The revision that a source reports, if it reports one. -/
def Dated (s : freshness.Source) : Option freshness.Revision :=
  match s.standing with
  | .Current revision => revision
  | .Replica revision _ => some revision

theorem source_revision (s : freshness.Source) : freshness.Source.revision s = .ok (Dated s) := by
  unfold freshness.Source.revision Dated
  cases s.standing with
  | Current r => cases r <;> rfl
  | Replica _ _ => rfl

theorem source_fence (s : freshness.Source) (floor : Option Str)
    (valid : ∀ text, floor = some text → Utf8Valid text.bytes.val) :
    Gives Eq (freshness.Source.fence s floor) (Fenced s floor) := by
  unfold freshness.Source.fence Fenced
  cases rep : s.standing with
  | Current _ => exact ret rfl
  | Replica held state =>
    have stateEq (a b : freshness.ReplicaState) :
        ∃ v, freshness.ReplicaState.Insts.CoreCmpPartialEqReplicaState.eq a b = .ok v ∧ (v = true ↔ a = b) := by
      cases a <;> cases b <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩
    obtain ⟨retired, retire, isRetired⟩ := stateEq state .Retired
    cases input : floor with
    | none =>
      cases retired <;> simp only [retire, bind_ok, Bool.false_eq_true, ite_false, ite_true] <;>
        exact (ret rfl).same (by intro; simp [FloorMeaning, ReplicaFence, FenceReply, Pick, ← isRetired])
    | some text =>
      have emptyTest : core.str.Str.is_empty text = .ok (decide (text.bytes.val = [])) := textIsEmpty text
      by_cases empty : text.bytes.val = []
      · cases retired <;>
          simp only [emptyTest, empty, decide_true, bind_ok, ite_true, retire, Bool.false_eq_true, ite_false] <;>
          exact (ret rfl).same (by intro; simp [FloorMeaning, empty, ReplicaFence, FenceReply, Pick, ← isRetired])
      simp only [emptyTest, empty, decide_false, bind_ok, Bool.false_eq_true, ite_false]
      obtain ⟨parsed, _, run, rfl, parse⟩ := token_parts text (valid text input)
      simp only [run, bind_ok]
      cases parsed with
      | none =>
        have no : ¬ ∃ r, SpellsRevision text.bytes.val r := (parse none).mpr rfl
        exact (ret rfl).same (by
          intro out
          simp only [FloorMeaning, pick_false empty]
          constructor
          · rintro ⟨f, shape, result⟩
            cases f with
            | absent => contradiction
            | malformed => exact result
            | reference rev => exact (no ⟨rev, shape⟩).elim
          · exact fun h => ⟨.malformed, no, h⟩)
      | some requested =>
        have recognized : ∀ q, SpellsRevision text.bytes.val q ↔ q = requested := by
          intro q; simpa only [DecodesRevision, Option.some.injEq] using parse (some q)
        have shape (f : Floor) : FloorMeaning (some text) f ↔ f = .reference requested := by
          cases f <;> simp [FloorMeaning, pick_false empty, recognized]
        obtain ⟨placeable, place, isPlace⟩ := stateEq state .FloorUnplaceable
        have gt (a b : Std.U64) : a > b ↔ b.val < a.val := Iff.rfl
        have eq : alloc.string.String.eq requested.authority held.authority =
            .ok (decide (requested.authority = held.authority)) := textEquality _ _
        simp only [eq, bind_ok]
        by_cases same : requested.authority = held.authority <;>
          by_cases epochAhead : held.epoch.val < requested.epoch.val <;>
          by_cases sameEpoch : requested.epoch = held.epoch <;>
          by_cases counterAhead : held.counter.val < requested.counter.val <;>
          cases placeable <;> cases retired <;>
          simp only [Nat.lt_irrefl, same, decide_true, decide_false, retire, place, gt, epochAhead, sameEpoch, counterAhead,
            bind_ok, Bool.false_eq_true, ite_false, ite_true] <;>
          refine (ret rfl).same ?_ <;> intro <;> simp [shape, ReplicaFence, FenceReply, Pick, FloorAhead,
            same, epochAhead, sameEpoch, counterAhead, ← isRetired, ← isPlace] <;> try omega

theorem source_fence_total (source : freshness.Source) (floor : Option Str)
    (valid : ∀ text, floor = some text → Utf8Valid text.bytes.val) :
    ∃ reply, freshness.Source.fence source floor = .ok reply :=
  (source_fence source floor valid).total

theorem source_accepts (s : freshness.Source) (floor : Option Str) (sent : Str)
    (valid : ∀ text, floor = some text → Utf8Valid text.bytes.val) :
    ∃ b, freshness.Source.accepts s floor sent = .ok b ∧ (b = true ↔ Fenced s floor (.Ok sent)) := by
  obtain ⟨r, _, run, rfl, spec⟩ := source_fence s floor valid
  unfold freshness.Source.accepts
  rw [run, bind_ok]
  cases r with
  | Err error => exact ⟨false, rfl, by rw [spec]; simp⟩
  | Ok token =>
    have equal : Str.eq token sent = .ok (decide ((token : Str) = sent)) := textEquality token sent
    simp only [FreshnessLaws.token_text, bind_ok, equal]
    exact ⟨_, rfl, by rw [spec]; simp [eq_comm]⟩

#print axioms revision_new
#print axioms source_replica
#print axioms source_fence
#print axioms source_accepts
end AuthzProof.FreshnessComplete
