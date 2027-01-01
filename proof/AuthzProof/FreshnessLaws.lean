module
public import AuthzProof.Freshness
public import AuthzProof.Prefix
public import AuthzProof.Scan
public import AuthzProof.Gives
public import AuthzProof.Literals

/-! §3.8 opaque identities. Validation checks nonemptiness; equality and
history tests use the exact bytes. The host is responsible for issuing
identities with the promised coherence and non-reuse. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
namespace AuthzProof.FreshnessLaws
open Gives

def TokenNew (text : Str) : core.result.Result freshness.SnapshotToken freshness.SourceError → Prop :=
  Pick (text.bytes.val = []) (· = .Err .EmptyToken) (· = .Ok text)

theorem token_new (text : Str) : Gives Eq (freshness.SnapshotToken.new text) (TokenNew text) := by
  unfold TokenNew freshness.SnapshotToken.new
  have check : core.str.Str.is_empty text = .ok (decide (text.bytes.val = [])) := textIsEmpty text
  rw [check, bind_ok]
  by_cases empty : text.bytes.val = [] <;>
    simp [empty, alloc.string.String.from_str, pick_true, pick_false] <;> exact ret rfl

theorem token_text (token : freshness.SnapshotToken) :
    freshness.SnapshotToken.as_str token = .ok (token : Str) := rfl

theorem token_clone (token : freshness.SnapshotToken) :
    freshness.SnapshotToken.Insts.CoreCloneClone.clone token = .ok token := by
  simp [freshness.SnapshotToken.Insts.CoreCloneClone.clone, textClone]

theorem token_eq (a b : freshness.SnapshotToken) :
    freshness.SnapshotToken.Insts.CoreCmpPartialEqSnapshotToken.eq a b =
      .ok (decide ((a : Str) = b)) :=
  textEquality a b

theorem token_debug (token : freshness.SnapshotToken) (out : core.fmt.Formatter) :
    freshness.SnapshotToken.Insts.CoreFmtDebug.fmt token out =
      .ok (out.replies.headD (.Ok ()), ⟨out.replies.tail, out.calls ++ [pb%"SnapshotToken(..)"]⟩) := rfl

theorem non_repeating_exact (seen : Slice freshness.SnapshotToken) (candidate : freshness.SnapshotToken) :
    ∃ b, freshness.SnapshotToken.is_new_to candidate seen = .ok b ∧
      (b = true ↔ candidate ∉ seen.val) := by
  unfold freshness.SnapshotToken.is_new_to freshness.SnapshotToken.is_new_to_loop
  simp only [into_iter_eq_ok, bind_ok]
  obtain ⟨b, run, spec⟩ := Scan.all (freshness.SnapshotToken.is_new_to_loop.body candidate)
    (fun prior => (prior : Str) ≠ candidate) rfl
    (by
      intro x xs
      by_cases same : (x : Str) = candidate <;>
        simp [freshness.SnapshotToken.is_new_to_loop.body, token_eq, same]) seen.val
  exact ⟨b, run, spec.trans ⟨fun h m => h candidate m rfl, fun h _ m same => h (same ▸ m)⟩⟩

/-- A host may prepend a token after accepting the test or keep its history
after a refusal. `is_new_to` never mutates the supplied history. -/
inductive Recorded (prior : List freshness.SnapshotToken) (token : freshness.SnapshotToken) :
    Bool → List freshness.SnapshotToken → Prop
  | inserted (fresh : token ∉ prior) : Recorded prior token true (token :: prior)
  | refused (seen : token ∈ prior) : Recorded prior token false prior

theorem record (seen : Slice freshness.SnapshotToken) (token : freshness.SnapshotToken) :
    Gives Eq (freshness.SnapshotToken.is_new_to token seen)
      (fun result => ∃ next, Recorded seen.val token result next) := by
  obtain ⟨b, run, spec⟩ := non_repeating_exact seen token
  refine ⟨b, b, run, rfl, fun r => ?_⟩
  classical
  by_cases fresh : token ∉ seen.val
  · cases spec.mpr fresh
    exact ⟨fun ⟨_, step⟩ => by cases step with
        | inserted => rfl
        | refused past => exact (fresh past).elim,
      fun e => e.symm ▸ ⟨_, .inserted fresh⟩⟩
  · have old : token ∈ seen.val := Classical.not_not.mp fresh
    have no : b = false := Bool.eq_false_iff.mpr (mt spec.mp fresh)
    cases no
    exact ⟨fun ⟨_, step⟩ => by cases step with
        | inserted new => exact (new old).elim
        | refused => rfl,
      fun e => e.symm ▸ ⟨_, .refused old⟩⟩

inductive TokenHistory : List freshness.SnapshotToken → List (freshness.SnapshotToken × Bool) →
    List freshness.SnapshotToken → Prop
  | done {state} : TokenHistory state [] state
  | step {state token accepted next rest final} :
      Recorded state token accepted next → TokenHistory next rest final →
      TokenHistory state ((token, accepted) :: rest) final

theorem TokenHistory.preserves {initial calls final} (h : TokenHistory initial calls final)
    (unique : initial.Nodup) :
    final.Nodup ∧ ∀ t, t ∈ final ↔ t ∈ initial ∨ (t, true) ∈ calls := by
  induction h with
  | done => exact ⟨unique, by simp⟩
  | step first rest ih =>
    cases first with
    | inserted fresh =>
      obtain ⟨nd, mem⟩ := ih (List.nodup_cons.mpr ⟨fresh, unique⟩)
      exact ⟨nd, fun t => by rw [mem t]; simp [or_assoc, or_left_comm, eq_comm]⟩
    | refused _ =>
      obtain ⟨nd, mem⟩ := ih unique
      exact ⟨nd, fun t => by simpa using mem t⟩

/-- The only source, with the revision it reports, if it reports one. -/
def CurrentSource (text : Str) (revision : Option freshness.Revision) : core.result.Result freshness.Source freshness.SourceError → Prop :=
  Pick (text.bytes.val = []) (· = .Err .EmptyToken) (· = .Ok ⟨text, .Current revision⟩)

theorem source_current_at (text : Str) (revision : freshness.Revision) :
    Gives Eq (freshness.Source.current_at text revision) (CurrentSource text (some revision)) := by
  unfold freshness.Source.current_at CurrentSource
  have execution := (token_new text).iff
  by_cases empty : text.bytes.val = []
  · rw [(execution (.Err .EmptyToken)).mpr (by simp [TokenNew, Pick, empty]), bind_ok, pick_true empty]
    exact ret rfl
  rw [(execution (.Ok text)).mpr (by simp [TokenNew, Pick, empty]), bind_ok, pick_false empty]
  exact ret rfl

theorem source_current (text : Str) : Gives Eq (freshness.Source.current text) (CurrentSource text none) := by
  unfold freshness.Source.current CurrentSource
  have execution := (token_new text).iff
  by_cases empty : text.bytes.val = []
  · rw [(execution (.Err .EmptyToken)).mpr (by simp [TokenNew, Pick, empty]), bind_ok, pick_true empty]
    exact ret rfl
  rw [(execution (.Ok text)).mpr (by simp [TokenNew, Pick, empty]), bind_ok, pick_false empty]
  exact ret rfl

theorem current_empty_token_rejected (text : Str) (empty : text.bytes.val = []) :
    freshness.Source.current text = .ok (.Err .EmptyToken) :=
  ((source_current text).iff _).mpr (by simp [CurrentSource, Pick, empty])

/-- A current source is always current, so it ignores every floor. -/
theorem current_ignores_floor (text : Str) (revision : Option freshness.Revision) (floor : Option Str) :
    freshness.Source.fence ⟨text, .Current revision⟩ floor = .ok (.Ok text) := rfl

#print axioms token_new
#print axioms token_debug
#print axioms non_repeating_exact
#print axioms TokenHistory.preserves
#print axioms source_current
#print axioms source_current_at
end AuthzProof.FreshnessLaws
