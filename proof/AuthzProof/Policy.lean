module
public import AuthzProof.Prefix
public import AuthzProof.Preview

/-! §§1.2, 4.3–4.4. A matched row is necessary, but not sufficient.
    The same error policy and the observations for this target determine
    whether the handler can release that row. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof

theorem textFrom (s : Str) : name.Text.Insts.CoreConvertFromShared0Str.from s = .ok s.bytes := by
  have copy : alloc.slice.Slice.to_vec core.clone.CloneU8 s.bytes = .ok s.bytes :=
    alloc.slice.Slice.to_vec_eq_self_iff.mpr (by intros; rfl)
  simp only [name.Text.Insts.CoreConvertFromShared0Str.from, core.str.Str.as_bytes_eq_ok, bind_ok, copy]

namespace Decision

theorem ruleLaws : RuleLaws := RuleLaws.of_names textEquality prefixTest

theorem decision (rules : Slice policy.Rule) (k : name.Text) (t : name.Name)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) :
    ∃ d, policy.decide rules k t facts errors = .ok d ∧
      (d = .Allow ↔ Allows rules.val k t facts errors) ∧
      (d = .Deny ↔ ¬ Allows rules.val k t facts errors) := by
  obtain ⟨d, eq, spec⟩ := total_of_laws ruleLaws rules k t facts errors
  exact ⟨d, eq, spec, by rw [← spec]; cases d <;> simp⟩

theorem allow_iff (rules : Slice policy.Rule) (k : name.Text) (t : name.Name)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) :
    policy.decide rules k t facts errors = .ok .Allow ↔ Allows rules.val k t facts errors := by
  obtain ⟨d, result, allow, _⟩ := decision rules k t facts errors
  rw [result, Result.ok.injEq, allow]

theorem deny_iff (rules : Slice policy.Rule) (k : name.Text) (t : name.Name)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) :
    policy.decide rules k t facts errors = .ok .Deny ↔ ¬ Allows rules.val k t facts errors := by
  obtain ⟨d, result, _, deny⟩ := decision rules k t facts errors
  rw [result, Result.ok.injEq, deny]

theorem screening (rules : Slice policy.Rule) (k : name.Text) (t : name.Name)
    (errors : policy.ErrorPolicy) :
    ∃ v, policy.preview rules k t errors = .ok v ∧
      (v = .Refuse ↔ Refused rules.val k t errors) ∧
      (v = .Allowed ↔ Established rules.val k t) ∧
      (v = .Pending ↔ ¬ Refused rules.val k t errors ∧ ¬ Established rules.val k t) :=
  preview_of_laws ruleLaws rules k t errors

theorem refusal_before_lookup {rules : Slice policy.Rule} {k t errors}
    (known : policy.preview rules k t errors = .ok .Refuse) (facts : policy.Facts) :
    policy.decide rules k t facts errors = .ok .Deny := by
  obtain ⟨_, result, refused, _⟩ := screening rules k t errors
  rw [result] at known
  exact (deny_iff ..).mpr ((refused.mp (Result.ok.inj known)).excludes_allow facts)

theorem independent_of_row {rules : Slice policy.Rule} {k t errors}
    (known : policy.preview rules k t errors = .ok .Allowed) (facts : policy.Facts) :
    policy.decide rules k t facts errors = .ok .Allow := by
  obtain ⟨_, result, _, established, _⟩ := screening rules k t errors
  rw [result] at known
  exact (allow_iff ..).mpr ((established.mp (Result.ok.inj known)).implies_allow facts errors)

end Decision

namespace Handler

abbrev Reply := core.result.Result server.Outcome server.Status

def Coherent (d : server.Read) (o : server.Observation) : Prop :=
  o.revision = d.revision ∧ o.name = d.name

def MayRelease (d : server.Read) (o : server.Observation) : Prop :=
  Coherent d o ∧ ∃ facts, o.row = .Member facts ∧
    Decision.Allows d.rules.val d.key d.name facts d.errors

def Released (d : server.Read) (out : server.Outcome) : Prop :=
  out.effects.val = [.Read d.name] ∧ out.failed_requests.val = []

theorem start (gate : server.Proceed) :
    server.Proceed.impl.obligations gate = .ok gate.obligations ∧
    server.Proceed.begin gate = .ok gate.next := ⟨rfl, rfl⟩

theorem demand (d : server.Read) :
    server.Read.target d = .ok d.name ∧
    server.Read.impl.revision d = .ok d.revision ∧
    server.Read.subject_context d = .ok d.subject ∧
    server.Read.impl.predicates d = .ok d.predicates ∧
    server.Read.impl.evaluations d = .ok d.evaluations := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem effects (out : server.Outcome) :
    server.Outcome.impl.effects out = .ok out.effects ∧
    server.Outcome.impl.failed_requests out = .ok out.failed_requests := ⟨rfl, rfl⟩

-- Failure statuses have no resource-dependent metadata. Spell out the two
-- status constants separately from the generated constructors.
def unavailable (service : name.Text) : server.Status :=
  ⟨.ServerFault,
   (Str.ofBytes [65,117,116,104,111,114,105,122,97,116,105,111,110,32,117,110,97,118,97,105,108,97,98,108,101,46]).bytes,
   (Str.ofBytes [65,85,84,72,79,82,73,90,65,84,73,79,78,95,69,82,82,79,82]).bytes,
   service, ⟨[], by decide⟩, ⟨[], by decide⟩⟩

def absent (service : name.Text) : server.Status :=
  ⟨.NotFound, (Str.ofBytes [82,101,115,111,117,114,99,101,32,110,111,116,32,102,111,117,110,100,46]).bytes,
   (Str.ofBytes [78,79,84,95,70,79,85,78,68]).bytes, service, ⟨[], by decide⟩, ⟨[], by decide⟩⟩

def Refusal (d : server.Read) (o : server.Observation) (s : server.Status) : Prop :=
  (¬ Coherent d o ∧ s = unavailable d.denial.domain) ∨
  (Coherent d o ∧ ¬ MayRelease d o ∧
    ((o.row = .Absent ∨ o.row = .NonMember) ∧ d.disclose_missing = true ∧
        s = absent d.denial.domain ∨
     ((∃ f, o.row = .Member f) ∨ d.disclose_missing = false) ∧ s = d.denial))

theorem statusError (service : name.Text) (code : server.Code) (reason message : Str) :
    server.Status.error service code reason message =
      .ok ⟨code, message.bytes, reason.bytes, service, ⟨[], by decide⟩, ⟨[], by decide⟩⟩ := by
  simp only [server.Status.error, textFrom, bind_ok, textClone]
  rfl

theorem fault (service : name.Text) : server.Status.fault service = .ok (unavailable service) := by
  rw [server.Status.fault, statusError]
  rfl

private theorem revision_eq (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (!(decide (a = b))) := by
  change (name.Text.Insts.CoreCmpPartialEqText.eq a b >>= _) = _
  rw [textEquality]
  rfl

private theorem target_eq (a b : name.Name) :
    core.cmp.PartialEq.ne.trait_default name.Name.Insts.CoreCmpPartialEqName a b =
      .ok (!(decide (a.segments.val = b.segments.val))) := by
  change (name.Name.Insts.CoreCmpPartialEqName.eq a b >>= _) = _
  rw [nameEquality]
  rfl

def Meaning (d : server.Read) (o : server.Observation) (answer : Reply) : Prop :=
  match answer with
  | .Ok out => MayRelease d o ∧ Released d out
  | .Err status => Refusal d o status

def SimpleRead (d : server.Read) : Prop :=
  d.kind = .Read ∧ d.allow_missing = false ∧ d.validate_only = false ∧
    d.invalid = false ∧ d.extra_keys.val = [] ∧ d.settled = false ∧ d.effect = d.name

private theorem failed_extra_nil (rules : Slice policy.Rule) (keys : Slice name.Text)
    (hk : keys.val = []) (target : name.Name)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) :
    server.failed_extra rules keys target facts errors = .ok none := by
  cases keys with
  | mk l p =>
    simp at hk
    subst hk
    unfold server.failed_extra server.failed_extra_loop
    have h1 : server.failed_extra_loop.body rules target facts errors ⟨[]⟩ = .ok (.done none) := by
      rfl
    exact (Runs.done h1).iterate_eq (by simp [LoopBound.steps])

private theorem clone_text_id (t : name.Text) :
    name.Text.Insts.CoreCloneClone.clone t = .ok t := by
  cases t with
  | mk l p =>
    have h : ∀ xs : List Std.U8, alloc.vec.cloneElements core.clone.CloneU8 xs = .ok xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [alloc.vec.cloneElements]
        show (do let y ← Result.ok x; let ys ← alloc.vec.cloneElements core.clone.CloneU8 xs; Result.ok (y :: ys)) = .ok (x :: xs)
        rw [ih]; rfl
    unfold name.Text.Insts.CoreCloneClone.clone alloc.vec.CloneVec.clone
    dsimp only
    split
    · rename_i ys hys; rw [h l] at hys; cases hys; rfl
    · rename_i e he; rw [h l] at he; cases he
    · rename_i he; rw [h l] at he; cases he

private theorem clone_name_id (n : name.Name) :
    name.Name.Insts.CoreCloneClone.clone n = .ok n := by
  cases n with
  | mk segs =>
    cases segs with
    | mk l p =>
      have h : ∀ xs : List name.Text, alloc.vec.cloneElements name.Text.Insts.CoreCloneClone xs = .ok xs := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp [alloc.vec.cloneElements, name.Text.Insts.CoreCloneClone, clone_text_id, ih]
      unfold name.Name.Insts.CoreCloneClone.clone alloc.vec.CloneVec.clone
      dsimp only
      split
      · rename_i ys hys; rw [h l] at hys; cases hys; rfl
      · rename_i e he; rw [h l] at he; cases he
      · rename_i he; rw [h l] at he; cases he

theorem total (d : server.Read) (o : server.Observation) (simple : SimpleRead d) :
    ∃ answer, server.Read.finish d o = .ok answer ∧ Meaning d o answer := by
  rcases simple with ⟨hkind, hallow, hval, hinv, hextra, hsettled, heffect⟩
  have addresses : o.name.segments.val = d.name.segments.val ↔ o.name = d.name := by
    rw [← nameEqualityTrue, nameEquality]
    simp
  unfold server.Read.finish
  simp only [revision_eq, target_eq, bind_ok, fault]
  by_cases same : o.revision = d.revision
  case neg =>
    exact ⟨.Err (unavailable _), by simp [same], .inl ⟨by simp [Coherent, same], rfl⟩⟩
  by_cases site : o.name.segments.val = d.name.segments.val
  case neg =>
    exact ⟨.Err (unavailable _), by simp [same, site], .inl ⟨by simp [Coherent, ← addresses, site], rfl⟩⟩
  have coherent : Coherent d o := ⟨same, addresses.mp site⟩
  cases row : o.row with
  | Absent | NonMember =>
    have no : ¬ MayRelease d o := by simp [MayRelease, row]
    obtain ⟨v0, eq0, _, _⟩ := Decision.decision d.rules d.key d.name
      ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩ d.errors
    have hfx : policy.Facts.unknown = .ok ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩ := rfl
    have hfe := failed_extra_nil d.rules d.extra_keys hextra d.name
      ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩ d.errors
    cases showMissing : d.disclose_missing with
    | false =>
      refine ⟨.Err d.denial, ?_, .inr ⟨coherent, no, .inr ⟨.inr showMissing, rfl⟩⟩⟩
      cases v0 <;> simp [same, site, hfx, eq0, hfe, hkind, hsettled,
        policy.Decision.Insts.CoreCmpPartialEqDecision.eq,
        server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq,
        server.ReadKind.read_discriminant]
    | true =>
      refine ⟨.Err (absent d.denial.domain), ?_,
        .inr ⟨coherent, no, .inl ⟨by simp [row], showMissing, rfl⟩⟩⟩
      cases v0 <;> simp [same, site, hfx, eq0, hfe, hkind, hsettled,
        policy.Decision.Insts.CoreCmpPartialEqDecision.eq,
        server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq,
        server.ReadKind.read_discriminant,
        server.Status.not_found, absent, statusError]
  | Member f =>
    obtain ⟨v, eq, allow, deny⟩ := Decision.decision d.rules d.key d.name f d.errors
    have hfe := failed_extra_nil d.rules d.extra_keys hextra d.name f d.errors
    cases v with
    | Allow =>
      refine ⟨.Ok ⟨⟨[.Read d.name], by simp; decide⟩, ⟨[], by decide⟩⟩, ?_,
        ⟨⟨coherent, f, row, allow.mp rfl⟩, rfl, rfl⟩⟩
      simp [same, site, eq, hfe, hkind, hval, hinv, hsettled, heffect,
        core.cmp.PartialEq.ne.trait_default,
        policy.Decision.Insts.CoreCmpPartialEqDecision.eq,
        server.finish_allow, server.Outcome.one, clone_name_id]
      rfl
    | Deny =>
      have no : ¬ MayRelease d o := by simp [MayRelease, row, deny.mp rfl]
      refine ⟨.Err d.denial, ?_, .inr ⟨coherent, no, .inr ⟨.inl ⟨f, row⟩, rfl⟩⟩⟩
      simp [same, site, eq, hfe, hsettled,
        core.cmp.PartialEq.ne.trait_default,
        policy.Decision.Insts.CoreCmpPartialEqDecision.eq,
        policy.Decision.read_discriminant]

theorem exact_result (d : server.Read) (o : server.Observation) (simple : SimpleRead d) (reply : Reply) :
    server.Read.finish d o = .ok reply ↔ Meaning d o reply := by
  obtain ⟨actual, eq, spec⟩ := total d o simple
  rw [eq, Result.ok.injEq]
  constructor
  · rintro rfl; exact spec
  · intro h
    cases actual <;> cases reply <;> simp only [Meaning, Released, Refusal, MayRelease] at *
    · rename_i a b
      cases a; cases b
      grind [Slice.val_inj]
    all_goals grind

end Handler
end AuthzProof
