module
public import AuthzProof.ServerHelpers

/-! Universal exact laws for the generated `Read.finish` lifecycle. The
    specification values below only use logical predicates and the
    independently proved helper values; every proof reduces the actual
    generated `Read.finish` definition. The `finish_total` theorem assumes
    `ReadRoom d`, the capacity premise ensuring `with_permission` text joins
    fit; linking every server-produced `Read` value to `ReadRoom` is a
    separate obligation. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ReadFinish
open AuthzProof
open AuthzProof.ServerHelpers

def Coherent (d : server.Read) (o : server.Observation) : Prop :=
  o.revision = d.revision ∧ o.name.segments.val = d.name.segments.val

def RoomFor (resource key : name.Text) : Prop :=
  (resource.val = [] →
    permPrefix.val.length + key.val.length + deniedSuffix.val.length <
      UScalarTy.Usize.size) ∧
  (resource.val ≠ [] →
    permPrefix.val.length + key.val.length + resourceSep.bytes.val.length +
      resource.val.length + resourceTail.val.length < UScalarTy.Usize.size)

def ReadRoom (d : server.Read) : Prop :=
  ∀ key ∈ d.extra_keys.val, RoomFor d.denial.resource key

def emptyFacts : policy.Facts :=
  ⟨alloc.vec.Vec.new (name.Text × Bool), alloc.vec.Vec.new (Std.Usize × policy.Fault)⟩

def oneOutcome (effect : server.Effect) : server.Outcome :=
  ⟨vecOne effect, vecZero⟩

def finishAllowResult (d : server.Read) : core.result.Result server.Outcome server.Status :=
  if d.invalid then .Err (invalidArgument d.denial.domain)
  else if d.validate_only then .Ok (oneOutcome .NoChange)
  else .Ok (oneOutcome (effectForKind d.kind d.effect))

def finishAbsentResult (d : server.Read) : core.result.Result server.Outcome server.Status :=
  if d.invalid then .Err (invalidArgument d.denial.domain)
  else if d.validate_only then .Ok (oneOutcome .NoChange)
  else .Ok (oneOutcome (absentEffect d.kind d.effect))

def memberResult (d : server.Read) (decision : policy.Decision)
    (extra : Option name.Text) (withStatus : name.Text → server.Status) :
    core.result.Result server.Outcome server.Status :=
  let primary := d.settled || match decision with | .Allow => true | .Deny => false
  if primary then
    match extra with
    | none => finishAllowResult d
    | some key => .Err (withStatus key)
  else .Err d.denial

def absentResult (d : server.Read) (decision : policy.Decision)
    (extra : Option name.Text) (withStatus : name.Text → server.Status) :
    core.result.Result server.Outcome server.Status :=
  let primary := d.settled || match decision with | .Allow => true | .Deny => false
  let noExtra := match extra with | none => true | some _ => false
  let allOk := primary && noExtra
  let extraErr := match extra with
    | none => .Err d.denial
    | some key => .Err (withStatus key)
  match d.kind with
  | .Write =>
    if d.allow_missing then (if allOk then finishAbsentResult d else extraErr)
    else (if d.disclose_missing then .Err (notFound d.denial.domain) else extraErr)
  | .Delete =>
    if d.allow_missing then
      (if allOk || d.disclose_missing then finishAbsentResult d else extraErr)
    else (if d.disclose_missing then .Err (notFound d.denial.domain) else extraErr)
  | _ =>
    if d.disclose_missing then .Err (notFound d.denial.domain) else extraErr

private theorem textNe_exact (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (! decide (a = b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  simp only [textEquality a b, bind_ok]
  cases decide (a = b) <;> rfl

private theorem nameNe_exact (a b : name.Name) :
    core.cmp.PartialEq.ne.trait_default name.Name.Insts.CoreCmpPartialEqName a b =
      .ok (! decide (a.segments.val = b.segments.val)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  simp only [nameEquality a b, bind_ok]
  cases decide (a.segments.val = b.segments.val) <;> rfl

theorem status_clone_id (s : server.Status) :
    server.Status.Insts.CoreCloneClone.clone s = .ok s := by
  unfold server.Status.Insts.CoreCloneClone.clone
  cases s with
  | mk code msg domain perm reason resource =>
    cases code <;>
      simp [server.Code.Insts.CoreCloneClone.clone, textClone, bind_ok]

theorem refuse_exists_of_room (d : server.Read) (key : name.Text)
    (h : RoomFor d.denial.resource key) :
    ∃ st, server.Read.refuse d key = .ok st := by
  unfold server.Read.refuse
  cases d.opaque
  · by_cases hempty : d.denial.resource.val = []
    · simp only [Bool.false_eq_true, ite_false]
      rw [with_permission_empty_exact d.denial key hempty (h.1 hempty)]
      exact ⟨_, rfl⟩
    · simp only [Bool.false_eq_true, ite_false]
      rw [with_permission_nonempty_exact d.denial key hempty (h.2 hempty)]
      exact ⟨_, rfl⟩
  · exact ⟨d.denial, by simp [status_clone_id]⟩

theorem finish_incoherent (d : server.Read) (o : server.Observation)
    (h : ¬ Coherent d o) :
    server.Read.finish d o =
      .ok (.Err (AuthzProof.Handler.unavailable d.denial.domain)) := by
  have hrev : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      o.revision d.revision = .ok (! decide (o.revision = d.revision)) := textNe_exact _ _
  have hname : core.cmp.PartialEq.ne.trait_default name.Name.Insts.CoreCmpPartialEqName
      o.name d.name = .ok (! decide (o.name.segments.val = d.name.segments.val)) := nameNe_exact _ _
  unfold server.Read.finish
  simp only [hrev, hname, bind_ok]
  by_cases hr : o.revision = d.revision
  · have hn : o.name.segments.val ≠ d.name.segments.val := by
      intro hseg; exact h ⟨hr, hseg⟩
    simp [hr, hn, AuthzProof.Handler.fault]
  · simp [hr, AuthzProof.Handler.fault]

theorem finish_member (d : server.Read) (o : server.Observation)
    (facts : policy.Facts) (decision : policy.Decision) (extra : Option name.Text)
    (withStatus : name.Text → server.Status)
    (hcoherent : Coherent d o) (hrow : o.row = .Member facts)
    (hdec : policy.decide (alloc.vec.Vec.deref d.rules) d.key d.name facts d.errors = .ok decision)
    (hextra : server.failed_extra (alloc.vec.Vec.deref d.rules) (alloc.vec.Vec.deref d.extra_keys)
      d.name facts d.errors = .ok extra)
    (hwith : ∀ key, extra = some key →
      server.Read.refuse d key = .ok (withStatus key)) :
    server.Read.finish d o = .ok (memberResult d decision extra withStatus) := by
  have hrev : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      o.revision d.revision = .ok false := by
    rw [textNe_exact, hcoherent.1]; simp
  have hname : core.cmp.PartialEq.ne.trait_default name.Name.Insts.CoreCmpPartialEqName
      o.name d.name = .ok false := by
    rw [nameNe_exact, hcoherent.2]; simp
  unfold server.Read.finish
  simp only [hrev, hname, Bool.false_eq_true, ite_false, bind_ok, hrow]
  cases hsettled : d.settled
  · simp only [Bool.false_eq_true, ite_false, hdec, hextra, bind_ok]
    cases decision with
    | Deny =>
      have heq : policy.Decision.Insts.CoreCmpPartialEqDecision.eq policy.Decision.Deny
          policy.Decision.Allow = .ok false := rfl
      simp [memberResult, hsettled, heq, bind_ok]
    | Allow =>
      have heq : policy.Decision.Insts.CoreCmpPartialEqDecision.eq policy.Decision.Allow
          policy.Decision.Allow = .ok true := rfl
      cases extra with
      | none =>
        simp [memberResult, hsettled, heq, bind_ok,
          finishAllowResult, finish_allow_exact, oneOutcome]
      | some key =>
        have hw := hwith key rfl
        simp [memberResult, hsettled, heq, hw, bind_ok]
  · simp only [ite_true, hextra, bind_ok]
    cases extra with
    | none =>
      simp [memberResult, hsettled, finishAllowResult, finish_allow_exact, oneOutcome]
    | some key =>
      have hw := hwith key rfl
      simp [memberResult, hsettled, hw, bind_ok]

theorem finish_absentlike (d : server.Read) (o : server.Observation)
    (decision : policy.Decision) (extra : Option name.Text)
    (withStatus : name.Text → server.Status)
    (hcoherent : Coherent d o)
    (hrow : o.row = .Absent ∨ o.row = .NonMember)
    (hdec : policy.decide (alloc.vec.Vec.deref d.rules) d.key d.name
      emptyFacts d.errors = .ok decision)
    (hextra : server.failed_extra (alloc.vec.Vec.deref d.rules)
      (alloc.vec.Vec.deref d.extra_keys) d.name
      emptyFacts d.errors = .ok extra)
    (hwith : ∀ key, extra = some key →
      server.Read.refuse d key = .ok (withStatus key)) :
    server.Read.finish d o = .ok (absentResult d decision extra withStatus) := by
  have hrev : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
      o.revision d.revision = .ok false := by
    rw [textNe_exact, hcoherent.1]; simp
  have hname : core.cmp.PartialEq.ne.trait_default name.Name.Insts.CoreCmpPartialEqName
      o.name d.name = .ok false := by
    rw [nameNe_exact, hcoherent.2]; simp
  have hunknown : policy.Facts.unknown = .ok emptyFacts := rfl
  unfold server.Read.finish
  simp only [hrev, hname, Bool.false_eq_true, ite_false, bind_ok, hunknown]
  rcases hrow with hrow | hrow <;>
    simp only [hrow] <;>
    cases hsettled : d.settled <;>
    simp only [hdec, hextra, bind_ok] <;>
    cases decision <;> cases extra with
    | none =>
      cases hkind : d.kind <;>
      cases hallow : d.allow_missing <;>
      cases hdisclose : d.disclose_missing <;>
      cases hinvalid : d.invalid <;>
      cases hvalidate : d.validate_only <;>
        simp [hsettled, hkind, hallow, hdisclose, hinvalid, hvalidate, absentResult,
          read_kind_eq_write_exact, read_kind_eq_delete_exact,
          decision_eq_allow_exact, core.option.Option.is_none, not_found_exact,
          finishAbsentResult, finish_absent_allow_exact, oneOutcome, bind_ok]
    | some key =>
      have hw := hwith key rfl
      cases hkind : d.kind <;>
      cases hallow : d.allow_missing <;>
      cases hdisclose : d.disclose_missing <;>
      cases hinvalid : d.invalid <;>
      cases hvalidate : d.validate_only <;>
        simp [hsettled, hkind, hallow, hdisclose, hinvalid, hvalidate, absentResult,
          read_kind_eq_write_exact, read_kind_eq_delete_exact,
          decision_eq_allow_exact, core.option.Option.is_none, not_found_exact,
          finishAbsentResult, finish_absent_allow_exact, oneOutcome, bind_ok, hw]

theorem with_permission_exists_of_room (denial : server.Status) (key : name.Text)
    (h : RoomFor denial.resource key) :
    ∃ st, server.Status.with_permission denial key = .ok st := by
  by_cases hempty : denial.resource.val = []
  · exact ⟨_, with_permission_empty_exact denial key hempty (h.1 hempty)⟩
  · exact ⟨_, with_permission_nonempty_exact denial key hempty (h.2 hempty)⟩

theorem finish_total (d : server.Read) (o : server.Observation)
    (hroom : ReadRoom d) :
    ∃ answer, server.Read.finish d o = .ok answer := by
  by_cases hc : Coherent d o
  · cases hrow : o.row with
    | Absent =>
      obtain ⟨decision, hdec, _, _⟩ :=
        AuthzProof.Decision.decision (alloc.vec.Vec.deref d.rules)
          d.key d.name emptyFacts d.errors
      obtain ⟨opt, hopt, _, hfirst⟩ :=
        failed_extra_exact (alloc.vec.Vec.deref d.rules) (alloc.vec.Vec.deref d.extra_keys)
          d.name emptyFacts d.errors
      cases opt with
      | none =>
        exact ⟨_, finish_absentlike d o decision none (fun _ => d.denial) hc (Or.inl hrow)
          hdec hopt (by intro key hk; cases hk)⟩
      | some key =>
        have hfirstKey := hfirst key rfl
        have hroomKey := hroom key hfirstKey.mem
        obtain ⟨st, hst⟩ := refuse_exists_of_room d key hroomKey
        refine ⟨_, finish_absentlike d o decision (some key) (fun _ => st) hc (Or.inl hrow)
          hdec hopt ?_⟩
        intro k hk
        injection hk with hk
        subst hk
        exact hst
    | NonMember =>
      obtain ⟨decision, hdec, _, _⟩ :=
        AuthzProof.Decision.decision (alloc.vec.Vec.deref d.rules)
          d.key d.name emptyFacts d.errors
      obtain ⟨opt, hopt, _, hfirst⟩ :=
        failed_extra_exact (alloc.vec.Vec.deref d.rules) (alloc.vec.Vec.deref d.extra_keys)
          d.name emptyFacts d.errors
      cases opt with
      | none =>
        exact ⟨_, finish_absentlike d o decision none (fun _ => d.denial) hc (Or.inr hrow)
          hdec hopt (by intro key hk; cases hk)⟩
      | some key =>
        have hfirstKey := hfirst key rfl
        have hroomKey := hroom key hfirstKey.mem
        obtain ⟨st, hst⟩ := refuse_exists_of_room d key hroomKey
        refine ⟨_, finish_absentlike d o decision (some key) (fun _ => st) hc (Or.inr hrow)
          hdec hopt ?_⟩
        intro k hk
        injection hk with hk
        subst hk
        exact hst
    | Member facts =>
      obtain ⟨decision, hdec, _, _⟩ :=
        AuthzProof.Decision.decision (alloc.vec.Vec.deref d.rules)
          d.key d.name facts d.errors
      obtain ⟨opt, hopt, _, hfirst⟩ :=
        failed_extra_exact (alloc.vec.Vec.deref d.rules) (alloc.vec.Vec.deref d.extra_keys)
          d.name facts d.errors
      cases opt with
      | none =>
        exact ⟨_, finish_member d o facts decision none (fun _ => d.denial) hc hrow
          hdec hopt (by intro key hk; cases hk)⟩
      | some key =>
        have hfirstKey := hfirst key rfl
        have hroomKey := hroom key hfirstKey.mem
        obtain ⟨st, hst⟩ := refuse_exists_of_room d key hroomKey
        refine ⟨_, finish_member d o facts decision (some key) (fun _ => st) hc hrow
          hdec hopt ?_⟩
        intro k hk
        injection hk with hk
        subst hk
        exact hst
  · exact ⟨_, finish_incoherent d o hc⟩

end AuthzProof.ReadFinish
