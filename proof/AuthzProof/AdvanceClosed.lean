module
import AuthzProof.Advance

open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement

private def root : name.Name := ⟨pb%"", Vec.new _⟩
private def alerts : Vec policy.Alert := ⟨[⟨pb%"widgets.get", root, .PrivateRule⟩], by decide⟩
private def authority : server.Authority :=
  ⟨Vec.new _, alerts, pb%"alice", pb%"alice", .Unrestricted, pb%"", pb%"r1"⟩
private def initial : Pending := Initial authority pb%"widgets.example" .Write .FailClosed
private def denied : server.Status :=
  ⟨.Single (.Denied pb%"" pb%"widgets.get" pb%""), initial.domain, Vec.new _⟩
private def invalid : server.Status :=
  ⟨.Single .InvalidArgument, initial.domain, Vec.new _⟩
private def zero : Std.Usize := ⟨0, by decide⟩
private def one : Std.Usize := ⟨1, by decide⟩
private def demand : server.Obligation := .Read ⟨root, Vec.new _, Vec.new _⟩
private def row : Task :=
  { TaskFor demand denied with
    needs := ⟨[⟨pb%"widgets.get", denied, some zero, server.verdict.MATCHED, zero, false, true, .Known⟩], by decide⟩ }
private def denial_at (order : Std.Usize) : server.verdict.Verdict := ⟨false, true, false, false, some ⟨server.verdict.MATCHED, order, denied⟩⟩
private def policyTask := TaskFor (.HandlerPolicy pb%"owner") denied
private def waiting : Pending :=
  { initial with
    tasks := ⟨[row, policyTask], by decide⟩
    effects := ⟨[.Write root], by decide⟩
    statuses := ⟨[some denied], by decide⟩
    verdicts := ⟨[denial_at zero], by decide⟩
    invalid := true
    «partial» := true
    all_failed := pb%"None of the requests succeeded." }

-- The earlier declared check still runs; at equal order the task is skipped.
-- In both cases a pending policy check withholds the validation error.
example :
    Pending.advance {waiting with verdicts := ⟨[denial_at one], by decide⟩} =
      .ok (.Ok (.Pending {waiting with verdicts := ⟨[denial_at one], by decide⟩})) := rfl

example :
    Pending.advance waiting = .ok (.Ok (.Pending {waiting with cursor := one})) := rfl

-- A known atomic refusal takes effect at the outer boundary, before the next demand.
example :
    Pending.advance {waiting with refuse_after := some one, batch_denial := some denied} =
      .ok (.Err {denied with alerts := alerts}) := rfl

-- Exhaustion with no items is not an all-failed batch.
example :
    Pending.advance {initial with «partial» := true} =
      .ok (.Ok (.Ready ⟨Vec.new _, Vec.new _, alerts, none, Vec.new _⟩)) := rfl

private def dryPlan : request.Plan :=
  ⟨Vec.new _, Vec.new _, pb%"", Vec.new _, none, none, none, false, none, true, false, true, false⟩
private def mixed : Pending :=
  { initial with
    plan := some dryPlan
    effects := ⟨[.Write root, .Delete root], by decide⟩
    statuses := ⟨[none, some invalid], by decide⟩
    verdicts := ⟨[NoVerdict, NoVerdict], by decide⟩
    «partial» := true
    all_failed := pb%"None of the requests succeeded." }

-- Dry run replaces the surviving write; the failed original slot stays at 1.
example :
    Pending.advance mixed = .ok (.Ok (.Ready
      ⟨⟨[.NoChange], by decide⟩, ⟨[(one, invalid)], by decide⟩, alerts, some dryPlan, Vec.new _⟩)) := rfl

example :
    Pending.advance {mixed with plan := none} = .ok (.Ok (.Ready
      ⟨⟨[.Write root], by decide⟩, ⟨[(one, invalid)], by decide⟩, alerts, none, Vec.new _⟩)) := rfl

-- With all slots failed, report ABORTED and preserve both original indices.
example :
    Pending.advance {mixed with statuses := ⟨[some denied, some invalid], by decide⟩, invalid := true} =
      .ok (.Err ⟨.AllFailed pb%"None of the requests succeeded." ⟨[⟨zero, initial.domain, .Denied pb%"" pb%"widgets.get" pb%""⟩,
        ⟨one, initial.domain, .InvalidArgument⟩], by decide⟩, initial.domain, alerts⟩) := rfl

end AuthzProof.Enforcement
