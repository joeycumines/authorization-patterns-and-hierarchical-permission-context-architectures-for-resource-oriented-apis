module
public import AuthzProof.Literals

/-!
Closed checks of Rust entry points. The right-hand sides are values, not
calls to a second parser or decision procedure. A Rust refusal is distinct
from either kind of failure of the translation.
-/
public section
open Aeneas.Bounded authz
namespace AuthzProof.Reduction

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

@[expose] def team : name.Name :=
  ⟨pb%"teams/B",⟨[pb%"teams",pb%"B"], by decide⟩⟩

@[expose] def sibling : name.Name :=
  ⟨pb%"teams/B2",⟨[pb%"teams",pb%"B2"], by decide⟩⟩

theorem parse_team :
    name.Name.parse pb%"teams/B" =
      .ok (.Ok team) := rfl

theorem parse_invalid :
    name.Name.parse pb%"t/.." =
      .ok (.Err .InvalidSegment) := rfl

theorem parse_surrogate :
    name.Name.from_bytes ⟨[⟨237, by decide⟩, ⟨160, by decide⟩, ⟨128, by decide⟩], by decide⟩ =
      .ok (.Err .InvalidUtf8) := rfl

theorem sibling_not_covered : name.Name.covers team sibling = .ok false := rfl

theorem negative_fraction :
    freshness.Timestamp.as_millis ⟨⟨-1, by decide⟩, ⟨999999999, by decide⟩⟩ =
      .ok ⟨-1, by decide⟩ := rfl

@[expose] def key : Str := pb%"teams.get"

@[expose] def permit : policy.Rule :=
  ⟨team, ⟨[key], by decide⟩, .Permit, none, false, false, ⟨[],by decide⟩, ⟨0, by decide⟩⟩

@[expose] def forbid : policy.Rule :=
  ⟨team, ⟨[key], by decide⟩, .Forbid, none, true, false, ⟨[],by decide⟩, ⟨1, by decide⟩⟩

@[expose] def unknown : policy.Facts := ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩

@[expose] def observed : policy.Facts :=
  ⟨⟨[], by decide⟩, ⟨[(⟨pb%"alice/1",pb%"r1",team,forbid⟩, .Failed)], by decide⟩⟩

theorem permit_alone :
    policy.decide ⟨[permit], by decide⟩ key team unknown .FailClosed pb%"alice/1" pb%"r1" = .ok .Allow := rfl

theorem missing_evaluation :
    policy.decide ⟨[permit, forbid], by decide⟩ key team unknown .SkipErrors pb%"alice/1" pb%"r1" = .ok .Deny := rfl

theorem reported_failure :
    policy.decide ⟨[permit, forbid], by decide⟩ key team observed .SkipErrors pb%"alice/1" pb%"r1" = .ok .Allow := rfl

theorem stale_failure :
    policy.decide ⟨[permit, forbid], by decide⟩ key team observed .SkipErrors pb%"alice/1" pb%"r2" = .ok .Deny := rfl

theorem fail_closed :
    policy.decide ⟨[permit, forbid], by decide⟩ key team observed .FailClosed pb%"alice/1" pb%"r1" = .ok .Deny := rfl

end AuthzProof.Reduction
