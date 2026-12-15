module
public import Generated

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
  ⟨⟨[(Str.ofBytes [116, 101, 97, 109, 115]).bytes, (Str.ofBytes [66]).bytes], by decide⟩⟩

@[expose] def sibling : name.Name :=
  ⟨⟨[(Str.ofBytes [116, 101, 97, 109, 115]).bytes, (Str.ofBytes [66, 50]).bytes], by decide⟩⟩

theorem parse_team :
    name.Name.parse (Str.ofBytes [116, 101, 97, 109, 115, 47, 66]).bytes =
      .ok (.Ok team) := rfl

theorem parse_invalid :
    name.Name.parse (Str.ofBytes [116, 47, 46, 46]).bytes =
      .ok (.Err .InvalidSegment) := rfl

theorem parse_surrogate :
    name.Name.parse ⟨[⟨237, by decide⟩, ⟨160, by decide⟩, ⟨128, by decide⟩], by decide⟩ =
      .ok (.Err .InvalidUtf8) := rfl

theorem sibling_not_covered : name.Name.covers team sibling = .ok false := rfl

theorem negative_fraction :
    freshness.Timestamp.millis ⟨⟨-1, by decide⟩, ⟨999999999, by decide⟩⟩ =
      .ok ⟨-1, by decide⟩ := rfl

@[expose] def key : name.Text :=
  (Str.ofBytes [116, 101, 97, 109, 115, 46, 103, 101, 116]).bytes

@[expose] def permit : policy.Rule :=
  ⟨team, ⟨[key], by decide⟩, .Permit, none, false, false, false, ⟨0, by decide⟩⟩

@[expose] def forbid : policy.Rule :=
  ⟨team, ⟨[key], by decide⟩, .Forbid, none, true, false, false, ⟨1, by decide⟩⟩

@[expose] def unknown : policy.Facts := ⟨⟨[], by decide⟩, ⟨[], by decide⟩⟩

@[expose] def observed : policy.Facts :=
  ⟨⟨[], by decide⟩, ⟨[(⟨1, by decide⟩, .Failed)], by decide⟩⟩

theorem permit_alone :
    policy.decide ⟨[permit], by decide⟩ key team unknown .FailClosed = .ok .Allow := rfl

theorem missing_evaluation :
    policy.decide ⟨[permit, forbid], by decide⟩ key team unknown .SkipErrors = .ok .Deny := rfl

theorem reported_failure :
    policy.decide ⟨[permit, forbid], by decide⟩ key team observed .SkipErrors = .ok .Allow := rfl

theorem fail_closed :
    policy.decide ⟨[permit, forbid], by decide⟩ key team observed .FailClosed = .ok .Deny := rfl

end AuthzProof.Reduction
