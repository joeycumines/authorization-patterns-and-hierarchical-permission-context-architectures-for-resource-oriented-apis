import Authz.Descriptor
import Authz.Domain
import Authz.SnapshotOrder
import Authz.Timestamp

/-! Closed-input kernel-reduction probes. Every `example` is a kernel `decide`
proof, which shows the definition reduces in the kernel itself, never merely in
the compiled VM (that would be `#guard`). Outcomes and the stuck primitives are
recorded in `formal/spikes/lean-reducibility-and-sort-spike.md`. -/

namespace Authz

example : FieldGuards.splitPath "a.b" = ["a", "b"] := by decide

example : FieldGuards.splitPath "a.`b.c`.d" = ["a", "b.c", "d"] := by decide

-- UTF-16 order puts the supplementary-plane code point before the BMP one,
-- the reverse of UTF-8 code-point order.
example : utf16Units (String.ofList [Char.ofNat 0x10000]) <
    utf16Units (String.ofList [Char.ofNat 0xE000]) := by decide

-- Snapshot-clock timestamp parsing (§3.8) reduces in the kernel with the
-- structural parser: millisecond truncation of the fraction, the epoch guard,
-- and the zone offset.
example : Timestamp.parse "2024-01-01T00:00:00.999999999Z".toList
    = Timestamp.parse "2024-01-01T00:00:00.999Z".toList := by decide

example : Timestamp.parse "1970-01-01T00:00:00Z".toList = some 0 := by decide

example : Timestamp.parse "1970-01-01T00:00:00.001Z".toList = some 1 := by decide

example : Timestamp.parse "1969-12-31T23:59:59Z".toList = none := by decide

example : Timestamp.parse "1969-12-31T23:00:00-01:00".toList = some 0 := by decide

example : Timestamp.parse "2024-02-30T00:00:00Z".toList = none := by decide

-- Snapshot-token decoding reduces in the kernel: the accepted v1 form and the
-- forged-token negatives.
example : decodeSnapshotToken "v1:auth:1:5" = some ⟨"auth", 1, 5⟩ := by decide

example : decodeSnapshotToken "v1:auth:9007199254740991:9007199254740991"
    = some ⟨"auth", 9007199254740991, 9007199254740991⟩ := by decide

example : decodeSnapshotToken "v1:auth:0:5" = none := by decide

example : decodeSnapshotToken "v1:auth:9007199254740992:5" = none := by decide

example : decodeSnapshotToken "v1::1:5" = none := by decide

example : decodeSnapshotToken "v1:au thor:1:5" = none := by decide

example : decodeSnapshotToken "v1:auth:1:5:extra" = none := by decide

example : decodeSnapshotToken "v2:auth:1:5" = none := by decide

-- Mint/decode round-trip through the v1 codec, closed by kernel decide.
example : decodeSnapshotToken (⟨"auth", 1, 5⟩ : Revision).token = some ⟨"auth", 1, 5⟩ := by decide

example : decodeSnapshotToken (⟨"authority", 42, 0⟩ : Revision).token
    = some ⟨"authority", 42, 0⟩ := by decide

example : decodeSnapshotToken (⟨"auth", 9007199254740991, 9007199254740991⟩ : Revision).token
    = some ⟨"auth", 9007199254740991, 9007199254740991⟩ := by decide

end Authz
