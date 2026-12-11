import Authz.Descriptor
import Authz.Domain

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

end Authz
