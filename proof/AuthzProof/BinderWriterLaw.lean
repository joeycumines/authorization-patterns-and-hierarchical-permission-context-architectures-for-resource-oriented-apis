module
public import AuthzProof.BinderRequirements
public import AuthzProof.GuardList
public import AuthzProof.BinderWriterInput

/-! The handoff between declaration checks and writer checks in the binder.
    The writer judgment describes selections, guard checks, and reporting,
    starting from checks already collected in declaration order. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Binder

abbrev WriterOutput :=
  Bool × alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × alloc.vec.Vec request.WriteSelection

abbrev WriterJudgment := ChecksAndItems → WriterOutput → Prop

def WriterGuards (d : descriptor.Method) : Nat :=
  d.writer.elim 0 fun w => (SchemaRules.AllGuards w.shape.messages.val).length

/-- The same positional checks are consumed by the binder before and after
    the writer pass. Writer processing does not assign item addresses or IDs. -/
structure CheckState (cap opMax itemMax : Nat) (state : ChecksAndItems) : Prop where
  count : state.2.val.length ≤ cap
  opCount : state.1.val.length ≤ opMax
  itemCount : ∀ item ∈ state.2.val, item.checks.val.length ≤ itemMax
  operation : ∀ c ∈ state.1.val, Enforcement.CheckInput c
  items : ∀ item ∈ state.2.val, ∀ c ∈ item.checks.val, Enforcement.CheckInput c
  unnamed : ∀ item ∈ state.2.val, item.address = none
  noIDs : ∀ item ∈ state.2.val, item.chosen_id.bytes.val = []

structure BeforeWriter (d : descriptor.Method) (cap : Nat) (state : ChecksAndItems) : Prop where
  checks : CheckState cap d.requirements.val.length (2 * d.requirements.val.length) state
  unmarked : ∀ item ∈ state.2.val, item.invalid = false

structure AfterWriter (d : descriptor.Method) (cap : Nat) (out : WriterOutput) : Prop where
  checks : CheckState cap (d.requirements.val.length + 2 * WriterGuards d)
    (2 * d.requirements.val.length + 4 * WriterGuards d) (out.2.1, out.2.2.1)
  writes : out.2.2.2.val.length ≤ max 1 cap

structure WriterRoom (d : descriptor.Method) (cap : Nat) : Prop where
  slots : cap + 2 < UScalarTy.Usize.size
  checks : 2 * d.requirements.val.length + 4 * WriterGuards d + 2 < UScalarTy.Usize.size

/-- `judgment` is the independent writer contract. `apply` proves its
    soundness, completeness, and termination at the actual binder call.
    `bounds` exports the invariants consumed by reservation and validation. -/
structure WriterLaw (m : request.Message) (d : descriptor.Method) (aliases : alias.Aliases)
    (cap : Nat) (judgment : WriterJudgment) : Prop where
  apply : ∀ shared state, HoistedMaskOf m d shared → WriterRoom d cap → BeforeWriter d cap state →
    Gives Eq (request.apply_writer m d shared state.1 state.2 (alloc.vec.Vec.new _) aliases)
      (judgment state)
  bounds : ∀ state out, BeforeWriter d cap state → judgment state out → AfterWriter d cap out

end AuthzProof.Binder
