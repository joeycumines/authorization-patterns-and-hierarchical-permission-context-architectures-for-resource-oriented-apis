module
public import AuthzProof.Field
public import AuthzProof.Expansion
public import Aeneas.Bounded.Capacity
import all Aeneas.Bounded.Capacity

/-!
Allocation obligations on the pinned target. Size and alignment are
physical inputs to the correspondence argument: `proof/inputs.py` checks
the LLBC layouts, not a guess based on the number of Lean constructors.
These lemmas establish capacity arithmetic, not available RAM.
-/
@[expose] public section
open Aeneas.Bounded authz
open Aeneas.Bounded.Capacity
namespace AuthzProof.Storage

/- On arm64 Darwin `MACH_VM_MAX_ADDRESS_RAW` is an exclusive upper bound
   for the user map. Addresses below it need not be mapped. The proof only
   needs that a nonempty slice of nonzero-sized elements occupies a
   contiguous interval in that map. It does not use total free memory or
   impose a smaller policy limit on the host. `gmake extract` checks the SDK. -/
abbrev userEnd : Nat := 0x00007FFFFE000000

def Addressable (bytes n : Nat) : Prop :=
  0 < bytes ∧ ∃ start, start + n * bytes ≤ userEnd

theorem Addressable.count {bytes n} (h : Addressable bytes n) : n ≤ userEnd := by
  obtain ⟨positive, start, fits⟩ := h
  have := Nat.mul_le_mul_left n positive
  omega

theorem Addressable.legal {bytes n} (h : Addressable bytes n) : LengthFits bytes n := by
  obtain ⟨positive, start, fits⟩ := h
  exact LengthFits.of_byte_bound positive (by unfold userEnd isizeMax at *; omega)

theorem Addressable.prefix {bytes n m} (h : Addressable bytes n) (le : m ≤ n) :
    Addressable bytes m := by
  obtain ⟨positive, start, fits⟩ := h
  exact ⟨positive, start, Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right bytes le) _) fits⟩

/-- `n` and `m` are lengths of real input intervals. They may overlap;
    counting both in full still leaves room for RawVec's doubling step.
    The result may have a different layout from either input (e.g. grant
    to rule). The bound is on layout arithmetic, not allocator success. -/
theorem two_intervals {a b n m bytes}
    (left : Addressable a n) (right : Addressable b m) (layout : bytes ≤ 1024) :
    UniformAmortizedBound bytes (n + m) := by
  have high : UniformAmortizedBound bytes (userEnd + userEnd) :=
    ⟨by decide, Nat.le_trans (Nat.mul_le_mul_left _ layout) (by decide)⟩
  exact high.mono (Nat.add_le_add left.count right.count)

theorem one_element : Addressable 1 1 := ⟨by decide, 0, by decide⟩

theorem push_backed {bytes cap : Nat} {v : Slice α} (x : α) (layout : bytes ≤ 1024)
    (state : VecState bytes v.val.length cap) (backing : Addressable bytes cap) :
    ∃ next out, AmortizedReserve bytes v.val.length cap 1 next ∧
      alloc.vec.Vec.push v x = .ok out ∧ out.val = v.val ++ [x] ∧
      VecState bytes out.val.length next := by
  obtain ⟨next, grows⟩ := amortized_reserve_of_uniform_bound state
    (two_intervals (backing.prefix state.1) one_element layout)
  obtain ⟨out, eq, contents, after⟩ := vec_push v x state grows
  exact ⟨next, out, grows, eq, contents, after⟩

theorem extend_backed {bytes cap : Nat} (v s : Slice α) (inst : core.clone.Clone α)
    (layout : bytes ≤ 1024) (state : VecState bytes v.val.length cap)
    (dst : Addressable bytes cap) (src : Addressable bytes s.val.length)
    (clone : ∀ x ∈ s.val, inst.clone x = .ok x) :
    ∃ next out, AmortizedReserve bytes v.val.length cap s.val.length next ∧
      alloc.vec.Vec.extend_from_slice inst v s = .ok out ∧ out.val = v.val ++ s.val ∧
      VecState bytes out.val.length next := by
  obtain ⟨next, grows⟩ := amortized_reserve_of_uniform_bound state
    (two_intervals (dst.prefix state.1) src layout)
  obtain ⟨out, eq, contents, after⟩ := vec_extend_from_slice_identity v s inst state grows clone
  exact ⟨next, out, grows, eq, contents, after⟩

def supplied (c : server.Caller) : Slice policy.Grant :=
  match c.grants with
  | .Replace grants | .Supplement grants => grants

theorem resolver_capacity (p : policy.document.Policy) (caller : server.Caller)
    (stored : Addressable 168 p.bindings.val.length)
    (provided : Addressable 136 (supplied caller).val.length) :
    UniformAmortizedBound 112 (p.bindings.val.length + (supplied caller).val.length) :=
  two_intervals stored provided (by decide)

-- A common envelope for vectors indexed by an ingress byte position.
-- 16 MiB bounds a descriptor frame and also dominates an application frame.
theorem frame_growth {bytes n : Nat} (layout : bytes ≤ 1024) (count : n ≤ 16777216) :
    UniformAmortizedBound bytes n := by
  have high : UniformAmortizedBound bytes 16777216 := by
    refine ⟨by decide, ?_⟩
    exact Nat.le_trans (Nat.mul_le_mul_left _ layout) (by decide)
  exact high.mono count

theorem push {bytes cap : Nat} {v : Slice α} (x : α) (layout : bytes ≤ 1024)
    (state : VecState bytes v.val.length cap) (space : v.val.length < 16777216) :
    ∃ next out, AmortizedReserve bytes v.val.length cap 1 next ∧
      alloc.vec.Vec.push v x = .ok out ∧ out.val = v.val ++ [x] ∧
      VecState bytes out.val.length next := by
  obtain ⟨next, grows⟩ := amortized_reserve_of_uniform_bound state
    (frame_growth layout (show v.val.length + 1 ≤ 16777216 from space))
  obtain ⟨out, eq, contents, after⟩ := vec_push v x state grows
  exact ⟨next, out, grows, eq, contents, after⟩

/-- A valid Rust byte slice is already bounded in bytes, even outside
    descriptor and request parsing (e.g. `Name::from_bytes`). -/
theorem byte_copy (xs : Slice Std.U8) (live : xs.val.length ≤ isizeMax) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 xs = .ok xs ∧
      VecState 1 xs.val.length xs.val.length := by
  have layout : LengthFits 1 xs.val.length := ⟨xs.bound, by simpa using live⟩
  obtain ⟨out, result, contents, _, state, _, exactSize⟩ :=
    slice_to_vec (s := xs) (inst := core.clone.CloneU8) layout
      (alloc.vec.ClonesTo.self_iff.mpr (by intros; rfl))
  rw [Slice.val_inj contents] at result
  rw [contents, exactSize (by decide)] at state
  exact ⟨result, state⟩

private theorem body_size {xs t n body} (p : Field.Payload xs t (.Ok (n, .Bytes body))) :
    body.val.length ≤ n := by
  cases p with
  | bytes _ _ content =>
    rw [content, List.length_take]
    omega

theorem field_copy {input : Slice Std.U8} {width : Std.Usize} {number : Std.U32}
    {body : Slice Std.U8} (bounded : input.val.length ≤ 16777216)
    (read : wire.field input = .ok (.Ok (width, ⟨number, .Bytes body⟩))) :
    body.val.length ≤ width.val ∧ width.val ≤ input.val.length ∧
      VecState 1 body.val.length body.val.length := by
  have valid := (Field.exact_result ..).mp read
  have consumed := valid.consumption.2
  have size : body.val.length ≤ width.val := by
    cases valid with
    | success _ _ payload len _ =>
      have := body_size payload
      omega
  have live : body.val.length ≤ isizeMax :=
    Nat.le_trans (show body.val.length ≤ 16777216 by omega) (by decide)
  exact ⟨size, consumed, (byte_copy body live).2⟩

/-- At the start of a nonempty field the parser has read at most one
    occurrence per byte. Neither the next field nor a new group marker
    can overflow when grown from *any* current legal vector state. -/
theorem field_capacity {offset length fields groups}
    (bounded : length ≤ 16777216) (unread : offset < length)
    (counts : fields ≤ offset ∧ groups ≤ fields) :
    UniformAmortizedBound 32 (fields + 1) ∧ UniformAmortizedBound 4 (groups + 1) :=
  ⟨frame_growth (by decide) (by omega), frame_growth (by decide) (by omega)⟩

theorem key_count {selected ks names}
    (h : Expansion.Ordered selected ks names) : names.length ≤ ks.length := by
  induction h <;> simp_all <;> omega

theorem expanded_key_capacity {p sites g cred catalog origin r}
    (bounded : catalog.length ≤ 16777216)
    (issued : Expansion.Expanded p sites g cred catalog origin r) :
    UniformAmortizedBound 24 r.keys.val.length :=
  frame_growth (by decide) (Nat.le_trans (key_count issued.2.1) bounded)

end AuthzProof.Storage
