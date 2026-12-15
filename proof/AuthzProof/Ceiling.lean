module
public import AuthzProof.Lookup
public import AuthzProof.Utf8
public import Aeneas.Bounded.Capacity
import all Aeneas.Bounded.Capacity

/-!
Ceiling entries use the §3.2 resource-type grammar independently of the
local catalog. The DNS predicate and its correctness theorem come from §4.2.

For the pinned Rust source (`739adecd444342128b4ef32cbbd8352856cb1651`),
`Vec::deref` borrows the initialized elements (`alloc/src/vec/mod.rs:4091`).
Shared slice iteration (`core/src/slice/iter.rs:23` and `iter/macros.rs:157`)
visits those elements once, in order. `split_at` checks `mid ≤ len` before
forming the sub-borrows (`core/src/slice/mod.rs:1983,2184`); `noun_split`
proves this at its use site. The seven-byte Rust literal has static backing.
The noun index is used only for a nonempty slice, and `equalBytes` accounts
for the indices and checked additions in comparison with the literal.

`spelling_runs` tracks a legal `Vec<u8>` capacity through each push; see
`alloc/src/vec/mod.rs:965–1012` and `alloc/src/raw_vec/mod.rs:524–554`.
`prefix_capacity` also covers the exact copy in `Text::parse` (see `Utf8`).
The live-element model assumes valid Rust borrows for correspondence and
successful allocation when the prefix vector grows or its bytes are copied.
-/
@[expose] public section
open Aeneas.Bounded authz
open Aeneas.Bounded.alloc.vec (Vec)
open Aeneas.Bounded.core.slice.iter
open Aeneas.Bounded.Capacity
namespace AuthzProof.Ceiling

def AsciiUpper (b : Std.U8) : Prop := 65 ≤ b.val ∧ b.val ≤ 90

def AsciiAlnum (b : Std.U8) : Prop :=
  AsciiUpper b ∨ (97 ≤ b.val ∧ b.val ≤ 122) ∨ (48 ≤ b.val ∧ b.val ≤ 57)

/-- The ASCII resource noun grammar `[A-Z][a-zA-Z0-9]*`. -/
def Title : List Std.U8 → Prop
  | [] => False
  | b :: rest => AsciiUpper b ∧ ∀ x ∈ rest, AsciiAlnum x

private theorem u8_le (a b : Std.U8) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

private theorem alnum_scan (bytes : List Std.U8) :
    ∃ b, descriptor.geometry.type_noun_loop ⟨bytes⟩ = .ok b ∧
      (b = true ↔ ∀ x ∈ bytes, AsciiAlnum x) := by
  apply Scan.all descriptor.geometry.type_noun_loop.body AsciiAlnum rfl _ bytes
  intro x rest
  simp only [descriptor.geometry.type_noun_loop.body, IteratorSliceIter.next_cons, bind_ok,
    u8_le, Bool.false_eq_true, ite_false, ite_true]
  repeat' (first | (simp_all [AsciiAlnum, AsciiUpper] <;> omega) | split)

theorem type_noun (bytes : Slice Std.U8) :
    ∃ b, descriptor.geometry.type_noun bytes = .ok b ∧ (b = true ↔ Title bytes.val) := by
  obtain ⟨xs, fits⟩ := bytes
  cases xs with
  | nil => exact ⟨false, rfl, by simp [Title]⟩
  | cons first rest =>
    let input : Slice Std.U8 := ⟨first :: rest, fits⟩
    have head : Slice.index_usize input ⟨0, by decide⟩ = .ok first :=
      Slice.index_usize_of_lt input _ (by simp [input])
    obtain ⟨b, scan, spec⟩ := alnum_scan (first :: rest)
    change ∃ b, descriptor.geometry.type_noun input = .ok b ∧ (b = true ↔ Title input.val)
    have run : descriptor.geometry.type_noun input =
        if 65 ≤ first.val ∧ first.val ≤ 90 then .ok b else .ok false := by
      simp only [descriptor.geometry.type_noun, core.slice.Slice.is_empty, bind_ok,
        List.isEmpty_cons, Bool.false_eq_true, ite_false, head, u8_le, ite_true,
        into_iter_eq_ok, show input.val = first :: rest from rfl, scan]
      by_cases lo : 65 ≤ first.val <;> by_cases hi : first.val ≤ 90 <;> simp [lo, hi]
    by_cases good : AsciiUpper first
    · refine ⟨b, run.trans (ite_eq_left good), ?_⟩
      have alnum : AsciiAlnum first := .inl good
      simpa [Title, input, good, alnum] using spec
    · exact ⟨false, run.trans (ite_eq_right good), by simp [Title, input, good]⟩

abbrev serviceLiteral : Slice Std.U8 :=
  (Str.ofBytes [115, 101, 114, 118, 105, 99, 101]).bytes

/-- The reserved lowercase `service` or an ordinary resource noun. -/
def Noun (bytes : List Std.U8) : Prop := bytes = serviceLiteral.val ∨ Title bytes

def ServiceLaw (dns : name.Text → Prop) : Prop :=
  ∀ s, ∃ b, descriptor.geometry.service_name s = .ok b ∧ (b = true ↔ dns s)

/-- Full spelling of an exact ceiling entry. The separator occurs exactly
once: both the service prefix and the noun exclude a slash. -/
def Spelling (dns : name.Text → Prop) (value : name.Text) : Prop :=
  ∃ service : name.Text, ∃ noun : List Std.U8,
    value.val = service.val ++ Slash :: noun ∧ Slash ∉ service.val ∧ dns service ∧ Noun noun

private theorem noun_no_slash {bytes} (good : Noun bytes) : Slash ∉ bytes := by
  rcases good with equal | title
  · rw [equal]
    decide
  · cases bytes with
    | nil => exact List.not_mem_nil
    | cons b rest =>
      obtain ⟨upper, tail⟩ := title
      intro member
      rcases List.mem_cons.mp member with rfl | member
      · simp [AsciiUpper, Slash] at upper
      · have alnum := tail Slash member
        simp [AsciiAlnum, AsciiUpper, Slash] at alnum

theorem spelling_one_slash {dns value} (good : Spelling dns value) :
    value.val.count Slash = 1 := by
  obtain ⟨service, noun, eq, noSlash, _, goodNoun⟩ := good
  simp [eq, List.count_eq_zero.mpr noSlash, List.count_eq_zero.mpr (noun_no_slash goodNoun)]

/-- The byte-vector copy at the separator and every permitted prefix push
fit the pinned target's `usize` and `isize` layout limits. -/
theorem prefix_capacity {len : Nat} (bound : len ≤ 253) :
    LengthFits 1 len ∧ len + 1 < UScalarTy.Usize.size ∧
      (len < 253 → UniformAmortizedBound 1 (len + 1)) := by
  have limit : 254 < UScalarTy.Usize.size := by decide
  refine ⟨⟨Nat.lt_trans (by omega : len < 254) limit, ?_⟩,
    Nat.lt_of_le_of_lt (by omega : len + 1 ≤ 254) limit, ?_⟩
  · simp only [Nat.mul_one]
    exact Nat.le_trans bound (by decide)
  · intro room
    have maxPrefix : UniformAmortizedBound 1 253 := by unfold UniformAmortizedBound; decide
    exact maxPrefix.mono room

-- A push grows only at full capacity, where `current = len < 253`.
-- The `u8` minimum is 8 and the other candidates are `2 * current` and `len + 1`.
theorem push_capacity {len current : Nat} (bound : len < 253)
    (live : len ≤ current) (full : current < len + 1) :
    max 8 (max (2 * current) (len + 1)) ≤ 504 := by
  simp only [Nat.max_le]
  omega

-- The mathematical spelling still possible after consuming `acc`. `head`
-- contains just the bytes between the accumulator and the first slash.
private def From (dns : name.Text → Prop) (acc rest : List Std.U8) : Prop :=
  ∃ head noun, rest = head ++ Slash :: noun ∧ Slash ∉ head ∧
    ∃ service, service.val = acc ++ head ∧ dns service ∧ Noun noun

private theorem from_slash (dns : name.Text → Prop) (acc : name.Text) (rest : List Std.U8) :
    From dns acc.val (Slash :: rest) ↔ dns acc ∧ Noun rest := by
  constructor
  · rintro ⟨head, noun, eq, noSlash, service, contents, good, title⟩
    cases head with
    | nil =>
      have suffix : rest = noun := (List.cons.inj eq).2
      have same : service = acc := Slice.val_inj (by simpa using contents)
      exact ⟨same ▸ good, suffix.symm ▸ title⟩
    | cons b head => exact (noSlash ((List.cons.inj eq).1 ▸ List.mem_cons_self)).elim
  · rintro ⟨good, title⟩
    exact ⟨[], rest, rfl, List.not_mem_nil, acc, by simp, good, title⟩

private theorem from_non_slash (dns : name.Text → Prop) (acc rest : List Std.U8)
    {b : Std.U8} (different : b ≠ Slash) :
    From dns acc (b :: rest) ↔ From dns (acc ++ [b]) rest := by
  constructor
  · rintro ⟨head, noun, eq, noSlash, service, contents, good, title⟩
    cases head with
    | nil => exact (different (List.cons.inj eq).1).elim
    | cons x head =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      exact ⟨head, noun, tail, fun h => noSlash (List.mem_cons_of_mem _ h), service,
        by simpa [List.append_assoc] using contents, good, title⟩
  · rintro ⟨head, noun, eq, noSlash, service, contents, good, title⟩
    exact ⟨b :: head, noun, congrArg (List.cons b) eq,
      by simpa [Ne.symm different] using noSlash, service,
      by simpa [List.append_assoc] using contents, good, title⟩

private theorem from_start (dns : name.Text → Prop) (value : name.Text) :
    From dns [] value.val ↔ Spelling dns value := by
  constructor
  · rintro ⟨head, noun, eq, noSlash, service, contents, good, title⟩
    simp only [List.nil_append] at contents
    exact ⟨service, noun, by rwa [contents], contents.symm ▸ noSlash, good, title⟩
  · rintro ⟨service, noun, eq, noSlash, good, title⟩
    exact ⟨service.val, noun, eq, noSlash, service, rfl, good, title⟩

private abbrev body (value : name.Text) (state : Iter Std.U8 × Vec Std.U8) :=
  descriptor.geometry.ceiling_type_loop.body value state.1 state.2

-- At the slash, `acc.len + 1` is inside the original slice. Splitting
-- there returns precisely the unvisited bytes; the literal borrows seven
-- static bytes, and the remaining scans need no allocation.
private theorem noun_split (value acc : name.Text) (rest : List Std.U8)
    (fits : acc.val.length ≤ 253) (whole : value.val = acc.val ++ Slash :: rest) :
    ∃ cut : Std.Usize, ∃ front noun, acc.len + (⟨1, by decide⟩ : Std.Usize) = Result.ok cut ∧
      core.slice.Slice.split_at value cut = .ok (front, noun) ∧ noun.val = rest := by
  let cut : Std.Usize := ⟨acc.val.length + 1, (prefix_capacity fits).2.1⟩
  have inside : cut.val ≤ value.val.length := by simp [cut, whole]
  obtain ⟨front, noun, splitAt, joined, size⟩ := split_at_spec value cut inside
  refine ⟨cut, front, noun, UScalar.add_of_lt _ _ (prefix_capacity fits).2.1, splitAt, ?_⟩
  calc
    noun.val = value.val.drop cut.val := by rw [← joined, List.drop_left' size]
    _ = rest := by
      change value.val.drop (acc.val.length + 1) = rest
      rw [whole, ← List.drop_drop, List.drop_left]
      rfl

private theorem slash_step (dns : name.Text → Prop) (law : ServiceLaw dns)
    (valid : ∀ s, dns s → Utf8Valid s.val) (value acc : name.Text) (rest : List Std.U8)
    (fits : acc.val.length ≤ 253) (whole : value.val = acc.val ++ Slash :: rest) :
    ∃ b, body value (⟨Slash :: rest⟩, acc) = .ok (.done b) ∧
      (b = true ↔ dns acc ∧ Noun rest) := by
  simp only [body, descriptor.geometry.ceiling_type_loop.body, IteratorSliceIter.next_cons,
    bind_ok, show (⟨47, by decide⟩ : Std.U8) = Slash from rfl, eq_self, ite_true]
  rcases Utf8.parse_total acc with ⟨_, parse⟩ | ⟨invalid, parse⟩
  · obtain ⟨accepted, service, spec⟩ := law acc
    simp only [show Vec.deref acc = acc from rfl, parse, bind_ok, service]
    cases accepted with
    | false => exact ⟨false, rfl, by simp [← spec]⟩
    | true =>
      obtain ⟨cut, front, noun, add, splitAt, contents⟩ := noun_split value acc rest fits whole
      simp only [ite_true, textAsBytes, bind_ok, add, splitAt]
      change ∃ b, ((do
        let isService ← name.equal noun serviceLiteral
        if isService then .ok (.done true)
        else do
          let isTitle ← descriptor.geometry.type_noun noun
          .ok (.done isTitle)) : Result (ControlFlow (Iter Std.U8 × Vec Std.U8) Bool)) =
        .ok (.done b) ∧ (b = true ↔ dns acc ∧ Noun rest)
      rw [equalBytes, contents]
      by_cases literal : rest = serviceLiteral.val
      · exact ⟨true, by simp [literal], by simp [spec.mp rfl, Noun, literal]⟩
      · obtain ⟨b, run, meaning⟩ := type_noun noun
        exact ⟨b, by simp [literal, run], by simpa [Noun, literal, spec.mp rfl, contents] using meaning⟩
  · have bad : ¬ dns acc := fun h => invalid (valid acc h)
    exact ⟨false, by simp [parse], by simp [bad]⟩

private theorem spelling_runs (dns : name.Text → Prop) (law : ServiceLaw dns)
    (bound : ∀ s, dns s → s.val.length ≤ 253) (valid : ∀ s, dns s → Utf8Valid s.val)
    (value : name.Text) (rest : List Std.U8) (acc : Vec Std.U8)
    (fits : acc.val.length ≤ 253) (whole : value.val = acc.val ++ rest)
    {capacity : Nat} (state : VecState 1 acc.val.length capacity) :
    ∃ n b, n ≤ rest.length + 1 ∧ n + acc.val.length ≤ 254 ∧
      Runs (body value) (⟨rest⟩, acc) n (.ok b) ∧ (b = true ↔ From dns acc.val rest) := by
  induction rest generalizing acc capacity with
  | nil =>
    exact ⟨1, false, by simp, by omega, .done rfl, by simp [From]⟩
  | cons byte rest ih =>
    by_cases slash : byte = Slash
    · subst byte
      obtain ⟨b, stop, outcome⟩ := slash_step dns law valid value acc rest fits whole
      exact ⟨1, b, by simp, by omega, .done stop, outcome.trans (from_slash dns acc rest).symm⟩
    have nextMeaning := from_non_slash dns acc.val rest slash
    have slashLiteral : (⟨47, by decide⟩ : Std.U8) = Slash := rfl
    by_cases full : acc.val.length = 253
    · have cap : Vec.len acc = (⟨253, by decide⟩ : Std.Usize) := UScalar.val_inj full
      have stop : body value (⟨byte :: rest⟩, acc) = .ok (.done false) := by
        simp [body, descriptor.geometry.ceiling_type_loop.body, slashLiteral, slash, cap]
      have tooLong : ¬ From dns (acc.val ++ [byte]) rest := by
        rintro ⟨head, noun, _, _, service, contents, good, _⟩
        have size := bound service good
        simp [contents, full] at size
        omega
      exact ⟨1, false, by simp, by omega, .done stop, by simp [nextMeaning, tooLong]⟩
    · have room : acc.val.length < 253 := by omega
      have cap : Vec.len acc ≠ (⟨253, by decide⟩ : Std.Usize) := fun h =>
        full (congrArg UScalar.val h)
      obtain ⟨_, reserve⟩ := amortized_reserve_of_uniform_bound state ((prefix_capacity fits).2.2 room)
      obtain ⟨next, push, contents, nextState⟩ := vec_push acc byte state reserve
      have step : body value (⟨byte :: rest⟩, acc) = .ok (.cont (⟨rest⟩, next)) := by
        simp [body, descriptor.geometry.ceiling_type_loop.body, slashLiteral, slash, cap, push]
      have nextLen : next.val.length = acc.val.length + 1 := by simp [contents]
      have same : value.val = next.val ++ rest := by simpa [contents, List.append_assoc] using whole
      obtain ⟨n, b, budget, limit, run, spec⟩ := ih next (by omega) same nextState
      rw [contents] at spec
      exact ⟨n + 1, b, Nat.succ_le_succ budget, by omega, .cont step run, spec.trans nextMeaning.symm⟩

/-- The generated checker is total on all modeled bytes, including forged
UTF-8. It accepts exactly the local-or-foreign spellings in §3.2. -/
theorem ceiling_type (dns : name.Text → Prop) (law : ServiceLaw dns)
    (bound : ∀ s, dns s → s.val.length ≤ 253) (valid : ∀ s, dns s → Utf8Valid s.val)
    (value : name.Text) :
    ∃ b, descriptor.geometry.ceiling_type value = .ok b ∧ (b = true ↔ Spelling dns value) := by
  obtain ⟨_, state, _, _⟩ := vec_new Std.U8 1
  obtain ⟨_, b, budget, _, run, meaning⟩ :=
    spelling_runs dns law bound valid value value.val (Vec.new Std.U8) (by decide) rfl state
  refine ⟨b, ?_, meaning.trans (from_start dns value)⟩
  exact run.iterate_eq budget

def ValidResource (dns : name.Text → Prop) : policy.ResourceType → Prop
  | .Any => True
  | .Exact value => Spelling dns value

/-- All exact entries must be well formed. Wildcards are represented by
`ResourceType.Any`, and no class or catalog lookup is needed. -/
def Valid (dns : name.Text → Prop) (c : policy.Ceiling) : Prop :=
  match c with
  | .Unrestricted => True
  | .Restricted limits => ∀ limit ∈ limits.val, ValidResource dns limit.resource

private theorem validate_runs (dns : name.Text → Prop) (law : ServiceLaw dns)
    (bound : ∀ s, dns s → s.val.length ≤ 253) (valid : ∀ s, dns s → Utf8Valid s.val)
    (limits : List policy.Limit) :
    ∃ n r, n ≤ limits.length + 1 ∧
      Runs policy.expand.Ceiling.validate_loop.body ⟨limits⟩ n (.ok r) ∧
      (match r with
       | .Ok _ => ∀ limit ∈ limits, ValidResource dns limit.resource
       | .Err error => error = .InvalidResourceType ∧
           ¬ (∀ limit ∈ limits, ValidResource dns limit.resource)) := by
  induction limits with
  | nil => exact ⟨1, .Ok (), by simp, .done rfl, by simp⟩
  | cons limit rest ih =>
    have step :
        (ValidResource dns limit.resource ∧
          policy.expand.Ceiling.validate_loop.body ⟨limit :: rest⟩ = .ok (.cont ⟨rest⟩)) ∨
        (¬ ValidResource dns limit.resource ∧
          policy.expand.Ceiling.validate_loop.body ⟨limit :: rest⟩ =
            .ok (.done (.Err .InvalidResourceType))) := by
      cases res : limit.resource with
      | Any => exact .inl ⟨trivial, by simp [policy.expand.Ceiling.validate_loop.body, res]⟩
      | Exact text =>
        obtain ⟨b, run, meaning⟩ := ceiling_type dns law bound valid text
        simp only [policy.expand.Ceiling.validate_loop.body, IteratorSliceIter.next_cons, bind_ok,
          res, run, ValidResource, ← meaning]
        cases b <;> simp
    rcases step with ⟨good, more⟩ | ⟨bad, stop⟩
    · obtain ⟨n, r, budget, run, meaning⟩ := ih
      refine ⟨n + 1, r, Nat.succ_le_succ budget, .cont more run, ?_⟩
      cases r <;> simpa [good] using meaning
    · exact ⟨1, .Err .InvalidResourceType, by simp, .done stop, by simp [bad]⟩

/-- Validation always returns a Rust result: exact success on syntactically
valid ceilings, and the typed `InvalidResourceType` refusal otherwise. -/
theorem validate (dns : name.Text → Prop) (law : ServiceLaw dns)
    (bound : ∀ s, dns s → s.val.length ≤ 253) (valid : ∀ s, dns s → Utf8Valid s.val)
    (c : policy.Ceiling) :
    ∃ r, policy.expand.Ceiling.validate c = .ok r ∧
      (r = .Ok () ↔ Valid dns c) ∧ (r = .Err .InvalidResourceType ↔ ¬ Valid dns c) := by
  cases c with
  | Unrestricted => exact ⟨.Ok (), rfl, by simp [Valid]⟩
  | Restricted limits =>
    obtain ⟨_, r, budget, run, meaning⟩ := validate_runs dns law bound valid limits.val
    have exec : policy.expand.Ceiling.validate (.Restricted limits) = .ok r :=
      run.iterate_eq budget
    refine ⟨r, exec, ?_⟩
    cases r with
    | Ok value =>
      cases value
      change Valid dns (.Restricted limits) at meaning
      simp [meaning]
    | Err error =>
      obtain ⟨rfl, invalid⟩ := meaning
      change ¬ Valid dns (.Restricted limits) at invalid
      simp [invalid]

private abbrev u8 (n : Nat) (fits : n < UScalarTy.U8.size := by decide) : Std.U8 := ⟨n, fits⟩

private abbrev text (bytes : List Std.U8)
    (fits : bytes.length < UScalarTy.Usize.size := by decide) : name.Text := ⟨bytes, fits⟩

private abbrev exactRead (name : name.Text) : policy.Limit := ⟨.Exact name, .Read⟩

private abbrev restricted (entries : List policy.Limit)
    (fits : entries.length < UScalarTy.Usize.size := by decide) : policy.Ceiling :=
  .Restricted ⟨entries, fits⟩

private abbrev foreignWidget : name.Text :=
  -- other.example/Widget7
  (Str.ofBytes [111, 116, 104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101, 47,
    87, 105, 100, 103, 101, 116, 55]).bytes

private abbrev foreignRoot : name.Text :=
  -- other.example/service
  (Str.ofBytes [111, 116, 104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101, 47,
    115, 101, 114, 118, 105, 99, 101]).bytes

private theorem foreign_reduce :
    policy.expand.Ceiling.validate
      (restricted [exactRead foreignWidget, exactRead foreignRoot, ⟨.Any, .Update⟩]) =
      .ok (.Ok ()) := rfl

-- `a/A` also works without a declaration. Both components are one byte.
private theorem shortest_exact_reduce :
    policy.expand.Ceiling.validate (restricted [exactRead (text [u8 97, Slash, u8 65])]) =
      .ok (.Ok ()) := rfl

private theorem empty_reduce :
    (policy.expand.Ceiling.validate .Unrestricted,
      policy.expand.Ceiling.validate (restricted [])) = (.ok (.Ok ()), .ok (.Ok ())) := rfl

private theorem lexical_refusals_reduce :
    ( descriptor.geometry.ceiling_type (text [u8 65])                  -- A
    , descriptor.geometry.ceiling_type (text [u8 97, Slash])          -- a/
    , descriptor.geometry.ceiling_type (text [u8 97, Slash, u8 97])   -- a/a
    , descriptor.geometry.ceiling_type (text [u8 65, Slash, u8 65])   -- A/A
    , descriptor.geometry.ceiling_type (text [u8 97, Slash, u8 65, Slash, u8 65]) ) =
      (.ok false, .ok false, .ok false, .ok false, .ok false) := rfl   -- a/A/A

private theorem malformed_prefix_reduce :
    policy.expand.Ceiling.validate
      (restricted [exactRead foreignWidget, exactRead (text [u8 255, Slash, u8 65])]) =
      .ok (.Err .InvalidResourceType) := rfl

private theorem malformed_noun_reduce :
    policy.expand.Ceiling.validate (restricted [exactRead (text [u8 97, Slash, u8 65, u8 128])]) =
      .ok (.Err .InvalidResourceType) := rfl

private theorem exact_star_reduce :
    policy.expand.Ceiling.validate (restricted [exactRead (text [u8 42])]) =
      .ok (.Err .InvalidResourceType) := rfl

-- Three 63-byte labels and a final label of length 61 or 62, with
-- three dots. Only the total-length limit distinguishes these services.
private abbrev atLength (last : Nat) : List Std.U8 :=
  let label := List.replicate 63 (u8 97) ++ [u8 46]
  label ++ label ++ label ++ List.replicate last (u8 97) ++ [Slash, u8 65]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem at_limit_reduce :
    policy.expand.Ceiling.validate (restricted [exactRead (text (atLength 61))]) =
      .ok (.Ok ()) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem over_limit_reduce :
    policy.expand.Ceiling.validate (restricted [exactRead (text (atLength 62))]) =
      .ok (.Err .InvalidResourceType) := rfl

#print axioms descriptor.geometry.type_noun
#print axioms descriptor.geometry.ceiling_type
#print axioms policy.expand.Ceiling.validate
#print axioms type_noun
#print axioms spelling_one_slash
#print axioms prefix_capacity
#print axioms push_capacity
#print axioms ceiling_type
#print axioms validate
#print axioms foreign_reduce
#print axioms shortest_exact_reduce
#print axioms empty_reduce
#print axioms lexical_refusals_reduce
#print axioms malformed_prefix_reduce
#print axioms malformed_noun_reduce
#print axioms exact_star_reduce
#print axioms at_limit_reduce
#print axioms over_limit_reduce

end AuthzProof.Ceiling
