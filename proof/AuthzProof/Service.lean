module
public import AuthzProof.Prefix
public import AuthzProof.Scan

/-! Local service-name selection (§4.2 rule 1), over the frozen descriptor
translation. Resource extraction, imported methods and roster validation are
separate obligations of registration. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.Service

abbrev dot : Std.U8 := ⟨46, by decide⟩
abbrev hyphen : Std.U8 := ⟨45, by decide⟩

abbrev AsciiAlnum (b : Std.U8) : Prop :=
  (97 ≤ b.val ∧ b.val ≤ 122) ∨ (48 ≤ b.val ∧ b.val ≤ 57)

structure LabelPrefix (bytes : List Std.U8) : Prop where
  short : bytes.length ≤ 63
  chars : ∀ b ∈ bytes, AsciiAlnum b ∨ b = hyphen
  head : ∀ b, bytes.head? = some b → AsciiAlnum b

/-- A nonempty, lowercase DNS label with hyphens confined to the interior. -/
def DnsLabel (bytes : List Std.U8) : Prop :=
  LabelPrefix bytes ∧ bytes ≠ [] ∧ bytes.getLast? ≠ some hyphen

def Labels (bytes : List Std.U8) : Prop :=
  ∀ label ∈ bytes.splitOn dot, DnsLabel label

/-- Dots separate DNS labels, and the 253-byte limit includes those dots. -/
def Dns (s : Str) : Prop :=
  s.bytes.val.length ≤ 253 ∧ Labels s.bytes.val

theorem Dns.bound {s : Str} (h : Dns s) : s.bytes.val.length ≤ 253 := h.1

private theorem LabelPrefix.empty : LabelPrefix [] :=
  ⟨by simp, by simp, by simp⟩

private theorem LabelPrefix.noDot {bytes : List Std.U8} (h : LabelPrefix bytes) : dot ∉ bytes := by
  intro mem
  rcases h.chars dot mem with a | eq
  · exact (by decide : ¬ AsciiAlnum dot) a
  · exact (by decide : dot ≠ hyphen) eq

private theorem LabelPrefix.takeLeft {seen rest : List Std.U8}
    (h : LabelPrefix (seen ++ rest)) : LabelPrefix seen := by
  have short := h.short
  simp only [List.length_append] at short
  refine ⟨by omega, fun b mem => h.chars b (List.mem_append_left _ mem), ?_⟩
  intro b first
  exact h.head b (by simp [first])

private theorem LabelPrefix.extend {seen : List Std.U8} (h : LabelPrefix seen) (x : Std.U8) :
    LabelPrefix (seen ++ [x]) ↔
      seen.length < 63 ∧ (AsciiAlnum x ∨ x = hyphen ∧ seen ≠ []) := by
  have notHyphen : ¬ AsciiAlnum hyphen := by decide
  constructor
  · intro next
    have short := next.short
    have hx := next.chars x (List.mem_append_right _ (by simp))
    simp only [List.length_append, List.length_singleton] at short
    refine ⟨by omega, hx.imp_right fun eq => ⟨eq, ?_⟩⟩
    intro empty
    subst seen
    exact notHyphen (eq ▸ next.head x rfl)
  · rintro ⟨short, xh⟩
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
    · intro b mem
      rcases List.mem_append.mp mem with old | newByte
      · exact h.chars b old
      · have : b = x := by simpa using newByte
        exact this ▸ xh.imp_right And.left
    · intro b first
      cases seen with
      | nil =>
        have : x = b := Option.some.inj first
        exact this ▸ xh.resolve_right (by simp)
      | cons _ _ => exact h.head b first

private theorem split_append_noDot (seen rest : List Std.U8) (h : dot ∉ seen) :
    (seen ++ rest).splitOn dot = (rest.splitOn dot).modifyHead (seen ++ ·) := by
  induction seen with
  | nil => cases e : rest.splitOn dot <;> simp [e]
  | cons b seen ih =>
    have h' : b ≠ dot ∧ dot ∉ seen := by simpa [eq_comm] using h
    rw [List.cons_append, List.splitOn_cons_eq_ite_modifyHead, ih h'.2]
    simp only [beq_eq_false_iff_ne.mpr h'.1, Bool.false_eq_true, ite_false]
    cases rest.splitOn dot <;> rfl

private theorem labels_takeLeft {seen rest : List Std.U8} (noDot : dot ∉ seen)
    (h : Labels (seen ++ rest)) : LabelPrefix seen := by
  obtain ⟨first, rest', eq⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil dot rest)
  have mem : seen ++ first ∈ (seen ++ rest).splitOn dot := by
    simp [split_append_noDot seen rest noDot, eq]
  exact (h _ mem).1.takeLeft

private theorem labels_dot {seen rest : List Std.U8} (h : LabelPrefix seen) :
    Labels (seen ++ dot :: rest) ↔ DnsLabel seen ∧ Labels rest := by
  simp [Labels, List.splitOn_append_cons_self_of_not_mem h.noDot]

private theorem labels_end {seen : List Std.U8} (h : LabelPrefix seen) :
    Labels seen ↔ DnsLabel seen := by
  simp [Labels, List.splitOn_eq_singleton h.noDot]

private abbrev zero : Std.I32 := ⟨0, by decide⟩
private abbrev one : Std.I32 := ⟨1, by decide⟩
private abbrev maxLabel : Std.I32 := ⟨63, by decide⟩

private def count (n : Nat) (h : n ≤ 64) : Std.I32 :=
  ⟨n, by
    change -(2147483648 : Int) ≤ (n : Int) ∧ (n : Int) < 2147483648
    omega⟩

private abbrev dnsBody :=
  fun (it, n, dash) => descriptor.geometry.service_name_loop.body it n dash

private theorem count_eq_zero {seen : List Std.U8} {h : seen.length ≤ 64} :
    count seen.length h = zero ↔ seen = [] := by
  rw [← List.length_eq_zero_iff]
  constructor
  · intro eq
    have eq' : (seen.length : Int) = 0 := congrArg IScalar.val eq
    omega
  · intro eq
    exact IScalar.val_inj (by simp [count, eq])

private theorem dns_empty_body {seen : List Std.U8} (h : LabelPrefix seen) :
    ∃ b, dnsBody (⟨[]⟩, count seen.length (Nat.le_succ_of_le h.short),
      decide (seen.getLast? = some hyphen)) = .ok (.done b) ∧
      (b = true ↔ DnsLabel seen) := by
  by_cases ended : seen = []
  · exact ⟨false, by simp [dnsBody, descriptor.geometry.service_name_loop.body,
      IteratorSliceIter.next_nil, bind_ok, count_eq_zero.mpr ended], by simp [DnsLabel, ended]⟩
  · have nz : count seen.length (Nat.le_succ_of_le h.short) ≠ zero :=
      fun eq => ended (count_eq_zero.mp eq)
    refine ⟨!decide (seen.getLast? = some hyphen), ?_, ?_⟩
    · simp [dnsBody, descriptor.geometry.service_name_loop.body, IteratorSliceIter.next_nil, bind_ok,
        bne_iff_ne.mpr nz]
    · simp [DnsLabel, h, ended]

private theorem dns_dot_body {seen : List Std.U8} (h : LabelPrefix seen) (xs : List Std.U8) :
    dnsBody (⟨dot :: xs⟩, count seen.length (Nat.le_succ_of_le h.short),
      decide (seen.getLast? = some hyphen)) =
      if seen ≠ [] ∧ seen.getLast? ≠ some hyphen then .ok (.cont (⟨xs⟩, zero, false))
      else .ok (.done false) := by
  have limit : ¬ maxLabel < zero := by decide
  simp only [dnsBody, descriptor.geometry.service_name_loop.body, IteratorSliceIter.next_cons,
    bind_ok, count_eq_zero, decide_eq_true_eq, ite_eq_right limit]
  by_cases empty : seen = [] <;> by_cases last : seen.getLast? = some hyphen <;>
    simp [empty, last]

private theorem u8_le (a b : Std.U8) : (a ≤ b) ↔ a.val ≤ b.val := Iff.rfl

private theorem dns_byte_body {seen : List Std.U8} (h : LabelPrefix seen) (x : Std.U8)
    (xs : List Std.U8) (notDot : x ≠ dot) :
    dnsBody (⟨x :: xs⟩, count seen.length (Nat.le_succ_of_le h.short),
      decide (seen.getLast? = some hyphen)) =
      if seen.length < 63 ∧ (AsciiAlnum x ∨ x = hyphen ∧ seen ≠ []) then
        .ok (.cont (⟨xs⟩, count (seen ++ [x]).length
          (by simpa using Nat.succ_le_succ h.short), decide (x = hyphen)))
      else .ok (.done false) := by
  let next := count (seen.length + 1) (Nat.succ_le_succ h.short)
  have inc : count seen.length (Nat.le_succ_of_le h.short) + one = Result.ok next :=
    IScalar.add_eq_ok_iff.mpr (by simp [next, count])
  have large : maxLabel < next ↔ ¬ seen.length < 63 := by
    change (63 : Int) < ((seen.length + 1 : Nat) : Int) ↔ ¬ seen.length < 63
    omega
  rcases x with ⟨n, hn⟩
  simp only [dnsBody, descriptor.geometry.service_name_loop.body, IteratorSliceIter.next_cons, bind_ok]
  split
  · rename_i _ _ eq
    exact (notDot eq).elim
  · rename_i _ _ eq
    have val : n = 45 := congrArg UScalar.val eq
    subst n
    have noAlnum : ¬ AsciiAlnum (⟨45, hn⟩ : Std.U8) :=
      show ¬ AsciiAlnum hyphen from by decide
    simp only [List.length_append, List.length_singleton, inc, bind_ok, large,
      bne_iff_ne, noAlnum, false_or,
      show (⟨45, hn⟩ : Std.U8) = hyphen from rfl, decide_true, true_and]
    by_cases empty : seen = [] <;> by_cases short : seen.length < 63 <;>
      simp [empty, short, next, count]
  · rename_i _ _ notHyphen
    have neq : (⟨n, hn⟩ : Std.U8) ≠ hyphen := by
      intro e
      exact notHyphen (by decide) e
    simp only [List.length_append, List.length_singleton, u8_le, inc, bind_ok, large, ite_not,
      neq, decide_false, false_and, or_false]
    by_cases a : 97 ≤ n <;> by_cases z : n ≤ 122 <;>
      by_cases zeroDigit : 48 ≤ n <;> by_cases nine : n ≤ 57 <;>
      simp [AsciiAlnum, a, z, zeroDigit, nine, next]

-- The already consumed part of the current label is represented by `seen`.
-- Each continuing step consumes one byte, so the end test fits as well.
private theorem dns_runs (xs : List Std.U8) (seen : List Std.U8) (h : LabelPrefix seen) :
    ∃ n b, n ≤ xs.length + 1 ∧
      Runs dnsBody
        (⟨xs⟩, count seen.length (Nat.le_succ_of_le h.short),
          decide (seen.getLast? = some hyphen)) n (.ok b) ∧
      (b = true ↔ Labels (seen ++ xs)) := by
  induction xs generalizing seen with
  | nil =>
    obtain ⟨b, exec, meaning⟩ := dns_empty_body h
    exact ⟨1, b, Nat.le_refl 1, .done exec, by simpa [labels_end h] using meaning⟩
  | cons x xs ih =>
    by_cases sep : x = dot
    · subst x
      have exec := dns_dot_body h xs
      by_cases complete : seen ≠ [] ∧ seen.getLast? ≠ some hyphen
      · obtain ⟨n, b, bound, run, spec⟩ := ih [] LabelPrefix.empty
        refine ⟨n + 1, b, Nat.succ_le_succ bound,
          .cont (by rw [ite_eq_left complete] at exec; exact exec) run, ?_⟩
        simpa [labels_dot h, DnsLabel, h, complete] using spec
      · exact ⟨1, false, by simp, .done (by simpa only [ite_eq_right complete] using exec),
          by simp [labels_dot h, DnsLabel, h, complete]⟩
    · have exec := dns_byte_body h x xs sep
      by_cases extend : seen.length < 63 ∧ (AsciiAlnum x ∨ x = hyphen ∧ seen ≠ [])
      · obtain ⟨n, b, bound, run, spec⟩ := ih (seen ++ [x]) ((h.extend x).mpr extend)
        exact ⟨n + 1, b, Nat.succ_le_succ bound,
          .cont (by simpa [ite_eq_left extend] using exec) run,
          by simpa [List.append_assoc] using spec⟩
      · refine ⟨1, false, by simp, .done (by simpa only [ite_eq_right extend] using exec), ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro labels
        have noDot : dot ∉ seen ++ [x] := by simp [h.noDot, Ne.symm sep]
        have next : LabelPrefix (seen ++ [x]) :=
          labels_takeLeft noDot (by simpa [List.append_assoc] using labels)
        exact extend ((h.extend x).mp next)

/-- Total and exact on all modeled texts, including arbitrary malformed bytes.
`Result.ok` excludes both primitive failure and generated loop exhaustion. -/
theorem dns (s : Str) :
    ∃ b, descriptor.geometry.service_name s = .ok b ∧ (b = true ↔ Dns s) := by
  unfold descriptor.geometry.service_name
  simp only [core.str.Str.len, core.str.Str.as_bytes_eq_ok, bind_ok]
  by_cases size : s.bytes.val.length ≤ 253
  · rw [ite_eq_right (show ¬ (⟨253, by decide⟩ : Std.Usize) < s.bytes.len from by
      change ¬ 253 < s.bytes.len.val; simpa using size)]
    rw [into_iter_eq_ok, bind_ok]
    obtain ⟨_, b, bound, run, spec⟩ := dns_runs s.bytes.val [] LabelPrefix.empty
    exact ⟨b, run.iterate_eq bound, by simpa [Dns, size] using spec⟩
  · rw [ite_eq_left (show (⟨253, by decide⟩ : Std.Usize) < s.bytes.len from by
      change 253 < s.bytes.len.val; simpa using Nat.lt_of_not_ge size)]
    exact ⟨false, rfl, by simp [Dns, size]⟩

private theorem text_ne (a b : Str) :
    core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString a b =
      .ok (decide (a ≠ b)) := by
  change (alloc.string.String.eq a b >>= _) = _
  rw [textEquality]
  by_cases eq : a = b <;> simp [eq]

/-- A common prefix exists only for a nonempty roster of resources, and
it is the same text on every resource, byte for byte. -/
def Shared (resources : List descriptor.Resource) (service : Str) : Prop :=
  resources ≠ [] ∧ ∀ r ∈ resources, r.service = service

private abbrev prefixBody :=
  fun (it, previous) => descriptor.register.service_prefix_loop.body it previous

private theorem prefix_runs (xs : List descriptor.Resource) (previous : Str) :
    ∃ n out, n ≤ xs.length + 1 ∧ Runs prefixBody (⟨xs⟩, some previous) n (.ok out) ∧
      (out = some previous ∧ (∀ r ∈ xs, r.service = previous) ∨
        out = none ∧ ∃ r ∈ xs, r.service ≠ previous) := by
  induction xs with
  | nil => exact ⟨1, some previous, Nat.le_refl 1, .done rfl, .inl ⟨rfl, by simp⟩⟩
  | cons r xs ih =>
    by_cases same : r.service = previous
    · have step : prefixBody (⟨r :: xs⟩, some previous) = .ok (.cont (⟨xs⟩, some previous)) := by
        simp [prefixBody, descriptor.register.service_prefix_loop.body, text_ne, textClone, same]
      obtain ⟨n, out, bound, run, spec⟩ := ih
      refine ⟨n + 1, out, Nat.succ_le_succ bound, .cont step run, ?_⟩
      rcases spec with ⟨eq, all⟩ | ⟨eq, witness, member, different⟩
      · exact .inl ⟨eq, by simpa [same] using all⟩
      · exact .inr ⟨eq, witness, List.mem_cons_of_mem _ member, different⟩
    · have step : prefixBody (⟨r :: xs⟩, some previous) = .ok (.done none) := by
        simp [prefixBody, descriptor.register.service_prefix_loop.body, text_ne, Ne.symm same]
      exact ⟨1, none, by simp, .done step, .inr ⟨rfl, r, List.mem_cons_self, same⟩⟩

/-- The full scan returns the common prefix exactly when there is one. -/
theorem service_prefix (resources : Slice descriptor.Resource) :
    ∃ p, descriptor.register.service_prefix resources = .ok p ∧
      (∀ s, p = some s ↔ Shared resources.val s) ∧
      (p = none ↔ ¬ ∃ s, Shared resources.val s) := by
  unfold descriptor.register.service_prefix descriptor.register.service_prefix_loop
  rw [into_iter_eq_ok, bind_ok]
  cases eq : resources.val with
  | nil => exact ⟨none, rfl, by simp [Shared], by simp [Shared]⟩
  | cons r xs =>
    obtain ⟨n, out, bound, run, spec⟩ := prefix_runs xs r.service
    have start : prefixBody (⟨r :: xs⟩, none) = .ok (.cont (⟨xs⟩, some r.service)) := by
      simp [prefixBody, descriptor.register.service_prefix_loop.body, textClone]
    have exec : loop prefixBody (⟨r :: xs⟩, none) = .ok out :=
      (Runs.cont start run).iterate_eq (Nat.succ_le_succ bound)
    refine ⟨out, exec, ?_, ?_⟩
    · intro s
      rcases spec with ⟨rfl, all⟩ | ⟨rfl, diff, member, neq⟩
      · constructor
        · rintro ⟨⟩
          exact ⟨by simp, by simpa using all⟩
        · intro common
          exact congrArg some (common.2 r List.mem_cons_self)
      · constructor
        · intro impossible
          cases impossible
        · intro common
          have head := common.2 r List.mem_cons_self
          have tail := common.2 diff (List.mem_cons_of_mem _ member)
          exact (neq (tail.trans head.symm)).elim
    · rcases spec with ⟨rfl, all⟩ | ⟨rfl, diff, member, neq⟩
      · have common : Shared (r :: xs) r.service := ⟨by simp, by simpa using all⟩
        simp [show ∃ s, Shared (r :: xs) s from ⟨_, common⟩]
      · simp only [true_iff, eq_self]
        rintro ⟨s, common⟩
        exact neq ((common.2 diff (List.mem_cons_of_mem _ member)).trans
          (common.2 r List.mem_cons_self).symm)

/-- A missing explicit name is a separate case from an invalid one. `Ok none`
leaves the caller's pure-handler requirement to be checked against its roster. -/
def ApiNameResult (resources : List descriptor.Resource) (explicit : Str) :
    core.result.Result (Option Str) descriptor.RegistrationError → Prop
  | .Ok none => explicit.bytes.val = [] ∧ resources = []
  | .Ok (some s) =>
      (explicit.bytes.val = [] ∧ Shared resources s) ∨
      (explicit.bytes.val ≠ [] ∧ Dns explicit ∧ s = explicit ∧
        ∀ p, Shared resources p → explicit = p)
  | .Err .InvalidServiceName =>
      (explicit.bytes.val = [] ∧ resources ≠ [] ∧ ¬ ∃ p, Shared resources p) ∨
      (explicit.bytes.val ≠ [] ∧ (¬ Dns explicit ∨ ∃ p, Shared resources p ∧ explicit ≠ p))
  | .Err _ => False

private theorem slice_empty {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s = .ok (decide (s.val = [])) := by
  simp [core.slice.Slice.is_empty]
  cases s.val <;> simp

private theorem api_name_run (resources : Slice descriptor.Resource) (explicit : Str) :
    ∃ out, descriptor.register.api_name resources explicit = .ok out ∧
      ∀ result, out = result ↔ ApiNameResult resources.val explicit result := by
  obtain ⟨p, exec, shared, absent⟩ := service_prefix resources
  unfold descriptor.register.api_name
  rw [exec, bind_ok, textIsEmpty, bind_ok]
  by_cases empty : explicit.bytes.val = []
  · rw [ite_eq_left (decide_eq_true_eq.mpr empty)]
    cases p with
    | none =>
      simp only [core.option.Option.is_none_none, eq_self, ite_true, slice_empty, bind_ok]
      by_cases noResources : resources.val = []
      · refine ⟨.Ok none, by simp [noResources], ?_⟩
        intro result
        cases result with
        | Ok s => cases s <;> simp [ApiNameResult, empty, noResources, Shared]
        | Err e => cases e <;> simp [ApiNameResult, empty, noResources]
      · refine ⟨.Err .InvalidServiceName, by simp [noResources], ?_⟩
        intro result
        cases result with
        | Ok s => cases s <;> simp [ApiNameResult, empty, noResources, ← shared]
        | Err e => cases e <;> simp [ApiNameResult, empty, noResources, absent.mp rfl]
    | some p =>
      refine ⟨.Ok (some p), rfl, ?_⟩
      have noEmpty := (shared p).mp rfl |>.1
      intro result
      cases result with
      | Ok s => cases s <;> simp [ApiNameResult, empty, noEmpty, ← shared]
      | Err e => cases e <;> simp [ApiNameResult, empty, show ∃ s, Shared _ s from ⟨p, (shared p).mp rfl⟩]
  · rw [ite_eq_right (show ¬ decide (explicit.bytes.val = []) = true by simp [empty])]
    obtain ⟨b, eb, spec⟩ := dns explicit
    rw [alloc.string.String.deref, alloc.string.String.as_str, bind_ok, eb, bind_ok]
    have success (compatible : ∀ s, Shared resources.val s → explicit = s) (valid : Dns explicit) :
        ∀ result, core.result.Result.Ok (some explicit) = result ↔
          ApiNameResult resources.val explicit result := by
      intro result
      cases result with
      | Ok s =>
        cases s <;> simp [ApiNameResult, empty, valid, eq_comm]
        exact fun _ => compatible
      | Err e =>
        cases e <;> simp [ApiNameResult, empty, valid]
        exact compatible
    have refusal (problem : ¬ Dns explicit ∨ ∃ s, Shared resources.val s ∧ explicit ≠ s) :
        ∀ result, core.result.Result.Err .InvalidServiceName = result ↔
          ApiNameResult resources.val explicit result := by
      intro result
      cases result with
      | Ok s =>
        cases s with
        | none => simp [ApiNameResult, empty]
        | some s =>
          constructor
          · intro impossible
            cases impossible
          · rintro (⟨omitted, _⟩ | ⟨_, valid, _, compatible⟩)
            · exact (empty omitted).elim
            · rcases problem with invalid | ⟨p, common, ne⟩
              · exact (invalid valid).elim
              · exact (ne (compatible p common)).elim
      | Err e => cases e <;> simp [ApiNameResult, empty, problem]
    cases b with
    | false =>
      exact ⟨.Err .InvalidServiceName, rfl, refusal (.inl (by simpa using spec.symm))⟩
    | true =>
      have valid := spec.mp rfl
      rw [ite_eq_left (show true = true from rfl)]
      cases p with
      | none =>
        exact ⟨.Ok (some explicit), rfl,
          success (fun s common => ((absent.mp rfl) ⟨s, common⟩).elim) valid⟩
      | some p =>
        simp only [text_ne, bind_ok]
        by_cases eq : explicit = p
        · refine ⟨.Ok (some explicit), by simp [eq], success (fun s common => ?_) valid⟩
          exact eq.trans (Option.some.inj ((shared s).mpr common))
        · exact ⟨.Err .InvalidServiceName, by simp [eq],
            refusal (.inr ⟨p, (shared p).mp rfl, eq⟩)⟩

theorem api_name_total (resources : Slice descriptor.Resource) (explicit : Str) :
    ∃ result, descriptor.register.api_name resources explicit = .ok result := by
  obtain ⟨result, run, _⟩ := api_name_run resources explicit
  exact ⟨result, run⟩

theorem api_name (resources : Slice descriptor.Resource) (explicit : Str)
    (result : core.result.Result (Option Str) descriptor.RegistrationError) :
    descriptor.register.api_name resources explicit = .ok result ↔
      ApiNameResult resources.val explicit result := by
  obtain ⟨out, run, exactResult⟩ := api_name_run resources explicit
  rw [run, Result.ok.injEq]
  exact exactResult result

/-- Any selected name satisfies the physical bound. Inferred names take
their bound from the declared resource prefix, already checked by the caller. -/
theorem api_name_bound {resources : Slice descriptor.Resource} {explicit selected : Str}
    (resourceBounds : ∀ r ∈ resources.val, r.service.bytes.val.length ≤ 253)
    (run : descriptor.register.api_name resources explicit = .ok (.Ok (some selected))) :
    selected.bytes.val.length ≤ 253 := by
  rcases (api_name resources explicit _).mp run with ⟨_, inhabited, common⟩ | ⟨_, valid, rfl, _⟩
  · obtain ⟨r, _, eq⟩ := List.exists_cons_of_ne_nil inhabited
    have member : r ∈ resources.val := by simp [eq]
    rw [← common r member]
    exact resourceBounds r member
  · exact valid.bound

/-- The local roster consists exclusively of handler-policy RPCs and is nonempty.
Imported RPCs may be unimplemented under §4.2; those are outside this helper. -/
def Accepts (m : descriptor.Method) : Prop :=
  (∃ p, m.disposition = .HandlerPolicy p) ∨ m.disposition = .Unimplemented

def HasHandler (xs : List descriptor.Method) : Prop :=
  ∃ m ∈ xs, ∃ p, m.disposition = .HandlerPolicy p

def PureHandler (methods : List descriptor.Method) : Prop :=
  methods ≠ [] ∧ HasHandler methods ∧ ∀ m ∈ methods, Accepts m

private abbrev pureBody (state : core.slice.iter.Iter descriptor.Method × Bool) :=
  descriptor.register.pure_handler_loop.body state.1 state.2

private theorem pure_handler_runs (xs : List descriptor.Method) (has : Bool) :
    ∃ n b, n ≤ xs.length + 1 ∧
      Runs pureBody (⟨xs⟩, has) n (.ok b) ∧
      (b = true ↔ (has = true ∨ HasHandler xs) ∧ ∀ m ∈ xs, Accepts m) := by
  induction xs generalizing has with
  | nil =>
    refine ⟨1, has, Nat.le_refl _, .done ?_, ?_⟩
    · simp [pureBody, descriptor.register.pure_handler_loop.body]
    · cases has <;> simp [HasHandler, Accepts]
  | cons m rest ih =>
    cases d : m.disposition with
    | HandlerPolicy p =>
      obtain ⟨n, b, bound, run, spec⟩ := ih true
      have spec' : b = true ↔ ∀ x ∈ rest, Accepts x := by
        have h := spec
        simp only [true_or, true_and] at h
        exact h
      refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
      · have step : pureBody (⟨m :: rest⟩, has) =
            .ok (.cont (⟨rest⟩, true)) := by
          simp [pureBody, descriptor.register.pure_handler_loop.body, IteratorSliceIter.next_cons, d]
        exact .cont step run
      · constructor
        · intro hb
          have all := spec'.mp hb
          refine ⟨?_, ?_⟩
          · exact Or.inr ⟨m, List.mem_cons_self, p, d⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl ⟨p, d⟩
            · exact all x hx
        · rintro ⟨_, all⟩
          apply spec'.mpr
          intro x hx
          exact all x (List.mem_cons_of_mem m hx)
    | Unimplemented =>
      obtain ⟨n, b, bound, run, spec⟩ := ih has
      have spec' : b = true ↔ (has = true ∨ HasHandler rest) ∧ ∀ x ∈ rest, Accepts x := by
        have h := spec
        have noHandler : ¬ ∃ p, m.disposition = .HandlerPolicy p := by
          rintro ⟨p, hp⟩; rw [d] at hp; cases hp
        have hasEq : (∃ x ∈ m :: rest, ∃ p, x.disposition = .HandlerPolicy p) ↔ HasHandler rest := by
          constructor
          · rintro ⟨x, hx, p, hp⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact (noHandler ⟨p, hp⟩).elim
            · exact ⟨x, hx, p, hp⟩
          · rintro ⟨x, hx, p, hp⟩
            exact ⟨x, List.mem_cons_of_mem m hx, p, hp⟩
        simpa [HasHandler, hasEq] using h
      refine ⟨n + 1, b, Nat.succ_le_succ bound, ?_, ?_⟩
      · have step : pureBody (⟨m :: rest⟩, has) =
            .ok (.cont (⟨rest⟩, has)) := by
          simp [pureBody, descriptor.register.pure_handler_loop.body, IteratorSliceIter.next_cons, d]
        exact .cont step run
      · constructor
        · intro hb
          have h := spec'.mp hb
          refine ⟨?_, ?_⟩
          · rcases h.1 with hh | ⟨x, hx, p, hp⟩
            · exact Or.inl hh
            · exact Or.inr ⟨x, List.mem_cons_of_mem m hx, p, hp⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inr d
            · exact h.2 x hx
        · rintro ⟨h1, all⟩
          apply spec'.mpr
          refine ⟨?_, fun x hx => all x (List.mem_cons_of_mem m hx)⟩
          rcases h1 with hh | ⟨x, hx, p, hp⟩
          · exact Or.inl hh
          · rcases List.mem_cons.mp hx with rfl | hx
            · rw [d] at hp
              cases hp
            · exact Or.inr ⟨x, hx, p, hp⟩
    | Requirements =>
      refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [pureBody, descriptor.register.pure_handler_loop.body, IteratorSliceIter.next_cons, d]
      · constructor
        · intro h; cases h
        · rintro ⟨_, all⟩
          have hx := all m List.mem_cons_self
          rcases hx with ⟨p, hp⟩ | h
          · rw [d] at hp; cases hp
          · rw [d] at h; cases h
    | Undeclared =>
      refine ⟨1, false, Nat.succ_le_succ (Nat.zero_le _), .done ?_, ?_⟩
      · simp [pureBody, descriptor.register.pure_handler_loop.body, IteratorSliceIter.next_cons, d]
      · constructor
        · intro h; cases h
        · rintro ⟨_, all⟩
          have hx := all m List.mem_cons_self
          rcases hx with ⟨p, hp⟩ | h
          · rw [d] at hp; cases hp
          · rw [d] at h; cases h

theorem pure_handler (methods : Slice descriptor.Method) :
    ∃ b, descriptor.register.pure_handler methods = .ok b ∧
      (b = true ↔ PureHandler methods.val) := by
  unfold descriptor.register.pure_handler descriptor.register.pure_handler_loop
  rw [slice_empty, bind_ok]
  by_cases empty : methods.val = []
  · exact ⟨false, by simp [empty], by simp [PureHandler, empty]⟩
  · simp only [empty, decide_false, Bool.false_eq_true, ite_false, into_iter_eq_ok, bind_ok]
    obtain ⟨n, b, bound, run, meaning⟩ := pure_handler_runs methods.val false
    refine ⟨b, run.iterate_eq bound, ?_⟩
    have hfalse : (false = true ∨ HasHandler methods.val) ↔ HasHandler methods.val := by simp
    have hfin := meaning
    simp only [hfalse] at hfin
    simpa [PureHandler, Accepts, HasHandler, empty] using hfin

section ClosedChecks

set_option maxRecDepth 8192

private def octets (ns : List Nat) (fits : ns.length < UScalarTy.Usize.size := by decide) :
    Str :=
  ⟨⟨ns.map (UScalar.wrap .U8), by simpa using fits⟩⟩

private def labelOfLength (n : Nat) (fits : n < UScalarTy.Usize.size := by decide) :
    Str :=
  octets (List.replicate n 97) (by simpa using fits)

-- Three 63-byte labels and a last label of 60, 61 or 62 bytes,
-- including the three intervening dots, give 252, 253 or 254 bytes.
private def nameOfTailLength (n : Nat) (fits : 192 + n < UScalarTy.Usize.size := by decide) :
    Str :=
  octets (List.replicate 63 97 ++ 46 :: List.replicate 63 98 ++ 46 ::
    List.replicate 63 99 ++ 46 :: List.replicate n 100)
    (by simp only [List.length_append, List.length_cons, List.length_replicate]; omega)

example : descriptor.geometry.service_name (octets []) = .ok false := rfl
example : descriptor.geometry.service_name (octets [48]) = .ok true := rfl
example : descriptor.geometry.service_name (octets [48, 45, 45, 57, 46, 122]) = .ok true := rfl
example : descriptor.geometry.service_name (octets [45, 97]) = .ok false := rfl
example : descriptor.geometry.service_name (octets [97, 45]) = .ok false := rfl
example : descriptor.geometry.service_name (octets [97, 45, 46, 98]) = .ok false := rfl
example : descriptor.geometry.service_name (octets [46, 97]) = .ok false := rfl
example : descriptor.geometry.service_name (octets [97, 46]) = .ok false := rfl
example : descriptor.geometry.service_name (octets [97, 46, 46, 98]) = .ok false := rfl
example : descriptor.geometry.service_name (octets [65]) = .ok false := rfl
example : descriptor.geometry.service_name (octets [97, 95, 98]) = .ok false := rfl
example : descriptor.geometry.service_name (octets [195, 169]) = .ok false := rfl
example : descriptor.geometry.service_name (octets [255]) = .ok false := rfl
example : descriptor.geometry.service_name (labelOfLength 62) = .ok true := rfl
example : descriptor.geometry.service_name (labelOfLength 63) = .ok true := rfl
example : descriptor.geometry.service_name (labelOfLength 64) = .ok false := rfl
example : descriptor.geometry.service_name (nameOfTailLength 60) = .ok true := rfl
example : descriptor.geometry.service_name (nameOfTailLength 61) = .ok true := rfl
example : descriptor.geometry.service_name (nameOfTailLength 62) = .ok false := rfl

private def omitted : Str := octets []
private def a : Str := octets [97]
private def b : Str := octets [98]
private def z : Str := octets [122]
private def uppercase : Str := octets [65]

private def resource (service noun : Str) : descriptor.Resource :=
  ⟨omitted, service, noun, omitted, omitted, omitted, ⟨[], by decide⟩⟩

private def noResources : Slice descriptor.Resource := ⟨[], by decide⟩
private def uniform : Slice descriptor.Resource :=
  ⟨[resource a b, resource a z], by decide⟩
private def mixed : Slice descriptor.Resource :=
  ⟨[resource a b, resource a z, resource b a], by decide⟩

example : descriptor.register.service_prefix noResources = .ok none := rfl
example : descriptor.register.service_prefix ⟨[resource a b], by decide⟩ = .ok (some a) := rfl
example : descriptor.register.service_prefix uniform = .ok (some a) := rfl
example : descriptor.register.service_prefix mixed = .ok none := rfl

example : descriptor.register.api_name noResources omitted = .ok (.Ok none) := rfl
example : descriptor.register.api_name uniform omitted = .ok (.Ok (some a)) := rfl
example : descriptor.register.api_name mixed omitted = .ok (.Err .InvalidServiceName) := rfl
example : descriptor.register.api_name noResources a = .ok (.Ok (some a)) := rfl
example : descriptor.register.api_name uniform a = .ok (.Ok (some a)) := rfl
example : descriptor.register.api_name uniform b = .ok (.Err .InvalidServiceName) := rfl
example : descriptor.register.api_name mixed z = .ok (.Ok (some z)) := rfl
example : descriptor.register.api_name mixed uppercase = .ok (.Err .InvalidServiceName) := rfl

private def method (d : descriptor.Disposition) : descriptor.Method :=
  ⟨omitted, omitted, d, .Unknown, ⟨[], by decide⟩, none, none, none, false, none⟩

private def handler := method (.HandlerPolicy a)
private def twoHandlers : Slice descriptor.Method :=
  ⟨[handler, method (.HandlerPolicy z)], by decide⟩

example : descriptor.register.pure_handler ⟨[], by decide⟩ = .ok false := rfl
example : descriptor.register.pure_handler ⟨[handler], by decide⟩ = .ok true := rfl
example : descriptor.register.pure_handler twoHandlers = .ok true := rfl
example : descriptor.register.pure_handler
    ⟨[handler, method .Requirements], by decide⟩ = .ok false := rfl
example : descriptor.register.pure_handler
    ⟨[handler, method .Undeclared], by decide⟩ = .ok false := rfl
example : descriptor.register.pure_handler
    ⟨[handler, method .Unimplemented], by decide⟩ = .ok true := rfl
example : descriptor.register.pure_handler
    ⟨[method .Unimplemented], by decide⟩ = .ok false := rfl

#reduce descriptor.geometry.service_name (nameOfTailLength 61)
#reduce descriptor.register.service_prefix uniform
#reduce descriptor.register.api_name mixed z
#reduce descriptor.register.api_name uniform b
#reduce descriptor.register.pure_handler twoHandlers

end ClosedChecks

#print axioms descriptor.geometry.service_name
#print axioms descriptor.register.service_prefix
#print axioms descriptor.register.api_name
#print axioms descriptor.register.pure_handler
#print axioms dns
#print axioms Dns.bound
#print axioms service_prefix
#print axioms api_name_total
#print axioms api_name
#print axioms api_name_bound
#print axioms pure_handler

end AuthzProof.Service
