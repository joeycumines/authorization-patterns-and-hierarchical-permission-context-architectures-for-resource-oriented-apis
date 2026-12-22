module
public import AuthzProof.Spelling
public import AuthzProof.Utf8
public import AuthzProof.ImportedSymbol
public import AuthzProof.Service

/-!
Ceiling entries use the §3.2 resource-type grammar independently of the
local catalog. The DNS predicate and its correctness theorem come from §4.2.

The service and noun borrow their respective sides of the first
ASCII slash. `split_slash` proves both cuts on the Rust string domain.
Only the service is limited to 253 bytes; the noun is not a DNS label.
-/
@[expose] public section
open Aeneas.Bounded authz
open Aeneas.Bounded.alloc.vec (Vec)
open Aeneas.Bounded.core.slice.iter
namespace AuthzProof.Ceiling

abbrev serviceLiteral : Slice Std.U8 :=
  (Str.ofBytes [115, 101, 114, 118, 105, 99, 101]).bytes

/-- The reserved lowercase `service` or an ordinary resource noun. -/
def Noun (bytes : List Std.U8) : Prop := bytes = serviceLiteral.val ∨ Title bytes

/-- Full spelling of an exact ceiling entry. The separator occurs exactly
once: both the service prefix and the noun exclude a slash. -/
def Spelling (value : Str) : Prop :=
  ∃ service : Str, ∃ noun : List Std.U8,
    value.bytes.val = service.bytes.val ++ Slash :: noun ∧ Slash ∉ service.bytes.val ∧ Service.Dns service ∧ Noun noun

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

theorem spelling_one_slash {value} (good : Spelling value) :
    value.bytes.val.count Slash = 1 := by
  obtain ⟨service, noun, eq, noSlash, _, goodNoun⟩ := good
  simp [eq, List.count_eq_zero.mpr noSlash, List.count_eq_zero.mpr (noun_no_slash goodNoun)]

-- The mathematical spelling still possible after consuming `acc`. `head`
-- contains just the bytes between the accumulator and the first slash.
private def From (acc rest : List Std.U8) : Prop :=
  ∃ head noun, rest = head ++ Slash :: noun ∧ Slash ∉ head ∧
    ∃ service : Str, service.bytes.val = acc ++ head ∧ Service.Dns service ∧ Noun noun

private theorem from_slash (acc : Str) (rest : List Std.U8) :
    From acc.bytes.val (Slash :: rest) ↔ Service.Dns acc ∧ Noun rest := by
  constructor
  · rintro ⟨head, noun, eq, noSlash, service, contents, good, title⟩
    cases head with
    | nil =>
      have suffix : rest = noun := (List.cons.inj eq).2
      have same : service = acc := NameParse.str_ext (by simpa [NameFields.octets] using contents)
      exact ⟨same ▸ good, suffix.symm ▸ title⟩
    | cons b head => exact (noSlash ((List.cons.inj eq).1 ▸ List.mem_cons_self)).elim
  · rintro ⟨good, title⟩
    exact ⟨[], rest, rfl, List.not_mem_nil, acc, by simp, good, title⟩

private theorem from_non_slash (acc rest : List Std.U8)
    {b : Std.U8} (different : b ≠ Slash) :
    From acc (b :: rest) ↔ From (acc ++ [b]) rest := by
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

private theorem from_start (value : Str) :
    From [] value.bytes.val ↔ Spelling value := by
  constructor
  · rintro ⟨head, noun, eq, noSlash, service, contents, good, title⟩
    simp only [List.nil_append] at contents
    exact ⟨service, noun, by rwa [contents], contents.symm ▸ noSlash, good, title⟩
  · rintro ⟨service, noun, eq, noSlash, good, title⟩
    exact ⟨service.bytes.val, noun, eq, noSlash, service, rfl, good, title⟩

def ValidResource : policy.ResourceType → Prop
  | .Any => True
  | .Exact value => Spelling value

/-- All exact entries must be well formed. Wildcards are represented by
`ResourceType.Any`, and no class or catalog lookup is needed. -/
def Valid (c : policy.Ceiling) : Prop :=
  match c with
  | .Unrestricted => True
  | .Restricted limits => ∀ limit ∈ limits.val, ValidResource limit.resource

private abbrev body (s : Str) := fun p : Iter Std.U8 × Std.Usize =>
  descriptor.geometry.ceiling_type_loop.body s p.1 p.2

private theorem scan (value : Str) (valid : Utf8Valid value.bytes.val)
    (front rest : List Std.U8) (i : Std.Usize) (eq : value.bytes.val = front ++ rest)
    (pos : i.val = front.length) (room : i.val ≤ 253) :
    ∃ n b, n ≤ rest.length + 1 ∧ Runs (body value) (⟨rest⟩,i) n (.ok b) ∧
      (b = true ↔ From front rest) := by
  induction rest generalizing front i with
  | nil => exact ⟨1,false,Nat.le_refl _,.done rfl,by simp [From]⟩
  | cons x xs ih =>
    by_cases slash : x = Slash
    · subst x
      obtain ⟨s,tail,_,t,first,second,left,right⟩ :=
        CatalogInterpret.split_slash value valid i pos eq
      obtain ⟨a,service,dns⟩ := Service.dns s
      obtain ⟨b,title,noun⟩ := type_noun t.bytes
      have compare := equalBytes t.bytes serviceLiteral
      refine ⟨1,a && (decide (t.bytes.val = serviceLiteral.val) || b),by simp,.done ?_,?_⟩
      · simp only [body,descriptor.geometry.ceiling_type_loop.body,IteratorSliceIter.next_cons,
          bind_ok,Slash,ite_true,first,second,service,core.str.Str.as_bytes_eq_ok,
          show lift (Array.to_slice (Array.make (⟨7,by decide⟩ : Std.Usize)
            [⟨115,by decide⟩,⟨101,by decide⟩,⟨114,by decide⟩,⟨118,by decide⟩,⟨105,by decide⟩,
              ⟨99,by decide⟩,⟨101,by decide⟩])) = Result.ok serviceLiteral from rfl,
          compare,title]
        cases a <;> by_cases hit : t.bytes.val = serviceLiteral.val <;> simp [hit]
      rw [← left,← right,from_slash,Noun,← dns,← noun];simp
    rw [from_non_slash front xs slash]
    by_cases last : i = ⟨253,by decide⟩
    · refine ⟨1,false,by simp,.done ?_,iff_of_false Bool.false_ne_true ?_⟩
      · simp [body,descriptor.geometry.ceiling_type_loop.body,last,show x ≠ ⟨47,by decide⟩ from slash]
      rintro ⟨head,_,_,_,service,contents,good,_⟩
      have bound := good.bound
      rw [contents,List.length_append,List.length_append,List.length_singleton] at bound
      have : i.val = 253 := congrArg UScalar.val last
      omega
    have small : i.val < 253 := Nat.lt_of_le_of_ne room (fun h => last (UScalar.val_inj h))
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt small (by decide : 253 < UScalarTy.Usize.size)⟩
    obtain ⟨n,b,fuel,run,spec⟩ := ih (front ++ [x]) j (by simp [eq]) (by simp [j,pos]) small
    refine ⟨n+1,b,Nat.succ_le_succ fuel,.cont ?_ run,spec⟩
    simp [body,descriptor.geometry.ceiling_type_loop.body,show x ≠ ⟨47,by decide⟩ from slash,last,
      UScalar.add_of_lt i (⟨1,by decide⟩ : Std.Usize) j.bound,j]

theorem ceiling_type (value : Str) (valid : Utf8Valid value.bytes.val) :
    ∃ b, descriptor.geometry.ceiling_type value = .ok b ∧ (b = true ↔ Spelling value) := by
  obtain ⟨_,b,budget,run,spec⟩ := scan value valid [] value.bytes.val ⟨0,by decide⟩ rfl rfl (by decide)
  exact ⟨b,run.iterate_eq budget,spec.trans (from_start value)⟩

/-- The UTF-8 representation invariant of the owned `String`s, not a
    restriction on the accepted resource-type grammar. -/
def Strings : policy.Ceiling → Prop
  | .Unrestricted => True
  | .Restricted limits => ∀ l ∈ limits.val, ∀ t, l.resource = .Exact t → Utf8Valid t.bytes.val

def Meaning (c : policy.Ceiling) :=
  Gives.Pick (Valid c) (· = core.result.Result.Ok ())
    (· = core.result.Result.Err policy.expand.PolicyError.InvalidResourceType)

theorem validate (c : policy.Ceiling) (strings : Strings c) :
    Gives Eq (policy.expand.Ceiling.validate c) (Meaning c) := by
  cases c with
  | Unrestricted =>
    rw [Meaning,Gives.pick_true (by trivial)]
    exact Gives.ret rfl
  | Restricted limits =>
    suffices aux : ∀ xs : List policy.Limit,
        (∀ l ∈ xs, ∀ t, l.resource = .Exact t → Utf8Valid t.bytes.val) →
        Gives Eq (policy.expand.Ceiling.validate_loop ⟨xs⟩)
          (Gives.Pick (∀ l ∈ xs, ValidResource l.resource) (· = core.result.Result.Ok ())
            (· = core.result.Result.Err .InvalidResourceType)) from aux limits.val strings
    intro xs
    induction xs with
    | nil =>
      intro _
      rw [Gives.pick_true (by simp)]
      exact Gives.ret rfl
    | cons x xs ih =>
      intro rep
      have tail := ih (fun l mem => rep l (List.mem_cons_of_mem _ mem))
      change Gives Eq (iterate policy.expand.Ceiling.validate_loop.body (xs.length+1+1) ⟨x::xs⟩) _
      rw [iterate,List.forall_mem_cons]
      simp only [policy.expand.Ceiling.validate_loop.body,IteratorSliceIter.next_cons,bind_ok]
      cases t : x.resource with
      | Any => rw [and_iff_right (by trivial : ValidResource .Any)];exact tail
      | Exact name =>
        obtain ⟨b,run,spec⟩ := ceiling_type name (rep x List.mem_cons_self name t)
        simp only [alloc.string.String.deref,alloc.string.String.as_str,run,bind_ok,ValidResource,← spec]
        cases b with
        | true => rw [and_iff_right rfl];exact tail
        | false => rw [Gives.pick_false (by simp)];exact Gives.ret rfl

private abbrev u8 (n : Nat) (fits : n < UScalarTy.U8.size := by decide) : Std.U8 := ⟨n, fits⟩

private abbrev text (bytes : List Std.U8)
    (fits : bytes.length < UScalarTy.Usize.size := by decide) : Str := ⟨⟨bytes, fits⟩⟩

private abbrev exactRead (name : Str) : policy.Limit := ⟨.Exact name, .Read⟩

private abbrev restricted (entries : List policy.Limit)
    (fits : entries.length < UScalarTy.Usize.size := by decide) : policy.Ceiling :=
  .Restricted ⟨entries, fits⟩

private abbrev foreignWidget : Str :=
  -- other.example/Widget7
  (Str.ofBytes [111, 116, 104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101, 47,
    87, 105, 100, 103, 101, 116, 55])

private abbrev foreignRoot : Str :=
  -- other.example/service
  (Str.ofBytes [111, 116, 104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101, 47,
    115, 101, 114, 118, 105, 99, 101])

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
