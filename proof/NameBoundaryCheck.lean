import Generated
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit
open Aeneas.Bounded authz
namespace AuthzProof.NameParse
def Slash : Std.U8 := ⟨47,by decide⟩
/-! Closed checks of the whole parser result. Expected names are built from
    their individual fields, including the original UTF-8 byte sequences. -/
namespace Checks

set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option Elab.async false

abbrev input (bytes : List Nat)
    (len : bytes.length < UScalarTy.Usize.size := by decide)
    (valid : ∀ x ∈ bytes, x < 256 := by decide) := (Str.ofBytes bytes len valid).bytes

abbrev path (parts : List (Slice Std.U8))
    (fits : parts.length < UScalarTy.Usize.size := by decide)
    (size : ([Slash].intercalate (parts.map Slice.val)).length < UScalarTy.Usize.size := by decide) : name.Name :=
  ⟨⟨⟨[Slash].intercalate (parts.map Slice.val), size⟩⟩,
    ⟨parts.map Str.mk, by simpa using fits⟩⟩

theorem empty_and_slashes :
    [input [], input [47], input [97, 47], input [47, 97], input [97, 47, 47, 98]].map
      name.Name.from_bytes =
      List.replicate 5 (.ok (.Err .InvalidSegment)) := rfl

theorem rejected_fields :
    [input [97, 47, 46], input [97, 47, 46, 46], input [97, 47, 45],
      input [97, 47, 37, 50, 69, 37, 50, 69, 47, 67], input [97, 37, 50, 53, 50, 70, 98],
      input [97, 92, 98]].map name.Name.from_bytes =
      List.replicate 6 (.ok (.Err .InvalidSegment)) := rfl

theorem exact_unicode :
    [name.Name.from_bytes (input [97, 47, 195, 169]), name.Name.from_bytes (input [97, 47, 101, 204, 129])] =
      [.ok (.Ok (path [input [97], input [195, 169]])),
        .ok (.Ok (path [input [97], input [101, 204, 129]]))] := rfl

theorem malformed_utf8 :
    [input [128], input [192, 175], input [224, 159, 128], input [237, 160, 128],
      input [240, 143, 128, 128], input [244, 144, 128, 128], input [245, 128, 128, 128],
      input [194], input [225, 128], input [241, 128, 128]].map name.Name.from_bytes =
      List.replicate 10 (.ok (.Err .InvalidUtf8)) := rfl

theorem scalar_boundaries :
    [input [194, 128], input [224, 160, 128], input [237, 159, 191], input [238, 128, 128],
      input [240, 144, 128, 128], input [244, 143, 191, 191]].map name.Name.from_bytes =
      [.ok (.Ok (path [input [194, 128]])), .ok (.Ok (path [input [224, 160, 128]])),
        .ok (.Ok (path [input [237, 159, 191]])), .ok (.Ok (path [input [238, 128, 128]])),
        .ok (.Ok (path [input [240, 144, 128, 128]])),
        .ok (.Ok (path [input [244, 143, 191, 191]]))] := rfl

abbrev withDelimiters (n : Nat) (last : List Std.U8)
    (fits : ((List.replicate n [⟨97, by decide⟩, Slash]).flatten ++ last).length <
      UScalarTy.Usize.size := by decide) : Slice Std.U8 :=
  ⟨(List.replicate n [⟨97, by decide⟩, Slash]).flatten ++ last, fits⟩

kernel_reduction segment_limit :
    [name.Name.from_bytes (withDelimiters 254 (input [97]).val),
      name.Name.from_bytes (withDelimiters 255 (input [97]).val),
      name.Name.from_bytes (withDelimiters 256 (input [97]).val)] =
      [.ok (.Ok (path (List.replicate 255 (input [97])))),
        .ok (.Ok (path (List.replicate 256 (input [97])))),
        .ok (.Err .TooManySegments)]

kernel_reduction refusal_order :
    [name.Name.from_bytes (withDelimiters 255 (input [47, 97]).val),
      name.Name.from_bytes (withDelimiters 256 (input [46]).val),
      name.Name.from_bytes (withDelimiters 256 (input [128]).val), name.Name.from_bytes (input [47, 128])] =
      [.ok (.Err .InvalidSegment), .ok (.Err .TooManySegments),
        .ok (.Err .InvalidUtf8), .ok (.Err .InvalidUtf8)]

abbrev asciiA : Std.U8 := ⟨97, by decide⟩

abbrev repeatedAscii (n : Nat) (size : n ≤ 65537 := by decide) : Slice Std.U8 :=
  ⟨List.replicate n asciiA, by
    rw [List.length_replicate]
    exact Nat.lt_of_le_of_lt size (by decide)⟩

-- Each of the first 255 fields is 255 bytes followed by one slash.
def byteBoundaryInput (last : Nat) (size : last ≤ 256 := by decide) : Slice Std.U8 :=
  ⟨(List.replicate 255 (List.replicate 255 asciiA ++ [Slash])).flatten ++
      List.replicate last asciiA, by
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.length_replicate, List.length_singleton]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left size 65280) (by decide)⟩

def byteBoundaryPath (last : Nat) (size : last ≤ 256 := by decide) : name.Name :=
  ⟨⟨byteBoundaryInput last size⟩, ⟨List.replicate 255 ⟨repeatedAscii 255⟩ ++ [⟨repeatedAscii last (by omega)⟩],
    by simp only [List.length_append, List.length_replicate, List.length_singleton]; decide⟩⟩

kernel_reduction byte_limit_minus_one :
    name.Name.from_bytes (byteBoundaryInput 255) = .ok (.Ok (byteBoundaryPath 255))

kernel_reduction byte_limit :
    name.Name.from_bytes (byteBoundaryInput 256) = .ok (.Ok (byteBoundaryPath 256))

kernel_reduction byte_limit_plus_one :
    name.Name.from_bytes (repeatedAscii 65537) = .ok (.Err .TooLong)

/-! Bounded canonical nonemptiness checks for `domain.Pattern.reaches` and
    `domain.Region.intersects` at the 65536-byte fixed-suffix limit and
    budget-0 open-ID exhaustion (122 vs 123 valid 1-byte ASCII IDs). -/

private def strOf (bytes : List Nat)
    (len : bytes.length < UScalarTy.Usize.size := by decide)
    (valid : ∀ x ∈ bytes, x < 256 := by decide) : Str :=
  Str.ofBytes bytes len valid

private def asciiSeg (n : Nat) (size : n ≤ 65537 := by decide) : Str :=
  ⟨repeatedAscii n size⟩

private theorem asciiSeg_len (n : Nat) (size : n ≤ 65537) :
    (asciiSeg n size).bytes.val.length = n := by
  unfold asciiSeg repeatedAscii
  exact List.length_replicate

private def fastTwoSegName (a : Std.U8) (b : Str)
    (size : 2 + b.bytes.val.length < UScalarTy.Usize.size) : name.Name :=
  ⟨⟨⟨a :: Slash :: b.bytes.val, by
      simp only [List.length_cons]
      omega⟩⟩,
    ⟨[⟨⟨[a], by simp only [List.length_singleton]; decide⟩⟩, b],
      by simp only [List.length_cons, List.length_nil]; decide⟩⟩

private def oneSegName (a : Str) : name.Name :=
  ⟨a, ⟨[a], by simp only [List.length_singleton]; decide⟩⟩

-- Pattern `a/{id}/b`
private def patFixed : domain.Pattern :=
  ⟨⟨[.Literal (strOf [97]), .Id (strOf [105, 100]), .Literal (strOf [98])], by decide⟩⟩

private def seg65532 : Str := asciiSeg 65532
private def seg65533 : Str := asciiSeg 65533

private def scope65534 : name.Name := fastTwoSegName asciiA seg65532
  (by rw [seg65532, asciiSeg_len]; decide)
private def scope65535 : name.Name := fastTwoSegName asciiA seg65533
  (by rw [seg65533, asciiSeg_len]; decide)

-- Pattern `a/{id}/<65532 'a' bytes>`: exact 65536-byte total with a 1-byte ID (`a/x`).
private def patSuffix65532 : domain.Pattern :=
  ⟨⟨[.Literal (strOf [97]), .Id (strOf [105, 100]), .Literal seg65532], by decide⟩⟩

private def scopeA : name.Name := oneSegName (strOf [97])
private def scopeAX : name.Name := fastTwoSegName asciiA (strOf [120]) (by decide)
private def scopeAXX : name.Name := fastTwoSegName asciiA (strOf [120, 120]) (by decide)

-- Classic `a/{id}/b`: at 65534 bytes adding `/b` gives 65536 (admissible);
-- at 65535 bytes adding `/b` gives 65537 (impossible).
-- Suffix-padded `a/{id}/<65532 'a' bytes>`: `a/x` hits 65536 (admissible unless covered
-- by a hole); `a/xx` hits 65537 (impossible).
kernel_reduction fixed_suffix_boundary :
    (domain.Pattern.reaches patFixed scope65534,
      domain.Region.intersects ⟨scope65534, ⟨[], by decide⟩⟩ patFixed,
      domain.Pattern.reaches patFixed scope65535,
      domain.Region.intersects ⟨scope65535, ⟨[], by decide⟩⟩ patFixed,
      domain.Pattern.reaches patSuffix65532 scopeAX,
      domain.Region.intersects ⟨scopeAX, ⟨[], by decide⟩⟩ patSuffix65532,
      domain.Region.intersects ⟨scopeAX, ⟨[scopeAX], by decide⟩⟩ patSuffix65532,
      domain.Pattern.reaches patSuffix65532 scopeAXX,
      domain.Region.intersects ⟨scopeAXX, ⟨[], by decide⟩⟩ patSuffix65532) =
    (.ok true, .ok true, .ok false, .ok false,
      .ok true, .ok true, .ok false, .ok false, .ok false)

-- Pattern `a/{id}/<65532 'a' bytes>` at scope `a`: remaining budget is 0 (`1+1+1+1+65532 = 65536`),
-- so only the 123 valid 1-byte ASCII segments ([0..127] \ {37, 45, 46, 47, 92}) fit.
private def validOneByteCodes : List Nat :=
  (List.range 128).filter fun b => b != 37 && b != 45 && b != 46 && b != 47 && b != 92

private def oneByteStr (b : Nat) : Str :=
  ⟨⟨[⟨b % 256, Nat.mod_lt _ (by decide)⟩], by simp only [List.length_singleton]; decide⟩⟩

private def validOneByteHole (b : Nat) : name.Name :=
  fastTwoSegName asciiA (oneByteStr b)
    (by simp only [oneByteStr, List.length_singleton]; decide)

private def holes123 : alloc.vec.Vec name.Name :=
  ⟨validOneByteCodes.map validOneByteHole, by
    have : validOneByteCodes.length = 123 := by decide
    rw [List.length_map, this]; decide⟩

private def holes122 : alloc.vec.Vec name.Name :=
  ⟨(validOneByteCodes.take 122).map validOneByteHole, by
    have : (validOneByteCodes.take 122).length = 122 := by decide
    rw [List.length_map, this]; decide⟩

kernel_reduction open_id_budget_zero_exhaustion :
    (domain.Region.intersects ⟨scopeA, holes122⟩ patSuffix65532,
      domain.Region.intersects ⟨scopeA, holes123⟩ patSuffix65532) =
    (.ok true, .ok false)

#print axioms segment_limit
#print axioms refusal_order
#print axioms byte_limit_minus_one
#print axioms byte_limit
#print axioms byte_limit_plus_one
#print axioms fixed_suffix_boundary
#print axioms open_id_budget_zero_exhaustion
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations
  #[``name.Name.from_bytes, ``domain.Pattern.reaches, ``domain.Region.intersects,
    ``byteBoundaryInput, ``byteBoundaryPath])
#reduce (implicits := true) name.Name.from_bytes (input [97,47,195,169])
#reduce (implicits := true) name.Name.from_bytes (withDelimiters 256 (input [46]).val)
set_option maxRecDepth 2000000 in
#reduce (implicits := true) name.Name.from_bytes (repeatedAscii 65537)

end Checks

end AuthzProof.NameParse
