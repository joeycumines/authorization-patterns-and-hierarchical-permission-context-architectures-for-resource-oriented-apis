import Generated
import Lean
import Suite
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit

/-! §4.1. JSON text is read by the grammar of RFC 8259 before the type of any field is known. A number keeps its
    spelling, and an object keeps the order of its members and their duplicates. A value is stored before what contains
    it, so the root comes last. Text that the grammar excludes is refused, and so is a string that no Unicode text
    spells, or a document over a limit. -/
open Aeneas.Bounded authz
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
namespace JsonCheck

def node (n : Nat) : Std.Usize := UScalar.wrap .Usize n
def bytes (xs : List Nat) (small : xs.length < 200 := by decide) : Slice Std.U8 :=
  ⟨xs.map (UScalar.wrap .U8),by rw [List.length_map]; exact Nat.lt_trans small (by decide)⟩

kernel_reduction document : json.parse b%" {\"a\" : [null,true, false\t,-0.50E+2\n,\"x\"],\r\"a\":{ } } " false =
  .ok (.Ok ⟨⟨[.Null,.Bool true,.Bool false,.Number b%"-0.50E+2",.String t%"x",
    .Array ⟨[node 0,node 1,node 2,node 3,node 4],by decide⟩,.Object ⟨[],by decide⟩,
    .Object ⟨[(t%"a",node 5),(t%"a",node 6)],by decide⟩],by decide⟩,node 7⟩)

-- Every escape, and one character from each length of UTF-8. The last is a surrogate pair, U+1F600.
kernel_reduction escapes : json.parse b%"\"\\\"\\\\\\/\\b\\f\\n\\r\\t\\u0041\\u00e9\\u20AC\\ud83d\\uDE00\"" false =
  .ok (.Ok ⟨⟨[.String ⟨bytes [0x22,0x5c,0x2f,8,12,10,13,9,0x41,0xc3,0xa9,0xe2,0x82,0xac,0xf0,0x9f,0x98,0x80]⟩],by decide⟩,node 0⟩)

/-- Whether each text is a document. -/
def documents (texts : List (Slice Std.U8)) : Result (List Bool) :=
  texts.mapM fun text => do match ← json.parse text false with | .Ok _ => return true | .Err _ => return false

kernel_reduction read : documents [
  b%"0",b%"-0",b%"10",b%"1.05",b%"1e0",b%"1E-07",b%"\"\"",b%"[]",b%"{}",b%"[[],{}]",b%"{\"\":0}",b%" \t\r\n0 \t\r\n",
  b%"\"\\u0000\"",bytes [34,0x7f,34],bytes [34,0xc3,0xa9,34]] = .ok (List.replicate 15 true)

kernel_reduction refused : documents [
  -- Numbers.
  b%"01",b%"-",b%"+1",b%".5",b%"1.",b%"1e",b%"1e+",b%"-01",b%"0x1",b%"NaN",b%"Infinity",
  -- Strings: open, a raw control character, bytes that are not UTF-8, unknown and short escapes, half a surrogate pair.
  b%"\"",b%"\"a",b%"'a'",bytes [34,0x1f,34],bytes [34,0xff,34],bytes [34,0xed,0xa0,0x80,34],
  bytes [34,0xc3,34],bytes [34,0xc0,0xaf,34],bytes [34,0xf4,0x90,0x80,0x80,34],
  b%"\"\\",b%"\"\\x\"",b%"\"\\u12\"",b%"\"\\u12g4\"",b%"\"\\ud83d\"",b%"\"\\ude00\"",b%"\"\\ud83d\\u0041\"",b%"\"\\ud83dx\"",
  -- Structure.
  b%"",b%" ",b%"nul",b%"True",b%"0 0",b%"[",b%"[0",b%"[0,]",b%"[,0]",b%"[0 0]",b%"]",b%"[}",
  b%"{",b%"{\"a\"}",b%"{\"a\":}",b%"{\"a\":0,}",b%"{a:0}",b%"{0:0}",b%"{\"a\":0 \"b\":0}",b%"{\"a\":0]",b%"/**/0",
  bytes [0xef,0xbb,0xbf,48],bytes [48,0]] = .ok (List.replicate 51 false)

/-- `depth` arrays, or objects, inside each other. -/
def arrays (depth : Nat) (small : depth < 100 := by decide) : Slice Std.U8 :=
  ⟨List.replicate depth ⟨91,by decide⟩ ++ List.replicate depth ⟨93,by decide⟩,by
    rw [List.length_append,List.length_replicate,List.length_replicate]; exact Nat.lt_trans (by omega : _ < 200) (by decide)⟩
def objects (depth : Nat) (small : depth < 100 := by decide) : Slice Std.U8 :=
  ⟨(List.replicate depth (b%"{\"a\":").val).flatten ++ ⟨48,by decide⟩ :: List.replicate depth ⟨125,by decide⟩,by
    have five : (b%"{\"a\":").val.length = 5 := rfl
    simp only [List.length_append,List.length_flatten,List.map_replicate,five,List.sum_replicate_nat,List.length_cons,List.length_replicate]
    exact Nat.lt_trans (by omega : _ < 700) (by decide)⟩
/-- How many values a document holds, or why it was refused. -/
def size (text : Slice Std.U8) : Result (core.result.Result Nat json.Error) := do
  match ← json.parse text false with | .Ok doc => return .Ok doc.nodes.val.length | .Err e => return .Err e

-- 64 containers may be open at once.
kernel_reduction depth : [arrays 64,objects 64,arrays 65,objects 65].mapM size =
  .ok [.Ok 64,.Ok 65,.Err .TooDeep,.Err .TooDeep]

/-! What a string or number means depends on the type of its field. Each table ends at the bounds of its type. -/

def values {α} (read : Slice Std.U8 → Result (core.result.Result α wire.DecodeError)) (texts : List (Slice Std.U8)) : Result (List (Option α)) :=
  texts.mapM fun text => do match ← read text with | .Ok v => return some v | .Err _ => return none
def whole (width : Nat) (unsigned : Bool) (texts : List (Slice Std.U8)) : Result (List (Option Nat)) := do
  return (← values (json.scalar.parse_integer · (UScalar.wrap .U8 width) unsigned) texts).map (·.map (·.val))
def times (read : Slice Std.U8 → Result (core.result.Result (Std.I64 × Std.I64) wire.DecodeError)) (texts : List (Slice Std.U8)) :
    Result (List (Option (Int × Int))) := do
  return (← values read texts).map (·.map fun (s,n) => (s.val,n.val))

-- An exponent or a fraction may spell a whole number, however long. A negative one is given in two's complement.
kernel_reduction signed : [32,64].mapM (whole · false [
  b%"0",b%"-0",b%"1e2",b%"1.0",b%"1200E-2",b%"100000000000000000000000000000e-29",b%"0e99999999999999999999",b%"-1",
  b%"2147483647",b%"2147483648",b%"-2147483648",b%"-2147483649",b%"9223372036854775807",b%"9223372036854775808",
  b%"-9223372036854775808",b%"-9223372036854775809",b%"1.5",b%"1e-1",b%"1e99999999999999999999",b%"01",b%"+1",b%" 1",b%"1 ",b%"0x1",b%""]) =
  .ok [
    [some 0,some 0,some 100,some 1,some 12,some 1,some 0,some 4294967295,some 2147483647,none,some 2147483648] ++ List.replicate 14 none,
    [some 0,some 0,some 100,some 1,some 12,some 1,some 0,some 18446744073709551615,some 2147483647,some 2147483648,some 18446744071562067968,
      some 18446744071562067967,some 9223372036854775807,none,some 9223372036854775808] ++ List.replicate 10 none]
kernel_reduction unsigned : [32,64].mapM (whole · true [
  b%"4294967295",b%"4294967296",b%"18446744073709551615",b%"18446744073709551616",b%"1e19",b%"1e20",b%"-1",b%"-0"]) =
  .ok [[some 4294967295,none,none,none,none,none,none,some 0],
    [some 4294967295,some 4294967296,some 18446744073709551615,none,some 10000000000000000000,none,none,some 0]]

/-- Whether a number that a double can hold is other than its default. -/
def doubles : List json.Value → Result (List (Option Bool)) := List.mapM fun v => do
  match ← request.json.validate_float v with | .Ok set => return some set | .Err _ => return none
kernel_reduction floats : doubles [
  .Number b%"0",.Number b%"0.0e9",.Number b%"-0",.Number b%"1e-999999999999",.String t%"0",.String t%"NaN",.String t%"-Infinity",
  .Number b%"1.7976931348623157e308",.Number b%"-17976931348623158E292",.Number b%"1.7976931348623159e308",.Number b%"1e309",
  .String t%"-1e309",.String t%"nan",.String t%"1 ",.String t%"",.Null,.Bool true] =
  .ok ([some false,some false,some true,some true,some false] ++ List.replicate 4 (some true) ++ List.replicate 8 none)

kernel_reduction timestamps : times json.scalar.parse_timestamp [
  b%"0001-01-01T00:00:00Z",b%"9999-12-31T23:59:59.999999999Z",b%"2000-02-29T00:00:00.5Z",b%"1969-12-31T23:59:59.000001Z",
  b%"1970-01-01T00:00:00+01:30",b%"1969-12-31T00:00:00-23:59",
  b%"0001-01-01T00:00:00+00:01",b%"9999-12-31T23:59:59-00:01",b%"0000-01-01T00:00:00Z",b%"1900-02-29T00:00:00Z",b%"2001-04-31T00:00:00Z",
  b%"2001-13-01T00:00:00Z",b%"2001-01-00T00:00:00Z",b%"2001-01-01T24:00:00Z",b%"2001-01-01T00:60:00Z",b%"2001-01-01T00:00:00",
  b%"2001-01-01T00:00:00.Z",b%"2001-01-01T00:00:00.0000000001Z",b%"2001-01-01T00:00:00+0100",b%"2001-01-01T00:00:00Zx",b%"2001-1-1T00:00:00.00Z"] =
  .ok ([some (-62135596800,0),some (253402300799,999999999),some (951782400,500000000),some (-1,1000),some (-5400,0),some (-60,0)] ++ List.replicate 15 none)
kernel_reduction durations : times json.scalar.parse_duration [
  b%"0s",b%"1.5s",b%"-0.5s",b%"315576000000s",b%"-315576000000.000000001s",b%"0.000000001s",
  b%"315576000001s",b%"1",b%"s",b%"-s",b%"1.s",b%"1.0000000000s",b%"1 s",b%"1e2s",b%"--1s"] =
  .ok ([some (0,0),some (1,500000000),some (0,-500000000),some (315576000000,0),some (-315576000000,-1),some (0,1)] ++ List.replicate 9 none)

-- Bytes in either alphabet of base64, with or without padding.
def bytesOf (texts : List (Slice Std.U8)) : Result (List (Option (List Std.U8))) := do
  return (← values request.json.decode_base64 texts).map (·.map (·.val))
kernel_reduction base64 : bytesOf [
  b%"",b%"QUJD",b%"AAEC/w==",b%"AAEC_w",b%"+/8=",b%"-_8",
  b%"Q",b%"QUJDR",b%"QQ=",b%"QUI==",b%"QUJD=",b%"QQ===",b%"Q=Q=",b%"QQ\n",b%"+_8="] =
  .ok ([some [],some (b%"ABC").val,some (bytes [0,1,2,255]).val,some (bytes [0,1,2,255]).val,some (bytes [251,255]).val,some (bytes [251,255]).val] ++
    List.replicate 9 none)

-- A mask is a list of paths in lowerCamelCase. A key in backticks is kept as it is.
def paths (texts : List (Slice Std.U8)) : Result (List (Option (List (List Std.U8)))) := do
  return (← values request.json.parse_field_mask texts).map (·.map (·.val.map (·.val)))
kernel_reduction masks : paths [
  b%"",b%"name",b%"ownerName,parent.displayName",b%"*",b%"labels.`a.B,c`.x",
  b%",",b%"a,",b%"a..b",b%".a",b%"a.",b%"owner_name",b%"labels.`a",b%"a b"] =
  .ok ([some [],some [(b%"name").val],some [(b%"owner_name").val,(b%"parent.display_name").val],some [(b%"*").val],
    some [(b%"labels.`a.B,c`.x").val]] ++ List.replicate 8 none)

#print axioms document
#print axioms escapes
#print axioms read
#print axioms refused
#print axioms depth
#print axioms signed
#print axioms unsigned
#print axioms floats
#print axioms timestamps
#print axioms durations
#print axioms base64
#print axioms masks
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``documents,``size,``whole,``times,``doubles,``bytesOf,``paths])
end JsonCheck
