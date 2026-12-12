import Lean

/-!
Structural RFC 3339 timestamp parsing for receipt clocks.

This mirrors the normative reference `parseExpireTime` in `index.html` exactly:
a fixed-width `dddd-dd-ddTdd:dd:dd` base, an optional 1-9 digit fraction, a `Z`
or `±dd:dd` zone, the reference leap-year table and field bounds, ECMAScript
`Date.parse` millisecond semantics (proleptic Gregorian days, fraction
truncation, offset subtraction), and the non-negative receipt-clock guard.

Everything operates on `List Char` with structural recursion only, so the
kernel can reduce it; `Nat` division appears only inside the days-from-civil
formula, where it reduces on closed numerals.
-/

namespace Authz

namespace Timestamp

/-- Parse exactly `n` ASCII digits into a numeral, most significant first. -/
def fixedNatAux (acc : Nat) : Nat → List Char → Option (Nat × List Char)
  | 0, cs => some (acc, cs)
  | _ + 1, [] => none
  | n + 1, c :: cs =>
    if c.isDigit then fixedNatAux (acc * 10 + (c.toNat - '0'.toNat)) n cs else none

/-- Parse exactly `n` ASCII digits. -/
def fixedNat (n : Nat) (cs : List Char) : Option (Nat × List Char) := fixedNatAux 0 n cs

/-- Expect one specific character. -/
def expect (c : Char) : List Char → Option (List Char)
  | [] => none
  | d :: ds => if d = c then some ds else none

/-- Milliseconds contributed by the fraction digits: the first three digits,
zero-padded (ECMAScript truncates the fraction to milliseconds). -/
def fractionMs (ds : List Char) : Nat :=
  ((ds ++ ['0', '0']).take 3).foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

/-- Parse an optional `.d{1,9}` fraction and return its milliseconds. -/
def fraction : List Char → Option (Nat × List Char)
  | [] => some (0, [])
  | '.' :: rest =>
    let ds := rest.takeWhile Char.isDigit
    if ds.isEmpty || 9 < ds.length then none
    else some (fractionMs ds, rest.drop ds.length)
  | cs => some (0, cs)

/-- Parse the zone designator and return the UTC offset in milliseconds
(positive east of Greenwich, so it is subtracted from the local time). -/
def zone : List Char → Option (Int × List Char)
  | 'Z' :: rest => some (0, rest)
  | sign :: rest =>
    if sign = '+' || sign = '-' then
      match fixedNat 2 rest with
      | some (oh, ':' :: rest) =>
        match fixedNat 2 rest with
        | some (om, rest) =>
          if oh ≤ 23 && om ≤ 59 then
            let off : Int := (oh * 60 + om : Nat) * 60000
            some (if sign = '+' then off else -off, rest)
          else none
        | none => none
      | _ => none
    else none
  | _ => none

/-- Days from 1970-01-01 in the proleptic Gregorian calendar, for a valid
year-month-day with `1 ≤ year` (Howard Hinnant's days-from-civil). -/
def daysFromCivil (year month day : Nat) : Int :=
  let y := year - if month ≤ 2 then 1 else 0
  let era := y / 400
  let yoe := y % 400
  let mp := if month > 2 then month - 3 else month + 9
  let doy := (153 * mp + 2) / 5 + day - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  (era * 146097 + doe : Int) - 719468

/-- Parse one RFC 3339 timestamp with the reference grammar and clock rules. -/
def parse (cs : List Char) : Option Nat := do
  let (year, cs) ← fixedNat 4 cs
  let cs ← expect '-' cs
  let (month, cs) ← fixedNat 2 cs
  let cs ← expect '-' cs
  let (day, cs) ← fixedNat 2 cs
  let cs ← expect 'T' cs
  let (hour, cs) ← fixedNat 2 cs
  let cs ← expect ':' cs
  let (minute, cs) ← fixedNat 2 cs
  let cs ← expect ':' cs
  let (second, cs) ← fixedNat 2 cs
  let (ms, cs) ← fraction cs
  let (offsetMs, cs) ← zone cs
  guard cs.isEmpty
  let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
  let days := [31, if leap then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
  guard (year != 0 && 1 ≤ month && month ≤ 12 && 1 ≤ day && day ≤ days.getD (month - 1) 0 &&
    hour ≤ 23 && minute ≤ 59 && second ≤ 59)
  let total : Int :=
    ((daysFromCivil year month day * 24 + (hour : Int)) * 60 + (minute : Int)) * 60 * 1000 +
      (second : Int) * 1000 + (ms : Int) - offsetMs
  guard (0 ≤ total)
  return total.toNat

end Timestamp

end Authz
