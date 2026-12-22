module
public import AuthzProof.RawJsonTokens
public import AuthzProof.RawJsonChars

/-! The string loop carries a decoded prefix. Its remaining obligation is
    the character grammar followed by UTF-8 validation of the whole text. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.JsonRules
open Triple JsonText

def Characters (l : Bytes) (out : Bytes) (t : Str) (rest : Bytes) : Prop :=
  ∃ tail, Chars l tail rest ∧ t.bytes.val.map UScalar.val = out.map UScalar.val ++ tail ∧ Utf8Valid t.bytes.val

theorem Characters.shift {l next out newer : Bytes} {head : List Nat}
    (move : MoreChars l head next) (update : newer.map UScalar.val = out.map UScalar.val ++ head)
    (text : Str) (rest : Bytes) :
    Characters l out text rest ↔ Characters next newer text rest := by
  constructor
  · rintro ⟨decoded, read, meaning, valid⟩
    obtain ⟨tail, h, rfl⟩ := (move _ _).mp read
    exact ⟨tail, h, by rwa [update, List.append_assoc], valid⟩
  · rintro ⟨tail, read, meaning, valid⟩
    exact ⟨head ++ tail, (move _ _).mpr ⟨tail, read, rfl⟩,
      by rwa [update, List.append_assoc] at meaning, valid⟩

private theorem same_bytes {a b : Bytes} (h : a.map UScalar.val = b.map UScalar.val) : a = b :=
  (List.map_inj_right (fun _ _ => UScalar.val_inj)).mp h

theorem characters_close {q : Std.U8} {l out : Bytes} (quote : q.val = 34) (text : Str) (rest : Bytes) :
    Characters (q :: l) out text rest ↔ text.bytes.val = out ∧ Utf8Valid out ∧ rest = l := by
  constructor
  · rintro ⟨tail, read, meaning, valid⟩
    obtain ⟨rfl, rfl⟩ := (chars_close quote).mp read
    rw [List.append_nil] at meaning
    exact ⟨same_bytes meaning, same_bytes meaning ▸ valid, rfl⟩
  · rintro ⟨eq, valid, rfl⟩
    exact ⟨[], .close quote, by simp [eq], eq ▸ valid⟩

def StringEnd (P : Str → Bytes → Prop) (bytes : Bytes) :
    core.result.Result (Std.Usize × Str) json.Error → Prop
  | .Ok (j, t) => ∀ text rest, P text rest ↔ text = t ∧ rest = bytes.drop j.val
  | .Err _ => ∀ text rest, ¬ P text rest

theorem StringEnd.congr {P Q : Str → Bytes → Prop} {bytes : Bytes} {r}
    (same : ∀ t rest, P t rest ↔ Q t rest) (h : StringEnd Q bytes r) : StringEnd P bytes r := by
  cases r with
  | Ok p => exact fun text rest => (same text rest).trans (h text rest)
  | Err e => exact fun text rest p => h text rest ((same text rest).mp p)

theorem StringEnd.barren {l out bytes : Bytes} {e : json.Error} (bad : NoChars l) :
    StringEnd (Characters l out) bytes (.Err e) := fun _ _ ⟨_, read, _⟩ => bad _ _ read

theorem StringEnd.closed {q : Std.U8} {bytes l out : Bytes} {j : Std.Usize} {t : Str}
    (quote : q.val = 34) (stop : bytes.drop j.val = l) (copied : t.bytes.val = out) (valid : Utf8Valid out) :
    StringEnd (Characters (q :: l) out) bytes (.Ok (j, t)) := fun text rest => by
  rw [characters_close quote, stop]
  refine ⟨fun ⟨same, _, eq⟩ => ⟨?_, eq⟩, fun ⟨rfl, eq⟩ => ⟨copied, valid, eq⟩⟩
  cases text; cases t
  cases Slice.val_inj (same.trans copied.symm)
  rfl

theorem StringEnd.invalid {q : Std.U8} {l out bytes : Bytes} {e : json.Error}
    (quote : q.val = 34) (invalid : ¬ Utf8Valid out) :
    StringEnd (Characters (q :: l) out) bytes (.Err e) :=
  fun text rest h => invalid ((characters_close quote text rest).mp h).2.1

private theorem hex4_forces_suffix {l : Bytes} {i n : Nat}
    (no : ¬ Hex4 (l.drop i) n (l.drop (i + 4))) (rest : Bytes) :
    ¬ Hex4 (l.drop i) n rest :=
  fun h => no (h.offset ▸ h)

private theorem after_slash {l : Bytes} {i j : Nat} {b : Std.U8} (head : l[i]? = some b)
    (step : j = i + 1) : l.drop i = b :: l.drop j :=
  step ▸ cons_at head

private theorem after_escape {l : Bytes} {i j k : Nat} {b e : Std.U8} (head : l[i]? = some b)
    (esc : l[j]? = some e) (step : j = i + 1) (next : k = j + 1) :
    l.drop i = b :: e :: l.drop k := by rw [after_slash head step, after_slash esc next]

private theorem escaped_cont {l : Bytes} {i j k : Nat} {b e a : Std.U8}
    (head : l[i]? = some b) (esc : l[j]? = some e) (step : j = i + 1) (next : k = j + 1)
    (slash : b.val = 92) (decoded : Escape e a.val) {out newer : Bytes} (added : newer = out ++ [a]) :
    ∀ text rest, Characters (l.drop i) out text rest ↔ Characters (l.drop k) newer text rest := by
  rw [after_escape head esc step next]
  exact Characters.shift (chars_escape slash decoded) (by simp [added])

private theorem plain_cont {l : Bytes} {i j : Nat} {b : Std.U8} (head : l[i]? = some b)
    (step : j = i + 1) (normal : 32 ≤ b.val) (quote : b.val ≠ 34) (slash : b.val ≠ 92)
    {out newer : Bytes} (added : newer = out ++ [b]) :
    ∀ text rest, Characters (l.drop i) out text rest ↔ Characters (l.drop j) newer text rest := by
  rw [after_slash head step]
  exact Characters.shift (chars_plain normal quote slash) (by simp [added])

private theorem single_hex_cont {l : Bytes} {i j k m : Nat} {b e : Std.U8} {code : Nat}
    (head : l[i]? = some b) (esc : l[j]? = some e) (step : j = i + 1) (next : k = j + 1)
    (slash : b.val = 92) (unicode : e.val = 117) (four : m = k + 4)
    (hex : Hex4 (l.drop k) code (l.drop (k + 4))) (scalar : ¬ (0xD800 ≤ code ∧ code ≤ 0xDFFF))
    {out newer : Bytes} (added : newer.map UScalar.val = out.map UScalar.val ++ utf8 code) :
    ∀ text rest, Characters (l.drop i) out text rest ↔ Characters (l.drop m) newer text rest := by
  rw [after_escape head esc step next, four]
  exact Characters.shift (chars_unicode slash unicode hex scalar) added

private theorem pair_hex_cont {l : Bytes} {i j k m n o p : Nat} {b e s u : Std.U8} {code lo : Nat}
    (head : l[i]? = some b) (esc : l[j]? = some e) (step : j = i + 1) (next : k = j + 1)
    (slash : b.val = 92) (unicode : e.val = 117) (four : m = k + 4)
    (hex : Hex4 (l.drop k) code (l.drop (k + 4))) (high : 0xD800 ≤ code ∧ code ≤ 0xDBFF)
    (head' : l[m]? = some s) (esc' : l[n]? = some u) (step' : n = m + 1) (next' : o = n + 1)
    (slash' : s.val = 92) (unicode' : u.val = 117) (stop : p = o + 4)
    (lowHex : Hex4 (l.drop o) lo (l.drop (o + 4))) (low : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
    {out newer : Bytes}
    (added : newer.map UScalar.val = out.map UScalar.val ++ utf8 (0x10000 + (code - 0xD800) * 1024 + (lo - 0xDC00))) :
    ∀ text rest, Characters (l.drop i) out text rest ↔ Characters (l.drop p) newer text rest := by
  rw [after_escape head esc step next, stop]
  have suffix : l.drop (k + 4) = s :: u :: l.drop o := four ▸ after_escape head' esc' step' next'
  exact Characters.shift (chars_pair slash unicode hex high suffix slash' unicode' lowHex low) added

private def StringStep (bytes : Bytes) (i : Nat) (out : Bytes) :
    ControlFlow (Std.Usize × alloc.vec.Vec Std.U8) (core.result.Result (Std.Usize × Str) json.Error) → Prop
  | .cont (j, newer) => i < j.val ∧ j.val ≤ bytes.length ∧ newer.val.length ≤ j.val ∧
      ∀ text rest, Characters (bytes.drop i) out text rest ↔ Characters (bytes.drop j.val) newer.val text rest
  | .done r => StringEnd (Characters (bytes.drop i) out) bytes r

private theorem utf8_length_le (n : Nat) : (utf8 n).length ≤ 4 := by
  unfold utf8
  split <;> (try split) <;> (try split) <;> simp

private theorem append_width {out newer : Bytes} {n : Nat}
    (h : newer.map UScalar.val = out.map UScalar.val ++ utf8 n) : newer.length ≤ out.length + 4 := by
  have size := congrArg List.length h
  simp only [List.length_map, List.length_append] at size
  have := utf8_length_le n
  omega

private theorem bne_no {a b : Std.U8} (h : ¬(a != b) = true) : a.val = b.val :=
  congrArg UScalar.val (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h))

private theorem bne_yes {a : Std.U8} {n bound} (h : (a != (⟨n, bound⟩ : Std.U8)) = true) :
    a.val ≠ n := val_not (bne_iff_ne.mp h)

private theorem no_low_pair {bytes : Bytes} {b e s u : Std.U8} {i j : Nat} {hi : Nat}
    (quote : b.val = 92) (mark : e.val = 117) (four : Hex4 (bytes.drop i) hi (bytes.drop (i + 4)))
    (high : 55296 ≤ hi ∧ hi ≤ 56319) (part : bytes.drop (i + 4) = s :: u :: bytes.drop j)
    (unpaired : ∀ lo m, Hex4 (bytes.drop j) lo m → 56320 ≤ lo → lo ≤ 57343 → False) :
    NoChars (b :: e :: bytes.drop i) := by
  refine no_chars_pair quote mark four high ?_
  intro s' u' tail lo m pair slash' uMark read loMin loMax
  rw [part, List.cons.injEq, List.cons.injEq] at pair
  exact unpaired _ _ (pair.2.2.symm ▸ read) loMin loMax

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem str_step (bytes : Slice Std.U8) (pos : Std.Usize) (out : alloc.vec.Vec Std.U8) :
    ⦃⌜Short bytes ∧ pos.val ≤ bytes.val.length ∧ out.val.length ≤ pos.val⌝⦄
    json.parse_string_loop.body bytes pos out
    ⦃⇓ r => ⌜StringStep bytes.val pos.val out.val r⌝⦄ := by
  unfold json.parse_string_loop.body
  mvcgen [-JsonText.hex4_spec, -JsonText.push_utf8_spec, hex4_exact, push_utf8_exact]
  all_goals try solve | grind [u32_size]
  all_goals try simp only [StringStep]
  case vc8 =>
    rename_i b quote normal slash read newer add j advance
    refine ⟨by grind, by grind, by grind, plain_cont read advance (by grind) (val_not quote) (bne_yes slash) add⟩
  case vc14 | vc16 | vc18 | vc20 | vc22 | vc24 | vc26 | vc28 =>
    all_goals
      rename_i b _ _ slash read j _ _ advance e esc k _ matched advance' newer add
      refine ⟨by grind, by grind, by grind, escaped_cont read esc advance advance' (bne_no slash) ?_ add⟩
      have := val_of matched
      simp [Escape, this]
  case vc31 =>
    rename_i b _ _ slash read j _ _ step e esc k _ literal next r spec n yes m lo hi advance
    have ok : r = .Ok n := by cases r <;> simp_all
    rw [ok] at spec
    have hex := spec.2.2 n.val |>.mpr rfl
    rw [after_escape read esc step next]
    exact StringEnd.barren (no_chars_low (bne_no slash) (val_of literal) hex ⟨lo, hi⟩)
  case vc52 =>
    rename_i b _ _ slash read j _ _ step e esc k _ literal next r spec n yes m _ _ _ _ advance newer add
    have ok : r = .Ok n := by cases r <;> simp_all
    rw [ok] at spec
    have hex := spec.2.2 n.val |>.mpr rfl
    have size := append_width add
    refine ⟨by grind, by grind, by grind, ?_⟩
    exact single_hex_cont read esc step next (bne_no slash) (val_of literal) advance hex (by grind) add
  case vc77 =>
    rename_i b _ _ slash read j _ _ step e esc k _ literal next r spec n yes m _ _ advance newer add
    have ok : r = .Ok n := by cases r <;> simp_all
    rw [ok] at spec
    have hex := spec.2.2 n.val |>.mpr rfl
    have size := append_width add
    refine ⟨by grind, by grind, by grind, ?_⟩
    exact single_hex_cont read esc step next (bne_no slash) (val_of literal) advance hex (by grind) add
  case vc56 =>
    rename_i b _ _ slash read j _ _ step e esc k _ literal next r spec n yes m _ ge le advance p _ beyond stop
    have ok : r = .Ok n := by cases r <;> simp_all
    rw [ok] at spec
    have hex := spec.2.2 n.val |>.mpr rfl
    rw [after_escape read esc step next]
    apply StringEnd.barren
    refine no_chars_pair (bne_no slash) (val_of literal) hex ⟨ge, le⟩ ?_
    intro s v tail lo rest spelling slash' u' low loMin loMax
    have width := low.length
    have room := congrArg List.length spelling
    simp at room
    grind
  case vc58 =>
    rename_i b _ _ slash read j _ _ step e esc k _ literal next r spec n yes m _ ge le advance p _ _ _ s wrong readS
    have ok : r = .Ok n := by cases r <;> simp_all
    rw [ok] at spec
    have hex := spec.2.2 n.val |>.mpr rfl
    rw [after_escape read esc step next]
    apply StringEnd.barren
    refine no_chars_pair (bne_no slash) (val_of literal) hex ⟨ge, le⟩ ?_
    intro s' v tail lo rest spelling slash' u' low loMin loMax
    rw [← advance, cons_at readS] at spelling
    exact bne_yes wrong ((List.cons.inj spelling).1.symm ▸ slash')
  case vc61 =>
    rename_i b _ _ slash read j _ _ step e esc k _ literal next r spec n yes m _ ge le advance
      p _ _ _ s _ readS uPos one u wrong readU
    have ok : r = .Ok n := by cases r <;> simp_all
    rw [ok] at spec
    have hex := spec.2.2 n.val |>.mpr rfl
    rw [after_escape read esc step next]
    apply StringEnd.barren
    refine no_chars_pair (bne_no slash) (val_of literal) hex ⟨ge, le⟩ ?_
    intro s' v tail lo rest spelling slash' u' low loMin loMax
    rw [← advance, after_slash readS one, cons_at readU] at spelling
    exact bne_yes wrong ((List.cons.inj (List.cons.inj spelling).2).1.symm ▸ u')
  case vc64 =>
    rename_i b _ _ slash read j _ _ step e esc k _ literal next r spec n yes m _ ge le advance
      p _ _ _ s _ readS uPos one u _ readU lowPos two rLow specLow low yesLow outOfRange
    have ok : r = .Ok n := by cases r <;> simp_all
    have okLow : rLow = .Ok low := by cases rLow <;> simp_all
    rw [ok] at spec
    rw [okLow] at specLow
    have high := spec.2.2 n.val |>.mpr rfl
    have lowDigits := specLow.2.2 low.val |>.mpr rfl
    have pair := after_escape readS readU one (by omega : lowPos.val = uPos.val + 1)
    rw [advance] at pair
    rw [after_escape read esc step next]
    exact StringEnd.barren (no_low_pair (bne_no slash) (val_of literal) high ⟨ge, le⟩ pair
      (fun _ _ hd lmin _ => by have := (lowDigits.unique hd).1; grind))
  case vc65 =>
    rename_i b _ _ slash read j _ _ step e esc k _ literal next r spec n yes m _ ge le advance
      p _ _ _ s _ readS uPos one u _ readU lowPos two rLow specLow low yesLow _ outOfRange
    have ok : r = .Ok n := by cases r <;> simp_all
    have okLow : rLow = .Ok low := by cases rLow <;> simp_all
    rw [ok] at spec
    rw [okLow] at specLow
    have high := spec.2.2 n.val |>.mpr rfl
    have lowDigits := specLow.2.2 low.val |>.mpr rfl
    have pair := after_escape readS readU one (by omega : lowPos.val = uPos.val + 1)
    rw [advance] at pair
    rw [after_escape read esc step next]
    exact StringEnd.barren (no_low_pair (bne_no slash) (val_of literal) high ⟨ge, le⟩ pair
      (fun _ _ hd _ lmax => by have := (lowDigits.unique hd).1; grind))
  case vc72 =>
    rename_i b _ _ slash read j _ _ step e esc k _ literal next r spec n yes m _ ge le advance
      p _ within endPos s slash' readS uPos one u mark' readU lowPos two rLow specLow low yesLow
      loMin loMax delta deltaEq scale scaleEq base baseEq sub subEq code codeEq newer add
    have ok : r = .Ok n := by cases r <;> simp_all
    have okLow : rLow = .Ok low := by cases rLow <;> simp_all
    rw [ok] at spec
    rw [okLow] at specLow
    have highDigits := spec.2.2 n.val |>.mpr rfl
    have lowDigits := specLow.2.2 low.val |>.mpr rfl
    have size := append_width add
    have codepoint : code.val = 0x10000 + (n.val - 0xD800) * 1024 + (low.val - 0xDC00) := by omega
    rw [codepoint] at add
    refine ⟨by grind, by grind, by grind, ?_⟩
    exact pair_hex_cont read esc step next (bne_no slash) (val_of literal) advance highDigits ⟨ge, le⟩
      readS readU one (by omega) (bne_no slash') (bne_no mark') (by omega) lowDigits
      ⟨Nat.le_of_not_gt loMin, Nat.le_of_not_gt loMax⟩ add
  case vc73 =>
    rename_i b _ _ slash read j _ _ step e esc k _ literal next r spec n yes m _ ge le advance
      p _ _ _ s _ readS uPos one u _ readU lowPos two rLow specLow residual no
    cases residual with
    | Ok impossible => cases impossible
    | Err eLow =>
      have ok : r = .Ok n := by cases r <;> simp_all
      have errLow : rLow = .Err eLow := by cases rLow <;> simp_all
      rw [ok] at spec
      rw [errLow] at specLow
      have high := spec.2.2 n.val |>.mpr rfl
      have pair := after_escape readS readU one (by omega : lowPos.val = uPos.val + 1)
      rw [advance] at pair
      rw [after_escape read esc step next]
      exact StringEnd.barren (no_low_pair (bne_no slash) (val_of literal) high ⟨ge, le⟩ pair
        (fun l r hd _ _ => hex4_forces_suffix (specLow l) r hd))
  case vc78 =>
    rename_i b _ _ slash read j _ _ step e esc k _ literal next r spec residual no
    cases residual with
    | Ok impossible => cases impossible
    | Err eCode =>
      have err : r = .Err eCode := by cases r <;> simp_all
      rw [err] at spec
      rw [after_escape read esc step next]
      exact StringEnd.barren (no_chars_hex (bne_no slash) (val_of literal)
        (fun n rest => hex4_forces_suffix (spec n) rest))
  case vc79 =>
    rename_i b _ _ slash read j _ _ step e esc k _ n34 n92 n47 n98 n102 n110 n114 n116 n117 same next
    rw [after_escape read esc step next]
    apply StringEnd.barren
    have other := val_never n117
    have invalid (val) : ¬Escape e val := by
      have a := val_never n34
      have b := val_never n92
      have c := val_never n47
      have d := val_never n98
      have f := val_never n102
      have g := val_never n110
      have h := val_never n114
      have j := val_never n116
      rw [same]
      simp [Escape, a, b, c, d, f, g, h, j]
    exact no_chars_escape (bne_no slash) (by rwa [same]) invalid
  all_goals try solve
    | (rw [cons_at ‹bytes.val[pos.val]? = some _›]
       exact StringEnd.closed (by grind) (by grind) (by grind) (by grind))
    | (rw [cons_at ‹bytes.val[pos.val]? = some _›]
       exact StringEnd.invalid (by grind) (by grind))
    | (rw [cons_at ‹bytes.val[pos.val]? = some _›]
       exact StringEnd.barren (no_chars_control (by grind)))
    | (rw [off_end (l := bytes.val) (i := pos.val) (by grind)]
       exact StringEnd.barren no_chars_end)
    | (apply StringEnd.barren
       rw [cons_at ‹bytes.val[pos.val]? = some _›, List.drop_eq_nil_iff.mpr (by grind : bytes.val.length ≤ pos.val + 1)]
       exact no_chars_slash (by grind))

private theorem string_loop_exact (bytes : Slice Std.U8) (start : Std.Usize) (out : alloc.vec.Vec Std.U8)
    (short : Short bytes) (inside : start.val ≤ bytes.val.length) (fits : out.val.length ≤ start.val) :
    ⦃⌜True⌝⦄ json.parse_string_loop bytes start out
    ⦃⇓ r => ⌜StringEnd (Characters (bytes.val.drop start.val) out.val) bytes.val r⌝⦄ :=
  loop_total (body := fun (s : Std.Usize × alloc.vec.Vec Std.U8) => json.parse_string_loop.body bytes s.1 s.2)
    (fun s => s.1.val ≤ bytes.val.length ∧ s.2.val.length ≤ s.1.val ∧
      ∀ t rest, Characters (bytes.val.drop start.val) out.val t rest ↔ Characters (bytes.val.drop s.1.val) s.2.val t rest)
    (fun s => bytes.val.length - s.1.val)
    (fun r => StringEnd (Characters (bytes.val.drop start.val) out.val) bytes.val r)
    (by
      rintro ⟨i, acc⟩ ⟨within, fits, inv⟩
      refine total_iff.mpr fun _ => ?_
      obtain ⟨r, eq, step⟩ := total (str_step bytes i acc) ⟨short, within, fits⟩
      refine ⟨r, eq, ?_⟩
      cases r with
      | done r => exact StringEnd.congr inv step
      | cont next =>
        obtain ⟨on, safe, fits, remains⟩ := step
        exact ⟨⟨safe, fits, fun t rest => (inv t rest).trans (remains t rest)⟩, by dsimp; omega⟩)
    (start, out) ⟨inside, fits, fun _ _ => Iff.rfl⟩
    (by dsimp only [LoopBound.steps]; have := bytes.bound; omega)

theorem quoted_nonquote {b : Std.U8} {l : Bytes} {t : Str} {rest}
    (notQuote : b.val ≠ 34) : ¬ Quoted (b :: l) t rest := by
  rintro ⟨q, inside, eq, quote, chars, valid⟩
  exact notQuote ((List.cons.inj eq).1.symm ▸ quote)

private theorem quoted_chars {b : Std.U8} {l : Bytes} (quote : b.val = 34) (t : Str) (rest : Bytes) :
    Quoted (b :: l) t rest ↔ Characters l [] t rest := by
  constructor
  · rintro ⟨q, inside, eq, _, chars, valid⟩
    cases eq
    exact ⟨_, chars, rfl, valid⟩
  · rintro ⟨_, chars, eq, valid⟩
    exact ⟨b, l, rfl, quote, by simpa [eq] using chars, valid⟩

/-- String recognition, including the exact decoded bytes and remaining input. -/
theorem quoted_exact (bytes : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜Short bytes ∧ start.val ≤ bytes.val.length⌝⦄ json.parse_string bytes start
    ⦃⇓ r => ⌜StringEnd (Quoted (bytes.val.drop start.val)) bytes.val r⌝⦄ := by
  unfold json.parse_string
  mvcgen [string_loop_exact]
  all_goals try solve | grind
  all_goals solve
    | (rw [off_end (l := bytes.val) (i := start.val) (by grind)]
       rintro t rest ⟨_, _, eq, _⟩
       cases eq)
    | (rw [cons_at ‹bytes.val[start.val]? = some _›]
       exact fun _ _ => quoted_nonquote (bne_yes (by assumption)))
    | (rename_i b neq read j step r
       intro outcome
       apply StringEnd.congr _ outcome
       rw [after_slash read step]
       exact quoted_chars (bne_no neq))

end AuthzProof.JsonRules
