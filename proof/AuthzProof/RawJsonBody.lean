module
public import AuthzProof.RawJsonResult
public import AuthzProof.RawJsonLeaf
public import AuthzProof.RawJsonString

/-! Each translated parser step preserves the set of possible documents. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.JsonRules
open Triple JsonParse JsonText

private theorem exact_space (bytes : Slice Std.U8) (cursor : Std.Usize) :
    ⦃⌜Short bytes ∧ cursor.val ≤ bytes.val.length⌝⦄ json.skip_space bytes cursor
    ⦃⇓ j => ⌜cursor.val ≤ j.val ∧ j.val ≤ bytes.val.length ∧
      bytes.val.drop j.val = trim (bytes.val.drop cursor.val)⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  obtain ⟨j, eq, on, inside⟩ := total (skip_space_spec bytes cursor) pre
  exact ⟨j, eq, on, inside, (of_ok (space_any bytes cursor) trivial eq).left⟩

private theorem exact_literal (bytes : Slice Std.U8) (cursor : Std.Usize) (lit : Slice Std.U8) :
    ⦃⌜Short bytes ∧ cursor.val ≤ bytes.val.length ∧ lit.val.length ≤ 8⌝⦄
    json.match_literal bytes cursor lit
    ⦃⇓ b => ⌜(b = true ↔ lit.val <+: bytes.val.drop cursor.val) ∧
      (b = true → cursor.val + lit.val.length ≤ bytes.val.length)⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  obtain ⟨b, eq, exact⟩ := total (literal_exact bytes cursor lit) pre
  obtain ⟨_, eq', bound⟩ := total (match_literal_spec bytes cursor lit) pre
  cases eq.symm.trans eq'
  exact ⟨b, eq, exact, bound⟩

private def NumberEnd (bytes : Bytes) (cursor : Nat) (r : core.result.Result Std.Usize json.Error) : Prop :=
  (∀ p, r = .Ok p → cursor < p.val ∧ p.val ≤ bytes.length) ∧
  ∀ rest, Number (bytes.drop cursor) rest ↔ ∃ stop, r = .Ok stop ∧ bytes.drop stop.val = rest

private theorem exact_number (bytes : Slice Std.U8) (cursor : Std.Usize) :
    ⦃⌜cursor.val ≤ bytes.val.length⌝⦄ json.scan_number bytes cursor
    ⦃⇓ r => ⌜NumberEnd bytes.val cursor.val r⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  obtain ⟨r, eq, exact⟩ := RequestJsonParserComplete.number_exact bytes cursor pre
  obtain ⟨_, eq', bound⟩ := JsonScanNumber.scan_number_spec bytes cursor pre
  cases eq.symm.trans eq'
  exact ⟨r, eq, bound, exact⟩

private def QuotedEnd (bytes : Bytes) (cursor : Nat) (r : core.result.Result (Std.Usize × Str) json.Error) : Prop :=
  (∀ p, r = .Ok p → cursor + p.2.bytes.val.length + 2 ≤ p.1.val ∧ p.1.val ≤ bytes.length) ∧
  StringEnd (Quoted (bytes.drop cursor)) bytes r

private theorem exact_quoted (bytes : Slice Std.U8) (cursor : Std.Usize) :
    ⦃⌜Short bytes ∧ cursor.val ≤ bytes.val.length⌝⦄ json.parse_string bytes cursor
    ⦃⇓ r => ⌜QuotedEnd bytes.val cursor.val r⌝⦄ := by
  refine total_iff.mpr fun pre => ?_
  obtain ⟨r, eq, exact⟩ := total (quoted_exact bytes cursor) pre
  obtain ⟨_, eq', bound⟩ := total (parse_string_spec bytes cursor) pre
  cases eq.symm.trans eq'
  exact ⟨r, eq, bound, exact⟩

private theorem no_report {P : json.Document → Prop} {e : json.Error} (bad : ∀ doc, ¬ P doc) :
    Report P (.Err e) := fun doc => ⟨(fun h => by cases h), fun h => (bad doc h).elim⟩

private theorem emit_cont {limit : Nat} {bytes : Bytes} {s : ParserState} {stack : List json.Container}
    {nodes : alloc.vec.Vec json.Value} {i child : Std.Usize} {r} {root}
    (meaning : ∀ doc, Remaining limit bytes s doc ↔ Returns limit stack.reverse (bytes.drop i.val) nodes.val doc)
    (last : child.val + 1 = nodes.val.length) (attach : AttachMeaning stack child r) (ok : r.1 = .Ok root) :
    StepMeaning limit bytes s (.cont (nodes, r.2, i, false, root)) := fun doc => by
  have attached := attach limit (bytes.drop i.val) nodes.val doc last
  rw [ok] at attached
  exact (Iff.symm attached).trans (meaning doc).symm

private theorem emit_refuse {limit : Nat} {bytes : Bytes} {s : ParserState} {stack : List json.Container}
    {nodes : alloc.vec.Vec json.Value} {i child : Std.Usize} {r} {e e' : json.Error}
    (meaning : ∀ doc, Remaining limit bytes s doc ↔ Returns limit stack.reverse (bytes.drop i.val) nodes.val doc)
    (last : child.val + 1 = nodes.val.length) (attach : AttachMeaning stack child r) (err : r.1 = .Err e) :
    StepMeaning limit bytes s (.done (.Err e')) := by
  apply no_report
  intro doc h
  have attached := attach limit (bytes.drop i.val) nodes.val doc last
  rw [err] at attached
  exact attached.mp ((meaning doc).mp h)

private theorem word_exact {lit l : Bytes} {word : List Nat}
    (spells : lit.map UScalar.val = word) (seen : lit <+: l) {rest : Bytes} :
    Word word l rest ↔ rest = l.drop lit.length := by
  rw [word_at spells]
  simp [seen]

private theorem word_refused {lit l : Bytes} {word : List Nat}
    (spells : lit.map UScalar.val = word) (absent : ¬lit <+: l) (rest : Bytes) :
    ¬Word word l rest :=
  fun h => absent ((word_at spells).mp h).1

private theorem popped_reverse {stack rest : List json.Container} {top : json.Container}
    (popped : stack.getLast? = some top) (tail : rest = stack.dropLast) :
    stack.reverse = top :: rest.reverse := by
  obtain ⟨outer, eq⟩ := List.getLast?_eq_some_iff.mp popped
  simp [eq, tail]

private theorem root_report {limit l} {nodes : alloc.vec.Vec json.Value} {root : Std.Usize}
    (finished : trim l = []) :
    Report (Unwinds limit [] l nodes.val false (some root)) (.Ok {nodes := nodes, root := root}) := by
  intro doc
  simp only [Unwinds, Bool.false_eq_true, ite_false, finished, true_and, Option.some.injEq]
  constructor
  · intro e
    cases e
    exact ⟨rfl, rfl⟩
  · rintro ⟨same, eq⟩
    cases doc
    cases eq
    cases Slice.val_inj same
    rfl

private theorem root_needs_end {limit l ns root doc} (extra : trim l ≠ []) :
    ¬Unwinds limit [] l ns false root doc := fun h => extra h.1

private theorem no_root {limit l ns doc} : ¬ Unwinds limit [] l ns false none doc := by
  rintro ⟨_, _, h⟩
  cases h

private theorem names_missing {l : Bytes} (none : ∀ t rest, ¬ Quoted l t rest) (name : Str) (rest : Bytes) :
    ¬ Named l name rest := fun ⟨_, _, _, quoted, _⟩ => none _ _ quoted

private theorem colon_missing {l cursor rest : Bytes} {key : Str}
    (quote : ∀ t r, Quoted l t r ↔ t = key ∧ r = cursor)
    (bad : ∀ b m, trim cursor = b :: m → b.val ≠ 58) (name : Str) :
    ¬ Named l name rest := by
  rintro h
  obtain ⟨_, b, m, trimEq, ascii, _⟩ := (named_after quote).mp h
  exact bad b m trimEq ascii

private theorem only_head {l : Bytes} {b : Std.U8} {c : Nat} (no : b.val ≠ c) :
    ∀ b' rest, b :: l = b' :: rest → b'.val ≠ c :=
  fun _ _ h => (List.cons.inj h).1 ▸ no

private theorem fresh_word (bytes : Bytes) (i count : Nat) :
    bytes.drop (i + count) = (bytes.drop i).drop count := by simp [List.drop_drop]

private theorem bne_no {a b : Std.U8} (h : ¬(a != b) = true) : a.val = b.val :=
  congrArg UScalar.val (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h))

private theorem bne_yes {a : Std.U8} {n bound} (h : (a != (⟨n, bound⟩ : Std.U8)) = true) :
    a.val ≠ n := val_not (bne_iff_ne.mp h)

private theorem after_trim {l : Bytes} {i j k : Nat} (plus : j = i + 1)
    (position : l.drop k = trim (l.drop j)) {b : Std.U8} (read : l[k]? = some b) :
    trim (l.drop (i + 1)) = b :: l.drop (k + 1) := by rw [← plus, ← position, cons_at read]

private theorem trim_empty {l : Bytes} {i j : Nat} (position : l.drop j = trim (l.drop i))
    (endOfInput : l.length ≤ j) : trim (l.drop i) = [] :=
  position.symm.trans (List.drop_eq_nil_iff.mpr endOfInput)

private theorem nil_head {l : Bytes} (empty : trim l = []) (test : Nat) :
    ∀ e t, trim l = e :: t → e.val ≠ test := by rw [empty]; intro e t need; cases need

private theorem wrong_name_tail {limit frames l ns doc root members key b tail}
    (spelling : trim l = b :: tail) (notClose : b.val ≠ 125) (bad : ∀ name rest, ¬Named (trim tail) name rest) :
    ¬Unwinds limit (.Object members key :: frames) l ns false root doc := by
  apply wrong_object_tail
  · rw [spelling]
    exact only_head notClose
  · rw [spelling]
    intro e m eq _ _
    cases eq
    exact bad

private theorem residual_is_error (r : core.result.Result Aeneas.Bounded.Never json.Error) :
    ∃ err, r = .Err err := by
  cases r with
  | Ok impossible => cases impossible
  | Err err => exact ⟨err, rfl⟩

local macro "args_at_attach" made:ident pushed:ident cursor:term:max r:ident attach:ident out:ident turn:ident : tactic => `(tactic|
  first
  | (refine emit_cont (i := $cursor) (nodes := $made) ?_ (by simp [($pushed)]) $attach ?attachOk
     case attachOk => cases h : ($r).1 <;> simp [h] at $turn ⊢ <;> assumption)
  | (obtain ⟨err, residual⟩ := residual_is_error $out
     rw [residual] at $turn ⊢
     refine emit_refuse (i := $cursor) (nodes := $made) (e := err) ?_ (by simp [($pushed)]) $attach
       (by cases h : ($r).1 <;> simp [h] at $turn ⊢ <;> assumption)))

local macro "empty_container" : tactic => `(tactic|
  (rename_i b opener _ read depth j one k _ _ trimAfter close closing readClose cursor step made pushed r attach out turn
   args_at_attach made pushed cursor r attach out turn
   intro doc
   simp only [Remaining, List.length_reverse, pushed, step]
   rw [cons_at read]
   apply value_returns
   intro rest after
   first
   | exact value_no_members_iff (val_of opener) (by grind) (after_trim one trimAfter.2.2 readClose) (val_of closing)
   | exact value_no_items_iff (val_of opener) (by grind) (after_trim one trimAfter.2.2 readClose) (val_of closing)))

local macro "literal_returns" bytes:ident i:ident word:term:max lemma:ident : tactic => `(tactic|
  (rename_i hit yes meaning cursor advance made pushed r attach out turn
   have seen := meaning.1.mp yes
   args_at_attach made pushed cursor r attach out turn
   intro doc
   simp only [Remaining, pushed]
   have read := ‹($bytes).val[($i).val]? = some _›
   have head := cons_at read
   have rule (rest : Bytes) : Word $word (($bytes).val.drop ($i).val) rest ↔ rest = ($bytes).val.drop cursor.val := by
     rw [advance, fresh_word]
     exact word_exact rfl seen
   rw [head] at rule
   rw [head]
   refine leaf_returns (val_not (by assumption)) (val_not (by assumption)) ?_
   intro v rest
   have first := word_head ((rule _).mpr rfl)
   rw [$lemma first, rule]))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem parse_body : BodyExact := by
  rintro bytes limit ⟨nodes, stack, i, expect, root⟩ short inv
  change Reading bytes nodes stack i root at inv
  change bytes.val.length ≤ 4194304 at short
  have small : 2 * i.val < 2 ^ 40 := by have := inv.inside; omega
  have enough : Short bytes := by unfold Short; rw [size_big]; omega
  have roomy := inv.held.roomy small inv.deep
  obtain ⟨inside, few, deep, held, rootBound⟩ := inv
  suffices ⦃⌜True⌝⦄ json.parse_loop.body bytes limit nodes stack i expect root
      ⦃⇓ flow => ⌜StepMeaning limit.val bytes.val (nodes, stack, i, expect, root) flow⌝⦄ by
    obtain ⟨flow, eq, exact⟩ := total this trivial
    exact partial_iff.mpr fun _ found returned => by cases eq.symm.trans returned; exact exact
  unfold json.parse_loop.body json.max_depth json.max_members
  mvcgen [-JsonParse.attach_spec, -JsonText.skip_space_spec, -JsonText.match_literal_spec,
    -JsonText.parse_string_spec, -JsonParse.scan_number_total, attach_exact, exact_space,
    exact_literal, exact_quoted, exact_number]
  all_goals try solve | grind [size_big, literal_bytes, NumberEnd, QuotedEnd]
  all_goals try solve
    | (refine (fun p => ?_ : _ ∧ _ → _) (taken held deep (by assumption) (by assumption))
       exact p.2.2.1.roomy (by omega) (Nat.le_of_lt p.2.2.2))
  all_goals try rw [Bool.eq_false_iff.mpr ‹¬expect = true›]
  all_goals try rw [‹expect = true›]
  case vc1 =>
    apply no_report
    intro doc
    simp only [Remaining]
    rw [off_end (l := bytes.val) (i := i.val) (by grind)]
    exact unwinds_unreadable no_value_empty
  case vc3 | vc37 =>
    all_goals
      apply no_report
      intro doc
      simp only [Remaining]
      rw [cons_at ‹bytes.val[i.val]? = some _›]
      apply unwinds_unreadable
      first
      | exact no_object_deep (by grind) (by grind)
      | exact no_array_deep (by grind) (by grind)
  case vc10 | vc11 | vc44 | vc45 => all_goals empty_container
  case vc55 | vc56 =>
    all_goals
      rename_i b obj arr quote read str spec value found made pushed r attach out turn
      have ok : str = .Ok value := by cases str <;> simp_all
      have q := spec.2
      rw [ok] at q
      args_at_attach made pushed (value.1) r attach out turn
      intro doc
      simp only [Remaining, pushed]
      rw [cons_at read]
      change ∀ t rest, Quoted (bytes.val.drop i.val) t rest ↔ t = value.2 ∧ rest = bytes.val.drop value.1.val at q
      rw [cons_at read] at q
      apply leaf_returns (val_not arr) (val_not obj)
      intro v rest
      rw [string_leaf_at (val_of quote)]
      constructor
      · rintro ⟨t, rfl, quoted⟩
        obtain ⟨same, h⟩ := (q t rest).mp quoted
        exact ⟨congrArg json.Value.String same, h⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨_, rfl, (q _ _).mpr ⟨rfl, rfl⟩⟩
  case vc62 | vc63 => all_goals literal_returns bytes i [110, 117, 108, 108] null_leaf_at
  case vc68 | vc69 => all_goals literal_returns bytes i [116, 114, 117, 101] yes_leaf_at
  case vc74 | vc75 => all_goals literal_returns bytes i [102, 97, 108, 115, 101] no_leaf_at
  case vc13 =>
    rename_i b obj _ read _ j one k _ _ trimAfter e notClose _ _ bad readName
    apply no_report
    intro doc
    simp only [Remaining]
    rw [cons_at read]
    refine unwinds_unreadable (no_object_name (val_of obj) ?_ ?_)
    all_goals rw [after_trim one trimAfter.2.2 readName]
    · exact only_head (val_not notClose)
    · exact no_named_nonquote (bne_yes bad)
  case vc16 =>
    rename_i b obj _ read _ j one k _ _ trimAfter e notClose _ _ _ readName str spec key got p _ absent colonSpace
    have ok : str = .Ok key := by cases str <;> simp_all
    have q := spec.2
    rw [ok] at q
    have empty := trim_empty colonSpace.2.2 (by grind)
    apply no_report
    intro doc
    simp only [Remaining]
    rw [cons_at read]
    refine unwinds_unreadable (no_object_name (val_of obj) ?_ ?_)
    · rw [after_trim one trimAfter.2.2 readName]
      exact only_head (val_not notClose)
    · rw [← one, ← trimAfter.2.2]
      exact fun name rest => colon_missing q (by rw [empty]; intro c l eq; cases eq) name
  case vc18 =>
    rename_i b obj _ read _ j one k _ _ trimAfter e notClose _ _ _ readName str spec key got p _ _ colonSpace
      c bad readColon
    have ok : str = .Ok key := by cases str <;> simp_all
    have q := spec.2
    rw [ok] at q
    apply no_report
    intro doc
    simp only [Remaining]
    rw [cons_at read]
    refine unwinds_unreadable (no_object_name (val_of obj) ?_ ?_)
    · rw [after_trim one trimAfter.2.2 readName]
      exact only_head (val_not notClose)
    · rw [← one, ← trimAfter.2.2]
      exact fun name rest => colon_missing q (by rw [← colonSpace.2.2, cons_at readColon]; exact only_head (bne_yes bad)) name
  case vc22 =>
    rename_i b obj _ read depth j one k _ _ trimAfter e notClose _ _ _ readName str spec key got p _ _ colonSpace
      c colon readColon kValue plus after valueSpace updated push
    have ok : str = .Ok key := by cases str <;> simp_all
    have q := spec.2
    rw [ok] at q
    have tail : trim (bytes.val.drop key.1.val) = c :: bytes.val.drop kValue.val := by
      rw [← colonSpace.2.2, cons_at readColon, plus]
    have named (name : Str) (rest : Bytes) :
        Named (trim (bytes.val.drop (i.val + 1))) name rest ↔ name = key.2 ∧ rest = bytes.val.drop after.val := by
      rw [← one, ← trimAfter.2.2, valueSpace.2.2]
      exact named_colon q tail (bne_no colon)
    intro doc
    simp only [Remaining, push, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [cons_at read]
    exact (value_members_iff (val_of obj) (by grind) ((named _ _).mpr ⟨rfl, rfl⟩) (fun n r => (named n r).mp)).symm
  case vc23 =>
    rename_i b obj _ read _ j one k _ _ trimAfter e notClose _ _ _ readName str spec residual bad
    cases residual with
    | Ok impossible => cases impossible
    | Err err =>
      have eq : str = .Err err := by cases str <;> simp_all
      have q := spec.2
      rw [eq] at q
      apply no_report
      intro doc
      simp only [Remaining]
      rw [cons_at read]
      refine unwinds_unreadable (no_object_name (val_of obj) ?_ ?_)
      · rw [after_trim one trimAfter.2.2 readName]
        exact only_head (val_not notClose)
      · rw [← one, ← trimAfter.2.2]
        exact names_missing q
  case vc24 =>
    rename_i b obj _ read _ j one k _ absent _ _ trimAfter
    have empty := trim_empty trimAfter.2.2 (by grind)
    rw [one] at empty
    apply no_report
    intro doc
    simp only [Remaining]
    rw [cons_at read]
    exact unwinds_unreadable (no_object_name (val_of obj) (nil_head empty _) (by rw [empty]; exact no_named_empty))
  case vc46 =>
    rename_i b arr _ read _ j one k _ _ trimAfter e notClose zero readClose
    apply no_report
    intro doc
    simp only [Remaining]
    rw [cons_at read]
    refine unwinds_unreadable (no_items_at_zero (val_of arr) (congrArg UScalar.val zero) ?_)
    rw [after_trim one trimAfter.2.2 readClose]
    exact only_head (val_not notClose)
  case vc48 =>
    rename_i b arr _ read depth j one k _ _ trimAfter e notClose nonzero readClose more pushed
    intro doc
    simp only [Remaining, pushed, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [cons_at read, trimAfter.2.2, one]
    have positive : 0 < limit.val := Nat.pos_of_ne_zero (fun e => nonzero (UScalar.val_inj e))
    refine (value_items_iff (val_of arr) (by grind) positive ?_).symm
    rw [after_trim one trimAfter.2.2 readClose]
    exact only_head (val_not notClose)
  case vc49 =>
    rename_i b arr _ read _ j one k _ absent zero trimAfter
    have empty := trim_empty trimAfter.2.2 (by grind)
    rw [one] at empty
    apply no_report
    intro doc
    simp only [Remaining]
    rw [cons_at read]
    exact unwinds_unreadable (no_items_at_zero (val_of arr) (congrArg UScalar.val zero) (nil_head empty _))
  case vc51 =>
    rename_i b arr _ read _ j one k _ absent nonzero trimAfter more pushed
    have empty := trim_empty trimAfter.2.2 (by grind)
    rw [one] at empty
    intro doc
    simp only [Remaining, pushed, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [cons_at read, trimAfter.2.2, one]
    have positive : 0 < limit.val := Nat.pos_of_ne_zero (fun e => nonzero (UScalar.val_inj e))
    exact (value_items_iff (val_of arr) (by grind) positive (nil_head empty _)).symm
  case vc57 =>
    rename_i b obj arr _ read str spec residual bad
    cases residual with
    | Ok impossible => cases impossible
    | Err err =>
      have eq : str = .Err err := by cases str <;> simp_all
      have q := spec.2
      rw [eq] at q
      apply no_report
      intro doc
      simp only [Remaining]
      change ∀ t rest, ¬Quoted (bytes.val.drop i.val) t rest at q
      rw [cons_at read] at q ⊢
      apply unwinds_unreadable
      intro rest after rule
      obtain ⟨v, leaf, _⟩ := (value_leaf_iff (val_not arr) (val_not obj)).mp rule
      have quote : b.val = 34 := by grind
      obtain ⟨t, _, quoted⟩ := (string_leaf_at quote).mp leaf
      exact q _ _ quoted
  case vc82 | vc83 =>
    all_goals
      rename_i b obj arr quote read _ null lNull _ yes lYes _ no lNo scan spec stop got tail cut n neg raw sectionEq
        made push r attach out turn
      have ok : scan = .Ok stop := by cases scan <;> simp_all
      have exact := spec.2
      rw [ok] at exact
      have stopRule (rest : Bytes) : Number (bytes.val.drop i.val) rest ↔ rest = bytes.val.drop stop.val := by
        rw [exact]
        constructor
        · rintro ⟨s, eq, t⟩
          cases eq
          exact t.symm
        · intro h
          exact ⟨stop, rfl, h.symm⟩
      have spelling : bytes.val.drop i.val = raw.1.val ++ bytes.val.drop stop.val := by
        have on := (spec.1 stop ok).1
        have endPos : i.val + (stop.val - i.val) = stop.val := by omega
        rw [sectionEq.1, neg, cut.2]
        calc
          _ = List.take (stop.val - i.val) (bytes.val.drop i.val) ++
              List.drop (stop.val - i.val) (bytes.val.drop i.val) := (List.take_append_drop _ _).symm
          _ = _ := by rw [List.drop_drop, endPos]
      args_at_attach made push stop r attach out turn
      intro doc
      simp only [Remaining, push]
      rw [cons_at read] at spelling stopRule ⊢
      apply leaf_returns (val_not arr) (val_not obj)
      intro v rest
      have digit := number_head ((stopRule _).mpr rfl)
      rw [number_leaf_at (val_not quote) (by unfold Digit at digit; omega)
        (by unfold Digit at digit; omega) (by unfold Digit at digit; omega)]
      exact number_leaf_unique stopRule spelling
  case vc84 =>
    rename_i b obj arr quote read _ null lNull _ yes lYes _ no lNo scan spec residual bad
    cases residual with
    | Ok impossible => cases impossible
    | Err err =>
      have ref : scan = .Err err := by cases scan <;> simp_all
      have scanRule := spec.2
      rw [ref] at scanRule
      apply no_report
      intro doc
      simp only [Remaining]
      apply unwinds_unreadable
      intro rest after found
      rw [cons_at read] at found
      obtain ⟨v, leaf, _⟩ := (value_leaf_iff (val_not arr) (val_not obj)).mp found
      rw [← cons_at read] at leaf
      refine none_leaf_at (fun t => ?_) (word_refused rfl (mt lNull.1.mpr null) rest)
        (word_refused rfl (mt lYes.1.mpr yes) rest) (word_refused rfl (mt lNo.1.mpr no) rest) ?_ leaf
      · rw [cons_at read]
        exact quoted_nonquote (val_not quote)
      · intro h
        obtain ⟨_, e, _⟩ := (scanRule rest).mp h
        cases e
  case vc86 =>
    rename_i cursor skip r noneP _ extra popped
    have empty : stack.val = [] := List.getLast?_eq_none_iff.mp (popped.1.symm.trans noneP)
    change Report (Unwinds limit.val stack.val.reverse (bytes.val.drop i.val) nodes.val false root) _
    rw [empty, List.reverse_nil]
    apply no_report
    intro doc
    apply root_needs_end
    rw [← skip.2.2]
    intro h
    have ge := List.drop_eq_nil_iff.mp h
    exact bne_iff_ne.mp extra (UScalar.val_inj (by grind))
  case vc87 =>
    have empty : stack.val = [] := List.getLast?_eq_none_iff.mp (by grind)
    change Report (Unwinds limit.val stack.val.reverse (bytes.val.drop i.val) nodes.val false none) _
    rw [empty, List.reverse_nil]
    exact no_report (fun _ => no_root)
  case vc88 =>
    rename_i cursor skip r noneP _ noextra idx rootEq popped
    have empty : stack.val = [] := List.getLast?_eq_none_iff.mp (popped.1.symm.trans noneP)
    have atEnd : cursor = Slice.len bytes := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr noextra)
    have finish := trim_empty skip.2.2 (by simp [atEnd])
    change Report (Unwinds limit.val stack.val.reverse (bytes.val.drop i.val) nodes.val false (some idx)) _
    rw [empty, List.reverse_nil]
    exact root_report finish
  case vc89 =>
    rename_i k skip r parent someParent _ absent popped
    have reversed := popped_reverse (popped.1.symm.trans someParent) popped.2
    have empty := trim_empty skip.2.2 (by grind)
    apply no_report
    intro doc
    simp only [Remaining, reversed]
    cases parent with
    | Array => exact wrong_array_tail (nil_head empty _) (by rw [empty]; intro b l eq; cases eq)
    | Object => exact wrong_object_tail (nil_head empty _) (by rw [empty]; intro b l eq; cases eq)
  case vc94 | vc95 =>
    all_goals
      rename_i skipPos skip popped parent top _ _ popLaw b items arr close read j advance made push r attach out turn
      have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some arr))) popLaw.2
      have space : trim (bytes.val.drop i.val) = b :: bytes.val.drop j.val := by
        rw [← skip.2.2, cons_at read, advance]
      args_at_attach made push j r attach out turn
      intro doc
      simp only [Remaining, rev, push]
      exact close_items space (val_of close)
  case vc105 | vc106 =>
    all_goals
      rename_i skipPos skip popped parent top _ _ popLaw b members key obj close read j advance made push r attach out turn
      have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some obj))) popLaw.2
      have space : trim (bytes.val.drop i.val) = b :: bytes.val.drop j.val := by
        rw [← skip.2.2, cons_at read, advance]
      args_at_attach made push j r attach out turn
      intro doc
      simp only [Remaining, rev, push]
      exact close_members space (val_of close)
  case vc100 =>
    rename_i skipPos skip popped parent top _ _ popLaw b items arr _ comma _ room read j advance after trimAfter updated pushed
    have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some arr))) popLaw.2
    have space : trim (bytes.val.drop i.val) = b :: bytes.val.drop j.val := by
      rw [← skip.2.2, cons_at read, advance]
    intro doc
    simp only [Remaining, rev, pushed, List.reverse_append, List.reverse_singleton, List.singleton_append, trimAfter.2.2]
    exact (comma_items space (val_of comma) (by grind)).symm
  case vc96 =>
    rename_i cursor skip popped parent top _ _ popLaw b items arr nonclose comma _ full read
    have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some arr))) popLaw.2
    apply no_report
    intro doc
    simp only [Remaining, rev]
    apply wrong_array_tail
    · rw [← skip.2.2, cons_at read]
      exact only_head (val_not nonclose)
    · intro _ _ _ _ room
      grind
  case vc101 =>
    rename_i cursor skip popped parent top _ _ popLaw b items arr nonclose noncomma read
    have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some arr))) popLaw.2
    apply no_report
    intro doc
    simp only [Remaining, rev]
    apply wrong_array_tail
    · rw [← skip.2.2, cons_at read]
      exact only_head (val_not nonclose)
    · rw [← skip.2.2, cons_at read]
      exact fun b' rest e comma room => only_head (val_not noncomma) b' rest e comma
  case vc107 =>
    rename_i cursor skip popped parent top _ _ popLaw b members key obj nonclose comma _ read full
    have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some obj))) popLaw.2
    apply no_report
    intro doc
    simp only [Remaining, rev]
    apply wrong_object_tail
    · rw [← skip.2.2, cons_at read]
      exact only_head (val_not nonclose)
    · intro _ _ _ _ room
      grind
  case vc110 =>
    rename_i cursor skip popped parent top _ _ popLaw b members key obj nonclose comma _ read room
      j advance k _ absent trimAfter
    have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some obj))) popLaw.2
    have space : trim (bytes.val.drop i.val) = b :: bytes.val.drop j.val := by rw [← skip.2.2, cons_at read, advance]
    have empty := trim_empty trimAfter.2.2 (by grind)
    apply no_report
    intro doc
    simp only [Remaining, rev]
    exact wrong_name_tail space (val_not nonclose) (by rw [empty]; exact no_named_empty)
  case vc112 =>
    rename_i cursor skip popped parent top _ _ popLaw b members key obj nonclose comma _ read room
      j advance k _ absent trimAfter e wrong readName
    have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some obj))) popLaw.2
    have space : trim (bytes.val.drop i.val) = b :: bytes.val.drop j.val := by rw [← skip.2.2, cons_at read, advance]
    apply no_report
    intro doc
    simp only [Remaining, rev]
    exact wrong_name_tail space (val_not nonclose) (by rw [← trimAfter.2.2, cons_at readName]; exact no_named_nonquote (bne_yes wrong))
  case vc115 =>
    rename_i cursor skip popped parent top _ _ popLaw b members key obj nonclose comma _ read room
      j advance k _ absent trimAfter e _ readName str spec quoted got p _ endOfInput colonSpace
    have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some obj))) popLaw.2
    have space : trim (bytes.val.drop i.val) = b :: bytes.val.drop j.val := by rw [← skip.2.2, cons_at read, advance]
    have ok : str = .Ok quoted := by cases str <;> simp_all
    have q := spec.2
    rw [ok] at q
    have empty := trim_empty colonSpace.2.2 (by grind)
    apply no_report
    intro doc
    simp only [Remaining, rev]
    refine wrong_name_tail space (val_not nonclose) ?_
    rw [← trimAfter.2.2]
    exact fun name rest => colon_missing q (by rw [empty]; intro c l h; cases h) name
  case vc117 =>
    rename_i cursor skip popped parent top _ _ popLaw b members key obj nonclose comma _ read room
      j advance k _ absent trimAfter e _ readName str spec quoted got p _ _ colonSpace c wrong readColon
    have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some obj))) popLaw.2
    have space : trim (bytes.val.drop i.val) = b :: bytes.val.drop j.val := by rw [← skip.2.2, cons_at read, advance]
    have ok : str = .Ok quoted := by cases str <;> simp_all
    have q := spec.2
    rw [ok] at q
    apply no_report
    intro doc
    simp only [Remaining, rev]
    refine wrong_name_tail space (val_not nonclose) ?_
    rw [← trimAfter.2.2]
    exact fun name rest => colon_missing q (by rw [← colonSpace.2.2, cons_at readColon]; exact only_head (bne_yes wrong)) name
  case vc121 =>
    rename_i cursor skip popped parent top _ _ popLaw b members key obj nonclose comma _ read room
      j advance k _ absent trimAfter e _ readName str spec quoted got p _ _ colonSpace c colon readColon
      kValue plus after valueSpace updated push
    have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some obj))) popLaw.2
    have space : trim (bytes.val.drop i.val) = b :: bytes.val.drop j.val := by rw [← skip.2.2, cons_at read, advance]
    have ok : str = .Ok quoted := by cases str <;> simp_all
    have q := spec.2
    rw [ok] at q
    have tail : trim (bytes.val.drop quoted.1.val) = c :: bytes.val.drop kValue.val := by
      rw [← colonSpace.2.2, cons_at readColon, plus]
    have named (name : Str) (rest : Bytes) :
        Named (trim (bytes.val.drop j.val)) name rest ↔ name = quoted.2 ∧ rest = bytes.val.drop after.val := by
      rw [← trimAfter.2.2, valueSpace.2.2]
      exact named_colon q tail (bne_no colon)
    intro doc
    simp only [Remaining, rev, push, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact (comma_members space (val_of comma) (by grind) ((named _ _).mpr ⟨rfl, rfl⟩) (fun n r => (named n r).mp)).symm
  case vc122 =>
    rename_i cursor skip popped parent top _ _ popLaw b members key obj nonclose comma _ read room
      j advance k _ absent trimAfter e _ readName str spec residual bad
    have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some obj))) popLaw.2
    have space : trim (bytes.val.drop i.val) = b :: bytes.val.drop j.val := by rw [← skip.2.2, cons_at read, advance]
    cases residual with
    | Ok impossible => cases impossible
    | Err err =>
      have eq : str = .Err err := by cases str <;> simp_all
      have q := spec.2
      rw [eq] at q
      apply no_report
      intro doc
      simp only [Remaining, rev]
      exact wrong_name_tail space (val_not nonclose) (by rw [← trimAfter.2.2]; exact names_missing q)
  case vc123 =>
    rename_i cursor skip popped parent top _ _ popLaw b members key obj nonclose noncomma read
    have rev := popped_reverse (popLaw.1.symm.trans (top.trans (congrArg some obj))) popLaw.2
    apply no_report
    intro doc
    simp only [Remaining, rev]
    apply wrong_object_tail
    · rw [← skip.2.2, cons_at read]
      exact only_head (val_not nonclose)
    · rw [← skip.2.2, cons_at read]
      exact fun b' rest e comma _ => (only_head (val_not noncomma) b' rest e comma).elim
  all_goals try simp only [StepMeaning, Report, Remaining]

theorem parse_exact (bytes : Slice Std.U8) (response : Bool) :
    ∃ r, json.parse bytes response = .ok r ∧
      (∀ doc, r = .Ok doc ↔ Reads (arrayLimit response) bytes.val doc) ∧
      ((∃ err, r = .Err err) ↔ ¬ ∃ doc, Reads (arrayLimit response) bytes.val doc) :=
  parse_from_step parse_body bytes response

theorem parse_ok_iff (bytes : Slice Std.U8) (response : Bool) (doc : json.Document) :
    json.parse bytes response = .ok (.Ok doc) ↔ Reads (arrayLimit response) bytes.val doc := by
  obtain ⟨r, run, exact, _⟩ := parse_exact bytes response
  rw [run, Result.ok.injEq]
  exact exact doc

theorem parse_refuses_iff (bytes : Slice Std.U8) (response : Bool) :
    (∃ err, json.parse bytes response = .ok (.Err err)) ↔
      ¬ ∃ doc, Reads (arrayLimit response) bytes.val doc := by
  obtain ⟨r, run, _, exact⟩ := parse_exact bytes response
  simpa only [run, Result.ok.injEq] using exact

#print axioms parse_exact

end AuthzProof.JsonRules
