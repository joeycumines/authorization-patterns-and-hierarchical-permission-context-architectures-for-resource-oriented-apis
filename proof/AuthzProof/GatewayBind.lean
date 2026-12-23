module
public import AuthzProof.GatewayMember

/-! `google/api/http.proto`: a path variable or a query parameter sets one
    field. A field set twice, or set to two values, is refused, so nothing in
    a request silently wins over another part of it. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple

/-! ## The value of a text -/

def boolText : Str := Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 66, 111, 111, 108, 86, 97, 108, 117, 101]
def yesText : Str := Str.ofBytes [116, 114, 117, 101]
def noText : Str := Str.ofBytes [102, 97, 108, 115, 101]

/-- `bool`, or its wrapper `google.protobuf.BoolValue`. -/
def Flags (c : Column) : Prop := match c.type_name with
  | none => c.kind.val = 8
  | some n => n = boolText

/-- Fields whose JSON form is a string: string, message and bytes. -/
def Textual (c : Column) : Prop := c.kind.val = 9 ∨ c.kind.val = 11 ∨ c.kind.val = 12

/-- The JSON value that a text stands for. Numbers are numbers in JSON, and
    any other text is a string that the type of the field must accept. -/
inductive Scalar (c : Column) (text : Str) : Tree → Prop
  | yes : Flags c → text = yesText → Scalar c text (.flag true)
  | no : Flags c → text = noText → Scalar c text (.flag false)
  | number {raw : alloc.vec.Vec Std.U8} : ¬ Flags c → ¬ Textual c → JsonRules.Number text.bytes.val [] → raw.val = text.bytes.val → Scalar c text (.number raw)
  | text : ¬ Flags c → (Textual c ∨ ¬ JsonRules.Number text.bytes.val []) → Scalar c text (.text text)

theorem Scalar.lone {c text t} (h : Scalar c text t) : Lone t := by cases h <;> trivial

theorem Scalar.unique {c text a b} (h : Scalar c text a) (k : Scalar c text b) : a = b := by
  have ne : yesText ≠ noText := by decide
  cases h <;> cases k <;> first
    | rfl
    | (exfalso; simp_all; done)
    | (rename_i x _ _ _ _ y; exact congrArg Tree.number (Slice.val_inj (x.trans y.symm)))
    | (rename_i x _ _ _ y; exact congrArg Tree.number (Slice.val_inj (x.trans y.symm)))
    | (exfalso; rename_i a _ b; exact ne (a.symm.trans b))
    | (exfalso; rename_i a _ b; exact ne (b.symm.trans a))
    | (exfalso; rename_i a b _ c; exact c.elim a (fun h => h b))
    | (exfalso; rename_i c _ a b _; exact c.elim a (fun h => h b))
    | (exfalso; simp_all [Textual]; done)

theorem flags_test (c : Column) : Tests (is_bool c) (Flags c) := by
  unfold is_bool Flags
  cases c.type_name with
  | none => exact ⟨_, rfl, by rw [decide_eq_true_eq]; exact ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_inj h⟩⟩
  | some n =>
    have eq_ : Str.eq n (Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 66, 111, 111, 108, 86, 97, 108, 117, 101]) = .ok (decide (n = boolText)) := textEquality n boolText
    simp only [alloc.string.String.as_str, bind_ok, eq_]
    by_cases h : n = boolText
    · rw [ite_eq_left (decide_eq_true h)]; exact ⟨true, rfl, by simp [h]⟩
    · rw [ite_eq_right (by simp [h])]; exact ⟨false, rfl, by simp [h]⟩

theorem scalar_accepts (c : Column) (text : Str) : Accepts (scalar c text) (fun v => ∃ t, Scalar c text t ∧ v = cell t) := by
  have eq₁ : Str.eq text (Str.ofBytes [116, 114, 117, 101]) = .ok (decide (text = yesText)) := textEquality text yesText
  have eq₂ : Str.eq text (Str.ofBytes [102, 97, 108, 115, 101]) = .ok (decide (text = noText)) := textEquality text noText
  have one {t} (h : Scalar c text t) {v} : v = cell t ↔ ∃ t, Scalar c text t ∧ v = cell t := ⟨fun e => ⟨t, h, e⟩, fun ⟨_, k, e⟩ => k.unique h ▸ e⟩
  obtain ⟨b, r, l⟩ := flags_test c
  unfold scalar
  rw [r, bind_ok]
  cases b with
  | true =>
    have flags := l.mp rfl
    rw [ite_eq_left rfl]
    simp only [alloc.string.String.as_str, bind_ok, eq₁]
    by_cases y : text = yesText
    · rw [ite_eq_left (decide_eq_true y)]; exact .ok fun v => (one (.yes flags y)).symm
    rw [ite_eq_right (by simp [y]), eq₂, bind_ok]
    by_cases n : text = noText
    · rw [ite_eq_left (decide_eq_true n)]; exact .ok fun v => (one (.no flags n)).symm
    rw [ite_eq_right (by simp [n])]
    exact .err fun v ⟨t, h, _⟩ => by cases h <;> contradiction
  | false =>
  have flags : ¬ Flags c := fun h => by cases l.mpr h
  rw [ite_eq_right (by simp)]
  have quoted (h : Textual c) : Accepts (do let s ← alloc.string.String.clone text; Result.ok (core.result.Result.Ok (json.Value.String s)) : Result (core.result.Result json.Value GatewayError))
      (fun v => ∃ t, Scalar c text t ∧ v = cell t) := by
    rw [textClone, bind_ok]; exact .ok fun v => (one (.text flags (.inl h))).symm
  dsimp only
  split
  · rename_i h; exact quoted (.inl (congrArg UScalar.val h))
  · rename_i h; exact quoted (.inr (.inl (congrArg UScalar.val h)))
  · rename_i h; exact quoted (.inr (.inr (congrArg UScalar.val h)))
  rename_i x y z
  have loose : ¬ Textual c := fun h => by
    rcases h with h | h | h
    · exact x (by decide) (UScalar.val_inj h)
    · exact y (by decide) (UScalar.val_inj h)
    · exact z (by decide) (UScalar.val_inj h)
  simp only [bind_ok, Bool.false_eq_true, ite_false]
  obtain ⟨r, run, law⟩ := RequestJsonParserComplete.number_exact text.bytes ⟨0, by decide⟩ (Nat.zero_le _)
  rw [show alloc.string.String.as_bytes text = .ok text.bytes from rfl, bind_ok, run, bind_ok]
  have law := law []
  rw [List.drop_zero] at law
  cases r with
  | Err e =>
    simp only [textClone, bind_ok]
    exact .ok fun v => (one (.text flags (.inr fun h => by obtain ⟨_, e, _⟩ := law.mp h; cases e))).symm
  | Ok stop =>
  dsimp only
  rw [show alloc.string.String.len text = .ok text.bytes.len from rfl, bind_ok]
  obtain ⟨_, run', inside⟩ := JsonScanNumber.scan_number_spec text.bytes ⟨0, by decide⟩ (Nat.zero_le _)
  by_cases whole : stop = text.bytes.len
  · have num : JsonRules.Number text.bytes.val [] := law.mpr ⟨stop, rfl, by rw [whole, Slice.len_val, List.drop_length]⟩
    obtain ⟨w, copy, same⟩ : ∃ w : alloc.vec.Vec Std.U8, alloc.slice.Slice.to_vec core.clone.CloneU8 text.bytes = .ok w ∧ w.val = text.bytes.val := by
      have copy : ⦃⌜True⌝⦄ alloc.slice.Slice.to_vec core.clone.CloneU8 text.bytes ⦃⇓ w => ⌜w.val = text.bytes.val⌝⦄ := by mvcgen
      exact total copy trivial
    rw [ite_eq_left whole, copy, bind_ok]
    exact .ok fun v => (one (.number flags loose num same)).symm
  · rw [ite_eq_right whole, textClone, bind_ok]
    refine .ok fun v => (one (.text flags (.inr fun h => ?_))).symm
    obtain ⟨j, e, rest⟩ := law.mp h
    cases e
    have := List.drop_eq_nil_iff.mp rest
    cases Result.ok.inj (run.symm.trans run')
    have := (inside stop rfl).2
    exact whole (UScalar.val_inj (by rw [Slice.len_val]; omega))

/-- A value in the body that is the same as the text. -/
def Agrees : Tree → Str → Prop
  | .flag b, text => text = if b then yesText else noText
  | .number raw, text => raw.val = text.bytes.val
  | .text t, text => t = text
  | _, _ => False

theorem agrees_test {ns : Cells} {i t own v} (h : Holds ns i t own) (at_ : ns[i]? = some v) (text : Str) : Tests (agrees v text) (Agrees t text) := by
  have eq₁ : Str.eq text (Str.ofBytes [116, 114, 117, 101]) = .ok (decide (text = yesText)) := textEquality text yesText
  have eq₂ : Str.eq text (Str.ofBytes [102, 97, 108, 115, 101]) = .ok (decide (text = noText)) := textEquality text noText
  cases h with
  | null k => cases Option.some.inj (at_.symm.trans k); exact ⟨false, rfl, by simp [Agrees]⟩
  | list k => cases Option.some.inj (at_.symm.trans k); exact ⟨false, rfl, by simp [Agrees]⟩
  | record k => cases Option.some.inj (at_.symm.trans k); exact ⟨false, rfl, by simp [Agrees]⟩
  | text k => cases Option.some.inj (at_.symm.trans k); exact ⟨_, textEquality _ text, by simp [Agrees]⟩
  | number k => cases Option.some.inj (at_.symm.trans k); exact ⟨_, equalBytes _ _, decide_eq_true_iff⟩
  | @flag _ b k =>
    cases Option.some.inj (at_.symm.trans k)
    cases b with
    | true =>
      simp only [agrees, ite_true, alloc.string.String.as_str, bind_ok, eq₁]
      by_cases y : text = yesText
      · rw [ite_eq_left (decide_eq_true y)]; exact ⟨true, rfl, by simp [Agrees, y]⟩
      · rw [ite_eq_right (by simp [y])]; exact ⟨false, rfl, by simp [Agrees, y]⟩
    | false =>
      simp only [agrees, Bool.false_eq_true, ite_false, alloc.string.String.as_str, bind_ok, eq₂]
      by_cases y : text = noText
      · rw [ite_eq_left (decide_eq_true y)]; exact ⟨true, rfl, by simp [Agrees, y]⟩
      · rw [ite_eq_right (by simp [y])]; exact ⟨false, rfl, by simp [Agrees, y]⟩

/-! ## The object that has the field -/

/-- Go down one member for each field, and make the members that are not
    there. -/
inductive Down : List Column → Tree → List Frame → Tree → Prop
  | here {t} : Down [] t [] t
  | next {c cs ms o f fs t} : Slot c ms o f → Down cs (o.getD (.record [])) fs t → Down (c :: cs) (.record ms) (fs ++ [f]) t

theorem Down.unique {cs t fs gs a b} (h : Down cs t fs a) (k : Down cs t gs b) : fs = gs ∧ a = b := by
  induction h generalizing gs with
  | here => cases k; exact ⟨rfl, rfl⟩
  | next s _ ih =>
    cases k with
    | next s' k => obtain ⟨rfl, rfl⟩ := s.unique s'; obtain ⟨rfl, rfl⟩ := ih k; exact ⟨rfl, rfl⟩

private theorem parent_run (path : Slice Column) : ∀ (cs : List Column) (c : Column) (doc : Doc) (fs : List Frame) (p i : Std.Usize) (t : Tree) (fuel : Nat),
    path.val.drop i.val = cs ++ [c] → Open doc.nodes.val doc.root.val fs p.val t → doc.nodes.val.length + cs.length + 2 < UScalarTy.Usize.size → cs.length < fuel →
    ∃ r doc', iterate (fun s : Doc × Std.Usize × Std.Usize => parent_object_loop.body path s.1 s.2.1 s.2.2) fuel (doc, p, i) = .ok (r, doc') ∧
      ((∃ q gs t', r = .Ok q ∧ Down cs t gs t' ∧ Open doc'.nodes.val doc'.root.val (gs ++ fs) q.val t' ∧ After doc doc' cs.length) ∨
       ((∃ e, r = .Err e) ∧ ∀ gs t', ¬ Down cs t gs t')) := by
  have big := path.bound
  intro cs
  induction cs with
  | nil =>
    intro c doc fs p i t fuel eq h room budget
    match fuel, budget with
    | n + 1, _ =>
    have len := congrArg List.length eq
    simp at len
    let j : Std.Usize := ⟨i.val + 1, by omega⟩
    have stop : ¬ j < path.len := mt ShapeBound.below.mp (by dsimp [j]; omega)
    exact ⟨.Ok p, doc, iterate_done (by simp only [parent_object_loop.body, advance_known i j rfl, bind_ok, stop, ite_false]), .inl ⟨p, [], t, rfl, .here, h, .refl _⟩⟩
  | cons d cs ih =>
    intro c doc fs p i t fuel eq h room budget
    simp only [List.length_cons] at room budget
    match fuel, budget with
    | n + 1, budget =>
    have len := congrArg List.length eq
    simp at len
    let j : Std.Usize := ⟨i.val + 1, by omega⟩
    have go : j < path.len := ShapeBound.below.mpr (by dsimp [j]; omega)
    have lt : i.val < path.val.length := by omega
    rw [List.drop_eq_getElem_cons lt, List.cons_append, List.cons.injEq] at eq
    have read : Slice.index_usize path i = .ok d := by rw [Slice.index_usize_of_lt _ _ lt, eq.1]
    obtain ⟨r, find, cases_⟩ := find_opens d h
    rcases cases_ with ⟨rfl, ms, rfl, no⟩ | ⟨q, ms, t', f, rfl, rfl, slot, o⟩ | ⟨⟨e, rfl⟩, no⟩
    · obtain ⟨doc', q, ins, after, o⟩ := insert_opens (c := d) (t := .record []) h no rfl (by omega)
      have ins : insert_member doc p d (json.Value.Object (alloc.vec.Vec.new _)) = .ok (.Ok q, doc') := ins
      rw [iterate_step (x' := (doc', q, j)) (by
        simp only [parent_object_loop.body, advance_known i j rfl, bind_ok, go, ite_true, read, find, ins, core.result.Result.Insts.CoreOpsTry.branch])]
      obtain ⟨r, doc'', run, res⟩ := ih c doc' _ q j (.record []) n eq.2 o (by have := after.size; omega) (by omega)
      refine ⟨r, doc'', run, ?_⟩
      rcases res with ⟨q', gs, t', rfl, down, o, a⟩ | ⟨e, no'⟩
      · exact .inl ⟨q', gs ++ [_], t', rfl, .next (.new no) down, by simpa using o, (after.trans a).more (by simp; omega)⟩
      · refine .inr ⟨e, fun gs t' down => ?_⟩
        cases down with
        | next s down => obtain ⟨rfl, rfl⟩ := s.unique (.new no); exact no' _ _ down
    · rw [iterate_step (x' := (doc, q, j)) (by
        simp only [parent_object_loop.body, advance_known i j rfl, bind_ok, go, ite_true, read, find, core.result.Result.Insts.CoreOpsTry.branch])]
      obtain ⟨r, doc'', run, res⟩ := ih c doc _ q j t' n eq.2 o (by omega) (by omega)
      refine ⟨r, doc'', run, ?_⟩
      rcases res with ⟨q', gs, t'', rfl, down, o, a⟩ | ⟨e, no'⟩
      · exact .inl ⟨q', gs ++ [f], t'', rfl, .next slot down, by simpa using o, a.more (by simp)⟩
      · refine .inr ⟨e, fun gs t' down => ?_⟩
        cases down with
        | next s down => obtain ⟨rfl, rfl⟩ := s.unique slot; exact no' _ _ down
    · refine ⟨.Err e, doc, iterate_done ?_, .inr ⟨⟨e, rfl⟩, fun gs t' down => ?_⟩⟩
      · simp only [parent_object_loop.body, advance_known i j rfl, bind_ok, go, ite_true, read, find, core.result.Result.Insts.CoreOpsTry.branch]; rfl
      · cases down with | next s => exact no _ rfl _ _ s

/-! ## What was set before -/

/-- The object and the field number of each value that was set, by the
    members that lead to the object. -/
abbrev Places := List (List Nat × Std.U32)
abbrev SeenIds := alloc.vec.Vec (Std.Usize × Std.U32)

def Marks (ns : Cells) (root : Nat) (ids : List (Std.Usize × Std.U32)) (ps : Places) : Prop :=
  List.Forall₂ (fun a b => walk ns root b.1 = some a.1.val ∧ a.2 = b.2) ids ps

theorem Marks.grow {ns ns' root ids ps} (h : Marks ns root ids ps) (g : Grows ns ns') : Marks ns' root ids ps := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons ⟨g.walk x.1, x.2⟩ ih

theorem Marks.snoc {ns root ids ps a b} (h : Marks ns root ids ps) (k : walk ns root b.1 = some a.1.val ∧ a.2 = b.2) : Marks ns root (ids ++ [a]) (ps ++ [b]) := by
  induction h with
  | nil => exact .cons k .nil
  | cons x _ ih => exact .cons x ih

theorem Marks.length {ns root ids ps} (h : Marks ns root ids ps) : ids.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem seen_run (p : Std.Usize) (n : Std.U32) : ∀ (ids : List (Std.Usize × Std.U32)) (fuel : Nat), ids.length < fuel →
    Tests (iterate (seen_member_loop.body p n) fuel ⟨ids⟩) ((p, n) ∈ ids) := by
  intro ids
  induction ids with
  | nil =>
    intro fuel budget
    match fuel, budget with
    | k + 1, _ => exact ⟨false, iterate_done (by simp only [seen_member_loop.body, core.slice.iter.IteratorSliceIter.next_nil, bind_ok]), by simp⟩
  | cons m ids ih =>
    intro fuel budget
    simp only [List.length_cons] at budget
    match fuel, budget with
    | k + 1, budget =>
    obtain ⟨q, m⟩ := m
    by_cases a : q = p
    · by_cases b : m = n
      · exact ⟨true, iterate_done (by simp only [seen_member_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, a, b, ite_true]), by simp [a, b]⟩
      · rw [iterate_step (x' := ⟨ids⟩) (by simp only [seen_member_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, a, b, ite_true, ite_false])]
        obtain ⟨v, r, l⟩ := ih k (by omega)
        exact ⟨v, r, by rw [l]; simp [Ne.symm (Ne.intro b)]⟩
    · rw [iterate_step (x' := ⟨ids⟩) (by simp only [seen_member_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, a, ite_false])]
      obtain ⟨v, r, l⟩ := ih k (by omega)
      exact ⟨v, r, by rw [l]; simp [Ne.symm (Ne.intro a)]⟩

theorem seen_test {ns root fs p t} {ids : SeenIds} {ps : Places} (h : Open ns root fs p.val t) (m : Marks ns root ids.val ps) (n : Std.U32) :
    Tests (seen_member (alloc.vec.Vec.deref ids) p n) ((place fs, n) ∈ ps) := by
  obtain ⟨b, r, l⟩ := seen_run p n ids.val _ (Nat.lt_succ_self _)
  refine ⟨b, r, l.trans ?_⟩
  obtain ⟨own, whole, d⟩ := h.whole
  obtain ⟨_, _, chain, _, _⟩ := h
  have here := chain.walk
  clear r l
  unfold Marks at m
  generalize ids.val = l at m
  induction m with
  | nil => simp
  | @cons a b _ _ x _ ih =>
    rw [List.mem_cons, List.mem_cons]
    refine or_congr ⟨fun e => ?_, fun e => ?_⟩ ih
    · obtain ⟨a₁, a₂⟩ := a; obtain ⟨b₁, b₂⟩ := b
      cases e
      cases whole.places d here x.1; cases x.2; rfl
    · obtain ⟨a₁, a₂⟩ := a; obtain ⟨b₁, b₂⟩ := b
      cases e
      have := Option.some.inj (here.symm.trans x.1)
      cases UScalar.val_inj this; cases x.2; rfl

/-! ## One value -/

/-- What a member becomes. `again` says that this list of values set the
    member before. Only a query repeats a field (AIP-127). -/
inductive Leaf (query again : Bool) (c : Column) (text : Str) : Option Tree → Tree → Prop
  | set {t} : c.repeated = false → again = false → Scalar c text t → Leaf query again c text none t
  | same {t} : c.repeated = false → again = false → Agrees t text → Leaf query again c text (some t) t
  | first {t} : c.repeated = true → query = true → Scalar c text t → Leaf query again c text none (.list [t])
  | more {ts t} : c.repeated = true → query = true → again = true → Scalar c text t → Leaf query again c text (some (.list ts)) (.list (ts ++ [t]))

theorem Leaf.unique {q g c x o a b} (h : Leaf q g c x o a) (k : Leaf q g c x o b) : a = b := by
  cases h with
  | set _ _ s => cases k with | set _ _ s' => exact s.unique s' | first r => simp_all
  | same => cases k with | same => rfl | more r => simp_all
  | first r _ s => cases k with | set r' => simp_all | first _ _ s' => rw [s.unique s']
  | more r _ _ s => cases k with | same r' => simp_all | more _ _ _ s' => rw [s.unique s']

/-- `Binds query path text (t, ps) (t', ps')`: the text goes to the field at
    `path` in `t`, and nothing else changes. -/
def Binds (query : Bool) (path : List Column) (text : Str) (before after : Tree × Places) : Prop :=
  ∃ cs c fs ms o f v, path = cs ++ [c] ∧ Down cs before.1 fs (.record ms) ∧ Slot c ms o f ∧ Leaf query (decide ((place fs, c.number) ∈ before.2)) c text o v ∧
    after = (plug fs (.record (f.members v)), before.2 ++ [(place fs, c.number)])

theorem Binds.unique {q p x a b c} (h : Binds q p x a b) (k : Binds q p x a c) : b = c := by
  obtain ⟨cs, c, fs, ms, o, f, v, rfl, d, s, l, rfl⟩ := h
  obtain ⟨cs', c', fs', ms', o', f', v', e, d', s', l', rfl⟩ := k
  obtain ⟨rfl, tail⟩ := List.append_inj' e rfl
  cases tail
  obtain ⟨rfl, same⟩ := d.unique d'
  cases same
  obtain ⟨rfl, rfl⟩ := s.unique s'
  rw [l.unique l']

/-- Add a value to an open list. -/
private theorem list_opens {doc : Doc} {fs p ts t} (h : Open doc.nodes.val doc.root.val fs p.val (.list ts)) (lone : Lone t)
    (room : doc.nodes.val.length + 2 < UScalarTy.Usize.size) :
    ∃ (v : alloc.vec.Vec Std.Usize) (nodes nodes' : alloc.vec.Vec json.Value) (w : alloc.vec.Vec Std.Usize), alloc.vec.Vec.push doc.nodes (cell t) = .ok nodes ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice json.Value) nodes p = .ok (.Array v, nodes.set p) ∧
      alloc.vec.Vec.push v (alloc.vec.Vec.len doc.nodes) = .ok w ∧ nodes.set p (.Array w) = nodes' ∧
      After doc { doc with nodes := nodes' } 1 ∧ Open nodes'.val doc.root.val fs p.val (.list (ts ++ [t])) := by
  have valid := h.valid
  obtain ⟨v, at_⟩ : ∃ v, doc.nodes.val[p.val]? = some (.Array v) := by
    obtain ⟨_, _, _, h, _⟩ := h; cases h with | list a => exact ⟨_, a⟩
  obtain ⟨lt, here⟩ := List.getElem?_eq_some_iff.mp at_
  have few := h.items at_
  have place : (alloc.vec.Vec.len doc.nodes).val = doc.nodes.val.length := alloc.vec.Vec.len_val _
  let nodes : alloc.vec.Vec json.Value := ⟨doc.nodes.val ++ [cell t], by simp; omega⟩
  let w : alloc.vec.Vec Std.Usize := ⟨v.val ++ [alloc.vec.Vec.len doc.nodes], by simp; omega⟩
  have lt' : p.val < nodes.val.length := by change _ < (_ ++ [_]).length; simp; omega
  have read : nodes.val[p.val] = .Array v := by
    change (doc.nodes.val ++ [cell t])[p.val] = _
    rw [List.getElem_append_left lt]; exact here
  have back : (nodes.set p (.Array w)).val = (doc.nodes.val ++ [cell t]).set p.val (.Array w) := Slice.set_val _ _ _
  have other : ∀ j, j ≠ p.val → j < doc.nodes.val.length → (nodes.set p (.Array w)).val[j]? = doc.nodes.val[j]? := fun j ne small => by
    rw [back, List.getElem?_set_ne (Ne.symm ne), List.getElem?_append_left small]
  have now : (nodes.set p (.Array w)).val[p.val]? = some (.Array w) := by rw [back, List.getElem?_set_self (by simp; omega)]
  have new : (nodes.set p (.Array w)).val[(alloc.vec.Vec.len doc.nodes).val]? = some (cell t) := by
    rw [back, place, List.getElem?_set_ne (by omega)]; simp
  refine ⟨v, nodes, _, w, alloc.vec.Vec.push_of_lt _ _ (by omega), ?_, alloc.vec.Vec.push_of_lt _ _ (by omega), rfl, ⟨rfl, fun j u e => ?_, ?_⟩, ?_⟩
  · rw [alloc.vec.Vec.index_mut_usize_eq, alloc.vec.Vec.deref_eq, ← read]; exact Slice.index_mut_usize_of_lt _ _ lt'
  · by_cases same : j = p.val
    · subst same; cases Option.some.inj (at_.symm.trans e)
    · exact ⟨u, (other j same (List.getElem?_eq_some_iff.mp e).1).trans e, List.prefix_refl _⟩
  · change (nodes.set p (.Array w)).val.length ≤ _; rw [back]; simp
  · refine h.change other fun s k d => ?_
    cases k with
    | @list _ _ _ own at' kids =>
      cases Option.some.inj (at_.symm.trans at')
      obtain ⟨out, d⟩ := List.nodup_cons.mp d
      have kid : Kids (nodes.set p (.Array w)).val [(noName, alloc.vec.Vec.len doc.nodes)] [(noName, t)] ([(alloc.vec.Vec.len doc.nodes).val] ++ []) := .cons (lone.holds new) .nil
      refine ⟨p.val :: (own ++ ([(alloc.vec.Vec.len doc.nodes).val] ++ [])), .list now ?_, List.nodup_cons.mpr ⟨fun m => ?_, List.nodup_append.mpr ⟨d, by simp, fun a m b n e => ?_⟩⟩, fun j m => ?_⟩
      · rw [List.map_append]
        rw [List.map_append]
        exact (kids.frame fun j m => other j (fun e => out (e ▸ m)) (kids.inside j m)).append kid
      · rcases List.mem_append.mp m with m | m
        · exact out m
        · simp at m; omega
      · have := kids.inside a m; simp at n; omega
      · simp only [List.mem_cons, List.mem_append, List.append_nil, List.not_mem_nil, or_false] at m
        rcases m with rfl | m | rfl
        · exact .inl (by simp)
        · exact .inl (by simp [m])
        · exact .inr (by omega)

/-- What `bind_value` leaves, against the law for one value. -/
def Bound₁ (query : Bool) (path : List Column) (text : Str) (doc : Doc) (t : Tree) (ps : Places) (r : core.result.Result Unit GatewayError × Doc × SeenIds) : Prop :=
  (∃ t' ps', r.1 = .Ok () ∧ Binds query path text (t, ps) (t', ps') ∧ Whole r.2.1.nodes.val r.2.1.root.val t' ∧ Marks r.2.1.nodes.val r.2.1.root.val r.2.2.val ps' ∧
      After doc r.2.1 (path.length + 1)) ∨
  ((∃ e, r.1 = .Err e) ∧ ∀ after, ¬ Binds query path text (t, ps) after)

set_option maxHeartbeats 2000000 in
theorem bind_exact (doc : Doc) (path : Slice Column) (text : Str) (seen : SeenIds) (query : Bool) {t ps} (full : path.val ≠ [])
    (h : Whole doc.nodes.val doc.root.val t) (marks : Marks doc.nodes.val doc.root.val seen.val ps)
    (room : doc.nodes.val.length + path.val.length + 4 < UScalarTy.Usize.size) (few : seen.val.length + 1 < UScalarTy.Usize.size) :
    ∃ r, bind_value doc path text seen query = .ok r ∧ Bound₁ query path.val text doc t ps r := by
  obtain ⟨cs, c, shape⟩ : ∃ cs c, path.val = cs ++ [c] := ⟨path.val.dropLast, path.val.getLast full, (List.dropLast_concat_getLast full).symm⟩
  have lens := congrArg List.length shape
  simp only [List.length_append, List.length_singleton] at lens
  obtain ⟨r, doc₁, parent, res⟩ := parent_run path cs c doc [] doc.root ⟨0, by decide⟩ t (LoopBound.steps ((doc, doc.root, ⟨0, by decide⟩) : Doc × Std.Usize × Std.Usize)) shape h.open_ (by omega) (by
    have := path.bound; have := h.open_.valid; simp only [LoopBound.steps]; omega)
  have parent : parent_object doc path = .ok (r, doc₁) := parent
  have split {after} (b : Binds query path.val text (t, ps) after) : ∃ fs ms o f v, Down cs t fs (.record ms) ∧ Slot c ms o f ∧ Leaf query (decide ((place fs, c.number) ∈ ps)) c text o v ∧
      after = (plug fs (.record (f.members v)), ps ++ [(place fs, c.number)]) := by
    obtain ⟨cs', c', fs, ms, o, f, v, e, rest⟩ := b
    obtain ⟨rfl, tail⟩ := List.append_inj' (shape.symm.trans e) rfl
    cases tail; exact ⟨fs, ms, o, f, v, rest⟩
  rcases res with ⟨p, fs, sub, rfl, down, o₁, a₁⟩ | ⟨⟨e, rfl⟩, no⟩
  case inr =>
   exact ⟨_, by simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]; rfl, .inr ⟨⟨_, rfl⟩, fun after b => by
    obtain ⟨fs, ms, _, _, _, d, _⟩ := split b; exact no _ _ d⟩⟩
  rw [List.append_nil] at o₁
  have tail : last path = .ok (some c) := by rw [last_exact, shape]; simp
  obtain ⟨r, find, res⟩ := find_opens c o₁
  have split {after} (b : Binds query path.val text (t, ps) after) : ∃ ms o f v, sub = .record ms ∧ Slot c ms o f ∧ Leaf query (decide ((place fs, c.number) ∈ ps)) c text o v ∧
      after = (plug fs (.record (f.members v)), ps ++ [(place fs, c.number)]) := by
    obtain ⟨fs', ms, o, f, v, d, rest⟩ := split b
    obtain ⟨rfl, rfl⟩ := d.unique down
    exact ⟨ms, o, f, v, rfl, rest⟩
  have refuse {x : Result (core.result.Result Unit GatewayError × Doc × SeenIds)} {e : GatewayError} {d : Doc} (run : x = .ok (.Err e, d, seen))
      (no : ∀ after, ¬ Binds query path.val text (t, ps) after) : ∃ r, x = .ok r ∧ Bound₁ query path.val text doc t ps r := ⟨_, run, .inr ⟨⟨_, rfl⟩, no⟩⟩
  rcases res with ⟨rfl, ms, rfl, no⟩ | ⟨i, ms, sub', f, rfl, rfl, slot, o₂⟩ | ⟨⟨e, rfl⟩, no⟩
  case inr.inr =>
   exact refuse (e := e) (d := doc₁) (by simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find]; rfl) fun after b => by
    obtain ⟨ms, _, _, _, e, s, _⟩ := split b; exact no ms e _ _ s
  -- What the two remaining cases share: the marks, and one more of them.
  all_goals
    have marks₁ := marks.grow a₁.grows
    rw [← a₁.root] at marks₁
    obtain ⟨again, asked, isAgain⟩ := seen_test o₁ marks₁ c.number
    have againIs : decide ((place fs, c.number) ∈ ps) = again := by
      cases again with
      | true => exact decide_eq_true (isAgain.mp rfl)
      | false => exact decide_eq_false fun h => by cases isAgain.mpr h
    let seen' : SeenIds := ⟨seen.val ++ [(p, c.number)], by simpa using few⟩
    have noted : alloc.vec.Vec.push seen (p, c.number) = .ok seen' := alloc.vec.Vec.push_of_lt _ _ few
    have here : walk doc₁.nodes.val doc₁.root.val (place fs) = some p.val := by obtain ⟨_, _, chain, _⟩ := o₁; exact chain.walk
    have marked {doc₂ : Doc} {k} (a : After doc₁ doc₂ k) : Marks doc₂.nodes.val doc₂.root.val seen'.val (ps ++ [(place fs, c.number)]) := by
      rw [a.root]; exact (marks₁.grow a.grows).snoc ⟨a.grows.walk here, rfl⟩
    obtain ⟨val, value, values⟩ := scalar_accepts c text
    have size₁ := a₁.size
  · -- The field has no member.
    have only {o f} (s : Slot c ms o f) : o = none ∧ f = ⟨ms, c.json_name, []⟩ := s.unique (.new no)
    cases many : c.repeated with
    | true =>
      cases query with
      | false =>
        exact refuse (e := .InvalidTemplate) (d := doc₁) (by simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, ite_true, Bool.false_eq_true, ite_false]) fun after b => by
          obtain ⟨_, o, _, _, _, _, l, _⟩ := split b
          cases l <;> simp_all
      | true =>
      obtain ⟨doc₂, i, ins, a₂, o₂⟩ := insert_opens (c := c) (t := .list []) o₁ no rfl (by omega)
      have ins : insert_member doc₁ p c (json.Value.Array (alloc.vec.Vec.new _)) = .ok (.Ok i, doc₂) := ins
      have size₂ := a₂.size
      cases val with
      | Err e =>
        exact refuse (e := e) (d := doc₂) (by simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, ite_true, ins, value]; rfl) fun after b => by
          obtain ⟨_, o, _, _, e, s, l, _⟩ := split b
          cases e; cases (only s).1
          cases l with
          | set r => simp_all
          | first _ _ s => cases (values _).mpr ⟨_, s, rfl⟩
      | Ok v =>
      obtain ⟨t₁, scal, rfl⟩ := (values v).mp rfl
      obtain ⟨items, nodes, nodes', w, r₁, r₂, r₃, r₄, a₃, o₃⟩ := list_opens o₂ scal.lone (by omega)
      refine ⟨(.Ok (), { doc₂ with nodes := nodes' }, seen'), by
        simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, ite_true, ins, value, r₁, r₂, r₃, r₄, noted], .inl ⟨_, _, rfl, ?_, o₃.whole, marked (a₂.trans a₃), ?_⟩⟩
      · exact ⟨cs, c, fs, ms, none, _, _, shape, down, .new no, .first many rfl scal, by simp only [plug, List.nil_append]⟩
      · exact (a₁.trans (a₂.trans a₃)).more (by omega)
    | false =>
      cases again with
      | true =>
        exact refuse (e := .InvalidQuery) (d := doc₁) (by simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, Bool.false_eq_true, ite_false, asked, ite_true]) fun after b => by
          obtain ⟨_, o, _, _, _, _, l, _⟩ := split b
          rw [againIs] at l
          cases l <;> simp_all
      | false =>
      cases val with
      | Err e =>
        exact refuse (e := e) (d := doc₁) (by simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, Bool.false_eq_true, ite_false, asked, value]; rfl) fun after b => by
          obtain ⟨_, o, _, _, e, s, l, _⟩ := split b
          cases e; cases (only s).1
          cases l with
          | first r => simp_all
          | set _ _ s => cases (values _).mpr ⟨_, s, rfl⟩
      | Ok v =>
      obtain ⟨t₁, scal, rfl⟩ := (values v).mp rfl
      obtain ⟨doc₂, i, ins, a₂, o₂⟩ := insert_opens (c := c) o₁ no scal.lone (by omega)
      refine ⟨(.Ok (), doc₂, seen'), by
        simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, Bool.false_eq_true, ite_false, asked, value, ins, noted], .inl ⟨_, _, rfl, ?_, o₂.whole, marked a₂, ?_⟩⟩
      · exact ⟨cs, c, fs, ms, none, _, _, shape, down, .new no, .set many againIs scal, by simp only [plug]⟩
      · exact (a₁.trans a₂).more (by omega)
  · -- The field has one member.
    have only {o f'} (s : Slot c ms o f') : o = some sub' ∧ f' = f := s.unique slot
    obtain ⟨s₂, _, _, holds₂, _⟩ := id o₂
    have there := o₂.valid
    cases many : c.repeated with
    | true =>
      cases query with
      | false =>
        exact refuse (e := .InvalidTemplate) (d := doc₁) (by simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, ite_true, Bool.false_eq_true, ite_false]) fun after b => by
          obtain ⟨_, o, _, _, _, _, l, _⟩ := split b
          cases l <;> simp_all
      | true =>
      cases again with
      | false =>
        exact refuse (e := .ConflictingField) (d := doc₁) (by simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, ite_true, asked, Bool.false_eq_true, ite_false]) fun after b => by
          obtain ⟨_, o, _, _, e, s, l, _⟩ := split b
          rw [againIs] at l
          cases e; cases (only s).1
          cases l <;> simp_all
      | true =>
      cases val with
      | Err e =>
        exact refuse (e := e) (d := doc₁) (by simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, ite_true, asked, value]; rfl) fun after b => by
          obtain ⟨_, o, _, _, e, s, l, _⟩ := split b
          cases e; cases (only s).1
          cases l with
          | same r => simp_all
          | more _ _ _ q => cases (values _).mpr ⟨_, q, rfl⟩
      | Ok v =>
      obtain ⟨t₁, scal, rfl⟩ := (values v).mp rfl
      by_cases isList : ∃ ts, sub' = .list ts
      · obtain ⟨ts, rfl⟩ := isList
        obtain ⟨items, nodes, nodes', w, r₁, r₂, r₃, r₄, a₂, o₃⟩ := list_opens o₂ scal.lone (by omega)
        refine ⟨(.Ok (), { doc₁ with nodes := nodes' }, seen'), by
          simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, ite_true, asked, value, r₁, r₂, r₃, r₄, noted], .inl ⟨_, _, rfl, ?_, o₃.whole, marked a₂, ?_⟩⟩
        · exact ⟨cs, c, fs, ms, _, _, _, shape, down, slot, .more many rfl againIs scal, by simp only [plug]⟩
        · exact (a₁.trans a₂).more (by omega)
      · have none_ : ∀ after, ¬ Binds true path.val text (t, ps) after := fun after b => by
          obtain ⟨_, o, _, _, e, s, l, _⟩ := split b
          cases e; cases (only s).1
          cases l with
          | same r => simp_all
          | more => exact isList ⟨_, rfl⟩
        let nodes : alloc.vec.Vec json.Value := ⟨doc₁.nodes.val ++ [cell t₁], by simp; omega⟩
        have r₁ : alloc.vec.Vec.push doc₁.nodes (cell t₁) = .ok nodes := alloc.vec.Vec.push_of_lt _ _ (by omega)
        have r₂ : ∀ {v}, doc₁.nodes.val[i.val]? = some v → alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice json.Value) nodes i = .ok (v, nodes.set i) := fun {v} at_ => by
          obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp at_
          have lt' : i.val < nodes.val.length := by change _ < (_ ++ [_]).length; simp; omega
          have read : nodes.val[i.val] = v := by change (doc₁.nodes.val ++ [_])[i.val] = _; rw [List.getElem_append_left lt]; exact e
          rw [alloc.vec.Vec.index_mut_usize_eq, alloc.vec.Vec.deref_eq, ← read]; exact Slice.index_mut_usize_of_lt _ _ lt'
        cases holds₂ with
        | list => exact (isList ⟨_, rfl⟩).elim
        | null k | flag k | number k | text k | record k =>
          exact refuse (e := .ConflictingField) (d := { doc₁ with nodes := nodes.set i _ }) (by
            simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, ite_true, asked, value, r₁, r₂ k]; rfl) none_
    | false =>
      cases again with
      | true =>
        exact refuse (e := .InvalidQuery) (d := doc₁) (by simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, Bool.false_eq_true, ite_false, asked, ite_true]) fun after b => by
          obtain ⟨_, o, _, _, _, _, l, _⟩ := split b
          rw [againIs] at l
          cases l <;> simp_all
      | false =>
      have at_ := List.getElem?_eq_getElem there
      have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc₁.nodes i = .ok doc₁.nodes.val[i.val] := by
        rw [alloc.vec.Vec.index_usize_eq]; exact Slice.index_usize_of_lt _ _ there
      obtain ⟨b, agree, isAgree⟩ := agrees_test holds₂ at_ text
      cases b with
      | false =>
        exact refuse (e := .ConflictingField) (d := doc₁) (by simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, Bool.false_eq_true, ite_false, asked, read, agree]) fun after b => by
          obtain ⟨_, o, _, _, e, s, l, _⟩ := split b
          cases e; cases (only s).1
          cases l with
          | more r => simp_all
          | same _ _ g => cases isAgree.mpr g
      | true =>
      refine ⟨(.Ok (), doc₁, seen'), by
        simp only [bind_value, parent, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, find, many, Bool.false_eq_true, ite_false, asked, read, agree, ite_true, noted], .inl ⟨_, _, rfl, ?_, o₂.whole, marked (.refl _), ?_⟩⟩
      · exact ⟨cs, c, fs, ms, _, _, _, shape, down, slot, .same many againIs (isAgree.mp rfl), by simp only [plug]⟩
      · exact a₁.more (by omega)

#print axioms scalar_accepts
#print axioms bind_exact
end AuthzProof.Transcoding
