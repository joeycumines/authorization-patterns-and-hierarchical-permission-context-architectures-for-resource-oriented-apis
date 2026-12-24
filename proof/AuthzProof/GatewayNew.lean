module
public import AuthzProof.GatewayRoute
public import AuthzProof.RequestSegments
public import AuthzProof.ProtoJsonColumns
public import AuthzProof.FieldLookup
public import AuthzProof.Lookup
public import AuthzProof.DescriptorMembership
public import AuthzProof.ResolvePath

/-! AIP-127. Which routes a gateway registers. Every variable names one
    primitive field by the names of the protobuf file, no two variables name
    the same field, `**` closes the path, and a body names one field that no
    variable binds. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple

variable {α β ε : Type}
abbrev Column := descriptor.schema.Column
abbrev Schema := descriptor.schema.Schema

/-- The call returns, and it succeeds with `a` exactly when `P a`. -/
def Accepts (x : Result (core.result.Result α ε)) (P : α → Prop) : Prop := ∃ r, x = .ok r ∧ ∀ a, r = .Ok a ↔ P a

theorem Accepts.ok {P : α → Prop} {b : α} (h : ∀ a, P a ↔ a = b) : Accepts (ε := ε) (.ok (.Ok b)) P :=
  ⟨_, rfl, fun a => ⟨fun e => by cases e; exact (h _).mpr rfl, fun p => by rw [(h a).mp p]⟩⟩
theorem Accepts.err {P : α → Prop} {e : ε} (h : ∀ a, ¬ P a) : Accepts (.ok (.Err e)) P :=
  ⟨_, rfl, fun a => ⟨fun e => (by cases e), fun p => (h a p).elim⟩⟩
theorem Accepts.same {x : Result (core.result.Result α ε)} {P Q : α → Prop} (h : Accepts x P) (e : ∀ a, P a ↔ Q a) : Accepts x Q := by
  obtain ⟨r, run, l⟩ := h; exact ⟨r, run, fun a => (l a).trans (e a)⟩
theorem Accepts.unique {x : Result (core.result.Result α ε)} {P : α → Prop} (h : Accepts x P) {a b} (p : P a) (q : P b) : a = b := by
  obtain ⟨r, _, l⟩ := h
  have := ((l a).mpr p).symm.trans ((l b).mpr q); cases this; rfl

/-! ## A field path -/

/-- `m` has the field `n`, declared as `c`. A name that two fields answer to
    is no field. -/
def Declares (s : Schema) (m n : Str) (c : Column) : Prop :=
  ∃ input i, Scan.Lookup (fun d : descriptor.schema.Message => d.name = m) s.messages.val (some input) ∧ ProtoJson.UniqueColumn input.fields.val n i ∧ input.fields.val[i]? = some c

def Nested (c : Column) : Prop := c.kind.val = 10 ∨ c.kind.val = 11

inductive Walk (s : Schema) : Str → List Str → List Column → Prop
  | leaf {m n c} : Declares s m n c → Walk s m [n] [c]
  | child {m n c d ns cs} : Declares s m n c → Nested c → c.repeated = false → c.type_name = some d → ns ≠ [] → Walk s d ns cs → Walk s m (n :: ns) (c :: cs)

theorem Declares.unique {s m n c d} (h : Declares s m n c) (g : Declares s m n d) : c = d := by
  obtain ⟨a, i, l, u, e⟩ := h; obtain ⟨b, j, l', u', e'⟩ := g
  cases Scan.Lookup.unique l l'
  cases u.2 _ u'.1
  exact Option.some.inj (e.symm.trans e')

theorem Walk.unique {s m ns a b} (h : Walk s m ns a) (g : Walk s m ns b) : a = b := by
  induction h generalizing b with
  | leaf d =>
    cases g with
    | leaf e => rw [d.unique e]
    | child _ _ _ _ no => exact (no rfl).elim
  | child d _ _ t no _ ih =>
    cases g with
    | leaf => exact (no rfl).elim
    | child e _ _ t' _ g =>
      cases d.unique e
      cases Option.some.inj (t.symm.trans t')
      rw [ih g]

theorem Walk.length {s m ns cs} (h : Walk s m ns cs) : cs.length = ns.length ∧ ns ≠ [] := by
  induction h with
  | leaf => simp
  | child _ _ _ _ _ _ ih => simp [ih.1]

theorem nested_test (c : Column) : Tests (is_message c) (Nested c) := by
  unfold is_message Nested
  split
  · rename_i h; exact ⟨true, rfl, by simp [show c.kind.val = 10 from congrArg UScalar.val h]⟩
  · rename_i h; exact ⟨true, rfl, by simp [show c.kind.val = 11 from congrArg UScalar.val h]⟩
  · rename_i a b
    refine ⟨false, rfl, fun h => (by cases h), fun h => ?_⟩
    rcases h with h | h
    · exact (a (by decide) (UScalar.val_inj h)).elim
    · exact (b (by decide) (UScalar.val_inj h)).elim

abbrev Columns := alloc.vec.Vec Column

private theorem walk_run (s : Schema) [NameTables.Indexed s] (segs : alloc.vec.Vec Str) :
    ∀ (ns : List Str) (m : Str) (out : Columns) (fuel : Nat), ns ≠ [] → out.val.length + ns.length = segs.val.length → ns.length < fuel →
      Accepts (iterate (fun t : core.slice.iter.Iter Str × Str × Columns => resolve_path_loop.body s segs t.1 t.2.1 t.2.2) fuel (⟨ns⟩, m, out))
        (fun v => ∃ cs, Walk s m ns cs ∧ v.val = out.val ++ cs) := by
  have big := segs.bound
  intro ns
  induction ns with
  | nil => intro _ _ _ h; exact (h rfl).elim
  | cons n ns ih =>
    intro m out fuel _ len budget
    simp only [List.length_cons] at len budget
    match fuel, budget with
    | k + 1, budget =>
    have first {cs} (h : Walk s m (n :: ns) cs) : ∃ c, Declares s m n c := by cases h with | leaf d => exact ⟨_, d⟩ | child d => exact ⟨_, d⟩
    obtain ⟨o, look, found⟩ := Lookup.message s m
    cases o with
    | none =>
      rw [iterate_done (y := .Err .UnknownField) (by simp only [resolve_path_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, look])]
      exact .err fun v ⟨cs, h, _⟩ => by obtain ⟨_, _, _, l, _⟩ := first h; cases Scan.Lookup.unique found l
    | some input =>
    obtain ⟨r, column, law⟩ := total (ProtoJson.resolve_column_spec (alloc.vec.Vec.deref input.fields) n) trivial
    cases r with
    | Err e =>
      rw [iterate_done (y := .Err .UnknownField) (by simp only [resolve_path_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, look, column])]
      refine .err fun v ⟨cs, h, _⟩ => ?_
      obtain ⟨_, _, _, l, u, _⟩ := first h
      cases Scan.Lookup.unique found l
      cases law with | refused no => exact no ⟨_, u⟩
    | Ok i =>
    cases law with
    | found only =>
    obtain ⟨c, at_, _⟩ := only.1
    have declared : Declares s m n c := ⟨input, i.val, found, only, at_⟩
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Column) input.fields i = .ok c := by
      rw [alloc.vec.Vec.index_usize_eq]
      exact Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp at_)
    let next : Std.Usize := ⟨out.val.length + 1, by omega⟩
    have inc : alloc.vec.Vec.len out + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr (by rw [alloc.vec.Vec.len_val])
    have fits : out.val.length + 1 < UScalarTy.Usize.size := by omega
    by_cases last : ns = []
    · subst last
      have stop : ¬ next < alloc.vec.Vec.len segs := by change ¬ next.val < (alloc.vec.Vec.len segs).val; rw [alloc.vec.Vec.len_val]; simp at len; dsimp [next]; omega
      rw [iterate_step (x' := (⟨[]⟩, m, ⟨out.val ++ [c], by simpa using fits⟩)) (by
        simp only [resolve_path_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, look, column, read, inc, stop, ite_false, copy_column, alloc.vec.Vec.push_of_lt out c fits])]
      match k, budget with
      | j + 1, _ =>
      rw [iterate_done (y := .Ok ⟨out.val ++ [c], by simpa using fits⟩) (by simp only [resolve_path_loop.body, core.slice.iter.IteratorSliceIter.next_nil, bind_ok])]
      refine .ok fun v => ⟨fun ⟨cs, h, e⟩ => ?_, fun h => ⟨[c], .leaf declared, by rw [h]⟩⟩
      cases h.unique (.leaf declared); exact Slice.val_inj e
    · have pos := List.length_pos_iff.mpr last
      have more : next < alloc.vec.Vec.len segs := by change next.val < (alloc.vec.Vec.len segs).val; rw [alloc.vec.Vec.len_val]; dsimp [next]; omega
      have inner {cs} (h : Walk s m (n :: ns) cs) : Nested c ∧ c.repeated = false ∧ ∃ d rest, c.type_name = some d ∧ cs = c :: rest ∧ Walk s d ns rest := by
        cases h with
        | leaf => exact (last rfl).elim
        | child d a b t _ w => cases d.unique declared; exact ⟨a, b, _, _, t, rfl, w⟩
      have refuse (h : resolve_path_loop.body s segs ⟨n :: ns⟩ m out = .ok (.done (.Err .UnknownField)))
          (no : ∀ d, Nested c → c.repeated = false → c.type_name = some d → False) :
          Accepts (iterate (fun t : core.slice.iter.Iter Str × Str × Columns => resolve_path_loop.body s segs t.1 t.2.1 t.2.2) (k + 1) (⟨n :: ns⟩, m, out))
            (fun v => ∃ cs, Walk s m (n :: ns) cs ∧ v.val = out.val ++ cs) := by
        rw [iterate_done h]
        exact .err fun v ⟨cs, h, _⟩ => by obtain ⟨a, b, d, _, t, _⟩ := inner h; exact no d a b t
      obtain ⟨b, nested, isNested⟩ := nested_test c
      cases b with
      | false =>
        exact refuse (by simp only [resolve_path_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, look, column, read, inc, more, ite_true, nested, Bool.false_eq_true, ite_false])
          fun _ a _ _ => by cases isNested.mpr a
      | true =>
      cases many : c.repeated with
      | true =>
        exact refuse (by simp only [resolve_path_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, look, column, read, inc, more, ite_true, nested, many])
          fun _ _ a _ => by rw [many] at a; cases a
      | false =>
      cases child : c.type_name with
      | none =>
        exact refuse (by simp only [resolve_path_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, look, column, read, inc, more, ite_true, nested, many, Bool.false_eq_true, ite_false, child])
          fun _ _ _ a => by rw [child] at a; cases a
      | some d =>
      rw [iterate_step (x' := (⟨ns⟩, d, ⟨out.val ++ [c], by simpa using fits⟩)) (by
        simp only [resolve_path_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, look, column, read, inc, more, ite_true, nested, many, Bool.false_eq_true, ite_false, child,
          textClone, copy_column, alloc.vec.Vec.push_of_lt out c fits])]
      refine (ih d _ k last (by simp; omega) (by omega)).same fun v => ⟨fun ⟨cs, w, e⟩ => ⟨c :: cs, .child declared (isNested.mp rfl) many child last w, by rw [e]; simp⟩, fun ⟨cs, w, e⟩ => ?_⟩
      obtain ⟨_, _, d', rest, t, rfl, w⟩ := inner w
      cases Option.some.inj (child.symm.trans t)
      exact ⟨rest, w, by rw [e]; simp⟩

/-- `raw` names the field `cs` reaches from message `m`. -/
def FieldPath (s : Schema) (m : Str) (raw : List Std.U8) (cs : List Column) : Prop :=
  Dotted raw ∧ ∃ ns : List Str, ns.map (fun n => n.bytes.val) = raw.splitOn period ∧ ns.length ≤ 64 ∧ Walk s m ns cs

theorem split_mem {c sep : Std.U8} {raw x : List Std.U8} (m : x ∈ raw.splitOn sep) (h : c ∈ x) : c ∈ raw := by
  have back : [sep].intercalate (raw.splitOn sep) = raw := List.intercalate_splitOn _
  rw [← back]
  generalize raw.splitOn sep = xs at m
  clear back
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    cases ys with
    | nil => simp only [List.mem_singleton] at m; subst m; simpa using h
    | cons z zs =>
      rw [List.intercalate_cons_cons]
      rcases List.mem_cons.mp m with rfl | m
      · simp [h]
      · simp [ih m]

theorem dotted_label {raw : List Std.U8} (h : Dotted raw) : (raw.splitOn period).map RequestSegments.label = raw.splitOn period := by
  refine (List.map_congr_left fun x m => ?_).trans (List.map_id _)
  unfold RequestSegments.label
  refine ite_eq_right fun ⟨_, a, _⟩ => ?_
  have inside := List.mem_of_getElem? a
  have : (⟨91, by decide⟩ : Std.U8) ∈ raw := split_mem m inside
  rcases h.plain _ this with c | c
  · simp [BodyChar, Lower, Upper, Digit] at c
  · cases c

theorem names_unique {a b : List Str} (h : a.map (fun n => n.bytes.val) = b.map (fun n => n.bytes.val)) : a = b :=
  (List.map_inj_right fun _ _ e => NameParse.str_ext e).mp h

theorem resolve_accepts (s : Schema) [NameTables.Indexed s] (m : descriptor.Method) (raw : Str) (live : Live raw.bytes.val) :
    Accepts (resolve_path s m raw) (fun v => FieldPath s m.input raw.bytes.val v.val) := by
  obtain ⟨b, r, i⟩ := dotted raw.bytes live.room
  rw [resolve_path, core.str.Str.as_bytes, bind_ok, r, bind_ok]
  cases b with
  | false => rw [ite_eq_right (by simp)]; exact .err fun v h => by cases i.mpr h.1
  | true =>
  have good := i.mp rfl
  obtain ⟨segs, split, names, _, _⟩ := RequestSegments.split raw good.text live.room
  have names : segs.val.map (fun n => n.bytes.val) = raw.bytes.val.splitOn period := names.trans (dotted_label good)
  rw [ite_eq_left rfl, split, bind_ok]
  dsimp only
  rw [show json.max_depth = .ok ⟨64, by decide⟩ from rfl, bind_ok]
  by_cases deep : segs.val.length ≤ 64
  case neg =>
    rw [ite_eq_left (show alloc.vec.Vec.len segs > (⟨64, by decide⟩ : Std.Usize) by change 64 < (alloc.vec.Vec.len segs).val; rw [alloc.vec.Vec.len_val]; omega)]
    exact .err fun v ⟨_, ns, e, l, _⟩ => deep (names_unique (names.trans e.symm) ▸ l)
  rw [ite_eq_right (show ¬ alloc.vec.Vec.len segs > (⟨64, by decide⟩ : Std.Usize) by change ¬ 64 < (alloc.vec.Vec.len segs).val; rw [alloc.vec.Vec.len_val]; omega), textClone, bind_ok]
  have full : segs.val ≠ [] := fun e => by rw [e] at names; exact List.splitOn_ne_nil _ _ names.symm
  refine (walk_run s segs segs.val m.input (alloc.vec.Vec.new _) (LoopBound.steps ((⟨segs.val⟩, m.input, alloc.vec.Vec.new _) : core.slice.iter.Iter Str × Str × Columns)) full (Nat.zero_add _) (Nat.lt_succ_self _)).same fun v => ?_
  constructor
  · rintro ⟨cs, w, e⟩; exact ⟨good, segs.val, names, deep, by rw [show v.val = cs from e]; exact w⟩
  · rintro ⟨_, ns, e, _, w⟩
    cases names_unique (names.trans e.symm)
    exact ⟨_, w, rfl⟩

/-! ## The variables of a route -/

/-- `name` is the declared path of one primitive value. -/
def Variable (s : Schema) (m : Str) (name : Str) : Prop :=
  ∃ cs leaf, FieldPath s m name.bytes.val cs ∧ cs.map (fun c => c.name.bytes.val) = name.bytes.val.splitOn period ∧
    cs.getLast? = some leaf ∧ leaf.repeated = false ∧ ¬ Nested leaf

def EndsOpen (f : PathField) : Prop := f.path.val.getLast? = some .Rest

theorem last_exact (path : Slice Column) : last path = .ok path.val.getLast? := by
  unfold last
  rw [Primitives.slice_is_empty_exact, bind_ok]
  by_cases h : path.val = []
  · rw [ite_eq_left (decide_eq_true h), h]; rfl
  · have pos := List.length_pos_iff.mpr h
    rw [ite_eq_right (by simp [h])]
    let i : Std.Usize := ⟨path.val.length - 1, by have := path.bound; omega⟩
    have sub : path.len - (⟨1, by decide⟩ : Std.Usize) = Result.ok i := UScalar.sub_eq_ok_iff.mpr (by rw [Slice.len_val]; dsimp [i]; omega)
    have lt : i.val < path.val.length := by dsimp [i]; omega
    dsimp only
    rw [sub, bind_ok, Slice.index_usize_of_lt _ _ lt, bind_ok, List.getLast?_eq_getElem?, List.getElem?_eq_getElem lt]

theorem open_test (f : PathField) : Tests (captures_rest (alloc.vec.Vec.deref f.path)) (EndsOpen f) := by
  unfold captures_rest EndsOpen
  rw [Primitives.slice_is_empty_exact, bind_ok]
  have same : (alloc.vec.Vec.deref f.path).val = f.path.val := rfl
  rw [same]
  by_cases h : f.path.val = []
  · rw [ite_eq_left (decide_eq_true h), h]; exact ⟨false, rfl, by simp⟩
  · have pos := List.length_pos_iff.mpr h
    rw [ite_eq_right (by simp [h])]
    let i : Std.Usize := ⟨f.path.val.length - 1, by have := f.path.bound; omega⟩
    have sub : (alloc.vec.Vec.deref f.path).len - (⟨1, by decide⟩ : Std.Usize) = Result.ok i := UScalar.sub_eq_ok_iff.mpr (by rw [Slice.len_val, same]; dsimp [i]; omega)
    have lt : i.val < (alloc.vec.Vec.deref f.path).val.length := by rw [same]; dsimp [i]; omega
    dsimp only
    rw [sub, bind_ok, Slice.index_usize_of_lt _ _ lt, bind_ok, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show f.path.val.length - 1 < f.path.val.length by omega)]
    change Tests (match f.path.val[f.path.val.length - 1] with | .Literal _ => _ | .Single => _ | .Rest => _) _
    cases f.path.val[f.path.val.length - 1] <;> first | exact ⟨false, rfl, by simp⟩ | exact ⟨true, rfl, by simp⟩

/-- The spelling and the resolved path agree name by name. -/
private theorem declared_run (path : Slice Column) (segs : alloc.vec.Vec Str) (same : path.val.length = segs.val.length) :
    ∀ (n : Nat) (i : Std.Usize) (fuel : Nat), i.val + n = path.val.length → n < fuel →
      Tests (iterate (is_declared_loop.body path segs) fuel i) ((path.val.drop i.val).map (fun c => c.name) = segs.val.drop i.val) := by
  have big := path.bound
  intro n
  induction n with
  | zero =>
    intro i fuel at_ budget
    match fuel, budget with
    | k + 1, _ =>
    have stop : ¬ i < path.len := mt ShapeBound.below.mp (by omega)
    exact ⟨true, iterate_done (by simp only [is_declared_loop.body, stop, ite_false]), by
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]; simp⟩
  | succ n ih =>
    intro i fuel at_ budget
    match fuel, budget with
    | k + 1, budget =>
    have lt : i.val < path.val.length := by omega
    have lt' : i.val < segs.val.length := by omega
    have a : i < path.len := ShapeBound.below.mpr lt
    have b : i < alloc.vec.Vec.len segs := by change i.val < (alloc.vec.Vec.len segs).val; rw [alloc.vec.Vec.len_val]; exact lt'
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Str) segs i = .ok segs.val[i.val] := by
      rw [alloc.vec.Vec.index_usize_eq]; exact Slice.index_usize_of_lt segs i lt'
    have ne_ : ∀ l s : Str, core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString l s = .ok (decide (l ≠ s)) := by
      intro l s
      unfold core.cmp.PartialEq.ne.trait_default
      change (alloc.string.String.eq l s >>= fun r => Result.ok (!r)) = _
      rw [textEquality l s, bind_ok]
      by_cases h : l = s <;> simp [h]
    let j : Std.Usize := ⟨i.val + 1, by omega⟩
    rw [List.drop_eq_getElem_cons lt, List.drop_eq_getElem_cons lt', List.map_cons, List.cons.injEq]
    by_cases h : path.val[i.val].name = segs.val[i.val]
    · rw [iterate_step (x' := j) (by
        simp only [is_declared_loop.body, a, b, ite_true, Slice.index_usize_of_lt _ _ lt, bind_ok, read, ne_, h, ne_eq, not_true, decide_false, Bool.false_eq_true, ite_false, advance_known i j rfl])]
      obtain ⟨v, r, l⟩ := ih j k (by dsimp [j]; omega) (by omega)
      exact ⟨v, r, l.trans (and_iff_right h).symm⟩
    · exact ⟨false, iterate_done (by
        simp only [is_declared_loop.body, a, b, ite_true, Slice.index_usize_of_lt _ _ lt, bind_ok, read, ne_, ne_eq, h, not_false_eq_true, decide_true]), by simp [h]⟩

theorem declared_test (path : Slice Column) (name : Str) {s m} (live : Live name.bytes.val) (h : FieldPath s m name.bytes.val path.val) :
    Tests (is_declared path name) (path.val.map (fun c => c.name.bytes.val) = name.bytes.val.splitOn period) := by
  obtain ⟨good, ns, names, _, w⟩ := h
  obtain ⟨segs, split, names', _, _⟩ := RequestSegments.split name good.text live.room
  have names' : segs.val.map (fun n => n.bytes.val) = name.bytes.val.splitOn period := names'.trans (dotted_label good)
  cases names_unique (names'.trans names.symm)
  unfold is_declared
  rw [split, bind_ok]
  obtain ⟨b, r, l⟩ := declared_run path segs w.length.1 path.val.length ⟨0, by decide⟩ (LoopBound.steps (⟨0, by decide⟩ : Std.Usize)) (Nat.zero_add _) (by
    have := path.bound; simp only [LoopBound.steps]; omega)
  refine ⟨b, r, l.trans ?_⟩
  rw [← names]
  constructor
  · intro h
    have := congrArg (List.map fun n : Str => n.bytes.val) (show path.val.map (fun c => c.name) = segs.val from h)
    simpa [List.map_map, Function.comp_def] using this
  · intro h
    exact names_unique (by simpa [List.map_map, Function.comp_def] using h)

abbrev Seen := alloc.vec.Vec Str
abbrev Checked := ControlFlow (Seen × Std.Usize) (core.result.Result Unit GatewayError)

/-- What the checks of one field allow. -/
def Fresh (s : Schema) (m : Str) (seen : List Str) (f : PathField) : Prop := f.name ≠ noName → Variable s m f.name ∧ f.name ∉ seen
def after (seen : List Str) (f : PathField) : List Str := if f.name = noName then seen else seen ++ [f.name]

/-- What one field leaves: refused, or the names seen so far. -/
private def Leaves (P : Prop) (seen : List Str) (next : Std.Usize) (x : Result Checked) : Prop :=
  (P ∧ ∃ v : Seen, x = .ok (.cont (v, next)) ∧ v.val = seen) ∨ (¬ P ∧ ∃ e, x = .ok (.done (.Err e)))

set_option maxHeartbeats 1000000 in
private theorem field_step (s : Schema) [NameTables.Indexed s] (m : descriptor.Method) (fields : Slice PathField) (seen : Seen) (i j : Std.Usize) (lt : i.val < fields.val.length)
    (next : j.val = i.val + 1) (few : seen.val.length + 1 < UScalarTy.Usize.size) (live : Live fields.val[i.val].name.bytes.val) :
    Leaves ((j.val < fields.val.length → ¬ EndsOpen fields.val[i.val]) ∧ Fresh s m.input seen.val fields.val[i.val]) (after seen.val fields.val[i.val]) j
      (validate_fields_loop.body s m fields seen i) := by
  have test : i < fields.len := ShapeBound.below.mpr lt
  have read := Slice.index_usize_of_lt fields i lt
  generalize fields.val[i.val] = f at live read
  have inc := advance_known i j next
  -- The checks of a name, which both branches share.
  have named : ∀ K : Result Checked, K = validate_fields_loop.body s m fields seen i → (j < fields.len → captures_rest (alloc.vec.Vec.deref f.path) = .ok false) →
      Leaves (Fresh s m.input seen.val f) (after seen.val f) j K := by
    intro K eq shut
    subst eq
    by_cases bare : f.name = noName
    · have e : f.name.bytes.val = [] := by rw [bare]; rfl
      refine .inl ⟨fun h => (h bare).elim, seen, ?_, by rw [after, ite_eq_left bare]⟩
      by_cases more : j < fields.len
      · simp only [validate_fields_loop.body, test, ite_true, read, bind_ok, inc, more, shut more, Bool.false_eq_true, ite_false, textIsEmpty, e, decide_true]
      · simp only [validate_fields_loop.body, test, ite_true, read, bind_ok, inc, more, ite_false, textIsEmpty, e, decide_true]
    have e : f.name.bytes.val ≠ [] := fun h => bare (NameParse.str_ext h)
    have fresh : Fresh s m.input seen.val f ↔ Variable s m.input f.name ∧ f.name ∉ seen.val := ⟨fun h => h bare, fun h _ => h⟩
    rw [fresh, after, ite_eq_right bare]
    obtain ⟨r, resolved, law⟩ := resolve_accepts s m f.name live
    have deref : alloc.string.String.deref f.name = .ok f.name := rfl
    cases r with
    | Err err =>
      refine .inr ⟨fun ⟨⟨cs, _, h, _⟩, _⟩ => ?_, err, ?_⟩
      · obtain ⟨_, ns, _, few', w⟩ := id h
        have small : cs.length < UScalarTy.Usize.size := by rw [w.length.1]; exact Nat.lt_of_le_of_lt few' (by decide)
        cases (law ⟨cs, small⟩).mpr h
      · by_cases more : j < fields.len
        · simp only [validate_fields_loop.body, test, ite_true, read, bind_ok, inc, more, shut more, Bool.false_eq_true, ite_false, textIsEmpty, e, decide_false, deref, resolved]; rfl
        · simp only [validate_fields_loop.body, test, ite_true, read, bind_ok, inc, more, ite_false, textIsEmpty, e, decide_false, Bool.false_eq_true, deref, resolved]; rfl
    | Ok path =>
    have there := (law path).mp rfl
    have only {cs} (h : FieldPath s m.input f.name.bytes.val cs) : cs = path.val := by
      obtain ⟨_, ns, a, _, w⟩ := h; obtain ⟨_, ns', a', _, w'⟩ := there
      cases names_unique (a.trans a'.symm); exact w.unique w'
    have pathIs : (alloc.vec.Vec.deref path).val = path.val := rfl
    have tail := last_exact (alloc.vec.Vec.deref path)
    rw [pathIs] at tail
    have branch : (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok path : core.result.Result Columns GatewayError)) = .ok (.Continue path) := rfl
    cases leafIs : path.val.getLast? with
    | none =>
      rw [leafIs] at tail
      refine .inr ⟨fun ⟨⟨cs, _, h, _, l, _⟩, _⟩ => (by rw [only h, leafIs] at l; cases l), .InvalidTemplate, ?_⟩
      by_cases more : j < fields.len
      · simp only [validate_fields_loop.body, test, ite_true, read, bind_ok, inc, more, shut more, Bool.false_eq_true, ite_false, textIsEmpty, e, decide_false, deref, resolved, branch, tail]
      · simp only [validate_fields_loop.body, test, ite_true, read, bind_ok, inc, more, ite_false, textIsEmpty, e, decide_false, Bool.false_eq_true, deref, resolved, branch, tail]
    | some leaf =>
    rw [leafIs] at tail
    obtain ⟨b₁, r₁, l₁⟩ := nested_test leaf
    obtain ⟨b₂, r₂, l₂⟩ := declared_test (alloc.vec.Vec.deref path) f.name live there
    obtain ⟨b₃, r₃, l₃⟩ := SchemaRules.field_contains (alloc.vec.Vec.deref seen) f.name
    have rule : (Variable s m.input f.name ∧ f.name ∉ seen.val) ↔ leaf.repeated = false ∧ b₁ = false ∧ b₂ = true ∧ b₃ = false := by
      have a : b₃ = false ↔ f.name ∉ seen.val := by rw [← Bool.not_eq_true, l₃]; rfl
      have b : b₁ = false ↔ ¬ Nested leaf := by rw [← Bool.not_eq_true, l₁]
      rw [a, b, l₂]
      constructor
      · rintro ⟨⟨cs, l, h, d, z, o, n⟩, fr⟩
        cases only h; cases Option.some.inj (z.symm.trans leafIs)
        exact ⟨o, n, d, fr⟩
      · rintro ⟨o, n, d, fr⟩; exact ⟨⟨path.val, leaf, there, d, leafIs, o, n⟩, fr⟩
    have shape : validate_fields_loop.body s m fields seen i =
        if leaf.repeated = true then .ok (.done (.Err .InvalidTemplate)) else if b₁ = true then .ok (.done (.Err .InvalidTemplate)) else
        if b₂ = true then (if b₃ = true then .ok (.done (.Err .InvalidTemplate)) else .ok (.cont (⟨seen.val ++ [f.name], by simpa using few⟩, j))) else .ok (.done (.Err .InvalidTemplate)) := by
      have push := alloc.vec.Vec.push_of_lt seen f.name few
      by_cases more : j < fields.len
      · simp only [validate_fields_loop.body, test, ite_true, read, bind_ok, inc, more, shut more, Bool.false_eq_true, ite_false, textIsEmpty, e, decide_false, deref, resolved, branch, tail,
          r₁, r₂, r₃, textClone, push]
      · simp only [validate_fields_loop.body, test, ite_true, read, bind_ok, inc, more, ite_false, textIsEmpty, e, decide_false, Bool.false_eq_true, deref, resolved, branch, tail,
          r₁, r₂, r₃, textClone, push]
    rw [rule, shape]
    cases leaf.repeated <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
      first
        | exact .inl ⟨⟨rfl, rfl, rfl, rfl⟩, _, rfl, rfl⟩
        | exact .inr ⟨by simp, _, rfl⟩
  obtain ⟨b, r, l⟩ := open_test f
  by_cases more : j < fields.len
  · have more' := ShapeBound.below.mp more
    cases b with
    | true =>
      refine .inr ⟨fun h => h.1 more' (l.mp rfl), .InvalidTemplate, ?_⟩
      simp only [validate_fields_loop.body, test, ite_true, read, bind_ok, inc, more, r]
    | false =>
      have shut : ¬ EndsOpen f := fun h => by cases l.mpr h
      simpa [shut] using named _ rfl fun _ => r
  · have more' : ¬ j.val < fields.val.length := mt ShapeBound.below.mpr more
    simpa [more'] using named _ rfl fun h => (more h).elim

/-- The variables of a route, read from the left. -/
def Checks (s : Schema) (m : Str) : List Str → List PathField → Prop
  | _, [] => True
  | seen, f :: fs => (fs ≠ [] → ¬ EndsOpen f) ∧ Fresh s m seen f ∧ Checks s m (after seen f) fs

private theorem checks_run (s : Schema) [NameTables.Indexed s] (m : descriptor.Method) (fields : Slice PathField) (live : ∀ f ∈ fields.val, Live f.name.bytes.val) :
    ∀ (fs : List PathField) (seen : Seen) (i : Std.Usize) (fuel : Nat), fields.val.drop i.val = fs → i.val + fs.length = fields.val.length → seen.val.length ≤ i.val → fs.length < fuel →
      Accepts (iterate (fun t : Seen × Std.Usize => validate_fields_loop.body s m fields t.1 t.2) fuel (seen, i)) (fun _ => Checks s m.input seen.val fs) := by
  have big := fields.bound
  intro fs
  induction fs with
  | nil =>
    intro seen i fuel eq len few budget
    match fuel, budget with
    | k + 1, _ =>
    have stop : ¬ i < fields.len := mt ShapeBound.below.mp (by simp at len; omega)
    rw [iterate_done (y := .Ok ()) (by simp only [validate_fields_loop.body, stop, ite_false])]
    exact .ok fun _ => ⟨fun _ => rfl, fun _ => trivial⟩
  | cons f fs ih =>
    intro seen i fuel eq len few budget
    simp only [List.length_cons] at len budget
    match fuel, budget with
    | k + 1, budget =>
    have lt : i.val < fields.val.length := by omega
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at eq
    let j : Std.Usize := ⟨i.val + 1, by omega⟩
    have step := field_step s m fields seen i j lt rfl (by omega) (live _ (List.getElem_mem lt))
    rw [eq.1] at step
    have more : j.val < fields.val.length ↔ fs ≠ [] := by rw [← List.length_pos_iff]; dsimp [j]; omega
    rw [more] at step
    rcases step with ⟨p, v, r, e⟩ | ⟨no, e, r⟩
    · rw [iterate_step r]
      have grow : (after seen.val f).length ≤ seen.val.length + 1 := by unfold after; split <;> simp
      refine (ih v j k eq.2 (by dsimp [j]; omega) (by rw [e]; dsimp [j]; omega) (by omega)).same fun _ => ?_
      rw [e]; exact ⟨fun h => ⟨p.1, p.2, h⟩, fun h => h.2.2⟩
    · rw [iterate_done r]
      exact .err fun _ h => no ⟨h.1, h.2.1⟩

/-- The variables of a route are declared primitives, each named once, and
    `**` stands at the end. -/
structure Routes (s : Schema) (m : Str) (fields : List PathField) : Prop where
  named : ∀ f ∈ fields, f.name ≠ noName → Variable s m f.name
  once : ((fields.map (·.name)).filter (· ≠ noName)).Nodup
  closed : ∀ f ∈ fields.dropLast, ¬ EndsOpen f

theorem checks_iff {s m} : ∀ {fs : List PathField} {seen : List Str}, Checks s m seen fs ↔ Routes s m fs ∧ ∀ f ∈ fs, f.name ≠ noName → f.name ∉ seen
  | [], seen => ⟨fun _ => ⟨⟨by simp, by simp, by simp⟩, by simp⟩, fun _ => trivial⟩
  | f :: fs, seen => by
    rw [Checks, checks_iff (fs := fs)]
    have last_ : (∀ g ∈ (f :: fs).dropLast, ¬ EndsOpen g) ↔ (fs ≠ [] → ¬ EndsOpen f) ∧ ∀ g ∈ fs.dropLast, ¬ EndsOpen g := by
      cases fs with
      | nil => simp
      | cons g gs => simp [List.dropLast]
    by_cases bare : f.name = noName
    · have a : after seen f = seen := by rw [after, ite_eq_left bare]
      rw [a]
      constructor
      · rintro ⟨c, _, ⟨n, o, l⟩, u⟩
        exact ⟨⟨by simpa [bare] using n, by simpa [bare] using o, last_.mpr ⟨c, l⟩⟩, by simpa [bare] using u⟩
      · rintro ⟨⟨n, o, l⟩, u⟩
        exact ⟨(last_.mp l).1, fun h => (h bare).elim, ⟨by simpa [bare] using n, by simpa [bare] using o, (last_.mp l).2⟩, by simpa [bare] using u⟩
    · have a : after seen f = seen ++ [f.name] := by rw [after, ite_eq_right bare]
      have dup : ((f :: fs).map (·.name)).filter (· ≠ noName) = f.name :: (fs.map (·.name)).filter (· ≠ noName) := by simp [bare]
      rw [a]
      constructor
      · rintro ⟨c, fr, ⟨n, o, l⟩, u⟩
        refine ⟨⟨fun g m h => ?_, ?_, last_.mpr ⟨c, l⟩⟩, fun g m h => ?_⟩
        · rcases List.mem_cons.mp m with rfl | m
          · exact (fr h).1
          · exact n g m h
        · rw [dup, List.nodup_cons]
          refine ⟨fun m => ?_, o⟩
          obtain ⟨m, _⟩ := List.mem_filter.mp m
          obtain ⟨g, m, e⟩ := List.mem_map.mp m
          exact u g m (by rw [e]; exact bare) (by rw [e]; simp)
        · rcases List.mem_cons.mp m with rfl | m
          · exact (fr h).2
          · exact fun k => u g m h (by simp [k])
      · rintro ⟨⟨n, o, l⟩, u⟩
        rw [dup, List.nodup_cons] at o
        refine ⟨(last_.mp l).1, fun h => ⟨n f (by simp) h, u f (by simp) h⟩, ⟨fun g m => n g (by simp [m]), o.2, (last_.mp l).2⟩, fun g m h k => ?_⟩
        rcases List.mem_append.mp k with k | k
        · exact u g (by simp [m]) h k
        · exact o.1 (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g, m, List.mem_singleton.mp k⟩, by simpa using bare⟩)

theorem validate_accepts (s : Schema) [NameTables.Indexed s] (m : descriptor.Method) (fields : Slice PathField) (live : ∀ f ∈ fields.val, Live f.name.bytes.val) :
    Accepts (validate_fields s m fields) (fun _ => Routes s m.input fields.val) :=
  (checks_run s m fields live fields.val (alloc.vec.Vec.new _) ⟨0, by decide⟩ _ rfl (Nat.zero_add _) (Nat.le_refl _) (by
    have := fields.bound; simp only [LoopBound.steps]; omega)).same fun _ => checks_iff.trans (and_iff_left (by simp))

/-! ## The body and the constructor -/

def starText : Str := Str.ofBytes [42]

theorem variable_test (fields : Slice PathField) (name : Str) : Tests (has_variable fields name) (∃ f ∈ fields.val, f.name = name) := by
  have eq_ : ∀ f : PathField, alloc.string.String.eq f.name name = .ok (decide (f.name = name)) := fun f => textEquality f.name name
  suffices ∀ (fs : List PathField) (fuel : Nat), fs.length < fuel → Tests (iterate (has_variable_loop.body name) fuel ⟨fs⟩) (∃ f ∈ fs, f.name = name) from
    this fields.val _ (Nat.lt_succ_self _)
  intro fs
  induction fs with
  | nil =>
    intro fuel budget
    match fuel, budget with
    | k + 1, _ => exact ⟨false, iterate_done (by simp only [has_variable_loop.body, core.slice.iter.IteratorSliceIter.next_nil, bind_ok]), by simp⟩
  | cons f fs ih =>
    intro fuel budget
    match fuel, budget with
    | k + 1, budget =>
    simp only [List.length_cons] at budget
    by_cases h : f.name = name
    · exact ⟨true, iterate_done (by simp only [has_variable_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, eq_, decide_eq_true h, ite_true]), by simp [h]⟩
    · rw [iterate_step (x' := ⟨fs⟩) (by simp only [has_variable_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, eq_, decide_eq_false h, Bool.false_eq_true, ite_false])]
      obtain ⟨b, r, l⟩ := ih k (by omega)
      exact ⟨b, r, by rw [l]; simp [h]⟩

/-- What a route's `body` maps to. `*` is every field that the path does not
    bind. Otherwise it is the JSON name of one singular field that no
    variable binds. GET and DELETE have no body (AIP-131, AIP-135). -/
def BodyOf (s : Schema) (m : Str) (verb : HttpMethod) (fields : List PathField) : Option Str → Option Str → Prop
  | none, out => out = none
  | some path, out => verb ≠ .Get ∧ verb ≠ .Delete ∧
      ((path = starText ∧ out = some starText) ∨
       (path ≠ starText ∧ ∃ input c, Scan.Lookup (fun d : descriptor.schema.Message => d.name = m) s.messages.val (some input) ∧
          FieldLookup.Named input path.bytes.val = some c ∧ c.repeated = false ∧ (∀ f ∈ fields, f.name ≠ c.name) ∧ out = some c.json_name))

theorem body_accepts (s : Schema) [NameTables.Indexed s] (m : descriptor.Method) (verb : HttpMethod) (fields : Slice PathField) (body : Option Str) :
    Accepts (body_mapping s m verb fields body) (BodyOf s m.input verb fields.val body) := by
  cases body with
  | none => exact .ok fun _ => Iff.rfl
  | some path =>
  unfold body_mapping
  dsimp only
  by_cases none_ : verb = .Get ∨ verb = .Delete
  · rcases none_ with rfl | rfl
    · exact .err fun a h => h.1 rfl
    · exact .err fun a h => h.2.1 rfl
  obtain ⟨notGet, notDelete⟩ := not_or.mp none_
  suffices main : Accepts (do
      let b1 ← Str.eq path (Str.ofBytes [42])
      if b1 then let t ← alloc.string.String.from_str (Str.ofBytes [42]); Result.ok (core.result.Result.Ok (some t))
      else
        let o ← descriptor.schema.Schema.message s m.input
        match o with
        | none => Result.ok (core.result.Result.Err GatewayError.UnknownMethod)
        | some input =>
          let t ← core.str.Str.as_bytes path
          let o1 ← descriptor.schema.Message.named input t
          match o1 with
          | none => Result.ok (core.result.Result.Err GatewayError.InvalidBodyMapping)
          | some field =>
            if field.repeated then Result.ok (core.result.Result.Err GatewayError.InvalidBodyMapping)
            else
              let b2 ← has_variable fields field.name
              if b2 then Result.ok (core.result.Result.Err GatewayError.InvalidBodyMapping)
              else let s1 ← alloc.string.String.clone field.json_name; Result.ok (core.result.Result.Ok (some s1))) (BodyOf s m.input verb fields.val (some path)) by
    cases verb with
    | Get => exact (notGet rfl).elim
    | Delete => exact (notDelete rfl).elim
    | Post => exact main
    | Put => exact main
    | Patch => exact main
  have eq_ : Str.eq path (Str.ofBytes [42]) = .ok (decide (path = starText)) := textEquality path starText
  rw [eq_, bind_ok]
  by_cases all : path = starText
  · rw [ite_eq_left (decide_eq_true all)]
    exact .ok fun a => ⟨fun h => by rcases h.2.2 with h | h; exact h.2; exact (h.1 all).elim, fun h => ⟨notGet, notDelete, .inl ⟨all, h⟩⟩⟩
  rw [ite_eq_right (by simp [all])]
  have opened {a} (h : BodyOf s m.input verb fields.val (some path) a) : ∃ input c, Scan.Lookup (fun d : descriptor.schema.Message => d.name = m.input) s.messages.val (some input) ∧
      FieldLookup.Named input path.bytes.val = some c ∧ c.repeated = false ∧ (∀ f ∈ fields.val, f.name ≠ c.name) ∧ a = some c.json_name := by
    rcases h.2.2 with h | h
    · exact (all h.1).elim
    · exact h.2
  obtain ⟨o, look, found⟩ := Lookup.message s m.input
  rw [look, bind_ok]
  cases o with
  | none => exact .err fun a h => by obtain ⟨_, _, l, _⟩ := opened h; cases Scan.Lookup.unique found l
  | some input =>
  dsimp only
  rw [core.str.Str.as_bytes, bind_ok, FieldLookup.named_ok, bind_ok]
  cases named : FieldLookup.Named input path.bytes.val with
  | none => exact .err fun a h => by obtain ⟨_, _, l, n, _⟩ := opened h; cases Scan.Lookup.unique found l; rw [named] at n; cases n
  | some c =>
  have opened {a} (h : BodyOf s m.input verb fields.val (some path) a) : c.repeated = false ∧ (∀ f ∈ fields.val, f.name ≠ c.name) ∧ a = some c.json_name := by
    obtain ⟨_, _, l, n, h⟩ := opened h
    cases Scan.Lookup.unique found l; cases Option.some.inj (named.symm.trans n); exact h
  dsimp only
  cases many : c.repeated with
  | true => rw [ite_eq_left rfl]; exact .err fun a h => by have := (opened h).1; rw [many] at this; cases this
  | false =>
  rw [ite_eq_right (by simp)]
  obtain ⟨b, r, l⟩ := variable_test fields c.name
  rw [r, bind_ok]
  cases b with
  | true => rw [ite_eq_left rfl]; obtain ⟨f, i, e⟩ := l.mp rfl; exact .err fun a h => (opened h).2.1 f i e
  | false =>
  have clear : ∀ f ∈ fields.val, f.name ≠ c.name := fun f i e => by cases l.mpr ⟨f, i, e⟩
  rw [ite_eq_right (by simp), textClone, bind_ok]
  exact .ok fun a => ⟨fun h => (opened h).2.2, fun h => ⟨notGet, notDelete, .inr ⟨all, input, c, found, named, many, clear, h⟩⟩⟩

/-- A registered route (AIP-127). -/
structure Registered (c : descriptor.Catalog) (rpc : Str) (verb : HttpMethod) (template : Str) (body : Option Str) (g : Gateway) : Prop where
  catalog : g.catalog = c
  method : Scan.Lookup (fun m => m.rpc = rpc) c.methods.val (some g.method)
  verb : g.verb = verb
  template : Template template.bytes.val g.fields.val g.suffix
  routes : Routes c.schema g.method.input g.fields.val
  body : BodyOf c.schema g.method.input g.verb g.fields.val body g.body

theorem joined_part {sep : Std.U8} {ps : List (List Std.U8)} : ∀ p ∈ ps, p.length ≤ ([sep].intercalate ps).length := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    intro p m
    cases xs with
    | nil => simp at m; subst m; simp
    | cons y ys =>
      rw [List.intercalate_cons_cons]
      rcases List.mem_cons.mp m with rfl | m
      · simp
      · have := ih p m; simp only [List.length_append]; omega

theorem FieldText.short {raw f} (h : FieldText raw f) : f.name.bytes.val.length ≤ raw.length := by
  cases h with
  | plain _ n => rw [n]; exact Nat.zero_le _
  | @capture inside name spec e c _ n =>
    rw [n, e]
    have : name.length ≤ inside.length := by cases spec <;> (rw [c.1]; simp)
    simp only [List.length_cons, List.length_append]; omega

theorem Template.short {raw fields suffix} (h : Template raw fields suffix) (live : Live raw) :
    (∀ f ∈ fields, Live f.name.bytes.val) ∧ ∀ s, suffix = some s → Live s.bytes.val := by
  obtain ⟨stem, verb, ⟨rest, rfl, c⟩, ⟨ps, some_, rfl, fs⟩, v⟩ := h.reads
  have parts : ([slash].intercalate ps).length ≤ rest.length ∧ ∀ s, suffix = some s → s.bytes.val.length ≤ rest.length := by
    cases verb with
    | none => rw [c.1]; exact ⟨Nat.le_refl _, fun s e => by rw [show suffix = none from v] at e; cases e⟩
    | some back =>
      rw [c.1]
      obtain ⟨_, _, t, e, same⟩ := v
      refine ⟨by simp, fun s h => ?_⟩
      cases Option.some.inj (e.symm.trans h)
      rw [same]; simp; omega
  unfold Live at live ⊢
  simp only [List.length_cons] at live
  refine ⟨fun f m => ?_, fun s e => by have := parts.2 s e; omega⟩
  have : ∃ p ∈ ps, FieldText p f := by
    clear c parts live h some_
    induction fs with
    | nil => cases m
    | cons one _ ih =>
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, by simp, one⟩
      · obtain ⟨p, i, h⟩ := ih m; exact ⟨p, by simp [i], h⟩
  obtain ⟨p, i, h⟩ := this
  have a := joined_part (sep := slash) p i
  have b := h.short
  omega

theorem new_accepts (c : descriptor.Catalog) [NameTables.Indexed c.schema] (rpc : Str) (verb : HttpMethod) (template : Str) (body : Option Str) (live : Live template.bytes.val) :
    Accepts (Gateway.new c rpc verb template body) (Registered c rpc verb template body) := by
  unfold Gateway.new
  obtain ⟨o, look, found⟩ := Lookup.rpc c rpc
  rw [look, bind_ok]
  cases o with
  | none => exact .err fun g h => by cases Scan.Lookup.unique found h.method
  | some method =>
  dsimp only
  have reads := template_finds template live
  have only {a b} := @Finds.unique _ _ _ a b reads
  obtain ⟨o, parse, law⟩ := reads
  rw [parse, bind_ok]
  cases o with
  | none => exact .err fun g h => by cases (law (g.fields, g.suffix)).mpr h.template
  | some p =>
  obtain ⟨fields, suffix⟩ := p
  have good := (law _).mp rfl
  have opened {g} (h : Registered c rpc verb template body g) : g = ⟨c, method, verb, g.body, suffix, fields⟩ := by
    have a := Option.some.inj (Scan.Lookup.unique h.method found)
    have b := only (a := (g.fields, g.suffix)) h.template good
    obtain ⟨x, y, z, w, u, v⟩ := g
    cases h.catalog; cases h.verb; cases a; cases b; rfl
  dsimp only
  obtain ⟨r, checked, law₁⟩ := validate_accepts c.schema method (alloc.vec.Vec.deref fields) (good.short live).1
  rw [checked, bind_ok]
  cases r with
  | Err e => exact .err fun g h => by have r := h.routes; rw [opened h] at r; cases (law₁ ()).mpr r
  | Ok u =>
  have routes := (law₁ u).mp rfl
  change Accepts (do
      let r1 ← body_mapping c.schema method verb (alloc.vec.Vec.deref fields) body
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | .Continue val => Result.ok (core.result.Result.Ok ({ catalog := c, method, verb, body := val, suffix, fields } : Gateway))
      | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Gateway (core.convert.FromSame GatewayError) residual) _
  obtain ⟨r, mapped, law₂⟩ := body_accepts c.schema method verb (alloc.vec.Vec.deref fields) body
  rw [mapped, bind_ok]
  cases r with
  | Err e => exact .err fun g h => by have r := h.body; rw [opened h] at r; cases (law₂ _).mpr r
  | Ok out =>
  have mapping := (law₂ out).mp rfl
  refine .ok fun g => ⟨fun h => ?_, fun h => h ▸ ⟨rfl, found, rfl, good, routes, mapping⟩⟩
  have r := h.body
  rw [opened h] at r ⊢
  have := (law₂ _).mpr r
  cases this; rfl

/-- A registered route decides every target. -/
theorem registered_captures {c rpc verb template body g} (h : Registered c rpc verb template body g) (live : Live template.bytes.val) (method : HttpMethod) (target : Str) :
    Finds (g.captures method target) (fun v => Captured g method target.bytes.val v.val) :=
  captures_finds g method target (h.template.short live).2

#print axioms new_accepts
end AuthzProof.Transcoding
