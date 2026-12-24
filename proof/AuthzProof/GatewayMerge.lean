module
public import AuthzProof.GatewayBind
public import AuthzProof.GatewayNew

/-! The body of the request, with every path variable and then every query
    parameter put into it. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple

/-! ## Sizes -/

/-- Each name and each text in the document has at most `b` bytes. -/
inductive Small (b : Nat) : Tree → Prop
  | null : Small b .null
  | flag {v} : Small b (.flag v)
  | number {raw} : raw.val.length ≤ b → Small b (.number raw)
  | text {t} : t.bytes.val.length ≤ b → Small b (.text t)
  | list {ts} : (∀ t ∈ ts, Small b t) → Small b (.list ts)
  | record {ms : List Named_} : (∀ m ∈ ms, m.1.bytes.val.length ≤ b) → (∀ m ∈ ms, Small b m.2) → Small b (.record ms)

theorem Small.members {b ms} (h : Small b (.record ms)) : ∀ m ∈ ms, m.1.bytes.val.length ≤ b ∧ Small b m.2 := by cases h with | record h k => exact fun m i => ⟨h m i, k m i⟩
theorem Small.of {b} {ms : List Named_} (h : ∀ m ∈ ms, m.1.bytes.val.length ≤ b ∧ Small b m.2) : Small b (.record ms) := .record (fun m i => (h m i).1) fun m i => (h m i).2
theorem Small.items {b ts} (h : Small b (.list ts)) : ∀ t ∈ ts, Small b t := by cases h with | list h => exact h

theorem Slot.small {b c ms o f} (h : Slot c ms o f) (s : Small b (.record ms)) (n : c.json_name.bytes.val.length ≤ b) :
    (∀ t, o = some t → Small b t) ∧ ∀ v, Small b v → Small b (.record (f.members v)) := by
  cases h with
  | new =>
    refine ⟨fun _ e => (by cases e), fun v k => .of fun m i => ?_⟩
    · rcases List.mem_append.mp i with i | i
      · exact s.members m i
      · simp at i; subst i; exact ⟨n, k⟩
  | @old pre k t post e =>
    subst e
    refine ⟨fun _ e => (by cases e; exact (s.members (k, t) (by simp)).2), fun v g => .of fun m i => ?_⟩
    rcases List.mem_append.mp i with i | i
    · exact s.members m (by simp [i])
    · rcases List.mem_cons.mp i with rfl | i
      · exact ⟨(s.members (k, t) (by simp)).1, g⟩
      · exact s.members m (by simp [i])

theorem Down.small {b cs t fs u} (h : Down cs t fs u) (s : Small b t) (n : ∀ c ∈ cs, c.json_name.bytes.val.length ≤ b) :
    Small b u ∧ ∀ v, Small b v → Small b (plug fs v) := by
  induction h with
  | here => exact ⟨s, fun _ h => h⟩
  | @next c cs ms o f fs t slot _ ih =>
    obtain ⟨inner, outer⟩ := slot.small s (n _ (by simp))
    obtain ⟨a, g⟩ := ih (by cases o with | none => exact .of (by simp) | some t => exact inner t rfl) (fun c m => n c (by simp [m]))
    refine ⟨a, fun v h => ?_⟩
    rw [plug_append]
    exact outer _ (g v h)

theorem Scalar.small {b c text t} (h : Scalar c text t) (n : text.bytes.val.length ≤ b) : Small b t := by
  cases h with
  | yes => exact .flag
  | no => exact .flag
  | number _ _ _ e => exact .number (by rw [e]; exact n)
  | text => exact .text n

theorem Binds.small {b q path text s s'} (h : Binds q path text s s') (t : Small b s.1) (n : ∀ c ∈ path, c.json_name.bytes.val.length ≤ b) (m : text.bytes.val.length ≤ b) : Small b s'.1 := by
  obtain ⟨cs, c, fs, ms, o, f, v, rfl, d, slot, leaf, rfl⟩ := h
  obtain ⟨a, g⟩ := d.small t fun c m => n c (by simp [m])
  obtain ⟨inner, outer⟩ := slot.small a (n c (by simp))
  refine g _ (outer _ ?_)
  cases leaf with
  | set _ _ s => exact s.small m
  | same => exact inner _ rfl
  | first _ _ s => exact .list fun t i => by simp at i; subst i; exact s.small m
  | more _ _ _ s =>
    refine .list fun t i => ?_
    · rcases List.mem_append.mp i with i | i
      · exact (inner _ rfl).items t i
      · simp at i; subst i; exact s.small m

/-! ## The values in turn -/

/-- A field that a query parameter can set: not in a mapped body, and not a
    repeated message (`google/api/http.proto`). -/
def Parameter (body : Option Str) (path : List Column) : Prop :=
  (∀ f, body = some f → f ≠ starText ∧ ∀ c, path.head? = some c → f ≠ c.json_name) ∧ ∀ c, path.getLast? = some c → ¬ (c.repeated = true ∧ Nested c)

theorem parameter_accepts (body : Option Str) (path : Slice Column) (full : path.val ≠ []) : Accepts (check_parameter body path) (fun _ => Parameter body path.val) := by
  have pos : 0 < path.val.length := List.length_pos_iff.mpr full
  let i : Std.Usize := ⟨path.val.length - 1, by have := path.bound; omega⟩
  have less : path.len - (⟨1, by decide⟩ : Std.Usize) = Result.ok i := UScalar.sub_eq_ok_iff.mpr (by dsimp [i]; rw [Slice.len_val]; omega)
  have lt : i.val < path.val.length := by dsimp [i]; omega
  have leaf : Slice.index_usize path i = .ok (path.val[i.val]'lt) := Slice.index_usize_of_lt _ _ lt
  have final : path.val.getLast? = some (path.val[i.val]'lt) := by rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem lt
  have first : Slice.index_usize path (⟨0, by decide⟩ : Std.Usize) = .ok (path.val[0]'pos) := Slice.index_usize_of_lt _ _ pos
  have front : path.val.head? = some (path.val[0]'pos) := by rw [List.head?_eq_getElem?]; exact List.getElem?_eq_getElem pos
  generalize path.val[i.val]'lt = c at leaf final
  generalize path.val[0]'pos = d at first front
  have rest (ok : ∀ f, body = some f → f ≠ starText ∧ ∀ c, path.val.head? = some c → f ≠ c.json_name) : Accepts (do
      let i := Slice.len path
      let i1 ← i - (⟨1, by decide⟩ : Std.Usize)
      let leaf ← Slice.index_usize path i1
      if leaf.repeated then do
        let b1 ← is_message leaf
        if b1 then Result.ok (core.result.Result.Err GatewayError.UnknownField) else Result.ok (core.result.Result.Ok ())
      else Result.ok (core.result.Result.Ok ())) (fun _ : Unit => Parameter body path.val) := by
    dsimp only
    rw [less, bind_ok, leaf, bind_ok]
    cases many : c.repeated with
    | false => rw [ite_eq_right (by simp)]; exact .ok fun _ => ⟨fun _ => rfl, fun _ => ⟨ok, fun e h => by cases final.symm.trans h; simp [many]⟩⟩
    | true =>
      obtain ⟨b, r, l⟩ := nested_test c
      rw [ite_eq_left rfl, r, bind_ok]
      cases b with
      | true => rw [ite_eq_left rfl]; exact .err fun _ h => h.2 c final ⟨many, l.mp rfl⟩
      | false => rw [ite_eq_right (by simp)]; exact .ok fun _ => ⟨fun _ => rfl, fun _ => ⟨ok, fun e h => by cases final.symm.trans h; exact fun h => by cases l.mpr h.2⟩⟩
  unfold check_parameter
  rw [Primitives.slice_is_empty_exact, bind_ok, ite_eq_right (by simpa using full)]
  cases body with
  | none => exact rest fun _ h => (by cases h)
  | some f =>
    have eq₁ : Str.eq f (Str.ofBytes [42]) = .ok (decide (f = starText)) := textEquality f starText
    have eq₂ : alloc.string.String.eq f d.json_name = .ok (decide (f = d.json_name)) := textEquality f d.json_name
    simp only [alloc.string.String.as_str, bind_ok, eq₁]
    by_cases all : f = starText
    · simp only [decide_eq_true all, ite_true]
      exact .err fun _ h => (h.1 f rfl).1 all
    simp only [decide_eq_false all, Bool.false_eq_true, ite_false, bind_ok, first, eq₂]
    by_cases same : f = d.json_name
    · simp only [decide_eq_true same, ite_true]
      exact .err fun _ h => (h.1 f rfl).2 d front same
    simp only [decide_eq_false same, Bool.false_eq_true, ite_false]
    exact rest fun _ h => by cases h; exact ⟨all, fun _ h => by cases front.symm.trans h; exact same⟩

/-- Put each value in the document, in order. `query` is absent for the path
    variables, and holds the body mapping for the query parameters. -/
inductive Merged (s : Schema) (m : Str) (query : Option (Option Str)) : List (Str × Str) → Tree × Places → Tree → Prop
  | done {t ps} : Merged s m query [] (t, ps) t
  | next {name text rest st st' t cs} : FieldPath s m name.bytes.val cs → (∀ body, query = some body → Parameter body cs) → Binds query.isSome cs text st st' →
      Merged s m query rest st' t → Merged s m query ((name, text) :: rest) st t

theorem Walk.sized {s m ns cs} (h : Walk s m ns cs) : cs.length = ns.length := by
  induction h with
  | leaf => rfl
  | child _ _ _ _ _ _ ih => simp [ih]

theorem FieldPath.short {s m raw cs} (h : FieldPath s m raw cs) : cs.length ≤ 64 := by
  obtain ⟨_, _, _, few, w⟩ := h; rw [w.sized]; exact few

theorem FieldPath.full {s m raw cs} (h : FieldPath s m raw cs) : cs ≠ [] := by
  obtain ⟨_, _, _, _, w⟩ := h; cases w <;> simp

theorem FieldPath.unique {s m raw a b} (h : FieldPath s m raw a) (k : FieldPath s m raw b) : a = b := by
  obtain ⟨_, ns, e, few, w⟩ := h; obtain ⟨_, ns', e', few', w'⟩ := k
  have same : ns = ns' := by
    have := e.trans e'.symm
    clear e e' w w' few few'
    induction ns generalizing ns' with
    | nil => cases ns' with | nil => rfl | cons => simp at this
    | cons x xs ih =>
      cases ns' with
      | nil => simp at this
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at this
        rw [NameParse.str_ext this.1, ih ys this.2]
  cases same; exact w.unique w'

theorem Merged.unique {s m q ps st a b} (h : Merged s m q ps st a) (k : Merged s m q ps st b) : a = b := by
  induction h generalizing b with
  | done => cases k; rfl
  | next p _ x _ ih =>
    cases k with
    | next p' _ x' k => cases p.unique p'; cases x.unique x'; exact ih k

/-- The JSON names that a schema gives its fields have at most `b` bytes. -/
def Titled (b : Nat) (s : Schema) : Prop := ∀ d ∈ s.messages.val, ∀ c ∈ d.fields.val, c.json_name.bytes.val.length ≤ b

theorem FieldPath.titled {b s m raw cs} (h : FieldPath s m raw cs) (t : Titled b s) : ∀ c ∈ cs, c.json_name.bytes.val.length ≤ b := by
  obtain ⟨_, ns, e, few, w⟩ := h
  clear e few
  have one {m n c} (d : Declares s m n c) : c.json_name.bytes.val.length ≤ b := by
    obtain ⟨input, i, l, _, e⟩ := d
    exact t input (Scan.First.mem (P := fun d : descriptor.schema.Message => d.name = m) l) c (List.mem_of_getElem? e)
  induction w with
  | leaf d => intro c i; simp at i; subst i; exact one d
  | child d _ _ _ _ _ ih => intro c i; rcases List.mem_cons.mp i with rfl | i; exact one d; exact ih c i

theorem Merged.small {b s m q ps st t} (h : Merged s m q ps st t) (n : Titled b s) (k : Small b st.1) (l : ∀ p ∈ ps, p.2.bytes.val.length ≤ b) : Small b t := by
  induction h with
  | done => exact k
  | next p _ g _ ih => exact ih (g.small k (p.titled n) (l (_, _) (List.mem_cons_self ..))) fun p i => l p (by simp [i])

private theorem merge_run (s : Schema) [NameTables.Indexed s] (method : descriptor.Method) (query : Option (Option Str)) : ∀ (pairs : List (Str × Str)) (doc : Doc) (seen : SeenIds) (t : Tree) (ps : Places) (fuel : Nat),
    pairs.length < fuel → (∀ p ∈ pairs, Live p.1.bytes.val) → Whole doc.nodes.val doc.root.val t → Marks doc.nodes.val doc.root.val seen.val ps →
    doc.nodes.val.length + 65 * pairs.length + 70 < UScalarTy.Usize.size → seen.val.length + pairs.length < UScalarTy.Usize.size →
    ∃ r doc', iterate (fun st : core.slice.iter.Iter (Str × Str) × Doc × Option (Option Str) × SeenIds => merge_loop.body s method st.1 st.2.1 st.2.2.1 st.2.2.2) fuel (⟨pairs⟩, doc, query, seen) = .ok (r, doc') ∧
      ((∃ t', r = .Ok () ∧ Merged s method.input query pairs (t, ps) t' ∧ Whole doc'.nodes.val doc'.root.val t' ∧ doc'.nodes.val.length ≤ doc.nodes.val.length + 65 * pairs.length) ∨
       ((∃ e, r = .Err e) ∧ ∀ t', ¬ Merged s method.input query pairs (t, ps) t')) := by
  intro pairs
  induction pairs with
  | nil =>
    intro doc seen t ps fuel budget _ whole _ _ _
    match fuel, budget with
    | n + 1, _ => exact ⟨.Ok (), doc, iterate_done (by simp only [merge_loop.body, core.slice.iter.IteratorSliceIter.next_nil, bind_ok]), .inl ⟨t, rfl, .done, whole, by simp⟩⟩
  | cons p pairs ih =>
    intro doc seen t ps fuel budget live whole marks room few
    simp only [List.length_cons] at budget room few
    match fuel, budget with
    | n + 1, budget =>
    obtain ⟨name, text⟩ := p
    obtain ⟨r, found, paths⟩ := resolve_accepts s method name (live (name, text) (by simp))
    have refuse {x : Result (ControlFlow (core.slice.iter.Iter (Str × Str) × Doc × Option (Option Str) × SeenIds) (core.result.Result Unit GatewayError × Doc))} {e : GatewayError} {d : Doc}
        (run : merge_loop.body s method ⟨(name, text) :: pairs⟩ doc query seen = x) (is : x = .ok (.done (.Err e, d)))
        (no : ∀ t', ¬ Merged s method.input query ((name, text) :: pairs) (t, ps) t') :
        ∃ r doc', iterate (fun st : core.slice.iter.Iter (Str × Str) × Doc × Option (Option Str) × SeenIds => merge_loop.body s method st.1 st.2.1 st.2.2.1 st.2.2.2) (n + 1) (⟨(name, text) :: pairs⟩, doc, query, seen) = .ok (r, doc') ∧
          ((∃ t', r = .Ok () ∧ Merged s method.input query ((name, text) :: pairs) (t, ps) t' ∧ Whole doc'.nodes.val doc'.root.val t' ∧ doc'.nodes.val.length ≤ doc.nodes.val.length + 65 * ((name, text) :: pairs).length) ∨
           ((∃ e, r = .Err e) ∧ ∀ t', ¬ Merged s method.input query ((name, text) :: pairs) (t, ps) t')) :=
      ⟨_, _, iterate_done (run.trans is), .inr ⟨⟨_, rfl⟩, no⟩⟩
    cases r with
    | Err e =>
      refine refuse (e := e) (d := doc) rfl (by simp only [merge_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, found, core.result.Result.Insts.CoreOpsTry.branch]; rfl) fun t' h => ?_
      cases h with | @next _ _ _ _ _ _ cs p =>
      have short := p.short
      cases (paths ⟨cs, by have : (64 : Nat) < UScalarTy.Usize.size := by decide
                           omega⟩).mpr p
    | Ok path =>
    have field := (paths path).mp rfl
    have short := field.short
    obtain ⟨⟨r, doc₁, seen₁⟩, bound, res⟩ := bind_exact doc (alloc.vec.Vec.deref path) text seen query.isSome field.full whole marks (by change _ + path.val.length + 4 < _; omega) (by omega)
    -- What the value leaves, when the field can take one.
    have go (ok : ∀ body, query = some body → Parameter body path.val) (good : r = .Ok () → merge_loop.body s method ⟨(name, text) :: pairs⟩ doc query seen = .ok (.cont (⟨pairs⟩, doc₁, query, seen₁)))
        (bad : ∀ e, r = .Err e → merge_loop.body s method ⟨(name, text) :: pairs⟩ doc query seen = .ok (.done (.Err e, doc₁))) :
        ∃ r doc', iterate (fun st : core.slice.iter.Iter (Str × Str) × Doc × Option (Option Str) × SeenIds => merge_loop.body s method st.1 st.2.1 st.2.2.1 st.2.2.2) (n + 1) (⟨(name, text) :: pairs⟩, doc, query, seen) = .ok (r, doc') ∧
          ((∃ t', r = .Ok () ∧ Merged s method.input query ((name, text) :: pairs) (t, ps) t' ∧ Whole doc'.nodes.val doc'.root.val t' ∧ doc'.nodes.val.length ≤ doc.nodes.val.length + 65 * ((name, text) :: pairs).length) ∨
           ((∃ e, r = .Err e) ∧ ∀ t', ¬ Merged s method.input query ((name, text) :: pairs) (t, ps) t')) := by
      rcases res with ⟨t₁, ps₁, same, binds, whole₁, marks₁, after⟩ | ⟨⟨e, same⟩, no⟩
      · have size : doc₁.nodes.val.length ≤ doc.nodes.val.length + (path.val.length + 1) := after.size
        have more : seen₁.val.length = seen.val.length + 1 := by
          rw [marks₁.length, marks.length]
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, e⟩ := binds
          rw [(Prod.mk.inj e).2]; simp
        rw [iterate_step (x' := (⟨pairs⟩, doc₁, query, seen₁)) (good same)]
        obtain ⟨r, doc', run, res⟩ := ih doc₁ seen₁ t₁ ps₁ n (by omega) (fun p i => live p (by simp [i])) whole₁ marks₁ (by omega) (by omega)
        refine ⟨r, doc', run, ?_⟩
        rcases res with ⟨t', rfl, m, w, l⟩ | ⟨e, no⟩
        · exact .inl ⟨t', rfl, .next field ok binds m, w, by simp only [List.length_cons]; omega⟩
        · refine .inr ⟨e, fun t' h => ?_⟩
          cases h with | next p _ b h => cases p.unique field; cases b.unique binds; exact no t' h
      · refine refuse (e := e) (d := doc₁) (bad e same) rfl fun t' h => ?_
        cases h with | next p _ b h => cases p.unique field; exact no _ b
    cases query with
    | none =>
      refine go (fun _ h => (by cases h)) ?_ ?_
      all_goals
       have bound : bind_value doc (alloc.vec.Vec.deref path) text seen (core.option.Option.is_some (none : Option (Option Str))) = .ok (r, doc₁, seen₁) := bound
       simp only [merge_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, found, core.result.Result.Insts.CoreOpsTry.branch, bound]
       intros; subst_vars; rfl
    | some body =>
      have bound : bind_value doc (alloc.vec.Vec.deref path) text seen (core.option.Option.is_some (some body)) = .ok (r, doc₁, seen₁) := bound
      obtain ⟨c, check, checks⟩ := parameter_accepts body (alloc.vec.Vec.deref path) field.full
      cases c with
      | Err e =>
        refine refuse (e := e) (d := doc) rfl (by simp only [merge_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, found, core.result.Result.Insts.CoreOpsTry.branch, check]; rfl) fun t' h => ?_
        cases h with | next p ok => cases p.unique field; cases (checks ()).mpr (ok body rfl)
      | Ok u =>
        refine go (fun _ h => by cases h; exact (checks u).mp rfl) ?_ ?_
        all_goals
         simp only [merge_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, alloc.string.String.deref, alloc.string.String.as_str, found, core.result.Result.Insts.CoreOpsTry.branch, check, bound]
         intros; subst_vars; rfl

theorem merge_exact (s : Schema) [NameTables.Indexed s] (method : descriptor.Method) (query : Option (Option Str)) (pairs : Slice (Str × Str)) (doc : Doc) {t : Tree} (live : ∀ p ∈ pairs.val, Live p.1.bytes.val)
    (whole : Whole doc.nodes.val doc.root.val t) (room : doc.nodes.val.length + 65 * pairs.val.length + 70 < UScalarTy.Usize.size) :
    ∃ r doc', merge s method doc pairs query = .ok (r, doc') ∧
      ((∃ t', r = .Ok () ∧ Merged s method.input query pairs.val (t, []) t' ∧ Whole doc'.nodes.val doc'.root.val t' ∧ doc'.nodes.val.length ≤ doc.nodes.val.length + 65 * pairs.val.length) ∨
       ((∃ e, r = .Err e) ∧ ∀ t', ¬ Merged s method.input query pairs.val (t, []) t')) :=
  merge_run s method query pairs.val doc (alloc.vec.Vec.new _) t [] _ (Nat.lt_succ_self _) live whole .nil room (by change 0 + _ < _; omega)

#print axioms merge_exact
end AuthzProof.Transcoding
