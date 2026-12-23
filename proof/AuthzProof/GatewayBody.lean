module
public import AuthzProof.GatewayRender
public import AuthzProof.JsonLex

/-! The document that the body of a request starts with, and the size of what
    is read from bytes. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple
open JsonRules (Parse Part Chars Quoted trim Reads arrayLimit trim_le digits_le)

/-! ## Sizes of what is read -/

theorem utf8_length (n : Nat) : (JsonRules.utf8 n).length ≤ 4 := by unfold JsonRules.utf8; (repeat' split) <;> simp

theorem chars_length {l out rest} (h : Chars l out rest) : out.length + rest.length + 1 ≤ l.length := by
  induction h with
  | close => simp
  | plain _ _ _ _ ih => simp only [List.length_cons]; omega
  | escape _ _ _ ih => simp only [List.length_cons]; omega
  | @unicode s u l n m out rest _ _ hex _ _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := hex
    have := utf8_length n
    simp only [List.length_cons, List.length_append]; omega
  | @pair s u l hi m s' u' l' lo m' out rest _ _ hex _ _ e _ _ hex' _ _ _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := hex
    subst e
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := hex'
    have := utf8_length (0x10000 + (hi - 0xD800) * 1024 + (lo - 0xDC00))
    simp only [List.length_cons, List.length_append]; omega

theorem quoted_size {l t rest} (h : Quoted l t rest) : t.bytes.val.length + rest.length + 2 ≤ l.length := by
  obtain ⟨_, _, rfl, _, c, _⟩ := h
  have := chars_length c
  simp only [List.length_map, List.length_cons] at this ⊢; omega

theorem number_size {l rest} (h : JsonRules.Number l rest) : rest.length + 1 ≤ l.length := by
  obtain ⟨a, b, c, s, w, f, e⟩ := h
  have h₁ : a.length ≤ l.length := by cases s <;> simp
  have h₂ : b.length + 1 ≤ a.length := by
    cases w with
    | zero => simp
    | @more _ r _ _ => simp only [List.length_cons]; have := digits_le r; omega
  have h₃ : c.length ≤ b.length := by
    cases f with
    | none => exact Nat.le_refl _
    | @some _ l _ _ => simp only [List.length_cons]; have := digits_le l; omega
  have h₄ : rest.length ≤ c.length := by
    cases e with
    | none => exact Nat.le_refl _
    | @some _ l m _ s _ =>
      have : m.length ≤ l.length := by cases s <;> simp
      have := digits_le m; simp only [List.length_cons]; omega
  omega

theorem word_size {w l rest} (h : JsonRules.Word w l rest) : rest.length + w.length ≤ l.length := by
  obtain ⟨x, e, rfl⟩ := h; rw [← e]; simp; omega

theorem named_size {l t rest} (h : JsonRules.Named l t rest) : t.bytes.val.length + rest.length + 1 ≤ l.length := by
  obtain ⟨a, c, m, q, e, _, rfl⟩ := h
  have := quoted_size q
  have a₁ := trim_le a; have a₂ := trim_le m
  rw [e] at a₁; simp only [List.length_cons] at a₁; omega

/-- A node with short names and texts of its own. -/
def Tame (b : Nat) : json.Value → Prop
  | .Number raw => raw.val.length ≤ b
  | .String t => t.bytes.val.length ≤ b
  | .Object v => ∀ m ∈ v.val, m.1.bytes.val.length ≤ b
  | _ => True

mutual
theorem Holds.small {ns : Cells} {b : Nat} (tame : ∀ v ∈ ns, Tame b v) : ∀ {i t own}, Holds ns i t own → Small b t
  | _, _, _, .null _ => .null
  | _, _, _, .flag _ => .flag
  | _, _, _, .number h => .number (tame _ (List.mem_of_getElem? h))
  | _, _, _, .text h => .text (tame _ (List.mem_of_getElem? h))
  | _, _, _, .list _ kids => .list fun t m => Kids.small tame kids (noName, t) (List.mem_map_of_mem m)
  | _, _, _, .record h kids => .record (fun m i => by
      have := List.mem_map_of_mem (f := fun m : Named_ => m.1) i
      rw [← kids.names] at this
      obtain ⟨x, j, e⟩ := List.mem_map.mp this
      exact e ▸ tame _ (List.mem_of_getElem? h) x j) (Kids.small tame kids)
theorem Kids.small {ns : Cells} {b : Nat} (tame : ∀ v ∈ ns, Tame b v) : ∀ {xs ms own}, Kids ns xs ms own → ∀ m ∈ ms, Small b m.2
  | _, _, _, .nil, m, i => by cases i
  | _, _, _, .cons h kids, m, i => by
    rcases List.mem_cons.mp i with rfl | i
    · exact h.small tame
    · exact Kids.small tame kids m i
end

/-- Reading makes no more nodes than there are bytes, and no name or text
    that is longer than the bytes. -/
theorem parse_size {limit part d l ns rest after} (h : Parse limit part d l ns rest after) : ∀ b, l.length ≤ b → (∀ v ∈ ns, Tame b v) →
    (∀ xs, part = .members xs → ∀ m ∈ xs.val, m.1.bytes.val.length ≤ b) → (ns.length ≤ after.length ∧ after.length + rest.length ≤ ns.length + l.length) ∧ ∀ v ∈ after, Tame b v := by
  have add {b : Nat} {ns : Cells} {v} (h : ∀ v ∈ ns, Tame b v) (t : Tame b v) : ∀ w ∈ ns ++ [v], Tame b w := fun w m => by
    rcases List.mem_append.mp m with m | m
    · exact h w m
    · simp at m; subst m; exact t
  induction h with
  | leaf leaf =>
    intro b le tame _
    cases leaf with
    | string q => have := quoted_size q; exact ⟨by simp; omega, add tame (by change _ ≤ _; omega)⟩
    | null w => have := word_size w; exact ⟨by simp at this ⊢; omega, add tame trivial⟩
    | yes w => have := word_size w; exact ⟨by simp at this ⊢; omega, add tame trivial⟩
    | no w => have := word_size w; exact ⟨by simp at this ⊢; omega, add tame trivial⟩
    | number n e => have := number_size n; exact ⟨by simp; omega, add tame (by change _ ≤ _; rw [e] at le; simp at le; omega)⟩
  | @noItems d b' l e rest ns _ _ t _ =>
    intro b le tame _
    have := trim_le l
    rw [t] at this
    simp only [List.length_cons, List.length_append, List.length_nil] at this le ⊢
    exact ⟨by omega, add tame trivial⟩
  | @items d b' l m rest ns₀ ns₁ ns₂ first one _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro b le tame _
    have := trim_le l
    simp only [List.length_cons] at le ⊢
    obtain ⟨a₁, t₁⟩ := ih₁ b (by omega) tame (fun _ e => (by cases e))
    obtain ⟨a₂, t₂⟩ := ih₂ b (by omega) t₁ (fun _ e => (by cases e))
    exact ⟨by omega, t₂⟩
  | @lastItem d l b' rest ns xs t _ =>
    intro b le tame _
    have := trim_le l
    rw [t] at this
    simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
    exact ⟨by omega, add tame trivial⟩
  | @nextItem d l b' m a rest ns₀ ns₁ ns₂ next xs ys t _ _ _ _ _ _ ih₁ ih₂ =>
    intro b le tame _
    have h := trim_le l
    have := trim_le m
    rw [t] at h
    simp only [List.length_cons] at h
    obtain ⟨a₁, t₁⟩ := ih₁ b (by omega) tame (fun _ e => (by cases e))
    obtain ⟨a₂, t₂⟩ := ih₂ b (by omega) t₁ (fun _ e => (by cases e))
    exact ⟨by omega, t₂⟩
  | @noMembers d b' l e rest ns _ _ t _ =>
    intro b le tame _
    have := trim_le l
    rw [t] at this
    simp only [List.length_cons, List.length_append, List.length_nil] at this le ⊢
    exact ⟨by omega, add tame fun _ m => (by cases m)⟩
  | @members d b' l t k m rest ns₀ ns₁ ns₂ first one _ _ name _ _ e _ ih₁ ih₂ =>
    intro b le tame _
    have := trim_le l
    have := named_size name
    simp only [List.length_cons] at le ⊢
    obtain ⟨a₁, t₁⟩ := ih₁ b (by omega) tame (fun _ e => (by cases e))
    obtain ⟨a₂, t₂⟩ := ih₂ b (by omega) t₁ (fun _ same x i => by cases same; rw [e] at i; simp at i; subst i; change t.bytes.val.length ≤ b; omega)
    exact ⟨by omega, t₂⟩
  | @lastMember d l b' rest ns xs t _ =>
    intro b le tame names
    have := trim_le l
    rw [t] at this
    simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
    exact ⟨by omega, add tame (names xs rfl)⟩
  | @nextMember d l b' m t k a rest ns₀ ns₁ ns₂ next xs ys e _ _ name _ _ grown _ ih₁ ih₂ =>
    intro b le tame names
    have h := trim_le l
    have := trim_le m
    have := named_size name
    rw [e] at h
    simp only [List.length_cons] at h
    obtain ⟨a₁, t₁⟩ := ih₁ b (by omega) tame (fun _ e => (by cases e))
    obtain ⟨a₂, t₂⟩ := ih₂ b (by omega) t₁ (fun _ same x i => by
      cases same
      rw [grown] at i
      rcases List.mem_append.mp i with i | i
      · exact names xs rfl x i
      · simp at i; subst i; change t.bytes.val.length ≤ b; omega)
    exact ⟨by omega, t₂⟩

/-- The bytes are one JSON document (§4.4), and `t` is its value. -/
def Document (bytes : List Std.U8) (t : Tree) : Prop := ∃ doc, Reads (arrayLimit false) bytes doc ∧ Whole doc.nodes.val doc.root.val t

theorem reads_unique {bytes : Slice Std.U8} {d e} (h : Reads (arrayLimit false) bytes.val d) (g : Reads (arrayLimit false) bytes.val e) : d = e :=
  core.result.Result.Ok.inj (Result.ok.inj (((JsonRules.parse_ok_iff bytes false d).mpr h).symm.trans ((JsonRules.parse_ok_iff bytes false e).mpr g)))

theorem Document.unique {bytes : Slice Std.U8} {t u} (h : Document bytes.val t) (g : Document bytes.val u) : t = u := by
  obtain ⟨d, r, o, h, _⟩ := h; obtain ⟨e, s, p, g, _⟩ := g
  cases reads_unique r s; exact (h.unique g).1

/-- A document, and room for what a request adds to it. -/
theorem reads_room {bytes doc} (h : Reads (arrayLimit false) bytes doc) : ∃ t, Whole doc.nodes.val doc.root.val t ∧ Small 4194304 t ∧ doc.nodes.val.length ≤ 4194304 := by
  obtain ⟨t, whole⟩ := reads_whole h
  obtain ⟨fits, _, rest, p, _, _⟩ := h
  have := trim_le bytes
  obtain ⟨n, tame⟩ := parse_size p 4194304 (by omega) (fun _ m => (by cases m)) (fun _ e => (by cases e))
  obtain ⟨own, holds, d⟩ := whole
  exact ⟨t, ⟨own, holds, d⟩, holds.small tame, by have := n.2; simp only [List.length_nil] at this; omega⟩

/-! ## The first document -/

/-- The document before any path variable or query parameter
    (`google/api/http.proto`): nothing, the whole input message, or one field
    of it. -/
inductive Started (mapping : Option Str) (body : List Std.U8) : Tree → Prop
  | empty : body = [] → Started mapping body (.record [])
  | message {ms} : body ≠ [] → mapping = some starText → Document body (.record ms) → Started mapping body (.record ms)
  | field {f t} : body ≠ [] → mapping = some f → f ≠ starText → Document body t → Started mapping body (.record [(f, t)])

theorem Started.unique {mapping} {body : Slice Std.U8} {t u} (h : Started mapping body.val t) (g : Started mapping body.val u) : t = u := by
  cases h with
  | empty e => cases g with | empty => rfl | message n => exact (n e).elim | field n => exact (n e).elim
  | message n m d =>
    cases g with
    | empty e => exact (n e).elim
    | message _ _ d' => exact d.unique d'
    | field _ m' s => exact (s (Option.some.inj (m'.symm.trans m))).elim
  | field n m s d =>
    cases g with
    | empty e => exact (n e).elim
    | message _ m' => exact (s (Option.some.inj (m.symm.trans m'))).elim
    | field _ m' _ d' => cases Option.some.inj (m.symm.trans m'); rw [d.unique d']

theorem body_exact (mapping : Option Str) (body : Slice Std.U8) : ∃ r, parse_body mapping body = .ok r ∧
    ((∃ doc t, r = .Ok doc ∧ Started mapping body.val t ∧ Whole doc.nodes.val doc.root.val t ∧ (∀ b, 4194304 ≤ b → (∀ f, mapping = some f → f.bytes.val.length ≤ b) → Small b t) ∧
        doc.nodes.val.length ≤ 4194305) ∨
     ((∃ e, r = .Err e) ∧ ∀ t, ¬ Started mapping body.val t)) := by
  have grow {a b : Nat} (le : a ≤ b) : ∀ {t}, Small a t → Small b t := fun h => by
    induction h with
    | null => exact .null
    | flag => exact .flag
    | number h => exact .number (Nat.le_trans h le)
    | text h => exact .text (Nat.le_trans h le)
    | list _ ih => exact .list ih
    | record n _ ih => exact .record (fun m i => Nat.le_trans (n m i) le) ih
  unfold parse_body
  rw [Primitives.slice_is_empty_exact, bind_ok]
  by_cases empty : body.val = []
  · rw [ite_eq_left (decide_eq_true empty)]
    let nodes : alloc.vec.Vec json.Value := ⟨[.Object (alloc.vec.Vec.new _)], by change 1 < _; decide⟩
    rw [show alloc.vec.Vec.push (alloc.vec.Vec.new json.Value) (json.Value.Object (alloc.vec.Vec.new (alloc.string.String × Std.Usize))) = .ok nodes from
      alloc.vec.Vec.push_of_lt _ _ (by change 0 + 1 < _; decide), bind_ok]
    exact ⟨_, rfl, .inl ⟨_, _, rfl, .empty empty, ⟨[0], .record rfl .nil, by simp⟩, fun _ _ _ => .of (by simp), by change 1 ≤ _; omega⟩⟩
  rw [ite_eq_right (by simp [empty])]
  cases mapping with
  | none => exact ⟨_, rfl, .inr ⟨⟨_, rfl⟩, fun t h => by cases h with | empty e => exact empty e | message _ m => cases m | field _ m => cases m⟩⟩
  | some f =>
  dsimp only
  obtain ⟨r, run, good, bad⟩ := JsonRules.parse_exact body false
  rw [run, bind_ok]
  cases r with
  | Err e =>
    have none_ := bad.mp ⟨e, rfl⟩
    exact ⟨_, rfl, .inr ⟨⟨_, rfl⟩, fun t h => by
      cases h with
      | empty e => exact empty e
      | message _ _ d => obtain ⟨doc, r, _⟩ := d; exact none_ ⟨doc, r⟩
      | field _ _ _ d => obtain ⟨doc, r, _⟩ := d; exact none_ ⟨doc, r⟩⟩⟩
  | Ok doc =>
  have reads := (good doc).mp rfl
  obtain ⟨t, whole, small, few⟩ := reads_room reads
  have eq_ : Str.eq f (Str.ofBytes [42]) = .ok (decide (f = starText)) := textEquality f starText
  simp only [alloc.string.String.as_str, bind_ok, eq_]
  by_cases all : f = starText
  · simp only [decide_eq_true all, ite_true]
    obtain ⟨own, holds, d⟩ := id whole
    have read : ∀ {v}, doc.nodes.val[doc.root.val]? = some v → alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice json.Value) doc.nodes doc.root = .ok v := fun at_ => by
      rw [alloc.vec.Vec.index_usize_eq]; exact Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp at_)
    have refuse {x : Tree} (same : t = x) (no : ∀ ms, x ≠ .record ms) : ∀ u, ¬ Started (some f) body.val u := fun u h => by
      cases h with
      | empty e => exact empty e
      | message _ _ g => exact no _ (same ▸ Document.unique ⟨doc, reads, whole⟩ g)
      | field _ m s => cases m; exact s all
    cases holds with
    | null h => exact ⟨.Err .MalformedBody, by simp only [read h, bind_ok, Bool.false_eq_true, ite_false], .inr ⟨⟨_, rfl⟩, refuse rfl (by simp)⟩⟩
    | flag h => exact ⟨.Err .MalformedBody, by simp only [read h, bind_ok, Bool.false_eq_true, ite_false], .inr ⟨⟨_, rfl⟩, refuse rfl (by simp)⟩⟩
    | number h => exact ⟨.Err .MalformedBody, by simp only [read h, bind_ok, Bool.false_eq_true, ite_false], .inr ⟨⟨_, rfl⟩, refuse rfl (by simp)⟩⟩
    | text h => exact ⟨.Err .MalformedBody, by simp only [read h, bind_ok, Bool.false_eq_true, ite_false], .inr ⟨⟨_, rfl⟩, refuse rfl (by simp)⟩⟩
    | list h => exact ⟨.Err .MalformedBody, by simp only [read h, bind_ok, Bool.false_eq_true, ite_false], .inr ⟨⟨_, rfl⟩, refuse rfl (by simp)⟩⟩
    | record h =>
      exact ⟨.Ok doc, by simp only [read h, bind_ok], .inl ⟨doc, _, rfl, .message empty (by rw [all]) ⟨doc, reads, whole⟩, whole, fun b le _ => grow le small, by omega⟩⟩
  · simp only [decide_eq_false all, Bool.false_eq_true, ite_false, bind_ok, textClone]
    have wide : 4194306 < UScalarTy.Usize.size := by decide
    let fields : alloc.vec.Vec (Str × Std.Usize) := ⟨[(f, doc.root)], by change 1 < _; omega⟩
    let nodes : alloc.vec.Vec json.Value := ⟨doc.nodes.val ++ [.Object fields], by simp; omega⟩
    rw [show alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.string.String × Std.Usize)) (f, doc.root) = .ok fields from alloc.vec.Vec.push_of_lt _ _ (by change 0 + 1 < _; decide), bind_ok,
      show alloc.vec.Vec.push doc.nodes (json.Value.Object fields) = .ok nodes from alloc.vec.Vec.push_of_lt _ _ (by omega), bind_ok]
    obtain ⟨own, holds, d⟩ := id whole
    have place : (alloc.vec.Vec.len doc.nodes).val = doc.nodes.val.length := alloc.vec.Vec.len_val _
    have kept : ∀ j ∈ own, nodes.val[j]? = doc.nodes.val[j]? := fun j m => List.getElem?_append_left (holds.inside j m)
    refine ⟨_, rfl, .inl ⟨_, .record [(f, t)], rfl, .field empty rfl all ⟨doc, reads, whole⟩, ⟨_, .record (v := fields) ?_ (.cons (holds.frame kept) .nil), ?_⟩, fun b le names => ?_, ?_⟩⟩
    · change (doc.nodes.val ++ [_])[(alloc.vec.Vec.len doc.nodes).val]? = _; rw [place]; simp
    · rw [List.append_nil]
      refine List.nodup_cons.mpr ⟨fun m => ?_, d⟩
      have := holds.inside _ m
      change (alloc.vec.Vec.len doc.nodes).val < _ at this; omega
    · exact .of fun m i => by simp at i; subst i; exact ⟨names f rfl, grow le small⟩
    · change (doc.nodes.val ++ [_]).length ≤ _; simp; omega

#print axioms body_exact
end AuthzProof.Transcoding
