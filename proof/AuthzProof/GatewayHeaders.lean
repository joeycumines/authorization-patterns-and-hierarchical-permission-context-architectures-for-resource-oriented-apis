module
public import AuthzProof.GatewayQuery
public import AuthzProof.ContextJsonFields

/-! §4.3 metadata over HTTP. A header name is a token of RFC 9110, compared
    without regard to case, and `-` is read as `_`. The two names of this
    protocol may occur once, with one value that was never comma-joined. Any
    other header is left out, never trusted and never refused. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple

abbrev Header := Str × Str

/-- `tchar` of RFC 9110. -/
def TokenChar (b : Std.U8) : Prop :=
  AlphaNum b ∨ b.val ∈ [33, 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126]
def Token (bs : List Std.U8) : Prop := bs ≠ [] ∧ ∀ b ∈ bs, TokenChar b
/-- No line break, no NUL and no comma. -/
def HeaderChar (b : Std.U8) : Prop := b.val ≠ 13 ∧ b.val ≠ 10 ∧ b.val ≠ 0 ∧ b.val ≠ 44

def lowerByte (b : Std.U8) : Std.U8 :=
  if b.val = 45 then ⟨95, by decide⟩ else if h : 65 ≤ b.val ∧ b.val ≤ 90 then ⟨b.val + 32, Nat.lt_of_le_of_lt (Nat.add_le_add_right h.2 32) (by decide)⟩ else b
def lowered (bs : List Std.U8) : List Std.U8 := bs.map lowerByte

set_option maxHeartbeats 4000000 in
theorem header_key (bs : Bytes) : Tests (valid_header_key bs) (Token bs.val) := by
  rw [valid_header_key, Primitives.slice_is_empty_exact, bind_ok]
  by_cases empty : bs.val = []
  · exact ⟨false, by simp [empty], by simp [Token, empty]⟩
  rw [ite_eq_right (mt decide_eq_true_iff.mp empty)]
  refine (every_byte bs TokenChar (valid_header_key_loop.body bs) ?_ ?_ ⟨0, by decide⟩ (Nat.zero_le _)).same (by simp [Token, empty])
  · end_byte valid_header_key_loop.body
  intro i j x here next
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp here
  have test : i < bs.len := ShapeBound.below.mpr lt
  suffices ⦃⌜True⌝⦄ valid_header_key_loop.body bs i ⦃⇓ r => ⌜(TokenChar x ∧ r = .cont j) ∨ (¬ TokenChar x ∧ r = .done false)⌝⦄ by
    obtain ⟨r, run, h⟩ := total this trivial
    rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact .inl ⟨a, run⟩
    · exact .inr ⟨a, run⟩
  unfold valid_header_key_loop.body
  simp only [test, ite_true, Slice.index_usize_of_lt _ _ lt, e, bind_ok, advance_known i j next]
  obtain ⟨n, hn⟩ := x
  simp only [Primitives.uscalar_le_iff]
  mvcgen
  all_goals
    subst_vars
    simp only [TokenChar, AlphaNum, Letter, Lower, Upper, Digit, List.mem_cons, List.not_mem_nil, or_false,
      UScalar.mk.injEq, reduceCtorEq, and_false, false_or, Bool.false_eq_true, not_false_eq_true, imp_false] at *
    have size : UScalarTy.U8.size = 256 := by decide
    omega

theorem header_value (bs : Bytes) : Tests (valid_header_value bs) (∀ b ∈ bs.val, HeaderChar b) := by
  refine (every_byte bs HeaderChar (valid_header_value_loop.body bs) ?_ ?_ ⟨0, by decide⟩ (Nat.zero_le _)).same (by simp)
  · end_byte valid_header_value_loop.body
  read_byte valid_header_value_loop.body
  simp only [Primitives.uscalar_eq_iff]
  unfold HeaderChar
  repeat' split
  all_goals simp_all

theorem lower_header_finds (bs : Bytes) (live : bs.val.length ≤ Capacity.isizeMax) :
    Finds (lower_header_key bs) (fun t => Utf8Valid (lowered bs.val) ∧ t.bytes.val = lowered bs.val) := by
  have wide : Capacity.isizeMax + 1 < UScalarTy.Usize.size := by decide
  suffices run : ∀ (rest : List Std.U8) (out : alloc.vec.Vec Std.U8) (i : Std.Usize) (fuel : Nat), bs.val.drop i.val = rest →
      i.val + rest.length = bs.val.length → out.val.length = i.val → rest.length < fuel →
      ∃ v, iterate (fun s : alloc.vec.Vec Std.U8 × Std.Usize => lower_header_key_loop.body bs s.1 s.2) fuel (out, i) = .ok v ∧
        v.val = out.val ++ lowered rest by
    obtain ⟨v, r, e⟩ := run bs.val (alloc.vec.Vec.new _) ⟨0, by decide⟩ _ rfl (Nat.zero_add _) rfl (by
      change _ < UScalarTy.Usize.size - 0; omega)
    have e : v.val = lowered bs.val := e
    have r : lower_header_key_loop bs (alloc.vec.Vec.new _) ⟨0, by decide⟩ = .ok v := r
    rw [lower_header_key, r, bind_ok]
    exact (text_finds v (by rw [e]; simpa [lowered] using live)).same fun t => by rw [e]
  intro rest
  induction rest with
  | nil =>
    intro out i fuel _ len _ room
    cases fuel with
    | zero => omega
    | succ fuel =>
      have stop : ¬ i < bs.len := mt ShapeBound.below.mp (by simp at len; omega)
      exact ⟨out, iterate_done (by simp [lower_header_key_loop.body, stop]), by simp [lowered]⟩
  | cons b rest ih =>
    intro out i fuel eq len grown room
    simp only [List.length_cons] at len room
    cases fuel with
    | zero => omega
    | succ fuel =>
      have lt : i.val < bs.val.length := by omega
      rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at eq
      have test : i < bs.len := ShapeBound.below.mpr lt
      let j : Std.Usize := ⟨i.val + 1, by omega⟩
      let next : alloc.vec.Vec Std.U8 := ⟨out.val ++ [lowerByte b], by simp; omega⟩
      have push (c : Std.U8) (h : c = lowerByte b) : alloc.vec.Vec.push out c = .ok next := by
        subst h; exact alloc.vec.Vec.push_of_lt out _ (by omega)
      have go : lower_header_key_loop.body bs out i = .ok (.cont (next, j)) := by
        simp only [lower_header_key_loop.body, test, ite_true, Slice.index_usize_of_lt _ _ lt, eq.1, bind_ok, advance_known i j rfl]
        by_cases dash : b = (⟨45, by decide⟩ : Std.U8)
        · rw [ite_eq_left dash, push _ (by rw [dash]; rfl)]; rfl
        have dash' : b.val ≠ 45 := fun h => dash (UScalar.val_inj h)
        rw [ite_eq_right dash]
        by_cases lo : 65 ≤ b.val
        · rw [ite_eq_left (show b ≥ (⟨65, by decide⟩ : Std.U8) from lo)]
          by_cases hi : b.val ≤ 90
          · have size : UScalarTy.U8.size = 256 := by decide
            have add : b + (⟨32, by decide⟩ : Std.U8) = Result.ok (⟨b.val + 32, by omega⟩ : Std.U8) := UScalar.add_eq_ok_iff.mpr rfl
            rw [ite_eq_left (show b ≤ (⟨90, by decide⟩ : Std.U8) from hi), add, bind_ok, push _ (by simp [lowerByte, dash', lo, hi])]; rfl
          · rw [ite_eq_right (show ¬ b ≤ (⟨90, by decide⟩ : Std.U8) from hi), push _ (by simp [lowerByte, dash', hi])]; rfl
        · rw [ite_eq_right (show ¬ b ≥ (⟨65, by decide⟩ : Std.U8) from lo), push _ (by simp [lowerByte, dash', lo])]; rfl
      rw [iterate_step go]
      obtain ⟨v, r, e⟩ := ih next j fuel eq.2 (by dsimp [j]; omega) (by simp [next, j]; omega) (by omega)
      exact ⟨v, r, by rw [e]; simp [next, lowered]⟩

theorem lowered_token {bs : List Std.U8} (h : Token bs) : Utf8Valid (lowered bs) := by
  refine .of_ascii fun b m => ?_
  obtain ⟨c, inside, rfl⟩ := List.mem_map.mp m
  have small : c.val < 128 := by
    have := h.2 c inside
    unfold TokenChar AlphaNum Letter Lower Upper Digit at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  unfold lowerByte
  split
  · decide
  split
  · change c.val + 32 < 128; omega
  · exact small

/-! ## The metadata that is kept -/

def Known (name : List Std.U8) : Prop :=
  name = (bytes% "min_snapshot_token").val ∨ name = (bytes% "descriptor_etag").val
instance (name : List Std.U8) : Decidable (Known name) := inferInstanceAs (Decidable (_ ∨ _))

def Kept (h : Header) : Prop := Known (lowered h.1.bytes.val)
instance (h : Header) : Decidable (Kept h) := inferInstanceAs (Decidable (Known _))

def plainHeader (h : Header) : List Std.U8 × List Std.U8 := (h.1.bytes.val, h.2.bytes.val)

/-- `out` is what is kept of the header lines. -/
structure Metadata (hs out : List Header) : Prop where
  tokens : ∀ h ∈ hs, Token h.1.bytes.val
  clean : ∀ h ∈ hs, Kept h → ∀ b ∈ h.2.bytes.val, HeaderChar b
  kept : out.map plainHeader = (hs.filter fun h => Kept h).map fun h => (lowered h.1.bytes.val, h.2.bytes.val)
  once : (out.map fun h => h.1.bytes.val).Nodup

theorem has_name (out : Slice Header) (name : Str) : Tests (has_header_name out name) (name.bytes.val ∈ out.val.map fun h => h.1.bytes.val) := by
  obtain ⟨b, run, iff⟩ := Gives.indexed_any out (has_header_name_loop.body out name) (fun h => h.1 = name)
    (fun i e => by
      have stop : ¬ i < out.len := mt ShapeBound.below.mp (by omega)
      simp [has_header_name_loop.body, stop])
    (fun i j x lt here next => by
      have test : i < out.len := ShapeBound.below.mpr lt
      have e : out.val[i.val] = x := (List.getElem?_eq_some_iff.mp here).2
      by_cases h : x.1 = name
      · exact .inl ⟨h, by rw [has_header_name_loop.body]; simp only [test, ite_true, Slice.index_usize_of_lt _ _ lt, e, bind_ok, textEquality x.1 name, decide_eq_true h]⟩
      · exact .inr ⟨h, by simp [has_header_name_loop.body, test, Slice.index_usize_of_lt _ _ lt, e, textEquality x.1 name, h, advance_known i j next]⟩)
  refine ⟨b, run, iff.trans ⟨fun ⟨h, m, e⟩ => List.mem_map.mpr ⟨h, m, by rw [e]⟩, fun m => ?_⟩⟩
  obtain ⟨h, m, e⟩ := List.mem_map.mp m
  exact ⟨h, m, NameParse.str_ext e⟩

theorem metadata_finds (hs : Slice Header) (live : ∀ h ∈ hs.val, h.1.bytes.val.length ≤ Capacity.isizeMax) :
    Finds (normalize_headers hs) (fun out => Metadata hs.val out.val) := by
  have big := hs.bound
  suffices run : ∀ (rest : List Header) (done : List Header) (out : alloc.vec.Vec Header) (i : Std.Usize) (fuel : Nat), hs.val = done ++ rest →
      i.val = done.length → Metadata done out.val → rest.length < fuel → 
      Finds (iterate (fun s : alloc.vec.Vec Header × Std.Usize => normalize_headers_loop.body hs s.1 s.2) fuel (out, i)) (fun v => Metadata hs.val v.val) from
    run hs.val [] (alloc.vec.Vec.new _) ⟨0, by decide⟩ _ rfl rfl ⟨by simp, by simp, by simp, by simp⟩ (by change _ < UScalarTy.Usize.size - 0; omega)
  have whole {hs a b : List Header} (x : Metadata hs a) (y : Metadata hs b) : a = b := by
    have := x.kept.trans y.kept.symm
    refine (List.map_inj_right fun p q h => ?_).mp this
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (NameParse.str_ext h₁) (NameParse.str_ext h₂)
  intro rest
  induction rest with
  | nil =>
    intro done out i fuel eq at_ inv room
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [List.append_nil] at eq
      have stop : ¬ i < hs.len := mt ShapeBound.below.mp (by rw [eq]; omega)
      rw [iterate_done (y := some out) (by simp [normalize_headers_loop.body, stop])]
      exact .some fun v => ⟨fun h => Slice.val_inj (whole h (eq ▸ inv)), fun h => by rw [h, eq]; exact inv⟩
  | cons h rest ih =>
    intro done out i fuel eq at_ inv room
    simp only [List.length_cons] at room
    cases fuel with
    | zero => omega
    | succ fuel =>
      have size := congrArg List.length eq
      simp only [List.length_append, List.length_cons] at size
      have lt : i.val < hs.val.length := by omega
      have test : i < hs.len := ShapeBound.below.mpr lt
      have here : hs.val[i.val] = h := by simp [eq, at_]
      have member : h ∈ hs.val := by simp [eq]
      let j : Std.Usize := ⟨i.val + 1, by omega⟩
      have refuse (run : normalize_headers_loop.body hs out i = .ok (.done none)) (no : ∀ v, ¬ Metadata hs.val v) :
          Finds (iterate (fun s : alloc.vec.Vec Header × Std.Usize => normalize_headers_loop.body hs s.1 s.2) (fuel + 1) (out, i)) (fun v => Metadata hs.val v.val) := by
        rw [iterate_done run]; exact .none fun v => no v.val
      have grow : ∀ next : alloc.vec.Vec Header, normalize_headers_loop.body hs out i = .ok (.cont (next, j)) → Metadata (done ++ [h]) next.val →
          Finds (iterate (fun s : alloc.vec.Vec Header × Std.Usize => normalize_headers_loop.body hs s.1 s.2) (fuel + 1) (out, i)) (fun v => Metadata hs.val v.val) := by
        intro next run inv
        rw [iterate_step run]
        exact ih (done ++ [h]) next j fuel (by simp [eq]) (by simp [j, at_]) inv (by omega)
      obtain ⟨b, r₁, tok⟩ := header_key h.1.bytes
      cases b with
      | false =>
        refine refuse ?_ fun v m => by have := tok.mpr (m.tokens h member); cases this
        simp only [normalize_headers_loop.body, test, ite_true, Slice.index_usize_of_lt _ _ lt, here, bind_ok, alloc.string.String.as_bytes, r₁, Bool.false_eq_true, ite_false]
      | true =>
      have tok := tok.mp rfl
      obtain ⟨o, r₂, low⟩ := lower_header_finds h.1.bytes (live h member)
      have good := lowered_token tok
      have fits : (lowered h.1.bytes.val).length < UScalarTy.Usize.size := by simp only [lowered, List.length_map]; exact h.1.bytes.bound
      let name : Str := ⟨⟨lowered h.1.bytes.val, fits⟩⟩
      cases (low name).mpr ⟨good, rfl⟩
      have eqs (l : Str) : Str.eq name l = .ok (decide (lowered h.1.bytes.val = l.bytes.val)) := by
        by_cases e : lowered h.1.bytes.val = l.bytes.val <;> simp [Str.eq, name, e]
      have shape : normalize_headers_loop.body hs out i = (if decide (Kept h) = true then
          valid_header_value h.2.bytes >>= fun b3 => if b3 = true then
            has_header_name out name >>= fun b4 => if b4 = true then .ok (.done none) else
              alloc.vec.Vec.push out (name, h.2) >>= fun out1 => .ok (.cont (out1, j))
            else .ok (.done none)
          else .ok (.cont (out, j))) := by
        simp only [normalize_headers_loop.body, test, ite_true, Slice.index_usize_of_lt _ _ lt, here, bind_ok, alloc.string.String.as_bytes, r₁, r₂, alloc.string.String.as_str, eqs, textClone, advance_known i j rfl, alloc.vec.Vec.deref_eq]
        by_cases a : lowered h.1.bytes.val = (bytes% "min_snapshot_token").val
        · rw [decide_eq_true (show Kept h from .inl a)]
          rw [show decide (lowered h.1.bytes.val = _) = true from decide_eq_true a]; rfl
        by_cases c : lowered h.1.bytes.val = (bytes% "descriptor_etag").val
        · rw [decide_eq_true (show Kept h from .inr c)]
          rw [show decide (lowered h.1.bytes.val = _) = false from decide_eq_false a, show decide (lowered h.1.bytes.val = _) = true from decide_eq_true c]; rfl
        · rw [decide_eq_false (show ¬ Kept h from fun k => k.elim a c)]
          rw [show decide (lowered h.1.bytes.val = _) = false from decide_eq_false a, show decide (lowered h.1.bytes.val = _) = false from decide_eq_false c]; rfl
      by_cases keep : Kept h
      case neg =>
        refine grow out (by rw [shape, decide_eq_false keep]; rfl) ⟨?_, ?_, ?_, inv.once⟩
        · intro g m; rcases List.mem_append.mp m with m | m
          · exact inv.tokens g m
          · exact List.mem_singleton.mp m ▸ tok
        · intro g m k; rcases List.mem_append.mp m with m | m
          · exact inv.clean g m k
          · exact (keep (List.mem_singleton.mp m ▸ k)).elim
        · rw [inv.kept, List.filter_append]; simp [keep]
      rw [decide_eq_true keep, ite_eq_left rfl] at shape
      obtain ⟨b, r₃, clean⟩ := header_value h.2.bytes
      rw [r₃, bind_ok] at shape
      cases b with
      | false => exact refuse shape fun v m => by have := clean.mpr (m.clean h member keep); cases this
      | true =>
      have clean := clean.mp rfl
      obtain ⟨b, r₄, has⟩ := has_name out name
      rw [ite_eq_left rfl, r₄, bind_ok] at shape
      have names {done out : List Header} (m : Metadata done out) : (out.map fun h => h.1.bytes.val) = (done.filter fun h => Kept h).map fun h => lowered h.1.bytes.val := by
        have := congrArg (List.map Prod.fst) m.kept
        simpa [List.map_map, Function.comp_def, plainHeader] using this
      cases b with
      | true =>
        refine refuse shape fun v m => ?_
        have twice := m.once
        rw [names m, eq, List.filter_append, List.map_append, List.filter_cons_of_pos (by simpa using keep), List.map_cons] at twice
        have a := has.mp rfl
        rw [names inv] at a
        exact (List.nodup_append.mp twice).2.2 _ a _ (List.mem_cons.mpr (.inl rfl)) rfl
      | false =>
      have few : out.val.length + 1 < UScalarTy.Usize.size := by
        have := congrArg List.length inv.kept
        simp only [List.length_map] at this
        have : (done.filter fun h => Kept h).length ≤ done.length := List.length_filter_le _ _
        omega
      rw [ite_eq_right (by simp), alloc.vec.Vec.push_of_lt out (name, h.2) few, bind_ok] at shape
      refine grow _ shape ⟨?_, ?_, ?_, ?_⟩
      · intro g m; rcases List.mem_append.mp m with m | m
        · exact inv.tokens g m
        · exact List.mem_singleton.mp m ▸ tok
      · intro g m k; rcases List.mem_append.mp m with m | m
        · exact inv.clean g m k
        · exact List.mem_singleton.mp m ▸ clean
      · simp only [List.map_append, inv.kept, List.filter_append]; simp [keep, plainHeader, name]
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨inv.once, by simp, fun a m b n e => ?_⟩
        have n := List.mem_singleton.mp n
        have := has.mpr (by rw [← n, ← e]; exact m)
        cases this

#print axioms metadata_finds
end AuthzProof.Transcoding
