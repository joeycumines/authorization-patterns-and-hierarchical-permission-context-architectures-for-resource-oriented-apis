module
public import AuthzProof.GatewayMatch
public import AuthzProof.BinderItemValues

/-! A target reaches a route when its path, without the query and the verb,
    fills every field. This decides `Gateway::captures` in both directions. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple

theorem pieces_length (sep : Std.U8) (raw : List Std.U8) : ((raw.splitOn sep).map fun p => p.length + 1).sum = raw.length + 1 := by
  have back : [sep].intercalate (raw.splitOn sep) = raw := List.intercalate_splitOn _
  have some_ : raw.splitOn sep ≠ [] := List.splitOn_ne_nil _ _
  conv => rhs; rw [← back]
  generalize raw.splitOn sep = xs at some_
  clear back
  induction xs with
  | nil => exact (some_ rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [List.intercalate_cons_cons, List.map_cons, List.sum_cons, ih (by simp)]
      simp; omega

theorem PathText.weight {raw ts} (h : PathText raw ts) : weight ts ≤ raw.length + 1 := by
  unfold PathText at h
  split at h
  · rw [h]; simp [Transcoding.weight]
  · rw [← pieces_length slash raw]
    generalize raw.splitOn slash = xs at h
    induction h with
    | nil => simp [Transcoding.weight]
    | cons one _ ih =>
      have := one.decoded.length
      simp only [Transcoding.weight, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem PathText.each {raw ts} (h : PathText raw ts) : ∀ t ∈ ts, t.bytes.val ≠ [] ∧ Utf8Valid t.bytes.val := by
  unfold PathText at h
  split at h
  · rw [h]; simp
  · generalize raw.splitOn slash = xs at h
    induction h with
    | nil => simp
    | cons one _ ih =>
      intro t m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨one.nonempty, one.text⟩
      · exact ih t m

abbrev Bindings := alloc.vec.Vec Binding

private theorem route_run (fields : Slice PathField) (segs : alloc.vec.Vec Str) (full : ∀ s ∈ segs.val, s.bytes.val ≠ [])
    (good : ∀ s ∈ segs.val, Utf8Valid s.bytes.val) (room : weight segs.val < UScalarTy.Usize.size) :
    ∀ (fs : List PathField) (out : Bindings) (fi cursor : Std.Usize) (fuel : Nat), fields.val.drop fi.val = fs → fi.val + fs.length = fields.val.length →
      out.val.length ≤ fi.val → cursor.val ≤ segs.val.length → fs.length < fuel →
      Finds (iterate (fun s : Bindings × Std.Usize × Std.Usize => match_gateway_path_loop.body fields segs s.1 s.2.1 s.2.2) fuel (out, fi, cursor))
        (fun v => ∃ bs, Routed fs (segs.val.drop cursor.val) bs ∧ v.val = out.val ++ bs) := by
  have big := fields.bound
  intro fs
  induction fs with
  | nil =>
    intro out fi cursor fuel eq len few inside budget
    match fuel, budget with
    | n + 1, _ =>
    have stop : ¬ fi < fields.len := mt ShapeBound.below.mp (by simp at len; omega)
    by_cases h : cursor = alloc.vec.Vec.len segs
    · have used : cursor.val = segs.val.length := by rw [h, alloc.vec.Vec.len_val]
      rw [iterate_done (y := some out) (by simp only [match_gateway_path_loop.body, stop, ite_false]; rw [ite_eq_right (by simp [h])])]
      refine .some fun v => ?_
      rw [used, List.drop_length]
      exact ⟨fun ⟨bs, r, e⟩ => by cases r; exact Slice.val_inj (by simpa using e), fun h => ⟨[], .nil, by simp [h]⟩⟩
    · have left : cursor.val ≠ segs.val.length := fun e => h (UScalar.val_inj (by rw [alloc.vec.Vec.len_val, e]))
      rw [iterate_done (y := none) (by simp only [match_gateway_path_loop.body, stop, ite_false]; rw [ite_eq_left (by simpa using h)])]
      refine .none fun v ⟨bs, r, _⟩ => ?_
      generalize e : segs.val.drop cursor.val = l at r
      cases r
      have := congrArg List.length e
      simp only [List.length_drop, List.length_nil] at this; omega
  | cons f fs ih =>
    intro out fi cursor fuel eq len few inside budget
    simp only [List.length_cons] at len budget
    match fuel, budget with
    | n + 1, budget =>
    have lt : fi.val < fields.val.length := by omega
    have test : fi < fields.len := ShapeBound.below.mpr lt
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at eq
    have read : Slice.index_usize fields fi = .ok f := by rw [Slice.index_usize_of_lt _ _ lt, eq.1]
    let fj : Std.Usize := ⟨fi.val + 1, by omega⟩
    obtain ⟨r, run, outcome⟩ := one_field f (alloc.vec.Vec.deref segs) cursor out full good room (by omega) inside
    obtain ⟨b, cursor', out'⟩ := r
    have rs : (alloc.vec.Vec.deref segs).val = segs.val := rfl
    rw [rs] at outcome
    rcases outcome with ⟨tk, rest, takes, rfl, at_, shape⟩ | ⟨no, rfl⟩
    · have used := takes.split
      have total_ : cursor'.val ≤ segs.val.length := by
        have := congrArg List.length used
        simp only [List.length_drop, List.length_append] at this
        change cursor'.val = _ at at_; omega
      have there : segs.val.drop cursor'.val = rest := by
        change cursor'.val = _ at at_
        rw [at_, ← List.drop_drop, used, List.drop_append_length]
      have step : match_gateway_path_loop.body fields segs out fi cursor = .ok (.cont (out', fj, cursor')) := by
        simp only [match_gateway_path_loop.body, test, ite_true, read, bind_ok, run, advance_known fi fj rfl]
      rw [iterate_step step]
      by_cases bare : f.name = noName
      · rw [show (decide (f.name ≠ noName)) = false by simp [bare]] at shape
        have same : out'.val = out.val := shape
        refine (ih out' fj cursor' n eq.2 (by dsimp [fj]; omega) (by rw [same]; dsimp [fj]; omega) total_ (by omega)).same fun v => ?_
        rw [there, same]
        refine exists_congr fun bs => and_congr_left fun _ => ⟨fun h => ?_, .skip bare takes⟩
        cases h with
        | skip _ t h => obtain ⟨_, rfl⟩ := takes.unique t; exact h
        | bind n => exact (n bare).elim
      · rw [show (decide (f.name ≠ noName)) = true by simp [bare]] at shape
        obtain ⟨t, ev, eo⟩ : ∃ v : Str, v.bytes.val = joined tk ∧ out'.val = out.val ++ [(f.name, v)] := shape
        refine (ih out' fj cursor' n eq.2 (by dsimp [fj]; omega) (by rw [eo]; simp [fj]; omega) total_ (by omega)).same fun v => ?_
        rw [there, eo]
        constructor
        · rintro ⟨bs, h, e⟩
          cases h with
          | skip n => exact (bare n).elim
          | bind _ t' e' h =>
            obtain ⟨rfl, rfl⟩ := takes.unique t'
            cases NameParse.str_ext (e'.trans ev.symm)
            exact ⟨_, h, by rw [e]; simp⟩
        · rintro ⟨bs, h, e⟩
          exact ⟨_, .bind bare takes ev h, by rw [e]; simp⟩
    · rw [iterate_done (y := none) (by simp only [match_gateway_path_loop.body, test, ite_true, read, bind_ok, run, Bool.false_eq_true, ite_false])]
      refine .none fun v ⟨bs, h, _⟩ => ?_
      cases h with
      | skip _ t => exact no _ _ t
      | bind _ t => exact no _ _ t

/-- The bindings of a path. -/
def Bound_ (fields : List PathField) (raw : List Std.U8) (bs : List Binding) : Prop := ∃ ts, PathText raw ts ∧ Routed fields ts bs

theorem Bound_.unique {fields raw a b} (h : Bound_ fields raw a) (g : Bound_ fields raw b) : a = b := by
  obtain ⟨s, p, r⟩ := h; obtain ⟨t, q, k⟩ := g
  cases p.unique q; exact r.unique k

theorem route_finds (fields : Slice PathField) (path : Slice Std.U8) (live : Live path.val) :
    Finds (match_gateway_path fields path) (fun v => Bound_ fields.val path.val v.val) := by
  unfold match_gateway_path
  refine (Finds.step (path_finds path live) rfl (Q := fun (ts : alloc.vec.Vec Str) (v : Bindings) => Routed fields.val ts.val v.val) fun ts h => ?_).same fun v => ?_
  · have w := h.weight
    refine (route_run fields ts (fun s m => (h.each s m).1) (fun s m => (h.each s m).2) (Nat.lt_of_le_of_lt w live.room) fields.val (alloc.vec.Vec.new _) ⟨0, by decide⟩ ⟨0, by decide⟩ _ rfl
      (Nat.zero_add _) (Nat.le_refl _) (Nat.zero_le _) (by have := fields.bound; simp only [LoopBound.steps]; omega)).same fun v => ?_
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => by rw [show v.val = _ from e]; exact h⟩
  · constructor
    · rintro ⟨ts, p, r⟩
      have small : ts.length < UScalarTy.Usize.size := by
        have a := p.weight; have b := live.room
        have : ts.length ≤ Transcoding.weight ts := by
          clear a p r
          induction ts with
          | nil => simp
          | cons x xs ih => simp only [Transcoding.weight, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
        omega
      exact ⟨⟨ts, small⟩, p, r⟩
    · rintro ⟨ts, p, r⟩; exact ⟨ts.val, p, r⟩

/-! ## The target -/

deriving instance DecidableEq for HttpMethod
def question : Std.U8 := ⟨63, by decide⟩

/-- The text a verb adds to a path. -/
def verbText : Option Str → List Std.U8
  | none => []
  | some s => colon :: s.bytes.val

/-- A request that a gateway takes, and what its path binds. The bound on a
    target is the bound on a request (§5). -/
structure Captured (g : Gateway) (method : HttpMethod) (target : List Std.U8) (bs : List Binding) : Prop where
  verb : g.verb = method
  size : target.length ≤ 4194304
  reads : ∃ path query, Cut target question (slash :: (path ++ verbText g.suffix)) query ∧ Bound_ g.fields.val path bs

theorem Captured.unique {g m t a b} (h : Captured g m t a) (k : Captured g m t b) : a = b := by
  obtain ⟨p, _, c, r⟩ := h.reads
  obtain ⟨q, _, d, s⟩ := k.reads
  have e := (List.cons.inj (c.unique d).1).2
  cases List.append_cancel_right e
  exact r.unique s

theorem same_verb (a b : HttpMethod) : core.cmp.PartialEq.ne.trait_default HttpMethod.Insts.CoreCmpPartialEqHttpMethod a b = .ok (decide (a ≠ b)) := by
  cases a <;> cases b <;> rfl

theorem captures_finds (g : Gateway) (method : HttpMethod) (target : Str) (small : ∀ s, g.suffix = some s → Live s.bytes.val) : Finds (g.captures method target) (fun v => Captured g method target.bytes.val v.val) := by
  unfold Gateway.captures
  rw [same_verb, bind_ok]
  by_cases verb : g.verb = method
  case neg => rw [ite_eq_left (by simpa using verb)]; exact .none fun v h => verb h.verb
  rw [ite_eq_right (by simp [verb]), core.str.Str.as_bytes, bind_ok, Primitives.slice_is_empty_exact, bind_ok]
  have front {bs} (h : Captured g method target.bytes.val bs) : ∃ rest, target.bytes.val = slash :: rest := by
    obtain ⟨p, q, c, _⟩ := h.reads
    cases q with
    | none => exact ⟨_, c.1⟩
    | some q => exact ⟨_, c.1⟩
  cases shape : target.bytes.val with
  | nil =>
    rw [ite_eq_left (by simp)]
    exact .none fun v h => by rw [← shape] at h; obtain ⟨_, e⟩ := front h; rw [shape] at e; cases e
  | cons b bs =>
  rw [ite_eq_right (by simp)]
  have at_ : Slice.index_usize target.bytes (⟨0, by decide⟩ : Std.Usize) = .ok b := Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp (by rw [shape]; rfl))
  rw [at_, bind_ok, ← shape]
  by_cases lead : b = slash
  case neg =>
    rw [ite_eq_left (by simpa [slash] using lead)]
    exact .none fun v h => by obtain ⟨_, e⟩ := front h; rw [shape] at e; exact lead (List.cons.inj e).1
  rw [ite_eq_right (by simp [lead, slash])]
  by_cases big : target.bytes.val.length ≤ 4194304
  case neg =>
    rw [ite_eq_left (show target.bytes.len > (⟨4194304, by decide⟩ : Std.Usize) by change 4194304 < target.bytes.len.val; rw [Slice.len_val]; omega)]
    exact .none fun v h => big h.size
  rw [ite_eq_right (show ¬ target.bytes.len > (⟨4194304, by decide⟩ : Std.Usize) by change ¬ 4194304 < target.bytes.len.val; rw [Slice.len_val]; omega)]
  have live : Live target.bytes.val := Nat.le_trans big (by decide)
  obtain ⟨j, r₁, first⟩ := find_byte_first target.bytes question
  have r₁' : find_byte target.bytes (⟨63, by decide⟩ : Std.U8) = .ok j := r₁
  have cut := first.cut
  have after : 1 ≤ j.val := by
    obtain ⟨_, _, here⟩ := first
    refine Nat.pos_of_ne_zero fun z => ?_
    have := here (by rw [z, shape]; simp)
    simp only [z, shape, List.getElem_cons_zero] at this
    rw [lead] at this; revert this; decide
  obtain ⟨_, tail, r₂, _, h₂⟩ := split_bytes target.bytes ⟨1, by decide⟩ (by rw [shape]; simp)
  let i : Std.Usize := ⟨j.val - 1, by have := j.bound; omega⟩
  have r₃ : j - (⟨1, by decide⟩ : Std.Usize) = Result.ok i := UScalar.sub_eq_ok_iff.mpr (by dsimp [i]; omega)
  obtain ⟨whole, _, r₄, h₄, _⟩ := split_bytes tail i (by rw [h₂, List.length_drop]; have := first.1; dsimp [i]; omega)
  have stem : target.bytes.val.take j.val = slash :: whole.val := by
    rw [h₄, h₂, shape, lead]
    obtain ⟨n, e⟩ : ∃ n, j.val = n + 1 := ⟨j.val - 1, by omega⟩
    simp [i, e]
  have liveWhole : Live whole.val := by
    have := congrArg List.length stem
    simp only [List.length_take, List.length_cons] at this
    unfold Live at live ⊢; omega
  have capturedIff (bs : List Binding) : Captured g method target.bytes.val bs ↔ ∃ path, whole.val = path ++ verbText g.suffix ∧ Bound_ g.fields.val path bs := by
    constructor
    · intro h
      obtain ⟨p, q, c, r⟩ := h.reads
      have := (cut.unique c).1
      rw [stem] at this
      exact ⟨p, (List.cons.inj this).2, r⟩
    · rintro ⟨p, e, r⟩
      exact ⟨verb, big, p, _, by rw [← e, ← stem]; exact cut, r⟩
  have fieldsIs : (alloc.vec.Vec.deref g.fields).val = g.fields.val := rfl
  simp only [r₁', r₂, r₃, r₄, bind_ok]
  cases ending : g.suffix with
  | none =>
    simp only []
    rw [ending] at capturedIff
    obtain ⟨path, _, r₅, h₅, _⟩ := split_bytes whole whole.len (by rw [Slice.len_val]; exact Nat.le_refl _)
    have pathIs : path.val = whole.val := by rw [h₅, Slice.len_val, List.take_length]
    simp only [r₅, bind_ok]
    obtain ⟨o, run, law⟩ := route_finds (alloc.vec.Vec.deref g.fields) path (by rw [pathIs]; exact liveWhole)
    rw [run, bind_ok]
    refine ⟨o, by cases o <;> rfl, fun v => (law v).trans ?_⟩
    refine Iff.trans ?_ (capturedIff _).symm
    dsimp only
    simp only [verbText, List.append_nil, exists_eq_left', fieldsIs, pathIs]
  | some s =>
    simp only []
    rw [ending] at capturedIff
    simp only [verbText] at capturedIff
    have sb := (small s ending).room
    have wb := whole.bound
    have asBytes : alloc.string.String.as_bytes s = .ok s.bytes := rfl
    let more : Std.Usize := ⟨s.bytes.val.length + 1, sb⟩
    have r₅ : s.bytes.len + (⟨1, by decide⟩ : Std.Usize) = Result.ok more := UScalar.add_eq_ok_iff.mpr (by rw [Slice.len_val])
    simp only [asBytes, bind_ok, r₅]
    by_cases room : whole.val.length < s.bytes.val.length + 1
    · rw [ite_eq_left (show whole.len < more by change whole.len.val < _; rw [Slice.len_val]; exact room)]
      refine .none fun v h => ?_
      obtain ⟨p, e, _⟩ := (capturedIff _).mp h
      rw [e] at room; simp at room; omega
    rw [ite_eq_right (show ¬ whole.len < more by change ¬ whole.len.val < _; rw [Slice.len_val]; exact room)]
    let from_ : Std.Usize := ⟨whole.val.length - s.bytes.val.length, by omega⟩
    let mark : Std.Usize := ⟨whole.val.length - s.bytes.val.length - 1, by omega⟩
    have r₆ : whole.len - s.bytes.len = Result.ok from_ := UScalar.sub_eq_ok_iff.mpr (by rw [Slice.len_val, Slice.len_val]; dsimp [from_]; omega)
    have r₇ : from_ - (⟨1, by decide⟩ : Std.Usize) = Result.ok mark := UScalar.sub_eq_ok_iff.mpr (by dsimp [from_, mark]; omega)
    have ltm : mark.val < whole.val.length := by dsimp [mark]; omega
    simp only [r₆, r₇, bind_ok, Slice.index_usize_of_lt _ _ ltm]
    have parts (p : List Std.U8) (e : whole.val = p ++ colon :: s.bytes.val) : p = whole.val.take mark.val ∧ whole.val[mark.val] = colon ∧ whole.val.drop from_.val = s.bytes.val := by
      have len := congrArg List.length e
      simp only [List.length_append, List.length_cons] at len
      have a : mark.val = p.length := by dsimp [mark]; omega
      have b : from_.val = (p ++ [colon]).length := by dsimp [from_]; simp; omega
      refine ⟨by rw [e, a, List.take_left], ?_, by rw [e, b, show p ++ colon :: s.bytes.val = (p ++ [colon]) ++ s.bytes.val by simp, List.drop_left]⟩
      have : whole.val[mark.val]? = some colon := by rw [e, a]; simp
      rw [List.getElem?_eq_getElem ltm] at this; exact Option.some.inj this
    by_cases sep : whole.val[mark.val] = colon
    case neg =>
      rw [ite_eq_left (by simpa [colon] using sep)]
      refine .none fun v h => ?_
      obtain ⟨p, e, _⟩ := (capturedIff _).mp h
      exact sep (parts p e).2.1
    rw [ite_eq_right (by simp [sep, colon])]
    obtain ⟨b, _, r₈, rfl, law⟩ := Binder.bytes_match_at_exact whole from_ s.bytes (by dsimp [from_]; omega)
    have matched : b = true ↔ whole.val.drop from_.val = s.bytes.val := by
      have l : b = true ↔ Binder.BytesMatchAt whole.val from_.val s.bytes.val := (law b).mpr rfl
      rw [l]
      constructor
      · intro ⟨_, h⟩
        refine List.ext_getElem? fun k => ?_
        rw [List.getElem?_drop]
        by_cases lt : k < s.bytes.val.length
        · exact h k lt
        · rw [List.getElem?_eq_none (by dsimp [from_]; omega), List.getElem?_eq_none (by omega)]
      · intro h
        exact ⟨by dsimp [from_]; omega, fun k _ => by rw [← h, List.getElem?_drop]⟩
    simp only [r₈, bind_ok]
    cases b with
    | false =>
      rw [ite_eq_right (by simp)]
      refine .none fun v h => ?_
      obtain ⟨p, e, _⟩ := (capturedIff _).mp h
      cases matched.mpr (parts p e).2.2
    | true =>
    rw [ite_eq_left rfl]
    obtain ⟨path, _, r₉, h₉, _⟩ := split_bytes whole mark (by omega)
    simp only [r₉, bind_ok]
    have eq : whole.val = path.val ++ colon :: s.bytes.val := by
      rw [h₉, ← matched.mp rfl, ← sep, show from_.val = mark.val + 1 by dsimp [from_, mark]; omega, ← List.drop_eq_getElem_cons ltm, List.take_append_drop]
    have livePath : Live path.val := by unfold Live at liveWhole ⊢; rw [eq] at liveWhole; simp at liveWhole; omega
    obtain ⟨o, run, found⟩ := route_finds (alloc.vec.Vec.deref g.fields) path livePath
    rw [run, bind_ok]
    refine ⟨o, by cases o <;> rfl, fun v => (found v).trans ?_⟩
    refine Iff.trans ?_ (capturedIff _).symm
    dsimp only
    constructor
    · intro h; exact ⟨path.val, eq, h⟩
    · rintro ⟨p, e, h⟩
      rw [(parts p e).1, ← h₉] at h; exact h

#print axioms captures_finds
end AuthzProof.Transcoding
