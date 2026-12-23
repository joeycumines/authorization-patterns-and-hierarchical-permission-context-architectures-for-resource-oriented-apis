module
public import AuthzProof.GatewayTemplate
public import AuthzProof.Text

/-! AIP-127. A route takes a target when its fields use up every segment. A
    literal takes the same text, `*` one segment and `**` all that is left;
    a variable is bound to what it took, joined by slashes. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple

/-- `Takes ps ss taken rest`. -/
inductive Takes : List Part → List Str → List Str → List Str → Prop
  | nil {ss} : Takes [] ss [] ss
  | literal {s ps ss taken rest} : Takes ps ss taken rest → Takes (.Literal s :: ps) (s :: ss) (s :: taken) rest
  | single {s ps ss taken rest} : Takes ps ss taken rest → Takes (.Single :: ps) (s :: ss) (s :: taken) rest
  | rest {ss} : Takes [.Rest] ss ss []

theorem Takes.split {ps ss tk r} (h : Takes ps ss tk r) : ss = tk ++ r := by
  induction h with
  | nil => rfl
  | literal _ ih => rw [ih]; rfl
  | single _ ih => rw [ih]; rfl
  | rest => simp

theorem Takes.unique {ps ss a b c d} (h : Takes ps ss a b) (g : Takes ps ss c d) : a = c ∧ b = d := by
  induction h generalizing c d with
  | nil => cases g; exact ⟨rfl, rfl⟩
  | literal _ ih => cases g with | literal g => obtain ⟨rfl, rfl⟩ := ih g; exact ⟨rfl, rfl⟩
  | single _ ih => cases g with | single g => obtain ⟨rfl, rfl⟩ := ih g; exact ⟨rfl, rfl⟩
  | rest => cases g; exact ⟨rfl, rfl⟩

def joined (ts : List Str) : List Std.U8 := [slash].intercalate (ts.map fun t => t.bytes.val)

abbrev Binding := Str × Str

inductive Routed : List PathField → List Str → List Binding → Prop
  | nil : Routed [] [] []
  | skip {f fs ss tk r bs} : f.name = noName → Takes f.path.val ss tk r → Routed fs r bs → Routed (f :: fs) ss bs
  | bind {f fs ss tk r bs v} : f.name ≠ noName → Takes f.path.val ss tk r → v.bytes.val = joined tk → Routed fs r bs → Routed (f :: fs) ss ((f.name, v) :: bs)

theorem Routed.unique {fs ss a b} (h : Routed fs ss a) (g : Routed fs ss b) : a = b := by
  induction h generalizing b with
  | nil => cases g; rfl
  | skip n t _ ih =>
    cases g with
    | skip _ t' g => obtain ⟨_, rfl⟩ := t.unique t'; exact ih g
    | bind n' => exact (n' n).elim
  | bind n t e _ ih =>
    cases g with
    | skip n' => exact (n n').elim
    | bind _ t' e' g =>
      obtain ⟨rfl, rfl⟩ := t.unique t'
      rw [ih g, NameParse.str_ext (e.trans e'.symm)]

/-! ## Joining segments -/

def weight (ts : List Str) : Nat := (ts.map fun t => t.bytes.val.length + 1).sum

theorem joined_snoc (ts : List Str) (t : Str) : joined (ts ++ [t]) = if ts = [] then t.bytes.val else joined ts ++ slash :: t.bytes.val := by
  induction ts with
  | nil => simp [joined]
  | cons x xs ih =>
    cases xs with
    | nil => simp [joined, List.intercalate_cons_cons]
    | cons y ys =>
      simp only [joined, List.cons_append, List.map_cons, List.intercalate_cons_cons] at ih ⊢
      simp only [reduceCtorEq, ite_false] at ih ⊢
      rw [ih]; simp

theorem joined_empty {ts : List Str} (full : ∀ t ∈ ts, t.bytes.val ≠ []) : joined ts = [] ↔ ts = [] := by
  cases ts with
  | nil => simp [joined]
  | cons x xs =>
    refine ⟨fun h => ?_, fun h => by cases h⟩
    cases xs with
    | nil => exact (full x (by simp) (by simpa [joined] using h)).elim
    | cons y ys => simp [joined, List.intercalate_cons_cons] at h

theorem joined_length (ts : List Str) : (joined ts).length ≤ weight ts := by
  induction ts with
  | nil => simp [joined, weight]
  | cons x xs ih =>
    cases xs with
    | nil => simp [joined, weight]
    | cons y ys =>
      simp only [joined, weight, List.map_cons, List.intercalate_cons_cons, List.length_append, List.length_singleton, List.sum_cons] at ih ⊢; omega

theorem joined_text {ts : List Str} (h : ∀ t ∈ ts, Utf8Valid t.bytes.val) : Utf8Valid (joined ts) := by
  induction ts with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simpa [joined] using h
    | cons y ys =>
      simp only [joined, List.map_cons, List.intercalate_cons_cons] at ih ⊢
      exact Text.concatenate (Text.concatenate (h x (by simp)) (.of_ascii (by decide))) (ih fun t m => h t (by simp [m]))

theorem weight_append (a b : List Str) : weight (a ++ b) = weight a + weight b := by simp [weight]

private theorem owned (v : alloc.vec.Vec Std.U8) (good : Utf8Valid v.val) : ∃ t : Str, alloc.string.String.from_utf8 v = .ok (.Ok t) ∧ t.bytes.val = v.val := by
  obtain ⟨r, run, law⟩ := total (BindingReads.owned_parse v) trivial
  cases r with
  | Ok t => exact ⟨t, run, law.1⟩
  | Err _ => exact (law good).elim

private theorem append_one (done : List Str) (out : alloc.vec.Vec Std.U8) (t : Str) (e : out.val = joined done) (full : ∀ s ∈ done, s.bytes.val ≠ [])
    (room : weight (done ++ [t]) < UScalarTy.Usize.size) : ∃ v, append_captured_segment out t = .ok v ∧ v.val = joined (done ++ [t]) := by
  rw [weight_append] at room
  have := joined_length done
  simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at room this
  suffices ⦃⌜True⌝⦄ append_captured_segment out t ⦃⇓ v => ⌜v.val = joined (done ++ [t])⌝⦄ from total this trivial
  rw [joined_snoc]
  unfold append_captured_segment
  mvcgen
  case vc1 h => 
    have : out.val.length = 0 := by simpa using h
    omega
  case vc2 h _ => 
    intro q
    have none_ : done = [] := (joined_empty full).mp (by rw [← e]; simpa using h)
    rw [ite_eq_left none_]
    have z : out.val = [] := by simpa using h
    simpa [z] using q
  all_goals simp_all [slash]
  all_goals first
    | omega
    | (intro _ d; subst d; simp_all [joined])

private theorem append_all (segs : Slice Str) (cap : Bool) (full : ∀ s ∈ segs.val, s.bytes.val ≠ []) (room : weight segs.val < UScalarTy.Usize.size) :
    ∀ (ss done before : List Str) (out : alloc.vec.Vec Std.U8) (k : Std.Usize) (fuel : Nat), segs.val = before ++ done ++ ss → k.val = (before ++ done).length →
      (out.val = if cap then joined done else []) → ss.length < fuel →
      ∃ v, iterate (fun s : alloc.vec.Vec Std.U8 × Std.Usize => append_rest_segments_loop.body segs cap s.1 s.2) fuel (out, k) = .ok v ∧ v.val = if cap then joined (done ++ ss) else [] := by
  have big := segs.bound
  intro ss
  induction ss with
  | nil =>
    intro done before out k fuel eq at_ e budget
    match fuel, budget with
    | n + 1, _ =>
    have stop : ¬ k < segs.len := mt ShapeBound.below.mp (by rw [eq, at_]; simp)
    exact ⟨out, iterate_done (by simp only [append_rest_segments_loop.body, stop, ite_false]), by simpa using e⟩
  | cons s ss ih =>
    intro done before out k fuel eq at_ e budget
    simp only [List.length_cons] at budget
    match fuel, budget with
    | n + 1, budget =>
    have len := congrArg List.length eq
    simp only [List.length_append, List.length_cons] at len at_
    have lt : k.val < segs.val.length := by omega
    have test : k < segs.len := ShapeBound.below.mpr lt
    have here : segs.val[k.val] = s := by
      have : (segs.val)[k.val]? = some s := by rw [eq, List.getElem?_append_right (by simp; omega)]; simp [at_]
      rw [List.getElem?_eq_getElem lt] at this; exact Option.some.inj this
    let j : Std.Usize := ⟨k.val + 1, by omega⟩
    obtain ⟨v, step, e'⟩ : ∃ v, append_rest_segments_loop.body segs cap out k = .ok (.cont (v, j)) ∧ v.val = if cap then joined (done ++ [s]) else [] := by
      cases cap with
      | false => exact ⟨out, by simp only [append_rest_segments_loop.body, test, ite_true, Bool.false_eq_true, ite_false, bind_ok, advance_known k j rfl], by simpa using e⟩
      | true =>
        obtain ⟨v, r, e'⟩ := append_one done out s (by simpa using e) (fun s m => full s (by rw [eq]; simp [m])) (by
          rw [eq, weight_append, weight_append] at room
          rw [weight_append]
          simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at room ⊢; omega)
        exact ⟨v, by simp only [append_rest_segments_loop.body, test, ite_true, Slice.index_usize_of_lt _ _ lt, here, bind_ok, r, advance_known k j rfl], by simpa using e'⟩
    rw [iterate_step step]
    obtain ⟨w, r, f⟩ := ih (done ++ [s]) before v j n (by rw [eq]; simp) (by simp [j]; omega) e' (by omega)
    exact ⟨w, r, by rw [f]; simp⟩

/-! ## One field -/

private theorem picked {α β : Type} {c : Prop} [Decidable c] {x : Result α} {y v : α} {f : α → β} (h : (if c then x else Result.ok y) = .ok v) :
    (if c then x >>= fun a => Result.ok (f a) else Result.ok (f y)) = .ok (f v) := by
  split at h
  · rename_i t; rw [ite_eq_left t, h]; rfl
  · rename_i t; cases h; rw [ite_eq_right t]

/-- What one field leaves behind. -/
def Outcome (ps : List Part) (ss before : List Str) (cap : Bool) (name : Str) (cursor : Nat) (out : List Binding) (r : Bool × Std.Usize × alloc.vec.Vec Binding) : Prop :=
  (∃ tk rest, Takes ps ss tk rest ∧ r.1 = true ∧ r.2.1.val = cursor + tk.length ∧
    if cap then ∃ v : Str, v.bytes.val = joined (before ++ tk) ∧ r.2.2.val = out ++ [(name, v)] else r.2.2.val = out) ∨
  ((∀ tk rest, ¬ Takes ps ss tk rest) ∧ r.1 = false)

set_option maxHeartbeats 1000000 in
private theorem one_run (name : Str) (segs : Slice Str) (out : alloc.vec.Vec Binding) (spec : alloc.vec.Vec Part) (cap : Bool)
    (full : ∀ s ∈ segs.val, s.bytes.val ≠ []) (good : ∀ s ∈ segs.val, Utf8Valid s.bytes.val) (room : weight segs.val < UScalarTy.Usize.size)
    (few : out.val.length + 1 < UScalarTy.Usize.size) :
    ∀ (ps : List Part) (before done ss : List Str) (cursor : Std.Usize) (captured : alloc.vec.Vec Std.U8) (si : Std.Usize) (fuel : Nat),
      spec.val.drop si.val = ps → si.val + ps.length = spec.val.length → segs.val = before ++ done ++ ss → cursor.val = (before ++ done).length →
      (captured.val = if cap then joined done else []) → ss.length < fuel →
      ∃ r, iterate (fun s : Std.Usize × alloc.vec.Vec Std.U8 × Std.Usize => match_one_gateway_field_loop.body name segs out spec cap s.1 s.2.1 s.2.2) fuel (cursor, captured, si) = .ok r ∧
        Outcome ps ss done cap name cursor.val out.val r := by
  have big := segs.bound
  have wide := spec.bound
  -- The end of a field, reached with `done` captured.
  have ending : ∀ (done : List Str) (captured : alloc.vec.Vec Std.U8) (cursor : Std.Usize), (∀ s ∈ done, Utf8Valid s.bytes.val) → (captured.val = if cap then joined done else []) →
      ∃ w : alloc.vec.Vec Binding, (if cap = true then alloc.string.String.from_utf8 captured >>= fun r => match r with
          | .Ok value => alloc.string.String.clone name >>= fun s1 => alloc.vec.Vec.push out (s1, value) >>= fun out1 =>
              (Result.ok (.done (true, cursor, out1)) : Result (ControlFlow (Std.Usize × alloc.vec.Vec Std.U8 × Std.Usize) (Bool × Std.Usize × alloc.vec.Vec Binding)))
          | .Err _ => Result.ok (.done (false, cursor, out))
        else Result.ok (.done (true, cursor, out))) = .ok (.done (true, cursor, w)) ∧
        if cap then ∃ v : Str, v.bytes.val = joined done ∧ w.val = out.val ++ [(name, v)] else w.val = out.val := by
    intro done captured cursor texts e
    cases cap with
    | false => exact ⟨out, rfl, rfl⟩
    | true =>
      have e : captured.val = joined done := e
      obtain ⟨t, r, same⟩ := owned captured (e ▸ joined_text texts)
      refine ⟨⟨out.val ++ [(name, t)], by simpa using few⟩, ?_, t, same.trans e, rfl⟩
      rw [ite_eq_left rfl, r, bind_ok, textClone]
      simp only [bind_ok, alloc.vec.Vec.push_of_lt out (name, t) few]
  intro ps
  induction ps with
  | nil =>
    intro before done ss cursor captured si fuel eq len segsAre at_ e budget
    match fuel, budget with
    | n + 1, _ =>
    have last : si = spec.len := UScalar.val_inj (by rw [alloc.vec.Vec.len_val]; simpa using len)
    have stop : ¬ si < spec.len := by rw [last]; exact Nat.lt_irrefl _
    obtain ⟨w, run, shape⟩ := ending done captured cursor (fun s m => good s (by rw [segsAre]; simp [m])) e
    refine ⟨_, iterate_done (y := (true, cursor, w)) ?_, .inl ⟨[], ss, .nil, rfl, by simp, by simpa using shape⟩⟩
    simp only [match_one_gateway_field_loop.body, stop, ite_false]
    rw [ite_eq_right (by simp [last])]
    exact run
  | cons p ps ih =>
    intro before done ss cursor captured si fuel eq len segsAre at_ e budget
    simp only [List.length_cons] at len
    match fuel, budget with
    | n + 1, budget =>
    have lt : si.val < spec.val.length := by omega
    have test : si < spec.len := ShapeBound.below.mpr (by simpa using lt)
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at eq
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Part) spec si = .ok p := by
      have := Slice.index_usize_of_lt spec si lt
      rw [eq.1] at this; rw [alloc.vec.Vec.index_usize_eq]; exact this
    let sj : Std.Usize := ⟨si.val + 1, by omega⟩
    have segLen := congrArg List.length segsAre
    simp only [List.length_append] at segLen at_
    -- One segment is used and the scan goes on.
    have advance (s : Str) (ss' : List Str) (h : ss = s :: ss') (go : ∀ v cj, cj.val = cursor.val + 1 →
          (if cap = true then append_captured_segment captured s else Result.ok captured) = .ok v →
          cursor + (⟨1, by decide⟩ : Std.Usize) = Result.ok cj → segs.index_usize cursor = .ok s → cursor < segs.len →
          match_one_gateway_field_loop.body name segs out spec cap cursor captured si = .ok (.cont (cj, v, sj)))
        (law : ∀ tk rest, Takes (p :: ps) ss tk rest ↔ ∃ tk', tk = s :: tk' ∧ Takes ps ss' tk' rest) :
        ∃ r, iterate (fun s : Std.Usize × alloc.vec.Vec Std.U8 × Std.Usize => match_one_gateway_field_loop.body name segs out spec cap s.1 s.2.1 s.2.2) (n + 1) (cursor, captured, si) = .ok r ∧
          Outcome (p :: ps) ss done cap name cursor.val out.val r := by
      subst h
      simp only [List.length_cons] at segLen budget
      have ltc : cursor.val < segs.val.length := by omega
      have here : segs.val[cursor.val] = s := by
        have : (segs.val)[cursor.val]? = some s := by rw [segsAre, List.getElem?_append_right (by simp; omega)]; simp [at_]
        rw [List.getElem?_eq_getElem ltc] at this; exact Option.some.inj this
      let cj : Std.Usize := ⟨cursor.val + 1, by omega⟩
      obtain ⟨v, rv, ev⟩ : ∃ v, (if cap = true then append_captured_segment captured s else Result.ok captured) = .ok v ∧ v.val = if cap then joined (done ++ [s]) else [] := by
        cases cap with
        | false => exact ⟨captured, rfl, by simpa using e⟩
        | true =>
          obtain ⟨v, r, e'⟩ := append_one done captured s (by simpa using e) (fun s m => full s (by rw [segsAre]; simp [m])) (by
            rw [segsAre, weight_append, weight_append] at room
            rw [weight_append]
            simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at room ⊢; omega)
          exact ⟨v, r, e'⟩
      rw [iterate_step (go v cj rfl rv (advance_known cursor cj rfl) (by rw [Slice.index_usize_of_lt _ _ ltc, here]) (ShapeBound.below.mpr ltc))]
      obtain ⟨r, run, out'⟩ := ih before (done ++ [s]) ss' cj v sj n eq.2 (by dsimp [sj]; omega) (by rw [segsAre]; simp) (by simp [cj]; omega) ev (by omega)
      refine ⟨r, run, ?_⟩
      rcases out' with ⟨tk, rest, t, a, b, c⟩ | ⟨no, f⟩
      · refine .inl ⟨s :: tk, rest, (law _ _).mpr ⟨tk, rfl, t⟩, a, by rw [b]; simp [cj]; omega, ?_⟩
        simpa using c
      · exact .inr ⟨fun tk rest h => by obtain ⟨tk', _, t⟩ := (law _ _).mp h; exact no _ _ t, f⟩
    have refused (f : ¬ cursor < segs.len ∨ True) (step : match_one_gateway_field_loop.body name segs out spec cap cursor captured si = .ok (.done (false, cursor, out)))
        (no : ∀ tk rest, ¬ Takes (p :: ps) ss tk rest) :
        ∃ r, iterate (fun s : Std.Usize × alloc.vec.Vec Std.U8 × Std.Usize => match_one_gateway_field_loop.body name segs out spec cap s.1 s.2.1 s.2.2) (n + 1) (cursor, captured, si) = .ok r ∧
          Outcome (p :: ps) ss done cap name cursor.val out.val r := ⟨_, iterate_done step, .inr ⟨no, rfl⟩⟩
    have ended (h : ss = []) : cursor ≥ segs.len := by
      change segs.len.val ≤ cursor.val; rw [Slice.len_val]; rw [h] at segLen; simp at segLen; omega
    cases p with
    | Rest =>
      obtain ⟨v, ra, ea⟩ := append_all segs cap full room ss done before captured cursor (LoopBound.steps (captured, cursor)) segsAre (by simpa using at_) e (by simp only [LoopBound.steps]; omega)
      have ra : append_rest_segments segs cursor cap captured = .ok v := ra
      by_cases tail : ps = []
      · subst tail
        have lastPart : sj = spec.len := UScalar.val_inj (by rw [alloc.vec.Vec.len_val]; dsimp [sj]; simpa using len)
        obtain ⟨w, run, shape⟩ := ending (done ++ ss) v segs.len (fun s m => good s (by rw [segsAre]; rcases List.mem_append.mp m with m | m <;> simp [m])) ea
        refine ⟨_, iterate_done (y := (true, segs.len, w)) ?_, .inl ⟨ss, [], .rest, rfl, by rw [Slice.len_val]; omega, shape⟩⟩
        simp only [match_one_gateway_field_loop.body, test, ite_true, read, bind_ok, ra, advance_known si sj rfl]
        rw [ite_eq_right (by simp [lastPart])]
        exact run
      · refine ⟨_, iterate_done (y := (false, segs.len, out)) ?_, .inr ⟨fun tk rest h => by cases h; exact tail rfl, rfl⟩⟩
        have notLast : ¬ sj = spec.len := fun h => by
          have := congrArg UScalar.val h
          rw [alloc.vec.Vec.len_val] at this
          have : ps.length = 0 := by dsimp [sj] at this; omega
          exact tail (List.length_eq_zero_iff.mp this)
        simp only [match_one_gateway_field_loop.body, test, ite_true, read, bind_ok, ra, advance_known si sj rfl]
        rw [ite_eq_left (by simpa using notLast)]
    | Single =>
      cases ss with
      | nil =>
        refine refused (.inr trivial) ?_ fun _ _ h => by cases h
        simp only [match_one_gateway_field_loop.body, test, ite_true, read, bind_ok, Bool.false_eq_true, ite_false, ended rfl]
      | cons s ss =>
        refine advance s ss rfl (fun v cj _ rv rc rs lt => ?_) fun tk rest => ⟨fun h => by cases h with | single h => exact ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ .single h⟩
        have notDone : ¬ cursor ≥ segs.len := Nat.not_le.mpr lt
        simp only [match_one_gateway_field_loop.body, test, ite_true, read, bind_ok, Bool.false_eq_true, ite_false, notDone, rs, rc, advance_known si sj rfl]
        exact picked (f := fun a => ControlFlow.cont (cj, a, sj)) rv
    | Literal l =>
      cases ss with
      | nil =>
        refine refused (.inr trivial) ?_ fun _ _ h => by cases h
        simp only [match_one_gateway_field_loop.body, test, ite_true, read, bind_ok, Bool.false_eq_true, ite_false, ended rfl]
      | cons s ss =>
        have ne_ : core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString l s = .ok (decide (l ≠ s)) := by
          unfold core.cmp.PartialEq.ne.trait_default
          change (alloc.string.String.eq l s >>= fun r => Result.ok (!r)) = _
          rw [textEquality l s, bind_ok]
          by_cases h : l = s <;> simp [h]
        by_cases same : l = s
        · subst same
          refine advance l ss rfl (fun v cj _ rv rc rs lt => ?_) fun tk rest => ⟨fun h => by cases h with | literal h => exact ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ .literal h⟩
          have notDone : ¬ cursor ≥ segs.len := Nat.not_le.mpr lt
          have eq_ : decide (l ≠ l) = false := by simp
          simp only [match_one_gateway_field_loop.body, test, ite_true, read, bind_ok, Bool.false_eq_true, ite_false, notDone, rs, ne_, eq_, rc, advance_known si sj rfl]
          exact picked (f := fun a => ControlFlow.cont (cj, a, sj)) rv
        · refine refused (.inr trivial) ?_ fun _ _ h => by cases h; exact same rfl
          simp only [List.length_cons] at segLen
          have ltc : cursor.val < segs.val.length := by omega
          have here : segs.val[cursor.val] = s := by
            have : (segs.val)[cursor.val]? = some s := by rw [segsAre, List.getElem?_append_right (by simp; omega)]; simp [at_]
            rw [List.getElem?_eq_getElem ltc] at this; exact Option.some.inj this
          have notDone : ¬ cursor ≥ segs.len := Nat.not_le.mpr (ShapeBound.below.mpr ltc)
          have ne' : decide (l ≠ s) = true := by simp [same]
          simp only [match_one_gateway_field_loop.body, test, ite_true, read, bind_ok, Bool.false_eq_true, ite_false, notDone, Slice.index_usize_of_lt _ _ ltc, here, ne_, ne']

theorem one_field (f : PathField) (segs : Slice Str) (cursor : Std.Usize) (out : alloc.vec.Vec Binding) (full : ∀ s ∈ segs.val, s.bytes.val ≠ [])
    (good : ∀ s ∈ segs.val, Utf8Valid s.bytes.val) (room : weight segs.val < UScalarTy.Usize.size) (few : out.val.length + 1 < UScalarTy.Usize.size)
    (inside : cursor.val ≤ segs.val.length) :
    ∃ r, match_one_gateway_field f segs cursor out = .ok r ∧ Outcome f.path.val (segs.val.drop cursor.val) [] (decide (f.name ≠ noName)) f.name cursor.val out.val r := by
  have cap : (!decide (f.name.bytes.val = [])) = decide (f.name ≠ noName) := by
    by_cases h : f.name = noName
    · simp [h, noName, Str.ofBytes]
    · have : f.name.bytes.val ≠ [] := fun e => h (NameParse.str_ext e)
      simp [h, this]
  rw [match_one_gateway_field, textIsEmpty, bind_ok]
  change ∃ r, match_one_gateway_field_loop f.name segs cursor out f.path (!decide (f.name.bytes.val = [])) _ _ = .ok r ∧ _
  rw [cap]
  exact one_run f.name segs out f.path _ full good room few f.path.val (segs.val.take cursor.val) [] (segs.val.drop cursor.val) cursor (alloc.vec.Vec.new _) ⟨0, by decide⟩ _ rfl
    (Nat.zero_add _) (by simp) (by simp [inside]) (by simp [joined]) (by have := segs.bound; simp only [LoopBound.steps, List.length_drop]; omega)

#print axioms one_field
end AuthzProof.Transcoding
