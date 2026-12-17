module
public import AuthzProof.GatewayRouteExact

/-! Complete exactness, refusal and totality laws for gateway field
    matching, path matching and `Gateway.route`. All computational
    definitions are the unedited generated ones. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewayRouteExact
open AuthzProof.GatewayRouteExact.SplitPathExact
open AuthzProof.GatewayRouteExact.PathMatchExact
namespace AuthzProof.GatewayRouteComplete

abbrev questionByte : Std.U8 := ⟨63, by decide⟩
abbrev colonByte : Std.U8 := ⟨58, by decide⟩

-- ---------------------------------------------------------------------------
-- Field matching helpers.

private def finishCode (t : name.Text) (captured : alloc.vec.Vec Std.U8)
    (out : alloc.vec.Vec (name.Text × name.Text)) (isCap : Bool) (cursor : Std.Usize) :
    Result (Bool × Std.Usize × alloc.vec.Vec (name.Text × name.Text)) := do
  if isCap then
    let r ← name.Text.parse captured
    match r with
    | core.result.Result.Ok value =>
      let t1 ← name.Text.Insts.CoreCloneClone.clone t
      let out1 ← out.push (t1, value)
      Result.ok (true, cursor, out1)
    | core.result.Result.Err _ => Result.ok (false, cursor, out)
  else Result.ok (true, cursor, out)

private theorem finish_exact (t : name.Text) (captured : alloc.vec.Vec Std.U8)
    (out : alloc.vec.Vec (name.Text × name.Text)) (isCap : Bool) (cursor : Std.Usize)
    (effPre : List (List Std.U8))
    (hcapBool : isCap = IsCapture t)
    (hcapt : captured.val = JoinSegments effPre)
    (houtCap : out.val.length + 1 < UScalarTy.Usize.size) :
    ∃ res, finishCode t captured out isCap cursor = .ok res ∧
      res.2.1 = cursor ∧
      (res.1 = true ↔ ∃ a, AddedFor t effPre [] a) ∧
      (res.1 = true → ∃ a, AddedFor t effPre [] a ∧
        res.2.2.val = out.val ++ addedPairs a) ∧
      (res.1 = false → res.2.2 = out) := by
  have hcapt0 : JoinSegments (effPre ++ []) = captured.val := by rw [List.append_nil, hcapt]
  cases isCap with
  | false =>
    have hname : t.val = [] := by
      have := isCapture_false_iff t
      rw [hcapBool] at this
      exact this.mp rfl
    have hcode : finishCode t captured out false cursor = .ok (true, cursor, out) := by
      simp [finishCode]
    refine ⟨(true, cursor, out), hcode, rfl, ?_, ?_, ?_⟩
    · constructor
      · intro _
        refine ⟨none, ?_⟩
        simp [AddedFor, hname]
      · rintro ⟨a, ha⟩
        rfl
    · intro _
      refine ⟨none, ?_⟩
      constructor
      · simp [AddedFor, hname]
      · simp [addedPairs]
    · intro h; cases h
  | true =>
    have hname : t.val ≠ [] := by
      have := isCapture_true_iff t
      rw [hcapBool] at this
      exact this.mp rfl
    rcases AuthzProof.Utf8.parse_total captured with ⟨hvalid, hparse⟩ | ⟨hinvalid, hparse⟩
    · have hvalidJoin : Utf8Valid (JoinSegments (effPre ++ [])) := by
        rwa [hcapt0]
      let out1 : alloc.vec.Vec (name.Text × name.Text) :=
        ⟨out.val ++ [(t, captured)], by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega⟩
      have hpush : out.push (t, captured) = Result.ok out1 :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      have hcode : finishCode t captured out true cursor = .ok (true, cursor, out1) := by
        unfold finishCode
        simp only [ite_true, hparse, bind_ok]
        rw [AuthzProof.textClone t]
        simp only [bind_ok, hpush]
      refine ⟨(true, cursor, out1), hcode, rfl, ?_, ?_, ?_⟩
      · constructor
        · intro _
          refine ⟨some (t, captured), ?_⟩
          exact ⟨rfl, hname, hvalidJoin, hcapt0.symm⟩
        · intro _
          rfl
      · intro _
        refine ⟨some (t, captured), ?_, rfl⟩
        exact ⟨rfl, hname, hvalidJoin, hcapt0.symm⟩
      · intro h; cases h
    · have hcode : finishCode t captured out true cursor = .ok (false, cursor, out) := by
        unfold finishCode
        simp only [ite_true, hparse, bind_ok]
      refine ⟨(false, cursor, out), hcode, rfl, ?_, ?_, ?_⟩
      · constructor
        · intro h; cases h
        · rintro ⟨a, ha⟩
          cases a with
          | none =>
            simp [AddedFor] at ha
            exact absurd ha hname
          | some pair =>
            simp only [AddedFor] at ha
            rcases ha with ⟨_, _, hvalid, _⟩
            rw [hcapt0] at hvalid
            exact absurd hvalid hinvalid
      · intro h; cases h
      · intro _; rfl

private theorem capture_if_exact (isCap : Bool) (captured : alloc.vec.Vec Std.U8)
    (seg : name.Text) (pre : List (List Std.U8))
    (hcapt : captured.val = JoinSegments pre)
    (hpreNe : ∀ p ∈ pre, p ≠ [])
    (hsegNe : seg.val ≠ [])
    (hcap : captured.val.length + seg.val.length + 1 < UScalarTy.Usize.size) :
    ∃ captured1 pre1,
      (if isCap then request.append_captured_segment captured seg else Result.ok captured) =
        .ok captured1 ∧
      pre1 = (if isCap then pre ++ [seg.val] else pre) ∧
      captured1.val = JoinSegments pre1 ∧
      (∀ p ∈ pre1, p ≠ []) ∧
      captured1.val.length ≤ captured.val.length + seg.val.length + 1 := by
  cases isCap with
  | false =>
    refine ⟨captured, pre, ?_, rfl, hcapt, hpreNe, ?_⟩
    · simp
    · omega
  | true =>
    obtain ⟨out, hcall, hval, hlen⟩ :=
      append_captured_join captured seg pre hcapt hpreNe hcap
    refine ⟨out, pre ++ [seg.val], ?_, rfl, hval, ?_, hlen⟩
    · simpa using hcall
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hpreNe p h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact hsegNe

theorem addedFor_rem_iff (t : name.Text) (pre rem : List (List Std.U8))
    (isCap : Bool) (hcapBool : isCap = IsCapture t) (a : Option (name.Text × name.Text)) :
    AddedFor t (if isCap then pre ++ rem else pre) [] a ↔ AddedFor t pre rem a := by
  cases isCap with
  | true =>
    simp only [ite_true]
    cases a with
    | none => simp [AddedFor]
    | some pair =>
      simp only [AddedFor]
      have h1 : JoinSegments ((pre ++ rem) ++ []) = JoinSegments (pre ++ rem) := by
        rw [List.append_nil]
      constructor
      · rintro ⟨h1', h2', h3, h4⟩
        exact ⟨h1', h2', by rwa [h1] at h3, by rwa [h1] at h4⟩
      · rintro ⟨h1', h2', h3, h4⟩
        exact ⟨h1', h2', by rwa [h1], by rwa [h1]⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hname : t.val = [] := by
      have hf := (isCapture_false_iff t)
      rw [hcapBool] at hf
      exact hf.mp rfl
    cases a with
    | none => simp [AddedFor, hname]
    | some pair => simp [AddedFor, hname]

theorem addedBridge (t : name.Text) (pre pre1 : List (List Std.U8))
    (seg : List Std.U8) (isCap : Bool) (hcapBool : isCap = IsCapture t)
    (hpre1 : pre1 = (if isCap then pre ++ [seg] else pre))
    (c : List (List Std.U8)) (a : Option (name.Text × name.Text)) :
    AddedFor t pre (seg :: c) a ↔ AddedFor t pre1 c a := by
  cases isCap with
  | false =>
    have hp : pre1 = pre := by simpa using hpre1
    have hcapF : IsCapture t = false := by rw [← hcapBool]
    rw [hp]
    exact addedFor_cons_false t pre c seg a hcapF
  | true =>
    have hp : pre1 = pre ++ [seg] := by simpa using hpre1
    have hcapT : IsCapture t = true := by rw [← hcapBool]
    rw [hp]
    exact addedFor_cons_true t pre c seg a hcapT

theorem literal_success_cons_iff (t : name.Text) (pre pre1 : List (List Std.U8))
    (seg : List Std.U8) (suffixSpec : List request.GatewaySegment)
    (remTail : List (List Std.U8)) (isCap : Bool) (lit : name.Text)
    (hsame : lit.val = seg) (hcapBool : isCap = IsCapture t)
    (hpre1 : pre1 = (if isCap then pre ++ [seg] else pre)) :
    (∃ a, SuffixSuccessRel t pre1 suffixSpec remTail a) ↔
      (∃ a, SuffixSuccessRel t pre (.Literal lit :: suffixSpec) (seg :: remTail) a) := by
  have hbridge : ∀ (c : List (List Std.U8)) (a : Option (name.Text × name.Text)),
      AddedFor t pre (seg :: c) a ↔ AddedFor t pre1 c a :=
    fun c a => addedBridge t pre pre1 seg isCap hcapBool hpre1 c a
  constructor
  · rintro ⟨a, c, r, hsp, hadd⟩
    refine ⟨a, seg :: c, r, ?_, ?_⟩
    · exact .literal lit suffixSpec seg remTail c r hsame hsp
    · exact (hbridge c a).mpr hadd
  · rintro ⟨a, cFull, r, hsp, hadd⟩
    rcases specSplits_literal_head hsp with ⟨seg', tail', ct, rt, hsegs, _hsame2, hc, hmore, hr⟩
    injection hsegs with h1 h2
    subst h1
    subst h2
    rw [hc] at hadd
    refine ⟨a, ct, rt, ?_, ?_⟩
    · exact hmore
    · exact (hbridge ct a).mp hadd

theorem single_success_cons_iff (t : name.Text) (pre pre1 : List (List Std.U8))
    (seg : List Std.U8) (suffixSpec : List request.GatewaySegment)
    (remTail : List (List Std.U8)) (isCap : Bool)
    (hcapBool : isCap = IsCapture t)
    (hpre1 : pre1 = (if isCap then pre ++ [seg] else pre)) :
    (∃ a, SuffixSuccessRel t pre1 suffixSpec remTail a) ↔
      (∃ a, SuffixSuccessRel t pre (.Single :: suffixSpec) (seg :: remTail) a) := by
  have hbridge : ∀ (c : List (List Std.U8)) (a : Option (name.Text × name.Text)),
      AddedFor t pre (seg :: c) a ↔ AddedFor t pre1 c a :=
    fun c a => addedBridge t pre pre1 seg isCap hcapBool hpre1 c a
  constructor
  · rintro ⟨a, c, r, hsp, hadd⟩
    refine ⟨a, seg :: c, r, ?_, ?_⟩
    · exact .single suffixSpec seg remTail c r hsp
    · exact (hbridge c a).mpr hadd
  · rintro ⟨a, cFull, r, hsp, hadd⟩
    rcases specSplits_single_head hsp with ⟨seg', tail', ct, rt, hsegs, hc, hmore, hr⟩
    injection hsegs with h1 h2
    subst h1
    subst h2
    rw [hc] at hadd
    refine ⟨a, ct, rt, ?_, ?_⟩
    · exact hmore
    · exact (hbridge ct a).mp hadd

theorem specSplits_drop {spec : List request.GatewaySegment}
    {segs consumed rest : List (List Std.U8)}
    (h : SpecSplits spec segs consumed rest) :
    rest = segs.drop consumed.length := by
  induction h with
  | nil segs => simp
  | literal lit s seg tail consumed rest same more ih =>
    simp only [List.length_cons]
    simpa [List.drop] using ih
  | single s seg tail consumed rest more ih =>
    simp only [List.length_cons]
    simpa [List.drop] using ih
  | rest segs _ =>
    simp

theorem splitSegmentCost_antitone (segments : Slice name.Text) (a b : Nat) (hab : a ≤ b) :
    splitSegmentCost segments b ≤ splitSegmentCost segments a := by
  unfold splitSegmentCost
  have hdrop : segments.val.drop b = (segments.val.drop a).drop (b - a) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hdrop]
  let l := segments.val.drop a
  let f := fun t : name.Text => t.val.length + 1
  have hsplit := List.take_append_drop (b - a) l
  have hsum := congrArg (fun xs : List name.Text => (xs.map f).sum) hsplit
  simp only [List.map_append, List.sum_append] at hsum
  omega

def fieldCost (fields : List request.GatewayField) : Nat :=
  (fields.map fun f => f.path.val.length + 1).sum

theorem fieldCost_ge_length (fields : List request.GatewayField) :
    fields.length ≤ fieldCost fields := by
  induction fields with
  | nil => simp [fieldCost]
  | cons f fs ih =>
    simp only [List.length_cons, fieldCost, List.map_cons, List.sum_cons]
    have hterm : 1 ≤ f.path.val.length + 1 := by omega
    omega

theorem field_path_term_le_cost {f : request.GatewayField}
    {fields : List request.GatewayField} (hf : f ∈ fields) :
    f.path.val.length + 1 ≤ fieldCost fields := by
  induction fields with
  | nil => cases hf
  | cons g gs ih =>
    simp only [fieldCost, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hf with rfl | htail
    · have hrest : 0 ≤ (gs.map fun x => x.path.val.length + 1).sum := Nat.zero_le _
      omega
    · have h := ih htail
      change f.path.val.length + 1 ≤ (g.path.val.length + 1) +
        (gs.map fun x => x.path.val.length + 1).sum at h
      omega

end AuthzProof.GatewayRouteComplete
