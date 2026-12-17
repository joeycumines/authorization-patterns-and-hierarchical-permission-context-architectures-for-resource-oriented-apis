module
public import AuthzProof.GatewaySchemaParseFinal
public import AuthzProof.NameParse
public import AuthzProof.Text
public import AuthzProof.Record

/-! Independent exact relations for gateway path matching, routing and
header/normalization laws. All computational definitions are the unedited
generated ones. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
open AuthzProof.GatewaySchemaTotal
open AuthzProof.GatewaySchemaComplete
open AuthzProof.GatewaySchemaParseFinal
namespace AuthzProof.GatewayRouteExact

abbrev slashByte : Std.U8 := ⟨47, by decide⟩
abbrev dashByte : Std.U8 := ⟨45, by decide⟩

theorem slice_eq_of_val_eq {α : Type} {a b : Slice α} (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [Slice.mk.injEq]
  exact h

theorem uscalar_eq_of_val_eq {t : UScalarTy} {a b : UScalar t} (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [UScalar.mk.injEq]
  exact h

theorem uscalar_eq_iff_val (a b : Std.U8) : (a = b) ↔ a.val = b.val :=
  AuthzProof.Primitives.uscalar_eq_iff a b

theorem add_one_ok (i : Std.Usize) (h : i.val + 1 < UScalarTy.Usize.size) :
    ∃ next : Std.Usize, i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next ∧ next.val = i.val + 1 := by
  let next : Std.Usize := ⟨i.val + 1, h⟩
  refine ⟨next, ?_, rfl⟩
  exact UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) h

-- ---------------------------------------------------------------------------
-- Gateway path splitting.

namespace SplitPathExact

def GoodPart (p : List Std.U8) : Prop :=
  (Segment p ∨ p = [dashByte]) ∧ Utf8Valid p

def AllGood (parts : List (List Std.U8)) : Prop :=
  ∀ p ∈ parts, GoodPart p

def SplitSpec (path : Slice Std.U8)
    (o : Option (alloc.vec.Vec name.Text)) : Prop :=
  match o with
  | none => ¬ AllGood (path.val.splitOn slashByte)
  | some v => AllGood (path.val.splitOn slashByte) ∧
      v.val.map Slice.val = path.val.splitOn slashByte

theorem SplitSpec_unique (path : Slice Std.U8)
    {o1 o2 : Option (alloc.vec.Vec name.Text)}
    (h1 : SplitSpec path o1) (h2 : SplitSpec path o2) : o1 = o2 := by
  unfold SplitSpec at h1 h2
  cases o1 with
  | none =>
    cases o2 with
    | none => rfl
    | some v2 =>
      rcases h2 with ⟨good, _⟩
      exact absurd good h1
  | some v1 =>
    cases o2 with
    | none =>
      rcases h1 with ⟨good, _⟩
      exact absurd good h2
    | some v2 =>
      rcases h1 with ⟨_, hv1⟩
      rcases h2 with ⟨_, hv2⟩
      have hmaps : v1.val.map Slice.val = v2.val.map Slice.val := hv1.trans hv2.symm
      have hvals : v1.val = v2.val :=
        (List.map_inj_right (f := Slice.val) (fun _ _ h => slice_eq_of_val_eq h)).mp hmaps
      have hv : v1 = v2 := slice_eq_of_val_eq hvals
      rw [hv]

theorem is_dash_bytes_exact (part : Slice Std.U8) :
    request.is_dash_bytes part = .ok (decide (part.val = [dashByte])) := by
  unfold request.is_dash_bytes
  by_cases hlen : part.val.length = 1
  · have hlenEq : Slice.len part = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj hlen
    rw [hlenEq]
    have hbne : ((⟨1, by decide⟩ : Std.Usize) != (⟨1, by decide⟩ : Std.Usize)) = false :=
      bne_self_eq_false _
    simp only [hbne, Bool.false_eq_true, ite_false]
    have hpos : 0 < part.val.length := by omega
    have hidx : Slice.index_usize part (⟨0, by decide⟩ : Std.Usize) = .ok part.val[0] :=
      Slice.index_usize_of_lt part (⟨0, by decide⟩ : Std.Usize) hpos
    simp only [hidx, bind_ok]
    by_cases h : part.val[0].val = 45
    · have hx : part.val[0] = dashByte := (uscalar_eq_iff_val _ _).mpr h
      have hlist : part.val = [dashByte] := by
        have hd := List.drop_eq_getElem_cons (l := part.val) (i := 0) hpos
        have hdrop : part.val.drop 1 = [] := by
          rw [← hlen]; exact List.drop_length
        simpa [hx, hdrop] using hd
      have hdec : decide (part.val = [dashByte]) = true := decide_eq_true hlist
      have hdec0 : decide (part.val[0] = dashByte) = true := decide_eq_true hx
      simp only [hdec, hdec0]
    · have hne : ¬ (part.val[0] = dashByte) := by
        intro e; exact h (congrArg UScalar.val e)
      have hlist : part.val ≠ [dashByte] := by
        intro e
        have h0 : part.val[0] = dashByte := by simp [e]
        exact hne h0
      have hdec : decide (part.val = [dashByte]) = false := decide_eq_false hlist
      have hdec0 : decide (part.val[0] = dashByte) = false := decide_eq_false hne
      simp only [hdec, hdec0]
  · have hneLen : Slice.len part ≠ (⟨1, by decide⟩ : Std.Usize) := by
      intro e; exact hlen (congrArg UScalar.val e)
    have hbne : (Slice.len part != (⟨1, by decide⟩ : Std.Usize)) = true :=
      bne_iff_ne.mpr hneLen
    have hnot : part.val ≠ [dashByte] := by
      intro e; apply hlen; simp [e]
    have hdec : decide (part.val = [dashByte]) = false := decide_eq_false hnot
    simp only [hbne, hdec]
    rfl

theorem utf8_dash : Utf8Valid [dashByte] := by
  apply Utf8Valid.of_ascii
  intro b hb
  simp at hb
  rw [hb]
  decide

def PartOf (path : Slice Std.U8) (start finish : Std.Usize) : List Std.U8 :=
  (path.val.drop start.val).take (finish.val - start.val)

theorem push_gateway_segment_exact (path : Slice Std.U8) (start finish : Std.Usize)
    (segments : alloc.vec.Vec name.Text)
    (hstart : start.val ≤ finish.val) (hfinish : finish.val ≤ path.val.length)
    (hcap : segments.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b out, request.push_gateway_segment path start finish segments = .ok (b, out) ∧
      (b = true ↔ GoodPart (PartOf path start finish)) ∧
      (b = true → ∃ text : name.Text, out.val = segments.val ++ [text] ∧
        text.val = PartOf path start finish) ∧
      (b = false → out = segments) := by
  have hstartLe : start.val ≤ path.val.length := Nat.le_trans hstart hfinish
  obtain ⟨left, tail, hsplit1, _, htailVal⟩ :=
    DottedPathFull.split_at_val_exact path start hstartLe
  have hsubSafe : finish.val - start.val < UScalarTy.Usize.size := by
    have := finish.bound; omega
  let off : Std.Usize := ⟨finish.val - start.val, hsubSafe⟩
  have hsub : finish - start = Result.ok off := by
    simpa [off] using UScalar.sub_of_le finish start hstart
  have hoffLe : off.val ≤ tail.val.length := by
    rw [htailVal, List.length_drop]
    dsimp [off]; omega
  obtain ⟨part, rest, hsplit2, hpartVal, _⟩ :=
    DottedPathFull.split_at_val_exact tail off hoffLe
  have hpartEq : part.val = PartOf path start finish := by
    rw [hpartVal, htailVal]; rfl
  have hEmpty := AuthzProof.Primitives.slice_is_empty_exact part
  unfold request.push_gateway_segment
  simp only [hsplit1, hsub, hsplit2, hEmpty, bind_ok]
  by_cases hempty : part.val = []
  · have hdec : decide (part.val = []) = true := decide_eq_true hempty
    simp only [hdec, ite_true]
    refine ⟨false, segments, rfl, ?_, ?_, ?_⟩
    · constructor
      · intro h; cases h
      · intro good
        have hgoodPart : GoodPart part.val := by rw [← hpartEq] at good; exact good
        rcases hgoodPart.1 with hseg | hd
        · exact (hseg.1 hempty).elim
        · have : [dashByte] = [] := hd.symm.trans hempty
          cases this
    · intro h; cases h
    · intro _; rfl
  · have hdec : decide (part.val = []) = false := decide_eq_false hempty
    simp only [hdec, Bool.false_eq_true, ite_false]
    obtain ⟨bSeg, hsegEq, hsegSpec⟩ := AuthzProof.segmentTest part
    simp only [hsegEq, bind_ok]
    by_cases hseg : Segment part.val
    · have hb : bSeg = true := hsegSpec.mpr hseg
      simp only [hb, ite_true]
      rcases AuthzProof.Utf8.parse_total part with ⟨hvalid, hparse⟩ | ⟨hinvalid, hparse⟩
      · simp only [hparse, bind_ok]
        let out : alloc.vec.Vec name.Text :=
          ⟨segments.val ++ [part], by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega⟩
        have hpush : segments.push part = Result.ok out :=
          alloc.vec.Vec.push_eq_ok_iff.mpr rfl
        simp only [hpush]
        refine ⟨true, out, rfl, ?_, ?_, ?_⟩
        · constructor
          · intro _
            rw [← hpartEq]
            exact ⟨Or.inl hseg, hvalid⟩
          · intro good
            rfl
        · intro _
          refine ⟨part, rfl, ?_⟩
          rw [hpartEq]
        · intro h; cases h
      · simp only [hparse, bind_ok]
        refine ⟨false, segments, rfl, ?_, ?_, ?_⟩
        · constructor
          · intro h; cases h
          · intro good
            have hgoodPart : GoodPart part.val := by rw [← hpartEq] at good; exact good
            exact (hinvalid hgoodPart.2).elim
        · intro h; cases h
        · intro _; rfl
    · have hbFalse : bSeg = false := by
        cases bSeg with
        | false => rfl
        | true => exact absurd (hsegSpec.mp rfl) hseg
      simp only [hbFalse, Bool.false_eq_true, ite_false]
      have hdashEq := is_dash_bytes_exact part
      simp only [hdashEq, bind_ok]
      by_cases hpartDash : part.val = [dashByte]
      · have hdecDash : decide (part.val = [dashByte]) = true := decide_eq_true hpartDash
        simp only [hdecDash, ite_true]
        rcases AuthzProof.Utf8.parse_total part with ⟨hvalid, hparse⟩ | ⟨hinvalid, hparse⟩
        · simp only [hparse, bind_ok]
          let out : alloc.vec.Vec name.Text :=
            ⟨segments.val ++ [part], by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega⟩
          have hpush : segments.push part = Result.ok out :=
            alloc.vec.Vec.push_eq_ok_iff.mpr rfl
          simp only [hpush]
          refine ⟨true, out, rfl, ?_, ?_, ?_⟩
          · constructor
            · intro _
              rw [← hpartEq]
              exact ⟨Or.inr hpartDash, hvalid⟩
            · intro good
              rfl
          · intro _
            refine ⟨part, rfl, ?_⟩
            rw [hpartEq]
          · intro h; cases h
        · exfalso
          have hv : Utf8Valid part.val := by
            rw [hpartDash]; exact utf8_dash
          exact hinvalid hv
      · have hdecDash : decide (part.val = [dashByte]) = false := decide_eq_false hpartDash
        simp only [hdecDash, Bool.false_eq_true, ite_false]
        refine ⟨false, segments, rfl, ?_, ?_, ?_⟩
        · constructor
          · intro h; cases h
          · intro good
            have hgoodPart : GoodPart part.val := by rw [← hpartEq] at good; exact good
            rcases hgoodPart.1 with hsg | hd
            · exact (hseg hsg).elim
            · exact (hpartDash hd).elim
        · intro h; cases h
        · intro _; rfl

def SplitTailSpec (path : Slice Std.U8) (start : Std.Usize)
    (pref : List (List Std.U8))
    (answer : Option (alloc.vec.Vec name.Text)) : Prop :=
  let remaining := (path.val.drop start.val).splitOn slashByte
  match answer with
  | none => ¬ AllGood remaining
  | some v => AllGood remaining ∧ v.val.map Slice.val = pref ++ remaining

theorem allGood_cons_iff (p : List Std.U8) (ps : List (List Std.U8)) :
    AllGood (p :: ps) ↔ GoodPart p ∧ AllGood ps := by
  constructor
  · intro h
    exact ⟨h p List.mem_cons_self, fun q hq => h q (List.mem_cons_of_mem p hq)⟩
  · rintro ⟨hp, hps⟩ q hq
    rcases List.mem_cons.mp hq with rfl | htail
    · exact hp
    · exact hps q htail

theorem allGood_append_iff (a b : List (List Std.U8)) :
    AllGood (a ++ b) ↔ AllGood a ∧ AllGood b := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append_left _ hp),
      fun p hp => h p (List.mem_append_right _ hp)⟩
  · rintro ⟨ha, hb⟩ p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact ha p h1
    · exact hb p h2

private theorem split_body_over (path : Slice Std.U8)
    (segments : alloc.vec.Vec name.Text) (start i : Std.Usize)
    (hgt : ¬ i.val ≤ path.val.length) :
    request.split_gateway_segments_loop.body path segments start i =
      .ok (.done (some segments)) := by
  unfold request.split_gateway_segments_loop.body
  dsimp only
  have hgt' : ¬ i ≤ Slice.len path := hgt
  rw [ite_eq_right hgt']

private theorem split_tail_step (path : Slice Std.U8)
    (segments : alloc.vec.Vec name.Text) (start i : Std.Usize)
    (pref : List (List Std.U8))
    (hilt : i.val < path.val.length)
    (hsle : start.val ≤ i.val)
    (hsegle : segments.val.length ≤ start.val)
    (hcap : path.val.length + 1 < UScalarTy.Usize.size)
    (hnoslash : ∀ b ∈ (path.val.drop start.val).take (i.val - start.val), b ≠ slashByte)
    (hpref : segments.val.map Slice.val = pref) :
    ∃ flow, request.split_gateway_segments_loop.body path segments start i = .ok flow ∧
      match flow with
      | .done value => value = none ∧ ¬ AllGood ((path.val.drop start.val).splitOn slashByte)
      | .cont next =>
          let ns := next.1
          let nstart := next.2.1
          let ni := next.2.2
          nstart.val ≤ ni.val ∧ ni.val ≤ path.val.length ∧
          ns.val.length ≤ nstart.val ∧
          (∀ b ∈ (path.val.drop nstart.val).take (ni.val - nstart.val), b ≠ slashByte) ∧
          ni.val = i.val + 1 ∧
          ∃ consumed, ns.val.map Slice.val = pref ++ consumed ∧
            (path.val.drop start.val).splitOn slashByte =
              consumed ++ (path.val.drop nstart.val).splitOn slashByte ∧
            AllGood consumed ∧
            (∀ b ∈ consumed.flatten, b ≠ slashByte) := by
  have hile : i.val ≤ path.val.length := Nat.le_of_lt hilt
  have hileU : i ≤ Slice.len path := hile
  have hneLen : i ≠ Slice.len path := by
    intro h; exact Nat.lt_irrefl _ (h ▸ hilt)
  have hidx := Slice.index_usize_of_lt path i hilt
  have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by
    have := hcap; omega
  obtain ⟨next, hadd, hnextVal⟩ := add_one_ok i hnextSafe
  have hnextLe : next.val ≤ path.val.length := by omega
  by_cases hslash : path.val[i.val].val = 47
  · have hslashEq : path.val[i.val] = slashByte := (uscalar_eq_iff_val _ _).mpr hslash
    have hpartNoSlash : slashByte ∉ PartOf path start i := by
      intro hmem
      exact hnoslash slashByte hmem rfl
    have hdropEq : path.val.drop start.val =
        PartOf path start i ++ slashByte :: path.val.drop next.val := by
      have hsplit := List.take_append_drop (i.val - start.val) (path.val.drop start.val)
      have hdropi : path.val.drop i.val = path.val[i.val] :: path.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons (l := path.val) (i := i.val) (h := hilt)
      have htailEq : (path.val.drop start.val).drop (i.val - start.val) =
          path.val.drop i.val := by
        rw [List.drop_drop]
        have : start.val + (i.val - start.val) = i.val := by omega
        rw [this]
      have hgoal : (path.val.drop start.val).take (i.val - start.val) ++
          slashByte :: path.val.drop next.val = path.val.drop start.val := by
        calc
          (path.val.drop start.val).take (i.val - start.val) ++
              slashByte :: path.val.drop next.val =
            (path.val.drop start.val).take (i.val - start.val) ++
              (path.val.drop start.val).drop (i.val - start.val) := by
                rw [htailEq, hdropi, hslashEq, hnextVal]
          _ = path.val.drop start.val := hsplit
      exact hgoal.symm
    have hsplitDecomp : (path.val.drop start.val).splitOn slashByte =
        PartOf path start i :: (path.val.drop next.val).splitOn slashByte := by
      rw [hdropEq]
      exact List.splitOn_append_cons_self_of_not_mem hpartNoSlash _
    have hcapPush : segments.val.length + 1 < UScalarTy.Usize.size := by
      have := hcap; omega
    obtain ⟨b, out, hpush, hbIff, hbOut, hbFalse⟩ :=
      push_gateway_segment_exact path start i segments hsle hile hcapPush
    have hbody : request.split_gateway_segments_loop.body path segments start i =
        if b then .ok (.cont (out, next, next)) else .ok (.done none) := by
      unfold request.split_gateway_segments_loop.body
      dsimp only
      rw [ite_eq_left hileU]
      rw [ite_eq_right hneLen]
      simp only [hidx, bind_ok]
      simp only [uscalar_eq_iff_val, hslash, ite_true]
      simp only [hpush, bind_ok]
      cases b <;> simp [hadd]
    by_cases good : GoodPart (PartOf path start i)
    · have hb : b = true := hbIff.mpr good
      have hflow : request.split_gateway_segments_loop.body path segments start i =
          .ok (.cont (out, next, next)) := by rw [hbody]; simp [hb]
      refine ⟨.cont (out, next, next), hflow, ?_⟩
      dsimp only
      refine ⟨by omega, hnextLe, ?_, ?_, hnextVal, [PartOf path start i], ?_, ?_, ?_, ?_⟩
      · obtain ⟨text, houtVal, _⟩ := hbOut hb
        rw [houtVal]; simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · intro b hb
        have hnil : (path.val.drop next.val).take (next.val - next.val) = [] := by simp
        rw [hnil] at hb; simp at hb
      · obtain ⟨text, houtVal, htext⟩ := hbOut hb
        rw [houtVal]
        simp only [List.map_append, hpref, List.map_cons, List.map_nil]
        rw [htext]
      · rw [hsplitDecomp]
        simp
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact good
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        intro b hb heq
        exact hpartNoSlash (by rwa [heq] at hb)
    · have hb : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd (hbIff.mp rfl) good
      have hflow : request.split_gateway_segments_loop.body path segments start i =
          .ok (.done none) := by rw [hbody]; simp [hb]
      refine ⟨.done none, hflow, ?_⟩
      refine ⟨rfl, ?_⟩
      rw [hsplitDecomp]
      intro hall
      exact good (hall (PartOf path start i) List.mem_cons_self)
  · have hneSlash : ¬ (path.val[i.val] = slashByte) := by
      intro h; exact hslash (congrArg UScalar.val h)
    have hbody : request.split_gateway_segments_loop.body path segments start i =
        .ok (.cont (segments, start, next)) := by
      unfold request.split_gateway_segments_loop.body
      dsimp only
      rw [ite_eq_left hileU]
      rw [ite_eq_right hneLen]
      simp only [hidx, bind_ok, uscalar_eq_iff_val, hslash, ite_false, hadd]
    have hnoslashNext : ∀ b ∈ (path.val.drop start.val).take (next.val - start.val),
        b ≠ slashByte := by
      intro b hb
      have hoffLt : i.val - start.val < (path.val.drop start.val).length := by
        rw [List.length_drop]; omega
      have htake := List.take_succ_eq_append_getElem
        (l := path.val.drop start.val) (i := i.val - start.val) hoffLt
      have hsucc : next.val - start.val = (i.val - start.val) + 1 := by omega
      rw [hsucc, htake, List.mem_append] at hb
      rcases hb with hmem | hsingle
      · exact hnoslash b hmem
      · have hbEq : b = (path.val.drop start.val)[i.val - start.val] :=
          List.mem_singleton.mp hsingle
        have helem : (path.val.drop start.val)[i.val - start.val] = path.val[i.val] := by
          rw [List.getElem_drop]
          congr 1
          omega
        rw [hbEq, helem]
        exact hneSlash
    refine ⟨.cont (segments, start, next), hbody, ?_⟩
    dsimp only
    refine ⟨by omega, hnextLe, hsegle, hnoslashNext, hnextVal, [], ?_, ?_, ?_, ?_⟩
    · simp [hpref]
    · simp
    · intro p hp; simp at hp
    · intro b hb; simp at hb

private theorem split_loop_runs (path : Slice Std.U8)
    (hcap : path.val.length + 1 < UScalarTy.Usize.size)
    (fuel : Nat) :
    ∀ (segments : alloc.vec.Vec name.Text) (start i : Std.Usize)
      (pref : List (List Std.U8)),
      start.val ≤ i.val →
      i.val ≤ path.val.length →
      path.val.length + 2 - i.val = fuel →
      segments.val.length ≤ start.val →
      (∀ b ∈ (path.val.drop start.val).take (i.val - start.val), b ≠ slashByte) →
      segments.val.map Slice.val = pref →
      ∃ steps answer, steps ≤ path.val.length + 2 - i.val ∧
        Runs (fun st => request.split_gateway_segments_loop.body path st.1 st.2.1 st.2.2)
          (segments, start, i) steps (.ok answer) ∧
        SplitTailSpec path start pref answer := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro segments start i pref hsle hile hfuel hsegle hnoslash hpref
    by_cases hlen : i.val = path.val.length
    · have hiLen : i = Slice.len path := uscalar_eq_of_val_eq hlen
      have hileU : i ≤ Slice.len path := hile
      have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by have := hcap; omega
      obtain ⟨next, hadd, hnextVal⟩ := add_one_ok i hnextSafe
      have hcapPush : segments.val.length + 1 < UScalarTy.Usize.size := by
        have := hcap; omega
      obtain ⟨b, out, hpush, hbIff, hbOut, hbFalse⟩ :=
        push_gateway_segment_exact path start i segments hsle hile hcapPush
      have hpartEq : PartOf path start i = path.val.drop start.val := by
        unfold PartOf
        rw [hlen]
        apply List.take_of_length_le
        rw [List.length_drop]
        omega
      have htakeAll : (path.val.drop start.val).take (i.val - start.val) =
          path.val.drop start.val := by
        apply List.take_of_length_le
        rw [List.length_drop]
        omega
      have hnoMem : slashByte ∉ path.val.drop start.val := by
        intro hmem
        exact hnoslash slashByte (by rwa [htakeAll]) rfl
      have hsplitDrop : (path.val.drop start.val).splitOn slashByte =
          [path.val.drop start.val] := List.splitOn_eq_singleton hnoMem
      have hbodyEq : request.split_gateway_segments_loop.body path segments start i =
          if b then .ok (.cont (out, next, next)) else .ok (.done none) := by
        unfold request.split_gateway_segments_loop.body
        dsimp only
        rw [ite_eq_left hileU]
        rw [ite_eq_left hiLen]
        simp only [hpush, bind_ok]
        cases b <;> simp [hadd]
      by_cases good : GoodPart (path.val.drop start.val)
      · have hb : b = true := hbIff.mpr (by rw [hpartEq]; exact good)
        have hstep : request.split_gateway_segments_loop.body path segments start i =
            .ok (.cont (out, next, next)) := by rw [hbodyEq]; simp [hb]
        have hover : ¬ next.val ≤ path.val.length := by omega
        have hdone := split_body_over path out next next hover
        have hrun : Runs (fun st =>
            request.split_gateway_segments_loop.body path st.1 st.2.1 st.2.2)
            (segments, start, i) 2 (.ok (some out)) := by
          apply Runs.cont (x' := (out, next, next)) hstep
          exact Runs.done hdone
        refine ⟨2, some out, by omega, hrun, ?_⟩
        unfold SplitTailSpec
        dsimp only
        rw [hsplitDrop]
        constructor
        · intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          exact good
        · obtain ⟨text, houtVal, htext⟩ := hbOut hb
          rw [houtVal]
          simp only [List.map_append, hpref, List.map_cons, List.map_nil]
          rw [htext, hpartEq]
      · have hb : b = false := by
          have hnot : ¬ GoodPart (PartOf path start i) := by
            intro h; apply good; rwa [hpartEq] at h
          cases b with
          | false => rfl
          | true => exact absurd (hbIff.mp rfl) hnot
        have hstep : request.split_gateway_segments_loop.body path segments start i =
            .ok (.done none) := by rw [hbodyEq]; simp [hb]
        refine ⟨1, none, by omega, Runs.done hstep, ?_⟩
        unfold SplitTailSpec
        dsimp only
        rw [hsplitDrop]
        intro hall
        exact good (hall (path.val.drop start.val) List.mem_cons_self)
    · have hilt : i.val < path.val.length := by omega
      obtain ⟨flow, hbody, hspec⟩ :=
        split_tail_step path segments start i pref hilt hsle hsegle hcap hnoslash hpref
      cases flow with
      | done value =>
        rcases hspec with ⟨hval, hnotGood⟩
        subst hval
        refine ⟨1, none, by omega, Runs.done hbody, ?_⟩
        unfold SplitTailSpec
        dsimp only
        exact hnotGood
      | cont next =>
        rcases next with ⟨ns, nstart, ni⟩
        dsimp only at hspec
        rcases hspec with ⟨hnstart, hniLe, hnseg, hnno, hniEq, consumed,
          hnsMap, hsplitEq, hgoodConsumed, _hnoSlashConsumed⟩
        have hfuelLe : path.val.length + 2 - ni.val < fuel := by
          rw [hniEq, ← hfuel]; omega
        obtain ⟨steps, answer, hbound, hrun, hspecAns⟩ :=
          ih (path.val.length + 2 - ni.val) hfuelLe ns nstart ni (pref ++ consumed)
            hnstart hniLe rfl hnseg hnno (by rw [hnsMap])
        refine ⟨steps + 1, answer, ?_, ?_, ?_⟩
        · rw [hniEq] at hbound
          omega
        · apply Runs.cont (x' := (ns, nstart, ni))
          · exact hbody
          · exact hrun
        · unfold SplitTailSpec at hspecAns ⊢
          dsimp only at hspecAns ⊢
          rw [hsplitEq]
          have hgoodAll := allGood_append_iff consumed
            ((path.val.drop nstart.val).splitOn slashByte)
          cases answer with
          | none =>
            dsimp only at hspecAns ⊢
            intro hall
            exact hspecAns (fun p hp => hall p (List.mem_append_right _ hp))
          | some v =>
            dsimp only at hspecAns ⊢
            constructor
            · exact hgoodAll.mpr ⟨hgoodConsumed, hspecAns.1⟩
            · rw [hspecAns.2, List.append_assoc]

theorem split_gateway_segments_total_and_exact (path : Slice Std.U8)
    (hcap : path.val.length + 1 < UScalarTy.Usize.size) :
    ∃ o, request.split_gateway_segments path = .ok o ∧ SplitSpec path o := by
  let segs0 : alloc.vec.Vec name.Text := alloc.vec.Vec.new name.Text
  let z : Std.Usize := ⟨0, by decide⟩
  have hzval : z.val = 0 := rfl
  obtain ⟨steps, answer, hbound, run, hspec⟩ :=
    split_loop_runs path hcap (path.val.length + 2) segs0 z z []
      (by omega) (by omega) (by simp [z]) (by simp [segs0]) (by simp [z]) (by simp [segs0])
  have hsteps : steps ≤ UScalarTy.Usize.size - z.val := by
    rw [hzval] at hbound ⊢
    have := path.bound
    have := hcap
    omega
  have hloop : request.split_gateway_segments_loop path segs0 z z = .ok answer :=
    run.iterate_eq hsteps
  refine ⟨answer, ?_, ?_⟩
  · unfold request.split_gateway_segments
    exact hloop
  · unfold SplitTailSpec at hspec
    simpa [SplitSpec, z] using hspec

theorem split_gateway_segments_eq_iff (path : Slice Std.U8)
    (hcap : path.val.length + 1 < UScalarTy.Usize.size)
    (o : Option (alloc.vec.Vec name.Text)) :
    request.split_gateway_segments path = .ok o ↔ SplitSpec path o := by
  obtain ⟨actual, hcall, hspec⟩ := split_gateway_segments_total_and_exact path hcap
  rw [hcall, Result.ok.injEq]
  constructor
  · intro same; subst o; exact hspec
  · intro other
    exact SplitSpec_unique path hspec other

end SplitPathExact

-- ---------------------------------------------------------------------------
-- Exact field/path matching against parsed segments.

namespace PathMatchExact

open SplitPathExact

def splitSegmentCost (segments : Slice name.Text) (start : Nat) : Nat :=
  ((segments.val.drop start).map fun t => t.val.length + 1).sum

def JoinSegments : List (List Std.U8) → List Std.U8
  | [] => []
  | x :: xs =>
      match xs with
      | [] => x
      | _ => x ++ slashByte :: JoinSegments xs

theorem join_append_single (pre : List (List Std.U8)) (seg : List Std.U8) :
    JoinSegments (pre ++ [seg]) =
      if pre = [] then seg else JoinSegments pre ++ slashByte :: seg := by
  match pre with
  | [] => simp [JoinSegments]
  | [a] => simp [JoinSegments]
  | a :: b :: bs =>
    have hne : (a :: b :: bs) ≠ [] := by simp
    have hneTail : (b :: bs) ≠ [] := by simp
    have ih := join_append_single (b :: bs) seg
    rw [ite_eq_right hne]
    change a ++ slashByte :: JoinSegments ((b :: bs) ++ [seg]) =
      (a ++ slashByte :: JoinSegments (b :: bs)) ++ slashByte :: seg
    rw [ih, ite_eq_right hneTail]
    simp only [List.append_assoc, List.cons_append]

theorem join_length_le_cost (pre : List (List Std.U8)) :
    (JoinSegments pre).length ≤ ((pre.map fun x => x.length + 1).sum) := by
  induction pre with
  | nil => simp [JoinSegments]
  | cons x xs ih =>
    cases xs with
    | nil => simp [JoinSegments]
    | cons y ys =>
      change (x ++ slashByte :: JoinSegments (y :: ys)).length ≤
        ((x :: y :: ys).map fun z => z.length + 1).sum
      rw [List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      have h := Nat.add_le_add_left ih (x.length + 1)
      omega

theorem join_ne_nil (pre : List (List Std.U8))
    (hne : ∀ p ∈ pre, p ≠ []) (hlist : pre ≠ []) : JoinSegments pre ≠ [] := by
  cases pre with
  | nil => exact absurd rfl hlist
  | cons a as =>
    cases as with
    | nil =>
      have ha := hne a List.mem_cons_self
      simpa [JoinSegments] using ha
    | cons b bs =>
      simp only [JoinSegments]
      intro h
      have := congrArg List.length h
      simp at this

theorem append_captured_segment_exact (captured : alloc.vec.Vec Std.U8) (seg : name.Text)
    (hcap : captured.val.length + seg.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, request.append_captured_segment captured seg = .ok out ∧
      out.val = if captured.val = [] then seg.val
        else captured.val ++ [slashByte] ++ seg.val := by
  have hbExact : alloc.vec.Vec.is_empty captured = .ok (decide (captured.val = [])) :=
    AuthzProof.Primitives.slice_is_empty_exact captured
  unfold request.append_captured_segment
  simp only [hbExact, bind_ok, AuthzProof.textAsBytes]
  by_cases hempty : captured.val = []
  · have hdec : decide (captured.val = []) = true := decide_eq_true hempty
    simp only [hdec, ite_true]
    have hfits : captured.val.length + seg.val.length < UScalarTy.Usize.size := by omega
    let out : alloc.vec.Vec Std.U8 :=
      ⟨captured.val ++ seg.val, by simpa using hfits⟩
    have hext := alloc.vec.Vec.extend_from_slice_of_identity
      (inst := core.clone.CloneU8) (v := captured) (out := out) (s := seg)
      (by intros; rfl) hfits rfl
    refine ⟨out, ?_, ?_⟩
    · simp only [hext]
    · simp [out, hempty]
  · have hdec : decide (captured.val = []) = false := decide_eq_false hempty
    simp only [hdec, Bool.false_eq_true, ite_false]
    have hpushFits : captured.val.length + 1 < UScalarTy.Usize.size := by omega
    let pushed : alloc.vec.Vec Std.U8 :=
      ⟨captured.val ++ [slashByte], by simpa using hpushFits⟩
    have hpush : captured.push slashByte = Result.ok pushed :=
      alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    simp only [hpush, bind_ok]
    have hfits : pushed.val.length + seg.val.length < UScalarTy.Usize.size := by
      simp [pushed]; omega
    let out : alloc.vec.Vec Std.U8 :=
      ⟨pushed.val ++ seg.val, by simpa using hfits⟩
    have hext := alloc.vec.Vec.extend_from_slice_of_identity
      (inst := core.clone.CloneU8) (v := pushed) (out := out) (s := seg)
      (by intros; rfl) hfits rfl
    refine ⟨out, ?_, ?_⟩
    · simp only [hext]
    · simp [out, pushed, hempty]

private theorem append_rest_loop_exact (segments : Slice name.Text)
    (is_capture : Bool) (hsegNe : ∀ t ∈ segments.val, t.val ≠ []) (fuel : Nat) :
    ∀ (captured : alloc.vec.Vec Std.U8) (k : Std.Usize) (pre : List (List Std.U8)),
      k.val ≤ segments.val.length →
      segments.val.length + 1 - k.val = fuel →
      captured.val = JoinSegments pre →
      (∀ p ∈ pre, p ≠ []) →
      captured.val.length + splitSegmentCost segments k.val < UScalarTy.Usize.size →
      ∃ answer, Runs (fun st => request.append_rest_segments_loop.body segments is_capture
          st.1 st.2) (captured, k) (segments.val.length + 1 - k.val) (.ok answer) ∧
        answer.val = if is_capture then
          JoinSegments (pre ++ (segments.val.drop k.val).map Slice.val)
        else captured.val := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro captured k pre hk hfuel hcapt hpreNe hcap
    by_cases hlt : k.val < segments.val.length
    · have hlt' : k < Slice.len segments := hlt
      have hidx := Slice.index_usize_of_lt segments k hlt
      have hnextSafe : k.val + 1 < UScalarTy.Usize.size := by
        have := segments.bound; omega
      obtain ⟨next, hadd, hnextVal⟩ := add_one_ok k hnextSafe
      let seg : name.Text := segments.val[k.val]
      have hsegDef : segments.val[k.val] = seg := rfl
      have hsegMem : seg ∈ segments.val := by
        dsimp [seg]
        exact List.mem_of_mem_drop (i := k.val)
          (by rw [List.drop_eq_getElem_cons (l := segments.val) (i := k.val) (h := hlt)];
              exact List.mem_cons_self)
      have hdrop : segments.val.drop k.val =
          seg :: segments.val.drop next.val := by
        have hd := List.drop_eq_getElem_cons (l := segments.val) (i := k.val) (h := hlt)
        rw [← hnextVal] at hd
        exact hd
      have hcost : splitSegmentCost segments k.val =
          (seg.val.length + 1) + splitSegmentCost segments next.val := by
        unfold splitSegmentCost
        rw [hdrop]
        simp only [List.map_cons, List.sum_cons]
      have hkNext : next.val ≤ segments.val.length := by omega
      have hnextEqLen : segments.val.length + 1 - next.val < fuel := by
        rw [← hfuel, hnextVal]; omega
      by_cases hcapTrue : is_capture = true
      · -- capturing case
        have hcapSeg : captured.val.length + seg.val.length + 1 < UScalarTy.Usize.size := by
          have := hcap; rw [hcost] at this; omega
        obtain ⟨captured1, happ, hval⟩ :=
          append_captured_segment_exact captured seg hcapSeg
        have hbody : request.append_rest_segments_loop.body segments is_capture captured k =
            .ok (.cont (captured1, next)) := by
          unfold request.append_rest_segments_loop.body
          dsimp only
          rw [ite_eq_left hlt']
          simp only [hidx, hcapTrue, ite_true, bind_ok, hadd]
          change (do
            let c ← request.append_captured_segment captured seg
            Result.ok (ControlFlow.cont (c, next))) =
              Result.ok (ControlFlow.cont (captured1, next))
          rw [happ]
          rfl
        have hcapt1 : captured1.val = JoinSegments (pre ++ [seg.val]) := by
          rw [hval]
          by_cases pe : pre = []
          · have hcapEmpty : captured.val = [] := by rw [hcapt, pe]; rfl
            simp [pe, JoinSegments, hcapEmpty]
          · have hjoinNe : JoinSegments pre ≠ [] := join_ne_nil pre hpreNe pe
            have hcaptNon : captured.val ≠ [] := by rw [hcapt]; exact hjoinNe
            simp only [hcaptNon, ite_false]
            rw [hcapt, join_append_single pre seg.val, ite_eq_right pe]
            simp only [List.append_assoc, List.singleton_append]
        have hlen : captured1.val.length =
            (if pre = [] then seg.val.length
             else captured.val.length + 1 + seg.val.length) := by
          rw [hval]
          by_cases pe : pre = []
          · have hcapEmpty : captured.val = [] := by rw [hcapt, pe]; rfl
            simp [pe, hcapEmpty]
          · have hjoinNe : JoinSegments pre ≠ [] := join_ne_nil pre hpreNe pe
            have hcaptNon : captured.val ≠ [] := by rw [hcapt]; exact hjoinNe
            rw [ite_eq_right pe]
            simp only [hcaptNon, ite_false, List.length_append, List.length_cons,
              List.length_nil]
        have hcapt1Non : ∀ p ∈ pre ++ [seg.val], p ≠ [] := by
          intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact hpreNe p h1
          · simp only [List.mem_singleton] at h2
            subst h2
            exact hsegNe seg hsegMem
        have hcap1 : captured1.val.length + splitSegmentCost segments next.val <
            UScalarTy.Usize.size := by
          have hcap' := hcap
          rw [hcost] at hcap'
          have hc := hlen
          have hseg := hcapSeg
          have hcapSeg' : captured.val.length + seg.val.length + 1 < UScalarTy.Usize.size := hcapSeg
          by_cases pe : pre = []
          · rw [ite_eq_left pe] at hc
            rw [hc]; omega
          · rw [ite_eq_right pe] at hc
            rw [hc]; omega
        obtain ⟨answer, hrun, hvalAns⟩ :=
          ih (segments.val.length + 1 - next.val) hnextEqLen captured1 next (pre ++ [seg.val])
            hkNext rfl hcapt1 hcapt1Non hcap1
        refine ⟨answer, ?_, ?_⟩
        · have hlenEq : segments.val.length + 1 - k.val =
              (segments.val.length + 1 - next.val) + 1 := by rw [hnextVal]; omega
          rw [hlenEq]
          exact Runs.cont hbody hrun
        · simp only [hcapTrue, ite_true] at hvalAns ⊢
          rw [hvalAns, hdrop]
          simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
      · have hcapFalse : is_capture = false := by
          cases is_capture with
          | false => rfl
          | true => exact absurd rfl hcapTrue
        have hbody : request.append_rest_segments_loop.body segments is_capture captured k =
            .ok (.cont (captured, next)) := by
          unfold request.append_rest_segments_loop.body
          dsimp only
          rw [ite_eq_left hlt']
          simp only [hidx, hcapFalse, Bool.false_eq_true, ite_false, bind_ok, hadd]
        have hcap1 : captured.val.length + splitSegmentCost segments next.val <
            UScalarTy.Usize.size := by
          have := hcap; rw [hcost] at this; omega
        obtain ⟨answer, hrun, hvalAns⟩ :=
          ih (segments.val.length + 1 - next.val) hnextEqLen captured next pre
            hkNext rfl hcapt hpreNe hcap1
        refine ⟨answer, ?_, ?_⟩
        · have hlenEq : segments.val.length + 1 - k.val =
              (segments.val.length + 1 - next.val) + 1 := by rw [hnextVal]; omega
          rw [hlenEq]
          exact Runs.cont hbody hrun
        · simp only [hcapFalse, Bool.false_eq_true, ite_false] at hvalAns ⊢
          exact hvalAns
    · have hkEq : k.val = segments.val.length := by omega
      have hnot : ¬ k < Slice.len segments := hlt
      have hbody : request.append_rest_segments_loop.body segments is_capture captured k =
          .ok (.done captured) := by
        unfold request.append_rest_segments_loop.body
        dsimp only
        rw [ite_eq_right hnot]
      have hfuelOne : segments.val.length + 1 - k.val = 1 := by omega
      have hdropNil : segments.val.drop k.val = [] := by
        rw [hkEq, List.drop_length]
      refine ⟨captured, ?_, ?_⟩
      · rw [hfuelOne]
        exact Runs.done hbody
      · cases is_capture with
        | false => simp
        | true => simp [hdropNil, hcapt]

theorem append_rest_segments_exact (segments : Slice name.Text)
    (start : Std.Usize) (is_capture : Bool) (captured : alloc.vec.Vec Std.U8)
    (pre : List (List Std.U8))
    (hstart : start.val ≤ segments.val.length)
    (hsegNe : ∀ t ∈ segments.val, t.val ≠ [])
    (hcapt : captured.val = JoinSegments pre)
    (hpreNe : ∀ p ∈ pre, p ≠ [])
    (hcap : captured.val.length + splitSegmentCost segments start.val <
      UScalarTy.Usize.size) :
    ∃ out, request.append_rest_segments segments start is_capture captured = .ok out ∧
      out.val = if is_capture then
        JoinSegments (pre ++ (segments.val.drop start.val).map Slice.val)
      else captured.val := by
  obtain ⟨out, run, hval⟩ := append_rest_loop_exact segments is_capture hsegNe
    (segments.val.length + 1 - start.val) captured start pre hstart rfl hcapt hpreNe hcap
  have hsteps : segments.val.length + 1 - start.val ≤ UScalarTy.Usize.size - start.val := by
    have := segments.bound; omega
  refine ⟨out, ?_, hval⟩
  unfold request.append_rest_segments
  unfold request.append_rest_segments_loop
  exact run.iterate_eq hsteps

def addedPairs (x : Option (name.Text × name.Text)) : List (name.Text × name.Text) :=
  match x with
  | none => []
  | some pair => [pair]

inductive SpecSplits : List request.GatewaySegment → List (List Std.U8) →
    List (List Std.U8) → List (List Std.U8) → Prop
  | nil (segs) : SpecSplits [] segs [] segs
  | literal (lit : name.Text) (s : List request.GatewaySegment)
      (seg : List Std.U8) (tail consumed rest : List (List Std.U8))
      (same : lit.val = seg) (more : SpecSplits s tail consumed rest) :
      SpecSplits (.Literal lit :: s) (seg :: tail) (seg :: consumed) rest
  | single (s : List request.GatewaySegment)
      (seg : List Std.U8) (tail consumed rest : List (List Std.U8))
      (more : SpecSplits s tail consumed rest) :
      SpecSplits (.Single :: s) (seg :: tail) (seg :: consumed) rest
  | rest (segs : List (List Std.U8)) (nonempty : segs ≠ []) :
      SpecSplits [.Rest] segs segs []

theorem specSplits_unique {spec : List request.GatewaySegment}
    {segs c1 r1 c2 r2 : List (List Std.U8)}
    (h1 : SpecSplits spec segs c1 r1) (h2 : SpecSplits spec segs c2 r2) :
    c1 = c2 ∧ r1 = r2 := by
  induction h1 generalizing c2 r2 with
  | nil segs =>
    cases h2
    exact ⟨rfl, rfl⟩
  | literal lit s seg tail consumed rest same more ih =>
    cases h2 with
    | literal _ _ _ _ _ _ same' more' =>
      obtain ⟨hc, hr⟩ := ih more'
      exact ⟨by rw [hc], hr⟩
  | single s seg tail consumed rest more ih =>
    cases h2 with
    | single _ _ _ _ _ more' =>
      obtain ⟨hc, hr⟩ := ih more'
      exact ⟨by rw [hc], hr⟩
  | rest segs nonempty =>
    cases h2 with
    | rest _ _ => exact ⟨rfl, rfl⟩

theorem specSplits_consumed_le {spec : List request.GatewaySegment}
    {segs consumed rest : List (List Std.U8)}
    (h : SpecSplits spec segs consumed rest) : consumed.length ≤ segs.length := by
  induction h with
  | nil _ => simp
  | literal _ _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons]; omega
  | single _ _ _ _ _ ih =>
    simp only [List.length_cons]; omega
  | rest segs _ => simp

def AddedFor (t : name.Text) (pre consumed : List (List Std.U8))
    (added : Option (name.Text × name.Text)) : Prop :=
  match added with
  | none => t.val = []
  | some pair =>
      pair.1 = t ∧ t.val ≠ [] ∧
        Utf8Valid (JoinSegments (pre ++ consumed)) ∧
        pair.2.val = JoinSegments (pre ++ consumed)

def SuffixSuccessRel (t : name.Text) (pre : List (List Std.U8))
    (specSuffix : List request.GatewaySegment) (remSegs : List (List Std.U8))
    (added : Option (name.Text × name.Text)) : Prop :=
  ∃ consumed rest, SpecSplits specSuffix remSegs consumed rest ∧
    AddedFor t pre consumed added

def FieldSuccess (field : request.GatewayField)
    (segs consumed rest : List (List Std.U8))
    (added : Option (name.Text × name.Text)) : Prop :=
  SpecSplits field.path.val segs consumed rest ∧
    AddedFor field.name [] consumed added

inductive FieldsMatch : List request.GatewayField → List (List Std.U8) →
    List (name.Text × name.Text) → Prop
  | nil : FieldsMatch [] [] []
  | cons {field : request.GatewayField} {restFields : List request.GatewayField}
      {segs consumed rest : List (List Std.U8)}
      {added : Option (name.Text × name.Text)}
      {tailPairs : List (name.Text × name.Text)}
      (step : FieldSuccess field segs consumed rest added)
      (more : FieldsMatch restFields rest tailPairs) :
      FieldsMatch (field :: restFields) segs (addedPairs added ++ tailPairs)

theorem addedFor_unique {t : name.Text} {pre consumed : List (List Std.U8)}
    {a b : Option (name.Text × name.Text)}
    (ha : AddedFor t pre consumed a) (hb : AddedFor t pre consumed b) : a = b := by
  unfold AddedFor at ha hb
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some pb =>
      rcases hb with ⟨_, hne, _, _⟩
      exact absurd ha hne
  | some pa =>
    cases b with
    | none =>
      rcases ha with ⟨_, hne, _, _⟩
      exact absurd hb hne
    | some pb =>
      rcases ha with ⟨hk1, _, _, hv1⟩
      rcases hb with ⟨hk2, _, _, hv2⟩
      have hp1 : pa.1 = pb.1 := hk1.trans hk2.symm
      have hp2 : pa.2 = pb.2 := slice_eq_of_val_eq (hv1.trans hv2.symm)
      cases pa with
      | mk k v =>
        cases pb with
        | mk k2 v2 =>
          dsimp only at hp1 hp2
          rw [hp1, hp2]

theorem fieldsMatch_unique {fields : List request.GatewayField}
    {segs : List (List Std.U8)} {p1 p2 : List (name.Text × name.Text)}
    (h1 : FieldsMatch fields segs p1) (h2 : FieldsMatch fields segs p2) : p1 = p2 := by
  induction h1 generalizing p2 with
  | nil => cases h2; rfl
  | @cons field restFields segs consumed rest added tailPairs step more ih =>
    cases h2 with
    | cons step2 more2 =>
      rcases step with ⟨sp1, add1⟩
      rcases step2 with ⟨sp2, add2⟩
      obtain ⟨hc, hr⟩ := specSplits_unique sp1 sp2
      subst hc
      subst hr
      have hadd : added = _ := addedFor_unique add1 add2
      subst hadd
      have htail := ih more2
      rw [htail]

noncomputable def MatchPossible (fields : Slice request.GatewayField)
    (path : Slice Std.U8) : Prop :=
  AllGood (path.val.splitOn slashByte) ∧
    ∃ pairs, FieldsMatch fields.val (path.val.splitOn slashByte) pairs

def PathMatchSpec (fields : Slice request.GatewayField) (path : Slice Std.U8)
    (o : Option (alloc.vec.Vec (name.Text × name.Text))) : Prop :=
  match o with
  | none => ¬ MatchPossible fields path
  | some v => MatchPossible fields path ∧
      ∃ pairs, FieldsMatch fields.val (path.val.splitOn slashByte) pairs ∧ v.val = pairs

theorem PathMatchSpec_unique (fields : Slice request.GatewayField)
    (path : Slice Std.U8)
    {o1 o2 : Option (alloc.vec.Vec (name.Text × name.Text))}
    (h1 : PathMatchSpec fields path o1) (h2 : PathMatchSpec fields path o2) :
    o1 = o2 := by
  unfold PathMatchSpec at h1 h2
  cases o1 with
  | none =>
    cases o2 with
    | none => rfl
    | some v2 =>
      rcases h2 with ⟨hp, _⟩
      exact absurd hp h1
  | some v1 =>
    cases o2 with
    | none =>
      rcases h1 with ⟨hp, _⟩
      exact absurd hp h2
    | some v2 =>
      rcases h1 with ⟨_, p1, hm1, hv1⟩
      rcases h2 with ⟨_, p2, hm2, hv2⟩
      have hp : p1 = p2 := fieldsMatch_unique hm1 hm2
      subst hp
      have hvec : v1.val = v2.val := hv1.trans hv2.symm
      rw [slice_eq_of_val_eq hvec]

def IsCapture (t : name.Text) : Bool := !(decide (t.val = []))

theorem isCapture_true_iff (t : name.Text) :
    IsCapture t = true ↔ t.val ≠ [] := by
  unfold IsCapture
  by_cases h : t.val = []
  · simp [h]
  · simp [h]

theorem isCapture_false_iff (t : name.Text) :
    IsCapture t = false ↔ t.val = [] := by
  unfold IsCapture
  by_cases h : t.val = []
  · simp [h]
  · simp [h]

theorem text_ne_ok (a b : name.Text) :
    core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText a b =
      .ok (decide (a.val ≠ b.val)) := by
  rw [AuthzProof.Primitives.trait_ne_exact]
  have hEq := AuthzProof.textEquality a b
  simp only [hEq]
  by_cases h : a.val = b.val
  · have heq : a = b := slice_eq_of_val_eq h
    have hdec : decide (a = b) = true := decide_eq_true heq
    have hdec2 : decide (a.val ≠ b.val) = false :=
      decide_eq_false (fun hh => hh h)
    simp only [hdec, hdec2]
    rfl
  · have hne : a ≠ b := fun hh => h (congrArg Slice.val hh)
    have hdec : decide (a = b) = false := decide_eq_false hne
    have hdec2 : decide (a.val ≠ b.val) = true := decide_eq_true h
    simp only [hdec, hdec2]
    rfl

theorem append_captured_join (captured : alloc.vec.Vec Std.U8) (seg : name.Text)
    (pre : List (List Std.U8))
    (hcapt : captured.val = JoinSegments pre)
    (hpreNe : ∀ p ∈ pre, p ≠ [])
    (hcap : captured.val.length + seg.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out, request.append_captured_segment captured seg = .ok out ∧
      out.val = JoinSegments (pre ++ [seg.val]) ∧
      out.val.length ≤ captured.val.length + seg.val.length + 1 := by
  obtain ⟨out, hcall, hval⟩ := append_captured_segment_exact captured seg hcap
  refine ⟨out, hcall, ?_, ?_⟩
  · rw [hval]
    by_cases pe : pre = []
    · have hcapEmpty : captured.val = [] := by rw [hcapt, pe]; rfl
      simp [pe, hcapEmpty, JoinSegments]
    · have hjoinNe : JoinSegments pre ≠ [] := join_ne_nil pre hpreNe pe
      have hcapNon : captured.val ≠ [] := by rw [hcapt]; exact hjoinNe
      simp only [hcapNon, ite_false]
      rw [hcapt, join_append_single pre seg.val, ite_eq_right pe]
      simp only [List.append_assoc, List.singleton_append]
  · rw [hval]
    by_cases pe : pre = []
    · have hcapEmpty : captured.val = [] := by rw [hcapt, pe]; rfl
      simp [hcapEmpty]
    · have hjoinNe : JoinSegments pre ≠ [] := join_ne_nil pre hpreNe pe
      have hcapNon : captured.val ≠ [] := by rw [hcapt]; exact hjoinNe
      simp only [hcapNon, ite_false, List.length_append, List.length_cons, List.length_nil]
      omega

theorem splitSegmentCost_step (segments : Slice name.Text) (k : Std.Usize)
    (hlt : k.val < segments.val.length) (next : Std.Usize) (hnext : next.val = k.val + 1) :
    splitSegmentCost segments k.val =
      (segments.val[k.val].val.length + 1) + splitSegmentCost segments next.val ∧
    segments.val.drop k.val = segments.val[k.val] :: segments.val.drop next.val := by
  have hdrop : segments.val.drop k.val =
      segments.val[k.val] :: segments.val.drop next.val := by
    have hd := List.drop_eq_getElem_cons (l := segments.val) (i := k.val) (h := hlt)
    rw [← hnext] at hd
    exact hd
  have hcost : splitSegmentCost segments k.val =
      (segments.val[k.val].val.length + 1) + splitSegmentCost segments next.val := by
    unfold splitSegmentCost
    rw [hdrop]
    simp only [List.map_cons, List.sum_cons]
  exact ⟨hcost, hdrop⟩

theorem specSplits_nil_left {segs c r : List (List Std.U8)}
    (h : SpecSplits [] segs c r) : c = [] ∧ r = segs := by
  cases h; exact ⟨rfl, rfl⟩

theorem specSplits_nonempty_spec {spec : List request.GatewaySegment}
    {segs c r : List (List Std.U8)}
    (h : SpecSplits spec segs c r) (hs : spec ≠ []) : segs ≠ [] := by
  cases h with
  | nil _ => exact absurd rfl hs
  | literal _ _ _ _ _ _ _ _ => simp
  | single _ _ _ _ _ => simp
  | rest segs nonempty => exact nonempty

theorem specSplits_rest_tail {tail : List request.GatewaySegment}
    {segs c r : List (List Std.U8)}
    (h : SpecSplits (.Rest :: tail) segs c r) : tail = [] ∧ segs ≠ [] ∧ c = segs ∧ r = [] := by
  cases h with
  | rest => exact ⟨rfl, by assumption, rfl, rfl⟩

theorem specSplits_literal_head {lit : name.Text} {s : List request.GatewaySegment}
    {segs c r : List (List Std.U8)}
    (h : SpecSplits (.Literal lit :: s) segs c r) :
    ∃ seg tail ct rt, segs = seg :: tail ∧ lit.val = seg ∧ c = seg :: ct ∧
      SpecSplits s tail ct rt ∧ r = rt := by
  cases h with
  | literal =>
    exact ⟨_, _, _, _, rfl, by assumption, rfl, by assumption, rfl⟩

theorem specSplits_single_head {s : List request.GatewaySegment}
    {segs c r : List (List Std.U8)}
    (h : SpecSplits (.Single :: s) segs c r) :
    ∃ seg tail ct rt, segs = seg :: tail ∧ c = seg :: ct ∧
      SpecSplits s tail ct rt ∧ r = rt := by
  cases h with
  | single =>
    exact ⟨_, _, _, _, rfl, rfl, by assumption, rfl⟩

theorem append_cons_assoc (pre consumed : List (List Std.U8)) (seg : List Std.U8) :
    (pre ++ [seg]) ++ consumed = pre ++ (seg :: consumed) := by
  simp [List.append_assoc]

theorem join_append_cons (pre consumed : List (List Std.U8)) (seg : List Std.U8) :
    JoinSegments ((pre ++ [seg]) ++ consumed) = JoinSegments (pre ++ (seg :: consumed)) := by
  rw [append_cons_assoc]

theorem drop_map_cons (segments : Slice name.Text) (cursor next : Std.Usize)
    (hnext : next.val = cursor.val + 1) (hlt : cursor.val < segments.val.length) :
    (segments.val.drop cursor.val).map Slice.val =
      segments.val[cursor.val].val :: (segments.val.drop next.val).map Slice.val := by
  have hdrop := (splitSegmentCost_step segments cursor hlt next hnext).2
  rw [hdrop]
  simp

theorem cursor_add_consumed_eq (cursor : Std.Usize) (segments : Slice name.Text)
    (remSegs : List (List Std.U8))
    (hcurLe : cursor.val ≤ segments.val.length)
    (hrem : remSegs = (segments.val.drop cursor.val).map Slice.val) :
    cursor.val + remSegs.length = segments.val.length := by
  rw [hrem, List.length_map, List.length_drop]
  omega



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
      (res.1 = true ↔ ∃ a, AddedFor t effPre [] a) ∧
      (∀ a, AddedFor t effPre [] a →
        res.1 = true ∧ res.2.1 = cursor ∧ res.2.2.val = out.val ++ addedPairs a) := by
  have hcapt0 : JoinSegments (effPre ++ []) = captured.val := by rw [List.append_nil, hcapt]
  cases isCap with
  | false =>
    have hname : t.val = [] := by
      have := isCapture_false_iff t
      rw [hcapBool] at this
      exact this.mp rfl
    have hcode : finishCode t captured out false cursor = .ok (true, cursor, out) := by
      simp [finishCode]
    refine ⟨(true, cursor, out), hcode, ?_, ?_⟩
    · constructor
      · intro _
        refine ⟨none, ?_⟩
        simp [AddedFor, hname]
      · rintro ⟨a, ha⟩
        rfl
    · intro a ha
      have han : a = none := by
        cases a with
        | none => rfl
        | some pair =>
          simp [AddedFor] at ha
          exact absurd hname ha.2.1
      subst han
      simp [addedPairs]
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
      refine ⟨(true, cursor, out1), hcode, ?_, ?_⟩
      · constructor
        · intro _
          refine ⟨some (t, captured), ?_⟩
          exact ⟨rfl, hname, hvalidJoin, hcapt0.symm⟩
        · intro _
          rfl
      · intro a ha
        have haSome : a = some (t, captured) := by
          have hwit : AddedFor t effPre [] (some (t, captured)) :=
            ⟨rfl, hname, hvalidJoin, hcapt0.symm⟩
          exact addedFor_unique ha hwit
        subst haSome
        exact ⟨rfl, rfl, rfl⟩
    · have hcode : finishCode t captured out true cursor = .ok (false, cursor, out) := by
        unfold finishCode
        simp only [ite_true, hparse, bind_ok]
      refine ⟨(false, cursor, out), hcode, ?_, ?_⟩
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
      · intro a ha
        cases a with
        | none =>
          simp [AddedFor] at ha
          exact absurd ha hname
        | some pair =>
          simp only [AddedFor] at ha
          rcases ha with ⟨_, _, hvalid, _⟩
          rw [hcapt0] at hvalid
          exact absurd hvalid hinvalid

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

theorem addedFor_cons_true (t : name.Text) (pre consumed : List (List Std.U8))
    (seg : List Std.U8) (a : Option (name.Text × name.Text))
    (_hcap : IsCapture t = true) :
    AddedFor t pre (seg :: consumed) a ↔ AddedFor t (pre ++ [seg]) consumed a := by
  cases a with
  | none => simp [AddedFor]
  | some pair =>
    simp only [AddedFor]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simpa [join_append_cons] using h3,
        by simpa [join_append_cons] using h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simpa [join_append_cons] using h3,
        by simpa [join_append_cons] using h4⟩

theorem addedFor_cons_false (t : name.Text) (pre consumed : List (List Std.U8))
    (seg : List Std.U8) (a : Option (name.Text × name.Text))
    (hcap : IsCapture t = false) :
    AddedFor t pre (seg :: consumed) a ↔ AddedFor t pre consumed a := by
  have hname : t.val = [] := (isCapture_false_iff t).mp hcap
  cases a with
  | none => simp [AddedFor, hname]
  | some pair => simp [AddedFor, hname]

theorem specSplits_literal_iff (lit : name.Text) (s : List request.GatewaySegment)
    (seg : List Std.U8) (tail ct r : List (List Std.U8)) :
    SpecSplits (.Literal lit :: s) (seg :: tail) (seg :: ct) r ↔
      lit.val = seg ∧ SpecSplits s tail ct r := by
  constructor
  · intro h
    rcases specSplits_literal_head h with ⟨seg', tail', ct', rt, heq, hsame, hc, hmore, hr⟩
    injection heq with hseg htail
    subst hseg
    subst htail
    injection hc with _hhead hct
    have hmoreC : SpecSplits s tail ct rt := by
      have := hmore
      rwa [← hct] at this
    refine ⟨hsame, ?_⟩
    rw [hr]
    exact hmoreC
  · rintro ⟨hsame, hmore⟩
    exact .literal lit s seg tail ct r hsame hmore

theorem specSplits_single_iff (s : List request.GatewaySegment)
    (seg : List Std.U8) (tail ct r : List (List Std.U8)) :
    SpecSplits (.Single :: s) (seg :: tail) (seg :: ct) r ↔
      SpecSplits s tail ct r := by
  constructor
  · intro h
    rcases specSplits_single_head h with ⟨seg', tail', ct', rt, heq, hc, hmore, hr⟩
    injection heq with hseg htail
    subst hseg
    subst htail
    injection hc with _hhead hct
    have hmoreC : SpecSplits s tail ct rt := by
      have := hmore
      rwa [← hct] at this
    rw [hr]
    exact hmoreC
  · intro hmore
    exact .single s seg tail ct r hmore


private theorem addedFor_rem_iff (t : name.Text) (pre rem : List (List Std.U8))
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

private theorem literal_success_cons_iff (t : name.Text) (pre pre1 : List (List Std.U8))
    (seg : List Std.U8) (suffixSpec : List request.GatewaySegment)
    (remTail : List (List Std.U8)) (isCap : Bool) (lit : name.Text)
    (hsame : lit.val = seg) (hcapBool : isCap = IsCapture t)
    (hpre1 : pre1 = (if isCap then pre ++ [seg] else pre)) :
    (∃ a, SuffixSuccessRel t pre1 suffixSpec remTail a) ↔
      (∃ a, SuffixSuccessRel t pre (.Literal lit :: suffixSpec) (seg :: remTail) a) := by
  have hbridge : ∀ (c : List (List Std.U8)) (a : Option (name.Text × name.Text)),
      AddedFor t pre (seg :: c) a ↔ AddedFor t pre1 c a := by
    intro c a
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
  constructor
  · rintro ⟨a, c, r, hsp, hadd⟩
    refine ⟨a, seg :: c, r, ?_, ?_⟩
    · exact .literal lit suffixSpec seg remTail c r hsame hsp
    · exact (hbridge c a).mpr hadd
  · rintro ⟨a, cFull, r, hsp, hadd⟩
    rcases specSplits_literal_head hsp with ⟨seg', tail', ct, rt, hsegs, hsame2, hc, hmore, hr⟩
    injection hsegs with h1 h2
    subst h1
    subst h2
    rw [hc] at hadd
    have haddPre1 := (hbridge ct a).mp hadd
    refine ⟨a, ct, rt, ?_, ?_⟩
    · exact hmore
    · exact haddPre1

private theorem single_success_cons_iff (t : name.Text) (pre pre1 : List (List Std.U8))
    (seg : List Std.U8) (suffixSpec : List request.GatewaySegment)
    (remTail : List (List Std.U8)) (isCap : Bool)
    (hcapBool : isCap = IsCapture t)
    (hpre1 : pre1 = (if isCap then pre ++ [seg] else pre)) :
    (∃ a, SuffixSuccessRel t pre1 suffixSpec remTail a) ↔
      (∃ a, SuffixSuccessRel t pre (.Single :: suffixSpec) (seg :: remTail) a) := by
  have hbridge : ∀ (c : List (List Std.U8)) (a : Option (name.Text × name.Text)),
      AddedFor t pre (seg :: c) a ↔ AddedFor t pre1 c a := by
    intro c a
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
    have haddPre1 := (hbridge ct a).mp hadd
    refine ⟨a, ct, rt, ?_, ?_⟩
    · exact hmore
    · exact haddPre1

private theorem addedBridge (t : name.Text) (pre pre1 : List (List Std.U8))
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

private theorem literal_cons_premises (t : name.Text) (pre pre1 : List (List Std.U8))
    (seg : List Std.U8) (suffixSpec : List request.GatewaySegment)
    (remTail : List (List Std.U8)) (isCap : Bool) (lit : name.Text)
    (hcapBool : isCap = IsCapture t)
    (hpre1 : pre1 = (if isCap then pre ++ [seg] else pre))
    (c r : List (List Std.U8)) (a : Option (name.Text × name.Text))
    (hsp : SpecSplits (.Literal lit :: suffixSpec) (seg :: remTail) c r)
    (hadd : AddedFor t pre c a) :
    ∃ ct rt, c = seg :: ct ∧ r = rt ∧ SpecSplits suffixSpec remTail ct rt ∧
      AddedFor t pre1 ct a := by
  rcases specSplits_literal_head hsp with ⟨seg', tail', ct, rt, hsegs, _hsame, hc, hmore, hr⟩
  injection hsegs with h1 h2
  subst h1
  subst h2
  rw [hc] at hadd
  refine ⟨ct, rt, ?_, hr, hmore, (addedBridge t pre pre1 seg isCap hcapBool hpre1 ct a).mp hadd⟩
  exact hc

private theorem single_cons_premises (t : name.Text) (pre pre1 : List (List Std.U8))
    (seg : List Std.U8) (suffixSpec : List request.GatewaySegment)
    (remTail : List (List Std.U8)) (isCap : Bool)
    (hcapBool : isCap = IsCapture t)
    (hpre1 : pre1 = (if isCap then pre ++ [seg] else pre))
    (c r : List (List Std.U8)) (a : Option (name.Text × name.Text))
    (hsp : SpecSplits (.Single :: suffixSpec) (seg :: remTail) c r)
    (hadd : AddedFor t pre c a) :
    ∃ ct rt, c = seg :: ct ∧ r = rt ∧ SpecSplits suffixSpec remTail ct rt ∧
      AddedFor t pre1 ct a := by
  rcases specSplits_single_head hsp with ⟨seg', tail', ct, rt, hsegs, hc, hmore, hr⟩
  injection hsegs with h1 h2
  subst h1
  subst h2
  rw [hc] at hadd
  refine ⟨ct, rt, ?_, hr, hmore, (addedBridge t pre pre1 seg isCap hcapBool hpre1 ct a).mp hadd⟩
  exact hc

end PathMatchExact

end AuthzProof.GatewayRouteExact
