module
public import AuthzProof.GatewaySchemaComplete

/-! Exact semantic parse-path relation and supporting exactness for gateway parsing. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
open AuthzProof.GatewaySchemaTotal
open AuthzProof.GatewaySchemaComplete
namespace AuthzProof.GatewaySchemaParseExact

namespace PathExact

private theorem slice_eq_of_val_eq {α : Type} {a b : Slice α}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [Slice.mk.injEq]
  exact h

private theorem uscalar_eq_of_val_eq {t : UScalarTy} {a b : UScalar t}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [UScalar.mk.injEq]
  exact h

private theorem slice_val_inj {α : Type} {a b : Slice α}
    (h : a.val = b.val) : a = b := slice_eq_of_val_eq h

private theorem segmentSpec_unique (raw : Slice Std.U8) (finish : Std.Usize)
    (p : List Std.U8) (o1 o2 : Option request.GatewaySegment)
    (h1 : ParseGatewayFull.ParseSegmentSpec raw finish p o1)
    (h2 : ParseGatewayFull.ParseSegmentSpec raw finish p o2) : o1 = o2 := by
  unfold ParseGatewayFull.ParseSegmentSpec at h1 h2
  by_cases hempty : p = []
  · simp only [hempty, ite_true] at h1 h2
    rw [h1, h2]
  · rw [ite_eq_right hempty] at h1 h2
    by_cases hrest : p.map UScalar.val = [42, 42]
    · rw [ite_eq_left hrest] at h1 h2
      rw [h1, h2]
    · rw [ite_eq_right hrest] at h1 h2
      by_cases hsingle : p.map UScalar.val = [42]
      · rw [ite_eq_left hsingle] at h1 h2
        rw [h1, h2]
      · rw [ite_eq_right hsingle] at h1 h2
        by_cases hlit : p.map UScalar.val = [45] ∨ Segment p
        · rw [ite_eq_left hlit] at h1 h2
          rcases h1 with ⟨hv1, t1, ho1, ht1⟩ | ⟨hnv1, ho1⟩
          · rcases h2 with ⟨hv2, t2, ho2, ht2⟩ | ⟨hnv2, ho2⟩
            · rw [ho1, ho2]
              congr 2
              exact slice_val_inj (ht1.trans ht2.symm)
            · exact absurd hv1 hnv2
          · rcases h2 with ⟨hv2, t2, ho2, ht2⟩ | ⟨hnv2, ho2⟩
            · exact absurd hv2 hnv1
            · rw [ho1, ho2]
        · rw [ite_eq_right hlit] at h1 h2
          rw [h1, h2]

noncomputable def segmentExpected (raw : Slice Std.U8) (start finish : Std.Usize) :
    Option request.GatewaySegment := by
  classical
  exact if h : ∃ o, ParseGatewayFull.ParseSegmentSpec raw finish
      ((raw.val.drop start.val).take (finish.val - start.val)) o then
    Classical.choose h
  else none

private theorem segmentExpected_eq (raw : Slice Std.U8) (start finish : Std.Usize)
    (hstart : start.val ≤ finish.val) (hfinish : finish.val ≤ raw.val.length) :
    request.parse_gateway_segment raw start finish = .ok (segmentExpected raw start finish) := by
  obtain ⟨o, hparse, hspec⟩ :=
    ParseGatewayFull.parse_gateway_segment_total_and_exact raw start finish hstart hfinish
  have hex : ∃ o, ParseGatewayFull.ParseSegmentSpec raw finish
      ((raw.val.drop start.val).take (finish.val - start.val)) o := ⟨o, hspec⟩
  have hchoose : ParseGatewayFull.ParseSegmentSpec raw finish
      ((raw.val.drop start.val).take (finish.val - start.val))
      (Classical.choose hex) := Classical.choose_spec hex
  have heq : segmentExpected raw start finish = o := by
    unfold segmentExpected
    rw [dite_eq_left hex]
    exact segmentSpec_unique raw finish _ _ _ hchoose hspec
  rw [hparse, heq]

def consOpt (s : request.GatewaySegment) :
    Option (List request.GatewaySegment) → Option (List request.GatewaySegment)
  | none => none
  | some rest => some (s :: rest)

noncomputable def nextUsize (raw : Slice Std.U8) (i : Std.Usize)
    (h : i.val < raw.val.length) : Std.Usize :=
  ⟨i.val + 1, by have := raw.bound; omega⟩

noncomputable def ExpectedPath (raw : Slice Std.U8) (start i : Std.Usize) :
    Nat → Option (List request.GatewaySegment)
  | 0 => none
  | fuel + 1 =>
      if hgt : i.val > raw.val.length then some []
      else if heq : i.val = raw.val.length then
        match segmentExpected raw start i with
        | none => none
        | some s => some [s]
      else
        have hlt : i.val < raw.val.length := by omega
        let next := nextUsize raw i hlt
        if raw.val[i.val].val = 47 then
          match segmentExpected raw start i, ExpectedPath raw next next fuel with
          | none, _ => none
          | some _, none => none
          | some s, some rest => some (s :: rest)
        else ExpectedPath raw start next fuel


private theorem expected_gt (raw : Slice Std.U8) (start i : Std.Usize) (fuel : Nat)
    (hgt : i.val > raw.val.length) :
    ExpectedPath raw start i (fuel + 1) = some [] := by
  simp [ExpectedPath, hgt]

private theorem expected_end (raw : Slice Std.U8) (start i : Std.Usize) (fuel : Nat)
    (heq : i.val = raw.val.length) :
    ExpectedPath raw start i (fuel + 1) =
      (match segmentExpected raw start i with
       | none => none
       | some s => some [s]) := by
  simp [ExpectedPath, heq]

private theorem expected_slash (raw : Slice Std.U8) (start i : Std.Usize) (fuel : Nat)
    (hilt : i.val < raw.val.length) (hslash : raw.val[i.val].val = 47) :
    ExpectedPath raw start i (fuel + 1) =
      (match segmentExpected raw start i,
             ExpectedPath raw (nextUsize raw i hilt) (nextUsize raw i hilt) fuel with
       | none, _ => none
       | some _, none => none
       | some s, some rest => some (s :: rest)) := by
  have hnotgt : ¬ i.val > raw.val.length := by omega
  have hne : ¬ i.val = raw.val.length := by omega
  simp [ExpectedPath, hnotgt, hne, hslash, nextUsize]

private theorem expected_nonslash (raw : Slice Std.U8) (start i : Std.Usize) (fuel : Nat)
    (hilt : i.val < raw.val.length) (hnotslash : raw.val[i.val].val ≠ 47) :
    ExpectedPath raw start i (fuel + 1) =
      ExpectedPath raw start (nextUsize raw i hilt) fuel := by
  have hnotgt : ¬ i.val > raw.val.length := by omega
  have hne : ¬ i.val = raw.val.length := by omega
  simp [ExpectedPath, hnotgt, hne, hnotslash, nextUsize]

private theorem path_loop_runs (raw : Slice Std.U8)
    (hfits : raw.val.length + 1 < UScalarTy.Usize.size)
    (remaining : Nat) :
    ∀ (out : alloc.vec.Vec request.GatewaySegment) (start i : Std.Usize),
      start.val ≤ i.val →
      i.val ≤ raw.val.length + 1 →
      out.val.length ≤ start.val →
      raw.val.length + 2 - i.val = remaining →
      match ExpectedPath raw start i (raw.val.length + 2 - i.val) with
      | none =>
          ∃ steps, steps ≤ raw.val.length + 2 - i.val ∧
            Runs (fun st => request.parse_gateway_path_loop.body raw st.1 st.2.1 st.2.2)
              (out, start, i) steps (.ok none)
      | some suffix =>
          ∃ out' steps, steps ≤ raw.val.length + 2 - i.val ∧
            Runs (fun st => request.parse_gateway_path_loop.body raw st.1 st.2.1 st.2.2)
              (out, start, i) steps (.ok (some out')) ∧
            out'.val = out.val ++ suffix := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro out start i hstart hi1 hcap hrem
    by_cases hile : i.val ≤ raw.val.length
    · have hileU : i ≤ Slice.len raw := hile
      have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by omega
      by_cases hlen : i.val = raw.val.length
      · have hlenU : i = Slice.len raw := uscalar_eq_of_val_eq hlen
        have hseg := segmentExpected_eq raw start i hstart hile
        have hf : raw.val.length + 2 - i.val =
            (raw.val.length + 1 - i.val) + 1 := by omega
        cases hsegVal : segmentExpected raw start i with
        | none =>
          have hExp : ExpectedPath raw start i (raw.val.length + 2 - i.val) = none := by
            rw [hf, expected_end raw start i (raw.val.length + 1 - i.val) hlen]
            simp only [hsegVal]
          rw [hExp]
          refine ⟨1, by omega, ?_⟩
          apply Runs.done
          unfold request.parse_gateway_path_loop.body
          dsimp only
          rw [ite_eq_left hileU]
          rw [ite_eq_left hlenU]
          simp only [hseg, hsegVal, bind_ok]
        | some seg =>
          have hpushSafe : out.val.length + 1 < UScalarTy.Usize.size := by omega
          let pushed : alloc.vec.Vec request.GatewaySegment :=
            ⟨out.val ++ [seg], by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega⟩
          have hpush : out.push seg = Result.ok pushed :=
            alloc.vec.Vec.push_eq_ok_iff.mpr rfl
          let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
          have hnextVal : next.val = i.val + 1 := rfl
          have haddAny : ∀ (one : Std.Usize), one.val = 1 → i + one = Result.ok next := by
            intro one hone
            have hsum : i.val + one.val < UScalarTy.Usize.size := by rw [hone]; omega
            rw [UScalar.add_of_lt i one hsum]
            apply congrArg Result.ok
            apply uscalar_eq_of_val_eq
            change i.val + one.val = next.val
            rw [hone, hnextVal]
          have hnextLe : next.val ≤ raw.val.length + 1 := by dsimp [next]; omega
          have hcapNext : pushed.val.length ≤ next.val := by
            simp only [pushed, next, List.length_append, List.length_cons, List.length_nil]
            omega
          have hrem' : raw.val.length + 2 - next.val < remaining := by
            rw [← hrem]; dsimp [next]; omega
          have hExpectedNext : ExpectedPath raw next next (raw.val.length + 2 - next.val) =
              some [] := by
            have hgtNext : next.val > raw.val.length := by dsimp [next]; omega
            have hfuel : raw.val.length + 2 - next.val = 1 := by dsimp [next]; omega
            rw [hfuel]
            exact expected_gt raw next next 0 hgtNext
          have hExpEq : ExpectedPath raw start i (raw.val.length + 2 - i.val) = some [seg] := by
            rw [hf, expected_end raw start i (raw.val.length + 1 - i.val) hlen]
            simp only [hsegVal]
          have hstepEq : request.parse_gateway_path_loop.body raw out start i =
              Result.ok (.cont (pushed, next, next)) := by
            unfold request.parse_gateway_path_loop.body
            dsimp only
            rw [ite_eq_left hileU]
            rw [ite_eq_left hlenU]
            simp [hseg, hsegVal, hpush, haddAny]
          have hrec := ih (raw.val.length + 2 - next.val) hrem' pushed next next
            (by omega : next.val ≤ next.val) hnextLe hcapNext rfl
          rw [hExpectedNext] at hrec
          obtain ⟨out', steps, hbound, run, hout'⟩ := hrec
          rw [hExpEq]
          refine ⟨out', steps + 1, by omega, ?_, ?_⟩
          · apply Runs.cont (x' := (pushed, next, next))
            · exact hstepEq
            · exact run
          · rw [hout']
            simp only [pushed, List.append_nil]
      · have hilt : i.val < raw.val.length := by omega
        have hneqU : ¬ i = Slice.len raw := by
          intro h; exact hlen (congrArg UScalar.val h)
        let x : Std.U8 := raw.val[i.val]
        have hidx : Slice.index_usize raw i = .ok x := by
          have h := Slice.index_usize_of_lt raw i hilt
          rw [h]
        have hiltU : i < Slice.len raw := hilt
        have hseg := segmentExpected_eq raw start i hstart hile
        let next := nextUsize raw i hilt
        have hnextVal : next.val = i.val + 1 := rfl
        have haddAny : ∀ (one : Std.Usize), one.val = 1 → i + one = Result.ok next := by
          intro one hone
          have hsum : i.val + one.val < UScalarTy.Usize.size := by rw [hone]; omega
          rw [UScalar.add_of_lt i one hsum]
          apply congrArg Result.ok
          apply uscalar_eq_of_val_eq
          change i.val + one.val = next.val
          rw [hone, hnextVal]
        have hnextLe : next.val ≤ raw.val.length + 1 := by
          dsimp [next, nextUsize]; omega
        have hExpNextEq : raw.val.length + 2 - next.val = raw.val.length + 1 - i.val := by
          dsimp [next, nextUsize]; omega
        have hf : raw.val.length + 2 - i.val =
            (raw.val.length + 1 - i.val) + 1 := by omega
        by_cases hslash : x.val = 47
        · cases hsegVal : segmentExpected raw start i with
          | none =>
            have hExpCur' : ExpectedPath raw start i (raw.val.length + 2 - i.val) = none := by
              rw [hf, expected_slash raw start i (raw.val.length + 1 - i.val) hilt hslash]
              simp only [hsegVal]
            rw [hExpCur']
            refine ⟨1, by omega, ?_⟩
            apply Runs.done
            unfold request.parse_gateway_path_loop.body
            dsimp only
            rw [ite_eq_left hileU]
            rw [ite_eq_right hneqU]
            simp only [hidx, bind_ok, AuthzProof.Primitives.uscalar_eq_iff, hslash, ite_true]
            simp only [hseg, bind_ok]
            simp only [hsegVal]
          | some seg =>
            have hpushSafe : out.val.length + 1 < UScalarTy.Usize.size := by omega
            let pushed : alloc.vec.Vec request.GatewaySegment :=
              ⟨out.val ++ [seg], by
                simp only [List.length_append, List.length_cons, List.length_nil]
                omega⟩
            have hpush : out.push seg = Result.ok pushed :=
              alloc.vec.Vec.push_eq_ok_iff.mpr rfl
            have hcapNext : pushed.val.length ≤ next.val := by
              simp only [pushed, next, nextUsize, List.length_append, List.length_cons,
                List.length_nil]
              omega
            have hrem' : raw.val.length + 2 - next.val < remaining := by
              rw [← hrem]; dsimp [next, nextUsize]; omega
            have hExpCurEq : ExpectedPath raw start i (raw.val.length + 2 - i.val) =
                (match ExpectedPath raw next next (raw.val.length + 2 - next.val) with
                 | none => none
                 | some rest => some (seg :: rest)) := by
              rw [hf, expected_slash raw start i (raw.val.length + 1 - i.val) hilt hslash]
              simp only [hsegVal, next, hExpNextEq]
              cases ExpectedPath raw (nextUsize raw i hilt) (nextUsize raw i hilt)
                  (raw.val.length + 1 - i.val) <;> rfl
            have hstepEq : request.parse_gateway_path_loop.body raw out start i =
                Result.ok (.cont (pushed, next, next)) := by
              unfold request.parse_gateway_path_loop.body
              dsimp only
              rw [ite_eq_left hileU]
              rw [ite_eq_right hneqU]
              simp only [hidx, bind_ok, AuthzProof.Primitives.uscalar_eq_iff, hslash, ite_true]
              simp only [hseg, bind_ok]
              simp only [hsegVal]
              simp only [hpush, bind_ok, haddAny, bind_ok]
            have hrec := ih (raw.val.length + 2 - next.val) hrem' pushed next next
              (by omega : next.val ≤ next.val) hnextLe hcapNext rfl
            cases hNextVal : ExpectedPath raw next next (raw.val.length + 2 - next.val) with
            | none =>
              have hExpNone : ExpectedPath raw start i (raw.val.length + 2 - i.val) = none := by
                rw [hExpCurEq, hNextVal]
              rw [hExpNone]
              rw [hNextVal] at hrec
              obtain ⟨steps, hbound, run⟩ := hrec
              refine ⟨steps + 1, by omega, ?_⟩
              apply Runs.cont (x' := (pushed, next, next))
              · exact hstepEq
              · exact run
            | some rest =>
              have hExpSome : ExpectedPath raw start i (raw.val.length + 2 - i.val) =
                  some (seg :: rest) := by
                rw [hExpCurEq, hNextVal]
              rw [hExpSome]
              rw [hNextVal] at hrec
              obtain ⟨out', steps, hbound, run, hout'⟩ := hrec
              refine ⟨out', steps + 1, by omega, ?_, ?_⟩
              · apply Runs.cont (x' := (pushed, next, next))
                · exact hstepEq
                · exact run
              · rw [hout']
                simp only [pushed, List.append_assoc, List.cons_append, List.nil_append]
        · have hnotslash : x.val ≠ 47 := hslash
          have hExpCurEq : ExpectedPath raw start i (raw.val.length + 2 - i.val) =
              ExpectedPath raw start next (raw.val.length + 2 - next.val) := by
            rw [hf, expected_nonslash raw start i (raw.val.length + 1 - i.val) hilt hnotslash,
              hExpNextEq]
          have hrem' : raw.val.length + 2 - next.val < remaining := by
            rw [← hrem]; dsimp [next, nextUsize]; omega
          have hstart' : start.val ≤ next.val := by dsimp [next, nextUsize]; omega
          have hstepEq : request.parse_gateway_path_loop.body raw out start i =
              Result.ok (.cont (out, start, next)) := by
            unfold request.parse_gateway_path_loop.body
            dsimp only
            rw [ite_eq_left hileU]
            rw [ite_eq_right hneqU]
            simp only [hidx, bind_ok, AuthzProof.Primitives.uscalar_eq_iff, hnotslash, ite_false]
            simp only [haddAny, bind_ok]
          have hrec := ih (raw.val.length + 2 - next.val) hrem' out start next
            hstart' hnextLe hcap rfl
          cases hNextVal : ExpectedPath raw start next (raw.val.length + 2 - next.val) with
          | none =>
            rw [hExpCurEq, hNextVal]
            rw [hNextVal] at hrec
            obtain ⟨steps, hbound, run⟩ := hrec
            refine ⟨steps + 1, by omega, ?_⟩
            apply Runs.cont (x' := (out, start, next))
            · exact hstepEq
            · exact run
          | some suffix =>
            rw [hExpCurEq, hNextVal]
            rw [hNextVal] at hrec
            obtain ⟨out', steps, hbound, run, hout'⟩ := hrec
            refine ⟨out', steps + 1, by omega, ?_, ?_⟩
            · apply Runs.cont (x' := (out, start, next))
              · exact hstepEq
              · exact run
            · exact hout'
    · have hiEq : i.val = raw.val.length + 1 := by omega
      have hgt : i.val > raw.val.length := by omega
      have hExp : ExpectedPath raw start i (raw.val.length + 2 - i.val) = some [] := by
        have hfuel : raw.val.length + 2 - i.val = 1 := by omega
        rw [hfuel]
        exact expected_gt raw start i 0 hgt
      rw [hExp]
      refine ⟨out, 1, by omega, ?_, by simp⟩
      apply Runs.done
      unfold request.parse_gateway_path_loop.body
      dsimp only
      have hnotleU : ¬ i ≤ Slice.len raw := by
        intro h; exact hile h
      rw [ite_eq_right hnotleU]

private theorem segmentExpected_of_empty_part (raw : Slice Std.U8)
    (start finish : Std.Usize) (hstart : start.val ≤ finish.val)
    (hfinish : finish.val ≤ raw.val.length)
    (hempty : (raw.val.drop start.val).take (finish.val - start.val) = []) :
    segmentExpected raw start finish = none := by
  obtain ⟨o, hparse, hspec⟩ :=
    ParseGatewayFull.parse_gateway_segment_total_and_exact raw start finish hstart hfinish
  have hspecNone : ParseGatewayFull.ParseSegmentSpec raw finish
      ((raw.val.drop start.val).take (finish.val - start.val)) none := by
    unfold ParseGatewayFull.ParseSegmentSpec
    simp [hempty]
  have ho : o = none :=
    segmentSpec_unique raw finish _ o none hspec hspecNone
  subst o
  have heq := segmentExpected_eq raw start finish hstart hfinish
  rw [hparse] at heq
  exact (Result.ok.inj heq).symm

def GatewayPathSpec (raw : Slice Std.U8)
    (o : Option (alloc.vec.Vec request.GatewaySegment)) : Prop :=
  match ExpectedPath raw (⟨0, by decide⟩ : Std.Usize) (⟨0, by decide⟩ : Std.Usize)
      (raw.val.length + 2 - (⟨0, by decide⟩ : Std.Usize).val) with
  | none => o = none
  | some segs => ∃ v : alloc.vec.Vec request.GatewaySegment, o = some v ∧ v.val = segs

theorem parse_gateway_path_total_and_exact (raw : Slice Std.U8)
    (hfits : raw.val.length + 1 < UScalarTy.Usize.size) :
    ∃ o, request.parse_gateway_path raw = .ok o ∧ GatewayPathSpec raw o := by
  by_cases hempty : raw.val = []
  · have hlen0 : raw.val.length = 0 := by simpa using congrArg List.length hempty
    let z0 : Std.Usize := ⟨0, by decide⟩
    have hz0val : z0.val = 0 := rfl
    have hstart0 : z0.val ≤ z0.val := by omega
    have hfinish0 : z0.val ≤ raw.val.length := by omega
    have hpart0 : (raw.val.drop z0.val).take (z0.val - z0.val) = [] := by simp
    have hseg0 : segmentExpected raw z0 z0 = none :=
      segmentExpected_of_empty_part raw z0 z0 hstart0 hfinish0 hpart0
    have hfuel : raw.val.length + 2 - z0.val = 2 := by omega
    have hExp : ExpectedPath raw z0 z0 (raw.val.length + 2 - z0.val) = none := by
      rw [hfuel]
      change ExpectedPath raw z0 z0 (1 + 1) = none
      rw [expected_end raw z0 z0 1 (by omega : z0.val = raw.val.length)]
      simp only [hseg0]
    refine ⟨none, ?_, ?_⟩
    · unfold request.parse_gateway_path
      simp [AuthzProof.Primitives.slice_is_empty_exact, hempty]
    · unfold GatewayPathSpec
      dsimp only [z0] at hExp ⊢
      rw [hExp]
  · let z0 : Std.Usize := ⟨0, by decide⟩
    let out0 : alloc.vec.Vec request.GatewaySegment :=
      alloc.vec.Vec.new request.GatewaySegment
    have hz0val : z0.val = 0 := rfl
    have hstart0 : z0.val ≤ z0.val := by omega
    have hi0 : z0.val ≤ raw.val.length + 1 := by omega
    have hcap0 : out0.val.length ≤ z0.val := by simp [out0, z0]
    have hrec := path_loop_runs raw hfits (raw.val.length + 2 - z0.val) out0 z0 z0
      hstart0 hi0 hcap0 rfl
    have hdec : decide (raw.val = []) = false := decide_eq_false hempty
    cases hExp : ExpectedPath raw z0 z0 (raw.val.length + 2 - z0.val) with
    | none =>
      rw [hExp] at hrec
      obtain ⟨steps, hbound, run⟩ := hrec
      have hb : steps ≤ UScalarTy.Usize.size - z0.val := by
        rw [hz0val] at hbound ⊢
        have := hfits
        omega
      have hloop : request.parse_gateway_path_loop raw out0 z0 z0 = .ok none :=
        run.iterate_eq hb
      refine ⟨none, ?_, ?_⟩
      · unfold request.parse_gateway_path
        simp only [AuthzProof.Primitives.slice_is_empty_exact, hdec, bind_ok,
          Bool.false_eq_true, ite_false]
        exact hloop
      · unfold GatewayPathSpec
        dsimp only [z0] at hExp ⊢
        rw [hExp]
    | some segs =>
      rw [hExp] at hrec
      obtain ⟨out', steps, hbound, run, hout'⟩ := hrec
      have hb : steps ≤ UScalarTy.Usize.size - z0.val := by
        rw [hz0val] at hbound ⊢
        have := hfits
        omega
      have hloop : request.parse_gateway_path_loop raw out0 z0 z0 = .ok (some out') :=
        run.iterate_eq hb
      refine ⟨some out', ?_, ?_⟩
      · unfold request.parse_gateway_path
        simp only [AuthzProof.Primitives.slice_is_empty_exact, hdec, bind_ok,
          Bool.false_eq_true, ite_false]
        exact hloop
      · unfold GatewayPathSpec
        dsimp only [z0] at hExp ⊢
        rw [hExp]
        refine ⟨out', rfl, ?_⟩
        rw [hout']
        simp [out0]

theorem GatewayPathSpec_unique (raw : Slice Std.U8)
    {o1 o2 : Option (alloc.vec.Vec request.GatewaySegment)}
    (h1 : GatewayPathSpec raw o1) (h2 : GatewayPathSpec raw o2) : o1 = o2 := by
  unfold GatewayPathSpec at h1 h2
  cases h : ExpectedPath raw (⟨0, by decide⟩ : Std.Usize)
      (⟨0, by decide⟩ : Std.Usize)
      (raw.val.length + 2 - (⟨0, by decide⟩ : Std.Usize).val) with
  | none =>
    simp only [h] at h1 h2
    rw [h1, h2]
  | some segs =>
    simp only [h] at h1 h2
    rcases h1 with ⟨v1, rfl, hv1⟩
    rcases h2 with ⟨v2, h2, hv2⟩
    have hv : v1 = v2 := slice_eq_of_val_eq (hv1.trans hv2.symm)
    rw [hv]
    cases h2
    rfl

theorem parse_gateway_path_eq_iff (raw : Slice Std.U8)
    (hfits : raw.val.length + 1 < UScalarTy.Usize.size)
    (o : Option (alloc.vec.Vec request.GatewaySegment)) :
    request.parse_gateway_path raw = .ok o ↔ GatewayPathSpec raw o := by
  constructor
  · intro h
    obtain ⟨o', hparse, hspec⟩ := parse_gateway_path_total_and_exact raw hfits
    have ho : o' = o := Result.ok.inj (hparse.symm.trans h)
    rw [← ho]
    exact hspec
  · intro hspec
    obtain ⟨o', hparse, hspec'⟩ := parse_gateway_path_total_and_exact raw hfits
    have ho : o' = o := GatewayPathSpec_unique raw hspec' hspec
    rw [← ho]
    exact hparse

theorem parse_gateway_path_none_iff (raw : Slice Std.U8)
    (hfits : raw.val.length + 1 < UScalarTy.Usize.size) :
    request.parse_gateway_path raw = .ok none ↔
      ExpectedPath raw (⟨0, by decide⟩ : Std.Usize) (⟨0, by decide⟩ : Std.Usize)
        (raw.val.length + 2 - (⟨0, by decide⟩ : Std.Usize).val) = none := by
  rw [parse_gateway_path_eq_iff raw hfits]
  unfold GatewayPathSpec
  cases ExpectedPath raw (⟨0, by decide⟩ : Std.Usize)
      (⟨0, by decide⟩ : Std.Usize)
      (raw.val.length + 2 - (⟨0, by decide⟩ : Std.Usize).val) with
  | none => simp
  | some segs =>
    constructor
    · intro h
      rcases h with ⟨v, hv, _⟩
      cases hv
    · intro h; cases h

theorem parse_gateway_path_some_iff (raw : Slice Std.U8)
    (hfits : raw.val.length + 1 < UScalarTy.Usize.size)
    (v : alloc.vec.Vec request.GatewaySegment) :
    request.parse_gateway_path raw = .ok (some v) ↔
      ∃ segs : List request.GatewaySegment,
        ExpectedPath raw (⟨0, by decide⟩ : Std.Usize) (⟨0, by decide⟩ : Std.Usize)
          (raw.val.length + 2 - (⟨0, by decide⟩ : Std.Usize).val) = some segs ∧
        v.val = segs := by
  rw [parse_gateway_path_eq_iff raw hfits]
  unfold GatewayPathSpec
  cases hExp : ExpectedPath raw (⟨0, by decide⟩ : Std.Usize)
      (⟨0, by decide⟩ : Std.Usize)
      (raw.val.length + 2 - (⟨0, by decide⟩ : Std.Usize).val) with
  | none =>
    simp
  | some segs =>
    constructor
    · rintro ⟨v', hv, hvsegs⟩
      cases hv
      exact ⟨segs, rfl, hvsegs⟩
    · rintro ⟨segs', h, hvsegs⟩
      cases h
      exact ⟨v, rfl, hvsegs⟩

end PathExact

end AuthzProof.GatewaySchemaParseExact
