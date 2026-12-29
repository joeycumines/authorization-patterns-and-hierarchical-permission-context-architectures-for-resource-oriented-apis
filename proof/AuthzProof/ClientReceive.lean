module
public import AuthzProof.ClientReceiveEnvelope
public import AuthzProof.ClientReceiveProjection

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
namespace AuthzProof.Client
open Gives Grants ClientLaws ClientExpand Triple

/-- An older context is shadowed when the incoming reply covers it in a newer
    slot or repeats its exact anchor path in the same slot. -/
def Superseded (incoming : List client.Projected) (sameSlot : Bool) (anchor : name.Name) : Prop :=
  ∃ p ∈ incoming, if sameSlot then p.anchor.path = anchor.path else Covers p.anchor anchor

noncomputable def CompactContexts (contexts : List client.Projected) (sameSlot : Bool) (incoming : List client.Projected) :
    List client.Projected :=
  open Classical in contexts.filter fun c => decide (¬ Superseded incoming sameSlot c.anchor)

noncomputable def CompactFrame (slot : Std.U64) (incoming : List client.Projected) (fr : client.Frame) : Option client.Frame :=
  open Classical in
  let cs := CompactContexts fr.contexts.val (decide (fr.slot = slot)) incoming
  if cs = [] then none
  else some { fr with contexts := ⟨cs, Nat.lt_of_le_of_lt (List.length_filter_le ..) fr.contexts.bound⟩ }

noncomputable def CompactHistory (h : List client.Frame) (slot : Std.U64) (incoming : List client.Projected) : List client.Frame :=
  h.filterMap (CompactFrame slot incoming)

theorem CompactHistory.length_le (h : List client.Frame) (slot : Std.U64) (incoming : List client.Projected) :
    (CompactHistory h slot incoming).length ≤ h.length :=
  List.length_filterMap_le ..

theorem CompactHistory.from_orig {h : List client.Frame} {slot : Std.U64} {incoming : List client.Projected}
    {fr' : client.Frame} (mem : fr' ∈ CompactHistory h slot incoming) :
    ∃ fr ∈ h, fr'.slot = fr.slot ∧ fr'.stamp = fr.stamp ∧ fr'.profile = fr.profile ∧
      fr'.contexts.val.Sublist fr.contexts.val := by
  classical
  obtain ⟨fr, hmem, eq⟩ := List.mem_filterMap.mp mem
  unfold CompactFrame at eq
  dsimp only at eq
  split at eq
  · cases eq
  · cases eq
    exact ⟨fr, hmem, rfl, rfl, rfl, List.filter_sublist⟩

theorem CompactHistory.sublist_meta (h : List client.Frame) (slot : Std.U64) (incoming : List client.Projected) :
    ((CompactHistory h slot incoming).map fun fr => (fr.slot, fr.stamp.token)).Sublist
      (h.map fun fr => (fr.slot, fr.stamp.token)) := by
  induction h with
  | nil => simp [CompactHistory]
  | cons fr rest ih =>
    simp only [CompactHistory, List.filterMap_cons, List.map_cons]
    cases eq : CompactFrame slot incoming fr with
    | none => exact List.Sublist.cons _ ih
    | some fr' =>
      have hpair : (fr'.slot, fr'.stamp.token) = (fr.slot, fr.stamp.token) := by
        unfold CompactFrame at eq
        dsimp only at eq
        split at eq
        · cases eq
        · cases eq; rfl
      dsimp only
      rw [List.map_cons, hpair]
      exact List.Sublist.cons_cons (fr.slot, fr.stamp.token) ih

theorem context_superseded (anchor : name.Name) (sameSlot : Bool) (incoming : Slice client.Projected) :
    Tests (client.context_superseded anchor sameSlot incoming (⟨0, by decide⟩ : Std.Usize))
      (Superseded incoming.val sameSlot anchor) := by
  unfold client.context_superseded client.context_superseded_loop Superseded
  refine index_any incoming (client.context_superseded_loop.body anchor sameSlot incoming) _
    (fun i h => by simp only [client.context_superseded_loop.body, h, ↓reduceIte])
    fun i p h _ at_ => ?_
  cases sameSlot with
  | true =>
    refine ⟨decide (p.anchor.path = anchor.path), by simp, ?_⟩
    simp only [client.context_superseded_loop.body, h, ↓reduceIte, at_, bind_ok, nameEquality]
  | false =>
    obtain ⟨b, run, law⟩ := prefixTest p.anchor anchor
    refine ⟨b, by simpa using law, ?_⟩
    simp only [client.context_superseded_loop.body, h, ↓reduceIte, at_, bind_ok, Bool.false_eq_true, run]

theorem pop_loop_reverse {α : Type} (src dst : Vec α) (limit : Std.Usize)
    (body : Vec α → Vec α → Std.Usize → Result (ControlFlow (Vec α × Vec α × Std.Usize) (Vec α)))
    (step : ∀ a b j,
      body a b j = do
        if j < limit
        then
          let (o, a1) ← Vec.pop a
          match o with
          | none => .ok (.done b)
          | some x =>
            let b1 ← Vec.push b x
            let j1 ← j + (⟨1, by decide⟩ : Std.Usize)
            .ok (.cont (a1, b1, j1))
        else .ok (.done b))
    (room : src.val.length + dst.val.length < UScalarTy.Usize.size)
    (len : src.val.length = limit.val) :
    ∃ out : Vec α, loop (fun (a, b, j) => body a b j) (src, dst, ⟨0, by decide⟩) = .ok out ∧
      out.val = dst.val ++ src.val.reverse := by
  refine total (loop_total (body := fun (a, b, j) => body a b j)
    (fun (a, b, j) => j.val ≤ limit.val ∧ a.val.length = limit.val - j.val ∧
      b.val ++ a.val.reverse = dst.val ++ src.val.reverse ∧
      a.val.length + b.val.length < UScalarTy.Usize.size)
    (fun (_, _, j) => limit.val - j.val)
    (fun out => out.val = dst.val ++ src.val.reverse) ?_
    (src, dst, ⟨0, by decide⟩) ⟨Nat.zero_le _, by simp [len], by simp, room⟩
    (by have := limit.bound; omega)) trivial
  rintro ⟨a, b, j⟩ ⟨jLe, aLen, inv, fit⟩
  refine total_iff.mpr fun _ => ?_
  dsimp only
  rw [step]
  by_cases lt : j.val < limit.val
  · have hlt : j < limit := lt
    have aPos : 0 < a.val.length := by omega
    cases eq : a.val.reverse with
    | nil =>
      have ha : a.val = [] := by simpa using congrArg List.reverse eq
      simp [ha] at aPos
    | cons x xs =>
      have hsplit : a.val = xs.reverse ++ [x] := by
        simpa [List.reverse_reverse] using congrArg List.reverse eq
      let a1 : Vec α := ⟨xs.reverse, by
        have : xs.reverse.length < a.val.length := by rw [hsplit]; simp
        exact Nat.lt_trans this a.bound⟩
      have pop : Vec.pop a = .ok (some x, a1) := by
        rw [Vec.pop_eq]; simp [Slice.eq_iff_val_eq, hsplit, a1]
      have pushFit : b.val.length + 1 < UScalarTy.Usize.size := by
        have : a.val.length = xs.reverse.length + 1 := by rw [hsplit]; simp
        omega
      have add : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨j.val + 1, by have := limit.bound; omega⟩ :=
        UScalar.add_eq_ok_iff.mpr rfl
      rw [ite_eq_left hlt, pop, bind_ok]
      dsimp only
      rw [Vec.push_of_lt b x pushFit, bind_ok, add]
      refine ⟨.cont (a1, ⟨b.val ++ [x], by simpa using pushFit⟩, ⟨j.val + 1, by have := limit.bound; omega⟩),
        rfl, ⟨by dsimp only; omega, ?_, ?_, ?_⟩, by dsimp only; omega⟩
      · dsimp only [a1]; rw [hsplit] at aLen; simp at aLen ⊢; omega
      · dsimp only [a1]
        have : xs.reverse.reverse = xs := List.reverse_reverse xs
        rw [this, List.append_assoc, List.singleton_append, ← eq]; exact inv
      · dsimp only [a1]; rw [hsplit] at fit; simp at fit ⊢; omega
  · have hge : ¬ j < limit := lt
    have ha : a.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨.done b, by rw [ite_eq_right hge], by simpa [ha] using inv⟩

private theorem compactContexts_append_pos {cs : List client.Projected} {sameSlot : Bool}
    {incoming : List client.Projected} {x : client.Projected}
    (bad : Superseded incoming sameSlot x.anchor) :
    CompactContexts (cs ++ [x]) sameSlot incoming = CompactContexts cs sameSlot incoming := by
  unfold CompactContexts
  rw [List.filter_append, List.filter_cons, List.filter_nil, ite_eq_right (by simp [bad]), List.append_nil]

private theorem compactContexts_append_neg {cs : List client.Projected} {sameSlot : Bool}
    {incoming : List client.Projected} {x : client.Projected}
    (good : ¬ Superseded incoming sameSlot x.anchor) :
    CompactContexts (cs ++ [x]) sameSlot incoming = CompactContexts cs sameSlot incoming ++ [x] := by
  unfold CompactContexts
  rw [List.filter_append, List.filter_cons, List.filter_nil, ite_eq_left (by simp [good])]

private theorem compact_contexts_loop0 (contexts : Vec client.Projected) (sameSlot : Bool)
    (incoming : Slice client.Projected) :
    ∃ keptRev : Vec client.Projected,
      client.compact_contexts_loop0 contexts sameSlot incoming (Vec.len contexts)
        (Vec.new client.Projected) ⟨0, by decide⟩ = .ok keptRev ∧
      keptRev.val = (CompactContexts contexts.val sameSlot incoming.val).reverse := by
  unfold client.compact_contexts_loop0
  let totalLen := Vec.len contexts
  have totalVal : totalLen.val = contexts.val.length := Vec.len_val contexts
  refine total (loop_total
    (body := fun (c, r, i) => client.compact_contexts_loop0.body sameSlot incoming totalLen c r i)
    (fun (c, r, i) => i.val ≤ totalLen.val ∧ c.val.length = totalLen.val - i.val ∧
      CompactContexts c.val sameSlot incoming.val ++ r.val.reverse =
        CompactContexts contexts.val sameSlot incoming.val ∧
      c.val.length + r.val.length < UScalarTy.Usize.size)
    (fun (_, _, i) => totalLen.val - i.val)
    (fun r => r.val = (CompactContexts contexts.val sameSlot incoming.val).reverse) ?_
    (contexts, Vec.new client.Projected, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, by simp [totalVal], by simp [Vec.new], by simpa [Vec.new] using contexts.bound⟩
    (by have := totalLen.bound; omega)) trivial
  rintro ⟨c, r, i⟩ ⟨iLe, cLen, inv, fit⟩
  refine total_iff.mpr fun _ => ?_
  dsimp only
  unfold client.compact_contexts_loop0.body
  by_cases lt : i.val < totalLen.val
  · have hlt : i < totalLen := lt
    have cPos : 0 < c.val.length := by omega
    cases eq : c.val.reverse with
    | nil =>
      have hc : c.val = [] := by simpa using congrArg List.reverse eq
      simp [hc] at cPos
    | cons x xs =>
      have hsplit : c.val = xs.reverse ++ [x] := by
        simpa [List.reverse_reverse] using congrArg List.reverse eq
      let c1 : Vec client.Projected := ⟨xs.reverse, by
        have : xs.reverse.length < c.val.length := by rw [hsplit]; simp
        exact Nat.lt_trans this c.bound⟩
      have pop : Vec.pop c = .ok (some x, c1) := by
        rw [Vec.pop_eq]; simp [Slice.eq_iff_val_eq, hsplit, c1]
      obtain ⟨b, sup, law⟩ := context_superseded x.anchor sameSlot incoming
      have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by have := totalLen.bound; omega⟩ :=
        UScalar.add_eq_ok_iff.mpr rfl
      rw [ite_eq_left hlt, pop, bind_ok]
      dsimp only
      rw [sup, bind_ok]
      cases b with
      | true =>
        have bad : Superseded incoming.val sameSlot x.anchor := law.mp rfl
        simp only [↓reduceIte, bind_ok, add]
        refine ⟨.cont (c1, r, ⟨i.val + 1, by have := totalLen.bound; omega⟩), rfl,
          ⟨by dsimp only; omega, ?_, ?_, ?_⟩, by dsimp only; omega⟩
        · dsimp only [c1]; rw [hsplit] at cLen; simp at cLen ⊢; omega
        · dsimp only [c1]; rw [hsplit, compactContexts_append_pos bad] at inv; exact inv
        · dsimp only [c1]; rw [hsplit] at fit; simp at fit ⊢; omega
      | false =>
        have good : ¬ Superseded incoming.val sameSlot x.anchor := fun h => Bool.noConfusion (law.mpr h)
        have pushFit : r.val.length + 1 < UScalarTy.Usize.size := by
          rw [hsplit] at fit; simp at fit; omega
        simp only [Bool.false_eq_true, ↓reduceIte, Vec.push_of_lt r x pushFit, bind_ok, add]
        refine ⟨.cont (c1, ⟨r.val ++ [x], by simpa using pushFit⟩, ⟨i.val + 1, by have := totalLen.bound; omega⟩), rfl,
          ⟨by dsimp only; omega, ?_, ?_, ?_⟩, by dsimp only; omega⟩
        · dsimp only [c1]; rw [hsplit] at cLen; simp at cLen ⊢; omega
        · dsimp only [c1]; rw [hsplit, compactContexts_append_neg good] at inv
          rw [List.reverse_append, List.reverse_singleton, ← List.append_assoc]
          simpa only [List.append_assoc, List.singleton_append] using inv
        · dsimp only [c1]; rw [hsplit] at fit; simp at fit ⊢; omega
  · have hge : ¬ i < totalLen := lt
    have hc : c.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨.done r, by rw [ite_eq_right hge], ?_⟩
    simp only [hc, CompactContexts, List.filter_nil, List.nil_append] at inv
    have hrev := congrArg List.reverse inv
    rw [List.reverse_reverse] at hrev
    exact hrev

theorem compact_contexts (contexts : Vec client.Projected) (sameSlot : Bool) (incoming : Slice client.Projected) :
    ∃ out : Vec client.Projected, client.compact_contexts contexts sameSlot incoming = .ok out ∧
      out.val = CompactContexts contexts.val sameSlot incoming.val := by
  unfold client.compact_contexts
  obtain ⟨keptRev, run0, val0⟩ := compact_contexts_loop0 contexts sameSlot incoming
  have fitRev : keptRev.val.length + (Vec.new client.Projected).val.length < UScalarTy.Usize.size := by
    rw [val0]; simp [Vec.new, CompactContexts]
    exact Nat.lt_of_le_of_lt (List.length_filter_le ..) contexts.bound
  obtain ⟨out, run1, val1⟩ := pop_loop_reverse keptRev (Vec.new client.Projected) (Vec.len keptRev)
    (fun a b j => client.compact_contexts_loop1.body (Vec.len keptRev) a b j)
    (fun a b j => by
      unfold client.compact_contexts_loop1.body
      by_cases lt : j < Vec.len keptRev
      · rw [ite_eq_left lt, ite_eq_left lt]
        refine congrArg (Bind.bind a.pop) (funext fun p => ?_)
        rcases p with ⟨o, a1⟩
        cases o <;> rfl
      · rw [ite_eq_right lt, ite_eq_right lt])
    fitRev (Vec.len_val keptRev).symm
  exact ⟨out, by simp only [run0, bind_ok]; exact run1,
    by simpa [Vec.new, val0] using val1⟩

theorem compact_history (history : Vec client.Frame) (slot : Std.U64) (incoming : Slice client.Projected) :
    ∃ out : Vec client.Frame, client.compact_history history slot incoming = .ok out ∧
      out.val = CompactHistory history.val slot incoming.val := by
  classical
  unfold client.compact_history
  let totalLen := Vec.len history
  have totalVal : totalLen.val = history.val.length := Vec.len_val history
  cases eq : history.val with
  | nil =>
    have hz : totalLen = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj (by rw [totalVal, eq]; rfl)
    exact ⟨history, by simp [show Vec.len history = totalLen from rfl, hz], by simp [eq, CompactHistory]⟩
  | cons x xs =>
    have hne : totalLen ≠ (⟨0, by decide⟩ : Std.Usize) := fun e => by
      have := congrArg UScalar.val e; rw [totalVal, eq] at this; simp at this
    simp only [show Vec.len history = totalLen from rfl, hne, ↓reduceIte,
      client.compact_history_loop0, client.compact_history_loop1]
    have loop0 : ∃ res : Vec client.Frame × Vec client.Frame,
        loop (fun (h1, r, i) => client.compact_history_loop0.body slot incoming totalLen h1 r i)
          (history, Vec.new client.Frame, ⟨0, by decide⟩) = .ok res ∧
        res.1.val = [] ∧ res.2.val = (CompactHistory history.val slot incoming.val).reverse := by
      refine total (loop_total
        (body := fun (h1, r, i) => client.compact_history_loop0.body slot incoming totalLen h1 r i)
        (fun (h1, r, i) => i.val ≤ totalLen.val ∧ h1.val.length = totalLen.val - i.val ∧
          CompactHistory h1.val slot incoming.val ++ r.val.reverse =
            CompactHistory history.val slot incoming.val ∧
          h1.val.length + r.val.length < UScalarTy.Usize.size)
        (fun (_, _, i) => totalLen.val - i.val)
        (fun res => res.1.val = [] ∧ res.2.val = (CompactHistory history.val slot incoming.val).reverse) ?_
        (history, Vec.new client.Frame, ⟨0, by decide⟩)
        ⟨Nat.zero_le _, by simp [totalVal], by simp [Vec.new], by simpa [Vec.new] using history.bound⟩
        (by have := totalLen.bound; omega)) trivial
      rintro ⟨h1, r, i⟩ ⟨iLe, hLen, inv, fit⟩
      refine total_iff.mpr fun _ => ?_
      dsimp only
      unfold client.compact_history_loop0.body
      by_cases lt : i.val < totalLen.val
      · have hlt : i < totalLen := lt
        have hPos : 0 < h1.val.length := by omega
        cases rev : h1.val.reverse with
        | nil =>
          have hh : h1.val = [] := by simpa using congrArg List.reverse rev
          simp [hh] at hPos
        | cons fr rest =>
          have hsplit : h1.val = rest.reverse ++ [fr] := by
            simpa [List.reverse_reverse] using congrArg List.reverse rev
          let h2 : Vec client.Frame := ⟨rest.reverse, by
            have : rest.reverse.length < h1.val.length := by rw [hsplit]; simp
            exact Nat.lt_trans this h1.bound⟩
          have pop : Vec.pop h1 = .ok (some fr, h2) := by
            rw [Vec.pop_eq]; simp [Slice.eq_iff_val_eq, hsplit, h2]
          obtain ⟨cs, runC, valC⟩ := compact_contexts fr.contexts (decide (fr.slot = slot)) incoming
          have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by have := totalLen.bound; omega⟩ :=
            UScalar.add_eq_ok_iff.mpr rfl
          rw [ite_eq_left hlt, pop, bind_ok]
          dsimp only
          rw [runC, bind_ok, is_empty]
          by_cases emptyC : cs.val = []
          · have noneFr : CompactFrame slot incoming.val fr = none := by
              unfold CompactFrame; dsimp only; simp [← valC, emptyC]
            simp only [emptyC, decide_true, ↓reduceIte, bind_ok, add]
            refine ⟨.cont (h2, r, ⟨i.val + 1, by have := totalLen.bound; omega⟩), rfl,
              ⟨by dsimp only; omega, ?_, ?_, ?_⟩, by dsimp only; omega⟩
            · dsimp only [h2]; rw [hsplit] at hLen; simp at hLen ⊢; omega
            · dsimp only [h2]; rw [hsplit] at inv
              rw [CompactHistory, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
                noneFr, List.append_nil] at inv
              exact inv
            · dsimp only [h2]; rw [hsplit] at fit; simp at fit ⊢; omega
          · have someFr : CompactFrame slot incoming.val fr = some { fr with contexts := cs } := by
              unfold CompactFrame
              have hneC : CompactContexts fr.contexts.val (decide (fr.slot = slot)) incoming.val ≠ [] := by
                rwa [← valC]
              simp only [hneC, ↓reduceIte, Option.some.injEq]
              congr 1; exact Slice.val_inj valC.symm
            have pushFit : r.val.length + 1 < UScalarTy.Usize.size := by
              rw [hsplit] at fit; simp at fit; omega
            simp only [emptyC, decide_false, Bool.false_eq_true, ↓reduceIte,
              Vec.push_of_lt r { fr with contexts := cs } pushFit, bind_ok, add]
            refine ⟨.cont (h2, ⟨r.val ++ [{ fr with contexts := cs }], by simpa using pushFit⟩,
              ⟨i.val + 1, by have := totalLen.bound; omega⟩), rfl,
              ⟨by dsimp only; omega, ?_, ?_, ?_⟩, by dsimp only; omega⟩
            · dsimp only [h2]; rw [hsplit] at hLen; simp at hLen ⊢; omega
            · dsimp only [h2]; rw [hsplit] at inv
              rw [CompactHistory, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
                someFr] at inv
              dsimp only at inv ⊢
              rw [List.reverse_append, List.reverse_singleton, ← List.append_assoc]
              simpa only [CompactHistory, List.append_assoc, List.singleton_append] using inv
            · dsimp only [h2]; rw [hsplit] at fit; simp at fit ⊢; omega
      · have hge : ¬ i < totalLen := lt
        have hh : h1.val = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine ⟨.done (h1, r), by rw [ite_eq_right hge], hh, ?_⟩
        simp only [hh, CompactHistory, List.filterMap_nil, List.nil_append] at inv
        have hrev := congrArg List.reverse inv
        rw [List.reverse_reverse] at hrev
        exact hrev
    obtain ⟨⟨emptyH, keptRev⟩, run0, emptyVal, revVal⟩ := loop0
    rw [run0, bind_ok]
    have fitRev : keptRev.val.length + emptyH.val.length < UScalarTy.Usize.size := by
      rw [emptyVal, revVal]; simp
      exact Nat.lt_of_le_of_lt (CompactHistory.length_le ..) history.bound
    obtain ⟨out, run1, outVal⟩ : ∃ out : Vec client.Frame,
        loop (fun (h1, r, j) => client.compact_history_loop1.body (Vec.len keptRev) h1 r j)
          (emptyH, keptRev, ⟨0, by decide⟩) = .ok out ∧
        out.val = emptyH.val ++ keptRev.val.reverse := by
      refine total (loop_total
        (body := fun (h1, r, j) => client.compact_history_loop1.body (Vec.len keptRev) h1 r j)
        (fun (h1, r, j) => j.val ≤ keptRev.val.length ∧ r.val.length = keptRev.val.length - j.val ∧
          h1.val ++ r.val.reverse = emptyH.val ++ keptRev.val.reverse ∧
          r.val.length + h1.val.length < UScalarTy.Usize.size)
        (fun (_, _, j) => keptRev.val.length - j.val)
        (fun out => out.val = emptyH.val ++ keptRev.val.reverse) ?_
        (emptyH, keptRev, ⟨0, by decide⟩)
        ⟨Nat.zero_le _, by simp, by simp, fitRev⟩
        (by have := keptRev.bound; omega)) trivial
      rintro ⟨h1, r, j⟩ ⟨jLe, rLen, inv, fit⟩
      refine total_iff.mpr fun _ => ?_
      dsimp only
      unfold client.compact_history_loop1.body
      by_cases lt : j.val < keptRev.val.length
      · have hlt : j < Vec.len keptRev := by change j.val < (Vec.len keptRev).val; rwa [Vec.len_val]
        have rPos : 0 < r.val.length := by omega
        cases revR : r.val.reverse with
        | nil =>
          have hr : r.val = [] := by simpa using congrArg List.reverse revR
          simp [hr] at rPos
        | cons fr xs =>
          have hsplit : r.val = xs.reverse ++ [fr] := by
            simpa [List.reverse_reverse] using congrArg List.reverse revR
          let r1 : Vec client.Frame := ⟨xs.reverse, by
            have : xs.reverse.length < r.val.length := by rw [hsplit]; simp
            exact Nat.lt_trans this r.bound⟩
          have pop : Vec.pop r = .ok (some fr, r1) := by
            rw [Vec.pop_eq]; simp [Slice.eq_iff_val_eq, hsplit, r1]
          have pushFit : h1.val.length + 1 < UScalarTy.Usize.size := by
            have : r.val.length = xs.reverse.length + 1 := by rw [hsplit]; simp
            omega
          have add : j + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨j.val + 1, by have := keptRev.bound; omega⟩ :=
            UScalar.add_eq_ok_iff.mpr rfl
          rw [ite_eq_left hlt, pop, bind_ok]
          dsimp only
          rw [Vec.push_of_lt h1 fr pushFit, bind_ok, add]
          refine ⟨.cont (⟨h1.val ++ [fr], by simpa using pushFit⟩, r1, ⟨j.val + 1, by have := keptRev.bound; omega⟩),
            rfl, ⟨by dsimp only; omega, ?_, ?_, ?_⟩, by dsimp only; omega⟩
          · dsimp only [r1]; rw [hsplit] at rLen; simp at rLen ⊢; omega
          · dsimp only [r1]
            have : xs.reverse.reverse = xs := List.reverse_reverse xs
            rw [this, List.append_assoc, List.singleton_append, ← revR]; exact inv
          · dsimp only [r1]; rw [hsplit] at fit; simp at fit ⊢; omega
      · have hge : ¬ j < Vec.len keptRev := by change ¬ j.val < (Vec.len keptRev).val; rwa [Vec.len_val]
        have hr : r.val = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨.done h1, by rw [ite_eq_right hge], by simpa [hr] using inv⟩
    exact ⟨out, run1, by rw [outVal, emptyVal, revVal]; simp [eq]⟩

def ReusesTail (nextSlot : Nat) (priorFloor : Option Str) (h : List client.Frame) (token : Str) : Prop :=
  priorFloor = some token ∧ 0 < nextSlot ∧ ∃ last, h.getLast? = some last ∧
    last.slot.val = nextSlot - 1 ∧ last.stamp.token = token

instance instDecidableReusesTail (nextSlot : Nat) (priorFloor : Option Str) (h : List client.Frame) (token : Str) :
    Decidable (ReusesTail nextSlot priorFloor h token) := by
  unfold ReusesTail
  cases priorFloor <;> cases h.getLast? <;> infer_instance

def SnapshotSlot (nextSlot : Nat) (priorFloor : Option Str) (h : List client.Frame) (token : Str) : Nat :=
  match priorFloor, h.getLast? with
  | some floor, some last =>
    if floor = token ∧ 0 < nextSlot ∧ last.slot.val = nextSlot - 1 ∧ last.stamp.token = token then
      last.slot.val
    else nextSlot
  | _, _ => nextSlot

def NextSlotAfter (nextSlot : Nat) (priorFloor : Option Str) (h : List client.Frame) (token : Str) : Nat :=
  if ReusesTail nextSlot priorFloor h token then nextSlot else nextSlot + 1

def StampedFrame (slot : Std.U64) (r : context.Response) (contexts : Vec client.Projected) : client.Frame :=
  ⟨slot,r.stamp,r.profile,contexts⟩

def DescriptorAction (loaded : Option Str) (replyTag : Str) : client.RefreshAction :=
  match loaded with
  | none => .None
  | some tag => if tag = replyTag then .None else .RefreshDescriptors

def Installs (c : client.Client) (r : context.Response) (contexts : Vec client.Projected)
    (discarded : Std.Usize) (out : Delivery) : Prop :=
  ∃ (slot nextSlot : Std.U64),
    slot.val = SnapshotSlot c.next_slot.val c.floor c.history.val r.stamp.token ∧
    nextSlot.val = NextSlotAfter c.next_slot.val c.floor c.history.val r.stamp.token ∧
    if contexts.val = [] then
      out = (.Accepted (DescriptorAction c.loaded_etag r.stamp.descriptor_etag) discarded,
        { c with
          next_slot := nextSlot
          subject := some r.stamp.subject
          floor := some r.stamp.token
          loaded_etag := some (c.loaded_etag.getD r.stamp.descriptor_etag) })
    else
      ∃ history : Vec client.Frame,
        history.val = CompactHistory c.history.val slot contexts.val ++ [StampedFrame slot r contexts] ∧
        out = (.Accepted (DescriptorAction c.loaded_etag r.stamp.descriptor_etag) discarded,
          { c with
            next_slot := nextSlot
            subject := some r.stamp.subject
            floor := some r.stamp.token
            loaded_etag := some (c.loaded_etag.getD r.stamp.descriptor_etag)
            history := history })

theorem snapshot_slot (c : client.Client) (token : Str) (slotRoom : c.next_slot.val + 1 < UScalarTy.U64.size) :
    ∃ (slot nextSlot : Std.U64), client.Client.snapshot_slot c token = .ok (slot, { c with next_slot := nextSlot }) ∧
      slot.val = SnapshotSlot c.next_slot.val c.floor c.history.val token ∧
      nextSlot.val = NextSlotAfter c.next_slot.val c.floor c.history.val token := by
  have inc : c.next_slot + (⟨1, by decide⟩ : Std.U64) = Result.ok ⟨c.next_slot.val + 1, slotRoom⟩ :=
    UScalar.add_eq_ok_iff.mpr rfl
  unfold client.Client.snapshot_slot SnapshotSlot NextSlotAfter ReusesTail
  cases fl : c.floor with
  | none =>
    exact ⟨c.next_slot, ⟨c.next_slot.val + 1, slotRoom⟩,
      by simp [inc], rfl, by simp⟩
  | some floor =>
    dsimp only
    rw [textEquality floor token, bind_ok]
    by_cases sameFloor : floor = token
    case neg =>
      exact ⟨c.next_slot, ⟨c.next_slot.val + 1, slotRoom⟩,
        by simp only [sameFloor, decide_false, Bool.false_eq_true, ↓reduceIte, inc, bind_ok],
        by cases c.history.val.getLast? <;> simp [sameFloor], by simp [sameFloor]⟩
    subst sameFloor
    by_cases nsPos : c.next_slot > (⟨0, by decide⟩ : Std.U64)
    case neg =>
      have hz : c.next_slot.val = 0 := Nat.eq_zero_of_not_pos nsPos
      exact ⟨c.next_slot, ⟨c.next_slot.val + 1, slotRoom⟩,
        by simp only [decide_true, ↓reduceIte, nsPos, inc, bind_ok],
        by cases c.history.val.getLast? <;> simp [hz], by simp [hz]⟩
    have nsGt : 0 < c.next_slot.val := nsPos
    have nsSub : c.next_slot - (⟨1, by decide⟩ : Std.U64) = Result.ok ⟨c.next_slot.val - 1, by omega⟩ :=
      UScalar.sub_eq_ok_iff.mpr (by dsimp only; omega)
    cases eq : c.history.val with
    | nil =>
      have len : Vec.len c.history = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj (by rw [Vec.len_val, eq]; rfl)
      have hzero : ¬ ((⟨0, by decide⟩ : Std.Usize) < ⟨0, by decide⟩) := by decide
      exact ⟨c.next_slot, ⟨c.next_slot.val + 1, slotRoom⟩,
        by simp only [decide_true, ↓reduceIte, nsPos, len, gt_iff_lt, hzero, inc, bind_ok], by simp, by simp⟩
    | cons x xs =>
      have lenVal : (Vec.len c.history).val = c.history.val.length := Vec.len_val c.history
      have pos : Vec.len c.history > (⟨0, by decide⟩ : Std.Usize) := by
        change 0 < (Vec.len c.history).val; rw [lenVal, eq]; simp
      have idx : c.history.val.length - 1 < c.history.val.length := by rw [eq]; simp
      let i : Std.Usize := ⟨c.history.val.length - 1, by have := c.history.bound; omega⟩
      have sub : Vec.len c.history - (⟨1, by decide⟩ : Std.Usize) = Result.ok i :=
        UScalar.sub_eq_ok_iff.mpr (by rw [lenVal]; simp [i]; omega)
      have lastEq : c.history.val.getLast? = some c.history.val[c.history.val.length - 1] :=
        (List.getLast?_eq_getElem? (l := c.history.val)).trans (List.getElem?_eq_getElem idx)
      have at_ : Vec.index (core.slice.index.SliceIndexUsizeSlice client.Frame) c.history i =
          .ok c.history.val[c.history.val.length - 1] :=
        SchemaRules.index_known (List.getElem?_eq_getElem idx)
      have getLast : (x :: xs).getLast? = some c.history.val[c.history.val.length - 1] := by
        rw [← eq]; exact lastEq
      rw [ite_eq_left (by simp : decide (floor = floor) = true), ite_eq_left nsPos,
        ite_eq_left pos, sub, bind_ok, at_, bind_ok, nsSub, bind_ok]
      simp only [getLast]
      by_cases sameSlot : c.history.val[c.history.val.length - 1].slot.val = c.next_slot.val - 1
      · have slotEq : c.history.val[c.history.val.length - 1].slot = ⟨c.next_slot.val - 1, by omega⟩ :=
          UScalar.val_inj sameSlot
        rw [ite_eq_left slotEq, textEquality, bind_ok]
        by_cases sameTok : c.history.val[c.history.val.length - 1].stamp.token = floor
        · refine ⟨c.history.val[c.history.val.length - 1].slot, c.next_slot,
            by simp only [sameTok, decide_true, ↓reduceIte]; cases c; simp_all,
            by simp [nsGt, sameSlot, sameTok], by simp [nsGt, sameSlot, sameTok]⟩
        · refine ⟨c.next_slot, ⟨c.next_slot.val + 1, slotRoom⟩,
            by simp only [sameTok, decide_false, Bool.false_eq_true, ↓reduceIte, inc, bind_ok],
            by simp [nsGt, sameSlot, sameTok], by simp [nsGt, sameSlot, sameTok]⟩
      · have slotNe : c.history.val[c.history.val.length - 1].slot ≠ ⟨c.next_slot.val - 1, by omega⟩ :=
          fun e => sameSlot (congrArg UScalar.val e)
        refine ⟨c.next_slot, ⟨c.next_slot.val + 1, slotRoom⟩,
          by simp only [slotNe, ↓reduceIte, inc, bind_ok],
          by simp [nsGt, sameSlot], by simp [nsGt, sameSlot]⟩

theorem installs (c : client.Client) (r : context.Response) (contexts : Vec client.Projected)
    (discarded : Std.Usize)
    (room : c.history.val.length + 1 < UScalarTy.Usize.size)
    (slotRoom : c.next_slot.val + 1 < UScalarTy.U64.size) :
    Gives Eq (client.Client.install c r contexts discarded) (Installs c r contexts discarded) := by
  have stamp : context.Stamp.Insts.CoreCloneClone.clone r.stamp = .ok r.stamp := by
    simp [context.Stamp.Insts.CoreCloneClone.clone,textClone,freshness.Timestamp.Insts.CoreCloneClone.clone]
  obtain ⟨slot, nextSlot, slotRun, slotVal, nextSlotVal⟩ := snapshot_slot c r.stamp.token slotRoom
  unfold client.Client.install
  rw [slotRun, bind_ok]
  dsimp only
  rw [textClone, bind_ok, textClone, bind_ok, is_empty]
  have uniqueSlot (s ns : Std.U64) :
      (s.val = SnapshotSlot c.next_slot.val c.floor c.history.val r.stamp.token ∧
       ns.val = NextSlotAfter c.next_slot.val c.floor c.history.val r.stamp.token) ↔
      (s = slot ∧ ns = nextSlot) :=
    ⟨fun ⟨hs, hns⟩ => ⟨UScalar.val_inj (hs.trans slotVal.symm), UScalar.val_inj (hns.trans nextSlotVal.symm)⟩,
     by rintro ⟨rfl, rfl⟩; exact ⟨slotVal, nextSlotVal⟩⟩
  by_cases emptyC : contexts.val = []
  · simp only [emptyC, decide_true, ↓reduceIte, bind_ok]
    cases tag : c.loaded_etag with
    | none =>
      refine (ret rfl).same fun out => ?_
      simp only [Installs, emptyC, ↓reduceIte, tag, DescriptorAction, Option.getD_none]
      exact ⟨fun ⟨s, ns, hs, hns, hx⟩ => by obtain ⟨rfl, rfl⟩ := (uniqueSlot s ns).mp ⟨hs, hns⟩; exact hx,
        fun hx => ⟨slot, nextSlot, slotVal, nextSlotVal, hx⟩⟩
    | some loaded =>
      by_cases same : loaded = r.stamp.descriptor_etag <;>
        simp only [stringNe, same, decide_true, decide_false, Bool.not_true, Bool.not_false,
          ite_true, ite_false, Bool.false_eq_true, bind_ok] <;>
        refine (ret rfl).same fun out => ?_ <;>
        simp only [Installs, emptyC, ↓reduceIte, tag, DescriptorAction, same, Option.getD_some] <;>
        exact ⟨fun ⟨s, ns, hs, hns, hx⟩ => by obtain ⟨rfl, rfl⟩ := (uniqueSlot s ns).mp ⟨hs, hns⟩; exact hx,
          fun hx => ⟨slot, nextSlot, slotVal, nextSlotVal, hx⟩⟩
  · obtain ⟨comp, compRun, compVal⟩ := compact_history c.history slot contexts
    have compRoom : comp.val.length + 1 < UScalarTy.Usize.size := by
      rw [compVal]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (CompactHistory.length_le ..) 1) room
    let frames : Vec client.Frame := ⟨comp.val ++ [StampedFrame slot r contexts], by simpa using compRoom⟩
    have push : Vec.push comp (StampedFrame slot r contexts) = .ok frames := Vec.push_eq_ok_iff.mpr rfl
    simp only [emptyC, decide_false, Bool.false_eq_true, ↓reduceIte, Vec.deref_eq,
      compRun, bind_ok, stamp,
      show Vec.push comp { slot := slot, stamp := r.stamp, profile := r.profile, contexts := contexts } = .ok frames from push]
    cases tag : c.loaded_etag with
    | none =>
      refine (ret rfl).same fun out => ?_
      simp only [Installs, emptyC, ↓reduceIte, tag, DescriptorAction, Option.getD_none]
      exact ⟨fun ⟨s, ns, hs, hns, w, hw, hx⟩ => by
          obtain ⟨rfl, rfl⟩ := (uniqueSlot s ns).mp ⟨hs, hns⟩
          have wf : w = frames := Slice.val_inj (hw.trans (by rw [← compVal]))
          subst wf; exact hx,
        fun hx => ⟨slot, nextSlot, slotVal, nextSlotVal, frames, by rw [← compVal], hx⟩⟩
    | some loaded =>
      by_cases same : loaded = r.stamp.descriptor_etag <;>
        simp only [stringNe, same, decide_true, decide_false, Bool.not_true, Bool.not_false,
          ite_true, ite_false, Bool.false_eq_true, bind_ok] <;>
        refine (ret rfl).same fun out => ?_ <;>
        simp only [Installs, emptyC, ↓reduceIte, tag, DescriptorAction, same, Option.getD_some] <;>
        exact ⟨fun ⟨s, ns, hs, hns, w, hw, hx⟩ => by
            obtain ⟨rfl, rfl⟩ := (uniqueSlot s ns).mp ⟨hs, hns⟩
            have wf : w = frames := Slice.val_inj (hw.trans (by rw [← compVal]))
            subst wf; exact hx,
          fun hx => ⟨slot, nextSlot, slotVal, nextSlotVal, frames, by rw [← compVal], hx⟩⟩

theorem replaces (c : client.Client) (r : context.Response) (contexts : Vec client.Projected) (discarded : Std.Usize)
    (slotRoom : c.next_slot.val + 1 < UScalarTy.U64.size) :
    Gives Eq (client.Client.replace_snapshot c r contexts discarded) (Installs (Cleared c) r contexts discarded) := by
  unfold client.Client.replace_snapshot
  exact known (invalidate c) (installs (Cleared c) r contexts discarded
    (by change 0 + 1 < UScalarTy.Usize.size; decide) slotRoom)

def CompleteDelivery (c : client.Client) (r : context.Response) (contexts : Vec client.Projected)
    (discarded : Std.Usize) : Delivery → Prop :=
  Pick (c.retention = .Single ∧ ¬ CompleteRoot r contexts)
    (· = (.Incomplete discarded,{c with history := Vec.new _}))
    (Pick (c.retention = .Single ∨ SwitchesSubject c.subject r.stamp.subject)
      (Installs (Cleared c) r contexts discarded) (Installs c r contexts discarded))

def PreparedDelivery (c : client.Client) (r : context.Response) (out : Delivery) : Prop :=
  ∃ (contexts : Vec client.Projected) (discarded : Std.Usize),
    ProjectedInOrder (ProjectsContext c.catalog r.key_sets r.profile) r.contexts.val contexts.val ∧
    discarded.val = r.discarded.val + (r.contexts.val.length - contexts.val.length) ∧
    CompleteDelivery c r contexts discarded out

def Delivers (c : client.Client) (t : client.Ticket) (r : context.Response) (now : freshness.Timestamp) : Delivery → Prop :=
  Pick (CurrentTicket c t)
    (fun out => ∃ en, Envelope r t.service t.maximum now en ∧
      match en with
      | .Err reason => out = Refusal (DeliveryBase c) reason
      | .Ok _ => Pick (c.retention = .Multi ∧
          ¬ FloorAllows (SwitchesSubject c.subject r.stamp.subject) c.floor t.floor r.stamp.token)
          (· = Refusal (DeliveryBase c) .StaleFloor) (PreparedDelivery (DeliveryBase c) r) out)
    (· = (.Ignored,c))

/-- Any accepted reply needs slot-counter room; appending to an existing Multi
    history also needs spare vector capacity. -/
def AppendRoom (c : client.Client) (t : client.Ticket)
    (r : context.Response) (now : freshness.Timestamp) : Prop :=
  CurrentTicket c t → Envelope r t.service t.maximum now (.Ok ()) →
  (c.retention = .Single ∨ FloorAllows (SwitchesSubject c.subject r.stamp.subject) c.floor t.floor r.stamp.token) →
  c.next_slot.val + 1 < UScalarTy.U64.size ∧
    (c.retention = .Multi → ¬ SwitchesSubject c.subject r.stamp.subject → c.history.val.length + 1 < UScalarTy.Usize.size)

private theorem discarded_fits {r service maximum now}
    (ok : Envelope r service maximum now (.Ok ())) (contexts : Vec client.Projected)
    (length : contexts.val.length ≤ r.contexts.val.length) :
    ∃ d, (r.discarded + (⟨r.contexts.val.length - contexts.val.length,
      Nat.lt_of_le_of_lt (Nat.sub_le ..) r.contexts.bound⟩ : Std.Usize) : Result Std.Usize) = .ok d ∧
      d.val = r.discarded.val + (r.contexts.val.length - contexts.val.length) := by
  have total := ok.bounds
  have size : ReceiptLimit < UScalarTy.Usize.size := by decide
  have fit : r.discarded.val + (r.contexts.val.length - contexts.val.length) < UScalarTy.Usize.size := by omega
  exact ⟨⟨_,fit⟩,UScalar.add_eq_ok_iff.mpr rfl,rfl⟩

set_option maxHeartbeats 1500000 in
theorem receive (c : client.Client) (t : client.Ticket) (r : context.Response) (now : freshness.Timestamp)
    (arrived : Received r.contexts.val) (room : AppendRoom c t r now) :
    Gives Eq (client.Client.receive c t r now) (Delivers c t r now) := by
  by_cases valid : CurrentTicket c t
  case' neg =>
    simp only [client.Client.receive,ignores valid,bind_ok,Bool.false_eq_true,ite_false]
    exact (ret rfl).same (fun _ => by simp [Delivers,Pick,valid])
  obtain ⟨en,_,checked,rfl,enSpec⟩ := envelope r t.service t.maximum now
  have enOkay := (enSpec _).mpr rfl
  simp only [client.Client.receive,takes_current valid,bind_ok,ite_true,alloc.string.String.deref,
    alloc.string.String.as_str,checked]
  cases en
  case' Err reason =>
    simp only [reject]
    exact (ret rfl).same (fun _ => by simp [Delivers,Pick,valid,enSpec])
  have only (out : Delivery) : Delivers c t r now out ↔
      Pick (c.retention = .Multi ∧
        ¬ FloorAllows (SwitchesSubject c.subject r.stamp.subject) c.floor t.floor r.stamp.token)
        (· = Refusal (DeliveryBase c) .StaleFloor) (PreparedDelivery (DeliveryBase c) r) out := by
    simp [Delivers,Pick,valid,enSpec]
  obtain ⟨switched,changeSubject,changeSpec⟩ := subject_changed c.subject r.stamp.subject
  obtain ⟨floor,floorCall,floorSpec⟩ := multi_floor switched c.floor t.floor r.stamp.token
  have floorOkay : floor = true ↔ FloorAllows (SwitchesSubject c.subject r.stamp.subject) c.floor t.floor r.stamp.token := by
    simp only [← changeSpec,floorSpec]
  cases mode : c.retention <;>
    simp [DeliveryBase,mode,changeSubject,multi_test,floorCall,alloc.vec.Vec.deref_eq]
  case' Multi =>
    cases floor
    case' false =>
      simp only [Bool.false_eq_true,ite_false,reject]
      exact (ret rfl).same (fun out => by
        rw [only]
        simp [Pick,mode,← floorOkay,DeliveryBase])
    simp only [ite_true]
  all_goals
    obtain ⟨contexts,_,computed,rfl,contextsSpec⟩ := expanded_contexts c.catalog r.key_sets r.profile r.contexts arrived
    have kept := (contextsSpec _).mpr rfl
    have count := kept.length_le
    let n : Std.Usize := ⟨r.contexts.val.length-contexts.val.length,
      Nat.lt_of_le_of_lt (Nat.sub_le ..) r.contexts.bound⟩
    have sub : (Vec.len r.contexts - Vec.len contexts) = Result.ok n :=
      UScalar.sub_eq_ok_iff.mpr (by simpa [n] using Nat.sub_add_cancel count)
    obtain ⟨discarded,add,discardedSpec⟩ := discarded_fits enOkay contexts count
    change r.discarded + n = Result.ok discarded at add
    have value (j : Std.Usize) :
        j.val = r.discarded.val + (r.contexts.val.length-contexts.val.length) ↔ j = discarded :=
      ⟨fun h => UScalar.val_inj (h.trans discardedSpec.symm),fun h => h.symm ▸ discardedSpec⟩
    have prepared (out : Delivery) : PreparedDelivery (DeliveryBase c) r out ↔
        CompleteDelivery (DeliveryBase c) r contexts discarded out := by
      simp [PreparedDelivery, DeliveryBase, mode, contextsSpec, value]
    simp only [computed,bind_ok,sub,add,single_test,ite_true,ite_false,Bool.false_eq_true]
  case' Single =>
    have slotRoom := (room valid enOkay (.inl mode)).1
    obtain ⟨complete,finish,finishSpec⟩ := complete_root r contexts
    simp only [finish,bind_ok]
    cases complete
    · exact (ret rfl).same (fun out => by
        rw [only]
        simp only [Pick, prepared, ← floorOkay]
        simp [Pick,mode,CompleteDelivery,DeliveryBase,← finishSpec])
    · exact (replaces ({c with retention := .Single, invalid_through := c.issued}) r contexts discarded slotRoom).same (fun out => by
        rw [only]
        simp only [Pick, prepared, ← floorOkay]
        simp [Pick,mode,CompleteDelivery,DeliveryBase,← finishSpec])
  · have rooms := room valid enOkay (.inr (floorOkay.mp rfl))
    cases switched
    · exact (installs c r contexts discarded (rooms.2 mode (by simp [← changeSpec])) rooms.1).same (fun out => by
        rw [only]
        simp only [Pick, prepared, ← floorOkay]
        simp [Pick,mode,CompleteDelivery,DeliveryBase,← changeSpec])
    · exact (replaces c r contexts discarded rooms.1).same (fun out => by
        rw [only]
        simp only [Pick, prepared, ← floorOkay]
        simp [Pick,mode,CompleteDelivery,DeliveryBase,← changeSpec])

theorem ignore_reply {c : client.Client} {t : client.Ticket} (stale : ¬ CurrentTicket c t)
    (r : context.Response) (now : freshness.Timestamp) :
    client.Client.receive c t r now = .ok (.Ignored,c) := by
  simp only [client.Client.receive,ignores stale,bind_ok,Bool.false_eq_true,ite_false]

#print axioms receive
#print axioms ignore_reply
end AuthzProof.Client
