module
public import AuthzProof.ClientStateDispatch
public import AuthzProof.ClientReceive

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
namespace AuthzProof.Client
open Gives ClientLaws Freshness Triple

def EraScoped (nextSlot : Nat) (h : List client.Frame) : Prop :=
  (∀ fr ∈ h, fr.slot.val < nextSlot) ∧
  (∀ i j (hi : i < h.length) (hj : j < h.length), i ≤ j → h[i].slot.val ≤ h[j].slot.val) ∧
  (∀ i j (hi : i < h.length) (hj : j < h.length), h[i].slot = h[j].slot → h[i].stamp.token = h[j].stamp.token)

theorem EraScoped.nil (nextSlot : Nat) : EraScoped nextSlot [] :=
  ⟨by simp, fun _ _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩

theorem EraScoped.mono {n m : Nat} {h : List client.Frame} (era : EraScoped n h) (le : n ≤ m) :
    EraScoped m h :=
  ⟨fun fr mem => Nat.lt_of_lt_of_le (era.1 fr mem) le, era.2.1, era.2.2⟩

private def PairScoped (nextSlot : Nat) (ps : List (Std.U64 × Str)) : Prop :=
  (∀ p ∈ ps, p.1.val < nextSlot) ∧
  (∀ i j (hi : i < ps.length) (hj : j < ps.length), i ≤ j → ps[i].1.val ≤ ps[j].1.val) ∧
  (∀ i j (hi : i < ps.length) (hj : j < ps.length), ps[i].1 = ps[j].1 → ps[i].2 = ps[j].2)

private theorem pairScoped_of_sublist {n : Nat} {xs ys : List (Std.U64 × Str)}
    (sub : xs.Sublist ys) (h : PairScoped n ys) : PairScoped n xs := by
  induction sub with
  | slnil => exact ⟨by simp, fun _ _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
  | cons a _ ih =>
    have tail : PairScoped n _ := ⟨fun p m => h.1 p (List.mem_cons_of_mem _ m),
      fun i j hi hj le => h.2.1 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega),
      fun i j hi hj eq => h.2.2 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) eq⟩
    exact ih tail
  | cons_cons a sub ih =>
    have tail : PairScoped n _ := ⟨fun p m => h.1 p (List.mem_cons_of_mem _ m),
      fun i j hi hj le => h.2.1 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega),
      fun i j hi hj eq => h.2.2 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) eq⟩
    have head := ih tail
    refine ⟨fun p m => (List.mem_cons.mp m).elim (fun e => e ▸ h.1 a List.mem_cons_self) (head.1 p), ?_, ?_⟩
    · intro i j hi hj le
      cases i with
      | zero =>
        cases j with
        | zero => exact Nat.le_refl _
        | succ j =>
          have mem : _ ∈ _ := List.getElem_mem (by simpa using hj)
          obtain ⟨k, hk, eq⟩ := List.getElem_of_mem (sub.subset mem)
          have := h.2.1 0 (k + 1) (by simp) (by simpa using hk) (Nat.zero_le _)
          simpa [List.getElem_cons_zero, List.getElem_cons_succ, eq] using this
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact head.2.1 i j (by simpa using hi) (by simpa using hj) (by omega)
    · intro i j hi hj eq
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          have mem : _ ∈ _ := List.getElem_mem (by simpa using hj)
          obtain ⟨k, hk, at_⟩ := List.getElem_of_mem (sub.subset mem)
          have h2 := h.2.2 0 (k + 1) (by simp) (by simpa using hk)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h2
          simpa [at_] using h2 (by simpa [at_] using eq)
      | succ i =>
        cases j with
        | zero =>
          have mem : _ ∈ _ := List.getElem_mem (by simpa using hi)
          obtain ⟨k, hk, at_⟩ := List.getElem_of_mem (sub.subset mem)
          have := h.2.2 (k + 1) 0 (by simpa using hk) (by simp) (by simpa [List.getElem_cons_zero, List.getElem_cons_succ, at_] using eq)
          simpa [List.getElem_cons_zero, List.getElem_cons_succ, at_] using this
        | succ j => exact head.2.2 i j (by simpa using hi) (by simpa using hj) eq

private theorem eraScoped_iff_pairs (n : Nat) (h : List client.Frame) :
    EraScoped n h ↔ PairScoped n (h.map fun fr => (fr.slot, fr.stamp.token)) := by
  constructor
  · intro e
    exact ⟨fun p m => by obtain ⟨fr, mf, rfl⟩ := List.mem_map.mp m; exact e.1 fr mf,
      fun i j hi hj le => by
        have hi' : i < h.length := by simpa using hi
        have hj' : j < h.length := by simpa using hj
        simpa [List.getElem_map] using e.2.1 i j hi' hj' le,
      fun i j hi hj eq => by
        have hi' : i < h.length := by simpa using hi
        have hj' : j < h.length := by simpa using hj
        simpa [List.getElem_map] using e.2.2 i j hi' hj' (by simpa [List.getElem_map] using eq)⟩
  · intro p
    exact ⟨fun fr m => p.1 (fr.slot, fr.stamp.token) (List.mem_map.mpr ⟨fr, m, rfl⟩),
      fun i j hi hj le => by
        have hi' : i < (h.map fun fr => (fr.slot, fr.stamp.token)).length := by simpa using hi
        have hj' : j < (h.map fun fr => (fr.slot, fr.stamp.token)).length := by simpa using hj
        simpa [List.getElem_map] using p.2.1 i j hi' hj' le,
      fun i j hi hj eq => by
        have hi' : i < (h.map fun fr => (fr.slot, fr.stamp.token)).length := by simpa using hi
        have hj' : j < (h.map fun fr => (fr.slot, fr.stamp.token)).length := by simpa using hj
        simpa [List.getElem_map] using p.2.2 i j hi' hj' (by simpa [List.getElem_map] using eq)⟩

theorem EraScoped.compact {n : Nat} {h : List client.Frame} (era : EraScoped n h)
    (slot : Std.U64) (incoming : List client.Projected) :
    EraScoped n (CompactHistory h slot incoming) :=
  (eraScoped_iff_pairs ..).mpr
    (pairScoped_of_sublist (CompactHistory.sublist_meta h slot incoming) ((eraScoped_iff_pairs ..).mp era))

theorem EraScoped.drop {n : Nat} {h : List client.Frame} (era : EraScoped n h) (k : Nat) :
    EraScoped n (h.drop k) :=
  (eraScoped_iff_pairs ..).mpr
    (pairScoped_of_sublist ((List.drop_sublist k h).map _) ((eraScoped_iff_pairs ..).mp era))

theorem EraScoped.install {n : Nat} {priorFloor : Option Str} {h : List client.Frame}
    {slot nextSlot : Std.U64} {r : context.Response} {contexts : Vec client.Projected}
    (era : EraScoped n h)
    (hs : slot.val = SnapshotSlot n priorFloor h r.stamp.token)
    (hns : nextSlot.val = NextSlotAfter n priorFloor h r.stamp.token) :
    EraScoped nextSlot.val (CompactHistory h slot contexts.val ++ [StampedFrame slot r contexts]) := by
  let comp := CompactHistory h slot contexts.val
  have leNext : n ≤ nextSlot.val := by rw [hns]; unfold NextSlotAfter; split <;> omega
  have compEra : EraScoped n comp := era.compact slot contexts.val
  have compMeta := CompactHistory.sublist_meta h slot contexts.val
  have slotCase :
      (slot.val < nextSlot.val ∧
        (∀ fr ∈ comp, fr.slot.val ≤ slot.val) ∧
        (∀ fr ∈ comp, fr.slot = slot → fr.stamp.token = r.stamp.token)) := by
    by_cases reuse : ReusesTail n priorFloor h r.stamp.token
    · obtain ⟨hfl, nPos, last, hlast, hlastSlot, htok⟩ := reuse
      have hslot : slot.val = last.slot.val := by
        rw [hs]; unfold SnapshotSlot; rw [hfl, hlast]; simp [nPos, hlastSlot, htok]
      have hslotEq : slot = last.slot := UScalar.val_inj hslot
      have lastMem : last ∈ h := List.mem_of_getLast? hlast
      have lastLt : last.slot.val < n := era.1 last lastMem
      have lastIdx : h.length - 1 < h.length := by
        cases eq : h with | nil => simp [eq] at hlast | cons _ _ => simp
      have lastAt : h[h.length - 1]'lastIdx = last := by
        have := List.getLast?_eq_getElem? (l := h)
        rw [hlast, List.getElem?_eq_getElem lastIdx] at this
        exact Option.some.inj this.symm
      refine ⟨by omega, fun fr mem => ?_, fun fr mem eq => ?_⟩
      · have pm : (fr.slot, fr.stamp.token) ∈ h.map fun f => (f.slot, f.stamp.token) :=
          compMeta.subset (List.mem_map.mpr ⟨fr, mem, rfl⟩)
        obtain ⟨orig, om, eq⟩ := List.mem_map.mp pm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem om
        have es : fr.slot = h[i].slot := (congrArg Prod.fst eq).symm
        rw [es, hslot, ← lastAt]
        exact era.2.1 i (h.length - 1) hi lastIdx (by omega)
      · have pm : (fr.slot, fr.stamp.token) ∈ h.map fun f => (f.slot, f.stamp.token) :=
          compMeta.subset (List.mem_map.mpr ⟨fr, mem, rfl⟩)
        obtain ⟨orig, om, pairEq⟩ := List.mem_map.mp pm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem om
        have es : fr.slot = h[i].slot := (congrArg Prod.fst pairEq).symm
        have et : fr.stamp.token = h[i].stamp.token := (congrArg Prod.snd pairEq).symm
        have sameSlot : h[i].slot = h[h.length - 1].slot := by
          rw [lastAt, ← hslotEq, ← eq, es]
        have := era.2.2 i (h.length - 1) hi lastIdx sameSlot
        rw [lastAt, htok] at this
        exact et.trans this
    · have hslot : slot.val = n := by
        rw [hs]; unfold SnapshotSlot
        cases hfl : priorFloor with
        | none => rfl
        | some f =>
          cases hgl : h.getLast? with
          | none => rfl
          | some last =>
            dsimp only
            by_cases cond : f = r.stamp.token ∧ 0 < n ∧ last.slot.val = n - 1 ∧ last.stamp.token = r.stamp.token
            · exfalso; exact reuse ⟨by simp [hfl, cond.1], cond.2.1, last, hgl, cond.2.2.1, cond.2.2.2⟩
            · exact ite_eq_right cond
      have hnext : nextSlot.val = n + 1 := by rw [hns, NextSlotAfter, ite_eq_right reuse]
      refine ⟨by omega, fun fr mem => ?_, fun fr mem eq => ?_⟩
      · have := compEra.1 fr mem; omega
      · have := compEra.1 fr mem; rw [eq, hslot] at this; omega
  obtain ⟨slotLt, allLe, sameTok⟩ := slotCase
  refine ⟨fun fr mem => ?_, fun i j hi hj le => ?_, fun i j hi hj eq => ?_⟩
  · rw [List.mem_append, List.mem_singleton] at mem
    rcases mem with m | rfl
    · exact Nat.lt_of_lt_of_le (compEra.1 fr m) leNext
    · exact slotLt
  · simp only [List.length_append, List.length_singleton] at hi hj
    change i < comp.length + 1 at hi
    change j < comp.length + 1 at hj
    by_cases li : i < comp.length <;> by_cases lj : j < comp.length
    · rw [List.getElem_append_left li, List.getElem_append_left lj]
      exact compEra.2.1 i j li lj le
    · have ej : j = comp.length := by omega
      subst ej
      rw [List.getElem_append_left li, List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, StampedFrame]
      exact allLe comp[i] (List.getElem_mem li)
    · omega
    · have ei : i = comp.length := by omega
      have ej : j = comp.length := by omega
      subst ei; subst ej; exact Nat.le_refl _
  · simp only [List.length_append, List.length_singleton] at hi hj
    change i < comp.length + 1 at hi
    change j < comp.length + 1 at hj
    by_cases li : i < comp.length <;> by_cases lj : j < comp.length
    · rw [List.getElem_append_left li, List.getElem_append_left lj] at eq ⊢
      exact compEra.2.2 i j li lj eq
    · have ej : j = comp.length := by omega
      subst ej
      rw [List.getElem_append_left li, List.getElem_append_right (Nat.le_refl _)] at eq ⊢
      simp only [Nat.sub_self, List.getElem_cons_zero, StampedFrame] at eq ⊢
      exact sameTok comp[i] (List.getElem_mem li) eq
    · have ei : i = comp.length := by omega
      subst ei
      rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_left lj] at eq ⊢
      simp only [Nat.sub_self, List.getElem_cons_zero, StampedFrame] at eq ⊢
      exact (sameTok comp[j] (List.getElem_mem lj) eq.symm).symm
    · have ei : i = comp.length := by omega
      have ej : j = comp.length := by omega
      subst ei; subst ej; rfl

structure WellState (c : client.Client) : Prop where
  service : c.catalog.service ≠ none
  session : c.session.bytes.val ≠ []
  epoch : c.invalid_through.val ≤ c.issued.val
  singlePending : c.retention = .Single → c.issued.val ≤ c.invalid_through.val + 1
  singleHistory : c.retention = .Single → c.history.val.length ≤ 1
  identity : c.subject = none ↔ c.floor = none
  frames : ∀ frame ∈ c.history.val,
    c.catalog.service = some frame.stamp.service ∧ c.subject = some frame.stamp.subject
  slots : EraScoped c.next_slot.val c.history.val

structure EpochProgress (before after : client.Client) : Prop where
  issued : before.issued.val ≤ after.issued.val
  epoch : before.invalid_through.val ≤ after.invalid_through.val
  nextSlot : before.next_slot.val ≤ after.next_slot.val

theorem EpochProgress.refl (c : client.Client) : EpochProgress c c :=
  ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem EpochProgress.trans {a b c} (h : EpochProgress a b) (k : EpochProgress b c) :
    EpochProgress a c :=
  ⟨Nat.le_trans h.issued k.issued,Nat.le_trans h.epoch k.epoch,Nat.le_trans h.nextSlot k.nextSlot⟩

theorem Initializes.well {cat session retention c}
    (h : Initializes cat session retention (.Ok c)) : WellState c := by
  rcases h with ⟨_,bad⟩ | ⟨service,⟨_,bad⟩ | ⟨sessionOk,eq⟩⟩
  · cases bad
  · cases bad
  · cases eq
    exact ⟨service,sessionOk,Nat.le_refl _,fun _ => Nat.le_succ _,fun _ => Nat.zero_le _,
      Iff.rfl,by simp [InitialState],.nil _⟩

theorem WellState.cleared {c : client.Client} (h : WellState c) : WellState (Cleared c) :=
  ⟨h.service,h.session,Nat.le_refl _,fun _ => Nat.le_succ _,fun _ => Nat.zero_le _,
    h.identity,by simp [Cleared],.nil _⟩

theorem Clear.progress {c : client.Client} (h : WellState c) : EpochProgress c (Cleared c) :=
  ⟨Nat.le_refl _,h.epoch,Nat.le_refl _⟩

theorem SignsIn.preserves {c session out} (h : SignsIn c session out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 := by
  rcases h with ⟨_,rfl⟩ | ⟨nonempty,rfl⟩
  · exact ⟨state,.refl _⟩
  · exact ⟨⟨state.service,nonempty,Nat.le_refl _,fun _ => Nat.le_succ _,fun _ => Nat.zero_le _,
      Iff.rfl,by simp [Cleared],.nil _⟩,⟨Nat.le_refl _,state.epoch,Nat.le_refl _⟩⟩

theorem Refreshes.preserves {c cat etag out} (h : Refreshes c cat etag out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 := by
  rcases h with ⟨_,rfl⟩ | ⟨_,⟨⟨service,_,same⟩,rfl⟩ | ⟨_,rfl⟩⟩
  · exact ⟨state,.refl _⟩
  · exact ⟨⟨by simp [same],state.session,Nat.le_refl _,fun _ => Nat.le_succ _,fun _ => Nat.zero_le _,
      state.identity,by simp [Cleared],.nil _⟩,⟨Nat.le_refl _,state.epoch,Nat.le_refl _⟩⟩
  · exact ⟨state,.refl _⟩

theorem WellState.deliveryBase {c : client.Client} (h : WellState c) : WellState (DeliveryBase c) := by
  cases mode : c.retention with
  | Multi => simpa only [DeliveryBase,mode] using h
  | Single =>
    unfold DeliveryBase
    rw [mode]
    exact ⟨h.service,h.session,Nat.le_refl _,fun _ => Nat.le_succ _,fun _ => h.singleHistory mode,
      h.identity,h.frames,h.slots⟩

theorem deliveryBase_progress {c : client.Client} (h : WellState c) : EpochProgress c (DeliveryBase c) := by
  cases mode : c.retention
  · exact ⟨by simp [DeliveryBase,mode],by simpa [DeliveryBase,mode] using h.epoch,by simp [DeliveryBase,mode]⟩
  · simp only [DeliveryBase,mode]; exact .refl _

theorem latest_only {c : client.Client} {t : client.Ticket} (h : WellState c)
    (single : c.retention = .Single) (ticket : CurrentTicket c t) : t.generation = c.issued := by
  have one := h.singlePending single
  exact UScalar.val_inj (by have := ticket.1; have := ticket.2.1; omega)

theorem Dispatches.effects {c as p out} (h : Dispatches c as p out) :
    (∃ error, out = (.Err error,c)) ∨
    ∃ s g, c.catalog.service = some s ∧
      g.val = c.issued.val+1 ∧
      out = (.Ok (SentQuery s c as p,IssuedTicket s c g p),IssuedState c g) ∧
      (c.retention = .Single → SingleRoot as p) := by
  unfold Dispatches at h
  cases service : c.catalog.service <;> rw [service] at h
  · subst out; exact .inl ⟨_,rfl⟩
  · rename_i s
    rcases h with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨gate,r,_,done⟩⟩⟩
    all_goals try exact .inl ⟨_,rfl⟩
    cases r with
    | Err _ => subst out; exact .inl ⟨_,rfl⟩
    | Ok u =>
      rcases done with ⟨_,rfl⟩ | ⟨_,g,inc,rfl⟩
      · exact .inl ⟨_,rfl⟩
      · exact .inr ⟨s,g,rfl,inc,rfl,fun one => Classical.byContradiction (fun notRoot => gate ⟨one,notRoot⟩)⟩

theorem Dispatches.preserves {c as p out} (h : Dispatches c as p out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 ∧ out.2.history = c.history := by
  rcases h.effects with ⟨_,rfl⟩ | ⟨_,g,_,generation,rfl,_⟩
  · exact ⟨state,.refl _,rfl⟩
  · have monotone : c.issued.val ≤ g.val := by omega
    have issuedEpoch : (IssuedState c g).invalid_through.val ≤ g.val := by
      cases h : c.retention
      · simpa [IssuedState,h] using monotone
      · simpa [IssuedState,h] using Nat.le_trans state.epoch monotone
    have epoch : c.invalid_through.val ≤ (IssuedState c g).invalid_through.val := by
      cases h : c.retention
      · simpa [IssuedState,h] using state.epoch
      · simp [IssuedState,h]
    have sameSlot : (IssuedState c g).next_slot = c.next_slot := by
      cases h : c.retention <;> simp [IssuedState,h]
    refine ⟨⟨state.service,state.session,issuedEpoch,?_,state.singleHistory,state.identity,
      state.frames,by rw [sameSlot]; exact state.slots⟩,⟨monotone,epoch,by rw [sameSlot]⟩,rfl⟩
    intro single
    change c.retention = .Single at single
    simp [IssuedState,single,generation]

private theorem refusal_mode (c : client.Client) (reason : client.Rejection) (state : WellState c) :
    WellState (Refusal c reason).2 ∧ (Refusal c reason).2.invalid_through = c.invalid_through ∧
      (Refusal c reason).2.floor = c.floor ∧ (Refusal c reason).2.next_slot = c.next_slot ∧
      (Refusal c reason).2.history.val.length ≤ c.history.val.length := by
  cases mode : c.retention
  · simp only [Refusal,mode]
    exact ⟨⟨state.service,state.session,state.epoch,fun _ => state.singlePending mode,fun _ => Nat.zero_le _,
      state.identity,by simp,.nil _⟩,trivial,trivial,trivial,Nat.zero_le _⟩
  · simp only [Refusal,mode]
    exact ⟨state,trivial,trivial,trivial,Nat.le_refl _⟩

theorem ReceivesMalformed.preserves {c t out} (h : ReceivesMalformed c t out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 ∧ out.2.floor = c.floor ∧
      out.2.history.val.length ≤ c.history.val.length := by
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · obtain ⟨valid,epoch,floor,slot,size⟩ := refusal_mode (DeliveryBase c) .Malformed state.deliveryBase
    have unchanged : (DeliveryBase c).floor = c.floor ∧
        (DeliveryBase c).history = c.history ∧ (DeliveryBase c).issued = c.issued ∧
        (DeliveryBase c).next_slot = c.next_slot := by
      cases mode : c.retention <;> simp [DeliveryBase,mode]
    have sameIssued : (Refusal (DeliveryBase c) .Malformed).2.issued = c.issued := by
      cases mode : c.retention <;> simp [Refusal,DeliveryBase,mode]
    refine ⟨valid,⟨by rw [sameIssued],by rw [epoch]; exact (deliveryBase_progress state).epoch,
      by rw [slot,unchanged.2.2.2]⟩,floor.trans unchanged.1,?_⟩
    simpa only [unchanged.2.1] using size
  · exact ⟨state,.refl _,rfl,Nat.le_refl _⟩

/-- The exported transition facts needed for finite histories and for hosts
that need a catalog refresh. Floors never change on a refusal. -/
inductive DeliveryEffect (c : client.Client) (t : client.Ticket) (r : context.Response)
    (now : freshness.Timestamp) : Delivery → Prop
  | ignored : ¬ CurrentTicket c t → DeliveryEffect c t r now (.Ignored,c)
  | refused : CurrentTicket c t → ∀ reason, DeliveryEffect c t r now (Refusal (DeliveryBase c) reason)
  | incomplete : CurrentTicket c t → c.retention = .Single →
      DeliveryEffect c t r now (.Incomplete discarded,{DeliveryBase c with history := Vec.new _})
  | replaced : CurrentTicket c t → r.stamp.service = t.service → EarlierInstant now r.stamp.expires →
      (c.retention = .Single ∨ SwitchesSubject c.subject r.stamp.subject) →
      Installs (Cleared (DeliveryBase c)) r contexts discarded out → DeliveryEffect c t r now out
  | appended : CurrentTicket c t → r.stamp.service = t.service → EarlierInstant now r.stamp.expires →
      c.retention = .Multi → ¬ SwitchesSubject c.subject r.stamp.subject →
      Installs (DeliveryBase c) r contexts discarded out → DeliveryEffect c t r now out

theorem Delivers.effect {c t r now out} (h : Delivers c t r now out) :
    DeliveryEffect c t r now out := by
  rcases h with ⟨valid,en,env,branch⟩ | ⟨stale,rfl⟩
  · cases en with
    | Err reason => subst out; exact .refused valid reason
    | Ok u =>
      cases u
      obtain ⟨service,_,time,_,_⟩ := env.accepted
      rcases branch with ⟨_,rfl⟩ | ⟨_,contexts,discarded,_,_,done⟩
      · exact .refused valid .StaleFloor
      · have mode : (DeliveryBase c).retention = c.retention := by cases h : c.retention <;> simp [DeliveryBase,h]
        have subject : (DeliveryBase c).subject = c.subject := by cases h : c.retention <;> simp [DeliveryBase,h]
        rcases done with ⟨⟨single,_⟩,rfl⟩ | ⟨_,⟨replace,installed⟩ | ⟨append,installed⟩⟩
        · exact .incomplete valid (mode.symm.trans single)
        · exact .replaced valid service time (by simpa only [mode,subject] using replace) installed
        · have neither : ¬ (c.retention = .Single ∨ SwitchesSubject c.subject r.stamp.subject) :=
            by simpa only [mode,subject] using append
          have multi : c.retention = .Multi := by
            cases h : c.retention with
            | Single => exact (neither (.inl h)).elim
            | Multi => rfl
          exact .appended valid service time multi (fun h => neither (.inr h)) installed
  · exact .ignored stale

private theorem live_install {c r contexts discarded out} (h : Installs c r contexts discarded out)
    (before : WellState c) (sameService : c.catalog.service = some r.stamp.service)
    (keep : ∀ f ∈ c.history.val, f.stamp.subject = r.stamp.subject)
    (one : c.retention = .Single → c.history.val = []) :
    WellState out.2 ∧ EpochProgress c out.2 ∧
      out.2.history.val.length ≤ c.history.val.length + 1 ∧
      out.2.next_slot.val ≤ c.next_slot.val + 1 ∧
      out.2.floor = some r.stamp.token := by
  obtain ⟨slot,nextSlot,slotEq,nextEq,body⟩ := h
  have leNext : c.next_slot.val ≤ nextSlot.val := by rw [nextEq]; unfold NextSlotAfter; split <;> omega
  have boundNext : nextSlot.val ≤ c.next_slot.val + 1 := by rw [nextEq]; unfold NextSlotAfter; split <;> omega
  by_cases emptyC : contexts.val = []
  · rw [ite_eq_left emptyC] at body
    subst out
    exact ⟨⟨before.service,before.session,before.epoch,before.singlePending,before.singleHistory,by simp,
        fun f m => ⟨(before.frames f m).1,congrArg some (keep f m).symm⟩,before.slots.mono leNext⟩,
      ⟨Nat.le_refl _,Nat.le_refl _,leNext⟩,Nat.le_succ _,boundNext,rfl⟩
  · rw [ite_eq_right emptyC] at body
    obtain ⟨history,contents,rfl⟩ := body
    have compLen : (CompactHistory c.history.val slot contexts.val).length ≤ c.history.val.length :=
      CompactHistory.length_le ..
    refine ⟨⟨before.service,before.session,before.epoch,before.singlePending,?_,by simp,?_,?_⟩,
      ⟨Nat.le_refl _,Nat.le_refl _,leNext⟩,by rw [contents]; simp; omega,boundNext,rfl⟩
    · intro single
      change history.val.length ≤ 1
      have : c.history.val = [] := one single
      rw [contents,this]; simp [CompactHistory]
    · intro f mem
      change f ∈ history.val at mem
      rw [contents,List.mem_append,List.mem_singleton] at mem
      rcases mem with old | rfl
      · obtain ⟨orig,om,_,stampEq,_,_⟩ := CompactHistory.from_orig old
        rw [stampEq]
        exact ⟨(before.frames orig om).1,congrArg some (keep orig om).symm⟩
      · exact ⟨sameService,rfl⟩
    · change EraScoped nextSlot.val history.val
      rw [contents]
      exact before.slots.install slotEq nextEq

theorem DeliveryEffect.preserves {c t r now out} (h : DeliveryEffect c t r now out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 ∧
      out.2.history.val.length ≤ c.history.val.length + 1 ∧
      out.2.next_slot.val ≤ c.next_slot.val + 1 := by
  have base := state.deliveryBase
  have advance := deliveryBase_progress state
  have sameHistory : (DeliveryBase c).history = c.history := by cases mode : c.retention <;> simp [DeliveryBase,mode]
  have sameCatalog : (DeliveryBase c).catalog = c.catalog := by cases mode : c.retention <;> simp [DeliveryBase,mode]
  have sameSlot : (DeliveryBase c).next_slot = c.next_slot := by cases mode : c.retention <;> simp [DeliveryBase,mode]
  cases h with
  | ignored => exact ⟨state,.refl _,Nat.le_succ _,Nat.le_succ _⟩
  | refused _ reason =>
    obtain ⟨valid,epoch,_,slot,size⟩ := refusal_mode (DeliveryBase c) reason base
    have sameIssued : (Refusal (DeliveryBase c) reason).2.issued = (DeliveryBase c).issued := by
      cases mode : (DeliveryBase c).retention <;> simp [Refusal,mode]
    exact ⟨valid,advance.trans ⟨by rw [sameIssued],by rw [epoch],by rw [slot]⟩,
      Nat.le_trans size (by rw [sameHistory]; exact Nat.le_succ _),
      by rw [slot,sameSlot]; exact Nat.le_succ _⟩
  | incomplete _ single =>
    exact ⟨⟨base.service,base.session,base.epoch,base.singlePending,fun _ => Nat.zero_le _,
      base.identity,by simp,.nil _⟩,⟨advance.issued,advance.epoch,advance.nextSlot⟩,Nat.zero_le _,
      by rw [sameSlot]; exact Nat.le_succ _⟩
  | replaced valid service _ _ installed =>
    have service' : (Cleared (DeliveryBase c)).catalog.service = some r.stamp.service := by
      exact (congrArg descriptor.Catalog.service sameCatalog).trans (valid.2.2.2.2.trans (congrArg some service.symm))
    obtain ⟨after,prog,n,sn,_⟩ := live_install installed base.cleared service' (by simp [Cleared]) (fun _ => rfl)
    exact ⟨after,advance.trans ((Clear.progress base).trans prog),
      by simp [Cleared] at n; omega,
      by simp [Cleared,sameSlot] at sn; exact sn⟩
  | appended valid service _ multi noSwitch installed =>
    have service' : (DeliveryBase c).catalog.service = some r.stamp.service := by
      exact (congrArg descriptor.Catalog.service sameCatalog).trans (valid.2.2.2.2.trans (congrArg some service.symm))
    have agrees (f : client.Frame) (mem : f ∈ (DeliveryBase c).history.val) :
        f.stamp.subject = r.stamp.subject := by
      have who := (base.frames f mem).2
      have current : c.subject = some f.stamp.subject := by simpa [DeliveryBase,multi] using who
      exact Classical.byContradiction (fun ne => noSwitch ⟨_,current,ne⟩)
    have never : (DeliveryBase c).retention = .Single → (DeliveryBase c).history.val = [] := by simp [DeliveryBase,multi]
    obtain ⟨after,prog,n,sn,_⟩ := live_install installed base service' agrees never
    exact ⟨after,advance.trans prog,by rwa [sameHistory] at n,by rwa [sameSlot] at sn⟩

theorem Delivers.preserves {c t r now out} (h : Delivers c t r now out)
    (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 ∧
      out.2.history.val.length ≤ c.history.val.length + 1 ∧
      out.2.next_slot.val ≤ c.next_slot.val + 1 :=
  h.effect.preserves state

/-! ## Partial history eviction -/

def SlotStart (h : List client.Frame) (slot : Std.U64) (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | j + 1 => match h[j]? with
    | some fr => if fr.slot = slot then SlotStart h slot j else j + 1
    | none => j + 1

theorem length_drop_le {α : Type} (k : Nat) (l : List α) : (l.drop k).length ≤ l.length := by
  simp

noncomputable def expiredPrefixGo (h : List client.Frame) (now : freshness.Timestamp) (i : Nat) : Nat :=
  open Classical in
  if lt : i < h.length then
    if EarlierInstant now h[i].stamp.expires then SlotStart h h[i].slot i
    else expiredPrefixGo h now (i + 1)
  else h.length
termination_by h.length - i

noncomputable def ExpiredPrefix (h : List client.Frame) (now : freshness.Timestamp) : Nat :=
  expiredPrefixGo h now 0

def retainSlotsPrefixGo (h : List client.Frame) (maxSlots i distinct : Nat) (lastSlot : Option Std.U64) : Nat :=
  match i with
  | 0 => 0
  | j + 1 =>
    match h[j]? with
    | none => 0
    | some fr =>
      if lastSlot = some fr.slot then retainSlotsPrefixGo h maxSlots j distinct lastSlot
      else if distinct = maxSlots then j + 1
      else retainSlotsPrefixGo h maxSlots j (distinct + 1) (some fr.slot)
termination_by i

def RetainSlotsPrefix (h : List client.Frame) (maxSlots : Nat) : Nat :=
  if maxSlots = 0 then h.length else retainSlotsPrefixGo h maxSlots h.length 0 none

theorem slotStart_le (h : List client.Frame) (slot : Std.U64) (i : Nat) : SlotStart h slot i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    unfold SlotStart
    cases h[j]? with
    | none => exact Nat.le_refl _
    | some fr =>
      by_cases e : fr.slot = slot
      · simp [e]; omega
      · simp [e]

theorem slotStart_same (h : List client.Frame) (slot : Std.U64) (i : Nat) :
    ∀ k, SlotStart h slot i ≤ k → k < i → ∀ fr, h[k]? = some fr → fr.slot = slot := by
  induction i with
  | zero => intro k h1 h2; omega
  | succ j ih =>
    intro k h1 h2 fr at_
    unfold SlotStart at h1
    cases eq : h[j]? with
    | none => rw [eq] at h1; dsimp only at h1; omega
    | some prev =>
      rw [eq] at h1; dsimp only at h1
      by_cases same : prev.slot = slot
      · rw [ite_eq_left same] at h1
        by_cases kj : k = j
        · subst kj; rw [eq] at at_; cases at_; exact same
        · exact ih k h1 (by omega) fr at_
      · rw [ite_eq_right same] at h1; omega

theorem slotStart_boundary (h : List client.Frame) (slot : Std.U64) (i : Nat)
    (pos : 0 < SlotStart h slot i) (le : SlotStart h slot i ≤ h.length) :
    ∀ fr, h[SlotStart h slot i - 1]? = some fr → fr.slot ≠ slot := by
  induction i with
  | zero => simp [SlotStart] at pos
  | succ j ih =>
    unfold SlotStart at pos le ⊢
    cases eq : h[j]? with
    | none =>
      simp only [eq] at pos le ⊢
      have hge := List.getElem?_eq_none_iff.mp eq
      intro fr at_; rw [List.getElem?_eq_none (by omega)] at at_; cases at_
    | some prev =>
      simp only [eq] at pos le ⊢
      by_cases same : prev.slot = slot
      · simp only [same, ↓reduceIte] at pos le ⊢; exact ih pos le
      · simp only [same, ↓reduceIte] at pos le ⊢
        intro fr at_; simp only [Nat.add_sub_cancel] at at_; rw [eq] at at_; cases at_; exact same

private theorem slotStart_at_pos (h : List client.Frame) (s : Std.U64) (i : Nat) (hi : 0 < i) :
    SlotStart h s i =
      match h[i - 1]? with
      | some fr => if fr.slot = s then SlotStart h s (i - 1) else i
      | none => i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp [SlotStart]

private theorem slotStart_step (h : List client.Frame) (slotStart i : Nat)
    (hi : 0 < i) (lt : i < h.length)
    (inv : slotStart = SlotStart h h[i - 1].slot i) :
    (if h[i].slot != h[i - 1].slot then i else slotStart) = SlotStart h h[i].slot (i + 1) := by
  have selfSucc : SlotStart h h[i].slot (i + 1) = SlotStart h h[i].slot i := by
    rw [show SlotStart h h[i].slot (i + 1) = match h[i]? with
      | some fr => if fr.slot = h[i].slot then SlotStart h h[i].slot i else i + 1
      | none => i + 1 from rfl, List.getElem?_eq_getElem lt]
    simp
  rw [selfSucc]
  by_cases ne : h[i].slot ≠ h[i - 1].slot
  · have hne : (h[i].slot != h[i - 1].slot) = true := by simp [ne]
    rw [hne]
    simp only [↓reduceIte]
    rw [slotStart_at_pos h h[i].slot i hi, List.getElem?_eq_getElem (by omega : i - 1 < h.length)]
    dsimp only
    rw [ite_eq_right (Ne.symm ne)]
  · push Not at ne
    have heq : (h[i].slot != h[i - 1].slot) = false := by simp [ne]
    rw [heq]
    simp only [Bool.false_eq_true, ↓reduceIte, ne, ← inv]

private theorem slotStart_self_succ (h : List client.Frame) (i : Nat) (lt : i < h.length) :
    SlotStart h h[i].slot (i + 1) = SlotStart h h[i].slot i := by
  rw [show SlotStart h h[i].slot (i + 1) = match h[i]? with
    | some fr => if fr.slot = h[i].slot then SlotStart h h[i].slot i else i + 1
    | none => i + 1 from rfl, List.getElem?_eq_getElem lt]
  simp

theorem expired_prefix_eq (h : Slice client.Frame) (now : freshness.Timestamp) :
    ∃ k : Std.Usize, client.expired_prefix h now = .ok k ∧ k.val = ExpiredPrefix h.val now ∧ k.val ≤ h.val.length := by
  unfold client.expired_prefix ExpiredPrefix
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases hem : h.val = []
  · refine ⟨⟨0, by decide⟩, by simp [hem], ?_, by simp [hem]⟩
    unfold expiredPrefixGo; simp [hem]
  · have hpos : 0 < h.val.length := List.length_pos_of_ne_nil hem
    have emptyF : h.val.isEmpty = false := List.isEmpty_eq_false_iff.mpr hem
    have at0 : Slice.index_usize h ⟨0, by decide⟩ = .ok h.val[0] :=
      Slice.index_usize_of_lt h ⟨0, by decide⟩ hpos
    obtain ⟨b0, expRun0, expLaw0⟩ := is_expired_at_iff h.val[0].stamp.expires now
    simp only [emptyF, Bool.false_eq_true, ↓reduceIte, at0, bind_ok, expRun0]
    cases b0 with
    | false =>
      have live0 : EarlierInstant now h.val[0].stamp.expires :=
        Classical.byContradiction fun bad => Bool.noConfusion (expLaw0.mpr bad)
      refine ⟨⟨0, by decide⟩, by simp, ?_, Nat.zero_le _⟩
      unfold expiredPrefixGo; simp [hpos, live0, SlotStart]
    | true =>
      have exp0 : ¬ EarlierInstant now h.val[0].stamp.expires := expLaw0.mp rfl
      have go0 : expiredPrefixGo h.val now 1 = expiredPrefixGo h.val now 0 := by
        conv_rhs => unfold expiredPrefixGo
        simp [hpos, exp0]
      have fits := h.bound
      simp only [↓reduceIte]
      unfold client.expired_prefix_loop
      refine total (loop_total
        (body := fun st : Std.Usize × Std.Usize => client.expired_prefix_loop.body h now st.1 st.2)
        (fun st => 1 ≤ st.2.val ∧ st.2.val ≤ h.val.length ∧
          (∀ fr, h.val[st.2.val - 1]? = some fr → st.1.val = SlotStart h.val fr.slot st.2.val) ∧
          expiredPrefixGo h.val now st.2.val = expiredPrefixGo h.val now 0)
        (fun st => h.val.length - st.2.val)
        (fun k => k.val = expiredPrefixGo h.val now 0 ∧ k.val ≤ h.val.length) ?_
        (⟨0, by decide⟩, ⟨1, by decide⟩)
        ⟨Nat.le_refl _, hpos, fun fr at_ => by
          dsimp only at at_ ⊢
          rw [List.getElem?_eq_getElem hpos] at at_
          injection at_ with hfr; subst hfr
          show 0 = SlotStart h.val h.val[0].slot 1
          rw [slotStart_at_pos h.val h.val[0].slot 1 (by decide)]
          simp [List.getElem?_eq_getElem hpos, SlotStart], go0⟩
        (by change h.val.length - 1 < UScalarTy.Usize.size - 0; omega)) trivial
      rintro ⟨s, i⟩ ⟨iGe, iLe, sInv, gInv⟩
      dsimp only at iGe iLe sInv gInv
      refine total_iff.mpr fun _ => ?_
      unfold client.expired_prefix_loop.body
      by_cases lt : i.val < h.val.length
      · have hlt : i < Slice.len h := by change i.val < (Slice.len h).val; rwa [Slice.len_val]
        have atI : Slice.index_usize h i = .ok h.val[i.val] := Slice.index_usize_of_lt h i lt
        let prev : Std.Usize := ⟨i.val - 1, by omega⟩
        have sub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok prev :=
          UScalar.sub_eq_ok_iff.mpr (by dsimp [prev]; omega)
        have prevLt : prev.val < h.val.length := by dsimp [prev]; omega
        have atPrev : Slice.index_usize h prev = .ok h.val[i.val - 1] := by
          rw [Slice.index_usize_of_lt h prev prevLt]
        let nextStart : Std.Usize := if h.val[i.val].slot != h.val[i.val - 1].slot then i else s
        have sInvPrev : s.val = SlotStart h.val h.val[i.val - 1].slot i.val :=
          sInv h.val[i.val - 1] (List.getElem?_eq_getElem (by omega))
        have nextStartVal : nextStart.val = SlotStart h.val h.val[i.val].slot (i.val + 1) := by
          have := slotStart_step h.val s.val i.val iGe lt sInvPrev
          by_cases cond : (h.val[i.val].slot != h.val[i.val - 1].slot) = true <;>
            simp [nextStart, cond] at this ⊢ <;> exact this
        have nextStartOk : (if h.val[i.val].slot != h.val[i.val - 1].slot then Result.ok i else Result.ok s) =
            Result.ok nextStart := by
          by_cases cond : (h.val[i.val].slot != h.val[i.val - 1].slot) = true <;>
            simp [nextStart, cond]
        obtain ⟨b, expRun, expLaw⟩ := is_expired_at_iff h.val[i.val].stamp.expires now
        rw [ite_eq_left hlt, atI, bind_ok, sub, bind_ok, atPrev, bind_ok]
        dsimp only
        have nextRun : (if (h.val[i.val].slot != h.val[i.val - 1].slot) = true then do
              let next_start ← Result.ok i
              let b ← h.val[i.val].stamp.expires.is_expired_at now
              if b = true then do
                let i3 ← i + (⟨1, by decide⟩ : Std.Usize)
                Result.ok (ControlFlow.cont (next_start, i3))
              else Result.ok (ControlFlow.done next_start)
            else do
              let next_start ← Result.ok s
              let b ← h.val[i.val].stamp.expires.is_expired_at now
              if b = true then do
                let i3 ← i + (⟨1, by decide⟩ : Std.Usize)
                Result.ok (ControlFlow.cont (next_start, i3))
              else Result.ok (ControlFlow.done next_start)) = (do
            let b ← h.val[i.val].stamp.expires.is_expired_at now
            if b = true then do
              let i3 ← i + (⟨1, by decide⟩ : Std.Usize)
              Result.ok (ControlFlow.cont (nextStart, i3))
            else Result.ok (ControlFlow.done nextStart)) := by
          by_cases cond : (h.val[i.val].slot != h.val[i.val - 1].slot) = true <;>
            simp [nextStart, cond]
        rw [nextRun, expRun, bind_ok]
        cases b with
        | true =>
          have exp : ¬ EarlierInstant now h.val[i.val].stamp.expires := expLaw.mp rfl
          let iNext : Std.Usize := ⟨i.val + 1, by omega⟩
          have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok iNext := UScalar.add_eq_ok_iff.mpr rfl
          simp only [↓reduceIte, add, bind_ok]
          refine ⟨.cont (nextStart, iNext), rfl, ⟨by dsimp [iNext]; omega, by dsimp [iNext]; omega,
            fun fr at_ => by
              dsimp [iNext] at at_ ⊢
              rw [List.getElem?_eq_getElem lt] at at_; cases at_
              exact nextStartVal, ?_⟩,
            by dsimp [iNext]; omega⟩
          rw [← gInv]; conv_rhs => unfold expiredPrefixGo
          simp [lt, exp, iNext]
        | false =>
          have live : EarlierInstant now h.val[i.val].stamp.expires :=
            Classical.byContradiction fun bad => Bool.noConfusion (expLaw.mpr bad)
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨.done nextStart, rfl, ?_, ?_⟩
          · rw [← gInv]; unfold expiredPrefixGo; simp only [lt, live, ↓reduceDIte, ↓reduceIte]
            exact nextStartVal.trans (slotStart_self_succ h.val i.val lt)
          · rw [nextStartVal, slotStart_self_succ h.val i.val lt]
            exact Nat.le_trans (slotStart_le ..) (Nat.le_of_lt lt)
      · have hge : ¬ i < Slice.len h := by change ¬ i.val < (Slice.len h).val; rwa [Slice.len_val]
        have eqLen : i.val = h.val.length := by omega
        refine ⟨.done (Slice.len h), by rw [ite_eq_right hge], ?_, by simp⟩
        rw [← gInv, eqLen]; unfold expiredPrefixGo; simp

private theorem expiredPrefixGo_all_expired (h : List client.Frame) (now : freshness.Timestamp)
    (i : Nat) (prior : ∀ j < i, ∀ fr, h[j]? = some fr → ¬ EarlierInstant now fr.stamp.expires) :
    ∀ k < expiredPrefixGo h now i, ∀ fr, h[k]? = some fr → ¬ EarlierInstant now fr.stamp.expires := by
  unfold expiredPrefixGo
  split
  · rename_i lt
    split
    · rename_i live
      intro k hk fr at_
      exact prior k (Nat.lt_of_lt_of_le hk (slotStart_le ..)) fr at_
    · rename_i exp
      refine expiredPrefixGo_all_expired h now (i + 1) (fun j hj fr at_ => ?_)
      by_cases ji : j = i
      · subst ji; rw [List.getElem?_eq_getElem lt] at at_; cases at_; exact exp
      · exact prior j (by omega) fr at_
  · rename_i ge
    intro k hk fr at_; exact prior k (by have := (List.getElem?_eq_some_iff.mp at_).1; omega) fr at_
termination_by h.length - i

theorem expired_prefix_all_expired (h : List client.Frame) (now : freshness.Timestamp) :
    ∀ fr ∈ h.take (ExpiredPrefix h now), ¬ EarlierInstant now fr.stamp.expires := by
  intro fr mem
  obtain ⟨k, hk, eq⟩ := List.getElem_of_mem mem
  have hkl : k < ExpiredPrefix h now := by simp at hk; omega
  have hlen : k < h.length := by simp at hk; omega
  have at_ : h[k]? = some fr := by rw [List.getElem?_eq_getElem hlen]; simp [← eq]
  exact expiredPrefixGo_all_expired h now 0 (fun _ h => by omega) k hkl fr at_

private theorem expiredPrefixGo_whole_slots {n : Nat} {h : List client.Frame} (era : EraScoped n h)
    (now : freshness.Timestamp) (i : Nat) :
    ∀ k < expiredPrefixGo h now i, ∀ m ≥ expiredPrefixGo h now i,
    ∀ a b, h[k]? = some a → h[m]? = some b → a.slot ≠ b.slot := by
  unfold expiredPrefixGo
  split
  · rename_i lt
    split
    · rename_i live
      intro k hk m hm a b ha hb eq
      let s := SlotStart h h[i].slot i
      have hsLe : s ≤ i := slotStart_le ..
      have hka : k < s := hk
      have hsi : s ≤ m := hm
      have haIdx : k < h.length := (List.getElem?_eq_some_iff.mp ha).1
      have hbIdx : m < h.length := (List.getElem?_eq_some_iff.mp hb).1
      have haAt : h[k] = a := by rw [List.getElem?_eq_getElem haIdx] at ha; exact Option.some.inj ha
      have hbAt : h[m] = b := by rw [List.getElem?_eq_getElem hbIdx] at hb; exact Option.some.inj hb
      have hpos : 0 < s := by omega
      have hprevIdx : s - 1 < h.length := by omega
      have hne : h[s - 1].slot ≠ h[i].slot :=
        slotStart_boundary h h[i].slot i hpos (by omega) h[s - 1] (List.getElem?_eq_getElem hprevIdx)
      have hle1 : h[k].slot.val ≤ h[s - 1].slot.val := era.2.1 k (s - 1) haIdx hprevIdx (by omega)
      have hle2 : h[s - 1].slot.val ≤ h[i].slot.val := era.2.1 (s - 1) i hprevIdx lt (by omega)
      have hlt_slot : h[k].slot.val < h[i].slot.val := by
        have : h[s - 1].slot.val ≠ h[i].slot.val := fun e => hne (UScalar.val_inj e)
        omega
      by_cases mi : m < i
      · have : h[m].slot = h[i].slot := slotStart_same h h[i].slot i m hsi mi h[m] (List.getElem?_eq_getElem hbIdx)
        rw [haAt] at hlt_slot; rw [hbAt] at this
        have := congrArg UScalar.val (eq.trans this); omega
      · have hle3 : h[i].slot.val ≤ h[m].slot.val := era.2.1 i m lt hbIdx (by omega)
        have : h[k].slot.val = h[m].slot.val := by rw [haAt, hbAt, eq]
        omega
    · exact expiredPrefixGo_whole_slots era now (i + 1)
  · rename_i ge
    intro k _ m hm _ b _ hb; have := (List.getElem?_eq_some_iff.mp hb).1; omega
termination_by h.length - i

theorem expired_prefix_whole_slots {n : Nat} {h : List client.Frame} (era : EraScoped n h)
    (now : freshness.Timestamp) :
    ∀ a ∈ h.take (ExpiredPrefix h now), ∀ b ∈ h.drop (ExpiredPrefix h now), a.slot ≠ b.slot := by
  intro a ma b mb
  obtain ⟨k, hk, ea⟩ := List.getElem_of_mem ma
  obtain ⟨j, hj, eb⟩ := List.getElem_of_mem mb
  have hkl : k < ExpiredPrefix h now := by simp at hk; omega
  have hlenA : k < h.length := by simp at hk; omega
  have hlenB : ExpiredPrefix h now + j < h.length := by simp at hj; omega
  exact expiredPrefixGo_whole_slots era now 0 k hkl (ExpiredPrefix h now + j) (Nat.le_add_right ..) a b
    (by rw [List.getElem?_eq_getElem hlenA]; simp [← ea])
    (by rw [List.getElem?_eq_getElem hlenB]; simpa using eb)

theorem retain_slots_prefix_eq (h : Slice client.Frame) (maxSlots : Std.Usize) :
    ∃ k : Std.Usize, client.retain_slots_prefix h maxSlots = .ok k ∧
      k.val = RetainSlotsPrefix h.val maxSlots.val ∧ k.val ≤ h.val.length := by
  unfold client.retain_slots_prefix RetainSlotsPrefix
  by_cases z : maxSlots.val = 0
  · have bz : maxSlots = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj z
    exact ⟨Slice.len h, by simp [bz], by simp [z], by simp⟩
  have bz : maxSlots ≠ (⟨0, by decide⟩ : Std.Usize) := fun e => z (congrArg UScalar.val e)
  rw [ite_eq_right bz, ite_eq_right z]
  unfold client.retain_slots_prefix_loop
  have fits := h.bound
  refine total (loop_total
    (body := fun s : Std.Usize × Option Std.U64 × Std.Usize =>
      client.retain_slots_prefix_loop.body h maxSlots s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val ≤ h.val.length ∧ s.1.val ≤ maxSlots.val ∧
      retainSlotsPrefixGo h.val maxSlots.val s.2.2.val s.1.val s.2.1 =
        retainSlotsPrefixGo h.val maxSlots.val h.val.length 0 none)
    (fun s => s.2.2.val)
    (fun k => k.val = retainSlotsPrefixGo h.val maxSlots.val h.val.length 0 none ∧ k.val ≤ h.val.length) ?_
    (⟨0, by decide⟩, none, Slice.len h)
    ⟨by simp, Nat.zero_le _, by simp⟩ (by simp; omega)) trivial
  rintro ⟨distinct, lastSlot, i⟩ ⟨le, dLe, inv⟩
  dsimp only at le dLe inv
  refine total_iff.mpr fun _ => ?_
  unfold client.retain_slots_prefix_loop.body
  by_cases pos : i > (⟨0, by decide⟩ : Std.Usize)
  case neg =>
    have hz : i.val = 0 := Nat.eq_zero_of_not_pos pos
    exact ⟨.done ⟨0, by decide⟩, by rw [ite_eq_right pos],
      by rw [← inv, hz]; simp [retainSlotsPrefixGo], Nat.zero_le _⟩
  have hp : 0 < i.val := pos
  have lt : i.val - 1 < h.val.length := by omega
  let prev : Std.Usize := ⟨i.val - 1, by have := i.bound; omega⟩
  have sub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok prev :=
    UScalar.sub_eq_ok_iff.mpr (by dsimp [prev]; omega)
  have at_ : Slice.index_usize h prev = .ok h.val[i.val - 1] :=
    Slice.index_usize_of_lt h prev lt
  have stepEq : retainSlotsPrefixGo h.val maxSlots.val i.val distinct.val lastSlot =
      if lastSlot = some h.val[i.val - 1].slot then
        retainSlotsPrefixGo h.val maxSlots.val prev.val distinct.val lastSlot
      else if distinct.val = maxSlots.val then prev.val + 1
      else retainSlotsPrefixGo h.val maxSlots.val prev.val (distinct.val + 1) (some h.val[i.val - 1].slot) := by
    have hi : i.val = prev.val + 1 := by dsimp [prev]; omega
    conv_lhs => rw [hi]
    rw [retainSlotsPrefixGo]
    rw [show h.val[prev.val]? = some h.val[i.val - 1] by
      have : prev.val = i.val - 1 := rfl
      rw [this, List.getElem?_eq_getElem lt]]
  rw [ite_eq_left pos, sub, bind_ok, at_, bind_ok]
  dsimp only
  cases lastSlot with
  | none =>
    simp only [bind_ok, ↓reduceIte]
    by_cases full : distinct.val = maxSlots.val
    · have fullEq : distinct = maxSlots := UScalar.val_inj full
      have add : prev + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨prev.val + 1, by dsimp [prev]; omega⟩ :=
        UScalar.add_eq_ok_iff.mpr rfl
      refine ⟨.done ⟨prev.val + 1, by dsimp [prev]; omega⟩, by simp [fullEq, add],
        by rw [← inv, stepEq]; simp [full], by dsimp [prev]; omega⟩
    · have neEq : distinct ≠ maxSlots := fun e => full (congrArg UScalar.val e)
      have add : distinct + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨distinct.val + 1, by have := maxSlots.bound; omega⟩ :=
        UScalar.add_eq_ok_iff.mpr rfl
      refine ⟨.cont (⟨distinct.val + 1, by have := maxSlots.bound; omega⟩, some h.val[i.val - 1].slot, prev),
        by simp [neEq, add], ⟨by dsimp [prev]; omega, by dsimp only; omega, ?_⟩, by dsimp [prev]; omega⟩
      rw [← inv, stepEq]; simp [full]
  | some p =>
    simp only [bind_ok]
    by_cases same : p = h.val[i.val - 1].slot
    · subst same
      have hb : (h.val[i.val - 1].slot != h.val[i.val - 1].slot) = false := by simp [bne]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨.cont (distinct, some h.val[i.val - 1].slot, prev), rfl, ⟨by dsimp [prev]; omega, dLe, ?_⟩, by dsimp [prev]; omega⟩
      rw [← inv, stepEq]; simp
    · have hb : (p != h.val[i.val - 1].slot) = true := by simp [bne, same]
      simp only [hb, ↓reduceIte]
      by_cases full : distinct.val = maxSlots.val
      · have fullEq : distinct = maxSlots := UScalar.val_inj full
        have add : prev + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨prev.val + 1, by dsimp [prev]; omega⟩ :=
          UScalar.add_eq_ok_iff.mpr rfl
        refine ⟨.done ⟨prev.val + 1, by dsimp [prev]; omega⟩, by simp [fullEq, add],
          by rw [← inv, stepEq]; simp [same, full], by dsimp [prev]; omega⟩
      · have neEq : distinct ≠ maxSlots := fun e => full (congrArg UScalar.val e)
        have add : distinct + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨distinct.val + 1, by have := maxSlots.bound; omega⟩ :=
          UScalar.add_eq_ok_iff.mpr rfl
        refine ⟨.cont (⟨distinct.val + 1, by have := maxSlots.bound; omega⟩, some h.val[i.val - 1].slot, prev),
          by simp [neEq, add], ⟨by dsimp [prev]; omega, by dsimp only; omega, ?_⟩, by dsimp [prev]; omega⟩
        rw [← inv, stepEq]; simp [same, full]

private theorem drop_prefix_loop0 (v : Vec client.Frame) (keep : Std.Usize) (le : keep.val ≤ v.val.length) :
    ∃ keptRev : Vec client.Frame,
      client.Client.drop_prefix_loop0 v keep (Vec.new client.Frame) ⟨0, by decide⟩ = .ok keptRev ∧
      keptRev.val = (v.val.drop (v.val.length - keep.val)).reverse := by
  unfold client.Client.drop_prefix_loop0
  refine total (loop_total
    (body := fun (w, r, i) => client.Client.drop_prefix_loop0.body keep w r i)
    (fun (w, r, i) => i.val ≤ keep.val ∧ w.val.length = v.val.length - i.val ∧
      w.val ++ r.val.reverse = v.val ∧ w.val.length + r.val.length = v.val.length)
    (fun (_, _, i) => keep.val - i.val)
    (fun r => r.val = (v.val.drop (v.val.length - keep.val)).reverse) ?_
    (v, Vec.new client.Frame, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, by simp, by simp [Vec.new], by simp [Vec.new]⟩
    (by have := keep.bound; omega)) trivial
  rintro ⟨w, r, i⟩ ⟨iLe, wLen, split, tot⟩
  refine total_iff.mpr fun _ => ?_
  dsimp only
  unfold client.Client.drop_prefix_loop0.body
  by_cases lt : i.val < keep.val
  · have hlt : i < keep := lt
    have wPos : 0 < w.val.length := by omega
    have hsplit : w.val.dropLast ++ [w.val[w.val.length - 1]] = w.val := by
      have ne : w.val ≠ [] := by intro e; simp [e] at wPos
      have := List.dropLast_append_getLast ne
      rw [List.getLast_eq_getElem ne] at this
      exact this
    let w1 : Vec client.Frame := ⟨w.val.dropLast, Nat.lt_of_le_of_lt (by simp [List.length_dropLast]) w.bound⟩
    have pop : Vec.pop w = .ok (some w.val[w.val.length - 1], w1) := by
      rw [Vec.pop_eq, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : w.val.length - 1 < w.val.length)]
    have pushFit : r.val.length + 1 < UScalarTy.Usize.size := by have := v.bound; omega
    have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by have := keep.bound; omega⟩ :=
      UScalar.add_eq_ok_iff.mpr rfl
    rw [ite_eq_left hlt, pop, bind_ok]
    dsimp only
    rw [Vec.push_of_lt r _ pushFit, bind_ok, add]
    refine ⟨.cont (w1, ⟨r.val ++ [w.val[w.val.length - 1]], by simpa using pushFit⟩, ⟨i.val + 1, by have := keep.bound; omega⟩),
      rfl, ⟨by dsimp only; omega, ?_, ?_, ?_⟩, by dsimp only; omega⟩
    · dsimp only [w1]; simp [List.length_dropLast]; omega
    · dsimp only [w1]
      rw [List.reverse_append, List.reverse_singleton, ← List.append_assoc, hsplit]
      exact split
    · dsimp only [w1]; simp [List.length_dropLast]; omega
  · have hge : ¬ i < keep := lt
    have iEq : i.val = keep.val := by omega
    refine ⟨.done r, by rw [ite_eq_right hge], ?_⟩
    have hw : w.val.length = v.val.length - keep.val := by omega
    have eqDrop : v.val.drop (v.val.length - keep.val) = r.val.reverse := by
      rw [← hw, ← split, List.drop_left]
    rw [eqDrop, List.reverse_reverse]

theorem drop_prefix (c : client.Client) (count : Std.Usize) :
    ∃ (removed : Std.Usize) (next : client.Client),
      client.Client.drop_prefix c count = .ok (removed, next) ∧
      removed.val = min count.val c.history.val.length ∧
      next = { c with history := ⟨c.history.val.drop count.val,
        Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩ } := by
  unfold client.Client.drop_prefix
  by_cases z : count.val = 0
  · have bz : count = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj z
    refine ⟨⟨0, by decide⟩, c, by simp [bz], by simp [z], ?_⟩
    exact congrArg (fun x : Vec client.Frame => { c with history := x })
      (Slice.val_inj (s := c.history)
        (t := ⟨c.history.val.drop count.val, Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩)
        (by simp only [z, List.drop_zero]))
  have bz : count ≠ (⟨0, by decide⟩ : Std.Usize) := fun e => z (congrArg UScalar.val e)
  rw [ite_eq_right bz]
  by_cases all : count.val ≥ c.history.val.length
  · have ball : count ≥ Vec.len c.history := by
      change (Vec.len c.history).val ≤ count.val; rw [Vec.len_val]; exact all
    refine ⟨Vec.len c.history, { c with history := Vec.new client.Frame }, by simp [ball],
      by simp [Nat.min_eq_right all], ?_⟩
    congr 1; exact Slice.val_inj (by simp [Vec.new, List.drop_eq_nil_of_le all])
  have bnot : ¬ count ≥ Vec.len c.history := by
    change ¬ (Vec.len c.history).val ≤ count.val; rw [Vec.len_val]; omega
  let keep : Std.Usize := ⟨c.history.val.length - count.val, by have := c.history.bound; omega⟩
  have sub : Vec.len c.history - count = Result.ok keep :=
    UScalar.sub_eq_ok_iff.mpr (by rw [Vec.len_val]; dsimp [keep]; omega)
  obtain ⟨keptRev, run0, val0⟩ := drop_prefix_loop0 c.history keep (by dsimp [keep]; omega)
  have fitRev : keptRev.val.length + (Vec.new client.Frame).val.length < UScalarTy.Usize.size := by
    rw [val0]; simp [Vec.new]; have := c.history.bound; omega
  have lenEq : keptRev.val.length = keep.val := by
    rw [val0]; simp; dsimp [keep]; omega
  obtain ⟨kept, run1, val1⟩ := Client.pop_loop_reverse keptRev (Vec.new client.Frame) keep
    (fun a b j => client.Client.drop_prefix_loop1.body keep a b j)
    (fun a b j => by
      unfold client.Client.drop_prefix_loop1.body
      by_cases lt : j < keep
      · rw [ite_eq_left lt, ite_eq_left lt]
        refine congrArg (Bind.bind a.pop) (funext fun p => ?_)
        rcases p with ⟨o, a1⟩
        cases o <;> rfl
      · rw [ite_eq_right lt, ite_eq_right lt])
    fitRev lenEq
  rw [ite_eq_right bnot, sub, bind_ok, run0, bind_ok,
    show client.Client.drop_prefix_loop1 keep keptRev (Vec.new client.Frame) ⟨0, by decide⟩ = .ok kept from run1,
    bind_ok]
  refine ⟨count, { c with history := kept }, rfl, by simp [Nat.min_eq_left (Nat.le_of_not_ge all)], ?_⟩
  have hk : c.history.val.length - keep.val = count.val := by dsimp [keep]; omega
  congr 1; exact Slice.val_inj (by simpa [Vec.new, val0, hk] using val1)

def EvictsExpired (c : client.Client) (now : freshness.Timestamp) (out : Std.Usize × client.Client) : Prop :=
  out.1.val = ExpiredPrefix c.history.val now ∧
    out.2 = { c with history := ⟨c.history.val.drop out.1.val,
      Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩ }

def RetainsSlots (c : client.Client) (maxSlots : Std.Usize) (out : Std.Usize × client.Client) : Prop :=
  out.1.val = RetainSlotsPrefix c.history.val maxSlots.val ∧
    out.2 = { c with history := ⟨c.history.val.drop out.1.val,
      Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩ }

theorem evict_expired (c : client.Client) (now : freshness.Timestamp) :
    Gives Eq (client.Client.evict_expired c now) (EvictsExpired c now) := by
  unfold client.Client.evict_expired
  obtain ⟨k, runK, eqK, leK⟩ := expired_prefix_eq c.history now
  obtain ⟨rem, next, runD, eqR, eqN⟩ := drop_prefix c k
  simp only [Vec.deref_eq, runK, bind_ok, runD]
  refine (ret rfl).same fun out => ?_
  have hr : rem.val = ExpiredPrefix c.history.val now := by rw [eqR, Nat.min_eq_left leK, eqK]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : out.1 = rem := UScalar.val_inj (h1.trans hr.symm)
    refine Prod.ext e1 ?_
    rw [h2, eqN]
    have he : out.1.val = k.val := by rw [e1, eqR, Nat.min_eq_left leK]
    exact congrArg (fun n : Nat => { c with history := ⟨c.history.val.drop n,
      Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩ }) he
  · rintro rfl
    refine ⟨hr, ?_⟩
    rw [eqN]
    have he : k.val = rem.val := by rw [eqR, Nat.min_eq_left leK]
    exact congrArg (fun n : Nat => { c with history := ⟨c.history.val.drop n,
      Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩ }) he

theorem retain_slots (c : client.Client) (maxSlots : Std.Usize) :
    Gives Eq (client.Client.retain_slots c maxSlots) (RetainsSlots c maxSlots) := by
  unfold client.Client.retain_slots
  obtain ⟨k, runK, eqK, leK⟩ := retain_slots_prefix_eq c.history maxSlots
  obtain ⟨rem, next, runD, eqR, eqN⟩ := drop_prefix c k
  simp only [Vec.deref_eq, runK, bind_ok, runD]
  refine (ret rfl).same fun out => ?_
  have hr : rem.val = RetainSlotsPrefix c.history.val maxSlots.val := by rw [eqR, Nat.min_eq_left leK, eqK]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : out.1 = rem := UScalar.val_inj (h1.trans hr.symm)
    refine Prod.ext e1 ?_
    rw [h2, eqN]
    have he : out.1.val = k.val := by rw [e1, eqR, Nat.min_eq_left leK]
    exact congrArg (fun n : Nat => { c with history := ⟨c.history.val.drop n,
      Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩ }) he
  · rintro rfl
    refine ⟨hr, ?_⟩
    rw [eqN]
    have he : k.val = rem.val := by rw [eqR, Nat.min_eq_left leK]
    exact congrArg (fun n : Nat => { c with history := ⟨c.history.val.drop n,
      Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩ }) he

theorem drop_preserves {c : client.Client} {k : Nat} (state : WellState c) :
    WellState { c with history := ⟨c.history.val.drop k,
      Nat.lt_of_le_of_lt (length_drop_le ..) c.history.bound⟩ } :=
  ⟨state.service, state.session, state.epoch, state.singlePending,
    fun s => Nat.le_trans (length_drop_le ..) (state.singleHistory s),
    state.identity, fun fr m => state.frames fr (List.mem_of_mem_drop m),
    state.slots.drop k⟩

theorem EvictsExpired.preserves {c now out} (h : EvictsExpired c now out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 ∧ out.2.history.val.length ≤ c.history.val.length := by
  rw [h.2]; exact ⟨drop_preserves state, ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, length_drop_le ..⟩

theorem RetainsSlots.preserves {c maxSlots out} (h : RetainsSlots c maxSlots out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 ∧ out.2.history.val.length ≤ c.history.val.length := by
  rw [h.2]; exact ⟨drop_preserves state, ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, length_drop_le ..⟩

#print axioms Delivers.preserves
#print axioms Dispatches.preserves
#print axioms evict_expired
#print axioms retain_slots
end AuthzProof.Client
