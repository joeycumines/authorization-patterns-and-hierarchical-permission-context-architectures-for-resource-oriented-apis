module
public import AuthzProof.ClientStatePreserve
public import AuthzProof.History

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
namespace AuthzProof.ClientHistory
open Client ClientLaws Gives History

inductive Input where
  | dispatch (anchors : Vec name.Name) (maximum : context.Profile)
  | root
  | signIn (session : Str)
  | refresh (catalog : descriptor.Catalog) (etag : Str)
  | receive (ticket : client.Ticket) (reply : context.Response) (now : freshness.Timestamp)
  | malformed (ticket : client.Ticket)
  | invalidate
  | evictExpired (now : freshness.Timestamp)
  | retainSlots (maxSlots : Std.Usize)

inductive Output where
  | sent (result : SendReply)
  | updated (result : core.result.Result Unit client.ClientError)
  | delivered (receipt : client.Receipt)
  | invalidated
  | evicted (removed : Std.Usize)

abbrev Turn := Output × client.Client

def tag {α : Type} (observe : α → Output) (result : α × client.Client) : Turn :=
  (observe result.1,result.2)

def call (c : client.Client) : Input → Result Turn
  | .dispatch as maxP => client.Client.dispatch c as maxP >>= fun out => .ok (tag .sent out)
  | .root => client.Client.dispatch_root c >>= fun out => .ok (tag .sent out)
  | .signIn s => client.Client.sign_in c s >>= fun out => .ok (tag .updated out)
  | .refresh cat etag => client.Client.refresh_catalog c cat etag >>= fun out => .ok (tag .updated out)
  | .receive t r now => client.Client.receive c t r now >>= fun out => .ok (tag .delivered out)
  | .malformed t => client.Client.receive_malformed c t >>= fun out => .ok (tag .delivered out)
  | .invalidate => client.Client.invalidate c >>= fun next => .ok (.invalidated,next)
  | .evictExpired now => client.Client.evict_expired c now >>= fun out => .ok (tag .evicted out)
  | .retainSlots maxSlots => client.Client.retain_slots c maxSlots >>= fun out => .ok (tag .evicted out)

def Reports {α : Type} (observe : α → Output) (law : α × client.Client → Prop) (out : Turn) : Prop :=
  ∃ result, law result ∧ out = tag observe result

def Law (c : client.Client) : Input → Turn → Prop
  | .dispatch as p => Reports .sent (Dispatches c as p)
  | .root => Reports .sent (Dispatches c ⟨[RootName],by decide⟩ .GrantShaped)
  | .signIn s => Reports .updated (SignsIn c s)
  | .refresh cat etag => Reports .updated (Refreshes c cat etag)
  | .receive t r now => Reports .delivered (Delivers c t r now)
  | .malformed t => Reports .delivered (ReceivesMalformed c t)
  | .invalidate => (· = (.invalidated,Cleared c))
  | .evictExpired now => Reports .evicted (EvictsExpired c now)
  | .retainSlots maxSlots => Reports .evicted (RetainsSlots c maxSlots)

private theorem reports {α : Type} {x : Result (α × client.Client)} {law}
    (exactly : Gives Eq x law) (observe : α → Output) :
    Gives Eq (x >>= fun r => .ok (tag observe r)) (Reports observe law) := by
  obtain ⟨actual,_,run,rfl,spec⟩ := exactly
  exact known run ((ret rfl).same (fun out => by simp [Reports,spec]))

def StepRoom (c : client.Client) : Input → Prop
  | .receive t r now => Received r.contexts.val ∧ AppendRoom c t r now
  | _ => True

theorem step_exact (c : client.Client) (input : Input)
    (fits : StepRoom c input) : Gives Eq (call c input) (Law c input) := by
  cases input with
  | dispatch as p => exact reports (dispatch c as p) .sent
  | root => exact reports (dispatch_root c) .sent
  | signIn session => exact reports (sign_in c session) .updated
  | refresh catalog tag => exact reports (refresh_catalog c catalog tag) .updated
  | receive t r now => exact reports (receive c t r now fits.1 fits.2) .delivered
  | malformed t => exact reports (receive_malformed c t) .delivered
  | invalidate => exact known (invalidate c) (ret rfl)
  | evictExpired now => exact reports (evict_expired c now) .evicted
  | retainSlots maxSlots => exact reports (retain_slots c maxSlots) .evicted

def Deliveries : Input → List Nat
  | .receive t _ _ | .malformed t => [t.generation.val]
  | _ => []

def Charged : Input → Output → List Nat
  | .receive t _ _, .delivered (.Accepted ..) => [t.generation.val]
  | _, _ => []

/-- Histories count admitted frames and allocated slots against consumed ticket
generations. The charge is only a proof witness, independent of token order. -/
structure Accounted (c : client.Client) (used : List Nat) : Prop where
  distinct : used.Nodup
  issued : ∀ g ∈ used, 0 < g ∧ g ≤ c.issued.val
  frames : c.history.val.length ≤ used.length
  slots : c.next_slot.val ≤ used.length

theorem Accounted.receive_room {c t r now used} (accounted : Accounted c used)
    (fresh : t.generation.val ∉ used) : AppendRoom c t r now := by
  intro current _ _
  let g := t.generation.val
  have positive : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) current.1
  have different : (g::used).Nodup := List.nodup_cons.mpr ⟨fresh,accounted.distinct⟩
  have sub : (g::used) ⊆ List.range' 1 c.issued.val := by
    intro n mem
    have range : 0 < n ∧ n ≤ c.issued.val := by
      rcases List.mem_cons.mp mem with rfl | earlier
      · exact ⟨positive,current.2.1⟩
      · exact accounted.issued n earlier
    exact List.mem_range'_1.mpr (by omega)
  have length := different.length_le_of_subset sub
  have frameCount := accounted.frames
  have slotCount := accounted.slots
  have capacity := c.issued.bound
  have sizeEq : UScalarTy.Usize.size = UScalarTy.U64.size := by decide
  simp at length
  refine ⟨by omega, fun _ _ => by rw [sizeEq]; omega⟩

private theorem installs_charged {c r contexts discarded out} (h : Installs c r contexts discarded out) :
    out.2.history.val.length ≤ c.history.val.length + 1 ∧
      out.2.next_slot.val ≤ c.next_slot.val + 1 := by
  obtain ⟨slot, nextSlot, _, nextEq, body⟩ := h
  have boundNext : nextSlot.val ≤ c.next_slot.val + 1 := by rw [nextEq]; unfold NextSlotAfter; split <;> omega
  by_cases emptyC : contexts.val = []
  · rw [ite_eq_left emptyC] at body; subst out; exact ⟨Nat.le_succ _, boundNext⟩
  · rw [ite_eq_right emptyC] at body
    obtain ⟨history, contents, rfl⟩ := body
    refine ⟨?_, boundNext⟩
    change history.val.length ≤ c.history.val.length + 1
    rw [contents]; simp
    exact CompactHistory.length_le ..

private theorem installs_out {c r contexts discarded out} (h : Installs c r contexts discarded out) :
    out.2.issued = c.issued ∧ ∃ a d, out.1 = .Accepted a d := by
  obtain ⟨_, _, _, _, body⟩ := h
  by_cases e : contexts.val = []
  · rw [ite_eq_left e] at body; subst out; exact ⟨rfl, _, _, rfl⟩
  · rw [ite_eq_right e] at body; obtain ⟨_, _, rfl⟩ := body; exact ⟨rfl, _, _, rfl⟩

private theorem DeliveryEffect.charged {c t r now out}
    (h : DeliveryEffect c t r now out) :
    out.2.history.val.length ≤ c.history.val.length + (Charged (.receive t r now) (.delivered out.1)).length ∧
      out.2.next_slot.val ≤ c.next_slot.val + (Charged (.receive t r now) (.delivered out.1)).length ∧
      ∀ g ∈ Charged (.receive t r now) (.delivered out.1), 0 < g ∧ g ≤ out.2.issued.val := by
  have counts : (DeliveryBase c).history = c.history ∧ (DeliveryBase c).issued = c.issued ∧
      (DeliveryBase c).next_slot = c.next_slot := by
    cases mode : c.retention <;> simp [DeliveryBase,mode]
  cases h with
  | ignored _ => simp [Charged]
  | refused _ reason =>
    cases mode : c.retention <;> simp [Refusal,DeliveryBase,mode,Charged]
  | incomplete _ mode =>
    have : (DeliveryBase c).next_slot = c.next_slot := counts.2.2
    simp [Charged,this]
  | replaced ticket _ _ _ installed =>
    obtain ⟨len, sn⟩ := installs_charged installed
    obtain ⟨outIssued, a, d, eq1⟩ := installs_out installed
    rw [eq1]
    simp only [Charged,List.length_cons,List.length_nil,List.mem_singleton]
    refine ⟨by simp [Cleared] at len; omega, by simp [Cleared,counts.2.2] at sn; exact sn, ?_⟩
    rintro g rfl
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) ticket.1,
      by rw [outIssued]; simp [Cleared,counts.2.1]; exact ticket.2.1⟩
  | appended ticket _ _ _ _ installed =>
    obtain ⟨len, sn⟩ := installs_charged installed
    obtain ⟨outIssued, a, d, eq1⟩ := installs_out installed
    rw [eq1]
    simp only [Charged,List.length_cons,List.length_nil,List.mem_singleton]
    refine ⟨by rwa [counts.1] at len, by rwa [counts.2.2] at sn, ?_⟩
    rintro g rfl
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) ticket.1,
      by rw [outIssued,counts.2.1]; exact ticket.2.1⟩

theorem Law.preserves {c i out} (h : Law c i out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 ∧
      out.2.history.val.length ≤ c.history.val.length + (Charged i out.1).length ∧
      out.2.next_slot.val ≤ c.next_slot.val + (Charged i out.1).length ∧
      ∀ g ∈ Charged i out.1, 0 < g ∧ g ≤ out.2.issued.val := by
  cases i with
  | invalidate =>
    subst out
    exact ⟨state.cleared,Clear.progress state,Nat.zero_le _,by simp [Charged,Cleared],by simp [Charged]⟩
  | dispatch as p =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch,same⟩ := Dispatches.preserves law state
    have sameSlot : r.2.next_slot = c.next_slot := by
      rcases law.effects with ⟨_,rfl⟩ | ⟨_,g,_,_,rfl,_⟩ <;> cases h : c.retention <;> simp [IssuedState,h]
    exact ⟨well,epoch,by simp [tag,Charged,same],by simp [tag,Charged,sameSlot],by simp [tag,Charged]⟩
  | root =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch,same⟩ := Dispatches.preserves law state
    have sameSlot : r.2.next_slot = c.next_slot := by
      rcases law.effects with ⟨_,rfl⟩ | ⟨_,g,_,_,rfl,_⟩ <;> cases h : c.retention <;> simp [IssuedState,h]
    exact ⟨well,epoch,by simp [tag,Charged,same],by simp [tag,Charged,sameSlot],by simp [tag,Charged]⟩
  | signIn s =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch⟩ := SignsIn.preserves law state
    refine ⟨well,epoch,?_,?_,by simp [tag,Charged]⟩
    · rcases law with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [tag,Charged,Cleared]
    · rcases law with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [tag,Charged,Cleared]
  | refresh cat etag =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch⟩ := Refreshes.preserves law state
    refine ⟨well,epoch,?_,?_,by simp [tag,Charged]⟩
    · rcases law with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ <;> simp [tag,Charged,Cleared]
    · rcases law with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ <;> simp [tag,Charged,Cleared]
  | receive t r now =>
    obtain ⟨⟨receipt,next⟩,law,rfl⟩ := h
    obtain ⟨well,epoch,_,_⟩ := Delivers.preserves law state
    obtain ⟨size,slotSize,charged⟩ := DeliveryEffect.charged (Delivers.effect law)
    exact ⟨well,epoch,size,slotSize,charged⟩
  | malformed t =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch,_,size⟩ := ReceivesMalformed.preserves law state
    have sameSlot : r.2.next_slot = c.next_slot := by
      rcases law with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · cases mode : c.retention <;> simp [Refusal,DeliveryBase,mode]
      · rfl
    exact ⟨well,epoch,by simpa [tag,Charged] using size,by simp [tag,Charged,sameSlot],by simp [tag,Charged]⟩
  | evictExpired now =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch,size⟩ := EvictsExpired.preserves law state
    have sameSlot : r.2.next_slot = c.next_slot := by rw [law.2]
    exact ⟨well,epoch,by simpa [tag,Charged] using size,by simp [tag,Charged,sameSlot],by simp [tag,Charged]⟩
  | retainSlots maxSlots =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch,size⟩ := RetainsSlots.preserves law state
    have sameSlot : r.2.next_slot = c.next_slot := by rw [law.2]
    exact ⟨well,epoch,by simpa [tag,Charged] using size,by simp [tag,Charged,sameSlot],by simp [tag,Charged]⟩

theorem Charged.sublist (i : Input) (out : Output) : List.Sublist (Charged i out) (Deliveries i) := by
  cases i <;> cases out <;> try first | exact .slnil | exact .cons _ .slnil
  cases ‹client.Receipt› <;> first | exact .cons _ .slnil | exact .cons_cons _ .slnil

def Generations (inputs : List Input) : List Nat := inputs.flatMap Deliveries

/-- A reply reaches the client with its names already parsed. -/
def Arrives : Input → Prop
  | .receive _ r _ => Received r.contexts.val
  | _ => True

theorem trace {c : client.Client} (state : WellState c) {used : List Nat} (accounting : Accounted c used)
    (inputs : List Input) (arrived : ∀ i ∈ inputs, Arrives i) (linear : (used ++ Generations inputs).Nodup) :
    ∃ outputs last, Trace (Executes call) c inputs outputs last ∧ WellState last ∧
      ∀ os q, (Trace (Executes call) c inputs os q ↔ Trace Law c inputs os q) ∧
        (Trace Law c inputs os q ↔ os = outputs ∧ q = last) := by
  induction inputs generalizing c used with
  | nil =>
    refine ⟨[],c,.nil,state,fun os q => ?_⟩
    exact ⟨⟨fun h => by cases h; exact .nil,fun h => by cases h; exact .nil⟩,
      ⟨fun h => by cases h; exact ⟨rfl,rfl⟩,by rintro ⟨rfl,rfl⟩; exact .nil⟩⟩
  | cons i rest ih =>
    have room : StepRoom c i := by
      cases i with
      | receive t _ _ =>
        refine ⟨arrived _ List.mem_cons_self,accounting.receive_room ?_⟩
        intro mem
        exact (List.nodup_append.mp linear).2.2 _ mem _ (by simp [Generations,Deliveries]) rfl
      | _ => trivial
    obtain ⟨o,_,run,rfl,spec⟩ := step_exact c i room
    have step := (spec o).mpr rfl
    obtain ⟨valid,epoch,bound,slotBound,charges⟩ := step.preserves state
    let nextUsed := used ++ Charged i o.1
    have sub : List.Sublist (nextUsed ++ Generations rest) (used ++ Generations (i::rest)) := by
      simpa only [nextUsed,Generations,List.flatMap_cons,List.append_assoc] using
        (List.Sublist.refl used).append ((Charged.sublist i o.1).append (List.Sublist.refl (Generations rest)))
    have future := linear.sublist sub
    have nextAccounting : Accounted o.2 nextUsed := by
      refine ⟨(List.nodup_append.mp future).1,?_,?_,?_⟩
      · intro g mem
        rcases List.mem_append.mp mem with prior | new
        · exact ⟨(accounting.issued g prior).1,Nat.le_trans (accounting.issued g prior).2 epoch.issued⟩
        · exact charges g new
      · simp only [nextUsed,List.length_append]
        exact Nat.le_trans bound (Nat.add_le_add_right accounting.frames _)
      · simp only [nextUsed,List.length_append]
        exact Nat.le_trans slotBound (Nat.add_le_add_right accounting.slots _)
    obtain ⟨outputs,last,actual,well,exactly⟩ := ih valid nextAccounting (fun i m => arrived i (List.mem_cons_of_mem _ m)) future
    refine ⟨o::outputs,last,.cons run actual,well,fun os q => ?_⟩
    constructor
    · constructor
      · intro observed
        cases observed with
        | cons read more =>
          cases Result.ok.inj (read.symm.trans run)
          exact .cons step ((exactly _ _).1.mp more)
      · intro proposed
        cases proposed with
        | cons turn more =>
          cases (spec _).mp turn
          exact .cons run ((exactly _ _).1.mpr more)
    · constructor
      · intro proposed
        cases proposed with
        | cons turn more =>
          cases (spec _).mp turn
          obtain ⟨rfl,rfl⟩ := (exactly _ _).2.mp more
          exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact .cons step ((exactly _ _).1.mp actual)

theorem client_history (cat : descriptor.Catalog) (session : Str) (retention : client.Retention)
    (inputs : List Input) (arrived : ∀ i ∈ inputs, Arrives i) (linear : (Generations inputs).Nodup) :
    ∃ initial, client.Client.new cat session retention = .ok initial ∧
      Initializes cat session retention initial ∧
      match initial with
      | .Err _ => True
      | .Ok start => ∃ outputs last, Trace (Executes call) start inputs outputs last ∧ WellState last ∧
          ∀ os q, (Trace (Executes call) start inputs os q ↔ Trace Law start inputs os q) ∧
            (Trace Law start inputs os q ↔ os = outputs ∧ q = last) := by
  obtain ⟨initial,_,exec,rfl,spec⟩ := initializes cat session retention
  have init := (spec initial).mpr rfl
  refine ⟨initial,exec,init,?_⟩
  cases initial with
  | Err e => trivial
  | Ok c =>
    have empty : c.history.val = [] ∧ c.next_slot.val = 0 := by
      rcases init with ⟨_,bad⟩ | ⟨_,⟨_,bad⟩ | ⟨_,eq⟩⟩
      · cases bad
      · cases bad
      · cases eq; exact ⟨rfl,rfl⟩
    exact trace init.well
      (show Accounted c [] from ⟨by simp,by simp,by simp [empty.1],by simp [empty.2]⟩) inputs arrived (by simpa using linear)

theorem epoch_progress {c inputs outputs last}
    (trace : Trace Law c inputs outputs last) (state : WellState c) :
    EpochProgress c last := by
  induction trace with
  | nil => exact .refl _
  | cons first _ ih =>
    obtain ⟨next,epoch,_,_⟩ := first.preserves state
    exact epoch.trans (ih next)

theorem no_resurrection {c inputs outputs last} {ticket : client.Ticket}
    (trace : Trace Law c inputs outputs last) (state : WellState c)
    (cancelled : ticket.generation.val ≤ c.invalid_through.val) (r : context.Response) (now : freshness.Timestamp) :
    client.Client.receive last ticket r now = .ok (.Ignored,last) := by
  have barrier := (epoch_progress trace state).epoch
  exact ignore_reply (fun valid => Nat.not_lt_of_ge (Nat.le_trans cancelled barrier) valid.1) r now

#print axioms step_exact
#print axioms client_history
#print axioms no_resurrection
end AuthzProof.ClientHistory
