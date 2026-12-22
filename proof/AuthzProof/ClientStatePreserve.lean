module
public import AuthzProof.ClientStateDispatch
public import AuthzProof.ClientReceive

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
namespace AuthzProof.Client
open Gives ClientLaws Freshness

structure WellState (c : client.Client) : Prop where
  service : c.catalog.service ≠ none
  session : c.session.bytes.val ≠ []
  epoch : c.invalid_through.val ≤ c.issued.val
  singlePending : c.retention = .Single → c.issued.val ≤ c.invalid_through.val + 1
  singleHistory : c.retention = .Single → c.history.val.length ≤ 1
  identity : c.subject = none ↔ c.floor = none
  frames : ∀ frame ∈ c.history.val,
    c.catalog.service = some frame.stamp.service ∧ c.subject = some frame.stamp.subject
  tip : ∀ frame, c.history.val.getLast? = some frame → c.floor = some frame.stamp.token

structure EpochProgress (before after : client.Client) : Prop where
  issued : before.issued.val ≤ after.issued.val
  epoch : before.invalid_through.val ≤ after.invalid_through.val

theorem EpochProgress.refl (c : client.Client) : EpochProgress c c :=
  ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem EpochProgress.trans {a b c} (h : EpochProgress a b) (k : EpochProgress b c) :
    EpochProgress a c := ⟨Nat.le_trans h.issued k.issued,Nat.le_trans h.epoch k.epoch⟩

theorem Initializes.well {cat session retention c}
    (h : Initializes cat session retention (.Ok c)) : WellState c := by
  rcases h with ⟨_,bad⟩ | ⟨service,⟨_,bad⟩ | ⟨sessionOk,eq⟩⟩
  · cases bad
  · cases bad
  · cases eq
    exact ⟨service,sessionOk,Nat.le_refl _,fun _ => Nat.le_succ _,fun _ => Nat.zero_le _,
      Iff.rfl,by simp [InitialState],by simp [InitialState]⟩

theorem WellState.cleared {c : client.Client} (h : WellState c) : WellState (Cleared c) :=
  ⟨h.service,h.session,Nat.le_refl _,fun _ => Nat.le_succ _,fun _ => Nat.zero_le _,
    h.identity,by simp [Cleared],by simp [Cleared]⟩

theorem Clear.progress {c : client.Client} (h : WellState c) : EpochProgress c (Cleared c) :=
  ⟨Nat.le_refl _,h.epoch⟩

theorem SignsIn.preserves {c session out} (h : SignsIn c session out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 := by
  rcases h with ⟨_,rfl⟩ | ⟨nonempty,rfl⟩
  · exact ⟨state,.refl _⟩
  · exact ⟨⟨state.service,nonempty,Nat.le_refl _,fun _ => Nat.le_succ _,fun _ => Nat.zero_le _,
      Iff.rfl,by simp [Cleared],by simp [Cleared]⟩,⟨Nat.le_refl _,state.epoch⟩⟩

theorem Refreshes.preserves {c cat etag out} (h : Refreshes c cat etag out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 := by
  rcases h with ⟨_,rfl⟩ | ⟨_,⟨⟨service,_,same⟩,rfl⟩ | ⟨_,rfl⟩⟩
  · exact ⟨state,.refl _⟩
  · exact ⟨⟨by simp [same],state.session,Nat.le_refl _,fun _ => Nat.le_succ _,fun _ => Nat.zero_le _,
      state.identity,by simp [Cleared],by simp [Cleared]⟩,⟨Nat.le_refl _,state.epoch⟩⟩
  · exact ⟨state,.refl _⟩

theorem WellState.deliveryBase {c : client.Client} (h : WellState c) : WellState (DeliveryBase c) := by
  cases mode : c.retention with
  | Multi => simpa only [DeliveryBase,mode] using h
  | Single =>
    unfold DeliveryBase
    rw [mode]
    exact ⟨h.service,h.session,Nat.le_refl _,fun _ => Nat.le_succ _,fun _ => h.singleHistory mode,
      h.identity,h.frames,h.tip⟩

theorem deliveryBase_progress {c : client.Client} (h : WellState c) : EpochProgress c (DeliveryBase c) := by
  cases mode : c.retention
  · exact ⟨by simp [DeliveryBase,mode],by simpa [DeliveryBase,mode] using h.epoch⟩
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
    all_goals first | exact .inl ⟨_,rfl⟩ | skip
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
    refine ⟨⟨state.service,state.session,issuedEpoch,?_,state.singleHistory,state.identity,
      state.frames,state.tip⟩,⟨monotone,epoch⟩,rfl⟩
    intro single
    change c.retention = .Single at single
    simp [IssuedState,single,generation]

private theorem refusal_mode (c : client.Client) (reason : client.Rejection) (state : WellState c) :
    WellState (Refusal c reason).2 ∧ (Refusal c reason).2.invalid_through = c.invalid_through ∧
      (Refusal c reason).2.floor = c.floor ∧ (Refusal c reason).2.history.val.length ≤ c.history.val.length := by
  cases mode : c.retention
  · simp only [Refusal,mode]
    exact ⟨⟨state.service,state.session,state.epoch,fun _ => state.singlePending mode,fun _ => Nat.zero_le _,
      state.identity,by simp,by simp⟩,trivial,trivial,Nat.zero_le _⟩
  · simp only [Refusal,mode]
    exact ⟨state,trivial,trivial,Nat.le_refl _⟩

theorem ReceivesMalformed.preserves {c t out} (h : ReceivesMalformed c t out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 ∧ out.2.floor = c.floor ∧
      out.2.history.val.length ≤ c.history.val.length := by
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · obtain ⟨valid,epoch,floor,size⟩ := refusal_mode (DeliveryBase c) .Malformed state.deliveryBase
    have unchanged : (DeliveryBase c).floor = c.floor ∧
        (DeliveryBase c).history = c.history ∧ (DeliveryBase c).issued = c.issued := by
      cases mode : c.retention <;> simp [DeliveryBase,mode]
    have sameIssued : (Refusal (DeliveryBase c) .Malformed).2.issued = c.issued := by
      cases mode : c.retention <;> simp [Refusal,DeliveryBase,mode]
    refine ⟨valid,⟨by rw [sameIssued]; exact Nat.le_refl _,by rw [epoch]; exact (deliveryBase_progress state).epoch⟩,
      floor.trans unchanged.1,?_⟩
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

theorem Delivers.effect {wellFormed projects c t r now out} (h : Delivers wellFormed projects c t r now out) :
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
      out.2.history.val.length = c.history.val.length+1 ∧ out.2.floor = some r.stamp.token := by
  obtain ⟨history,contents,rfl⟩ := h
  refine ⟨⟨before.service,before.session,before.epoch,before.singlePending,?_,by simp,?_,?_⟩,
    ⟨Nat.le_refl _,Nat.le_refl _⟩,by simp [contents],rfl⟩
  · intro single
    change history.val.length ≤ 1
    simp [contents,one single]
  · intro f mem
    change f ∈ history.val at mem
    rw [contents,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact ⟨(before.frames f old).1,congrArg some (keep f old).symm⟩
    · exact ⟨sameService,rfl⟩
  · intro f last
    change history.val.getLast? = some f at last
    simp [contents] at last
    subst f; rfl

theorem DeliveryEffect.preserves {c t r now out} (h : DeliveryEffect c t r now out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 ∧ out.2.history.val.length ≤ c.history.val.length + 1 := by
  have base := state.deliveryBase
  have advance := deliveryBase_progress state
  have sameHistory : (DeliveryBase c).history = c.history := by cases mode : c.retention <;> simp [DeliveryBase,mode]
  have sameCatalog : (DeliveryBase c).catalog = c.catalog := by cases mode : c.retention <;> simp [DeliveryBase,mode]
  cases h with
  | ignored => exact ⟨state,.refl _,Nat.le_succ _⟩
  | refused _ reason =>
    obtain ⟨valid,epoch,_,size⟩ := refusal_mode (DeliveryBase c) reason base
    have sameIssued : (Refusal (DeliveryBase c) reason).2.issued = (DeliveryBase c).issued := by
      cases mode : (DeliveryBase c).retention <;> simp [Refusal,mode]
    exact ⟨valid,advance.trans ⟨by rw [sameIssued]; exact Nat.le_refl _,by rw [epoch]; exact Nat.le_refl _⟩,
      Nat.le_trans size (by rw [sameHistory]; exact Nat.le_succ _)⟩
  | incomplete _ single =>
    exact ⟨⟨base.service,base.session,base.epoch,base.singlePending,fun _ => Nat.zero_le _,
      base.identity,by simp,by simp⟩,⟨advance.issued,advance.epoch⟩,Nat.zero_le _⟩
  | replaced valid service _ _ installed =>
    have service' : (Cleared (DeliveryBase c)).catalog.service = some r.stamp.service := by
      exact (congrArg descriptor.Catalog.service sameCatalog).trans (valid.2.2.2.2.trans (congrArg some service.symm))
    obtain ⟨after,issued,n,_⟩ := live_install installed base.cleared service' (by simp [Cleared]) (fun _ => rfl)
    exact ⟨after,advance.trans ((Clear.progress base).trans issued),by simp [n,Cleared]⟩
  | appended valid service _ multi noSwitch installed =>
    have service' : (DeliveryBase c).catalog.service = some r.stamp.service := by
      exact (congrArg descriptor.Catalog.service sameCatalog).trans (valid.2.2.2.2.trans (congrArg some service.symm))
    have agrees (f : client.Frame) (mem : f ∈ (DeliveryBase c).history.val) :
        f.stamp.subject = r.stamp.subject := by
      have who := (base.frames f mem).2
      have current : c.subject = some f.stamp.subject := by simpa [DeliveryBase,multi] using who
      exact Classical.byContradiction (fun ne => noSwitch ⟨_,current,ne⟩)
    have never : (DeliveryBase c).retention = .Single → (DeliveryBase c).history.val = [] := by simp [DeliveryBase,multi]
    obtain ⟨after,issued,n,_⟩ := live_install installed base service' agrees never
    exact ⟨after,advance.trans issued,by rw [n,sameHistory]; exact Nat.le_refl _⟩

theorem Delivers.preserves {wellFormed projects c t r now out} (h : Delivers wellFormed projects c t r now out)
    (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 ∧ out.2.history.val.length ≤ c.history.val.length + 1 :=
  h.effect.preserves state

#print axioms Delivers.preserves
#print axioms Dispatches.preserves
end AuthzProof.Client
