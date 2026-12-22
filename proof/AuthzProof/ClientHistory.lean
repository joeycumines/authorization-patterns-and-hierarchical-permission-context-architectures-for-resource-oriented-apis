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

inductive Output where
  | sent (result : SendReply)
  | updated (result : core.result.Result Unit client.ClientError)
  | delivered (receipt : client.Receipt)
  | invalidated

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

def Reports {α : Type} (observe : α → Output) (law : α × client.Client → Prop) (out : Turn) : Prop :=
  ∃ result, law result ∧ out = tag observe result

def Law (wellFormed : Slice context.KeySet → Prop) (projects : Projection)
    (c : client.Client) : Input → Turn → Prop
  | .dispatch as p => Reports .sent (Dispatches c as p)
  | .root => Reports .sent (Dispatches c ⟨[RootName],by decide⟩ .GrantShaped)
  | .signIn s => Reports .updated (SignsIn c s)
  | .refresh cat etag => Reports .updated (Refreshes c cat etag)
  | .receive t r now => Reports .delivered (Delivers wellFormed projects c t r now)
  | .malformed t => Reports .delivered (ReceivesMalformed c t)
  | .invalidate => (· = (.invalidated,Cleared c))

private theorem reports {α : Type} {x : Result (α × client.Client)} {law}
    (exactly : Gives Eq x law) (observe : α → Output) :
    Gives Eq (x >>= fun r => .ok (tag observe r)) (Reports observe law) := by
  obtain ⟨actual,_,run,rfl,spec⟩ := exactly
  exact known run ((ret rfl).same (fun out => by simp [Reports,spec]))

def StepRoom (wellFormed : Slice context.KeySet → Prop) (c : client.Client) : Input → Prop
  | .receive t r now => AppendRoom wellFormed c t r now
  | _ => True

theorem step_exact {wellFormed projects} (table : KeyTableCheck wellFormed)
    (projection : ProjectionChecks projects) (c : client.Client) (input : Input)
    (fits : StepRoom wellFormed c input) : Gives Eq (call c input) (Law wellFormed projects c input) := by
  cases input with
  | dispatch as p => exact reports (dispatch c as p) .sent
  | root => exact reports (dispatch_root c) .sent
  | signIn session => exact reports (sign_in c session) .updated
  | refresh catalog tag => exact reports (refresh_catalog c catalog tag) .updated
  | receive t r now => exact reports (receive table projection c t r now fits) .delivered
  | malformed t => exact reports (receive_malformed c t) .delivered
  | invalidate => exact known (invalidate c) (ret rfl)

def Deliveries : Input → List Nat
  | .receive t _ _ | .malformed t => [t.generation.val]
  | _ => []

def Charged : Input → Output → List Nat
  | .receive t _ _, .delivered (.Accepted ..) => [t.generation.val]
  | _, _ => []

/-- Histories count admitted frames against consumed ticket generations.
The charge is only a proof witness, independent of ordering of opaque tokens. -/
structure Accounted (c : client.Client) (used : List Nat) : Prop where
  distinct : used.Nodup
  issued : ∀ g ∈ used, 0 < g ∧ g ≤ c.issued.val
  frames : c.history.val.length ≤ used.length

theorem Accounted.receive_room {wellFormed c t r now used} (accounted : Accounted c used)
    (fresh : t.generation.val ∉ used) : AppendRoom wellFormed c t r now := by
  intro current _ _ _ _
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
  have capacity := c.issued.bound
  change c.history.val.length + 1 < UScalarTy.U64.size
  simp at length
  omega

private theorem DeliveryEffect.charged {c t r now out}
    (h : DeliveryEffect c t r now out) :
    out.2.history.val.length ≤ c.history.val.length + (Charged (.receive t r now) (.delivered out.1)).length ∧
      ∀ g ∈ Charged (.receive t r now) (.delivered out.1), 0 < g ∧ g ≤ out.2.issued.val := by
  have counts : (DeliveryBase c).history = c.history ∧ (DeliveryBase c).issued = c.issued := by
    cases mode : c.retention <;> simp [DeliveryBase,mode]
  cases h with
  | ignored _ => simp [Charged]
  | refused _ reason =>
    cases mode : c.retention <;> simp [Refusal,DeliveryBase,mode,Charged]
  | incomplete _ mode => simp [Charged]
  | replaced ticket _ _ _ installed =>
    obtain ⟨_,len,eq⟩ := installed
    subst out
    simp only [Charged,List.length_cons,List.length_nil,List.mem_singleton]
    constructor
    · simp [len,Cleared]
    · rintro g rfl
      exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) ticket.1,by simpa [Cleared,counts.2] using ticket.2.1⟩
  | appended ticket _ _ _ _ installed =>
    obtain ⟨_,len,eq⟩ := installed
    subst out
    simp only [Charged,List.length_cons,List.length_nil,List.mem_singleton]
    constructor
    · simp [len,counts.1]
    · rintro g rfl
      exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) ticket.1,by simpa [counts.2] using ticket.2.1⟩

theorem Law.preserves {wellFormed projects c i out} (h : Law wellFormed projects c i out) (state : WellState c) :
    WellState out.2 ∧ EpochProgress c out.2 ∧
      out.2.history.val.length ≤ c.history.val.length + (Charged i out.1).length ∧
      ∀ g ∈ Charged i out.1, 0 < g ∧ g ≤ out.2.issued.val := by
  cases i with
  | invalidate =>
    subst out
    exact ⟨state.cleared,Clear.progress state,Nat.zero_le _,by simp [Charged]⟩
  | dispatch as p =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch,same⟩ := Dispatches.preserves law state
    exact ⟨well,epoch,by simp [tag,Charged,same],by simp [tag,Charged]⟩
  | root =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch,same⟩ := Dispatches.preserves law state
    exact ⟨well,epoch,by simp [tag,Charged,same],by simp [tag,Charged]⟩
  | signIn s =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch⟩ := SignsIn.preserves law state
    refine ⟨well,epoch,?_,by simp [tag,Charged]⟩
    rcases law with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [tag,Charged,Cleared]
  | refresh cat etag =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch⟩ := Refreshes.preserves law state
    refine ⟨well,epoch,?_,by simp [tag,Charged]⟩
    rcases law with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ <;> simp [tag,Charged,Cleared]
  | receive t r now =>
    obtain ⟨⟨receipt,next⟩,law,rfl⟩ := h
    obtain ⟨well,epoch,_⟩ := Delivers.preserves law state
    obtain ⟨size,charged⟩ := DeliveryEffect.charged (Delivers.effect law)
    exact ⟨well,epoch,size,charged⟩
  | malformed t =>
    obtain ⟨r,law,rfl⟩ := h
    obtain ⟨well,epoch,_,size⟩ := ReceivesMalformed.preserves law state
    exact ⟨well,epoch,by simpa [tag,Charged] using size,by simp [tag,Charged]⟩

theorem Charged.sublist (i : Input) (out : Output) : List.Sublist (Charged i out) (Deliveries i) := by
  cases i <;> cases out <;> first | exact .slnil | exact .cons _ .slnil | skip
  cases ‹client.Receipt› <;> first | exact .slnil | exact .cons _ .slnil | exact .cons_cons _ .slnil

def Generations (inputs : List Input) : List Nat := inputs.flatMap Deliveries

theorem trace {wellFormed projects} (table : KeyTableCheck wellFormed) (projection : ProjectionChecks projects)
    {c : client.Client} (state : WellState c) {used : List Nat} (accounting : Accounted c used)
    (inputs : List Input) (linear : (used ++ Generations inputs).Nodup) :
    ∃ outputs last, Trace (Executes call) c inputs outputs last ∧ WellState last ∧
      ∀ os q, (Trace (Executes call) c inputs os q ↔ Trace (Law wellFormed projects) c inputs os q) ∧
        (Trace (Law wellFormed projects) c inputs os q ↔ os = outputs ∧ q = last) := by
  induction inputs generalizing c used with
  | nil =>
    refine ⟨[],c,.nil,state,fun os q => ?_⟩
    exact ⟨⟨fun h => by cases h; exact .nil,fun h => by cases h; exact .nil⟩,
      ⟨fun h => by cases h; exact ⟨rfl,rfl⟩,by rintro ⟨rfl,rfl⟩; exact .nil⟩⟩
  | cons i rest ih =>
    have room : StepRoom wellFormed c i := by
      cases i with
      | receive t _ _ =>
        apply accounting.receive_room
        intro mem
        exact (List.nodup_append.mp linear).2.2 _ mem _ (by simp [Generations,Deliveries]) rfl
      | _ => trivial
    obtain ⟨o,_,run,rfl,spec⟩ := step_exact table projection c i room
    have step := (spec o).mpr rfl
    obtain ⟨valid,epoch,bound,charges⟩ := step.preserves state
    let nextUsed := used ++ Charged i o.1
    have sub : List.Sublist (nextUsed ++ Generations rest) (used ++ Generations (i::rest)) := by
      simpa only [nextUsed,Generations,List.flatMap_cons,List.append_assoc] using
        (List.Sublist.refl used).append ((Charged.sublist i o.1).append (List.Sublist.refl (Generations rest)))
    have future := linear.sublist sub
    have nextAccounting : Accounted o.2 nextUsed := by
      refine ⟨(List.nodup_append.mp future).1,?_,?_⟩
      case refine_2 =>
        simp only [nextUsed,List.length_append]
        exact Nat.le_trans bound (Nat.add_le_add_right accounting.frames _)
      intro g mem
      rcases List.mem_append.mp mem with prior | new
      · exact ⟨(accounting.issued g prior).1,Nat.le_trans (accounting.issued g prior).2 epoch.issued⟩
      · exact charges g new
    obtain ⟨outputs,last,actual,well,exactly⟩ := ih valid nextAccounting future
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

theorem client_history {wellFormed projects} (table : KeyTableCheck wellFormed) (projection : ProjectionChecks projects)
    (cat : descriptor.Catalog) (session : Str) (retention : client.Retention)
    (inputs : List Input) (linear : (Generations inputs).Nodup) :
    ∃ initial, client.Client.new cat session retention = .ok initial ∧
      Initializes cat session retention initial ∧
      match initial with
      | .Err _ => True
      | .Ok start => ∃ outputs last, Trace (Executes call) start inputs outputs last ∧ WellState last ∧
          ∀ os q, (Trace (Executes call) start inputs os q ↔ Trace (Law wellFormed projects) start inputs os q) ∧
            (Trace (Law wellFormed projects) start inputs os q ↔ os = outputs ∧ q = last) := by
  obtain ⟨initial,_,exec,rfl,spec⟩ := initializes cat session retention
  have init := (spec initial).mpr rfl
  refine ⟨initial,exec,init,?_⟩
  cases initial with
  | Err e => trivial
  | Ok c =>
    have empty : c.history.val = [] := by
      rcases init with ⟨_,bad⟩ | ⟨_,⟨_,bad⟩ | ⟨_,eq⟩⟩
      · cases bad
      · cases bad
      · cases eq; rfl
    exact trace table projection init.well
      (show Accounted c [] from ⟨by simp,by simp,by simp [empty]⟩) inputs (by simpa using linear)

theorem epoch_progress {wellFormed projects c inputs outputs last}
    (trace : Trace (Law wellFormed projects) c inputs outputs last) (state : WellState c) :
    EpochProgress c last := by
  induction trace with
  | nil => exact .refl _
  | cons first _ ih =>
    obtain ⟨next,epoch,_⟩ := first.preserves state
    exact epoch.trans (ih next)

theorem no_resurrection {wellFormed projects c inputs outputs last} {ticket : client.Ticket}
    (trace : Trace (Law wellFormed projects) c inputs outputs last) (state : WellState c)
    (cancelled : ticket.generation.val ≤ c.invalid_through.val) (r : context.Response) (now : freshness.Timestamp) :
    client.Client.receive last ticket r now = .ok (.Ignored,last) := by
  have barrier := (epoch_progress trace state).epoch
  exact ignore_reply (fun valid => Nat.not_lt_of_ge (Nat.le_trans cancelled barrier) valid.1) r now

#print axioms step_exact
#print axioms client_history
#print axioms no_resurrection
end AuthzProof.ClientHistory
