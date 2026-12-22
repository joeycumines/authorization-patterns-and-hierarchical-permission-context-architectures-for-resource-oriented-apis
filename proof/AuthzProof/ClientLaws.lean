module
public import AuthzProof.Client

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
namespace AuthzProof.ClientLaws
open Gives Client

def Cleared (c : client.Client) : client.Client :=
  {c with invalid_through := c.issued, history := Vec.new _}

theorem invalidate (c : client.Client) : client.Client.invalidate c = .ok (Cleared c) := rfl

def SignsIn (c : client.Client) (session : Str) : Update → Prop :=
  Pick (session.bytes.val = []) (· = (.Err .EmptySession,c))
    (· = (.Ok (),{Cleared c with session,subject := none,floor := none}))

def SameService (a b : descriptor.Catalog) : Prop :=
  ∃ service, a.service = some service ∧ b.service = some service

def Refreshes (c : client.Client) (catalog : descriptor.Catalog) (etag : Str) : Update → Prop :=
  Pick (etag.bytes.val = []) (· = (.Err .EmptyEtag,c))
    (Pick (SameService c.catalog catalog) (· = (.Ok (), {Cleared c with catalog,loaded_etag := some etag}))
      (· = (.Err .NoService,c)))

theorem sign_in (c : client.Client) (session : Str) :
    Gives Eq (client.Client.sign_in c session) (SignsIn c session) := by
  have empty : core.str.Str.is_empty session = .ok (decide (session.bytes.val = [])) := is_empty _
  by_cases h : session.bytes.val = [] <;> simp [client.Client.sign_in,empty,h,invalidate] <;>
    exact (ret rfl).same (fun _ => by simp [SignsIn,Pick,h])

theorem str_ne (a b : Str) :
    core.cmp.impls.PartialEqShared.ne core.str.traits.PartialEqStr a b = .ok (!decide (a = b)) := by
  change (Str.eq a b >>= _) = _
  have eq : Str.eq a b = .ok (decide (a = b)) := textEquality a b
  rw [eq,bind_ok]
  rfl

theorem text_eq (a b : Str) : alloc.string.String.eq a b = .ok (decide (a = b)) := textEquality a b

theorem string_ne_str (a b : Str) : alloc.string.String.ne_str a b = .ok (!decide (a = b)) := by
  change (alloc.string.String.eq a b >>= _) = _
  rw [textEquality,bind_ok]
  rfl

theorem refresh_catalog (c : client.Client) (catalog : descriptor.Catalog) (etag : Str) :
    Gives Eq (client.Client.refresh_catalog c catalog etag) (Refreshes c catalog etag) := by
  have empty : core.str.Str.is_empty etag = .ok (decide (etag.bytes.val = [])) := is_empty _
  by_cases h : etag.bytes.val = []
  · simp [client.Client.refresh_catalog,empty,h]
    exact (ret rfl).same (fun _ => by simp [Refreshes,Pick,h])
  simp only [client.Client.refresh_catalog,empty,h,decide_false,bind_ok,Bool.false_eq_true,ite_false,api_service]
  cases live : c.catalog.service <;> cases returned : catalog.service
  all_goals first | exact (ret rfl).same (fun _ => by simp [Refreshes,Pick,h,SameService,live,returned]) | skip
  rename_i a b
  by_cases same : a = b <;>
    simp [str_ne,same,invalidate] <;>
    exact (ret rfl).same (fun _ => by simp [Refreshes,Pick,h,SameService,live,returned,same,eq_comm])

def CurrentTicket (c : client.Client) (t : client.Ticket) : Prop :=
  c.invalid_through.val < t.generation.val ∧ t.generation.val ≤ c.issued.val ∧
  t.session = c.session ∧ t.retention = c.retention ∧ c.catalog.service = some t.service

/-- A current Single delivery finishes its one outstanding fetch even
when the envelope later fails. A Multi ticket is consumed by Rust ownership. -/
def DeliveryBase (c : client.Client) : client.Client :=
  match c.retention with
  | .Single => {c with invalid_through := c.issued}
  | .Multi => c

def Takes (c : client.Client) (t : client.Ticket) : Bool × client.Client → Prop :=
  Pick (CurrentTicket c t) (· = (true, DeliveryBase c)) (· = (false,c))

private theorem retention_ne (a b : client.Retention) :
    core.cmp.PartialEq.ne.trait_default client.Retention.Insts.CoreCmpPartialEqRetention a b =
      .ok (match a,b with | .Single,.Single | .Multi,.Multi => false | _,_ => true) := by
  cases a <;> cases b <;> rfl

set_option linter.unusedSimpArgs false in
theorem take (c : client.Client) (t : client.Ticket) :
    Gives Eq (client.Client.take c t) (Takes c t) := by
  by_cases stale : t.generation ≤ c.invalid_through
  · have late : ¬ c.invalid_through.val < t.generation.val := Nat.not_lt_of_ge stale
    simp [client.Client.take,stale]
    exact (ret rfl).same (fun _ => by simp [Takes,Pick,CurrentTicket,late])
  have since : c.invalid_through.val < t.generation.val := Nat.lt_of_not_ge stale
  by_cases future : t.generation > c.issued
  · have outside : ¬ t.generation.val ≤ c.issued.val := Nat.not_le_of_gt future
    simp [client.Client.take,stale,future]
    exact (ret rfl).same (fun _ => by simp [Takes,Pick,CurrentTicket,outside])
  have issued : t.generation.val ≤ c.issued.val := Nat.le_of_not_gt future
  simp only [client.Client.take,stale,future,ite_false,stringNe,bind_ok]
  by_cases session : t.session = c.session
  case neg =>
    simp [session]
    exact (ret rfl).same (fun _ => by simp [Takes,Pick,CurrentTicket,session])
  simp only [session,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,retention_ne,bind_ok]
  cases mode : c.retention <;> cases ticketMode : t.retention <;>
    cases service : c.catalog.service <;>
    simp [mode,ticketMode,service,api_service,string_ne_str,single_test]
  all_goals
    first | exact (ret rfl).same (fun _ => by simp [Takes,Pick,CurrentTicket,since,issued,session,mode,ticketMode,service,DeliveryBase]) | skip
  all_goals
    rename_i s
    by_cases eq : t.service = s <;> simp [eq] <;>
      exact (ret rfl).same (fun _ => by
        simp only [Takes,Pick,CurrentTicket,since,issued,session,mode,ticketMode,service,
          Option.some.injEq,true_and,DeliveryBase]
        have symmetric : s = t.service ↔ t.service = s := eq_comm
        simp [symmetric,eq])

theorem ignores {c : client.Client} {t : client.Ticket} (stale : ¬ CurrentTicket c t) :
    client.Client.take c t = .ok (false,c) := ((take c t).iff _).mpr (.inr ⟨stale,rfl⟩)

theorem takes_current {c : client.Client} {t : client.Ticket} (valid : CurrentTicket c t) :
    client.Client.take c t = .ok (true,DeliveryBase c) := ((take c t).iff _).mpr (.inl ⟨valid,rfl⟩)

def Refusal (c : client.Client) (reason : client.Rejection) : Delivery :=
  match c.retention with
  | .Single => (.Cleared reason,{c with history := Vec.new _})
  | .Multi => (.Rejected reason,c)

theorem reject (c : client.Client) (reason : client.Rejection) :
    client.Client.reject c reason = .ok (Refusal c reason) := by
  cases h : c.retention <;> simp [client.Client.reject,Refusal,h]

def ReceivesMalformed (c : client.Client) (t : client.Ticket) : Delivery → Prop :=
  Pick (CurrentTicket c t) (· = Refusal (DeliveryBase c) .Malformed) (· = (.Ignored,c))

theorem receive_malformed (c : client.Client) (t : client.Ticket) :
    Gives Eq (client.Client.receive_malformed c t) (ReceivesMalformed c t) := by
  by_cases valid : CurrentTicket c t
  · simp only [client.Client.receive_malformed,takes_current valid,bind_ok,ite_true,reject]
    exact (ret rfl).same (fun _ => by simp [ReceivesMalformed,Pick,valid])
  · simp only [client.Client.receive_malformed,ignores valid,bind_ok,Bool.false_eq_true,ite_false]
    exact (ret rfl).same (fun _ => by simp [ReceivesMalformed,Pick,valid])

def SwitchesSubject (current : Option Str) (incoming : Str) : Prop :=
  ∃ s, current = some s ∧ s ≠ incoming

theorem subject_changed (current : Option Str) (incoming : Str) :
    ∃ b, client.subject_changed current incoming = .ok b ∧ (b = true ↔ SwitchesSubject current incoming) := by
  cases current
  · exact ⟨false,rfl,by simp [SwitchesSubject]⟩
  · exact ⟨_,stringNe _ _,by simp [SwitchesSubject]⟩

def FloorAllows (switches : Prop) (current sent : Option Str) (token : Str) : Prop :=
  match current with
  | none => True
  | some floor => sent = some floor ∨ (¬ switches ∧ floor = token)

theorem same_optional_text (a b : Option Str) : client.same_opt_text a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [client.same_opt_text,text_eq]

theorem multi_floor (switched : Bool) (current sent : Option Str) (token : Str) :
    ∃ b, client.multi_floor_ok switched current sent token = .ok b ∧
      (b = true ↔ FloorAllows (switched = true) current sent token) := by
  cases current
  · cases switched <;> exact ⟨true,rfl,by simp [FloorAllows]⟩
  · rename_i floor
    cases switched <;> by_cases pushed : sent = some floor <;> by_cases repeats : floor = token <;>
      simp [client.multi_floor_ok,FloorAllows,pushed,repeats,same_optional_text,text_eq,core.option.Option.is_some]
    exact (Classical.em _).symm

theorem invalidated_never_current {c : client.Client} {t : client.Ticket}
    (issued : t.generation.val ≤ c.issued.val) : ¬ CurrentTicket (Cleared c) t :=
  fun live => Nat.not_lt_of_ge issued live.1

#print axioms take
#print axioms refresh_catalog
#print axioms multi_floor
end AuthzProof.ClientLaws
