module
public import AuthzProof.Gives
public import AuthzProof.Prefix

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
namespace AuthzProof.Client
open Gives

abbrev InitReply := core.result.Result client.Client client.ClientError
abbrev SendReply := core.result.Result (context.Query × client.Ticket) client.ClientError
abbrev SendResult := SendReply × client.Client
abbrev Update := core.result.Result Unit client.ClientError × client.Client
abbrev Delivery := client.Receipt × client.Client
abbrev ZeroIndex : Std.Usize := ⟨0,by decide⟩
abbrev RootName : name.Name := ⟨Str.ofBytes [],Vec.new _⟩

theorem api_service (c : descriptor.Catalog) : descriptor.Catalog.api_service c = .ok c.service := by
  cases h : c.service <;> simp [descriptor.Catalog.api_service,h,alloc.string.String.deref,alloc.string.String.as_str]

theorem is_empty (v : Vec α) : Vec.is_empty v = .ok (decide (v.val = [])) := by
  rw [Vec.is_empty, Vec.len_val]
  cases v.val <;> rfl

theorem clone_optional_text (value : Option Str) :
    core.option.Option.clone alloc.string.CloneString value = .ok value :=
  core.option.Option.clone_eq_self_iff.mpr (fun a _ => textClone a)

def InitialState (cat : descriptor.Catalog) (session : Str) (retention : client.Retention) : client.Client :=
  ⟨cat,session,retention,⟨0,by decide⟩,⟨0,by decide⟩,none,none,none,Vec.new _⟩

def Initializes (cat : descriptor.Catalog) (session : Str) (retention : client.Retention) : InitReply → Prop :=
  Pick (cat.service = none) (· = .Err .NoService)
    (Pick (session.bytes.val = []) (· = .Err .EmptySession) (· = .Ok (InitialState cat session retention)))

theorem initializes (cat : descriptor.Catalog) (session : Str) (retention : client.Retention) :
    Gives Eq (client.Client.new cat session retention) (Initializes cat session retention) := by
  unfold client.Client.new Initializes
  rw [api_service,bind_ok]
  cases h : cat.service
  · exact (ret rfl).same (fun _ => by simp [Pick,h])
  · have empty : core.str.Str.is_empty session = .ok (decide (session.bytes.val = [])) := is_empty _
    simp only [core.option.Option.is_none,Bool.false_eq_true,ite_false,empty,bind_ok]
    by_cases s : session.bytes.val = [] <;>
      simp only [s,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true] <;>
      exact (ret rfl).same (fun _ => by simp [Pick,h,s,InitialState])

theorem dispatch_no_service (c : client.Client) (anchors : Vec name.Name)
    (maximum : context.Profile) (h : c.catalog.service = none) :
    client.Client.dispatch c anchors maximum = .ok (.Err .NoService,c) := by
  simp [client.Client.dispatch,api_service,h]

theorem dispatch_empty_anchors (c : client.Client) (anchors : Vec name.Name)
    (maximum : context.Profile) (service : Str) (h : c.catalog.service = some service)
    (empty : anchors.val = []) :
    client.Client.dispatch c anchors maximum = .ok (.Err .EmptyAnchors,c) := by
  simp [client.Client.dispatch,api_service,h,is_empty,empty]

theorem profile_within_iff (p maxP : context.Profile) :
    ∃ b, client.profile_within p maxP = .ok b ∧
      (b = true ↔ p = .GrantShaped ∨ maxP = .ScopedClaims) := by
  cases p <;> cases maxP <;> simp [client.profile_within]

theorem retention_single (r : client.Retention) :
    ∃ b, client.Retention.Insts.CoreCmpPartialEqRetention.eq r .Single = .ok b ∧
      (b = true ↔ r = .Single) := by
  cases r <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

theorem single_test (r : client.Retention) :
    client.Retention.Insts.CoreCmpPartialEqRetention.eq r .Single =
      .ok (match r with | .Single => true | .Multi => false) := by cases r <;> rfl

theorem multi_test (r : client.Retention) :
    client.Retention.Insts.CoreCmpPartialEqRetention.eq r .Multi =
      .ok (match r with | .Single => false | .Multi => true) := by cases r <;> rfl

end AuthzProof.Client
