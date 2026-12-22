module
public import AuthzProof.ClientReceiveCollision
public import AuthzProof.Freshness

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
namespace AuthzProof.Client
open Gives Grants Freshness ClientLaws

abbrev ReceiptLimit : Nat := 4096
abbrev EnvelopeReply := core.result.Result Unit client.Rejection

def ProfileFits (p maximum : context.Profile) : Prop :=
  p = .GrantShaped ∨ maximum = .ScopedClaims

def BadEnvelope (r : context.Response) : Prop :=
  r.stamp.token.bytes.val = [] ∨ r.stamp.subject.bytes.val = [] ∨
    r.stamp.descriptor_etag.bytes.val = [] ∨
    ReceiptLimit < r.contexts.val.length + r.discarded.val ∨ ContextCollision r.contexts.val

/-- The context codec owns the ordering and uniqueness of the key table.
The validator returns a wire-level error for every table it refuses. -/
def KeyTableCheck (wellFormed : Slice context.KeySet → Prop) : Prop :=
  ∀ sets, ∃ answer, context.codec.validate_response_key_sets sets = .ok answer ∧
    (answer = .Ok () ↔ wellFormed sets)

def Envelope (wellFormed : Slice context.KeySet → Prop) (r : context.Response) (service : Str)
    (maximum : context.Profile) (now : freshness.Timestamp) : EnvelopeReply → Prop :=
  Pick (r.stamp.service ≠ service) (· = .Err .WrongService)
    (Pick (¬ ProfileFits r.profile maximum) (· = .Err .WrongProfile)
      (Pick (¬ EarlierInstant now r.stamp.expires) (· = .Err .Expired)
        (Pick (BadEnvelope r ∨ ¬ wellFormed r.key_sets) (· = .Err .Malformed) (· = .Ok ()))))

theorem Envelope.accepted {wellFormed r service maxP now}
    (h : Envelope wellFormed r service maxP now (.Ok ())) :
    r.stamp.service = service ∧ ProfileFits r.profile maxP ∧ EarlierInstant now r.stamp.expires ∧
      ¬ BadEnvelope r ∧ wellFormed r.key_sets := by
  simpa [Envelope,Pick] using h

theorem Envelope.bounds {wellFormed r service maxP now}
    (h : Envelope wellFormed r service maxP now (.Ok ())) :
    r.contexts.val.length + r.discarded.val ≤ ReceiptLimit :=
  Nat.le_of_not_gt (fun tooMany => h.accepted.2.2.2.1 (.inr (.inr (.inr (.inl tooMany)))))

set_option linter.unusedSimpArgs false in
theorem envelope {wellFormed : Slice context.KeySet → Prop} (keyCheck : KeyTableCheck wellFormed)
    (r : context.Response) (service : Str) (maximum : context.Profile) (now : freshness.Timestamp) :
    Gives Eq (client.envelope r service maximum now) (Envelope wellFormed r service maximum now) := by
  obtain ⟨p,profile,profileSpec⟩ := profile_within_iff r.profile maximum
  obtain ⟨e,expiry,expirySpec⟩ := Freshness.is_expired_at_iff r.stamp.expires now
  obtain ⟨d,duplicates,duplicateSpec⟩ := response_context_collision r.contexts
  obtain ⟨keys,checked,keysSpec⟩ := keyCheck r.key_sets
  have empty (s : Str) : alloc.string.String.is_empty s = .ok (decide (s.bytes.val = [])) :=
    textIsEmpty s
  unfold client.envelope Envelope
  simp only [string_ne_str, bind_ok,profile,expiry]
  by_cases goodService : r.stamp.service = service
  case' neg =>
    simp [goodService]
    exact (ret rfl).same (fun _ => by simp [Pick,goodService])
  simp only [goodService,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
  cases p
  case' false =>
    exact (ret rfl).same (fun _ => by simp [Pick,ProfileFits,← profileSpec])
  simp only [ite_true]
  cases e
  case' true =>
    exact (ret rfl).same (fun _ => by simp [Pick,ProfileFits,← profileSpec,← expirySpec])
  simp only [Bool.false_eq_true,ite_false,empty,bind_ok]
  by_cases token : r.stamp.token.bytes.val = [] <;> by_cases subject : r.stamp.subject.bytes.val = [] <;>
    by_cases etag : r.stamp.descriptor_etag.bytes.val = [] <;> simp [token,subject,etag] <;>
    first | exact (ret rfl).same (fun _ => by simp [Pick,ProfileFits,← profileSpec,← expirySpec,BadEnvelope,token,subject,etag]) | skip
  have ctxLen : (Vec.len r.contexts).val = r.contexts.val.length := Vec.len_val _
  by_cases big : ReceiptLimit < r.contexts.val.length
  · have over : Vec.len r.contexts > (⟨4096,by decide⟩ : Std.Usize) := by
      change ReceiptLimit < (Vec.len r.contexts).val; rwa [ctxLen]
    simp only [client.max_contexts,bind_ok,over,ite_true]
    have wide : ReceiptLimit < r.contexts.val.length + r.discarded.val := by omega
    exact (ret rfl).same (fun _ => by simp [Pick,ProfileFits,← profileSpec,← expirySpec,BadEnvelope,wide])
  · have room : r.contexts.val.length ≤ ReceiptLimit := Nat.le_of_not_gt big
    have over : ¬ Vec.len r.contexts > (⟨4096,by decide⟩ : Std.Usize) := by
      change ¬ ReceiptLimit < (Vec.len r.contexts).val; rwa [ctxLen]
    let space : Std.Usize :=
      ⟨ReceiptLimit-r.contexts.val.length,Nat.lt_of_le_of_lt (Nat.sub_le ..) (by decide)⟩
    have le : (Vec.len r.contexts).val ≤ (⟨4096,by decide⟩ : Std.Usize).val := by rwa [ctxLen]
    have sub : ((⟨4096,by decide⟩ : Std.Usize) - Vec.len r.contexts) = Result.ok space :=
      (UScalar.sub_of_le _ _ le).trans (congrArg Result.ok (UScalar.val_inj (by
        change ReceiptLimit - (Vec.len r.contexts).val = ReceiptLimit - r.contexts.val.length
        rw [ctxLen])))
    have discarded : r.discarded > space ↔ ReceiptLimit < r.contexts.val.length + r.discarded.val := by
      change ReceiptLimit - r.contexts.val.length < r.discarded.val ↔ _
      omega
    simp only [client.max_contexts,bind_ok,over,ite_false,sub,alloc.vec.Vec.deref_eq,duplicates,checked]
    by_cases tooMany : ReceiptLimit < r.contexts.val.length + r.discarded.val
    · simp only [discarded.mpr tooMany,ite_true]
      exact (ret rfl).same (fun _ => by simp [Pick,ProfileFits,← profileSpec,← expirySpec,
        BadEnvelope,token,subject,etag,tooMany])
    · have fits : ¬ r.discarded > space := fun h => tooMany (discarded.mp h)
      simp only [fits,ite_false]
      cases d <;> cases keys <;>
        exact (ret rfl).same (fun _ => by simp [Pick,ProfileFits,← profileSpec,← expirySpec,
          BadEnvelope,token,subject,etag,tooMany,← duplicateSpec,← keysSpec])

def CompleteRoot (r : context.Response) (contexts : Slice client.Projected) : Prop :=
  r.discarded.val = 0 ∧
    ∃ original accepted, r.contexts.val = [original] ∧ contexts.val = [accepted] ∧
      accepted.anchor.segments.val = [] ∧ original.descendants_omitted = false

set_option linter.unusedSimpArgs false in
theorem complete_root (r : context.Response) (contexts : Slice client.Projected) :
    Tests (client.complete_root r contexts) (CompleteRoot r contexts) := by
  by_cases dropped : r.discarded = ZeroIndex
  case' neg =>
    have nonzero : r.discarded.val ≠ 0 := fun h => dropped (UScalar.val_inj (show r.discarded.val = ZeroIndex.val from h))
    exact ⟨false,by simp [client.complete_root,dropped],by simp [CompleteRoot,nonzero]⟩
  have zero : r.discarded.val = 0 := congrArg UScalar.val dropped
  by_cases original : r.contexts.val.length = 1
  · have oneOriginal : Vec.len r.contexts = (⟨1,by decide⟩ : Std.Usize) := UScalar.val_inj (by simpa)
    obtain ⟨item,list⟩ := List.length_eq_one_iff.mp original
    by_cases expanded : contexts.val.length = 1
    · have oneExpanded : Slice.len contexts = (⟨1,by decide⟩ : Std.Usize) := UScalar.val_inj (by simpa)
      obtain ⟨view,list'⟩ := List.length_eq_one_iff.mp expanded
      have atItem : r.contexts.val[ZeroIndex.val]? = some item := by rw [list]; rfl
      have atView : contexts.val[ZeroIndex.val]? = some view := by rw [list']; rfl
      have readItem := SchemaRules.index_known atItem
      have readView : Slice.index_usize contexts ZeroIndex = .ok view :=
        Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp atView)
      cases omitted : item.descendants_omitted <;> by_cases root : view.anchor.segments.val = [] <;>
        simp [Tests,client.complete_root,CompleteRoot,oneOriginal,oneExpanded,readItem,readView,
          nameIsRoot,root,omitted,dropped,list,list',zero]
    · have ne : Slice.len contexts ≠ (⟨1,by decide⟩ : Std.Usize) := fun h => expanded (by simpa using congrArg UScalar.val h)
      have no : ¬ CompleteRoot r contexts := by
        rintro ⟨_,_,view,_,shape,_,_⟩
        exact expanded (by simp [shape])
      exact ⟨false,by simp [client.complete_root,dropped,oneOriginal,ne],by simp [no]⟩
  · have ne : Vec.len r.contexts ≠ (⟨1,by decide⟩ : Std.Usize) := fun h => original (by simpa using congrArg UScalar.val h)
    have no : ¬ CompleteRoot r contexts := by
      rintro ⟨_,item,_,shape,_,_,_⟩
      exact original (by simp [shape])
    exact ⟨false,by simp [client.complete_root,dropped,ne],by simp [no]⟩

#print axioms envelope
#print axioms complete_root
end AuthzProof.Client
