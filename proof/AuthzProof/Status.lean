module
public import AuthzProof.Literals
public import AuthzProof.Cover

/-! §4.3. A denial is sealed, and its public wire data does not include
    the operator's diagnostics. Check the entire wire view, including the
    empty metadata fields of ordinary RPC failures. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Handler

structure Wire where
  code : server.Code
  message : Str
  reason : Str
  domain : Str
  permission : Str
  resource : Str

def ordinary (d : Str) (code : server.Code) (message reason : Str) : Wire :=
  ⟨code,message,reason,d,pb%"",pb%""⟩

def reason : server.Failure → server.Refusal
  | .Single r => r
  | .AllFailed .. => .Aborted

def publicFields (s : server.Status) : Wire :=
  match s.failure with
  | .AllFailed message _ => ordinary s.domain .Aborted message pb%"ABORTED"
  | .Single (.Denied message key resource) =>
    ⟨.PermissionDenied, message, pb%"PERMISSION_DENIED", s.domain, key, resource⟩
  | .Single .InvalidArgument => ordinary s.domain .InvalidArgument pb%"Invalid argument." pb%"INVALID_ARGUMENT"
  | .Single .NotFound => ordinary s.domain .NotFound pb%"Resource not found." pb%"NOT_FOUND"
  | .Single .AlreadyExists => ordinary s.domain .AlreadyExists pb%"Resource already exists." pb%"ALREADY_EXISTS"
  | .Single .Unimplemented => ordinary s.domain .Unimplemented pb%"Method not implemented." pb%"UNIMPLEMENTED"
  | .Single .Unavailable => ordinary s.domain .Unavailable pb%"Service unavailable." pb%"UNAVAILABLE"
  | .Single .FailedPrecondition => ordinary s.domain .FailedPrecondition pb%"Failed precondition." pb%"FAILED_PRECONDITION"
  | .Single .Aborted => ordinary s.domain .Aborted pb%"Operation aborted." pb%"ABORTED"
  | .Single .ServerFault => ordinary s.domain .ServerFault pb%"Authorization unavailable." pb%"AUTHORIZATION_ERROR"

theorem status_views (s : server.Status) :
    server.Status.code s = .ok (publicFields s).code ∧
    server.Status.message s = .ok (publicFields s).message ∧
    server.Status.reason s = .ok (publicFields s).reason ∧
    server.Status.impl.domain s = .ok (publicFields s).domain ∧
    server.Status.permission s = .ok (publicFields s).permission ∧
    server.Status.resource s = .ok (publicFields s).resource ∧
    server.Status.impl.alerts s = .ok s.alerts := by
  obtain ⟨kind,_,_⟩ := s
  cases kind with
  | Single r => cases r <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | AllFailed _ _ => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def unavailable (service : Str) : server.Status := ⟨.Single .ServerFault,service,⟨[],by decide⟩⟩
def absent (service : Str) : server.Status := ⟨.Single .NotFound,service,⟨[],by decide⟩⟩

theorem statusError (service : Str) (kind : server.Refusal) :
    server.Status.error service kind = .ok ⟨.Single kind,service,⟨[],by decide⟩⟩ := rfl

theorem fault (service : Str) : server.Status.fault service = .ok (unavailable service) := rfl
theorem missing (service : Str) : server.Status.not_found service = .ok (absent service) := rfl

theorem constructors (d : Str) :
    server.Status.invalid_argument d = .ok ⟨.Single .InvalidArgument,d,⟨[],by decide⟩⟩ ∧
    server.Status.already_exists d = .ok ⟨.Single .AlreadyExists,d,⟨[],by decide⟩⟩ ∧
    server.Status.unimplemented d = .ok ⟨.Single .Unimplemented,d,⟨[],by decide⟩⟩ ∧
    server.Status.unavailable d = .ok ⟨.Single .Unavailable,d,⟨[],by decide⟩⟩ ∧
    server.Status.failed_precondition d = .ok ⟨.Single .FailedPrecondition,d,⟨[],by decide⟩⟩ ∧
    server.Status.aborted d = .ok ⟨.Single .Aborted,d,⟨[],by decide⟩⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem alerts_clone (xs : Slice policy.Alert) :
    alloc.vec.CloneVec.clone policy.Alert.Insts.CoreCloneClone xs = .ok xs :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => by
    simp only [policy.Alert.Insts.CoreCloneClone.clone,textClone,nameClone,
      policy.AlertKind.Insts.CoreCloneClone.clone,bind_ok]

theorem refusalClone (r : server.Refusal) : server.Refusal.Insts.CoreCloneClone.clone r = .ok r := by
  cases r <;> rfl

theorem statusClone (s : server.Status) :
    server.Status.Insts.CoreCloneClone.clone s = .ok s := by
  have items (xs : Slice server.ItemFailure) :
      alloc.vec.CloneVec.clone server.ItemFailure.Insts.CoreCloneClone xs = .ok xs :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => by
      change server.ItemFailure.Insts.CoreCloneClone.clone a = _
      simp only [server.ItemFailure.Insts.CoreCloneClone.clone,textClone,refusalClone,bind_ok]
      rfl
  have copy (f : server.Failure) : server.Failure.Insts.CoreCloneClone.clone f = .ok f := by
    cases f <;> simp only [server.Failure.Insts.CoreCloneClone.clone,refusalClone,textClone,items,bind_ok]
  simp only [server.Status.Insts.CoreCloneClone.clone,copy,textClone,alerts_clone,bind_ok]

set_option maxHeartbeats 2500000 in
private theorem refusal_eq (a b : server.Refusal) :
    ∃ c, server.Refusal.Insts.CoreCmpPartialEqRefusal.eq a b = .ok c ∧ (c = true ↔ a = b) := by
  cases a <;> cases b <;>
    first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩ | skip
  have compare (a b : Str) : alloc.string.String.eq a b = .ok (decide (a = b)) := textEquality a b
  simp only [server.Refusal.Insts.CoreCmpPartialEqRefusal.eq, compare,bind_ok,
    decide_eq_true_eq,server.Refusal.Denied.injEq]
  repeat' split <;> simp [*]
  exact (Classical.em _).symm
  intro h1 h2 h3
  subst_vars
  contradiction

private theorem item_ne (x y : server.ItemFailure) :
    ∃ b, core.cmp.PartialEq.ne.trait_default server.ItemFailure.Insts.CoreCmpPartialEqItemFailure x y = .ok b ∧
      (b = false ↔ x = y) := by
  obtain ⟨i,d,r⟩ := x
  obtain ⟨j,e,s⟩ := y
  obtain ⟨b,test,iff⟩ := refusal_eq r s
  simp only [core.cmp.PartialEq.ne.trait_default,
    server.ItemFailure.Insts.CoreCmpPartialEqItemFailure.eq,textEquality d e,test,bind_ok,
    server.ItemFailure.mk.injEq]
  by_cases index : i = j <;> by_cases domain : d = e <;>
    simp [index,domain,← iff] <;> cases b <;> simp

private theorem items_eq (a b : Slice server.ItemFailure) (same : a.val.length = b.val.length) :
    ∃ v, server.Status.wire_eq_loop a b ⟨0,by decide⟩ = .ok v ∧ (v = true ↔ a = b) := by
  suffices scan : ∀ n (i : Std.Usize), i.val + n = a.val.length →
      ∃ steps v, steps ≤ n + 1 ∧ Runs (server.Status.wire_eq_loop.body a b) i steps (.ok v) ∧
        (v = true ↔ a.val.drop i.val = b.val.drop i.val) by
    obtain ⟨_,v,le,run,h⟩ := scan a.val.length ⟨0,by decide⟩ (Nat.zero_add _)
    have eq : v = true ↔ a.val = b.val := h
    exact ⟨v,run.iterate_eq (Nat.le_trans le a.bound),eq.trans ⟨Slice.val_inj,congrArg Slice.val⟩⟩
  intro n
  induction n with
  | zero =>
    intro i len
    have stop : ¬ i < alloc.vec.Vec.len a := by change ¬ i.val < a.len.val; simp; omega
    refine ⟨1,true,by decide,.done (by simp [server.Status.wire_eq_loop.body,stop]),?_⟩
    simp [List.drop_eq_nil_of_le (show a.val.length ≤ i.val by omega),
      List.drop_eq_nil_of_le (show b.val.length ≤ i.val by omega)]
  | succ n ih =>
    intro i len
    have la : i.val < a.val.length := by omega
    have lb : i.val < b.val.length := by omega
    have more : i < alloc.vec.Vec.len a := by change i.val < a.len.val; simpa using la
    have room : i.val + 1 < UScalarTy.Usize.size := Nat.lt_of_le_of_lt la a.bound
    have step := UScalar.add_of_lt i (⟨1,by decide⟩ : Std.Usize) room
    obtain ⟨v,test,h⟩ := item_ne a.val[i.val] b.val[i.val]
    rw [List.drop_eq_getElem_cons la, List.drop_eq_getElem_cons lb,List.cons.injEq,← h]
    cases v with
    | true =>
      exact ⟨1,false,by omega,.done (by simp [server.Status.wire_eq_loop.body,more,
        alloc.vec.Vec.index_usize_eq,Slice.index_usize_of_lt a i la,Slice.index_usize_of_lt b i lb,test]),by simp⟩
    | false =>
      obtain ⟨k,v,le,run,h⟩ := ih ⟨i.val+1,room⟩ (by change i.val+1+n = _; omega)
      refine ⟨k+1,v,by omega,.cont ?_ run,by simpa using h⟩
      simp [server.Status.wire_eq_loop.body,more,alloc.vec.Vec.index_usize_eq,Slice.index_usize_of_lt a i la,
        Slice.index_usize_of_lt b i lb,test,step]

/-- The complete status includes every original batch index and its error,
    but never operator alerts. -/
theorem wire_eq (s t : server.Status) :
    ∃ b, server.Status.wire_eq s t = .ok b ∧
      (b = true ↔ s.domain = t.domain ∧ s.failure = t.failure) := by
  rw [server.Status.wire_eq,stringNe,bind_ok]
  by_cases d : s.domain = t.domain
  · simp only [d,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,true_and]
    cases s.failure <;> cases t.failure
    · simp only [server.Failure.Single.injEq]; exact refusal_eq _ _
    · exact ⟨false,rfl,by simp⟩
    · exact ⟨false,rfl,by simp⟩
    · rename_i m a n b
      dsimp only
      rw [show core.cmp.impls.PartialEqShared.ne alloc.string.PartialEqString m n = .ok (!decide (m = n)) from stringNe m n,bind_ok]
      by_cases text : m = n
      case neg => exact ⟨false,by simp [text],by simp [text]⟩
      simp only [text,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
      by_cases l : a.val.length = b.val.length
      · have eq : Slice.len a = Slice.len b := UScalar.val_inj (by simpa using l)
        simp only [alloc.vec.Vec.len, eq, bne_self_eq_false,Bool.false_eq_true,ite_false,
          server.Failure.AllFailed.injEq,true_and]
        exact items_eq a b l
      · have ne : Slice.len a ≠ Slice.len b := fun h => l (by simpa using congrArg UScalar.val h)
        have diff : a ≠ b := fun h => ne (h ▸ rfl)
        exact ⟨false,by simp [alloc.vec.Vec.len,bne_iff_ne.mpr ne], by simp [diff]⟩
  · exact ⟨false,by simp [d],by simp [d]⟩

#print axioms status_views
#print axioms wire_eq

/-- The presence of operation metadata distinguishes a partial failure
    from an ordinary ABORTED, even on arbitrary model values. -/
def failureMetadata : server.Failure → Option (List server.ItemFailure)
  | .Single _ => none
  | .AllFailed _ items => some items.val

theorem observable (s t : server.Status) :
    server.Status.wire_eq s t = .ok true ↔
      publicFields s = publicFields t ∧ failureMetadata s.failure = failureMetadata t.failure := by
  obtain ⟨b,run,same⟩ := wire_eq s t
  rw [run, Result.ok.injEq, same]
  obtain ⟨x,d,a⟩ := s
  obtain ⟨y,e,c⟩ := t
  cases x <;> cases y
  · rename_i x y
    cases x <;> cases y <;> simp [publicFields,ordinary,failureMetadata] <;> grind
  · simp [failureMetadata]
  · simp [failureMetadata]
  · rename_i m xs n ys
    have items : xs = ys ↔ xs.val = ys.val := ⟨fun h => h ▸ rfl,Slice.val_inj⟩
    simp [publicFields,ordinary,failureMetadata,items]
    grind

#print axioms observable
end AuthzProof.Handler
