module
public import AuthzProof.OperationMetadata

/-! §4.2, batch declarations. An explicit setting, even NEVER, requires
    a partial-capable method. Without one, inference cannot silently pick
    an index set when more than one repeated field is a candidate. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

abbrev PartialMode := descriptor.PartialSuccess
def PartialFlag (input : Message) := DeclaresBool input pb%"return_partial_success"

def InferredPartial (s : Schema) (svc : Service) (rpc : Rpc) (input output : Message) : PartialMode → Prop :=
  Pick (IsOperation output)
    (Pick (PartialFlag input) (· = .RequestSelected)
      (Pick (∃ name, FailedMetadata s svc rpc name) (· = .Always) (· = .Never))) (· = .Never)

theorem not_operation (output : Message) :
    ∃ b, core.cmp.impls.PartialEqShared.ne core.str.traits.PartialEqStr output.name
        pb%"google.longrunning.Operation" = .ok b ∧ (b = true ↔ ¬ IsOperation output) := by
  refine ⟨_,stringNe _ _,?_⟩
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,text_ext]
  rfl

theorem infer_partial {s : Schema} (linked : Linked s) {svc : Service} (mem : svc ∈ s.services.val)
    (rpc : Rpc) (input output : Message) :
    Gives Eq (descriptor.register.Schema.derive_partial s svc rpc input output)
      (InferredPartial s svc rpc input output) := by
  obtain ⟨_,test,spec⟩ := not_operation output
  unfold descriptor.register.Schema.derive_partial InferredPartial
  refine known rfl (known test (pick_not spec (fun _ => known rfl ?_) (fun _ => ret rfl)))
  refine pick_test (declares_bool input _) (fun _ => ret rfl) fun _ => ?_
  obtain ⟨name,call,only,_⟩ := failed_metadata linked mem rpc
  refine known call ?_
  simp only [only]
  cases name with
  | none => rw [pick_false (by simp)]; exact ret rfl
  | some name => rw [pick_true ⟨name,rfl⟩]; exact ret rfl

def PartialValue (raw : Nat) : Ans PartialMode → Prop :=
  match raw with
  | 0 | 1 => Ok .Never
  | 2 => Ok .Always
  | 3 => Ok .RequestSelected
  | _ => Refuse .InvalidMethodShape

theorem partial_value (x : Std.U64) :
    Gives Eq (descriptor.register.partial_success_value x) (PartialValue x.val) := by
  rcases x with ⟨_|_|_|_|n,h⟩ <;> exact ret rfl

def Capable (rpc : Rpc) (m : descriptor.Method) (n : Nat) :=
  n = 1 ∧ ¬ StandardIs m .BatchGet ∧ rpc.server_streaming = false

def Supported (input output : Message) (mode : PartialMode) : Ans PartialMode → Prop :=
  Pick (IsOperation output)
    (match mode with
      | .RequestSelected => Pick (PartialFlag input) (Ok mode) (Refuse .InvalidMethodShape)
      | _ => Ok mode)
    (Refuse .InvalidMethodShape)

def AcceptPartial (rpc : Rpc) (m : descriptor.Method) (input output : Message) (n : Nat) (mode : PartialMode) :=
  match mode with
  | .Never => Ok descriptor.PartialSuccess.Never
  | _ => Pick (Capable rpc m n) (Supported input output mode)
      (Pick (1 < n) (Refuse .InvalidMethodShape) (Ok .Never))

def PartialRule (s : Schema) (svc : Service) (rpc : Rpc) (m : descriptor.Method)
    (input output : Message) (decl : Option Std.U64) (n : Nat) : Ans PartialMode → Prop :=
  let inferred := fun o => ∃ mode, InferredPartial s svc rpc input output mode ∧
    AcceptPartial rpc m input output n mode o
  match decl with
  | none | some ⟨0,_⟩ => inferred
  | some x => Then (PartialValue x.val) fun mode =>
      Pick (Capable rpc m n) (AcceptPartial rpc m input output n mode) (Refuse .InvalidMethodShape)

private theorem capability (rpc : Rpc) (m : descriptor.Method) (n : Std.Usize) :
    ∃ b, (b = true ↔ Capable rpc m n.val) ∧
    (if n = ⟨1,by decide⟩ then do
      let get ← descriptor.Method.is_standard m .BatchGet
      if get then Result.ok false else Result.ok (!rpc.server_streaming)
     else Result.ok false) = .ok b ∧
    (if n = ⟨1,by decide⟩ then do
      let get ← descriptor.Method.is_standard m .BatchGet
      if get then Result.ok (rpc,false) else Result.ok (rpc,!rpc.server_streaming)
     else Result.ok (rpc,false)) = .ok (rpc,b) := by
  obtain ⟨get,test,law⟩ := standard_is m .BatchGet
  have one : n = ⟨1,by decide⟩ ↔ n.val = 1 := ⟨fun h => congrArg UScalar.val h,fun h => UScalar.val_inj h⟩
  by_cases eq : n.val = 1 <;> cases get <;>
    simp [Capable,← law,one,eq,test]

set_option hygiene false in
macro "accept_partial" : tactic => `(tactic| (
  cases mode with
  | Never => exact ret rfl
  | Always | RequestSelected =>
    conv => arg 2; simp only [bind_ok,Bool.false_eq_true,ite_false]
    refine pick_iff cap (fun _ => ?_) (fun _ => ?_)
    · refine known rfl (known isOp (pick_not opSpec (fun _ => ?_) (fun _ => ret rfl)))
      first
      | exact ret rfl
      | exact known rfl (pick_test (declares_bool input _) (fun _ => ret rfl) (fun _ => ret rfl))
    · exact pick_iff (Iff.rfl : n > (⟨1,by decide⟩ : Std.Usize) ↔ 1 < n.val)
        (fun _ => ret rfl) (fun _ => ret rfl)))

set_option maxHeartbeats 1500000 in
theorem partial_gives {s : Schema} (linked : Linked s) {svc : Service} (mem : svc ∈ s.services.val)
    (rpc : Rpc) (m : descriptor.Method) (input output : Message) (decl : Option Std.U64) (n : Std.Usize) :
    Gives Eq (descriptor.register.Schema.read_partial s svc rpc m input output decl n)
      (PartialRule s svc rpc m input output decl n.val) := by
  obtain ⟨b,cap,plain,paired⟩ := capability rpc m n
  obtain ⟨_,isOp,opSpec⟩ := not_operation output
  have defaultRule : Gives Eq (descriptor.register.Schema.read_partial s svc rpc m input output none n)
      (PartialRule s svc rpc m input output none n.val) := by
    unfold descriptor.register.Schema.read_partial PartialRule
    conv => arg 2; dsimp (config := { zeta := false, zetaHave := false }) only
    open_join derive
    refine becomes (y := derive (rpc,b)) ?_ ?_
    · clear_value derive
      split at paired <;> rename_i eq <;> simp only [eq,ite_true,ite_false,bind_ok] at paired ⊢
      · obtain ⟨_,run,_⟩ := standard_is m .BatchGet
        rw [run,bind_ok] at paired ⊢
        split at paired <;> rename_i g <;> simp only [g,↓reduceIte] <;> cases paired <;> rfl
      · cases paired;rfl
    unfold derive
    refine bind_fact (infer_partial linked mem rpc input output) (fun mode _ => ?_)
    accept_partial
  rcases decl with _ | ⟨_|x,bound⟩
  · exact defaultRule
  · exact defaultRule
  unfold descriptor.register.Schema.read_partial PartialRule
  refine tries (partial_value _) (fun mode _ => ?_) (by passes)
  conv => arg 2; dsimp (config := { zeta := false, zetaHave := false }) only
  open_join choose
  refine becomes (y := choose b) ?_ ?_
  · clear_value choose
    split at plain <;> rename_i eq <;> simp only [eq,ite_true,ite_false,bind_ok] at plain ⊢
    · obtain ⟨_,run,_⟩ := standard_is m .BatchGet
      rw [run,bind_ok] at plain ⊢
      split at plain <;> rename_i g <;> simp only [g,↓reduceIte] <;> cases plain <;> rfl
    · cases plain;rfl
  unfold choose
  refine pick_iff cap (fun _ => ?_) (fun _ => ret rfl)
  accept_partial

#print axioms partial_gives
end AuthzProof.SchemaRules
