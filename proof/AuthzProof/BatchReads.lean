module
public import AuthzProof.SharedBatch

/-! §4.2. Compose item selection, partial mode, parent and hoist checks
    for both standard and explicitly annotated batches. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def ItemsFor (input : Message) (names : Vec Str) :=
  Pick (names.val = [] ∧ PartialFlag input) (RepeatedFields input) (· = names)

/-- Only a batch that can succeed in part has an error for total failure. -/
def AllFailedText (s : Schema) (svc : Service) (rpc : Rpc) (mode : PartialMode) : Str → Prop :=
  match mode with
  | .Never => (· = pb%"")
  | _ => FailureText s svc rpc

def FinishBatch (s : Schema) (svc : Service) (rpc : Rpc) (m : descriptor.Method) (input : Message) (rs : Vec Resource)
    (vars : Vec Str) (mode : PartialMode) (items : Str) (shared : Vec Str) (id : Option Str) :
    Ans (Option descriptor.Batch) → Prop :=
  fun o => ∃ text, AllFailedText s svc rpc mode text ∧
    Then (BatchParent s m input rs vars) (fun parent => Ok (some ⟨items,parent,shared,mode,id,text⟩)) o

def BatchBody (s : Schema) (svc : Service) (rpc : Rpc) (m : descriptor.Method) (input : Message) (rs : Vec Resource)
    (vars : Vec Str) (names : Vec Str) (mode : PartialMode) : Ans (Option descriptor.Batch) → Prop :=
  Pick (names.val.length ≠ 1) (Ok none) fun o =>
    ∃ items, names.val[0]? = some items ∧
    ∃ child, ItemMessage s input items child ∧
    (match child with
      | none => FinishBatch s svc rpc m input rs vars mode items (alloc.vec.Vec.new _) none
      | some child =>
        Then (Hoisted s m input child items) fun shared ans =>
          ∃ id, ChosenId m child rs id ∧ FinishBatch s svc rpc m input rs vars mode items shared id ans) o

def BatchRule (s : Schema) (svc : Service) (rpc : Rpc) (rs : Vec Resource)
    (input output : Message) (m : descriptor.Method) (decl : Option Std.U64) (vars : Vec Str)
    (o : Ans (Option descriptor.Batch)) : Prop :=
  ∃ initial, Containers m initial ∧
  ∃ names, ItemsFor input initial names ∧
    Then (PartialRule s svc rpc m input output decl names.val.length)
      (BatchBody s svc rpc m input rs vars names) o

private theorem items_for (input : Message) (initial : Vec Str)
    {k : Vec Str → Result (Ans (Option descriptor.Batch))}
    {q : Vec Str → Ans (Option descriptor.Batch) → Prop}
    (after : ∀ names, Gives Eq (k names) (q names)) :
    Gives Eq (
      if decide (initial.val = []) then do
        let flag ← alloc.string.String.from_str pb%"return_partial_success"
        let onFlag ← descriptor.register.declares_bool_field input flag
        if onFlag then descriptor.register.repeated_messages input >>= k else k initial
      else k initial)
      (fun o => ∃ names, ItemsFor input initial names ∧ q names o) := by
  obtain ⟨b,run,iff⟩ := declares_bool input pb%"return_partial_success"
  change b = true ↔ PartialFlag input at iff
  by_cases empty : initial.val = []
  · refine becomes (ite_eq_left (decide_eq_true empty)) (known rfl (known run ?_))
    cases b with
    | true =>
      conv => arg 3;ext;simp only [ItemsFor,pick_true (And.intro empty (iff.mp rfl))]
      exact bind_fact (repeated_fields_give input) (fun names _ => after names)
    | false =>
      have off : ¬ (initial.val = [] ∧ PartialFlag input) := fun h => Bool.false_ne_true (iff.mpr h.2)
      conv => arg 3;ext;simp only [ItemsFor,pick_false off,exists_eq_left]
      exact after initial
  have off : ¬ (initial.val = [] ∧ PartialFlag input) := fun h => empty h.1
  conv => arg 3;ext;simp only [ItemsFor,pick_false off,exists_eq_left]
  exact becomes (ite_eq_right (mt decide_eq_true_iff.mp empty)) (after initial)

theorem all_failed_text {s : Schema} (linked : Linked s) {svc} (mem : svc ∈ s.services.val) (rpc : Rpc) (mode : PartialMode) :
    Gives Eq (match (generalizing := false) mode with
      | .Never => alloc.string.String.new
      | .Always => descriptor.register.Schema.failure_message s svc rpc
      | .RequestSelected => descriptor.register.Schema.failure_message s svc rpc) (AllFailedText s svc rpc mode) := by
  cases mode with
  | Never => exact ret rfl
  | Always | RequestSelected => exact failure_text linked mem rpc

set_option maxHeartbeats 1000000 in
theorem batch_gives {s : Schema} (linked : Linked s) {svc} (mem : svc ∈ s.services.val)
    (rpc : Rpc) {rs} (sizes : SizedList rs) {input} (outer : input ∈ s.messages.val)
    (output : Message) (m : descriptor.Method) (room : m.requirements.val.length + 1 < UScalarTy.Usize.size)
    (decl : Option Std.U64) (vars : Vec Str) :
    Gives Eq (descriptor.register.Schema.read_batch s svc rpc m input output rs decl vars)
      (BatchRule s svc rpc rs input output m decl vars) := by
  unfold descriptor.register.Schema.read_batch BatchRule
  refine bind_fact (containers_give m room) (fun initial _ => known (empty_known initial) ?_)
  conv => arg 2; dsimp (config := { zeta := false, zetaHave := false }) only
  open_join finish
  refine items_for input initial (k := finish) (fun names => ?_)
  unfold finish
  have length : (alloc.vec.Vec.len names).val = names.val.length := names.len_val
  have one : alloc.vec.Vec.len names = ⟨1,by decide⟩ ↔ names.val.length = 1 :=
    ⟨fun h => length.symm.trans (congrArg UScalar.val h),fun h => UScalar.val_inj (length.trans h)⟩
  conv => arg 3; rw [← length]
  refine tries (partial_gives linked mem rpc m input output decl _) (fun mode _ => ?_) (by passes)
  refine pick_iff (bne_iff_ne.trans (not_congr one)) (fun _ => ret rfl) (fun single => ?_)
  have size : names.val.length = 1 := Classical.byContradiction single
  have lt : 0 < names.val.length := by omega
  let item := names.val[0]
  have here : names.val[0]? = some item := List.getElem?_eq_getElem lt
  conv => arg 3;ext;simp only [here,Option.some.injEq,exists_eq_left']
  refine known (index_known (i := ⟨0,by decide⟩) here) (known (textClone _) ?_)
  refine bind_fact (item_message_gives s input item) (fun child h => ?_)
  have parent := batch_parent_gives linked outer m rs vars
  cases child with
  | none =>
    have text := all_failed_text linked mem rpc mode
    cases mode <;> exact bind_fact text fun _ _ => tries parent (fun _ _ => ret rfl) (by passes)
  | some child =>
    refine tries (hoisted_gives linked outer (item_message_mem h) m item) (fun _ _ => ?_) (by passes)
    refine bind_fact (chosen_id_gives m child sizes) fun _ _ => ?_
    have text := all_failed_text linked mem rpc mode
    cases mode <;> exact bind_fact text fun _ _ => tries parent (fun _ _ => ret rfl) (by passes)

#print axioms batch_gives
end AuthzProof.SchemaRules
