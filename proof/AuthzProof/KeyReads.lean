module
public import AuthzProof.GuardList

/-! §4.2 and §4.5. Process requirements, then guards, for every method
    in service order. A guarded upsert contributes both the resource and
    its parent. A repeated key retains its first position. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

private def Charge (cost : α → Nat) (step : Keys → α → Ans Keys → Prop) :=
  ∀ k x k' n, WithinBudget k n → step k x (.Ok k') → WithinBudget k' (n + cost x)

private theorem paid {cost : α → Nat} {step} (turn : Charge cost step)
    {keys n out xs} (start : WithinBudget keys n) (run : Goes step Ok keys xs (.Ok out)) :
    WithinBudget out (n + (xs.map cost).sum) := by
  induction xs generalizing keys n with
  | nil => cases run with | nil eq => cases eq; exact start
  | cons x xs ih =>
    cases run with
    | on step rest => simpa [Nat.add_assoc] using ih (turn _ _ _ _ start step) rest

private theorem charging {α γ : Type} {V : γ → Ans Keys → Prop}
    (body : core.slice.iter.Iter α × Keys → Result (ControlFlow (core.slice.iter.Iter α × Keys) γ))
    {cost : α → Nat} {step} (growth : Charge cost step)
    (stop : ∀ k, Gives (Ended V) (body (⟨[]⟩,k)) (Ok k))
    (turn : ∀ x xs k n, WithinBudget k n → n + cost x < UScalarTy.Usize.size →
      Gives (Turned V xs) (body (⟨x::xs⟩,k)) (step k x))
    (xs : List α) {k n} (start : WithinBudget k n)
    (room : n + (xs.map cost).sum < UScalarTy.Usize.size) :
    Gives V (loop body (⟨xs⟩,k)) (Goes step Ok k xs) := by
  refine each (body := body)
    (fun rest keys => ∃ prior, WithinBudget keys prior ∧ prior + (rest.map cost).sum < UScalarTy.Usize.size)
    (fun k _ => stop k) (fun x rest keys inv => ?_) xs k ⟨n,start,room⟩
  obtain ⟨prior,budget,small⟩ := inv
  rw [List.map_cons,List.sum_cons] at small
  exact ⟨turn x rest keys prior budget (by omega),fun w step => ⟨_,growth _ _ _ _ budget step,by omega⟩⟩

def RequirementKey (keys : Keys) (req : descriptor.Requirement) (out : Ans Keys) : Prop :=
  ∃ ps, Targets req.binding ps ∧ Contributes keys req.permission ps out

def RequirementCost (req : descriptor.Requirement) := 1 + req.binding.patterns.val.length

private theorem req_charge : Charge RequirementCost RequirementKey := by
  rintro k req w n prior ⟨ps,h,spec⟩
  have := binding_limit h
  exact (contribution_limit prior spec).more (by unfold RequirementCost;omega)

theorem add_key_gives {k n} (start : WithinBudget k n) (req : descriptor.Requirement)
    (room : n + RequirementCost req < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.add_key k req) (RequirementKey k req) := by
  obtain ⟨ps,_,run,rfl,unique⟩ := targets_give req.binding
  have := binding_limit ((unique _).mpr rfl)
  conv => arg 3; ext; simp only [RequirementKey,unique,exists_eq_left]
  rw [descriptor.register.add_key,run,bind_ok]
  exact contribute_gives _ ps start (by unfold RequirementCost at room;omega)

def RequirementKeys (k : Keys) (requirements : Slice descriptor.Requirement) :=
  Goes RequirementKey Ok k requirements.val

theorem requirement_keys {k n} (start : WithinBudget k n) (rs : Slice descriptor.Requirement)
    (room : n + (rs.val.map RequirementCost).sum < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.collect_method_keys k rs) (RequirementKeys k rs) := by
  refine charging (fun z => descriptor.register.collect_method_keys_loop.body z.1 z.2)
    req_charge (fun _ => ret (.done .ok)) (fun req xs keys size prior cap => ?_) rs.val start room
  obtain ⟨_,_,run,h,spec⟩ := add_key_gives prior req cap
  unfold descriptor.register.collect_method_keys_loop.body
  simp only [core.slice.iter.IteratorSliceIter.next_cons,bind_ok,run]
  cases h with
  | ok => exact ⟨_,_,rfl,.on,spec⟩
  | err => exact ⟨_,_,rfl,.err .err,spec⟩

def GuardKey (ps parents : Vec Pattern) (upsert : Bool) (keys : Keys) (guard : descriptor.Permission) :=
  Then (Contributes keys guard ps) fun w =>
    Pick (upsert = true) (Contributes w guard parents) (Ok w)

def GuardCost (ps : Vec Pattern) (_ : descriptor.Permission) := 2 * (1 + ps.val.length)

private theorem guard_charge {ps parents : Vec Pattern} {upsert} (short : parents.val.length ≤ ps.val.length) :
    Charge (GuardCost ps) (GuardKey ps parents upsert) := by
  intro k guard w n start step
  obtain ⟨v,h,added⟩ := Then.ok step
  have prior := contribution_limit start h
  rcases added with ⟨_,grow⟩ | ⟨_,done⟩
  · exact (contribution_limit prior grow).more (by unfold GuardCost;omega)
  · cases done;exact prior.more (by unfold GuardCost;omega)

theorem writer_keys {k n} (start : WithinBudget k n) (guards : GuardList)
    {ps parents : Vec Pattern} (upsert : Bool) (short : parents.val.length ≤ ps.val.length)
    (room : n + (guards.val.map (GuardCost ps)).sum < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.collect_writer_keys_loop ⟨guards.val⟩ k ps upsert parents)
      (Goes (GuardKey ps parents upsert) Ok k guards.val) := by
  refine charging (fun z => descriptor.register.collect_writer_keys_loop.body ps upsert parents z.1 z.2)
    (guard_charge short) (fun _ => ret (.done .ok)) (fun guard xs keys size prior cap => ?_)
    guards.val start room
  unfold GuardCost at cap
  refine known rfl (tries_state (contribute_gives guard ps prior (by omega))
    (fun w added => ?_) (by passes))
  refine pick ?_ (fun _ => ret .on)
  intro _
  obtain ⟨_,_,run,h,spec⟩ := contribute_gives guard parents (contribution_limit prior added) (by omega)
  simp only [run,alloc.vec.Vec.deref_eq,bind_ok]
  cases h with
  | ok => exact ⟨_,_,rfl,.on,spec⟩
  | err => exact ⟨_,_,rfl,.err .err,spec⟩

def UpsertGuard (w : descriptor.Writer) : Bool :=
  w.upsert_declared && match w.operation with | .Create => false | _ => true

def WriterKeys (k : Keys) (m : descriptor.Method) : Ans Keys → Prop :=
  match m.writer with
  | none => Ok k
  | some w => fun out => ∃ parents, Parents w.binding.patterns parents ∧
    Goes (GuardKey w.binding.patterns parents (UpsertGuard w)) Ok k (AllGuards w.shape.messages.val) out

def WriterCost (m : descriptor.Method) : Nat :=
  match m.writer with
  | none => 0
  | some w => ((AllGuards w.shape.messages.val).map (GuardCost w.binding.patterns)).sum

theorem writer_keys_give {keys n} (start : WithinBudget keys n) (m : descriptor.Method)
    (room : n + WriterCost m < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.collect_writer_keys keys m) (WriterKeys keys m) := by
  unfold descriptor.register.collect_writer_keys WriterKeys
  unfold WriterCost at room
  cases wr : m.writer <;> rw [wr] at room
  case none => exact ret .ok
  rename_i w
  have cnt : (AllGuards w.shape.messages.val).length < UScalarTy.Usize.size := by
    have step (gs : List descriptor.Permission) : gs.length ≤ (gs.map (GuardCost w.binding.patterns)).sum := by
      induction gs with
      | nil => exact Nat.le_refl _
      | cons x xs ih => rw [List.length_cons,List.map_cons,List.sum_cons,GuardCost];omega
    exact Nat.lt_of_le_of_lt (step _) (Nat.lt_of_le_of_lt (Nat.le_add_left _ n) room)
  obtain ⟨parents,_,read,rfl,unique⟩ := parents_give w.binding.patterns
  have short : parents.val.length ≤ w.binding.patterns.val.length := by
    simpa using parents_length ((unique _).mpr rfl)
  obtain ⟨gs,got,order⟩ := guard_list w.shape cnt
  have scan := writer_keys start gs (UpsertGuard w) short (by rw [order];exact room)
  conv => arg 3; ext; simp only [unique,exists_eq_left,← order]
  cases decl : w.upsert_declared <;> cases op : w.operation <;>
    simp only [decl,op,UpsertGuard,Bool.false_eq_true,ite_false,ite_true,bind_ok,read,got,
      alloc.vec.Vec.deref_eq,core.slice.iter.iter_eq_ok] at scan ⊢ <;> exact scan

def MethodKeys (keys : Keys) (m : descriptor.Method) :=
  Then (RequirementKeys keys m.requirements) fun w => WriterKeys w m

def MethodCost (m : descriptor.Method) := (m.requirements.val.map RequirementCost).sum + WriterCost m

private theorem method_charge : Charge MethodCost MethodKeys := by
  intro k m w n start step
  obtain ⟨v,added,h⟩ := Then.ok step
  have prior := paid req_charge start added
  rw [MethodCost,← Nat.add_assoc]
  unfold WriterCost
  unfold WriterKeys at h
  cases writer : m.writer <;> rw [writer] at h
  · cases h;exact prior
  · obtain ⟨ps,parents,run⟩ := h
    exact paid (guard_charge (by simpa using parents_length parents)) prior run

def CollectedKeys (ms : Slice descriptor.Method) := Goes MethodKeys Ok (alloc.vec.Vec.new _) ms.val

theorem collect_keys_gives (ms : Slice descriptor.Method)
    (room : (ms.val.map MethodCost).sum < UScalarTy.Usize.size) :
    Gives Eq (descriptor.register.collect_keys ms) (CollectedKeys ms) := by
  refine charging (fun z => descriptor.register.collect_keys_loop.body z.1 z.2)
    method_charge (fun _ => ret (.done rfl)) (fun m xs keys size prior cap => ?_) ms.val
    (n := 0) (by simp [WithinBudget]) (by simpa using room)
  unfold MethodCost at cap
  refine known rfl (tries_state (requirement_keys prior m.requirements (by omega))
    (fun w added => ?_) (by passes))
  obtain ⟨_,_,run,h,spec⟩ := writer_keys_give (paid req_charge prior added) m (by omega)
  simp only [run,bind_ok]
  cases h with
  | ok => exact ⟨_,_,rfl,.on,spec⟩
  | err => exact ⟨_,_,rfl,.err rfl,spec⟩

theorem collected_keys_bound {ms out} (h : CollectedKeys ms (.Ok out)) :
    WithinBudget out (ms.val.map MethodCost).sum := by
  simpa using paid method_charge (n := 0) (by simp [WithinBudget]) h

#print axioms collect_keys_gives
#print axioms collected_keys_bound
end AuthzProof.SchemaRules
