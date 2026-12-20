module
public import AuthzProof.LocalMethodReads
public import AuthzProof.GuardReads

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

abbrev ReqRule := descriptor.record.Record → Ans descriptor.Requirement → Prop

def AddRequirement (rule : ReqRule) (rs : Vec descriptor.Requirement) (record : descriptor.record.Record) :=
  Then (rule record) fun r => Adds rs r Ok

def Requirements (rule : ReqRule) (records : Slice descriptor.record.Record) :=
  Goes (AddRequirement rule) Ok (alloc.vec.Vec.new _) records.val

theorem requirements_give (s : Schema) (input : Message) (records : Slice descriptor.record.Record)
    (available : Slice Resource) (logical : Option Text) (rule : ReqRule)
    (read : ∀ r ∈ records.val,
      Gives Eq (descriptor.register.Schema.read_requirement s input r available logical) (rule r)) :
    Gives Eq (descriptor.register.Schema.read_requirements_list s input records available logical)
      (Requirements rule records) := by
  unfold descriptor.register.Schema.read_requirements_list
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  refine each (body := fun x => descriptor.register.Schema.read_requirements_list_loop.body
    s input available logical x.1 x.2)
    (V := Eq) (step := AddRequirement rule) (stop := Ok)
    (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size ∧ ∀ r ∈ xs, r ∈ records.val)
    (fun _ _ => ret (.done rfl)) (fun x xs v h => ⟨?_, ?_⟩) records.val (alloc.vec.Vec.new _)
    ⟨by simpa using records.bound, fun _ h => h⟩
  · have room := h.1
    rw [List.length_cons] at room
    unfold descriptor.register.Schema.read_requirements_list_loop.body AddRequirement
    refine known rfl ?_
    refine tries (read x (h.2 x (by simp))) ?_ (fun _ => ⟨_, rfl, .err rfl⟩)
    intro r _
    exact push_gives (by dsimp; omega) fun _ _ => ret .on
  · intro w step
    obtain ⟨_, _, _, eq, same⟩ := Then.ok step
    cases same
    have room := h.1
    rw [List.length_cons] at room
    exact ⟨by rw [eq, List.length_append, List.length_singleton]; omega,
      fun r hr => h.2 r (List.mem_cons_of_mem _ hr)⟩

theorem requirements_length {rule records rs} (h : Requirements rule records (.Ok rs)) :
    rs.val.length = records.val.length := by
  suffices aux : ∀ xs v, Goes (AddRequirement rule) Ok v xs (.Ok rs) →
      rs.val.length = v.val.length + xs.length by simpa using aux _ _ h
  intro xs
  induction xs with
  | nil =>
    intro v g
    cases g with | nil h => cases h; simp
  | cons x xs ih =>
    intro v g
    cases g with
    | on st tail =>
      obtain ⟨_, _, _, eq, same⟩ := Then.ok st
      cases same
      rw [ih _ tail, eq, List.length_append, List.length_singleton, List.length_cons]
      omega

def AllConditional (rs : List descriptor.Requirement) : Prop :=
  rs ≠ [] ∧ ∀ r ∈ rs, r.condition ≠ none

theorem conditional_exact (rs : Slice descriptor.Requirement) :
    ∃ b, descriptor.register.all_conditional rs = .ok b ∧ (b = true ↔ AllConditional rs.val) := by
  have loop : ∀ xs : List descriptor.Requirement,
      ∃ b, descriptor.register.all_conditional_loop ⟨xs⟩ = .ok b ∧
        (b = true ↔ ∀ r ∈ xs, r.condition ≠ none) := by
    intro xs
    induction xs with
    | nil => exact ⟨true, rfl, by simp⟩
    | cons x xs ih =>
      obtain ⟨b, run, spec⟩ := ih
      change iterate descriptor.register.all_conditional_loop.body (xs.length + 1) ⟨xs⟩ = _ at run
      change ∃ b, iterate descriptor.register.all_conditional_loop.body ((xs.length + 1) + 1)
        ⟨x :: xs⟩ = .ok b ∧ _
      have step : descriptor.register.all_conditional_loop.body ⟨x :: xs⟩ =
          (if core.option.Option.is_none x.condition then .ok (.done false) else .ok (.cont ⟨xs⟩)) := rfl
      cases cond : x.condition with
      | none =>
        rw [cond] at step
        refine ⟨false, ?_, by simp [cond]⟩
        rw [iterate, step]
        rfl
      | some c =>
        rw [cond] at step
        refine ⟨b, ?_, by simp [cond, spec]⟩
        rw [iterate, step]
        exact run
  unfold descriptor.register.all_conditional
  rw [Primitives.slice_is_empty_exact]
  simp only [bind_ok, decide_eq_true_eq]
  by_cases empty : rs.val = []
  · rw [ite_eq_left empty]
    exact ⟨false, rfl, by simp [AllConditional, empty]⟩
  · rw [ite_eq_right empty]
    obtain ⟨b, run, spec⟩ := loop rs.val
    exact ⟨b, run, by simp [AllConditional, empty, spec]⟩

open DescriptorSize
open AuthzProof.SchemaDecodeFieldsExact (integerVal)

/-- Resolve a descriptor name, refusing on a missing definition. -/
def WithMessage (s : Schema) (x : Text) (next : Message → Ans descriptor.Method → Prop)
    (o : Ans descriptor.Method) : Prop :=
  ∃ found, CatalogInterpret.FirstMatch (fun m : Message => m.name = x) s.messages.val found ∧
    (match found with
     | none => Refuse .UnresolvedType
     | some m => next m) o

theorem with_message_gives {s : Schema} {x : Text} {g : Option Message → Result (Ans descriptor.Method)}
    {next : Message → Ans descriptor.Method → Prop}
    (on : ∀ m ∈ s.messages.val, Gives Eq (g (some m)) (next m))
    (off : g none = .ok (.Err .UnresolvedType)) :
    Gives Eq (descriptor.schema.Schema.message s x >>= g) (WithMessage s x next) := by
  obtain ⟨found, run, spec⟩ := CatalogInterpret.schema_message_exact s x
  have uniq : ∀ other, CatalogInterpret.FirstMatch (fun m : Message => m.name = x)
      s.messages.val other ↔ other = found := by
    intro other
    refine ⟨?_, fun same => same.symm ▸ spec⟩
    intro h
    cases other <;> cases found
    · rfl
    · exact (firstMatch_none_not_some h spec).elim
    · exact (firstMatch_none_not_some spec h).elim
    · exact congrArg some (FirstMatch.some_unique h spec)
  refine known run ?_
  conv => arg 3; unfold WithMessage; simp only [uniq, exists_eq_left]
  cases found with
  | none => rw [off]; exact ret rfl
  | some m => exact on m (FirstMatch.mem spec)

structure DeclaredRules where
  requirement : Message → ReqRule
  shape : Ans (Std.Usize × descriptor.Standard) → Prop
  filter : Text → descriptor.Requirement → Ans descriptor.Permission → Prop
  attach : Message → Message → descriptor.Method → Ans descriptor.Method → Prop
  wildcards : descriptor.Method → Vec Text → Prop
  batch : Message → Message → descriptor.Method → Option Std.U64 → Vec Text → Ans (Option descriptor.Batch) → Prop
  mutating : descriptor.Method → Bool → Prop
  effect : descriptor.Method → Bool → descriptor.MethodEffect → Prop

def BaseDeclared (rpc : descriptor.schema.Rpc) (path : Text) (rs : Vec descriptor.Requirement)
    (filter : Option descriptor.Permission) : descriptor.Method :=
  { rpc := path, input := rpc.input, disposition := .Requirements, effect := .Unknown,
    requirements := rs, address := none, batch := none, item_filter := filter,
    server_streaming := rpc.server_streaming, writer := none }

def EndDeclared (rules : DeclaredRules) (free : Bool) (m : descriptor.Method)
    (batch : Option descriptor.Batch) (o : Ans descriptor.Method) : Prop :=
  ∃ effect, rules.effect m free effect ∧ o = .Ok {m with effect, batch}

def AttachDeclared (rules : DeclaredRules) (input output : Message)
    (opts : Record) (free : Bool) (base : descriptor.Method) :=
  Then (rules.attach input output base) fun m o =>
    ∃ vars, rules.wildcards m vars ∧
      Then (rules.batch input output m (integerVal opts (tag 5)) vars)
        (fun batch => Pick (free = true)
          (fun o => ∃ b, rules.mutating m b ∧ Pick (b = true)
            (Refuse .InvalidMethodShape) (EndDeclared rules free m batch) o)
          (EndDeclared rules free m batch)) o

def FilterDeclared (rules : DeclaredRules) (rpc : descriptor.schema.Rpc) (path : Text)
    (input output : Message) (opts : Record) (free : Bool) (rs : Vec descriptor.Requirement) :=
  Pick (Has opts (tag 4))
    (fun o => ∃ shape, rules.shape shape ∧
      (match shape with
       | .Ok _ => Refuse .InvalidMethodShape
       | .Err _ => fun o => ∃ first, rs.val[0]? = some first ∧
          Then (Record.StringMeaning opts (tag 4)) (fun filter =>
            Then (rules.filter filter first) fun perm =>
              AttachDeclared rules input output opts free (BaseDeclared rpc path rs (some perm))) o) o)
    (AttachDeclared rules input output opts free (BaseDeclared rpc path rs none))

def DeclaredMethod (rules : DeclaredRules) (s : Schema) (rpc : descriptor.schema.Rpc) (path : Text)
    (opts : Record) (free : Bool) :=
  WithMessage s rpc.input fun input =>
  WithMessage s rpc.output fun output =>
  Then (Kids opts (tag 3)) fun records =>
  Pick (records.val = []) (Refuse .AmbiguousDeclaration) <|
  Then (Requirements (rules.requirement input) records) fun rs =>
  Pick (AllConditional rs.val) (Refuse .InvalidMethodShape)
    (FilterDeclared rules rpc path input output opts free rs)

theorem bind_fact {α β γ : Type} {x : Result α} {g : α → Result γ}
    {q : α → Prop} {V : γ → β → Prop} {next : α → β → Prop}
    (read : Gives Eq x q) (k : ∀ a, q a → Gives V (g a) (next a)) :
    Gives V (x >>= g) (fun o => ∃ a, q a ∧ next a o) := by
  obtain ⟨a, _, run, rfl, spec⟩ := read
  refine known run ?_
  conv => arg 3; simp only [spec, exists_eq_left]
  exact k a ((spec a).mpr rfl)

def DeclaredRequirements (rules : DeclaredRules) (input : Message) (opts : Record)
    (rs : Vec descriptor.Requirement) : Prop :=
  ∃ records, Kids opts (tag 3) (.Ok records) ∧ records.val ≠ [] ∧
    Requirements (rules.requirement input) records (.Ok rs) ∧ ¬ AllConditional rs.val

structure DeclaredLaws (rules : DeclaredRules) (s : Schema) (svc : descriptor.schema.Service)
    (rpc : descriptor.schema.Rpc) (path : Text) (opts : Record) (free : Bool)
    (available : Slice Resource) (logical : Option Text) : Prop where
  read : ∀ input ∈ s.messages.val, ∀ r, Fit r →
    Gives Eq (descriptor.register.Schema.read_requirement s input r available logical)
      (rules.requirement input r)
  shape : Gives Eq (descriptor.register.read_shape rpc available) rules.shape
  filter : ∀ i ∈ s.messages.val, ∀ rs, DeclaredRequirements rules i opts rs →
    ∀ x first, Record.StringMeaning opts (tag 4) (.Ok x) → rs.val[0]? = some first →
    Gives Eq (descriptor.register.read_item_filter x first available logical)
    (rules.filter x first)
  attach : ∀ i ∈ s.messages.val, ∀ j ∈ s.messages.val, ∀ rs perm,
    DeclaredRequirements rules i opts rs →
    Gives Settled (descriptor.register.Schema.attach_shape s svc rpc (BaseDeclared rpc path rs perm)
      i j available) (rules.attach i j (BaseDeclared rpc path rs perm))
  finish : ∀ i ∈ s.messages.val, ∀ j ∈ s.messages.val, ∀ rs perm m,
    DeclaredRequirements rules i opts rs →
    rules.attach i j (BaseDeclared rpc path rs perm) (.Ok m) →
    Gives Eq (descriptor.register.declared_wildcards (alloc.vec.Vec.deref m.requirements)
      (.Parent (Str.ofBytes [112, 97, 114, 101, 110, 116]).bytes)) (rules.wildcards m) ∧
    (∀ vars, rules.wildcards m vars →
      Gives Eq (descriptor.register.Schema.read_batch s svc rpc m i j available
        (integerVal opts (tag 5)) vars) (rules.batch i j m (integerVal opts (tag 5)) vars)) ∧
    Gives Eq (descriptor.register.has_mutating_requirement (alloc.vec.Vec.deref m.requirements)
      m.writer) (rules.mutating m) ∧
    Gives Eq (descriptor.register.derive_effect (alloc.vec.Vec.deref m.requirements)
      m.writer free) (rules.effect m free)

set_option maxHeartbeats 1200000 in
theorem declared_method_gives {rules : DeclaredRules} {s : Schema} {svc : descriptor.schema.Service}
    {rpc : descriptor.schema.Rpc} {path : Text} {opts : Record} {free : Bool}
    {available : Slice Resource} {logical : Option Text}
    (fit : Fit opts) (laws : DeclaredLaws rules s svc rpc path opts free available logical) :
    Gives Eq (descriptor.register.Schema.read_declared s svc rpc path opts free available logical)
      (DeclaredMethod rules s rpc path opts free) := by
  unfold descriptor.register.Schema.read_declared DeclaredMethod
  refine with_message_gives (fun input hi => ?_) rfl
  refine with_message_gives (fun output ho => ?_) rfl
  refine tries (kids_gives _ _) (fun records kids => ?_) (fun _ => ⟨_, rfl, rfl⟩)
  refine known (empty_known records) (pick_known (fun _ => ret rfl) ?_)
  intro nonempty
  have residual := textClone rpc.input
  simp only [descriptor.register.Method.residual, residual, bind_ok]
  refine tries (requirements_give s input records available logical (rules.requirement input)
    (fun r hr => laws.read input hi r (kids_fit fit kids r hr))) (fun rs hr => ?_) (fun _ => ⟨_, rfl, rfl⟩)
  obtain ⟨_, run, spec⟩ := conditional_exact (alloc.vec.Vec.deref rs)
  refine known run (pick_iff spec (fun _ => ret rfl) ?_)
  intro uncond
  have valid : DeclaredRequirements rules input opts rs := ⟨records, kids, nonempty, hr, uncond⟩
  unfold FilterDeclared
  obtain ⟨_, has, flag⟩ := has_known opts (tag 4)
  refine known has (pick_iff flag ?_ ?_)
  case' refine_1 =>
    intro _
    refine bind_fact laws.shape ?_
    intro shape _
    cases shape
    case Ok => exact ret rfl
    case' Err =>
      have len := requirements_length hr
      have pos : 0 < rs.val.length := by rw [len]; exact List.length_pos_iff.mpr nonempty
      have idx : rs.val[(⟨0, by decide⟩ : Std.Usize).val]? = some rs.val[0] :=
        List.getElem?_eq_getElem pos
      conv => arg 3; simp only [List.getElem?_eq_getElem pos, Option.some.injEq, exists_eq_left']
      refine known (index_known idx) (tries (string_gives _ _) (fun x hx => ?_) (fun _ => ⟨_, rfl, rfl⟩))
      refine tries (laws.filter input hi rs valid x rs.val[0] hx idx) (fun perm _ => ?_) (fun _ => ⟨_, rfl, rfl⟩)
      unfold AttachDeclared
      refine tries_state (laws.attach input hi output ho rs (some perm) valid)
        (fun m hm => ?_) (fun _ _ => ⟨_, rfl, rfl⟩)
  case' refine_2 =>
    intro _
    unfold AttachDeclared
    refine tries_state (laws.attach input hi output ho rs none valid)
      (fun m hm => ?_) (fun _ _ => ⟨_, rfl, rfl⟩)
  all_goals
    obtain ⟨wild, batch, mutation, effect⟩ := laws.finish input hi output ho rs _ m valid hm
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine known (textFrom _) (bind_fact wild (fun vars hv => ?_))
    refine known (integer_known _ _) (tries (batch vars hv) (fun b _ => ?_) (fun _ => ⟨_, rfl, rfl⟩))
    refine pick (fun _ => bind_fact mutation (fun _ _ => pick (fun _ => ret rfl) ?_)) ?_
    all_goals intro _; exact bind_fact effect (fun _ _ => ret rfl)

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.declared_method_gives
