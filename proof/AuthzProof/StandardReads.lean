module
public import AuthzProof.StandardOutput
public import AuthzProof.Wildcards
public import AuthzProof.LocalMethodDeclared

/-! §4.2. A standard declaration couples the RPC name, method shape,
    resource, key, effect and conditional create requirement. The schema
    rules for address, writer and batch are shared with explicit methods. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def StandardInput (package : Str) (rpc : descriptor.schema.Rpc) : Prop :=
  rpc.input.bytes.val = (if package.bytes.val = [] then [] else package.bytes.val ++ lit ".") ++
    rpc.name.bytes.val ++ lit "Request"

theorem standard_name (package : Str) (rpc : descriptor.schema.Rpc)
    (room : package.bytes.val.length + rpc.name.bytes.val.length + 8 < UScalarTy.Usize.size) :
    ∃ full, descriptor.register.rpc_message package rpc.name pb%"Request" = .ok full ∧
      (rpc.input = full ↔ StandardInput package rpc) := by
  obtain ⟨full,run,val⟩ := rpc_message package rpc.name pb%"Request" (by change _ + 7 < _; omega)
  refine ⟨full,run,?_⟩
  rw [text_ext,val]
  rfl

theorem ShapeFrom.selected {name rs k i op} (shape : ShapeFrom name rs k (.Ok (i,op))) :
    ∃ n r, i.val = k+n ∧ rs[n]? = some r ∧ First r name op := by
  induction rs generalizing k with
  | nil => cases shape
  | cons x xs ih =>
    rcases shape with ⟨j,other,place,spells,eq⟩ | ⟨_,rest⟩
    · cases eq; exact ⟨0,x,place,rfl,spells⟩
    obtain ⟨n,r,e,at_r,spec⟩ := ih rest
    exact ⟨n+1,r,by omega,by simpa using at_r,spec⟩

structure StandardLayout where
  address : Message → Resource → descriptor.Standard → Ans descriptor.Address → Prop
  writer : Message → Resource → descriptor.Address → Ans (Option descriptor.Writer) → Prop
  batch : Message → Message → descriptor.Method → Vec Str → Ans (Option descriptor.Batch) → Prop

def RequirementsOf (a : descriptor.Address) (key : descriptor.Permission) :
    Option descriptor.Requirement → List descriptor.Requirement
  | none => [⟨key,a.binding,none⟩]
  | some upsert => [⟨key,a.binding,none⟩,upsert]

def StandardBase (rpc : descriptor.schema.Rpc) (path : Str) (op : descriptor.Standard)
    (address : descriptor.Address) (rs : Vec descriptor.Requirement) (writer : Option descriptor.Writer) :
    descriptor.Method :=
  ⟨path,rpc.input,.Requirements,EffectOf op,rs,some address,none,none,rpc.server_streaming,writer⟩

def StandardRequirements (layout : StandardLayout) (s : Schema) (rpc : descriptor.schema.Rpc)
    (path : Str) (input output : Message) (r : Resource) (op : descriptor.Standard)
    (a : descriptor.Address) (vars : Vec Str) (o : Ans descriptor.Method) : Prop :=
  ∃ key, StandardKey r op key ∧
    Then (Upsert s input r a) (fun extra o =>
      ∃ rs : Vec descriptor.Requirement, rs.val = RequirementsOf a key extra ∧
      Then (layout.writer input r a) (fun writer =>
        let base := StandardBase rpc path op a rs writer
        Then (layout.batch input output base vars) fun batch => Ok {base with batch}) o) o

def BoundStandard (layout : StandardLayout) (s : Schema) (rpc : descriptor.schema.Rpc)
    (path : Str) (input output : Message) (r : Resource) (op : descriptor.Standard)
    (a : descriptor.Address) (vars : Vec Str) : Ans descriptor.Method → Prop :=
  Pick (vars.val = [] ∨ MayWildcard input a)
    (Then (WildcardVariables r vars.val) fun _ =>
      let fixed := WithVariables a vars
      let rules := StandardRequirements layout s rpc path input output r op fixed vars
      Pick (op = .Delete) (Then (BoolField input pb%"allow_missing") fun _ => rules) rules)
    (Refuse .InvalidWildcard)

def StandardShape (layout : StandardLayout) (s : Schema) (rpc : descriptor.schema.Rpc)
    (path package : Str) (input output : Message) (option : Record) (r : Resource)
    (op : descriptor.Standard) : Ans descriptor.Method → Prop :=
  Then (Record.StringsMeaning option (tag 1)) fun vars =>
  Pick (StandardOutput op package rpc r.message output)
    (Then (layout.address input r op) fun a =>
      BoundStandard layout s rpc path input output r op a vars)
    (Refuse .InvalidMethodShape)

def StandardMethod (layout : StandardLayout) (s : Schema) (rpc : descriptor.schema.Rpc)
    (path package : Str) (option : Record) (rs : Slice Resource) : Ans descriptor.Method → Prop :=
  Pick (StandardInput package rpc ∧ rpc.client_streaming = false ∧ rpc.server_streaming = false)
    (WithMessage s rpc.input fun input =>
      WithMessage s rpc.output fun output =>
      Then (ShapeFrom rpc.name.bytes.val rs.val 0) fun (i,op) =>
      Pick (num rpc.options (tag 34) = 1 ∧ EffectOf op ≠ .ReadOnly)
        (Refuse .InvalidMethodShape) fun o =>
          ∃ r, rs.val[i.val]? = some r ∧ StandardShape layout s rpc path package input output option r op o)
    (Refuse .InvalidMethodShape)

def ShapeRoom (rs : Slice Resource) : Prop :=
  ∀ r ∈ rs.val, r.noun.bytes.val.length + 11 < UScalarTy.Usize.size ∧
    r.plural.bytes.val.length + 11 < UScalarTy.Usize.size

structure LayoutLaws (layout : StandardLayout) (s : Schema) (svc : Service) (rpc : descriptor.schema.Rpc)
    (path : Str) (option : Record) (rs : Slice Resource) : Prop where
  address : ∀ input ∈ s.messages.val, ∀ r ∈ rs.val, ∀ op,
    Gives Eq (descriptor.register.Schema.shape_address s input r op) (layout.address input r op)
  writer : ∀ input ∈ s.messages.val, ∀ r ∈ rs.val, ∀ op a,
    layout.address input r op (.Ok a) → ∀ vars, Record.StringsMeaning option (tag 1) (.Ok vars) →
    Gives Eq (descriptor.register.Schema.shape_writer s input r (WithVariables a vars))
      (layout.writer input r (WithVariables a vars))
  batch : ∀ input ∈ s.messages.val, ∀ output ∈ s.messages.val, ∀ r ∈ rs.val, ∀ op a,
    layout.address input r op (.Ok a) → ∀ vars, Record.StringsMeaning option (tag 1) (.Ok vars) →
    ∀ key, StandardKey r op key → ∀ extra, Upsert s input r (WithVariables a vars) (.Ok extra) →
    ∀ reqs : Vec descriptor.Requirement, reqs.val = RequirementsOf (WithVariables a vars) key extra →
    ∀ writer, layout.writer input r (WithVariables a vars) (.Ok writer) →
    let base := StandardBase rpc path op (WithVariables a vars) reqs writer
    Gives Eq (descriptor.register.Schema.read_batch s svc rpc base input output rs none vars)
      (layout.batch input output base vars)

private theorem deletion (op : descriptor.Standard) :
    ∃ b, descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq op .Delete = .ok b ∧ (b = true ↔ op = .Delete) := by
  cases op <;> first | exact ⟨false,rfl,by simp⟩ | exact ⟨true,rfl,by simp⟩

private theorem reqs_append (a : descriptor.Address) (key : descriptor.Permission)
    (extra : Option descriptor.Requirement) :
    ∃ rs : Vec descriptor.Requirement, (do
      let first ← alloc.vec.Vec.push (alloc.vec.Vec.new _) (⟨key,a.binding,none⟩ : descriptor.Requirement)
      match extra with
      | none => Result.ok first
      | some x => alloc.vec.Vec.push first x) = .ok rs ∧ rs.val = RequirementsOf a key extra := by
  cases extra <;> exact ⟨_,rfl,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem standard_gives {s : Schema} [NameTables.Indexed s] {svc : Service} {rpc : descriptor.schema.Rpc}
    {path : Str} {option : Record} {rs : Slice Resource} {layout : StandardLayout}
    {f : descriptor.schema.File} (here : s.files.val[svc.file.val]? = some f)
    (room : f.package.bytes.val.length + rpc.name.bytes.val.length + 9 < UScalarTy.Usize.size)
    (space : ShapeRoom rs) (laws : LayoutLaws layout s svc rpc path option rs) :
    Gives Eq (descriptor.register.Schema.read_standard s svc rpc path option rs)
      (StandardMethod layout s rpc path f.package option rs) := by
  classical
  obtain ⟨full,word,correct⟩ := standard_name f.package rpc (by omega)
  unfold descriptor.register.Schema.read_standard StandardMethod
  refine known (index_known here) (known rfl (known rfl (known word (known (stringNe _ _) ?_))))
  by_cases same : rpc.input = full
  case neg =>
    rw [pick_false (fun h => same (correct.mpr h.1))]
    exact becomes (ite_eq_left (by simp [same])) (ret rfl)
  refine becomes (ite_eq_right (by simp [same])) ?_
  by_cases client : rpc.client_streaming = true
  · rw [pick_false (by simp [client])];exact becomes (ite_eq_left client) (ret rfl)
  refine becomes (ite_eq_right client) ?_
  by_cases stream : rpc.server_streaming = true
  · rw [pick_false (by simp [stream])];exact becomes (ite_eq_left stream) (ret rfl)
  rw [pick_true ⟨correct.mp same,Bool.eq_false_iff.mpr client,Bool.eq_false_iff.mpr stream⟩]
  refine becomes (ite_eq_right stream) ?_
  refine with_message_gives (fun input hi => ?_) rfl
  refine with_message_gives (fun output ho => ?_) rfl
  refine tries (read_shape_gives rpc rs space) (fun shape declared => known (number_known _ _) ?_) (by passes)
  obtain ⟨i,op⟩ := shape
  obtain ⟨n,r,pos,at_r,_⟩ := ShapeFrom.selected declared
  have idx : rs.val[i.val]? = some r := by simpa [pos] using at_r
  have hr := List.mem_of_getElem? idx
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp idx
  have get : Slice.index_usize rs i = .ok r := by rw [Slice.index_usize_of_lt _ _ lt,eq]
  have small : r.plural.bytes.val.length + 7 < UScalarTy.Usize.size := by have := space r hr; omega
  have test : SchemaDecodeFieldsExact.numberVal rpc.options (tag 34) = ⟨1,by decide⟩ ↔
      num rpc.options (tag 34) = 1 := ⟨fun h => congrArg UScalar.val h,fun h => UScalar.val_inj h⟩
  conv => arg 3; simp only [idx,Option.some.injEq,exists_eq_left']
  by_cases free : num rpc.options (tag 34) = 1
  case' pos =>
    refine becomes (ite_eq_left (test.mpr free)) ?_
    let writes := match op with
      | .Get | .List | .BatchGet => false
      | _ => true
    have mutation : writes = true ↔ num rpc.options (tag 34) = 1 ∧ EffectOf op ≠ .ReadOnly := by
      cases op <;> simp [writes,EffectOf,free]
    open_join check
    refine becomes (y := check writes) ?_ ?_
    · clear_value check; unfold writes; cases op <;> rfl
    unfold check
    refine pick_iff mutation (fun _ => ret rfl) (fun _ => ?_)
  case' neg =>
    rw [pick_false (fun p => free p.1)]
    refine becomes (ite_eq_right (mt test.mp free)) ?_
  all_goals
    refine known get (tries (texts_gives option _) (fun vars hv => ?_) (by passes))
    refine known (standard_output_eq _ _ _ _ _ _ room) (pick_iff decide_eq_true_iff ?_ (fun _ => ret rfl))
    intro _
    refine tries (laws.address input hi r hr _) (fun a ha => ?_) (by passes)
    unfold BoundStandard
    obtain ⟨b,takes,can⟩ := may_wildcard input a
    rw [pick_or]
    refine known (empty_known vars) (pick_known ?_ (fun _ => known takes (pick_iff can ?_ (fun _ => ret rfl))))
    all_goals
      intro _
      refine tries (wildcard_gives r vars) (fun _ _ => ?_) (by passes)
      conv => arg 3; dsimp only
      conv => arg 2; dsimp (config := { zeta := false, zetaHave := false }) only
      open_join bindVars
      refine becomes (y := bindVars (WithVariables a vars).binding.wildcard_variables) ?_ ?_
      · clear_value bindVars
        unfold WithVariables
        cases a.binding.per_item <;> simp [strings_copy]
      unfold bindVars
      refine pick_test (deletion _) ?_ ?_
      case' refine_1 =>
        intro _
        refine known rfl (tries (bool_field_gives _ _) (fun _ _ => ?_) (by passes))
      case' refine_2 => intro _
      all_goals
        refine known (standard_effect_exact _) (known rfl ?_)
        refine bind_fact (standard_permission_gives r _ small) (fun key hk => ?_)
        refine known (binding_copy _) ?_
        let fixed := WithVariables a vars
        let one : Vec descriptor.Requirement := ⟨[⟨key,fixed.binding,none⟩],by change 1 < UScalarTy.Usize.size;decide⟩
        refine known (d := one) rfl (tries (upsert_gives s input r fixed small) (fun extra he => ?_) (by passes))
        obtain ⟨reqs,run,valid⟩ := reqs_append fixed key extra
        have unique (xs : Vec descriptor.Requirement) : xs.val = RequirementsOf (WithVariables a vars) key extra ↔ xs = reqs :=
          ⟨fun h => Slice.val_inj (h.trans valid.symm),fun e => e.symm ▸ valid⟩
        conv => arg 3; ext; simp only [unique,exists_eq_left]
        conv => arg 2; dsimp (config := { zeta := false, zetaHave := false }) only
        open_join finish
        refine becomes (y := finish reqs) ?_ ?_
        · clear_value finish
          change (match extra with
            | none => Result.ok one
            | some x => alloc.vec.Vec.push one x) = .ok reqs at run
          cases extra <;> dsimp only at run ⊢
          · cases run; rfl
          · rw [run,bind_ok]
        unfold finish
        refine tries (laws.writer input hi r hr _ a ha vars hv) (fun writer hw => ?_) (by passes)
        exact tries (laws.batch input hi output ho r hr _ a ha vars hv key hk extra he reqs valid writer hw)
          (fun _ _ => ret rfl) (by passes)

#print axioms standard_gives
end AuthzProof.SchemaRules
