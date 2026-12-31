module
public import AuthzProof.ServiceCharge
public import AuthzProof.CatalogFinish
public import AuthzProof.ShapeEdges

/-! §4.2. Budget both final traversals against the actual number of
    declarations. The sum of methods and dispositions is bounded by the
    service records once, not once for each sibling. Each attached writer
    visits at most the fields of the original descriptor and contributes
    at most two domains per guard (upsert). -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

private theorem local_count {s ms advisory readers required locals entries}
    (facts : MemberFacts s ms.val) (run : MethodsOf s ms advisory readers (.Ok (required,locals,entries))) :
    locals.val.length + entries.val.length ≤ (ms.val.map (MemberCost s)).sum := by
  suffices aux : ∀ {xs start},
      Goes (LocalStep s (ServiceMethods s advisory (RpcMeaning s readers)) (ServiceImports MergeImport))
        (fun st => Ok (st.2.2,st.1,st.2.1)) start xs (.Ok (required,locals,entries)) →
      MemberFacts s xs → locals.val.length + entries.val.length ≤
        start.1.val.length + start.2.1.val.length + (xs.map (MemberCost s)).sum by
    simpa using aux run facts
  intro xs
  induction xs with
  | nil =>
    intro st run _
    cases run with | nil stop => cases stop;simp
  | cons m xs ih =>
    intro st run valid
    cases run with
    | on step tail =>
      have more := ih tail (fun x h => valid x (List.mem_cons_of_mem _ h))
      obtain ⟨svc,here,step⟩ := step
      obtain ⟨added,localMethods,step⟩ := Then.ok step
      obtain ⟨imports,merged,done⟩ := Then.ok step
      cases done
      obtain ⟨_,_,localMethods⟩ := localMethods
      obtain ⟨_,_,localMethods⟩ := Then.ok localMethods
      have methods := traversal_bound localMethods (fun v => v.val.length) 1 added.val.length
        (fun _ eq => by cases eq;exact Nat.le_refl _) (fun _ _ _ _ step => Nat.le_of_eq (appended_length step))
      have imported := traversal_bound merged (fun v => v.val.length) 1 imports.val.length
        (fun _ eq => by cases eq;exact Nat.le_refl _) (fun _ _ _ _ step => merge_import_length step)
      obtain ⟨_,_,at_m,decl⟩ := valid m List.mem_cons_self
      cases Option.some.inj (at_m.symm.trans here)
      have cost := service_import_cost decl
      have charge : MemberCost s m = svc.methods.val.length + SchemaTotalBound.allCost svc.options.fields.val := by
        rw [MemberCost,SlotCost,here];rfl
      rw [List.map_cons,List.sum_cons,charge]
      simp only [Nat.mul_one] at methods imported
      dsimp only at more
      omega

theorem methods_limit {bytes tags raw p ms advisory readers required locals entries explicit methods}
    (decl : Declares bytes tags (.Ok raw))
    (services : p.schema.services = raw.services)
    (distinct : RosterSources p ms) (facts : MemberFacts p.schema ms.val)
    (localRead : MethodsOf p.schema ms advisory readers (.Ok (required,locals,entries)))
    (resolved : Resolve p.schema explicit advisory locals entries (.Ok methods)) :
    methods.val.length ≤ 2 * 16777216 := by
  have total := member_cost distinct facts
  unfold ServiceWeight at total
  rw [services] at total
  have le := Nat.le_trans (local_count facts localRead) (Nat.le_trans total (total_service_cost decl))
  have growth := traversal_bound resolved (fun ms => ms.val.length) 1 methods.val.length
    (fun _ eq => by cases eq; exact Nat.le_refl _) (fun _ _ _ _ step => by
      obtain ⟨_,_,_,append,same⟩ := Then.ok step
      cases same;simp [append])
  exact Nat.le_trans (by simpa using growth) le

def SmallBinding (b : descriptor.Binding) : Prop := Few b.patterns.val

def SmallWriter (writer : descriptor.Writer) : Prop :=
  SmallBinding writer.binding ∧ (AllGuards writer.shape.messages.val).length ≤ 16777216 ∧
    ClosedShape writer.shape

def SmallMethod (m : descriptor.Method) : Prop :=
  m.requirements.val.length ≤ 16777216 ∧
  (∀ r ∈ m.requirements.val, SmallBinding r.binding) ∧
  (∀ w, m.writer = some w → SmallWriter w) ∧
  ∀ a, m.address = some a → SmallBinding a.binding

private theorem rate {α : Type} {cost : α → Nat} {n} {xs : List α}
    (cap : ∀ x ∈ xs, cost x ≤ n) : (xs.map cost).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y h => cap y (List.mem_cons_of_mem _ h))
    have first := cap x List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega

theorem method_charge_limit {m} (small : SmallMethod m) :
    MethodCost m ≤ 16777216 * 195 := by
  have reqs : (m.requirements.val.map RequirementCost).sum ≤ 16777216 * 65 := by
    refine Nat.le_trans (rate (n := 65) (fun req h => ?_)) (Nat.mul_le_mul_right 65 small.1)
    have := (small.2.1 req h).1
    unfold RequirementCost;omega
  have writer : WriterCost m ≤ 16777216 * 130 := by
    unfold WriterCost
    cases h : m.writer with
    | none => exact Nat.zero_le _
    | some w =>
      obtain ⟨binding,length,_⟩ := small.2.2.1 w h
      refine Nat.le_trans (rate (n := 130) (fun g _ => ?_)) (Nat.mul_le_mul_right 130 length)
      have := binding.1; unfold GuardCost;omega
  unfold MethodCost;omega

/-- Methods name few keys. -/
theorem key_limit {methods : MethodList} (count : methods.val.length ≤ 2 * 16777216)
    (bound : ∀ m ∈ methods.val, SmallMethod m) : (methods.val.map MethodCost).sum ≤ 2 * 16777216 * (16777216 * 195) :=
  Nat.le_trans (rate fun m h => method_charge_limit (bound m h)) (Nat.mul_le_mul_right _ count)

/-- The resources that methods name, and those of the API, are few. -/
theorem reference_limit {own : Vec Resource} {methods : MethodList}
    (resources : own.val.length ≤ 2048 * 16777216)
    (count : methods.val.length ≤ 2 * 16777216)
    (bound : ∀ m ∈ methods.val, SmallMethod m) :
    own.val.length + (methods.val.map ReferenceCost).sum ≤ 2048 * 16777216 + 2 * 16777216 * (16777216+2) :=
  Nat.add_le_add resources (Nat.le_trans (rate fun m h => Nat.add_le_add_right (bound m h).1 2) (Nat.mul_le_mul_right _ count))

theorem catalog_room {own : Vec Resource} {methods : MethodList}
    (resources : own.val.length ≤ 2048 * 16777216)
    (count : methods.val.length ≤ 2 * 16777216)
    (bound : ∀ m ∈ methods.val, SmallMethod m) : CatalogRoom own methods := by
  have keys := key_limit count bound
  have refs := reference_limit resources count bound
  have cap : 2 * 16777216 * (16777216 * 195) < UScalarTy.Usize.size := by decide
  exact ⟨by omega,by omega⟩

theorem shape_guard_limit {s r sh} (fields : SchemaTotalBound.schemaFields s ≤ 16777216)
    (valid : ShapeInput s r) (built : WriterShape s r (.Ok sh)) :
    (AllGuards sh.messages.val).length ≤ 16777216 := by
  have := valid.linked.indexed
  have run := ((shape_gives valid).iff _).mpr built
  exact Nat.le_trans (guard_count _) (Nat.le_trans (ShapeBound.shape_members run) fields)

/-- What every local and imported method satisfies, every method of the roster does. A catalog that only advises also holds unreadable
    ones. -/
theorem all_methods {P : descriptor.Method → Prop} {s ms advisory readers required locals entries explicit methods}
    (unknown : advisory = true → ∀ svc ∈ s.services.val, ∀ rpc ∈ svc.methods.val, ∀ path,
      RpcPath svc.name rpc.name path → P (UnknownMethod rpc path))
    (localRead : MethodsOf s ms advisory readers (.Ok (required,locals,entries)))
    (resolved : Resolve s explicit advisory locals entries (.Ok methods))
    (localBound : ∀ svc ∈ s.services.val, ∀ req f, s.files.val[svc.file.val]? = some f →
      ∀ own, LocalResources s f.package (.Ok own) → ∀ rpc ∈ svc.methods.val, ∀ m,
        RpcMeaning s readers svc req own rpc (.Ok m) → P m)
    (importedBound : ∀ e ∈ entries.val, ∀ m, ImportedMethod s explicit advisory e (.Ok m) → P m) :
    ∀ m ∈ methods.val, P m := by
  let Good := fun v : MethodList => ∀ m ∈ v.val, P m
  have extend {v : MethodList} {m w} (prior : Good v) (small : P m)
      (h : Adds v m Ok (.Ok w)) : Good w := by
    obtain ⟨_,eq,same⟩ := h; cases same
    intro x mem;rw [eq] at mem
    rcases List.mem_append.mp mem with old | last
    · exact prior x old
    cases List.mem_singleton.mp last; exact small
  have inv := Goes.through localRead (fun st => Good st.1) (by simp [Good])
    (fun m hm v w prior step => ?_)
  · obtain ⟨_,good,eq⟩ := inv
    cases eq
    have complete := Goes.through resolved Good good (fun e he v w prior step => ?_)
    · obtain ⟨_,done,eq⟩ := complete;cases eq;exact done
    obtain ⟨_,read,added⟩ := Then.ok step
    exact extend prior (importedBound e he _ read) added
  obtain ⟨svc,here,step⟩ := step
  obtain ⟨_,steps,step⟩ := Then.ok step
  obtain ⟨_,_,done⟩ := Then.ok step
  cases done
  obtain ⟨f,file,steps⟩ := steps
  obtain ⟨own,loc,steps⟩ := Then.ok steps
  have members := Goes.through steps Good prior (fun rpc atRpc v w good st => ?_)
  · obtain ⟨_,ok,eq⟩ := members; cases eq;exact ok
  obtain ⟨answer,decl,append⟩ := st
  cases answer with
  | Ok method =>
    exact extend good (localBound svc (List.mem_of_getElem? here) _ f file own loc rpc atRpc _ decl) append
  | Err _ =>
    cases advisory with
    | false => cases append
    | true =>
      obtain ⟨_,path,added⟩ := append
      exact extend good (unknown rfl svc (List.mem_of_getElem? here) rpc atRpc _ path) added

theorem all_small {s ms advisory readers required locals entries explicit methods}
    (localRead : MethodsOf s ms advisory readers (.Ok (required,locals,entries)))
    (resolved : Resolve s explicit advisory locals entries (.Ok methods))
    (localBound : ∀ svc ∈ s.services.val, ∀ req f, s.files.val[svc.file.val]? = some f →
      ∀ own, LocalResources s f.package (.Ok own) → ∀ rpc ∈ svc.methods.val, ∀ m,
        RpcMeaning s readers svc req own rpc (.Ok m) → SmallMethod m)
    (importedBound : ∀ e ∈ entries.val, ∀ m, ImportedMethod s explicit advisory e (.Ok m) → SmallMethod m) :
    ∀ m ∈ methods.val, SmallMethod m :=
  all_methods (fun _ _ _ _ _ _ _ => by simp [UnknownMethod,SmallMethod]) localRead resolved localBound importedBound

#print axioms methods_limit
#print axioms catalog_room
#print axioms all_small
end AuthzProof.SchemaRules
