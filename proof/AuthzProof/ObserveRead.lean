module
public import AuthzProof.ReadEvidence

/-! §3.6. Nameability via a read depends on an entire served Get or
    List. A permission with a familiar key is not a substitute for the
    other requirements of that method. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Hierarchy Gives

theorem domains (b : descriptor.Binding) :
    Gives Eq (descriptor.Binding.target_patterns b) (Domains b) := by
  unfold descriptor.Binding.target_patterns Domains
  cases b.target
  case ParentOf => exact SchemaRules.parents_give _
  all_goals
    simp only [bind_ok,Bool.false_eq_true,ite_false,SchemaRules.patterns_copy]
    exact ret rfl

theorem read_target (req : descriptor.Requirement) {n} (hn : Canonical n) :
    Gives Eq (policy.expand.Policy.read_target req n) (ReadTarget req.binding.target n) := by
  unfold policy.expand.Policy.read_target ReadTarget
  cases req.binding.target
  case Root => exact ret rfl
  case Resource => rw [nameClone];exact ret rfl
  all_goals
    obtain ⟨t,run,valid,parts⟩ := NameBytes.parent_closed hn
    refine ⟨t,_,run,rfl,fun x => ⟨?_,fun e => e.symm ▸ ⟨valid,parts⟩⟩⟩
    exact fun h => (NameBytes.components_equal h.1 valid).mp (h.2.trans parts.symm)

def Opens (p : Policy) (c : descriptor.Catalog) (who : Str) (known : name.Name → Prop)
    (n : name.Name) (r : descriptor.Requirement) :=
  ∃ key, Scan.First (fun k => k.permission.key = r.permission.key) c.keys.val key ∧
    ∃ target, ReadTarget r.binding.target n target ∧ Targets r.binding target ∧
      Holds p who known n key target

private theorem opens_lookup {p : Policy} {c : descriptor.Catalog} {who known n r found}
    (look : Scan.Lookup (fun k => k.permission.key = r.permission.key) c.keys.val found) :
    Opens p c who known n r ↔ ∃ key, found = some key ∧
      ∃ target, ReadTarget r.binding.target n target ∧ Targets r.binding target ∧
        Holds p who known n key target := by
  constructor
  · rintro ⟨key,first,h⟩
    exact ⟨key,look.unique (y := some key) first,h⟩
  rintro ⟨key,eq,h⟩
  cases eq;exact ⟨key,look,h⟩

private abbrev invokeBody (p : Policy) (c : descriptor.Catalog) (who : Str)
    (n : name.Name) (known : Slice name.Name) (t : core.slice.iter.Iter descriptor.Requirement × Bool) :=
  policy.expand.Policy.method_observes_read_loop.body p c who n known t.1 t.2

private theorem invoke_turn {p} (valid : ScopeNames p) (c : descriptor.Catalog)
    (who : Str) {n} (hn : Canonical n) {known} (seen : Known known)
    (r : descriptor.Requirement) (rs : List descriptor.Requirement) (found : Bool)
    (plain : r.condition = none) :
    let check := invokeBody p c who n known (⟨r::rs⟩,found)
    let openRead := Opens p c who (· ∈ known.val) n r
    (openRead ∧ check = .ok (.cont (⟨rs⟩,true))) ∨ (¬ openRead ∧ check = .ok (.done false)) := by
  obtain ⟨k,call,look⟩ := Lookup.key c r.permission.key
  have rule := opens_lookup (p := p) (who := who) (known := (· ∈ known.val)) (n := n) (r := r) look
  simp only [invokeBody,policy.expand.Policy.method_observes_read_loop.body,
    core.slice.iter.IteratorSliceIter.next_cons,bind_ok,plain,core.option.Option.is_some,
    Option.isSome_none,Bool.false_eq_true,ite_false,alloc.string.String.deref,alloc.string.String.as_str,
    call,rule]
  cases k with
  | none => simp
  | some k =>
    obtain ⟨t,_,get,rfl,target⟩ := read_target r hn
    obtain ⟨ps,_,patterns,rfl,only⟩ := domains r.binding
    obtain ⟨inside,binds,domainSpec⟩ := in_domain ps t
    obtain ⟨allowed,proof,attested⟩ := holds valid who hn t k seen
    cases inside <;> cases allowed <;>
      simp [target,Targets,only,← domainSpec,← attested,get,patterns,binds,proof]

def CanInvoke (p : Policy) (c : descriptor.Catalog) (who : Str) (known : name.Name → Prop)
    (n : name.Name) (rs : List descriptor.Requirement) (found : Bool) :=
  (found = true ∨ ∃ r ∈ rs, r.condition = none) ∧
  ∀ r ∈ rs, r.condition = none → Opens p c who known n r

theorem invoke {p} (valid : ScopeNames p) (c : descriptor.Catalog) (who : Str)
    {n} (hn : Canonical n) {known} (seen : Known known) (m : descriptor.Method) :
    Tests (policy.expand.Policy.method_observes_read p c who n m known)
      (CanInvoke p c who (· ∈ known.val) n m.requirements.val false) := by
  let body := invokeBody p c who n known
  suffices aux : ∀ rs found, Tests (loop body (⟨rs⟩,found))
      (CanInvoke p c who (· ∈ known.val) n rs found) from aux m.requirements.val false
  intro rs
  induction rs with
  | nil => exact fun found => ⟨found,rfl,by simp [CanInvoke]⟩
  | cons r rs ih =>
    intro found
    change Tests (iterate body (rs.length+1+1) (⟨r::rs⟩,found)) _
    by_cases plain : r.condition = none
    · rcases invoke_turn valid c who hn seen r rs found plain with ⟨yes,go⟩ | ⟨no,stop⟩
      · rw [SchemaRules.iterate_step go]
        exact (ih true).same (by simp [CanInvoke,plain,yes])
      exact ⟨false,SchemaRules.iterate_done stop,by simp [CanInvoke,plain,no]⟩
    have skip : body (⟨r::rs⟩,found) = .ok (.cont (⟨rs⟩,found)) := by
      cases eq : r.condition with
      | none => contradiction
      | some _ =>
        simp [body,policy.expand.Policy.method_observes_read_loop.body,eq,
          core.option.Option.is_some]
    rw [SchemaRules.iterate_step skip]
    exact (ih found).same (by simp [CanInvoke,plain])

def ReadAs (ty : Str) (op : descriptor.Standard) (m : descriptor.Method) :=
  ∃ a, m.address = some a ∧ a.resource_type = ty ∧ a.operation = op

private theorem standard_ne (a b : descriptor.Standard) :
    Tests (core.cmp.PartialEq.ne.trait_default descriptor.Standard.Insts.CoreCmpPartialEqStandard a b)
      (a ≠ b) := by
  cases a <;> cases b <;> first | exact ⟨false,rfl,by simp⟩ | exact ⟨true,rfl,by simp⟩

theorem same_field (t u : descriptor.Target) :
    Tests (descriptor.Target.same_field t u) (SchemaRules.TargetPath t = SchemaRules.TargetPath u) := by
  cases t <;> cases u <;>
    simp [Tests,descriptor.Target.same_field,SchemaRules.target_path,SchemaRules.TargetPath,Lookup.equal]

def AddressChecks (t : descriptor.Target) (rs : List descriptor.Requirement) (seen : Bool) :=
  (seen = true ∨ ∃ r ∈ rs, r.condition = none) ∧
    ∀ r ∈ rs, r.condition = none → FromAddress t r

private theorem address_checks (a : descriptor.Binding) (rs : List descriptor.Requirement) (seen : Bool) :
    Tests (descriptor.Method.observes_loop ⟨rs⟩ a seen) (AddressChecks a.target rs seen) := by
  let body := fun x : core.slice.iter.Iter descriptor.Requirement × Bool =>
    descriptor.Method.observes_loop.body a x.1 x.2
  induction rs generalizing seen with
  | nil => exact ⟨seen,rfl,by simp [AddressChecks]⟩
  | cons r rs ih =>
    change Tests (iterate body (rs.length+1+1) (⟨r::rs⟩,seen)) _
    cases opt : r.condition with
    | some _ =>
      have skip : body (⟨r::rs⟩,seen) = .ok (.cont (⟨rs⟩,seen)) := by
        simp [body,descriptor.Method.observes_loop.body,opt,core.option.Option.is_some]
      rw [SchemaRules.iterate_step skip]
      exact (ih seen).same (by simp [AddressChecks,opt])
    | none =>
      obtain ⟨v,run,iff⟩ := same_field r.binding.target a.target
      have root : Tests (descriptor.Target.is_root r.binding.target) (r.binding.target = .Root) := by
        cases r.binding.target <;> simp [Tests,descriptor.Target.is_root]
      obtain ⟨b,check,iff'⟩ := root
      by_cases ok : FromAddress a.target r
      · have step : body (⟨r::rs⟩,seen) = .ok (.cont (⟨rs⟩,true)) := by
          rw [FromAddress,← iff,← iff'] at ok
          cases b <;> cases v <;>
            simp [body,descriptor.Method.observes_loop.body,opt,check,run,core.option.Option.is_some] at ok ⊢
        rw [SchemaRules.iterate_step step]
        exact (ih true).same (by simp [AddressChecks,opt,ok])
      have stop : body (⟨r::rs⟩,seen) = .ok (.done false) := by
        rw [FromAddress,← iff,← iff'] at ok
        cases b <;> cases v <;> simp [body,descriptor.Method.observes_loop.body,opt,check,run,
          core.option.Option.is_some] at ok ⊢
      exact ⟨false,SchemaRules.iterate_done stop,by simp [AddressChecks,opt,ok]⟩

theorem served_read (m : descriptor.Method) (ty : Str) (op : descriptor.Standard) :
    Tests (descriptor.Method.observes m ty op) (ReadAs ty op m ∧ AddressOnly m) := by
  unfold descriptor.Method.observes AddressOnly ReadAs
  cases m.disposition <;> try solve | exact ⟨false,rfl,by simp⟩
  cases m.address with
  | none => exact ⟨false,rfl,by simp⟩
  | some a =>
    obtain ⟨v,run,iff⟩ := standard_ne a.operation op
    have neq : alloc.string.String.ne_str a.resource_type ty = .ok (!decide (a.resource_type = ty)) :=
      stringNe _ _
    cases v with
    | true => exact ⟨false,by simp [run],by simp [iff.mp rfl]⟩
    | false =>
      have eq : a.operation = op := Classical.byContradiction (mt iff.mpr Bool.false_ne_true)
      by_cases same : a.resource_type = ty
      case neg => exact ⟨false,by simp [run,neq,same],by simp [same]⟩
      simp only [run,bind_ok,Bool.false_eq_true,ite_false,neq]
      simp only [same,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
      cases m.item_filter <;> cases m.batch <;>
        try solve | exact ⟨false,rfl,by simp⟩
      obtain ⟨x,scan,law⟩ := address_checks a.binding m.requirements.val false
      exact ⟨x,scan,by simpa [AddressChecks,same,eq] using law⟩

private theorem by_operation {p} (valid : ScopeNames p) (c : descriptor.Catalog) (who : Str)
    {n} (hn : Canonical n) {known} (seen : Known known) (ty : Str) (op : descriptor.Standard) :
    Tests (policy.expand.Policy.any_read_method_allowed p c who n ty op known)
      (∃ m ∈ c.methods.val, ReadAs ty op m ∧ Invokes p c who (· ∈ known.val) n m) := by
  refine Scan.any (policy.expand.Policy.any_read_method_allowed_loop.body p c who n ty op known)
    (fun m => ReadAs ty op m ∧ Invokes p c who (· ∈ known.val) n m) rfl ?_ c.methods.val
  intro m ms
  obtain ⟨read,check,method⟩ := served_read m ty op
  obtain ⟨value,run,law⟩ := invoke valid c who hn seen m
  have both : (ReadAs ty op m ∧ Invokes p c who (· ∈ known.val) n m) ↔
      read = true ∧ value = true := by
    rw [method,law]
    constructor
    · exact fun ⟨a,h,req⟩ => ⟨⟨a,h⟩,.inr h.2.2.2.1,req⟩
    exact fun ⟨⟨a,h⟩,_,req⟩ => ⟨a,h,req⟩
  cases read <;> cases value <;> simp [policy.expand.Policy.any_read_method_allowed_loop.body,
    alloc.string.String.deref,alloc.string.String.as_str,check,run,both]

theorem type_read {p} (valid : ScopeNames p) (c : descriptor.Catalog) (who : Str)
    {n} (hn : Canonical n) {known} (seen : Known known) (ty : Str) :
    Tests (policy.expand.Policy.type_read_allowed p c who n ty known)
      (∃ m ∈ c.methods.val, ∃ a, m.address = some a ∧ a.resource_type = ty ∧
        (a.operation = .Get ∨ a.operation = .List) ∧ Invokes p c who (· ∈ known.val) n m) := by
  obtain ⟨g,get,x⟩ := by_operation valid c who hn seen ty .Get
  obtain ⟨l,list,y⟩ := by_operation valid c who hn seen ty .List
  have done : policy.expand.Policy.type_read_allowed p c who n ty known = .ok (g || l) := by
    cases g <;> simp [policy.expand.Policy.type_read_allowed,get,list]
  refine ⟨_,done,?_⟩
  rw [Bool.or_eq_true,x,y]
  constructor
  · rintro (⟨m,mem,⟨a,e,t,op⟩,inv⟩ | ⟨m,mem,⟨a,e,t,op⟩,inv⟩)
    · exact ⟨m,mem,a,e,t,.inl op,inv⟩
    · exact ⟨m,mem,a,e,t,.inr op,inv⟩
  rintro ⟨m,mem,a,e,t,op | op,inv⟩
  · exact .inl ⟨m,mem,⟨a,e,t,op⟩,inv⟩
  · exact .inr ⟨m,mem,⟨a,e,t,op⟩,inv⟩

theorem observes {p} (valid : ScopeNames p) (c : descriptor.Catalog) (who : Str)
    {n} (hn : Canonical n) {known} (seen : Known known) :
    Tests (policy.expand.Policy.observed_read p c who n known) (Observes p c who (· ∈ known.val) n) := by
  refine Scan.any (policy.expand.Policy.observed_read_loop.body p c.selected c.service c.resources c.methods
    c.keys c.schema who n known) _ rfl ?_ c.resources.val
  intro r rs
  obtain ⟨b,test,inside⟩ := in_domain r.patterns n
  obtain ⟨d,check,spec⟩ := type_read valid c who hn seen r.resource_type
  cases c
  cases b <;> cases d <;>
    simp [policy.expand.Policy.observed_read_loop.body,test,check,← inside,← spec]

#print axioms observes
end AuthzProof.Grants
