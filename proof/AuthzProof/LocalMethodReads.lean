module
public import AuthzProof.CombineReads

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

abbrev MethodList := Vec descriptor.Method
abbrev ImportList := Vec descriptor.register.ImportedEntry
abbrev LocalState := MethodList × ImportList × Bool
abbrev LocalAnswer := Bool × MethodList × ImportList

inductive LocalResult : Ans Bool × MethodList × ImportList → Ans LocalAnswer → Prop where
  | ok {b ms es} : LocalResult (.Ok b, ms, es) (.Ok (b, ms, es))
  | err {e ms es} : LocalResult (.Err e, ms, es) (.Err e)

abbrev ReadService := descriptor.schema.Service → Bool → MethodList → Ans MethodList → Prop
abbrev ReadImports := ImportList → ImportList → Ans ImportList → Prop

def LocalStep (s : Schema) (methods : ReadService) (imports : ReadImports)
    (st : LocalState) (m : Member) (o : Ans LocalState) : Prop :=
  ∃ svc, s.services.val[m.1.val]? = some svc ∧
    Then (methods svc m.2.1.required st.1) (fun ms =>
      Then (imports m.2.1.imported st.2.1) fun es =>
        Ok (ms, es, m.2.1.required || st.2.2)) o

def LocalMethods (s : Schema) (members : Slice Member) (methods : ReadService) (imports : ReadImports) :=
  Goes (LocalStep s methods imports) (fun st => Ok (st.2.2, st.1, st.2.1))
    (alloc.vec.Vec.new _, alloc.vec.Vec.new _, false) members.val

theorem collect_local_methods_gives (s : Schema) (members : Slice Member)
    (available : Slice Resource) (logical : Option Str) (advisory : Bool)
    (methods : ReadService) (imports : ReadImports)
    (inv : List Member → LocalState → Prop)
    (initial : inv members.val (alloc.vec.Vec.new _, alloc.vec.Vec.new _, false))
    (valid : ∀ m xs st, inv (m :: xs) st → m.1.val < s.services.val.length)
    (read : ∀ m xs st, inv (m :: xs) st → ∀ svc, s.services.val[m.1.val]? = some svc →
      Gives Settled (descriptor.register.add_service_methods s svc m.2.1.required available logical st.1 advisory)
        (methods svc m.2.1.required st.1))
    (merge : ∀ m xs st, inv (m :: xs) st →
      Gives Settled (descriptor.register.add_service_imports (alloc.vec.Vec.deref m.2.1.imported) st.2.1)
        (imports m.2.1.imported st.2.1))
    (keep : ∀ m xs st, inv (m :: xs) st → ∀ w, LocalStep s methods imports st m (.Ok w) → inv xs w) :
    Gives LocalResult (descriptor.register.collect_local_methods s members available logical
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) advisory) (LocalMethods s members methods imports) := by
  refine indexed (body := fun x : MethodList × ImportList × Bool × Std.Usize => descriptor.register.collect_local_methods_loop.body
      s members available logical advisory x.1 x.2.1 x.2.2.1 x.2.2.2)
    (V := LocalResult) (step := LocalStep s methods imports)
    (stop := fun st => Ok (st.2.2, st.1, st.2.1)) members
    (fun (st : LocalState) i => (st.1, st.2.1, st.2.2, i)) inv
    (fun i eq st _ => ?_) (fun i j m xs st lt here next h => ⟨?_, keep m xs st h⟩)
    (alloc.vec.Vec.new _, alloc.vec.Vec.new _, false) initial
  · have no : ¬ i < Slice.len members := mt ShapeBound.below.mp (by omega)
    unfold descriptor.register.collect_local_methods_loop.body
    simp only [ite_eq_right no]
    exact ret (.done .ok)
  · have at_m : Slice.index_usize members i = .ok m := by
      rw [Slice.index_usize_of_lt _ _ lt, Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans here)]
    have svc := List.getElem?_eq_getElem (valid m xs st h)
    have read' := read m xs st h _ svc
    have merge' := merge m xs st h
    unfold descriptor.register.collect_local_methods_loop.body LocalStep
    simp only [ite_eq_left (show i < Slice.len members from ShapeBound.below.mpr lt), at_m, bind_ok,
      index_known svc, svc, Option.some.injEq, exists_eq_left']
    cases req : m.2.1.required <;> simp only [req] at read' <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Bool.true_or, Bool.false_or] <;>
      refine tries_state read' (fun ms _ => ?_) (fun _ _ => ⟨_, rfl, .err .err⟩) <;>
      refine tries_state merge' (fun es _ => ?_) (fun _ _ => ⟨_, rfl, .err .err⟩) <;>
      rw [advance_known i j next] <;> exact ret (Advanced.on (pack := fun (st : LocalState) i => (st.1, st.2.1, st.2.2, i)) (V := LocalResult) (j := j) (s := (_, _, _)))

abbrev RpcRule := descriptor.schema.Rpc → Ans descriptor.Method → Prop
abbrev ServiceRule := Service → Bool → Vec Resource → RpcRule

def RpcPath (service member path : Str) : Prop :=
  path.bytes.val = service.bytes.val ++ Slash :: member.bytes.val

theorem member_path (service member : Str)
    (room : service.bytes.val.length + 1 + member.bytes.val.length < UScalarTy.Usize.size) :
    ∃ path, descriptor.service_member service member = .ok path ∧ RpcPath service member path := by
  obtain ⟨stem,first,eq⟩ := AuthzProof.Text.append service pb%"/"
    (by change service.bytes.val.length + 1 < _; omega)
  obtain ⟨out,last,joined⟩ := AuthzProof.Text.append stem member
    (by rw [eq,List.length_append]; exact room)
  exact ⟨out,by rw [descriptor.service_member,alloc.string.String.from_str,bind_ok,first,bind_ok,last],
    by rw [RpcPath,joined,eq,List.append_assoc];rfl⟩

def UnknownMethod (rpc : descriptor.schema.Rpc) (path : Str) : descriptor.Method :=
  ⟨path,rpc.input,.Undeclared,.Unknown,alloc.vec.Vec.new _,none,none,none,rpc.server_streaming,none⟩

/-- Strict registration propagates the first method error. Advisory
registration preserves the RPC and its stream bit but drops every implied
permission and labels the effect UNKNOWN. -/
def AppendRpc (svc : Service) (advisory : Bool) (rule : RpcRule) (ms : MethodList)
    (rpc : descriptor.schema.Rpc) (out : Ans MethodList) : Prop :=
  ∃ result, rule rpc result ∧ match result with
    | .Ok m => Adds ms m Ok out
    | .Err e =>
      if advisory then ∃ path, RpcPath svc.name rpc.name path ∧ Adds ms (UnknownMethod rpc path) Ok out
      else out = .Err e

theorem appended_length {svc advisory rule ms rpc w} (h : AppendRpc svc advisory rule ms rpc (.Ok w)) :
    w.val.length = ms.val.length + 1 := by
  obtain ⟨r,_,h⟩ := h
  cases r with
  | Ok m => obtain ⟨_,eq,same⟩ := h; cases same; simp [eq]
  | Err e =>
    cases advisory with
    | false => cases h
    | true => obtain ⟨_,_,_,eq,same⟩ := h; cases same; simp [eq]

def ServiceMethods (s : Schema) (advisory : Bool) (rule : ServiceRule) : ReadService :=
  fun svc req ms => Within s svc.file fun f =>
    Then (LocalResources s f.package) fun own =>
      Goes (AppendRpc svc advisory (rule svc req own)) Ok ms svc.methods.val

def PathRoom (svc : Service) : Prop :=
  ∀ rpc ∈ svc.methods.val, svc.name.bytes.val.length + 1 + rpc.name.bytes.val.length < UScalarTy.Usize.size

theorem add_service_methods_gives {s : Schema} (linked : Ready s) (svc : Service)
    (member : svc ∈ s.services.val) (required advisory : Bool)
    (available : Slice Resource) (logical : Option Str) (ms : MethodList)
    (rule : ServiceRule)
    (read : ∀ f, s.files.val[svc.file.val]? = some f →
      ∀ own, LocalResources s f.package (.Ok own) → ∀ rpc ∈ svc.methods.val,
        Gives Eq (descriptor.register.Schema.method s svc rpc required own available logical)
          (rule svc required own rpc))
    (paths : PathRoom svc)
    (room : ms.val.length + svc.methods.val.length < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.add_service_methods s svc required available logical ms advisory)
      (ServiceMethods s advisory rule svc required ms) := by
  have file := List.getElem?_eq_getElem (linked.service_file svc member)
  unfold descriptor.register.add_service_methods ServiceMethods
  refine within_gives file (known (index_known file)
    (tries (local_gives' linked _) (fun own loc => ?_) (fun _ => ⟨_,rfl,.err⟩)))
  refine indexed (body := fun x : MethodList × Std.Usize =>
    descriptor.register.add_service_methods_loop.body s.extension_package s.tags s.core_client
      s.files s.messages s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators svc.file svc.name svc.methods svc.options
      required available logical advisory own x.1 x.2)
    (V := Settled) (step := AppendRpc svc advisory (rule svc required own)) (stop := Ok) svc.methods Prod.mk
    (fun xs st => st.val.length + xs.length < UScalarTy.Usize.size)
    (fun i eq st _ => ?_) (fun i j rpc xs st lt here next h => ⟨?_, ?_⟩) ms room
  · have no : ¬ i < alloc.vec.Vec.len svc.methods := mt ShapeBound.below.mp (by omega)
    unfold descriptor.register.add_service_methods_loop.body
    simp only [ite_eq_right no]
    exact ret (.done .ok)
  · obtain ⟨r,_,call,rfl,spec⟩ := read _ file own loc rpc (List.mem_of_getElem? here)
    unfold descriptor.register.add_service_methods_loop.body
    simp only [ite_eq_left (show i < alloc.vec.Vec.len svc.methods from ShapeBound.below.mpr lt),
      index_known here,bind_ok,alloc.vec.Vec.deref_eq,call]
    simp only [List.length_cons] at h
    conv => arg 3; ext; simp only [AppendRpc,spec,exists_eq_left]
    cases r with
    | Ok m => exact push_gives (by omega) fun _ _ => known (advance_known i j next) (ret .on)
    | Err e =>
      cases advisory with
      | false => exact ret (.err .err)
      | true =>
        obtain ⟨path,join,word⟩ := member_path svc.name rpc.name (paths rpc (List.mem_of_getElem? here))
        have unique : ∀ z, RpcPath svc.name rpc.name z ↔ z = path :=
          fun z => ⟨fun h => NameParse.str_ext (h.trans word.symm),fun e => e.symm ▸ word⟩
        conv => arg 3; ext; simp only [ite_true,unique,exists_eq_left]
        have fallback : descriptor.register.Method.residual path rpc .Undeclared .Unknown =
            .ok (UnknownMethod rpc path) := rfl
        exact known rfl (known rfl (known join (known fallback
          (push_gives (by omega) fun _ _ => known (advance_known i j next) (ret .on)))))
  · intro w step
    rw [appended_length step]
    simp only [List.length_cons] at h
    omega


abbrev MergeRule := ImportList → descriptor.register.ImportedEntry → Ans ImportList → Prop

/-- `Good` is what the comparison of two entries needs to know of each. -/
structure MergeLaw (Good : descriptor.register.ImportedEntry → Prop) (merge : MergeRule) : Prop where
  gives : ∀ v e, (∀ x ∈ v.val, Good x) → Good e → v.val.length + 1 < UScalarTy.Usize.size →
    Gives Settled (descriptor.register.merge_service_import v e) (merge v e)
  grow : ∀ v e w, merge v e (.Ok w) → w.val.length ≤ v.val.length + 1
  keep : ∀ v e w, (∀ x ∈ v.val, Good x) → Good e → merge v e (.Ok w) → ∀ x ∈ w.val, Good x

theorem add_service_imports_gives (es st : ImportList) {Good} {merge : MergeRule} (law : MergeLaw Good merge)
    (new : ∀ e ∈ es.val, Good e) (old : ∀ e ∈ st.val, Good e)
    (room : st.val.length + es.val.length < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.add_service_imports (alloc.vec.Vec.deref es) st)
      (Goes merge Ok st es.val) := by
  refine indexed (body := fun x : ImportList × Std.Usize =>
    descriptor.register.add_service_imports_loop.body (alloc.vec.Vec.deref es) x.1 x.2)
    (V := Settled) (step := merge) (stop := Ok) es Prod.mk
    (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size ∧ (∀ e ∈ xs, Good e) ∧ ∀ e ∈ v.val, Good e)
    (fun i eq v _ => ?_) (fun i j e xs v lt here next h => ⟨?_, ?_⟩) st ⟨room, new, old⟩
  · have no : ¬ i < Slice.len es := mt ShapeBound.below.mp (by omega)
    unfold descriptor.register.add_service_imports_loop.body
    rw [alloc.vec.Vec.deref_eq, ite_eq_right no]
    exact ret (.done .ok)
  · have idx : Slice.index_usize es i = .ok e := by
      rw [Slice.index_usize_of_lt _ _ lt, Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans here)]
    unfold descriptor.register.add_service_imports_loop.body
    rw [alloc.vec.Vec.deref_eq, ite_eq_left (show i < Slice.len es from ShapeBound.below.mpr lt)]
    simp only [List.length_cons] at h
    refine known idx ?_
    obtain ⟨_, _, run, v', spec⟩ := law.gives v e h.2.2 (h.2.1 e List.mem_cons_self) (by omega)
    rw [run]
    cases v' with
    | err => exact ⟨_, _, rfl, .err .err, spec⟩
    | ok =>
      rw [advance_known i j next]
      exact ⟨_, _, rfl, .on, spec⟩
  · intro w step
    have := law.grow _ _ _ step
    simp only [List.length_cons] at h
    exact ⟨by omega, fun e m => h.2.1 e (List.mem_cons_of_mem _ m), law.keep _ _ _ h.2.2 (h.2.1 e List.mem_cons_self) step⟩

private theorem growth {α β : Type} {step : Vec α → β → Ans (Vec α) → Prop}
    (grow : ∀ v e w, step v e (.Ok w) → w.val.length ≤ v.val.length + 1)
    {v w xs} (run : Goes step Ok v xs (.Ok w)) : w.val.length ≤ v.val.length + xs.length := by
  induction xs generalizing v with
  | nil => cases run with | nil h => cases h; simp
  | cons x xs ih =>
    cases run with
    | on h rest =>
      have := grow _ _ _ h
      have := ih rest
      rw [List.length_cons]
      omega

def ServiceImports (merge : MergeRule) : ReadImports :=
  fun es st => Goes merge Ok st es.val

/-- The bound counts all declarations, even duplicate imports. This avoids
assuming that a successful merge always appends a new entry. -/
theorem local_methods_give {s : Schema} (linked : Ready s) (members : Slice Member)
    (available : Slice Resource) (logical : Option Str) (advisory : Bool)
    (valid : members.val.length ≤ 16777216 ∧ ∀ m ∈ members.val,
      m.1.val < s.services.val.length ∧ m.2.1.imported.val.length ≤ 16777216)
    (sizes : ∀ svc ∈ s.services.val, svc.methods.val.length ≤ 16777216)
    (rule : ServiceRule) {Good : descriptor.register.ImportedEntry → Prop} {merge : MergeRule}
    (new : ∀ m ∈ members.val, ∀ e ∈ m.2.1.imported.val, Good e)
    (paths : ∀ svc ∈ s.services.val, PathRoom svc)
    (law : ∀ svc ∈ s.services.val, ∀ req f, s.files.val[svc.file.val]? = some f →
      ∀ own, LocalResources s f.package (.Ok own) → ∀ rpc ∈ svc.methods.val,
      Gives Eq (descriptor.register.Schema.method s svc rpc req own available logical)
        (rule svc req own rpc))
    (mergeLaw : MergeLaw Good merge) :
    Gives LocalResult (descriptor.register.collect_local_methods s members available logical
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) advisory)
      (LocalMethods s members (ServiceMethods s advisory rule) (ServiceImports merge)) := by
  refine collect_local_methods_gives s members available logical advisory _ _
    (fun xs st => (∀ m ∈ xs, m ∈ members.val) ∧
      st.1.val.length + xs.length * 16777216 < UScalarTy.Usize.size ∧
      st.2.1.val.length + xs.length * 16777216 < UScalarTy.Usize.size ∧ ∀ e ∈ st.2.1.val, Good e)
    ?_ ?_ ?_ ?_ ?_
  · have big : (16777216 : Nat) * 16777216 < UScalarTy.Usize.size := by decide
    have := valid.1
    have room := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16777216 valid.1) big
    exact ⟨fun _ h => h, by simpa only [alloc.vec.Vec.new, List.length_nil, Nat.zero_add] using room, by simpa only [alloc.vec.Vec.new, List.length_nil, Nat.zero_add] using room, by simp⟩
  · intro m xs st h
    exact (valid.2 m (h.1 m (by simp))).1
  · intro m xs st h svc here
    have mem := List.mem_of_getElem? here
    have size := sizes svc mem
    have bound := h.2.1
    rw [List.length_cons, Nat.add_mul] at bound
    exact add_service_methods_gives linked svc mem _ advisory available logical _ rule (law svc mem _) (paths svc mem) (by omega)
  · intro m xs st h
    have size := (valid.2 m (h.1 m (by simp))).2
    have bound := h.2.2.1
    rw [List.length_cons, Nat.add_mul] at bound
    exact add_service_imports_gives _ _ mergeLaw (new m (h.1 m (by simp))) h.2.2.2 (by omega)
  · intro m xs st h w step
    obtain ⟨svc, here, step⟩ := step
    obtain ⟨ms, add, after⟩ := Then.ok step
    obtain ⟨es, merged, done⟩ := Then.ok after
    cases done
    obtain ⟨f,_,add⟩ := add
    obtain ⟨own,_,add⟩ := Then.ok add
    have mgrow := growth (step := AppendRpc svc advisory (rule svc m.2.1.required own))
      (fun _ _ _ step => Nat.le_of_eq (appended_length step)) add
    have egrow := growth mergeLaw.grow merged
    have size := sizes svc (List.mem_of_getElem? here)
    have count := (valid.2 m (h.1 m (by simp))).2
    have fits := new m (h.1 m (by simp))
    have good := (Goes.keeps (Inv := fun xs v => (∀ e ∈ xs, Good e) ∧ ∀ e ∈ v.val, Good e)
      (fun e xs v v' inv st => ⟨fun x mx => inv.1 x (List.mem_cons_of_mem _ mx), mergeLaw.keep _ _ _ inv.2 (inv.1 e List.mem_cons_self) st⟩)
      ⟨fits, h.2.2.2⟩ merged).2
    have bounds := And.intro h.2.1 h.2.2.1
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at bounds
    exact ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), by dsimp; omega, by dsimp; omega, good⟩

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.local_methods_give
