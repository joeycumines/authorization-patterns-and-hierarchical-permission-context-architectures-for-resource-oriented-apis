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
    (own available : Slice Resource) (logical : Option Text)
    (methods : ReadService) (imports : ReadImports)
    (inv : List Member → LocalState → Prop)
    (initial : inv members.val (alloc.vec.Vec.new _, alloc.vec.Vec.new _, false))
    (valid : ∀ m xs st, inv (m :: xs) st → m.1.val < s.services.val.length)
    (read : ∀ m xs st, inv (m :: xs) st → ∀ svc, s.services.val[m.1.val]? = some svc →
      Gives Settled (descriptor.register.add_service_methods s svc m.2.1.required own available logical st.1)
        (methods svc m.2.1.required st.1))
    (merge : ∀ m xs st, inv (m :: xs) st →
      Gives Settled (descriptor.register.add_service_imports (alloc.vec.Vec.deref m.2.1.imported) st.2.1)
        (imports m.2.1.imported st.2.1))
    (keep : ∀ m xs st, inv (m :: xs) st → ∀ w, LocalStep s methods imports st m (.Ok w) → inv xs w) :
    Gives LocalResult (descriptor.register.collect_local_methods s members own available logical
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)) (LocalMethods s members methods imports) := by
  refine indexed (body := fun x : MethodList × ImportList × Bool × Std.Usize => descriptor.register.collect_local_methods_loop.body
      s members own available logical x.1 x.2.1 x.2.2.1 x.2.2.2)
    (V := LocalResult) (step := LocalStep s methods imports)
    (stop := fun st => Ok (st.2.2, st.1, st.2.1)) members
    (fun (st : LocalState) i => (st.1, st.2.1, st.2.2, i)) inv
    (fun i eq st _ => ?_) (fun i j m xs st lt here next h => ⟨?_, keep m xs st h⟩)
    (alloc.vec.Vec.new _, alloc.vec.Vec.new _, false) initial
  · have no : ¬ i < Slice.len members := Nat.not_lt_of_ge (Nat.le_of_eq eq.symm)
    unfold descriptor.register.collect_local_methods_loop.body
    simp only [ite_eq_right no]
    exact ret (.done .ok)
  · have at_m : Slice.index_usize members i = .ok m := index_known here
    have svc := List.getElem?_eq_getElem (valid m xs st h)
    have read' := read m xs st h _ svc
    have merge' := merge m xs st h
    unfold descriptor.register.collect_local_methods_loop.body LocalStep
    simp only [ite_eq_left (show i < Slice.len members from lt), at_m, bind_ok,
      index_known svc, svc, Option.some.injEq, exists_eq_left']
    cases req : m.2.1.required <;> simp only [req] at read' <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Bool.true_or, Bool.false_or] <;>
      refine tries_state read' (fun ms _ => ?_) (fun _ _ => ⟨_, rfl, .err .err⟩) <;>
      refine tries_state merge' (fun es _ => ?_) (fun _ _ => ⟨_, rfl, .err .err⟩) <;>
      rw [advance_known i j next] <;> exact ret (Advanced.on (pack := fun (st : LocalState) i => (st.1, st.2.1, st.2.2, i)) (V := LocalResult) (j := j) (s := (_, _, _)))

abbrev RpcRule := descriptor.schema.Rpc → Ans descriptor.Method → Prop

def AppendRpc (rule : RpcRule) (ms : MethodList) (rpc : descriptor.schema.Rpc) :=
  Then (rule rpc) fun m => Adds ms m Ok

theorem add_service_methods_gives (s : Schema) (svc : descriptor.schema.Service) (required : Bool)
    (own available : Slice Resource) (logical : Option Text) (ms : MethodList)
    (rule : RpcRule)
    (read : ∀ rpc ∈ svc.methods.val,
      Gives Eq (descriptor.register.Schema.method s svc rpc required own available logical) (rule rpc))
    (room : ms.val.length + svc.methods.val.length < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.add_service_methods s svc required own available logical ms)
      (Goes (AppendRpc rule) Ok ms svc.methods.val) := by
  refine indexed (body := fun x : MethodList × Std.Usize =>
    descriptor.register.add_service_methods_loop.body s svc required own available logical x.1 x.2)
    (V := Settled) (step := AppendRpc rule) (stop := Ok) svc.methods Prod.mk
    (fun xs st => st.val.length + xs.length < UScalarTy.Usize.size)
    (fun i eq st _ => ?_) (fun i j rpc xs st lt here next h => ⟨?_, ?_⟩) ms room
  · have no : ¬ i < alloc.vec.Vec.len svc.methods := Nat.not_lt_of_ge (Nat.le_of_eq eq.symm)
    unfold descriptor.register.add_service_methods_loop.body
    simp only [ite_eq_right no]
    exact ret (.done .ok)
  · unfold descriptor.register.add_service_methods_loop.body AppendRpc
    simp only [ite_eq_left (show i < alloc.vec.Vec.len svc.methods from lt)]
    simp only [List.length_cons] at h
    refine known (index_known here) (tries (read rpc (List.mem_of_getElem? here))
      (fun _ _ => ?_) (fun _ => ⟨_, rfl, .err .err⟩))
    exact push_gives (by omega) fun _ _ => known (advance_known i j next) (ret .on)
  · intro w step
    obtain ⟨_, _, _, eq, same⟩ := Then.ok step
    cases same
    rw [eq, List.length_append, List.length_singleton]
    simp only [List.length_cons] at h
    omega

abbrev MergeRule := ImportList → descriptor.register.ImportedEntry → Ans ImportList → Prop

theorem add_service_imports_gives (es st : ImportList) (merge : MergeRule)
    (law : ∀ v e, v.val.length + 1 < UScalarTy.Usize.size →
      Gives Settled (descriptor.register.merge_service_import v e) (merge v e))
    (grow : ∀ v e w, merge v e (.Ok w) → w.val.length ≤ v.val.length + 1)
    (room : st.val.length + es.val.length < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.add_service_imports (alloc.vec.Vec.deref es) st)
      (Goes merge Ok st es.val) := by
  refine indexed (body := fun x : ImportList × Std.Usize =>
    descriptor.register.add_service_imports_loop.body (alloc.vec.Vec.deref es) x.1 x.2)
    (V := Settled) (step := merge) (stop := Ok) es Prod.mk
    (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size)
    (fun i eq v _ => ?_) (fun i j e xs v lt here next h => ⟨?_, ?_⟩) st room
  · have no : ¬ i < Slice.len es := Nat.not_lt_of_ge (Nat.le_of_eq eq.symm)
    unfold descriptor.register.add_service_imports_loop.body
    rw [alloc.vec.Vec.deref_eq, ite_eq_right no]
    exact ret (.done .ok)
  · have idx : Slice.index_usize es i = .ok e := index_known here
    unfold descriptor.register.add_service_imports_loop.body
    rw [alloc.vec.Vec.deref_eq, ite_eq_left (show i < Slice.len es from lt)]
    simp only [List.length_cons] at h
    refine known idx ?_
    obtain ⟨_, _, run, v', spec⟩ := law v e (by omega)
    rw [run]
    cases v' with
    | err => exact ⟨_, _, rfl, .err .err, spec⟩
    | ok =>
      rw [advance_known i j next]
      exact ⟨_, _, rfl, .on, spec⟩
  · intro w step
    have := grow _ _ _ step
    simp only [List.length_cons] at h
    omega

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

abbrev ServiceRule := descriptor.schema.Service → Bool → RpcRule

def ServiceMethods (rule : ServiceRule) : ReadService :=
  fun svc req ms => Goes (AppendRpc (rule svc req)) Ok ms svc.methods.val

def ServiceImports (merge : MergeRule) : ReadImports :=
  fun es st => Goes merge Ok st es.val

/-- The bound counts all declarations, even duplicate imports. This avoids
assuming that a successful merge always appends a new entry. -/
theorem local_methods_give (s : Schema) (members : Slice Member)
    (own available : Slice Resource) (logical : Option Text)
    (valid : members.val.length ≤ 16777216 ∧ ∀ m ∈ members.val,
      m.1.val < s.services.val.length ∧ m.2.1.imported.val.length ≤ 16777216)
    (sizes : ∀ svc ∈ s.services.val, svc.methods.val.length ≤ 16777216)
    (rule : ServiceRule) (merge : MergeRule)
    (law : ∀ svc ∈ s.services.val, ∀ req rpc, rpc ∈ svc.methods.val →
      Gives Eq (descriptor.register.Schema.method s svc rpc req own available logical)
        (rule svc req rpc))
    (mergeLaw : ∀ v e, v.val.length + 1 < UScalarTy.Usize.size →
      Gives Settled (descriptor.register.merge_service_import v e) (merge v e))
    (grow : ∀ v e w, merge v e (.Ok w) → w.val.length ≤ v.val.length + 1) :
    Gives LocalResult (descriptor.register.collect_local_methods s members own available logical
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _))
      (LocalMethods s members (ServiceMethods rule) (ServiceImports merge)) := by
  refine collect_local_methods_gives s members own available logical _ _
    (fun xs st => (∀ m ∈ xs, m ∈ members.val) ∧
      st.1.val.length + xs.length * 16777216 < UScalarTy.Usize.size ∧
      st.2.1.val.length + xs.length * 16777216 < UScalarTy.Usize.size)
    ?_ ?_ ?_ ?_ ?_
  · have big : (16777216 : Nat) * 16777216 < UScalarTy.Usize.size := by decide
    have := valid.1
    have room := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16777216 valid.1) big
    exact ⟨fun _ h => h, by simpa only [alloc.vec.Vec.new, List.length_nil, Nat.zero_add] using room, by simpa only [alloc.vec.Vec.new, List.length_nil, Nat.zero_add] using room⟩
  · intro m xs st h
    exact (valid.2 m (h.1 m (by simp))).1
  · intro m xs st h svc here
    have mem := List.mem_of_getElem? here
    have size := sizes svc mem
    have bound := h.2.1
    rw [List.length_cons, Nat.add_mul] at bound
    exact add_service_methods_gives s svc _ own available logical _ _ (law svc mem _) (by omega)
  · intro m xs st h
    have size := (valid.2 m (h.1 m (by simp))).2
    have bound := h.2.2
    rw [List.length_cons, Nat.add_mul] at bound
    exact add_service_imports_gives _ _ merge mergeLaw grow (by omega)
  · intro m xs st h w step
    obtain ⟨svc, here, step⟩ := step
    obtain ⟨ms, add, after⟩ := Then.ok step
    obtain ⟨es, merged, done⟩ := Then.ok after
    cases done
    have mgrow := growth (step := AppendRpc (rule svc m.2.1.required)) (by
      intro v e w step
      obtain ⟨_, _, _, eq, same⟩ := Then.ok step
      cases same
      simp [eq]) add
    have egrow := growth grow merged
    have size := sizes svc (List.mem_of_getElem? here)
    have count := (valid.2 m (h.1 m (by simp))).2
    have bounds := h.2
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at bounds
    exact ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), by dsimp; omega, by dsimp; omega⟩

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.local_methods_give
