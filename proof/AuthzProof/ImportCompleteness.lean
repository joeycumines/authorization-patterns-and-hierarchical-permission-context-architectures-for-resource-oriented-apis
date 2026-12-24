module
public import AuthzProof.MethodAssembly

/-! §4.2. A required sibling API must account for all RPCs of each
implemented service. Missing service and missing disposition have different
errors. The order here is the order of the combined roster. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives descriptor.register

theorem listed (es : Slice ImportedEntry) (path : Str) :
    ∃ b, entry_listed es path = .ok b ∧ (b = true ↔ ∃ e ∈ es.val, e.method = path) := by
  refine indexed_any es (entry_listed_loop.body es path) (fun e => e.method = path)
    (fun i eq => ?_) (fun i j x lt here next => ?_)
  · have stop : ¬ i < Slice.len es := mt ShapeBound.below.mp (by omega)
    simp [entry_listed_loop.body,stop]
  have get : Slice.index_usize es i = .ok x := by
    rw [Slice.index_usize_of_lt _ _ lt,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans here)]
  have hit : i < Slice.len es := ShapeBound.below.mpr lt
  by_cases present : x.method = path <;>
    simp [entry_listed_loop.body,hit,get,Lookup.equal,present,advance_known i j next]

def Accounted (name : Str) (es : Slice ImportedEntry) (rpc : Rpc) : Prop :=
  ∃ e ∈ es.val, RpcPath name rpc.name e.method

def Dispositions (name : Str) (es : Slice ImportedEntry) (svc : Service) : Ans Unit → Prop :=
  Goes (fun _ rpc => Pick (Accounted name es rpc) (Ok ()) (Refuse .MissingDeclaration))
    Ok () svc.methods.val

theorem disposition_scan (svc : Service) (room : PathRoom svc) (es : Slice ImportedEntry) :
    Gives Eq (check_imported_service_loop svc.name es svc ⟨0,by decide⟩) (Dispositions svc.name es svc) := by
  refine indexed (body := check_imported_service_loop.body svc.name es svc)
    (V := Eq) (step := fun _ rpc => Pick (Accounted svc.name es rpc) (Ok ()) (Refuse .MissingDeclaration))
    (stop := Ok) svc.methods (fun _ i => i) (fun _ _ => True)
    (fun i eq _ _ => ?_) (fun i j rpc xs _ lt here next _ => ⟨?_,fun _ _ => trivial⟩) () trivial
  · have stop : ¬ i < alloc.vec.Vec.len svc.methods := mt ShapeBound.below.mp (by omega)
    unfold check_imported_service_loop.body
    rw [ite_eq_right stop]
    exact ret (.done rfl)
  obtain ⟨path,made,word⟩ := member_path svc.name rpc.name (room rpc (List.mem_of_getElem? here))
  obtain ⟨b,run,present⟩ := listed es path
  have accounted : b = true ↔ Accounted svc.name es rpc := by
    rw [present]
    exact ⟨fun ⟨x,h,e⟩ => ⟨x,h,e.symm ▸ word⟩,
      fun ⟨x,h,e⟩ => ⟨x,h,NameParse.str_ext (e.trans word.symm)⟩⟩
  unfold check_imported_service_loop.body
  simp only [ite_eq_left (show i < alloc.vec.Vec.len svc.methods from ShapeBound.below.mpr lt),
    alloc.string.String.deref,alloc.string.String.as_str,bind_ok,index_known here,made,run,advance_known i j next]
  exact pick_iff accounted (fun _ => ret .on) (fun _ => ret (.err rfl))

def ServiceComplete (s : Schema) (es : Slice ImportedEntry) (name : Str) (o : Ans Unit) : Prop :=
  ∃ v, Scan.Lookup (fun svc => svc.name = name) s.services.val v ∧
    (match v with
      | none => Refuse .InvalidReference
      | some svc => Dispositions name es svc) o

theorem service_complete_gives (s : Schema) [NameTables.Indexed s] (paths : ∀ svc ∈ s.services.val, PathRoom svc)
    (es : Slice ImportedEntry) (name : Str) :
    Gives Eq (check_imported_service s name es) (ServiceComplete s es name) := by
  obtain ⟨v,run,spec⟩ := Lookup.service s name
  have unique (w) : Scan.Lookup (fun svc => svc.name = name) s.services.val w ↔ w = v :=
    ⟨fun h => h.unique spec,fun h => h.symm ▸ spec⟩
  conv => arg 3; ext; simp only [ServiceComplete,unique,exists_eq_left]
  simp only [check_imported_service,alloc.string.String.deref,alloc.string.String.as_str,bind_ok]
  rw [run,bind_ok]
  cases v with
  | none => exact ret rfl
  | some svc =>
    simp only [Scan.Lookup] at spec
    rw [← spec.1]
    exact disposition_scan svc (paths _ spec.mem) es

def AllImports (s : Schema) (names : Slice Str) (es : Slice ImportedEntry) :=
  Goes (fun _ => ServiceComplete s es) Ok () names.val

theorem completeness_gives (s : Schema) [NameTables.Indexed s] (paths : ∀ svc ∈ s.services.val, PathRoom svc)
    (names : Slice Str) (es : Slice ImportedEntry) :
    Gives Eq (check_imported_completeness s names es) (AllImports s names es) := by
  refine indexed (body := check_imported_completeness_loop.body s names es) (V := Eq)
    (step := fun _ => ServiceComplete s es) (stop := Ok) names (fun _ i => i) (fun _ _ => True)
    (fun i eq _ _ => ?_) (fun i j x xs _ lt here next _ => ⟨?_,fun _ _ => trivial⟩) () trivial
  · have stop : ¬ i < Slice.len names := mt ShapeBound.below.mp (by omega)
    unfold check_imported_completeness_loop.body
    rw [ite_eq_right stop]
    exact ret (.done rfl)
  have get : Slice.index_usize names i = .ok x := by
    rw [Slice.index_usize_of_lt _ _ lt,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans here)]
  obtain ⟨result,_,run,rfl,meaning⟩ := service_complete_gives s paths es x
  unfold check_imported_completeness_loop.body
  simp only [ite_eq_left (show i < Slice.len names from ShapeBound.below.mpr lt),
    get,bind_ok,run,advance_known i j next]
  cases result with
  | Ok _ => exact ⟨_,_,rfl,.on,meaning⟩
  | Err _ => exact ⟨_,_,rfl,.err rfl,meaning⟩

theorem checked_all {α : Type} (step : α → Ans Unit → Prop) (xs : List α) :
    Goes (fun _ => step) Ok () xs (.Ok ()) ↔ ∀ x ∈ xs, step x (.Ok ()) := by
  induction xs with
  | nil => exact ⟨fun _ => by simp,fun _ => .nil rfl⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · intro h; cases h with | on first rest => exact ⟨first,rest⟩
    · exact fun h => .on h.1 h.2

theorem completeness_exact (s : Schema) [NameTables.Indexed s] (paths : ∀ svc ∈ s.services.val, PathRoom svc)
    (names : Slice Str) (es : Slice ImportedEntry) :
    check_imported_completeness s names es = .ok (.Ok ()) ↔
      ∀ name ∈ names.val, ∃ svc, Scan.First (fun svc => svc.name = name) s.services.val svc ∧
        ∀ rpc ∈ svc.methods.val, Accounted name es rpc := by
  rw [(completeness_gives s paths names es).iff,AllImports,checked_all]
  apply forall_congr'; intro name; apply forall_congr'; intro _
  constructor
  · rintro ⟨_ | svc,first,h⟩
    · cases h
    change Dispositions name es svc (.Ok ()) at h
    rw [Dispositions,checked_all] at h
    exact ⟨svc,first,fun rpc mem => by
      rcases h rpc mem with ⟨yes,_⟩ | ⟨_,bad⟩
      · exact yes
      · cases bad⟩
  · rintro ⟨svc,first,done⟩
    refine ⟨some svc,first,?_⟩
    exact (checked_all _ _).mpr fun rpc mem => .inl ⟨done rpc mem,rfl⟩

#print axioms completeness_exact
end AuthzProof.SchemaRules
