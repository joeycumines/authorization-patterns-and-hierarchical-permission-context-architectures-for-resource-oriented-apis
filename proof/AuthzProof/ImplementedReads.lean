module
public import AuthzProof.CombineReads
public import AuthzProof.GuardReads

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def ImplementEntry (v : Vec Str) (e : ImportedEntry) : Ans (Vec Str) → Prop :=
  Then (CatalogInterpret.SplitMeaning e.method) fun p => InsertName v p.1

def Implemented (entries : Slice ImportedEntry) :=
  Goes ImplementEntry Ok (alloc.vec.Vec.new _) entries.val

private theorem implement_length {v e w} (h : ImplementEntry v e (.Ok w)) :
    w.val.length ≤ v.val.length + 1 := by
  obtain ⟨_, _, st⟩ := Then.ok h
  exact insert_size st

theorem implemented_length {entries w} (h : Implemented entries (.Ok w)) :
    w.val.length ≤ entries.val.length := by
  suffices aux : ∀ (xs : List ImportedEntry) (v : Vec Str),
      Goes ImplementEntry Ok v xs (.Ok w) → w.val.length ≤ v.val.length + xs.length by
    simpa using aux _ _ h
  intro xs
  induction xs with
  | nil =>
    intro v go
    cases go with
    | nil same => cases same; simp
  | cons e xs ih =>
    intro v go
    cases go with
    | on first rest =>
      have := implement_length first
      have := ih _ rest
      simp only [List.length_cons]
      omega

theorem implemented_gives (entries : Slice ImportedEntry)
    (valid : ∀ e ∈ entries.val, Utf8Valid e.method.bytes.val)
    (room : entries.val.length + 1 < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.add_implemented_entries entries (alloc.vec.Vec.new _))
      (Implemented entries) := by
  refine indexed (body := fun z => descriptor.register.add_implemented_entries_loop.body entries z.1 z.2)
    (V := Settled) (step := ImplementEntry) (stop := Ok) entries Prod.mk
    (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size)
    (fun i eq v _ => ?_) (fun i j e xs v lt idx next inv => ⟨?_, ?_⟩)
    (alloc.vec.Vec.new _) (by simp; omega)
  · unfold descriptor.register.add_implemented_entries_loop.body
    simp only [ite_eq_right (show ¬ i < entries.len from mt ShapeBound.below.mp (by omega))]
    exact ret (.done .ok)
  · unfold descriptor.register.add_implemented_entries_loop.body ImplementEntry
    have get : entries.index_usize i = .ok e := by
      have h := List.getElem?_eq_getElem lt
      rw [Slice.index_usize_of_lt _ _ lt,Option.some.inj (h.symm.trans idx)]
    simp only [ite_eq_left (show i < entries.len from ShapeBound.below.mpr lt), get, bind_ok]
    refine known rfl (tries (CatalogInterpret.split_gives e.method (valid e (List.mem_of_getElem? idx))) ?_ (fun _ => ⟨_, rfl, .err .err⟩))
    rintro ⟨x,y⟩ _
    simp only [List.length_cons] at inv
    obtain ⟨b,w,run,q⟩ := insert_exact v x (by omega)
    dsimp only
    rw [run, advance_known i j next]
    exact ⟨_, _, rfl, .on, q⟩
  · intro w st
    have := implement_length st
    simp only [List.length_cons] at inv
    omega

def ReturnsOperation (xs : List descriptor.schema.Rpc) : Prop :=
  ∃ rpc ∈ xs, rpc.output = pb%"google.longrunning.Operation"

private theorem operation_scan (svc : descriptor.schema.Service) (n : Nat) (i : Std.Usize)
    (budget : i.val + n = UScalarTy.Usize.size) :
    ∃ b, iterate (descriptor.register.service_returns_operation_loop.body svc) n i = .ok b ∧
      (b = true ↔ ReturnsOperation (svc.methods.val.drop i.val)) := by
  induction n generalizing i with
  | zero => have := i.bound; omega
  | succ n ih =>
    rw [iterate]
    unfold descriptor.register.service_returns_operation_loop.body
    by_cases lt : i.val < svc.methods.val.length
    · let rpc := svc.methods.val[i.val]
      let j : Std.Usize := ⟨i.val+1, by have := svc.methods.bound; omega⟩
      have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) svc.methods i =
          .ok rpc := index_known (List.getElem?_eq_getElem lt)
      simp only [ite_eq_left (show i < alloc.vec.Vec.len svc.methods from ShapeBound.below.mpr lt), get,
        bind_ok,alloc.string.String.as_str]
      rw [show Str.eq rpc.output pb%"google.longrunning.Operation" = .ok (decide (rpc.output = pb%"google.longrunning.Operation")) from textEquality _ _]
      have split : ReturnsOperation (svc.methods.val.drop i.val) ↔
          rpc.output = pb%"google.longrunning.Operation" ∨
          ReturnsOperation (svc.methods.val.drop j.val) := by
        rw [List.drop_eq_getElem_cons lt]
        simp only [ReturnsOperation, List.mem_cons, or_and_right, exists_or, exists_eq_left]; rfl
      by_cases hit : rpc.output = pb%"google.longrunning.Operation"
      · refine ⟨true, ?_, by rw [split]; simp [hit]⟩
        simp [hit]
      · obtain ⟨b, run, q⟩ := ih j (by dsimp [j]; omega)
        refine ⟨b, ?_, by rw [split, or_iff_right hit]; exact q⟩
        simp only [advance_known i j rfl,hit,decide_false,Bool.false_eq_true,ite_false,bind_ok]
        exact run
    · rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len svc.methods from mt ShapeBound.below.mp lt)]
      exact ⟨false, rfl, by simp [ReturnsOperation, List.drop_eq_nil_of_le (Nat.le_of_not_lt lt)]⟩

def operationsName : Str := pb%"google.longrunning.Operations"

def LongStep (s : Schema) (v : Vec Str) (m : Member) (o : Ans (Vec Str)) : Prop :=
  ∃ svc, s.services.val[m.1.val]? = some svc ∧
    Pick (ReturnsOperation svc.methods.val) (InsertName v operationsName) (Ok v) o

def Longrunning (s : Schema) (members : Slice Member) (v : Vec Str) (w : Vec Str) : Prop :=
  Goes (LongStep s) Ok v members.val (.Ok w)

private theorem long_scan (s : Schema) (members : Slice Member) (v : Vec Str)
    (valid : ∀ m ∈ members.val, m.1.val < s.services.val.length)
    (room : v.val.length + members.val.length + 1 < UScalarTy.Usize.size) :
    Gives (fun w o => o = .Ok w)
      (descriptor.register.add_longrunning_implemented_loop s members v operationsName ⟨0, by decide⟩)
      (Goes (LongStep s) Ok v members.val) := by
  refine indexed (body := fun z => descriptor.register.add_longrunning_implemented_loop.body
      s members operationsName z.1 z.2)
    (V := fun w o => o = .Ok w) (step := LongStep s) (stop := Ok) members Prod.mk
    (fun xs u => u.val.length + xs.length < UScalarTy.Usize.size)
    (fun i eq u _ => ?_) (fun i j m xs u lt idx next inv => ⟨?_, ?_⟩) v (by omega)
  · unfold descriptor.register.add_longrunning_implemented_loop.body
    simp only [ite_eq_right (show ¬ i < members.len from mt ShapeBound.below.mp (by omega))]
    exact ret (.done rfl)
  · have inRange := valid m (List.mem_of_getElem? idx)
    let svc := s.services.val[m.1.val]
    have here : s.services.val[m.1.val]? = some svc := List.getElem?_eq_getElem inRange
    have get : members.index_usize i = .ok m := by
      have h := List.getElem?_eq_getElem lt
      rw [Slice.index_usize_of_lt _ _ lt,Option.some.inj (h.symm.trans idx)]
    obtain ⟨b, run, q⟩ := operation_scan svc UScalarTy.Usize.size ⟨0, by decide⟩ (by simp)
    have check : descriptor.register.service_returns_operation svc = .ok b := run
    simp only [List.drop_zero] at q
    unfold descriptor.register.add_longrunning_implemented_loop.body
    simp only [ite_eq_left (show i < members.len from ShapeBound.below.mpr lt), get, bind_ok, index_known here,
      check, advance_known i j next]
    conv => arg 3; ext; simp only [LongStep, here, Option.some.injEq, exists_eq_left']
    cases b with
    | true =>
      simp only [List.length_cons] at inv
      obtain ⟨_,w,push,spec⟩ := insert_exact u operationsName (by omega)
      simp only [q.mp rfl, pick_true, ↓reduceIte, push, bind_ok]
      exact ⟨_, _, rfl, .on, spec⟩
    | false =>
      rw [pick_false (fun h => Bool.false_ne_true (q.mpr h))]
      exact ret .on
  · intro w step
    obtain ⟨_, _, h⟩ := step
    simp only [List.length_cons] at inv
    rcases h with ⟨_, add⟩ | ⟨_, same⟩
    · have := insert_size add; omega
    cases same; omega

set_option maxRecDepth 4096 in
theorem longrunning_gives (s : Schema) (members : Slice Member) (v : Vec Str)
    (valid : ∀ m ∈ members.val, m.1.val < s.services.val.length)
    (room : v.val.length + members.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.register.add_longrunning_implemented s members v)
      (Longrunning s members v) := by
  obtain ⟨w, _, call, rfl, q⟩ := long_scan s members v valid room
  unfold descriptor.register.add_longrunning_implemented
  refine known (d := operationsName) rfl ⟨w,w,call,rfl,?_⟩
  intro z
  simp [Longrunning, q]

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.implemented_gives
#print axioms AuthzProof.SchemaRules.implemented_length
#print axioms AuthzProof.SchemaRules.longrunning_gives
