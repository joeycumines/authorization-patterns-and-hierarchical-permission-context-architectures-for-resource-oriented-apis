module
public import AuthzProof.CombineReads
public import AuthzProof.GuardReads

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

def IncludeService (v : Vec Text) (name : Text) : Ans (Vec Text) → Prop :=
  Pick (name ∈ v.val) (Ok v) (Adds v name Ok)

private theorem include_length {v x w} (h : IncludeService v x (.Ok w)) :
    w.val.length ≤ v.val.length + 1 := by
  rcases h with ⟨_, same⟩ | ⟨_, z, eq, same⟩
  · cases same; omega
  cases same
  simp [eq]

private theorem include_exact (v : Vec Text) (x : Text)
    (room : v.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b w, descriptor.register.push_unique_text v x = .ok (b,w) ∧
      ∀ o, IncludeService v x o ↔ o = .Ok w := by
  obtain ⟨b,w,run,spec⟩ := CatalogRegisterMethodExact.push_unique_text_success_of_room v x room
  refine ⟨b,w,run,?_⟩
  unfold IncludeService
  rcases spec with ⟨mem, _, rfl⟩ | ⟨fresh, _, eq⟩
  · rw [pick_true mem]; intro; rfl
  rw [pick_false fresh]
  intro o
  refine ⟨?_, fun h => ⟨w,eq,h⟩⟩
  rintro ⟨z, ez, h⟩
  rw [show w = z from Slice.val_inj (eq.trans ez.symm)]
  exact h

def ImplementEntry (v : Vec Text) (e : ImportedEntry) : Ans (Vec Text) → Prop :=
  Then (CatalogInterpret.SplitMeaning e.method) fun p => IncludeService v p.1

def Implemented (entries : Slice ImportedEntry) :=
  Goes ImplementEntry Ok (alloc.vec.Vec.new _) entries.val

private theorem implement_length {v e w} (h : ImplementEntry v e (.Ok w)) :
    w.val.length ≤ v.val.length + 1 := by
  obtain ⟨_, _, st⟩ := Then.ok h
  exact include_length st

theorem implemented_length {entries w} (h : Implemented entries (.Ok w)) :
    w.val.length ≤ entries.val.length := by
  suffices aux : ∀ (xs : List ImportedEntry) (v : Vec Text),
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
    (room : entries.val.length + 1 < UScalarTy.Usize.size) :
    Gives Settled (descriptor.register.add_implemented_entries entries (alloc.vec.Vec.new _))
      (Implemented entries) := by
  refine indexed (body := fun z => descriptor.register.add_implemented_entries_loop.body entries z.1 z.2)
    (V := Settled) (step := ImplementEntry) (stop := Ok) entries Prod.mk
    (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size)
    (fun i eq v _ => ?_) (fun i j e xs v lt idx next inv => ⟨?_, ?_⟩)
    (alloc.vec.Vec.new _) (by simp; omega)
  · unfold descriptor.register.add_implemented_entries_loop.body
    simp only [ite_eq_right (show ¬ i < entries.len from Nat.not_lt_of_ge (Nat.le_of_eq eq.symm))]
    exact ret (.done .ok)
  · unfold descriptor.register.add_implemented_entries_loop.body ImplementEntry
    have get : entries.index_usize i = .ok e := index_known idx
    simp only [ite_eq_left (show i < entries.len from lt), get, bind_ok]
    refine tries (split_gives e.method) ?_ (fun _ => ⟨_, rfl, .err .err⟩)
    rintro ⟨x,y⟩ _
    simp only [List.length_cons] at inv
    obtain ⟨b,w,run,q⟩ := include_exact v x (by omega)
    dsimp only
    rw [run, advance_known i j next]
    exact ⟨_, _, rfl, .on, q⟩
  · intro w st
    have := implement_length st
    simp only [List.length_cons] at inv
    omega

def ReturnsOperation (xs : List descriptor.schema.Rpc) : Prop :=
  ∃ rpc ∈ xs, rpc.output.val = ascii "google.longrunning.Operation"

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
      simp only [ite_eq_left (show i < alloc.vec.Vec.len svc.methods from lt), get,
        bind_ok, lift, Array.make, Array.to_slice]
      rw [textIs]
      have split : ReturnsOperation (svc.methods.val.drop i.val) ↔
          rpc.output.val = ascii "google.longrunning.Operation" ∨
          ReturnsOperation (svc.methods.val.drop j.val) := by
        rw [List.drop_eq_getElem_cons lt]
        simp only [ReturnsOperation, List.mem_cons, or_and_right, exists_or, exists_eq_left]; rfl
      by_cases hit : rpc.output.val = ascii "google.longrunning.Operation"
      · refine ⟨true, ?_, by rw [split]; simp [hit]⟩
        simp only [hit, bind_ok]
        rfl
      · obtain ⟨b, run, q⟩ := ih j (by dsimp [j]; omega)
        refine ⟨b, ?_, by rw [split, or_iff_right hit]; exact q⟩
        rw [advance_known i j rfl]
        simp only [bind_ok]
        rw [ite_eq_right (by intro h; exact hit (of_decide_eq_true h))]
        exact run
    · rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len svc.methods from lt)]
      exact ⟨false, rfl, by simp [ReturnsOperation, List.drop_eq_nil_of_le (Nat.le_of_not_lt lt)]⟩

def operationsName : Text := ⟨ascii "google.longrunning.Operations", by decide⟩

def LongStep (s : Schema) (v : Vec Text) (m : Member) (o : Ans (Vec Text)) : Prop :=
  ∃ svc, s.services.val[m.1.val]? = some svc ∧
    Pick (ReturnsOperation svc.methods.val) (IncludeService v operationsName) (Ok v) o

def Longrunning (s : Schema) (members : Slice Member) (v : Vec Text) (w : Vec Text) : Prop :=
  Pick (CatalogInterpret.FirstMatch (fun svc : descriptor.schema.Service =>
      svc.name = operationsName) s.services.val none)
    (· = v) (fun z => Goes (LongStep s) Ok v members.val (.Ok z)) w

private theorem long_scan (s : Schema) (members : Slice Member) (v : Vec Text)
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
    simp only [ite_eq_right (show ¬ i < members.len from Nat.not_lt_of_ge (Nat.le_of_eq eq.symm))]
    exact ret (.done rfl)
  · have inRange := valid m (List.mem_of_getElem? idx)
    let svc := s.services.val[m.1.val]
    have here : s.services.val[m.1.val]? = some svc := List.getElem?_eq_getElem inRange
    have get : members.index_usize i = .ok m := index_known idx
    obtain ⟨b, run, q⟩ := operation_scan svc UScalarTy.Usize.size ⟨0, by decide⟩ (by simp)
    have check : descriptor.register.service_returns_operation svc = .ok b := run
    simp only [List.drop_zero] at q
    unfold descriptor.register.add_longrunning_implemented_loop.body
    simp only [ite_eq_left (show i < members.len from lt), get, bind_ok, index_known here,
      check, advance_known i j next]
    conv => arg 3; ext; simp only [LongStep, here, Option.some.injEq, exists_eq_left']
    cases b with
    | true =>
      simp only [List.length_cons] at inv
      obtain ⟨_,w,push,spec⟩ := include_exact u operationsName (by omega)
      simp only [q.mp rfl, pick_true, ↓reduceIte, push, bind_ok]
      exact ⟨_, _, rfl, .on, spec⟩
    | false =>
      rw [pick_false (fun h => Bool.false_ne_true (q.mpr h))]
      exact ret .on
  · intro w step
    obtain ⟨_, _, h⟩ := step
    simp only [List.length_cons] at inv
    rcases h with ⟨_, add⟩ | ⟨_, same⟩
    · have := include_length add; omega
    cases same; omega

theorem longrunning_gives (s : Schema) (members : Slice Member) (v : Vec Text)
    (valid : ∀ m ∈ members.val, m.1.val < s.services.val.length)
    (room : v.val.length + members.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.register.add_longrunning_implemented s members v)
      (Longrunning s members v) := by
  obtain ⟨svc, run, spec⟩ := CatalogInterpret.schema_service_exact s operationsName
  unfold descriptor.register.add_longrunning_implemented
  refine known (d := operationsName) rfl (known run ?_)
  unfold Longrunning
  cases svc with
  | none =>
    simp only [spec, true_and, not_true_eq_false, false_and, or_false, Pick]
    exact ret rfl
  | some service =>
    have absent : ¬ CatalogInterpret.FirstMatch (fun svc : descriptor.schema.Service =>
        svc.name = operationsName) s.services.val none :=
      fun h => firstMatch_none_not_some h spec
    obtain ⟨w, _, call, rfl, q⟩ := long_scan s members v valid room
    refine ⟨w,w,call,rfl,?_⟩
    intro z
    simp [Pick, absent, q]

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.implemented_gives
#print axioms AuthzProof.SchemaRules.implemented_length
#print axioms AuthzProof.SchemaRules.longrunning_gives
