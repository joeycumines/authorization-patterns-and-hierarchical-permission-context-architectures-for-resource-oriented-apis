module
public import AuthzProof.ExtensionFamily

/-! §4.2. An imported method spells exactly `qualified.Service/Rpc`.
`Rpc` has one component; its identifier grammar excludes a second slash.
The service file and method need not yet have been resolved. -/
@[expose] public section
open Aeneas.Bounded authz descriptor
namespace AuthzProof.CatalogInterpret
open Gives

def SplitWitness (method service rpc : Str) : Prop :=
  method.bytes.val = service.bytes.val ++ Slash :: rpc.bytes.val ∧
  Slash ∉ service.bytes.val ∧ Symbol.Identifier service true ∧ Symbol.Identifier rpc false

def SplitMeaning (method : Str) : Ans (Str × Str) → Prop
  | .Ok (service,rpc) => SplitWitness method service rpc
  | .Err e => e = .InvalidReference ∧ ¬ ∃ service rpc, SplitWitness method service rpc

private theorem unique_parts {a b c d : List Std.U8}
    (eq : a ++ Slash :: b = c ++ Slash :: d) (clean : Slash ∉ a) (other : Slash ∉ c) :
    a = c ∧ b = d := by
  have split := congrArg (List.splitOn Slash) eq
  rw [List.splitOn_append_cons_self_of_not_mem clean,
    List.splitOn_append_cons_self_of_not_mem other] at split
  cases (List.cons.inj split).1
  exact ⟨rfl,by simpa using eq⟩

private theorem determined {method a b} (x : SplitMeaning method a) (y : SplitMeaning method b) :
    a = b := by
  cases a <;> cases b
  · obtain ⟨eq,no,_,_⟩ := x
    obtain ⟨eq',no',_,_⟩ := y
    have pair := unique_parts (eq.symm.trans eq') no no'
    exact congrArg _ (Prod.ext (NameParse.str_ext pair.1) (NameParse.str_ext pair.2))
  · exact (y.2 ⟨_,_,x⟩).elim
  · exact (x.2 ⟨_,_,y⟩).elim
  · exact congrArg _ (x.1.trans y.1.symm)

theorem split_slash (t : Str) (valid : Utf8Valid t.bytes.val)
    (i : Std.Usize) {front back} (pos : i.val = front.length)
    (eq : t.bytes.val = front ++ Slash :: back) :
    ∃ service rest slash rpc, core.str.Str.split_at t i = .ok (service,rest) ∧
      core.str.Str.split_at rest ⟨1,by decide⟩ = .ok (slash,rpc) ∧
      service.bytes.val = front ∧ rpc.bytes.val = back := by
  have boundary : Utf8Boundary t.bytes.val i.val := by
    rw [valid.boundary_iff,pos,eq]
    simp [Slash]
  obtain ⟨service,rest,first,left,right⟩ :=
    (core.str.Str.split_spec t i valid).elim And.right (fun h => (h.1 boundary).elim)
  have tail : Utf8Valid rest.bytes.val := right.symm ▸ boundary.2.2
  rw [pos,eq,List.take_append_length] at left
  rw [pos,eq,List.drop_append_length] at right
  have next : Utf8Boundary rest.bytes.val 1 := by
    rw [right]
    have v : Utf8Valid (Slash :: back) := right ▸ tail
    have fields := NameParse.fields_utf8 (fields := [[],back]) (by simpa using v)
    exact ⟨by simp,.cons (.ascii (by decide)) .nil,fields back (by simp)⟩
  obtain ⟨slash,rpc,second,_,out⟩ :=
    (core.str.Str.split_spec rest ⟨1,by decide⟩ tail).elim And.right (fun h => (h.1 next).elim)
  exact ⟨service,rest,slash,rpc,first,second,left,by simpa [right] using out⟩

private theorem visit (method : Str) (valid : Utf8Valid method.bytes.val)
    (remaining front : List Std.U8) (i : Std.Usize)
    (eq : method.bytes.val = front ++ remaining)
    (clean : Slash ∉ front) (pos : i.val = front.length) :
    ∃ n r, n ≤ remaining.length + 1 ∧
      Runs (fun (it,j) => register.split_imported_method_loop.body method it j)
        (⟨remaining⟩,i) n (.ok r) ∧ SplitMeaning method r := by
  induction remaining generalizing front i with
  | nil =>
    refine ⟨1,.Err .InvalidReference,Nat.le_refl _,.done rfl,rfl,?_⟩
    rintro ⟨a,b,h,_⟩
    exact clean (by rw [List.append_nil] at eq; rw [← eq,h]; simp)
  | cons x xs ih =>
    by_cases sep : x = Slash
    · subst x
      obtain ⟨a,rest,slash,b,first,second,left,right⟩ := split_slash method valid i pos eq
      obtain ⟨u,ea,service⟩ := Symbol.identifier a true
      obtain ⟨v,eb,rpc⟩ := Symbol.identifier b false
      have shape : ∀ c d, SplitWitness method c d → c = a ∧ d = b := by
        rintro c d ⟨spell,no,_⟩
        have pair := unique_parts (spell.symm.trans eq) no clean
        exact ⟨NameParse.str_ext (pair.1.trans left.symm),NameParse.str_ext (pair.2.trans right.symm)⟩
      by_cases accept : u = true ∧ v = true
      · obtain ⟨rfl,rfl⟩ := accept
        refine ⟨1,.Ok (a,b),by simp,.done ?_,by rw [left,right,eq],left.symm ▸ clean,service.mp rfl,rpc.mp rfl⟩
        simp only [register.split_imported_method_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
          Slash,bind_ok,ite_true,first,second,ea,eb,alloc.string.String.from_str]
      · refine ⟨1,.Err .InvalidReference,by simp,.done ?_,rfl,?_⟩
        · cases u <;> cases v <;> first
          | exact (accept ⟨rfl,rfl⟩).elim
          | simp [register.split_imported_method_loop.body,Slash,first,second,ea,eb]
        · rintro ⟨c,d,witness⟩
          obtain ⟨rfl,rfl⟩ := shape c d witness
          exact accept ⟨service.mpr witness.2.2.1,rpc.mpr witness.2.2.2⟩
    have room : i.val + 1 < UScalarTy.Usize.size := by
      have := method.bytes.bound
      rw [eq,List.length_append,List.length_cons] at this; omega
    obtain ⟨n,r,le,run,spec⟩ := ih (front ++ [x]) ⟨i.val+1,room⟩
      (by simp [eq]) (by simp [clean,Ne.symm sep]) (by simp [pos])
    refine ⟨n+1,r,Nat.succ_le_succ le,.cont ?_ run,spec⟩
    simp only [register.split_imported_method_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
      bind_ok,UScalar.add_of_lt i (⟨1,by decide⟩ : Std.Usize) room]
    unfold Slash at sep
    rw [ite_eq_right sep]

theorem split_gives (t : Str) (valid : Utf8Valid t.bytes.val) :
    Gives Eq (register.split_imported_method t) (SplitMeaning t) := by
  obtain ⟨_,r,room,run,spec⟩ := visit t valid t.bytes.val [] ⟨0,by decide⟩ rfl (by simp) rfl
  exact of_total ⟨r,run.iterate_eq room,spec⟩ (fun _ _ => determined)

#print axioms split_gives
end AuthzProof.CatalogInterpret
