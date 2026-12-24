module
public import AuthzProof.WriterShape
public import AuthzProof.MethodRoster
public import AuthzProof.GuardBounds

/-! Every retained resource came from a parsed option, even when it was
    contributed by a sibling service or a file elsewhere in the import
    closure. No size or shape premise is needed from the caller. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def FromPackage (s : Schema) (m : Member) : Prop :=
  m.2.2.2.val = [] ∨ LocalResources s m.2.2.1 (.Ok m.2.2.2)

private theorem sibling_source {p target v i w} (h : Sibling p target v i (.Ok w)) :
    w = v ∨ ∃ m, w.val = v.val ++ [m] ∧ m.1 = i ∧ FromPackage p.schema m := by
  obtain ⟨svc,here,file,_,h⟩ := h
  obtain ⟨opts,_,h⟩ := Then.ok h
  have add : ∀ pkg resources rs api, let m : Member := (i,opts,pkg,resources)
      Candidate target v m rs api (.Ok w) → FromPackage p.schema m →
        w = v ∨ ∃ m, w.val = v.val ++ [m] ∧ m.1 = i ∧ FromPackage p.schema m := by
    intro pkg resources rs api m step source
    obtain ⟨_,_,step⟩ := Then.ok step
    rcases step with ⟨_,_,eq,same⟩ | ⟨_,same⟩
    · cases same;exact .inr ⟨m,eq,rfl,source⟩
    · cases same;exact .inl rfl
  rcases h with ⟨_,⟨_,first⟩ | ⟨_,⟨_,empty⟩ | ⟨_,⟨_,named⟩ | ⟨_,same⟩⟩⟩⟩ | ⟨_,same⟩
  · exact add _ _ _ _ first (.inl rfl)
  · obtain ⟨_,localDecl,empty⟩ := Then.ok empty
    rcases empty with ⟨_,same⟩ | ⟨_,addMember⟩
    · cases same;exact .inl rfl
    exact add _ _ _ _ addMember (.inr localDecl)
  · obtain ⟨_,localDecl,named⟩ := Then.ok named
    exact add _ _ _ _ named (.inr localDecl)
  · cases same;exact .inl rfl
  · cases same;exact .inl rfl

def RosterSources (p : Selection) (v : Vec Member) : Prop :=
  (v.val.map (·.1)).Nodup ∧ ∀ m ∈ v.val, FromPackage p.schema m

theorem member_sources {p v} (initial : LocalResources p.schema p.package (.Ok p.resources))
    (h : Members p (.Ok v)) : RosterSources p v := by
  obtain ⟨first,eq,rest⟩ := h
  have start : RosterSources p first := by
    rw [RosterSources,eq]
    refine ⟨by simp,?_⟩
    intro m mem; simp at mem; subst m; exact .inr initial
  cases target : p.logical with
  | none => rw [target] at rest;cases rest;exact start
  | some t =>
    rw [target] at rest
    suffices aux : ∀ n w, MembersFrom p t n w (.Ok v) → RosterSources p w →
        (∀ m ∈ w.val, m.1 = p.index ∨ m.1.val < n) → RosterSources p v from
      aux 0 first rest start (by simp [eq])
    intro n w walk
    generalize out : (core.result.Result.Ok v : Ans (Vec Member)) = result at walk
    induction walk with
    | last => cases out;exact fun h _ => h
    | err => cases out
    | @next i a b _ lt step _ ih =>
      intro prior earlier
      have keep : ∀ m ∈ a.val, m.1 = p.index ∨ m.1.val < i.val+1 := by
        intro m mem;exact (earlier m mem).imp_right Nat.lt_succ_of_lt
      rcases step with ⟨_,same⟩ | ⟨other,added⟩
      · cases same; exact ih out prior keep
      rcases sibling_source added with rfl | ⟨m,append,pos,source⟩
      · exact ih out prior keep
      have fresh : i ∉ a.val.map (·.1) := by
        intro mem
        obtain ⟨x,hx,ex⟩ := List.mem_map.mp mem
        rcases earlier x hx with selected | before
        · exact other (ex.symm.trans selected)
        rw [ex] at before;omega
      refine ih out ⟨?_,?_⟩ ?_
      · rw [append,List.map_append,List.map_singleton,pos]
        exact List.nodup_append.mpr ⟨prior.1,by simp,by
          intro x hx y hy e; cases List.mem_singleton.mp hy;exact fresh (e ▸ hx)⟩
      · rw [append]
        intro x hx; rcases List.mem_append.mp hx with old | last
        · exact prior.2 x old
        · cases List.mem_singleton.mp last;exact source
      · rw [append]
        intro x hx; rcases List.mem_append.mp hx with old | last
        · exact keep x old
        · cases List.mem_singleton.mp last;exact .inr (by rw [pos];omega)

def SizedList (v : Vec Resource) := ∀ r ∈ v.val, SizedResource r

private theorem added_size {v r w} (prior : SizedList v) (size : SizedResource r)
    (step : Adds v r Ok (.Ok w)) : SizedList w := by
  obtain ⟨_,append,same⟩ := step
  cases same
  intro x mem
  rw [append] at mem
  rcases List.mem_append.mp mem with old | last
  · exact prior x old
  cases List.mem_singleton.mp last;exact size

theorem combined_sizes {p ms own} (sources : RosterSources p ms)
    (combined : Combined ms (.Ok own)) : SizedList own := by
  have inv := Goes.through combined (fun st => SizedList st.1) (by simp [SizedList])
    (fun m hm v w prior step => ?_)
  · obtain ⟨_,good,same⟩ := inv; cases same;exact good
  rcases step with ⟨_,same⟩ | ⟨_,_,_,h⟩
  · cases same;exact prior
  obtain ⟨_,insert,same⟩ := Then.ok h
  cases same
  have sized : SizedList m.2.2.2 := by
    rcases sources.2 m hm with empty | decl
    · simp [SizedList,empty]
    · exact local_sizes decl
  have keep := Goes.through insert SizedList prior (fun x mem _ _ good turn => ?_)
  · obtain ⟨_,good,eq⟩ := keep; cases eq;exact good
  obtain ⟨_,_,add⟩ := Then.ok turn
  exact added_size good (sized _ mem) add

private theorem offer_size {message v r w} (prior : SizedList v)
    (fit : Fit r) (offer : Offer message v r (.Ok w)) : SizedList w := by
  obtain ⟨answer,read,offer⟩ := offer
  cases answer with
  | Err _ => cases offer;exact prior
  | Ok resource =>
    rcases offer with ⟨_,same⟩ | ⟨_,added⟩
    · cases same;exact prior
    exact added_size prior (resource_sized fit read) added

theorem available_sizes {s own available} (linked : Ready s) (sizes : SizedList own)
    (read : AvailableResources s own (.Ok available)) : SizedList available := by
  obtain ⟨_,messages,files⟩ := Then.ok read
  have initial := Goes.through messages SizedList sizes (fun _ _ _ _ prior step => ?_)
  · obtain ⟨_,ok,same⟩ := initial
    cases same
    have final := Goes.through files SizedList ok (fun file hf _ _ prior step => ?_)
    · obtain ⟨_,done,last⟩ := final;cases last;exact done
    obtain ⟨_,defs,offers⟩ := Then.ok step
    obtain ⟨_,done,last⟩ := Goes.through offers SizedList prior
      (fun _ mem _ _ prev one => offer_size prev (definitions_fit (linked.sound file hf) defs _ mem) one)
    cases last; exact done
  obtain ⟨_,_,step⟩ := step
  obtain ⟨option,ann,step⟩ := Then.ok step
  cases option with
  | none => cases step;exact prior
  | some _ => exact offer_size prior (annotation_fit ann) step

theorem all_shapes {bytes tags raw} (decl : Declares bytes tags (.Ok raw)) (package : Str)
    (lite : Bool) (a : descriptor.extensions.Annotators) {p ms own available}
    (schema : p.schema = {raw with extension_package := package,core_client := lite,annotators := a})
    (selected : LocalResources p.schema p.package (.Ok p.resources))
    (ready : ReadyForMethods p ms own available) :
    ∀ r ∈ available.val, Gives Eq (descriptor.field_guards.shape p.schema r) (WriterShape p.schema r) := by
  have combined := combined_sizes (member_sources selected ready.members) ready.combined
  have sizes := available_sizes ready.linked combined ready.references
  intro r hr
  refine shape_gives ⟨ready.linked,ready.fits,(sizes r hr).2.2.1,?_⟩
  rw [schema]
  exact (declared_guard_bounds decl).2

#print axioms member_sources
#print axioms all_shapes
end AuthzProof.SchemaRules
