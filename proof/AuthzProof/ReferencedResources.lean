module
public import AuthzProof.ReferenceNames

/-! Imported resources retained by §4.2. Resolve each reference, except
the reserved service-root type, against the available declarations, which
have to agree on it. Only a new type needs a plural and a fresh domain. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives descriptor.register

private theorem already (rs : Vec Resource) (r : Resource) :
    ∃ b, referenced_resources_loop2_loop0 rs r ⟨0,by decide⟩ = .ok (r,b) ∧
      referenced_resources_loop2_loop1 rs r ⟨0,by decide⟩ = .ok (r,b) ∧
      (b = true ↔ ∃ x ∈ rs.val, x.resource_type = r.resource_type) := by
  let body := referenced_resources_loop2_loop0.body rs r
  have same : referenced_resources_loop2_loop1.body rs r = body := rfl
  simp only [referenced_resources_loop2_loop1,referenced_resources_loop2_loop0,same]
  suffices aux : ∀ (xs : List Resource) (i : Std.Usize) (fuel : Nat),
      i.val + xs.length = rs.val.length → rs.val.drop i.val = xs → xs.length < fuel →
      ∃ b, iterate body fuel i = .ok (r,b) ∧ (b = true ↔ ∃ x ∈ xs, x.resource_type = r.resource_type) by
    obtain ⟨b,run,iff⟩ := aux _ ⟨0,by decide⟩ _ (Nat.zero_add _) rfl rs.bound
    exact ⟨b,run,run,iff⟩
  intro xs
  induction xs with
  | nil =>
    intro i fuel len _ budget
    have stop : ¬ i < alloc.vec.Vec.len rs := mt ShapeBound.below.mp (by simp at len;omega)
    cases fuel with
    | zero => omega
    | succ n => exact ⟨false,iterate_done (by simp [body,referenced_resources_loop2_loop0.body,stop]),by simp⟩
  | cons x xs ih =>
    intro i fuel len drop budget
    rw [List.length_cons] at len budget
    have lt : i.val < rs.val.length := by omega
    have more : i < alloc.vec.Vec.len rs := ShapeBound.below.mpr lt
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at drop
    have here : rs.val[i.val]? = some x := by rw [List.getElem?_eq_getElem lt,drop.1]
    cases fuel with
    | zero => omega
    | succ n =>
      by_cases hit : x.resource_type = r.resource_type
      · exact ⟨true,iterate_done (by simp [body,referenced_resources_loop2_loop0.body,
          more,index_known here,Lookup.equal,hit]),by simp [hit]⟩
      let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt rs.bound⟩
      obtain ⟨b,run,iff⟩ := ih j n (by dsimp [j];omega) drop.2 (by omega)
      have step : body i = .ok (.cont j) := by
        simp [body,referenced_resources_loop2_loop0.body,more,index_known here,Lookup.equal,
          hit,advance_known i j rfl]
      exact ⟨b,(iterate_step step).trans run,by simpa [hit] using iff⟩

private theorem local_copy (rs : Slice Resource) :
    referenced_resources_loop1 rs (alloc.vec.Vec.new _) ⟨0,by decide⟩ = .ok rs := by
  let body := fun p : Vec Resource × Std.Usize => referenced_resources_loop1.body rs p.1 p.2
  suffices aux : ∀ (xs : List Resource) (i : Std.Usize) (out : Vec Resource) (fuel : Nat),
      i.val = out.val.length → out.val ++ xs = rs.val → xs.length < fuel →
      iterate body fuel (out,i) = .ok rs from
    aux rs.val _ _ _ rfl rfl rs.bound
  intro xs
  induction xs with
  | nil =>
    intro i out fuel len all cap
    simp only [List.append_nil] at all
    have stop : ¬ i < Slice.len rs := mt ShapeBound.below.mp (by rw [len,all];omega)
    cases fuel with
    | zero => omega
    | succ n => exact iterate_done (by simp [body,referenced_resources_loop1.body,stop,Slice.val_inj all])
  | cons x xs ih =>
    intro i out fuel len all cap
    have size := congrArg List.length all
    rw [List.length_append,List.length_cons] at size
    have lt : i.val < rs.val.length := by omega
    have more : i < Slice.len rs := ShapeBound.below.mpr lt
    have here : rs.val[i.val]? = some x := by rw [← all,len];simp
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt rs.bound⟩
    let next : Vec Resource := ⟨out.val ++ [x],by have := rs.bound; simp;omega⟩
    have push : alloc.vec.Vec.push out x = .ok next := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    have step : body (out,i) = .ok (.cont (next,j)) := by
      simp [body,referenced_resources_loop1.body,more,slice_at here,CatalogReady.resource_same,
        push,advance_known i j rfl]
    cases fuel with
    | zero => omega
    | succ n =>
      rw [iterate_step step]
      exact ih j next n (by simp [j,next,len]) (by simpa [next] using all) (by simpa using cap)

def Reference (available : KnownTypes) (reserved : Option Str) (v : Vec Resource) (id : Str) :
    Ans (Vec Resource) → Prop :=
  Pick (reserved = some id) (Ok v) fun o =>
  ∃ found, Scan.Lookup (fun r => r.resource_type = id) available.resources.val found ∧
    (match found with
      | none => Refuse .InvalidReference
      | some r =>
        Pick (id ∈ available.disputed.val) (Refuse .ConflictingResource) <|
        Pick (∃ x ∈ v.val, x.resource_type = r.resource_type) (Ok v) <|
        Pick (r.plural.bytes.val = []) (Refuse .ConflictingPlural) <|
        InsertResource v r) o

/-- A reference adds nothing, or the first definition of its type. -/
theorem Reference.ok {available reserved v id w} (h : Reference available reserved v id (.Ok w)) :
    v = w ∨ ∃ r, Scan.First (fun r => r.resource_type = id) available.resources.val r ∧
      (∀ x ∈ v.val, x.resource_type ≠ r.resource_type) ∧ InsertResource v r (.Ok w) := by
  rcases h with ⟨_,same⟩ | ⟨_,_ | r,look,h⟩
  · cases same;exact .inl rfl
  · cases h
  rcases h with ⟨_,bad⟩ | ⟨_,⟨_,same⟩ | ⟨new,⟨_,bad⟩ | ⟨_,h⟩⟩⟩
  · cases bad
  · cases same;exact .inl rfl
  · cases bad
  exact .inr ⟨r,look,fun x mx same => new ⟨x,mx,same⟩,h⟩

private theorem growth {available reserved v x w} (h : Reference available reserved v x (.Ok w)) :
    w.val.length ≤ v.val.length+1 := by
  rcases h.ok with rfl | ⟨_,_,_,h⟩
  · omega
  · rw [insert_length h];omega

private theorem referenced (available : KnownTypes) (names : Vec Str) (reserved : Option Str)
    (own : Vec Resource) (room : own.val.length + names.val.length < UScalarTy.Usize.size) :
    Gives Eq (referenced_resources_loop2 available names reserved own ⟨0,by decide⟩)
      (Goes (Reference available reserved) Ok own names.val) := by
  refine indexed (body := fun x : Option Str × Vec Resource × Std.Usize =>
      referenced_resources_loop2.body available names x.1 x.2.1 x.2.2)
    (V := Eq) (step := Reference available reserved) (stop := Ok) names
    (fun v i => (reserved,v,i)) (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size)
    (fun i eq v _ => ?_) (fun i j id xs v lt here next cap => ⟨?_,?_⟩) own room
  · have stop : ¬ i < alloc.vec.Vec.len names := mt ShapeBound.below.mp (by omega)
    simp only [referenced_resources_loop2.body,stop,ite_false]
    exact ret (.done rfl)
  · obtain ⟨found,run,spec⟩ := find_type available.resources id
    have unique (w) : Scan.Lookup (fun r => r.resource_type = id) available.resources.val w ↔ w = found :=
      ⟨fun h => h.unique spec,fun e => e.symm ▸ spec⟩
    simp only [referenced_resources_loop2.body,ite_eq_left (show i < alloc.vec.Vec.len names from ShapeBound.below.mpr lt),
      index_known here,bind_ok,Lookup.equal,run,advance_known i j next,alloc.vec.Vec.deref_eq]
    unfold Reference
    cases reserved
    case' none => rw [pick_false (by simp)]
    case' some name =>
      refine pick_iff (by simp [eq_comm] : decide (id = name) = true ↔ some name = some id)
        (fun _ => ret .on) (fun _ => ?_)
    all_goals
      conv => arg 3; ext; simp only [unique,exists_eq_left]
      cases found with
      | none => exact ret (.err rfl)
      | some r =>
        refine known (containsString _ _) (pick_known (fun _ => ret (.err rfl)) fun _ => ?_)
        obtain ⟨b,left,right,seen⟩ := already v r
        first | refine known left ?_ | refine known right ?_
        refine pick_iff seen (fun _ => ret .on) (fun _ => ?_)
        refine known (textIsEmpty _) (pick_known (fun _ => ret (.err rfl)) (fun _ => ?_))
        have full : alloc.vec.Vec.len v = descriptor.register.MAX_RESOURCES ↔ v.val.length = 2048 := by
          unfold descriptor.register.MAX_RESOURCES; exact (usize_is _ _ _).trans (by simp)
        refine pick_iff full (fun _ => ret (.err rfl)) (fun _ => ?_)
        refine tries (distinct_gives _ _) (fun _ _ => known (CatalogReady.resource_same r) ?_) (by passes)
        rw [List.length_cons] at cap
        exact push_gives (by omega) fun _ _ => ret .on
  · intro w step
    have := growth step
    rw [List.length_cons] at cap;omega

def ReservedType : Option Str → Option Str → Prop
  | none, out => out = none
  | some name, out => ∃ t, RpcPath name pb%"service" t ∧ out = some t

def Referenced (own : Vec Resource) (available : KnownTypes) (ms : MethodList) (api : Option Str)
    (o : Ans (Vec Resource)) : Prop :=
  Then (ReferenceNames ms) (fun names o =>
    ∃ reserved, ReservedType api reserved ∧ Goes (Reference available reserved) Ok own names.val o) o

theorem references_give (own : Vec Resource) (available : KnownTypes) (ms : MethodList) (api : Option Str)
    (short : ∀ t, api = some t → t.bytes.val.length + 8 < UScalarTy.Usize.size)
    (room : own.val.length + (ms.val.map ReferenceCost).sum < UScalarTy.Usize.size) :
    Gives Eq (referenced_resources own available ms api) (Referenced own available ms api) := by
  obtain ⟨names,read,bound,unique⟩ := reference_names ms (by omega)
  unfold referenced_resources Referenced
  rw [read,bind_ok,then_of_unique unique]
  have use (reserved) := referenced available names reserved own (by omega)
  cases api with
  | none =>
    conv => arg 3; ext; simp only [ReservedType,exists_eq_left]
    exact known rfl (known (local_copy own) (use none))
  | some t =>
    obtain ⟨id,run,path⟩ := member_path t pb%"service" (by
      have := short t rfl; change _ + 7 < _;omega)
    have same (w) : RpcPath t pb%"service" w ↔ w = id :=
      ⟨fun h => NameParse.str_ext (h.trans path.symm),fun e => e.symm ▸ path⟩
    conv => arg 3; ext; simp only [ReservedType,same,exists_eq_left]
    exact known rfl (known run (known rfl (known (local_copy own) (use (some id)))))

#print axioms references_give
end AuthzProof.SchemaRules
