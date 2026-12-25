module
public import AuthzProof.Collision
public import AuthzProof.FlowState
public import AuthzProof.PlanAddress

/-! §3.4, AIP-133. A caller can choose the ID of a resource it creates. The ID
    becomes one segment of a name, so it must be a valid segment, and the
    declared patterns must have a name for it under the parent that keeps to
    the length limit. Nothing is checked where there is no single parent: the
    target is a wildcard or is refused for its own reason.

    A request for an impossible name is malformed. In a batch that is a defect
    of the item, which a partial batch reports as that item's status. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.Binder
open Gives Grants SchemaRules

/-- The pattern names a child of this parent with this ID, within the limit. -/
def ChildFits (p : domain.Pattern) (parent : name.Name) (id : Str) : Prop :=
  p.atoms.val.length = parent.segments.val.length + 2 ∧ Hierarchy.Reaches p parent ∧
    ∃ collection, p.atoms.val[parent.segments.val.length]? = some (.Literal collection) ∧
      (spelling (parent.segments.val ++ [collection,id])).length ≤ 65536

theorem child_length (xs : List Str) (collection id : Str) :
    (spelling (xs ++ [collection,id])).length =
      (spelling xs).length + collection.bytes.val.length + id.bytes.val.length + 1 +
        (if xs = [] then 0 else 1) := by
  rw [show xs ++ [collection,id] = (xs ++ [collection]) ++ [id] by simp,spelling_snoc,spelling_snoc]
  by_cases h : xs = [] <;> simp [h] <;> omega

theorem canonical_length {n : name.Name} (h : Canonical n) :
    n.path.bytes.val.length ≤ 65536 ∧ n.path.bytes.val = spelling n.segments.val := by
  refine ⟨?_,represented h⟩
  rcases h with ⟨_,empty⟩ | ⟨_,size,_,_,_,_,same,_⟩
  · rw [empty];exact Nat.zero_le _
  · rw [same];exact size

theorem child_fits (p : domain.Pattern) (parent : name.Name) (id : Str) (canonical : Canonical parent) :
    Tests (request.child_fits p parent id) (ChildFits p parent id) := by
  obtain ⟨size,path⟩ := canonical_length canonical
  obtain ⟨r,reach,isReach⟩ := Hierarchy.pattern_reaches p parent
  let depth := Slice.len parent.segments
  have depthVal : depth.val = parent.segments.val.length := Slice.len_val _
  by_cases shallow : parent.segments.val.length ≤ 256
  case neg =>
    -- No name is this deep, so no pattern reaches it.
    rcases canonical with ⟨root,_⟩ | ⟨_,_,_,_,few,_⟩
    · exact (shallow (by simp [root])).elim
    · exact (shallow few).elim
  have two : ∃ d : Std.Usize, depth + (⟨2,by decide⟩ : Std.Usize) = Result.ok d ∧ d.val = parent.segments.val.length + 2 :=
    ⟨⟨depth.val+2,by have : (258 : Nat) < UScalarTy.Usize.size := by decide
                     omega⟩,UScalar.add_eq_ok_iff.mpr rfl,by simp [depthVal]⟩
  obtain ⟨d,add2,dVal⟩ := two
  have count : (alloc.vec.Vec.len p.atoms != d) = true ↔
      p.atoms.val.length ≠ parent.segments.val.length + 2 := by
    rw [bne_iff_ne,ne_eq,← dVal,← alloc.vec.Vec.len_val]
    exact not_congr ⟨fun e => congrArg _ e,fun e => UScalar.val_inj e⟩
  unfold request.child_fits ChildFits
  rw [nameSegments,bind_ok]
  dsimp only
  rw [show Slice.len parent.segments + (⟨2,by decide⟩ : Std.Usize) = Result.ok d from add2,bind_ok]
  by_cases len : p.atoms.val.length = parent.segments.val.length + 2
  case neg =>
    rw [ite_eq_left (count.mpr len)]
    exact ⟨false,rfl,by simp [len]⟩
  rw [ite_eq_right (mt count.mp (fun ne => ne len)),reach,bind_ok]
  cases r
  · exact ⟨false,rfl,by simp [← isReach]⟩
  have reaches := isReach.mp rfl
  have lt : depth.val < p.atoms.val.length := by omega
  have atom : p.atoms.val[parent.segments.val.length]? = some p.atoms.val[depth.val] := by
    rw [← depthVal];exact List.getElem?_eq_getElem lt
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom) p.atoms depth =
      .ok p.atoms.val[depth.val] := by
    rw [alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq];exact Slice.index_usize_of_lt _ _ lt
  have big : (200000 : Nat) < UScalarTy.Usize.size := by decide
  have idLen : id.bytes.len.val = id.bytes.val.length := Slice.len_val _
  simp only [core.str.Str.len,bind_ok,ite_true]
  by_cases long : id.bytes.val.length > 65536
  · rw [ite_eq_left (show id.bytes.len > (⟨65536,by decide⟩ : Std.Usize) by change 65536 < _; omega)]
    refine ⟨false,rfl,⟨nofun,fun ⟨_,_,c,_,fits⟩ => ?_⟩⟩
    rw [child_length] at fits;omega
  rw [ite_eq_right (show ¬ id.bytes.len > (⟨65536,by decide⟩ : Std.Usize) by change ¬ 65536 < _; omega),read,bind_ok]
  cases at_ : p.atoms.val[depth.val] with
  | Id v => exact ⟨false,rfl,by simp [atom,at_]⟩
  | Literal c =>
    have cLen : c.bytes.len.val = c.bytes.val.length := Slice.len_val _
    have only : (∃ d, p.atoms.val[parent.segments.val.length]? = some (.Literal d) ∧
        (spelling (parent.segments.val ++ [d,id])).length ≤ 65536) ↔
        (spelling (parent.segments.val ++ [c,id])).length ≤ 65536 := by
      simp only [atom,at_,Option.some.injEq,domain.Atom.Literal.injEq,exists_eq_left']
    simp only [len,reaches,true_and,only]
    rw [child_length,← path]
    simp only [alloc.string.String.len,core.str.Str.len,bind_ok]
    by_cases wide : c.bytes.val.length > 65536
    · rw [ite_eq_left (show c.bytes.len > (⟨65536,by decide⟩ : Std.Usize) by change 65536 < _; omega)]
      exact ⟨false,rfl,by simp;omega⟩
    rw [ite_eq_right (show ¬ c.bytes.len > (⟨65536,by decide⟩ : Std.Usize) by change ¬ 65536 < _; omega)]
    have pLen : parent.path.bytes.len.val = parent.path.bytes.val.length := Slice.len_val _
    simp only [name.Name.as_str,alloc.string.String.deref,alloc.string.String.as_str,bind_ok]
    rw [UScalar.add_of_lt _ _ (show parent.path.bytes.len.val + c.bytes.len.val < _ by omega),bind_ok,
      UScalar.add_of_lt _ _ (by dsimp only;omega),bind_ok,
      UScalar.add_of_lt _ _ (by dsimp only;omega),bind_ok]
    have under : depth > (⟨0,by decide⟩ : Std.Usize) ↔ parent.segments.val ≠ [] := by
      change 0 < depth.val ↔ _
      rw [depthVal];exact List.length_pos_iff
    by_cases top : parent.segments.val = []
    · rw [ite_eq_right (mt under.mp (fun ne => ne top))]
      refine ⟨_,rfl,?_⟩
      rw [decide_eq_true_iff,ite_eq_left top]
      change _ + _ + _ + 1 ≤ 65536 ↔ _
      omega
    · rw [ite_eq_left (under.mpr top),UScalar.add_of_lt _ _ (by dsimp only;omega),bind_ok]
      refine ⟨_,rfl,?_⟩
      rw [decide_eq_true_iff,ite_eq_right top]
      change _ + _ + _ + 1 + 1 ≤ 65536 ↔ _
      omega

theorem names_child (ps : Slice domain.Pattern) (parent : name.Name) (id : Str) (canonical : Canonical parent) :
    Tests (request.names_child ps parent id) (∃ p ∈ ps.val, ChildFits p parent id) := by
  refine Scan.any (request.names_child_loop.body parent id) (fun p => ChildFits p parent id) rfl
    (fun p _ => ?_) ps.val
  obtain ⟨b,run,iff⟩ := child_fits p parent id canonical
  cases b <;> simp_all [request.names_child_loop.body]

/-- A resource created under this target can have this ID. -/
def Possible (c : descriptor.Catalog) (ty : Str) (target : Option request.Address) (id : Str) : Prop :=
  id.bytes.val = [] ∨ Segment id.bytes.val ∧
    ∀ parent, target = some (.Concrete parent) →
      ∀ ps, Enforcement.Resources ty c.resources.val (some ps) → ∃ p ∈ ps.val, ChildFits p parent id

def RealTarget (target : Option request.Address) : Prop :=
  ∀ n, target = some (.Concrete n) → Canonical n

private theorem declared_child (ty : Str) (parent : name.Name) (id : Str) (canonical : Canonical parent)
    (rs : List descriptor.Resource) :
    Tests (request.can_create_loop ⟨rs⟩ ty parent id)
      (∀ ps, Enforcement.Resources ty rs (some ps) → ∃ p ∈ ps.val, ChildFits p parent id) := by
  induction rs with
  | nil =>
    change Tests (iterate (request.can_create_loop.body ty parent id) (0+1) ⟨[]⟩) _
    refine ⟨true,iterate_done rfl,?_⟩
    simp only [true_iff]
    rintro ps ⟨_ | g,seen,eq⟩
    · cases eq
    · exact absurd (Scan.First.mem (P := fun x : descriptor.Resource => x.resource_type = ty) seen) (by simp)
  | cons r rs ih =>
    have equal : alloc.string.String.eq_str r.resource_type ty = .ok (decide (r.resource_type = ty)) :=
      textEquality _ _
    change Tests (iterate (request.can_create_loop.body ty parent id) (rs.length+1+1) ⟨r::rs⟩) _
    have view (ps) : Enforcement.Resources ty (r::rs) (some ps) ↔
        Pick (r.resource_type = ty) (r.patterns = ·) (fun ps => Enforcement.Resources ty rs (some ps)) ps := by
      constructor
      · rintro ⟨_ | g,seen,eq⟩
        · cases eq
        cases eq
        rcases (Scan.First.cons (P := fun x : descriptor.Resource => x.resource_type = ty)).mp seen with ⟨rfl,yes⟩ | ⟨no,later⟩
        · exact .inl ⟨yes,rfl⟩
        · exact .inr ⟨no,some g,later,rfl⟩
      · rintro (⟨yes,rfl⟩ | ⟨no,_ | g,seen,eq⟩)
        · exact ⟨some r,(Scan.First.cons (P := fun x : descriptor.Resource => x.resource_type = ty)).mpr (.inl ⟨rfl,yes⟩),rfl⟩
        · cases eq
        · exact ⟨some g,(Scan.First.cons (P := fun x : descriptor.Resource => x.resource_type = ty)).mpr (.inr ⟨no,seen⟩),eq⟩
    by_cases yes : r.resource_type = ty
    · obtain ⟨b,run,iff⟩ := names_child r.patterns parent id canonical
      refine ⟨b,iterate_done ?_,iff.trans ?_⟩
      · simp only [request.can_create_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,equal,
          decide_eq_true yes,ite_true,descriptor.Resource.impl.patterns,alloc.vec.Vec.deref_eq,run]
      · simp only [view,pick_true yes,forall_eq']
    · have step : request.can_create_loop.body ty parent id ⟨r::rs⟩ = .ok (.cont ⟨rs⟩) := by
        simp [request.can_create_loop.body,core.slice.iter.IteratorSliceIter.next_cons,equal,yes]
      rw [iterate_step step]
      exact ih.same (by simp only [view,pick_false yes])

theorem can_create (c : descriptor.Catalog) (ty : Str) (target : Option request.Address) (id : Str)
    (real : RealTarget target) :
    Tests (request.can_create c ty target id) (Possible c ty target id) := by
  have blank : core.str.Str.is_empty id = .ok (decide (id.bytes.val = [])) := Enforcement.empty _
  obtain ⟨s,seg,isSeg⟩ := segmentTest id.bytes
  unfold request.can_create Possible
  by_cases none : id.bytes.val = []
  · exact ⟨true,by simp [blank,none],by simp [none]⟩
  simp only [blank,none,decide_false,bind_ok,Bool.false_eq_true,ite_false,core.str.Str.as_bytes,seg,false_or]
  cases s
  · exact ⟨false,rfl,by simp [← isSeg]⟩
  have ok := isSeg.mp rfl
  have free (h : ∀ n, target ≠ some (.Concrete n)) : Tests (.ok true) (Segment id.bytes.val ∧
      ∀ parent, target = some (.Concrete parent) →
        ∀ ps, Enforcement.Resources ty c.resources.val (some ps) → ∃ p ∈ ps.val, ChildFits p parent id) :=
    ⟨true,rfl,by simp [ok,h]⟩
  rcases target with _ | (_ | parent | _ | _ | _)
  case some.Concrete =>
    exact (declared_child ty parent id (real _ rfl) c.resources.val).same (by simp [ok])
  all_goals exact free (by simp)

/-- The item as the batch keeps it: refused if its ID is impossible. -/
def ItemPossible (c : descriptor.Catalog) (ty : Str) (old out : request.Item) : Prop :=
  Pick (Possible c ty old.address old.chosen_id) (· = old) (· = {old with invalid := true}) out

/-- What an impossible ID does to a batch. Only a batch that must succeed as a
    whole is refused for one item. -/
structure IdsChecked (c : descriptor.Catalog) (ty : Str) (old out : request.Plan) : Prop where
  rest : out = {old with items := out.items,invalid := out.invalid}
  size : out.items.val.length = old.items.val.length
  items : ∀ (i : Nat) x, old.items.val[i]? = some x → ∃ y, out.items.val[i]? = some y ∧ ItemPossible c ty x y
  invalid : out.invalid = true ↔ old.invalid = true ∨
    old.partial = false ∧ ∃ x ∈ old.items.val, ¬ Possible c ty x.address x.chosen_id

theorem IdsChecked.unique {c ty old a b} (h : IdsChecked c ty old a) (k : IdsChecked c ty old b) : a = b := by
  have items : a.items = b.items := by
    refine Slice.val_inj (List.ext_getElem? fun i => ?_)
    by_cases lt : i < old.items.val.length
    · have at_ := List.getElem?_eq_getElem lt
      obtain ⟨x,hx,px⟩ := h.items i _ at_
      obtain ⟨y,hy,py⟩ := k.items i _ at_
      rw [hx,hy]
      rcases px with ⟨yes,rfl⟩ | ⟨no,rfl⟩ <;> rcases py with ⟨yes',rfl⟩ | ⟨no',rfl⟩
      · rfl
      · exact (no' yes).elim
      · exact (no yes').elim
      · rfl
    · rw [List.getElem?_eq_none (by rw [h.size];omega),List.getElem?_eq_none (by rw [k.size];omega)]
  have invalid : a.invalid = b.invalid := Bool.eq_iff_iff.mpr (h.invalid.trans k.invalid.symm)
  rw [h.rest,k.rest,items,invalid]

private abbrev Fields := request.Plan → (alloc.vec.Vec request.Check) × (alloc.vec.Vec request.Item) × Str ×
  (alloc.vec.Vec request.WriteSelection) × (Option (alloc.vec.Vec Str)) × (Option request.Item) × (Option request.Address) ×
  Bool × (Option request.Check) × Bool × Bool × Bool × Bool

private abbrev fields : Fields := fun p => (p.operation,p.items,p.chosen_id,p.writes,p.batch_mask,p.blank,p.target,p.hidden,p.parent,
  p.partial,p.allow_missing,p.validate_only,p.invalid)

/-- The items before `i` are checked, and the rest are as they were bound. -/
private structure CheckedTo (c : descriptor.Catalog) (ty : Str) (old now : request.Plan) (i : Nat) : Prop where
  rest : now = {old with items := now.items,invalid := now.invalid}
  size : now.items.val.length = old.items.val.length
  done : ∀ k < i, ∀ x, old.items.val[k]? = some x → ∃ y, now.items.val[k]? = some y ∧ ItemPossible c ty x y
  ahead : ∀ k, i ≤ k → now.items.val[k]? = old.items.val[k]?
  invalid : now.invalid = true ↔ old.invalid = true ∨
    old.partial = false ∧ ∃ k < i, ∃ x, old.items.val[k]? = some x ∧ ¬ Possible c ty x.address x.chosen_id

private theorem ids_from (c : descriptor.Catalog) (ty : Str) (old : request.Plan)
    (real : ∀ x ∈ old.items.val, RealTarget x.address) (fuel : Nat) (now : request.Plan) (i : Std.Usize)
    (state : CheckedTo c ty old now i.val) (le : i.val ≤ old.items.val.length)
    (budget : old.items.val.length - i.val < fuel) :
    ∃ out, iterate (fun p : request.Plan × Std.Usize => request.check_chosen_ids_loop.body c ty p.1 p.2)
      fuel (now,i) = .ok (fields out) ∧ CheckedTo c ty old out old.items.val.length := by
  induction fuel generalizing now i with
  | zero => omega
  | succ fuel ih =>
    by_cases lt : i.val < old.items.val.length
    case neg =>
      have stop : ¬ i < alloc.vec.Vec.len now.items := mt ShapeBound.below.mp (by rw [state.size];exact lt)
      refine ⟨now,iterate_done (by simp [request.check_chosen_ids_loop.body,stop]),?_⟩
      exact (show i.val = old.items.val.length by omega) ▸ state
    have here : i.val < now.items.val.length := state.size ▸ lt
    let x := old.items.val[i.val]
    have atX : old.items.val[i.val]? = some x := List.getElem?_eq_getElem lt
    have same : now.items.val[i.val] = x := by
      have := state.ahead _ (Nat.le_refl _)
      rw [List.getElem?_eq_getElem here,atX] at this
      exact Option.some.inj this
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt old.items.bound⟩
    have inc : i + (⟨1,by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_eq_ok_iff.mpr rfl
    have test : i < alloc.vec.Vec.len now.items := ShapeBound.below.mpr here
    have part : now.partial = old.partial := by rw [state.rest]
    obtain ⟨b,run,iff⟩ := can_create c ty x.address x.chosen_id (real x (List.mem_of_getElem? atX))
    have earlier {k y} (lt' : k < i.val+1) (h : old.items.val[k]? = some y) : k < i.val ∨ (k = i.val ∧ y = x) := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with h' | rfl
      · exact .inl h'
      · exact .inr ⟨rfl,Option.some.inj (h.symm.trans atX)⟩
    cases b
    case true =>
      have fine := iff.mp rfl
      have go : request.check_chosen_ids_loop.body c ty now i = .ok (.cont (now,j)) := by
        simp only [request.check_chosen_ids_loop.body,test,ite_true,alloc.vec.Vec.index_usize_eq,
          alloc.vec.Vec.deref_eq,Slice.index_usize_of_lt _ _ here,same,bind_ok,alloc.string.String.deref,
          alloc.string.String.as_str,run,inc]
      rw [iterate_step go]
      refine ih now j ⟨state.rest,state.size,fun k lt' y h => ?_,fun k le' => state.ahead k (by
        change i.val+1 ≤ k at le';omega),state.invalid.trans ?_⟩ lt (by dsimp [j];omega)
      · rcases earlier lt' h with old' | ⟨rfl,rfl⟩
        · exact state.done k old' y h
        · exact ⟨x,by rw [List.getElem?_eq_getElem here,same],.inl ⟨fine,rfl⟩⟩
      · refine or_congr_right (and_congr_right fun _ => ⟨fun ⟨k,lt',h⟩ => ⟨k,Nat.lt_succ_of_lt lt',h⟩,?_⟩)
        rintro ⟨k,lt',y,h,bad⟩
        rcases earlier lt' h with old' | ⟨_,rfl⟩
        · exact ⟨k,old',y,h,bad⟩
        · exact (bad fine).elim
    have bad : ¬ Possible c ty x.address x.chosen_id := fun h => Bool.false_ne_true (iff.mpr h)
    let next : request.Plan := {now with
      items := now.items.set i {x with invalid := true},
      invalid := if now.partial then now.invalid else true}
    have go : request.check_chosen_ids_loop.body c ty now i = .ok (.cont (next,j)) := by
      simp only [request.check_chosen_ids_loop.body,test,ite_true,alloc.vec.Vec.index_usize_eq,
        alloc.vec.Vec.deref_eq,Slice.index_usize_of_lt _ _ here,same,bind_ok,alloc.string.String.deref,
        alloc.string.String.as_str,run,inc,Bool.false_eq_true,ite_false,alloc.vec.Vec.index_mut_usize_eq,
        Slice.index_mut_usize_of_lt _ _ here,next]
      cases now.partial <;> rfl
    rw [iterate_step go]
    have items : next.items.val = now.items.val.set i.val {x with invalid := true} := by simp [next]
    refine ih next j ⟨?_,by rw [items,List.length_set];exact state.size,fun k lt' y h => ?_,fun k le' => ?_,?_⟩
      lt (by dsimp [j];omega)
    · simp only [next];rw [state.rest]
    · rcases earlier lt' h with old' | ⟨rfl,rfl⟩
      · rw [items,List.getElem?_set_ne (by omega)];exact state.done k old' y h
      · exact ⟨_,by rw [items,List.getElem?_set_self here],.inr ⟨bad,rfl⟩⟩
    · change i.val+1 ≤ k at le'
      rw [items,List.getElem?_set_ne (by omega)];exact state.ahead k (by omega)
    · have now' := state.invalid
      simp only [next,part] at now' ⊢
      cases whole : old.partial
      · simp only [Bool.false_eq_true,ite_false,true_and,true_iff]
        exact .inr ⟨i.val,Nat.lt_succ_self _,x,atX,bad⟩
      · simpa [whole] using now'

theorem check_chosen_ids (c : descriptor.Catalog) (ty : Str) (old : request.Plan)
    (real : ∀ x ∈ old.items.val, RealTarget x.address) :
    ∃ out, request.check_chosen_ids c ty old = .ok out ∧ IdsChecked c ty old out := by
  obtain ⟨out,run,state⟩ := ids_from c ty old real
    (LoopBound.steps (old,(⟨0,by decide⟩ : Std.Usize))) old ⟨0,by decide⟩
    ⟨rfl,rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim,fun _ _ => rfl,by simp⟩ (Nat.zero_le _) (by
      have := old.items.bound
      simp only [LoopBound.steps];omega)
  refine ⟨out,?_,state.rest,state.size,fun i x h => state.done i (List.getElem?_eq_some_iff.mp h).1 x h,
    state.invalid.trans (or_congr_right (and_congr_right fun _ => ⟨?_,?_⟩))⟩
  · unfold request.check_chosen_ids request.check_chosen_ids_loop
    exact (congrArg (· >>= _) run).trans rfl
  · exact fun ⟨_,_,x,h,bad⟩ => ⟨x,List.mem_of_getElem? h,bad⟩
  · rintro ⟨x,mem,bad⟩
    obtain ⟨k,lt,h⟩ := List.mem_iff_getElem.mp mem
    exact ⟨k,lt,x,by rw [List.getElem?_eq_getElem lt,h],bad⟩

#print axioms can_create
#print axioms check_chosen_ids
end AuthzProof.Binder
