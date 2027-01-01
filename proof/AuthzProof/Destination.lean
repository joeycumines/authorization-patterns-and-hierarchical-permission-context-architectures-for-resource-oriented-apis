module
public import AuthzProof.Collision
public import AuthzProof.PlanAddress
public import AuthzProof.ResumeState

/-! Collision duties follow a Create shape even for a custom permission.

    §§4.2–4.3 without a shape: the first creation of something that has a
    name to collide on. That is the target itself where the permission is
    checked on a resource's own name, and otherwise a resource right under
    the target. The permission of the service's own type, or of a type
    with no name right under the target, creates nothing there. ParentOf
    is the parent of a name the call supplies, which an upsert may find
    taken.

    Updating or deleting a resource of the created type moves it. Any other
    change is to an independent target and is released beside the creation.
    A call about the very name it creates replaces that resource, so it asks
    for no free destination. -/
@[expose] public section
open Aeneas.Bounded authz server.flow core.slice.iter
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

def KeyFits (m : descriptor.Method) :=
  ∀ k, Primary m k → k.bytes.val.length ≤ Storage.userEnd

def FirstOr {α β : Type} (P : α → Prop) (xs : List α)
    (hit : α → β → Prop) (miss : β → Prop) (out : β) :=
  (∃ x, Scan.First P xs x ∧ hit x out) ∨ ((∀ x ∈ xs, ¬ P x) ∧ miss out)

private theorem first_or {α β : Type} (P : α → Prop) (xs : List α)
    (hit : α → β → Prop) (miss : β → Prop)
    (body : Iter α → Result (ControlFlow (Iter α) β))
    (empty : ∃ v, body ⟨[]⟩ = .ok (.done v) ∧ ∀ y, miss y ↔ y = v)
    (skip : ∀ x rest, ¬ P x → body ⟨x::rest⟩ = .ok (.cont ⟨rest⟩))
    (take : ∀ x ∈ xs, ∀ rest, P x →
      ∃ v, body ⟨x::rest⟩ = .ok (.done v) ∧ ∀ y, hit x y ↔ y = v) :
    Gives Eq (loop body ⟨xs⟩) (FirstOr P xs hit miss) := by
  induction xs with
  | nil =>
    obtain ⟨v,last,spec⟩ := empty
    exact ⟨v,v,iterate_done last,rfl,fun y => by simp [FirstOr,Scan.First,spec]⟩
  | cons x xs ih =>
    change Gives Eq (iterate body (xs.length+1+1) ⟨x::xs⟩) _
    by_cases test : P x
    · obtain ⟨v,last,spec⟩ := take x List.mem_cons_self xs test
      exact ⟨v,v,iterate_done last,rfl,fun y => by simp [FirstOr,Scan.First.cons,test,spec]⟩
    rw [iterate_step (skip _ _ test)]
    exact (ih (fun x mem => take x (List.mem_cons_of_mem _ mem))).same
      (by intro; simp [FirstOr,Scan.First.cons,test])

def CreationDiagnostic (domain : Str) (m : descriptor.Method) (cs : Checks) (out : server.Status) :=
  ∃ k, Primary m k ∧ FirstOr (fun c => c.permission.key = k) cs.val
    (Denial.ForCheck domain) (Denial.Issued domain k pb%"") out

theorem creation_diagnostic (domain : Str) {m : descriptor.Method} (size : KeyFits m)
    (cs : Checks) (inputs : ∀ c ∈ cs.val, CheckInput c) :
    Gives Eq (server.flow.creation_denial domain m cs) (CreationDiagnostic domain m cs) := by
  unfold server.flow.creation_denial CreationDiagnostic
  refine bind_fact (primary m) (fun k key => ?_)
  refine first_or _ _ _ _ (server.flow.creation_denial_loop.body domain k) ?_ ?_ ?_
  · obtain ⟨s,_,run,rfl,unique⟩ := Denial.denied domain k pb%"" .nil (size _ key)
    exact ⟨s,by simp [server.flow.creation_denial_loop.body,alloc.string.String.deref,
      alloc.string.String.as_str,run],unique⟩
  · intro c rest skip
    simp [server.flow.creation_denial_loop.body,Lookup.equal,skip]
  intro c mem rest hit
  obtain ⟨s,_,run,rfl,unique⟩ := (inputs c mem).denial domain
  exact ⟨s,by simp [server.flow.creation_denial_loop.body,Lookup.equal,hit,run],unique⟩

def Relocates (src dst : request.Check) :=
  ResourceTarget src.target ∧ (src.permission.class = .Update ∨ src.permission.class = .Delete) ∧
    src.permission.resource_type = dst.permission.resource_type

/-- How a creation relates to what else the call changes. -/
def Relation (src dst : request.Check) : Release → Prop :=
  Pick (src.permission.class = .Create ∨ src.permission.class = .Read) (· = .CheckOnly)
    (Pick (Relocates src dst) (· = .Relocate) (· = .Beside))

theorem relation (src dst : request.Check) :
    Gives Eq (server.flow.creation_release src dst) (Relation src dst) := by
  obtain ⟨b,run,iff⟩ := resource_target src.target
  by_cases same : src.permission.resource_type = dst.permission.resource_type <;>
    cases b <;> cases cls : src.permission.class <;>
    simp only [server.flow.creation_release,cls,bind_ok,run,ite_true,Bool.false_eq_true,ite_false,
      Lookup.equal,same,decide_true,decide_false] <;>
    exact (ret rfl).same (by intro; simp [Relation,Relocates,Pick,cls,same,← iff])

/-- One of these patterns has names right under this one. -/
def HoldsChild (ps : List domain.Pattern) (n : name.Name) :=
  ∃ p ∈ ps, Hierarchy.Binds (PlanAddress.PatternParent p) n

theorem holds_child (ps : Slice domain.Pattern) (n : name.Name) :
    Tests (server.flow.holds_child ps n) (HoldsChild ps.val n) := by
  refine Scan.any (server.flow.holds_child_loop.body n)
    (fun p => Hierarchy.Binds (PlanAddress.PatternParent p) n) rfl (fun p _ => ?_) ps.val
  obtain ⟨b,fits,iff⟩ := Hierarchy.pattern_matches (PlanAddress.PatternParent p) n
  cases b <;> simp_all [server.flow.holds_child_loop.body,PlanAddress.patternParent]

/-- The resource that a creation makes has a name the host can look for. -/
def CreationSite (catalog : descriptor.Catalog) (c : request.Check) :=
  c.permission.class = .Create ∧ (¬ ∃ path, c.target = .ParentOf path) ∧
    ∃ n, c.address = .Concrete n ∧
    ∃ ps, Resources c.permission.resource_type catalog.resources.val (some ps) ∧
      (ResourceTarget c.target ∨ HoldsChild ps.val n)

/-- The call is about the name it creates: together an upsert, or a delete
    and a creation in its place (§4.2 rule 9, §4.3). -/
def Remakes (src dst : request.Check) := Relation src dst .Relocate ∧ SamePlace src.address dst.address

/-- The effect of such a call. What a stream does is its handler's to know. -/
def Replacing (n : name.Name) : server.Effect → server.Effect
  | .Delete _ => .DeleteAndCreate n n
  | e => e

theorem effect_same (e : server.Effect) : server.Effect.Insts.CoreCloneClone.clone e = .ok e := by
  cases e <;> simp [server.Effect.Insts.CoreCloneClone.clone,nameClone,CatalogReady.copyPattern]

theorem replacing (e : server.Effect) (n : name.Name) : replacing_effect e n = .ok (Replacing n e) := by
  cases e <;> simp only [replacing_effect,Replacing,effect_same,nameClone,bind_ok]

def NamedDestination (p : Pending) (catalog : descriptor.Catalog) (src c : request.Check)
    (n : name.Name) (item : Option Std.Usize) : Update Pending → Prop :=
  Pick (Remakes src c)
    (fun out => ∃ prior, p.effects.val[(item.getD FirstSlot).val]? = some prior ∧
      out = (.Ok (),WithEffect p (item.getD FirstSlot) (Replacing n prior))) <|
  Pick (n.segments.val = []) (· = (.Ok (),p)) fun out =>
    ∃ id, n.segments.val.getLast? = some id ∧
    ∃ parent, Canonical parent ∧ parent.segments.val = Hierarchy.above n.segments.val ∧
    ∃ how, Relation src c how ∧ ∃ diag, Denial.ForCheck p.domain c diag ∧
      Collision p catalog c.permission.resource_type parent id item diag how out

def CustomDestination (p : Pending) (catalog : descriptor.Catalog) (cs : Checks)
    (id : Str) (item : Option Std.Usize) (c : request.Check) (out : Update Pending) :=
  ∃ n, c.address = .Concrete n ∧ ∃ src, Action cs src ∧
    Pick (ResourceTarget c.target) (NamedDestination p catalog src c n item)
      (fun out => ∃ how, Relation src c how ∧ ∃ diag, Denial.ForCheck p.domain c diag ∧
        Collision p catalog c.permission.resource_type n id item diag how out) out

theorem has_destination (catalog : descriptor.Catalog) (c : request.Check) :
    Tests (server.flow.has_destination catalog c) (CreationSite catalog c) := by
  obtain ⟨b,cls,isCls⟩ := is_class c.permission.class .Create
  obtain ⟨r,res,isRes⟩ := resource_target c.target
  obtain ⟨o,_,look,rfl,only⟩ := resource_patterns catalog c.permission.resource_type
  unfold server.flow.has_destination CreationSite
  simp only [core.cmp.PartialEq.ne.trait_default,cls,bind_ok]
  cases b
  · exact ⟨false,rfl,by simp [← isCls]⟩
  have create := isCls.mp rfl
  by_cases up : ∃ path, c.target = .ParentOf path
  · obtain ⟨path,up⟩ := up
    exact ⟨false,by simp [up],by simp [up]⟩
  cases place : c.address
  case Concrete n =>
    cases o with
    | none =>
      refine ⟨false,?_,by simp [only]⟩
      cases t : c.target <;> simp_all [alloc.string.String.deref,alloc.string.String.as_str]
    | some ps =>
      obtain ⟨q,run,iff⟩ := holds_child ps n
      cases r
      · refine ⟨q,?_,by simp [create,up,only,iff,← isRes]⟩
        cases t : c.target <;> simp_all [alloc.string.String.deref,alloc.string.String.as_str]
      · refine ⟨true,?_,by simp [create,up,only,isRes.mp rfl]⟩
        cases t : c.target <;> simp_all [alloc.string.String.deref,alloc.string.String.as_str]
  all_goals
    refine ⟨false,?_,by simp⟩
    cases t : c.target <;> simp_all

/-- The first creation with a destination, as an index into the checks. -/
def Site (catalog : descriptor.Catalog) (cs : Checks) : Option Std.Usize → Prop
  | none => ∀ c ∈ cs.val, ¬ CreationSite catalog c
  | some i => ∃ c, Slice.index_usize cs i = .ok c ∧ Scan.First (CreationSite catalog) cs.val c

private theorem site_from (catalog : descriptor.Catalog) (cs : Checks) (fuel : Nat) (i : Std.Usize)
    (le : i.val ≤ cs.val.length) (budget : cs.val.length - i.val < fuel)
    (earlier : ∀ c ∈ cs.val.take i.val, ¬ CreationSite catalog c) :
    ∃ o, iterate (server.flow.creation_check_loop.body catalog cs) fuel i = .ok o ∧
      Site catalog cs o := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    by_cases lt : i.val < cs.val.length
    case neg =>
      have stop : ¬ i < cs.len := mt ShapeBound.below.mp lt
      refine ⟨none,iterate_done (by simp [server.flow.creation_check_loop.body,stop]),?_⟩
      rwa [List.take_of_length_le (Nat.le_of_not_lt lt)] at earlier
    let c := cs.val[i.val]
    have test : i < cs.len := ShapeBound.below.mpr lt
    have read : Slice.index_usize cs i = .ok c := Slice.index_usize_of_lt cs i lt
    let next : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt cs.bound⟩
    have inc : i + (⟨1,by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    obtain ⟨b,run,iff⟩ := has_destination catalog c
    cases b
    · have go : server.flow.creation_check_loop.body catalog cs i = .ok (.cont next) := by
        simp only [server.flow.creation_check_loop.body,test,ite_true,read,bind_ok,run,
          Bool.false_eq_true,ite_false,inc]
      rw [iterate_step go]
      refine ih next lt (by dsimp [next];omega) (fun d mem => ?_)
      rw [show next.val = i.val+1 from rfl,← List.take_append_getElem lt] at mem
      rcases List.mem_append.mp mem with old | new
      · exact earlier d old
      cases List.mem_singleton.mp new
      exact fun yes => Bool.false_ne_true (iff.mpr yes)
    refine ⟨some i,iterate_done (by
      simp only [server.flow.creation_check_loop.body,test,ite_true,read,bind_ok,run]),c,read,
      iff.mp rfl,cs.val.take i.val,cs.val.drop (i.val+1),?_,earlier⟩
    rw [List.getElem_cons_drop,List.take_append_drop]

theorem creation_check (catalog : descriptor.Catalog) (cs : Checks) :
    ∃ o, server.flow.creation_check catalog cs = .ok o ∧ Site catalog cs o := by
  refine site_from catalog cs _ ⟨0,by decide⟩ (Nat.zero_le _) ?_ (by simp)
  have := cs.bound
  simp only [LoopBound.steps];omega

theorem remakes (src dst : request.Check) :
    Tests (server.flow.remakes src dst) (Remakes src dst) := by
  obtain ⟨how,_,run,rfl,only⟩ := relation src dst
  obtain ⟨b,at_,iff⟩ := same_place src.address dst.address
  unfold server.flow.remakes Remakes
  simp only [run,bind_ok,only]
  cases how <;> first
    | exact ⟨b,at_,by simp [iff]⟩
    | exact ⟨false,rfl,by simp⟩

def Destination (p : Pending) (catalog : descriptor.Catalog) (m : descriptor.Method)
    (target : request.Address) (cs : Checks) (id : Str) (item : Option Std.Usize) :
    Update Pending → Prop :=
  match m.address with
  | none => FirstOr (CreationSite catalog) cs.val (CustomDestination p catalog cs id item) (· = (.Ok (),p))
  | some addr =>
    Pick (addr.operation = .Create ∨ addr.operation = .BatchCreate)
      (match target with
      | .Concrete n => fun out => ∃ diag, CreationDiagnostic p.domain m cs diag ∧
          Collision p catalog addr.resource_type n id item diag .CheckOnly out
      | _ => fun out => ∃ k, Primary m k ∧ ∃ status, Denial.Issued p.domain k pb%"" status ∧
          out = (.Err status,p))
      (· = (.Ok (),p))

private theorem last_segment {n : name.Name} {i : Std.Usize} (at_ : i.val+1 = n.segments.val.length) :
    ∃ id, Slice.index_usize n.segments i = .ok id ∧ n.segments.val.getLast? = some id := by
  have lt : i.val < n.segments.val.length := by omega
  refine ⟨_,Slice.index_usize_of_lt _ _ lt,?_⟩
  rw [List.getLast?_eq_getElem?,← at_,Nat.add_sub_cancel]
  exact List.getElem?_eq_getElem lt

theorem named_destination (p : Pending) (catalog : descriptor.Catalog) (src c : request.Check)
    (n : name.Name) (item : Option Std.Usize) (input : CheckInput c) (canonical : Canonical n)
    (slot : (item.getD FirstSlot).val < p.effects.val.length)
    (room : p.tasks.val.length+1 < UScalarTy.Usize.size) :
    Gives Eq (Pending.named_destination p catalog src c n item)
      (NamedDestination p catalog src c n item) := by
  have slotOf : effect_index item = .ok (item.getD FirstSlot) := by cases item <;> rfl
  obtain ⟨_,same,anew⟩ := remakes src c
  unfold Pending.named_destination NamedDestination
  refine known same (pick_iff anew (fun _ => ?_) (fun _ => ?_))
  · refine known slotOf ?_
    simp only [alloc.vec.Vec.index_mut_usize_eq,alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,
      Slice.index_usize_of_lt _ _ slot,Slice.index_mut_usize_of_lt _ _ slot,replacing,bind_ok,
      List.getElem?_eq_getElem slot,Option.some.injEq,exists_eq_left']
    exact ret rfl
  refine known (nameSegments n) (known (Primitives.slice_is_empty_exact _) (pick_iff decide_eq_true_iff
    (fun _ => ret rfl) (fun ne => ?_)))
  have pos : 1 ≤ (Slice.len n.segments).val := (Slice.len_val n.segments).symm ▸ List.length_pos_iff.mpr ne
  let i : Std.Usize := ⟨(Slice.len n.segments).val-1,Nat.lt_of_le_of_lt (Nat.sub_le ..) (Slice.len n.segments).bound⟩
  have sub : Slice.len n.segments - (⟨1,by decide⟩ : Std.Usize) = Result.ok i := UScalar.sub_of_le _ _ pos
  obtain ⟨id,read,last⟩ := last_segment (n := n) (i := i) ((Nat.sub_add_cancel pos).trans (Slice.len_val _))
  obtain ⟨parent,up,parentOk,above⟩ := NameBytes.parent_closed canonical
  have only : ∀ q, (Canonical q ∧ q.segments.val = Hierarchy.above n.segments.val) ↔ q = parent :=
    fun q => ⟨fun h => (NameBytes.components_equal h.1 parentOk).mp (h.2.trans above.symm),
      fun e => e ▸ ⟨parentOk,above⟩⟩
  obtain ⟨how,_,run,rfl,isHow⟩ := relation src c
  obtain ⟨diag,_,deny,rfl,isDiag⟩ := input.denial p.domain
  refine known sub (known read (known run (known deny (known rfl (known up (known rfl ?_))))))
  exact (collision p catalog c.permission.resource_type parent id item diag how room).same
    (by intro; simp [last,only,isHow,isDiag,← and_assoc])

theorem custom_destination (p : Pending) (catalog : descriptor.Catalog) {cs : Checks}
    (ne : cs.val ≠ []) (id : Str) (item : Option Std.Usize) (c : request.Check)
    (input : CheckInput c) {n : name.Name} (place : c.address = .Concrete n)
    (slot : (item.getD FirstSlot).val < p.effects.val.length)
    (room : p.tasks.val.length+1 < UScalarTy.Usize.size) :
    Gives Eq (do
      let i ← server.action_check cs
      let action ← Slice.index_usize cs i
      let b ← descriptor.Target.is_resource c.target
      if b then Pending.named_destination p catalog action c n item
      else
        let release ← server.flow.creation_release action c
        let denial ← server.check_denial p.domain c
        let s ← alloc.string.String.deref c.permission.resource_type
        Pending.check_destination p catalog s n id item denial release) (CustomDestination p catalog cs id item c) := by
  obtain ⟨i,src,call,get,only⟩ := action ne
  obtain ⟨_,named,isNamed⟩ := resource_target c.target
  unfold CustomDestination
  simp only [place,request.Address.Concrete.injEq,exists_eq_left',only,exists_eq_left]
  refine known call (known get (known named (pick_iff isNamed (fun _ => ?_) (fun _ => ?_))))
  · exact named_destination p catalog src c n item input (input.name n place) slot room
  refine bind_fact (relation src c) (fun how _ => ?_)
  refine bind_fact (input.denial p.domain) (fun diag _ => known rfl ?_)
  exact collision p catalog c.permission.resource_type n id item diag how room

theorem destination (p : Pending) (catalog : descriptor.Catalog) (m : descriptor.Method)
    (target : request.Address) (cs : Checks) (id : Str) (item : Option Std.Usize)
    (size : KeyFits m) (inputs : ∀ c ∈ cs.val, CheckInput c)
    (slot : (item.getD FirstSlot).val < p.effects.val.length)
    (room : p.tasks.val.length+1 < UScalarTy.Usize.size) :
    Gives Eq (Pending.destination p catalog m target cs id item)
      (Destination p catalog m target cs id item) := by
  unfold Pending.destination Destination
  cases m.address with
  | none =>
    obtain ⟨o,run,site⟩ := creation_check catalog cs
    refine known run ?_
    cases o with
    | none =>
      exact (ret rfl).same (by
        intro
        simp only [FirstOr]
        exact ⟨fun h => h.elim (fun ⟨_,first,_⟩ => (site _ first.mem first.1).elim) (·.2),
          fun h => .inr ⟨site,h⟩⟩)
    | some i =>
      obtain ⟨c,read,first⟩ := site
      obtain ⟨_,_,n,place,_⟩ := first.1
      refine known read ?_
      rw [place]
      exact (custom_destination p catalog (List.ne_nil_of_mem first.mem) id item c
        (inputs c first.mem) place slot room).same (by
          intro
          exact ⟨fun h => h.elim (fun ⟨_,other,hit⟩ => other.unique first ▸ hit)
            (fun ⟨no,_⟩ => (no _ first.mem first.1).elim),fun h => .inl ⟨c,first,h⟩⟩)
  | some addr =>
    dsimp -zeta only
    open_join check
    suffices active : Gives Eq (check true)
        (match target with
        | .Concrete n => fun out => ∃ diag, CreationDiagnostic p.domain m cs diag ∧
            Collision p catalog addr.resource_type n id item diag .CheckOnly out
        | _ => fun out => ∃ k, Primary m k ∧ ∃ status, Denial.Issued p.domain k pb%"" status ∧
            out = (.Err status,p)) by
      cases addr.operation <;>
        simp only [reduceCtorEq,true_or,or_true,or_self,pick_true trivial,pick_false (not_false : ¬ False),
          bind_ok] <;> first | exact active | exact ret rfl
    dsimp only [check,ite_true]
    cases target
    case Concrete n =>
      refine bind_fact (creation_diagnostic _ size _ inputs) (fun diag _ => ?_)
      obtain ⟨⟨v,q⟩,_,call,rfl,spec⟩ := collision p catalog addr.resource_type n id item diag .CheckOnly room
      refine known rfl (known call ?_)
      cases v <;> exact ⟨_,_,rfl,rfl,spec⟩
    all_goals
      exact known rfl (bind_fact (primary m) (fun k key => known rfl
        (bind_fact (Denial.denied p.domain k pb%"" .nil (size k key)) (fun _ _ => ret rfl))))

/-- The step queues at most one check and may restate the effect in its slot. -/
def Held (a : server.Authority) (slots cost : Nat) (p r : Pending) :=
  Queue a slots cost r.tasks ∧ r.effects.val.length = p.effects.val.length ∧ p.tasks.val.length ≤ r.tasks.val.length ∧
    r = {p with tasks := r.tasks,effects := r.effects}

theorem Added.held {a slots cost p r} (h : Added a slots cost p r) : Held a slots cost p r := by
  obtain ⟨queue,same,grows⟩ := h
  have kept : r.effects = p.effects := by rw [same]
  exact ⟨queue,by rw [kept],grows,same.trans (by rw [kept])⟩

theorem Destination.keeps {a slots cost p catalog m target cs id item out}
    (h : Destination p catalog m target cs id item out)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item)
    (inputs : ∀ c ∈ cs.val, CheckInput c) (named : ∀ n, target = .Concrete n → Canonical n) :
    Held a slots (cost+1) p out.2 := by
  have wider := queue.more (Nat.le_refl _) (Nat.le_succ _)
  have skip : Held a slots (cost+1) p p := ⟨wider,rfl,Nat.le_refl _,rfl⟩
  unfold Destination at h
  cases addr : m.address <;> rw [addr] at h <;> dsimp only at h
  case none =>
    rcases h with ⟨c,first,n,at_,src,_,step⟩ | ⟨_,rfl⟩
    · have canonical := (inputs _ first.mem).name _ at_
      rcases step with ⟨_,step⟩ | ⟨_,_,_,_,_,check⟩
      · rcases step with ⟨_,_,_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,_,_,_,parentOk,_,_,_,_,_,check⟩⟩
        · exact ⟨wider,by simp [WithEffect],Nat.le_refl _,rfl⟩
        · exact skip
        · exact (check.keeps queue slot parentOk).held
      · exact (check.keeps queue slot canonical).held
    exact skip
  rcases h with ⟨_,step⟩ | ⟨_,rfl⟩
  · cases target <;> dsimp only at step
    case Concrete =>
      obtain ⟨_,_,check⟩ := step
      exact (check.keeps queue slot (named _ rfl)).held
    all_goals obtain ⟨_,_,_,_,rfl⟩ := step;exact skip
  exact skip

#print axioms destination
#print axioms Destination.keeps
end AuthzProof.Enforcement
