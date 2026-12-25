module
public import AuthzProof.Schedule

/-! §4.3, AIP-133. A visible collision is one observable through an
    entire served Get or List. Each inner list is a conjunction; the
    outer list is a set of alternatives, in catalog order. The task also
    retains the physical parent, proposed ID and original batch slot. -/
@[expose] public section
open Aeneas.Bounded authz server.flow core.slice.iter
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants

inductive Selected (P : α → Prop) (f : α → β) : List α → List β → Prop
  | nil : Selected P f [] []
  | skip : ¬ P x → Selected P f xs ys → Selected P f (x::xs) ys
  | take : P x → Selected P f xs ys → Selected P f (x::xs) (f x::ys)

theorem Selected.unique {P : α → Prop} {f : α → β} {xs ys zs}
    (h : Selected P f xs ys) (k : Selected P f xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases k;rfl
  | skip no _ ih =>
    cases k with
    | skip _ t => exact ih t
    | take yes _ => contradiction
  | take yes _ ih =>
    cases k with
    | skip no _ => contradiction
    | take _ t => rw [ih t]

private abbrev Collector (α β : Type) :=
  Iter α × Slice β → Result (ControlFlow (Iter α × Slice β) (Slice β))

private theorem collect {α β : Type} (body : Collector α β) (P : α → Prop) (f : α → β)
    (stop : ∀ acc, body (⟨[]⟩,acc) = .ok (.done acc))
    (skip : ∀ x xs acc, ¬ P x → body (⟨x::xs⟩,acc) = .ok (.cont (⟨xs⟩,acc)))
    (take : ∀ x xs acc out, P x → alloc.vec.Vec.push acc (f x) = .ok out →
      body (⟨x::xs⟩,acc) = .ok (.cont (⟨xs⟩,out)))
    (v : Slice α) :
    Gives Eq (loop body (⟨v.val⟩,alloc.vec.Vec.new _)) (fun out => Selected P f v.val out.val) := by
  suffices aux : ∀ (xs : List α) (acc : Slice β),
      acc.val.length + xs.length < UScalarTy.Usize.size →
      ∃ out ys, iterate body (xs.length+1) (⟨xs⟩,acc) = .ok out ∧
        out.val = acc.val ++ ys ∧ Selected P f xs ys by
    obtain ⟨out,ys,run,eq,spec⟩ := aux v.val (alloc.vec.Vec.new _) (by simpa using v.bound)
    change out.val = ys at eq
    exact of_total ⟨_,run,eq.symm ▸ spec⟩ (fun _ _ a b => Slice.val_inj (a.unique b))
  intro xs
  induction xs with
  | nil => intro acc _;exact ⟨acc,[],iterate_done (stop acc),(List.append_nil _).symm,.nil⟩
  | cons x xs ih =>
    intro acc room
    rw [List.length_cons] at room
    by_cases yes : P x
    · let next : Slice β := ⟨acc.val ++ [f x],by simp;omega⟩
      have push : alloc.vec.Vec.push acc (f x) = .ok next := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      obtain ⟨out,ys,run,eq,spec⟩ := ih next (by simp [next];omega)
      exact ⟨out,f x::ys,(iterate_step (take x xs acc next yes push)).trans run,
        by simp [eq,next],.take yes spec⟩
    obtain ⟨out,ys,run,eq,spec⟩ := ih acc (by omega)
    exact ⟨out,ys,(iterate_step (skip x xs acc yes)).trans run,eq,.skip yes spec⟩

abbrev ReadTest := Str × descriptor.Target
abbrev Alternatives := Slice (Slice ReadTest)

def RequiredTest (r : descriptor.Requirement) : ReadTest := (r.permission.key,r.binding.target)

def ReadTests (m : descriptor.Method) : Slice ReadTest :=
  ⟨(m.requirements.val.filter (·.condition.isNone)).map RequiredTest,by
    rw [List.length_map];exact Nat.lt_of_le_of_lt (List.length_filter_le ..) m.requirements.bound⟩

private theorem target_copy (t : descriptor.Target) :
    descriptor.Target.Insts.CoreCloneClone.clone t = .ok t := by cases t <;> rfl

theorem read_tests (m : descriptor.Method) : server.flow.read_checks m = .ok (ReadTests m) := by
  have meaning (xs : List descriptor.Requirement) :
      Selected (fun r => r.condition = none) RequiredTest xs
        ((xs.filter (·.condition.isNone)).map RequiredTest) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      cases h : x.condition with
      | none =>
        simp only [List.filter_cons,h,Option.isNone_none,ite_true,List.map_cons]
        exact .take h ih
      | some v =>
        simp only [List.filter_cons,h,Option.isNone_some,Bool.false_eq_true,ite_false]
        exact .skip (by simp [h]) ih
  refine (collect (fun x => server.flow.read_checks_loop.body x.1 x.2)
    (fun r => r.condition = none) RequiredTest (fun _ => rfl) ?_ ?_ m.requirements).iff _ |>.mpr
      (meaning m.requirements.val)
  · intro r xs acc no
    cases e : r.condition <;> simp_all only [server.flow.read_checks_loop.body,IteratorSliceIter.next_cons,
      bind_ok,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,not_true_eq_false]
  intro r xs acc out yes push
  unfold RequiredTest at push
  simp [server.flow.read_checks_loop.body,yes,core.option.Option.is_none,textClone,target_copy,push]

def Observer (ty : Str) (m : descriptor.Method) :=
  (ReadAs ty .Get m ∧ AddressOnly m) ∨ (ReadAs ty .List m ∧ AddressOnly m)

def Visibility (c : descriptor.Catalog) (ty : Str) (reads : Alternatives) :=
  Selected (Observer ty) ReadTests c.methods.val reads.val

theorem served_reads (c : descriptor.Catalog) (ty : Str) :
    Gives Eq (server.flow.served_reads c ty) (Visibility c ty) := by
  refine collect (fun x => server.flow.served_reads_loop.body ty x.1 x.2)
    (Observer ty) ReadTests (fun _ => rfl) ?_ ?_ c.methods
  · intro m xs acc no
    obtain ⟨g,get,ig⟩ := served_read m ty .Get
    obtain ⟨l,list,il⟩ := served_read m ty .List
    unfold Observer at no
    rw [← ig,← il] at no
    cases g <;> cases l <;> simp_all [server.flow.served_reads_loop.body]
  intro m xs acc out yes push
  obtain ⟨g,get,ig⟩ := served_read m ty .Get
  obtain ⟨l,list,il⟩ := served_read m ty .List
  unfold Observer at yes
  rw [← ig,← il] at yes
  cases g <;> cases l <;> simp_all [server.flow.served_reads_loop.body,read_tests]

abbrev Patterns := Slice domain.Pattern

def Resources (ty : Str) (rs : List descriptor.Resource) (out : Option Patterns) :=
  ∃ r, Scan.Lookup (fun x => x.resource_type = ty) rs r ∧ out = r.map (·.patterns)

theorem resource_patterns (c : descriptor.Catalog) (ty : Str) :
    Gives Eq (server.flow.resource_patterns c ty) (Resources ty c.resources.val) := by
  let body := server.flow.resource_patterns_loop.body ty
  suffices aux : ∀ rs, Gives Eq (loop body ⟨rs⟩) (Resources ty rs) from aux _
  intro rs
  induction rs with
  | nil =>
    refine (ret rfl).same (fun _ => ?_)
    simp [Resources,Option.exists,Scan.Lookup,Scan.First]
  | cons r rs ih =>
    change Gives Eq (iterate body (rs.length+1+1) ⟨r::rs⟩) _
    have equal : alloc.string.String.eq_str r.resource_type ty = .ok (decide (r.resource_type = ty)) :=
      textEquality _ _
    by_cases hit : r.resource_type = ty
    · have stop : body ⟨r::rs⟩ = .ok (.done (some r.patterns)) := by
        simp [body,server.flow.resource_patterns_loop.body,
          show alloc.string.String.eq_str = alloc.string.String.eq from rfl,
          Lookup.equal,hit,descriptor.Resource.impl.patterns]
      rw [iterate_done stop]
      exact (ret rfl).same (by intro; simp [Resources,Option.exists,Scan.Lookup,Scan.First.cons,hit])
    have next : body ⟨r::rs⟩ = .ok (.cont ⟨rs⟩) := by
      simp [body,server.flow.resource_patterns_loop.body,equal,hit]
    rw [iterate_step next]
    exact ih.same (by intro; simp [Resources,Option.exists,Scan.Lookup,Scan.First.cons,hit])

def Collision (p : Pending) (c : descriptor.Catalog) (ty : Str) (parent : name.Name) (id : Str)
    (item : Option Std.Usize) (diagnostic : server.Status) (release : Release) (out : Update Pending) :=
  ∃ ps, Resources ty c.resources.val ps ∧
  match ps with
  | none => out = (.Err diagnostic,p)
  | some ranges => ∃ reads, Visibility c ty reads ∧ ∃ q,
    AddTask p {TaskFor (.Destination parent id ranges item) (ReadDenial p diagnostic) with
      reads, release} q ∧ out = (.Ok (),q)

theorem collision (p : Pending) (c : descriptor.Catalog) (ty : Str) (parent : name.Name) (id : Str)
    (item : Option Std.Usize) (diagnostic : server.Status) (release : Release)
    (room : p.tasks.val.length+1 < UScalarTy.Usize.size) :
    Gives Eq (Pending.check_destination p c ty parent id item diagnostic release)
      (Collision p c ty parent id item diagnostic release) := by
  unfold Pending.check_destination Collision
  refine bind_fact (resource_patterns c ty) (fun ps _ => ?_)
  cases ps with
  | none => exact ret rfl
  | some ranges =>
    have copy : alloc.slice.Slice.to_vec domain.Pattern.Insts.CoreCloneClone ranges = .ok ranges :=
      alloc.slice.Slice.to_vec_eq_self_iff.mpr fun x _ => CatalogReady.copyPattern x
    dsimp -zeta only
    open_join finish
    suffices done : Gives Eq (finish (p.batch_denial,ReadDenial p diagnostic))
        (fun out => ∃ reads, Visibility c ty reads ∧ ∃ q,
          AddTask p {TaskFor (.Destination parent id ranges item) (ReadDenial p diagnostic) with
            reads, release} q ∧ out = (.Ok (),q)) by
      cases h : p.batch_denial <;> cases e : p.partial <;>
        simpa only [h,e,ReadDenial,Handler.statusClone,ite_true,Bool.false_eq_true,ite_false,bind_ok]
          using done
    simp only [finish,nameClone,copy,alloc.string.String.from_str,server.flow.Task.new,bind_ok,
      AddTask,TaskFor]
    refine bind_fact (served_reads c ty) (fun reads _ => ?_)
    exact (bind_fact (append_result _ _ room) (fun _ _ => ret rfl)).same fun out => by
      constructor
      · rintro ⟨_,⟨ts,h,rfl⟩,rfl⟩;exact ⟨ts,h,rfl⟩
      · rintro ⟨ts,h,rfl⟩;exact ⟨_,⟨ts,h,rfl⟩,rfl⟩

theorem Collision.keeps {a slots cost p c ty parent id item diagnostic release out}
    (h : Collision p c ty parent id item diagnostic release out)
    (queue : Queue a slots cost p.tasks) (slot : InSlot slots item) (named : Canonical parent) :
    Added a slots (cost+1) p out.2 := by
  obtain ⟨_ | ps,_,h⟩ := h
  · cases h;exact .refl (queue.more (Nat.le_refl _) (Nat.le_succ _))
  obtain ⟨_,_,_,add,rfl⟩ := h
  refine add.added queue ⟨⟨by simp [TaskFor],?_,?_⟩,Nat.zero_le _,by simp [TaskFor]⟩
  · intro _ _ _ _ eq;cases eq;exact slot
  intro _ _ _ _ eq;cases eq;exact named

#print axioms collision
#print axioms Collision.keeps
end AuthzProof.Enforcement
