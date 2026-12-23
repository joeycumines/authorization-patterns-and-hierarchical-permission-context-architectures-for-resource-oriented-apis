module
public import AuthzProof.FlowState

/-! §4.3. A physical read occupies its first position in the queue.
    Subsequent checks on that row add evidence needs there; they do not
    create another observation or retarget the first request field. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
namespace AuthzProof.Enforcement
open Gives SchemaRules

abbrev Tasks := Slice server.flow.Task

def Reads (n : name.Name) (t : server.flow.Task) :=
  ∃ d, t.work = .Read d ∧ d.target.path = n.path

def AtRow (p : Pending) (n : name.Name) (i : Nat) :=
  ∃ t, p.tasks.val[i]? = some t ∧ Reads n t

def ReadDenial (p : Pending) (diagnostic : server.Status) :=
  match p.batch_denial with
  | none => diagnostic
  | some batch => if p.partial then diagnostic else batch

def NewRead (p : Pending) (n : name.Name) (diagnostic : server.Status) :=
  TaskFor (.Read (PointCheck.Empty n)) (ReadDenial p diagnostic)

def Placement (p : Pending) (n : name.Name) (diagnostic : server.Status)
    (out : Std.Usize × Pending) :=
  (∀ j < out.1.val, ¬ AtRow p n j) ∧
  ((AtRow p n out.1.val ∧ out.2 = p) ∨
    (out.1.val = p.tasks.val.length ∧ ∃ ts : Tasks,
      ts.val = p.tasks.val ++ [NewRead p n diagnostic] ∧ out.2 = {p with tasks := ts}))

theorem AtRow.lt {p n i} (h : AtRow p n i) : i < p.tasks.val.length := by
  obtain ⟨_,seen,_⟩ := h
  exact (List.getElem?_eq_some_iff.mp seen).1

theorem Placement.unique {p n diagnostic left right}
    (a : Placement p n diagnostic left) (b : Placement p n diagnostic right) : left = right := by
  have ordered {u v} (x : Placement p n diagnostic u) (y : Placement p n diagnostic v) :
      v.1.val ≤ u.1.val := by
    rcases x.2 with ⟨hit,_⟩ | ⟨last,_⟩
    · exact Nat.le_of_not_gt (fun lt => y.1 _ lt hit)
    rw [last]
    rcases y.2 with ⟨hit,_⟩ | ⟨endAt,_⟩
    · exact Nat.le_of_lt hit.lt
    exact Nat.le_of_eq endAt
  have eq := UScalar.val_inj (Nat.le_antisymm (ordered b a) (ordered a b))
  refine Prod.ext eq ?_
  unfold Placement at b
  rw [← eq] at b
  rcases a.2 with ⟨hit,x⟩ | ⟨last,t,added,x⟩ <;>
    rcases b.2 with ⟨found,y⟩ | ⟨atEnd,u,extended,y⟩
  · exact x.trans y.symm
  · exact (Nat.ne_of_lt hit.lt atEnd).elim
  · exact (Nat.ne_of_lt found.lt last).elim
  rw [x,y,Slice.val_inj (added.trans extended.symm)]

theorem Placement.read {p n denial out} (h : Placement p n denial out) :
    ∃ t d, out.2.tasks.val[out.1.val]? = some t ∧ t.work = .Read d ∧ d.target.path = n.path := by
  rcases h.2 with ⟨⟨t,seen,d,work,eq⟩,same⟩ | ⟨last,ts,eq,same⟩
  · exact ⟨t,d,by rw [same];exact seen,work,eq⟩
  refine ⟨NewRead p n denial,PointCheck.Empty n,?_,rfl,rfl⟩
  simp only [same,last,eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

private def packed (i : Std.Usize) (p : Pending) :=
  (i,p.revision,p.subject,p.domain,p.alerts,p.rules,p.predicates,p.errors,p.plan,p.tasks,
    p.cursor,p.effects,p.statuses,p.failed_at,p.batch_denial,p.outer,p.refuse_after,p.missing,
    p.partial,p.all_failed,p.invalid,p.allow_missing,p.kind,p.parents,p.selected)

private theorem rowStep (p : Pending) (n : name.Name) (denial : server.Status) (i next : Std.Usize)
    (lt : i.val < p.tasks.val.length) (inc : next.val = i.val+1) :
    let step := Pending.row_index_loop.body p n denial i
    (AtRow p n i.val ∧ step = .ok (.done (packed i p))) ∨
      (¬ AtRow p n i.val ∧ step = .ok (.cont next)) := by
  have test : i < alloc.vec.Vec.len p.tasks := ShapeBound.below.mpr lt
  simp only [Pending.row_index_loop.body,test,ite_true,ShapeBound.index_eq _ _ lt,bind_ok,
    AtRow,List.getElem?_eq_getElem lt,Option.some.injEq,exists_eq_left',Reads]
  cases p.tasks.val[i.val].work <;>
    simp [nameEquality,advance_known i next inc,packed]
  exact Classical.em _

theorem row_index (p : Pending) (n : name.Name) (denial : server.Status)
    (space : p.tasks.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (Pending.row_index p n denial) (Placement p n denial) := by
  let body := Pending.row_index_loop.body p n denial
  have scan : ∀ (fuel : Nat) (i : Std.Usize), i.val ≤ p.tasks.val.length →
      (∀ j < i.val, ¬ AtRow p n j) → p.tasks.val.length - i.val < fuel →
      ∃ index state, iterate body fuel i = .ok (packed index state) ∧
        Placement p n denial (index,state) := by
    intro fuel
    induction fuel with
    | zero => intros;omega
    | succ fuel ih =>
      intro i le earlier budget
      by_cases more : i.val < p.tasks.val.length
      · let next : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt more p.tasks.bound⟩
        rcases rowStep p n denial i next more rfl with ⟨hit,done⟩ | ⟨miss,go⟩
        · exact ⟨i,p,iterate_done done,earlier,.inl ⟨hit,rfl⟩⟩
        rw [iterate_step go]
        refine ih next more (fun j lt => ?_) (by dsimp [next];omega)
        change j < i.val + 1 at lt
        exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt)).elim (earlier j) (fun e => e.symm ▸ miss)
      have stop : ¬ i < alloc.vec.Vec.len p.tasks := mt ShapeBound.below.mp more
      let task := NewRead p n denial
      let ts : Tasks := ⟨p.tasks.val ++ [task],by simpa using space⟩
      have push : alloc.vec.Vec.push p.tasks task = .ok ts := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      refine ⟨i,{p with tasks := ts},iterate_done ?_,earlier,.inr ⟨Nat.le_antisymm le (Nat.le_of_not_gt more),ts,rfl,rfl⟩⟩
      have fresh : server.point.Demand.new n = .ok (PointCheck.Empty n) := by
        simp [server.point.Demand.new,PointCheck.Empty,nameClone]
      have taskNew (work diagnostic) : server.flow.Task.new work diagnostic = .ok (TaskFor work diagnostic) := rfl
      unfold task NewRead ReadDenial at push
      cases e : p.batch_denial <;> cases mode : p.partial <;>
        simp [e,mode] at push <;>
        simp [body,Pending.row_index_loop.body,stop,e,mode,Handler.statusClone,fresh,taskNew,push,packed]
  let z : Std.Usize := ⟨0,by decide⟩
  obtain ⟨i,state,run,ok⟩ := scan (LoopBound.steps z) z (Nat.zero_le _)
    (fun _ lt => (Nat.not_lt_zero _ lt).elim) (by simp [LoopBound.steps,z,p.tasks.bound])
  have found : Pending.row_index_loop p n denial z = .ok (packed i state) := run
  refine of_total ⟨(i,state),?_,ok⟩ (fun _ _ => Placement.unique)
  rw [Pending.row_index,found,bind_ok];rfl

#print axioms row_index
end AuthzProof.Enforcement
