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

/-- A task that can still take more needs reads the row. Those before `open` have finished. -/
def AtRow (p : Pending) (n : name.Name) (i : Nat) :=
  p.«open».val ≤ i ∧ ∃ t, p.tasks.val[i]? = some t ∧ Reads n t

/-- The tasks that can take more needs are among those there are. -/
def Opened (p : Pending) := p.«open».val ≤ p.tasks.val.length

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
  obtain ⟨_,_,seen,_⟩ := h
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

theorem Placement.grows {p n denial out} (h : Placement p n denial out) : p.tasks.val.length ≤ out.2.tasks.val.length := by
  rcases h.2 with ⟨_,same⟩ | ⟨_,ts,eq,same⟩ <;> simp [same]
  simp [eq]

theorem Placement.read {p n denial out} (h : Placement p n denial out) :
    ∃ t d, out.2.tasks.val[out.1.val]? = some t ∧ t.work = .Read d ∧ d.target.path = n.path := by
  rcases h.2 with ⟨⟨_,t,seen,d,work,eq⟩,same⟩ | ⟨last,ts,eq,same⟩
  · exact ⟨t,d,by rw [same];exact seen,work,eq⟩
  refine ⟨NewRead p n denial,PointCheck.Empty n,?_,rfl,rfl⟩
  simp only [same,last,eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem reads_row (t : server.flow.Task) (n : name.Name) : Grants.Tests (server.flow.reads_row t n) (Reads n t) := by
  unfold server.flow.reads_row Reads
  cases t.work <;> first
    | exact ⟨_, nameEquality _ _, by simp⟩
    | exact ⟨false, rfl, by simp⟩

/-- The first task from `o` on that reads the row, or one past the last when none does. -/
def FirstReading (ts : List server.flow.Task) (o : Nat) (n : name.Name) (i : Nat) : Prop :=
  (∀ j < i, o ≤ j → ∀ t, ts[j]? = some t → ¬ Reads n t) ∧ ((o ≤ i ∧ ∃ t, ts[i]? = some t ∧ Reads n t) ∨ i = max o ts.length)

theorem FirstReading.unique {ts o n i j} (a : FirstReading ts o n i) (b : FirstReading ts o n j) : i = j := by
  have ordered {i j} (a : FirstReading ts o n i) (b : FirstReading ts o n j) : j ≤ i := by
    rcases a.2 with ⟨le, t, seen, hit⟩ | rfl
    · exact Nat.le_of_not_gt fun lt => b.1 _ lt le t seen hit
    rcases b.2 with ⟨_, t, seen, _⟩ | rfl
    · exact Nat.le_trans (Nat.le_of_lt (List.getElem?_eq_some_iff.mp seen).1) (Nat.le_max_right _ _)
    · exact Nat.le_refl _
  exact Nat.le_antisymm (ordered b a) (ordered a b)

private theorem reading_step (ts : Slice server.flow.Task) (n : name.Name) (i next : Std.Usize)
    (lt : i.val < ts.val.length) (inc : next.val = i.val + 1) :
    let step := server.flow.first_reading_loop.body ts n i
    (Reads n ts.val[i.val] ∧ step = .ok (.done i)) ∨ (¬ Reads n ts.val[i.val] ∧ step = .ok (.cont next)) := by
  have test : i < Slice.len ts := by change i.val < (Slice.len ts).val; simpa
  obtain ⟨b, run, means⟩ := reads_row ts.val[i.val] n
  simp only [server.flow.first_reading_loop.body, test, ite_true, Slice.index_usize_of_lt ts i lt, bind_ok, run,
    advance_known i next inc, ← means]
  cases b <;> simp

theorem first_reading (ts : Slice server.flow.Task) (o : Std.Usize) (n : name.Name) :
    Gives Eq (server.flow.first_reading ts o n) (fun i => FirstReading ts.val o.val n i.val) := by
  have scan : ∀ (fuel : Nat) (i : Std.Usize), o.val ≤ i.val → i.val ≤ max o.val ts.val.length →
      (∀ j < i.val, o.val ≤ j → ∀ t, ts.val[j]? = some t → ¬ Reads n t) → ts.val.length - i.val < fuel →
      ∃ index, iterate (server.flow.first_reading_loop.body ts n) fuel i = .ok index ∧
        FirstReading ts.val o.val n index.val := by
    intro fuel
    induction fuel with
    | zero => intros; omega
    | succ fuel ih =>
      intro i from_ le earlier budget
      by_cases more : i.val < ts.val.length
      · let next : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt more ts.bound⟩
        rcases reading_step ts n i next more rfl with ⟨hit,done⟩ | ⟨miss,go⟩
        · exact ⟨i,iterate_done done,earlier,.inl ⟨from_,_,List.getElem?_eq_getElem more,hit⟩⟩
        rw [iterate_step go]
        refine ih next (Nat.le_succ_of_le from_) (Nat.le_trans more (Nat.le_max_right _ _)) (fun j lt past t seen => ?_) (by dsimp [next];omega)
        change j < i.val + 1 at lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
        · exact earlier j before past t seen
        · cases Option.some.inj ((List.getElem?_eq_getElem more).symm.trans seen); exact miss
      have stop : ¬ i < Slice.len ts := by change ¬ i.val < (Slice.len ts).val; simpa using more
      exact ⟨i,iterate_done (by simp only [server.flow.first_reading_loop.body, stop, ite_false]),earlier,
        .inr (by omega)⟩
  exact of_total (scan (LoopBound.steps o) o (Nat.le_refl _) (Nat.le_max_left _ _) (fun _ lt le => (Nat.not_lt_of_ge le lt).elim)
    (by have := ts.bound;have := o.bound;simp only [LoopBound.steps];omega)) (fun _ _ a b => UScalar.val_inj (a.unique b))

theorem row_index (p : Pending) (n : name.Name) (denial : server.Status)
    (space : p.tasks.val.length + 1 < UScalarTy.Usize.size) (opened : Opened p) :
    Gives Eq (Pending.row_index p n denial) (Placement p n denial) := by
  obtain ⟨i, _, run, rfl, spec⟩ := first_reading p.tasks p.«open» n
  have first := (spec i).mpr rfl
  have earlier : ∀ j < i.val, ¬ AtRow p n j := fun j lt ⟨past, t, seen, hit⟩ => first.1 j lt past t seen hit
  unfold Opened at opened
  unfold Pending.row_index
  simp only [alloc.vec.Vec.deref_eq, run, bind_ok]
  by_cases more : i.val < p.tasks.val.length
  · have test : i < alloc.vec.Vec.len p.tasks := ShapeBound.below.mpr more
    have hit : AtRow p n i.val := first.2.resolve_right (by omega)
    simp only [test, ite_true]
    exact of_total ⟨(i, p), rfl, earlier, .inl ⟨hit, rfl⟩⟩ (fun _ _ => Placement.unique)
  have stop : ¬ i < alloc.vec.Vec.len p.tasks := mt ShapeBound.below.mp more
  have last : i.val = p.tasks.val.length := (first.2.resolve_left fun ⟨_, _, seen, _⟩ =>
    more (List.getElem?_eq_some_iff.mp seen).1).trans (Nat.max_eq_right opened)
  let task := NewRead p n denial
  let ts : Tasks := ⟨p.tasks.val ++ [task],by simpa using space⟩
  have push : alloc.vec.Vec.push p.tasks task = .ok ts := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
  refine of_total ⟨(i, {p with tasks := ts}), ?_, earlier, .inr ⟨last, ts, rfl, rfl⟩⟩ (fun _ _ => Placement.unique)
  have fresh : server.point.Demand.new n = .ok (PointCheck.Empty n) := by
    simp [server.point.Demand.new,PointCheck.Empty,nameClone]
  have taskNew (work diagnostic) : server.flow.Task.new work diagnostic = .ok (TaskFor work diagnostic) := rfl
  unfold task NewRead ReadDenial at push
  cases e : p.batch_denial <;> cases mode : p.partial <;>
    simp [e,mode] at push <;>
    simp [stop,Handler.statusClone,fresh,taskNew,push]

#print axioms row_index
end AuthzProof.Enforcement
