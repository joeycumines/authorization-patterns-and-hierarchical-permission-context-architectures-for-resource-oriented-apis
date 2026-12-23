module
public import AuthzProof.RowPlacement
public import AuthzProof.Action

/-! §4.3. A shared demand cannot grow like the product of the number
    of checks and the number of grants. Each predicate name and each
    fallible source occupies at most one slot per physical observation. -/
@[expose] public section
open Aeneas.Bounded authz server.flow server.point
namespace AuthzProof.Enforcement
open Demands

structure Drawn (pool xs : List α) : Prop where
  subset : xs ⊆ pool
  distinct : xs.Nodup

theorem Drawn.add {pool xs : List α} {x} (h : Drawn pool xs) (mem : x ∈ pool) (fresh : x ∉ xs) :
    Drawn pool (xs ++ [x]) := by
  refine ⟨?_,List.nodup_append.mpr ⟨h.distinct,by simp,?_⟩⟩
  · intro y hy
    rcases List.mem_append.mp hy with old | added
    · exact h.subset old
    cases List.mem_singleton.mp added;exact mem
  · intro a ha b hb same
    cases List.mem_singleton.mp hb;cases same;exact fresh ha

theorem Drawn.bound {pool xs : List α} (h : Drawn pool xs) : xs.length ≤ pool.length :=
  List.Nodup.length_le_of_subset h.distinct h.subset

structure Collected (a : server.Authority) (d : Demand) : Prop where
  names : Drawn (a.rules.val.filterMap (·.predicate)) d.predicates.val
  slots : Drawn (a.rules.val.map (·.source)) (d.evaluations.val.map (·.rule.source))

theorem Collected.start (a : server.Authority) (n : name.Name) : Collected a (PointCheck.Empty n) :=
  ⟨⟨by simp [PointCheck.Empty],by simp [PointCheck.Empty]⟩,
   ⟨by simp [PointCheck.Empty],by simp [PointCheck.Empty]⟩⟩

theorem Collected.step {a d r k w} (initial : Collected a d) (mem : r ∈ a.rules.val)
    (contribution : Contributes a.subject a.revision k d r w) : Collected a w := by
  rcases contribution with ⟨_,_,ps,es⟩ | ⟨_,same⟩
  · constructor
    · unfold Names at ps
      cases eq : r.predicate <;> rw [eq] at ps
      case none => rw [ps];exact initial.names
      dsimp only at ps
      split at ps
      · rw [ps];exact initial.names
      rw [ps]
      exact initial.names.add (List.mem_filterMap.mpr ⟨_,mem,eq⟩) (by assumption)
    rcases es with ⟨⟨_,newSlot⟩,eq⟩ | ⟨_,eq⟩
    · rw [eq,List.map_append,List.map_singleton]
      exact initial.slots.add (List.mem_map_of_mem mem) (by simpa [Seen] using newSlot)
    rw [eq];exact initial.slots
  rw [same];exact initial

theorem Collected.extend {a d k w} (initial : Collected a d)
    (req : Requires a.subject a.revision k d a.rules.val w) : Collected a w := by
  suffices aux : ∀ rs, rs ⊆ a.rules.val → ∀ v, Collected a v →
      Requires a.subject a.revision k v rs w → Collected a w from
    aux _ (List.Subset.refl _) d initial req
  intro rs
  induction rs with
  | nil => intro _ _ ok h; cases h;exact ok
  | cons r rs ih =>
    intro sub v ok h
    cases h with
    | cons step tail =>
      exact ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
        _ (ok.step (sub List.mem_cons_self) step) tail

theorem Collected.space {a d} (initial : Collected a d)
    (rules : a.rules.val.length ≤ Storage.userEnd) :
    d.predicates.val.length + a.rules.val.length < UScalarTy.Usize.size ∧
    d.evaluations.val.length + a.rules.val.length < UScalarTy.Usize.size := by
  have names := Nat.le_trans initial.names.bound (List.length_filterMap_le ..)
  have slots := initial.slots.bound
  rw [List.length_map,List.length_map] at slots
  have cap : Storage.userEnd + Storage.userEnd < UScalarTy.Usize.size := by decide
  omega

structure Queued (a : server.Authority) (slots cost : Nat) (t : server.flow.Task) : Prop where
  valid : TaskSlots slots t
  count : t.needs.val.length ≤ cost
  demand : ∀ d, t.work = .Read d → Collected a d

structure Queue (a : server.Authority) (slots cost : Nat) (tasks : Tasks) : Prop where
  size : tasks.val.length ≤ cost
  all : ∀ t ∈ tasks.val, Queued a slots cost t

theorem Queue.empty (a : server.Authority) (n cost : Nat) :
    Queue a n cost (alloc.vec.Vec.new _) := ⟨Nat.zero_le _,by simp⟩

theorem Queued.more {a n m v w t} (h : Queued a n v t) (slots : n ≤ m) (budget : v ≤ w) :
    Queued a m w t := by
  refine ⟨⟨?_,?_,h.valid.named⟩,Nat.le_trans h.count budget,h.demand⟩
  · exact fun need mem i hi => Nat.lt_of_lt_of_le (h.valid.needs need mem i hi) slots
  exact fun p id ps item eq i hi => Nat.lt_of_lt_of_le (h.valid.destination p id ps item eq i hi) slots

theorem Queue.more {a n m v w ts} (h : Queue a n v ts) (slots : n ≤ m) (budget : v ≤ w) :
    Queue a m w ts := ⟨Nat.le_trans h.size budget,fun t mem => (h.all t mem).more slots budget⟩

theorem Queue.add {a n cost ts t ys} (q : Queue a n cost ts) (extra : Queued a n (cost+1) t)
    (eq : (ys : Tasks).val = ts.val ++ [t]) : Queue a n (cost+1) ys := by
  refine ⟨by rw [eq,List.length_append,List.length_singleton];exact Nat.succ_le_succ q.size,?_⟩
  intro task mem
  rw [eq] at mem
  rcases List.mem_append.mp mem with old | added
  · exact (q.all task old).more (Nat.le_refl _) (Nat.le_succ _)
  cases List.mem_singleton.mp added;exact extra

theorem Queue.row {a n cost p target diagnostic out}
    (q : Queue a n cost p.tasks) (placement : Placement p target diagnostic out) :
    Queue a n (cost+1) out.2.tasks ∧
      (∀ t ∈ out.2.tasks.val, t.needs.val.length ≤ cost) ∧
      out.2 = {p with tasks := out.2.tasks} := by
  rcases placement.2 with ⟨_,same⟩ | ⟨_,ts,eq,same⟩
  · rw [same]
    exact ⟨q.more (Nat.le_refl _) (Nat.le_succ _),fun t mem => (q.all t mem).count,rfl⟩
  rw [same]
  have extra : Queued a n 0 (NewRead p target diagnostic) :=
    ⟨⟨by simp [NewRead,TaskFor],by simp [NewRead,TaskFor],by simp [NewRead,TaskFor]⟩,Nat.le_refl _,
      by intro d h;cases h;exact Collected.start _ _⟩
  refine ⟨q.add (extra.more (Nat.le_refl _) (Nat.zero_le _)) eq,?_,rfl⟩
  intro t mem
  change t ∈ ts.val at mem
  rw [eq] at mem
  rcases List.mem_append.mp mem with old | last
  · exact (q.all t old).count
  cases List.mem_singleton.mp last
  exact Nat.zero_le _

theorem Queue.attach {a n cost p target diagnostic out t d k next need needs}
    (q : Queue a n cost p.tasks) (placement : Placement p target diagnostic out)
    (atSlot : out.2.tasks.val[out.1.val]? = some t) (read : t.work = .Read d)
    (req : Requires a.subject a.revision k d a.rules.val next) (slot : InSlot n need.item)
    (added : (needs : Slice Need).val = t.needs.val ++ [need]) :
    Queue a n (cost+1) (out.2.tasks.set out.1 {t with work := .Read next, needs}) := by
  obtain ⟨prior,bound,_⟩ := q.row placement
  refine ⟨by simpa using prior.size,?_⟩
  intro task mem
  rw [Slice.set_val] at mem
  rcases List.mem_or_eq_of_mem_set mem with old | eq
  · exact prior.all task old
  subst task
  have prev := prior.all t (List.mem_of_getElem? atSlot)
  refine ⟨⟨?_,by simp,by simp⟩,?_,?_⟩
  · intro x hx
    change x ∈ needs.val at hx
    rw [added] at hx
    rcases List.mem_append.mp hx with old | last
    · exact prev.valid.needs _ old
    cases List.mem_singleton.mp last;exact slot
  · change needs.val.length ≤ cost+1
    rw [added,List.length_append,List.length_singleton]
    exact Nat.succ_le_succ (bound t (List.mem_of_getElem? atSlot))
  · intro current eq
    cases eq; exact (prev.demand d read).extend req

#print axioms Queue.attach
end AuthzProof.Enforcement
