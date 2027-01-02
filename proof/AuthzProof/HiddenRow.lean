module
public import AuthzProof.Resume

/-! §4.3. A row the caller may not see and no row at all must get the same status in every field. `resume` gives each
answer as a relation of the evidence, but does not compare two.

Where a requirement on the addressed name keeps absence from the caller, that is a cause of the verdict before any row is
read, and no cause found on the row itself comes before it. `unseen_row` compares any two reports on such a name that
refuse the caller: no row, a row outside the addressed collection, or a row with any facts. The library returns the same
step for all of them, so nothing it says or asks for later can tell them apart either. `refused_row` also covers a write
that creates what is not there and so has no absence to report, and a name that led where the caller may not see: there
every row that a requirement does not pass is answered alike. `unmatched_row` and `crowded_row` compare what a wildcard or
a secondary key can match. -/

@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives Grants

/-! ## Marking slots in any order -/

section Folding
variable {σ ι : Type} {f : σ → ι → σ}

private theorem swap (comm : ∀ s a b, f (f s a) b = f (f s b) a) (a : ι) :
    ∀ l s, List.foldl f (f s a) l = f (List.foldl f s l) a
  | [], _ => rfl
  | b :: l, s => by simp only [List.foldl_cons, comm s a b]; exact swap comm a l _

private theorem absorb (comm : ∀ s a b, f (f s a) b = f (f s b) a) (idem : ∀ s a, f (f s a) a = f s a) {a : ι} :
    ∀ l s, a ∈ l → List.foldl f (f s a) l = List.foldl f s l
  | b :: l, s, mem => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [idem]
    · rw [comm s a b]; exact absorb comm idem l _ mem

private theorem again (comm : ∀ s a b, f (f s a) b = f (f s b) a) (idem : ∀ s a, f (f s a) a = f s a) {m : List ι} :
    ∀ l s, (∀ x ∈ l, x ∈ m) → List.foldl f (List.foldl f s l) m = List.foldl f s m
  | [], _, _ => rfl
  | a :: l, s, sub => by
    simp only [List.foldl_cons]
    rw [again comm idem l _ (fun x h => sub x (.tail _ h)), absorb comm idem m s (sub a (.head _))]

private theorem turn (comm : ∀ s a b, f (f s a) b = f (f s b) a) (m : List ι) :
    ∀ l s, List.foldl f (List.foldl f s l) m = List.foldl f (List.foldl f s m) l
  | [], _ => rfl
  | a :: l, s => by simp only [List.foldl_cons]; rw [turn comm m l, swap comm]

/-- Where repeats and order make no difference, only what is marked does. -/
private theorem marked (comm : ∀ s a b, f (f s a) b = f (f s b) a) (idem : ∀ s a, f (f s a) a = f s a) {l m : List ι}
    (same : ∀ x, x ∈ l ↔ x ∈ m) (s : σ) : List.foldl f s l = List.foldl f s m := by
  rw [← again comm idem l s (m := m) (fun x h => (same x).mp h), turn comm,
    again comm idem m s (fun x h => (same x).mpr h)]

end Folding

/-! ## A refusal that has its reason -/

/-- Once absence is kept from the caller, only another requirement that keeps it can be reported instead. -/
theorem Undisclosed.with_other {v : Verdict} (h : Undisclosed v) {group : Std.U8} (other : group ≠ UNDISCLOSED) (order denial) :
    v.with group order denial = v := by
  obtain ⟨c, first, own⟩ := h
  have no : ¬ Yields v group order := by
    unfold Yields
    rw [first]
    rintro (lt | ⟨same, _⟩)
    · rw [own] at lt; exact Nat.not_lt_zero _ lt
    · exact other (same.trans own)
  unfold Verdict.with
  rw [ite_eq_right no]

theorem Undisclosed.with {v : Verdict} (h : Undisclosed v) (group order denial) : Undisclosed (v.with group order denial) := by
  by_cases own : group = UNDISCLOSED
  · unfold Verdict.with
    split
    · exact ⟨_, rfl, own⟩
    · exact h
  · rw [h.with_other own]; exact h

theorem Undisclosed.explained {p : Pending} {x} (h : Undisclosed (VerdictOf p x)) (item group order denial) :
    Undisclosed (VerdictOf (Explained p item group order denial) x) := by
  unfold Explained
  rcases with_verdict_of p ((VerdictOf p item).with group order denial) item x with e | ⟨rfl, e⟩ <;> rw [e]
  · exact h
  · exact h.with ..

theorem Undisclosed.refused {p : Pending} {x} (h : Undisclosed (VerdictOf p x)) (item) : Undisclosed (VerdictOf (RefuseNow p item) x) := by
  unfold RefuseNow
  rcases with_verdict_of (Deferring p item) {VerdictOf p item with refused := true} item x with e | ⟨rfl, e⟩ <;> rw [e]
  · rw [deferring_verdict]; exact h
  · exact h

/-- A verdict with the same cause keeps the absence as it was. -/
theorem Undisclosed.decided {p : Pending} {x} (h : Undisclosed (VerdictOf p x)) {v : Verdict} {item} (same : v.first = (VerdictOf p item).first) :
    Undisclosed (VerdictOf (Decided p v item) x) := by
  rcases decided_of p v item x with e | ⟨rfl, e⟩ <;> rw [e]
  · exact h
  · unfold Undisclosed; rw [same]; exact h

private theorem in_place {p : Pending} {i : Std.Usize} (h : Undisclosed (VerdictOf p (some i))) :
    {p with verdicts := p.verdicts.set i (VerdictOf p (some i))} = p := by
  have lt : i.val < p.verdicts.val.length := by
    refine Nat.lt_of_not_le fun le => ?_
    obtain ⟨c, first, _⟩ := h
    unfold VerdictOf at first
    dsimp only at first
    rw [List.getElem?_eq_none le] at first
    cases first
  have same : p.verdicts.set i (VerdictOf p (some i)) = p.verdicts := Slice.val_inj (by
    rw [Slice.set_val]
    unfold VerdictOf
    dsimp only
    rw [List.getElem?_eq_getElem lt, Option.getD_some, List.set_getElem_self])
  rw [same]

/-- In partial mode the slot of a refused item shows its reason, or the operation's fallback if any. -/
private def paint (mode : Bool) (fb : Option server.Status) (reason : Option server.Status) (i : Std.Usize) (s : Slice (Option server.Status)) : Slice (Option server.Status) :=
  match mode, reason with
  | true, some denial => s.set i (some (fb.getD denial))
  | _, _ => s

private theorem shown_form (p : Pending) (i : Std.Usize) :
    Shown p i = {p with statuses := paint p.partial (OperationFallback p) (VerdictOf p (some i)).said i p.statuses} := by
  unfold Shown
  split
  · rename_i mode said; rw [mode, said]; rfl
  · rename_i none_
    have same : paint p.partial (OperationFallback p) (VerdictOf p (some i)).said i p.statuses = p.statuses := by
      unfold paint; split
      · rename_i mode said; exact (none_ _ mode said).elim
      · rfl
    rw [same]

private theorem paint_twice (mode fb reason i s) : paint mode fb reason i (paint mode fb reason i s) = paint mode fb reason i s := by
  cases mode <;> cases reason <;> first | rfl | exact Slice.val_inj (by simp [paint])

private theorem paint_comm (mode fb r r' s) {i j : Std.Usize} (apart : i.val ≠ j.val) :
    paint mode fb r i (paint mode fb r' j s) = paint mode fb r' j (paint mode fb r i s) := by
  cases mode with
  | false => rfl
  | true => cases r <;> cases r' <;> first | rfl | exact Slice.val_inj (by simp [paint, List.set_comm _ _ apart])

private def refusing (p : Pending) (i : Std.Usize) : Verdict := {VerdictOf p (some i) with refused := true}

private theorem set_of (p : Pending) (i j : Std.Usize) (v : Verdict) : VerdictOf {p with verdicts := p.verdicts.set i v} (some j) =
    if i = j ∧ i.val < p.verdicts.val.length then v else VerdictOf p (some j) := by
  unfold VerdictOf
  dsimp only
  rw [Slice.set_val]
  by_cases same : i = j
  · subst same
    by_cases lt : i.val < p.verdicts.val.length
    · rw [List.getElem?_set_self lt, ite_eq_left ⟨rfl, lt⟩]; rfl
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt lt), ite_eq_right (fun h => lt h.2)]
  · rw [List.getElem?_set_ne (fun e => same (UScalar.val_inj e)), ite_eq_right (fun h => same h.1)]

private theorem outside {p : Pending} {i : Std.Usize} (out : ¬ i.val < p.verdicts.val.length) : VerdictOf p (some i) = NoVerdict := by
  unfold VerdictOf; dsimp only; rw [List.getElem?_eq_none (Nat.le_of_not_lt out)]; rfl

private theorem refuse_form (p : Pending) (i : Std.Usize) : RefuseNow p (some i) = {p with
    verdicts := p.verdicts.set i (refusing p i)
    statuses := paint p.partial (OperationFallback p) (VerdictOf p (some i)).reason i p.statuses
    refuse_after := if p.partial then p.refuse_after else some p.outer} := by
  have said : (VerdictOf {p with verdicts := p.verdicts.set i (refusing p i)} (some i)).said = (VerdictOf p (some i)).reason := by
    rw [set_of]
    split
    · rfl
    · rename_i out; rw [outside fun lt => out ⟨rfl, lt⟩]; rfl
  have deferred : Deferring p (some i) = {p with refuse_after := if p.partial then p.refuse_after else some p.outer} := by
    unfold Deferring; dsimp only
    split <;> rfl
  unfold RefuseNow WithVerdict
  dsimp only
  rw [shown_form, deferred]
  exact congrArg (fun r => ({p with verdicts := p.verdicts.set i (refusing p i), statuses := paint p.partial (OperationFallback p) r i p.statuses, refuse_after := if p.partial then p.refuse_after else some p.outer} : Pending)) said

private theorem refused_verdict (p : Pending) (i : Std.Usize) : VerdictOf (RefuseNow p (some i)) (some i) =
    if i = i ∧ i.val < p.verdicts.val.length then refusing p i else VerdictOf p (some i) := by
  rw [refuse_form]; exact set_of p i i _

/-- Applying a refusal again changes nothing, nor does the order of two. -/
theorem refuse_again (p : Pending) (item) : RefuseNow (RefuseNow p item) item = RefuseNow p item := by
  cases item with
  | none => rfl
  | some i =>
    have own := refused_verdict p i
    have reason : (VerdictOf (RefuseNow p (some i)) (some i)).reason = (VerdictOf p (some i)).reason := by rw [own]; split <;> rfl
    have verdicts : p.verdicts.set i (refusing (RefuseNow p (some i)) i) = p.verdicts.set i (refusing p i) := by
      unfold refusing; rw [own]; split <;> rfl
    have fb : OperationFallback (RefuseNow p (some i)) = OperationFallback p := by rw [refuse_form]; rfl
    rw [refuse_form (RefuseNow p (some i)), fb, reason]
    rw [refuse_form] at verdicts ⊢
    dsimp only
    rw [paint_twice]
    have set2 : (p.verdicts.set i (refusing p i)).set i (refusing (RefuseNow p (some i)) i) = p.verdicts.set i (refusing p i) := by
      rw [show (p.verdicts.set i (refusing p i)).set i (refusing (RefuseNow p (some i)) i) = p.verdicts.set i (refusing (RefuseNow p (some i)) i) from Slice.val_inj (by simp)]
      rw [refuse_form]; exact verdicts
    rw [refuse_form] at set2
    rw [set2]
    cases p.partial <;> rfl

theorem refuse_order (p : Pending) (a b) : RefuseNow (RefuseNow p a) b = RefuseNow (RefuseNow p b) a := by
  cases a with
  | none => cases b with
    | none => rfl
    | some j => rw [refuse_form, refuse_form]; rfl
  | some i => cases b with
    | none => rw [refuse_form, refuse_form]; rfl
    | some j =>
      by_cases same : i = j
      · rw [same]
      have ne : i.val ≠ j.val := fun e => same (UScalar.val_inj e)
      have left : VerdictOf (RefuseNow p (some i)) (some j) = VerdictOf p (some j) := by
        rw [refuse_form]; exact (set_of p i j _).trans (ite_eq_right fun h => same h.1)
      have right : VerdictOf (RefuseNow p (some j)) (some i) = VerdictOf p (some i) := by
        rw [refuse_form]; exact (set_of p j i _).trans (ite_eq_right fun h => same h.1.symm)
      have fbi : OperationFallback (RefuseNow p (some i)) = OperationFallback p := by rw [refuse_form]; rfl
      have fbj : OperationFallback (RefuseNow p (some j)) = OperationFallback p := by rw [refuse_form]; rfl
      rw [refuse_form (RefuseNow p (some i)) j, refuse_form (RefuseNow p (some j)) i, fbi, fbj]
      unfold refusing
      rw [left, right, refuse_form, refuse_form]
      dsimp only
      rw [paint_comm _ _ _ _ _ ne]
      have verdicts : (p.verdicts.set i (refusing p i)).set j (refusing p j) = (p.verdicts.set j (refusing p j)).set i (refusing p i) :=
        Slice.val_inj (by simp [List.set_comm _ _ ne])
      unfold refusing at verdicts ⊢
      rw [verdicts]

/-- **The refusal says what it would have said.** A cause found once absence is kept from the caller changes no refusal. -/
theorem refuse_settled {p : Pending} {item} (h : Undisclosed (VerdictOf p item)) {group : Std.U8} (other : group ≠ UNDISCLOSED) (order denial) :
    RefuseNow (Explained p item group order denial) item = RefuseNow p item := by
  unfold Explained
  rw [h.with_other other]
  cases item with
  | none => rfl
  | some i =>
    unfold WithVerdict
    dsimp only
    have fb : OperationFallback (Shown p i) = OperationFallback p := by rw [shown_form]; rfl
    rw [in_place h, refuse_form, refuse_form, fb, show refusing (Shown p i) i = refusing p i by unfold refusing; rw [shown_verdict], shown_verdict, shown_form]
    dsimp only
    congr 1
    cases p.partial with
    | false => rfl
    | true =>
      unfold Verdict.said
      split
      · exact paint_twice ..
      · rfl

/-! ## A row that counts as absent -/

private theorem one_pick {α : Type} {P : Prop} {Q R : α → Prop} (one : ∀ {x y}, Q x → Q y → x = y) (two : ∀ {x y}, R x → R y → x = y) {x y}
    (h : Pick P Q R x) (g : Pick P Q R y) : x = y := by
  rcases h with ⟨c, h⟩ | ⟨c, h⟩ <;> rcases g with ⟨c', g⟩ | ⟨c', g⟩
  · exact one h g
  · exact absurd c c'
  · exact absurd c' c
  · exact two h g

theorem Loses.unique {p : Pending} {item addressed q r} (h : Loses p item addressed q) (g : Loses p item addressed r) : q = r := by
  have same {s x y : Pending} (a : x = s) (b : y = s) : x = y := a.trans b.symm
  refine one_pick same (fun h g => ?_) h g
  unfold Lacks at h g
  cases item with
  | none => exact one_pick same same h g
  | some i =>
    unfold AbsentAt AbsentItem at h g
    cases hfb : OperationFallback (MissNow p (some i)) with
    | some fb => rw [hfb] at h g; exact same h g
    | none => rw [hfb] at h g; exact one_pick same (one_pick same same) h g

/-- An absence never changes what keeps it from the caller. -/
theorem Undisclosed.lost {p q : Pending} {item addressed x} (h : Undisclosed (VerdictOf p x)) (l : Loses p item addressed q) :
    Undisclosed (VerdictOf q x) := by
  rcases l with ⟨_, rfl⟩ | ⟨_, l⟩
  · exact h.refused _
  have missed : Undisclosed (VerdictOf (MissNow p item) x) := h.decided rfl
  unfold Lacks at l
  generalize MissNow p item = r at l missed
  cases item with
  | none =>
    rcases l with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact missed
    · cases x <;> exact missed
  | some i =>
    unfold AbsentAt AbsentItem at l
    cases hfb : OperationFallback r with
    | some fb => rw [hfb] at l; cases l; cases x <;> exact missed
    | none => rw [hfb] at l; rcases l with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> cases x <;> exact missed

/-! ## Two reports on one name -/

/-- The absence of this requirement's row is kept from the caller, and the row can only refuse the item. -/
structure Secret (p : Pending) (n : Need) : Prop where
  kept : Undisclosed (VerdictOf p n.item)
  later : n.group ≠ UNDISCLOSED
  decides : n.role ≠ .Witness
  own : n.disclose = true ∨ n.role = .Hidden → n.addressed = true

theorem Secret.refused {p n} (h : Secret p n) (item) : Secret (RefuseNow p item) n := ⟨h.kept.refused item, h.later, h.decides, h.own⟩

/-- A call that is invalid, or names something else that the caller may not see, also needs rows only to be there. Each
    comes after a requirement on that row which refuses the same call or item. -/
def AfterRefusal (p : Pending) (row : server.Observation) (known : Need → Prop) (ns : List Need) : Prop :=
  ∀ front n back, ns = front ++ n :: back → n.role = .Subject → ∃ m ∈ front, known m ∧ m.item = n.item ∧ ¬ Passes p m.key row

/-- Every item this row decides, it refuses. -/
structure Unseen (p : Pending) (ns : List Need) (row : server.Observation) : Prop where
  refuses : ∀ n ∈ ns, n.role ≠ .Subject → ∃ m ∈ ns, m.role ≠ .Subject ∧ m.item = n.item ∧ ¬ Passes p m.key row
  first : AfterRefusal p row (·.role ≠ .Subject) ns

private theorem Stopped.refused {p : Pending} {x} (h : Stopped p x) (item) : Stopped (RefuseNow p item) x := by
  unfold RefuseNow Stopped
  rcases with_verdict_of (Deferring p item) {VerdictOf p item with refused := true} item x with e | ⟨rfl, e⟩ <;> rw [e]
  rw [deferring_verdict]; exact h

private theorem Stopped.decided {p : Pending} {x} (h : Stopped p x) {v : Verdict} {item} (same : (VerdictOf p item).refused = true → v.refused = true) :
    Stopped (Decided p v item) x := by
  unfold Stopped
  rcases decided_of p v item x with e | ⟨rfl, e⟩ <;> rw [e]
  · exact h
  · exact same h

private theorem Stopped.lost {p q : Pending} {item addressed x} (h : Stopped p x) (l : Loses p item addressed q) : Stopped q x := by
  rcases l with ⟨_, rfl⟩ | ⟨_, l⟩
  · exact h.refused _
  have missed : Stopped (MissNow p item) x := h.decided fun r => by simp [Verdict.missed, r]
  unfold Lacks at l
  generalize MissNow p item = r at l missed
  cases item with
  | none =>
    rcases l with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact missed
    · cases x <;> exact missed
  | some i =>
    unfold AbsentAt AbsentItem at l
    cases hfb : OperationFallback r with
    | some fb => rw [hfb] at l; cases l; cases x <;> exact missed
    | none => rw [hfb] at l; rcases l with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> cases x <;> exact missed

private theorem Stopped.noted {p : Pending} {x} (h : Stopped p x) (n : Need) : Stopped (Noted p n) x := by
  unfold Noted Explained Stopped
  rcases with_verdict_of p ((VerdictOf p n.item).with n.group n.order n.denial) n.item x with e | ⟨rfl, e⟩ <;> rw [e]
  · exact h
  · unfold Verdict.with; split <;> exact h

private theorem stops {p : Pending} {item} (slot : InSlot p.verdicts.val.length item) : Stopped (RefuseNow p item) item := by
  cases item with
  | none => rfl
  | some i => unfold Stopped; rw [refused_verdict, ite_eq_left ⟨rfl, slot i rfl⟩]; rfl

private theorem Undisclosed.slot {p : Pending} {item} (h : Undisclosed (VerdictOf p item)) : InSlot p.verdicts.val.length item := by
  rintro i rfl
  refine Nat.lt_of_not_le fun out => ?_
  obtain ⟨c, first, _⟩ := h
  rw [outside (Nat.not_lt.mpr out)] at first
  cases first

/-- Nothing that only has to be there is looked for after a refusal. -/
private theorem settled {row absent n p q} (h : ObservesNeed row absent n p q) (role : n.role = .Subject) (stopped : Stopped p n.item) : q = p := by
  rcases h with ⟨_, ⟨⟨_, no⟩, _⟩ | ⟨_, same⟩⟩ | ⟨no, _⟩
  · exact (no stopped).elim
  · exact same
  · exact (no role).elim

private theorem Secret.lost {p : Pending} {n : Need} {row absent q} (h : Secret p n) (requires : n.role ≠ .Subject) (fails : ¬ Passes p n.key row)
    (seen : ObservesNeed row absent n p q) :
    q = RefuseNow p n.item := by
  have refuses (own : n.addressed = true) {r} (lost : Loses p n.item n.addressed r) : r = RefuseNow p n.item := by
    rcases lost with ⟨_, rfl⟩ | ⟨no, _⟩
    · rfl
    · exact (no ⟨own, h.kept⟩).elim
  rcases seen.judges requires with ⟨passes, _⟩ | ⟨_, ⟨hides, lost⟩ | ⟨_, ⟨⟨_, tell, _⟩, ⟨w, _⟩ | ⟨_, lost⟩⟩ | ⟨_, rfl⟩⟩⟩
  · exact (fails passes).elim
  · exact refuses (h.own (.inr hides)) lost
  · exact (h.decides w).elim
  · have addressed := h.own (.inl tell)
    unfold Kept at lost
    rw [ite_eq_right (fun e => by rw [addressed] at e; cases e.1)] at lost
    exact refuses addressed lost
  · unfold Denies Noted
    rw [ite_eq_right h.decides]
    exact refuse_settled h.kept h.later ..

private theorem passes_refused (p : Pending) (item key row) : Passes (RefuseNow p item) key row ↔ Passes p key row := by
  rw [(refused_judged p item).same]; rfl

open Classical in
private noncomputable def refusals (p : Pending) (row : server.Observation) (ns : List Need) : List (Option Std.Usize) :=
  ns.filterMap (fun n => if n.role = .Subject ∨ Passes p n.key row then none else some n.item)

/-- As `AfterRefusal`, in the middle of a walk. -/
private def Ready (p : Pending) (row : server.Observation) (known : Need → Prop) (ns : List Need) : Prop :=
  ∀ front n back, ns = front ++ n :: back → n.role = .Subject → Stopped p n.item ∨ ∃ m ∈ front, known m ∧ m.item = n.item ∧ ¬ Passes p m.key row

private theorem Ready.here {p row known n ns} (h : Ready p row known (n :: ns)) (role : n.role = .Subject) : Stopped p n.item := by
  rcases h [] n ns rfl role with now | ⟨_, no, _⟩
  · exact now
  · cases no

private theorem Ready.next {p q : Pending} {row known n ns} (h : Ready p row known (n :: ns)) (stays : ∀ {x}, Stopped p x → Stopped q x)
    (now : known n → ¬ Passes p n.key row → Stopped q n.item) (same : ∀ key, Passes q key row ↔ Passes p key row) : Ready q row known ns := by
  intro front x back e role
  rcases h (n :: front) x back (by rw [e]; rfl) role with before | ⟨m, mem, can, own, fails⟩
  · exact .inl (stays before)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl (own ▸ now can fails)
    · exact .inr ⟨m, mem, can, own, fun p => fails ((same _).mp p)⟩

private theorem swept {row absent k ns p q} (h : Through (fun _ => ObservesNeed row absent) k ns p q) (secret : ∀ n ∈ ns, n.role ≠ .Subject → Secret p n)
    (ready : Ready p row (·.role ≠ .Subject) ns) : q = List.foldl RefuseNow p (refusals p row ns) := by
  classical
  induction h with
  | nil => rfl
  | @cons i k n ns p r q _ step _ ih =>
    have rest := fun x mx => secret x (List.mem_cons_of_mem n mx)
    by_cases passes : n.role = .Subject ∨ Passes p n.key row
    · have same : r = p := by
        by_cases role : n.role = .Subject
        · exact settled step role (ready.here role)
        rcases step.judges role with ⟨_, e⟩ | ⟨no, _⟩
        · exact e
        · exact (no (passes.resolve_left role)).elim
      subst same
      rw [ih rest (ready.next id (fun can fails => (fails (passes.resolve_left can)).elim) fun _ => Iff.rfl)]
      simp [refusals, passes]
    · have role := fun e => passes (.inl e)
      have mine := secret n List.mem_cons_self role
      have := mine.lost role (fun e => passes (.inr e)) step
      subst this
      rw [ih (fun x mx can => (rest x mx can).refused _)
        (ready.next (fun s => s.refused _) (fun _ _ => stops mine.kept.slot) fun key => passes_refused p n.item key row)]
      have rest : refusals (RefuseNow p n.item) row ns = refusals p row ns := by
        unfold refusals
        exact congrArg (List.filterMap · ns) (funext fun x => by rw [propext (passes_refused p n.item x.key row)])
      rw [rest]
      simp [refusals, passes]

private theorem refusals_mem {p row ns item} : item ∈ refusals p row ns ↔ ∃ n ∈ ns, n.role ≠ .Subject ∧ n.item = item ∧ ¬ Passes p n.key row := by
  classical
  simp only [refusals, List.mem_filterMap]
  constructor
  · rintro ⟨n, mem, h⟩
    split at h
    · cases h
    · rename_i no; exact ⟨n, mem, fun e => no (.inl e), Option.some.inj h, fun e => no (.inr e)⟩
  · rintro ⟨n, mem, role, own, fails⟩; exact ⟨n, mem, by rw [ite_eq_right (fun e => e.elim role fails), own]⟩

/-- Two pieces of evidence that change the state alike get the same step. -/
private theorem same_step {p : Pending} (safe : Resumable p) {a b : Evidence} (repA : EvidenceRepresentation a) (repB : EvidenceRepresentation b)
    (h : ∀ x y, AppliesEvidence p a x → AppliesEvidence p b y → x = y) : Pending.resume p a = Pending.resume p b := by
  obtain ⟨x, _, cx, rfl, lx⟩ := apply_evidence safe a repA
  obtain ⟨y, _, cy, rfl, ly⟩ := apply_evidence safe b repB
  unfold Pending.resume
  rw [cx, cy, h x y ((lx _).mpr rfl) ((ly _).mpr rfl)]

private theorem same_reply {p : Pending} (safe : Resumable p) {t : Task} {demand : server.point.Demand} (current : p.tasks.val[p.cursor.val]? = some t)
    (work : t.work = .Read demand) {a b : server.Observation} (one : a.name.path = b.name.path) (when' : a.revision = b.revision)
    (h : ∀ x y, ObservesRow t a p x → ObservesRow t b p y → x = y) : Pending.resume p (.Row a) = Pending.resume p (.Row b) := by
  refine same_step safe trivial trivial ?_
  rintro x y ⟨s, atTask, hx⟩ ⟨s', atTask', hy⟩
  cases current.symm.trans atTask
  cases current.symm.trans atTask'
  simp only [AppliesFor, work] at hx hy
  rcases hx with ⟨ok, x, hx, rfl⟩ | ⟨no, hx⟩ <;> rcases hy with ⟨ok', y, hy, rfl⟩ | ⟨no', hy⟩
  · rw [h x y hx hy]
  · exact absurd ⟨one ▸ ok.1, when' ▸ ok.2⟩ no'
  · exact absurd ⟨one.symm ▸ ok'.1, when'.symm ▸ ok'.2⟩ no
  · exact hx.trans hy.symm

/-- **A row the caller may not see is answered as no row is.** Take a read of a name whose absence the caller may not
learn. Any two reports on it that refuse the caller, whether of no row, of a row outside the collection or of a row with
any facts, make the library return the same step. -/
theorem unseen_row {p : Pending} (safe : Resumable p) {t : Task} {demand : server.point.Demand}
    (current : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Read demand)
    (secret : ∀ n ∈ t.needs.val, n.role ≠ .Subject → Secret p n) {a b : server.Observation}
    (one : a.name.path = b.name.path) (when' : a.revision = b.revision)
    (hidden : Unseen p t.needs.val a) (hidden' : Unseen p t.needs.val b) :
    Pending.resume p (.Row a) = Pending.resume p (.Row b) := by
  refine same_reply safe current work one when' fun x y hx hy => ?_
  rw [swept hx secret fun f n k e r => .inr (hidden.first f n k e r), swept hy secret fun f n k e r => .inr (hidden'.first f n k e r)]
  refine marked refuse_order refuse_again (fun item => ?_) p
  rw [refusals_mem, refusals_mem]
  exact ⟨fun ⟨n, mem, role, own, _⟩ => (hidden'.refuses n mem role).imp fun m h => ⟨h.1, h.2.1, h.2.2.1.trans own, h.2.2.2⟩,
    fun ⟨n, mem, role, own, _⟩ => (hidden.refuses n mem role).imp fun m h => ⟨h.1, h.2.1, h.2.2.1.trans own, h.2.2.2⟩⟩

/-- This requirement says no more of its row than that it does not pass: the caller may not learn that the row is absent,
the write would create it, or the name led where the caller may not see. -/
def Silent (p : Pending) (n : Need) : Prop := n.role = .Hidden ∨ n.disclose = false ∨ Upserts p n.item ∨ Secret p n

private theorem Silent.moved {p q n} (h : Silent p n) (same : Reported p q) (kept : Undisclosed (VerdictOf p n.item) → Undisclosed (VerdictOf q n.item)) :
    Silent q n := by
  refine h.imp id (Or.imp id (Or.imp (fun up => ?_) fun s => ⟨kept s.kept, s.later, s.decides, s.own⟩))
  rw [same.same]; exact up

private theorem lone {p : Pending} {n : Need} {a b : server.Observation} {x y q r} (requires : n.role ≠ .Subject) (silent : Silent p n) (judged : Passes p n.key a ↔ Passes p n.key b)
    (h : ObservesNeed a x n p q) (g : ObservesNeed b y n p r) :
    q = r ∧ (q = p ∨ q = Denies p n ∨ q = RefuseNow p n.item ∨ Loses p n.item n.addressed q) ∧
      (n.role = .Known → ¬ Passes p n.key a → q = Denies p n ∨ q = RefuseNow p n.item) := by
  have hides {row absent q} (fails : ¬ Passes p n.key row) (role : n.role = .Hidden) (h : ObservesNeed row absent n p q) :
      Loses p n.item n.addressed q := by
    rcases h.judges requires with ⟨passes, _⟩ | ⟨_, ⟨_, h⟩ | ⟨no, _⟩⟩
    · exact (fails passes).elim
    · exact h
    · exact (no role).elim
  have denied {row absent q} (fails : ¬ Passes p n.key row) (known : n.role ≠ .Hidden) (no : ¬ Secret p n)
      (h : ObservesNeed row absent n p q) : q = Denies p n := by
    rcases h.judges requires with ⟨passes, _⟩ | ⟨_, ⟨role, _⟩ | ⟨_, ⟨⟨_, tell, up⟩, _⟩ | ⟨_, e⟩⟩⟩
    · exact (fails passes).elim
    · exact (known role).elim
    · rcases silent with role | shy | create | s
      · exact (known role).elim
      · rw [shy] at tell; cases tell
      · exact (up create).elim
      · exact (no s).elim
    · exact e
  by_cases passes : Passes p n.key a
  · have left : q = p := by
      rcases h.judges requires with ⟨_, e⟩ | ⟨no, _⟩
      · exact e
      · exact (no passes).elim
    have right : r = p := by
      rcases g.judges requires with ⟨_, e⟩ | ⟨no, _⟩
      · exact e
      · exact (no (judged.mp passes)).elim
    exact ⟨left.trans right.symm, .inl left, fun _ no => (no passes).elim⟩
  · have fails := fun h => passes (judged.mpr h)
    by_cases role : n.role = .Hidden
    · have left := hides passes role h
      exact ⟨left.unique (hides fails role g), .inr (.inr (.inr left)), fun e => by rw [role] at e; cases e⟩
    by_cases secret : Secret p n
    · have left := secret.lost requires passes h
      exact ⟨left.trans (secret.lost requires fails g).symm, .inr (.inr (.inl left)), fun _ _ => .inr left⟩
    · have left := denied passes role secret h
      exact ⟨left.trans (denied fails role secret g).symm, .inr (.inl left), fun _ _ => .inl left⟩

private theorem abreast {a b : server.Observation} {x y k ns p q} (h : Through (fun _ => ObservesNeed a x) k ns p q)
    (at_ : ∀ n ∈ ns, Placed p n.item) (ready : Ready p a (·.role = .Known) ns)
    (alike : ∀ n ∈ ns, n.role ≠ .Subject → Silent p n ∧ (Passes p n.key a ↔ Passes p n.key b)) :
    ∀ r, Through (fun _ => ObservesNeed b y) k ns p r → q = r := by
  induction h with
  | nil => intro _ g; cases g; rfl
  | @cons i k n ns p s q _ step _ ih =>
    intro r g
    cases g with
    | cons _ step' rest =>
      have place := at_ n List.mem_cons_self
      by_cases role : n.role = .Subject
      · cases settled step role (ready.here role)
        cases settled step' role (ready.here role)
        exact ih (fun x mx => at_ x (List.mem_cons_of_mem _ mx)) (ready.next id (fun known => by rw [role] at known; cases known) fun _ => Iff.rfl)
          (fun x mx => alike x (List.mem_cons_of_mem _ mx)) r rest
      have here := alike n List.mem_cons_self role
      obtain ⟨rfl, moves, stops_⟩ := lone role here.1 here.2 step step'
      have same : Reported p s := step.reported
      have kept {item} (u : Undisclosed (VerdictOf p item)) : Undisclosed (VerdictOf s item) := by
        rcases moves with rfl | rfl | rfl | lost
        · exact u
        · unfold Denies Noted
          split
          · exact (u.explained ..).decided rfl
          · exact (u.explained ..).refused _
        · exact u.refused _
        · exact u.lost lost
      have passes (key row) : Passes s key row ↔ Passes p key row := by rw [same.same]; rfl
      have stays {x} (h : Stopped p x) : Stopped s x := by
        rcases moves with rfl | rfl | rfl | lost
        · exact h
        · unfold Denies
          split
          · exact (h.noted n).decided fun r => by simp [Verdict.veiled, r]
          · exact (h.noted n).refused _
        · exact h.refused _
        · exact h.lost lost
      have now (known : n.role = .Known) (fails : ¬ Passes p n.key a) : Stopped s n.item := by
        rcases stops_ known fails with rfl | rfl
        · unfold Denies
          rw [ite_eq_right (by rw [known]; nofun)]
          exact stops ((noted_judged p n).placed place).verdict
        · exact stops place.verdict
      refine ih (fun x mx => same.placed (at_ x (List.mem_cons_of_mem _ mx))) (ready.next stays now fun key => passes key a) (fun m mem can => ?_) r rest
      have old := alike m (List.mem_cons_of_mem _ mem) can
      exact ⟨old.1.moved same kept, (passes _ a).trans (old.2.trans (passes _ b).symm)⟩

/-- **A call says no more of a row that the caller may not see.** A write that would create the row never reports absence,
and a name that led where the caller may not see counts as unknown. Two reports that every requirement judges alike, such
as no row and a row that refuses each of them, get the same step. -/
theorem refused_row {p : Pending} (safe : Resumable p) {t : Task} {demand : server.point.Demand}
    (current : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Read demand)
    (silent : ∀ n ∈ t.needs.val, n.role ≠ .Subject → Silent p n) {a b : server.Observation}
    (one : a.name.path = b.name.path) (when' : a.revision = b.revision)
    (judged : ∀ n ∈ t.needs.val, n.role ≠ .Subject → (Passes p n.key a ↔ Passes p n.key b))
    (first : AfterRefusal p a (·.role = .Known) t.needs.val) :
    Pending.resume p (.Row a) = Pending.resume p (.Row b) :=
  same_reply safe current work one when' fun _ y hx hy =>
    abreast hx (fun n mem => safe.aligned.placed ((safe.aligned.tasks t (List.mem_of_getElem? current)).needs n mem))
      (fun f n k e r => .inr (first f n k e r)) (fun n mem can => ⟨silent n mem can, judged n mem can⟩) y hy

/-! ## A search for one resource -/

private theorem shared_settled {p : Pending} {item} (h : Undisclosed (VerdictOf p item)) (ns : List Need) :
    Undisclosed (VerdictOf (SharedDenials item p ns) item) ∧ RefuseNow (SharedDenials item p ns) item = RefuseNow p item := by
  unfold SharedDenials
  induction ns generalizing p with
  | nil => exact ⟨h, rfl⟩
  | cons n ns ih =>
    simp only [List.foldl_cons]
    split
    · have rest := ih (h.explained item INDEPENDENT n.order n.denial)
      exact ⟨rest.1, rest.2.trans (refuse_settled h (by decide) ..)⟩
    · exact ih h

private theorem explains_settled {p q : Pending} {item name} (h : Undisclosed (VerdictOf p item)) (e : ExplainsShared item name p q) :
    Undisclosed (VerdictOf q item) ∧ RefuseNow q item = RefuseNow p item := by
  obtain ⟨i, _, rfl⟩ := e
  split
  · exact shared_settled h _
  · exact ⟨h, rfl⟩

private theorem refuse_alerted (p : Pending) (item alerts) : RefuseNow {p with alerts} item = {RefuseNow p item with alerts} := by
  cases item with
  | none => rfl
  | some i => rw [refuse_form, refuse_form]; rfl

/-- An absence says and does the same, whatever the operator was told before it. -/
private theorem loses_alerted {p : Pending} {item addressed q r} {alerts : Vec policy.Alert} (h : Loses p item addressed q)
    (g : Loses {p with alerts} item addressed r) : r = {q with alerts} := by
  have verdict : VerdictOf {p with alerts} item = VerdictOf p item := by cases item <;> rfl
  have missed : MissNow {p with alerts} item = {MissNow p item with alerts} := by
    unfold MissNow Decided
    rw [verdict]
    have with_ (q : Pending) (v) : WithVerdict {q with alerts} v item = {WithVerdict q v item with alerts} := by
      cases item with
      | none => rfl
      | some i => unfold WithVerdict; dsimp only; rw [shown_form, shown_form]; rfl
    split
    · have deferred : Deferring {p with alerts} item = {Deferring p item with alerts} := by
        cases item with
        | none => rfl
        | some i => unfold Deferring; dsimp only; split <;> rfl
      rw [deferred]; exact with_ ..
    · exact with_ ..
  have same : Loses {p with alerts} item addressed {q with alerts} := by
    rcases h with ⟨c, rfl⟩ | ⟨c, h⟩
    · exact .inl ⟨⟨c.1, verdict ▸ c.2⟩, (refuse_alerted ..).symm⟩
    · refine .inr ⟨fun e => c ⟨e.1, verdict ▸ e.2⟩, ?_⟩
      unfold Lacks at h ⊢
      rw [missed]
      generalize MissNow p item = s at h ⊢
      cases item with
      | none =>
        rcases h with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · exact .inl ⟨c, rfl⟩
        · exact .inr ⟨c, rfl⟩
      | some i =>
        unfold AbsentAt AbsentItem at h ⊢
        have fb : OperationFallback {s with alerts} = OperationFallback s := rfl
        cases hfb : OperationFallback s with
        | some fallback =>
          rw [hfb] at h
          rw [fb, hfb]
          subst h; rfl
        | none =>
          rw [hfb] at h
          rw [fb, hfb]
          rcases h with ⟨c, rfl⟩ | ⟨c, ⟨d, rfl⟩ | ⟨d, rfl⟩⟩
          · exact .inl ⟨c, rfl⟩
          · exact .inr ⟨c, .inl ⟨d, rfl⟩⟩
          · exact .inr ⟨c, .inr ⟨d, rfl⟩⟩
  exact g.unique same

/-- The next step says and does the same, though the operator may be told more. -/
def SameButAlerts (x y : ApplyResult) : Prop := ∃ alerts, y = (x.1, {x.2 with alerts})

section
variable {p : Pending} {t : Task} {key : Str} {range : domain.Pattern} {n : Need} {ns : List Need}
  (shy : n.role ≠ .Hidden → n.disclose = false) (secret : n.role ≠ .Hidden → n.addressed = true → Undisclosed (VerdictOf p n.item))

private theorem unmatched {q} (shy : n.disclose = false) (h : NoMatch p n q) :
    q = RefuseNow (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial) n.item := by
  rcases h with ⟨tell, _⟩ | ⟨_, e⟩
  · rw [shy] at tell; cases tell
  · exact e

include shy secret in
/-- **One lookup says the same of a match it refuses and of none**, where the caller may not learn that nothing matched, or
that the name led anywhere. -/
theorem unmatched_row (safe : Resumable p) (current : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Resolve key range)
    (needs : t.needs.val = n :: ns) {revision : Str} {none' one : Vec server.Observation} {row : server.Observation} (empty : none'.val = [])
    (only : one.val = [row]) (listed : ParentCandidate p range row) (hidden : ¬ Passes p key row) :
    Pending.resume p (.Matches revision none') = Pending.resume p (.Matches revision one) := by
  refine same_step safe trivial trivial ?_
  rintro x y ⟨s, atTask, hx⟩ ⟨s', atTask', hy⟩
  cases current.symm.trans atTask
  cases current.symm.trans atTask'
  simp only [AppliesFor, work, empty, only] at hx hy
  rcases hx with ⟨ok, hx⟩ | ⟨no, rfl⟩
  · rcases hy with ⟨_, hy⟩ | ⟨no, _⟩
    · unfold ResolvesMatches at hx hy
      rw [needs] at hx hy
      have inside : AllCandidates p range [row] := fun x mx => by cases List.mem_singleton.mp mx; exact listed
      rcases hx with ⟨role, hx⟩ | ⟨role, hx⟩ <;> rcases hy with ⟨role', hy⟩ | ⟨role', hy⟩
      · rcases hx with ⟨_, q, hx, rfl⟩ | ⟨out, _⟩
        · rcases hy with ⟨_, ⟨passes, _⟩ | ⟨_, r, hy, rfl⟩⟩ | ⟨out, _⟩
          · exact (hidden passes).elim
          · rw [hx.unique hy]
          · exact (out inside).elim
        · exact (out nofun).elim
      · exact (role' role).elim
      · exact (role role').elim
      have shy := shy role
      have secret := secret role
      unfold KnownMatches at hx hy
      dsimp only at hx hy
      obtain ⟨q, hx, rfl⟩ := hx
      rw [unmatched shy hx]
      rcases hy with ⟨_, r, first, ⟨passes, _⟩ | ⟨_, rfl⟩⟩ | ⟨out, _⟩
      · exact (hidden passes).elim
      · cases own : n.addressed with
        | false => rw [own] at first; simp only [Bool.false_eq_true, ite_false] at first ⊢; rw [first]
        | true =>
          rw [own] at first
          simp only [ite_true] at first ⊢
          obtain ⟨undisclosed, same⟩ := explains_settled (secret own) first
          rw [refuse_settled undisclosed (by decide), same]
      · exact (out inside).elim
    · exact (no ok).elim
  · rcases hy with ⟨ok, _⟩ | ⟨_, rfl⟩
    · exact (no ok).elim
    · rfl

private theorem explain_alerted (p : Pending) (item group order denial alerts) :
    Explained {p with alerts} item group order denial = {Explained p item group order denial with alerts} := by
  cases item with
  | none => rfl
  | some i => unfold Explained WithVerdict; dsimp only; rw [shown_form, shown_form]; rfl

include shy secret in
/-- **Several matches say the same as none.** The operator is told that the name is ambiguous. The caller is not. -/
theorem crowded_row (current : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Resolve key range) (needs : t.needs.val = n :: ns)
    {revision : Str} {none' many : Vec server.Observation} (empty : none'.val = []) (several : 1 < many.val.length)
    (listed : AllCandidates p range many.val) {x y : ApplyResult} (hx : AppliesEvidence p (.Matches revision none') x)
    (hy : AppliesEvidence p (.Matches revision many) y) : SameButAlerts x y := by
  obtain ⟨s, atTask, hx⟩ := hx
  obtain ⟨s', atTask', hy⟩ := hy
  cases current.symm.trans atTask
  cases current.symm.trans atTask'
  simp only [AppliesFor, work, empty] at hx hy
  rcases hx with ⟨ok, hx⟩ | ⟨no, rfl⟩
  · rcases hy with ⟨_, hy⟩ | ⟨no, _⟩
    · unfold ResolvesMatches at hx hy
      rw [needs] at hx hy
      rcases hx with ⟨role, hx⟩ | ⟨role, hx⟩ <;> rcases hy with ⟨role', hy⟩ | ⟨role', hy⟩
      · rcases hx with ⟨_, q, hx, rfl⟩ | ⟨out, _⟩
        · rcases hy with ⟨_, hy⟩ | ⟨out, _⟩
          · match all : many.val with
            | [] => rw [all] at several; cases several
            | [_] => rw [all] at several; exact absurd several (Nat.lt_irrefl _)
            | a :: b :: rest =>
              rw [all] at hy
              obtain ⟨alerts, _, r, hy, rfl⟩ := hy
              exact ⟨alerts, congrArg (Prod.mk _) (loses_alerted hx hy)⟩
          · exact (out listed).elim
        · exact (out nofun).elim
      · exact (role' role).elim
      · exact (role role').elim
      have shy := shy role
      have secret := secret role
      unfold KnownMatches at hx hy
      dsimp only at hx
      obtain ⟨q, hx, rfl⟩ := hx
      rw [unmatched shy hx]
      match all : many.val with
      | [] => rw [all] at several; cases several
      | [_] => rw [all] at several; exact absurd several (Nat.lt_irrefl _)
      | a :: b :: rest =>
        rw [all] at hy listed
        dsimp only at hy
        rcases hy with ⟨_, r, ⟨alerts, _, hy⟩, rfl⟩ | ⟨out, _⟩
        · refine ⟨alerts, congrArg (Prod.mk _) ?_⟩
          split at hy
          · rename_i own
            obtain ⟨q, seen, rfl⟩ := hy
            have kept : Undisclosed (VerdictOf {p with alerts} n.item) := by cases item : n.item <;> (have := secret own; rw [item] at this; exact this)
            obtain ⟨undisclosed, same⟩ : Undisclosed (VerdictOf q n.item) ∧ RefuseNow q n.item = RefuseNow {p with alerts} n.item :=
              seen.rel (R := fun a b => Undisclosed (VerdictOf a n.item) → Undisclosed (VerdictOf b n.item) ∧ RefuseNow b n.item = RefuseNow a n.item)
                (fun _ h => ⟨h, rfl⟩) (fun f g h => ⟨(g (f h).1).1, (g (f h).1).2.trans (f h).2⟩) (fun e h => explains_settled h e) kept
            rw [ite_eq_left own, refuse_settled undisclosed (by decide), same, refuse_alerted]
          · rename_i own; rw [ite_eq_right own, hy, explain_alerted, refuse_alerted]
        · exact (out listed).elim
    · exact (no ok).elim
  · rcases hy with ⟨ok, _⟩ | ⟨_, rfl⟩
    · exact (no ok).elim
    · exact ⟨p.alerts, rfl⟩
end

#print axioms unseen_row
#print axioms refused_row
#print axioms unmatched_row
#print axioms crowded_row
end AuthzProof.Enforcement
