module
public import AuthzProof.Resume

/-! §4.3. A row the caller may not see and no row at all must get the same status in every field. `resume` gives each
answer as a relation of the evidence, but does not compare two.

`unseen_row` compares any two reports on one name that refuse the caller: no row, a row outside the addressed
collection, or a row with any facts. Where some requirement keeps absence from the caller, the library returns the same
step for all of them, so nothing it says or asks for later can tell them apart either. `refused_row` says so of an
upsert, which creates what is not there and so has no absence to report. `unmatched_row` is one lookup of a wildcard
`Get`. It does not compare whole calls: a method with two requirements on the wildcard asks about each, and refuses a
match that passes only the first under the second's permission, but no match under the first's. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives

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

/-! ## Two reports on one name -/

/-- Some requirement on the addressed name keeps absence from this caller, and the call would not create it. -/
def Secret (p : Pending) (ns : List Need) (item : Option Std.Usize) : Prop :=
  (∃ n ∈ ns, HidesAbsence item n) ∧ ¬ Upserts p item

/-- Every item this row decides, it refuses. -/
def Unseen (p : Pending) (ns : List Need) (row : server.Observation) : Prop :=
  ∀ n ∈ ns, ∃ m ∈ ns, m.item = n.item ∧ ¬ Passes p m.key row

open Classical in
private noncomputable def told (ns : List Need) (item : Option Std.Usize) : server.Status :=
  if h : ∃ s, OpaqueRefusal ns item (some s) then h.choose else Handler.absent pb%""

private theorem told_only {p ns item s} (secret : Secret p ns item) (h : OpaqueRefusal ns item s) :
    s = some (told ns item) := by
  have unique {a b} (x : OpaqueRefusal ns item a) (y : OpaqueRefusal ns item b) : a = b := by
    obtain ⟨_,l,rfl⟩ := x; obtain ⟨_,m,rfl⟩ := y; rw [l.unique m]
  obtain ⟨n,look,eq⟩ := id h
  cases n with
  | none => obtain ⟨⟨m,mem,hides⟩,_⟩ := secret; exact absurd hides (look m mem)
  | some n =>
    have some : ∃ s, OpaqueRefusal ns item (.some s) := ⟨n.denial,.some n,look,rfl⟩
    unfold told; rw [dite_eq_left some]; exact unique h some.choose_spec

private noncomputable def mark (ns : List Need) (p : Pending) (i : Std.Usize) : Pending :=
  if p.partial = true then WithOrderedFinding p i FirstSlot (told ns (some i)) else {p with refuse_after := some p.outer}

private theorem mark_idem (ns p i) : mark ns (mark ns p i) i = mark ns p i := by
  by_cases h : p.partial = true
  · simp only [mark, h, ite_true, WithOrderedFinding, WithFinding]
    congr 1 <;> exact Slice.val_inj (by simp)
  · simp only [mark, h, ite_false, Bool.false_eq_true]

private theorem mark_comm (ns p i j) : mark ns (mark ns p i) j = mark ns (mark ns p j) i := by
  by_cases same : i = j
  · subst same; rfl
  by_cases h : p.partial = true
  · have apart : i.val ≠ j.val := fun e => same (UScalar.val_inj e)
    simp only [mark, h, ite_true, WithOrderedFinding, WithFinding]
    congr 1 <;> exact Slice.val_inj (by simp [List.set_comm _ _ apart])
  · simp only [mark, h, ite_false, Bool.false_eq_true]

/-- What a state decides by, which marking a slot leaves alone. -/
private structure Alike (p q : Pending) : Prop where
  passes : ∀ k r, Passes q k r ↔ Passes p k r
  upserts : ∀ i, Upserts q i ↔ Upserts p i
  alerts : q.alerts = p.alerts

private theorem mark_alike (ns p i) : Alike p (mark ns p i) := by
  unfold mark; split <;> exact ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩

open Classical in
private noncomputable def refusing (p : Pending) (row : server.Observation) (ns : List Need) : List Std.Usize :=
  ns.filterMap (fun n => if Passes p n.key row then none else n.item)

private theorem step {p : Pending} {t : Task} {row absent n out} (secret : Secret p t.needs.val n.item)
    (h : ObservesNeed t row absent n p out) :
    (Passes p n.key row ∧ out = (.Ok (),p)) ∨ (¬ Passes p n.key row ∧
      match n.item with
      | none => out = (.Err (told t.needs.val none),p)
      | some i => out = (.Ok (),mark t.needs.val p i)) := by
  rcases h with ⟨pass,rfl⟩ | ⟨fails,s,refusal,h⟩
  · exact .inl ⟨pass,rfl⟩
  refine .inr ⟨fails,?_⟩
  cases told_only secret refusal
  rcases h with ⟨_,_,eq,h⟩ | ⟨no,_⟩
  · cases eq
    unfold DenyingNeed at h
    cases item : n.item <;> simp only [item] at h ⊢
    · exact h
    · unfold mark
      rcases h with ⟨part,⟨_,rfl⟩ | ⟨no,_⟩⟩ | ⟨whole,rfl⟩
      · simp only [part, ite_true]
      · exact absurd (.inl trivial) no
      · simp only [whole, Bool.false_eq_true, ite_false]
  · exact absurd ⟨secret.2,rfl⟩ no

private theorem swept {t : Task} {row absent k ns p out} (h : Walk (fun _ => ObservesNeed t row absent) k ns p out)
    (secret : ∀ n ∈ ns, Secret p t.needs.val n.item) :
    ((∃ n ∈ ns, n.item = none ∧ ¬ Passes p n.key row) ∧ out.1 = .Err (told t.needs.val none) ∧ out.2.alerts = p.alerts) ∨
    ((∀ n ∈ ns, n.item = none → Passes p n.key row) ∧
      out = (.Ok (),List.foldl (mark t.needs.val) p (refusing p row ns))) := by
  induction h with
  | nil => exact .inr ⟨nofun,rfl⟩
  | @more i n x xs s q out _ turned _ ih =>
    rcases step (secret x (.head _)) turned with ⟨pass,eq⟩ | ⟨fails,eq⟩
    · cases eq
      rcases ih (fun n m => secret n (.tail _ m)) with ⟨⟨n,mem,h⟩,rest⟩ | ⟨all,eq⟩
      · exact .inl ⟨⟨n,.tail _ mem,h⟩,rest⟩
      · refine .inr ⟨fun n mem no => ?_,by simpa [refusing, pass] using eq⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact pass
        · exact all n mem no
    · cases item : x.item with
      | none => rw [item] at eq; cases eq
      | some i =>
        rw [item] at eq; cases eq
        have keep := mark_alike t.needs.val s i
        have secrets : ∀ n ∈ xs, Secret (mark t.needs.val s i) t.needs.val n.item := fun n m =>
          ⟨(secret n (.tail _ m)).1, fun u => (secret n (.tail _ m)).2 ((keep.upserts _).mp u)⟩
        have list : refusing (mark t.needs.val s i) row xs = refusing s row xs := by
          unfold refusing; exact congrArg (List.filterMap · xs) (funext fun n => by rw [propext (keep.passes n.key row)])
        rcases ih secrets with ⟨⟨n,mem,no,h⟩,rest,al⟩ | ⟨all,eq⟩
        · exact .inl ⟨⟨n,.tail _ mem,no,fun g => h ((keep.passes _ _).mpr g)⟩,rest,al.trans keep.alerts⟩
        · refine .inr ⟨fun n mem no => ?_,?_⟩
          · rcases List.mem_cons.mp mem with rfl | mem
            · rw [item] at no; cases no
            · exact (keep.passes _ _).mp (all n mem no)
          · rw [eq, list]
            have cons : refusing s row (x :: xs) = i :: refusing s row xs := by simp [refusing, fails, item]
            rw [cons]; rfl
  | @stop i n x xs s q e _ turned =>
    rcases step (secret x (.head _)) turned with ⟨_,eq⟩ | ⟨fails,eq⟩
    · cases eq
    · cases item : x.item with
      | some i => rw [item] at eq; cases eq
      | none => rw [item] at eq; cases eq; exact .inl ⟨⟨x,.head _,item,fails⟩,rfl,rfl⟩

private theorem refusing_mem {p row ns i} : i ∈ refusing p row ns ↔ ∃ n ∈ ns, n.item = some i ∧ ¬ Passes p n.key row := by
  classical
  simp only [refusing, List.mem_filterMap]
  constructor
  · rintro ⟨n,mem,h⟩
    split at h
    · cases h
    · exact ⟨n,mem,h,‹_›⟩
  · rintro ⟨n,mem,item,fails⟩; exact ⟨n,mem,by rw [ite_eq_right fails]; exact item⟩

/-- Two outcomes that give the call the same reply. -/
private def SameReply (a b : ApplyResult) : Prop :=
  a = b ∨ ∃ s, a.1 = .Err s ∧ b.1 = .Err s ∧ a.2.alerts = b.2.alerts

private theorem same_reply {p : Pending} (safe : Resumable p) {t : Task} {demand : server.point.Demand}
    (current : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Read demand) {a b : server.Observation}
    (one : a.name.path = b.name.path) (when' : a.revision = b.revision)
    (h : ∀ x y, ObservesRow t a p x → ObservesRow t b p y → SameReply x y) :
    Pending.resume p (.Row a) = Pending.resume p (.Row b) := by
  obtain ⟨x,_,cx,rfl,lx⟩ := apply_evidence safe (.Row a) trivial
  obtain ⟨y,_,cy,rfl,ly⟩ := apply_evidence safe (.Row b) trivial
  have same : SameReply x y := by
    obtain ⟨s,atTask,hx⟩ := (lx _).mpr rfl
    cases current.symm.trans atTask
    obtain ⟨s,atTask,hy⟩ := (ly _).mpr rfl
    cases current.symm.trans atTask
    simp only [AppliesFor, work] at hx hy
    rcases hx with ⟨ok,hx⟩ | ⟨no,hx⟩ <;> rcases hy with ⟨ok',hy⟩ | ⟨no',hy⟩
    · exact h x y hx hy
    · exact absurd ⟨one ▸ ok.1,when' ▸ ok.2⟩ no'
    · exact absurd ⟨one.symm ▸ ok'.1,when'.symm ▸ ok'.2⟩ no
    · exact .inl (hx.trans hy.symm)
  unfold Pending.resume
  rw [cx,cy]
  rcases same with rfl | ⟨s,ex,ey,al⟩
  · rfl
  · obtain ⟨_,p1⟩ := x; obtain ⟨_,p2⟩ := y
    cases ex; cases ey; simp only at al
    simp only [bind_ok, al]

/-- **A row the caller may not see is answered as no row is.** Take a point read in which every item of the call has a
requirement that keeps absence from the caller. Any two reports on its name that refuse the caller, whether of no
row, of a row outside the collection or of a row with any facts, make the library return the same step. -/
theorem unseen_row {p : Pending} (safe : Resumable p) {t : Task} {demand : server.point.Demand}
    (current : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Read demand) (needed : t.needs.val ≠ [])
    (secret : ∀ n ∈ t.needs.val, Secret p t.needs.val n.item) {a b : server.Observation}
    (one : a.name.path = b.name.path) (when' : a.revision = b.revision)
    (hidden : Unseen p t.needs.val a) (hidden' : Unseen p t.needs.val b) :
    Pending.resume p (.Row a) = Pending.resume p (.Row b) := by
  refine same_reply safe current work one when' fun x y hx hy => ?_
  rcases hx with ⟨no,_⟩ | ⟨_,hx⟩
  · exact absurd no needed
  rcases hy with ⟨no,_⟩ | ⟨_,hy⟩
  · exact absurd no needed
  rcases swept hx secret with ⟨⟨n,mem,item,_⟩,ex,ax⟩ | ⟨all,ex⟩ <;>
    rcases swept hy secret with ⟨⟨n',mem',item',_⟩,ey,ay⟩ | ⟨all',ey⟩
  · exact .inr ⟨_,ex,ey,ax.trans ay.symm⟩
  · obtain ⟨m,mem,eq,fails⟩ := hidden' n mem
    exact absurd (all' m mem (eq.trans item)) fails
  · obtain ⟨m,mem,eq,fails⟩ := hidden n' mem'
    exact absurd (all m mem (eq.trans item')) fails
  · left
    rw [ex,ey]
    refine congrArg (Prod.mk _) (marked (mark_comm _) (mark_idem _) (fun i => ?_) p)
    rw [refusing_mem,refusing_mem]
    exact ⟨fun ⟨n,mem,item,_⟩ => (hidden' n mem).imp fun m h => ⟨h.1,h.2.1.trans item,h.2.2⟩,
      fun ⟨n,mem,item,_⟩ => (hidden n mem).imp fun m h => ⟨h.1,h.2.1.trans item,h.2.2⟩⟩

private theorem denying_alike {p n s hidden out} (h : DenyingNeed p n s hidden out) : Alike p out.2 := by
  unfold DenyingNeed at h
  cases item : n.item <;> simp only [item] at h
  · subst h; exact ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩
  · rcases h with ⟨_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨_,rfl⟩ <;> exact ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩

private theorem lone {p : Pending} {t : Task} {a b : server.Observation} {x y n out out'}
    (silent : Upserts p n.item ∨ Secret p t.needs.val n.item) (judged : Passes p n.key a ↔ Passes p n.key b)
    (h : ObservesNeed t a x n p out) (g : ObservesNeed t b y n p out') : out = out' ∧ Alike p out.2 := by
  have denied {s hidden o o'} (d : DenyingNeed p n s hidden o) (e : DenyingNeed p n s hidden o') : o = o' := by
    unfold DenyingNeed at d e
    cases item : n.item <;> simp only [item] at d e
    · exact d.trans e.symm
    · rcases d with ⟨u,⟨v,rfl⟩ | ⟨v,rfl⟩⟩ | ⟨u,rfl⟩ <;> rcases e with ⟨u',⟨v',rfl⟩ | ⟨v',rfl⟩⟩ | ⟨u',rfl⟩ <;>
        first | rfl | contradiction
  rcases h with ⟨pass,rfl⟩ | ⟨fails,s,refusal,h⟩ <;> rcases g with ⟨pass',rfl⟩ | ⟨fails',s',refusal',g⟩
  · exact ⟨rfl,fun _ _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩
  · exact absurd (judged.mp pass) fails'
  · exact absurd (judged.mpr pass') fails
  rcases silent with up | secret
  · rcases h with ⟨no,_⟩ | ⟨_,⟨no,_⟩ | ⟨_,h⟩⟩
    · exact absurd up no.1
    · exact absurd up no.2.2
    rcases g with ⟨no,_⟩ | ⟨_,⟨no,_⟩ | ⟨_,g⟩⟩
    · exact absurd up no.1
    · exact absurd up no.2.2
    exact ⟨denied h g,denying_alike h⟩
  · cases told_only secret refusal
    cases told_only secret refusal'
    rcases h with ⟨_,_,eq,h⟩ | ⟨no,_⟩
    · rcases g with ⟨_,_,eq',g⟩ | ⟨no,_⟩
      · cases eq; cases eq'; exact ⟨denied h g,denying_alike h⟩
      · exact absurd ⟨secret.2,rfl⟩ no
    · exact absurd ⟨secret.2,rfl⟩ no

private theorem abreast {t : Task} {a b : server.Observation} {x y k ns p out}
    (h : Walk (fun _ => ObservesNeed t a x) k ns p out)
    (alike : ∀ n ∈ ns, (Upserts p n.item ∨ Secret p t.needs.val n.item) ∧ (Passes p n.key a ↔ Passes p n.key b)) :
    ∀ out', Walk (fun _ => ObservesNeed t b y) k ns p out' → out = out' := by
  induction h with
  | nil => intro _ g; cases g; rfl
  | @more i n m xs s q out _ first _ ih =>
    intro out' g
    have here := alike m (.head _)
    cases g with
    | stop _ g => obtain ⟨eq,_⟩ := lone here.1 here.2 first g; cases eq
    | more _ g rest =>
      obtain ⟨eq,keep⟩ := lone here.1 here.2 first g
      cases eq
      refine ih (fun n mem => ?_) out' rest
      have old := alike n (.tail _ mem)
      refine ⟨old.1.imp (keep.upserts _).mpr fun s => ⟨s.1,fun u => s.2 ((keep.upserts _).mp u)⟩,?_⟩
      exact (keep.passes _ _).trans (old.2.trans (keep.passes _ _).symm)
  | @stop i n m xs s q e _ first =>
    intro out' g
    have here := alike m (.head _)
    cases g with
    | stop _ g => exact (lone here.1 here.2 first g).1
    | more _ g _ => obtain ⟨eq,_⟩ := lone here.1 here.2 first g; cases eq

/-- **An upsert says no more of a row it may not see.** It would create the row, so it never reports absence. Two reports
that every requirement judges alike, such as no row and a row that refuses each of them, get the same step. -/
theorem refused_row {p : Pending} (safe : Resumable p) {t : Task} {demand : server.point.Demand}
    (current : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Read demand) (needed : t.needs.val ≠ [])
    (silent : ∀ n ∈ t.needs.val, Upserts p n.item ∨ Secret p t.needs.val n.item) {a b : server.Observation}
    (one : a.name.path = b.name.path) (when' : a.revision = b.revision)
    (judged : ∀ n ∈ t.needs.val, Passes p n.key a ↔ Passes p n.key b) :
    Pending.resume p (.Row a) = Pending.resume p (.Row b) := by
  refine same_reply safe current work one when' fun x y hx hy => ?_
  rcases hx with ⟨no,_⟩ | ⟨_,hx⟩
  · exact absurd no needed
  rcases hy with ⟨no,_⟩ | ⟨_,hy⟩
  · exact absurd no needed
  exact .inl (abreast hx (fun n mem => ⟨silent n mem,judged n mem⟩) y hy)

/-- **One lookup of a wildcard `Get` says the same of a match it refuses and of none.** -/
theorem unmatched_row {p : Pending} (safe : Resumable p) {t : Task} {key : Str} {range : domain.Pattern}
    (current : p.tasks.val[p.cursor.val]? = some t) (work : t.work = .Resolve key range) (secret : t.disclose_zero = false)
    {revision : Str} {none' one : Vec server.Observation} {row : server.Observation} (empty : none'.val = [])
    (only : one.val = [row]) (listed : ParentCandidate p range row) (hidden : ¬ Passes p key row) :
    Pending.resume p (.Matches revision none') = Pending.resume p (.Matches revision one) := by
  obtain ⟨x,_,cx,rfl,lx⟩ := apply_evidence safe (.Matches revision none') trivial
  obtain ⟨y,_,cy,rfl,ly⟩ := apply_evidence safe (.Matches revision one) trivial
  have same : x = y := by
    obtain ⟨s,atTask,hx⟩ := (lx _).mpr rfl
    cases current.symm.trans atTask
    obtain ⟨s,atTask,hy⟩ := (ly _).mpr rfl
    cases current.symm.trans atTask
    simp only [AppliesFor, work, empty, only, ResolvesMatches, ResolvesOne] at hx hy
    rcases hx with ⟨ok,⟨no,_⟩ | ⟨_,rfl⟩⟩ | ⟨no,rfl⟩
    · rw [secret] at no; cases no
    · rcases hy with ⟨_,⟨_,⟨pass,_⟩ | ⟨_,rfl⟩⟩ | ⟨out,_⟩⟩ | ⟨no,_⟩
      · exact absurd pass hidden
      · rfl
      · exact absurd listed out
      · exact absurd ok no
    · rcases hy with ⟨ok,_⟩ | ⟨_,rfl⟩
      · exact absurd ok no
      · rfl
  unfold Pending.resume
  rw [cx,cy,same]

end AuthzProof.Enforcement
