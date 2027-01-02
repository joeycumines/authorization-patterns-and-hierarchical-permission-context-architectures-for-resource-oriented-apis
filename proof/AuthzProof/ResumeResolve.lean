module
public import AuthzProof.ResumeFilter
public import AuthzProof.ResumeNeed
public import AuthzProof.RowPlacement

/-! §4.3. The rows that a wildcard matched, and what they explain. A row that another requirement already reads is
    read once, so an independent denial on it is known as soon as a match names the row. -/
@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives Grants

def ResolutionAlert (key : Str) : policy.Alert := ⟨key, ResumeRoot, .NonUniqueResource⟩

theorem same_item (a b : Option Std.Usize) : Tests (server.flow.same_item a b) (a = b) := by
  cases a <;> cases b <;> simp [Tests, server.flow.same_item]

open Classical in
/-- Each independent requirement of this item that waits for the row, except behind a name that led where the caller may
    not see. -/
noncomputable def SharedDenials (item : Option Std.Usize) (p : Pending) (ns : List Need) : Pending :=
  ns.foldl (fun q n => if n.item = item ∧ n.group = INDEPENDENT ∧ n.role ≠ .Hidden then Explained q item INDEPENDENT n.order n.denial else q) p

def ExplainsShared (item : Option Std.Usize) (n : name.Name) (p q : Pending) : Prop :=
  ∃ i, FirstReading p.tasks.val p.«open».val n i ∧
    q = match p.tasks.val[i]? with
      | some t => SharedDenials item p t.needs.val
      | none => p

theorem shared_judged (item p ns) : Judged p (SharedDenials item p ns) := by
  unfold SharedDenials
  induction ns generalizing p with
  | nil => exact .refl p
  | cons n ns ih =>
    refine .trans ?_ (ih _)
    dsimp only
    split
    · exact explained_judged ..
    · exact .refl p

theorem ExplainsShared.judged {item n p q} (h : ExplainsShared item n p q) : Judged p q := by
  obtain ⟨i, _, rfl⟩ := h
  split
  · exact shared_judged ..
  · exact .refl p

private theorem seen_role (r : Role) : core.cmp.PartialEq.ne.trait_default Role.Insts.CoreCmpPartialEqRole r .Hidden =
    .ok (decide (r ≠ .Hidden)) := by cases r <;> rfl

private theorem explain_task {p : Pending} {item} (at_ : Placed p item) {i : Std.Usize} {t : Task}
    (here : p.tasks.val[i.val]? = some t) :
    Pending.explain_task p item i = .ok (SharedDenials item p t.needs.val) := by
  have walk : Gives Eq (Pending.explain_task_loop p item i (Vec.len t.needs) FirstSlot)
      (Through (fun _ n p q => q = SharedDenials item p [n]) 0 t.needs.val p) := by
    refine through t.needs (fun x => Pending.explain_task_loop.body item i (Vec.len t.needs) x.1 x.2) _
      (fun q => Placed q item ∧ q.tasks = p.tasks) ?_ ?_ p ⟨at_, rfl⟩
    · intro q j finish _
      have stop : ¬ j < Vec.len t.needs := by change ¬ j.val < (Vec.len t.needs).val; simp [finish]
      simp only [Pending.explain_task_loop.body, stop, ite_false]
    · intro q j k n read step start
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp read
      have more : j < Vec.len t.needs := by change j.val < (Vec.len t.needs).val; simpa
      have inc : (j + (⟨1,by decide⟩ : Std.Usize)) = Result.ok k := by
        have fit := Nat.lt_of_le_of_lt lt t.needs.bound
        exact (UScalar.add_of_lt j ⟨1,by decide⟩ fit).trans (congrArg Result.ok (UScalar.val_inj step.symm))
      obtain ⟨b, same, means⟩ := same_item n.item item
      have task : q.tasks.val[i.val]? = some t := start.2 ▸ here
      refine ⟨⟨_, SharedDenials item q [n], ?_, rfl, fun _ => Iff.rfl⟩, ?_⟩
      · simp only [Pending.explain_task_loop.body, more, ite_true, SchemaRules.index_known task,
          SchemaRules.index_known read, bind_ok, same, SharedDenials, List.foldl_cons, List.foldl_nil, ← means, seen_role]
        cases b <;> by_cases g : n.group = INDEPENDENT <;> by_cases r : n.role = .Hidden <;>
          simp [g, r, explain start.1, inc, Handler.statusClone]
      · rintro _ rfl
        have judged := shared_judged item q [n]
        exact ⟨judged.placed start.1, judged.frame.tasks.trans start.2⟩
  obtain ⟨out, _, run, rfl, spec⟩ := walk
  have reached {k ns q r} (h : Through (fun _ n p q => q = SharedDenials item p [n]) k ns q r) :
      r = SharedDenials item q ns := by
    induction h with
    | nil => rfl
    | cons _ step _ ih => rw [ih, step]; rfl
  simp only [Pending.explain_task, SchemaRules.index_known here, bind_ok]
  rw [← reached ((spec _).mpr rfl)]
  exact run

theorem explain_shared {p : Pending} {item} (at_ : Placed p item) (n : name.Name) :
    Gives Eq (Pending.explain_shared p item n) (ExplainsShared item n p) := by
  obtain ⟨i, _, run, rfl, spec⟩ := first_reading p.tasks p.«open» n
  have only : ∀ q, ExplainsShared item n p q ↔ q = match p.tasks.val[i.val]? with
      | some t => SharedDenials item p t.needs.val
      | none => p := fun q => by
    constructor
    · rintro ⟨j, first, rfl⟩; rw [first.unique ((spec i).mpr rfl)]
    · exact fun e => ⟨i.val, (spec i).mpr rfl, e⟩
  simp only [Pending.explain_shared, Vec.deref_eq, run, bind_ok]
  by_cases lt : i.val < p.tasks.val.length
  · have more : i < Vec.len p.tasks := by change i.val < (Vec.len p.tasks).val; simpa
    have here := List.getElem?_eq_getElem lt
    simp only [more, ite_true, explain_task at_ here]
    exact (ret rfl).same fun q => by rw [only, here]
  · have stop : ¬ i < Vec.len p.tasks := by change ¬ i.val < (Vec.len p.tasks).val; simpa using lt
    simp only [stop, ite_false]
    exact (ret rfl).same fun q => by rw [only, List.getElem?_eq_none (Nat.le_of_not_gt lt)]

theorem explain_rows {p : Pending} {item} (at_ : Placed p item) (rows : Slice server.Observation) :
    Gives Eq (Pending.resolve_loop ⟨rows.val⟩ p item)
      (Threads (fun r => ExplainsShared item r.name) rows.val p) :=
  threads (fun x => Pending.resolve_loop.body item x.1 x.2) (fun r => ExplainsShared item r.name) (fun _ q => Placed q item)
    (fun _ => rfl)
    (fun q r rest h => by
      obtain ⟨out, _, call, rfl, spec⟩ := explain_shared h r.name
      exact ⟨⟨_, out, by simp only [Pending.resolve_loop.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok, call],
        rfl, spec⟩, fun _ law => law.judged.placed h⟩) rows.val p at_

/-- Rows that no true answer holds: another revision, or a name that the wildcard does not cover. -/
def AllCandidates (p : Pending) (range : domain.Pattern) (rows : List server.Observation) : Prop :=
  ∀ row ∈ rows, ParentCandidate p range row

private theorem are_candidates (p : Pending) (range : domain.Pattern) (rows : Slice server.Observation) :
    Tests (server.flow.are_candidates rows range p.revision) (AllCandidates p range rows.val) := by
  refine Scan.all (server.flow.are_candidates_loop.body range p.revision) (ParentCandidate p range) rfl
    (fun row rest => ?_) rows.val
  obtain ⟨valid, matchCall, matchSpec⟩ := Hierarchy.pattern_matches range row.name
  by_cases rev : row.revision = p.revision <;> cases valid <;>
    simp_all [server.flow.are_candidates_loop.body, stringNe, ParentCandidate, InRevision]

/-- No row matched. That is an absence, if the caller may learn of it. -/
def NoMatch (p : Pending) (n : Need) : Pending → Prop :=
  let q := if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial
  Pick (n.disclose = true) (Loses q n.item n.addressed) (· = RefuseNow q n.item)

/-- Several rows matched. The operator is told, and the caller reads the primary denial. -/
def ManyMatches (p : Pending) (primary : server.Status) (n : Need) (key : Str) (rows : List server.Observation)
    (out : Pending) : Prop :=
  ∃ alerts : Vec policy.Alert, alerts.val = p.alerts.val ++ [ResolutionAlert key] ∧
    if n.addressed then
      ∃ q, Threads (fun r => ExplainsShared n.item r.name) rows {p with alerts} q ∧
        out = RefuseNow (Explained q n.item MATCHED FirstSlot primary) n.item
    else out = RefuseNow (Explained {p with alerts} n.item INDEPENDENT n.order n.denial) n.item

/-- The match that passed is the row that the call reads, if the call reads what the wildcard names. -/
def Fills (t : Task) (q : Pending) (name : name.Name) : ApplyResult → Prop :=
  Pick (t.release = .ResolveRead)
    (Pick (q.effects.val.length = 1 ∧ q.batch_denial = none)
      (· = (.Ok (), WithEffect q FirstSlot (.Read name))) (· = HostFault q))
    (· = (.Ok (),q))

/-- One row matched. Its own requirement decides. -/
def OneMatch (t : Task) (p : Pending) (n : Need) (key : Str) (row : server.Observation) (out : ApplyResult) : Prop :=
  ∃ q, (if n.addressed then ExplainsShared n.item row.name p q else q = p) ∧
    Pick (Passes p key row) (Fills t q row.name)
      (· = (.Ok (), RefuseNow
        (Explained q n.item (if n.addressed then MATCHED else INDEPENDENT) n.order n.denial) n.item)) out

def KnownMatches (t : Task) (p : Pending) (n : Need) (key : Str) (range : domain.Pattern) (rows : List server.Observation)
    (out : ApplyResult) : Prop :=
  match rows with
  | [] => ∃ q, NoMatch p n q ∧ out = (.Ok (),q)
  | [row] => Pick (AllCandidates p range [row]) (OneMatch t p n key row) (· = HostFault p) out
  | many => Pick (AllCandidates p range many) (fun out => ∃ q, ManyMatches p t.denial n key many q ∧ out = (.Ok (),q))
    (· = HostFault p) out

/-- The matches of a wildcard behind a name that led where the caller may not see. Only a match that passes counts, and any
    other answer counts as no resource. The operator is still told of several. -/
def HiddenMatches (t : Task) (p : Pending) (n : Need) (key : Str) (range : domain.Pattern) (rows : List server.Observation) :
    ApplyResult → Prop :=
  Pick (AllCandidates p range rows)
    (fun out => match rows with
      | [] => ∃ q, Loses p n.item n.addressed q ∧ out = (.Ok (),q)
      | [row] => Pick (Passes p key row) (Fills t p row.name) (fun out => ∃ q, Loses p n.item n.addressed q ∧ out = (.Ok (),q)) out
      | _ => ∃ alerts : Vec policy.Alert, alerts.val = p.alerts.val ++ [ResolutionAlert key] ∧
          ∃ q, Loses {p with alerts} n.item n.addressed q ∧ out = (.Ok (),q))
    (· = HostFault p)

def ResolvesMatches (t : Task) (p : Pending) (key : Str) (range : domain.Pattern) (rows : List server.Observation)
    (out : ApplyResult) : Prop :=
  match t.needs.val with
  | [] => out = HostFault p
  | n::_ => Pick (n.role = .Hidden) (HiddenMatches t p n key range rows) (KnownMatches t p n key range rows) out

theorem ExplainsShared.frame {item n p q} (h : ExplainsShared item n p q) : ResumeFrame p q := h.judged.frame

theorem Fills.frame {t p n q} (h : Fills t p n (.Ok (),q)) : ResumeFrame p q := by
  rcases h with ⟨_, ⟨_, eq⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩ <;> cases eq
  · exact effect_frame ..
  · exact .refl _

theorem HiddenMatches.answered {t p n key range rows q} (h : HiddenMatches t p n key range rows (.Ok (),q)) :
    Answered p q := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · match rows, h with
    | [], ⟨_, h, eq⟩ => cases eq; exact h.frame.answered
    | [row], h =>
      rcases h with ⟨_, h⟩ | ⟨_, _, h, eq⟩
      · exact h.frame.answered
      · cases eq; exact h.frame.answered
    | row::second::rest, ⟨alerts, grown, _, h, eq⟩ =>
      cases eq
      have first : Answered p {p with alerts} := ⟨rfl, rfl, rfl, rfl, rfl, by simp [grown]⟩
      exact first.then h.frame
  · cases h

theorem ResolvesMatches.answered {t p key range rows q} (h : ResolvesMatches t p key range rows (.Ok (),q)) :
    Answered p q := by
  unfold ResolvesMatches at h
  cases needs : t.needs.val with
  | nil => rw [needs] at h; cases h
  | cons n ns =>
    rw [needs] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.answered
    match rows, h with
    | [], ⟨r, h, eq⟩ =>
      cases eq
      have first : ResumeFrame p (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial) := by
        split
        · exact .refl _
        · exact (explained_judged ..).frame
      rcases h with ⟨_, h⟩ | ⟨_, rfl⟩
      · exact (first.trans h.frame).answered
      · exact (first.trans (refused_judged ..).frame).answered
    | [row], h =>
      rcases h with ⟨_, r, shared, h⟩ | ⟨_, h⟩
      · have first : ResumeFrame p r := by
          split at shared
          · exact shared.frame
          · exact shared ▸ .refl _
        rcases h with ⟨_, h⟩ | ⟨_, eq⟩
        · exact (first.trans h.frame).answered
        · cases eq
          exact (first.trans ((explained_judged ..).trans (refused_judged ..)).frame).answered
      · cases h
    | row::second::rest, h =>
      rcases h with ⟨_, r, ⟨alerts, grown, h⟩, eq⟩ | ⟨_, h⟩
      · cases eq
        have first : Answered p {p with alerts} := ⟨rfl, rfl, rfl, rfl, rfl, by simp [grown]⟩
        split at h
        · obtain ⟨mid, walk, rfl⟩ := h
          exact (first.then (walk.rel ResumeFrame.refl .trans ExplainsShared.frame)).then
            ((explained_judged ..).trans (refused_judged ..)).frame
        · subst h
          exact first.then ((explained_judged ..).trans (refused_judged ..)).frame
      · cases h

/-- An answer to a search fails only where no true host gives it. -/
theorem ResolvesMatches.faulted {t p key range rows s q} (h : ResolvesMatches t p key range rows (.Err s,q)) : ∃ domain, s = Handler.unavailable domain := by
  have fill {r n} (h : Fills t r n (.Err s,q)) : ∃ domain, s = Handler.unavailable domain := by
    rcases h with ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ | ⟨_, e⟩ <;> cases e; exact ⟨_, rfl⟩
  unfold ResolvesMatches at h
  cases needs : t.needs.val with
  | nil => rw [needs] at h; cases h; exact ⟨_, rfl⟩
  | cons n ns =>
    rw [needs] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · match rows, h with
        | [], ⟨_, _, e⟩ => cases e
        | [_], .inl ⟨_, h⟩ => exact fill h
        | [_], .inr ⟨_, _, _, e⟩ => cases e
        | _ :: _ :: _, ⟨_, _, _, _, e⟩ => cases e
      · cases h; exact ⟨_, rfl⟩
    · match rows, h with
      | [], ⟨_, _, e⟩ => cases e
      | [_], .inl ⟨_, _, _, h⟩ =>
        rcases h with ⟨_, h⟩ | ⟨_, e⟩
        · exact fill h
        · cases e
      | [_], .inr ⟨_, h⟩ => cases h; exact ⟨_, rfl⟩
      | _ :: _ :: _, .inl ⟨_, _, _, e⟩ => cases e
      | _ :: _ :: _, .inr ⟨_, h⟩ => cases h; exact ⟨_, rfl⟩

private theorem release_read (r : Release) : Tests (Release.Insts.CoreCmpPartialEqRelease.eq r .ResolveRead)
    (r = .ResolveRead) := by cases r <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

private theorem fill {p : Pending} (t : Task) (h : t.release = .ResolveRead) (n : name.Name) :
    Gives Eq (Pending.fill p n) (Fills t p n) := by
  unfold Pending.fill
  by_cases one : p.effects.val.length = 1
  · have eq : Vec.len p.effects = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by simpa)
    have lt : FirstSlot.val < p.effects.val.length := by simp [one]
    cases batch : p.batch_denial <;>
      simp [eq, Handler.fault, core.option.Option.is_some, nameClone, Vec.index_mut_usize_eq, Vec.deref_eq,
        Slice.index_mut_usize_of_lt p.effects FirstSlot lt, alloc.string.String.deref, alloc.string.String.as_str] <;>
      exact (ret rfl).same fun out => by simp [Fills, Pick, h, one, batch, HostFault, WithEffect]
  · have ne : Vec.len p.effects ≠ (⟨1, by decide⟩ : Std.Usize) := fun h => one (by simpa using congrArg UScalar.val h)
    simp [bne_iff_ne.mpr ne, alloc.string.String.deref, alloc.string.String.as_str, Handler.fault]
    exact (ret rfl).same fun out => by simp [Fills, Pick, h, one, HostFault]

private theorem fills_if (p : Pending) (t : Task) (n : name.Name) {b : Bool} (i : b = true ↔ t.release = .ResolveRead) :
    Gives Eq (if b then Pending.fill p n else Result.ok (core.result.Result.Ok (), p)) (Fills t p n) := by
  cases b with
  | true => exact fill t (i.mp rfl) n
  | false =>
    have no : t.release ≠ .ResolveRead := fun h => Bool.false_ne_true (i.mpr h)
    exact (ret rfl).same fun out => by simp [Fills, Pick, no]

private theorem no_match {p : Pending} {n : Need} (at_ : Placed p n.item) :
    Gives Eq (do
      let q ← if n.addressed then Result.ok p else Pending.explain p n.item INDEPENDENT n.order n.denial
      if n.disclose then do
        let r ← Pending.lose q n.item n.addressed
        Result.ok (core.result.Result.Ok (), r)
      else do
        let r ← Pending.refuse q n.item
        Result.ok (core.result.Result.Ok (), r) : Result ApplyResult) (fun out => ∃ q, NoMatch p n q ∧ out = (.Ok (),q)) := by
  let q := if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial
  have placed : Placed q n.item := by
    simp only [q]; split
    · exact at_
    · exact (explained_judged ..).placed at_
  extract_lets -underBinder +onlyGivenNames jp
  refine via (y := jp q) (by cases a : n.addressed <;> simp [q, a, explain at_]) ?_
  dsimp only [jp]
  cases d : n.disclose with
  | true =>
    obtain ⟨r, _, run, rfl, spec⟩ := lose placed n.addressed
    simp only [ite_true, run, bind_ok]
    exact (ret rfl).same fun out => by simp [NoMatch, Pick, d, q, spec]
  | false =>
    simp only [Bool.false_eq_true, ite_false, refuse placed, bind_ok]
    exact (ret rfl).same fun out => by simp [NoMatch, Pick, d, q]

private theorem many_matches {p : Pending} {n : Need} (at_ : Placed p n.item) (primary : server.Status) (key : Str)
    (rows : Slice server.Observation) (room : p.alerts.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (do
      let v ← Vec.push p.alerts (ResolutionAlert key)
      if n.addressed then do
        let q ← Pending.resolve_loop ⟨rows.val⟩ {p with alerts := v} n.item
        let r ← Pending.explain q n.item MATCHED (⟨0, by decide⟩ : Std.Usize) primary
        let s ← Pending.refuse r n.item
        Result.ok (core.result.Result.Ok (), s)
      else do
        let q ← Pending.explain {p with alerts := v} n.item INDEPENDENT n.order n.denial
        let r ← Pending.refuse q n.item
        Result.ok (core.result.Result.Ok (), r) : Result ApplyResult) (fun out => ∃ q, ManyMatches p primary n key rows.val q ∧ out = (.Ok (),q)) := by
  let alerts : Vec policy.Alert := ⟨p.alerts.val ++ [ResolutionAlert key], by simpa using room⟩
  have push : Vec.push p.alerts (ResolutionAlert key) = .ok alerts := Vec.push_eq_ok_iff.mpr rfl
  have only (v : Vec policy.Alert) : v.val = p.alerts.val ++ [ResolutionAlert key] ↔ v = alerts :=
    ⟨fun eq => Slice.val_inj (show v.val = alerts.val from eq), fun h => h.symm ▸ rfl⟩
  have placed : Placed {p with alerts} n.item := ⟨at_.verdict, at_.status, at_.effect⟩
  rw [push, bind_ok]
  cases a : n.addressed with
  | true =>
    obtain ⟨q, _, run, rfl, spec⟩ := explain_rows placed rows
    have there : Placed q n.item :=
      (((spec _).mpr rfl).rel Judged.refl .trans ExplainsShared.judged).placed placed
    simp only [ite_true, run, bind_ok, explain there, refuse ((explained_judged ..).placed there)]
    exact (ret rfl).same fun out => by simp [ManyMatches, only, a, spec]
  | false =>
    simp only [Bool.false_eq_true, ite_false, explain placed, bind_ok, refuse ((explained_judged ..).placed placed)]
    exact (ret rfl).same fun out => by simp [ManyMatches, only, a]

private theorem one_match {p : Pending} {t : Task} {n : Need} (at_ : Placed p n.item) (key : Str) (row : server.Observation) :
    Gives Eq (do
      let passed ← server.flow.passes p key row
      let fills ← server.flow.Release.Insts.CoreCmpPartialEqRelease.eq t.release server.flow.Release.ResolveRead
      let (self1, row1) ← if n.addressed then do
          let self2 ← Pending.explain_shared p n.item row.name
          Result.ok (self2, row)
        else Result.ok (p, row)
      if passed then
        if fills then Pending.fill self1 row1.name else Result.ok (core.result.Result.Ok (), self1)
      else do
        let group ← server.flow.matched_group n.addressed
        let self2 ← Pending.explain self1 n.item group n.order n.denial
        let self3 ← Pending.refuse self2 n.item
        Result.ok (core.result.Result.Ok (), self3)) (OneMatch t p n key row) := by
  obtain ⟨passed, passCall, passSpec⟩ := passes_exact p key row
  obtain ⟨fills, fillCall, fillSpec⟩ := release_read t.release
  obtain ⟨q, _, shared, rfl, sharing⟩ : Gives Eq (if n.addressed then Pending.explain_shared p n.item row.name else Result.ok p)
      (fun q => if n.addressed then ExplainsShared n.item row.name p q else q = p) := by
    cases n.addressed
    · exact ret rfl
    · exact explain_shared at_ row.name
  have placed : Placed q n.item := by
    have := (sharing _).mpr rfl
    split at this
    · exact this.judged.placed at_
    · exact this ▸ at_
  have group : server.flow.matched_group n.addressed =
      Result.ok (if n.addressed then MATCHED else INDEPENDENT) := by cases n.addressed <;> rfl
  refine Gives.same (Q := Pick (Passes p key row) (Fills t q row.name)
      (· = (.Ok (), RefuseNow
        (Explained q n.item (if n.addressed then MATCHED else INDEPENDENT) n.order n.denial) n.item))) ?_
    fun out => by simp only [OneMatch, sharing, exists_eq_left]
  refine via (y := do
    if passed then
      if fills then Pending.fill q row.name else Result.ok (core.result.Result.Ok (), q)
    else do
      let group ← server.flow.matched_group n.addressed
      let r ← Pending.explain q n.item group n.order n.denial
      let s ← Pending.refuse r n.item
      Result.ok (core.result.Result.Ok (), s)) ?_ ?_
  · simp only [passCall, fillCall, bind_ok]
    cases a : n.addressed <;> simp only [a, Bool.false_eq_true, ite_true, ite_false] at shared ⊢
    · cases shared; rfl
    · simp only [shared, bind_ok]
  refine pick_iff passSpec (fun _ => fills_if q t row.name fillSpec) fun _ => ?_
  simp only [group, bind_ok, explain placed, refuse ((explained_judged ..).placed placed)]
  exact ret rfl

private theorem loses_then {p : Pending} {n : Need} (at_ : Placed p n.item) :
    Gives Eq (do
      let q ← Pending.lose p n.item n.addressed
      Result.ok (core.result.Result.Ok (), q) : Result ApplyResult)
      (fun out => ∃ q, Loses p n.item n.addressed q ∧ out = (.Ok (),q)) := by
  obtain ⟨q, _, run, rfl, spec⟩ := lose at_ n.addressed
  rw [run, bind_ok]
  exact (ret rfl).same fun out => by simp [spec]

private theorem hidden_matches {p : Pending} {t : Task} (taskAt : p.tasks.val[p.cursor.val]? = some t) {key range}
    (work : t.work = .Resolve key range) {n : Need} (needAt : t.needs.val[FirstSlot.val]? = some n) (at_ : Placed p n.item)
    (room : p.alerts.val.length + 1 < UScalarTy.Usize.size) (rows : Slice server.Observation) :
    Gives Eq (Pending.resolve_hidden p rows) (HiddenMatches t p n key range rows.val) := by
  have fault : server.Status.fault p.domain = .ok (Handler.unavailable p.domain) := Handler.fault _
  have empties : core.slice.Slice.is_empty rows = .ok (decide (rows.val = [])) := Primitives.slice_is_empty_exact _
  obtain ⟨valid, validCall, validSpec⟩ := are_candidates p range rows
  obtain ⟨fills, fillCall, fillSpec⟩ := release_read t.release
  have alert : policy.Alert.non_unique key ResumeRoot = .ok (ResolutionAlert key) := rfl
  unfold Pending.resolve_hidden HiddenMatches
  simp only [SchemaRules.index_known taskAt, bind_ok, work, SchemaRules.index_known needAt, fillCall, validCall,
    alloc.string.String.deref, alloc.string.String.as_str, fault, empties, nameRoot, alert]
  refine pick_iff validSpec (fun _ => ?_) fun _ => ret rfl
  match shape : rows.val with
  | [] =>
    have few : ¬ Slice.len rows > (⟨1, by decide⟩ : Std.Usize) := by
      change ¬ 1 < (Slice.len rows).val; simp [shape]
    simp only [few, ite_false, decide_true, ite_true]
    exact loses_then at_
  | [row] =>
    have few : ¬ Slice.len rows > (⟨1, by decide⟩ : Std.Usize) := by
      change ¬ 1 < (Slice.len rows).val; simp [shape]
    have read : Slice.index_usize rows FirstSlot = .ok row :=
      (Slice.index_usize_of_lt rows FirstSlot (by simp [shape])).trans (by simp [shape])
    obtain ⟨passed, passCall, passSpec⟩ := passes_exact p key row
    simp only [few, ite_false, reduceCtorEq, decide_false, Bool.false_eq_true, read, bind_ok, passCall]
    exact pick_iff passSpec (fun _ => fills_if p t row.name fillSpec) fun _ => loses_then at_
  | row::second::rest =>
    have many : Slice.len rows > (⟨1, by decide⟩ : Std.Usize) := by
      change 1 < (Slice.len rows).val; simp [shape]
    let alerts : Vec policy.Alert := ⟨p.alerts.val ++ [ResolutionAlert key], by simpa using room⟩
    have push : Vec.push p.alerts (ResolutionAlert key) = .ok alerts := Vec.push_eq_ok_iff.mpr rfl
    have only (v : Vec policy.Alert) : v.val = p.alerts.val ++ [ResolutionAlert key] ↔ v = alerts :=
      ⟨fun eq => Slice.val_inj (show v.val = alerts.val from eq), fun h => h.symm ▸ rfl⟩
    simp only [many, ite_true, push, bind_ok]
    exact (loses_then (p := {p with alerts}) ⟨at_.verdict, at_.status, at_.effect⟩).same fun out => by simp only [only, exists_eq_left]

set_option linter.unusedSimpArgs false in
theorem resolve_exact {p : Pending} (safe : Resumable p) {t : Task}
    (taskAt : p.tasks.val[p.cursor.val]? = some t) {key range} (work : t.work = .Resolve key range)
    (rows : Slice server.Observation) :
    Gives Eq (Pending.resolve p rows) (ResolvesMatches t p key range rows.val) := by
  have fault : server.Status.fault p.domain = .ok (Handler.unavailable p.domain) := Handler.fault _
  have empties : core.slice.Slice.is_empty rows = .ok (decide (rows.val = [])) := Primitives.slice_is_empty_exact _
  unfold Pending.resolve ResolvesMatches
  simp only [SchemaRules.index_known taskAt, bind_ok, work]
  cases needs : t.needs.val with
  | nil =>
    simp only [empty, needs, decide_true, bind_ok, ite_true, alloc.string.String.deref, alloc.string.String.as_str, fault]
    exact ret rfl
  | cons n ns =>
    have needAt : t.needs.val[FirstSlot.val]? = some n := by rw [needs]; rfl
    have mem : n ∈ t.needs.val := by rw [needs]; exact List.mem_cons_self
    have at_ : Placed p n.item :=
      safe.aligned.placed ((safe.aligned.tasks t (List.mem_of_getElem? taskAt)).needs n mem)
    have room : p.alerts.val.length + 1 < UScalarTy.Usize.size := by
      have := safe.alertRoom; have := safe.live; omega
    obtain ⟨hidden, test, hides⟩ := role_test n.role .Hidden
    simp only [empty, needs, reduceCtorEq, decide_false, bind_ok, Bool.false_eq_true, ite_false,
      SchemaRules.index_known needAt, Handler.statusClone, empties, test]
    refine pick_iff hides (fun _ => hidden_matches taskAt work needAt at_ room rows) fun _ => ?_
    unfold KnownMatches
    obtain ⟨valid, validCall, validSpec⟩ := are_candidates p range rows
    match shape : rows.val with
    | [] => simpa only [shape, decide_true, ite_true, bind_ok] using no_match at_
    | row::rest =>
      simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, validCall, bind_ok]
      rw [shape] at validSpec
      cases valid with
      | false =>
        have no : ¬ AllCandidates p range (row::rest) := fun h => Bool.false_ne_true (validSpec.mpr h)
        simp only [Bool.false_eq_true, ite_false, alloc.string.String.deref, alloc.string.String.as_str, bind_ok, fault]
        refine (ret rfl).same fun out => ?_
        cases rest <;> simp [Pick, no, HostFault]
      | true =>
        have yes := validSpec.mp rfl
        cases rest with
        | nil =>
          have one : Slice.len rows = (⟨1,by decide⟩ : Std.Usize) := UScalar.val_inj (by simp [shape])
          have read : Slice.index_usize rows FirstSlot = .ok row :=
            (Slice.index_usize_of_lt rows FirstSlot (by simp [shape])).trans (by simp [shape])
          simp only [ite_true, one, bne_self_eq_false, Bool.false_eq_true, ite_false, read, bind_ok]
          exact (one_match at_ key row).same fun out => by simp [Pick, yes]
        | cons second rest =>
          have many : Slice.len rows ≠ (⟨1,by decide⟩ : Std.Usize) := by
            intro h
            have values := congrArg UScalar.val h
            simp [shape] at values
          have alert : policy.Alert.non_unique key ResumeRoot = .ok (ResolutionAlert key) := rfl
          simp only [ite_true, bne_iff_ne.mpr many, alloc.string.String.deref, alloc.string.String.as_str, bind_ok,
            nameRoot, alert, core.slice.iter.into_iter_eq_ok]
          rw [← shape] at yes ⊢
          exact (many_matches at_ t.denial key rows room).same fun out => by simp [Pick, yes]

set_option linter.unusedSimpArgs false in
theorem apply_matches {p : Pending} (safe : Resumable p) {t : Task}
    (taskAt : p.tasks.val[p.cursor.val]? = some t) {key range}
    (work : t.work = .Resolve key range) (revision : Str) (rows : Vec server.Observation) :
    Gives Eq (Pending.apply p (.Matches revision rows))
      (Pick (revision = p.revision) (ResolvesMatches t p key range rows.val) (· = HostFault p)) := by
  simp only [Pending.apply, SchemaRules.index_known taskAt, bind_ok, work, Lookup.equal]
  by_cases rev : revision = p.revision
  · simp only [rev, decide_true, ite_true, Vec.deref_eq]
    exact (resolve_exact safe taskAt work rows).same fun out => by simp [Pick]
  · simp only [rev, decide_false, Bool.false_eq_true, ite_false, alloc.string.String.deref, alloc.string.String.as_str,
      bind_ok, Handler.fault]
    exact (ret rfl).same (fun out => by simp [Pick,rev,HostFault])

#print axioms resolve_exact
end AuthzProof.Enforcement
