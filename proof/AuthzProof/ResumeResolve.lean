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
/-- Each independent requirement of this item that waits for the row. -/
noncomputable def SharedDenials (item : Option Std.Usize) (p : Pending) (ns : List Need) : Pending :=
  ns.foldl (fun q n => if n.item = item ∧ n.group = INDEPENDENT then Explained q item INDEPENDENT n.order n.denial else q) p

def ExplainsShared (item : Option Std.Usize) (n : name.Name) (p q : Pending) : Prop :=
  ∃ i, FirstReading p.tasks.val n i ∧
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
          SchemaRules.index_known read, bind_ok, same, SharedDenials, List.foldl_cons, List.foldl_nil, ← means]
        cases b <;> by_cases g : n.group = INDEPENDENT <;>
          simp [g, explain start.1, inc, Handler.statusClone]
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
  obtain ⟨i, _, run, rfl, spec⟩ := first_reading p.tasks n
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
  threads (fun x => Pending.resolve_loop.body item x.1 x.2) (fun r => ExplainsShared item r.name) (Placed · item)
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

/-- One row matched. Its own requirement decides. -/
def OneMatch (t : Task) (p : Pending) (n : Need) (key : Str) (row : server.Observation) (out : ApplyResult) : Prop :=
  ∃ q, (if n.addressed then ExplainsShared n.item row.name p q else q = p) ∧
    Pick (Passes p key row)
      (Pick (t.release = .ResolveRead)
        (Pick (q.effects.val.length = 1 ∧ q.batch_denial = none)
          (· = (.Ok (), WithEffect q FirstSlot (.Read row.name))) (· = HostFault q))
        (· = (.Ok (),q)))
      (· = (.Ok (), RefuseNow
        (Explained q n.item (if n.addressed then MATCHED else INDEPENDENT) n.order n.denial) n.item)) out

def ResolvesMatches (t : Task) (p : Pending) (key : Str) (range : domain.Pattern) (rows : List server.Observation)
    (out : ApplyResult) : Prop :=
  match t.needs.val with
  | [] => out = HostFault p
  | n::_ =>
    match rows with
    | [] => ∃ q, NoMatch p n q ∧ out = (.Ok (),q)
    | [row] => Pick (AllCandidates p range [row]) (OneMatch t p n key row) (· = HostFault p) out
    | many => Pick (AllCandidates p range many) (fun out => ∃ q, ManyMatches p t.denial n key many q ∧ out = (.Ok (),q))
      (· = HostFault p) out

theorem ExplainsShared.frame {item n p q} (h : ExplainsShared item n p q) : ResumeFrame p q := h.judged.frame

theorem ResolvesMatches.answered {t p key range rows q} (h : ResolvesMatches t p key range rows (.Ok (),q)) :
    Answered p q := by
  unfold ResolvesMatches at h
  cases needs : t.needs.val with
  | nil => rw [needs] at h; cases h
  | cons n ns =>
    rw [needs] at h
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
        rcases h with ⟨_, ⟨_, ⟨_, eq⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩ <;> cases eq
        · exact (first.trans (effect_frame ..)).answered
        · exact first.answered
        · exact (first.trans ((explained_judged ..).trans (refused_judged ..)).frame).answered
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

private theorem release_read (r : Release) : Tests (Release.Insts.CoreCmpPartialEqRelease.eq r .ResolveRead)
    (r = .ResolveRead) := by cases r <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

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
  have placed : Placed {p with alerts} n.item := ⟨at_.verdict, at_.status⟩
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

set_option linter.unusedSimpArgs false in
private theorem one_match {p : Pending} {t : Task} {n : Need} (at_ : Placed p n.item) (key : Str) (row : server.Observation) :
    Gives Eq (do
      let passed ← server.flow.passes p key row
      let fills ← server.flow.Release.Insts.CoreCmpPartialEqRelease.eq t.release server.flow.Release.ResolveRead
      let (self1, row1) ← if n.addressed then do
          let self2 ← Pending.explain_shared p n.item row.name
          Result.ok (self2, row)
        else Result.ok (p, row)
      if passed then
        if fills then
          let i1 := Vec.len self1.effects
          if i1 != (⟨1, by decide⟩ : Std.Usize) then do
            let s ← alloc.string.String.deref self1.domain
            let s1 ← server.Status.fault s
            Result.ok (core.result.Result.Err s1, self1)
          else
            let b3 := core.option.Option.is_some self1.batch_denial
            if b3 then do
              let s ← alloc.string.String.deref self1.domain
              let s1 ← server.Status.fault s
              Result.ok (core.result.Result.Err s1, self1)
            else do
              let n ← name.Name.Insts.CoreCloneClone.clone row1.name
              let (_, back) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice server.Effect) self1.effects (⟨0, by decide⟩ : Std.Usize)
              let v := back (server.Effect.Read n)
              Result.ok (core.result.Result.Ok (), {self1 with effects := v})
        else Result.ok (core.result.Result.Ok (), self1)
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
  have means (out : ApplyResult) : OneMatch t p n key row out ↔
      Pick (passed = true) (Pick (fills = true) (Pick (q.effects.val.length = 1 ∧ q.batch_denial = none)
          (· = (.Ok (), WithEffect q FirstSlot (.Read row.name))) (· = HostFault q)) (· = (.Ok (),q)))
        (· = (.Ok (), RefuseNow
          (Explained q n.item (if n.addressed then MATCHED else INDEPENDENT) n.order n.denial) n.item)) out := by
    simp only [OneMatch, sharing, exists_eq_left, ← passSpec, ← fillSpec]
  let rest (q : Pending) : Result ApplyResult := do
    if passed then
      if fills then
        if Vec.len q.effects != (⟨1, by decide⟩ : Std.Usize) then do
          let s ← alloc.string.String.deref q.domain
          let s1 ← server.Status.fault s
          Result.ok (core.result.Result.Err s1, q)
        else if core.option.Option.is_some q.batch_denial then do
          let s ← alloc.string.String.deref q.domain
          let s1 ← server.Status.fault s
          Result.ok (core.result.Result.Err s1, q)
        else do
          let n ← name.Name.Insts.CoreCloneClone.clone row.name
          let (_, back) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice server.Effect) q.effects (⟨0, by decide⟩ : Std.Usize)
          Result.ok (core.result.Result.Ok (), {q with effects := back (server.Effect.Read n)})
      else Result.ok (core.result.Result.Ok (), q)
    else do
      let group ← server.flow.matched_group n.addressed
      let r ← Pending.explain q n.item group n.order n.denial
      let s ← Pending.refuse r n.item
      Result.ok (core.result.Result.Ok (), s)
  refine via (y := rest q) ?_ ?_
  · simp only [passCall, fillCall, bind_ok, rest]
    cases a : n.addressed <;> simp only [a, Bool.false_eq_true, ite_true, ite_false] at shared ⊢
    · cases shared; rfl
    · simp only [shared, bind_ok]
  dsimp only [rest]
  cases passed with
  | false =>
    have group : server.flow.matched_group n.addressed =
        Result.ok (if n.addressed then MATCHED else INDEPENDENT) := by cases n.addressed <;> rfl
    simp only [Bool.false_eq_true, ite_false, group, bind_ok, explain placed, refuse ((explained_judged ..).placed placed)]
    exact (ret rfl).same fun out => by simp [means, Pick]
  | true =>
    cases fills with
    | false => exact (ret rfl).same fun out => by simp [means, Pick]
    | true =>
      by_cases one : q.effects.val.length = 1
      · have eq : Vec.len q.effects = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by simpa)
        have lt : FirstSlot.val < q.effects.val.length := by simp [one]
        cases batch : q.batch_denial <;>
          simp [eq, batch, Handler.fault, core.option.Option.is_some, nameClone, Vec.index_mut_usize_eq, Vec.deref_eq,
            Slice.index_mut_usize_of_lt q.effects FirstSlot lt, alloc.string.String.deref, alloc.string.String.as_str] <;>
          exact (ret rfl).same fun out => by simp [means, Pick, one, batch, HostFault, WithEffect]
      · have ne : Vec.len q.effects ≠ (⟨1, by decide⟩ : Std.Usize) := fun h => one (by simpa using congrArg UScalar.val h)
        simp [bne_iff_ne.mpr ne, alloc.string.String.deref, alloc.string.String.as_str, Handler.fault]
        exact (ret rfl).same fun out => by simp [means, Pick, one, HostFault]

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
    obtain ⟨valid, validCall, validSpec⟩ := are_candidates p range rows
    simp only [empty, needs, reduceCtorEq, decide_false, bind_ok, Bool.false_eq_true, ite_false,
      SchemaRules.index_known needAt, Handler.statusClone, empties]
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
