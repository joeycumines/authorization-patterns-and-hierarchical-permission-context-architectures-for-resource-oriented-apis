module
public import AuthzProof.ResumePolicy
public import AuthzProof.AdvanceCursor

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Grants Gives

def Upserts (p : Pending) (item : Option Std.Usize) : Prop :=
  p.kind = .Write ∧ match item with
  | none => p.allow_missing = true
  | some i => ∃ plan write, p.plan = some plan ∧ plan.writes.val[i.val]? = some write ∧ write.upsert = true

private theorem not_write (k : server.ReadKind) :
    core.cmp.PartialEq.ne.trait_default server.ReadKind.Insts.CoreCmpPartialEqReadKind k .Write =
      .ok (match k with | .Write => false | _ => true) := by cases k <;> rfl

theorem upserts (p : Pending) (item : Option Std.Usize) :
    Tests (Pending.upsert p item) (Upserts p item) := by
  unfold Pending.upsert Upserts
  rw [not_write, bind_ok]
  cases kind : p.kind <;> first | exact ⟨false, rfl, by simp⟩ | skip
  cases item with
  | none => exact ⟨p.allow_missing, rfl, by simp⟩
  | some i =>
    cases selected : p.plan with
    | none => exact ⟨false, rfl, by simp⟩
    | some plan =>
      by_cases lt : i.val < plan.writes.val.length
      · have more : i < Slice.len plan.writes := by change i.val < (Slice.len plan.writes).val; simpa
        simp [Tests, request.Plan.impl.writes, Vec.deref_eq, request.WriteSelection.impl.upsert,
          more, Slice.index_usize_of_lt plan.writes i lt, List.getElem?_eq_getElem lt]
      · have stop : ¬ i < Slice.len plan.writes := by
          change ¬ i.val < (Slice.len plan.writes).val
          simpa only [Slice.len_val] using lt
        simp [Tests, request.Plan.impl.writes, Vec.deref_eq, stop,
          List.getElem?_eq_none (Nat.le_of_not_gt lt)]

def HidesAbsence (item : Option Std.Usize) (n : Need) : Prop :=
  n.addressed = true ∧ n.disclose_missing = false ∧ n.item = item

def OpaqueRefusal (ns : List Need) (item : Option Std.Usize) (s : Option server.Status) : Prop :=
  ∃ n, Scan.Lookup (HidesAbsence item) ns n ∧ s = n.map (·.denial)

private theorem belongs (n : Need) (item : Option Std.Usize) :
    Tests (Need.belongs_to n item) (n.item = item) := by
  cases h : n.item <;> cases item <;> simp [Tests, Need.belongs_to, h]

theorem opaque_refusal_exact (ns : Slice Need) (item : Option Std.Usize) :
    Gives Eq (Pending.opaque_refusal ns item) (OpaqueRefusal ns.val item) := by
  let body := Pending.opaque_refusal_loop.body item
  have scan (xs : List Need) : ∃ n,
      iterate body (xs.length + 1) ⟨xs⟩ = .ok (n.map (·.denial)) ∧
      Scan.Lookup (HidesAbsence item) xs n := by
    induction xs with
    | nil => exact ⟨none, rfl, by simp [Scan.Lookup]⟩
    | cons n xs ih =>
      obtain ⟨b, call, spec⟩ := belongs n item
      by_cases hides : HidesAbsence item n
      · have stop : body ⟨n::xs⟩ = .ok (.done (some n.denial)) := by
          simp [body, Pending.opaque_refusal_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
            hides.1, hides.2.1, call, spec.mpr hides.2.2, Handler.statusClone]
        exact ⟨some n, SchemaRules.iterate_done stop, Scan.First.cons.mpr (.inl ⟨rfl,hides⟩)⟩
      · have step : body ⟨n::xs⟩ = .ok (.cont ⟨xs⟩) := by
          cases a : n.addressed <;> cases m : n.disclose_missing <;> cases b <;>
            simp_all [body, Pending.opaque_refusal_loop.body, core.slice.iter.IteratorSliceIter.next_cons,
              HidesAbsence]
        obtain ⟨found, run, law⟩ := ih
        refine ⟨found, (SchemaRules.iterate_step step).trans run, ?_⟩
        cases found <;> simpa [Scan.Lookup, Scan.First.cons, hides] using law
  obtain ⟨n, run, matched⟩ := scan ns.val
  refine Gives.of_total ⟨_, run, ⟨n,matched,rfl⟩⟩ ?_
  rintro _ _ ⟨a, h, rfl⟩ ⟨b, h', rfl⟩
  rw [h.unique h']

def EarlierNeed (p : Pending) (n : Need) (i : Std.Usize) : Prop :=
  ∃ first, p.failed_at.val[i.val]? = some first ∧ n.order.val < first.val

def WithOrderedFinding (p : Pending) (i order : Std.Usize) (s : server.Status) : Pending :=
  {WithFinding p i s with failed_at := p.failed_at.set i order}

theorem ordered_finding_frame (p : Pending) (i j : Std.Usize) (s : server.Status) :
    ResumeFrame p (WithOrderedFinding p i j s) :=
  ⟨rfl,rfl,by simp [WithOrderedFinding, WithFinding],rfl,
    by simp [WithOrderedFinding],rfl,rfl,rfl⟩

def DenyingNeed (p : Pending) (n : Need) (s : server.Status) (hidden : Bool) (out : ApplyResult) : Prop :=
  match n.item with
  | none => out = (.Err s,p)
  | some i => Pick (p.partial = true)
      (Pick (hidden = true ∨ EarlierNeed p n i)
        (· = (.Ok (), WithOrderedFinding p i (if hidden then FirstSlot else n.order) s))
        (· = (.Ok (),p)))
      (· = (.Ok (), {p with refuse_after := some p.outer})) out

def ExposesAbsence (p : Pending) (n : Need) (out : ApplyResult) : Prop :=
  match n.item with
  | some i => Pick (DeniedSlot (p.statuses.val[i.val]?.join)) (· = (.Ok (),p))
      (· = (.Ok (), WithFinding p i (Handler.absent p.domain))) out
  | none => Pick (p.kind = .Delete ∧ p.allow_missing = true ∧ n.addressed = true ∧ p.effects.val.length = 1)
      (· = (.Ok (), WithEffect p FirstSlot .NoChange)) (· = (.Ok (), {p with missing := true})) out

def ObservesNeed (t : Task) (row : server.Observation) (absent : Bool) (n : Need)
    (p : Pending) (out : ApplyResult) : Prop :=
  Pick (Passes p n.key row) (· = (.Ok (),p))
    (fun r => ∃ s, OpaqueRefusal t.needs.val n.item s ∧
      Pick (¬ Upserts p n.item ∧ s.isSome = true)
        (fun r => ∃ status, s = some status ∧ DenyingNeed p n status true r)
        (Pick (absent = true ∧ n.disclose_missing = true ∧ ¬ Upserts p n.item)
          (ExposesAbsence p n) (DenyingNeed p n n.denial false)) r) out

theorem DenyingNeed.frame {p n s hidden out} (h : DenyingNeed p n s hidden out) :
    ResumeFrame p out.2 := by
  unfold DenyingNeed at h
  cases item : n.item <;> rw [item] at h
  · subst out; exact .refl _
  · rcases h with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩
    · exact ordered_finding_frame ..
    · exact .refl _
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ExposesAbsence.frame {p n out} (h : ExposesAbsence p n out) : ResumeFrame p out.2 := by
  unfold ExposesAbsence at h
  cases item : n.item <;> rw [item] at h
  · rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact effect_frame ..
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .refl _
    · exact finding_frame ..

theorem ObservesNeed.frame {t row absent n p out} (h : ObservesNeed t row absent n p out) :
    ResumeFrame p out.2 := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,_,outcome⟩
  · exact .refl _
  rcases outcome with ⟨_,_,_,h⟩ | ⟨_,⟨_,h⟩ | ⟨_,h⟩⟩
  · exact DenyingNeed.frame h
  · exact ExposesAbsence.frame h
  · exact DenyingNeed.frame h

private theorem recorded_item (slots : Vec (Option server.Status)) (i : Std.Usize)
    (lt : i.val < slots.val.length) (s : server.Status) :
    ∃ next, record_item slots i s = .ok next ∧ ∀ out,
      Pick (DeniedSlot (slots.val[i.val]?.join)) (· = slots) (· = slots.set i (some s)) out ↔ out = next := by
  simp only [record_item, Vec.index_usize_eq, Vec.deref_eq, Slice.index_usize_of_lt slots i lt,
    bind_ok, List.getElem?_eq_getElem lt]
  cases cell : slots.val[i.val] with
  | none =>
    exact ⟨slots.set i (some s), by simp [Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt slots i lt],
      fun out => by simp [Pick, DeniedSlot]⟩
  | some s =>
    obtain ⟨f,d,a⟩ := s
    cases f with
    | AllFailed message entries =>
      exact ⟨slots.set i (some s), by simp [server.Status.code, server.Status.refusal,
        show server.Code.Insts.CoreCmpPartialEqCode.eq .Aborted .PermissionDenied = .ok false from rfl,
        Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt slots i lt],
        fun out => by simp [Pick, DeniedSlot]⟩
    | Single refusal =>
      cases refusal
      case Denied => exact ⟨slots, rfl, fun out => by simp [Pick, DeniedSlot]⟩
      all_goals
        refine ⟨slots.set i (some s), ?_, fun out => by simp [Pick, DeniedSlot]⟩
        change (slots.index_mut_usize i >>= _) = _
        rw [Slice.index_mut_usize_of_lt slots i lt, bind_ok]

theorem delete_test (k : server.ReadKind) :
    Tests (server.ReadKind.Insts.CoreCmpPartialEqReadKind.eq k .Delete) (k = .Delete) := by
  cases k <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

set_option maxHeartbeats 1800000 in
set_option maxErrors 12 in
set_option linter.unusedSimpArgs false in
theorem observe_requirement_exact {p : Pending} (state : Resumable p)
    {t : Task} (taskAt : p.tasks.val[p.cursor.val]? = some t)
    (row : server.Observation) (absent : Bool) (i : Std.Usize) {n : Need}
    (needAt : t.needs.val[i.val]? = some n) :
    Gives Eq (Pending.observe_requirement p row i absent) (ObservesNeed t row absent n p) := by
  obtain ⟨b, pass, passed⟩ := passes_exact p n.key row
  obtain ⟨u, upsert, upserting⟩ := upserts p n.item
  obtain ⟨s, _, hiddenCall, rfl, opacity⟩ := opaque_refusal_exact t.needs n.item
  obtain ⟨d, isDelete, deleting⟩ := delete_test p.kind
  have member := List.mem_of_getElem? taskAt
  have slots := state.aligned.tasks t member
  have nmem := List.mem_of_getElem? needAt
  simp only [Pending.observe_requirement, SchemaRules.index_known taskAt, SchemaRules.index_known needAt, bind_ok, pass, upsert]
  cases b
  case true =>
    exact (ret rfl).same (fun out => by simp [ObservesNeed, Pick, ← passed])
  have relation (out : ApplyResult) : ObservesNeed t row absent n p out ↔
      Pick (u = false ∧ s.isSome = true)
        (fun r => ∃ status, s = some status ∧ DenyingNeed p n status true r)
        (Pick (absent = true ∧ n.disclose_missing = true ∧ u = false)
          (ExposesAbsence p n) (DenyingNeed p n n.denial false)) out := by
    cases u <;> simp [ObservesNeed, Pick, ← passed, ← upserting, opacity]
  simp only [Bool.false_eq_true, ite_false, hiddenCall, bind_ok]
  cases hItem : n.item
  case' none =>
    have hiddenCall' : Pending.opaque_refusal t.needs none = .ok s := by simpa [hItem] using hiddenCall
    by_cases singleton : p.effects.val.length = 1
    case' pos =>
      have eq : Vec.len p.effects = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by simpa)
      have lt : FirstSlot.val < p.effects.val.length := by simp [singleton]
      cases u <;> cases s <;> cases absent <;> cases disclosure : n.disclose_missing <;> cases d <;>
        cases permission : p.allow_missing <;> cases addressed : n.addressed <;>
        simp [hItem, hiddenCall', isDelete, eq, Handler.statusClone, Vec.index_mut_usize_eq, Vec.deref_eq,
          Slice.index_mut_usize_of_lt p.effects FirstSlot lt] <;>
        exact (ret rfl).same (fun out => by
          rw [relation]
          simp [Pick, hItem, DenyingNeed, ExposesAbsence, ← deleting, singleton, WithEffect,
            disclosure, permission, addressed])
    case' neg =>
      have ne : Vec.len p.effects ≠ (⟨1, by decide⟩ : Std.Usize) :=
        fun h => singleton (by simpa using congrArg UScalar.val h)
      cases u <;> cases s <;> cases absent <;> cases disclosure : n.disclose_missing <;> cases d <;>
        cases permission : p.allow_missing <;> cases addressed : n.addressed <;>
        simp [hItem, hiddenCall', isDelete, ne, Handler.statusClone] <;>
        exact (ret rfl).same (fun out => by
          rw [relation]
          simp [Pick, hItem, DenyingNeed, ExposesAbsence, ← deleting, singleton, WithEffect,
            disclosure, permission, addressed])
  case' some j =>
    have hiddenCall' : Pending.opaque_refusal t.needs (some j) = .ok s := by simpa [hItem] using hiddenCall
    have ltS := slots.needs n nmem j hItem
    have ltF : j.val < p.failed_at.val.length := by rw [state.aligned.order]; exact ltS
    have readF := Slice.index_usize_of_lt p.failed_at j ltF
    have writeS := Slice.index_mut_usize_of_lt p.statuses j ltS
    have writeF := Slice.index_mut_usize_of_lt p.failed_at j ltF
    have earlier : EarlierNeed p n j ↔ n.order < p.failed_at.val[j.val] := by
      simp only [EarlierNeed, List.getElem?_eq_getElem ltF, Option.some.injEq, exists_eq_left']
      rfl
    obtain ⟨next, record, which⟩ := recorded_item p.statuses j ltS (Handler.absent p.domain)
    have absentSpec (out : ApplyResult) : ExposesAbsence p n out ↔ out = (.Ok (), {p with statuses := next}) := by
      by_cases denied : DeniedSlot (p.statuses.val[j.val]?.join)
      · have only : p.statuses = next := (which _).mp (.inl ⟨denied,rfl⟩)
        simp [ExposesAbsence, hItem, Pick, denied, ← only]
      · have only : p.statuses.set j (some (Handler.absent p.domain)) = next :=
          (which _).mp (.inr ⟨denied,rfl⟩)
        simp [ExposesAbsence, hItem, Pick, denied, WithFinding, only]
    cases u <;> cases s <;> cases absent <;> cases disclosure : n.disclose_missing <;> cases mode : p.partial <;>
      by_cases first : n.order < p.failed_at.val[j.val] <;>
      simp [hItem, hiddenCall', Handler.statusClone, Vec.index_usize_eq, Vec.index_mut_usize_eq, Vec.deref_eq,
        readF, writeS, writeF, first, alloc.string.String.deref, alloc.string.String.as_str, Handler.missing, record] <;>
      exact (ret rfl).same (fun out => by
        rw [relation]
        simp [Pick, hItem, DenyingNeed, absentSpec, earlier, first, WithOrderedFinding, WithFinding,
          disclosure, mode])

end AuthzProof.Enforcement
