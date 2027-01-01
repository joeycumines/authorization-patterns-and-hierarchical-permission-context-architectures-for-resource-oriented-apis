module
public import AuthzProof.ResumeFilter

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives Grants

def ChosenID (id : Str) (target : name.Name) : Prop :=
  id.bytes.val = [] ∨ target.segments.val.getLast? = some id

set_option linter.unusedSimpArgs false in
theorem matches_id_exact (id : Str) (target : name.Name) :
    Tests (matches_id id target) (ChosenID id target) := by
  have idEmpty : core.str.Str.is_empty id = .ok (decide (id.bytes.val = [])) := empty _
  have targetEmpty : core.slice.Slice.is_empty target.segments = .ok (decide (target.segments.val = [])) := by
    simp only [core.slice.Slice.is_empty]
    cases target.segments.val <;> rfl
  unfold matches_id ChosenID
  rw [nameSegments, bind_ok, idEmpty, bind_ok]
  by_cases h : id.bytes.val = []
  · exact ⟨true, by simp [h], by simp [h]⟩
  by_cases emptyTarget : target.segments.val = []
  · exact ⟨false, by simp [h,targetEmpty,emptyTarget], by simp [h,emptyTarget]⟩
  let i : Std.Usize := target.segments.len
  let j : Std.Usize := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bound⟩
  have iVal : i.val = target.segments.val.length := Slice.len_val _
  have le : 1 ≤ i.val := by
    rw [iVal]
    exact List.length_pos_iff.mpr emptyTarget
  have jVal : j.val = target.segments.val.length - 1 := by
    change i.val - 1 = _
    rw [iVal]
  have idx : j.val < target.segments.val.length := by
    omega
  have atLast : target.segments.val.getLast? = some target.segments.val[j.val] := by
    rw [List.getLast?_eq_getElem?, ← jVal]
    exact List.getElem?_eq_getElem idx
  have sub : (Slice.len target.segments - (⟨1,by decide⟩ : Std.Usize)) = Result.ok j :=
    UScalar.sub_of_le i _ le
  have eq : alloc.string.String.eq_str target.segments.val[j.val] id =
      .ok (decide (target.segments.val[j.val] = id)) := textEquality _ _
  exact ⟨decide (target.segments.val[j.val] = id),
    by simp [h,targetEmpty,emptyTarget,sub,Slice.index_usize_of_lt target.segments j idx,eq],
    by simp [h,atLast]⟩

def DestinationFits (p : Pending) (parent : name.Name) (id : Str) (ranges : Vec domain.Pattern)
    (row : server.Observation) : Prop :=
  row.revision = p.revision ∧ ParentSpelling row.name parent.path ∧
    (∃ range ∈ ranges.val, Hierarchy.Binds range row.name) ∧ ChosenID id row.name

/-- §4.3: what the call may commit once its destination is free. A source is
    moved there. A change to an independent target is stated beside the new
    resource, so that neither is lost. A call that only creates writes it. What
    a stream creates is its handler's to know. -/
def DestinationEffect (release : Release) (prior : server.Effect) (dest : name.Name)
    (out : server.Effect) : Prop :=
  (release = .Relocate ∧ ∃ source, (prior = .Write source ∨ prior = .Delete source) ∧ out = .Move source dest) ∨
  (release = .Beside ∧ ∃ target, (prior = .Write target ∧ out = .WriteAndCreate target dest) ∨
    (prior = .Delete target ∧ out = .DeleteAndCreate target dest)) ∨
  (release ≠ .Relocate ∧ release ≠ .Beside ∧ (∃ parent, prior = .Write parent) ∧ out = .Write dest) ∨
  (prior = .OpenStream ∧ out = .OpenStream)

def OptionEffect (release : Release) (prior : server.Effect) (dest : name.Name) : Option server.Effect → Prop
  | none => ∀ e, ¬ DestinationEffect release prior dest e
  | some e => DestinationEffect release prior dest e

theorem destination_effect_exact (release : Release) (prior : server.Effect) (dest : name.Name) :
    Gives Eq (destination_effect release prior dest) (OptionEffect release prior dest) := by
  cases release <;> cases prior <;>
    simp only [destination_effect, bind_ok, nameClone] <;>
    refine (ret rfl).same (fun out => ?_) <;> cases out <;> simp [OptionEffect, DestinationEffect]

def CollisionUpdate (p : Pending) (item : Option Std.Usize) (s : server.Status) (out : ApplyResult) : Prop :=
  match item with
  | none => out = (.Err s,p)
  | some i => Pick (p.partial = true) (· = (.Ok (),WithFinding p i s)) (· = (.Err s,p)) out

def InstallsDestination (t : Task) (p : Pending) (i : Std.Usize) (dest : name.Name)
    (out : ApplyResult) : Prop :=
  ∃ prior result, p.effects.val[i.val]? = some prior ∧ OptionEffect t.release prior dest result ∧
    out = match result with | none => HostFault p | some e => (.Ok (),WithEffect p i e)

def DestinationUpdate (t : Task) (p : Pending) (parent : name.Name) (id : Str)
    (ranges : Vec domain.Pattern) (item : Option Std.Usize) (row : server.Observation) (out : ApplyResult) : Prop :=
  Pick (DestinationFits p parent id ranges row)
    (match row.row with
    | .Member facts => fun r => ∃ s, CollisionStatus t p row.name facts s ∧ CollisionUpdate p item s r
    | _ => InstallsDestination t p (item.getD FirstSlot) row.name)
    (· = HostFault p) out

theorem DestinationUpdate.frame {t p parent id ranges item row q}
    (h : DestinationUpdate t p parent id ranges item row (.Ok (),q)) : ResumeFrame p q := by
  rcases h with ⟨_, h⟩ | ⟨_, err⟩
  · cases presence : row.row <;> simp only [presence] at h
    case Member _ =>
      obtain ⟨s,_,updated⟩ := h
      cases item
      · cases updated
      · rcases updated with ⟨_,e⟩ | ⟨_,e⟩
        · cases e; exact finding_frame ..
        · cases e
    all_goals
      obtain ⟨_, result, _, _, eq⟩ := h
      cases result
      · cases eq
      · cases eq; exact effect_frame ..
  · cases err

set_option linter.unusedSimpArgs false in
theorem apply_destination {p : Pending} (safe : Resumable p) {t : Task}
    (taskAt : p.tasks.val[p.cursor.val]? = some t) {parent id ranges item}
    (work : t.work = .Destination parent id ranges item) (row : server.Observation)
    (rep : Represented row.name) :
    Gives Eq (Pending.apply p (.Destination row)) (DestinationUpdate t p parent id ranges item row) := by
  let i := item.getD FirstSlot
  have lt := safe.destinationSlot (List.mem_of_getElem? taskAt) work
  have idx : effect_index item = .ok i := by cases item <;> rfl
  obtain ⟨actual, parentCall, path⟩ := direct_parent rep
  obtain ⟨rangeB, rangeCall, rangeSpec⟩ := Grants.in_domain ranges row.name
  obtain ⟨idB, idCall, idSpec⟩ := matches_id_exact id row.name
  have parentSpec : ParentSpelling row.name parent.path ↔ actual.path = parent.path := by
    obtain written := path.spelling
    constructor
    · intro good
      have bytes := written.trans good.symm
      cases hp : actual.path
      cases hq : parent.path
      rw [hp, hq] at bytes
      simp only [Str.mk.injEq]
      exact Slice.val_inj bytes
    · intro h; exact h ▸ written
  have fits : DestinationFits p parent id ranges row ↔
      row.revision = p.revision ∧ actual.path = parent.path ∧ rangeB = true ∧ idB = true := by
    simp [DestinationFits,parentSpec, ← rangeSpec, ← idSpec]
  simp only [Pending.apply, SchemaRules.index_known taskAt, bind_ok, work, stringNe]
  by_cases rev : row.revision = p.revision <;> by_cases par : actual.path = parent.path <;>
    cases rangeB <;> cases idB <;>
    simp [rev, par, parentCall, name_ne, rangeCall, idCall, idx, Vec.deref_eq,
      alloc.string.String.deref, alloc.string.String.as_str, Handler.fault] <;>
    first
    | exact (ret rfl).same (fun out => by simp [DestinationUpdate, fits, Pick, rev, par, HostFault])
    | skip
  all_goals
    have exactGuard (out : ApplyResult) : DestinationUpdate t p parent id ranges item row out ↔
        (match row.row with
        | .Member facts => fun r => ∃ s, CollisionStatus t p row.name facts s ∧ CollisionUpdate p item s r
        | _ => InstallsDestination t p i row.name) out := by
          change _ ↔ _
          simp [DestinationUpdate, fits, Pick, rev, par, i]
          rfl
    have read := Slice.index_usize_of_lt p.effects i lt
    have write := Slice.index_mut_usize_of_lt p.effects i lt
    have before : p.effects.val[i.val]? = some p.effects.val[i.val] := List.getElem?_eq_getElem lt
    cases present : row.row
  case' Member facts =>
    obtain ⟨s, _, call, rfl, spec⟩ := collision_exact t p row.name facts rep
    simp only [call, bind_ok]
    cases item with
    | none =>
      cases p.partial <;>
        exact (ret rfl).same (fun out => by rw [exactGuard]; simp [present, spec, CollisionUpdate])
    | some j =>
      have room := (safe.aligned.tasks t (List.mem_of_getElem? taskAt)).destination parent id ranges (some j) work j rfl
      cases mode : p.partial <;>
        simp [mode, core.option.Option.is_some, Vec.index_mut_usize_eq, Vec.deref_eq,
          Slice.index_mut_usize_of_lt p.statuses j room, i] <;>
        exact (ret rfl).same (fun out => by
          rw [exactGuard]
          simp [present, spec, CollisionUpdate, Pick, mode, WithFinding])
  all_goals
    obtain ⟨v, _, call, rfl, spec⟩ := destination_effect_exact t.release p.effects.val[i.val] row.name
    simp only [Vec.index_usize_eq, Vec.deref_eq, read, bind_ok, call]
    cases v <;>
      simp [Vec.index_mut_usize_eq, Vec.deref_eq, write, alloc.string.String.deref, alloc.string.String.as_str, Handler.fault] <;>
      exact (ret rfl).same (fun out => by
        rw [exactGuard]
        simp [present, InstallsDestination, before, spec, HostFault, WithEffect])

end AuthzProof.Enforcement
