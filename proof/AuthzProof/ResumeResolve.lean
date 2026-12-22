module
public import AuthzProof.ResumeFilter

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Gives Grants

def ResolutionAlert (key : Str) : policy.Alert := ⟨key, ResumeRoot, .NonUniqueResource⟩

def ResolvesOne (t : Task) (p : Pending) (key : Str) (range : domain.Pattern)
    (row : server.Observation) : ApplyResult → Prop :=
  Pick (ParentCandidate p range row)
    (Pick (Passes p key row)
      (Pick (t.release = .ResolveRead)
        (Pick (p.effects.val.length = 1 ∧ p.batch_denial = none)
          (· = (.Ok (), WithEffect p FirstSlot (.Read row.name))) (· = HostFault p))
        (· = (.Ok (),p)))
      (· = (.Err t.denial,p)))
    (· = HostFault p)

def ResolvesMatches (t : Task) (p : Pending) (key : Str) (range : domain.Pattern) :
    List server.Observation → ApplyResult → Prop
  | [] => Pick (t.disclose_zero = true) (· = (.Ok (),{ p with missing := true })) (· = (.Err t.denial,p))
  | [row] => ResolvesOne t p key range row
  | _::_::_ => fun out => ∃ alerts : Vec policy.Alert,
      alerts.val = p.alerts.val ++ [ResolutionAlert key] ∧ out = (.Err t.denial, {p with alerts})

theorem ResolvesMatches.frame {t p key range rows q} (h : ResolvesMatches t p key range rows (.Ok (),q)) :
    ResumeFrame p q := by
  cases rows with
  | nil =>
    rcases h with ⟨_,eq⟩ | ⟨_,eq⟩
    · cases eq; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · cases eq
  | cons row tail =>
    cases tail with
    | cons second rest => obtain ⟨_,_,eq⟩ := h; cases eq
    | nil =>
      rcases h with ⟨_,⟨_,⟨_,⟨_,eq⟩ | ⟨_,eq⟩⟩ | ⟨_,eq⟩⟩ | ⟨_,eq⟩⟩ | ⟨_,eq⟩
      · cases eq; exact effect_frame ..
      · cases eq
      · cases eq; exact .refl _
      · cases eq
      · cases eq

private theorem release_read (r : Release) : Tests (Release.Insts.CoreCmpPartialEqRelease.eq r .ResolveRead)
    (r = .ResolveRead) := by cases r <;> first | exact ⟨true,rfl,by simp⟩ | exact ⟨false,rfl,by simp⟩

set_option linter.unusedSimpArgs false in
theorem apply_matches {p : Pending} (safe : Resumable p) {t : Task}
    (taskAt : p.tasks.val[p.cursor.val]? = some t) {key range}
    (work : t.work = .Resolve key range) (revision : Str) (rows : Vec server.Observation) :
    Gives Eq (Pending.apply p (.Matches revision rows))
      (Pick (revision = p.revision) (ResolvesMatches t p key range rows.val) (· = HostFault p)) := by
  simp only [Pending.apply, SchemaRules.index_known taskAt, bind_ok, work, Lookup.equal]
  by_cases rev : revision = p.revision
  · simp only [rev, decide_true, ite_true]
    cases shape : rows.val with
    | nil =>
      cases zero : t.disclose_zero <;>
        simp [empty, shape, zero, Handler.statusClone] <;>
        exact (ret rfl).same (fun out => by simp [Pick, rev, shape, ResolvesMatches, zero])
    | cons row rest =>
      cases rest with
      | nil =>
        have one : Vec.len rows = (⟨1,by decide⟩ : Std.Usize) := UScalar.val_inj (by simp [shape])
        have read : rows.val[FirstSlot.val]? = some row := by rw [shape]; rfl
        obtain ⟨valid, matchCall, matchSpec⟩ := Hierarchy.pattern_matches range row.name
        obtain ⟨passes, passCall, passSpec⟩ := passes_exact p key row
        obtain ⟨release, releaseCall, releaseSpec⟩ := release_read t.release
        by_cases sameRevision : row.revision = p.revision <;> cases valid <;> cases passes <;> cases release <;>
          simp [empty, shape, one, SchemaRules.index_known read, stringNe, sameRevision,
            matchCall, passCall, releaseCall, Handler.statusClone, alloc.string.String.deref,
            alloc.string.String.as_str, Handler.fault] <;>
          first
          | exact (ret rfl).same (fun out => by simp [Pick, rev, shape, ResolvesMatches, ResolvesOne,
              ParentCandidate, InRevision, sameRevision, ← matchSpec, ← passSpec, ← releaseSpec, HostFault])
          | skip
        all_goals
          by_cases effectLen : p.effects.val.length = 1
          · have eq : Vec.len p.effects = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by simpa)
            have lt : FirstSlot.val < p.effects.val.length := by simp [effectLen]
            cases batch : p.batch_denial <;>
              simp [eq, batch, Handler.fault, core.option.Option.is_some, nameClone,
                Vec.index_mut_usize_eq, Vec.deref_eq, Slice.index_mut_usize_of_lt p.effects FirstSlot lt,
                alloc.string.String.deref, alloc.string.String.as_str] <;>
              exact (ret rfl).same (fun out => by
                simp [Pick, rev, shape, ResolvesMatches, ResolvesOne, ParentCandidate, InRevision, sameRevision,
                  ← matchSpec, ← passSpec, ← releaseSpec, effectLen, batch, HostFault, WithEffect])
          · have ne : Vec.len p.effects ≠ (⟨1, by decide⟩ : Std.Usize) :=
              fun h => effectLen (by simpa using congrArg UScalar.val h)
            try simp [ne, bne_iff_ne.mpr ne, alloc.string.String.deref, alloc.string.String.as_str, Handler.fault]
            exact (ret rfl).same (fun out => by
              simp [Pick, rev, shape, ResolvesMatches, ResolvesOne, ParentCandidate, InRevision, sameRevision,
                ← matchSpec, ← passSpec, ← releaseSpec, effectLen, HostFault])
      | cons second rest =>
        have enough := safe.alertRoom t (List.mem_of_getElem? taskAt) key range work
        let alerts : Vec policy.Alert := ⟨p.alerts.val ++ [ResolutionAlert key], by simpa using enough⟩
        have push : Vec.push p.alerts (ResolutionAlert key) = .ok alerts := Vec.push_eq_ok_iff.mpr rfl
        have many : Vec.len rows ≠ (⟨1,by decide⟩ : Std.Usize) := by
          intro h
          have values := congrArg UScalar.val h
          simp [shape] at values
        have alert : policy.Alert.non_unique key ResumeRoot = .ok (ResolutionAlert key) := rfl
        simp [empty, shape, bne_iff_ne.mpr many, push, nameRoot, alert, Handler.statusClone,
          alloc.string.String.deref, alloc.string.String.as_str]
        exact (ret rfl).same (fun out => by
          have exactAlerts (v : Vec policy.Alert) : v.val = p.alerts.val ++ [ResolutionAlert key] ↔ v = alerts :=
            ⟨fun eq => Slice.val_inj (show v.val = alerts.val from eq), fun h => h.symm ▸ rfl⟩
          simp [Pick, rev, shape, ResolvesMatches, exactAlerts])
  · simp [rev, alloc.string.String.deref, alloc.string.String.as_str, Handler.fault]
    exact (ret rfl).same (fun out => by simp [Pick,rev,HostFault])

end AuthzProof.Enforcement
