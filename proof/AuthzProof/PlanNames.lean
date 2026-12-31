module
public import AuthzProof.PlanPlaces
public import AuthzProof.NameBytes
public import Batteries.Data.List.Basic

/-! Prefix lookup compares the caller's original segments and the segments
    after preceding lookups. It uses the earliest matching observation. -/
@[expose] public section
open Aeneas.Bounded authz alloc.vec
namespace AuthzProof.PlanNames
open scoped Classical

theorem names_segments (n : name.Name) (segments : Slice Str) :
    ∃ b, alias.names_segments n segments = .ok b ∧
      (b = true ↔ n.segments.val = segments.val) := by
  classical
  unfold alias.names_segments
  simp only [nameSegments,bind_ok]
  by_cases length : n.segments.val.length = segments.val.length
  · have eq : Slice.len n.segments = segments.len := UScalar.val_inj (by simpa using length)
    simp only [eq,bne_self_eq_false,Bool.false_eq_true,ite_false]
    let good (i : Nat) := n.segments.val[i]? = segments.val[i]?
    have finish (i : Std.Usize) (last : i.val = n.segments.val.length) :
        alias.names_segments_loop.body segments n.segments i = .ok (.done true) := by
      have stop : ¬ i < Slice.len n.segments := by
        change ¬ i.val < (Slice.len n.segments).val
        simp [last]
      simp [alias.names_segments_loop.body,stop]
    have step (i : Std.Usize) (lt : i.val < n.segments.val.length) :
        alias.names_segments_loop.body segments n.segments i = .ok (if good i.val
          then .cont ⟨i.val+1,Nat.lt_of_le_of_lt lt n.segments.bound⟩ else .done false) := by
      have inside : i.val < segments.val.length := by omega
      have lt' : i < Slice.len n.segments := by change i.val < (Slice.len n.segments).val; simpa using lt
      have a := Slice.index_usize_of_lt (n.segments : Slice Str) i lt
      have b := Slice.index_usize_of_lt segments i inside
      have inc : i + (⟨1,by decide⟩ : Std.Usize) =
          Result.ok ⟨i.val+1, Nat.lt_of_le_of_lt lt n.segments.bound⟩ := UScalar.add_eq_ok_iff.mpr rfl
      simp only [alias.names_segments_loop.body,lt',ite_true,a,b,bind_ok,PlanPlaces.text_ne,
        good,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem inside,Option.some.injEq]
      by_cases same : n.segments.val[i.val] = segments.val[i.val] <;> simp [same,inc]
    obtain ⟨b,call,exactness⟩ := Alias.scan_from_zero n.segments.val.length n.segments.bound
      (alias.names_segments_loop.body segments n.segments) good true finish
      (fun i lt => by by_cases same : good i.val <;> simpa [same] using step i lt)
    refine ⟨b,call,exactness.trans ?_⟩
    refine ⟨fun h => List.ext_getElem? fun i => ?_, fun eq i _ => by simp [good,eq]⟩
    by_cases inside : i < n.segments.val.length
    · exact h i inside
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  · have ne : Slice.len n.segments ≠ segments.len := fun eq => length (by simpa using congrArg UScalar.val eq)
    exact ⟨false,by simp [ne],by
      simp only [Bool.false_eq_true,false_iff]
      exact fun eq => length (congrArg List.length eq)⟩

def Matches (n : name.Name) (written canonical : List Str) : Prop :=
  n.segments.val = written ∨ n.segments.val = canonical

theorem matches_exact (n : name.Name) (written canonical : Slice Str) :
    ∃ b, alias.matches n written canonical = .ok b ∧
      (b = true ↔ Matches n written.val canonical.val) := by
  obtain ⟨b,run,meaning⟩ := names_segments n written
  cases b
  · obtain ⟨c,next,exactness⟩ := names_segments n canonical
    have diff : n.segments.val ≠ written.val := fun eq => Bool.false_ne_true (meaning.mpr eq)
    exact ⟨c,by simp [alias.matches,run,next],by simpa [Matches,diff] using exactness⟩
  · exact ⟨true,by simp [alias.matches,run],by simp [Matches,meaning.mp rfl]⟩

def HintName : alias.AliasHint → name.Name
  | .Resolved supplied _ | .InPlace supplied | .Unknown supplied => supplied

def Targets : alias.Aliases → Prop
  | .Verified entries => ∀ n m visibility,
      alias.Alias.Resolved n m visibility ∈ entries.val → Canonical m
  | .Advisory hints => ∀ n m, alias.AliasHint.Resolved n m ∈ hints.val → Canonical m

def Visible : alias.Visibility → Bool
  | .Hidden => false
  | .OwnResource | .Readable => true

/-- The last segment of the prefix read so far could be any ID. -/
def Gap (prior : Vec Std.Usize) (parts : Vec Str) (out : Vec Std.Usize) : Prop :=
  out.val.map UScalar.val = prior.val.map UScalar.val ++ [parts.val.length - 1]

/-- §4.3. The name as the caller may know it. Once one prefix stays as written, so does every prefix below it: its
    target would give away what the first one hides. -/
def Shows (prior out : alias.Resolution) (target : name.Name) (visibility : alias.Visibility) : Prop :=
  if Visible visibility = true ∧ prior.open.val = [] then out.known = target.segments ∧ out.open = prior.open
  else out.known = prior.known ∧ Gap prior.open prior.known out.open

/-- A prefix resolved. After a miss the rest of the name stays as written. -/
structure Follows (prior out : alias.Resolution) (target : name.Name) (visibility : alias.Visibility) : Prop where
  indirect : out.indirect = true
  unknown : out.unknown = prior.unknown
  missing : out.missing = prior.missing
  path : if prior.missing.val = [] then out.segments = target.segments ∧ out.visible = (prior.visible && Visible visibility)
    else out.segments = prior.segments ∧ out.visible = prior.visible
  shows_ : Shows prior out target visibility

/-- A prefix found nothing. The first miss is kept. The caller sees only that there was one. -/
structure Misses (prior out : alias.Resolution) : Prop where
  indirect : out.indirect = true
  unknown : out.unknown = prior.unknown
  segments : out.segments = prior.segments
  visible : out.visible = prior.visible
  missing : if prior.missing.val = [] then Gap prior.missing prior.known out.missing else out.missing = prior.missing
  known : out.known = prior.known
  gap : Gap prior.open prior.known out.open

def VerifiedEffect (prior out : alias.Resolution) : Option alias.Alias → Prop
  | none => out = prior
  | some (.Resolved _ target visibility) => Follows prior out target visibility
  | some (.Missing _) => Misses prior out

/-- An advisory resolution supersedes previous in-place doubts. Unknown
    ranges remain unknown, and hints do not supply visibility. -/
def AdvisoryCore (prior out : alias.Resolution) : alias.AliasHint → Prop
  | .Resolved _ target => out.segments = target.segments ∧ out.indirect = true ∧
      out.visible = prior.visible ∧ out.unknown = prior.unknown ∧ out.missing.val = []
  | .InPlace _ => out.segments = prior.segments ∧ out.indirect = true ∧
      out.visible = prior.visible ∧ out.unknown = prior.unknown ∧ Gap prior.missing prior.segments out.missing
  | .Unknown _ => out.segments = prior.segments ∧ out.indirect = true ∧
      out.visible = prior.visible ∧ out.unknown = true ∧ out.missing = prior.missing

/-- A hint reveals nothing to a refusal, so it leaves the known name alone. -/
def AdvisoryEffect (prior out : alias.Resolution) : Option alias.AliasHint → Prop
  | none => out = prior
  | some hint => AdvisoryCore prior out hint ∧ out.known = prior.known ∧ out.open = prior.open

private theorem copy_segments (n : name.Name) :
    (do
      let s ← name.Name.impl.segments n
      alloc.slice.Slice.to_vec alloc.string.CloneString s) = .ok n.segments := by
  rw [nameSegments,bind_ok]
  exact alloc.slice.Slice.to_vec_eq_self_iff.mpr (fun _ _ => rfl)

private theorem append_gap (gaps : Vec Std.Usize) (parts : Vec Str) (nonempty : parts.val ≠ [])
    (room : gaps.val.length + 1 < UScalarTy.Usize.size) :
    ∃ back out, parts.len - (⟨1,by decide⟩ : Std.Usize) = Result.ok back ∧
      gaps.push back = .ok out ∧ Gap gaps parts out := by
  have someSegments := List.length_pos_iff.mpr nonempty
  let back : Std.Usize := ⟨parts.val.length - 1,by have := parts.bound; omega⟩
  have sub : parts.len - (⟨1,by decide⟩ : Std.Usize) = Result.ok back := by
    apply UScalar.sub_eq_ok_iff.mpr
    simp [back]
    omega
  exact ⟨back,⟨gaps.val ++ [back],by simpa using room⟩,sub,
    Vec.push_of_lt _ _ room,by simp [Gap,back]⟩

theorem is_empty {α : Type} (v : Vec α) : Vec.is_empty v = .ok (decide (v.val = [])) := by
  rw [Vec.is_empty,Vec.len_val]
  cases v.val <;> rfl

/-- There is a prefix to widen, and room to say so. -/
structure Roomy (state : alias.Resolution) : Prop where
  known : state.known.val ≠ []
  missing : state.missing.val.length + 1 < UScalarTy.Usize.size
  gaps : state.open.val.length + 1 < UScalarTy.Usize.size

set_option linter.unusedSimpArgs false in
private theorem follow_exact (entry : alias.Alias) {state : alias.Resolution} (h : Roomy state) :
    ∃ out, alias.follow entry {state with indirect := true} = .ok out ∧ VerifiedEffect state out (some entry) := by
  obtain ⟨last,wide,sub,push,gap⟩ := append_gap state.open state.known h.known h.gaps
  obtain ⟨back,missed,subM,pushM,gapM⟩ := append_gap state.missing state.known h.known h.missing
  cases Result.ok.inj (subM.symm.trans sub)
  have opens := is_empty state.open
  have misses := is_empty state.missing
  unfold alias.follow
  simp only [sub,bind_ok]
  cases entry with
  | Missing supplied =>
    by_cases first : state.missing.val = []
    · exact ⟨{state with indirect := true,missing := missed,«open» := wide},
        by simp [push,misses,first,pushM],⟨rfl,rfl,rfl,rfl,by simpa [first] using gapM,rfl,gap⟩⟩
    · exact ⟨{state with indirect := true,«open» := wide},
        by simp [push,misses,first],⟨rfl,rfl,rfl,rfl,by simp [first],rfl,gap⟩⟩
  | Resolved supplied target visibility =>
    have copy := copy_segments target
    rw [nameSegments,bind_ok] at copy
    have flag : alias.Visibility.Insts.CoreCmpPartialEqVisibility.eq visibility .Hidden =
        .ok (!Visible visibility) := by cases visibility <;> rfl
    let shown := Visible visibility = true ∧ state.open.val = []
    refine ⟨{state with
        indirect := true
        segments := if state.missing.val = [] then target.segments else state.segments
        visible := if state.missing.val = [] then state.visible && Visible visibility else state.visible
        known := if shown then target.segments else state.known
        «open» := if shown then state.open else wide},?_,?_⟩
    · simp only [flag,bind_ok]
      cases visibility <;> cases state.visible <;> by_cases first : state.missing.val = [] <;>
        by_cases closed : state.open.val = [] <;>
        simp [shown,Visible,first,closed,push,opens,misses,nameSegments,copy]
    · refine ⟨rfl,rfl,rfl,?_,?_⟩
      · by_cases first : state.missing.val = [] <;> simp [first]
      · unfold Shows
        by_cases yes : shown
        · simp only [show Visible visibility = true ∧ state.open.val = [] from yes,yes,ite_true,and_self]
        · simp only [show ¬ (Visible visibility = true ∧ state.open.val = []) from yes,yes,ite_false,true_and]
          exact gap

private theorem verified_runs (written : Slice Str) (state : alias.Resolution) (roomy : Roomy state)
    (entries : List alias.Alias) :
    ∃ k out chosen, k ≤ entries.length + 1 ∧
      Runs (alias.verified_loop.body written state) ⟨entries⟩ k (.ok out) ∧
      Scan.Lookup (fun a => Matches (Alias.Spelling a) written.val state.segments.val) entries chosen ∧
      VerifiedEffect state out chosen := by
  induction entries with
  | nil => exact ⟨1,state,none,Nat.le_refl _,.done rfl,by simp [Scan.Lookup],rfl⟩
  | cons entry rest ih =>
    obtain ⟨b,run,meaning⟩ := matches_exact (Alias.Spelling entry) written state.segments.deref
    change alias.matches (Alias.Spelling entry) written state.segments = .ok b at run
    cases b
    · have no : ¬ Matches (Alias.Spelling entry) written.val state.segments.val :=
        fun h => Bool.false_ne_true (meaning.mpr h)
      obtain ⟨k,out,chosen,limit,steps,lookup,effect⟩ := ih
      refine ⟨k+1,out,chosen,by simp;omega,.cont ?_ steps,?_,effect⟩
      · cases entry <;> simp only [Alias.Spelling] at run <;>
          simp only [alias.verified_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
            bind_ok,Vec.deref_eq,run,Bool.false_eq_true,ite_false]
      · cases chosen <;> simpa [Scan.Lookup,Scan.First.cons,no] using lookup
    · have yes := meaning.mp rfl
      have first : Scan.Lookup (fun a => Matches (Alias.Spelling a) written.val state.segments.val)
          (entry :: rest) (some entry) := by
        exact ⟨yes,[],rest,rfl,by simp⟩
      obtain ⟨out,follow,effect⟩ := follow_exact entry roomy
      refine ⟨1,out,_,by simp,.done ?_,first,effect⟩
      cases entry <;> simp only [Alias.Spelling] at run <;>
        simp only [alias.verified_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,
          Vec.deref_eq,run,ite_true,follow]

theorem verified_exact (entries : Slice alias.Alias) (written : Slice Str) (state : alias.Resolution)
    (roomy : Roomy state) :
    ∃ out chosen, alias.verified entries written state = .ok out ∧
      Scan.Lookup (fun a => Matches (Alias.Spelling a) written.val state.segments.val) entries.val chosen ∧
      VerifiedEffect state out chosen := by
  obtain ⟨_,out,chosen,limit,steps,lookup,effect⟩ := verified_runs written state roomy entries.val
  exact ⟨out,chosen,steps.iterate_eq limit,lookup,effect⟩

private theorem advisory_runs (written : Slice Str) (state : alias.Resolution)
    (nz : state.segments.val ≠ []) (room : state.missing.val.length + 1 < UScalarTy.Usize.size)
    (hints : List alias.AliasHint) :
    ∃ k out chosen, k ≤ hints.length + 1 ∧
      Runs (alias.advisory_loop.body written state) ⟨hints⟩ k (.ok out) ∧
      Scan.Lookup (fun a => Matches (HintName a) written.val state.segments.val) hints chosen ∧
      AdvisoryEffect state out chosen := by
  induction hints with
  | nil => exact ⟨1,state,none,Nat.le_refl _,.done rfl,by simp [Scan.Lookup],rfl⟩
  | cons hint rest ih =>
    obtain ⟨b,run,meaning⟩ := matches_exact (HintName hint) written state.segments.deref
    change alias.matches (HintName hint) written state.segments = .ok b at run
    cases b
    · have no : ¬ Matches (HintName hint) written.val state.segments.val :=
        fun h => Bool.false_ne_true (meaning.mpr h)
      obtain ⟨k,out,chosen,limit,steps,lookup,effect⟩ := ih
      refine ⟨k+1,out,chosen,by simp;omega,.cont ?_ steps,?_,effect⟩
      · cases hint <;> simp only [HintName] at run <;>
          simp only [alias.advisory_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
            bind_ok,Vec.deref_eq,run,Bool.false_eq_true,ite_false]
      · cases chosen <;> simpa [Scan.Lookup,Scan.First.cons,no] using lookup
    · have yes := meaning.mp rfl
      have first : Scan.Lookup (fun a => Matches (HintName a) written.val state.segments.val)
          (hint :: rest) (some hint) := by
        exact ⟨yes,[],rest,rfl,by simp⟩
      cases hint with
      | InPlace supplied =>
        obtain ⟨_,out,sub,push,eq⟩ := append_gap state.missing state.segments nz room
        simp only [HintName] at run
        refine ⟨1,{state with indirect := true,missing := out},_,by simp,.done ?_,first,?_⟩
        · simp only [alias.advisory_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,
            Vec.deref_eq,run,ite_true,sub,push]
        · exact ⟨⟨rfl,rfl,rfl,rfl,eq⟩,rfl,rfl⟩
      | Resolved supplied target =>
        simp only [HintName] at run
        have copy := copy_segments target
        rw [nameSegments,bind_ok] at copy
        refine ⟨1,{state with segments := target.segments,indirect := true,missing := Vec.new _},
          _,by simp,.done ?_,first,?_⟩
        · simp [alias.advisory_loop.body,core.slice.iter.IteratorSliceIter.next_cons,run,nameSegments,copy]
        · exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
      | Unknown supplied =>
        simp only [HintName] at run
        refine ⟨1,{state with indirect := true,unknown := true},_,by simp,.done ?_,first,?_⟩
        · simp [alias.advisory_loop.body,core.slice.iter.IteratorSliceIter.next_cons,run]
        · exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem advisory_exact (hints : Slice alias.AliasHint) (written : Slice Str)
    (state : alias.Resolution) (nz : state.segments.val ≠ [])
    (room : state.missing.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out chosen, alias.advisory hints written state = .ok out ∧
      Scan.Lookup (fun a => Matches (HintName a) written.val state.segments.val) hints.val chosen ∧
      AdvisoryEffect state out chosen := by
  obtain ⟨_,out,chosen,limit,steps,lookup,effect⟩ := advisory_runs written state nz room hints.val
  exact ⟨out,chosen,steps.iterate_eq limit,lookup,effect⟩

/-- Bytes plus one separator per component, including the last. -/
def weight (parts : List Str) : Nat := (parts.map fun s => s.bytes.val.length + 1).sum

@[simp] theorem weight_nil : weight [] = 0 := rfl
@[simp] theorem weight_cons (s ss) : weight (s :: ss) = s.bytes.val.length + 1 + weight ss := rfl
@[simp] theorem weight_append (ss ts) : weight (ss ++ ts) = weight ss + weight ts := by
  simp [weight]

theorem spelling_weight (parts : List Str) :
    (spelling parts).length + (if parts = [] then 0 else 1) = weight parts := by
  induction parts with
  | nil => rfl
  | cons x xs ih =>
    rw [spelling_cons,weight_cons]
    cases xs <;> simp at ih ⊢; omega

private theorem push_text (a b : Str)
    (room : a.bytes.val.length + b.bytes.val.length < UScalarTy.Usize.size) :
    ∃ out, alloc.string.String.push_str a b = .ok out ∧
      out.bytes.val = a.bytes.val ++ b.bytes.val :=
  ⟨⟨⟨a.bytes.val ++ b.bytes.val,by simpa using room⟩⟩,
    alloc.string.String.push_str_ok_iff.mpr rfl,rfl⟩

private theorem join_runs (parts doneParts : List Str) (joined : Str)
    (spelled : joined.bytes.val = spelling doneParts)
    (space : weight (doneParts ++ parts) < UScalarTy.Usize.size) :
    ∃ k out, k ≤ parts.length + 1 ∧
      Runs (fun (it, text, first) => alias.join_loop.body it text first)
        (⟨parts⟩,joined,decide (doneParts = [])) k (.ok out) ∧
      out.bytes.val = spelling (doneParts ++ parts) := by
  classical
  induction parts generalizing doneParts joined with
  | nil => exact ⟨1,joined,Nat.le_refl _,.done rfl,by simpa using spelled⟩
  | cons t ts ih =>
    let slash := Str.ofBytes [47]
    have total := spelling_weight doneParts
    rw [← spelled] at total
    have pushSep : ∃ before, (if decide (doneParts = []) then Result.ok joined
        else alloc.string.String.push_str joined slash) = .ok before ∧
        before.bytes.val = joined.bytes.val ++ (if doneParts = [] then [] else [Slash]) := by
      by_cases empty : doneParts = []
      · exact ⟨joined,by simp [empty]⟩
      · have fits : joined.bytes.val.length + slash.bytes.val.length < UScalarTy.Usize.size := by
          have one : slash.bytes.val.length = 1 := rfl
          have same : joined.bytes.val.length + 1 = weight doneParts := by simpa [empty] using total
          rw [one,same]
          simp only [weight_append,weight_cons] at space
          omega
        obtain ⟨out,run,eq⟩ := push_text joined slash fits
        refine ⟨out,by simp [empty,run],?_⟩
        rw [ite_eq_right empty]
        exact eq
    obtain ⟨before,sep,pre⟩ := pushSep
    have fit : before.bytes.val.length + t.bytes.val.length < UScalarTy.Usize.size := by
      rw [pre,List.length_append]
      simp only [weight_append,weight_cons] at space
      have sepLength : (if doneParts = [] then [] else [Slash]).length =
          (if doneParts = [] then 0 else 1) := by split <;> rfl
      rw [sepLength,total]
      omega
    obtain ⟨grown,push,eq⟩ := push_text before t fit
    have spell : grown.bytes.val = spelling (doneParts ++ [t]) := by
      rw [eq,pre,spelled,spelling_snoc]
    obtain ⟨k,out,limit,run,meaning⟩ := ih (doneParts ++ [t]) grown spell (by simpa using space)
    have nonempty : doneParts ++ [t] ≠ [] := by simp
    simp only [decide_eq_false nonempty] at run
    refine ⟨k+1,out,by simp;omega,.cont ?_ run,by simpa using meaning⟩
    simp only [alias.join_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,
      alloc.string.String.deref,alloc.string.String.as_str]
    change (do
      let a ← if decide (doneParts = []) then Result.ok joined else alloc.string.String.push_str joined slash
      let b ← alloc.string.String.push_str a t
      Result.ok (ControlFlow.cont ((⟨ts⟩ : core.slice.iter.Iter Str),b,false))) = _
    by_cases empty : doneParts = []
    · simp only [decide_eq_true empty,ite_true,Result.ok.injEq] at sep
      simp [decide_eq_true empty,sep,push]
    · simp only [decide_eq_false empty,Bool.false_eq_true,ite_false] at sep ⊢
      rw [sep,bind_ok,push,bind_ok]

private theorem valid_spelling (parts : List Str) (valid : ∀ t ∈ parts, Utf8Valid t.bytes.val) :
    Utf8Valid (spelling parts) := by
  induction parts with
  | nil => exact .nil
  | cons first rest ih =>
    rw [spelling_cons]
    apply Text.concatenate (valid first List.mem_cons_self)
    split
    · exact .nil
    · exact .cons (.ascii (by decide : Slash.val < 128))
        (ih (fun t ht => valid t (List.mem_cons_of_mem _ ht)))

theorem join_exact (parts : Slice Str) (space : weight parts.val < UScalarTy.Usize.size)
    (valid : ∀ t ∈ parts.val, Utf8Valid t.bytes.val) :
    ∃ s, alias.join parts = .ok s ∧ s.bytes.val = spelling parts.val ∧ Utf8Valid s.bytes.val := by
  obtain ⟨_,out,limit,run,eq⟩ := join_runs parts.val [] (Str.ofBytes []) rfl (by simpa using space)
  have exec : alias.join_loop ⟨parts.val⟩ (Str.ofBytes []) true = .ok out := run.iterate_eq limit
  simp only [List.nil_append] at eq
  exact ⟨out,exec,eq,eq.symm ▸ valid_spelling parts.val valid⟩

theorem canonical_weight {n : name.Name} (canonical : Canonical n) :
    weight n.segments.val ≤ 65537 := by
  have spellingLength := spelling_weight n.segments.val
  have represented : n.path.bytes.val = spelling n.segments.val := represented canonical
  have size := (NameBytes.limits canonical).1
  rw [← represented] at spellingLength
  split at spellingLength <;> omega

theorem parts_exact (s : Str) (valid : Utf8Valid s.bytes.val) (small : s.bytes.val.length ≤ 65536) :
    ∃ parts, name.parts s = .ok parts ∧ parts.val.map NameFields.octets = s.bytes.val.splitOn Slash ∧
      weight parts.val = s.bytes.val.length + 1 ∧ ∀ p ∈ parts.val, Utf8Valid p.bytes.val := by
  obtain ⟨parts,run,eq⟩ := NameFields.split s valid
    (Nat.lt_of_le_of_lt (Nat.succ_le_succ small) (by decide))
  have joined : spelling parts.val = s.bytes.val := by
    unfold spelling
    rw [eq,List.intercalate_splitOn]
  have nonempty : parts.val ≠ [] := by
    intro h
    rw [h,List.map_nil] at eq
    exact List.splitOn_ne_nil Slash _ eq.symm
  have full := spelling_weight parts.val
  rw [joined,ite_eq_right nonempty] at full
  refine ⟨parts,run,eq,full.symm,?_⟩
  have : Utf8Valid (spelling parts.val) := joined.symm ▸ valid
  intro p hp
  exact NameParse.fields_utf8 this p.bytes.val (List.mem_map.mpr ⟨p,hp,rfl⟩)

/-- A name with some of its IDs open. -/
structure Ranged (processed : List Str) (parts : Vec Str) (gaps : Vec Std.Usize) : Prop where
  weight_le : weight parts.val ≤ 65537 + weight processed
  gaps_le : gaps.val.length ≤ processed.length
  ordered : (gaps.val.map UScalar.val).Pairwise (· < ·)
  utf8 : ∀ s ∈ parts.val, Utf8Valid s.bytes.val

/-- The open places are places of the name. -/
def Within (parts : Vec Str) (gaps : Vec Std.Usize) : Prop := ∀ i ∈ gaps.val.map UScalar.val, i < parts.val.length

/-- A lookup that missed is a place of the name as the caller may know it, which is all the caller gets to see. -/
structure BoundedState (processed : List Str) (r : alias.Resolution) : Prop where
  found : Ranged processed r.segments r.missing
  shown : Ranged processed r.known r.open
  placed : r.open.val = [] → Within r.segments r.missing
  inside : Within r.known r.open

def Initial : alias.Resolution := ⟨Vec.new _,false,true,Vec.new _,false,Vec.new _,Vec.new _⟩

def Step (aliases : alias.Aliases) (written : List Str) (prior out : alias.Resolution) : Prop :=
  match aliases with
  | .Verified entries =>
    ∃ picked, Scan.Lookup (fun a => Matches (Alias.Spelling a) written prior.segments.val)
      entries.val picked ∧ VerifiedEffect prior out picked
  | .Advisory hints =>
    ∃ picked, Scan.Lookup (fun h => Matches (HintName h) written prior.segments.val)
      hints.val picked ∧ AdvisoryEffect prior out picked

/-- Resolving more than one prefix retains the original spelling as a second
    lookup key, even after replacing a prefix. -/
inductive Resolved (aliases : alias.Aliases) : List Str → alias.Resolution → Prop
  | initial : Resolved aliases [] Initial
  | next {written s prior appended known out} :
      Resolved aliases written prior →
      appended.val = prior.segments.val ++ [s] →
      known.val = prior.known.val ++ [s] →
      Step aliases (written ++ [s]) { prior with segments := appended, known } out →
      Resolved aliases (written ++ [s]) out

/-- A hint never makes a client hide where a name leads. -/
theorem advisory_shown {hints parts r} (h : Resolved (.Advisory hints) parts r) : r.open.val = [] := by
  induction h with
  | initial => rfl
  | next _ _ _ step ih =>
    unfold Step at step
    obtain ⟨_ | _, _, effect⟩ := step
    · rw [effect]; exact ih
    · rw [effect.2.2]; exact ih

/-- The literal segments a pattern opens with, up to its first variable. -/
def leading : List domain.Atom → List Str
  | .Literal w :: rest => w :: leading rest
  | _ => []

/-- Some name this long could be spelled where the pattern is: a legal segment for each of its atoms. -/
def Shown (p : domain.Pattern) : Prop := ∃ segs : List Str,
  List.Forall₂ (fun a s => Hierarchy.Describes a (NameFields.octets s) ∧ Segment s.bytes.val ∧ Utf8Valid s.bytes.val) p.atoms.val segs ∧
    weight segs ≤ 65537

/-- A pattern whose leading literals could be spelled at all. -/
def Slim (p : domain.Pattern) : Prop := weight (leading p.atoms.val) < UScalarTy.Usize.size

theorem Shown.slim {p} (h : Shown p) : Slim p := by
  obtain ⟨segs, each, small⟩ := h
  refine Nat.lt_of_le_of_lt (Nat.le_trans ?_ small) (by decide)
  clear small
  generalize p.atoms.val = atoms at each ⊢
  induction each with
  | nil => exact Nat.le_refl _
  | @cons a s _ _ one _ ih =>
    cases a with
    | Id v => simp [leading]
    | Literal w =>
      have same : w.bytes.val.length = s.bytes.val.length := congrArg List.length one.1
      simp only [leading, weight_cons]; omega

/-- What was written with `-` for some variables is a name once each of them is given any one-letter ID. -/
theorem narrowed_shown {wild ps ss} {q : domain.Pattern} (h : PlanPlaces.Narrowed wild ps ss q.atoms.val) (valid : ∀ s ∈ ss, Utf8Valid s.bytes.val)
    (small : weight ss ≤ 65537) : Shown q := by
  suffices ∀ qs, PlanPlaces.Narrowed wild ps ss qs → ∃ segs : List Str,
      List.Forall₂ (fun a s => Hierarchy.Describes a (NameFields.octets s) ∧ Segment s.bytes.val ∧ Utf8Valid s.bytes.val) qs segs ∧ weight segs = weight ss by
    obtain ⟨segs, each, same⟩ := this _ h
    exact ⟨segs, each, same ▸ small⟩
  clear h small
  intro qs h
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | @cons _ s _ _ _ _ one _ ih =>
    obtain ⟨segs, each, same⟩ := ih fun s m => valid s (List.mem_cons_of_mem _ m)
    have here := valid s List.mem_cons_self
    cases one with
    | openId _ =>
      have letter : Segment (Str.ofBytes [97]).bytes.val := by
        change Segment [⟨97, _⟩]
        simp [Segment]
      have text : Utf8Valid (Str.ofBytes [97]).bytes.val := .cons (.ascii (by decide)) .nil
      exact ⟨Str.ofBytes [97] :: segs, .cons ⟨⟨letter, text⟩, letter, text⟩ each, by rw [weight_cons, weight_cons, same]; rfl⟩
    | literal _ seg => exact ⟨s :: segs, .cons ⟨rfl, seg, here⟩ each, by rw [weight_cons, weight_cons, same]⟩
    | id _ seg => exact ⟨s :: segs, .cons ⟨rfl, seg, here⟩ each, by rw [weight_cons, weight_cons, same]⟩

/-- Narrowing keeps a literal only where the caller spelled it, so a range opens with no more than was written. -/
theorem narrowed_leading {wild ps ss qs} (h : PlanPlaces.Narrowed wild ps ss qs) : weight (leading qs) ≤ weight ss := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons one _ ih => cases one <;> simp only [leading, weight_cons, weight_nil] <;> omega

theorem split_weight (bytes : List Std.U8) : ((bytes.splitOn Slash).map fun s => s.length + 1).sum = bytes.length + 1 := by
  have some_ : bytes.splitOn Slash ≠ [] := by simp
  have joined : [Slash].intercalate (bytes.splitOn Slash) = bytes := List.intercalate_splitOn _
  have count (xs : List (List Std.U8)) (h : xs ≠ []) : (xs.map fun s => s.length + 1).sum = ([Slash].intercalate xs).length + 1 := by
    induction xs with
    | nil => exact (h rfl).elim
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
        rw [List.map_cons, List.sum_cons, ih (by simp), List.intercalate_cons_cons]
        simp only [List.length_append, List.length_singleton]; omega
  rw [count _ some_, joined]

theorem parts_weight {parts : List Str} {bytes : List Std.U8} (h : parts.map NameFields.octets = bytes.splitOn Slash) :
    weight parts = bytes.length + 1 := by
  rw [← split_weight, ← h, List.map_map]; rfl

theorem length_le_weight (parts : List Str) : parts.length ≤ weight parts := by
  induction parts with
  | nil => simp
  | cons t ts ih => simp; omega

theorem weight_take_le (parts : List Str) (i : Nat) : weight (parts.take i) ≤ weight parts := by
  conv => rhs; rw [← List.take_append_drop i parts,weight_append]
  omega

private theorem Ranged.append {parts out : Vec Str} {gaps : Vec Std.Usize} {written : List Str} {s : Str}
    (bound : Ranged written parts gaps) (eq : out.val = parts.val ++ [s]) (utf8 : Utf8Valid s.bytes.val) :
    Ranged (written ++ [s]) out gaps := by
  refine ⟨?_,by simpa using Nat.le_succ_of_le bound.gaps_le,bound.ordered,?_⟩
  · have h := bound.weight_le
    simp only [eq,weight_append]
    omega
  · intro t mem
    rw [eq] at mem
    rcases List.mem_append.mp mem with earlier | last
    · exact bound.utf8 t earlier
    · exact List.mem_singleton.mp last ▸ utf8

private theorem Within.append {parts out : Vec Str} {gaps : Vec Std.Usize} {s : Str} (h : Within parts gaps)
    (eq : out.val = parts.val ++ [s]) : Within out gaps := fun i mem => by
  have := h i mem
  rw [eq]; simp; omega

private theorem Within.gap {parts out : Vec Str} {gaps more : Vec Std.Usize} {s : Str} (h : Within parts gaps)
    (eq : out.val = parts.val ++ [s]) (gap : Gap gaps out more) : Within out more := fun i mem => by
  rw [show more.val.map UScalar.val = _ from gap] at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact h.append eq i mem
  · cases List.mem_singleton.mp mem; rw [eq]; simp

private theorem Within.none {parts : Vec Str} {gaps : Vec Std.Usize} (empty : gaps.val = []) : Within parts gaps := by
  simp [Within,empty]

private theorem Ranged.canonical {written : List Str} {n : name.Name} {gaps : Vec Std.Usize}
    (canonical : Canonical n) (empty : gaps.val = []) : Ranged written n.segments gaps := by
  have w := canonical_weight canonical
  have parts := (NameBytes.limits canonical).2.2.2
  exact ⟨by omega,by simp [empty],by simp [empty],fun t ht => (parts t ht).2⟩

/-- Opening the last ID keeps the places in order if each was a place of the name before. -/
private theorem Ranged.gap {parts out other base : Vec Str} {gaps more : Vec Std.Usize} {written : List Str} {s : Str}
    (bound : Ranged written parts gaps) (inside : Within base gaps) (eq : out.val = parts.val ++ [s])
    (ends : other.val = base.val ++ [s]) (utf8 : Utf8Valid s.bytes.val) (gap : Gap gaps other more) :
    Ranged (written ++ [s]) out more := by
  have initial := bound.append eq utf8
  have count := congrArg List.length gap
  simp only [List.length_map,List.length_append,List.length_singleton] at count
  refine ⟨initial.weight_le,?_,?_,initial.utf8⟩
  · have w := bound.gaps_le
    simp; omega
  · rw [gap,List.pairwise_append]
    refine ⟨bound.ordered,by simp,fun i hi j hj => ?_⟩
    obtain rfl := List.mem_singleton.mp hj
    have lt := inside i hi
    rw [ends]; simp; exact lt

private theorem step_bound {aliases : alias.Aliases} (targets : Targets aliases)
    {written : List Str} {s : Str} {prior out : alias.Resolution} {appended known : Vec Str}
    (bound : BoundedState written prior) (quiet : ∀ hints, aliases = .Advisory hints → prior.open.val = [])
    (app : appended.val = prior.segments.val ++ [s])
    (kept : known.val = prior.known.val ++ [s]) (utf8 : Utf8Valid s.bytes.val)
    (step : Step aliases (written ++ [s]) { prior with segments := appended, known } out) :
    BoundedState (written ++ [s]) out := by
  have found := bound.found.append app utf8
  have shown := bound.shown.append kept utf8
  have base : BoundedState (written ++ [s]) { prior with segments := appended, known } :=
    ⟨found,shown,fun shut => (bound.placed shut).append app,bound.inside.append kept⟩
  cases aliases with
  | Verified entries =>
    obtain ⟨chosen,first,effect⟩ := step
    cases chosen with
    | none => exact effect.symm ▸ base
    | some a =>
      have closed {v : Vec Std.Usize} (gap : Gap prior.open known v) (shut : v.val = []) : False := by
        have := congrArg List.length gap
        simp [shut] at this
      cases a with
      | Missing _ =>
        have effect : Misses _ out := effect
        refine ⟨?_,?_,fun shut => (closed effect.gap shut).elim,?_⟩
        · have gap := effect.missing
          rw [effect.segments]
          split at gap
          · rename_i empty
            exact bound.found.gap (.none empty) app kept utf8 gap
          · rw [gap]; exact found
        · rw [effect.known]; exact bound.shown.gap bound.inside kept kept utf8 effect.gap
        · rw [effect.known]; exact bound.inside.gap kept effect.gap
      | Resolved _ target visibility =>
        have effect : Follows _ out target visibility := effect
        simp only [Scan.Lookup] at first
        have good : Canonical target := targets _ target _ first.mem
        have shows_ := effect.shows_
        unfold Shows at shows_
        have path := effect.path
        refine ⟨?_,?_,fun shut => ?_,?_⟩
        · rw [effect.missing]
          split at path
          case isTrue none_ => rw [path.1]; exact .canonical good none_
          case isFalse => rw [path.1]; exact found
        · split at shows_
          case isTrue both => rw [shows_.1,shows_.2]; exact .canonical good both.2
          case isFalse => rw [shows_.1]; exact bound.shown.gap bound.inside kept kept utf8 shows_.2
        · split at shows_
          case isTrue both =>
            rw [effect.missing]
            split at path
            case isTrue none_ => exact .none none_
            case isFalse => rw [path.1]; exact (bound.placed both.2).append app
          case isFalse => exact (closed shows_.2 shut).elim
        · split at shows_
          case isTrue both => rw [shows_.2]; exact .none both.2
          case isFalse => rw [shows_.1]; exact bound.inside.gap kept shows_.2
  | Advisory hints =>
    have shut := quiet hints rfl
    obtain ⟨chosen,first,effect⟩ := step
    cases chosen with
    | none => exact effect.symm ▸ base
    | some a =>
      obtain ⟨core,same,opens⟩ := effect
      refine ⟨?_,by rw [same,opens]; exact shown,fun _ => ?_,by rw [opens]; exact .none shut⟩
      · cases a with
        | InPlace _ => rw [core.1]; exact bound.found.gap (bound.placed shut) app app utf8 core.2.2.2.2
        | Resolved _ target =>
          simp only [Scan.Lookup] at first
          rw [core.1]; exact .canonical (targets _ target first.mem) core.2.2.2.2
        | Unknown _ => rw [core.1,core.2.2.2.2]; exact found
      · cases a with
        | InPlace _ => rw [core.1]; exact (bound.placed shut).gap app core.2.2.2.2
        | Resolved _ target => exact .none core.2.2.2.2
        | Unknown _ => rw [core.1,core.2.2.2.2]; exact (bound.placed shut).append app

private theorem apply_step (aliases : alias.Aliases) (written : Vec Str) (prior : alias.Resolution) (roomy : Roomy prior)
    (segments : prior.segments.val ≠ []) :
    ∃ out, (match aliases with
      | .Verified entries => alias.verified entries written prior
      | .Advisory hints => alias.advisory hints written prior) = .ok out ∧
      Step aliases written.val prior out := by
  cases aliases with
  | Verified entries =>
    obtain ⟨out,chosen,run,first,changed⟩ := verified_exact entries written prior roomy
    exact ⟨out,run,chosen,first,changed⟩
  | Advisory hints =>
    obtain ⟨out,chosen,run,first,changed⟩ := advisory_exact hints written prior segments roomy.missing
    exact ⟨out,run,chosen,first,changed⟩

private theorem resolve_runs (aliases : alias.Aliases) (targets : Targets aliases)
    (supplied : Slice Str) (small : weight supplied.val ≤ 65537)
    (depth : supplied.val.length ≤ 256) (valid : ∀ s ∈ supplied.val, Utf8Valid s.bytes.val)
    (rest : List Str) (i : Std.Usize) (written : Vec Str) (prior : alias.Resolution)
    (inside : i.val ≤ supplied.val.length) (suffix : supplied.val.drop i.val = rest)
    (read : written.val = supplied.val.take i.val)
    (resolved : Resolved aliases written.val prior) (priorBound : BoundedState written.val prior) :
    ∃ k out, k ≤ rest.length + 1 ∧
      Runs (fun (state,parts,index) => alias.resolve_loop.body aliases supplied state parts index)
        (prior,written,i) k (.ok out) ∧ Resolved aliases supplied.val out ∧ BoundedState supplied.val out := by
  induction rest generalizing i written prior with
  | nil =>
    have stop : ¬ i < supplied.len := by
      change ¬ i.val < supplied.len.val
      rw [Slice.len_val]
      exact Nat.not_lt_of_ge (List.drop_eq_nil_iff.mp suffix)
    have all : written.val = supplied.val := read.trans (List.take_of_length_le (List.drop_eq_nil_iff.mp suffix))
    exact ⟨1,prior,Nat.le_refl _,.done (by simp [alias.resolve_loop.body,stop]),all ▸ resolved,all ▸ priorBound⟩
  | cons s rest ih =>
    have here : supplied.val[i.val]? = some s := by rw [← List.head?_drop,suffix];rfl
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp here
    have hit : i < supplied.len := by change i.val < supplied.len.val; simpa using lt
    have get : supplied.index_usize i = .ok s := Slice.index_usize_eq_ok_iff.mpr ⟨lt,eq⟩
    let next : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt supplied.bound⟩
    have inc : i + (⟨1,by decide⟩ : Std.Usize) = Result.ok next := UScalar.add_eq_ok_iff.mpr rfl
    have wlen : written.val.length = i.val := by simp [read,inside]
    have writeFit : written.val.length + 1 < UScalarTy.Usize.size := by
      rw [wlen];exact Nat.lt_of_le_of_lt lt supplied.bound
    have wgt := weight_take_le supplied.val i.val
    rw [← read] at wgt
    have segFit {parts : Vec Str} {gaps} (h : Ranged written.val parts gaps) :
        parts.val.length + 1 < UScalarTy.Usize.size := by
      have len := length_le_weight parts.val
      have bound := h.weight_le
      have large : 131075 < UScalarTy.Usize.size := by decide
      omega
    have gapFit {parts gaps} (h : Ranged written.val parts gaps) : gaps.val.length + 1 < UScalarTy.Usize.size := by
      have bound := h.gaps_le
      have slots := Nat.le_trans inside depth
      have word : 257 < UScalarTy.Usize.size := by decide
      omega
    let wrote : Vec Str := ⟨written.val ++ [s],by simpa using writeFit⟩
    let appended : Vec Str := ⟨prior.segments.val ++ [s],by simpa using segFit priorBound.found⟩
    let shown : Vec Str := ⟨prior.known.val ++ [s],by simpa using segFit priorBound.shown⟩
    have write : written.push s = .ok wrote := Vec.push_of_lt _ _ writeFit
    have push : prior.segments.push s = .ok appended := Vec.push_of_lt _ _ (segFit priorBound.found)
    have pushShown : prior.known.push s = .ok shown := Vec.push_of_lt _ _ (segFit priorBound.shown)
    obtain ⟨out,call,law⟩ := apply_step aliases wrote {prior with segments := appended,known := shown}
      ⟨by simp [shown],gapFit priorBound.found,gapFit priorBound.shown⟩ (by simp [appended])
    have utf8 := valid s (List.mem_of_getElem? here)
    have nextBound : BoundedState wrote.val out := step_bound targets priorBound
      (fun _ same => advisory_shown (same ▸ resolved)) rfl rfl utf8 law
    have resolvedNext : Resolved aliases wrote.val out := resolved.next rfl rfl law
    have tail : supplied.val.drop next.val = rest := by
      change supplied.val.drop (i.val + 1) = rest
      rw [← List.tail_drop,suffix]; rfl
    have readNext : wrote.val = supplied.val.take next.val := by
      change written.val ++ [s] = supplied.val.take (i.val+1)
      rw [List.take_add_one,here,Option.toList_some,read]
    obtain ⟨k,result,limit,steps,meaning,bounds⟩ :=
      ih next wrote out lt tail readNext resolvedNext nextBound
    refine ⟨k+1,result,by simp;omega,.cont ?_ steps,meaning,bounds⟩
    simp only [alias.resolve_loop.body,hit,ite_true,get,bind_ok,alloc.string.String.clone,write,push,pushShown]
    cases aliases with
    | Verified entries =>
      simp only at call
      simp [inc,Vec.deref_eq,call]
    | Advisory hints =>
      simp only at call
      simp [inc,Vec.deref_eq,call]

theorem resolve_exact (aliases : alias.Aliases) (targets : Targets aliases)
    (supplied : Slice Str) (small : weight supplied.val ≤ 65537)
    (depth : supplied.val.length ≤ 256) (valid : ∀ s ∈ supplied.val, Utf8Valid s.bytes.val) :
    ∃ out, alias.resolve aliases supplied = .ok out ∧
      Resolved aliases supplied.val out ∧ BoundedState supplied.val out := by
  obtain ⟨k,out,bound,steps,resolved,ranges⟩ := resolve_runs aliases targets supplied small depth valid
    supplied.val ⟨0,by decide⟩ (Vec.new _) Initial (Nat.zero_le _) rfl rfl .initial
    ⟨⟨by decide,by decide,by simp [Initial],by simp [Initial]⟩,
      ⟨by decide,by decide,by simp [Initial],by simp [Initial]⟩,fun _ => .none rfl,.none rfl⟩
  have fits : k ≤ LoopBound.steps (Initial,Vec.new Str,(⟨0,by decide⟩ : Std.Usize)) := by
    change k ≤ UScalarTy.Usize.size - 0
    have := supplied.bound
    omega
  exact ⟨out,steps.iterate_eq fits,resolved,ranges⟩

private theorem resolution_ext {x y : alias.Resolution} (segs : x.segments = y.segments)
    (indirect : x.indirect = y.indirect) (visible : x.visible = y.visible)
    (missing : x.missing = y.missing) (unknown : x.unknown = y.unknown)
    (known : x.known = y.known) (gaps : x.open = y.open) : x = y := by
  cases x; cases y; cases segs; cases indirect; cases visible; cases missing; cases unknown; cases known; cases gaps; rfl

theorem Gap.unique {prior : Vec Std.Usize} {parts : Vec Str} {x y : Vec Std.Usize}
    (a : Gap prior parts x) (b : Gap prior parts y) : x = y :=
  Slice.val_inj ((List.map_inj_right (fun _ _ => UScalar.val_inj)).mp (a.trans b.symm))

private theorem Follows.unique {prior x y target visibility}
    (a : Follows prior x target visibility) (b : Follows prior y target visibility) : x = y := by
  have path : x.segments = y.segments ∧ x.visible = y.visible := by
    have p := a.path; have q := b.path
    split at p <;> rename_i h
    · rw [ite_eq_left h] at q; exact ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩
    · rw [ite_eq_right h] at q; exact ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩
  have shown : x.known = y.known ∧ x.open = y.open := by
    have p := a.shows_; have q := b.shows_
    unfold Shows at p q
    split at p <;> rename_i h
    · rw [ite_eq_left h] at q; exact ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩
    · rw [ite_eq_right h] at q; exact ⟨p.1.trans q.1.symm,p.2.unique q.2⟩
  exact resolution_ext path.1 (a.indirect.trans b.indirect.symm) path.2 (a.missing.trans b.missing.symm)
    (a.unknown.trans b.unknown.symm) shown.1 shown.2

private theorem Misses.unique {prior x y} (a : Misses prior x) (b : Misses prior y) : x = y := by
  have missing : x.missing = y.missing := by
    have p := a.missing; have q := b.missing
    split at p <;> rename_i h
    · rw [ite_eq_left h] at q; exact p.unique q
    · rw [ite_eq_right h] at q; exact p.trans q.symm
  exact resolution_ext (a.segments.trans b.segments.symm) (a.indirect.trans b.indirect.symm)
    (a.visible.trans b.visible.symm) missing (a.unknown.trans b.unknown.symm) (a.known.trans b.known.symm)
    (a.gap.unique b.gap)

theorem VerifiedEffect.unique {prior x y pick}
    (hx : VerifiedEffect prior x pick) (hy : VerifiedEffect prior y pick) : x = y := by
  cases pick with
  | none => exact hx.trans hy.symm
  | some entry =>
    cases entry with
    | Resolved _ _ _ => exact Follows.unique hx hy
    | Missing _ => exact Misses.unique hx hy

theorem AdvisoryEffect.unique {prior x y pick}
    (hx : AdvisoryEffect prior x pick) (hy : AdvisoryEffect prior y pick) : x = y := by
  cases pick with
  | none => exact hx.trans hy.symm
  | some hint =>
    obtain ⟨hx,knownX,openX⟩ := hx
    obtain ⟨hy,knownY,openY⟩ := hy
    have missing : x.missing = y.missing := by
      cases hint with
      | Resolved _ _ => exact Slice.val_inj (hx.2.2.2.2.trans hy.2.2.2.2.symm)
      | InPlace _ => exact hx.2.2.2.2.unique hy.2.2.2.2
      | Unknown _ => exact hx.2.2.2.2.trans hy.2.2.2.2.symm
    cases hint <;>
      exact resolution_ext (hx.1.trans hy.1.symm) (hx.2.1.trans hy.2.1.symm) (hx.2.2.1.trans hy.2.2.1.symm)
        missing (hx.2.2.2.1.trans hy.2.2.2.1.symm) (knownX.trans knownY.symm) (openX.trans openY.symm)

theorem Step.unique {aliases written before x y}
    (hx : Step aliases written before x) (hy : Step aliases written before y) : x = y := by
  cases aliases
  case Verified entries =>
    obtain ⟨a,first,effect⟩ := hx
    obtain ⟨a',first',effect'⟩ := hy
    obtain rfl := first.unique first'
    exact effect.unique effect'
  case Advisory hints =>
    obtain ⟨a,first,effect⟩ := hx
    obtain ⟨a',first',effect'⟩ := hy
    obtain rfl := first.unique first'
    exact effect.unique effect'

theorem resolved_empty {aliases s} (h : Resolved aliases [] s) : s = Initial := by
  generalize eq : ([] : List Str) = parts at h
  cases h with
  | initial => rfl
  | next => simp at eq

theorem resolved_more {aliases written s out} (h : Resolved aliases (written ++ [s]) out) :
    ∃ (prior : alias.Resolution) (appended known : Vec Str), Resolved aliases written prior ∧
      appended.val = prior.segments.val ++ [s] ∧ known.val = prior.known.val ++ [s] ∧
      Step aliases (written ++ [s]) {prior with segments := appended, known} out := by
  generalize eq : written ++ [s] = parts at h
  cases h with
  | initial => simp at eq
  | next prior eqParts eqKnown step =>
    obtain ⟨rfl,hs⟩ := List.append_inj' eq (by rfl)
    obtain rfl := (List.cons.inj hs).1
    exact ⟨_,_,_,prior,eqParts,eqKnown,step⟩

theorem Resolved.unique {aliases parts x y} (hx : Resolved aliases parts x)
    (hy : Resolved aliases parts y) : x = y := by
  induction hx generalizing y with
  | initial => exact (resolved_empty hy).symm
  | next history appended known step ih =>
    obtain ⟨prior',appended',known',history',eq',eqKnown',step'⟩ := resolved_more hy
    obtain rfl := ih history'
    have same := Slice.val_inj (appended.trans eq'.symm)
    have sameKnown := Slice.val_inj (known.trans eqKnown'.symm)
    exact step.unique (same.symm ▸ sameKnown.symm ▸ step')

#print axioms names_segments
#print axioms verified_exact
#print axioms advisory_exact
#print axioms join_exact
#print axioms resolve_exact
end AuthzProof.PlanNames
