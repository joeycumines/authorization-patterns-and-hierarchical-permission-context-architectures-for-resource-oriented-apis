module
public import AuthzProof.PlanAddresses
public import AuthzProof.Alias
public import AuthzProof.BinderJson

/-! §3.4. **Candidate ranges a client can evaluate.** A hint may leave a name open to
    ranges of candidates. Each opens with no more than the caller wrote or an alias
    named, whatever the hints and the request say. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace AuthzProof.AliasRanges
open PlanAddresses PlanNames

/-- The longest opening any candidate range has. -/
abbrev Longest : Nat := 262148

def Brief (p : domain.Pattern) : Prop := weight (leading p.atoms.val) ≤ Longest

/-- A name left open was short enough to split, and so are its candidates. -/
def Open (s : Str) (a : request.Address) : Prop := ∀ ps, a = .Missing ps → s.bytes.val.length ≤ 65536 ∧ ∀ p ∈ ps.val, Brief p

theorem Open.of_settled {s a} (h : Settled a) : Open s a := fun ps e => (h ps e).elim

theorem restricted {p : domain.Pattern} {parts vars : Slice Str} (small : weight parts.val ≤ Longest) :
    Post (request.restrict p parts vars) fun o => ∀ q, o = some q → Brief q := by
  obtain ⟨r, run, law⟩ := PlanPlaces.restrict_exact p parts vars
  intro o e q some_
  cases run.symm.trans e
  exact Nat.le_trans (narrowed_leading ((law q).mp some_)) small

theorem widened {p : domain.Pattern} {parts : Slice Str} {gaps vars} (small : weight parts.val ≤ Longest) :
    Post (request.widen p parts gaps vars) fun o => ∀ q, o = some q → Brief q := by
  unfold request.widen request.widen_loop
  refine Post.past fun vars => Post.past fun it => Post.loop (I := fun _ => True) (fun s _ => ?_) trivial
  unfold request.widen_loop.body
  refine Post.past fun ⟨o, it⟩ => ?_
  cases o with
  | none => exact Post.bind (restricted small) fun _ h => Post.ret h
  | some i =>
    refine Post.ite (fun _ => Post.ret nofun) fun _ => Post.past fun a => ?_
    cases a with
    | Literal _ => exact Post.ret nofun
    | Id v => exact Post.past fun _ => Post.past fun _ => Post.ret trivial

theorem pushed {ps : Vec domain.Pattern} {q} (h : ∀ p ∈ ps.val, Brief p) (one : Brief q) :
    Post (alloc.vec.Vec.push ps q) fun out => ∀ p ∈ out.val, Brief p := by
  intro out run p m
  rw [Vec.push_eq_ok_iff.mp run] at m
  rcases List.mem_append.mp m with m | m
  · exact h p m
  · cases List.mem_singleton.mp m; exact one

theorem selected {v missing} {wide : Vec Str} (small : weight wide.val ≤ Longest) (it) :
    Post (request.candidates_loop0_loop0 it v missing wide (Vec.new _)) fun ps => ∀ p ∈ ps.val, Brief p := by
  unfold request.candidates_loop0_loop0
  refine Post.loop (I := fun s => ∀ p ∈ s.2.val, Brief p) ?_ (fun _ m => by simp [Vec.new] at m)
  rintro ⟨it, ps⟩ h
  dsimp only at h ⊢
  unfold request.candidates_loop0_loop0.body
  refine Post.past fun ⟨o, it⟩ => ?_
  cases o with
  | none => exact Post.ret h
  | some p =>
    refine Post.bind (widened small) fun o each => ?_
    cases o with
    | none => exact Post.ret h
    | some q => exact Post.bind (pushed h (each q rfl)) fun _ h => Post.ret h

/-- What is widened so far, with twice what is still to come. -/
def Room (segs : List Str) (w : Vec Str) (i : Std.Usize) : Prop := weight w.val + 2 * weight (segs.drop i.val) ≤ Longest

theorem step {segs : Slice Str} {w : Vec Str} {i gap : Std.Usize} {t : Str} (lt : i < Slice.len segs) (h : Room segs.val w i)
    (fits : ∀ x ∈ segs.val[i.val]?, t.bytes.val.length ≤ 2 * x.bytes.val.length + 1) {Q : request.Address → Prop} :
    Post (do
      let w ← alloc.vec.Vec.push w t
      let j ← i + (⟨1, by decide⟩ : Std.Usize)
      .ok (.cont (w, j, gap))) (Step (fun s : Vec Str × Std.Usize × Std.Usize => Room segs.val s.1 s.2.1) Q) := by
  have lt : i.val < segs.val.length := by rw [← Slice.len_val]; exact lt
  refine Post.bind (P := fun v => v.val = w.val ++ [t]) (fun v e => Vec.push_eq_ok_iff.mp e) fun v grown => ?_
  refine Post.bind (P := fun j => j.val = i.val + 1) (fun j e => (UScalar.add_eq_ok_iff.mp e)) fun j next => Post.ret ?_
  change Room segs.val v j
  unfold Room at h ⊢
  have one := fits _ (by rw [List.getElem?_eq_getElem lt]; rfl)
  rw [List.drop_eq_getElem_cons lt, weight_cons] at h
  rw [grown, next, weight_append, weight_cons, weight_nil]
  omega

theorem candidates {b : descriptor.Binding} {segs : Slice Str} {gaps} (small : 2 * weight segs.val ≤ Longest) :
    Post (request.candidates b segs gaps true) fun a => ∀ ps, a = .Missing ps → ∀ p ∈ ps.val, Brief p := by
  unfold request.candidates request.candidates_loop0
  refine Post.loop (I := fun s => Room segs.val s.1 s.2.1) ?_ (by simpa [Room, Vec.new] using small)
  rintro ⟨w, i, gap⟩ h
  dsimp only at h ⊢
  unfold request.candidates_loop0.body
  have copy {s x : Str} (found : Slice.index_usize segs i = .ok s) (m : x ∈ segs.val[i.val]?) : s.bytes.val.length ≤ 2 * x.bytes.val.length + 1 := by
    obtain ⟨_, e⟩ := Slice.index_usize_eq_ok_iff.mp found
    rw [List.getElem?_eq_getElem ‹_›] at m
    cases m; rw [e]; omega
  have keep (lt : i < Slice.len segs) : Post (do
      let s ← Slice.index_usize segs i
      let s1 ← alloc.string.String.as_str s
      let b ← Str.eq s1 (Str.ofBytes [45])
      let b1 ← if b then .ok true else .ok false
      if b1 then do
        let s2 ← alloc.string.String.clone s
        let widened1 ← alloc.vec.Vec.push w s2
        let i3 ← i + (⟨1, by decide⟩ : Std.Usize)
        .ok (.cont (widened1, i3, gap))
      else do
        let s2 ← alloc.string.String.as_bytes s
        let b2 ← name.valid_segment s2
        if b2 then do
          let s3 ← alloc.string.String.clone s
          let widened1 ← alloc.vec.Vec.push w s3
          let i3 ← i + (⟨1, by decide⟩ : Std.Usize)
          .ok (.cont (widened1, i3, gap))
        else .ok (.done request.Address.Unbound))
      (Step (fun s : Vec Str × Std.Usize × Std.Usize => Room segs.val s.1 s.2.1) fun a => ∀ ps, a = .Missing ps → ∀ p ∈ ps.val, Brief p) := by
    refine Post.bind (P := fun s => Slice.index_usize segs i = .ok s) (fun _ e => e) fun s found => ?_
    refine Post.past fun _ => Post.past fun _ => ?_
    joined jp (fun _ => True)
    rotate_left
    · intro next; clear_value jp
      exact Post.ite (fun _ => Post.go next trivial) fun _ => Post.go next trivial
    refine fun _ _ => Post.ite (fun _ => ?_) fun _ => Post.past fun _ => Post.past fun _ => Post.ite (fun _ => ?_) fun _ => Post.ret nofun
    all_goals exact step lt h fun x m => copy found m
  refine Post.ite (fun lt => ?_) fun ge => ?_
  · refine Post.ite (fun _ => Post.past fun _ => Post.ite (fun _ => ?_) fun _ => keep lt) fun _ => keep lt
    refine Post.bind (P := (· = Str.ofBytes [45])) (Post.ret rfl) fun t same => ?_
    subst same
    refine Post.bind (P := fun v => v.val = w.val ++ [Str.ofBytes [45]]) (fun v e => Vec.push_eq_ok_iff.mp e) fun v grown => Post.past fun g => ?_
    refine Post.bind (P := fun j => j.val = i.val + 1) (fun j e => (UScalar.add_eq_ok_iff.mp e)) fun j next => Post.ret ?_
    change Room segs.val v j
    have lt : i.val < segs.val.length := by rw [← Slice.len_val]; exact lt
    unfold Room at h ⊢
    rw [List.drop_eq_getElem_cons lt, weight_cons] at h
    rw [grown, next, weight_append, weight_cons, weight_nil]
    have : (Str.ofBytes [45]).bytes.val.length = 1 := rfl
    omega
  · have small : weight w.val ≤ Longest := by unfold Room at h; omega
    refine Post.past fun it => Post.bind (selected small _) fun ps each => ?_
    have given : ∀ qs, request.Address.Missing ps = .Missing qs → ∀ p ∈ qs.val, Brief p := fun _ e => by cases e; exact each
    refine Post.past fun _ => Post.ite (fun _ => Post.ite (fun _ => Post.ret nofun) fun no => (no rfl).elim) fun _ => ?_
    joined jp (fun _ => True)
    rotate_left
    · intro next; clear_value jp
      split <;> exact Post.go next trivial
    refine fun _ _ => Post.ite (fun _ => ?_) fun _ => Post.ret given
    refine Post.ite (fun _ => Post.past fun _ => Post.past fun _ => Post.ite (fun _ => Post.past fun _ => ?_) fun _ => Post.ret given) fun _ => Post.ret given
    exact Post.bind (locate_settled _ _) fun a h => Post.ret fun qs e => (h qs e).elim

theorem named {b s hints} (text : Utf8Valid s.bytes.val) (targets : Targets (.Advisory hints)) :
    Post (request.resolve_name b s (.Advisory hints)) fun n => Open s n.address := by
  unfold request.resolve_name
  refine Post.past fun _ => Post.ite (fun _ => Post.bind (locate_settled _ _) fun _ h => Post.ret (.of_settled h)) fun _ => ?_
  refine Post.bind (P := fun i => i.val = s.bytes.val.length) (Post.ret (Slice.len_val _)) fun n size => ?_
  refine Post.ite (fun _ => Post.bind (locate_settled _ _) fun _ h => Post.ret (.of_settled h)) fun short => ?_
  have short : s.bytes.val.length ≤ 65536 := by rw [← size]; exact Nat.le_of_not_gt short
  obtain ⟨parts, run, _, heavy, valid⟩ := parts_exact s text short
  refine Post.bind (P := (· = s)) (Post.ret rfl) fun _ same => ?_
  subst same
  rw [run, bind_ok]
  dsimp only
  refine Post.ite (fun _ => Post.ret (.of_settled nofun)) fun deep => ?_
  have deep : parts.val.length ≤ 256 := by rw [← Vec.len_val]; exact Nat.le_of_not_gt deep
  obtain ⟨r, run, found, bounds⟩ := resolve_exact (.Advisory hints) targets parts (by omega) deep valid
  rw [Vec.deref_eq, run, bind_ok, PlanNames.is_empty, bind_ok, ite_eq_left (by simpa using advisory_shown found)]
  refine Post.ite (fun _ => Post.ret (.of_settled nofun)) fun _ => Post.past fun _ => Post.ite (fun _ => ?_) fun _ => ?_
  · exact Post.past fun _ => Post.bind (locate_settled _ _) fun _ h => Post.ret (.of_settled h)
  · have := bounds.found.weight_le
    simp only [bind_ok]
    exact Post.bind (candidates (by rw [Vec.deref_eq]; unfold Longest; omega)) fun a h => Post.ret fun ps e => ⟨short, h ps e⟩

theorem parent_brief {p} (h : Brief p) : Brief (PlanAddress.PatternParent p) := by
  refine Nat.le_trans ?_ h
  unfold PlanAddress.PatternParent
  dsimp only [Hierarchy.above]
  generalize p.atoms.val.length - (if p.atoms.val.length % 2 = 0 then 2 else 1) = n
  generalize p.atoms.val = atoms
  induction atoms generalizing n with
  | nil => simp
  | cons a atoms ih =>
    cases n with
    | zero => simp [leading]
    | succ n =>
      rw [List.take_succ_cons]
      cases a with
      | Id v => simp [leading]
      | Literal w => simp only [leading, weight_cons]; have := ih n; omega

theorem targeted {b s a} (h : Open s a) : Post (request.target_address b a) (Open s) := by
  cases a with
  | Missing ps =>
    obtain ⟨short, each⟩ := h ps rfl
    obtain ⟨out, run, law, _⟩ := PlanAddress.target_address_exact b (.Missing ps) trivial
    intro a e
    cases run.symm.trans e
    unfold PlanAddress.Targeted at law
    split at law
    · subst law; exact .of_settled nofun
    · obtain ⟨_, _, qs, eq, all⟩ := law
      subst eq
      intro rs e
      cases e
      refine ⟨short, fun p m => ?_⟩
      rw [all] at m
      obtain ⟨q, mq, rfl⟩ := List.mem_map.mp m
      exact parent_brief (each q mq)
    all_goals subst law; exact h
  | Unbound | Unknown | Concrete _ | Wildcard _ => exact fun out run => .of_settled (target_settled (b := b) (fun _ e => by cases e) out run)

/-- Whatever a client is told of an alias, every name it leaves open is one it can evaluate. -/
theorem hinted {hints} (targets : Targets (.Advisory hints)) : Source (fun s a => Utf8Valid s.bytes.val → Open s a) (.Advisory hints) where
  unbound := fun _ _ => .of_settled nofun
  root := fun _ _ _ _ => .of_settled nofun
  made := fun b s n a rn ra text => targeted (named text targets n rn) a ra

end AuthzProof.AliasRanges
