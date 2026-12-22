module
public import AuthzProof.PrivacyCheck

/-! §3.6. A boundary is a full resource pattern, not a request range
    with some identifiers fixed. Its shortest concrete name uses one
    byte per variable, plus all literals and separating slashes. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Grants
open Gives SchemaRules

def LiteralStorage (p : domain.Pattern) :=
  ∀ s, domain.Atom.Literal s ∈ p.atoms.val → s.bytes.val.length ≤ Storage.userEnd

def LevelAtom (p : domain.Pattern) (i : Nat) : domain.Atom → Prop
  | .Literal s => i % 2 = 0 ∧ PatternLex.TokenBytes s.bytes.val
  | .Id s => i % 2 ≠ 0 ∧ PatternLex.TokenBytes s.bytes.val ∧ .Id s ∉ p.atoms.val.take i

def Width : domain.Atom → Nat
  | .Id _ => 1
  | .Literal t => t.bytes.val.length

def Level (p : domain.Pattern) : Prop :=
  0 < p.atoms.val.length ∧ p.atoms.val.length ≤ 256 ∧
  (p.atoms.val.map Width).sum + (p.atoms.val.length-1) ≤ 65536 ∧
  ∀ i (h : i < p.atoms.val.length), LevelAtom p i p.atoms.val[i]

theorem pattern_token (s : Str) :
    Tests (policy.expand.valid_pattern_token s) (PatternLex.TokenBytes s.bytes.val) := by
  by_cases empty : s.bytes.val = []
  · exact ⟨false,by simp [policy.expand.valid_pattern_token,textIsEmpty,empty],
      iff_of_false Bool.false_ne_true (fun h => h.1.1 empty)⟩
  unfold policy.expand.valid_pattern_token
  rw [textIsEmpty,bind_ok,ite_eq_right (mt decide_eq_true_iff.mp empty)]
  exact PatternLex.token_exact s

theorem earlier_id (p : domain.Pattern) (s : Str) (i : Std.Usize) (le : i.val ≤ p.atoms.val.length) :
    Tests (policy.expand.duplicate_variable p s i) (.Id s ∈ p.atoms.val.take i.val) := by
  let range : Slice domain.Atom := ⟨p.atoms.val.take i.val,by
    rw [List.length_take,Nat.min_eq_left le];exact i.bound⟩
  have size : range.val.length = i.val := by simp [range,Nat.min_eq_left le]
  have scan := indexed_any range (policy.expand.duplicate_variable_loop.body p s i)
    (· = .Id s) (fun j last => ?_) (fun j k a lt here next => ?_)
  · obtain ⟨b,run,iff⟩ := scan
    exact ⟨b,run,by simpa [range] using iff⟩
  · have stop : ¬ j < i := by change ¬ j.val < i.val;omega
    simp [policy.expand.duplicate_variable_loop.body,stop]
  · have visit : j < i := by change j.val < i.val;omega
    have loc : p.atoms.val[j.val]? = some a := by
      simpa [range,List.getElem?_take,show j.val < i.val from visit] using here
    cases a with
    | Literal _ =>
      simp [policy.expand.duplicate_variable_loop.body,visit,index_known loc,advance_known j k next]
    | Id id =>
      by_cases eq : id = s <;>
        simp [policy.expand.duplicate_variable_loop.body,visit,index_known loc,advance_known j k next,eq,Lookup.equal]

def Span (p : domain.Pattern) (i : Nat) :=
  ((p.atoms.val.take i).map Width).sum + (i-1)

theorem next_span (p : domain.Pattern) (i : Nat) (lt : i < p.atoms.val.length) :
    Span p (i+1) = Span p i + (if 0 < i then 1 else 0) + Width p.atoms.val[i] := by
  simp only [Span,List.take_succ_eq_append_getElem lt,List.map_append,List.sum_append,
    List.map_singleton,List.sum_singleton]
  split <;> omega

private abbrev levelBody (p : domain.Pattern) (v : Std.Usize × Std.Usize) :=
  policy.expand.valid_resource_pattern_loop.body p.atoms (alloc.vec.Vec.len p.atoms) v.1 v.2

set_option maxHeartbeats 1000000 in
private theorem level_turn (p : domain.Pattern) (live : LiteralStorage p)
    (i size : Std.Usize) (lt : i.val < p.atoms.val.length)
    (cost : Span p i.val = size.val) (small : size.val ≤ 65536) :
    let good := LevelAtom p i.val p.atoms.val[i.val] ∧ Span p (i.val+1) ≤ 65536
    (¬ good ∧ levelBody p (size,i) = .ok (.done false)) ∨
    (good ∧ ∃ v j : Std.Usize, v.val = Span p (i.val+1) ∧ j.val = i.val+1 ∧
      levelBody p (size,i) = .ok (.cont (v,j))) := by
  let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt p.atoms.bound⟩
  have more : i < alloc.vec.Vec.len p.atoms := ShapeBound.below.mpr lt
  have high : Storage.userEnd + 65538 < UScalarTy.Usize.size := by decide
  let u : Std.Usize := ⟨size.val + (if 0 < i.val then 1 else 0),by split <;> omega⟩
  have amount : u.val = size.val + (if 0 < i.val then 1 else 0) := rfl
  have inc : u.val ≤ 65537 := by rw [amount];split <;> omega
  let rem : Std.Usize := ⟨i.val % 2,Nat.lt_of_le_of_lt (Nat.mod_le ..) i.bound⟩
  have modulo : i % (⟨2,by decide⟩ : Std.Usize) = Result.ok rem := UScalar.mod_of_ne_zero _ _ (by decide)
  have zero : rem = ⟨0,by decide⟩ ↔ i.val % 2 = 0 := usize_is ..
  have pos (h : i > (⟨0,by decide⟩ : Std.Usize)) :
      size + (⟨1,by decide⟩ : Std.Usize) = Result.ok u :=
    advance_known _ _ (by rw [amount,ite_eq_left (show 0 < i.val from h)])
  have start (h : ¬ i > (⟨0,by decide⟩ : Std.Usize)) : size = u :=
    UScalar.val_inj (by rw [amount,ite_eq_right (show ¬ 0 < i.val from h),Nat.add_zero])
  simp only [levelBody,policy.expand.valid_resource_pattern_loop.body,more,ite_true,alloc.vec.Vec.index_usize_eq,
    alloc.vec.Vec.deref_eq,Slice.index_usize_of_lt p.atoms i lt,bind_ok,next_span p _ lt,cost,← amount]
  cases at_i : p.atoms.val[i.val] with
  | Literal t =>
    obtain ⟨b,run,yes⟩ := pattern_token t
    have len := live t (at_i ▸ List.getElem_mem lt)
    let v : Std.Usize := ⟨u.val+t.bytes.val.length,by omega⟩
    have plus : u + t.bytes.len = Result.ok v :=
      UScalar.add_eq_ok_iff.mpr (by simp [v])
    have over : v > (⟨65536,by decide⟩ : Std.Usize) ↔ ¬ u.val + t.bytes.val.length ≤ 65536 :=
      Nat.not_le.symm
    simp only [modulo,bind_ok,run,LevelAtom,Width,← yes,bne_iff_ne,Ne,zero]
    by_cases even : i.val % 2 = 0 <;> cases b <;>
      try solve | simp [even]
    simp only [even,not_true_eq_false,ite_false,ite_true,true_and]
    have read : alloc.string.String.len t = .ok t.bytes.len := rfl
    by_cases ok : u.val + t.bytes.val.length ≤ 65536
    · refine .inr ⟨ok,v,j,rfl,rfl,?_⟩
      have safe := mt over.mp (fun h => h ok)
      by_cases sep : i > (⟨0,by decide⟩ : Std.Usize)
      · simp [sep,pos sep,read,plus,safe,advance_known i j rfl]
      simp [sep,start sep,read,plus,safe,advance_known i j rfl]
    refine .inl ⟨ok,?_⟩
    by_cases sep : i > (⟨0,by decide⟩ : Std.Usize)
    · simp [sep,pos sep,read,plus,over.mpr ok]
    simp [sep,start sep,read,plus,over.mpr ok]
  | Id t =>
    obtain ⟨b,run,yes⟩ := pattern_token t
    obtain ⟨d,dup,seen⟩ := earlier_id p t i (Nat.le_of_lt lt)
    let v : Std.Usize := ⟨u.val+1,by omega⟩
    have over : v > (⟨65536,by decide⟩ : Std.Usize) ↔ ¬ u.val + 1 ≤ 65536 := Nat.not_le.symm
    simp only [modulo,bind_ok,run,dup,LevelAtom,Width,← yes,← seen,zero]
    by_cases even : i.val % 2 = 0 <;> cases b <;> cases d <;> try solve | simp [even]
    simp only [Ne,even,not_false_eq_true,ite_false,ite_true,true_and,Bool.false_eq_true]
    by_cases ok : u.val+1 ≤ 65536
    · refine .inr ⟨ok,v,j,rfl,rfl,?_⟩
      have safe := mt over.mp (fun h => h ok)
      by_cases sep : i > (⟨0,by decide⟩ : Std.Usize)
      · simp [sep,pos sep,advance_known u v rfl,safe,advance_known i j rfl]
      simp [sep,start sep,advance_known u v rfl,safe,advance_known i j rfl]
    refine .inl ⟨ok,?_⟩
    by_cases sep : i > (⟨0,by decide⟩ : Std.Usize)
    · simp [sep,pos sep,advance_known u v rfl,over.mpr ok]
    simp [sep,start sep,advance_known u v rfl,over.mpr ok]

private theorem span_le (p : domain.Pattern) (i : Nat) (le : i ≤ p.atoms.val.length) :
    Span p i ≤ Span p p.atoms.val.length := by
  suffices aux : ∀ k, i ≤ k → k ≤ p.atoms.val.length → Span p i ≤ Span p k from
    aux _ le (Nat.le_refl _)
  intro k above
  induction above with
  | refl => exact fun _ => Nat.le_refl _
  | @step k _ ih =>
    intro fits
    rw [next_span p k fits]
    have := ih (Nat.le_of_succ_le fits);omega

private def GoodFrom (p : domain.Pattern) (i : Nat) :=
  Span p p.atoms.val.length ≤ 65536 ∧
    ∀ k (h : k < p.atoms.val.length), i ≤ k → LevelAtom p k p.atoms.val[k]

private theorem scan_level (p : domain.Pattern) (live : LiteralStorage p) (fuel : Nat)
    (size i : Std.Usize) (le : i.val ≤ p.atoms.val.length)
    (cost : Span p i.val = size.val) (small : size.val ≤ 65536)
    (budget : p.atoms.val.length < i.val+fuel) :
    Tests (iterate (levelBody p) fuel (size,i)) (GoodFrom p i.val) := by
  induction fuel generalizing size i with
  | zero => omega
  | succ fuel ih =>
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · have stop : ¬ i < alloc.vec.Vec.len p.atoms := mt ShapeBound.below.mp (by omega)
      have done : levelBody p (size,i) = .ok (.done true) := by
        simp [levelBody,policy.expand.valid_resource_pattern_loop.body,stop]
      exact ⟨true,iterate_done done,iff_of_true rfl
        ⟨by rw [← eq,cost];exact small,fun _ _ _ => by omega⟩⟩
    rcases level_turn p live i size lt cost small with ⟨bad,stop⟩ | ⟨⟨ok,bound⟩,v,j,sum,inc,next⟩
    · exact ⟨false,iterate_done stop,iff_of_false Bool.false_ne_true fun h =>
        bad ⟨h.2 _ lt (Nat.le_refl _),Nat.le_trans (span_le p _ lt) h.1⟩⟩
    rw [iterate_step next]
    refine (ih v j (by omega) (by rw [inc,sum]) (by omega) (by omega)).same ?_
    rw [inc,GoodFrom,GoodFrom]
    refine and_congr_right fun _ => ⟨?_,fun h k hk ge => h k hk (by omega)⟩
    intro h k hk ge
    rcases Nat.eq_or_lt_of_le ge with eq | more
    · subst k;exact ok
    exact h k hk more

theorem level_valid (p : domain.Pattern) (live : LiteralStorage p) :
    Tests (policy.expand.valid_resource_pattern p) (Level p) := by
  have zero : alloc.vec.Vec.len p.atoms = ⟨0,by decide⟩ ↔ p.atoms.val.length = 0 :=
    (usize_is ..).trans (by simp)
  have high : alloc.vec.Vec.len p.atoms > (⟨256,by decide⟩ : Std.Usize) ↔ 256 < p.atoms.val.length :=
    ShapeBound.below
  unfold policy.expand.valid_resource_pattern
  by_cases empty : p.atoms.val.length = 0
  · rw [ite_eq_left (zero.mpr empty)];exact ⟨false,rfl,by simp [Level,empty]⟩
  rw [ite_eq_right (mt zero.mp empty)]
  by_cases limit : 256 < p.atoms.val.length
  · rw [ite_eq_left (high.mpr limit)]
    exact ⟨false,rfl,iff_of_false Bool.false_ne_true (fun h => Nat.not_le_of_gt limit h.2.1)⟩
  rw [ite_eq_right (mt high.mp limit)]
  have start := scan_level p live UScalarTy.Usize.size ⟨0,by decide⟩ ⟨0,by decide⟩
    (Nat.zero_le _) (by simp [Span]) (by decide) (by simpa using p.atoms.bound)
  exact start.same (by simp [Level,GoodFrom,Span,Nat.pos_of_ne_zero empty,Nat.le_of_not_gt limit])

#print axioms level_valid
end AuthzProof.Grants
